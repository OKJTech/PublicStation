"""
Serveur API REST pour la réception d'alertes.
Ecoute les requêtes POST contenant des messages d'alerte et les sauvegarde sur le disque.
Gère également un tableau de bord temps réel via WebSocket/AJAX.
"""
# pylint: disable=too-many-lines
import socket
from typing import Optional
import logging
import os
import datetime
import json
import re
import secrets
import hashlib
import shutil
import zipfile
import io
import traceback
from collections import defaultdict
import time
import subprocess
import asyncio
import webbrowser
import argparse
from threading import Timer
from dotenv import load_dotenv
from fastapi import (
    FastAPI, Request, Query, Header, HTTPException, Depends,
    Response, UploadFile, File, Form, WebSocket,
    WebSocketDisconnect, Body,
)
from fastapi.concurrency import run_in_threadpool
from fastapi.responses import (
    HTMLResponse, JSONResponse, RedirectResponse,
    FileResponse, StreamingResponse,
)
from pydantic import BaseModel
import uvicorn
import requests
from sqlalchemy.orm import Session, joinedload, selectinload
from sqlalchemy.exc import SQLAlchemyError
from database_manager import (
    get_db, Device, Alert as DBAlert, Company, Contact,
    Station, Base, engine, MaintenanceCommand, User,
    DASHBOARD_PEPPER,
)
from mock_erp_data import ensure_mock_data
from gvl_parser import parse_gvl_file

# Charger les variables d'environnement depuis le fichier .env
load_dotenv()

# Sessions en mémoire (pour cet exemple simple)
# Sessions en mémoire
ACTIVE_SESSIONS = {} # {session_id: {"username": str, "expires_at": float}}
SESSION_COOKIE_NAME = "fleet_session"

# Rate Limiting manuel pour /register (IP based)
RATE_LIMIT_REGISTER = defaultdict(list)

def purge_expired_sessions():
    """Supprime les sessions expirées de la mémoire."""
    now = time.time()
    expired = [sid for sid, data in ACTIVE_SESSIONS.items() if now > data["expires_at"]]
    if expired:
        print(f"[SESSION] Purge de {len(expired)} session(s) expirée(s)")
        for sid in expired:
            if sid in ACTIVE_SESSIONS:
                del ACTIVE_SESSIONS[sid]
    # Programmer la prochaine purge dans 1h
    Timer(3600, purge_expired_sessions).start()

# Configuration Admin
ADMIN_USER = os.getenv("DASHBOARD_USER", "admin")
# Hash par défaut pour "dashboard_secret_2024" :
DEFAULT_HASH = "2e7be4da6d3861fb13df7f5947056a8eabaf026ab0c31f87192cc1c00bc3db6e"
ADMIN_PASS_HASH = os.getenv("DASHBOARD_PASS_HASH", DEFAULT_HASH)

# Configuration
try:
    from slowapi import Limiter, _rate_limit_exceeded_handler
    from slowapi.util import get_remote_address
    from slowapi.errors import RateLimitExceeded
    RATE_LIMITING_ENABLED = True
except ImportError:
    RATE_LIMITING_ENABLED = False

try:
    import psutil
except ImportError:
    psutil = None

# Configuration
SAVE_DIRECTORY = "Received_Alerts"
SECURITY_LOG_FILE = "security.log"
# Registre en mémoire des appareils connectés {hostname: {data}}
DEVICES_STATUS = {}
# Commandes en attente par appareil {cpu_serial: [list_of_dict_commands]}
DEVICE_COMMANDS = {}
# Connections WebSocket actives pour le mode Turbo {cpu_serial: WebSocket}
ACTIVE_TURBO_CONNECTIONS = {}
# WebSocket active connections: {cpu_serial: WebSocket}
ACTIVE_WEBSOCKETS = {}

ALLOWED_HOSTNAMES_FILE = "allowed_hostnames.txt"
SSL_CERT_FILE = "server.crt"
SSL_KEY_FILE = "server.key"
# Server startup time (datetime object, not string — fixes TypeError in uptime calc)
SERVER_START_TIME = datetime.datetime.now()
# Ignored security alerts (persistent dismissal)
IGNORED_ALERTS_FILE = "ignored_alerts.json"
# =====================================================

def hash_key(api_key, salt=None):
    """Retourne le hash SHA-256 d'une clé API, optionnellement avec un grain de sel."""
    content = api_key
    if salt:
        content = api_key + salt
    return hashlib.sha256(content.encode('utf-8')).hexdigest()

def load_allowed_hostnames():
    """Charge la liste des hostnames autorisés (un par ligne)."""
    if os.path.exists(ALLOWED_HOSTNAMES_FILE):
        try:
            with open(ALLOWED_HOSTNAMES_FILE, "r", encoding="utf-8") as f:
                hostnames = [line.strip() for line in f if line.strip()]
                return set(hostnames) if hostnames else None
        except OSError:
            return None
    return None  # None = tous acceptés

def load_ignored_alerts():
    """Load ignored alert IDs from file."""
    if os.path.exists(IGNORED_ALERTS_FILE):
        try:
            with open(IGNORED_ALERTS_FILE, "r", encoding="utf-8") as f:
                return set(json.load(f))
        except (json.JSONDecodeError, OSError):
            pass
    return set()

def save_ignored_alerts(ignored_set):
    """Save ignored alert IDs to file."""
    try:
        with open(IGNORED_ALERTS_FILE, "w", encoding="utf-8") as f:
            json.dump(list(ignored_set), f, indent=2)
        return True
    except OSError:
        return False

def parse_security_log(limit=20):
    """Parse security.log and return recent alerts, filtering out ignored ones."""
    alerts = []
    security_log = "security.log"
    if not os.path.exists(security_log):
        return alerts

    ignored = load_ignored_alerts()

    try:
        with open(security_log, "r", encoding="utf-8") as f:
            lines = f.readlines()[-limit*2:]  # Read more, then filter
        for line in lines:
            # Format: [2026-02-05 11:20:54] [SEC_ALERT] Type: X | Source: Y | Detail: Z
            match = re.match(
                r'\[(\d{4}-\d{2}-\d{2} \d{2}:\d{2}:\d{2})\]'
                r' \[SEC_ALERT\] Type: (\w+) \| Source: ([^\|]+) \| Detail: (.+)',
                line.strip())
            if match:
                alert_id = f"{match.group(1)}_{match.group(2)}_{match.group(4)[:20]}"
                if alert_id not in ignored:
                    alerts.append({
                        "id": alert_id,
                        "datetime": match.group(1),
                        "type": match.group(2),
                        "source": match.group(3).strip(),
                        "detail": match.group(4).strip(),
                        "hostname": extract_serial_from_detail(match.group(4))
                    })
    except OSError:
        pass
    return list(reversed(alerts))[:limit]  # Most recent first, limited

def get_local_ip():
    """Récupère l'adresse IP locale du serveur via un socket UDP."""
    temp_socket = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        # N'a pas besoin d'être joignable, sert juste à choisir la bonne interface
        temp_socket.connect(('10.255.255.255', 1))
        ip_addr = temp_socket.getsockname()[0]
    except (OSError, socket.error):
        ip_addr = '127.0.0.1'
    finally:
        temp_socket.close()
    return ip_addr

def _trigger_maint_sync(cpu_serial: str, db: Session):
    """Envoie une commande 'new_data_item' au Pi pour forcer la synchronisation."""
    new_cmd = MaintenanceCommand(
        cpu_serial=cpu_serial,
        command="new_data_item",
        args=None,
        status="pending"
    )
    db.add(new_cmd)
    db.commit()

    # Push immédiat via WebSocket si connecté
    if cpu_serial in ACTIVE_WEBSOCKETS:
        ws = ACTIVE_WEBSOCKETS[cpu_serial]
        cmd_data = [{"id": new_cmd.id, "type": "new_data_item", "args": {}}]
        asyncio.create_task(ws.send_text(json.dumps(cmd_data)))
        print(f"[MAINT] Commande synchro envoyée via WS à {cpu_serial}")

def extract_serial_from_detail(detail):
    """Extrait le CPU Serial des détails d'une alerte de sécurité."""
    # Cherche des patterns comme "pour 00000000..." ou "enregistré: 00000000..."
    for pattern in [r'pour (\S+)', r'enregistré: (\S+)', r': (\S+)$']:
        match = re.search(pattern, detail)
        if match:
            return match.group(1)
    return None

def generate_self_signed_cert():
    """Génère un certificat auto-signé si absent."""
    if os.path.exists(SSL_CERT_FILE) and os.path.exists(SSL_KEY_FILE):
        return True
    try:
        # Recherche de l'exécutable openssl
        openssl_cmd = "openssl"
        if os.name == 'nt':
            # Sur Windows, il est possible que openssl ne soit pas dans le PATH
            common_paths = [
                r"C:\Program Files\OpenSSL-Win64\bin\openssl.exe",
                r"C:\Program Files\OpenSSL-Win32\bin\openssl.exe",
                r"C:\Program Files (x86)\OpenSSL-Win32\bin\openssl.exe"
            ]
            # Vérifier si 'openssl' est dans le PATH
            if not shutil.which("openssl"):
                for path in common_paths:
                    if os.path.exists(path):
                        openssl_cmd = path
                        break

        current_ip = get_local_ip()
        print(f"[SÉCURITÉ] Génération du certificat SSL auto-signé pour IP:{current_ip} avec '{openssl_cmd}'...")

        # On utilise une extension pour inclure l'IP dans le Subject Alternative Name (SAN)
        # Cela permet aux clients (comme requests) de valider le certificat via l'IP.
        san_extension = f"subjectAltName = IP:{current_ip}, DNS:localhost"

        subprocess.run([
            openssl_cmd, "req", "-x509", "-newkey", "rsa:4096",
            "-keyout", SSL_KEY_FILE, "-out", SSL_CERT_FILE,
            "-days", "825", "-nodes", # 825 jours = max recommandé pour compatibilité
            "-subj", f"/CN={current_ip}/O=OKI/C=FR",
            "-addext", san_extension
        ], check=True, capture_output=True)  # Sûr: tous les args sont contrôlés
        print("[SÉCURITÉ] Certificat SSL généré avec succès.")
        return True
    except (subprocess.CalledProcessError, FileNotFoundError) as e:
        print(f"[SÉCURITÉ] Impossible de générer le certificat SSL: {e}")
        print("[SÉCURITÉ] Le serveur fonctionnera en HTTP (non sécurisé).")
        return False

# Chargement initial
ALLOWED_HOSTNAMES = load_allowed_hostnames()
# Configuration du mode Debug via ligne de commande
parser = argparse.ArgumentParser(description="Serveur API REST Alertes")
parser.add_argument("--debug", action="store_true", help="Active le mode debug et les logs verbeux")
args, unknown = parser.parse_known_args()
DEBUG_MODE = args.debug

# Désactiver les logs par défaut de Uvicorn pour éviter le spam si pas en debug
if not DEBUG_MODE:
    logging.getLogger("uvicorn.access").disabled = True
    print("[INFO] Logs d'accès Uvicorn désactivés (Utilisez --debug pour les voir)")
else:
    print("[DEBUG] Mode DEBUG activé. Logs complets activés.")

# Création du dossier de sauvegarde au démarrage
if not os.path.exists(SAVE_DIRECTORY):
    os.makedirs(SAVE_DIRECTORY)
    print(f"Dossier créé : {os.path.abspath(SAVE_DIRECTORY)}")

def log_security_event(event_type, detail, source_ip="Unknown"):
    """Enregistre les événements de sécurité suspects dans un fichier dédié."""
    timestamp = datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    log_content = (f"[{timestamp}] [SEC_ALERT] Type: {event_type} | "
                   f"Source: {source_ip} | Detail: {detail}\n")
    try:
        with open(SECURITY_LOG_FILE, "a", encoding="utf-8") as f:
            f.write(log_content)
        print(f"!!! SECURITY ALERT !!! {log_content.strip()}")
    except OSError as e:
        print(f"FATAL: Impossible d'écrire dans le log de sécurité: {e}")

def sanitize_filename(name, source_ip="Unknown"):
    """
    Nettoie un nom de fichier/dossier pour ne garder que l'alphanumérique.
    Loggue une alerte si des caractères suspects (comme .. ou /) sont détectés.
    """
    if not isinstance(name, str):
        return "Unknown"

    # Détection de tentatives de Path Traversal ou caractères dangereux
    if re.search(r'[\\/:\*\?"<>\|]', name) or '..' in name:
        log_security_event("Suspect_Path_Traversal", f"Input invalide: '{name}'", source_ip)

    # On ne garde que les lettres, chiffres, tirets et underscores
    clean = "".join(c for c in name if c.isalnum() or c in ('-', '_')).strip()
    return clean if clean else "Unknown"

def process_alert_payload(message, security_source, device=None):
    """
    Analyse le message JSON pour déterminer le dossier cible.
    Retourne (target_dir, is_fallback).
    """
    try:
        content_json = json.loads(message)

        # On ne cherche les clés que si c'est un dictionnaire
        if isinstance(content_json, dict):
            # Extraction
            code_postal = content_json.get("codepostal", "Inconnu")
            phone = content_json.get("phone", "Inconnu")
            piste = content_json.get("piste", "Inconnu")

            # Enrichissement via Device (DB) si info manquante
            if device and device.station:
                if code_postal == "Inconnu" and device.station.zip_code:
                    code_postal = device.station.zip_code
                if phone == "Inconnu":
                    # Priorité: Station Phone > Contact Phone
                    if device.station.phone:
                        phone = device.station.phone
                    elif device.station.company and device.station.company.contacts:
                        phone = device.station.company.contacts[0].phone

            # Track ID fallback
            if piste == "Inconnu" and device and device.track_id:
                piste = device.track_id

            # Nettoyage STRICT des entrées
            s_cp = sanitize_filename(str(code_postal), security_source)
            s_phone = sanitize_filename(str(phone), security_source)
            s_piste = sanitize_filename(str(piste), security_source)

            # Construction du chemin : Received_Alerts / CP / Phone / Piste
            target_dir = os.path.join(SAVE_DIRECTORY, s_cp, s_phone, s_piste)
            print(f">> Classement : {s_cp}/{s_phone}/{s_piste}")
            return target_dir, False

    except json.JSONDecodeError:
        print(">> Contenu non-JSON ou invalide. Utilisation du dossier par défaut.")
    except (TypeError, KeyError, AttributeError) as e:
        print(f"!! Erreur parsing métier : {e}")

    return None, True

def _save_alert_to_disk(target_dir, filename, now_str, created_at, raw_hostname, sender_ip, wan_ip, message):
    """Fonction synchrone pour l'écriture disque des alertes (exécutée en threadpool)."""
    filepath = os.path.join(target_dir, filename)
    with open(filepath, "w", encoding="utf-8") as f:
        f.write("--- Métadonnées ---\n")
        f.write(f"Reçu le (Serveur) : {now_str}\n")
        f.write(f"Créé le (Client)  : {created_at}\n")
        f.write(f"Expéditeur        : {raw_hostname} (LAN: {sender_ip} / WAN: {wan_ip})\n")
        f.write("-------------------\n\n")
        f.write("--- Contenu JSON ---\n")
        f.write(f"{message}\n")
    return filepath

def verify_csrf(request: Request):
    """Vérifie le token CSRF pour les méthodes stateful (POST, PUT, DELETE)."""
    if request.method in ["POST", "PUT", "DELETE"]:
        # Exclure les endpoints publics ou techniques
        path = request.url.path
        if path in ["/login", "/register", "/alert", "/ping", "/logout"] or \
           path.startswith("/api/device/") or \
           path.startswith("/api/maintenance/"):
            # Les Raspberry Pi n'ont pas de session CSRF, ils utilisent l'API Key
            return

        session_id = request.cookies.get(SESSION_COOKIE_NAME)
        if not session_id:
            # log_msg(f"CSRF_Skip: No session for {path}")
            return # get_current_user s'en occupera pour l'auth

        session_data = ACTIVE_SESSIONS.get(session_id)
        if session_data:
            expected_token = session_data.get("csrf_token")
            received_token = request.headers.get("X-CSRF-Token")

            if not expected_token or received_token != expected_token:
                expected_short = expected_token[:8] if expected_token else 'None'
                received_short = received_token[:8] if received_token else 'None'
                log_security_event(
                    "CSRF_Validation_Failed",
                    f"Invalid token for {path} | "
                    f"Expected: {expected_short}... | "
                    f"Received: {received_short}...",
                    request.client.host
                )
                # print(f"DEBUG: CSRF failed for {path}. Expected: {expected_token}, Got: {received_token}")
                raise HTTPException(status_code=403, detail="Invalid CSRF token")

app = FastAPI(dependencies=[Depends(verify_csrf)])

# Initialisation du Rate Limiter (si disponible)
if RATE_LIMITING_ENABLED:
    RATE_LIMITER = Limiter(key_func=get_remote_address)
    app.state.limiter = RATE_LIMITER
    app.add_exception_handler(RateLimitExceeded, _rate_limit_exceeded_handler)
    print("[SÉCURITÉ] Rate Limiting activé.")
else:
    RATE_LIMITER = None
    print("[SÉCURITÉ] Rate Limiting désactivé (slowapi non installé).")

@app.middleware("http")
async def add_security_headers(request: Request, call_next):
    """Ajoute des headers de sécurité à toutes les réponses."""
    response = await call_next(request)
    response.headers["X-Content-Type-Options"] = "nosniff"
    response.headers["X-Frame-Options"] = "DENY"
    response.headers["X-XSS-Protection"] = "1; mode=block"
    response.headers["Referrer-Policy"] = "strict-origin-when-cross-origin"
    return response

def get_current_user(request: Request, db: Session = Depends(get_db)):
    """Middleware de sécurité pour ajouter les headers de protection."""
    session_id = request.cookies.get(SESSION_COOKIE_NAME)
    if not session_id:
        if "application/json" in request.headers.get("Accept", ""):
            raise HTTPException(status_code=401, detail="Session required")
        return None

    session_data = ACTIVE_SESSIONS.get(session_id)
    if not session_data:
        # Session invalide ou expirée (nettoyée ailleurs ou jamais existée)
        if "application/json" in request.headers.get("Accept", ""):
            raise HTTPException(status_code=401, detail="Invalid session")
        return None

    # Vérification TTL
    if time.time() > session_data["expires_at"]:
        del ACTIVE_SESSIONS[session_id]
        if "application/json" in request.headers.get("Accept", ""):
            raise HTTPException(status_code=401, detail="Session expired")
        return None

    user = db.query(User).filter(User.username == session_data["username"]).first()
    return user

# Dépendance pour vérifier que l'utilisateur est administrateur (role 0).
async def verify_admin(user: User = Depends(get_current_user)):
    """Vérifie les permissions administratives de l'utilisateur."""
    if not user or user.role != 0:
        # Log de tentative non autorisée
        username = user.username if user else "Unknown"
        print(f"[SECURITY] Unauthorized admin access attempt by user: {username}")
        raise HTTPException(status_code=403, detail="Droits administrateur requis")
    return user

async def login_page(_request: Request):
    """Sert la page de login."""
    login_path = os.path.join(os.path.dirname(__file__), "templates", "login.html")
    if os.path.exists(login_path):
        with open(login_path, "r", encoding="utf-8") as f:
            return HTMLResponse(content=f.read())
    return HTMLResponse(content="<h1>Login Page NotFound</h1>")

@app.get("/favicon.png")
async def get_favicon():
    """Sert le favicon."""
    favicon_path = os.path.join(os.path.dirname(__file__), "templates", "favicon.png")
    if os.path.exists(favicon_path):
        return FileResponse(favicon_path)
    return Response(status_code=404)

class LoginRequest(BaseModel):
    """Modèle de requête pour la connexion utilisateur."""
    username: str
    password: str

async def login_handler(req: LoginRequest, response: Response, db: Session = Depends(get_db)):
    """Traite la tentative de connexion via la base de données (Phase 6)."""
    user_record = db.query(User).filter(User.username == req.username).first()

    if user_record:
        # Vérification avec grain de sel ET poivre (Phase 6)
        input_hash = hashlib.sha256((req.password + user_record.salt + DASHBOARD_PEPPER).encode('utf-8')).hexdigest()

        if secrets.compare_digest(input_hash, user_record.password_hash):
            session_id = secrets.token_urlsafe(32)
            csrf_token = secrets.token_hex(16)
            # Session TTL: 8 heures
            expires_at = time.time() + (8 * 3600)
            ACTIVE_SESSIONS[session_id] = {
                "username": user_record.username,
                "role": user_record.role,
                "csrf_token": csrf_token,
                "expires_at": expires_at
            }

            # Update last login
            user_record.last_login = datetime.datetime.now()
            db.commit()

            response.set_cookie(
                key=SESSION_COOKIE_NAME,
                value=session_id,
                httponly=True,
                samesite="lax",
                secure=True,
                max_age=8 * 3600
            )
            return {"status": "ok", "role": user_record.role, "csrf_token": csrf_token}

    # Log sécurisé
    if DEBUG_MODE:
        print(f"[DEBUG LOGIN] Echec pour user={req.username}")
    raise HTTPException(status_code=401, detail="Identifiants invalides")

@app.get("/api/me")
async def get_me(
    request: Request,
    user: User = Depends(get_current_user),
):
    """Retourne l'utilisateur connecté avec son rôle."""
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")

    # On récupère le token CSRF depuis la session pour le renvoyer
    session_id = request.cookies.get(SESSION_COOKIE_NAME)
    csrf_token = ACTIVE_SESSIONS.get(session_id, {}).get("csrf_token", "")

    return {
        "user": {
            "id": user.id,
            "username": user.username,
            "role": user.role,
            "company_id": user.company_id,
            "station_id": user.station_id
        },
        "csrf_token": csrf_token
    }
@app.get("/logout")
async def logout(response: Response):
    """Déconnexion."""
    response.delete_cookie(SESSION_COOKIE_NAME)
    return RedirectResponse(url="/login", status_code=303)

@app.get("/login", response_class=HTMLResponse)
async def get_login(request: Request):
    """Sert la page de login (GET)."""
    return await login_page(request)

@app.post("/login")
async def post_login(req: LoginRequest, response: Response, db: Session = Depends(get_db)):
    """Traite la soumission du formulaire de login (POST)."""
    return await login_handler(req, response, db)

def verify_api_key(
    request: Request,
    x_api_key: str = Header(None, alias="X-API-Key"),
    x_cpu_serial: str = Header(None, alias="X-CPU-Serial"),
    db: Session = Depends(get_db)
):
    """
    Dépendance FastAPI pour vérifier la clé API contre la base de données.
    Bloque la requête si la clé est absente ou invalide.
    """
    if x_api_key is None:
        log_security_event("Missing_API_Key", "Requête sans clé API", request.client.host)
        raise HTTPException(status_code=401, detail="API Key manquante")
    if x_cpu_serial is None:
        log_security_event("Missing_CPU_Serial", "Requête sans CPU Serial", request.client.host)
        raise HTTPException(status_code=401, detail="CPU Serial manquant (header X-CPU-Serial)")

    # 3. Retrieve device
    device = db.query(Device).filter(Device.cpu_serial == x_cpu_serial).first()
    if not device:
        # Avoid timing attacks: hash invalid key anyway
        hash_key(x_api_key, "dummy_salt")
        raise HTTPException(status_code=403, detail="Device not registered")

    # 4. Enforce Salt (MANDATORY)
    if not device.api_key_salt:
        # This should not happen if DB migration was successful
        # We REJECT legacy keys without salt
        raise HTTPException(status_code=500, detail="Server Configuration Error: Missing Salt for Device")

    # 5. Validate Hash
    expected_hash = device.api_key_hash
    computed_hash = hash_key(x_api_key, device.api_key_salt)

    if not secrets.compare_digest(expected_hash, computed_hash):
        log_security_event("Invalid_API_Key", f"Clé invalide pour {x_cpu_serial}", request.client.host)
        raise HTTPException(status_code=403, detail="Invalid API Key")

    return device

def verify_api_key_optional(
    request: Request,
    x_api_key: str = Header(None, alias="X-API-Key"),
    x_cpu_serial: str = Header(None, alias="X-CPU-Serial"),
    db: Session = Depends(get_db)
):
    """
    Version optionnelle de verify_api_key.
    Ne lève pas d'exception si les headers sont absents, mais
    valide la clé si elle est présente.
    """
    if x_api_key is None or x_cpu_serial is None:
        return None

    try:
        return verify_api_key(request, x_api_key, x_cpu_serial, db)
    except HTTPException:
        return None

class RegisterRequest(BaseModel):
    """Modèle pour l'enregistrement d'un nouvel appareil (par CPU Serial)."""
    cpu_serial: str
    api_key: str
    track_id: str = None

@app.post("/register")
async def register_device(request: Request, reg: RegisterRequest, db: Session = Depends(get_db)):
    """
    Enregistre un nouvel appareil via son CPU Serial.
    Rate Limit: 5 requêtes / minute / IP.
    Validation: CPU Serial doit être 16 chars hexa.
    """
    client_ip = request.client.host
    now = time.time()

    # 1. Rate Limiting (5 tentatives par minute)
    # Assurez-vous que RATE_LIMIT_REGISTER est défini globalement comme defaultdict(list)
    history = RATE_LIMIT_REGISTER[client_ip]
    # Nettoyer l'historique (> 60s)
    RATE_LIMIT_REGISTER[client_ip] = [t for t in history if now - t < 60]

    # Whitelist Localhost
    if client_ip in ["127.0.0.1", "::1"]:
        pass # No limit for localhost to avoid breaking dashboard on same machine
    elif len(RATE_LIMIT_REGISTER[client_ip]) >= 5:
        log_security_event("Rate_Limit_Exceeded", f"Trop de tentatives d'enregistrement pour {client_ip}")
        raise HTTPException(status_code=429, detail="Rate limit exceeded. Try again later.")

    RATE_LIMIT_REGISTER[client_ip].append(now)

    cpu_serial = reg.cpu_serial.strip()
    api_key = reg.api_key

    # 2. Validation CPU Serial (16 hex chars)
    if not re.match(r'^[0-9a-fA-F]{16}$', cpu_serial):
        log_security_event("Invalid_Serial_Format", f"Format série invalide: {cpu_serial}", client_ip)
        raise HTTPException(status_code=422, detail="Invalid CPU Serial format (must be 16 hex chars)")

    # 3. Validation basique de la clé (au moins 32 chars)
    if not api_key or len(api_key) < 32:
        log_security_event("Weak_Key",
                           f"Clé trop courte ({len(api_key) if api_key else 0} chars)", client_ip)
        raise HTTPException(status_code=400, detail="Clé API trop courte (min 32 chars)")

    # Vérifier si déjà enregistré
    device = db.query(Device).filter(Device.cpu_serial == cpu_serial).first()
    if device and device.api_key_hash:
        # Vérification: si la clé est la même, on renvoie OK (idempotence)
        # On utilise le sel stocké s'il existe
        incoming_hash = hash_key(api_key, device.api_key_salt)
        if incoming_hash == device.api_key_hash:
            return {"status": "ok", "message": "Appareil déjà enregistré avec cette clé."}

        log_security_event("Duplicate_Register",
                           f"Conflit de clé pour: {cpu_serial}", request.client.host)
        raise HTTPException(
            status_code=409,
            detail="Cet appareil est déjà enregistré avec une autre clé. " +
                   "Supprimez l'ancienne clé via le dashboard pour en enregistrer une nouvelle."
        )

    # Validation basique de la clé (au moins 32 chars)
    if len(api_key) < 32:
        log_security_event("Weak_Key",
                           f"Clé trop courte ({len(api_key)} chars)", request.client.host)
        raise HTTPException(status_code=400, detail="Clé API trop courte (min 32 chars)")

    # Enregistrement avec HASH de la clé + SEL
    if not device:
        device = Device(cpu_serial=cpu_serial, hostname=f"Pi_{cpu_serial[:8]}")
        db.add(device)

    # Génération d'un sel aléatoire
    new_salt = secrets.token_hex(16)
    device.api_key_salt = new_salt
    device.api_key_hash = hash_key(api_key, new_salt)

    # Mise à jour du track_id si fourni
    if reg.track_id:
        device.track_id = reg.track_id

    try:
        db.commit()
        print(f"[SÉCURITÉ] Nouvel appareil enregistré en base: {cpu_serial}")
        return {"status": "ok", "message": f"Appareil '{cpu_serial}' enregistré avec succès."}
    except Exception as e:
        db.rollback()
        print(f"!! Erreur sauvegarde enregistrement: {e}")
        raise HTTPException(status_code=500, detail="Erreur lors de la sauvegarde") from e


def print_local_ips():
    """Affiche les adresses IP disponibles sur la machine (LAN et WAN)."""
    print("--- Adresses IP de ce serveur ---")
    # 1. Tentative via psutil (plus précis pour les interfaces)
    if psutil:
        try:
            attrs = psutil.net_if_addrs()
            for interface_name, addresses in attrs.items():
                for addr in addresses:
                    if addr.family == socket.AF_INET and not addr.address.startswith('127.'):
                        print(f" -> LAN ({interface_name}) : {addr.address}")
        except ImportError:
            pass

    # 2. Fallback standard via hostname (seulement si psutil n'est pas disponible)
    else:
        try:
            hostname = socket.gethostname()
            addr_infos = socket.getaddrinfo(hostname, None)
            seen_ips = set()
            for info in addr_infos:
                ip_addr = info[4][0]
                if (':' not in ip_addr and not ip_addr.startswith('127.') and
                        ip_addr not in seen_ips):
                    print(f" -> LAN : {ip_addr}")
                    seen_ips.add(ip_addr)
        except OSError:
            pass

    # 3. Récupération de l'IP Publique (WAN)
    try:
        public_ip = requests.get('https://api.ipify.org', timeout=3).text
        print(f" -> WAN : {public_ip}")
    except requests.RequestException:
        print(" -> WAN : Indisponible")

    print("---------------------------------")

print_local_ips()

class AlertMetadata(BaseModel):
    """Métadonnées associées à l'alerte."""
    created_at: str
    sender_ip: str
    wan_ip: str = "Unknown"
    hostname: str

class Alert(BaseModel):
    """Modèle de données complet pour une alerte entrante."""
    message: str
    metadata: AlertMetadata = None # Optionnel pour compatibilité ascendante

# Rate limit: 30 alertes/min par IP
@app.post("/alert")
async def receive_alert(
    _request: Request,
    alert: Alert,
    device: Device = Depends(verify_api_key),
    db: Session = Depends(get_db)
):
    """
    Réceptionne une alerte, parse le contenu JSON métier, et trie par Dossier/Client/Piste.
    Sécurisé contre le Path Traversal.
    Enregistre également l'alerte en Base de Données.
    """
    # 1. Extraction des infos de base
    if alert.metadata:
        raw_hostname = alert.metadata.hostname
        created_at = alert.metadata.created_at
        sender_ip = alert.metadata.sender_ip
        wan_ip = alert.metadata.wan_ip
    else:
        raw_hostname = "Legacy_Client"
        created_at = "Inconnue"
        sender_ip = "Unknown_LAN"
        wan_ip = "Unknown_WAN"

    # On utilise l'IP de l'expéditeur pour le log de sécurité
    security_source = f"{sender_ip} / {wan_ip}"
    sanitized_hostname = sanitize_filename(raw_hostname, security_source)

    # 1.1 Utilisation directe du Device authentifié
    _cpu_serial = device.cpu_serial  # utilisé via device.cpu_serial directement

    # 2. Parsing du Contenu JSON Métier
    target_dir, is_fallback = process_alert_payload(alert.message, security_source, device=device)

    # 3. Fallback si le dossier cible n'a pas pu être déterminé
    if is_fallback or not target_dir:
        # Structure de fallback : Received_Alerts / Inconnus / Hostname
        target_dir = os.path.join(SAVE_DIRECTORY, "Inconnus", sanitized_hostname)

    # 4. Création du dossier (IO bloquant léger, on peut l'encapsuler si besoin, mais ici on vise le fichier)
    os.makedirs(target_dir, exist_ok=True)

    # 5. Génération du nom de fichier avec ID unique (Anti-écrasement)
    now = datetime.datetime.now()
    now_str = now.strftime("%Y-%m-%d_%H-%M-%S")

    file_id = 0
    while True:
        filename = f"alert_{now_str}_{file_id}.txt"
        if not os.path.exists(os.path.join(target_dir, filename)):
            break
        file_id += 1

    # 4. Sauvegarde sur disque (OFFLOADED TO THREADPOOL)
    try:
        await run_in_threadpool(
            _save_alert_to_disk,
            target_dir, filename, now_str, created_at,
            raw_hostname, sender_ip, wan_ip, alert.message
        )
        # print(f">> ALERTE [{sanitized_hostname}][{file_id}] : Sauvegardée")

        # --- SAUVEGARDE DB ---
        try:
            # On utilise l'objet 'device' déjà chargé
            new_alert = DBAlert(
                device_id=device.cpu_serial,
                created_at_client=created_at,
                message_json=alert.message,
                status="New"
            )
            db.add(new_alert)
            db.commit()
            # print(f"[DB] Alerte sauvegardée (ID: {new_alert.id})")
        except SQLAlchemyError as e:
            logging.error("!! ERREUR DB Alerte : %s", e)
        # ---------------------

        return {"status": "ok", "file": filename, "id": file_id}

    except (OSError, ValueError) as e:
        logging.error("!! ERREUR RECEPTION ALERTE : %s", e)
        return {"status": "error", "detail": str(e)}

# Rate limit: 10 pings/min par IP
def log_msg(message):
    """Affiche un message avec timestamp précis (ms)."""
    now = datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S.%f")[:-3]
    print(f"[{now}] {message}")

# Rate limit: 10 pings/min par IP
@app.get("/ping")
async def ping(
    request: Request,
    hostname: str = Query("Unknown", description="Nom de l'appareil"),
    ip: str = Query("Unknown", description="IP Locale"),
    wan_ip: str = Query("Unknown", description="IP Publique"),
    _cpu_serial_q: str = Query(None, description="Serial CPU"),
    track_id: str = Query(None, description="Identifiant Piste"),
    cpu_temp: float = Query(None, description="Température CPU"),
    ram_usage: float = Query(None, description="Utilisation RAM %"),
    disk_usage: float = Query(None, description="Utilisation Disque %"),
    device: Device = Depends(verify_api_key),
    db: Session = Depends(get_db),
):
    """
    Endpoint de vérification de vie (Heartbeat).
    Met à jour le statut dans le registre des appareils et en Base de Données.
    """
    client_ip_request = request.client.host
    hostname = hostname or device.hostname
    final_serial = device.cpu_serial

    # Mise à jour DB
    try:
        # L'objet 'device' est déjà récupéré par la dépendance verify_api_key
        device.last_seen = datetime.datetime.now()
        device.ip_local = ip
        device.ip_wan = wan_ip

        # On met à jour le hostname si ça a changé
        if hostname and device.hostname != hostname:
            device.hostname = hostname

        # Mise à jour track_id si fourni
        if track_id:
            device.track_id = track_id

        # Mise à jour Santé
        if cpu_temp is not None:
            device.cpu_temp = cpu_temp
        if ram_usage is not None:
            device.ram_usage = ram_usage
        if disk_usage is not None:
            device.disk_usage = disk_usage

        db.commit()
    except SQLAlchemyError as e:
        logging.error("!! Erreur DB Ping (%s): %s", final_serial, e)

    # Mise à jour du registre
    now_str = datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    DEVICES_STATUS[hostname] = {
        "ip": ip,
        "wan_ip": wan_ip,
        "source_ip": client_ip_request,
        "last_seen": now_str,
        "last_seen_ts": datetime.datetime.now().timestamp(),
        "cpu_serial": final_serial
    }

    # Récupérer les commandes en attente (Status 'pending')
    db_commands = db.query(MaintenanceCommand).filter(
        MaintenanceCommand.cpu_serial == final_serial,
        MaintenanceCommand.status == "pending"
    ).all()

    commands = []
    for c in db_commands:
        commands.append({
            "id": c.id,
            "type": c.command,
            "args": json.loads(c.args) if c.args else {}
        })
        # Mark as 'sent'
        c.status = "sent"

    # Legacy in-memory fallback
    mem_commands = DEVICE_COMMANDS.pop(final_serial, [])
    commands.extend(mem_commands)

    if db_commands:
        db.commit()

    return {"status": "pong", "commands": commands}

@app.get("/dashboard", response_class=HTMLResponse)
async def dashboard(request: Request, user=Depends(get_current_user)):
    """Affiche le tableau de bord (Charge le template HTML)."""
    if not user:
        return RedirectResponse(url="/login", status_code=302)

    template_path = os.path.join("templates", "dashboard.html")
    if not os.path.exists(template_path):
        return HTMLResponse(content="<h1>Erreur: Template introuvable</h1>", status_code=500)

    with open(template_path, "r", encoding="utf-8") as f:
        html_content = f.read()

    # Injection du token CSRF pour l'initialisation du dashboard
    session_id = request.cookies.get(SESSION_COOKIE_NAME)
    csrf_token = ACTIVE_SESSIONS.get(session_id, {}).get("csrf_token", "")

    # Remplacement {{TOKEN}} par le token CSRF
    html_content = html_content.replace("{{TOKEN}}", csrf_token)

    return HTMLResponse(content=html_content)

@app.get("/favicon.ico", include_in_schema=False)
async def favicon():
    """Retourne une réponse vide pour favicon.ico."""
    return Response(status_code=204)

def _format_device(dev, now):
    """Formate un objet Device pour le dashboard."""
    status_text = "JAMAIS VU"
    status_class = "badge offline"

    if dev.last_seen:
        # last_seen est maintenant stocké en Naive Local (via database_manager)
        # now est aussi en Naive Local (passé depuis get_dashboard_data)

        delta = (now - dev.last_seen).total_seconds()

        # Gestion du cas où l'heure système a changé ou léger décalage
        delta = max(delta, 0)

        if delta < 61:  # 61 sec timeout (ping is 60s)
            status_text = "Online"
            status_class = "badge online"
        elif delta < 70: # 70 sec warning
            status_text = "Warning"
            status_class = "badge warning"
        else:
            status_text = "Offline"
            status_class = "badge offline"
    else:
        # Jamais vu : vérifier si le serveur vient de démarrer
        uptime = (now - SERVER_START_TIME).total_seconds()
        if uptime < 65:
            # Période de grâce au démarrage
            status_text = "Attente..."
            status_class = "badge warning"
        else:
            status_text = "Offline"
            status_class = "badge offline"

    # Data extraction from Linked Station/Contact
    contact_phone = "-"
    zip_code = "-"

    # Si le device est lié à une station, on prend ses infos
    if dev.station:
        zip_code = dev.station.zip_code
        # On essaie de trouver un contact associé à l'entreprise de cette station
        if dev.station.company and dev.station.company.contacts:
            contact_phone = dev.station.company.contacts[0].phone

    # Sinon, on a peut-être stocké des infos "brutes" lors de la dernière alerte (pas encore en DB, mais bon)
    # Pour l'instant on se base sur le lien ERP qui est la source de vérité.

    return {
        "hostname": dev.hostname,
        "cpu_serial": dev.cpu_serial,
        "ip_local": dev.ip_local or "-",
        "ip_wan": dev.ip_wan or "-",
        "last_seen": dev.last_seen.strftime('%H:%M:%S') if dev.last_seen else "-",
        "status_text": status_text,
        "status_class": status_class,
        "zip_code": zip_code or "-",
        "contact_phone": contact_phone or "-",
        "station_phone": dev.station.phone if dev.station else "-",
        "track_id": dev.track_id,
        "station_id": dev.station_id,
        "station_name": dev.station.name if dev.station else "-",
        "company_name": dev.station.company.name if dev.station and dev.station.company else "-",
        "cpu_temp": dev.cpu_temp,
        "ram_usage": dev.ram_usage,
        "disk_usage": dev.disk_usage
    }

def _format_alert(al):
    """Formate une alerte pour le dashboard."""
    ts_str = al.received_at.strftime('%H:%M:%S') if al.received_at else "-"

    # Parsing du JSON stocké
    content = {}
    try:
        content = json.loads(al.message_json)
    except (json.JSONDecodeError, TypeError):
        content = {}

    # Extraction tolérante aux clés
    def get_val(keys, default="-"):
        for k in keys:
            if k in content:
                v = content[k]
                return str(v) if v is not None else "-"
        return default

    # 1. Phone Logic: JSON > Station > Contact
    phone = get_val(["phone", "tel", "telephone", "contact"], "-")
    if phone in ("-", "") and al.device and al.device.station:
        phone = al.device.station.phone or "-"

    track_val = al.device.track_id if al.device and al.device.track_id else "-"
    piste = get_val(["piste", "track", "track_id"], track_val)
    zip_code = get_val(["codepostal", "zip", "zip_code", "cp", "code_postal"])
    alert_type = get_val(["type", "category", "typah"])
    criticite = get_val(["criticite", "criticité", "criticality", "severity", "level"])
    defaut = get_val(["contenu", "defaut", "défaut", "error", "message"])
    source = get_val(["source", "origin", "src"])

    # Fallback Message
    msg_short = str(al.message_json)[:60] + "..."
    if defaut != "-":
        msg_short = defaut

    # Pretty JSON
    try:
        msg_pretty = json.dumps(content, indent=2, ensure_ascii=False)
        msg_pretty = msg_pretty.replace('{', '').replace('}', '').replace('"', '').strip()
        msg_pretty = "\n".join([line.strip() for line in msg_pretty.split('\n') if line.strip()])
    except (TypeError, ValueError):
        msg_pretty = al.message_json

    # Enrichment via ERP if valid link
    if zip_code == "-" and al.device and al.device.station:
        zip_code = al.device.station.zip_code

    return {
        "id": al.id,
        "date": ts_str,
        "device": al.device.hostname if al.device else "?",
        "piste": piste,
        "status": al.status,
        "zip_code": zip_code,
        "phone": phone,
        "type": alert_type,
        "criticite": criticite,
        "defaut": defaut,
        "source": source,
        "message_short": msg_short,
        "message_full": msg_pretty
    }

def _format_contact(ct):
    """Formate un contact pour le dashboard."""
    return {
        "full_name": f"{ct.firstname} {ct.name}",
        "phone": ct.phone or "-",
        "email": ct.email or "-",
        "company_name": ", ".join([c.name for c in ct.companies]) if ct.companies else "-"
    }

@app.get("/api/dashboard-data")
async def get_dashboard_data(user: User = Depends(get_current_user), db_session: Session = Depends(get_db)):
    """API JSON pour le rafraîchissement automatique du dashboard."""
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")

    try:
        # L'utilisateur est déjà chargé par la dépendance
        role = user.role # 0:Admin, 1:OKI, 2:Entreprise, 3:Station

        # Correction Timezone: Utiliser l'heure locale du système
        now = datetime.datetime.now()

        # 1. Devices (LINKED ONLY)
        device_query = db_session.query(Device).options(
            joinedload(Device.station).joinedload(Station.company).joinedload(Company.contacts)
        ).filter(Device.station_id.is_not(None))
        if role == 2:  # Entreprise
            device_query = device_query.join(Station).filter(
                Station.company_id == user.company_id
            )
        elif role == 3:  # Station
            device_query = device_query.filter(Device.station_id == user.station_id)

        devices = device_query.all()
        devices_list = [_format_device(d, now.replace(tzinfo=None)) for d in devices]
        devices_list.sort(key=lambda x: (x['status_class'] != 'badge online', x['hostname']))

        # 2. Alerts
        alerts_query = db_session.query(DBAlert).options(
            joinedload(DBAlert.device).joinedload(Device.station)
        ).order_by(DBAlert.received_at.desc())
        if role == 2:  # Entreprise
            # Filtrer les alertes liées aux stations de l'entreprise
            alerts_query = alerts_query.join(Device).join(Station).filter(
                Station.company_id == user.company_id
            ).limit(30)
        elif role == 3:  # Station
            # Filtrer les alertes liées à la station
            alerts_query = alerts_query.join(Device).filter(
                Device.station_id == user.station_id
            ).limit(30)
        elif role == 1:  # OKI
            alerts_query = alerts_query.limit(50)
        else:  # Admin
            alerts_query = alerts_query.limit(100)

        alerts = alerts_query.all()
        alerts_list = [_format_alert(a) for a in alerts]

        # 3. Companies
        company_query = db_session.query(Company).options(
            selectinload(Company.stations).selectinload(Station.devices),
            selectinload(Company.contacts)
        )
        if role == 2: # Entreprise
            company_query = company_query.filter(Company.company_id == user.company_id)
        elif role == 3: # Station
            # Trouver l'entreprise de cette station
            st = db_session.query(Station).filter(Station.station_id == user.station_id).first()
            if st:
                company_query = company_query.filter(Company.company_id == st.company_id)
            else:
                company_query = company_query.filter(Company.company_id == -1) # Nothing

        companies = company_query.all()
        companies_list = []
        for comp in companies:
            # Filtrage des stations au sein de l'entreprise si rôle Station
            stations_to_show = comp.stations
            if role == 3:
                stations_to_show = [s for s in comp.stations if s.station_id == user.station_id]

            stations_list = []
            for st in stations_to_show:
                # Format address string with all available lines
                addr_parts = [st.address_line_1, st.address_line_2, st.address_line_3]
                full_addr = ", ".join([p for p in addr_parts if p and p.strip()])
                if full_addr:
                    full_addr += f", {st.zip_code or ''} {st.city or ''}"
                else:
                    full_addr = f"{st.zip_code or ''} {st.city or ''}"

                stations_list.append({
                    "id": st.station_id,
                    "name": st.name,
                    "address": full_addr.strip(", "),
                    "gps": f"{st.gps_lat}, {st.gps_lon}" if st.gps_lat else "-",
                    "gps_lat": st.gps_lat,
                    "gps_lon": st.gps_lon,
                    "phone": st.phone or "-",
                    "zip_code": st.zip_code or "-",
                    "num_pistes": st.num_pistes,
                    "devices_count": len(st.devices),
                    "devices": [
                        {"hostname": d.hostname, "cpu_serial": d.cpu_serial, "track_id": d.track_id}
                        for d in st.devices
                    ]
                })

            # Formatage des contacts
            contacts_str = ", ".join([f"{c.firstname} {c.name}" for c in comp.contacts]) if comp.contacts else "-"

            companies_list.append({
                "id": comp.company_id,
                "sage_id": comp.sage_id,
                "name": comp.name,
                "siret": comp.siret or "-",
                "city": comp.city,
                "zip_code": comp.zip_code,
                "address": f"{comp.address_line_1} {comp.city}",
                "stations": stations_list,
                "contacts_display": contacts_str
            })

        # 5. Contacts (Nouvel onglet)
        contacts = db_session.query(Contact).limit(100).all()
        contacts_list = [_format_contact(c) for c in contacts]

        # 6. Appareils Non-Liés (Pour Adoption)
        unlinked = db_session.query(Device).filter(Device.station_id.is_(None)).all()
        # Use standard formatter for consistency
        unlinked_list = [_format_device(d, now.replace(tzinfo=None)) for d in unlinked]

        # 7. Security Alerts (from security.log)
        security_alerts = parse_security_log(limit=10)

        return JSONResponse({
            "user": {
                "username": user.username, "role": role,
                "company_id": user.company_id,
                "station_id": user.station_id,
            },
            "devices": devices_list,
            "alerts": alerts_list,
            "companies": companies_list,
            "contacts": contacts_list,
            "unlinked_devices": unlinked_list,
            "security_alerts": security_alerts,
            "updated_at": now.strftime('%H:%M:%S'),
            "server_start_time": str(SERVER_START_TIME.isoformat())
        })
    except (SQLAlchemyError, OSError, ValueError) as e:
        if DEBUG_MODE:
            traceback.print_exc()
            return JSONResponse(
                {"error": str(e), "trace": traceback.format_exc()},
                status_code=500,
            )
        # En production, on masque le traceback pour éviter les fuites d'info
        logging.error("Erreur interne Dashboard: %s", e, exc_info=True)
        return JSONResponse(
            {"error": "Une erreur interne est survenue. Veuillez contacter l'administrateur."},
            status_code=500,
        )

# ==================================================================================
#                                 GVL MANAGEMENT API
# ==================================================================================

# Cache for GVL schema (parsed once)
_GVL_SCHEMA_CACHE = None
# GVL_FILE_PATH removed because TriGVL is unused.

# Dossier racine pour le stockage des fichiers par device (GVL, Config, Logs)
RASPBERRY_STORAGE_ROOT = os.path.join(os.path.dirname(__file__), "..", "Database", "Raspberry_Storage")
# STATION_VIDEOS_DIR removed: Everything now uses get_device_storage_base_path
# RASPBERRY_STORAGE_ROOT = os.path.join(os.path.dirname(__file__), "..", "Database", "Raspberry_Storage")

def get_device_storage_base_path(device, db):
    """Retourne le chemin de base pour un device : {Entreprise}/{Station}/{Track_Id}"""
    if device.station_id:
        station = db.query(Station).filter(Station.station_id == device.station_id).first()
        if station:
            company = db.query(Company).filter(Company.company_id == station.company_id).first()
            company_name = company.name if company else "_sans_entreprise"
            station_name = station.name or f"station_{station.station_id}"
            track = device.track_id or "piste_inconnue"

            # Nettoyage des noms pour le filesystem
            safe_company = re.sub(r'[^\w\s-]', '', company_name).strip().replace(' ', '_')
            safe_station = re.sub(r'[^\w\s-]', '', station_name).strip().replace(' ', '_')
            safe_track = re.sub(r'[^\w\s-]', '', str(track)).strip().replace(' ', '_')

            return os.path.join(RASPBERRY_STORAGE_ROOT, safe_company, safe_station, safe_track)

    # Fallback : device orphelin
    return os.path.join(RASPBERRY_STORAGE_ROOT, "_orphelins", device.cpu_serial)

def get_gvl_file_path(device, db):
    """Chemin GVL : base_path / gvl / GVL.json"""
    base = get_device_storage_base_path(device, db)
    return os.path.join(base, "gvl", "GVL.json")

def get_config_folder_path(device, db):
    """Chemin dossier Config : base_path / config"""
    base = get_device_storage_base_path(device, db)
    return os.path.join(base, "config")

def read_gvl_file(file_path):
    """Lit un fichier GVL JSON. Retourne une liste ou None."""
    if not os.path.exists(file_path):
        return None
    try:
        with open(file_path, "r", encoding="utf-8") as f:
            return json.load(f)
    except (json.JSONDecodeError, IOError):
        return None

def write_gvl_file(file_path, data):
    """Écrit les données GVL dans un fichier JSON. Crée les dossiers si nécessaire."""
    os.makedirs(os.path.dirname(file_path), exist_ok=True)
    with open(file_path, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=4, ensure_ascii=False)

def get_gvl_schema():
    """Load and cache the GVL schema from TriGVL file."""
    # TriGVL is unused, returning empty schema.
    return []

@app.get("/api/gvl-schema")
async def get_gvl_schema_endpoint(user=Depends(get_current_user)):
    """Returns the GVL variable schema (all variables with types, defaults, permissions)."""
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")

    schema = get_gvl_schema()
    return {"variables": schema, "count": len(schema)}

class GVLUpdateRequest(BaseModel):
    """Request to update GVL values for a device. Full list-of-objects format."""
    variables: list  # [{name, type, value, comment, permissions}, ...]

def _merge_gvl_schema(schema, stored_map, user_role=None):
    """Fusionne le schéma par défaut avec les données stockées."""
    result = []
    merged_names = set()

    # 1. Variables du schéma (avec ou sans override)
    for var in schema:
        var_copy = var.copy()
        if var['name'] in stored_map:
            stored = stored_map[var['name']]
            var_copy['value'] = stored.get('value', var_copy.get('value', ''))
            # Override attributes if present
            for attr in ['type', 'comment', 'permissions', 'read_level', 'write_level']:
                if attr in stored:
                    var_copy[attr] = stored[attr]
            var_copy['is_override'] = True
        else:
            var_copy['is_override'] = False

        # Ensure permissions are flattened to root level for UI
        if 'permissions' in var_copy:
            perms = var_copy.pop('permissions', {})
            if 'read_level' not in var_copy:
                var_copy['read_level'] = perms.get('read_level', 3)
            if 'write_level' not in var_copy:
                var_copy['write_level'] = perms.get('write_level', 3)

        result.append(var_copy)
        merged_names.add(var['name'])

    # 2. Variables custom (dans le fichier mais pas dans le schéma)
    for name, item in stored_map.items():
        if name not in merged_names:
            p = item.get('permissions', {})
            read_level = item.get('read_level', p.get('read_level', 3))
            write_level = item.get('write_level', p.get('write_level', 3))
            result.append({
                "name": name,
                "type": item.get("type", "CUSTOM"),
                "value": item.get("value", ""),
                "comment": item.get("comment", "Variable personnalisée"),
                "read_level": read_level,
                "write_level": write_level,
                "is_override": True
            })

    # 3. Phase 12: Filtrage selon le rôle de l'utilisateur (si passé)
    if user_role is not None:
        filtered = []
        for var in result:
            read_level = var.get("read_level", 0)
            # ATTENTION: Ici role 0 est plus puissant que 3. Donc user_role <= read_level
            if user_role <= read_level:
                filtered.append(var)
        return filtered

    return result

def _get_user_role(username, db):
    """Récupère le rôle entier d'un utilisateur."""
    u = db.query(User).filter(User.username == username).first()
    return u.role if u else None

@app.get("/api/device/{cpu_serial}/gvl")
async def get_device_gvl(
    cpu_serial: str,
    user=Depends(get_current_user),
    api_key_valid: Optional[Device] = Depends(verify_api_key_optional),
    db: Session = Depends(get_db)
):
    """Get GVL values for a specific device. Returns merged schema + stored file."""
    # Autoriser soit le Dashboard (user), soit l'Appareil (api_key)
    if not user and not api_key_valid:
        raise HTTPException(status_code=401, detail="Unauthorized")

    # Si c'est l'appareil qui appelle, il ne peut voir que son propre GVL
    if api_key_valid and api_key_valid.cpu_serial != cpu_serial:
        raise HTTPException(status_code=403, detail="Forbidden: You can only access your own GVL")

    device = db.query(Device).filter(Device.cpu_serial == cpu_serial).first()
    if not device:
        raise HTTPException(status_code=404, detail="Device introuvable")

    schema = get_gvl_schema()
    gvl_path = get_gvl_file_path(device, db)

    # Read stored data from file
    stored_map = {}
    data_stored = read_gvl_file(gvl_path)
    if data_stored:
        if isinstance(data_stored, list):
            for item in data_stored:
                if isinstance(item, dict) and 'name' in item:
                    stored_map[item['name']] = item
        elif isinstance(data_stored, dict):
            for k, v in data_stored.items():
                stored_map[k] = {"name": k, "value": v}

    user_role = _get_user_role(user.username, db) if user else None
    result = _merge_gvl_schema(schema, stored_map, user_role=user_role)

    data = {
        "device": {
            "hostname": device.hostname,
            "cpu_serial": cpu_serial,
            "track_id": device.track_id or "",
            "gvl_path": gvl_path
        },
        "variables": result,
        "count": len(result)
    }
    # Force UTF-8 encoding for accents
    return Response(content=json.dumps(data, ensure_ascii=False), media_type="application/json")

@app.post("/api/device/{cpu_serial}/gvl")
async def update_device_gvl(
    cpu_serial: str,
    req: GVLUpdateRequest,
    request: Request = None,
    skip_cmd: bool = False,
    user=Depends(get_current_user),
    api_key_valid: Optional[Device] = Depends(verify_api_key_optional),
    db: Session = Depends(get_db)
):
    """Update GVL values for a specific device. Writes to file."""
    # Autoriser soit le Dashboard (user), soit l'Appareil (api_key)
    if not user and not api_key_valid:
        raise HTTPException(status_code=401, detail="Unauthorized")

    # Si c'est l'appareil qui appelle, il ne peut modifier que son propre GVL
    if api_key_valid and api_key_valid.cpu_serial != cpu_serial:
        raise HTTPException(status_code=403, detail="Forbidden: You can only update your own GVL")

    device = db.query(Device).filter(Device.cpu_serial == cpu_serial).first()
    if not device:
        raise HTTPException(status_code=404, detail="Device introuvable")

    # Write to file
    gvl_path = get_gvl_file_path(device, db)

    # Phase 12: Vérification des permissions d'écriture par variable
    user_role = _get_user_role(user.username, db) if user else 0  # Admin par défaut si api_key ?

    # Load reference GVL to get write_levels and preserve permissions
    schema = get_gvl_schema()
    stored_map = {}
    if os.path.exists(gvl_path):
        stored_map = {v.get("name"): v for v in (read_gvl_file(gvl_path) or [])}
    ref_vars = _merge_gvl_schema(schema, stored_map)
    ref_map = {v["name"]: v for v in ref_vars}

    if user and user_role is not None and user_role > 0:
        forbidden = []
        for v in req.variables:
            vname = v.get("name", "") if isinstance(v, dict) else getattr(v, "name", "")
            ref_var = ref_map.get(vname)

            # Refinement: Reject if variable doesn't exist and user is not Admin (role 0)
            if not ref_var:
                if user_role > 0:
                    forbidden.append(vname)
                continue

            # Check write_level (prefer flattened value if sent, or ref)
            if isinstance(v, dict) and "write_level" in v:
                wl = int(v["write_level"])
            elif isinstance(v, dict) and "permissions" in v:
                wl = int(v["permissions"].get("write_level", 0))
            else:
                wl = ref_var.get("write_level", 0) if ref_var else 0

            if user_role > wl:
                forbidden.append(vname)

        if forbidden:
            try:
                alert_msg = {
                    "type": "SECURITY_FRAUD",
                    "severity": "CRITICAL",
                    "message": f"Tentative d'écriture non autorisée sur {len(forbidden)} variable(s) GVL.",
                    "user": user.username if user else "Unknown",
                    "variables": forbidden[:10],
                    "ip": request.client.host if hasattr(request, "client") else "Unknown"
                }
                new_alert = DBAlert(
                    device_id=cpu_serial,
                    status="SECURITY",
                    message_json=json.dumps(alert_msg, ensure_ascii=False),
                    created_at_client=datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S")
                )
                db.add(new_alert)
                db.commit()
            except SQLAlchemyError as e:
                print(f"!! Erreur création alerte sécurité: {e}")
                db.rollback()

            raise HTTPException(
                status_code=403,
                detail=f"Écriture refusée pour {len(forbidden)} variable(s): {', '.join(forbidden[:5])}"
            )

    cleaned_vars = []
    for v in req.variables:
        if not isinstance(v, dict):
            continue
        vname = v.get("name")
        ref_var = ref_map.get(vname) if user_role and user_role > 0 else None

        clean_v = {
            "name": vname,
            "type": v.get("type", "BOOL"),
            "value": v.get("value", ""),
            "comment": v.get("comment", "")
        }
        # Phase 12 Refinement: Non-admin users (role > 0) cannot modify permissions
        if user_role > 0 and ref_var:
            ref_p = ref_var.get("permissions") or {}
            rl = ref_p.get("read_level", ref_var.get("read_level", 3))
            wl = ref_p.get("write_level", ref_var.get("write_level", 3))
        else:
            # Enforce nested permissions 0-3
            p = v.get("permissions") or {}
            # Try to get level from flat keys if sent (by legacy or dashboard logic)
            rl = p.get("read_level", v.get("read_level", 3))
            wl = p.get("write_level", v.get("write_level", 3))

        try:
            rl = int(rl)
        except (ValueError, TypeError):
            rl = 3
        try:
            wl = int(wl)
        except (ValueError, TypeError):
            wl = 3

        clean_v["permissions"] = {
            "read_level": min(max(rl, 0), 3),
            "write_level": min(max(wl, 0), 3)
        }
        cleaned_vars.append(clean_v)

    # Merge with existing file to avoid overwriting variables not sent (e.g. admin-only vars)
    existing_vars = read_gvl_file(gvl_path) or []
    existing_map = {v["name"]: v for v in existing_vars}

    for cv in cleaned_vars:
        existing_map[cv["name"]] = cv

    final_vars = list(existing_map.values())
    write_gvl_file(gvl_path, final_vars)

    # Update DB immediately if core vars changed
    db_changed = False
    for v in cleaned_vars: # use cleaned_vars for DB logic
        name = v.get("name", "")
        val = v.get("value", "")
        if name == "TrackNumber":
            try:
                device.track_id = str(int(val))
                db_changed = True
            except (ValueError, TypeError):
                pass
        elif name == "NumberOfTrack":
            try:
                device.nb_tracks = int(val)
                db_changed = True
            except (ValueError, TypeError):
                pass
    if db_changed:
        db.commit()

    # Queue UPDATE_GVL command for the Pi (Unless skipped)
    # We send FINAL_VARS (full list) to the Pi to ensure synchronization
    if not skip_cmd:
        if cpu_serial not in DEVICE_COMMANDS:
            DEVICE_COMMANDS[cpu_serial] = []

        # Update existing command if found, otherwise append
        found_cmd = False
        for c in DEVICE_COMMANDS[cpu_serial]:
            if c['type'] == 'UPDATE_GVL':
                c['variables'] = final_vars
                found_cmd = True
                break

        if not found_cmd:
            DEVICE_COMMANDS[cpu_serial].append({"type": "UPDATE_GVL", "variables": final_vars})

    log_msg(
        f"GVL_UPDATE: Device {device.hostname} ({cpu_serial})"
        f" - {len(req.variables)} variables written to {gvl_path}"
    )
    return {
        "status": "ok",
        "message": f"{len(req.variables)} variables saved and queued for Pi",
        "gvl_path": gvl_path
    }

# ==================================================================================
#                         STATION-SPECIFIC ENDPOINTS
# ==================================================================================

@app.get("/api/station/alerts")
async def get_station_alerts(user: User = Depends(get_current_user), db: Session = Depends(get_db)):
    """Retourne les alertes filtrées par la station de l'utilisateur (lecture seule)."""
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")

    if not user.station_id:
        # Admin/OKI sans station : retourner toutes les alertes
        if user.role <= 1:
            alerts = db.query(DBAlert).order_by(DBAlert.received_at.desc()).limit(50).all()
        else:
            return {"alerts": []}
    else:
        alerts = db.query(DBAlert).join(Device).filter(
            Device.station_id == user.station_id
        ).order_by(DBAlert.received_at.desc()).limit(50).all()

    return {"alerts": [_format_alert(a) for a in alerts]}


def get_video_duration(file_path):
    """Extrait la durée d'une vidéo en secondes via ffprobe (Sync)."""
    try:
        cmd = [
            "ffprobe", "-v", "error",
            "-show_entries", "format=duration",
            "-of", "json", file_path
        ]
        result = subprocess.run(  # Sûr: cmd est construit à partir de constantes + chemin validé
            cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            text=True, timeout=5, check=False,
        )
        if result.returncode == 0:
            data = json.loads(result.stdout)
            return float(data.get('format', {}).get('duration', 0))
    except (subprocess.SubprocessError, OSError, json.JSONDecodeError, ValueError) as e:
        print(f"FFPROBE_ERROR: {str(e)} for {file_path}")
    return 0

# ==================================================================================


# Les routes vidéo et playlist ont été déplacées plus bas dans le fichier (vers la ligne 2550)
# pour intégrer le traitement ffmpeg et le formatage des métadonnées attendu par le dashboard.

@app.post("/api/device/{cpu_serial}/fetch-gvl")
async def request_gvl_fetch(cpu_serial: str, user: User = Depends(get_current_user), db: Session = Depends(get_db)):
    """Demande au Raspberry Pi de renvoyer son fichier GVL actuel."""
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")

    device = db.query(Device).filter(Device.cpu_serial == cpu_serial).first()
    if not device:
        raise HTTPException(status_code=404, detail="Device introuvable")

    if cpu_serial not in DEVICE_COMMANDS:
        DEVICE_COMMANDS[cpu_serial] = []

    if not any(c['type'] == 'FETCH_GVL' for c in DEVICE_COMMANDS[cpu_serial]):
        DEVICE_COMMANDS[cpu_serial].append({"type": "FETCH_GVL"})
        log_msg(f"GVL_FETCH_REQUESTED: Command queued for {device.hostname} ({cpu_serial})")
        return {
            "status": "ok",
            "message": "Demande d'importation envoyée à l'appareil."
                       " Elle sera traitée au prochain ping (max 60s).",
        }
    return {"status": "ok", "message": "Une demande est déjà en attente pour cet appareil."}

class GVLImportRequest(BaseModel):
    """Raw GVL file content from device."""
    content: str

def _parse_gvl_content(content, cpu_serial, device_hostname):
    """Parse raw GVL content (JSON or Text) into a dictionary."""
    if not content:
        return None, "Contenu vide reçu", None

    extracted_values = {}

    # Détection du format : JSON (dict ou list)
    if content.startswith('{') or content.startswith('['):
        log_msg(f"GVL_IMPORT: Detected JSON format for {device_hostname}")
        try:
            raw_data = json.loads(content)

            # Transformation en dictionnaire unique si c'est une liste d'objets
            if isinstance(raw_data, list):
                for item in raw_data:
                    if isinstance(item, dict) and 'name' in item:
                        # On supporte le format {"name": "...", "value": "..."}
                        val = item.get('value', '')
                        extracted_values[item['name']] = val
                    elif isinstance(item, dict):
                        # On supporte le format {"VarName": "Value"}
                        extracted_values.update(item)
                return extracted_values, None, raw_data  # Return raw_data for full structure
            return raw_data, None, raw_data

        except json.JSONDecodeError as e:
            return None, f"Erreur format JSON : {e}", None
    else:
        log_msg(f"GVL_IMPORT: Detected CODESYS (Text) format for {device_hostname}")
        # Traitement format texte CODESYS (TriGVL)
        temp_filename = f"temp_gvl_{cpu_serial}.txt"
        try:
            with open(temp_filename, "w", encoding="utf-8") as f:
                f.write(content)

            parsed_vars = parse_gvl_file(temp_filename)
            if not parsed_vars:
                return None, "Fichier GVL vide ou non parsable", None

            extracted_values = {v['name']: v['value'] for v in parsed_vars}
            return extracted_values, None, parsed_vars # parsed_vars is list of dicts
        finally:
            if os.path.exists(temp_filename):
                os.remove(temp_filename)

@app.post("/api/device/{cpu_serial}/gvl-import")
async def import_gvl_from_device(cpu_serial: str, req: GVLImportRequest, db: Session = Depends(get_db)):
    """Reçoit le contenu brut (Texte ou JSON) du fichier GVL du Pi et l'importe."""
    log_msg(f"GVL_IMPORT_START: Request from Serial={cpu_serial}")

    device = db.query(Device).filter(Device.cpu_serial == cpu_serial).first()
    if not device:
        log_msg(f"!! GVL_IMPORT_ERROR: Device {cpu_serial} introuvable en base")
        raise HTTPException(status_code=404, detail="Device introuvable")

    content = req.content.strip() if req.content else ""
    log_msg(f"GVL_IMPORT: Received {len(content)} bytes for {device.hostname}")

    extracted_values, error_msg, raw_data_or_list = _parse_gvl_content(content, cpu_serial, device.hostname)

    if error_msg:
        log_msg(f"!! GVL_IMPORT_ERROR: {error_msg}")
        return {"status": "error", "message": error_msg}

    # Write to file
    gvl_path = get_gvl_file_path(device, db)

    # Prepare data for writing
    # If raw_data_or_list was already a clean structure (e.g. from JSON list import), use it?
    # Actually, we want to normalize it to our internal JSON format.
    # Our format is: list of objects.

    if isinstance(raw_data_or_list, list) and len(raw_data_or_list) > 0 and 'name' in raw_data_or_list[0]:
         # It's already in the good format
        # It's already in the good format
        file_data = raw_data_or_list
    else:
        # It's a dict (from text import or flat json), convert to list
        file_data = [
            {
                "name": k, "type": "BOOL", "value": v, "comment": "",
                "permissions": {
                    "read": True, "read_level": 0,
                    "write": False, "write_level": 10,
                },
            }
            for k, v in extracted_values.items()
        ]

    write_gvl_file(gvl_path, file_data)

    var_count = len(extracted_values)
    log_msg(f"GVL_IMPORT: Imported {var_count} vars from {device.hostname} ({cpu_serial}) -> {gvl_path}")
    return {"status": "ok", "message": f"Importation réussie : {var_count} variables.", "gvl_path": gvl_path}

@app.get("/api/device/{cpu_serial}/command-status")
async def get_command_status(cpu_serial: str, user: User = Depends(get_current_user), db: Session = Depends(get_db)):
    """Vérifie s'il y a des commandes en attente pour cet appareil (GVL + Maintenance)."""
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")

    # 1. GVL commands (en mémoire)
    gvl_commands = DEVICE_COMMANDS.get(cpu_serial, [])

    # 2. Maintenance commands (DB)
    maint_commands = db.query(MaintenanceCommand).filter(
        MaintenanceCommand.cpu_serial == cpu_serial,
        MaintenanceCommand.status == "pending"
    ).all()

    all_command_types = []
    for c in gvl_commands:
        all_command_types.append(c.get('type', 'GVL_CMD'))
    for c in maint_commands:
        all_command_types.append(c.command)

    return {
        "cpu_serial": cpu_serial,
        "pending_count": len(all_command_types),
        "commands": all_command_types
    }

class IgnoreAlertRequest(BaseModel):
    """Requête pour ignorer une alerte de sécurité."""
    alert_id: str

@app.post("/api/ignore-alert")
async def ignore_alert(req: IgnoreAlertRequest, user: User = Depends(get_current_user)):
    """Mark a security alert as ignored (persistent dismissal)."""
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")

    ignored = load_ignored_alerts()
    ignored.add(req.alert_id)

    if save_ignored_alerts(ignored):
        return {"status": "ok", "message": "Alerte ignorée"}

    raise HTTPException(status_code=500, detail="Erreur lors de la sauvegarde")

def open_dashboard(url):
    """Ouvre le dashboard dans le navigateur par défaut."""
    try:
        print("[DASHBOARD] Ouverture automatique du navigateur")
        webbrowser.open(url)
    except OSError as e:
        print(f"[DASHBOARD] Impossible d'ouvrir le navigateur: {e}")

# ==================================================================================
#                                 ROUTES ADMIN
# ==================================================================================

@app.post("/api/reset-database")
async def reset_database(request: Request, _admin=Depends(verify_admin)):
    """DANGER: Vide la base de données et remet les données mock. Requiert authentification admin."""
    # Log sécurité AVANT l'action
    log_security_event("DATABASE_RESET", f"Reset demandé par {_admin.username}", request.client.host)

    # 1. Drop & Recreate
    Base.metadata.drop_all(bind=engine)
    Base.metadata.create_all(bind=engine)

    # 2. Reseed
    ensure_mock_data()

    log_msg("DATABASE RESET REQUESTED & COMPLETED")
    return {"status": "ok", "message": "Base de données réinitialisée avec succès."}

class AdoptionRequest(BaseModel):
    """Requête d'association d'un appareil à une station."""
    cpu_serial: str
    station_id: int
    track_id: Optional[str] = None

@app.post("/api/adopt-device")
async def adopt_device(req: AdoptionRequest, user: User = Depends(get_current_user), db: Session = Depends(get_db)):
    """Associe un Raspberry Pi (CPU Serial) à une Station (ID)."""
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")

    # Vérif Device
    device = db.query(Device).filter(Device.cpu_serial == req.cpu_serial).first()
    if not device:
        raise HTTPException(status_code=404, detail="Device introuvable")

    # Vérif Station
    station = db.query(Station).filter(Station.station_id == req.station_id).first()
    if not station:
        raise HTTPException(status_code=404, detail="Station introuvable")

    # Update
    device.station_id = station.station_id
    if req.track_id:
        device.track_id = str(req.track_id)
    db.commit()

    log_msg(f"ADOPTION: Device {device.hostname} ({req.cpu_serial}) moved to {station.name}")
    return {"status": "ok", "message": f"Appareil associé à {station.name}"}

class DeleteKeyRequest(BaseModel):
    """Requête de suppression d'une clé API."""
    cpu_serial: str

class DeleteDeviceRequest(BaseModel):
    """Requête de suppression d'un appareil."""
    cpu_serial: str

@app.post("/api/delete-key")
async def delete_api_key(req: DeleteKeyRequest, user: User = Depends(get_current_user), db: Session = Depends(get_db)):
    """Supprime la clé API d'un appareil (par CPU Serial) pour permettre une ré-inscription."""
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")

    device = db.query(Device).filter(Device.cpu_serial == req.cpu_serial).first()
    if not device or not device.api_key_hash:
        raise HTTPException(status_code=404, detail=f"Clé pour '{req.cpu_serial}' introuvable")

    device.api_key_hash = None
    db.commit()
    log_msg(f"KEY_DELETED: Clé API supprimée pour {req.cpu_serial}")
    return {
        "status": "ok",
        "message": f"Clé API supprimée pour '{req.cpu_serial}'."
    }

@app.post("/api/delete-device")
async def delete_device(
    req: DeleteDeviceRequest,
    user: User = Depends(get_current_user),
    db: Session = Depends(get_db),
):
    """Supprime définitivement un appareil et ses alertes de la base de données."""
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")

    device = db.query(Device).filter(Device.cpu_serial == req.cpu_serial).first()
    if not device:
        raise HTTPException(status_code=404, detail=f"Appareil '{req.cpu_serial}' introuvable")

    hostname = device.hostname
    db.delete(device)
    db.commit()
    log_msg(f"DEVICE_DELETED: Appareil {hostname} ({req.cpu_serial}) supprimé")
    return {
        "status": "ok",
        "message": f"Appareil '{hostname}' supprimé avec succès."
    }

class LinkStationRequest(BaseModel):
    """Modèle pour lier une station à une entreprise."""
    station_id: int
    company_id: int

@app.post("/api/link-station-company")
async def link_station_company(
    link_req: LinkStationRequest,
    user: User = Depends(get_current_user),
    db_session: Session = Depends(get_db)
):
    """
    Endpoint pour lier une Station à une Entreprise.
    """
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")

    try:
        station = db_session.query(Station).filter(Station.station_id == link_req.station_id).first()
        if not station:
            raise HTTPException(status_code=404, detail="Station not found")

        company = db_session.query(Company).filter(Company.company_id == link_req.company_id).first()
        if not company:
            raise HTTPException(status_code=404, detail="Company not found")

        # Update link
        station.company_id = company.company_id
        db_session.commit()

        print(f"[ADMIN] Station '{station.name}' linked to Company '{company.name}'")
        return {"status": "ok", "message": f"Station {station.name} liée à l'entreprise {company.name}"}

    except HTTPException:
        raise
    except Exception as e:
        print(f"Error linking station: {e}")
        db_session.rollback()
        raise HTTPException(status_code=500, detail=str(e)) from e


@app.post("/api/alert/{alert_id}/status")
async def update_alert_status(
    alert_id: int,
    req: dict, # {"status": "New" or "Traité" or "Custom Comment"}
    user: User = Depends(get_current_user),
    db: Session = Depends(get_db)
):
    """Mise à jour du statut d'une alerte."""
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")

    alert = db.query(DBAlert).filter(DBAlert.id == alert_id).first()
    if not alert:
        raise HTTPException(status_code=404, detail="Alerte introuvable")

    new_status = req.get("status")
    if not new_status:
        raise HTTPException(status_code=400, detail="Statut manquant")

    alert.status = new_status
    db.commit()
    log_msg(f"ALERT_STATUS_UPDATE: Alert {alert_id} set to '{new_status}'")

# ==================================================================================
#                                 MAINTENANCE API
# ==================================================================================

@app.get("/api/maintenance/{cpu_serial}/files")
async def list_maintenance_files(
    cpu_serial: str,
    path: str = "", # Optional subpath
    user: Optional[User] = Depends(get_current_user),
    api_key_valid: Optional[Device] = Depends(verify_api_key_optional),
    db: Session = Depends(get_db)
):
    """Liste les fichiers dans le dossier {config} de l'appareil (supporte les sous-dossiers)."""
    # 1. Autoriser soit le Dashboard (user), soit l'Appareil (api_key)
    if not user and not api_key_valid:
        raise HTTPException(status_code=401, detail="Unauthorized")

    # 2. Si c'est l'appareil qui appelle via API Key, il ne peut lister que ses propres fichiers
    if not user and api_key_valid:
        if api_key_valid.cpu_serial != cpu_serial:
            raise HTTPException(status_code=403, detail="Forbidden: You can only list your own files")

    device = db.query(Device).filter(Device.cpu_serial == cpu_serial).first()
    if not device:
        raise HTTPException(status_code=404, detail="Device not found")

    base_Data_dir = get_config_folder_path(device, db)
    # Securité: on s'assure que le path ne permet pas de remonter au dessus du config_dir
    target_dir = os.path.abspath(os.path.join(base_Data_dir, path))
    if not target_dir.startswith(os.path.abspath(base_Data_dir)):
        raise HTTPException(status_code=403, detail="Forbidden path")

    if not os.path.exists(target_dir):
        return []

    files = []
    for item in sorted(os.listdir(target_dir)):
        item_full_path = os.path.join(target_dir, item)
        is_dir = os.path.isdir(item_full_path)
        stat = os.stat(item_full_path)
        files.append({
            "name": item,
            "is_dir": is_dir,
            "size": stat.st_size if not is_dir else 0,
            "mtime": datetime.datetime.fromtimestamp(stat.st_mtime).strftime("%Y-%m-%d %H:%M:%S")
        })
    return files

@app.post("/api/maintenance/{cpu_serial}/upload")
async def upload_maintenance_file(
    cpu_serial: str,
    path: str = Form(""), # Dossier cible optionnel
    file: UploadFile = File(...),
    user: User = Depends(get_current_user),
    db: Session = Depends(get_db)
):
    """Upload d'un fichier dans le dossier {Data} de l'appareil (avec support sous-dossiers)."""
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")

    device = db.query(Device).filter(Device.cpu_serial == cpu_serial).first()
    if not device:
        raise HTTPException(status_code=404, detail="Device not found")

    base_Data_dir = get_config_folder_path(device, db)
    target_dir = os.path.abspath(os.path.join(base_Data_dir, path))
    if not target_dir.startswith(os.path.abspath(base_Data_dir)):
        raise HTTPException(status_code=403, detail="Forbidden path")

    os.makedirs(target_dir, exist_ok=True)

    file_path = os.path.join(target_dir, file.filename)
    try:
        with open(file_path, "wb") as buffer:
            shutil.copyfileobj(file.file, buffer)
        log_msg(f"MAINT_UPLOAD: File {file.filename} uploaded to {path} for {cpu_serial}")

        # Déclenchement de la synchro sur le Pi
        _trigger_maint_sync(cpu_serial, db)

        return {"status": "ok", "filename": file.filename}
    except OSError as e:
        raise HTTPException(status_code=500, detail=str(e)) from e

class MaintCommandRequest(BaseModel):
    """Modèle de requête pour une commande de maintenance."""
    command: str
    args: Optional[dict] = None

@app.post("/api/maintenance/{cpu_serial}/command")
async def enqueue_maintenance_command(
    cpu_serial: str,
    req: MaintCommandRequest,
    user: User = Depends(get_current_user),
    db: Session = Depends(get_db)
):
    """Enregistre une commande de maintenance en file d'attente (DB)."""
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")

    device = db.query(Device).filter(Device.cpu_serial == cpu_serial).first()
    if not device:
        raise HTTPException(status_code=404, detail="Device not found")

    new_cmd = MaintenanceCommand(
        cpu_serial=cpu_serial,
        command=req.command,
        args=json.dumps(req.args) if req.args else None,
        status="pending"
    )
    db.add(new_cmd)
    db.commit()

    # Tentative de push immédiat si une connexion WebSocket "Connexion Directe" est active
    if cpu_serial in ACTIVE_WEBSOCKETS:
        ws = ACTIVE_WEBSOCKETS[cpu_serial]
        try:
            # On envoie la commande sérialisée au format attendu par le client
            cmd_data = {
                "id": new_cmd.id,
                "type": req.command,
                "args": req.args or {}
            }
            # Note: On utilise run_in_threadpool ou un mechanisme async car ws.send_text est bloquant ici
            # Mais FastAPI gère bien l'async dans les routes.
            # asyncio imported at module level
            asyncio.create_task(ws.send_text(json.dumps([cmd_data])))
            new_cmd.status = "sent"
            db.commit()
            log_msg(f"MAINT_CMD: Pushed '{req.command}' to WebSocket for {cpu_serial}")
        except (WebSocketDisconnect, ConnectionError, RuntimeError) as e:
            log_msg(f"MAINT_CMD: WebSocket push failed for {cpu_serial}: {e}")
            # On laisse le status à "pending" pour qu'il soit récupéré par ping

    log_msg(f"MAINT_CMD: Enqueued '{req.command}' for {cpu_serial}")
    return {"status": "ok", "command_id": new_cmd.id}

# Placeholder for broadcast_console_log, assuming it's defined elsewhere or will be added.
async def broadcast_console_log(cpu_serial: str, message: str):
    """Broadcasts a console log message to all admin dashboards watching this serial."""
    # This is a simplified placeholder. In a real app, this would involve
    # managing multiple admin WebSocket connections and sending the message to them.
    print(f"[CONSOLE_LOG][{cpu_serial}] {message}")

@app.websocket("/api/maintenance/{cpu_serial}/ws")
async def maintenance_websocket(websocket: WebSocket, cpu_serial: str, db: Session = Depends(get_db)):
    """
    Endpoint WebSocket pour la maintenance temps réel ('Connexion Directe').
    Authentification par query params: ?api_key=XXX&cpu_serial=XXX
    """
    # 1. Vérification API Key via query params (les headers custom ne sont pas
    #    supportés par tous les clients WebSocket)
    query_params = websocket.query_params
    ws_api_key = query_params.get("api_key")
    ws_cpu_serial = query_params.get("cpu_serial", cpu_serial)

    if not ws_api_key:
        await websocket.close(code=4001, reason="API key required")
        return

    # 2. Vérifier le device et la clé
    device = db.query(Device).filter(Device.cpu_serial == ws_cpu_serial).first()
    if not device:
        print(f"[WS] Device inconnu: {ws_cpu_serial}")
        await websocket.close(code=4000, reason="Unknown device")
        return

    if not device.api_key_hash or not device.api_key_salt:
        await websocket.close(code=4002, reason="Device not registered")
        return

    computed_hash = hash_key(ws_api_key, device.api_key_salt)
    if not secrets.compare_digest(device.api_key_hash, computed_hash):
        log_security_event("WS_Invalid_Key", f"Clé WS invalide pour {ws_cpu_serial}", "WebSocket")
        await websocket.close(code=4003, reason="Invalid API key")
        return

    # 3. Accepter la connexion (après auth)
    await websocket.accept()
    print(f"[WS] Connexion Directe établie pour {cpu_serial} (authentifié)")

    # Register connection
    ACTIVE_WEBSOCKETS[cpu_serial] = websocket

    try:
        while True:
            data = await websocket.receive_text()
            await broadcast_console_log(cpu_serial, data)

    except WebSocketDisconnect:
        print(f"[WS] Déconnexion {cpu_serial}")
    finally:
        if cpu_serial in ACTIVE_WEBSOCKETS:
            del ACTIVE_WEBSOCKETS[cpu_serial]

class TurboModeRequest(BaseModel):
    """Modèle de requête pour la configuration du mode Turbo."""
    duration_minutes: int  # 5 à 60

@app.post("/api/maintenance/{cpu_serial}/open-connection")
async def open_connection(
    cpu_serial: str,
    request: Request,
    duration: int = Body(15, embed=True), # Duration is just passed to client
    user: User = Depends(get_current_user),
    db: Session = Depends(get_db)
):
    """
    Active la 'Connexion Directe' (Websocket Console) sur le client.
    Le serveur ne gère plus l'expiration, c'est le client qui décide quand s'arrêter.
    """
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")

    # 2. Check Device
    device = db.query(Device).filter(Device.cpu_serial == cpu_serial).first()
    if not device:
        raise HTTPException(status_code=404, detail="Device not found")

    # 3. Send Command to Client (via Pending Commands)
    # We use a specific command "open_connection"
    cmd = MaintenanceCommand(
        cpu_serial=cpu_serial,
        command="open_connection",
        args=json.dumps({"duration": duration}),
        status="pending"
    )
    db.add(cmd)
    db.commit()

    # 4. Notify Client (WebSocket Push)
    if cpu_serial in ACTIVE_WEBSOCKETS:
        try:
            await ACTIVE_WEBSOCKETS[cpu_serial].send_text("NEW_COMMAND")
        except (WebSocketDisconnect, ConnectionError, RuntimeError):
            logging.debug("WebSocket notification skipped for %s", cpu_serial)

    log_security_event("Connexion_Directe_Start", f"Activation Console pour {cpu_serial}", request.client.host)
    return {"status": "ok", "message": "Ordre de connexion directe envoyé au client"}

@app.get("/api/maintenance/{cpu_serial}/download/{filename}")
async def download_maintenance_file(
    cpu_serial: str,  # pylint: disable=unused-argument
    filename: str,
    device: Device = Depends(verify_api_key),
    db: Session = Depends(get_db),
):
    """Permet au Pi de télécharger un fichier de config. Authentification API Key requise."""
    # L'objet 'device' est déjà récupéré par verify_api_key
    if not device:
        raise HTTPException(status_code=404, detail="Device not found")

    config_dir = get_config_folder_path(device, db)
    file_path = os.path.join(config_dir, filename)

    if not os.path.exists(file_path):
        raise HTTPException(status_code=404, detail="File not found")

    return FileResponse(path=file_path, filename=filename)

class StationUpdateRequest(BaseModel):
    """Modèle de requête pour la mise à jour d'une station."""
    num_pistes: int

@app.post("/api/station/{station_id}/update")
async def update_station(
    station_id: int,
    req: StationUpdateRequest,
    db: Session = Depends(get_db),
    _user: User = Depends(get_current_user),
):
    """Met à jour les informations d'une station."""
    st = db.query(Station).filter(Station.station_id == station_id).first()
    if not st:
        raise HTTPException(status_code=404, detail="Station non trouvée")

    st.num_pistes = req.num_pistes
    db.commit()
    return {"status": "ok", "num_pistes": st.num_pistes}

@app.delete("/api/maintenance/{cpu_serial}/files/{filename}")
async def delete_maintenance_file(
    cpu_serial: str,
    filename: str,
    path: str = "",
    user: User = Depends(get_current_user),
    db: Session = Depends(get_db)
):
    """Supprime un fichier ou un dossier du dossier config de l'appareil."""
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")

    device = db.query(Device).filter(Device.cpu_serial == cpu_serial).first()
    if not device:
        raise HTTPException(status_code=404, detail="Device not found")

    base_Data_dir = get_config_folder_path(device, db)
    file_path = os.path.abspath(os.path.join(base_Data_dir, path, filename))
    if not file_path.startswith(os.path.abspath(base_Data_dir)):
        raise HTTPException(status_code=403, detail="Forbidden path")

    if not os.path.exists(file_path):
        raise HTTPException(status_code=404, detail="File or directory not found")

    try:
        if os.path.isdir(file_path):
            shutil.rmtree(file_path)
        else:
            os.remove(file_path)
        log_msg(f"MAINT_DELETE: {file_path} deleted for {cpu_serial}")

        # Déclenchement de la synchro sur le Pi
        _trigger_maint_sync(cpu_serial, db)

        return {"status": "ok"}
    except Exception as e:
        raise HTTPException(status_code=500, detail=str(e)) from e

@app.post("/api/maintenance/{cpu_serial}/command/{cmd_id}/result")
async def report_command_result(
    cpu_serial: str,  # pylint: disable=unused-argument
    cmd_id: int,
    request: Request,
    _device: Device = Depends(verify_api_key),
    db: Session = Depends(get_db),
):
    """Reçoit le résultat (stdout/stderr) d'une commande exécutée. Authentification API Key requise."""
    payload = await request.json()
    result_text = payload.get("result", "")
    status = payload.get("status", "success")  # success or failed

    cmd = db.query(MaintenanceCommand).filter(MaintenanceCommand.id == cmd_id).first()
    if not cmd:
        raise HTTPException(status_code=404, detail="Command not found")

    cmd.result = result_text
    cmd.status = status
    cmd.executed_at = datetime.datetime.now()
    db.commit()
    log_msg(f"MAINT: Result received for CMD {cmd_id}")

    return {"status": "ok"}

@app.get("/api/maintenance/command/{cmd_id}")
async def get_single_command_status(
    cmd_id: int,
    user: User = Depends(get_current_user),
    db: Session = Depends(get_db)
):
    """Permet au dashboard de poller l'état d'une commande."""
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")

    cmd = db.query(MaintenanceCommand).filter(MaintenanceCommand.id == cmd_id).first()
    if not cmd:
        raise HTTPException(status_code=404, detail="Command not found")

    return {
        "id": cmd.id,
        "command": cmd.command,
        "status": cmd.status,
        "result": cmd.result,
        "executed_at": cmd.executed_at,
        "created_at": cmd.created_at
    }

@app.get("/api/maintenance/{cpu_serial}/history")
async def get_command_history(
    cpu_serial: str,
    limit: int = 50,
    _user: User = Depends(get_current_user),
    db: Session = Depends(get_db)
):
    """Récupère l'historique des commandes pour un device."""
    device = db.query(Device).filter(Device.cpu_serial == cpu_serial).first()
    if not device:
        raise HTTPException(status_code=404, detail="Device not found")

    cmds = db.query(MaintenanceCommand)\
        .filter(MaintenanceCommand.cpu_serial == device.cpu_serial)\
        .order_by(MaintenanceCommand.created_at.desc())\
        .limit(limit)\
        .all()

    return [
        {
            "id": c.id,
            "command": c.command,
            "status": c.status,
            "result": c.result,
            "executed_at": c.executed_at,
            "created_at": c.created_at
        }
        for c in cmds
    ]





@app.post("/api/maintenance/{cpu_serial}/sync-upload")
async def sync_upload_from_pi(
    cpu_serial: str,
    file: UploadFile = File(...),
    device: Device = Depends(verify_api_key),
    db: Session = Depends(get_db)
):
    """Reçoit un ZIP du Pi contenant /media/pi/Data et l'extrait dans le dossier config.
    Authentification API Key requise. Protection Path Traversal sur le ZIP."""
    # L'objet 'device' est déjà récupéré par verify_api_key
    if not device:
        raise HTTPException(status_code=404, detail="Device not found")

    base_path = get_device_storage_base_path(device, db)
    config_dir = os.path.join(base_path, "config")
    os.makedirs(config_dir, exist_ok=True)

    try:
        content = await file.read()
        with zipfile.ZipFile(io.BytesIO(content)) as z:
            # Protection Zip Slip : vérifier chaque chemin avant extraction
            abs_config_dir = os.path.abspath(config_dir)
            for member in z.namelist():
                target_path = os.path.abspath(os.path.join(config_dir, member))
                if not target_path.startswith(abs_config_dir):
                    log_security_event("Zip_Slip_Attempt",
                                       f"Path traversal dans ZIP: {member}",
                                       cpu_serial)
                    raise HTTPException(status_code=400,
                                        detail=f"Forbidden path in ZIP: {member}")
            z.extractall(config_dir)

        log_msg(f"MAINT: Synced data from {cpu_serial} to {config_dir}")
        return {"status": "ok", "message": "Sync successful"}
    except zipfile.BadZipFile:
        log_msg("MAINT: Bad Zip File received")
        raise HTTPException(status_code=400, detail="Invalid Zip File") from None
    except HTTPException:
        raise
    except Exception as e:
        log_msg(f"MAINT: Sync error {e}")
        raise HTTPException(status_code=500, detail=str(e)) from e

@app.get("/api/maintenance/{cpu_serial}/files/{filename}/content")
async def get_maintenance_file_content(
    cpu_serial: str,
    filename: str,
    path: str = "",
    user=Depends(get_current_user),
    db: Session = Depends(get_db)
):
    """Lit le contenu textuel d'un fichier de config (avec support sous-dossiers)."""
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")

    device = db.query(Device).filter(Device.cpu_serial == cpu_serial).first()
    if not device:
        raise HTTPException(status_code=404, detail="Device not found")

    base_Data_dir = get_config_folder_path(device, db)
    file_path = os.path.abspath(os.path.join(base_Data_dir, path, filename))
    if not file_path.startswith(os.path.abspath(base_Data_dir)):
        raise HTTPException(status_code=403, detail="Forbidden path")

    if not os.path.exists(file_path):
        raise HTTPException(status_code=404, detail="File not found")

    try:
        with open(file_path, "r", encoding="utf-8") as f:
            content = f.read()
        return {"content": content}
    except Exception as e:
        raise HTTPException(status_code=500, detail=f"Error reading file: {e}") from e

class FileContentRequest(BaseModel):
    """Modèle pour le contenu d'un fichier de configuration."""
    content: str

@app.post("/api/maintenance/{cpu_serial}/files/{filename}/content")
async def save_maintenance_file_content(
    cpu_serial: str,
    filename: str,
    req: FileContentRequest,
    path: str = "",
    user=Depends(get_current_user),
    db: Session = Depends(get_db)
):
    """Écrit le contenu textuel d'un fichier de config (avec support sous-dossiers)."""
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")

    device = db.query(Device).filter(Device.cpu_serial == cpu_serial).first()
    if not device:
        raise HTTPException(status_code=404, detail="Device not found")

    base_Data_dir = get_config_folder_path(device, db)
    file_path = os.path.abspath(os.path.join(base_Data_dir, path, filename))
    if not file_path.startswith(os.path.abspath(base_Data_dir)):
        raise HTTPException(status_code=403, detail="Forbidden path")

    try:
        os.makedirs(os.path.dirname(file_path), exist_ok=True)
        with open(file_path, "w", encoding="utf-8") as f:
            f.write(req.content)
        log_msg(f"MAINT: Updated file {file_path} for {cpu_serial}")

        # Déclenchement de la synchro sur le Pi
        _trigger_maint_sync(cpu_serial, db)

        return {"status": "ok"}
    except Exception as e:
        raise HTTPException(status_code=500, detail=f"Error saving file: {e}") from e

# ==================================================================================
#                                 SYSTEM UPDATE API
# ==================================================================================

# Dossier racine contenant les versions (Raspberry-Pi/ directement)
# Les versions sont des sous-dossiers de Raspberry-Pi/ contenant un sous-dossier Data/
# Ex: Raspberry-Pi/v1.0.0/Data/API/platform_client.py
_VERSIONS_BASE_DIR = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../Raspberry-Pi"))

# Mapping fichier logique -> chemin relatif dans l'arborescence Data/
_UPDATE_FILE_MAP = {
    "platform_client": os.path.join("API", "platform_client.py"),
    "alert_sender":    os.path.join("API", "platform_client.py"),  # Rétrocompat
    "RunAPIClient":    os.path.join("API", "RunAPIClient.sh"),
    "requirements":    os.path.join("API", "requirements_client.txt"),
    "Visu":            "Visu.py",
    "OKInstall":       os.path.join("9 - Tools", "OKInstall.sh"),
}

class CreateUserRequest(BaseModel):
    """Modèle de requête pour la création d'un utilisateur."""
    username: str
    password: str
    role: int
    description: Optional[str] = None
    company_id: Optional[int] = None
    station_id: Optional[int] = None

class UpdateUserRequest(BaseModel):
    """Modèle de requête pour la mise à jour d'un utilisateur."""
    role: Optional[int] = None
    description: Optional[str] = None
    password: Optional[str] = None
    company_id: Optional[int] = None
    station_id: Optional[int] = None

@app.post("/api/users")
async def create_user(
    req: CreateUserRequest, _request: Request,
    _admin: User = Depends(verify_admin),
    db: Session = Depends(get_db),
):
    """Crée un nouvel utilisateur (Admin uniquement)."""
    # On peut logger l'expéditeur grâce à l'objet 'admin'
    if db.query(User).filter(User.username == req.username).first():
        raise HTTPException(status_code=400, detail="Username already exists")

    salt = secrets.token_urlsafe(16)
    pw_hash = hashlib.sha256((req.password + salt + DASHBOARD_PEPPER).encode()).hexdigest()

    new_user = User(
        username=req.username,
        role=req.role,
        description=req.description,
        company_id=req.company_id,
        station_id=req.station_id,
        salt=salt,
        password_hash=pw_hash
    )
    db.add(new_user)
    db.commit()
    return {"status": "ok", "id": new_user.id}

@app.put("/api/users/{user_id}")
async def update_user(
    user_id: int, req: UpdateUserRequest,
    _admin: User = Depends(verify_admin),
    db: Session = Depends(get_db),
):
    """Modifie un utilisateur (Admin uniquement)."""
    target = db.query(User).filter(User.id == user_id).first()
    if not target:
        raise HTTPException(status_code=404, detail="User not found")

    if req.role is not None:
        target.role = req.role
    if req.description is not None:
        target.description = req.description
    if req.company_id is not None:
        target.company_id = req.company_id
    if req.station_id is not None:
        target.station_id = req.station_id

    if req.password:
        target.salt = secrets.token_urlsafe(16)
        target.password_hash = hashlib.sha256((req.password + target.salt + DASHBOARD_PEPPER).encode()).hexdigest()

    db.commit()
    return {"status": "ok"}

@app.get("/api/device/{cpu_serial}/videos")
async def list_device_videos(
    cpu_serial: str,
    user: User = Depends(get_current_user),
    db: Session = Depends(get_db)
):
    """Liste les vidéos pour un appareil spécifique."""
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")
    device = db.query(Device).filter(Device.cpu_serial == cpu_serial).first()
    if not device:
        raise HTTPException(status_code=404, detail="Device not found")

    base = get_device_storage_base_path(device, db)
    video_dir = os.path.join(base, "video")
    if not os.path.exists(video_dir):
        return []

    videos = []
    for f in sorted(os.listdir(video_dir)):
        if f.lower().endswith(('.mp4', '.avi', '.mov', '.mkv', '.wmv')):
            file_path = os.path.join(video_dir, f)
            stat = os.stat(file_path)
            # Offload blocking call
            duration = await run_in_threadpool(get_video_duration, file_path)
            videos.append({
                "name": f,
                "size": stat.st_size,
                "duration": duration,
                "mtime": datetime.datetime.fromtimestamp(stat.st_mtime).strftime("%Y-%m-%d %H:%M:%S")
            })
    return {"videos": videos}

def _resize_video_ffmpeg(input_path: str):
    """
    Force le redimensionnement d'une vidéo en 1024x768 avec bandes noires (letterbox).
    Nécessite ffmpeg installé sur le système.
    """
    output_path = input_path + ".tmp.mp4"
    try:
        # Commande ffmpeg pour scale en 1024x768 avec padding noir pour garder le ratio
        # force_original_aspect_ratio=decrease évite l'étirement
        # pad=1024:768:(ow-iw)/2:(oh-ih)/2 centre la vidéo
        cmd = [
            "ffmpeg", "-y", "-i", input_path,
            "-vf", "scale=1024:768:force_original_aspect_ratio=decrease,pad=1024:768:(ow-iw)/2:(oh-ih)/2",
            "-c:v", "libx264", "-crf", "23", "-preset", "medium", "-c:a", "aac", "-b:a", "128k",
            output_path
        ]
        # Sûr: cmd construit à partir de constantes + chemin validé
        subprocess.run(cmd, capture_output=True, text=True, check=True)
        # Si succès, on remplace l'original
        os.replace(output_path, input_path)
        return True
    except (subprocess.SubprocessError, OSError) as e:
        print(f"!! Erreur FFMPEG resize: {e}")
        if os.path.exists(output_path):
            os.remove(output_path)
        return False

@app.post("/api/device/{cpu_serial}/video")
async def upload_device_video(
    cpu_serial: str,
    file: UploadFile = File(...),
    user: User = Depends(get_current_user),
    db: Session = Depends(get_db)
):
    """Upload une vidéo pour un appareil spécifique et la redimensionne en 1024x768."""
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")
    device = db.query(Device).filter(Device.cpu_serial == cpu_serial).first()
    if not device:
        raise HTTPException(status_code=404, detail="Device not found")

    base = get_device_storage_base_path(device, db)
    video_dir = os.path.join(base, "video")
    os.makedirs(video_dir, exist_ok=True)

    safe_filename = re.sub(r'[^\w\.-]', '_', file.filename)
    file_path = os.path.join(video_dir, safe_filename)

    with open(file_path, "wb") as buffer:
        shutil.copyfileobj(file.file, buffer)

    # Post-traitement: Resize 1024x768 (Offloaded to background thread)
    await run_in_threadpool(_resize_video_ffmpeg, file_path)

    return {"status": "ok", "filename": safe_filename}

@app.delete("/api/device/{cpu_serial}/video")
async def delete_device_video(
    cpu_serial: str,
    filename: str = Query(...),
    user: User = Depends(get_current_user),
    db: Session = Depends(get_db)
):
    """Supprime une vidéo d'un appareil."""
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")
    device = db.query(Device).filter(Device.cpu_serial == cpu_serial).first()
    if not device:
        raise HTTPException(status_code=404, detail="Device not found")

    base = get_device_storage_base_path(device, db)
    video_dir = os.path.join(base, "video")
    file_path = os.path.abspath(os.path.join(video_dir, filename))

    if not file_path.startswith(os.path.abspath(video_dir)):
        raise HTTPException(status_code=403, detail="Forbidden path")

    if os.path.exists(file_path):
        os.remove(file_path)
        return {"status": "ok"}
    raise HTTPException(status_code=404, detail="File not found")

@app.get("/api/device/{cpu_serial}/playlist")
async def get_device_playlist(
    cpu_serial: str,
    user: User = Depends(get_current_user),
    db: Session = Depends(get_db)
):
    """Récupère la playlist ordonnée pour un appareil."""
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")
    device = db.query(Device).filter(Device.cpu_serial == cpu_serial).first()
    if not device:
        raise HTTPException(status_code=404, detail="Device not found")

    base = get_device_storage_base_path(device, db)
    playlist_path = os.path.join(base, "video", "playlist.json")

    if os.path.exists(playlist_path):
        try:
            with open(playlist_path, "r", encoding="utf-8") as f:
                return json.load(f)
        except (json.JSONDecodeError, OSError):
            return {"playlist": []}
    return {"playlist": []}

@app.post("/api/device/{cpu_serial}/playlist")
async def save_device_playlist(
    cpu_serial: str,
    req: dict = Body(...),
    user: User = Depends(get_current_user),
    db: Session = Depends(get_db)
):
    """Enregistre la playlist ordonnée."""
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")
    device = db.query(Device).filter(Device.cpu_serial == cpu_serial).first()
    if not device:
        raise HTTPException(status_code=404, detail="Device not found")

    base = get_device_storage_base_path(device, db)
    video_dir = os.path.join(base, "video")
    os.makedirs(video_dir, exist_ok=True)
    playlist_path = os.path.join(video_dir, "playlist.json")

    with open(playlist_path, "w", encoding="utf-8") as f:
        json.dump(req, f, indent=4, ensure_ascii=False)

    # Déclenchement de la synchro sur le Pi
    _trigger_maint_sync(cpu_serial, db)

    return {"status": "ok", "message": "Playlist enregistrée"}

@app.get("/api/device/{cpu_serial}/video/{filename}")
async def get_device_video(
    cpu_serial: str,
    filename: str,
    user: User = Depends(get_current_user),
    db: Session = Depends(get_db)
):
    """Sert un fichier vidéo pour un appareil."""
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")
    device = db.query(Device).filter(Device.cpu_serial == cpu_serial).first()
    if not device:
        raise HTTPException(status_code=404, detail="Device not found")

    base = get_device_storage_base_path(device, db)
    video_dir = os.path.join(base, "video")
    file_path = os.path.abspath(os.path.join(video_dir, filename))

    if not file_path.startswith(os.path.abspath(video_dir)):
        raise HTTPException(status_code=403, detail="Forbidden path")

    if not os.path.exists(file_path):
        raise HTTPException(status_code=404, detail="File not found")

    return FileResponse(file_path)

@app.delete("/api/users/{user_id}")
async def delete_user(user_id: int, admin: User = Depends(verify_admin), db: Session = Depends(get_db)):
    """Supprime un utilisateur (Admin uniquement)."""
    target = db.query(User).filter(User.id == user_id).first()
    if not target:
        raise HTTPException(status_code=404, detail="User not found")

    if target.username == "admin":
        raise HTTPException(status_code=400, detail="Cannot delete main admin")

    db.delete(target)
    db.commit()
    log_msg(f"USER_DELETED: User '{target.username}' (id={user_id}) deleted by {admin.username}")
    return {"status": "ok", "message": f"Utilisateur '{target.username}' supprimé"}

@app.post("/api/users/impersonate/{username}")
async def impersonate_user(
    username: str, response: Response,
    _admin: User = Depends(verify_admin),
    db: Session = Depends(get_db),
):
    """Permet à un Admin de se connecter en tant qu'un autre utilisateur."""
    # Vérification de l'utilisateur cible
    target = db.query(User).filter(User.username == username).first()
    if not target:
        raise HTTPException(status_code=404, detail="Target user not found")

    # Création d'une nouvelle session pour l'utilisateur cible
    session_id = secrets.token_urlsafe(32)
    expires_at = time.time() + (8 * 3600)
    ACTIVE_SESSIONS[session_id] = {
        "username": target.username,
        "role": target.role,
        "expires_at": expires_at
    }

    response.set_cookie(
        key=SESSION_COOKIE_NAME,
        value=session_id,
        httponly=True,
        samesite="lax",
        secure=True,
        max_age=8 * 3600
    )

    return {"status": "ok", "target": target.username, "role": target.role}

@app.get("/api/users")
async def get_users_list(
    _admin: User = Depends(verify_admin),
    db: Session = Depends(get_db),
):
    """API pour lister les utilisateurs du système (Phase 6)."""
    # verify_admin garantit déjà qu'on est admin

    users = db.query(User).all()
    result = []
    for u in users:
        # Définition des droits basée sur le rôle (Phase 7: Mapping Entiers)
        rights = "Inconnu"
        role_label = str(u.role)
        if u.role == 0:
            role_label = "Admin"
            rights = "Accès total (Adoption, GVL, Updater Système)"
        elif u.role == 1:
            role_label = "OKI"
            rights = "Accès technique (Adoption, GVL, Commandes)"
        elif u.role == 2:
            role_label = "Entreprise"
            rights = "Vue globale client (Statuts, Alertes, certaines GVL lecture/ecriture)"
        elif u.role == 3:
            role_label = "Station"
            rights = "Vue site unique (Statuts site dédié)"

        result.append({
            "id": u.id,
            "username": u.username,
            "role": u.role,          # Valeur entière (0-3)
            "role_label": role_label, # Libellé pour l'affichage simple
            "description": u.description or "-",
            "company_id": u.company_id,
            "station_id": u.station_id,
            "rights": rights,
            "last_login": u.last_login.strftime("%Y-%m-%d %H:%M:%S") if u.last_login else "-"
        })
    return result

@app.get("/api/system/versions")
async def list_system_versions(user: User = Depends(get_current_user)):
    """Retourne la liste des versions disponibles.
    Scanne Raspberry-Pi/ pour les dossiers contenant un sous-dossier Data/.
    Le dossier Data/ lui-même correspond à la version 'dev'.
    Filtre pour ne garder que 'dev' et les dossiers de type v0.0.0 (regex).
    """
    if not user:
        raise HTTPException(status_code=401, detail="Unauthorized")

    # Pattern: commence par 'v', suivi de chiffres et points (ex: v1.0, v1.2.3, v2.0-beta)
    version_pattern = re.compile(r'^v\d+(\.\d+)*(-.*)?$')

    versions = ["dev"]  # "dev" = Raspberry-Pi/Data/ (dossier source courant)

    if os.path.isdir(_VERSIONS_BASE_DIR):
        for entry in sorted(os.listdir(_VERSIONS_BASE_DIR)):
            if entry == "Data":
                continue  # Data/ est le dossier dev, déjà listé

            # Filtre regex pour les versions
            if not version_pattern.match(entry):
                continue

            full_path = os.path.join(_VERSIONS_BASE_DIR, entry)
            data_path = os.path.join(full_path, "Data")
            if os.path.isdir(full_path) and os.path.isdir(data_path):
                versions.append(entry)

    return {"versions": versions}


@app.get("/api/system/update")
async def get_system_update(
    version: str = Query("dev", description="Version à empaqueter (ex: v1.0.0 ou dev)"),
    serial: Optional[str] = Query(None, description="CPU Serial de l'appareil pour injecter GVL personnalisés"),
    user: User = Depends(get_current_user),
    api_key_valid: Optional[Device] = Depends(verify_api_key_optional),
    db: Session = Depends(get_db)
):
    """
    Sert un ZIP contenant l'intégralité du dossier Data pour la version demandée.
    Injecte les GVL personnalisés de l'appareil si disponibles.
    """
    # Autoriser soit le Dashboard (user), soit l'Appareil (api_key)
    if not user and not api_key_valid:
        raise HTTPException(status_code=401, detail="Unauthorized")

    # Déterminer le serial cible pour l'injection GVL
    target_serial = serial
    if not target_serial and api_key_valid:
        target_serial = api_key_valid.cpu_serial

    custom_gvl_content = None
    if target_serial:
        device = db.query(Device).filter(Device.cpu_serial == target_serial).first()
        if device:
            gvl_path = get_gvl_file_path(device, db)
            if os.path.exists(gvl_path):
                try:
                    with open(gvl_path, "r", encoding="utf-8") as f:
                        custom_gvl_content = f.read()
                    log_msg(f"UPDATE: Injecting custom GVL for {target_serial} into ZIP")
                except OSError as e:
                    log_msg(f"UPDATE ERROR: Could not read custom GVL for {target_serial}: {e}")

    if version == "dev":
        source_dir = os.path.join(_VERSIONS_BASE_DIR, "Data")
    else:
        source_dir = os.path.join(_VERSIONS_BASE_DIR, version, "Data")

    if not os.path.isdir(source_dir):
        raise HTTPException(status_code=404, detail=f"Version '{version}' not found or missing Data/ folder")

    # Création du ZIP en mémoire
    memory_file = io.BytesIO()
    with zipfile.ZipFile(memory_file, 'w', zipfile.ZIP_DEFLATED) as zf:
        # A. On parcourt le code source de base (Data/)
        for root, _, files in os.walk(source_dir):
            for file in files:
                f_path = os.path.join(root, file)
                rel_path = os.path.relpath(f_path, source_dir)
                # On n'injecte PAS le GVL par défaut s'il doit être remplacé plus bas
                if rel_path == "GVL.json" and custom_gvl_content:
                    continue
                zf.write(f_path, rel_path)

        # B. On injecte les données spécifiques au Device (GVL + Vidéos)
        if target_serial:
            device_rec = db.query(Device).filter(Device.cpu_serial == target_serial).first()
            if device_rec:
                dev_base = get_device_storage_base_path(device_rec, db)

                # Injection GVL
                if custom_gvl_content:
                    zf.writestr("GVL.json", custom_gvl_content)

                # Injection Vidéos (si le dossier existe)
                v_dir = os.path.join(dev_base, "video")
                if os.path.isdir(v_dir):
                    for rf, _, f_vids in os.walk(v_dir):
                        for v_file in f_vids:
                            v_path = os.path.join(rf, v_file)
                            v_rel = os.path.relpath(v_path, v_dir)
                            zf.write(v_path, os.path.join("Video", v_rel))
                            log_msg(f"UPDATE: Injecting video {v_file} for {target_serial} into ZIP")

    memory_file.seek(0)
    return StreamingResponse(
        memory_file,
        media_type="application/x-zip-compressed",
        headers={"Content-Disposition": f"attachment; filename=update_{version}.zip"}
    )


if __name__ == "__main__":
    # Tentative d'insertion des données mock au démarrage
    ensure_mock_data()

    # Génération du certificat SSL (OBLIGATOIRE)
    SSL_AVAILABLE = generate_self_signed_cert()

    if not SSL_AVAILABLE:
        print("\n" + "=" * 60)
        print("ERREUR CRITIQUE : IMPOSSIBLE DE GÉNÉRER LE CERTIFICAT SSL !")
        print("=" * 60)
        print("Le serveur REFUSE de démarrer en HTTP clair pour des raisons de sécurité.")
        print("SOLUTIONS :")
        print("1. Installez OpenSSL : https://slproweb.com/products/Win32OpenSSL.html")
        print("2. Ou lancez run_platform_server.bat qui installe OpenSSL automatiquement.")
        print("=" * 60 + "\n")
        import sys
        sys.exit(1)

    # Déterminer l'URL locale
    server_ip = get_local_ip()
    DASHBOARD_URL_FINAL = f"https://{server_ip}:8000/dashboard"
    print("\n" + "=" * 60)
    print(f" ACCÈS DASHBOARD : {DASHBOARD_URL_FINAL}")
    print("=" * 60 + "\n")

    # Ouvrir le navigateur après 2 secondes (le temps que uvicorn démarre)
    Timer(2.0, open_dashboard, args=[DASHBOARD_URL_FINAL]).start()

    # Démarrer la purge automatique des sessions
    purge_expired_sessions()

    LOG_LEVEL = "debug" if DEBUG_MODE else "error"

    try:
        print(f"[SÉCURITÉ] Démarrage en mode HTTPS (port 8000), log_level={LOG_LEVEL}")
        uvicorn.run(
            app,
            host=os.getenv("BIND_HOST", "0.0.0.0"),  # Intentionnel: écoute sur toutes les interfaces pour accès LAN
            port=8000,
            log_level=LOG_LEVEL,
            use_colors=DEBUG_MODE,
            ssl_keyfile=SSL_KEY_FILE,
            ssl_certfile=SSL_CERT_FILE
        )
    except OSError as e:
        if e.errno == 10048:
            print("\n" + "=" * 60)
            print("ERREUR CRITIQUE : LE PORT 8000 EST DÉJÀ OCCUPÉ !")
            print("=" * 60)
            print("Cela signifie qu'une autre instance du serveur tourne déjà.")
            print("SOLUTIONS :")
            print("1. Fermez l'autre fenêtre de commande Python/CMD.")
            print("2. Vérifiez le Gestionnaire des Tâches pour tuer 'python.exe'.")
            print("=" * 60 + "\n")
        else:
            raise e
