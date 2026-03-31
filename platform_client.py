"""
Script de gestion et d'envoi d'alertes depuis CODESYS vers un serveur distant.
Gère la recherche de fichiers, l'envoi HTTPS, et le nettoyage après succès.
"""
# pylint: disable=too-many-lines, logging-fstring-interpolation
import os
import logging
import time
import threading
import glob
import socket
import configparser
import secrets
import json
import zipfile
import io
import shutil
import signal
import ssl
import sys
import tempfile
import traceback
import struct
import subprocess # nosec B404
from datetime import datetime

import requests
import urllib3

# Configuration du Logging
logging.basicConfig(
    level=logging.INFO,
    format='%(asctime)s [%(levelname)s] %(message)s',
    datefmt='%H:%M:%S'
)

# Supprimer les avertissements SSL uniquement pour le TOFU initial
# (sera désactivé une fois le certificat pinné)
urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)

try:
    import psutil
except ImportError:
    # psutil n'est pas installé, on fera sans
    psutil = None

try:
    import winreg
except ImportError:
    winreg = None

try:
    import websocket
except ImportError:
    websocket = None

# Fichier du certificat serveur pinné (TOFU)
CERT_PIN_FILE = os.path.join(
    os.path.dirname(os.path.abspath(__file__)), "server_cert.pem"
)

class AppState:
    """Classe pour stocker l'état global et éviter le mot-clé 'global'."""
    SERVER_IP_ADDRESS = "192.168.100.81"
    SERVER_PORT = 8000
    SERVER_BASE_URL = None
    SSL_VERIFY = False
    SERVER_ALERT_URL = None
    SERVER_PING_URL = None
    SERVER_REGISTER_URL = None
    SERVER_GVL_IMPORT_URL = None
    SERVER_MAINT_FILES_URL = None
    SERVER_MAINT_CMD_URL = None
    SERVER_MAINT_DOWNLOAD_URL = None
    SERVER_MAINT_RESULT_URL = None
    SERVER_MAINT_SYNC_UPLOAD_URL = None
    SERVER_MAINT_UPDATE_URL = None
    SERVER_MAINT_WS_URL = None

    CURRENT_PING_INTERVAL = 60
    LAST_SERVER_STATUS = None
    TURBO_THREAD = None
    TURBO_EXPIRE = 0
    IS_REGISTERED = False
    API_KEY = None
    CURRENT_TRACK_ID = None

    @classmethod
    def reset(cls):
        """Réinitialise l'état global."""
        cls.SERVER_BASE_URL = None
        cls.SSL_VERIFY = False
        cls.LAST_SERVER_STATUS = None

    @classmethod
    def get_server_host(cls):
        """Retourne l'hôte du serveur."""
        return cls.SERVER_IP_ADDRESS

# Ping dynamics
FORCE_PING_EVENT = threading.Event()


def pin_server_certificate(hostname, port):
    """
    TOFU (Trust On First Use) : Télécharge et sauvegarde le
    certificat du serveur en PEM lors de la première connexion.
    Retourne le chemin du fichier certificat sauvegardé.
    """
    try:
        pem_data = ssl.get_server_certificate((hostname, port))
        with open(CERT_PIN_FILE, "w", encoding="utf-8") as f:
            f.write(pem_data)
        if os.name == 'posix':
            os.chmod(CERT_PIN_FILE, 0o600)
        logging.info(f"[TLS] Certificat serveur pinné dans {CERT_PIN_FILE}")
        return CERT_PIN_FILE
    except (ssl.SSLError, OSError, ConnectionRefusedError) as e:
        logging.info(f"[TLS] Erreur pinning certificat : {e}")
        return None


def get_ssl_verify():
    """Retourne le chemin du certificat pinné ou False si non disponible."""
    if os.path.exists(CERT_PIN_FILE):
        return CERT_PIN_FILE
    return False


def detect_server_protocol():
    """
    Détecte automatiquement si le serveur utilise HTTPS.
    Implémente le Certificate Pinning TOFU (Trust On First Use).
    """

    https_url = f"https://{AppState.SERVER_IP_ADDRESS}:{AppState.SERVER_PORT}"

    # Assure que les URLs de base sont définies même si on quitte la fonction tôt
    if AppState.SERVER_BASE_URL is None:
        AppState.SERVER_BASE_URL = https_url
        AppState.SSL_VERIFY = get_ssl_verify()
        _update_urls()

    # 1. Mode VÉRIFICATION : Un certificat est déjà mémorisé
    if os.path.exists(CERT_PIN_FILE):
        try:
            response = requests.get(
                f"{https_url}/ping", timeout=3, verify=CERT_PIN_FILE, headers=get_api_headers()
            )
            if response.status_code == 200:
                AppState.SERVER_BASE_URL = https_url
                AppState.SSL_VERIFY = CERT_PIN_FILE
                _update_urls()
                return "HTTPS"
        except requests.exceptions.SSLError as e:
            # ALERTE DE SÉCURITÉ : Le certificat ne correspond pas ou l'IP a changé
            logging.critical("!!! [ALERTE SÉCURITÉ] Échec SSL avec certificat mémorisé !!!")
            logging.critical(f" -> Détail technique : {e}")
            logging.critical(" -> Action : Aucun re-pinning automatique.")
            logging.critical(" -> Supprimez 'server_cert.pem' manuellement si nécessaire.")
            return "SSL_ERROR"
        except requests.exceptions.RequestException:
            pass
        return "HTTPS_FAILED" # Le serveur ne répond pas ou erreur réseau

    # 2. Mode INITIALISATION (TOFU) : Premier contact, aucun certificat connu
    logging.info("[TLS] Premier contact : Tentative de récupération du certificat (TOFU)...")
    try:
        # verify=False uniquement pour capter le certificat la toute première fois
        response = requests.get(
            f"{https_url}/ping", timeout=3, verify=False, headers=get_api_headers()
        )
        if response.status_code == 200:
            cert_path = pin_server_certificate(AppState.SERVER_IP_ADDRESS, AppState.SERVER_PORT)
            if cert_path:
                AppState.SERVER_BASE_URL = https_url
                AppState.SSL_VERIFY = cert_path
                _update_urls()
                return "HTTPS"
    except requests.exceptions.ConnectTimeout:
        logging.error(f" !!! [ERREUR CONNEXION] Le serveur {https_url} est injoignable (Timeout).")
        logging.error(" -> VÉRIFIEZ : 1. Que le serveur Windows est lancé. 2. Le pare-feu (Port 8000).")
    except requests.exceptions.RequestException as e:
        logging.warning(f" -> Échec du TOFU initial : {e}")

    # Aucun serveur HTTPS trouvé ou erreur
    AppState.SERVER_BASE_URL = https_url
    AppState.SSL_VERIFY = get_ssl_verify()
    _update_urls()
    return "NOT_FOUND"

def _update_urls():
    """Met à jour les URLs après détection du protocole."""

    AppState.SERVER_ALERT_URL = f"{AppState.SERVER_BASE_URL}/alert"
    AppState.SERVER_PING_URL = f"{AppState.SERVER_BASE_URL}/ping"
    AppState.SERVER_REGISTER_URL = f"{AppState.SERVER_BASE_URL}/register"
    AppState.SERVER_GVL_IMPORT_URL = (
        f"{AppState.SERVER_BASE_URL}/api/device/{CURRENT_CPU_SERIAL}/gvl-import"
    )
    AppState.SERVER_MAINT_FILES_URL = (
        f"{AppState.SERVER_BASE_URL}/api/maintenance/{CURRENT_CPU_SERIAL}/files"
    )
    AppState.SERVER_MAINT_CMD_URL = (
        f"{AppState.SERVER_BASE_URL}/api/maintenance/{CURRENT_CPU_SERIAL}/command"
    )
    AppState.SERVER_MAINT_DOWNLOAD_URL = (
        f"{AppState.SERVER_BASE_URL}/api/maintenance/{CURRENT_CPU_SERIAL}/download"
    )
    AppState.SERVER_MAINT_RESULT_URL = (
        f"{AppState.SERVER_BASE_URL}/api/maintenance/{CURRENT_CPU_SERIAL}"
        "/command/{}/result"
    )

    AppState.SERVER_MAINT_SYNC_UPLOAD_URL = (
        f"{AppState.SERVER_BASE_URL}/api/maintenance/{CURRENT_CPU_SERIAL}/sync-upload"
    )
    # Consolidated ZIP endpoint
    AppState.SERVER_MAINT_UPDATE_URL = f"{AppState.SERVER_BASE_URL}/api/system/update"

    ws_protocol = "wss" if AppState.SERVER_BASE_URL.startswith("https") else "ws"
    AppState.SERVER_MAINT_WS_URL = (
        f"{ws_protocol}://{AppState.SERVER_IP_ADDRESS}:{AppState.SERVER_PORT}"
        f"/api/maintenance/{CURRENT_CPU_SERIAL}/ws"
    )

# Dossier où CODESYS écrit les fichiers d'alertes
CODESYS_DIR = "/var/opt/codesys/PlcLogic/Ressources/Alertes"
# Motif des fichiers à traiter (ex: alert(12345).txt)
ALERT_FILE_PATTERN = "alert*.txt"

# Chemins GVL
GVL_OUTPUT_JSON_PATH = "/media/pi/Data/GVL.json"
CODESYS_GVL_PATH = "/var/opt/codesys/PlcLogic/Ressources/GVL.json"

# On vérifie si le dossier de sortie JSON existe, sinon fallback local
dir_json = os.path.dirname(GVL_OUTPUT_JSON_PATH)
if not os.path.exists(dir_json) and not GVL_OUTPUT_JSON_PATH.startswith("./"):
    GVL_OUTPUT_JSON_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "GVL.json")

# ============ SÉCURITÉ - AUTO-ENROLLMENT ============
# Fichier de configuration local (généré par OKInstall.sh)
CONFIG_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "config.ini")

def load_config():
    """Charge la clé API et le Track ID depuis config.ini."""
    config = configparser.ConfigParser()
    if os.path.exists(CONFIG_FILE):
        config.read(CONFIG_FILE)
        api_key = config.get("security", "api_key", fallback=None)
        registered = config.getboolean("security", "registered", fallback=False)
        track_id = config.get("security", "track_id", fallback=None)
        return api_key, registered, track_id
    return None, False, None

def save_config(api_key, registered, track_id=None):
    """Sauvegarde la configuration."""
    config = configparser.ConfigParser()
    config["security"] = {
        "api_key": api_key,
        "registered": str(registered).lower()
    }
    if track_id:
        config["security"]["track_id"] = str(track_id)

    with open(CONFIG_FILE, "w", encoding="utf-8") as f:
        config.write(f)
    # Restreindre les permissions (owner only)
    if os.name == 'posix':
        os.chmod(CONFIG_FILE, 0o600)

def get_cpu_serial():
    """Retrieves Raspberry Pi CPU Serial Number."""
    serial = "0000000000000000"
    try:
        # Linux / Raspberry Pi
        if os.path.exists('/proc/cpuinfo'):
            with open('/proc/cpuinfo', 'r', encoding='utf-8') as f:
                for line in f:
                    if line.startswith('Serial'):
                        serial = line.split(':')[1].strip()
                        return serial
        # Windows (Fallback for testing)
        else:
            try:
                if winreg is not None:
                    with winreg.OpenKey(
                        winreg.HKEY_LOCAL_MACHINE, r"SOFTWARE\Microsoft\Cryptography"
                    ) as key:
                        serial = winreg.QueryValueEx(key, "MachineGuid")[0]
            except OSError as e:
                logging.debug(f"[DEBUG] winreg exception: {e}")
    except OSError as e:
        logging.debug(f"[DEBUG] CPU Serial read exception: {e}")
    return serial

def register_with_server(cpu_serial, api_key, track_id=None):
    """Enregistre cet appareil auprès du serveur par CPU Serial (appel unique)."""
    logging.info("Enregistrement auprès du serveur")
    try:
        payload = {"cpu_serial": cpu_serial, "api_key": api_key}
        if track_id:
            payload["track_id"] = track_id
        response = requests.post(
            AppState.SERVER_REGISTER_URL,
            json=payload,
            timeout=10,
            verify=AppState.SSL_VERIFY
        )
        if response.status_code == 200:
            result = response.json()
            if result.get("status") in ["ok", "already_registered"]:
                logging.info(f"Enregistrement: {result.get('message')}")
                return True
        elif response.status_code == 409:
            # Conflit d'identité (Débute la boucle de la mort sinon)
            detail = response.json().get("detail", "Conflit d'identité")
            logging.info(f"ERREUR CRITIQUE (409): {detail}")
            return "FATAL"

        logging.info(f"Enregistrement échoué: {response.status_code}")
        return False
    except requests.exceptions.RequestException as e:
        logging.info(f"Erreur enregistrement: {e}")
        return False

# Chargement de la configuration au démarrage
# Chargement ou Génération de la clé API
AppState.API_KEY, AppState.IS_REGISTERED, AppState.CURRENT_TRACK_ID = load_config()

# Si pas de clé ou clé placeholder/trop courte, on en génère une propre
if (not AppState.API_KEY or len(str(AppState.API_KEY)) < 32 or
        "MISSING_KEY" in str(AppState.API_KEY)):
    logging.info("[SÉCURITÉ] Création d'une nouvelle clé API sécurisée...")
    AppState.API_KEY = secrets.token_hex(32) # 64 chars hex
    AppState.IS_REGISTERED = False
    save_config(AppState.API_KEY, AppState.IS_REGISTERED, AppState.CURRENT_TRACK_ID)
else:
    logging.info("[SÉCURITÉ] Clé API chargée (déjà existante)")

# --- NETWORK UTILS ---
def get_api_headers():
    """Génère les headers d'authentification dynamiquement."""
    return {
        "X-API-Key": AppState.API_KEY,
        "X-CPU-Serial": CURRENT_CPU_SERIAL
    }

# Headers d'authentification (Legacy global replaced by get_api_headers)
CURRENT_HOSTNAME = socket.gethostname()
CURRENT_CPU_SERIAL = get_cpu_serial()

PING_INTERVAL_SECONDS = 60

# --- HEALTH COLLECTION ---
def get_health_stats():
    """Collecte les statistiques de santé (CPU, RAM, Disque)."""
    stats = {
        "cpu_temp": None,
        "ram_usage": None,
        "disk_usage": None
    }

    # 1. CPU Temp (Raspberry Pi specific)
    try:
        if os.path.exists("/sys/class/thermal/thermal_zone0/temp"):
            with open("/sys/class/thermal/thermal_zone0/temp", "r", encoding="utf-8") as f:
                temp = int(f.read().strip()) / 1000.0
                stats["cpu_temp"] = round(temp, 1)
    except OSError as e:
        logging.warning(f"[WARN] Error reading CPU temp: {e}")

    # 2. RAM & Disk (using psutil if available)
    if psutil:
        try:
            stats["ram_usage"] = psutil.virtual_memory().percent
            stats["disk_usage"] = psutil.disk_usage('/').percent
        except (OSError, getattr(psutil, 'Error', RuntimeError)) as e:
            logging.warning(f"[WARN] Error reading RAM/Disk: {e}")

    return stats
# =====================================================

def get_ip_via_udp():
    """Methode robuste pour trouver l'IP utilisée pour sortir vers internet/LAN"""
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    try:
        # On n'a pas besoin que cette IP soit joignable
        sock.connect(('10.255.255.255', 1))
        ip_address = sock.getsockname()[0]
    except OSError:
        ip_address = '127.0.0.1'
    finally:
        sock.close()
    return ip_address

def get_wan_ip():
    """Récupère l'IP publique via un service externe."""
    try:
        return requests.get('https://api.ipify.org', timeout=3).text
    except requests.RequestException:
        return "Offline"

def handle_ping_response(response):
    """Gère la réponse du serveur reçue lors d'un ping."""
    if response.status_code == 200:
        logging.debug("Ping OK.")

        # Traiter les commandes envoyées par le serveur
        # Pour éviter les erreurs si le JSON est malformé ou absent
        try:
            data = response.json()
            commands = data.get("commands", [])
            if commands:
                handle_commands(commands)
        except json.JSONDecodeError:
            pass

    elif response.status_code == 403:
        logging.error("ERREUR 403: Clé API/Hostname refusé.")
        logging.debug(f"[DEBUG] Clé utilisée : {str(AppState.API_KEY)[:5]} "
            f"(Total: {len(str(AppState.API_KEY))})"
        )
        handle_auth_error()
    else:
        logging.error(f"Ping Erreur: {response.status_code}")
def send_ping(hostname, lan_ip, wan_ip, track_id=None):
    """Tâche de fond pour envoyer un ping régulier avec support Turbo/Force."""
    logging.info(f"Démarrage du Ping (Turbo-ready, Intervalle: {AppState.CURRENT_PING_INTERVAL}s)")

    params = {
        "hostname": hostname, "ip": lan_ip, "wan_ip": wan_ip, "cpu_serial": CURRENT_CPU_SERIAL
    }
    if track_id:
        params["track_id"] = track_id

    logging.info("Boucle de ping en cours...")

    while True:
        try:
            health = get_health_stats()
            ping_params = params.copy()
            ping_params.update({k: v for k, v in health.items() if v is not None})

            response = requests.get(
                AppState.SERVER_PING_URL,
                params=ping_params,
                headers=get_api_headers(),
                timeout=5,
                verify=AppState.SSL_VERIFY
            )
            handle_ping_response(response)
            print(".", end="", flush=True)

        except (requests.exceptions.ConnectTimeout, requests.exceptions.ConnectionError):
            new_status = detect_server_protocol()
            if new_status != AppState.LAST_SERVER_STATUS:
                logging.info(f"Changement d'état: {new_status}")
                AppState.LAST_SERVER_STATUS = new_status
            else:
                logging.debug("Ping network error retry")

        except OSError as e:
            logging.error(f"Ping Exception: {e}")
            traceback.print_exc()

        # Attente interruptible par FORCE_PING_EVENT
        if FORCE_PING_EVENT.wait(timeout=AppState.CURRENT_PING_INTERVAL):
            logging.info("---------- FORCE PING ----------")
            FORCE_PING_EVENT.clear()

def _cmd_fetch_gvl(cmd):
    handle_fetch_gvl()
    report_command_result(cmd.get("id"), "GVL Fetched", "success")

def _cmd_update_gvl(cmd):
    handle_update_gvl(cmd.get("variables", []))
    report_command_result(cmd.get("id"), "GVL Update Triggered", "success")

def _cmd_reboot(cmd):
    report_command_result(cmd.get("id"), "Rebooting", "success")
    handle_reboot()

def _cmd_restart_agent(cmd):
    report_command_result(cmd.get("id"), "Restarting Agent", "success")
    handle_restart_agent()

def _cmd_update_agent(cmd):
    cmd_id = cmd.get("id")
    if is_safe_to_update():
        report_command_result(cmd_id, "Update process started", "success")
        handle_update_agent(cmd_id, cmd.get("args", {}))
    else:
        logging.info(" -> [REJECT] Update denied. Unsafe state.")
        report_command_result(
            cmd_id, "Action denied: Machine in use (Screensaver OFF & App Running)", "failed"
        )

def _cmd_clear_logs(cmd):
    handle_clear_logs()
    report_command_result(cmd.get("id"), "Logs cleared", "success")

# RENOMMÉ (ex _cmd_sync_config) : Réception de données depuis le serveur
def _cmd_new_data_item(cmd):
    cmd_id = cmd.get("id")
    if is_screensaver_active():
        handle_new_data_item()  # Actualise les dossiers config/video
        report_command_result(cmd_id, "Data item Added", "success")
    else:
        logging.warning(f" -> [REJET] new_data_item ID:{cmd_id} refusé : Écran actif.")
        report_command_result(cmd_id, "Action denied: Machine in use", "failed")

# RENOMMÉ (ex _cmd_sync_to_server) : Envoi de sauvegarde vers le serveur
def _cmd_backup_device(cmd):
    cmd_id = cmd.get("id")
    if is_safe_to_update():
        handle_backup_device(cmd_id)
    else:
        logging.warning(f" -> [REJET] backup_device ID:{cmd_id} refusé : État non sécurisé.")
        report_command_result(cmd_id, "Action denied: Machine in use", "failed")

DISPATCH_MAP = {
    "FETCH_GVL": _cmd_fetch_gvl,
    "UPDATE_GVL": _cmd_update_gvl,
    "reboot": _cmd_reboot,
    "restart_agent": _cmd_restart_agent,
    "restart_service": _cmd_restart_agent,
    "update_agent": _cmd_update_agent,
    "set_ping_interval": lambda cmd: handle_set_ping_interval(cmd.get("args", {}), cmd.get("id")),
    "force_ping": lambda cmd: handle_force_ping(cmd.get("id")),
    "clear_logs": _cmd_clear_logs,
    "new_data_item": _cmd_new_data_item,   # RENOMMÉ (ex sync_config)
    "backup_device": _cmd_backup_device,   # RENOMMÉ (ex sync_to_server)
    "custom": lambda cmd: handle_custom_command(cmd.get("args", {}), cmd.get("id")),
    "open_connection": lambda cmd: handle_open_connection(cmd.get("args", {}), cmd.get("id"))
}

def handle_commands(commands):
    """Exécute les commandes reçues du serveur."""
    for cmd in commands:
        cmd_type = cmd.get("type")
        cmd_id = cmd.get("id")
        logging.info(f"\n[{time.strftime('%H:%M:%S')}] Commande reçue : {cmd_type} (ID: {cmd_id})")

        handler = DISPATCH_MAP.get(cmd_type)
        if handler:
            handler(cmd)
        else:
            # LOGGING RENFORCÉ pour les commandes non reconnues
            logging.error(f"!!! [ERREUR] Commande inconnue : '{cmd_type}' (ID: {cmd_id})")
            report_command_result(cmd_id, f"Unknown command type: {cmd_type}", "failed")

def report_command_result(cmd_id, result_text, status="success"):
    """Envoie le résultat d'une commande au serveur."""
    if not cmd_id or not AppState.SERVER_MAINT_RESULT_URL:
        return
    url = AppState.SERVER_MAINT_RESULT_URL.format(cmd_id)
    try:
        logging.info(f" -> Reporting result for CMD {cmd_id}: {status}")
        # Tronquer et nettoyer le texte pour éviter les erreurs 422
        safe_text = str(result_text)[:4096]
        safe_text = safe_text.encode('utf-8', errors='replace').decode('utf-8')
        headers = {**get_api_headers(), "Content-Type": "application/json"}
        resp = requests.post(
            url, json={"result": safe_text, "status": status},
            headers=headers, verify=AppState.SSL_VERIFY, timeout=10
        )
        if resp.status_code != 200:
            logging.warning(f" -> [WARN] Report CMD {cmd_id} failed: HTTP/HTTPS {resp.status_code}")
    except requests.exceptions.RequestException as e:
        logging.info(f"FAILED TO REPORT RESULT: {e}")

# ... (Previous handlers) ...


def safe_extract(zip_ref, target_dir):
    """Extraction ZIP sécurisée contre ZipSlip (Path Traversal)."""
    target_dir = os.path.realpath(target_dir)
    for member in zip_ref.namelist():
        member_path = os.path.realpath(
            os.path.join(target_dir, member)
        )
        if not member_path.startswith(target_dir + os.sep) and member_path != target_dir:
            raise ValueError(
                f"ZipSlip détecté : {member} -> {member_path}"
            )
    zip_ref.extractall(target_dir)


BASE_DATA_DIR = "/media/pi/Data"

def _download_update_zip(version):
    update_zip_path = os.path.join(tempfile.gettempdir(), "update_package.zip")
    url = f"{AppState.SERVER_MAINT_UPDATE_URL}?version={version}"
    logging.info(f" -> Downloading Full Update ZIP (v={version}) from {url}")

    max_update_size = 5 * 1024 * 1024 * 1024  # 5 Go max
    res = requests.get(url, headers=get_api_headers(), verify=AppState.SSL_VERIFY,
                       timeout=(10, 300), stream=True)
    if res.status_code == 200:
        total = 0
        with open(update_zip_path, "wb") as f:
            for chunk in res.iter_content(chunk_size=8192):
                total += len(chunk)
                if total > max_update_size:
                    raise ValueError(f"Update trop volumineux (>{max_update_size} octets)")
                f.write(chunk)
        logging.info(f" -> Downloaded {total} bytes to {update_zip_path}")
        return update_zip_path
    raise RuntimeError(f"Failed to download update ZIP: {res.status_code}")

def _restore_configs(backup_dir):
    configs_to_restore = [
        ("API/config.ini", os.path.join(BASE_DATA_DIR, "API/config.ini")),
        ("version.txt", os.path.join(BASE_DATA_DIR, "version.txt"))
    ]

    for rel_path, target_path in configs_to_restore:
        backup_file = os.path.join(backup_dir, rel_path)
        if os.path.exists(backup_file):
            logging.info(f" -> Restoring {rel_path} from backup")
            os.makedirs(os.path.dirname(target_path), exist_ok=True)
            shutil.copy2(backup_file, target_path)

def _backup_and_extract(base_data_dir, update_zip_path):
    timestamp = datetime.now().strftime("%Y%m%d_%H%M%S")
    backup_dir = f"/media/pi/Data_{timestamp}"
    logging.info(f" -> Creating backup in {backup_dir}")
    os.makedirs(backup_dir, exist_ok=True)

    for item in os.listdir(base_data_dir):
        if item.startswith("Data_"):
            continue
        src = os.path.join(base_data_dir, item)
        dst = os.path.join(backup_dir, item)
        try:
            shutil.move(src, dst)
        except OSError as e:
            logging.warning(f" -> [WARN] Could not move {item} to backup: {e}")

    logging.info(f" -> Extracting ZIP into {base_data_dir}")
    with zipfile.ZipFile(update_zip_path, 'r') as zip_ref:
        safe_extract(zip_ref, BASE_DATA_DIR)

    _restore_configs(backup_dir)

def _build_install_cmd(install_script):
    cmd = f"/usr/bin/sudo /bin/bash '{install_script}' -y --api"
    gvl_path = "/var/opt/codesys/PlcLogic/Ressources/GVL.json"
    if os.path.exists(gvl_path):
        try:
            with open(gvl_path, "r", encoding="utf-8") as gf:
                gvl_data = json.load(gf)
            for var in gvl_data:
                val = str(var.get("value", "")).upper()
                if var.get("name") == "VisuPython" and val == "TRUE":
                    cmd += " --visu"
                    break
        except (OSError, json.JSONDecodeError) as e:
            logging.debug(f" -> [DEBUG] Could not parse GVL JSON: {e}")
    return cmd

def handle_update_agent(cmd_id, args=None):
    """
    Télécharge la mise à jour complète (ZIP), sauvegarde l'existant,
    extrait le nouveau contenu et lance l'installation.
    """
    if args is None:
        args = {}

    if not is_safe_to_update():
        msg = "Update REJECTED: Machine is in use (Unsafe State)"
        logging.info(f" -> {msg}")
        report_command_result(cmd_id, msg, "error")
        return False

    version = args.get("version", "dev")
    logging.info(f" -> Exécution UPDATE AGENT (version={version})")

    if not os.path.exists(BASE_DATA_DIR):
        logging.warning(
            f" -> [WARN] {BASE_DATA_DIR} not found (Dev Mode). Skipping detailed install."
        )
        report_command_result(cmd_id, "Dev Mode: Update skipped", "success")
        return False

    try:
        update_zip_path = _download_update_zip(version)
        _backup_and_extract(BASE_DATA_DIR, update_zip_path)

        report_command_result(cmd_id, f"Update v={version} extracted & Installer ready.", "success")
        logging.info(" -> Server notified. Launching OKInstall")

        install_script = os.path.join(BASE_DATA_DIR, "9 - Tools/OKInstall.sh")
        if os.path.exists(install_script):
            os.chmod(install_script, 0o700)

            cmd = _build_install_cmd(install_script)

            logging.info(f" -> Running: {cmd}")
            term_arg = (
                f"export DISPLAY=:0; /usr/bin/lxterminal -t 'OKInstall' "
                f"--geometry=120x40 -e \"{cmd}\""
            )
            try:
                with subprocess.Popen( # nosec B603
                    ["/bin/su", "pi", "-c", term_arg],
                    shell=False,
                    start_new_session=True
                ):
                    pass
            except OSError as ex:
                logging.error(f" -> [ERREUR] Impossible de lancer OKInstall: {ex}")
        else:
            logging.warning(f" -> [WARN] Script install introuvable: {install_script}")

        # 7. Kill Self
        def _kill_soon():
            time.sleep(5)
            logging.info(" -> Killing self for update...")
            os._exit(0)

        threading.Thread(target=_kill_soon, daemon=True).start()

    except (RuntimeError, ValueError) as e:
        logging.error(f" -> [ERREUR] Update failed: {e}")
        traceback.print_exc()
        report_command_result(cmd_id, f"Update failed: {e}", "failed")
    return False

def handle_fetch_gvl():
    """Lit le fichier GVL (JSON) et l'envoie au serveur."""
    source_path = GVL_OUTPUT_JSON_PATH
    logging.debug(f" -> [DEBUG] Source GVL sélectionnée : {source_path}")

    if not os.path.exists(source_path):
        logging.error(f" [ERREUR] Aucune source GVL trouvée ({source_path})")
        return False

    try:
        content = ""
        try:
            with open(source_path, "r", encoding="utf-8") as f:
                content = f.read()
        except UnicodeDecodeError:
            logging.warning(" -> [WARN] UTF-8 decoding failed. Retrying with Latin-1.")
            with open(source_path, "r", encoding="latin-1") as f:
                content = f.read()

        snippet = content[:200].replace("\n", " ")
        logging.debug(f" -> [DEBUG] Contenu lu ({len(content)} octets).")
        logging.debug(f" -> [DEBUG] Début du contenu : {snippet}")

        logging.debug(f" -> [DEBUG] Envoi vers : {AppState.SERVER_GVL_IMPORT_URL}")
        response = requests.post(
            AppState.SERVER_GVL_IMPORT_URL,
            json={"content": content},
            headers=get_api_headers(),
            timeout=15,
            verify=AppState.SSL_VERIFY
        )

        logging.debug(f" -> [DEBUG] Code Retour Serveur : {response.status_code}")
        if response.status_code == 200:
            logging.debug(f" -> [DEBUG] Réponse : {response.text}")
            logging.info(" -> Importation réussie.")
        else:
            logging.error(f" -> [ERREUR] Importation échouée ({response.status_code})")
            logging.debug(f" -> [DEBUG] Détails : {response.text}")
            return False

    except requests.RequestException as req_ex:
        logging.error(f" [ERREUR] GVL Fetch Exception: {req_ex}")
        return False

    # Copy to Codesys Resources
    try:
        if os.path.exists(os.path.dirname(CODESYS_GVL_PATH)):
            shutil.copy2(GVL_OUTPUT_JSON_PATH, CODESYS_GVL_PATH)
            logging.info(f" -> GVL Copied to {CODESYS_GVL_PATH}")
    except OSError as oe:
        logging.warning(f" -> [WARN] Could not copy GVL to Codesys: {oe}")
        return False

    return True

def _backup_gvl():
    try:
        if os.path.exists(GVL_OUTPUT_JSON_PATH):
            timestamp = time.strftime("%Y%m%d_%H%M%S")
            backup_path = os.path.join(
                os.path.dirname(GVL_OUTPUT_JSON_PATH),
                f"GVL-{timestamp}.old"
            )
            os.rename(GVL_OUTPUT_JSON_PATH, backup_path)
            logging.info(f" -> Ancien GVL sauvegardé : {backup_path}")
            return True
        logging.info(" -> Pas d'ancien GVL.json à sauvegarder (première écriture).")
        return True
    except (PermissionError, OSError) as e:
        logging.error(f" -> [ERREUR] Impossible de sauvegarder le GVL: {e}")
        return False

def _format_gvl_data(variables):
    def_perms = {
        "read": True, "read_level": 0, "write": False, "write_level": 10
    }
    if isinstance(variables, list):
        for item in variables:
            if isinstance(item, dict) and 'permissions' not in item:
                item['permissions'] = def_perms.copy()
        return variables
    if isinstance(variables, dict):
        return [
            {
                "name": name, "type": "BOOL", "value": str(value),
                "comment": "", "permissions": def_perms.copy()
            }
            for name, value in variables.items()
        ]
    return None

def _write_gvl_file(data_to_write):
    try:
        gvl_dir = os.path.dirname(GVL_OUTPUT_JSON_PATH)
        if gvl_dir:
            os.makedirs(gvl_dir, exist_ok=True)
        with open(GVL_OUTPUT_JSON_PATH, "w", encoding="utf-8") as f:
            json.dump(data_to_write, f, indent=4)
        logging.info(f" -> {len(data_to_write)} variables écrites dans le format Liste.")

        if os.path.exists(os.path.dirname(CODESYS_GVL_PATH)):
            shutil.copy2(GVL_OUTPUT_JSON_PATH, CODESYS_GVL_PATH)
            logging.info(f" -> GVL Copied to {CODESYS_GVL_PATH}")
        return True
    except (PermissionError, OSError, TypeError, ValueError) as e:
        logging.error(f" -> [ERREUR] Écriture GVL.json: {e}")
        return False

def _scan_linux_proc(proc_name, kill=False):
    """Fallback function to find (and optionally kill) a process on Linux without subprocess."""
    if os.name != 'posix':
        return False
    found = False
    try:
        for pid in os.listdir('/proc'):
            if pid.isdigit():
                try:
                    with open(os.path.join('/proc', pid, 'cmdline'), 'r', encoding='utf-8') as f:
                        if proc_name in f.read().replace('\0', ' '):
                            found = True
                            if kill:
                                os.kill(int(pid), signal.SIGTERM)
                            else:
                                return True
                except (OSError, UnicodeDecodeError, FileNotFoundError):
                    pass
    except OSError:
        pass
    return found

def _trigger_gvl_restart():
    # 4. Redémarrage des services (Visu + API)
    logging.info(
        " -> [RESTART] Redémarrage des services Visu et API "
        "pour appliquer les changements du GVL"
    )
    try:
        time.sleep(1)
        # Kill Visu (Watchdog will restart it)
        _scan_linux_proc("python3 Visu.py", kill=True)
        # Kill Self (Watchdog will restart us)
        logging.info(" -> Relance service API (Exit)")
        time.sleep(1)
        sys.stdout.flush()
        sys.stderr.flush()
        os._exit(0)
    except OSError as e:
        logging.error(f" -> [ERREUR] Restart échoué: {e}")

def handle_update_gvl(variables):
    """Écrit la liste complète de variables dans GVL.json et redémarre le Pi."""
    if not variables:
        logging.warning(" -> [WARN] handle_update_gvl appelé sans variables. Ignoré.")
        return

    logging.info(f" -> Écriture de {len(variables)} variables dans {GVL_OUTPUT_JSON_PATH}")
    if not _backup_gvl():
        return

    data_to_write = _format_gvl_data(variables)
    if data_to_write is None:
        return

    if _write_gvl_file(data_to_write):
        _trigger_gvl_restart()

def handle_set_ping_interval(args, cmd_id):
    """Change l'intervalle de ping dynamiquement."""
    try:
        new_val = int(args.get("interval", 60))
        if 10 <= new_val <= 3600:
            AppState.CURRENT_PING_INTERVAL = new_val
            logging.info(f" -> Nouvel intervalle de ping : {AppState.CURRENT_PING_INTERVAL}s")
            report_command_result(cmd_id, f"Interval set to {new_val}s", "success")
            FORCE_PING_EVENT.set() # Force un ping maintenant pour valider
        else:
            report_command_result(cmd_id, "Interval out of range (10-3600)", "failed")
    except ValueError as e:
        report_command_result(cmd_id, str(e), "failed")

def handle_force_ping(cmd_id):
    """Force un ping immédiat."""
    logging.info(" -> Forçage du ping immédiat.")
    FORCE_PING_EVENT.set()
    report_command_result(cmd_id, "Force-ping triggered", "success")

# --- MAINTENANCE HANDLERS ---

def handle_reboot():
    """Redémarre le Pi."""
    logging.info(" -> Exécution REBOOT immédiat")
    time.sleep(2)
    if os.name == 'posix':
        subprocess.run(["/usr/bin/sudo", "/sbin/reboot"], check=False) # nosec B603
    else:
        logging.info(" -> [SIMUL] Reboot ignoré.")

def is_screensaver_active():
    """Vérifie si le screensaver est actif via la mémoire partagée."""
    shm_path = os.path.join("/", "dev", "shm", "MySharedMemory")
    try:
        if not os.path.exists(shm_path):
            # On loggue une fois si le fichier est absent pour éviter le spam,
            # mais on le signale si on est en train de debug.
            logging.debug(f" -> [DEBUG] SHM file not found: {shm_path}")
            return False

        with open(shm_path, "rb") as f:
            # On lit le Byte 1 (Offset 1)
            f.seek(1)
            byte_val = f.read(1)
            if not byte_val:
                logging.debug(" -> [DEBUG] SHM Read Failed (Empty file)")
                return False

            # Byte 1: Screensaver Bits (Bit 6 & 7)
            b1 = ord(byte_val)
            is_normal = bool(b1 & 0x40)
            is_night = bool(b1 & 0x80)

            # Byte 2-3: UnitShown (UINT, Little Endian)
            # On lit 2 bytes à partir de l'offset 2
            f.seek(2)
            unit_bytes = f.read(2)
            unit_val = 0
            if len(unit_bytes) == 2:
                unit_val = struct.unpack("<H", unit_bytes)[0]

            # Condition de validité pour mise à jour:
            # Screensaver ACTIF (Nuit ou Normal) ET Pas de programme en cours (Unit == 0)
            is_screensaver = is_normal or is_night
            is_idle = unit_val == 0

            can_update = is_screensaver and is_idle

            if not can_update:
                logging.debug(
                    f" -> [DEBUG] Screensaver condition failed: Screen={is_screensaver} "
                    f"(Norm={is_normal} Night={is_night}) Unit={unit_val} (Idle={is_idle})"
                )

            return can_update
    except (OSError, struct.error) as e:
        logging.warning(f" -> [WARN] Erreur lecture SHM Screensaver: {e}")
        return False

def _check_proc(proc, process_name):
    # Check name
    if process_name.lower() in proc.info['name'].lower():
        return True
    # Check cmdline (pour python script.py)
    cmdline = proc.info.get('cmdline')
    if cmdline:
        for arg in cmdline:
            if process_name.lower() in arg.lower():
                return True
    return False

def is_process_running(process_name):
    """Vérifie si un processus tourne (via psutil ou pgrep)."""
    # 1. Try psutil
    if psutil:
        for proc in psutil.process_iter(['name', 'cmdline']):
            try:
                if _check_proc(proc, process_name):
                    return True
            except (psutil.NoSuchProcess, psutil.AccessDenied, psutil.ZombieProcess):
                pass

    # 2. Fallback to native /proc parsing (Linux only)
    return _scan_linux_proc(process_name, kill=False)

def is_safe_to_update():
    """
    Détermine si on peut lancer une mise à jour sans gêner l'utilisateur.
    Critères (OR):
    1. Screensaver Actif (Machine Idle)
    2. Interface Fermée (Visu.py et Chromium absents) -> Crash ou Maintenance
    3. Codesys Arrêté (Pas de process critique)
    """
    # 1. Screensaver
    if is_screensaver_active():
        return True

    # 2. UI Closed ?
    visu_running = is_process_running("Visu.py")
    chromium_running = is_process_running("chromium-browser") or is_process_running("chromium")
    if not visu_running and not chromium_running:
        logging.info(" -> [UPDATE CHECK] UI seems down (Visu=False, Chrome=False). Update allowed.")
        return True

    # 3. Codesys Closed ?
    # Processus runtime standard: codesyscontrol.bin
    codesys_running = is_process_running("codesyscontrol")
    if not codesys_running:
        logging.info(" -> [UPDATE CHECK] Codesys Runtime seems down. Update allowed.")
        return True

    logging.warning(
        f" -> [UPDATE CHECK] Unsafe: Screen=Active?False, Visu={visu_running}, "
        f"Chrome={chromium_running}, Codesys={codesys_running}"
    )
    return False

def handle_restart_agent(cmd_id=None):
    """Relance le script agent."""
    if not is_safe_to_update() and cmd_id:
        logging.info(" -> [REJECT] Restart Agent denied (Unsafe State)")
        report_command_result(cmd_id, "Action denied: Machine in use", "failed")
        return

    logging.info(" -> Exécution RESTART AGENT")
    time.sleep(1)
    sys.stdout.flush()
    sys.stderr.flush()
    os._exit(0)


# --- CONNEXION DIRECTE (WebSocket) ---
# Expiration managed by Client disconnection or Server order to close?
# Actually, the user said "Client decide quand s'arreter".
# But usually the server sends "open_connection" with a duration.
# We will keep the duration as a safety timeout on the client side.

def handle_open_connection(args, cmd_id):
    """Initialise la 'Connexion Directe' (WebSocket)."""
    duration = int(args.get("duration", 15))
    AppState.TURBO_EXPIRE = time.time() + (duration * 60)

    logging.info(f" -> Ouverture Connexion Directe ({duration} min)")

    if AppState.TURBO_THREAD and AppState.TURBO_THREAD.is_alive():
        logging.debug(" -> [DEBUG] Connexion Directe already active.")
        report_command_result(cmd_id, "Console already active, duration extended", "success")
        return

    report_command_result(cmd_id, f"Console starting for {duration}m", "success")
    AppState.TURBO_THREAD = threading.Thread(target=turbo_ws_loop, daemon=True)
    AppState.TURBO_THREAD.start()

def turbo_ws_loop():
    """Boucle de maintien du WebSocket Connexion Directe."""
    if not websocket:
        logging.info("[CONSOLE] Module websocket non installé.")
        return
    while time.time() < AppState.TURBO_EXPIRE:
        try:
            logging.info(
                f"[{time.strftime('%H:%M:%S')}] Connecting Console WebSocket: "
                f"{AppState.SERVER_MAINT_WS_URL}"
            )
            headers = get_api_headers()
            ws_url = (
                f"{AppState.SERVER_MAINT_WS_URL}?api_key={headers['X-API-Key']}"
                f"&cpu_serial={headers['X-CPU-Serial']}"
            )
            ws = websocket.create_connection(ws_url, timeout=10)

            while time.time() < AppState.TURBO_EXPIRE:
                try:
                    # On attend des messages avec un petit timeout pour checker l'expiration
                    ws.settimeout(5)
                    msg = ws.recv()
                    if msg:
                        logging.info(
                            f"\n[{time.strftime('%H:%M:%S')}] [CONSOLE] Message reçu via WS"
                        )
                        commands = json.loads(msg)
                        handle_commands(commands)
                except websocket.WebSocketTimeoutException:
                    continue
                except websocket.WebSocketException as e:
                    logging.info(f"\n[{time.strftime('%H:%M:%S')}] [CONSOLE] WS Receive Error: {e}")
                    break
            ws.close()
        except websocket.WebSocketException as e:
            logging.error(
                f"[{time.strftime('%H:%M:%S')}] [CONSOLE] WS Connect failed: {e}. "
                "Retrying in 10s"
            )
            time.sleep(10)

    logging.info("Connexion Directe expired.")
    # On ne kill pas tout le process, juste le thread s'arrête.
    # User said "Client decide...". Expire logic remains local safety.


def handle_clear_logs():
    """Supprime les fichiers de logs volumineux ou les fichiers d'alertes envoyées."""
    logging.info(" -> Exécution CLEAR LOGS")
    sent_files = glob.glob(os.path.join(CODESYS_DIR, "*.sent"))
    for f in sent_files:
        try:
            os.remove(f)
        except OSError:
            pass
    logging.info(f" -> {len(sent_files)} fichiers .sent supprimés.")

# RENOMMÉ (ex handle_sync_config)
def handle_new_data_item():
    """
    Télécharge les fichiers de données (Playlist, Vidéos, GVL) depuis le serveur.
    Les fichiers sont conservés tels quels sans tri intelligent.
    """
    logging.info(" -> Exécution NEW DATA ITEM (Sync depuis serveur)")
    try:
        # 1. Lister les fichiers en attente sur le serveur pour ce Pi
        res = requests.get(
            AppState.SERVER_MAINT_FILES_URL,
            headers=get_api_headers(),
            verify=AppState.SSL_VERIFY,
            timeout=10
        )
        if res.status_code != 200:
            logging.error(f" -> [ERREUR] Impossible de lister : {res.status_code}")
            return

        files = res.json()
        
        # 2. Définition du chemin racine local (Data au lieu de Config)
        # Racine cible : /var/opt/codesys/PlcLogic/Data/
        local_data_dir = os.path.join(os.path.dirname(os.path.dirname(CODESYS_DIR)), "Data")
        os.makedirs(local_data_dir, exist_ok=True)

        # 3. Boucle de téléchargement
        for f_info in files:
            filename = os.path.basename(f_info.get('name', ''))
            if not filename or '..' in filename:
                logging.info(f" -> [SECURITY] Nom de fichier rejeté : {f_info.get('name')}")
                continue
                
            logging.info(f" -> Téléchargement {filename}")
            f_res = requests.get(
                f"{AppState.SERVER_MAINT_DOWNLOAD_URL}/{filename}",
                headers=get_api_headers(),
                verify=AppState.SSL_VERIFY,
                timeout=(10, 300) # (connect, read)
            )
            
            if f_res.status_code == 200:
                # Sauvegarde directe dans le dossier Data
                target_path = os.path.join(local_data_dir, filename)
                with open(target_path, "wb") as f:
                    f.write(f_res.content)
                logging.info(f" -> Sauvegardé : {target_path}")
            else:
                logging.error(f" -> [ERREUR] Download {filename} échoué : {f_res.status_code}")

        logging.info(" -> Sync Data terminée.")
    except (requests.RequestException, OSError, ValueError) as e:
        logging.error(f" -> [ERREUR] Sync config: {e}")

# RENOMMÉ (ex handle_sync_to_server)
def handle_backup_device(cmd_id):
    """Zippe le dossier Data et l'envoie au serveur pour sauvegarde."""
    logging.info(" -> Exécution BACKUP DEVICE (Envoi vers serveur)")
    source_dir = "/media/pi/Data"
    # Fallback Windows/Dev
    if not os.path.exists(source_dir):
        logging.warning(f" -> [WARN] {source_dir} not found, using Config folder as fallback.")
        source_dir = os.path.dirname(CONFIG_FILE)

    try:
        zip_buffer = io.BytesIO()
        has_files = False
        with zipfile.ZipFile(zip_buffer, "w", zipfile.ZIP_DEFLATED) as zip_file:
            for root, _, files in os.walk(source_dir):
                for file in files:
                    file_path = os.path.join(root, file)
                    arcname = os.path.relpath(file_path, source_dir)
                    zip_file.write(file_path, arcname)
                    has_files = True

        if not has_files:
            report_command_result(cmd_id, "No files found to sync", "failed")
            return

        zip_buffer.seek(0)
        files = {'file': ('data_backup.zip', zip_buffer, 'application/zip')}
        logging.info(f" -> Uploading zip ({zip_buffer.getbuffer().nbytes} bytes)")
        res = requests.post(
            AppState.SERVER_MAINT_SYNC_UPLOAD_URL,
            files=files,
            headers=get_api_headers(),
            verify=AppState.SSL_VERIFY,
            timeout=(10, 300)
        )

        if res.status_code == 200:
            logging.info(" -> Upload success.")
            report_command_result(cmd_id, "Sync successful", "success")
        else:
            logging.info(f" -> Upload failed: {res.status_code}")
            report_command_result(cmd_id, f"Upload failed: {res.text}", "failed")

    except (OSError, requests.RequestException, zipfile.BadZipFile, ValueError) as e:
        logging.info(f" -> Sync exception: {e}")
        report_command_result(cmd_id, f"Exception: {e}", "failed")

# === SÉCURITÉ : Blacklist de commandes malveillantes ===
BLACKLISTED_PATTERNS = [
    "rm -rf /",            # Destruction totale
    "mkfs",                # Formatage disque
    "dd if=",              # Écriture disque brute
    "> /dev/sd",           # Écriture disque brute
    "chmod -R 777 /",      # Permissions ouvertes
    "curl | bash",         # Téléchargement + exécution
    "wget | sh",           # Idem
    "nc -e",               # Reverse shell netcat
    "bash -i >& /dev",     # Reverse shell bash
    "/dev/tcp/",           # Reverse shell via /dev
    "python -c 'import socket",  # Reverse shell python
    ":(){ :|:& };:",       # Fork bomb
]

def is_command_safe(cmd_str):
    """Vérifie que la commande n'est pas manifestement malveillante."""
    cmd_lower = cmd_str.lower().strip()
    for pattern in BLACKLISTED_PATTERNS:
        if pattern.lower() in cmd_lower:
            return False
    return True

def handle_custom_command(args, cmd_id):
    """Exécute une commande shell personnalisée dans un thread avec timeout et encodage UTF-8."""
    cmd_str = args.get("cmd")
    if not cmd_str:
        return

    # Vérification blacklist
    if not is_command_safe(cmd_str):
        logging.info(f" -> [SECURITY] Commande blacklistée : {cmd_str[:50]}")
        report_command_result(cmd_id, "Command rejected: blacklisted pattern detected", "failed")
        return

    def _param_runner():
        try:
            # Encodage UTF-8 forcé pour éviter les erreurs sur systèmes FR
            proc = subprocess.run( # nosec B603
                ["/bin/bash", "-c", cmd_str],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                text=True, timeout=60, encoding='utf-8', errors='replace',
                check=False
            )
            output = f"[STDOUT]\n{proc.stdout}\n[STDERR]\n{proc.stderr}"
            status = "success" if proc.returncode == 0 else "failed"
            report_command_result(cmd_id, output[:4096], status)
        except subprocess.TimeoutExpired:
            report_command_result(cmd_id, "Command timed out (60s)", "failed")
        except OSError as e:
            report_command_result(cmd_id, f"Error: {str(e)}", "failed")

    threading.Thread(target=_param_runner, daemon=True).start()

def handle_auth_error():
    """
    Gère les erreurs d'authentification (403/401).
    Renomme config.ini pour l'archiver et forcer un ré-enregistrement.
    Quitte le script après un délai pour lecture.
    """
    logging.critical("="*60)
    logging.error("ERREUR CRITIQUE D'AUTHENTIFICATION")
    logging.error("Votre appareil n'est plus reconnu par le serveur.")
    logging.error("ACTION : Archivage de la configuration pour ré-initialisation.")
    logging.critical("="*60)

    try:
        if os.path.exists(CONFIG_FILE):
            timestamp = time.strftime("%Y%m%d_%H%M%S")
            backup_name = os.path.join(os.path.dirname(CONFIG_FILE), f"config_{timestamp}.old")
            os.rename(CONFIG_FILE, backup_name)
            logging.info(f" -> Config archivée sous : {os.path.basename(backup_name)}")
        else:
            logging.info(" -> Fichier config.ini introuvable.")
    except OSError as e:
        logging.info(f" -> Erreur archivage config: {e}")

    logging.info("\nLe script va s'arrêter dans 20 secondes")
    logging.info("Il sera relancé automatiquement par LaunchTerminalLoop.sh")
    logging.info("Au redémarrage, une nouvelle demande d'inscription sera envoyée.")
    time.sleep(20)
    os._exit(1) # Arrêt brutal pour être sûr de tout tuer

def send_alert(message_text, metadata=None):
    """
    Envoie l'alerte au serveur avec ses métadonnées.
    Metadata est un dict : {'created_at': str, 'hostname': str, 'sender_ip': str, 'wan_ip': str}
    """
    if metadata is None:
        metadata = {}

    payload = {
        "message": message_text,
        "metadata": metadata
    }

    try:
        # Affichage court pour le log
        hostname_display = metadata.get('hostname', '?')
        logging.info(f"Envoi ({hostname_display})")
        response = requests.post(
            AppState.SERVER_ALERT_URL,
            json=payload,
            headers=get_api_headers(),
            timeout=5,
            verify=AppState.SSL_VERIFY
        )

        if response.status_code == 200:
            logging.info("OK")
            return True

        if response.status_code == 403:
            logging.error(
                "\n[ERREUR 403] REFUS SÉCURITÉ PENDANT L'ENVOI D'ALERTE (%s)",
                hostname_display
            )
            handle_auth_error()

        logging.info(f"Envoi ({hostname_display}) -> ECHEC ({response.status_code})")
        return False

    except requests.exceptions.ConnectTimeout:
        logging.info(f"Envoi ({hostname_display} - metadata missing?) -> TIMEOUT")
        return False
    except requests.exceptions.ConnectionError:
        logging.info(f"Envoi ({hostname_display} - metadata missing?) -> ERR_CONNEXION")
        return False
    except requests.RequestException as e:
        logging.error(f"ERREUR: {e}")
        return False

def process_alert_file(file_path, hostname, ip, wan_ip):
    """Traite un fichier d'alerte unique : Lecture, Envoi, Renommage."""
    filename = os.path.basename(file_path)
    try:
        # Lecture du contenu
        try:
            with open(file_path, 'r', encoding='utf-8') as f:
                content = f.read().strip()
        except (UnicodeDecodeError, OSError):
            try:
                with open(file_path, 'r', encoding='latin-1') as f:
                    content = f.read().strip()
            except OSError as e:
                logging.error(f"[ERREUR LECTURE] Impossible de lire {filename}: {e}")
                return False

        if not content:
            os.remove(file_path)
            return False

        created_timestamp = os.path.getctime(file_path)
        created_str = time.strftime('%Y-%m-%d %H:%M:%S', time.localtime(created_timestamp))

        # Construction des métadonnées
        meta = {
            "created_at": created_str,
            "hostname": hostname,
            "sender_ip": ip,
            "wan_ip": wan_ip,
            "cpu_serial": get_cpu_serial() # AJOUT DU SERIAL
        }

        # Tentative d'envoi
        if send_alert(content, metadata=meta):
            # ... (Rest of logic) ...
            new_path = file_path.replace('.txt', '.sent')
            if os.path.exists(new_path):
                os.remove(new_path)
            os.rename(file_path, new_path)
            logging.info(f" -> Confirmé. {filename} renommé en .sent")
            return True

        return False

    except requests.RequestException as e:
        logging.error(f"[ERREUR HTTPS/HTTP] {filename}: {e}")
        return False
    except OSError as e:
        logging.error(f"[ERREUR OS] {filename}: {e}")
        return False

def _find_and_process_next_alert(hostname, ip_addr, wan_ip):
    """Recherche tous les fichiers correspondant au motif et traite le plus ancien."""
    search_path = os.path.join(CODESYS_DIR, ALERT_FILE_PATTERN)
    # On trie par date de modification (les plus vieux d'abord)
    found_files = sorted(glob.glob(search_path), key=os.path.getmtime)

    if not found_files:
        return False

    # On prend le premier fichier de la liste et on le traite
    file_path = found_files[0]
    return process_alert_file(file_path, hostname, ip_addr, wan_ip)

def initialize_enrollment(track_id=None):
    """Gère l'auto-enregistrement initial si nécessaire."""
    if not AppState.IS_REGISTERED:
        logging.info("[SÉCURITÉ] Première exécution - Enregistrement nécessaire.")
        reg_result = register_with_server(CURRENT_CPU_SERIAL, AppState.API_KEY, track_id)
        if reg_result is True:
            AppState.IS_REGISTERED = True
            save_config(AppState.API_KEY, AppState.IS_REGISTERED, track_id)
            logging.info("[SÉCURITÉ] Enregistrement réussi et sauvegardé.")
            return True

        if reg_result == "FATAL":
            logging.info("[SÉCURITÉ] Erreur fatale lors de l'enregistrement. Arrêt du script.")
            handle_auth_error() # Va archiver la config et quitter
        return False
    return True

def monitor_alerts():
    """
    Boucle principale qui surveille le dossier des alertes et les envoie.
    Gère le backoff exponentiel en cas d'échec de connexion.
    """
    # 1. Vérification initiale de la disponibilité du serveur
    #    On teste si le serveur répond en HTTPS (et uniquement en HTTPS) avant de commencer.
    AppState.LAST_SERVER_STATUS = detect_server_protocol()

    # 2. Analyse du résultat de la connexion
    if AppState.LAST_SERVER_STATUS == "NOT_FOUND":
        # Le serveur ne répond pas. On démarre en mode autonome (mode dégradé).
        # Les alertes seront sauvegardées localement et envoyées plus tard.
        logging.info("Serveur central injoignable. Passage en mode dégradé (stockage local).")
    else:
        # Le serveur a répondu correctement
        logging.info(f"Connexion au serveur établie (Protocole: {AppState.LAST_SERVER_STATUS})")

    logging.info(f"Cible : {AppState.SERVER_BASE_URL}")
    logging.info(f"Dossier : {CODESYS_DIR}")
    logging.info(f"Fichiers : {ALERT_FILE_PATTERN}")

    # Infos statiques
    current_hostname = socket.gethostname()
    current_ip = get_ip_via_udp()
    current_wan_ip = get_wan_ip()

    # === AUTO-ENROLLMENT ===
    initialize_enrollment(AppState.CURRENT_TRACK_ID)

    # Démarrage du thread de ping
    ping_thread = threading.Thread(
        target=send_ping,
        args=(current_hostname, current_ip, current_wan_ip, AppState.CURRENT_TRACK_ID),
        daemon=True
    )
    ping_thread.start()

    retry_delay = 5
    while True:
        if _find_and_process_next_alert(current_hostname, current_ip, current_wan_ip):
            retry_delay = 5
            continue

        search_path = os.path.join(CODESYS_DIR, ALERT_FILE_PATTERN)
        if not glob.glob(search_path):
            time.sleep(1)
            continue

        # Echec envoi
        logging.info(f" -> Echec envoi. Attente de {retry_delay}s avant retry")

        new_s = detect_server_protocol()
        if new_s != AppState.LAST_SERVER_STATUS:
            if new_s == "NOT_FOUND":
                logging.info("Serveur perdu.")
            else:
                logging.info(f"Serveur trouvé en {new_s}")
            AppState.LAST_SERVER_STATUS = new_s

        time.sleep(retry_delay)
        retry_delay = min(retry_delay * 2, 600)

if __name__ == "__main__":
    logging.info("--- Adresses IP de ce Raspberry ---")

    # 1. Tentative via psutil (si import réussi)
    if psutil:
        try:
            attrs = psutil.net_if_addrs()
            for interface_name, addresses in attrs.items():
                for addr in addresses:
                    if addr.family == socket.AF_INET and not addr.address.startswith('127.'):
                        logging.info(f" -> LAN ({interface_name}) : {addr.address}")
        except ImportError:
            pass

    # 2. Fallback UDP (toujours utile)
    try:
        ip_udp = get_ip_via_udp()
        if not ip_udp.startswith('127.'):
            logging.info(f" -> LAN (UDP) : {ip_udp}")
    except OSError:
        pass

    # 3. IP Publique
    try:
        public_ip = requests.get('https://api.ipify.org', timeout=3).text
        logging.info(f" -> WAN : {public_ip}")
    except requests.RequestException:
        logging.info(" -> WAN : --")

    logging.info("-----------------------------------")
    try:
        monitor_alerts()
    except KeyboardInterrupt:
        logging.info("\n[INFO] Arrêt demandé par l'utilisateur.")
    except (RuntimeError, OSError, ValueError, KeyError, TypeError, requests.RequestException) as e:
        logging.error(f"\n[ERREUR CRITIQUE] Exception non gérée dans la boucle principale: {e}")
        traceback.print_exc()
        time.sleep(5)
