"""Create an encrypted request after the reference client checks the proof.

Run from the proofs checkout as its active coordinator. The public key is
printed by the fork's successful PNP proof submission credential check.
The sole stdout line is the file content for .github/pnp-submission.json.
"""
import argparse
import ctypes
import ctypes.util
import hashlib
import json
import re
import subprocess
import sys
import time
from pathlib import Path

def seal(payload, key):
    libname = ctypes.util.find_library("sodium")
    if not libname:
        raise SystemExit("Install libsodium to encrypt the receipt.")
    lib = ctypes.CDLL(libname)
    if lib.sodium_init() < 0:
        raise SystemExit("libsodium initialization failed")
    lib.crypto_box_sealbytes.restype = ctypes.c_size_t
    lib.crypto_box_seal.argtypes = (ctypes.c_void_p, ctypes.c_char_p, ctypes.c_ulonglong, ctypes.c_char_p)
    result = ctypes.create_string_buffer(len(payload) + lib.crypto_box_sealbytes())
    if lib.crypto_box_seal(result, payload, len(payload), key) != 0:
        raise SystemExit("Receipt encryption failed")
    return result.raw.hex()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("unit")
    parser.add_argument("commit", help="the 40-character proof commit on Ali's fork")
    parser.add_argument("public_key", help="the 64-character encryption public key printed in Actions")
    args = parser.parse_args()
    if not re.fullmatch(r"L-[a-z]+-[0-9]+", args.unit) or not re.fullmatch(r"[0-9a-f]{40}", args.commit):
        parser.error("Invalid unit or proof commit")
    if not re.fullmatch(r"[0-9a-f]{64}", args.public_key):
        parser.error("Invalid encryption public key")
    checkout = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
    state = checkout / ".pnp"
    lease_data = json.loads((state / (args.unit + ".json")).read_text())
    checked, path = (state / (args.unit + ".checked")).read_text().strip().split(" ", 1)
    if (lease_data["gap"]["id"] != args.unit or path != lease_data["gap"]["file"]
            or not re.fullmatch(r"lean/PEqualNP/Outside/[A-Za-z0-9_]+\.lean", path)
            or hashlib.sha256((checkout / path).read_bytes()).hexdigest() != checked):
        raise SystemExit("The current file does not match the reference check.")
    lease = lease_data["lease"]["id"]
    if not re.fullmatch(r"[A-Za-z0-9-]{1,64}", lease):
        raise SystemExit("Invalid saved lease")
    subprocess.run(["bash", "tools/pnp.sh", "beat", args.unit], cwd=checkout,
                   stdout=sys.stderr, check=True)
    payload = json.dumps(dict(unit=args.unit, commit=args.commit, sha256=checked,
                              lease=lease, checked_lease_at=int(time.time()))).encode()
    print(json.dumps({"sealed": seal(payload, bytes.fromhex(args.public_key))}))
if __name__ == "__main__":
    main()
