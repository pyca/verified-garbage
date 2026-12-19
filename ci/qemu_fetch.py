#!/usr/bin/env python3
"""Downloads the QEMU user-mode emulator of a guest that ci/qemu.toml pins,
checks it against its SHA-256 there, and installs it as `<dir>/qemu-<guest>`
(ci.yml's `rust` job, for its entries with `qemu`).

  qemu_fetch.py GUEST DIR
"""

import hashlib
import os
from pathlib import Path
import sys
import tomllib
import urllib.request

PINS = Path(__file__).resolve().parent / "qemu.toml"


def pin(guest):
    """The URL of the guest's emulator and its SHA-256."""
    pins = tomllib.loads(PINS.read_text())
    if guest not in pins["sha256"]:
        sys.exit(f"ci/qemu.toml pins no emulator for {guest}")
    return pins["url"].format(tag=pins["tag"], guest=guest), pins["sha256"][guest]


def main(argv):
    if len(argv) != 2:
        sys.exit(__doc__)
    guest, directory = argv
    url, sha256 = pin(guest)
    with urllib.request.urlopen(url) as response:
        data = response.read()
    digest = hashlib.sha256(data).hexdigest()
    if digest != sha256:
        sys.exit(f"{url}: SHA-256 {digest}, but ci/qemu.toml pins {sha256}")
    path = Path(directory) / f"qemu-{guest}"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    os.chmod(path, 0o755)
    print(f"{path}: {url} (SHA-256 {digest})")


if __name__ == "__main__":
    main(sys.argv[1:])
