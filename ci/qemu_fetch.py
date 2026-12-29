#!/usr/bin/env python3
"""Downloads the QEMU user-mode emulator of a guest that ci/qemu.toml pins,
built for this machine (`qemu-<guest>` on x86-64, `qemu-<guest>-aarch64` on
ARM64), checks it against its SHA-256 there, and installs it as
`<dir>/qemu-<guest>` (.github/actions/qemu).

  qemu_fetch.py GUEST DIR
"""

import hashlib
import os
from pathlib import Path
import platform
import sys
import tomllib
import urllib.request

import github_release

PINS = Path(__file__).resolve().parent / "qemu.toml"

# The suffix of the release's assets built for each host (`platform.machine()`).
HOSTS = {"x86_64": "", "aarch64": "-aarch64"}


def asset(guest, machine):
    """The name of the release's emulator of `guest` for a `machine` host."""
    if machine not in HOSTS:
        sys.exit(f"ci/qemu.toml has no emulators for {machine} hosts")
    return f"qemu-{guest}{HOSTS[machine]}"


def pin(guest, machine):
    """The URL of the emulator of `guest` for a `machine` host, and its SHA-256."""
    pins = tomllib.loads(PINS.read_text())
    name = asset(guest, machine)
    if name not in pins["sha256"]:
        sys.exit(f"ci/qemu.toml pins no {name}")
    return pins["url"].format(tag=pins["tag"], asset=name), pins["sha256"][name]


def main(argv):
    if len(argv) != 2:
        sys.exit(__doc__)
    guest, directory = argv
    url, sha256 = pin(guest, platform.machine())
    data = github_release.read(urllib.request.Request(url))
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
