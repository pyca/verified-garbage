"""Patch a freshly unpacked SDE 10.17.0 Linux x86-64 pinbin for Go tests.

See README.md for the two hangs, the trade-offs and how to test a new kit.
"""

import hashlib
import struct
import sys
from pathlib import Path

STOCK = "90022608ae075e4a34dc41bc092a524952be8ffda2169bca620da1c40b1f6e61"
PATCHED = "9c7a729930dffeceac5c54d3815e7b2b46b19bdcdd67878cc08b8f5c28c18a37"


def patch(path):
    data = bytearray(path.read_bytes())
    digest = hashlib.sha256(data).hexdigest()
    if digest != STOCK:
        sys.exit(f"Unexpected pinbin SHA-256 {digest}. See ci/sde/README.md before upgrading SDE.")

    # Unlink existing traces once instead of disabling linking until the
    # pending signals drain. Omit the matching store of the flag that would
    # make Pin release the disable count later. Both calls take the same args.
    for start, end in ((0x28CC42, 0x28CC52), (0x2AB89D, 0x2AB8A9)):
        call = b"\xe8" + struct.pack("<i", 0x1331E0 - (start + 5))
        data[start:end] = call.ljust(end - start, b"\x90")

    # Route exit_group (231) through the ordinary syscall path. Pin's jump
    # table starts at syscall 201 and stores offsets relative to the table.
    table = 0x3BF41C
    struct.pack_into("<i", data, table + 4 * (231 - 201), 0x281408 - table)

    if hashlib.sha256(data).hexdigest() != PATCHED:
        sys.exit("Unexpected patched pinbin SHA-256")
    path.write_bytes(data)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: python3 ci/sde/patch.py /path/to/sde/intel64/pinbin")
    patch(Path(sys.argv[1]))
