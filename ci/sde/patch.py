"""Patch a freshly unpacked SDE 10.13.1 Linux x86-64 pinbin for Go tests.

See README.md for the two hangs, the trade-offs and how to test a new kit.
"""

import hashlib
import struct
import sys
from pathlib import Path

STOCK = "63766351df2b1887d37b99f5ff8d46b0e6a50633b09380f54f70263b6d1830b7"
PATCHED = "2f30abc4481f1ca97dca21491d86294204fe28dee0e45e4b1cc6743601281307"


def patch(path):
    data = bytearray(path.read_bytes())
    digest = hashlib.sha256(data).hexdigest()
    if digest != STOCK:
        sys.exit(f"Unexpected pinbin SHA-256 {digest}. See ci/sde/README.md before upgrading SDE.")

    # Unlink existing traces once instead of disabling linking until the
    # pending signals drain. Omit the matching store of the flag that would
    # make Pin release the disable count later. Both calls take the same args.
    for start, end in ((0x28F372, 0x28F382), (0x2AE79D, 0x2AE7A9)):
        call = b"\xe8" + struct.pack("<i", 0x131DE0 - (start + 5))
        data[start:end] = call.ljust(end - start, b"\x90")

    # Route exit_group (231) through the ordinary syscall path. Pin's jump
    # table starts at syscall 201 and stores offsets relative to the table.
    table = 0x3BEC54
    struct.pack_into("<i", data, table + 4 * (231 - 201), 0x2836D8 - table)

    if hashlib.sha256(data).hexdigest() != PATCHED:
        sys.exit("Unexpected patched pinbin SHA-256")
    path.write_bytes(data)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: python3 ci/sde/patch.py /path/to/sde/intel64/pinbin")
    patch(Path(sys.argv[1]))
