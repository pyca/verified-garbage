"""Patch a freshly unpacked SDE 10.17.0 Linux x86-64 pinbin for Go tests.

See README.md for the hangs, the slow signals, the trade-offs and how to test a new kit.
"""

import hashlib
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

STOCK = "90022608ae075e4a34dc41bc092a524952be8ffda2169bca620da1c40b1f6e61"
PATCHED = "c6298cf748e0fac54acb770ce3ed8cfccb3d3c02cdfbe638051377f8770bc085"

# index.S goes in the zero padding after the code, and its variables in
# memory added after .bss, which costs nothing until it is written.
TEXT, RODATA = 0x362780, 0x363000
LOW = 0x6EB000
TABLE = LOW + 0x1000
END = TABLE + (128 << 20)
SYMBOLS = {
    "add_region": 0x13AA70,
    "scan": 0x132D30,
    "scan_found": 0x132E2B,
    "scan_not_found": 0x132D70,
    "low": LOW,
    "high": LOW + 8,
    "table": TABLE,
}


def assemble():
    """index.S's code, and the addresses of its symbols."""
    source = Path(__file__).resolve().with_name("index.S")
    with tempfile.TemporaryDirectory() as d:

        def run(*args):
            return subprocess.run(args, cwd=d, check=True, stdout=subprocess.PIPE, text=True).stdout

        run("as", "--64", str(source), "-o", "index.o")
        defs = [f"--defsym={name}={address:#x}" for name, address in SYMBOLS.items()]
        run("ld", f"-Ttext={TEXT:#x}", "-e", "record", *defs, "index.o", "-o", "index")
        run("objcopy", "-O", "binary", "-j", ".text", "index", "index.bin")
        lines = [line.split() for line in run("nm", "index").splitlines()]
        return (Path(d) / "index.bin").read_bytes(), {n: int(a, 16) for a, _, n in lines}


def add_index(data):
    code, symbols = assemble()
    end = TEXT + len(code)
    if end > RODATA or any(data[TEXT:end]):
        sys.exit("No room for index.S")
    data[TEXT:end] = code
    # Grow the code's segment over index.S, and the data's over its variables.
    for i in range(struct.unpack_from("<H", data, 56)[0]):
        header = 64 + 56 * i
        kind, _, _, address = struct.unpack_from("<IIQQ", data, header)
        if kind == 1 and address == 0x14000:
            struct.pack_into("<QQ", data, header + 32, end - address, end - address)
        elif kind == 1 and address == 0x43D850:
            struct.pack_into("<Q", data, header + 40, END - address)
    # InsertRegion's call of CC_DIR::Add, and the start of the scan.
    struct.pack_into("<Bi", data, 0x1432EA, 0xE8, symbols["record"] - 0x1432EF)
    struct.pack_into("<Bi", data, 0x132D1D, 0xE9, symbols["lookup"] - 0x132D22)
    data[0x132D22:0x132D26] = b"\x90" * 4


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

    add_index(data)

    if hashlib.sha256(data).hexdigest() != PATCHED:
        sys.exit("Unexpected patched pinbin SHA-256")
    path.write_bytes(data)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: python3 ci/sde/patch.py /path/to/sde/intel64/pinbin")
    patch(Path(sys.argv[1]))
