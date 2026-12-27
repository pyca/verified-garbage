"""Patch a freshly unpacked SDE 10.17.0 Linux x86-64 kit.

usage: python3 ci/sde/patch.py /path/to/sde [--go]

Makes SDE's emulation of vpternlog faster, and with --go fixes Pin for Go's
tests.

See README.md for the bugs, their fixes, the trade-offs and how to test a new
kit.
"""

import hashlib
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

STOCK_SDE = "2aa68243b5ff908d8deebfe5501097496dab2d3f1753881adf8f81d100509945"
PATCHED_SDE = "498f219dd1fa2c485a64f3e639b311115d58206ebcf36864cd3d4551cb14cef6"
STOCK = "90022608ae075e4a34dc41bc092a524952be8ffda2169bca620da1c40b1f6e61"
PATCHED = "d01b3428fd1bf6fb6768c55d4c30784c2be3f5eae246274dc0d7308ad4994e3f"

# futex.S and index.S go in the zero padding between the code and .rodata, and
# index.S's variables in memory added after .bss, which costs nothing until it
# is written.
FUTEX, INDEX, RODATA = 0x362770, 0x362A00, 0x363000
LOW = 0x6EB000
TABLE = LOW + 0x1000
END = TABLE + (128 << 20)

FUTEX_SYMBOLS = {
    "before": 0x441FF8,
    "os_syscall": 0x15080,
    "restart": 0x295F1E,
    "yes1": 0x295EC6,
    "yes2": 0x295EDA,
    "no": 0x2962EA,
    "original": 0x28143C,
    "after": 0x28144F,
    "emulate": 0x27BF40,
    "mark": 0x28BD7D,
}
INDEX_SYMBOLS = {
    "add_region": 0x13AA70,
    "scan": 0x132D30,
    "scan_found": 0x132E2B,
    "scan_not_found": 0x132D70,
    "low": LOW,
    "high": LOW + 8,
    "table": TABLE,
}

# Where Pin goes to each symbol instead: the address, the opcode (e8 is call,
# e9 is jmp), and how many bytes of whole instructions it replaces.
FUTEX_HOOKS = {
    "dispatch": (0x281436, 0xE9, 5),
    "capture": (0x28BD76, 0xE9, 5),
    "guard": (0x27C23D, 0xE8, 5),
    "test1": (0x295EB8, 0xE9, 5),
    "test2": (0x2962DC, 0xE9, 5),
}
INDEX_HOOKS = {
    "record": (0x1432EA, 0xE8, 5),
    "lookup": (0x132D1D, 0xE9, 9),
}


# The loops of sde-mix-mt.so that ternary.S replaces: the first instruction, and
# the one after the last.
TERNARY_LOOPS = {
    "dword_memory": (0x27ECC8, 0x27ED0C),
    "dword_register": (0x27EE63, 0x27EEA7),
    "qword_memory": (0x27F028, 0x27F070),
    "qword_register": (0x27F200, 0x27F248),
}


def assemble(source, text, symbols):
    """The code of `source` at `text`, and the addresses of its symbols."""
    path = Path(__file__).resolve().with_name(source)
    with tempfile.TemporaryDirectory() as d:

        def run(*args):
            return subprocess.run(args, cwd=d, check=True, stdout=subprocess.PIPE, text=True).stdout

        run("as", "--64", str(path), "-o", "code.o")
        defs = [f"--defsym={name}={address:#x}" for name, address in symbols.items()]
        run("ld", f"-Ttext={text:#x}", "-e", f"{text:#x}", *defs, "code.o", "-o", "code")
        run("objcopy", "-O", "binary", "-j", ".text", "code", "code.bin")
        lines = [line.split() for line in run("nm", "code").splitlines()]
        return (Path(d) / "code.bin").read_bytes(), {n: int(a, 16) for a, _, n in lines}


def add_code(data, source, text, limit, symbols, hooks):
    """Add the code of `source` at `text` and its hooks. Returns its end."""
    code, found = assemble(source, text, symbols)
    end = text + len(code)
    if end > limit or any(data[text:end]):
        sys.exit(f"No room for {source}")
    data[text:end] = code
    for name, (address, opcode, size) in hooks.items():
        jump = struct.pack("<Bi", opcode, found[name] - (address + 5))
        data[address : address + size] = jump.ljust(size, b"\x90")
    return end


def read(path, stock):
    data = bytearray(path.read_bytes())
    digest = hashlib.sha256(data).hexdigest()
    if digest != stock:
        sys.exit(f"Unexpected {path.name} SHA-256 {digest}. See ci/sde/README.md before upgrading SDE.")
    return data


def write(path, data, patched):
    digest = hashlib.sha256(data).hexdigest()
    if digest != patched:
        sys.exit(f"Unexpected patched {path.name} SHA-256 {digest}")
    path.write_bytes(data)


def patch_sde(path):
    data = read(path, STOCK_SDE)
    code, found = assemble("ternary.S", 0, {})
    ends = [*list(found[name] for name in TERNARY_LOOPS)[1:], found["end"]]
    for (name, (start, stop)), end in zip(TERNARY_LOOPS.items(), ends):
        new = code[found[name] : end]
        room = stop - start - len(new) - 2
        if not 0 <= room < 128:
            sys.exit(f"No room for {name}")
        # Jump over what is left of the old loop.
        data[start:stop] = new + bytes([0xEB, room]) + b"\xcc" * room
    write(path, data, PATCHED_SDE)


def patch_pin(path):
    data = read(path, STOCK)
    add_code(data, "futex.S", FUTEX, INDEX, FUTEX_SYMBOLS, FUTEX_HOOKS)
    end = add_code(data, "index.S", INDEX, RODATA, INDEX_SYMBOLS, INDEX_HOOKS)
    # Grow the code's segment over both, and the data's over index.S's variables.
    for i in range(struct.unpack_from("<H", data, 56)[0]):
        header = 64 + 56 * i
        kind, _, _, address = struct.unpack_from("<IIQQ", data, header)
        if kind == 1 and address == 0x14000:
            struct.pack_into("<QQ", data, header + 32, end - address, end - address)
        elif kind == 1 and address == 0x43D850:
            struct.pack_into("<Q", data, header + 40, END - address)

    # Route exit_group (231) through the ordinary syscall path. Pin's jump
    # table starts at syscall 201 and stores offsets relative to the table.
    table = 0x3BF41C
    struct.pack_into("<i", data, table + 4 * (231 - 201), 0x281408 - table)

    write(path, data, PATCHED)


if __name__ == "__main__":
    if len(sys.argv) not in (2, 3) or sys.argv[2:] not in ([], ["--go"]):
        sys.exit("usage: python3 ci/sde/patch.py /path/to/sde [--go]")
    kit = Path(sys.argv[1]) / "intel64"
    patch_sde(kit / "sde-mix-mt.so")
    if sys.argv[2:]:
        patch_pin(kit / "pinbin")
