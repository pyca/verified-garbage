#!/usr/bin/env python3
"""Checks the library's use of data independent timing (`src/dit.rs`, on
AArch64 PSTATE.DIT): that each Rust module decides whether to turn it on as
its algorithms' family requires, and that the code that turns it on has the
speculation barrier Apple asks for.

## Which work is public

Every generated dispatcher, through which alone the library calls verified
code, takes a `Dit` token. An operation that may process secrets makes it
with `dit::enter!`, which turns the mode on; one whose
inputs and outputs are all public makes it with `dit::public(Why::…)`, or
`dit::enter_if!(…, Why::…)` for a type that is either, which names why. This
checks the reasons each file gives against the families of its algorithms
(`docs/algorithms/*.toml`: `family`, and the files in `modules`):

* `Why::UnkeyedHash`: only hashes;
* `Why::Verify`: only signatures (`Signatures`, `DSA`, `RSA`);
* `Why::PublicKey`: only signatures, key agreement and KEMs;
* `Why::Wipe`: anywhere (wiping stores zeros whatever the data);
* `Why::Test`: only tests (`cfg(test)`, which the compiler checks).

So a MAC, AEAD, cipher or KDF never runs as public work, and a new
primitive gets the mode its family needs. A file that no `modules` lists
takes the families of the files listed in its directory under `src/`, or,
for `src/<name>_common.rs`, those of `src/<name>*.rs`; a file with no family
may give only `Wipe`. And only `src/dit.rs` makes tokens from nothing
(`Dit::assume`).

Nothing checks that an operation decides once and passes its token down: a
guard entered inside another only reads the mode again, and a public token
made inside an operation that holds the mode leaves it on.

## The barrier

Apple asks for a speculation barrier after turning the mode on, "to ensure
that subsequent instruction timing reflects the updated DIT processor state"
(see "Barriers" in `lean/VerifiedGarbage/TCB/AArch64/Isa.lean`). The proofs
cannot see one missing: the ISA model has no speculation, so a barrier does
nothing in it. So this checks the generated code
(`crates/verified-garbage-asm-aarch64/assembly/`, the text of every
function): the instructions after each that may turn PSTATE.DIT on are `sb`,
or `dsb sy` and `isb`. Only `vg_dit_enter` has none (`NO_BARRIER`), which
`src/dit.rs` runs on no Apple target (`Enter::choose`, and its test
`enter_choice`).

    python3 ci/check_dit.py
"""

import pathlib
import re
import sys
import tomllib

import asm_layout
import check_mcdt

ROOT = pathlib.Path(__file__).resolve().parent.parent

# The families that may give each reason (None: any file).
ALLOWED = {
    "UnkeyedHash": {"Hashes"},
    "Verify": {"Signatures", "DSA", "RSA"},
    "PublicKey": {"Signatures", "Key agreement", "KEMs"},
    "Wipe": None,
    "Test": None,
}

WHY = re.compile(r"\bWhy::(\w+)")
ASSUME = re.compile(r"\bDit::assume\b")
# Comments, which may name a reason in prose.
COMMENT = re.compile(r"//[^\n]*")

# A write of PSTATE.DIT, with what it writes.
DIT_WRITE = re.compile(r"msr DIT, (\S+)")
# The barriers that may follow one that turns it on: SB, or where FEAT_SB is
# missing DSB SY and ISB, as Apple's corecrypto does.
BARRIERS = (["sb"], ["dsb sy", "isb"])
# The function that turns it on without one, for targets other than Apple's:
# Arm asks for none.
NO_BARRIER = "vg_dit_enter"


def families(root: pathlib.Path) -> dict[str, set[str]]:
    """Each file the `modules` of `docs/algorithms/*.toml` list, with the
    families of the algorithms that list it."""
    out: dict[str, set[str]] = {}
    for toml in sorted((root / "docs" / "algorithms").glob("*.toml")):
        data = tomllib.loads(toml.read_text())
        for module in data.get("modules", []):
            out.setdefault(module, set()).add(data["family"])
    return out


def file_families(path: str, listed: dict[str, set[str]]) -> set[str]:
    """The families of the file `path` (relative to the root, `/`-separated)."""
    if path in listed:
        return listed[path]
    parent, _, name = path.rpartition("/")
    if parent != "src":
        return set().union(*(f for m, f in listed.items() if m.rpartition("/")[0] == parent))
    if name.endswith("_common.rs"):
        stem = "src/" + name.removesuffix("_common.rs")
        return set().union(*(f for m, f in listed.items()
                             if m.startswith(stem) and m.count("/") == 1))
    return set()


def violations(root: pathlib.Path) -> list[str]:
    listed = families(root)
    errors = []
    for file in sorted((root / "src").rglob("*.rs")):
        path = file.relative_to(root).as_posix()
        text = COMMENT.sub("", file.read_text())
        if path == "src/dit.rs":
            continue
        for m in ASSUME.finditer(text):
            line = text.count("\n", 0, m.start()) + 1
            errors.append(f"{path}:{line}: only src/dit.rs makes tokens (`Dit::assume`)")
        fams = None
        for m in WHY.finditer(text):
            why = m.group(1)
            line = text.count("\n", 0, m.start()) + 1
            if why not in ALLOWED:
                errors.append(f"{path}:{line}: unknown reason `Why::{why}`")
                continue
            allowed = ALLOWED[why]
            if allowed is None:
                continue
            if fams is None:
                fams = file_families(path, listed)
            if not fams:
                errors.append(f"{path}:{line}: `Why::{why}` in a file of no algorithm's family"
                              " (docs/algorithms/*.toml `modules`)")
            elif not fams <= allowed:
                errors.append(
                    f"{path}:{line}: `Why::{why}` in a file of {', '.join(sorted(fams))}, which"
                    f" may not run as public work (only {', '.join(sorted(allowed))} may):"
                    " use `dit::enter!`")
    return errors


def barrier_violations(root: pathlib.Path) -> list[str]:
    """Where the generated AArch64 code turns PSTATE.DIT on without a
    speculation barrier right after, but in `NO_BARRIER`. The next instruction
    in the text is the next to run: a write of PSTATE.DIT does not branch."""
    errors = []
    checked = False
    assembly = asm_layout.target_dir(root, "aarch64").parent / "assembly"
    for path in sorted(assembly.rglob("*.s")):
        where = path.relative_to(root).as_posix()
        fns, unread = check_mcdt.functions(path.read_text())
        errors += [f"{where}:{n}: neither a function, an instruction nor a label" for n in unread]
        for name, instrs, lines, _ in fns:
            for k, instr in enumerate(instrs):
                if not instr.startswith("msr DIT"):
                    continue
                write = DIT_WRITE.fullmatch(instr)
                if (write and write.group(1) == "#0") or name == NO_BARRIER:
                    continue
                checked = True
                if not any(instrs[k + 1:k + 1 + len(b)] == b for b in BARRIERS):
                    errors.append(f"{where}:{lines[k]}: {name}: `{instr}` has no speculation barrier right"
                                  " after it (`sb`, or `dsb sy` and `isb`), which Apple asks for")
    if not checked:
        errors.append(f"{assembly.relative_to(root).as_posix()}: no function turns PSTATE.DIT on with a"
                      " speculation barrier")
    return errors


def main() -> int:
    errors = violations(ROOT) + barrier_violations(ROOT)
    for e in errors:
        print(e, file=sys.stderr)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
