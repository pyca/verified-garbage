#!/usr/bin/env python3
"""Checks that the imports of every Lean file of the project are written so
that the checks that read a file's text see them all.

Many scripts here read imports from the text: `check_lean_imports.py` (the
import discipline), `check_lean_single_importer.py`, `check_lean_speed.py`,
`lean_shards.py`. Lean reads more than they do: `/- -/ import A`, two imports
on one line, or one split over two are imports to it, and a rule about imports
is no rule if one can be written that its check does not see. So this asks
Lean for the imports of every file (`lean --deps-json`, whose parser of headers
is the one Lake builds with) and fails unless each has a line of its own,
with nothing on it but the import and a `--` comment (`LINE`), which each of
them reads.

`read` gives Lean's answer to the checks that can run Lean themselves
(`audit_base.py`), which need no such rule.

    python3 ci/check_lean_headers.py   # needs Lean, and no build
"""

import collections
import concurrent.futures
import json
import os
import pathlib
import re
import subprocess
import sys
from typing import NamedTuple

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"

# An import as every file writes it, alone on its line.
LINE = re.compile(r"^(public )?(meta )?import (all )?(\S+)[ \t]*(?:--.*)?$", re.M)
# Files a process reads, so that their paths fit on its command line.
BATCH = 2000


class Import(NamedTuple):
    module: str
    public: bool
    meta: bool
    all: bool


def project_files(lean=LEAN):
    """Every Lean file of the project: those under `lean/` but Lake's."""
    return sorted(p for p in lean.rglob("*.lean") if ".lake" not in p.relative_to(lean).parts)


def lean_imports(paths, lean=LEAN):
    """`read` of each path, in order, by one process."""
    out = subprocess.run(["lean", "--deps-json", *map(str, paths)], cwd=lean, check=True,
                         capture_output=True, text=True).stdout
    files = json.loads(out)["imports"]
    if len(files) != len(paths):
        raise SystemExit(f"lean --deps-json: the imports of {len(files)} of {len(paths)} files")
    read_ = []
    for path, f in zip(paths, files):
        if f.get("errors") or "result" not in f:
            raise SystemExit(f"{path}: {f.get('errors')}")
        # A file that is not a module passes on all that it imports, and has
        # no `public`.
        module = f["result"]["isModule"]
        read_.append([Import(i["module"], module and i["isExported"], i["isMeta"], i["importAll"])
                      for i in f["result"]["imports"] if i["module"] != "Init"])
    return read_


def read(paths):
    """What Lean says each file of `paths` imports, by its path, but `Init`,
    which every file imports without saying so."""
    paths = list(paths)
    batches = [paths[i:i + BATCH] for i in range(0, len(paths), BATCH)]
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
        return dict(zip(paths, (i for b in pool.map(lean_imports, batches) for i in b)))


def unwritten(text, imports):
    """The imports, of those Lean reads in a file of this text, that have no line of their own."""
    lines = collections.Counter(Import(m[4], bool(m[1]), bool(m[2]), bool(m[3])) for m in LINE.finditer(text))
    return sorted((collections.Counter(imports) - lines).elements())


def main():
    errors = 0
    files = read(project_files())
    for path, imports in files.items():
        for i in unwritten(path.read_text(), imports):
            words = ("public " * i.public + "meta " * i.meta + "import " + "all " * i.all + i.module)
            print(f"{path.relative_to(ROOT)}: write `{words}` on a line of its own: the checks that read "
                  "the text of a header do not see it", file=sys.stderr)
            errors += 1
    if not errors:
        print(f"Lean headers OK ({len(files)} files)")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
