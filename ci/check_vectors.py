#!/usr/bin/env python3
"""Checks vectors/sources/ against the files under vectors/.

Each vectors/sources/<name>.toml is one source: its `directories` hold
files extracted unmodified from the download at `url` (whose SHA-256 is
`sha256`), and .gitattributes keeps git from touching their line endings.
One file per source, so that PRs adding vectors add a file rather than
editing a shared one.

A source with a `[filter]` table instead vendors a filtered copy of an
upstream file too large to vendor whole (`url`, `sha256`): only whole test
groups dropped, by the table's `script` (ci/filter_acvp_vectors.py, whose
`--check` reproduces it from the upstream file). The table must name a
script that exists and a non-empty list of `parameter_sets`, and every
JSON file of its directories must parse and hold only test groups the
filter keeps; this needs no download.

Every other file under vectors/ must be in one of the directories of
exactly one source, so that it can be traced to its upstream download.
"""

import json
import pathlib
import sys
import tomllib

REPO = pathlib.Path(__file__).resolve().parent.parent
ROOT = REPO / "vectors"
SOURCES = ROOT / "sources"
KEYS = ("name", "directories", "url", "sha256", "retrieved")


def check_filter(name: str, source: dict) -> list[str]:
    """The errors of the `[filter]` table of the source `name`, and of the
    files of its directories."""
    flt = source["filter"]
    errors = []
    script = flt.get("script")
    if not isinstance(script, str) or not (REPO / script).is_file():
        errors.append(f"sources/{name}: filter script {script!r} does not exist")
    sets = flt.get("parameter_sets")
    if not isinstance(sets, list) or not sets or not all(isinstance(s, str) for s in sets):
        errors.append(f"sources/{name}: filter parameter_sets must be a non-empty list of strings")
        return errors
    for key in ("signature_interface", "pre_hash"):
        if not isinstance(flt.get(key), str):
            errors.append(f"sources/{name}: filter {key} must be a string")
    if errors:
        return errors
    for directory in source["directories"]:
        for file in sorted((ROOT / directory).rglob("*.json")):
            rel = file.relative_to(ROOT).as_posix()
            try:
                groups = json.loads(file.read_bytes())["testGroups"]
            except (ValueError, KeyError, TypeError) as e:
                errors.append(f"{rel}: not an ACVP file ({e!r})")
                continue
            for g in groups:
                if (
                    g.get("parameterSet") not in sets
                    or g.get("signatureInterface", flt["signature_interface"]) != flt["signature_interface"]
                    or g.get("preHash", flt["pre_hash"]) != flt["pre_hash"]
                ):
                    errors.append(f"{rel}: test group {g.get('tgId')} is not one its filter keeps")
    return errors


def main() -> int:
    errors = []
    sources = []
    for path in sorted(SOURCES.iterdir()):
        if path.suffix != ".toml":
            errors.append(f"sources/{path.name}: not a .toml file")
            continue
        source = tomllib.loads(path.read_text())
        sources.append(source)
        missing = [key for key in KEYS if key not in source]
        if missing:
            errors.append(f"sources/{path.name}: missing {', '.join(missing)}")
        elif not isinstance(source["directories"], list) or not source["directories"]:
            errors.append(f"sources/{path.name}: directories must be a non-empty list")
        else:
            for directory in source["directories"]:
                if not (ROOT / directory).is_dir():
                    errors.append(f"{directory}: not a directory")
            if "filter" in source:
                if not isinstance(source["filter"], dict):
                    errors.append(f"sources/{path.name}: filter must be a table")
                else:
                    errors += check_filter(path.name, source)
    dirs = [
        pathlib.PurePosixPath(d)
        for s in sources
        if isinstance(s.get("directories"), list)
        for d in s["directories"]
    ]
    count = 0
    for file in sorted(ROOT.rglob("*")):
        if not file.is_file() or SOURCES in file.parents:
            continue
        path = pathlib.PurePosixPath(file.relative_to(ROOT).as_posix())
        owners = [d for d in dirs if d in path.parents]
        if len(owners) != 1:
            errors.append(f"{path}: covered by {len(owners)} sources, not 1")
        count += 1
    for error in errors:
        print(f"vectors/{error}", file=sys.stderr)
    if not errors:
        print(f"Test vectors OK ({count} files, {len(sources)} sources)")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
