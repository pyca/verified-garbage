#!/usr/bin/env python3
"""Writes the filtered copy of an upstream NIST ACVP file that a source of
vectors/sources/ vendors, or checks it.

    python3 ci/filter_acvp_vectors.py [--check] [--from FILE] vectors/sources/<name>.toml

The source names the upstream file (`url`, with its SHA-256, `sha256`), the
one directory under vectors/ that holds the copy (`directories`), and its
`[filter]` table: the copy keeps the upstream file's test groups whose
`parameterSet` is in `parameter_sets`, whose `signatureInterface`, if it has
one, is `signature_interface`, and whose `preHash`, if it has one, is
`pre_hash`, whole and in their order, and every other top-level field
unchanged. It is written as `json.dumps(…, indent=2)` and a newline, at the
upstream file's name in that directory, so that the same upstream file
always gives the same bytes.

The upstream file is downloaded (retried if the download fails or is cut
off), or read from `--from`, a local copy of it; either way its SHA-256 must
be `sha256`. With `--check`, the vendored copy is compared with what would
be written, and any difference fails the script, which then writes nothing.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import posixpath
import sys
import time
import tomllib
import urllib.parse
import urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent
VECTORS = ROOT / "vectors"
ATTEMPTS = 5


def download(url: str) -> bytes:
    for attempt in range(1, ATTEMPTS + 1):
        try:
            with urllib.request.urlopen(url, timeout=60) as response:
                return response.read()
        except OSError as e:
            if attempt == ATTEMPTS:
                raise
            print(f"{url}: {e}; retrying", file=sys.stderr)
            time.sleep(2**attempt)
    raise AssertionError("unreachable")


def keeps(group: dict, flt: dict) -> bool:
    """Whether the filter `flt` (a source's `[filter]` table) keeps `group`."""
    return (
        group.get("parameterSet") in flt["parameter_sets"]
        and group.get("signatureInterface", flt["signature_interface"]) == flt["signature_interface"]
        and group.get("preHash", flt["pre_hash"]) == flt["pre_hash"]
    )


def filtered(obj: dict, flt: dict) -> dict:
    """The upstream file `obj` with only the test groups `flt` keeps."""
    return {k: ([g for g in v if keeps(g, flt)] if k == "testGroups" else v) for k, v in obj.items()}


def render(obj: dict) -> str:
    return json.dumps(obj, indent=2) + "\n"


def destination(source: dict) -> pathlib.Path:
    """Where the source's copy is vendored: the upstream file's name in its
    one directory."""
    (directory,) = source["directories"]
    name = posixpath.basename(urllib.parse.urlparse(source["url"]).path)
    return VECTORS / directory / name


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--check", action="store_true", help="compare, do not write")
    parser.add_argument("--from", dest="local", type=pathlib.Path, help="a local copy of the upstream file")
    parser.add_argument("source", type=pathlib.Path)
    args = parser.parse_args(argv)
    source = tomllib.loads(args.source.read_text())
    flt = source["filter"]
    data = args.local.read_bytes() if args.local else download(source["url"])
    digest = hashlib.sha256(data).hexdigest()
    if digest != source["sha256"]:
        print(f"{source['url']}: SHA-256 {digest}, not {source['sha256']}", file=sys.stderr)
        return 1
    text = render(filtered(json.loads(data), flt))
    dest = destination(source)
    if args.check:
        if not dest.is_file() or dest.read_bytes() != text.encode():
            print(f"{dest.relative_to(ROOT)}: differs from the filtered upstream file", file=sys.stderr)
            return 1
        print(f"{dest.relative_to(ROOT)}: OK")
        return 0
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(text.encode())
    print(f"wrote {dest.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
