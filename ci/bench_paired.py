"""Paired comparison of two checkouts: both libraries in one binary.

    python3 ci/bench_paired.py BASE HEAD --mode validate|compare --rows ROW... [--json F] [--summary F]

For a runner whose neighbours slow a process by tens of per cent for seconds
at a time (Apple's), where separate processes cannot resolve 1%. One process
alternates short batches (at least 2 ms) of base (B) and head (H) as B H H B,
H B B H, ..., so that noise hits both alike (bench/paired/src/main.rs).

Fixed before the first run:
* A quad's ratio is (h1 + h2) / (b1 + b2). A process's is the median of its
  quads' (at least 11, for at least 1.5 s). A row's is the median of its
  PROCESSES (8) processes', each from a fresh copy of the binary.
* `validate` takes the same code as BASE and HEAD. It passes only if every
  row's ratio is within 0.5% of 1 (A/A), and, with a known slowdown of 2%
  spun into every operation of head, every row's is above 1.01, the bar of a
  comparison.
* `compare`: a row misses if its ratio is above 1.01.
"""
import argparse, json, os, pathlib, random, re, shutil, statistics, subprocess, sys

PROCESSES = 8
AA = 0.005
SLOW = 2
BAR = 1.01


def build(base, head, work):
    """Builds bench/paired against copies of both checkouts, base's version
    changed."""
    shutil.rmtree(work, ignore_errors=True)
    skip = {".git", "lean", "target", "bench", "docs", "vectors", "go"}
    for name, src in (("base", base), ("head", head)):
        shutil.copytree(src, work / name, ignore=lambda d, names, src=src: skip & set(names) if pathlib.Path(d) == src else [])
    for manifest in [work / "base/Cargo.toml", *(work / "base/crates").glob("*/Cargo.toml")]:
        text = manifest.read_text()
        version = re.search(r'^version = "(\d+\.\d+\.)(\d+)"', (head / "Cargo.toml").read_text(), re.M)
        old, new = version[1] + version[2], version[1] + str(int(version[2]) + 1000)
        manifest.write_text(text.replace(f'"={old}"', f'"={new}"').replace(f'version = "{old}"', f'version = "{new}"'))
    crate = work / "paired"
    shutil.copytree(head / "bench/paired", crate, ignore=shutil.ignore_patterns("target"))
    toml = (crate / "Cargo.toml").read_text()
    (crate / "Cargo.toml").write_text(toml.replace("@BASE@", "../base").replace("@HEAD@", "../head"))
    env = {**os.environ, "CARGO_TARGET_DIR": str(work / "target")}
    subprocess.run(["cargo", "build", "--release"], cwd=crate, env=env, check=True)
    triple = os.environ.get("CARGO_BUILD_TARGET", "")
    return work / "target" / triple / "release/bench-paired"


def measure(binary, rows, slow, work):
    """Each row's quads, per process: the rows in a new order each time."""
    out = {r: [] for r in rows}
    order = random.Random(1)
    for p in range(PROCESSES):
        copy = work / f"copy-{slow}-{p}"
        shutil.copy(binary, copy)
        for row in order.sample(rows, len(rows)):
            text = subprocess.run([copy, row, *([str(slow)] if slow else [])], check=True, stdout=subprocess.PIPE, text=True).stdout
            out[row].append([[float(x) for x in l.split()] for l in text.splitlines()])
        copy.unlink()
        print(f"process {p + 1}/{PROCESSES}", file=sys.stderr)
    return out


def ratios(processes):
    per = [statistics.median((h1 + h2) / (b1 + b2) for b1, h1, h2, b2 in quads) for quads in processes]
    return statistics.median(per), per


def table(title, data, verdict):
    lines = [f"### {title}", "", "| Row | Head / base | Processes | Fastest base batch | Quads | |", "|---|--:|---|--:|--:|---|"]
    ok = True
    for row, processes in data.items():
        r, per = ratios(processes)
        good = verdict(r)
        ok &= good
        fast = min(min(q[0], q[3]) for quads in processes for q in quads)
        lines.append(f"| {row} | {100 * (r - 1):+.2f}% | {100 * (min(per) - 1):+.2f}% to {100 * (max(per) - 1):+.2f}% |"
                     f" {fast / 1000:.2f} µs | {sum(map(len, processes))} | {'ok' if good else 'FAILS'} |")
    return lines + [""], ok


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("base", type=pathlib.Path)
    p.add_argument("head", type=pathlib.Path)
    p.add_argument("--mode", choices=("validate", "compare"), required=True)
    p.add_argument("--rows", nargs="+", required=True)
    p.add_argument("--json", type=pathlib.Path)
    p.add_argument("--summary", type=pathlib.Path)
    args = p.parse_args()
    work = pathlib.Path("bench-paired-work").resolve()
    binary = build(args.base.resolve(), args.head.resolve(), work)
    raw = {}
    if args.mode == "validate":
        raw["aa"] = measure(binary, args.rows, 0, work)
        raw["slow"] = measure(binary, args.rows, SLOW, work)
        a, ok1 = table("A/A (within 0.5%)", raw["aa"], lambda r: abs(r - 1) <= AA)
        b, ok2 = table(f"Head slowed by {SLOW}% (above +1%)", raw["slow"], lambda r: r > BAR)
        lines, ok = a + b, ok1 and ok2
    else:
        raw["compare"] = measure(binary, args.rows, 0, work)
        lines, ok = table("Base against head (+1% at most)", raw["compare"], lambda r: r <= BAR)
    lines = [f"## Paired comparison: {'passes' if ok else 'FAILS'}", "", *lines]
    print("\n".join(lines))
    if args.summary:
        with args.summary.open("a") as f:
            f.write("\n".join(lines) + "\n")
    if args.json:
        args.json.write_text(json.dumps(raw))
    return 0


if __name__ == "__main__":
    sys.exit(main())
