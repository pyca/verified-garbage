"""The Rust jobs a CI run starts (ci/rust_arches.py), and that ci.yml's Rust
jobs read nothing it leaves out."""

import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib
import unittest

import bench_arches
import rust_arches

CI = Path(__file__).resolve().parent
WORKFLOW = CI.parent / ".github/workflows/ci.yml"
ALL = ["aarch64", "arm", "powerpc64", "riscv64", "x86", "x86_64"]

# The jobs that run or check the Rust tests.
RUST_JOBS = ("rust-arches", "rust", "rust-thumb", "rust-lint", "rust-cpu-features",
             "coverage", "rustls-provider")


def job(name):
    """The text of the job `name` in ci.yml, without comments."""
    text = WORKFLOW.read_text()
    body = re.split(rf"^  {re.escape(name)}:\n", text, flags=re.M)[1]
    body = re.split(r"^  \S", body, flags=re.M)[0]
    return "\n".join(line for line in body.splitlines() if not line.strip().startswith("#"))


class Arches(unittest.TestCase):
    def test_one_architecture(self):
        self.assertEqual(rust_arches.arches(["crates/verified-garbage-asm-x86_64/src/md5.rs"]), ["x86_64"])
        self.assertEqual(rust_arches.arches(["crates/verified-garbage-asm-x86/src/md5.rs"]), ["x86"])
        self.assertEqual(rust_arches.arches(["crates/verified-garbage-asm-powerpc64le/src/sha256.rs"]), ["powerpc64"])
        self.assertEqual(rust_arches.arches(["crates/verified-garbage-asm-riscv64/src/chacha20.rs"]), ["riscv64"])
        self.assertEqual(
            rust_arches.arches(["crates/verified-garbage-asm-arm/src/md5.rs", "crates/verified-garbage-asm-aarch64/src/sha256.rs", "lean/X.lean"]),
            ["aarch64", "arm"],
        )

    def test_one_architecture_crate(self):
        # A target's crate of generated code, its manifest too, is its own.
        self.assertEqual(rust_arches.arches(["crates/verified-garbage-asm-x86_64/src/md5.rs"]), ["x86_64"])
        self.assertEqual(rust_arches.arches(["crates/verified-garbage-asm-powerpc64le/Cargo.toml"]),
                         ["powerpc64"])
        # A new target's, every architecture's.
        self.assertEqual(rust_arches.arches(["crates/verified-garbage-asm-mips/src/lib.rs"]), ALL)
        # The crate of `Features`, every architecture's.
        self.assertEqual(rust_arches.arches(["crates/verified-garbage-cpu/src/lib.rs"]), ALL)

    def test_shared(self):
        for path in [
            "src/asm/mod.rs",
            "crates/verified-garbage-asm-mips64/src/md5.rs",
            "src/md5.rs",
            "src/cpu.rs",
            "tests/main.rs",
            "vectors/sources/x.toml",
            "Cargo.toml",
            "Cargo.lock",
            ".github/workflows/ci.yml",
            ".github/actions/checkout/action.yml",
            ".github/actions/upload-artifact/action.yml",
            "ci/cpu_tests.py",
            "ci/rust_arches.py",
            "something/new",
        ]:
            with self.subTest(path=path):
                self.assertEqual(rust_arches.arches(["crates/verified-garbage-asm-x86/src/md5.rs", path]), ALL)

    def test_not_rust(self):
        self.assertEqual(
            rust_arches.arches(
                [
                    "lean/VerifiedGarbage/Proof/Md5/X86_64/Compress.lean",
                    "bench/benches/primitives/md5.rs",
                    "docs/algorithms/md5.toml",
                    "README.md",
                    "CLAUDE.md",
                    ".agents/skills/benchmarking/SKILL.md",
                    ".claude/skills",
                    "website/_posts/2026-11-28-announcing-verified-garbage.md",
                    "ci/lean_speed_allowed.py",
                    "ci/test_check_lean_shards.py",
                    ".github/actions/lean-assemble/action.yml",
                    ".github/workflows/lean-cache.yml",
                ]
            ),
            [],
        )

    def test_ci_files(self):
        self.assertEqual(rust_arches.arches(["ci/rust_matrix.toml"]), ALL)


def run(event, stdin=""):
    out = subprocess.run(
        [sys.executable, str(CI / "rust_arches.py"), event],
        input=stdin, capture_output=True, text=True, check=True,
    ).stdout
    return {k: json.loads(v) for k, v in (line.split("=", 1) for line in out.splitlines())}


class Output(unittest.TestCase):
    def test_one_architecture(self):
        out = run("pull_request", "crates/verified-garbage-asm-arm/src/md5.rs\n\nlean/A.lean\n")
        self.assertEqual(out["arches"], ["arm"])
        self.assertIs(out["all"], False)
        self.assertEqual([e["name"] for e in out["rust"]], ["Linux, ARMv7"])
        self.assertEqual(len(out["thumb"]), 1)
        # ARMv7's one CPU entry, the baseline with VG_CPU_FEATURES=none.
        self.assertEqual([e["arch"] for e in out["cpu"]], ["arm"])
        self.assertTrue(all(e["tests"] for job in ("rust", "thumb", "cpu") for e in out[job]))
        # ARMv7 and Thumb, each linted.
        self.assertEqual([e["target"] for e in out["lint"]],
                         ["armv7-unknown-linux-gnueabihf", "thumbv7neon-unknown-linux-gnueabihf"])

    def test_x86_64_takes_the_sde_chips(self):
        out = run("pull_request", "crates/verified-garbage-asm-x86_64/src/md5.rs\n")
        self.assertEqual(out["thumb"], [])
        self.assertEqual({e.get("arch", "x86_64") for e in out["cpu"]}, {"x86_64"})
        self.assertIn("icx", {e["chip"] for e in out["cpu"]})
        self.assertEqual({e["rust"] for e in out["rust"]}, {"stable", "1.95", "beta", "nightly"})

    def test_nothing(self):
        out = run("pull_request", "lean/A.lean\n")
        self.assertEqual((out["arches"], out["all"]), ([], False))
        self.assertEqual((out["rust"], out["thumb"], out["cpu"], out["lint"]), ([], [], [], []))

    def test_the_benchmarks_lint_every_target(self):
        out = run("pull_request", "bench/benches/primitives/md5.rs\n")
        self.assertEqual((out["arches"], out["rust"], out["thumb"], out["cpu"]), ([], [], [], []))
        self.assertEqual(out["lint"], run("merge_group")["lint"])

    def test_every_job(self):
        full = run("merge_group")
        # Shared Rust code starts every Rust job, but not the Go module's.
        self.assertEqual(dict(full, go=False), run("pull_request", "src/lib.rs\n"))
        self.assertEqual((full["arches"], full["all"]), (ALL, True))
        # Every architecture has a job, and every job is in one of them.
        jobs = [e for job in ("rust", "thumb", "cpu") for e in full[job]]
        self.assertEqual({e.get("arch", "x86_64") for e in jobs}, set(ALL))
        self.assertTrue(all(e["tests"] for e in jobs))
        # The shards of a CPU, one entry each, with the same runs.
        icx = [e for e in full["cpu"] if e["chip"] == "icx"]
        self.assertEqual([e["shard"] for e in icx], ["1/2", "2/2"])
        self.assertEqual(len({e["runs"] for e in icx}), 1)
        self.assertTrue(all("shards" not in e for e in full["cpu"]))
        matrix = tomllib.loads((CI / "rust_matrix.toml").read_text())
        self.assertEqual(full["lint"], matrix["lint"])

    def test_provider_runs_with_x86_64s_tests_or_its_own_changes(self):
        self.assertIs(run("pull_request", "lean/A.lean\n")["provider"], False)
        self.assertIs(run("pull_request", "crates/verified-garbage-asm-arm/src/md5.rs\n")["provider"], False)
        self.assertIs(run("pull_request", "crates/verified-garbage-asm-x86_64/src/md5.rs\n")["provider"], True)
        self.assertIs(run("pull_request", "src/lib.rs\n")["provider"], True)
        # The provider is shared code: its tests run on every architecture.
        out = run("pull_request", "crates/rustls-verified-garbage/src/kx.rs\n")
        self.assertEqual((out["arches"], out["provider"]), (ALL, True))
        self.assertIs(run("merge_group")["provider"], True)
        self.assertIs(run("push")["provider"], True)

    def test_go_runs_when_its_inputs_change(self):
        for path in ("go/internal/generated/nistec/vg_amd64.s", "go/go.mod",
                     ".github/actions/checkout/action.yml",
                     ".github/actions/sde/action.yml", "ci/sde/futex.S", "ci/sde/index.S", "ci/sde/patch.py",
                     "ci/sde/ternary.S",
                     ".github/workflows/ci.yml",
                     "vectors/nist-cavp/ecc-cdh/KAS_ECC_CDH_PrimitiveTest.txt"):
            with self.subTest(path=path):
                self.assertIs(run("pull_request", path + "\n")["go"], True)
        for path in ("lean/A.lean", "src/lib.rs", "crates/verified-garbage-asm-x86_64/src/md5.rs",
                     "vectors/nist-cavp/sha/SHA256ShortMsg.rsp", "ci/check_mcdt.py"):
            with self.subTest(path=path):
                self.assertIs(run("pull_request", path + "\n")["go"], False)
        self.assertIs(run("merge_group")["go"], True)
        # The merge queue tested the commit, and the job saves no cache.
        self.assertIs(run("push")["go"], False)

    def test_go_starts_no_rust_job(self):
        out = run("pull_request", "go/internal/generated/nistec/vg_amd64.s\ngo/go.mod\n")
        self.assertEqual((out["arches"], out["go"]), ([], True))

    def test_bench_is_whether_the_benchmarks_measure_the_arch(self):
        for event in ("merge_group", "push"):
            out = run(event)
            with self.subTest(event=event):
                for e in out["rust"]:
                    self.assertEqual(e["bench"], e["arch"] in bench_arches.PLATFORMS and "qemu" not in e,
                                     e["name"])
                self.assertTrue(all("bench" not in e for job in ("thumb", "cpu") for e in out[job]))
                # Every benchmarked architecture's dependencies are cached
                # on its benchmarks' platform: by a `rust` job there, or else
                # by `bench-cache` (on a push only).
                cached = {e["arch"] for e in out["rust"] if e["bench"]}
                if event == "push":
                    cached |= {e["arch"] for e in out["bench_cache"]}
                    for e in out["bench_cache"]:
                        platform = {k: v for k, v in e.items() if k not in ("arch", "asm")}
                        self.assertEqual(platform, bench_arches.PLATFORMS[e["arch"]])
                        self.assertEqual(e["asm"], bench_arches.ASM_DIRS.get(e["arch"], e["arch"]))
                    self.assertEqual(cached, set(bench_arches.PLATFORMS))
                else:
                    self.assertEqual(out["bench_cache"], [])

    def test_push_builds_one_job_per_cache(self):
        push, full = run("push"), run("merge_group")
        self.assertEqual((push["arches"], push["all"]), ([], False))
        for job in ("rust", "thumb"):
            self.assertEqual(push[job], [dict(e, tests=False) for e in full[job]])
        self.assertEqual(push["lint"], full["lint"])
        # The CPU jobs, which build the same tests, once per runner
        # architecture and container: the first of each.
        cpu = [dict(e, tests=False) for e in full["cpu"]]
        self.assertEqual(push["cpu"], [e for i, e in enumerate(cpu)
                                       if all(rust_arches.cache_of(e) != rust_arches.cache_of(d)
                                              for d in cpu[:i])])
        self.assertEqual({rust_arches.cache_of(e) for e in push["cpu"]},
                         {rust_arches.cache_of(e) for e in full["cpu"]})
        self.assertEqual({e.get("arch", "x86_64") for e in push["cpu"]},
                         {"x86_64", "x86", "aarch64", "arm"})
        self.assertEqual(len(push["cpu"]), 4)


class Workflow(unittest.TestCase):
    def test_rust_jobs_use_only_rust_scripts(self):
        for name in RUST_JOBS:
            text = job(name)
            with self.subTest(job=name):
                used = set(re.findall(r"ci/[A-Za-z0-9_.-]+", text))
                self.assertTrue(used <= rust_arches.RUST_CI, used - rust_arches.RUST_CI)
                self.assertNotIn(".github/actions/lean-", text)

    def test_every_emulated_entry_has_a_pinned_emulator(self):
        matrix = tomllib.loads((CI / "rust_matrix.toml").read_text())
        pins = tomllib.loads((CI / "qemu.toml").read_text())
        guests = {e["qemu"] for e in matrix["rust"] if "qemu" in e}
        self.assertTrue(guests)
        # Their runners are x86-64 (`qemu-<guest>`, ci/qemu_fetch.py).
        self.assertTrue(all(f"qemu-{g}" in pins["sha256"] for g in guests))
        self.assertTrue(all(re.fullmatch(r"[0-9a-f]{64}", h) for h in pins["sha256"].values()))
        self.assertIn("guest: ${{ matrix.qemu || 'arm' }}", job("rust"))
        self.assertIn('python3 ci/qemu_fetch.py "$GUEST"', (CI.parent / ".github/actions/qemu/action.yml").read_text())

    def test_arm_jobs_take_the_pinned_qemu_arm(self):
        # ci/arm32-run's qemu-arm, on an ARM64 runner without AArch32: the
        # emulator ci/qemu.toml pins, for the ARM64 host and the x86-64 one.
        pins = tomllib.loads((CI / "qemu.toml").read_text())["sha256"]
        self.assertIn("qemu-arm", pins)
        self.assertIn("qemu-arm-aarch64", pins)
        self.assertIn("if: ${{ matrix.qemu || matrix.arch == 'arm' }}", job("rust"))
        self.assertIn("uses: ./.github/actions/qemu\n        with:\n          guest: arm", job("rust-thumb"))
        self.assertIn("if: ${{ matrix.arch == 'arm' }}\n        uses: ./.github/actions/qemu", job("rust-cpu-features"))

    def test_matrix_arches(self):
        matrix = tomllib.loads((CI / "rust_matrix.toml").read_text())
        for job in ("rust", "thumb"):
            for entry in matrix[job]:
                self.assertIn(entry["arch"], ALL)
        for entry in matrix["cpu"]:
            self.assertIn(entry.get("arch", "x86_64"), ALL)

    def test_lint_has_every_platform(self):
        # A target of each platform the `rust` and `thumb` jobs build, and of
        # each Linux one, which lints the benchmarks.
        matrix = tomllib.loads((CI / "rust_matrix.toml").read_text())
        lint = {(e["arch"], e["target"]): e for e in matrix["lint"]}
        for entry in matrix["rust"]:
            os = entry["os"]
            system = "-pc-windows-" if os.startswith("windows") else "-apple-" if os.startswith("macos") else "-linux-"
            with self.subTest(entry=entry["name"]):
                found = [e for (arch, target), e in lint.items() if arch == entry["arch"] and system in target]
                self.assertTrue(found)
                if system == "-linux-":
                    self.assertTrue(any(e.get("bench") for e in found))
        for entry in matrix["thumb"]:
            self.assertIn((entry["arch"], "thumbv7neon-unknown-linux-gnueabihf"), lint)
        self.assertEqual(len(lint), len(matrix["lint"]))
        self.assertTrue(all(e["arch"] in ALL for e in matrix["lint"]))

    def test_only_rust_lint_runs_clippy_and_rustfmt(self):
        text = WORKFLOW.read_text()
        self.assertNotIn("cargo clippy", text)
        self.assertNotIn("cargo fmt", text)
        self.assertIn("python3 ci/rust_lint.py run", job("rust-lint"))
        self.assertIn("if: ${{ needs.rust-arches.outputs.lint != '[]' }}", job("rust-lint"))
        self.assertIn("LINT: ${{ needs.rust-arches.outputs.lint }}", job("rust-lint"))

    def test_rust_checkout_has_the_targets_functions(self):
        # The `rust` job checks out only `crates/verified-garbage-asm-<asm or
        # arch>/` (and every crate's manifest): that must
        # be the target directory whose architecture the entry tests.
        matrix = tomllib.loads((CI / "rust_matrix.toml").read_text())
        for entry in matrix["rust"]:
            with self.subTest(entry=entry["name"]):
                target = entry.get("asm", entry["arch"])
                self.assertEqual(rust_arches.ARCHES.get(target), entry["arch"])
        self.assertIn("/crates/verified-garbage-asm-${{ matrix.asm || matrix.arch }}/", job("rust"))
        self.assertIn("/crates/verified-garbage-asm-*/Cargo.toml", job("rust"))

    def test_only_benchmarked_arches_cache_the_benchmarks_dependencies(self):
        self.assertIn("if: ${{ matrix.bench && (matrix.rust == 'stable' || matrix.rust == 'host') "
                      "&& runner.os == 'Linux' && github.event_name == 'push' }}", job("rust"))

    def test_rust_jobs_test_the_provider(self):
        # The provider is a crate of the workspace: the `rust` jobs run its
        # tests with the library's, and export their coverage.
        self.assertIn("PACKAGES: -p verified-garbage -p rustls-verified-garbage", job("rust"))
        self.assertIn("cargo test --locked $PACKAGES --no-run", job("rust"))
        self.assertIn("ci/export_rust_coverage.py .rust-cov $PACKAGES", job("rust"))

    def test_go_job_runs_when_rust_arches_says(self):
        self.assertIn("if: ${{ needs.rust-arches.outputs.go == 'true' }}", job("go"))
        self.assertIn("go: ${{ steps.arches.outputs.go }}", job("rust-arches"))
        self.assertIn("go", re.findall(r"\w[\w-]*", job("all-green").split("steps:")[0]))
        self.assertIn("needs: go", job("cancel-go"))

    def test_go_job_starts_when_its_scripts_change(self):
        sde = (CI.parent / ".github/actions/sde/action.yml").read_text()
        used = set(re.findall(r"ci/[A-Za-z0-9_./-]+", job("go") + "\n" + sde))
        self.assertEqual({p for p in used if not rust_arches.go_reaches(p)}, set())

    def test_provider_job_runs_when_rust_arches_says(self):
        self.assertIn("if: ${{ needs.rust-arches.outputs.provider == 'true' }}", job("rustls-provider"))
        self.assertIn("python3 ci/rust_lint.py run provider", job("rustls-provider"))
        self.assertIn("rustls-provider", job("all-green"))
        self.assertIn("needs: rustls-provider", job("cancel-rustls-provider"))

    def test_jobs_read_their_matrices(self):
        for name, output in (("rust", "rust"), ("rust-thumb", "thumb"), ("rust-cpu-features", "cpu")):
            text = job(name)
            with self.subTest(job=name):
                self.assertIn(f"if: ${{{{ needs.rust-arches.outputs.{output} != '[]' }}}}", text)
                self.assertIn(f"include: ${{{{ fromJSON(needs.rust-arches.outputs.{output}) }}}}", text)
                self.assertIn("TESTS: ${{ matrix.tests }}", text)
        # Missing timings silently fall back to an empty history in cpu_shards.py.
        self.assertIn("times: ${{ steps.times.outputs.times }}", job("rust-arches"))
        self.assertIn("TIMES: ${{ needs.rust-arches.outputs.times }}", job("rust-cpu-features"))


if __name__ == "__main__":
    unittest.main()
