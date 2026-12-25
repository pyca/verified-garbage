# bench/ only: AArch64 P-384 inversion with the IFMA inversion's scheme

A speed prototype, never a PR. Hand-written, unverified code: it checks whether the scheme of `proto/inv52.c`
(half-delta divsteps on packed words, 18 passes of 26 + 25 steps, an update of f, g, d, e by each pass's
matrix) beats main's AArch64 `vg_inv6` (59-step passes, `vg_divsteps59` and `vg_inv_lin`).

## Files

* `inva64.c`: a port of `inv52.c`, in C. The step is inline asm, and the update is scalar C (`__int128`) in 7 words of 64
  bits. The compiler emits the update as one block after group 1.
* `inva64i.c`: the same, with the update split into pieces between the steps. The compiler regroups the pieces and spills
  (3.3k loads, 2.9k stores), so this version is only a stepping stone.
* `gen_a64.py` → `inva64s.s` (`inva64s_core`) + `inva64s.c` (the C wrapper): the hand-interleaved version. The pass is a
  loop. Each piece of the update sits between two steps: the products (word j of all four numbers) in group 1, and
  the shift by 51 and the subtraction in group 2. Its tail (f·d mod m, times 2^-75) is `inva64.c`'s.
* `vg_inv6_main.s`: main's `vg_inv6`, `vg_divsteps59` and `vg_inv_lin` (`crates/verified-garbage-asm-aarch64/assembly/internal/`),
  made assemblable.
* `tm_a64.c`: the bit-exactness check against `vg_inv6`, and timing with `cntvct_el0` and `clock_gettime`.
* `trace1.c`, `trace.py`, `model.sh`: QEMU traces of one call and the llvm-mca estimate.
* `build.sh`: cross-builds everything (`clang --target=aarch64-linux-gnu`, linked by `aarch64-linux-gnu-gcc -static`).
  To build natively on an Arm machine, run `CC=cc LD_CC=cc ./build.sh`.

## The step

The step takes 10 instructions, all data-independent-timing (on the FEAT_DIT list): TST, ASR (SBFM), EOR (shifted
register, ASR), CSEL, CCMP, SUB, ADD, CSNEG. Its critical path, B to the next B (`tst`, `csel`, `sub`), is 3 cycles:

```
tst  B, #128              // Z = g even
asr  Bh, B, #1
eor  P, A, c, asr #63     // A ^ z
asr  z, c, #63
csel S, P, z, ne          // g odd ? A ^ z : z    (x86: T = g odd ? A : 0, then T ^ z)
ccmp c, #0, #8, ne        // ge <=> c >= 0 && g odd (the swap)
sub  B, Bh, S
csel A, Bh, A, ge
add  c1, c, #1
csneg c, c1, c, lt        // swap ? -c : c + 1
```

x86 tests the swap as `z <u T`. Here it is `c >= 0 && g odd`, which is the same because A has f's odd low bit at bit 6,
so A is never 0.

The update holds the matrix biased, u+ = u + 2^51 ∈ [0, 2^52], so that every product is unsigned (`mul`/`umulh`). It
uses (u x + v y) >> 51 = ((u+ x + v+ y) >> 51) − (x + y), and the top word of f and g (0 or −1) needs no multiply.
d and e are divided by 2^51 by Montgomery (t = low word · (−1/m) mod 2^51). The result is x^-1 · start · 2^-75, as
`vg_inv6` gives it.

**Missing from vg's AArch64 model** (`TCB/AArch64/Isa.lean`). All are DIT data-processing instructions:

* ASR (immediate), i.e. SBFM, and SXTW (also SBFM)
* EOR (shifted register) with ASR (the model has only ROR shifts)
* ADD/SUB (shifted register) with LSL (the model has no shift)
* MSUB
* ORR and EOR (immediate) with a register source (the model has AND (immediate) and ORR with XZR)

The step needs only the first two. Without them it takes about 13 instructions, like `vg_divsteps59`'s.

## Results

**Correctness:** under QEMU (`qemu-aarch64 ./tm_a64 -c`, and the same for `tm_a64i` and `tm_a64s`), all three versions
match main's `vg_inv6` bit for bit on 20,000 inputs, alternating mod p-384 and n-384. The inputs include x = 1, 2, 0
and m − 1. `vg_inv6` itself was checked in Python on one input, as x^-1 · start · 2^-75 mod p.

**Timing: not measured.** No Arm hardware was available: the container is x86-64, and only QEMU ran the code. QEMU's
timings (−14%) mean nothing. Instead, `model.sh` gives llvm-mca 18 estimates, in cycles per call: one QEMU trace per
function, branches left out, on LLVM's core models. `noalias=true` lets every load run without waiting for older stores.
That flatters `vg_inv6`, which passes all its intermediates through memory. `noalias=false` makes every load wait for
older stores, which is too pessimistic for both.

| core model | vg_inv6 | inva64 (C) | inva64s (asm) | asm, noalias=false |
|---|---|---|---|---|
| Neoverse N1 | 12541 | −2.0% | −3.3% | −16.4% |
| Neoverse N2 | 6197 | −12.1% | −16.9% | −26.4% |
| Neoverse V1 | 6819 | −21.0% | −23.9% | −29.9% |
| Neoverse V2 | 5224 | +0.1% | −19.1% | −25.4% |
| Cortex-A76 | 11277 | −21.1% | −26.2% | −32.4% |
| Apple M1 | 11321 | −27.0% | −35.3% | −35.1% |
| Cortex-A55 | 27964 | −27.7% | −15.2% | −15.2% |
| Cortex-A510 | 23562 | −22.5% | −12.0% | −11.9% |

* Dynamic instructions per call: `vg_inv6` 28,043 (586 branches), `inva64s` 22,021 (39 branches). Multiplier
  operations: 2,610 against 3,199. Steps: 885 against 918.
* Neoverse N1 has one integer multiply pipe, and the new version's extra multiplies cancel its gain there (mca: M-pipe
  pressure 26%).
* On wide cores the C block version stalls on a full reorder buffer (V2: 93% of dispatch stalls). The step chain
  retires slowly, and the update cannot get ahead of it. Interleaving by hand fixes that (V2: +0.1% → −19.1%).
* Code size: `vg_inv6` is 2,368 bytes, plus `vg_divsteps59` (3,712) and `vg_inv_lin` (128), which `vg_inv4/5/8/9` and
  RSA share. `inva64s_core` is 6,688 bytes (the last update is emitted a second time, straight-line) plus a 1,336-byte
  C tail.

## Measured: the Benchmarks workflow on GitHub's AArch64 runner

The prototype was spliced into the generated crate in place of `vg_inv6`'s body, on branch
`bench/p384-inv-aarch64-splice` (commit 5d8d999, on main c89dfc9). Under QEMU it passes the library's P-384 and
brainpoolP384r1 tests (Wycheproof, CAVP, RFC 6979, RFC 7027). One run measured it against main:
https://github.com/pyca/verified-garbage/actions/runs/51695734805 (arches=aarch64, modules=ec_p384). The runner's
CPU is part 0xd49, Neoverse N2. Each result is the fastest of 8 copies of the binary; the copies spread by ≤ 0.3%.

| benchmark | main | prototype | change |
|---|--:|--:|--:|
| `ec_p384_public_key/97` | 21.19 µs | 20.50 µs | 3.2% faster |
| `ecdh_p384/48` | 112.30 µs | 110.93 µs | 1.2% faster |
| `ecdsa_p384_sha384_sign/64` | 26.80 µs | 25.45 µs | 5.0% faster |
| `ecdsa_p384_sha384_sign/1024` | 27.54 µs | 26.20 µs | 4.9% faster |
| `ecdsa_p384_sha384_sign/16384` | 38.79 µs | 37.44 µs | 3.5% faster |
| `ecdsa_p384_sha384_verify/64` | 119.46 µs | 118.10 µs | 1.1% faster |
| `ecdsa_p384_sha384_verify/1024` | 120.79 µs | 119.47 µs | 1.1% faster |
| `ecdsa_p384_sha384_verify/16384` | 131.40 µs | 130.06 µs | 1.0% faster |

The `VG_CPU_FEATURES=none` job gave the same differences: 0.68, 1.36, 1.36–1.37 and 1.33–1.37 µs.

The saving is the same in absolute terms everywhere: 0.69 µs for key generation, which inverts once, and 1.35–1.37 µs
for ECDH, signing and verifying, which invert twice. That is about 0.68 µs per inversion, or about 2,300 cycles if
the runner clocks at 3.4 GHz (assumed, not read from the runner). This run did not measure `vg_inv6` on its own, so
the percentage gain on the inversion itself is unknown. The models put `vg_inv6` at 6,200 to 14,600 cycles on N2, so
the gain is somewhere between 16% and 37%. The gain on whole operations is 1–5%.

## Judgment

The models predict a 17–35% gain on the wide out-of-order cores (Neoverse N2/V1/V2, Cortex-A76/X1, Apple M1), a
smaller one on little cores, and nothing on Neoverse N1. That is close to x86's −22% on Zen 5. It is not a
measurement, and llvm-mca handles `vg_inv6`'s memory round trips poorly. The Neoverse N2 run (above) confirms a real gain: about 0.68 µs per inversion,
which is 1–5% of whole P-384 operations. Whether that is worth a formalization and two TCB instructions is a judgment
call. The gain is real but small at the operation level. It might be larger on V1/V2 and Apple M cores, where the
models predict more; those were not measured. `./tm_a64s` would give the inversion's own speed. Formalizing it would first need a TCB PR adding ASR (immediate) and EOR (shifted
register, ASR) to the model, with the measured gain as justification; the other missing forms have cheap workarounds.
A NEON update was not tried: on N1 the scalar version ties, and elsewhere it already wins.
