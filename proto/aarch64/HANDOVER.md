# Handover: AArch64 P-384 field inversion prototype

## What was asked

This was a speed experiment only: hand-written, unverified code on `bench/` branches, never a PR, under CLAUDE.md's
exception for speed prototypes (the `benchmarking` skill). The question was whether the AArch64 P-384 field inversion
`vg_inv6` gets faster with the scheme of the new x86-64 IFMA inversion, which is 22% faster than x86-64 `vg_inv6` on
Zen 5. AArch64 `vg_inv6` is used by P-384 and brainpoolP384r1 ECDH, ECDSA and EC key generation.

The scheme:

- **Steps:** half-delta divsteps on packed words, 18 passes of 26 + 25 steps (918 in all; the 885-step bound is already
  proven).
- **Update:** after each pass, f, g, d and e are updated by that pass's 2×2 matrix. f and g are divided exactly by
  2^51; d and e by a Montgomery division mod m.

The tasks:

1. Port the steps to AArch64 using only data-independent-timing (DIT) instructions, with a scalar
   `mul`/`umulh`/`adds`/`adcs` update. A NEON update was optional.
2. Check it bit-exact against main's `vg_inv6` on 20,000 inputs mod p and mod n, including 0, 1, 2 and m−1.
3. Time both on Arm hardware.
4. Report code size, say whether it is worth formalizing, and list the instructions missing from vg's AArch64 model.
5. Push to `bench/p384-inv-aarch64`.

Later the user approved one Benchmarks workflow run on the AArch64 runners, with the prototype spliced into
`vg_inv6`.

The source material is on `bench/p384-comb-kara` in `proto/`: `inv52.c` (the C prototype of the scheme), `gen.py`,
`inv52l.s` and `tm.c`.

## Branches

**`bench/p384-inv-aarch64`** (based on `bench/p384-comb-kara`). The work is in `proto/aarch64/`; `README.md` there has
every detail and number.

| File | What it is |
|---|---|
| `inva64.c` | C port: step in inline asm, update in scalar C with `__int128`, emitted by the compiler as one block |
| `inva64i.c` | C with the update split up between steps; the compiler bunches it back and spills, so it is only a stepping stone |
| `gen_a64.py` → `inva64s.s`, plus `inva64s.c` | Hand-interleaved assembly; this is the version to use |
| `tm_a64.c` | Bit-exactness check and timing harness |
| `trace1.c`, `trace.py`, `model.sh` | QEMU instruction traces fed to llvm-mca for estimates |
| `build.sh` | Cross-build; on an Arm machine use `CC=cc LD_CC=cc ./build.sh` |
| `vg_inv6_main.s` | Main's AArch64 `vg_inv6`, `vg_divsteps59` and `vg_inv_lin`, made assemblable |

**`bench/p384-inv-aarch64-splice`** (commit 5d8d999, on main c89dfc9). Only
`crates/verified-garbage-asm-aarch64/src/internal/vg_inv6.rs` changes: its body is the hand-interleaved prototype.
The user asked to keep this branch for now. The skill says `bench/` branches are deleted once measured.

## Design

**The step** is 10 DIT instructions, and each step waits 3 cycles on the previous one:

```
tst  B, #128
asr  Bh, B, #1
eor  P, A, c, asr #63
asr  z, c, #63
csel S, P, z, ne
ccmp c, #0, #8, ne
sub  B, Bh, S
csel A, Bh, A, ge
add  c1, c, #1
csneg c, c1, c, lt
```

x86 decides the swap with `z <u T`. Here it is "c ≥ 0 and g odd", which gives the same answer because A always has
f's odd low bit at bit 6.

**The update** stores the matrix entries plus 2^51, so every product is unsigned:
(u·x + v·y) >> 51 = ((u⁺·x + v⁺·y) >> 51) − (x + y). The top word of f and g (0 or −1) needs no multiply. d and e use
a Montgomery t = (low word · −1/m) mod 2^51.

**Interleaving matters.** With the update emitted as one block after the steps, the core stalls on a full reorder
buffer: the step chain retires slowly and the update can't get ahead of it. Putting the update's pieces between the
steps by hand fixes that.

**The result** is x⁻¹·start·2⁻⁷⁵ mod m, the same as `vg_inv6`. The final reduction and scaling is C code
(`inva64s.c`).

## Results

### Correctness

- All three versions match main's `vg_inv6` bit for bit on 20,000 inputs under QEMU (mod p and mod n, including
  x = 0, 1, 2 and m−1).
- `vg_inv6` itself was checked in Python on one input.
- With the prototype spliced in, the library's P-384 and brainpoolP384r1 tests pass under QEMU (Wycheproof, CAVP,
  RFC 6979, RFC 7027).

### Measured on hardware

One Benchmarks run: https://github.com/pyca/verified-garbage/actions/runs/51695734805 (arches=aarch64,
modules=ec_p384, groups `ecdh_p384`, `ec_p384_public_key`, `ecdsa_p384_sha384_sign`, `ecdsa_p384_sha384_verify`).
The runner is a Neoverse N2 (CPU part 0xd49).

| Benchmark | main | Prototype | Change |
|---|--:|--:|--:|
| `ec_p384_public_key/97` | 21.19 µs | 20.50 µs | 3.2% faster |
| `ecdh_p384/48` | 112.30 µs | 110.93 µs | 1.2% faster |
| `ecdsa_p384_sha384_sign/64` | 26.80 µs | 25.45 µs | 5.0% faster |
| `ecdsa_p384_sha384_sign/16384` | 38.79 µs | 37.44 µs | 3.5% faster |
| `ecdsa_p384_sha384_verify/64` | 119.46 µs | 118.10 µs | 1.1% faster |
| `ecdsa_p384_sha384_verify/16384` | 131.40 µs | 130.06 µs | 1.0% faster |

- The `VG_CPU_FEATURES=none` job gave the same differences.
- The saving is about 0.68 µs per inversion: key generation inverts once, and ECDH, signing and verifying invert
  twice. That is about 2,300 cycles if the runner runs at 3.4 GHz, which was assumed rather than read.
- `vg_inv6` was not timed on its own, so the inversion's own percentage gain is unknown. The models put it between
  16% and 37% on N2.

### Model estimates (llvm-mca)

- Before the hardware run, the models predicted the hand-interleaved version 17–35% faster on wide cores
  (Neoverse V1/V2/N2, Cortex-A76, Apple M1).
- On Neoverse N1 the prediction is about −3%. N1 has a single multiply unit, and the prototype does more multiplies:
  3,199 against 2,610.
- Dynamic instructions per call: 22,021 against 28,043.

### Code size

- Prototype: 6,688 bytes of assembly plus a 1,336-byte C tail.
- `vg_inv6`: 2,368 bytes, plus `vg_divsteps59` (3,712) and `vg_inv_lin` (128), which other functions share.

### Instructions missing from vg's AArch64 model

In `lean/VerifiedGarbage/TCB/AArch64/Isa.lean`; all are on the DIT list:

- `asr` with an immediate, and `sxtw` (both encoded as SBFM)
- `eor` with an `asr`-shifted register
- `add`/`sub` with an `lsl`-shifted register
- `msub`
- `orr`/`eor` with an immediate and a register source

The step needs only the first two; without them it would take about 13 instructions, like `vg_divsteps59`'s.

## Open items

1. **Whether to formalize.** The gain is real but 1–5% at the operation level. Formalizing would first need a TCB PR
   adding `asr` (immediate) and the `asr`-shifted `eor`, justified by a measurement, then the implementation PR.
2. **The inversion's own speed is unmeasured.** Running `./tm_a64s` on an Arm machine would give it. Neoverse V1/V2
   and Apple M were not measured; the models predict larger gains there.
3. **A NEON update was not tried.**
4. **An undelivered message.** Another session (`session_015ajQWur11VfRyCRNEv3CvY`) asked for the benchmark run and
   its results. The report to it failed because that session requires a trusted device, so the user has to pass it on.
5. **`bench/p384-inv-aarch64-splice` is kept on purpose** at the user's request; delete it once it's no longer needed.
