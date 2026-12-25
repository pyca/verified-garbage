# P-384 inversion: the IFMA scheme with a scalar update (bench/ only, unproven, never a PR)

`gen_scalar.py` generates the inversion of `inv52.c`/`gen.py` (DOIT steps, 18 passes of 26 + 25, the step code
identical up to register names) with the per-pass update of f, g, d, e in 7-word two's complement integers:
`MUL=mulx` (BMI2 + ADX, as vg's ADX variant) or `MUL=mul` (baseline x86-64). The matrix entries are stored biased,
a = u + 2^51 in [0, 2^52], so all products are unsigned mod 2^448:
f' = ((a f + b g) >> 51) - f - g, d' = ((a d + b e + t m) >> 51) - d - e, t = (a d + b e)(-1/m) mod 2^51; |d| < 19 m.
Each output is one piece (about 64 instructions for f', g', 89 for d', e'), placed among the steps (`PLACE`).

    MUL=mulx PLACE=1:10,1:25,2:15,2:24 python3 -I proto/gen_scalar.py > x.s
    gcc -O2 -w -no-pie -o tm proto/tm.c x.s proto/inv6.s && ./tm

Both are bit-exact with vg_inv6 on tm.c's 20,000 cases (mod p and n).

## Intel Xeon (Emerald Rapids, family 6 model 207, core ~3.2 GHz, TSC 2.1 GHz; a VM), best of 20,000, TSC

| version | vs vg_inv6 (6 runs) | text bytes |
|---|---|---|
| vg_inv6 (reference, ~4430 TSC) | 0 | 7360 |
| IFMA, gen.py DOIT | -13.3 .. -15.7% | 8483 |
| scalar, mulx/adcx/adox | -2.6 .. -3.4% | 14133 |
| scalar, baseline mul/adc | -3.2 .. -4.3% | 15635 |
| steps and boundaries alone, no update (wrong results) | -19 .. -22% | |

The scalar update takes 306 instructions a pass (mulx: 68 mulx, 76 adcx/adox, 24 adc, 48 sbb, 26 shrd), against the
steps' 765. On this core it barely overlaps with the step chain: f'/g' pieces cost about 3 points each, d'/e' about 7
(dropping pieces one at a time). Not the front end: the same number of 1- or 8-byte nops in their place costs
nothing. Not mainly the carry chains on ports 0/6: turning adc/adcx/adox/sbb into add/sub gains only 1-2 points.
Most likely Intel's port binding at allocation, which queues some of the chain's cmp/cmov/sub behind mulx and
adds. Placement (9 layouts tried) moves it by about 3 points, no more.

Not measured: Zen 5, where the IFMA comparison was made; its scheduling differs and could hide more of the update.

# The AVX2 update (gen_avx2.py, gen_avx2b.py)

crypto-notes' form "lanes" (note 2, bench/ablations/methods/invert.h): f, g, d, e in the 64-bit lanes of 13 limbs of
30 bits, the matrix scaled to 2^60 as lo + 2^30 hi, vpmuldq; AVX2 only (no BMI2, ADX), generic in the modulus, the
steps gen.py's DOIT step. Bit-exact with vg_inv6 on tm.c's 20,000 cases and on crypto-notes' slow.txt (372 cases:
each slow input, its negative and its half, mod p and n). gen_avx2b.py adds, each measured:

| change | vs vg_inv6 (local, Emerald Rapids) |
|---|---|
| gen_avx2.py: the update in AVX2 lanes, pieces spread evenly | -14 .. -18% |
| next low words from F L + v2 J (constants made in group 2), low 128 bits read in the next pass | +0 (steps alone -1.3) |
| pieces 0..5 three steps apart, gamma after them | -17.7% |
| prologue in vector registers | -18.4% |
| the first pass starts at its second group: 25 + 17 x 51 = 892 >= 885 steps | -20.0% |
| piece sums off the carry chain | -20.4% |
| the matrix vectors built in registers (8 stores of quadwords did not forward to 2 loads of 256 bits) | -22.3% |

Tried and dropped: a step with the counter's sign folded into A (3-cycle chain, 22 instructions): 5.5 cycles a step,
against 4.15 for the DOIT step in place.

proto/inv52_avx2.s: 9464 bytes of text (vg_inv6 with its callees: 7360), 0.2% of the x86-64 crate's text.

CI (Benchmarks workflow, run 51718803127; VG_CPU_FEATURES=avx,avx2,bmi1,bmi2,adx, the AVX2 callers; AMD EPYC 7763):
ec_p384_public_key -5.5%, ecdh_p384 -2.1%, ecdsa_p384_sha384_sign/64 -8.1%, verify/64 -1.9%.

## Further (local, Emerald Rapids)

| change | vs vg_inv6 |
|---|---|
| the matrix M2 M1 by vpmuldq in 128-bit lanes (scalar work costs the steps' ports; vector work barely) | -22.8% |
| tried: 13-instruction step (B halved, c negated in place) | slower (+3%) |
| tried: fh, gh from this pass's limbs and M in scalar at the boundary (not waiting for the update) | slower (+2.5%) |
| tried: loop aligned to 64; the Montgomery terms dropped (timing only: they cost nothing measurable) | no change |

Where the time goes (timing-only variants): 892 steps at ~4.15 cycles (in place) ~ 3700 cycles; per pass ~7 cycles
of boundary chain, ~4 of hand-over, ~8 for the matrix's instructions, ~8 for the update's (~280 vector instructions),
~6 for the side work; ~150 cycles fixed. A second, independent chain of steps interleaved adds ~25%: two inversions
in one function (ECDSA signing has one mod p and one mod n, independent) would cost ~1.4x one.
