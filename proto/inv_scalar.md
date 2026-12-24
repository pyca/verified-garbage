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
