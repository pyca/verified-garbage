# P-384 AVX2 (16,6,4): structural mul4/sqr4 alternatives (agent-avx2alt)

Scratch: /tmp/claude-0/s/046297993360/scratchpad/agent-avx2alt-scratch (gen.py = Python generator of text asm from v6's
disassembly; iv.py = agent-avx2's interval tool + vperm2i128/vpshufd; probe.py; check.sh = harness vs Python reference;
lt.sh = local min-of-N timing). Worktree wt6 (branch bench/p384-avx2-1664-v6-sqr), wtbase (v6).

## Counted and ruled out (instruction counts per product of four, vs mul4n 822)
- Radix 2^30, 13 limbs, Montgomery (p = -1 mod 2^32 so m = c & M), comb kept in 8x48: entry conversion 8x48 -> 13x30
  (normalise + pieces + carry chain) ~2x99, products 169 mul + 144 add, 25 column stores + 25 loads, 14 bias adds
  (AVX2 has no vpsraq, so negative columns need a bias), 13 Montgomery steps x 11, output carry 39, exit 13x30 -> 8x48 ~40
  = ~822: no gain. Native 13x30 everywhere (no conversions): ~706 (-14%), but every glue add/sub becomes 13 ops instead of
  8 (+63% glue), the table/point conversion and all Lean glue would change: not prototyped; by count roughly -5% pk at best
  and the largest rewrite of all options.
- Radix 2^28, 14 limbs, Montgomery, 8x48 interface: ~808. Radix 2^30 Solinas (unaligned 2^390 fold needs a full column
  carry pass first): reduce ~242 vs Montgomery ~196: worse.
- Karatsuba: agent-avx2 counted ~852 (memory traffic of 16 ymm); not redone.
- Mixed radix (2^32 x 2^24 operands) gives no common columns: impossible.

## Built: aligned chains + sqr4n (one product of four per comb step becomes a square of four)
The step packed chain 1 one level behind chain 0, so each call held 2 squares. With both chains at the same level the
madd's levels are {U2,S2} {PP,RR} {PPP,Q,ZZ'} {ZZZ',YPPP,R(Q-X')} = 2,2,3,3 products per chain:
  c1 mul4n [ZZ_A,ZZZ_A,ZZ_B,ZZZ_B]x[x_A,y_A,x_B,y_B]; c2 sqr4n [P_A,R_A,P_B,R_B]^2;
  c3 mul4n [P_A,X_A,ZZ_A,P_B]x[PP_A,PP_A,PP_A,PP_B]; c4 [X_B,ZZ_B,ZZZ_A,Y_A]x[PP_B,PP_B,PPP_A,PPP_A];
  c5 [R_A,ZZZ_B,Y_B,R_B]x[Q_A-X3_A,PPP_B,PPP_B,Q_B-X3_B]. Same formulas (same expression shapes) as main's glue.
Glue: 65 instr/limb (520/step) + 16 to copy chain B's entry, vs v6's step ~92/limb.
sqr4n = main's sqr4 (136 vpmuludq) with mul4n's lazy split (2^52 bias, no carry pass) and output carry: 571 instr vs mul4n 822.
Phase 1's first step skips c1 (ZZ = ZZZ = 1: [U2,S2] = [x,y]): 74+80 step calls (31 sqr4n) + dbl2 x2 10 + dbl3 3 + sum 5.
Interval check (whole mul_base with the new step and sqr4n): 0 violations. 612/612 keys vs Python (300 random + edges, x2 configs);
cargo test p384 (Wycheproof) passes under avx,avx2,bmi1,bmi2,adx and avx,avx2,bmi1,bmi2.
Local (Intel Xeon 2.1 GHz VM, min of 15): v6 18.77 us, v6-sqr without the first-step skip 17.65, with it 17.54 (-6.6%).

## Measured (base = main 335d893dd2, same job)
Code bytes (symbol sizes incl. 64-byte alignment): v6 mul_base 16,128 + step 5,120 = 21,248; v6-sqr mul_base 14,528 + step 512
+ steptail 3,392 + sqr4n 3,584 = 22,016 (+768 B vs v6; sqr4n is a comb-only copy like mul4n). Net vs main ~ -37.0 KB (v6's ~-37.8 KB + 768 B).
Calls: 4 mul4n + 1 sqr4n per step (31 sqr4n), 172 products of four in all (v6: 175 mul4n).
| idea | branch | mul4 instr | net bytes vs main | pk | sign 64 / 1024 / 16384 | config | CPU | run |
|---|---|---|---|---|---|---|---|---|
| v6 + aligned chains, sqr4n per step | bench/p384-avx2-1664-v6-sqr (3a2c59dbb7) | mul4n 822, sqr4n 571 | ~-37.0 KB | 17.481->16.731 -4.29% | -2.77 / -2.81 / -1.76% | avx,avx2,bmi1,bmi2,adx | EPYC 9V74 (Zen4) | 49061868119 |
| same | same | same | same | 20.794->20.677 -0.56% | -0.49 / -0.56 / -0.29% | avx,avx2,bmi1,bmi2 | EPYC 7763 (Zen3) | 49061868119 |
| same | same | same | same | 13.641->12.922 -5.27% | -3.62 / -3.50 / -1.80% | avx,avx2 | EPYC 9V45 (Zen5) | 49061868119 |
| same | same | same | same | 18.054->17.380 -3.73% | -2.89 / -2.81 / -1.45% | avx,avx2,bmi1,bmi2,adx,avx512fp16 | Xeon 6975P-C (GNR) | 49062082368 |
(the run's second fp16 job drew an AMD runner and measured nothing.)
Not built: the same trick in dbl2 (X^2 - ZZ^2 instead of (X-ZZ)(X+ZZ) makes the first level 3 squares per chain -> one
sqr4n per paired doubling, 2 in all, ~-0.3% by count) and in main's (32,6,2) comb (it would gain there too).

## Spec for the Lean port
/tmp/claude-0/s/046297993360/scratchpad/agent-avx2alt-scratch/v6sqr_spec.md (sections: comb, mul4n/sqr4n, interval tables, differences from main).
Exact texts in spec/; per-site intervals spec/sites.json (sites.py), leaf boxes leaf.py. Worktree wt6 removed; branch kept.
