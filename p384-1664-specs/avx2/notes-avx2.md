# P-384 AVX2 (16,6,4) comb: notes (agent-avx2)

Configs that run `vg_p384_mul_base_avx2_noadx`: any with avx,avx2 and no avx512ifma
(pk/sign `_avx2` need only AVX|AVX2). Runs use `avx,avx2,bmi1,bmi2` and `avx,avx2,bmi1,bmi2,adx`
(identical code). NOTE: each job lands on a random runner (seen: AMD EPYC 7763 = Zen 3,
Intel Xeon 6973P-C = Granite Rapids, AMD EPYC 9V45 = Zen 5): compare base/head within a job only.

Scratch: /tmp/claude-0/s/046297993360/scratchpad/agent-avx2-scratch (Lean printers *.part, try.sh, dispatch*.sh, fetch.py)
Worktree: /tmp/claude-0/s/046297993360/scratchpad/agent-avx2

## Facts found
- mul4 (AVX2) is a plain product mod p on the stored limbs: the identity second factor is the
  integer 1, not sigma (continuing an accumulator needs [x,y,0,Y]x[ZZ,ZZZ,1,1]).
- Bits layout from the IFMA prototype works: bits of B at 7168, each phase copies its 2 rounds to TB.

## v1 (correct (16,6,4), naive): bench/p384-avx2-1664-v1, run 49051615982
  Zen3 (7763): pk 20.790 -> 22.328 us (+7.40%), sign/64 +5.61%
  GNR (6973P-C): pk 18.013 -> 19.589 us (+8.75%), sign/64 +6.53%
  mul4 calls: main 166, v1 183 (+17).

## Results table (pk/sign: base main -> head, % ; within one job)
bytes = mul_base_avx2_noadx code bytes (main 17,994) + comb table (main HCOMB6 98,304; HCOMB4 49,152)

| idea | branch | bytes (code+table) | pk | sign 64 / 1024 / 16384 | CPU | run |
|---|---|---|---|---|---|---|
| v1 naive (16,6,4), 4 separate dbls, 2 inlined loops | bench/p384-avx2-1664-v1 | 36,932 + 49,152 (-30.2 KB vs main) | 20.790->22.328 +7.40% | +5.61 / +5.23 / +3.04% | AMD EPYC 7763 (Zen3) | 49051615982 |
| v1 | same | same | 18.013->19.589 +8.75% | +6.53 / +5.72 / +3.18% | Xeon 6973P-C (GNR) | 49051615982 |

Note: v1's code is +18.9 KB (the step loop is emitted twice, doublings inlined 5x): next versions call one shared step function.
| v2b: paired doublings (A,B in 5 mul4 per pair, 20/20 lanes), shared step + dbl2 functions | bench/p384-avx2-1664-v2b | 16,068+4,973+5,688 = 26,729 code + 49,152 (-40.4 KB vs main) | 23.937->25.192 +5.24% | +5.47 / +4.69 / +3.03% | Xeon Platinum 8573C (EMR) | 49052771189 |
| v2b | same | same | 17.450->18.352 +5.17% | +3.64 / +3.45 / +1.91% | AMD EPYC 9V74 (Zen4) | 49052771189 |

### Roofline in products (lane-products / 4 = mul4 calls)
Useful products: madd 10; doubling 10 (9 + ZZ*sigma, needed since ZZ is kept /R); first entries 4+2; continuation 2; sum 18.
- main (32,6,2): 62 madd*10 + 6 + 10 + 18 = 654 -> bound 164 mul4; actual 166 (2 calls of unused lanes).
- (16,6,4): 62*10 + 6 + 4 dbl*10 + 2 + 10 + 18 = 696 -> bound 174; v1 183 (9 over), v2b 177 (3 over:
  phase tails' P5 half-empty x2, last dbl 10/16 lanes, sum 18/20).
The (16,6,4) shape itself costs +42 products = +10.5 mul4 over main: the 4 extra doublings.

### Roofline parts (pk, base = mul_base with only init+toR "fixed"; timing-only branches bench/p384-avx2-roof-*)
| part | run | CPU | fixed | with part | per unit |
|---|---|---|---|---|---|
| 172 dependent mul4 | 49052626776 | EPYC 7763 (Zen3) | 3.510 | 16.577 | 76.0 ns/mul4 |
| 172 independent mul4 (inputs reloaded) | 49052637795 | EPYC 9V74 (Zen4) | 2.935 | 14.303 | 66.1 ns/mul4 |
| 64 selections, HCOMB6 (main) | 49052649631 | Xeon 6975P-C (GNR) | 2.313 | 4.722 | 37.6 ns/point |
| 64 selections, HCOMB4 | 49052661114 | Xeon Plat. 8573C (EMR) | 3.067 | 6.507 | 53.8 ns/point |
| main full comb | 49052671920 | Xeon 6975P-C (GNR) | 2.320 | 17.994 | comb = 15.67 us |
| v3: v2b + chain 1's entry selected one step ahead (off the critical path) | bench/p384-avx2-1664-v3 | 16,350+5,101+5,688 = 27,139 + 49,152 (-40.0 KB) | 14.765->15.497 +4.95% | +3.90 / +3.53 / +2.30% | EPYC 9V45 (Zen5) | 49053189892 |
| v3 | same | same | 17.458->18.326 +4.97% | +3.54 / +3.33 / +1.90% | EPYC 9V74 (Zen4) | 49053189892 |
(roofline: v2b and v3 make 177 mul4 calls vs bound 174; main 166 vs 164)

### Main's pk decomposed (base = main with checks off, head = main with one part removed; same job)
| removed | run | CPU | main | without | part |
|---|---|---|---|---|---|
| 64 point selections | 49052991157 | EPYC 7763 (both jobs) | 20.809 | 18.328 | 2.48 us = 11.9% (38.8 ns/point) |
| 166 mul4 calls | 49053002711 | Xeon 6973P-C | 18.142 | 5.936 | 12.21 us = 67.3% (73.5 ns/mul4) |
| 166 mul4 calls | 49053002711 | EPYC 9V74 | 17.469 | 6.592 | 10.88 us = 62.3% (65.5 ns/mul4) |
| mul4 + selections (glue+fixed left) | 49053013328 | EPYC 7763 | 20.814 | 5.621 | glue+fixed 27.0%; fixed alone (rfixed, other job) 3.51 -> glue ~2.1 us ~10% |
| vector glue (only calls left) | 49053024212 | Xeon 8573C / 6975P-C | 24.795 / 18.612 | 23.017 / 16.953 | 7.2% / 8.9% |
Parts add up (Zen3: 3.51 fixed + 2.48 sel + ~12.6 mul4 + ~2.1 glue = 20.7 vs 20.8): the comb runs serially, little overlap.
mul4 in the comb costs what a dependent chain of mul4 costs alone (76 ns on Zen3), i.e. the comb is at the mul4-count roofline
times the dependent-mul4 latency. mul4 is 843 instr (256 vpmuludq, 493 other ALU): 749 ALU/4 pipes = 187 cyc on Zen3 (~57 ns at 3.3 GHz),
so mul4 itself runs at ~75% of its port bound. Selection: 256 ALU ops/point (8/entry) /4 pipes = 64 cyc ~20 ns vs 38.8 measured.
v3 vs v2b: selecting chain 1 a step ahead moved pk by -0.2% on the one CPU both ran on (Zen4: +5.17% -> +4.97%): the point's latency is not on the critical path.
| v3 + selection by vpblendvb (hand-written point; 5 ALU ops/entry instead of 8) vs v3 | bench/p384-avx2-1664-v3-selblend | +0 code | vs v3: -0.97% | -0.79 / -0.74 / -0.37% | EPYC 9V74 (Zen4) | 49053592273 |
| same | same | same | vs v3: -0.69% | -0.42 / -0.47 / -0.19% | EPYC 7763 (Zen3) | 49053592273 |
| v3 + selection masks 4 per compare (vpshufd), vs v3 | bench/p384-avx2-1664-v3-selshuf | +0 | vs v3: -0.01% | -0.04 / -0.01 / -0.07% | EPYC 7763 | 49053608078 |
| same | same | same | vs v3: +3.33% (noisy job: sign/1024 -8.99%) | +0.01 / -8.99 / -3.69% | Xeon 8573C | 49053608078 |
(vpblendvb on Intel not yet measured; it is 3 uops on Golden Cove-class cores.)

### Weaving selection into mul4 (coordinator idea 1), measured as an upper-bound timing test
Branch bench/p384-avx2-roof-weave: main (checks off) with the 64 point calls removed, and every mul4 replaced by a copy with
13 entries of a fake selection woven in (per 32-byte vector: load idx, vpcmpeqd with a constant, vpand with the table entry,
vpor into a memory accumulator, store; registers chosen from mul4's free ymm by liveness: mul4 leaves only 1-3 ymm free
for most of its length (ymm15 is its mask), so selection accumulators cannot live in registers). 166*13 = 2158 entries ~ 64*32 = 2048 real.
| comparison | run | CPU | base | head | delta |
|---|---|---|---|---|---|
| woven vs main | 49054120108 | EPYC 7763 (both jobs) | 20.794 | 20.599 | -0.94% |
| woven vs main without selections | 49054140912 | Xeon 6975P-C | 15.735 | 17.919 | +13.88% |
| woven vs main without selections | 49054140912 | EPYC 9V74 | 15.352 | 17.323 | +12.84% |
Selection as separate calls costs 11.9% (Zen3, 49052991157); woven it still costs ~13%: mul4 leaves no idle issue slots or
registers for it on AVX2 (unlike the baseline's scalar mulx code, whose call/save overhead the baseline weave removed). AVX2 mul4
calls save nothing (ymm only), so there is no save overhead to recover. Conclusion: weaving recovers ~1% at most on AVX2.
| main with every mul4 call inlined (measurement; 103,802 B code) | bench/p384-avx2-main-inlmul4 | +85.8 KB | 13.786->17.456 +26.62% | +23.71 / +21.60 / +12.29% | EPYC 9V45 (Zen5) | 49054398663 |
| same | same | same | 20.807->25.581 +22.95% | +17.18 / +16.54 / +9.80% | EPYC 7763 (Zen3) | 49054398663 |
(inlining mul4 loses: code no longer fits the uop cache/L1i; calls cost nothing measurable here: keep one mul4 function.)
| v4: v3 + plain-form HCOMB4 (x, not xR), true ZZ/ZZZ: no start product, 3-product final doubling, sum with 1 not rho | bench/p384-avx2-1664-v4 | 15,574+5,101+5,688+2,100 = 28,463 code (main 17,994+2,100) -> net -40.8 KB with the table | 17.950->18.876 +5.16% | +3.76 / +3.57 / +2.16% | Xeon 6975P-C (GNR) | 49054613417 |
| v4 | same | same | 20.803->21.809 +4.84% | +3.75 / +3.46 / +2.02% | EPYC 7763 (Zen3) | 49054613417 |
(roofline v4: 175 mul4 calls vs bound 172 with plain repr (madd 10, dbl 9, start 2, cont 2, sum 17))
| v4 + vpblendvb selection | bench/p384-avx2-1664-v4-selblend | same as v4 | 14.718->14.874 +1.06% | +0.85 / +0.37 / +0.61% | EPYC 9V45 (Zen5) | 49054703634 |
| v4 + vpblendvb selection | same | same | 23.760->25.661 +8.00% | +5.05 / +4.27 / +3.25% | Xeon Plat. 8573C (EMR) | 49054703634 |
(vpblendvb: big win on Zen5, loss on Intel (3 uops there): would need a per-microarchitecture choice.)
| v4-selblend vs v4 (same job) | bench/p384-avx2-1664-v4-selblend | same | -0.80% | -0.52 / -0.53 / -0.36% | EPYC 7763 | 49054896200 |
| same | same | same | +1.98% (sign -3.41%: noisy Zen5 job) | -3.41 / -2.37 / -1.48% | EPYC 9V45 | 49054896200 |
| v5-conv: v4 + point converts the selected entry to limbs in registers (vperm2i128, vpalignr, vpshufb; no 96-byte store and unaligned reloads, which defeat store forwarding), vs v4 | bench/p384-avx2-1664-v5-conv | +192 B of shuffle masks in scratch, point ~same size | -1.83% | -1.40 / -1.36 / -0.76% | EPYC 7763 | 49055064972 |
| same | same | same | -1.72% | -1.35 / -1.17 / -0.85% | EPYC 9V74 | 49055064972 |
| v5-blendconv: v5-conv + vpblendvb selection, vs v4 | bench/p384-avx2-1664-v5-blendconv | same | -2.05% | -1.38 / -1.44 / -0.92% | EPYC 7763 | 49055079763 |
| same | same | same | -3.30% | -2.62 / -2.56 / -1.38% | EPYC 9V45 | 49055079763 |

### One accumulator per round (coordinator idea), by product count (not built)
The step already packs 2 madds into 5 mul4 with all 20 lanes used (chains offset by one level), so 4 lockstep chains
(one per round) pack no better: 4 madds = 40 lanes = 10 mul4, the same 2.5 mul4 per madd. 4 chains save 2 madds
(60 instead of 62: -5 mul4) but the Horner combine ((A0+2A1)+4(A2+2A3)) costs 2 paired doublings (5), 2 paired
full additions (~8), 2 single doublings (2x3) and a final full addition (5) = ~24 mul4, against v4's 19 (2 paired
double-doublings 10 + final doubling 3 + sum 5 + continuation 1). Net ~0 to +1 mul4: not worth building.
| v5-conv vs main | bench/p384-avx2-1664-v5-conv | net -40.6 KB | 17.471->17.844 +2.13% | +1.68 / +1.63 / +1.17% | EPYC 9V74 (Zen4) | 49055308234 |
| v5-conv vs main | same | same | 20.800->21.406 +2.91% | +2.31 / +2.21 / +1.26% | EPYC 7763 (Zen3) | 49055308234 |

### mul4 ceiling (timing only): main with 52 of mul4's 256 vpmuludq (and their 52 vpaddq) dropped (12% of mul4's instructions)
| run | CPU | main | thinned | delta |
|---|---|---|---|---|
| 49055513769 | Xeon 6975P-C (GNR) | 18.343 | 16.768 | -8.58% |
| 49055513769 | EPYC 7763 (Zen3) | 20.812 | 19.037 | -8.53% |
mul4's time scales with its instruction count on both vendors (throughput-bound): a Karatsuba mul4 (192 instead of 256
vpmuludq, ~+60 additions) would cut ~7% of mul4's instructions, ~-4 to -5% pk, for main and (16,6,4) alike.
| v5-blendconv vs main (final) | bench/p384-avx2-1664-v5-blendconv | 15,982+5,101+5,688+1,802 = 28,573 code (+8,479) and -49,152 table: net -40,673 B | 17.464->17.670 +1.18% | +0.86 / +0.76 / +0.39% | EPYC 9V74 (Zen4) | 49055702077 |
| same | same | same | 14.468->14.740 +1.88% | +0.27 / +0.71 / +1.18% | EPYC 9V45 (Zen5) | 49055702077 |
| same | same | same | 22.350->23.214 +3.87% | +1.39 / +2.23 / +0.46% | Xeon Platinum 8370C (Ice Lake) | 49055702077 |
v5-conv bytes: 28,861 code (+8,767), net -40,385 B.

## Round 2

### v5-conv on Intel (config with avx512fp16 added, which only Intel Sapphire Rapids and later have, so AMD jobs measure nothing; the P-384 AVX2 code does not use it)
| idea | branch | net bytes | pk | sign 64 / 1024 / 16384 | CPU | run | mul4 calls |
|---|---|---|---|---|---|---|---|
| v5-conv vs main | bench/p384-avx2-1664-v5-conv | -40,385 B | 18.009->18.868 +4.77% | +2.65 / +1.89 / +1.36% | Xeon 6975P-C (GNR) | 49056062880 | 175 (main 166) |
(v4 on GNR was +5.16%: the register conversion gains ~0.4% on Intel, ~1.8% on AMD.)

### Karatsuba mul4: instruction counts (not built: it does not save instructions)
Current mul4 (845 instr): split 140 (36 vpaddq, 35 vmovdqu, 32 vpsrlq, 32 vpand), products+column emit 593
(256 vpmuludq, 255 vpaddq, 36 vmovdqu, 45 and/shift), reduce 112.
Limbs are 48 bits = two 24-bit halves; 2^384 = 2^(24*16) and 2^96 = 2^(24*4) fall on half boundaries, and the
Karatsuba split at 8 halves (2^192) is half-aligned too, so the middle term can be combined per 24-bit column
exactly (M_k = P_k - L_k - H_k >= 0) and the original emit+reduce reused unchanged (bit-identical results).
Best schedule found (passes L, then P = (x0+x1)(y0+y1) with Q_k = P_k - L_k (+L_{k+8}) stored over L_k, then H with
C_{k+8} = Q_k - H_k + H_{k-8} emitted in order, H kept in an 8-slot ring):
  split 140 + s=x0+x1 (16) + ys=y0+y1 (24) + L pass 148 (64 mul, 49 add, 15 st, emit 0..7) + load s 8
  + P pass 150 (64 mul, 49 add, 15 sub, 7 add, 15 st) + load x1 8 + H pass ~218 (64 mul, 49 add, ~67 combine, emit 8..22)
  + tail emit 28 + reduce 112 = ~852 instructions vs 845 now.
The 64 vpmuludq and 78 vpaddq it saves (142) are eaten by the memory traffic AVX2's 16 ymm force (L/Q/H columns
and the operand sums live in slots: ~150 extra loads, stores and combines). It also needs ~13 more 32-byte slots than
mul4's 42, i.e. comb-only scratch. A 2-level split or a square variant does worse (more sums, same register limit).
So no Karatsuba prototype: by count it is neutral to slightly worse.
| v5-shufconv: v5-conv + selection masks 4 per compare (vpcmpeqd on a [k..k+3] index vector, vpshufd per entry: 7.5 ALU ops/entry, no new instruction), vs v5-conv | bench/p384-avx2-1664-v5-shufconv | ~same as v5-conv (-40.4 KB) | 18.700->18.489 -1.13% | -0.61 / -0.55 / -0.31% | Xeon 6975P-C (GNR) | 49056610122 | 175 |
(the same selection change measured -0.01% on Zen3, run 49053608078: neutral on AMD, -1.1% on Intel; with v5-conv's +4.77% on GNR that puts v5-shufconv at about +3.6% vs main on GNR — estimated by chaining two runs, not measured directly.)
vpblendvb shelved as asked (AMD-only win, Intel loss, needs a TCB instruction).

## Round 3: a 3-round fallback shape, counted (not built: dominated by (16,6,4))
mul4 calls with v4's techniques (plain table, start without products, dbl3 = 3 mul4, joint dbl2 = 5 mul4 per pair, sum 5,
madd = 2.5 mul4 with two offset chains, each chain's first entry free):
- main (32,6,2): 64 entries, 62 madds = 155, start 1-2, dbl 3-4, sum 5 -> 164 (plain) / 166 (as built). 64 selections.
- (16,6,4) v4/v5: 62 madds 155 + start 1 + 2 joint dbl2 10 + continuation 1 + final dbl3 3 + sum 5 = 175. 64 selections. Table 49,152 B.
- (22,6,3) (22*6*3 = 396 bits, table 67,584 B, -30,720 B vs main): 66 entries -> 64 madds = 160. Result = R0 + 2 R1 + 4 R2
  needs two doublings besides the final one, and they cannot be joint with balanced chains:
  * rounds split, balanced: A = 2 R1[combs 0..10] + R0, B = 2 R2 + R1[combs 11..21] (33 entries each), final A + 2B:
    A doubles after 11 steps, B after 22, so each is a single dbl3 (3) plus a chain-0 restart (1) for A:
    160 + 1 + 4 + 3 + final dbl3 3 + sum 5 = 176 mul4, 66 selections.
  * combs split: A = combs 0..10, B = combs 11..21, each R2, x2, R1, x2, R0 (joint doublings, final A + B without a doubling):
    160 + 1 + 2 dbl2 10 + 2 continuations 2 + sum 5 = 178.
  * joint doubling with final A + 2B needs |phase 1| equal for both chains, which forces R0 or R1 into one chain (22 vs 44 entries).
  Either way (22,6,3) needs >= 176 mul4 calls and 66 selections, vs (16,6,4)'s 175 and 64: more time for 18,432 B less saved.
  Expected pk vs main from the measured per-call costs (GNR: 73.5 ns/mul4 in context, 38.8 ns/selection): (16,6,4) +9 calls
  over main is the +4.8% measured on GNR; (22,6,3) +10 calls and +2 selections, about +5%.
- Other 3-round shapes: (26,5,3) = 39,936 B but 78 entries (+14 madds, ~+35 mul4); (19,7,3) = 116,736 B (bigger than main).
  4-round (14,7,4) = 86,016 B, 56 entries, but each selection scans 64 entries (2x), +~1.8 us of selection.
So the AVX2 frontier is two points: (32,6,2) and (16,6,4); no 3-round shape lands within 1% of main or beats (16,6,4) per byte.
The one-extra-doubling intuition fails because (16,6,4)'s two extra doublings run jointly for A and B (5 mul4 per pair, all lanes used),
while (22,6,3)'s cannot be joint and its 2 extra entries cost 5 mul4 of madds.

## Round 4: lazy normalisation in mul4 (mul4n), comb only
Interval tool: ivtool/iv.py + ivtool/probe.py (worst-case per-lane intervals over the disassembled mul_base, step, dbl2 and the
mul4 text; point modelled as limbs in (-2^48, 2^48), checks vpmuludq operands in [0,2^32), no logical shift right of a
possibly negative lane, adds in [-2^63, 2^64)). Main's mul4 under the v5 comb: 0 violations; mul4 inputs in
(-2^56, 2^55.4), outputs in (-2^49, 2^53.4).
mul4 does a full carry pass on BOTH operands at its input (bias 2^62, fold of limb 7, carry chain, mask of the high half:
~59 instructions). mul4n instead: adds a bias of 2^52 per limb (the 2^62 bias / 2^10, still a multiple of p), splits
each limb into lo = x & (2^24-1), hi = x >> 24 with no carry pass (hi < 2^29), and normalises its OUTPUT once
(the car pass, 37 instructions, outputs in [0, 2^48 + 2^5]). One pass per product instead of two.
Counts: mul4 843 = split 140 + products/reduce 704 (incl. load) ; mul4n 822 = split 81 + 704 + car 37 (-21, -2.5%).
Interval check of the v6 comb with mul4n: 0 violations; mul4n inputs in (-2^50.6, 2^50), outputs [0, 2^48].
Dropping the output fold (816 instr) explodes (limb 7 grows round the loop: 97 violations), so the fold stays.
ECDH and verify keep the old mul4 (mul4n is a separate function only the comb calls).

| idea | branch | net bytes | pk | sign 64 / 1024 / 16384 | CPU | run | mul4 instr |
|---|---|---|---|---|---|---|---|
| v6: v5-shufconv + mul4n | bench/p384-avx2-1664-v6 | ~-37.8 KB (code +2.6 KB for the mul4n copy; mul4 stays for ECDH/verify) | 24.144->23.876 -1.11% | +1.21 / +0.34 / -0.46% | Xeon Plat. 8573C (EMR), fp16 config | 49060109432 | 822 (main 843), 175 calls |
| v6 | same | same | 24.745->24.615 -0.53% | +0.39 / +0.18 / +0.43% | Xeon Plat. 8573C (EMR) | 49060109432 | 822 |
| v6 | same | same | 17.458->17.798 +1.95% | +1.55 / +1.39 / +0.90% | EPYC 9V74 (Zen4) | 49060109432 | 822 |
| v6 + vpblendvb selection | bench/p384-avx2-1664-v6-blend | ~-38.1 KB | 20.802->21.173 +1.78% | +1.38 / +1.33 / +0.65% | EPYC 7763 (Zen3) | 49060349386 | 822 |
| same | same | same | 20.790->21.164 +1.80% | +1.31 / +1.16 / +0.61% | EPYC 7763 (Zen3), avx,avx2 | 49060349386 | 822 |
| same | same | same | 18.225->19.489 +6.93% | +4.18 / +4.48 / +2.32% | Xeon 6975P-C (GNR) | 49060349386 | 822 |
main + mul4n (interval check of main's comb with mul4n: 0 violations; tests pass) for the fair comparison: bench/p384-avx2-main-mul4n
| main + mul4n vs main | bench/p384-avx2-main-mul4n | +2.6 KB code | 17.982->17.884 -0.54% | -0.15 / -0.28 / -0.22% | Xeon 6975P-C (GNR) | 49060719542 | 822 (the fp16 job landed on AMD and measured nothing) |
Final AVX2 (16,6,4) gap (v6, Intel-neutral selection): EMR -1.11% / -0.53% (faster than main), Zen4 +1.95%. With vpblendvb (v6-blend): Zen3 +1.8%, GNR +6.9%.
v6 on GNR and v6 on Zen3 were not measured (runner draw).

## Round 5: more lazy normalisation inside mul4n
- sqr4: the comb never calls sqr4 (its doublings use mul4n), so nothing to do there.
- Skipping the output pass at call sites (greedy search over the 20 call sites with ivtool/search.py): only the very last
  product (the sum's, right before toR's own carry pass) can skip it; at every other site the raw output (up to 2^60.8)
  breaks the next product (hi halves >= 2^32 or column overflow). Same result for a pass without the limb-7 fold.
- The limb-7 fold is already minimal (shr, shl, 4 adds); no cheaper form found.
- What the interval tool did find: with mul4n's larger halves, reduce's outputs are always >= 2^57.8, so
  (a) the output pass needs no bias (-8 instr), and (b) reduce's own make-positive offset (+2^62 before a shift right,
  -2^46 after) is dead (-3 instr, plus one move). mul4n v7: 810 instructions (main's mul4: 843, v6's mul4n: 822).
  0 violations over the whole comb; p384 tests pass; Python reference matches.

| idea | branch | net bytes | pk | sign 64 / 1024 / 16384 | CPU | run | mul4 instr |
|---|---|---|---|---|---|---|---|
| v6 vs main | bench/p384-avx2-1664-v6 | ~-37.8 KB | 14.912->15.048 +0.91% | +1.87 / +0.71 / +1.51% | EPYC 9V45 (Zen5) | 49061254981 | 822 |
| v6 vs main | same | same | 14.497->14.486 -0.07% | -0.10 / -0.26 / +0.30% | EPYC 9V45 (Zen5) | 49061254981 | 822 |
| v7: v6 + mul4n trimmed | bench/p384-avx2-1664-v7 | ~-37.8 KB | 20.806->21.076 +1.30% | +1.06 / +1.08 / +0.59% | EPYC 7763 (Zen3) | 49061265973 | 810 |
| v7 | same | same | 20.810->21.078 +1.29% | +1.13 / +0.98 / +0.52% | EPYC 7763 (Zen3) | 49061265973 | 810 |
(The fp16-forced Intel jobs of both runs landed on AMD runners and measured nothing.)
| v7 vs main | bench/p384-avx2-1664-v7 | ~-37.8 KB | 18.280->18.531 +1.37% | +0.57 / +0.58 / +0.73% | Xeon 6975P-C (GNR), fp16 config | 49061504374 | 810 |
Final per-CPU gap of AVX2 (16,6,4) vs main (pk): GNR +1.37% (v7), Zen3 +1.29/+1.30% (v7), Zen5 +0.91/-0.07% (v6),
Zen4 +1.95% (v6), EMR -1.11/-0.53% (v6). Sign/64: +0.6% to +1.9%.

## Round 6
| idea | branch | net bytes | pk | sign 64 / 1024 / 16384 | CPU | run | mul4 calls |
|---|---|---|---|---|---|---|---|
| v7 vs main | bench/p384-avx2-1664-v7 | ~-37.8 KB | 17.972->18.262 +1.61% | +0.67 / +0.67 / +0.50% | Xeon 6975P-C (GNR) | 49061961372 | 175 |
| v7 vs main | same | same | 23.484->23.234 -1.06% | -1.00 / +0.10 / +1.04% | Xeon 8573C (EMR) | 49061961372 | 175 |
| v7 vs main | same | same | 18.022->18.321 +1.66% | +0.79 / +0.75 / +0.51% | Xeon 6973P-C (GNR) | 49061961372 | 175 |
| v7t: v7 + selection from IFMA's transposed table, vs v7 | bench/p384-avx2-1664-v7t | same (table shared) | 22.777->22.748 -0.13% | -0.27 / -0.07 / -0.11% | Xeon 8370C (Ice Lake) | 49062142528 | 175 |
| same | same | same | 21.079->21.341 +1.24% | +0.62 / +0.51 / +0.28% | EPYC 7763 (Zen3) | 49062142528 | 175 |
| v8: joint doubling with true ZZ, last one carrying the continuation's U2/S2, vs v7 | bench/p384-avx2-1664-v8 | ~same | 18.561->18.592 +0.17% | -0.96 / +0.15 / +0.04% | Xeon 6975P-C (GNR) | 49062363006 | 174 |
| same | same | same | 15.235->15.648 +2.71% (noisy: sign/64 -0.70%) | -0.70 / +0.49 / +0.82% | EPYC 9V45 (Zen5) | 49062363006 | 174 |
| same | same | same | 19.069->19.003 -0.34% | -0.36 / -0.28 / -0.12% | Xeon 8573C (EMR) | 49062363006 | 174 |
| v6-sqr (alt agent) vs main, Intel-forced | bench/p384-avx2-1664-v6-sqr | — | 17.983->17.348 -3.53% | -2.78 / -2.41 / -1.18% | Xeon 6975P-C (GNR; EMR not drawn) | 49062526828 | — |
| v6-sqr-t: v6-sqr + transposed-table selection, vs v6-sqr | bench/p384-avx2-1664-v6-sqr-t | same as v6-sqr (table shared with IFMA kfrt) | 14.057->13.949 -0.77% | -0.86 / -0.29 / -0.16% | EPYC 9V45 (Zen5) | 49062578777 | — |
| same | same | same | 23.794->23.547 -1.04% | -0.74 / -0.62 / -0.35% | Xeon 8573C (EMR) | 49062578777 | — |
| same | same | same | 17.321->17.212 -0.63% | -0.53 / -0.47 / -0.32% | Xeon 6975P-C (GNR) | 49062578777 | — |

Transposed-layout selection count (per point): 96 32-byte loads either way (same 3 KB); ALU ops 222 (8 group masks: 16;
per column 8 vpand + 7 vpor + 1 vpermd broadcast of the secret lane + 1 vpblendd, x12 = 204; setup 2) vs 247 for shufconv
and 256 for the original and/or: ~-10% selection ALU ops. Measured: gain on Zen5, EMR, GNR (-0.6 to -1.0% pk), neutral on
Ice Lake, but +1.24% on Zen3 (v7t vs v7).
Doubling counts (stopped as asked): joint XYZZ double-doubling = 5 dependent mul4 calls for 2 doublings (18 of 20 lanes in v7);
final single doubling = 3 calls (9/12 lanes); 3 calls' worth of lanes empty in total (bound 172 vs 175). v8 fills the continuation's
2 lanes (174 calls) and measured flat. sqr4 exists (571 instr = 0.68 mul4) but doubling batches mix squares and products; an all-square
schedule needs ~6 mul4-equivalents vs 5. mmadd of the next two entries needs 12 lanes; only ~7 are empty.
| v6-sqr-t vs v6-sqr (second run, for Zen3; drew only Intel) | same | same | 17.956->17.847 -0.60% | -0.42 / -0.75 / -0.68% | Xeon 6973P-C (GNR), avx,avx2 | 49062874904 | — |
| same | same | same | 17.358->17.286 -0.42% | -0.36 / -0.32 / -0.25% | Xeon 6973P-C (GNR) | 49062874904 | — |
| same | same | same | 22.285->22.083 -0.91% | -0.85 / -0.12 / -0.41% | Xeon 8573C (EMR) | 49062874904 | — |
Zen3 for the transposed layout on v6-sqr not drawn; on v7 it was +1.24% (run 49062142528).

## Round 7: Zen3 decision runs (config avx,avx2,bmi1,bmi2; re-dispatched only while the job drew another CPU)
| comparison | run | CPU | base | head | pk | sign 64 / 1024 / 16384 |
|---|---|---|---|---|---|---|
| v6-sqr-t vs v6-sqr | 49063333025 | EPYC 7763 (Zen3) | 20.670 | 20.957 | +1.39% | +1.25 / +1.19 / +0.73% |
| v6-sqr-t vs v6-sqr | 49063169596 | EPYC 9V74 (Zen4; wrong CPU) | 16.739 | 16.817 | +0.47% | +0.26 / +0.19 / +0.01% |
| v6-sqr-t vs main | 49063991128 | EPYC 7763 (Zen3) | 20.797 | 20.958 | +0.77% | +0.80 / +0.69 / +0.31% |
| v6-sqr-t vs main | 49063550392 | EPYC 9V74 (Zen4; wrong CPU) | 17.477 | 16.824 | -3.74% | -2.58 / -2.48 / -1.34% |
| v6-sqr-t vs main | 49063771450 | Xeon 6975P-C (GNR; wrong CPU) | 18.119 | 17.348 | -4.25% | -3.26 / -3.54 / -2.09% |
EMR v6-sqr vs main: 6 fp16-forced dispatches (49063169661 ... 49063859112) all drew AMD runners and measured nothing.
