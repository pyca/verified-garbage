# Baseline (16,6,4) P-384 mul_base: notes (agent-base)

Worktree: /tmp/claude-0/s/046297993360/scratchpad/agent-base ; scratch: /tmp/claude-0/s/046297993360/scratchpad/agent-base-scratch

## Facts found
- main (abe9e504): baseline comb = vg_p384_mul_base, calls vg_p384_mul_mod_p (CIOS, ~420 instrs/mul incl. call, saves 6 regs in xmm0-5).
  Selection already SSE2 (movdqu/pand/por into 6 xmm accumulators, pcmpeqd mask), 32 entries x 96 B per madd.
- madd (XYZZ madd-2008-s) = 8M+2S; dbl (XYZZ, a=-3) = 7M+2S. (16,6,4): 63 madd + 3 dbl + 3M final; (32,6,2): 63 madd + 1 dbl.
- On main, config avx,avx2,bmi2,adx runs the AVX2 comb (vg_ec_p384_public_key_avx2 -> vg_p384_mul_base_avx2_noadx, which calls the non-ADX mul_mod_p);
  the baseline comb runs only with none (or configs without avx2). No mul_base uses mul_mod_p_adx on main.
- CI runners vary per run: seen AMD EPYC 7763 (Zen 3) and Intel Xeon 6973P-C.

## Microbenchmarks (run 49050762761, Xeon 6973P-C, ns per call)
mul chain 31.85, mul indep 28.45, sqr chain 29.08, sqr indep 23.54
adx: mul chain 29.39, indep 26.82, sqr chain 27.17, indep 23.01
select (one comb, 32x96 B) 50.06

## Prototype generator
Python generator /tmp/claude-0/s/046297993360/scratchpad/agent-base-scratch/fe/gen.py (+ fe.py field ops, tested against Python bigints by test_fe.py via ctypes;
full pk checked against a Python P-384 reference by h384/check.py). Prologue/epilogue copied from the (16,6,4) prototype (bench/p384-comb-16-6-4-opt), loop/madd/dbl generated.
New Comba mul: 335 instrs (old mul_mod_p ~420 incl. call), sqr 275.

## CI results (head vs main, config none)
| branch | idea | runner | pk | sign64 | sign1024 | sign16384 | run |
|---|---|---|---|---|---|---|---|
| p384-base-call | my loop structure (madd order R^2 early, cmov negation), calls of main's mul_mod_p | EPYC 7763 | -1.1% | -0.7% | -0.7% | -0.5% | 49051851647 |
| p384-base-inline | + inlined Comba mul/sqr (no calls) | Xeon 8573C | -7.1% | -5.4% | -4.9% | -2.2% | 49051867990 |
| p384-base-weave | + next selection woven into the products (1 entry per ~105 instrs) | EPYC 9V74 | -15.0% | -12.3% | -11.7% | -7.1% | 49052234558 |

## Bytes (nm -S on the h384 test binary, linked symbol sizes)
- main: vg_p384_mul_base 0x2980 = 10,624 B; VG_P384_HCOMB6 98,304 B
- (16,6,4) prototype opt (calls): mul_base 0x4580 = 17,792 B; HCOMB4 49,152 B
- p384-base-inline: mul_base 0x8700 = 34,560 B (+23,936 vs main) -> net with table -49,152: **-25,216 B**
- p384-base-weave:  mul_base 0xa840 = 43,072 B (+32,448) -> net **-16,704 B**
- controls (32,6,2): inline32 mul_base 34,560 B, weave32 43,072 B (table unchanged: net +23,936 / +32,448)
- mul_mod_p (0xb80 = 2,944 B) stays linked in all (epilogue and callers use it).
- Note: HCOMB6 stays linked in the (16,6,4) binaries, since the AVX2/IFMA combs still read it; the -49 KB holds only once those move to (16,6,4) too.
- Code-size lever not built: a local mul/sqr subroutine (call/ret inside mul_base) instead of 20 inlined copies would cut most of the +24-32 KB.
| p384-base-inline32 | CONTROL: main's (32,6,2) + inlined Comba mul/sqr | EPYC 9V45 | -11.6% | -11.5% | -14.1% | -8.0% | 49052708776 |
| p384-base-weave32 | CONTROL: main's (32,6,2) + inlined Comba + woven selection | EPYC 9V74 | -17.1% | -13.9% | -13.3% | -8.2% | 49052722429 |

Same-CPU pair (EPYC 9V74): (16,6,4) weave -15.0% pk vs (32,6,2) weave -17.1% pk. So the shape costs about 2 points
(~2.5% of pk time, the 2 extra doublings = 18 of ~660 field ops); all of the gain comes from the inlined mul/sqr and weaving, which main's shape takes equally.
inline (16) and inline32 ran on different CPUs (Xeon 8573C vs EPYC 9V45), so they are not a pair.

## Local microbenchmarks (Xeon @~4 GHz, cycles from a 1000-add calibration loop; noisy shared VM)
- old mul_mod_p ~104 cyc indep/~163 chain; new Comba mul ~100 indep/~130-160 chain; sqr ~85 indep
- Comba product alone 59 cyc (53 when two are interleaved); 6-round Montgomery reduction 27 cyc indep / 61 chain
- two independent muls explicitly software-pipelined (Comba of one interleaved with the other's reduction): ~94 cyc/mul vs ~104 (-10%); not put into mul_base.

## Session 2 (agent continuing): local subroutines (gen2.py, gen3.py in fe/)
- Benchmark config: `cpu_features=-` means VG_CPU_FEATURES unset (autodetect -> AVX2 comb on CI runners), not the baseline;
  use `none`. A run dispatched with `-` (49054255814) was cancelled at once.
- gen2.py: ONE local mul (label 80) + ONE local sqr (81) inside vg_p384_mul_base. Convention: rsi=&a, rbp=&b, rbx=&out;
  clobbers all GPRs but rdi/rsp; out pointer spilled to frame, high half in frame; selection's xmm0-5/11-15 untouched,
  3 (mul) / 2 (sqr) selection entries woven inside each call via a running table pointer at [rsp+24]; dbl points it at the
  table base (counter > 32, nothing matches). Correct (300 keys + cargo test p384).
  s1: mul_base 15,616 B -> net vs main -44,160 B. CI run 49054303738 (EPYC 7763): pk -13.7%, sign -11.1/-10.6/-6.6%.
- gen2.py `lazy` (step 3): outputs feeding only muls whose other operand is < p (PP, ZZZ1' in madd; V, W, ZZZ' in dbl)
  skip the conditional subtraction: if V >= 2^384 add 2^384-p, so value < 2^384. Bound: a < 2^384, b < p => T < 2^384 p
  => V < 2p => one subtraction gives < p. ZZZ1 reduced once after the loop for the epilogue. Local: no measurable change (s3).
- gen3.py: mul2/sqr2 (labels 90/91), two independent products per call, product 2's Comba (memory) merged with product 1's
  reduction (fe2 groups). madd = 5 pairs (U2,S2) (PP,RR) (PPP,Q) (ZZZ1',TT) (ZZ1',RV) with V stored in RR's slot;
  dbl singles are pairs with a frame dummy. s2: mul_base 19,008 B (net -40,768). Locally ~ -7.8% vs s1 (pinned, min of 10).
  Gen3b (v2: register Comba for product 1) was slower locally than Gen3 v1.
- First selection (before the loop) unrolled 32x in gen2 cost ~3.4 KB: now a loop (label 79). Regions (regsize.py):
  prologue 6.2 KB -> ~2.8 KB; epilogue 2.6 KB (template, unchanged).
- Sizes (nm -S, h384 binary), main mul_base 10,624 + HCOMB6 98,304; (16,6,4) table 49,152:
  s1 sub (unrolled first sel, CI branch p384-base-sub) 15,616 (net -44,160); s1 with looped first sel 11,648 (net -48,128)
  s2 pair (CI branch p384-base-pair, unrolled) 19,008 (net -40,768); looped 14,976 (net -44,800)
  s23 pair+lazy, looped (p384-base-pair-lazy) 15,488 (net -44,288)
  s2n mul2 only (squares as mul2), 6 entries/call, looped (p384-base-mul2) 12,032 (net -47,744)
- CI: p384-base-pair run 49054842652 (EPYC 7763): pk -16.1%, sign -13.0/-12.5/-7.6% (same CPU as p384-base-sub: -13.7%).
- Local pk (pinned cpu 3, min of 10; noisy, occasional 25% outliers): s1 21.56, s2 19.93, s23 20.00, s2n 20.28 us.
- CI: p384-base-pair-lazy run 49055174276 (EPYC 9V45, Zen 5): pk -20.5%, sign -17.1/-15.9/-10.1% (same CPU model as the inline32 control run 49052708776: -11.6%).
- Edit-out (local, s2 with the selection removed): 19.13 vs 19.97 us => woven selection costs ~4% of pk.
- CI: p384-base-mul2 run 49055348944 (EPYC 7763): pk -13.6%, sign -10.9/-10.4/-6.5% (= p384-base-sub on the same CPU model;
  squares done as mul2 lose the pair gain). Same-CPU (EPYC 7763) ladder: sub -13.7%, pair -16.1%, mul2 -13.6%.
- Best: mul2+sqr2 pairs (gen3.py, first selection looped): 14,976 B, net -44,800 B; +lazy 15,488 B (net -44,288).

## Session 3: scalar ADX comb vs main's AVX2 / IFMA combs (gen4.py)
- Reroute (bench branches only): the body of internal/vg_p384_mul_base_avx2_noadx.rs (resp. vg_p384_mul_base_ifma.rs)
  is replaced by the scalar ADX comb, keeping the function name; so vg_ec_p384_public_key_avx2 and
  vg_ecdsa_p384_sign_k_avx2_noadx (resp. the _ifma ones) call it. Same interface as vg_p384_mul_base (the three
  public_key functions are identical but for the callee). Main's config avx,avx2,bmi1,bmi2,adx -> dispatcher picks
  public_key_avx2 / sign_avx2 (IFMA needs avx512*) -> mul_base_avx2_noadx.
- gen4.py: Gen4 (both products by mulx rows, memory Montgomery rounds) slower; Gen4b (product 1 by mulx/adcx/adox rows
  alone, product 2 by the baseline memory Comba merged with product 1's register reduction) best; Gen4y = Gen4b + ymm
  selection (3 accumulators) + vzeroupper after the loop. All VEX; epilogue uses vg_p384_mul_mod_p_adx. Squares as mul2.
- Local (Xeon w/ IFMA, pinned): main AVX2 17.7 us, a2 (Gen4b) 19.4, a3 (Gen4y) 19.37; the rest of pk (mul_base = ret) 1.98 us.
  IFMA config: main 8.8 us vs scalar 19.25. Selection edit-out: -0.57 us. Pair chain vs indep microbench equal
  (throughput-bound per pair); carry ops (adc/adcx/adox/sbb/cmov: p0/p6 on Intel) ~260 per pair.
- Gen4d (a4) = Gen4y + deferred borrow in the Montgomery rounds (each round's borrow out of word 3 carried into the
  next round's word 3: no sbb to words 4, 5, top): local 18.90 vs a3 19.25 vs main AVX2 17.57. Not pushed (coverage runs use a3).
- CI ADX (a3, bench/p384-adx-avx2, cfg avx,avx2,bmi1,bmi2,adx): Xeon 8573C +14.7% pk (49056731820); EPYC 9V45 +14.2% (49057039775).
  IFMA (bench/p384-adx-ifma): EPYC 9V74 +115% pk (49056746718).
- Plain pairs rerouted (Gen3v: gen3 pairs, ymm selection, VEX, epilogue mul_mod_p), bench/p384-pair-avx2, cfg avx,avx2,bmi1,bmi2.
  Local: main 17.69 vs 19.63. Run 49057242691 got base 0e03d67 (origin/main had moved; AVX2 P-384 files unchanged in between);
  later dispatches pinned to d9f8f02.
- CI ADX (a3) more: EPYC 7763 +40.5% (49057060238); Xeon 6975P-C +14.7% (49057280868); EPYC 9V74 +43.6% (49057600732, 49057619583).
- CI plain pairs: Xeon 6975P-C +16.3% (49057242691, base 0e03d67); EPYC 7763 +45.4% (49057298223).
- Verdict: the scalar comb (ADX or not) loses to main's AVX2 comb on every CPU measured (+14% Intel/Zen 5, +40-45% Zen 3/4);
  IFMA comb 2.15x faster than scalar on Zen 4.

## Session 4: AVX2 (16,6,4) glue/selection (outside mul4)
- Counts per pk (gdb call counts x static lengths): main: mul4 166x843=139.9k, point 64x393=25.2k, step glue 31x743=23.0k, rest ~2.1k.
  v5-shufconv: mul4 175x843=147.5k, point 64x353=22.6k, step glue 31x765=23.7k, dbl2 2x908=1.8k, rest ~2.5k.
  Non-mul4 work is equal (50.6k vs 50.3k); the whole gap is the 9 extra mul4 calls (+7.6k instr). v6 (mul4n 822): 175x822=143.9k.
- Local edit-outs (Xeon, avx2 config): step glue removed -1.52 us (8.4% of pk, IPC ~4); the generator emits no dead vector
  instructions (liveness check); vpermq->vpbroadcastq from memory (32/step): no change; selection woven in chunks into the glue
  ends (w1): no change; points inline (w2), + no vpxor ymm15 (w3): within noise locally.
- Branches: bench/p384-avx2-1664-glue (on v5-shufconv), bench/p384-avx2-1664-v6-glue (on v6): points inline in the step
  (P_a straight to 0x1300, no copy/call), no vpxor ymm15 before mul4/mul4n: -41 instr/step, -10 in dbl2; step code +4,224 B.
  Runs: glue vs main 49061007445, 49061026493; glue vs v5 49061045059; v6-glue vs main 49061232278, 49061248974, 49061265569.
- CI glue (v5-based, points inlined): GNR +3.1% vs main (49061007445); Zen3 +6.1% vs main (49061026493: inlining hurts AMD,
  v5-conv was +2.9% there); vs v5 on EMR +0.4% (49061045059).
- CI v6-glue (inlined): EMR +0.4%, +0.1% (49061232278, 49061248974), GNR(6973P) +1.7% (49061265569) vs main.
- v6-glue2 (no inlining: point stores at [r12], first point straight to 0x1300, no copy; no vpxor ymm15): Zen4 +1.8% (49061455459),
  Zen3 +1.8% (49061473116), +1.7% (49061490145), Zen3 +1.9% (49061707357), Zen4 +1.9% (49061723684) vs main.
- v7-glue (v7 + glue2 + phase-2 entry selections moved before the dbl2 pair, second to 0x1640; first-phase copy removed too):
  runs vs main 49062069548, 49062085750; vs v7 49062102074, 49062118008.
- v7-glue vs main: Xeon 8370C (Ice Lake) +1.9% (49062069548), EPYC 7763 +0.8% (49062085750); vs v7: EPYC 9V74 -0.1% (49062118008).
## Session 5: baseline spec
- bench/p384-base-pairs-plain (on v7, plain shared HCOMB4; ZZ/ZZZ scaled by R): 15,360 B; local +0.75% vs the Montgomery-table pairs.
  CI none: GNR 6973P-C -20.1% pk (49062807753), EPYC 9V74 -15.6% (49062824688).
- Spec: agent-base-scratch/base_pairs_spec.md; exact text agent-base-scratch/base_pairs_plain.s (python3 fe/gen5.py reproduces it).
## Session 6: cheapest-to-prove baseline (gen6.py, plain HCOMB4 with gen5's scaling)
- a: mul_mod_p calls (main's structure: digit, full selection, negation, maddZ/dblZ products); b: a + woven selection
  between the calls (xmm7-15, idx/inc in state words 0x1180/0x1190); c: one local mul + one sqr subroutine (gen2, woven).
  RR at state 0x1100, ZZT 0x1140. Sizes: a 8,128 B, b 16,704, c 12,032, d (pairs, s5) 15,360.
- Local pk (none, Xeon): main 25.15, a 24.98 (-0.7%), b 23.97 (-4.7%), c 21.72 (-13.6%), d 20.06 (-20.2%).
- Runs: a 49064796925 49064816026; b 49064833816 49064850272; c 49064867041 49064883681.
- Cheap variants CI: a Zen3 -0.2% (49064796925), Zen5 +0.3% (49064816026); b Zen4 -2.8% (49064833816), Zen5 -5.8% (49064850272);
  c GNR -13.6% (49064867041), Zen4 -12.8% (49064883681).
## Session 7: transposed table
- bench/p384-base-pairs-t (gen7.py; text base_pairs_t.s): pairs + plain scaling + column-wise selection on VG_P384_HCOMB4T.
  18,112 B. Local = row version. CI none: GNR -19.2% (49065301067), -19.6% (49065318258); Zen4 -14.8% (49065334714).
