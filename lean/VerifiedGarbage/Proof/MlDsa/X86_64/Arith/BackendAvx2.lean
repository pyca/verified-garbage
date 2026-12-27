module

import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Backend
public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Montgomery
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Avx2Lit
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejBoundedAvx2
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejBoundedVbmi2
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Streams
import VerifiedGarbage.Proof.MlDsa.X86_64.CalleeLit
public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.PackY
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Lazy
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.YDot
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Avx512
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.ShoupAvx2
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.WindowsZ
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Counts
public import VerifiedGarbage.Proof.MlDsa.X86_64.Round.YBits
public import VerifiedGarbage.Proof.MlDsa.X86_64.Round.YHint
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.MasksLanes
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.MasksRegs
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.MasksWide
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.MasksRegs
public import VerifiedGarbage.Proof.Variants.Keccak.X86_64.Avx512
public import VerifiedGarbage.Proof.MlDsa.X86_64.Round.Avx512
public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.Avx512
public import VerifiedGarbage.Proof.MlDsa.X86_64.Round.W1Z
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.Rej8
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Sha3.X86_64.Round
public import VerifiedGarbage.TCB.X86_64.Target
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.YBase
public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Avx2
public import VerifiedGarbage.Proof.Framework.X86_64.LaneSse
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLay
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.YBase
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Backend
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Avx2
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Avx512
meta import VerifiedGarbage.Proof.Framework.X86_64.LaneSse
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLay
meta import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
meta import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Basic
public import VerifiedGarbage.Proof.MlDsa.MontgomeryContract
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.DotCore
import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Montgomery
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Basic
meta import VerifiedGarbage.Proof.MlDsa.MontgomeryContract
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.DotCore
meta import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Mxcsr
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Mxcsr

/-! ### `MlDsa.X86_64.Arith.YAddSub`, which only this module used -/

section

/-!
# ML-DSA on x86-64: `vg_mldsa_sub_avx2`

Each iteration of the loop loads eight coefficients of `f` and of `g` and, in
each lane, does what an iteration of `vg_mldsa_sub` does
(`AddSub.lean`), whose proof holds of each lane (`ylanes`), and stores the
eight results to `f` (`YAddSub.step`); the loop leaves `f` with all 256
(`YAddSub.fn_ok`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Arith

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith
open VG.Proof.MlDsa.Arith
open VG.Proof.MlKem.X86_64 (writesIn writesOnly_of Keep XOnly YOnly ylanes yld_ok yconst_ok WP.keep writesOnly gprPreserved_of ifp ifn
  ptr_step GOnly wp_rcxLoopY add_ofNat_zero lane_setReg lane_setFlags sx32 State.setMem_ymm)
open VG.Impl.MlKem.X86_64 (xb xmov toY yconst)
open VG.Spec.MlDsa (q n Poly Zq)
open VG.Proof.MlDsa (coeffAt polyAt Reduced PolyIs)

theorem subFixX_ok (s : State) (hq : s.xmm .xmm15 = qV) :
    WP isa (.block (xb .psubd .xmm0 .xmm1 :: vcadd .xmm0 .xmm2)) s fun s' =>
      s'.xmm .xmm0 = subV (s.xmm .xmm0) (s.xmm .xmm1) ∧ XOnly [.xmm0, .xmm2] s s' := by
  simp only [vcadd, xmov, xb]
  vrun [eval_movdqa]
  rw [hq]
  exact ⟨rfl, by xonly⟩

theorem lane_subFix : laneSseBlock (toY (xb .psubd .xmm0 .xmm1 :: vcadd .xmm0 .xmm2)) =
    some (xb .psubd .xmm0 .xmm1 :: vcadd .xmm0 .xmm2) := by decide +kernel

namespace YAddSub

/-- After `i` vectors of eight, each coefficient before `8i` is `v k`. -/
structure Inv (s₀ : State) (v : Nat → BitVec 32) (i : Nat) (s : State) : Prop where
  rdi : s.gpr .rdi = s₀.gpr .rdi + BitVec.ofNat 64 (32 * i)
  rsi : s.gpr .rsi = s₀.gpr .rsi + BitVec.ofNat 64 (32 * i)
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  q : ∀ l < 2, s.lane .xmm15 l = qV
  frame : Frame [pR (s₀.gpr .rdi)] s₀.mem s.mem
  coeff : ∀ k < 256, coeffAt s.mem (s₀.gpr .rdi) k = if k < 8 * i then v k else coeffAt s₀.mem (s₀.gpr .rdi) k

section
variable {t : Poly → Poly → Poly} {s₀ : State} (hp : (accK t).pre s₀)
  {op : XBinOp} {fix : List Instr} {F : BitVec 128 → BitVec 128 → BitVec 128}
  {L : BitVec 32 → BitVec 32 → BitVec 32}
  (hF : ∀ (s : State), s.xmm .xmm15 = qV →
    WP isa (.block (xb op .xmm0 .xmm1 :: fix)) s fun s' =>
      s'.xmm .xmm0 = F (s.xmm .xmm0) (s.xmm .xmm1) ∧ XOnly [.xmm0, .xmm2] s s')
  (hY : laneSseBlock (toY (xb op .xmm0 .xmm1 :: fix)) = some (xb op .xmm0 .xmm1 :: fix))
  (hL : ∀ x y : BitVec 128, ∀ e < 4, dword (F x y) e = L (dword x e) (dword y e))
include hp hF hY hL

/-- An iteration, which stores `F` of the vectors of `f` and `g` in each lane. -/
theorem step {i : Nat} (hi : i < 32) {s : State}
    (hI : Inv s₀ (fun k => L (coeffAt s₀.mem (s₀.gpr .rdi) k) (coeffAt s₀.mem (s₀.gpr .rsi) k)) i s) :
    WP isa (.block (yaccBody op fix ++ ([.alu .sub .rcx (.imm 1)] : List Instr))) s fun s' =>
      Inv s₀ (fun k => L (coeffAt s₀.mem (s₀.gpr .rdi) k) (coeffAt s₀.mem (s₀.gpr .rsi) k)) (i + 1) s' ∧
        s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) := by
  have j0 : 8 * i + 8 ≤ 256 := by omega_using [hi]
  have hw : pR (s₀.gpr .rdi) ∈ s.wr := by rw [hI.wr, hp.2.1]; simp
  have hr : pR (s₀.gpr .rsi) ∈ s.rd ++ s.wr := by rw [hI.rd, hI.wr, hp.1]; simp
  have e1 : s.gpr .rdi + BitVec.ofNat 64 0 = coeffAddr (s₀.gpr .rdi) (8 * i) := by
    rw [add_ofNat_zero, hI.rdi]; congr 2; omega_using []
  have e2 : s.gpr .rsi + BitVec.ofNat 64 0 = coeffAddr (s₀.gpr .rsi) (8 * i) := by
    rw [add_ofNat_zero, hI.rsi]; congr 2; omega_using []
  rw [yaccBody, List.append_assoc, List.append_assoc, WP.block_append_iff,
    show ∀ a b : Instr, [a, b] = [a] ++ [b] from fun _ _ => rfl, WP.block_append_iff]
  refine WP.mono (yld_ok (by rw [e1]; exact f_in32 (List.mem_append_right _ hw) j0)) fun s1 ⟨L1, o1⟩ => ?_
  refine WP.mono (yld_ok (by rw [o1.rd, o1.wr, o1.gpr, e2]; exact ⟨_, hr, pR_contains32 _ j0⟩))
    fun s2 ⟨L2, o2⟩ => ?_
  rw [WP.block_append_iff]
  have o12 := o1.trans o2
  refine WP.mono (ylanes hY (P := fun l t => t.xmm .xmm0 = F ((s2.proj l).xmm .xmm0) ((s2.proj l).xmm .xmm1))
    fun l hl => hF _ (by rw [State.proj_xmm, o12.lane _ (by decide) l hl]; exact hI.q l hl))
    fun s3 ⟨B3, o3⟩ => ?_
  have o13 := o12.trans o3
  have g3 : s3.gpr .rdi = coeffAddr (s₀.gpr .rdi) (8 * i) := by rw [o13.gpr, ← e1, add_ofNat_zero]
  have g3' : s3.gpr .rsi = coeffAddr (s₀.gpr .rsi) (8 * i) := by rw [o13.gpr, ← e2, add_ofNat_zero]
  have w0 : InRegions s3.wr (s3.gpr .rdi) 32 := by rw [o13.wr, g3]; exact f_in32 hw j0
  vrund [State.store256_eq, State.setMem_gpr, State.setMem_wr, State.setMem_mem, State.setMem_rd,
    State.setMem_ymm, w0, sx32]
  refine ⟨⟨?_, ?_, ?_, ?_, fun l hl => ?_, ?_, fun k hk => ?_⟩, ?_⟩
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq, State.setMem_gpr]
    rw [o13.gpr, hI.rdi]; exact ptr_step _ i 32
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq, State.setMem_gpr]
    rw [o13.gpr, hI.rsi]; exact ptr_step _ i 32
  · simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags, State.setMem_rd]; rw [o13.rd, hI.rd]
  · simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags, State.setMem_wr]; rw [o13.wr, hI.wr]
  · simp only [lane_setReg, lane_setFlags, State.setMem_lane]; rw [o13.lane _ (by decide) l hl]; exact hI.q l hl
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags, State.setMem_mem]
    rw [g3, o13.mem]; exact hI.frame.writeW (List.mem_singleton_self _) _ (pR_contains32 _ j0)
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags, State.setMem_mem]
    rw [g3, o13.mem, coeffAt_write256 _ _ j0 _ hk]
    split
    · rename_i h
      rw [ifp (show k < 8 * (i + 1) by omega_using [h]), State.ymm, extract_ymm _ _ (by omega_using [h])]
      have hc : ∀ l < 2, ∀ e < 4, dword (s3.lane .xmm0 l) e =
          L (coeffAt s₀.mem (s₀.gpr .rdi) (8 * i + 4 * l + e)) (coeffAt s₀.mem (s₀.gpr .rsi) (8 * i + 4 * l + e)) :=
        fun l hl e he => by
          rw [← State.proj_xmm, B3 l hl, hL _ _ _ he, State.proj_xmm, State.proj_xmm,
            o2.lane _ (by decide) l hl, L1 l hl, L2 l hl, o1.gpr, o1.mem, e1, e2, dword_readW _ _ he,
            dword_readW _ _ he, lane_load, lane_load, coeffAddr_add, coeffAddr_add, ← coeffAt_eq, ← coeffAt_eq,
            hI.coeff _ (by omega_using [hi, hl, he]), ifn (by omega_using []),
            coeffAt_frame hI.frame (by simpa using hp.2.2.1.symm) (by rw [n_eq]; omega_using [hi, hl, he])]
      split
      · rename_i h4
        have := hc 0 (by decide) (k - 8 * i) h4
        rw [show 8 * i + 4 * 0 + (k - 8 * i) = k by omega_using [h]] at this
        exact this
      · rename_i h4
        have := hc 1 (by decide) (k - 8 * i - 4) (by omega_using [h])
        rw [show 8 * i + 4 * 1 + (k - 8 * i - 4) = k by omega_using [h4]] at this
        exact this
    · rename_i h
      rw [hI.coeff k hk]
      by_cases h' : k < 8 * i
      · rw [ifp h', ifp (by omega_using [h'])]
      · rw [ifn h', ifn (by omega_using [h, h'])]
  · exact ⟨by rw [o13.gpr], by rw [o13.gpr]⟩

/-- The whole function, from its precondition. -/
theorem fn_ok (hv : ∀ k < 256, (L (coeffAt s₀.mem (s₀.gpr .rdi) k) (coeffAt s₀.mem (s₀.gpr .rsi) k)).toNat =
      ((t (polyAt s₀.mem (s₀.gpr .rdi)) (polyAt s₀.mem (s₀.gpr .rsi)))[k]!).val)
    (hc : Code.allInstrs (writesIn [.rax, .rdi, .rsi, .rcx]) (.seq (.block (yconst .xmm15 8380417))
      (.seq (VG.Impl.MlKem.X86_64.rcxLoop 32 (yaccBody op fix)) (.block yepi))) = true)
    (hm : Code.allInstrs (fun i => !loadsMxcsr i) (.seq (.block (yconst .xmm15 8380417))
      (.seq (VG.Impl.MlKem.X86_64.rcxLoop 32 (yaccBody op fix)) (.block yepi)) : Prog isa) = true) :
    ∃ tr s', Exec isa (.seq (.block (yconst .xmm15 8380417))
        (.seq (VG.Impl.MlKem.X86_64.rcxLoop 32 (yaccBody op fix)) (.block yepi))) s₀ tr s' ∧
      abiPreserved s₀ s' ∧ (accK t).post s₀ s' := by
  have hW : WP isa (.seq (.block (yconst .xmm15 8380417))
      (.seq (VG.Impl.MlKem.X86_64.rcxLoop 32 (yaccBody op fix)) (.block yepi))) s₀ fun s' =>
      Frame [pR (s₀.gpr .rdi)] s₀.mem s'.mem ∧ ∀ k < 256, coeffAt s'.mem (s₀.gpr .rdi) k =
        L (coeffAt s₀.mem (s₀.gpr .rdi) k) (coeffAt s₀.mem (s₀.gpr .rsi) k) := by
    refine WP.seq (WP.mono (yconst_ok .xmm15 _ s₀) fun w ⟨lq, k1, m1, _, _⟩ => ?_)
    refine WP.seq (WP.mono (wp_rcxLoopY (N := 32) (by decide) (by decide) _ (fun u o hy _ =>
      ⟨by rw [o.keep.gpr (by decide), k1.gpr (by decide), Nat.mul_zero, add_ofNat_zero],
        by rw [o.keep.gpr (by decide), k1.gpr (by decide), Nat.mul_zero, add_ofNat_zero],
        by rw [o.keep.2.1, k1.2.1], by rw [o.keep.2.2, k1.2.2],
        fun l hl => by
          rw [show u.lane .xmm15 l = w.lane .xmm15 l by simp only [State.lane]; rw [o.xmm, hy], lq l hl]; decide,
        by rw [o.mem, m1]; exact Frame.refl _ _, fun k _ => by rw [o.mem, m1, ifn (by omega_using [])]⟩)
      fun i hi u hI => step hp hF hY hL hi hI) fun u hI => ?_)
    refine WP.mono (Q := fun (u' : State) => u'.mem = u.mem) (by simp only [yepi]; vrund; rfl) fun u' hm' => ?_
    rw [hm']
    exact ⟨hI.frame, fun k hk => by rw [hI.coeff k hk, ifp (by omega_using [hk])]⟩
  obtain ⟨tr, s', he, ⟨hf, hco⟩, hk⟩ := WP.keep _ hW (writesOnly_of hc)
  refine ⟨tr, s', he, abiPreserved_of_exec hm he (gprPreserved_of hk (by decide) hf ?_),
    polyIs_of_toNat fun k hk => ?_⟩
  · simpa using hp.2.2.2.1
  · rw [n_eq] at hk
    rw [hco k hk]
    exact hv k hk

end

end YAddSub

end VG.Proof.MlDsa.X86_64.Arith

namespace VG.Proof.MlDsa.X86_64.Arith

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith
open VG.Proof.MlDsa.Arith
open VG.Spec.MlDsa (n)

theorem subY_correct (s : State) (hs : (accK Spec.MlDsa.sub).pre s) :
    ∃ t s', Exec isa subAvx2 s t s' ∧ abiPreserved s s' ∧ (accK Spec.MlDsa.sub).post s s' :=
  YAddSub.fn_ok hs (op := .psubd) (fix := vcadd .xmm0 .xmm2) (L := fun a b => caddL (a - b)) subFixX_ok
    lane_subFix (fun x y e he => dword_subV x y he)
    (fun k hk => by
      have hk' : k < n := by rw [n_eq]; exact hk
      rw [sub_get _ _ hk', subD_toNat (by rw [← polyAt_val hs.2.2.2.2.2.1 hk']; exact val_lt _)
          (by rw [← polyAt_val hs.2.2.2.2.2.2 hk']; exact val_lt _),
        ← polyAt_val hs.2.2.2.2.2.1 hk', ← polyAt_val hs.2.2.2.2.2.2 hk', val_sub])
    (by decide +kernel) (by decide +kernel)

theorem subY_ct : ConstantTime isa (accK Spec.MlDsa.sub).pre (accK Spec.MlDsa.sub).pub subAvx2 :=
  VG.Taint.constantTime (A := taint) accτ acc_agree (by taint_decide)

theorem subY_verified : Verified X86_64.target subAvx2 (Proof.MlDsa.subContract X86_64.abi) :=
  Verified.of_correct subY_correct subY_ct (by
    mldsa_implies [Proof.MlDsa.subContract, Proof.MlDsa.accSig, accK, X86_64.abi, X86_64.argRegs]
      [accSat] using accSat)

end VG.Proof.MlDsa.X86_64.Arith

end

end

/-!
# ML-DSA on x86-64: the polynomial arithmetic with AVX2, as an `ArithImpl`

The AVX2 code (`Impl/MlDsa/X86_64/Arith/Avx2.lean`) meets what the callers of
the polynomial arithmetic need of it (`FnOk`), and requires AVX and AVX2.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith
open VG.Impl.MlDsa.X86_64.Sample.Lanes (aheadAvx2 schedOf)
open VG.Impl.MlDsa.X86_64.Sample.Regs (masksRegs masksRegs5)
open VG.Impl.MlDsa.X86_64.Sample.Wide (masksWide)

/-- What the cleanup of signing needs of the functions that sample its masks. -/
theorem lanes_side (ℓ : Nat) :
    X86_64.Scrub.calleeSide (aheadAvx2 ℓ) Impl.Scrub.X86_64.VecLevel.avx.level 24 = true := by
  unfold aheadAvx2 schedOf
  split
  · lit_decide
  split <;> lit_decide

/-- `aheadFn ℓ`. -/
theorem lanes_ok (ℓ : Nat) : FnOk (fun _ => Sample.Lanes.aheadKOf false ℓ) (aheadAvx2 ℓ) := by
  unfold Sample.Lanes.aheadKOf aheadAvx2 schedOf
  split
  · exact FnOk.of (Sample.Lanes.Verified.off Sample.Lanes.verified4) (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
  split
  · exact FnOk.of (Sample.Lanes.Verified.off Sample.Lanes.verified5) (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
  · exact FnOk.of (Sample.Lanes.Verified.off Sample.Lanes.verified7) (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)

/-- The AVX2 code. -/
theorem avx2_sides : ArithSides .avx2Combined Impl.Scrub.X86_64.VecLevel.avx.level :=
  ⟨by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide,
    fun ℓ c h => by
      cases h
      exact lanes_side ℓ,
    by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by decide +kernel⟩

def ArithImpl.avx2 : ArithImpl where
  code := .avx2Combined
  ok :=
    { ntt := FnOk.of Arith.Shoup.ntt_verified (by lit_decide) (by lit_decide) (by lit_decide)
        (by lit_decide)
      nttFrom := FnOk.of Arith.Shoup.from_verified (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
      invNtt := FnOk.of Arith.Shoup.inv_verified (by lit_decide) (by lit_decide) (by lit_decide)
        (by lit_decide)
      sub := FnOk.of Arith.subY_verified (by lit_decide) (by lit_decide) (by lit_decide)
        (by lit_decide)
      highPack := FnOk.of (Round.W1.high_verified true) (by lit_decide) (by lit_decide) (by lit_decide)
        (by lit_decide)
      lowBits := FnOk.of Round.lowBitsY_verified (by lit_decide) (by lit_decide) (by lit_decide)
        (by lit_decide)
      normLt := FnOk.of Round.normLtY_verified (by lit_decide) (by lit_decide) (by lit_decide)
        (by lit_decide)
      hintT0 := FnOk.of (Arith.T0.verified .avx2) (by lit_decide) (by lit_decide) (by lit_decide)
        (by lit_decide)
      useHintPack := FnOk.of (Round.W1.hint_verified true) (by lit_decide) (by lit_decide) (by lit_decide)
        (by lit_decide)
      rej8 :=
        have h := Proof.MlKem.X86_64.nospMx_of (c := Backend.avx2Combined.rej8) (by lit_decide)
        ⟨Rej8.rej8_verified, h.1, h.2, by lit_decide,
          by lit_decide, Code.all_of_spTest (by lit_decide), fun _ _ _ => Rej8.rej8_ret⟩
      expandMask4 :=
        have h := Proof.MlKem.X86_64.nospMx_of (c := Backend.avx2Combined.expandMask4) (by lit_decide)
        ⟨Mask4.expandMask4Avx2_verified Pack.UnpackY.unpackerOk (by lit_decide), h.1, h.2,
          by lit_decide, by lit_decide, Code.all_of_spTest (by lit_decide)⟩
      streams := ⟨true, FnOk.of (Streams.streams_verified (fast := false)) (by lit_decide) (by lit_decide) (by lit_decide)
        (by lit_decide)⟩
      dot := fun c hc => by
        rcases hc with rfl | rfl | rfl
        · exact FnOk.of Arith.YDot.sum_verified4 (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
        · exact FnOk.of Arith.YDot.sum_verified5 (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
        · exact FnOk.of Arith.YDot.sum_verified7 (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
      dotV := fun c hc => by
        rcases hc with rfl | rfl | rfl
        · exact FnOk.of Arith.YDot.sum_verified5 (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
        · exact FnOk.of Arith.YDot.sum_verified6 (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
        · exact FnOk.of Arith.YDot.sum_verified8 (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
      addWin := FnOk.of (Arith.AddWindows.verified true) (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
      bitUnpack := FnOk.of Pack.UnpackY.verified (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
      unpackT1 := FnOk.of Pack.UnpackY.t1_verified (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
      rowPack := FnOk.of (Round.RowPack.row_verified true) (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
      bitPack := FnOk.of Pack.PackY.bp_verified (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
      rejBounded := .of_bits Sample.RejBoundedY.verified Sample.RejBoundedY.verified_ret (by lit_decide)
      expandMask8 :=
        have h := Proof.MlKem.X86_64.nospMx_of (c := Backend.avx2Combined.expandMask8) (by lit_decide)
        ⟨Mask8.expandMask8_verified Pack.UnpackY.unpackerOk (by lit_decide), h.1, h.2, by lit_decide, by lit_decide, Code.all_of_spTest (by lit_decide)⟩
      ahead := fun ℓ c h => by
        cases h
        exact lanes_ok ℓ
      rej7 := RejhOk.of (Proof.MlKem.X86_64.nospMx_of (by lit_decide)) (by lit_decide) (by lit_decide) (Code.all_of_spTest (by lit_decide))
      rej3 := RejhOk.of (Proof.MlKem.X86_64.nospMx_of (by lit_decide)) (by lit_decide) (by lit_decide) (Code.all_of_spTest (by lit_decide))
      smallTable := fun η hη => FnOk.of (Arith.SmallF.smallTableY_verified hη) (by rcases hη with rfl | rfl <;> lit_decide)
        (by rcases hη with rfl | rfl <;> lit_decide) (by rcases hη with rfl | rfl <;> lit_decide) (by rcases hη with rfl | rfl <;> lit_decide)
      windows := FnOk.of Arith.SmallF.windows_verified (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide) }
  features := ["avx", "avx2"]
  level := .avx
  sides := avx2_sides

/-- `aheadFn ℓ` with AVX-512: four states kept in registers for ML-DSA-44 and, after one permutation of eight, for ML-DSA-65, and eight
and the sponge for ML-DSA-87. -/
def aheadZ (ℓ : Nat) : Prog isa :=
  if ℓ = 4 then masksRegs else if ℓ = 5 then masksRegs5 else masksWide Variants.Keccak.X86_64.Avx512.callee (schedOf ℓ).blocks

theorem aheadZ_side (ℓ : Nat) : X86_64.Scrub.calleeSide (aheadZ ℓ) Impl.Scrub.X86_64.VecLevel.evex.level 24 = true := by
  unfold aheadZ schedOf
  split
  · lit_decide
  split <;> lit_decide

theorem aheadZ_ok (ℓ : Nat) : FnOk (fun _ => Sample.Lanes.aheadKOf (true && ℓ == 5) ℓ) (aheadZ ℓ) := by
  unfold Sample.Lanes.aheadKOf aheadZ schedOf
  split
  · rw [beq_eq_false_iff_ne.mpr (by omega_arith : ℓ ≠ 5), Bool.and_false]
    exact FnOk.of (Sample.Lanes.Verified.off Sample.Regs.verified) (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
  split
  · rw [beq_iff_eq.mpr (by with_reducible assumption : ℓ = 5), Bool.and_true]
    exact FnOk.of Sample.Regs.verified5 (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
  · rw [beq_eq_false_iff_ne.mpr (by with_reducible assumption : ℓ ≠ 5), Bool.and_false]
    exact FnOk.of (Sample.Lanes.Verified.off (Sample.Wide.verified (m := 7) Variants.Keccak.X86_64.Avx512.permutation (.inr rfl) (by decide) (by lit_decide)))
      (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)

/-- The AVX-512 code's backend. -/
abbrev avx512Backend : Backend := { Backend.avx2Combined with
    ntt := Avx512.ntt
    nttFrom := Avx512.nttFrom
    invNtt := Avx512.nttInv
    rej8 := Impl.MlDsa.X86_64.Sample.Rej8.rej8 (some true)
    rej7 := Impl.MlDsa.X86_64.Sample.Rej8.rejh (some true) .eight
    rej3 := Impl.MlDsa.X86_64.Sample.Rej8.rejh (some true) .four
    streams := Impl.MlDsa.X86_64.Sample.Streams.streams true
    dot4 := Avx512.dot 4
    dot5 := Avx512.dot 5
    dot6 := Avx512.dot 6
    dot7 := Avx512.dot 7
    dot8 := Avx512.dot 8
    sub := Impl.MlDsa.X86_64.Round.Avx512.subZ
    highPack := Impl.MlDsa.X86_64.Round.W1.highPackZ
    lowBits := Impl.MlDsa.X86_64.Round.Avx512.lowBitsZ
    normLt := Impl.MlDsa.X86_64.Round.Avx512.normLtZ
    hintT0 := Impl.MlDsa.X86_64.Arith.T0.hintT0 .avx512
    useHintPack := Impl.MlDsa.X86_64.Round.W1.useHintPackZ
    bitUnpack := Impl.MlDsa.X86_64.Pack.Avx512.bitUnpackZ
    unpackT1 := Impl.MlDsa.X86_64.Pack.Avx512.unpackT1Z
    addWin := Impl.MlDsa.X86_64.Arith.WindowsZ.addWindows
    smallTable := Impl.MlDsa.X86_64.Arith.Small.smallTableH
    tables := .half
    windows := Impl.MlDsa.X86_64.Arith.WindowsZ.windows
    ahead := fun ℓ => some (aheadZ ℓ)
    ballState := true
    sfx := "_avx512"
    nsfx := "_avx512" }

theorem avx512_sides : ArithSides avx512Backend Impl.Scrub.X86_64.VecLevel.evex.level :=
  ⟨by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide,
    fun ℓ c h => by
      cases h
      exact aheadZ_side ℓ,
    by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by decide +kernel⟩

/-- AVX-512 arithmetic, rounding, hints and unpacking, and the AVX-512VL four-state permutation in the samplers: its other
functions are the AVX2 code's, which it calls by their names (`asfx`, `_avx2`), so that they are emitted once. Signing
samples every mask with `ahead`, and so calls neither `expandMask4` nor `expandMask8`. -/
def ArithImpl.avx512 : ArithImpl where
  code := avx512Backend
  ok := { ArithImpl.avx2.ok with
    ntt := FnOk.of Arith.Avx512.ntt_verified (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
    nttFrom := FnOk.of Arith.Avx512.from_verified (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
    invNtt := FnOk.of Arith.Avx512.inv_verified (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
    rej8 :=
      have h := Proof.MlKem.X86_64.nospMx_of (c := Impl.MlDsa.X86_64.Sample.Rej8.rej8 (some true)) (by lit_decide)
      ⟨Rej8.rej8_verified, h.1, h.2, by lit_decide,
        by lit_decide, Code.all_of_spTest (by lit_decide), fun _ _ _ => Rej8.rej8_ret⟩
    streams := ⟨true, FnOk.of (Streams.streams_verified (fast := true)) (by lit_decide) (by lit_decide) (by lit_decide)
      (by lit_decide)⟩
    dot := fun c hc => by
      rcases hc with rfl | rfl | rfl
      · exact FnOk.of Arith.ZDot.sum_verified4 (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
      · exact FnOk.of Arith.ZDot.sum_verified5 (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
      · exact FnOk.of Arith.ZDot.sum_verified7 (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
    dotV := fun c hc => by
      rcases hc with rfl | rfl | rfl
      · exact FnOk.of Arith.ZDot.sum_verified5 (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
      · exact FnOk.of Arith.ZDot.sum_verified6 (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
      · exact FnOk.of Arith.ZDot.sum_verified8 (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
    sub := FnOk.of Round.Avx512.sub_verified (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
    highPack := FnOk.of Round.W1.highZ_verified (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
    lowBits := FnOk.of Round.Avx512.lowBits_verified (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
    normLt := FnOk.of Round.Avx512.normLt_verified (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
    hintT0 := FnOk.of (Arith.T0.verified .avx512) (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
    useHintPack := FnOk.of Round.W1.hintZ_verified (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
    bitUnpack := FnOk.of UnpackZ.verified (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
    unpackT1 := FnOk.of UnpackZ.t1_verified (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
    addWin := FnOk.of Arith.WindowsZ.verified (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
    smallTable := fun η hη => FnOk.of (Arith.SmallF.smallTableH_verified hη) (by rcases hη with rfl | rfl <;> lit_decide)
      (by rcases hη with rfl | rfl <;> lit_decide) (by rcases hη with rfl | rfl <;> lit_decide) (by rcases hη with rfl | rfl <;> lit_decide)
    windows := FnOk.of Arith.WindowsZ.windows_verified (by lit_decide) (by lit_decide) (by lit_decide) (by lit_decide)
    ahead := fun ℓ c h => by
      cases h
      exact aheadZ_ok ℓ
    rej7 := RejhOk.of (Proof.MlKem.X86_64.nospMx_of (by lit_decide)) (by lit_decide) (by lit_decide) (Code.all_of_spTest (by lit_decide))
    rej3 := RejhOk.of (Proof.MlKem.X86_64.nospMx_of (by lit_decide)) (by lit_decide) (by lit_decide) (Code.all_of_spTest (by lit_decide)) }
  features := ["avx", "avx2", "avx512f", "avx512vl", "avx512bw"]
  level := .evex
  sides := avx512_sides

/-- The AVX-512 code's backend with the secrets' sampler that compresses with AVX512_VBMI2. -/
abbrev vbmi2Backend : Backend := { avx512Backend with
    rejBounded := Impl.MlDsa.X86_64.Sample.rejBoundedVbmi2
    bsfx := "_vbmi2" }

/-- `ArithImpl.avx512` with that sampler, which only key generation calls: its other functions, and their names,
are those of `avx512`. -/
def ArithImpl.vbmi2 : ArithImpl where
  code := vbmi2Backend
  ok := { ArithImpl.avx512.ok with
    rejBounded := .of_bits Sample.RejBoundedZ.verified Sample.RejBoundedZ.verified_ret (by lit_decide) }
  features := ["avx", "avx2", "avx512f", "avx512vl", "avx512bw", "avx512vbmi2", "popcnt"]
  level := .evex
  sides := { avx512_sides with rejBounded := by lit_decide }
  keyGenSfx := "_vbmi2"

end VG.Proof.MlDsa.X86_64
