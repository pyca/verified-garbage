module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Round.Avx512
public import VerifiedGarbage.Proof.MlDsa.X86_64.Round.YHint
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Avx512
public import VerifiedGarbage.Proof.Framework.X86_64.ZLaneSse
public import VerifiedGarbage.Proof.MlDsa.X86_64.Round.Bits
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.ZFrame
import VerifiedGarbage.Proof.Framework.X86_64.ZFrameBlock
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.YBase
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Round.Avx512
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Round.YHint
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Avx512
meta import VerifiedGarbage.Proof.Framework.X86_64.ZLaneSse
meta import VerifiedGarbage.Proof.Framework.X86_64.Avx512
meta import VerifiedGarbage.Proof.Framework.X86_64.ZFrame
meta import VerifiedGarbage.Proof.Framework.X86_64.ZFrameBlock
meta import VerifiedGarbage.Proof.Framework.X86_64.Sse
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.YBase
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Round.Bits
meta import VerifiedGarbage.Proof.MlKem.X86_64.Wp
meta import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly

/-!
# ML-DSA on x86-64: the rounding functions with AVX-512

`Impl/MlDsa/X86_64/Round/Avx512.lean` runs the SSE2 code of the AVX2
functions on each 128-bit lane of `zmm` registers (`toZ`), so the proofs of
that code (`hbX_ok`, `lbX_ok`, …) hold of each lane (`ZDot.zlanes`). What is
new is the constants in every lane (`zC_ok`), the 64-byte loads and stores,
the loop of 16, and the ends of `norm_lt` and `make_hint`, which fold the
upper lanes into the lowest.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Round.Z

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Round
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.X86_64.Arith
open VG.Proof.MlDsa.X86_64.Arith.ZDot (ZOnly zlanes setZ_ok lane_readW512)
open VG.Proof.MlDsa.X86_64.Arith.Avx512 (coeffAt_write512 pR_contains64)
open VG.Proof.MlDsa.X86_64.Round (HbC bc_ofDwords)
open VG.Proof.MlKem.X86_64 (Keep XOnly GOnly WP.keep ifp ifn add_ofNat_zero wp_countdown)
open VG.Impl.MlKem.X86_64 (xb xmov rcxLoop at_)
open VG.Spec.MlDsa (q n)
open VG.Proof.MlDsa (coeffAt)

/-! ## Constants in every lane -/

theorem zcopy_ok (r : XReg) (s : State) :
    WP isa (.block [zcopy r]) s fun s' => (∀ l < 4, s'.zlane r l = s.zlane r 0) ∧ ZOnly [r] s s' :=
  WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ⟨fun l hl => by
      rw [zlane_vshufi32x4 _ _ _ _ _ _ hl, ifp rfl, shuf4Lanes_eq, ite_self]
      congr 1
      rcases (by omega_using [hl] : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl <;> rfl,
    { toVKeep := VKeep.setZ .., lane := fun r' hr l hl => by
        rw [zlane_vshufi32x4 _ _ _ _ _ _ hl, ifn (by simpa using hr)] }⟩⟩

/-- `zcopy` of each register of `rs`. -/
theorem zcopies_ok : ∀ (rs : List XReg) (s : State),
    WP isa (.block (rs.map zcopy)) s fun s' => (∀ r ∈ rs, ∀ l < 4, s'.zlane r l = s.zlane r 0) ∧ ZOnly rs s s'
  | [], s => WP.block_nil ⟨fun _ h => absurd h List.not_mem_nil, ZOnly.refl _ _⟩
  | r :: rs, s => by
    rw [List.map_cons, show zcopy r :: rs.map zcopy = [zcopy r] ++ rs.map zcopy from rfl, WP.block_append_iff]
    refine WP.mono (zcopy_ok r s) fun s1 ⟨c1, o1⟩ => WP.mono (zcopies_ok rs s1) fun s2 ⟨c2, o2⟩ =>
      ⟨fun r' hr' l hl => ?_, o1.trans o2⟩
    by_cases h : r' ∈ rs
    · rw [c2 r' h l hl]
      by_cases e : r' = r
      · subst e; rw [c1 0 (by decide)]
      · rw [o1.lane r' (by simpa using e) 0 (by decide)]
    · rw [o2.lane r' h l hl]
      rcases List.mem_cons.mp hr' with rfl | h'
      · exact c1 l hl
      · exact absurd h' h

/-- The constants of `hbX` and `lbX` in every lane. -/
def ZC (g : Nat) (s : State) : Prop :=
  ∀ l < 4, s.zlane .xmm8 l = bc 127 ∧ s.zlane .xmm9 l = bc (BitVec.ofNat 32 (dAdd g)) ∧
    s.zlane .xmm10 l = bc (BitVec.ofNat 32 (dMod g)) ∧ s.zlane .xmm15 l = qV

theorem ZC.hbc {g : Nat} {s : State} (h : ZC g s) {l : Nat} (hl : l < 4) : HbC g (s.zproj l) :=
  ⟨by rw [State.zproj_xmm, (h l hl).1]; exact bc_ofDwords _, by rw [State.zproj_xmm, (h l hl).2.1]; exact bc_ofDwords _,
    by rw [State.zproj_xmm, (h l hl).2.2.1]; exact bc_ofDwords _⟩

theorem ZC.q {g : Nat} {s : State} (h : ZC g s) {l : Nat} (hl : l < 4) : (s.zproj l).xmm .xmm15 = qV := by
  rw [State.zproj_xmm, (h l hl).2.2.2]

/-- The constants are kept by code that writes only `zmm0` to `zmm7` and `zmm11` to `zmm14`. -/
theorem ZC.keep {g : Nat} {s s' : State} (h : ZC g s) {rs : List XReg}
    (hr : ∀ r ∈ rs, r ∈ [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7, .xmm11, .xmm12, .xmm13, .xmm14])
    (hl : ∀ r ∉ rs, ∀ l < 4, s'.zlane r l = s.zlane r l) : ZC g s' := fun l hl' => by
  have n : ∀ r ∈ [XReg.xmm8, .xmm9, .xmm10, .xmm15], r ∉ rs := fun r hr' hr'' => by
    have := hr r hr''; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl <;> exact absurd this (by decide)
  rw [hl _ (n _ (by simp)) l hl', hl _ (n _ (by simp)) l hl', hl _ (n _ (by simp)) l hl', hl _ (n _ (by simp)) l hl']
  exact h l hl'

theorem zC_ok (g : Nat) (s : State) :
    WP isa (.block (zC g)) s fun s' => ZC g s' ∧ Keep [.rax] s s' ∧ s'.mem = s.mem := by
  rw [zC, WP.block_append_iff]
  refine WP.mono (yC_ok g s) fun s1 ⟨y1, k1, m1, _, _⟩ => WP.mono (zcopies_ok _ s1) fun s2 ⟨c2, o2⟩ =>
    ⟨fun l hl => ⟨?_, ?_, ?_, ?_⟩, ⟨fun r hr => by rw [o2.gpr]; exact k1.1 r hr, by rw [o2.rd]; exact k1.2.1,
      by rw [o2.wr]; exact k1.2.2⟩, by rw [o2.mem, m1]⟩
  · rw [c2 _ (by simp) l hl, State.zlane_lt2 _ _ (by decide)]; exact (y1 0 (by decide)).1
  · rw [c2 _ (by simp) l hl, State.zlane_lt2 _ _ (by decide)]; exact (y1 0 (by decide)).2.1
  · rw [c2 _ (by simp) l hl, State.zlane_lt2 _ _ (by decide)]; exact (y1 0 (by decide)).2.2.1
  · rw [c2 _ (by simp) l hl, State.zlane_lt2 _ _ (by decide)]; exact (y1 0 (by decide)).2.2.2

/-! ## Loads -/

/-- A load of sixteen coefficients. -/
theorem zld_ok {s : State} {d : XReg} {r : Reg} {p : Addr} {j : Nat} (hj : j < 16)
    (hm : s.gpr r = coeffAddr p (16 * j)) (hp : pR p ∈ s.rd ++ s.wr) :
    WP isa (.block [.vmovdqu32Load d (at_ r 0)]) s fun s' =>
      (∀ l < 4, ∀ e < 4, dword (s'.zlane d l) e = coeffAt s.mem p (16 * j + (4 * l + e))) ∧ ZOnly [d] s s' := by
  obtain hea : s.ea (at_ r 0) = coeffAddr p (16 * j) := by rw [VG.Proof.MlKem.X86_64.ea_at, add_ofNat_zero, hm]
  refine WP.block_cons_iff.mpr ⟨_, by
    simp only [exec, State.load512, hea]
    rw [ifp ⟨_, hp, pR_contains64 p hj⟩]; rfl, WP.block_nil ?_⟩
  obtain ⟨a, b⟩ := setZ_ok s d fun l => (s.mem.readW (coeffAddr p (16 * j)) 512).extractLsb' (128 * l) 128
  refine ⟨fun l hl e he => ?_, b⟩
  rw [a l hl, lane_readW512 _ _ hl, dword_readW _ _ he, lane_load, coeffAddr_add, ← coeffAt_eq, Nat.add_assoc]

/-- `coeffAddr p (16 i)` and the 64 bytes after it. -/
theorem ptr64 (p : Addr) (i : Nat) : coeffAddr p (16 * i) + 64 = coeffAddr p (16 * (i + 1)) := by
  rw [show (64 : BitVec 64) = BitVec.ofNat 64 (4 * 16) from rfl, coeffAddr_add, show 16 * i + 16 = 16 * (i + 1) by omega_using []]

theorem coeffAddr_zero (p : Addr) : coeffAddr p (16 * 0) = p := by
  rw [Nat.mul_zero, coeffAddr, Nat.mul_zero, add_ofNat_zero]

/-- `rcxLoop 16 body`: the body runs 16 times, from a state that the `mov` of
the count changed in `rcx` only. -/
theorem wp_rcxLoopZ {body : List Instr} (Inv : Nat → State → Prop) {Q : State → Prop} {s₀ : State}
    (h0 : ∀ s, GOnly [.rcx] s₀ s → (∀ r l, s.zlane r l = s₀.zlane r l) → Inv 0 s)
    (hbody : ∀ i < 16, ∀ s, Inv i s →
      WP isa (.block (body ++ ([.alu .sub .rcx (.imm 1)] : List Instr))) s fun s' => Inv (i + 1) s' ∧
        s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0))
    (hQ : ∀ s, Inv 16 s → Q s) :
    WP isa (rcxLoop 16 body) s₀ Q :=
  WP.seq (WP.mono (Q := fun (s1 : State) => GOnly [.rcx] s₀ s1 ∧ (∀ r l, s1.zlane r l = s₀.zlane r l) ∧
    s1.gpr .rcx = BitVec.ofNat 64 16) (by vrund; exact ⟨by gonlyd, fun _ _ => rfl⟩) fun s1 ⟨o1, z1, hcx⟩ =>
    wp_countdown (N := 16) (by decide) (by decide) Inv (fun i hi u hI _ => hbody i hi u hI) hQ (h0 s1 o1 z1) hcx)

/-! ## A map of the coefficients, sixteen at a time -/

namespace ZMap

/-- After `i` vectors of sixteen, each coefficient of `out` before `16i` is `v k`. -/
structure Inv (s₀ : State) (g : Nat) (v : Nat → BitVec 32) (i : Nat) (s : State) : Prop where
  rdi : s.gpr .rdi = coeffAddr (s₀.gpr .rdi) (16 * i)
  r10 : s.gpr .r10 = coeffAddr (s₀.gpr .rdx) (16 * i)
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  zc : ZC g s
  frame : Frame [pR (s₀.gpr .rdx)] s₀.mem s.mem
  coeff : ∀ k < 256, coeffAt s.mem (s₀.gpr .rdx) k = if k < 16 * i then v k else coeffAt s₀.mem (s₀.gpr .rdx) k

section
variable {s₀ : State} (hrd : s₀.rd = [pR (s₀.gpr .rdi)]) (hwr : s₀.wr = [pR (s₀.gpr .rdx)])
  (hdis : (pR (s₀.gpr .rdi)).Disjoint (pR (s₀.gpr .rdx)))
  {g : Nat} {x : List Instr} {d : XReg} {L : BitVec 32 → BitVec 32}
  (hX : ∀ t : State, HbC g t → t.xmm .xmm15 = qV →
    WP isa (.block x) t fun t' => (∀ e < 4, dword (t'.xmm d) e = L (dword (t.xmm .xmm0) e)) ∧
      XOnly [.xmm0, .xmm1, .xmm2, .xmm3] t t')
  (hY : zlaneSseBlock (toZ x) = some x)
include hrd hwr hdis hX hY

/-- An iteration, which stores `L` of the sixteen coefficients of `r` to `out`. -/
theorem step {i : Nat} (hi : i < 16) {s : State}
    (hI : Inv s₀ g (fun k => L (coeffAt s₀.mem (s₀.gpr .rdi) k)) i s) :
    WP isa (.block (bitsBodyZ x d ++ ([.alu .sub .rcx (.imm 1)] : List Instr))) s fun s' =>
      Inv s₀ g (fun k => L (coeffAt s₀.mem (s₀.gpr .rdi) k)) (i + 1) s' ∧
        s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) := by
  obtain hw : pR (s₀.gpr .rdx) ∈ s.wr := by rw [hI.wr, hwr]; simp
  obtain hr : pR (s₀.gpr .rdi) ∈ s.rd ++ s.wr := by rw [hI.rd, hrd]; simp
  rw [bitsBodyZ, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (zld_ok hi hI.rdi hr) fun s1 ⟨L1, o1⟩ => ?_
  obtain zc1 : ZC g s1 := hI.zc.keep (by simp) o1.lane
  rw [WP.block_append_iff]
  refine WP.mono (zlanes hY (P := fun l t => ∀ e < 4, dword (t.xmm d) e = L (dword ((s1.zproj l).xmm .xmm0) e))
    fun l hl => hX _ (zc1.hbc hl) (zc1.q hl)) fun s3 ⟨B3, o3⟩ => ?_
  obtain o13 := o1.trans o3
  obtain zc3 : ZC g s3 := zc1.keep (by simp) o3.lane
  obtain g3 : s3.gpr .r10 = coeffAddr (s₀.gpr .rdx) (16 * i) := by rw [o13.gpr, hI.r10]
  obtain w0 : InRegions s3.wr (s3.gpr .r10) 64 := by rw [o13.wr, g3, hI.wr, hwr]; exact ⟨_, by simp, pR_contains64 _ hi⟩
  obtain hc : ∀ l < 4, ∀ e < 4, dword (s3.zlane d l) e = L (coeffAt s₀.mem (s₀.gpr .rdi) (16 * i + (4 * l + e))) :=
    fun l hl e he => by
      refine (B3 l hl e he).trans ?_
      rw [State.zproj_xmm, L1 l hl e he,
        coeffAt_frame hI.frame (by simpa using hdis) (by rw [n_eq]; omega_using [hi, hl, he])]
  vrund [State.store512_eq, State.setMem_gpr, State.setMem_wr, State.setMem_mem, State.setMem_rd, w0]
  rw [g3, o13.mem]
  refine ⟨⟨?_, ?_, ?_, ?_, zc3.keep (rs := []) (by simp) fun _ _ _ _ => rfl, ?_, fun k hk => ?_⟩,
    by rw [o13.gpr], by rw [o13.gpr]⟩
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq, State.setMem_gpr]
    rw [o13.gpr, hI.rdi]; exact ptr64 _ i
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq, State.setMem_gpr]
    exact ptr64 _ i
  · simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags, State.setMem_rd]; rw [o13.rd, hI.rd]
  · simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags, State.setMem_wr]; rw [o13.wr, hI.wr]
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags, State.setMem_mem]
    exact hI.frame.writeW (List.mem_singleton_self _) _ (pR_contains64 _ hi)
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags, State.setMem_mem]
    rw [coeffAt_write512 _ _ hi _ hk]
    split
    · rename_i h
      rw [ifp (show k < 16 * (i + 1) by omega_using [h]),
        show 32 * (k % 16) = 8 * (16 * (k % 16 / 4) + 4 * (k % 16 % 4)) by omega_using []]
      refine (State.zmm_extract s3 d (by omega_using []) (by omega_using [])).trans ?_
      rw [hc _ (by omega_using []) _ (by omega_using []), show 16 * i + (4 * (k % 16 / 4) + k % 16 % 4) = k by omega_using [h]]
    · rename_i h
      rw [hI.coeff k hk]
      by_cases h' : k < 16 * i
      · rw [ifp h', ifp (by omega_using [h'])]
      · rw [ifn h', ifn (by omega_using [h, h'])]

/-- The constants and the loop. -/
theorem loop_ok {s : State} (hs0 : s.gpr .rdi = s₀.gpr .rdi) (hs10 : s.gpr .r10 = s₀.gpr .rdx)
    (hsrd : s.rd = s₀.rd) (hswr : s.wr = s₀.wr) (hsm : s.mem = s₀.mem) :
    WP isa (.seq (.block (zC g)) (rcxLoop 16 (bitsBodyZ x d))) s fun s' =>
      Frame [pR (s₀.gpr .rdx)] s₀.mem s'.mem ∧
        ∀ k < 256, coeffAt s'.mem (s₀.gpr .rdx) k = L (coeffAt s₀.mem (s₀.gpr .rdi) k) := by
  refine WP.seq (WP.mono (zC_ok g s) fun w ⟨zc, k1, m1⟩ => ?_)
  refine wp_rcxLoopZ (Inv s₀ g fun k => L (coeffAt s₀.mem (s₀.gpr .rdi) k))
    (fun s1 o1 z1 => ⟨by rw [o1.keep.gpr (by decide), k1.gpr (by decide), hs0, coeffAddr_zero],
      by rw [o1.keep.gpr (by decide), k1.gpr (by decide), hs10, coeffAddr_zero],
      by rw [o1.keep.2.1, k1.2.1, hsrd], by rw [o1.keep.2.2, k1.2.2, hswr],
      fun l hl => by rw [z1, z1, z1, z1]; exact zc l hl,
      by rw [o1.mem, m1, hsm]; exact Frame.refl _ _, fun k _ => by rw [o1.mem, m1, hsm, ifn (by omega_using [])]⟩)
    (fun i hi u hI => step hrd hwr hdis hX hY hi hI)
    (fun u hI => ⟨hI.frame, fun k hk => by rw [hI.coeff k hk, ifp (by omega_using [hk])]⟩)

end

end ZMap

/-! ## `norm_lt`'s loop -/

theorem lane_nlXZ : zlaneSseBlock (toZ nlX) = some nlX := by decide +kernel

namespace ZNormL

open VG.Proof.MlDsa.X86_64.Round (Good nlL nlL_msb nlX_ok)
open VG.Proof.MlDsa (Reduced)

/-- After `i` vectors of sixteen: the top bit of doubleword `e` of lane `l` of
`zmm10` is whether coefficients `16j + 4l + e`, `j < i`, are good. -/
structure Inv (s₀ : State) (b : BitVec 32) (i : Nat) (s : State) : Prop where
  rdi : s.gpr .rdi = coeffAddr (s₀.gpr .rdi) (16 * i)
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  mem : s.mem = s₀.mem
  c8 : ∀ l < 4, s.zlane .xmm8 l = bc b
  c9 : ∀ l < 4, s.zlane .xmm9 l = bc (BitVec.ofNat 32 (q - b.toNat))
  acc : ∀ l < 4, ∀ e < 4, (dword (s.zlane .xmm10 l) e).msb = true ↔
    ∀ j < i, Good b.toNat (coeffAt s₀.mem (s₀.gpr .rdi) (16 * j + 4 * l + e)).toNat

theorem step {s₀ : State} (hrd : pR (s₀.gpr .rdi) ∈ s₀.rd) (hr : Reduced s₀.mem (s₀.gpr .rdi)) {b : BitVec 32}
    (hb : b.toNat ≤ q) {i : Nat} (hi : i < 16) {s : State} (hI : Inv s₀ b i s) :
    WP isa (.block (nlBodyZ ++ ([.alu .sub .rcx (.imm 1)] : List Instr))) s fun s' =>
      Inv s₀ b (i + 1) s' ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) := by
  obtain hr' : pR (s₀.gpr .rdi) ∈ s.rd ++ s.wr := by rw [hI.rd]; exact List.mem_append_left _ hrd
  rw [nlBodyZ, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (zld_ok hi hI.rdi hr') fun s1 ⟨L1, o1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (zlanes lane_nlXZ (P := fun l t => ∀ e < 4, dword (t.xmm .xmm10) e =
      dword ((s1.zproj l).xmm .xmm10) e &&& nlL (dword ((s1.zproj l).xmm .xmm0) e) (dword ((s1.zproj l).xmm .xmm8) e)
        (dword ((s1.zproj l).xmm .xmm9) e)) fun l hl => nlX_ok _) fun s3 ⟨B3, o3⟩ => ?_
  obtain o13 := o1.trans o3
  vrund
  refine ⟨⟨?_, ?_, ?_, ?_, fun l hl => ?_, fun l hl => ?_, fun l hl e he => ?_⟩, ?_⟩
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
    rw [o13.gpr, hI.rdi]; exact ptr64 _ i
  · simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags]; rw [o13.rd, hI.rd]
  · simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags]; rw [o13.wr, hI.wr]
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]; rw [o13.mem, hI.mem]
  · exact (o13.lane _ (by decide) l hl).trans (hI.c8 l hl)
  · exact (o13.lane _ (by decide) l hl).trans (hI.c9 l hl)
  · obtain hx : dword ((s1.zproj l).xmm .xmm0) e = coeffAt s₀.mem (s₀.gpr .rdi) (16 * i + 4 * l + e) := by
      rw [State.zproj_xmm, L1 l hl e he, hI.mem, Nat.add_assoc]
    obtain h8 : dword ((s1.zproj l).xmm .xmm8) e = b := by
      rw [State.zproj_xmm, o1.lane _ (by decide) l hl, hI.c8 l hl]; exact bc_ofDwords _ e he
    obtain h9 : dword ((s1.zproj l).xmm .xmm9) e = BitVec.ofNat 32 (q - b.toNat) := by
      rw [State.zproj_xmm, o1.lane _ (by decide) l hl, hI.c9 l hl]; exact bc_ofDwords _ e he
    obtain h10 : (s1.zproj l).xmm .xmm10 = s.zlane .xmm10 l := by rw [State.zproj_xmm, o1.lane _ (by decide) l hl]
    change (dword ((s3.zproj l).xmm .xmm10) e).msb = true ↔ _
    rw [B3 l hl e he, BitVec.msb_and, Bool.and_eq_true, hx, h8, h9, h10,
      nlL_msb (hr _ (by show _ < 256; omega_using [hi, hl, he])) hb,
      decide_eq_true_iff, hI.acc l hl e he]
    refine ⟨fun ⟨h₁, h₂⟩ j hj => ?_, fun h => ⟨fun j hj => h j (by omega_using [hj]), h i (by omega_using [])⟩⟩
    rcases (by omega_using [hj] : j < i ∨ j = i) with hj | rfl
    exacts [h₁ j hj, h₂]
  · exact ⟨by rw [o13.gpr], by rw [o13.gpr]⟩

end ZNormL

end VG.Proof.MlDsa.X86_64.Round.Z

/-! ## `vg_mldsa_low_bits_avx512` -/

namespace VG.Proof.MlDsa.X86_64.Round

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Round VG.Proof.MlDsa.Round
open VG.Spec.MlDsa VG.Proof.MlDsa
open VG.Proof.MlKem.X86_64 (Keep Keep.gpr WP.keep gprPreserved_of XOnly ifp ifn)
open VG.Impl.MlKem.X86_64 (rcxLoop)
open VG.Proof.MlDsa.X86_64.Arith (qV bc)
open VG.Proof.MlDsa.X86_64.Round.Z

section
variable {post : State → State → Prop} {s₀ : State} (hp : (bitsK post).pre s₀)
include hp

/-- The prologue, the loop of the `γ₂` it compared, and the epilogue: `out` holds `L γ₂` of each
coefficient of `r`. -/
theorem zbits_ok {x : Nat → List Instr} {d : XReg} {L : Nat → BitVec 32 → BitVec 32}
    (hX : ∀ g, (g = g32 ∨ g = g88) → ∀ t : State, HbC g t → t.xmm .xmm15 = qV →
      WP isa (.block (x g)) t fun t' => (∀ e < 4, dword (t'.xmm d) e = L g (dword (t.xmm .xmm0) e)) ∧
        XOnly [.xmm0, .xmm1, .xmm2, .xmm3] t t')
    (hY : ∀ g, (g = g32 ∨ g = g88) → zlaneSseBlock (toZ (x g)) = some (x g)) :
    WP isa (bitsZ x d) s₀ fun s' =>
      (∀ k < 256, coeffAt s'.mem (s₀.gpr .rdx) k = L (arg32 s₀ .rsi) (coeffAt s₀.mem (s₀.gpr .rdi) k)) ∧
        Frame [pR (s₀.gpr .rdx)] s₀.mem s'.mem := by
  unfold bitsZ
  refine WP.seq (WP.mono (prologue_rsi_rdx s₀) fun s₁ ⟨⟨h10, hz, hm⟩, hk⟩ => ?_)
  obtain h0 : s₁.gpr .rdi = s₀.gpr .rdi := hk.gpr (by decide)
  obtain go : ∀ g, arg32 s₀ .rsi = g → (g = g32 ∨ g = g88) →
      WP isa (.seq (.block (zC g)) (rcxLoop 16 (bitsBodyZ (x g) d))) s₁ fun s' =>
        (∀ k < 256, coeffAt s'.mem (s₀.gpr .rdx) k = L (arg32 s₀ .rsi) (coeffAt s₀.mem (s₀.gpr .rdi) k)) ∧
          Frame [pR (s₀.gpr .rdx)] s₀.mem s'.mem := fun g hge hg =>
    WP.mono (ZMap.loop_ok hp.1 hp.2.1 hp.2.2.1 (hX g hg) (hY g hg) h0 h10 hk.2.1 hk.2.2 hm)
      fun _ ⟨hf, hc⟩ => ⟨fun k hk => by rw [hc k hk, hge], hf⟩
  obtain hite : WP isa (.ite .e (.seq (.block (zC g32)) (rcxLoop 16 (bitsBodyZ (x g32) d)))
      (.seq (.block (zC g88)) (rcxLoop 16 (bitsBodyZ (x g88) d)))) s₁ fun s' =>
        (∀ k < 256, coeffAt s'.mem (s₀.gpr .rdx) k = L (arg32 s₀ .rsi) (coeffAt s₀.mem (s₀.gpr .rdi) k)) ∧
          Frame [pR (s₀.gpr .rdx)] s₀.mem s'.mem := by
    refine WP.ite (M := isa) _ (show isa.eval .e s₁ = _ from hz) (fun h => ?_) (fun h => ?_)
    · rw [sub_beq_zero32, decide_eq_true_eq] at h
      exact go _ ((gamma_cases hp.2.2.2.2.2.1).1 h) (.inl rfl)
    · rw [sub_beq_zero32, decide_eq_false_iff_not] at h
      exact go _ ((gamma_cases hp.2.2.2.2.2.1).2 h) (.inr rfl)
  refine WP.seq (WP.mono hite fun u ⟨hc, hf⟩ => ?_)
  refine WP.mono (Q := fun (u' : State) => u'.mem = u.mem) (by vrund; rfl) fun u' hm' => ?_
  rw [hm']
  exact ⟨hc, hf⟩

end

theorem lane_lbZ : ∀ g, (g = g32 ∨ g = g88) → zlaneSseBlock (toZ (lbX g)) = some (lbX g) := by
  intro g hg; rcases hg with rfl | rfl <;> decide +kernel

theorem lowBitsZ_correct (s₀ : State) (hp : lowBitsK.pre s₀) :
    ∃ t s', Exec isa lowBitsAvx512 s₀ t s' ∧ abiPreserved s₀ s' ∧ lowBitsK.post s₀ s' := by
  obtain ⟨t, s', he, ⟨hv, hf⟩, hk⟩ := WP.keep [.rax, .rcx, .rsi, .rdi, .r10]
    (zbits_ok hp (L := lbL) (fun g hg t hc hq => lbX_ok hg t hc hq) lane_lbZ) (by decide +kernel)
  obtain hr : Reduced s₀.mem (s₀.gpr .rdi) := hp.2.2.2.2.2.2
  refine ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he (gprPreserved_of hk (by decide) hf ?_), ?_⟩
  · simpa using hp.2.2.2.2.1
  · refine polyIs_of_toNat fun k hk => ?_
    rw [hv k hk, map_get _ _ hk, lbL_toNat hp.2.2.2.2.2.1 (hr k hk), polyAt_get _ _ hk]

theorem lowBitsZ_ct : ConstantTime isa lowBitsK.pre lowBitsK.pub lowBitsAvx512 :=
  VG.Taint.constantTime (A := X86_64.taint) bitsτ bits_agree (by taint_decide)

theorem lowBitsZ_verified : Verified X86_64.target lowBitsAvx512 (lowBitsContract X86_64.abi) :=
  Verified.of_correct lowBitsZ_correct lowBitsZ_ct (by
    round_implies [lowBitsContract, bitsSig, lowBitsK, bitsK, X86_64.abi, X86_64.argRegs] [bitsSat]
      using bitsSat)

/-! ## `vg_mldsa_norm_lt_avx512` -/

/-- The constants of the loop in every lane: `b`, `q - b` and all ones. -/
theorem nlConstsZ_ok (s : State) (hb : ((s.gpr .rsi).setWidth 32).toNat ≤ q) :
    WP isa (.block nlConstsZ) s fun s' =>
      (∀ l < 4, s'.zlane .xmm8 l = bc ((s.gpr .rsi).setWidth 32) ∧
        s'.zlane .xmm9 l = bc (BitVec.ofNat 32 (q - ((s.gpr .rsi).setWidth 32).toNat)) ∧
        s'.zlane .xmm10 l = bc (BitVec.allOnes 32)) ∧ Keep [.rax] s s' ∧ s'.mem = s.mem := by
  rw [nlConstsZ, WP.block_append_iff]
  refine WP.mono (nlConsts_ok s hb) fun s1 ⟨c1, k1, m1, _⟩ => WP.mono (zcopies_ok _ s1) fun s2 ⟨c2, o2⟩ =>
    ⟨fun l hl => ⟨?_, ?_, ?_⟩, ⟨fun r hr => by rw [o2.gpr]; exact k1.1 r hr, by rw [o2.rd]; exact k1.2.1,
      by rw [o2.wr]; exact k1.2.2⟩, by rw [o2.mem, m1]⟩
  · rw [c2 _ (by simp) l hl, State.zlane_lt2 _ _ (by decide)]; exact (c1 0 (by decide)).1
  · rw [c2 _ (by simp) l hl, State.zlane_lt2 _ _ (by decide)]; exact (c1 0 (by decide)).2.1
  · rw [c2 _ (by simp) l hl, State.zlane_lt2 _ _ (by decide)]; exact (c1 0 (by decide)).2.2

/-- The upper half of `zmm10` ANDed into its lower half: every top bit of `ymm10` is then set exactly
when every top bit of `zmm10` was. -/
theorem nlFold_ok (s : State) :
    WP isa (.block nlFold) s fun s' =>
      (allMsb s' = true ↔ ∀ l < 4, ∀ e < 4, (dword (s.zlane .xmm10 l) e).msb = true) ∧
        s'.gpr = s.gpr ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ⟨?_,
    by simp only [ZOp.exec_gpr], by simp only [ZOp.exec_mem], by simp only [ZOp.exec_rd],
    by simp only [ZOp.exec_wr]⟩⟩⟩
  generalize hs1 : (ZOp.vshufi32x4 .xmm1 .xmm10 .xmm10 0x4E).exec s = s1
  obtain h10 : ∀ l < 4, s1.zlane .xmm10 l = s.zlane .xmm10 l := fun l hl => by
    rw [← hs1, zlane_vshufi32x4 _ _ _ _ _ _ hl, ifn (by decide)]
  obtain h1 : ∀ l < 2, s1.zlane .xmm1 l = s.zlane .xmm10 (l + 2) := fun l hl => by
    rw [← hs1, zlane_vshufi32x4 _ _ _ _ _ _ (by omega_using [hl]), ifp rfl, shuf4Lanes_eq, ite_self]
    rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl <;> rfl
  obtain hm : ∀ l < 2, ∀ e < 4, (dword (((ZOp.zbin .vpandq .xmm10 .xmm10 .xmm1).exec s1).lane .xmm10 l) e).msb =
      ((dword (s.zlane .xmm10 l) e).msb && (dword (s.zlane .xmm10 (l + 2)) e).msb) := fun l hl e _ => by
    rw [← State.zlane_lt2 _ _ hl, zlane_zbin _ _ _ _ _ _ (by omega_using [hl]), ifp rfl,
      show ZBinOp.vpandq.sse = .pand from rfl, VG.Proof.MlDsa.X86_64.Arith.dword_pand, BitVec.msb_and, h10 l (by omega_using [hl]), h1 l hl]
  simp only [allMsb, List.all_eq_true, List.mem_range]
  constructor
  · intro h l hl e he
    by_cases h2 : l < 2
    · have := h l h2 e he
      rw [hm l h2 e he, Bool.and_eq_true] at this
      exact this.1
    · have := h (l - 2) (by omega_using [hl, h2]) e he
      rw [hm _ (by omega_using [hl, h2]) e he, Bool.and_eq_true, show l - 2 + 2 = l by omega_using [h2]] at this
      exact this.2
  · intro h l hl e he
    rw [hm l hl e he, h l (by omega_using [hl]) e he, h (l + 2) (by omega_using [hl]) e he]
    rfl

section
variable {s₀ : State} (hp : normLtK.pre s₀)
include hp

theorem normLtZ_wp : WP isa normLtAvx512 s₀ fun s' =>
    ((s'.gpr .rax).setWidth 32 = if normRq [polyAt s₀.mem (s₀.gpr .rdi)] < arg32 s₀ .rsi then 1 else 0) ∧
      Frame [] s₀.mem s'.mem := by
  obtain hr : Reduced s₀.mem (s₀.gpr .rdi) := hp.2.2.2
  obtain hrd : pR (s₀.gpr .rdi) ∈ s₀.rd := by rw [hp.1]; simp
  unfold normLtAvx512
  refine WP.seq (WP.mono (nlPro_ok s₀) fun s₂ ⟨⟨hm2, hb2⟩, k2⟩ => ?_)
  obtain hbq : ((s₂.gpr .rsi).setWidth 32).toNat ≤ q := by rw [hb2]; exact Nat.min_le_right _ _
  refine WP.seq (WP.mono (nlConstsZ_ok s₂ hbq) fun s₃ ⟨hc, k3, m3⟩ => ?_)
  refine WP.seq (WP.mono (wp_rcxLoopZ (Q := fun s₄ => Z.ZNormL.Inv s₀ ((s₂.gpr .rsi).setWidth 32) 16 s₄)
    (Z.ZNormL.Inv s₀ ((s₂.gpr .rsi).setWidth 32)) (fun u o hz => ⟨?_, ?_, ?_, ?_,
      fun l hl => ?_, fun l hl => ?_, fun l hl e he => ?_⟩) (fun i hi u hI => Z.ZNormL.step hrd hr hbq hi hI)
    fun _ h => h) fun s₄ hI => ?_)
  · rw [o.keep.gpr (by decide), k3.gpr (by decide), k2.gpr (by decide), coeffAddr_zero]
  · rw [o.keep.2.1, k3.2.1, k2.2.1]
  · rw [o.keep.2.2, k3.2.2, k2.2.2]
  · rw [o.mem, m3, hm2]
  · rw [hz]; exact (hc l hl).1
  · rw [hz]; exact (hc l hl).2.1
  · rw [hz, (hc l hl).2.2, show dword (bc (BitVec.allOnes 32)) e = BitVec.allOnes 32 from bc_ofDwords _ e he]
    exact iff_of_true (by decide) fun j hj => absurd hj (Nat.not_lt_zero j)
  rw [WP.block_append_iff]
  refine WP.mono (nlFold_ok s₄) fun s₅ ⟨hall, _, m5, _, _⟩ => WP.mono (nlEnd_ok s₅) fun s' ⟨hv, hm', _, _, _⟩ => ⟨?_, ?_⟩
  · obtain hnorm : normRq [polyAt s₀.mem (s₀.gpr .rdi)] < arg32 s₀ .rsi ↔ allMsb s₅ = true := by
      rw [normRq_lt, hall]
      constructor
      · intro h l hl e he
        rw [hI.acc l hl e he]
        intro j hj
        obtain hk : 16 * j + 4 * l + e < 256 := by omega_using [hj, hl, he]
        obtain h' := h _ hk
        rw [normZq_lt, polyAt_val hr hk] at h'
        rw [hb2]
        exact (good_clamp (hr _ hk)).mpr h'
      · intro h k hk
        have hk' : k < 256 := hk
        obtain h' := (hI.acc (k % 16 / 4) (by omega_using []) (k % 4) (by omega_using [])).mp
          (h _ (by omega_using []) _ (by omega_using [])) (k / 16) (by omega_using [hk'])
        rw [show 16 * (k / 16) + 4 * (k % 16 / 4) + k % 4 = k by omega_using [], hb2] at h'
        rw [normZq_lt, polyAt_val hr hk]
        exact (good_clamp (hr _ hk)).mp h'
    rw [hv]
    by_cases h : allMsb s₅ = true
    · rw [ite_eq_left h, ite_eq_left (hnorm.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hnorm.mp h'))]
  · rw [hm', m5, hI.mem]; exact Frame.refl _ _

theorem normLtZ_correct : ∃ t s', Exec isa normLtAvx512 s₀ t s' ∧ abiPreserved s₀ s' ∧ normLtK.post s₀ s' := by
  obtain ⟨t, s', he, ⟨hv, hf⟩, hk⟩ := WP.keep [.rax, .rcx, .rsi, .rdi] (normLtZ_wp hp)
    (Proof.MlKem.X86_64.writesOnly_of (by decide +kernel))
  exact ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he (gprPreserved_of hk (by decide) hf (by simp)), hv⟩

end

theorem normLtZ_ct : ConstantTime isa normLtK.pre normLtK.pub normLtAvx512 :=
  VG.Taint.constantTime (A := X86_64.taint) (regsLo [.rdi, .rsp] [.rsi])
    (fun _ _ _ _ hp => agree_regsLo (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [hp.1, hp.2.1]) fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact hp.2.2)
    (by taint_decide)

theorem normLtZ_verified : Verified X86_64.target normLtAvx512 (normLtContract X86_64.abi) :=
  Verified.of_correct (fun _ hp => normLtZ_correct hp) normLtZ_ct (by
    round_implies [normLtContract, normLtSig, normLtK, X86_64.abi, X86_64.argRegs] [normSat] using normSat)

end VG.Proof.MlDsa.X86_64.Round

/-! ## `make_hint`'s loop -/

namespace VG.Proof.MlDsa.X86_64.Round.Z

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Round
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.X86_64.Arith
open VG.Proof.MlDsa.X86_64.Arith.ZDot (ZOnly zlanes)
open VG.Proof.MlDsa.X86_64.Arith.Avx512 (coeffAt_write512 pR_contains64)
open VG.Proof.MlDsa.X86_64.Round (HbC Bc bc_ofDwords mhL mhL_le mhMid_ok hbX_ok)
open VG.Proof.MlKem.X86_64 (Keep XOnly WP.keep ifp ifn)
open VG.Impl.MlKem.X86_64 (xb xmov yconst rcxLoop at_)
open VG.Spec.MlDsa (q n)
open VG.Proof.MlDsa (coeffAt Reduced gamma2s)

/-- `yconst r v`, which writes the `ymm` register `r` and no other `zmm` register. -/
theorem yconst_zok (r : XReg) (v : BitVec 32) (s : State) :
    WP isa (.block (yconst r v)) s fun s' => (∀ l < 2, s'.lane r l = ofDwords v v v v) ∧
      Keep [.rax] s s' ∧ s'.mem = s.mem ∧ ∀ r' ≠ r, ∀ l, s'.zlane r' l = s.zlane r' l := by
  apply WP.of_runBlock
  simp only [yconst, runBlock_cons, runStep_some, runBlock_nil, exec, VOp.exec, readSrc32, Option.map_some,
    Option.some.injEq, exists_eq_left', State.setReg32]
  refine ⟨fun l hl => ?_, ⟨fun r' hr' => ?_, rfl, rfl⟩, rfl, fun r' hr' l => ?_⟩
  · rw [State.lane_setV256, ifp rfl]
    have : dword (((s.setReg .rax (v.setWidth 64)).setV .l128 r ((0 : BitVec 64) ++
        (s.setReg .rax (v.setWidth 64)).gpr .rax) 0).xmm r) 0 = v := by
      rw [RegUpd.xmm_setV, ifp rfl, RegUpd.gpr_setReg_self]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [dword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      rw [BitVec.getLsbD_append, ifp (by omega_using [hi]), BitVec.getLsbD_setWidth]
      simp [show i < 64 by omega_using [hi]]
    rcases lane01 hl with rfl | rfl <;> simp only [ite_true, ite_false, this, Nat.one_ne_zero]
  · simp only [List.mem_singleton] at hr'
    rw [RegUpd.gpr_setV, RegUpd.gpr_setV, RegUpd.gpr_setReg_of_ne _ _ hr']
  · rw [State.zlane_setV_ne _ _ hr', State.zlane_setV_ne _ _ hr']
    rfl

/-- The constants of `make_hint` in every lane: those of `hbX`, `63`, and a zero count. -/
theorem mhC_ok (g : Nat) (s : State) :
    WP isa (.block (zC g ++ yconst .xmm11 63 ++
      ([zcopy .xmm11, .zop (.zbin .vpxord .xmm12 .xmm12 .xmm12)] : List Instr))) s fun s' =>
      ZC g s' ∧ (∀ l < 4, s'.zlane .xmm11 l = bc (BitVec.ofNat 32 63)) ∧
        (∀ l < 4, ∀ e < 4, dword (s'.zlane .xmm12 l) e = 0) ∧ Keep [.rax] s s' ∧ s'.mem = s.mem := by
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (zC_ok g s) fun s1 ⟨zc1, k1, m1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (yconst_zok .xmm11 63 s1) fun s2 ⟨l2, k2, m2, o2⟩ => ?_
  rw [show ∀ a b : Instr, [a, b] = [a] ++ [b] from fun _ _ => rfl, WP.block_append_iff]
  refine WP.mono (zcopy_ok .xmm11 s2) fun s3 ⟨c3, o3⟩ =>
    WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ⟨fun l hl => ?_, fun l hl => ?_, fun l hl e he => ?_, ?_, ?_⟩⟩
  · obtain fr : ∀ r, r ≠ .xmm11 → r ≠ .xmm12 →
        ((ZOp.zbin .vpxord .xmm12 .xmm12 .xmm12).exec s3).zlane r l = s1.zlane r l := fun r h11 h12 => by
      rw [zlane_zbin _ _ _ _ _ _ hl, ifn h12, o3.lane r (by simpa using h11) l hl, o2 r h11 l]
    rw [fr .xmm8 (by decide) (by decide), fr .xmm9 (by decide) (by decide), fr .xmm10 (by decide) (by decide),
      fr .xmm15 (by decide) (by decide)]
    exact zc1 l hl
  · rw [zlane_zbin _ _ _ _ _ _ hl, ifn (by decide), c3 l hl, State.zlane_lt2 _ _ (by decide)]
    exact l2 0 (by decide)
  · rw [zlane_zbin _ _ _ _ _ _ hl, ifp rfl, show ZBinOp.vpxord.sse = .pxor from rfl, dword_pxor, BitVec.xor_self]; rfl
  · exact ⟨fun r hr => by rw [ZOp.exec_gpr, o3.gpr, k2.1 r hr, k1.1 r hr],
      by rw [ZOp.exec_rd, o3.rd, k2.2.1, k1.2.1], by rw [ZOp.exec_wr, o3.wr, k2.2.2, k1.2.2]⟩
  · rw [ZOp.exec_mem, o3.mem, m2, m1]

/-- The end of `mhXZ`: the hint, and the hint added to `xmm12`. -/
theorem mhTailZ_ok (s : State) (h11 : Bc (s.xmm .xmm11) (BitVec.ofNat 32 63)) :
    WP isa (.block ([xb .pxor .xmm0 .xmm3, xb .paddd .xmm0 .xmm11, .xop (.shift .psrld .xmm0 6),
      xb .paddd .xmm12 .xmm0] : List Instr)) s fun s' => (∀ e < 4,
      dword (s'.xmm .xmm0) e = ((dword (s.xmm .xmm0) e ^^^ dword (s.xmm .xmm3) e) + BitVec.ofNat 32 63) >>> 6 ∧
      dword (s'.xmm .xmm12) e = dword (s.xmm .xmm12) e +
        ((dword (s.xmm .xmm0) e ^^^ dword (s.xmm .xmm3) e) + BitVec.ofNat 32 63) >>> 6) ∧
      XOnly [.xmm0, .xmm12] s s' := by
  simp only [xb]
  vrun
  refine ⟨fun e he => ?_, by xonly⟩
  simp (disch := first | decide | with_reducible assumption) only [dword_pxor, dword_paddd, dword_psrld, h11 e he]
  exact ⟨rfl, rfl⟩

theorem mhXZ_ok {g : Nat} (hg : g = g32 ∨ g = g88) (s : State) (hc : HbC g s) (hq : s.xmm .xmm15 = qV)
    (h11 : Bc (s.xmm .xmm11) (BitVec.ofNat 32 63)) :
    WP isa (.block (mhXZ g)) s fun s' => (∀ e < 4,
      dword (s'.xmm .xmm0) e = mhL g (dword (s.xmm .xmm5) e) (dword (s.xmm .xmm0) e) ∧
      dword (s'.xmm .xmm12) e = dword (s.xmm .xmm12) e + mhL g (dword (s.xmm .xmm5) e) (dword (s.xmm .xmm0) e)) ∧
      XOnly [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm12] s s' := by
  rw [mhXZ, List.append_assoc, List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (Q := fun (s1 : State) => s1.xmm .xmm4 = s.xmm .xmm0 ∧ XOnly [.xmm4] s s1)
    (by simp only [xmov, xb]; vrun [VG.X86_64.eval_movdqa]; exact ⟨trivial, by xonly⟩) fun s1 ⟨a1, o1⟩ => ?_
  obtain hc1 : HbC g s1 := ⟨by rw [o1.xmm _ (by decide)]; exact hc.c8, by rw [o1.xmm _ (by decide)]; exact hc.c9,
    by rw [o1.xmm _ (by decide)]; exact hc.c10⟩
  rw [WP.block_append_iff]
  refine WP.mono (hbX_ok hg s1 hc1) fun s2 ⟨a2, o2⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (mhMid_ok s2 (by rw [o2.xmm _ (by decide), o1.xmm _ (by decide), hq])) fun s3 ⟨b3, a3, o3⟩ => ?_
  obtain hc3 : HbC g s3 := ⟨by rw [o3.xmm _ (by decide), o2.xmm _ (by decide)]; exact hc1.c8,
    by rw [o3.xmm _ (by decide), o2.xmm _ (by decide)]; exact hc1.c9,
    by rw [o3.xmm _ (by decide), o2.xmm _ (by decide)]; exact hc1.c10⟩
  rw [WP.block_append_iff]
  refine WP.mono (hbX_ok hg s3 hc3) fun s4 ⟨a4, o4⟩ => ?_
  refine WP.mono (mhTailZ_ok s4 (by
    rw [o4.xmm _ (by decide), o3.xmm _ (by decide), o2.xmm _ (by decide), o1.xmm _ (by decide)]; exact h11))
    fun s5 ⟨a5, o5⟩ => ⟨fun e he => ?_, ?_⟩
  · have hz : dword (s4.xmm .xmm0) e = hbL g (csubL (dword (s.xmm .xmm0) e + dword (s.xmm .xmm5) e)) := by
      rw [a4 e he, a3 e he, o2.xmm _ (by decide), a1, o2.xmm _ (by decide), o1.xmm _ (by decide)]
    obtain hr1 : dword (s4.xmm .xmm3) e = hbL g (dword (s.xmm .xmm0) e) := by
      rw [o4.xmm _ (by decide), b3, a2 e he, o1.xmm _ (by decide)]
    obtain h12 : s4.xmm .xmm12 = s.xmm .xmm12 := by
      rw [o4.xmm _ (by decide), o3.xmm _ (by decide), o2.xmm _ (by decide), o1.xmm _ (by decide)]
    rw [(a5 e he).1, (a5 e he).2, hz, hr1, h12]
    exact ⟨rfl, rfl⟩
  · exact ((((o1.trans o2).trans o3).trans o4).trans o5).mono (by simp)

theorem lane_mhXZ (g : Nat) (hg : g = g32 ∨ g = g88) : zlaneSseBlock (toZ (mhXZ g)) = some (mhXZ g) := by
  rcases hg with rfl | rfl <;> decide +kernel


namespace ZHintL

/-- After `i` vectors of sixteen: the hints before `16i` are at `out`, and doubleword `e` of lane `l` of
`zmm12` counts those of coefficients `16j + 4l + e`, `j < i`. -/
structure Inv (s₀ : State) (g : Nat) (i : Nat) (s : State) : Prop where
  rdi : s.gpr .rdi = coeffAddr (s₀.gpr .rdi) (16 * i)
  rsi : s.gpr .rsi = coeffAddr (s₀.gpr .rsi) (16 * i)
  r10 : s.gpr .r10 = coeffAddr (s₀.gpr .rcx) (16 * i)
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  zc : ZC g s
  c11 : ∀ l < 4, s.zlane .xmm11 l = bc (BitVec.ofNat 32 63)
  frame : Frame [pR (s₀.gpr .rcx)] s₀.mem s.mem
  coeff : ∀ k < 256, coeffAt s.mem (s₀.gpr .rcx) k = if k < 16 * i then
    mhL g (coeffAt s₀.mem (s₀.gpr .rdi) k) (coeffAt s₀.mem (s₀.gpr .rsi) k) else coeffAt s₀.mem (s₀.gpr .rcx) k
  acc : ∀ l < 4, ∀ e < 4, (dword (s.zlane .xmm12 l) e).toNat =
    csum (fun j => (mhL g (coeffAt s₀.mem (s₀.gpr .rdi) (16 * j + (4 * l + e)))
      (coeffAt s₀.mem (s₀.gpr .rsi) (16 * j + (4 * l + e)))).toNat) i

section
variable {s₀ : State} (hrd : s₀.rd = [pR (s₀.gpr .rdi), pR (s₀.gpr .rsi)]) (hwr : s₀.wr = [pR (s₀.gpr .rcx)])
  (hdz : (pR (s₀.gpr .rdi)).Disjoint (pR (s₀.gpr .rcx))) (hdr : (pR (s₀.gpr .rsi)).Disjoint (pR (s₀.gpr .rcx)))
  (hz : Reduced s₀.mem (s₀.gpr .rdi)) (hr : Reduced s₀.mem (s₀.gpr .rsi)) {g : Nat} (hg : g = g32 ∨ g = g88)
include hrd hwr hdz hdr hz hr hg

theorem step {i : Nat} (hi : i < 16) {s : State} (hI : Inv s₀ g i s) :
    WP isa (.block (mhBodyZ g ++ ([.alu .sub .rcx (.imm 1)] : List Instr))) s fun s' =>
      Inv s₀ g (i + 1) s' ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) := by
  obtain hg' : g ∈ gamma2s := by rcases hg with rfl | rfl <;> decide
  obtain hw : pR (s₀.gpr .rcx) ∈ s.wr := by rw [hI.wr, hwr]; simp
  obtain hrz : pR (s₀.gpr .rdi) ∈ s.rd ++ s.wr := by rw [hI.rd, hrd]; simp
  obtain hrr : pR (s₀.gpr .rsi) ∈ s.rd ++ s.wr := by rw [hI.rd, hrd]; simp
  obtain hle : ∀ k < 256, (mhL g (coeffAt s₀.mem (s₀.gpr .rdi) k) (coeffAt s₀.mem (s₀.gpr .rsi) k)).toNat ≤ 1 :=
    fun k hk => mhL_le hg' (hz k (by rw [n_eq]; exact hk)) (hr k (by rw [n_eq]; exact hk))
  rw [mhBodyZ, List.append_assoc, List.append_assoc,
    show ∀ a b : Instr, [a, b] = [a] ++ [b] from fun _ _ => rfl, List.append_assoc, WP.block_append_iff]
  refine WP.mono (zld_ok (d := .xmm0) hi hI.rsi hrr) fun s1 ⟨L1, o1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (zld_ok (d := .xmm5) (r := .rdi) (p := s₀.gpr .rdi) hi (by rw [o1.gpr]; exact hI.rdi) (by rw [o1.rd, o1.wr]; exact hrz)) fun s2 ⟨L2, o2⟩ => ?_
  obtain zc2 : ZC g s2 := hI.zc.keep (rs := [.xmm0, .xmm5]) (by simp) fun r hr' l hl => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    rw [o2.lane r (by simp [hr'.2]) l hl, o1.lane r (by simp [hr'.1]) l hl]
  obtain c112 : ∀ l < 4, s2.zlane .xmm11 l = bc (BitVec.ofNat 32 63) := fun l hl => by
    rw [o2.lane .xmm11 (by decide) l hl, o1.lane .xmm11 (by decide) l hl]; exact hI.c11 l hl
  rw [WP.block_append_iff]
  refine WP.mono (zlanes (lane_mhXZ g hg) (P := fun l t => ∀ e < 4,
      dword (t.xmm .xmm0) e = mhL g (dword ((s2.zproj l).xmm .xmm5) e) (dword ((s2.zproj l).xmm .xmm0) e) ∧
      dword (t.xmm .xmm12) e = dword ((s2.zproj l).xmm .xmm12) e +
        mhL g (dword ((s2.zproj l).xmm .xmm5) e) (dword ((s2.zproj l).xmm .xmm0) e))
    fun l hl => mhXZ_ok hg _ (zc2.hbc hl) (zc2.q hl) (by rw [State.zproj_xmm, c112 l hl]; exact bc_ofDwords _))
    fun s3 ⟨B3, o3⟩ => ?_
  obtain o13 := (o1.trans o2).trans o3
  obtain zc3 : ZC g s3 := zc2.keep (by simp) o3.lane
  obtain c113 : ∀ l < 4, s3.zlane .xmm11 l = bc (BitVec.ofNat 32 63) := fun l hl => by
    rw [o3.lane .xmm11 (by decide) l hl]; exact c112 l hl
  obtain g3 : s3.gpr .r10 = coeffAddr (s₀.gpr .rcx) (16 * i) := by rw [o13.gpr, hI.r10]
  obtain w0 : InRegions s3.wr (s3.gpr .r10) 64 := by rw [o13.wr, g3, hI.wr, hwr]; exact ⟨_, by simp, pR_contains64 _ hi⟩
  -- The values of the lanes.
  obtain hv : ∀ l < 4, ∀ e < 4, mhL g (dword ((s2.zproj l).xmm .xmm5) e) (dword ((s2.zproj l).xmm .xmm0) e) =
      mhL g (coeffAt s₀.mem (s₀.gpr .rdi) (16 * i + (4 * l + e))) (coeffAt s₀.mem (s₀.gpr .rsi) (16 * i + (4 * l + e))) :=
    fun l hl e he => by
      rw [State.zproj_xmm, State.zproj_xmm, L2 l hl e he, o2.lane .xmm0 (by decide) l hl, L1 l hl e he, o1.mem,
        coeffAt_frame hI.frame (by simpa using hdz) (by rw [n_eq]; omega_using [hi, hl, he]),
        coeffAt_frame hI.frame (by simpa using hdr) (by rw [n_eq]; omega_using [hi, hl, he])]
  obtain hc : ∀ l < 4, ∀ e < 4, dword (s3.zlane .xmm0 l) e =
      mhL g (coeffAt s₀.mem (s₀.gpr .rdi) (16 * i + (4 * l + e))) (coeffAt s₀.mem (s₀.gpr .rsi) (16 * i + (4 * l + e))) :=
    fun l hl e he => (B3 l hl e he).1.trans (hv l hl e he)
  obtain a3 : ∀ l < 4, ∀ e < 4, (dword (s3.zlane .xmm12 l) e).toNat =
      csum (fun j => (mhL g (coeffAt s₀.mem (s₀.gpr .rdi) (16 * j + (4 * l + e)))
        (coeffAt s₀.mem (s₀.gpr .rsi) (16 * j + (4 * l + e)))).toNat) (i + 1) := fun l hl e he => by
    obtain hb := Arith.YHintL.csum_le (m := i) (f := fun j => (mhL g (coeffAt s₀.mem (s₀.gpr .rdi) (16 * j + (4 * l + e)))
      (coeffAt s₀.mem (s₀.gpr .rsi) (16 * j + (4 * l + e)))).toNat) fun j hj => hle _ (by omega_using [hj, hi, hl, he])
    obtain h1 := hle (16 * i + (4 * l + e)) (by omega_using [hi, hl, he])
    refine (congrArg BitVec.toNat (B3 l hl e he).2).trans ?_
    rw [hv l hl e he, State.zproj_xmm, o2.lane .xmm12 (by decide) l hl, o1.lane .xmm12 (by decide) l hl,
      BitVec.toNat_add, hI.acc l hl e he]
    exact Nat.mod_eq_of_lt (by omega_using [hb, h1, hi])
  vrund [State.store512_eq, State.setMem_gpr, State.setMem_wr, State.setMem_mem, State.setMem_rd, w0]
  rw [g3, o13.mem]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, zc3.keep (rs := []) (by simp) fun _ _ _ _ => rfl, c113, ?_, fun k hk => ?_, a3⟩,
    by rw [o13.gpr], by rw [o13.gpr]⟩
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq, State.setMem_gpr]
    rw [o13.gpr, hI.rdi]; exact ptr64 _ i
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq, State.setMem_gpr]
    rw [o13.gpr, hI.rsi]; exact ptr64 _ i
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq, State.setMem_gpr]
    exact ptr64 _ i
  · simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags, State.setMem_rd]; rw [o13.rd, hI.rd]
  · simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags, State.setMem_wr]; rw [o13.wr, hI.wr]
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags, State.setMem_mem]
    exact hI.frame.writeW (List.mem_singleton_self _) _ (pR_contains64 _ hi)
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags, State.setMem_mem]
    rw [coeffAt_write512 _ _ hi _ hk]
    split
    · rename_i h
      rw [ifp (show k < 16 * (i + 1) by omega_using [h]),
        show 32 * (k % 16) = 8 * (16 * (k % 16 / 4) + 4 * (k % 16 % 4)) by omega_using []]
      refine (State.zmm_extract s3 .xmm0 (by omega_using []) (by omega_using [])).trans ?_
      rw [hc _ (by omega_using []) _ (by omega_using []),
        show 16 * i + (4 * (k % 16 / 4) + k % 16 % 4) = k by omega_using [h]]
    · rename_i h
      rw [hI.coeff k hk]
      by_cases h' : k < 16 * i
      · rw [ifp h', ifp (by omega_using [h'])]
      · rw [ifn h', ifn (by omega_using [h, h'])]

/-- The constants and the loop: the hints at `out`, and their counts in `zmm12`. -/
theorem loop_ok {s : State} (hs0 : s.gpr .rdi = s₀.gpr .rdi) (hs1 : s.gpr .rsi = s₀.gpr .rsi)
    (hs10 : s.gpr .r10 = s₀.gpr .rcx) (hsrd : s.rd = s₀.rd) (hswr : s.wr = s₀.wr) (hsm : s.mem = s₀.mem) :
    WP isa (mhZ g) s fun s' => Frame [pR (s₀.gpr .rcx)] s₀.mem s'.mem ∧
      (∀ k < 256, coeffAt s'.mem (s₀.gpr .rcx) k =
        mhL g (coeffAt s₀.mem (s₀.gpr .rdi) k) (coeffAt s₀.mem (s₀.gpr .rsi) k)) ∧
      ∀ l < 4, ∀ e < 4, (dword (s'.zlane .xmm12 l) e).toNat =
        csum (fun j => (mhL g (coeffAt s₀.mem (s₀.gpr .rdi) (16 * j + (4 * l + e)))
          (coeffAt s₀.mem (s₀.gpr .rsi) (16 * j + (4 * l + e)))).toNat) 16 := by
  unfold mhZ
  refine WP.seq (WP.mono (mhC_ok g s) fun w ⟨zc, c11, c12, k1, m1⟩ => ?_)
  refine wp_rcxLoopZ (Inv s₀ g)
    (fun s1 o1 z1 => ⟨by rw [o1.keep.gpr (by decide), k1.gpr (by decide), hs0, coeffAddr_zero],
      by rw [o1.keep.gpr (by decide), k1.gpr (by decide), hs1, coeffAddr_zero],
      by rw [o1.keep.gpr (by decide), k1.gpr (by decide), hs10, coeffAddr_zero],
      by rw [o1.keep.2.1, k1.2.1, hsrd], by rw [o1.keep.2.2, k1.2.2, hswr],
      fun l hl => by rw [z1, z1, z1, z1]; exact zc l hl, fun l hl => by rw [z1]; exact c11 l hl,
      by rw [o1.mem, m1, hsm]; exact Frame.refl _ _, fun k _ => by rw [o1.mem, m1, hsm, ifn (by omega_using [])],
      fun l hl e he => by rw [z1, c12 l hl e he]; rfl⟩)
    (fun i hi u hI => step hrd hwr hdz hdr hz hr hg hi hI)
    (fun u hI => ⟨hI.frame, fun k hk => by rw [hI.coeff k hk, ifp (by omega_using [hk])], hI.acc⟩)

end

end ZHintL

/-! ## The count -/

/-- The sum of the doublewords `A l e` as `mhSum` adds them. -/
def hsum (A : Nat → Nat → BitVec 32) : BitVec 32 :=
  let C := fun e => (A 0 e + A 2 e) + (A 1 e + A 3 e)
  (C 0 + C 2) + (C 1 + C 3)

theorem hsum_eq (A : Nat → Nat → BitVec 32) : hsum A =
    ((A 0 0 + A 2 0) + (A 1 0 + A 3 0) + ((A 0 2 + A 2 2) + (A 1 2 + A 3 2))) +
      ((A 0 1 + A 2 1) + (A 1 1 + A 3 1) + ((A 0 3 + A 2 3) + (A 1 3 + A 3 3))) := rfl

theorem toNat_add32 {a b : BitVec 32} {x y : Nat} (ha : a.toNat = x) (hb : b.toNat = y) (h : x + y < 2 ^ 32) :
    (a + b).toNat = x + y := by
  rw [BitVec.toNat_add, ha, hb]; exact Nat.mod_eq_of_lt h

theorem hsum_toNat {A : Nat → Nat → BitVec 32} (h : ∀ l < 4, ∀ e < 4, (A l e).toNat ≤ 16) :
    (hsum A).toNat = csum (fun l => csum (fun e => (A l e).toNat) 4) 4 := by
  obtain c : ∀ e < 4, ((A 0 e + A 2 e) + (A 1 e + A 3 e)).toNat =
      ((A 0 e).toNat + (A 2 e).toNat) + ((A 1 e).toNat + (A 3 e).toNat) ∧
      ((A 0 e).toNat + (A 2 e).toNat) + ((A 1 e).toNat + (A 3 e).toNat) ≤ 64 := fun e he => by
    obtain h0 := h 0 (by decide) e he
    obtain h1 := h 1 (by decide) e he
    obtain h2 := h 2 (by decide) e he
    obtain h3 := h 3 (by decide) e he
    exact ⟨toNat_add32 (toNat_add32 rfl rfl (by omega_using [h0, h2])) (toNat_add32 rfl rfl (by omega_using [h1, h3]))
      (by omega_using [h0, h1, h2, h3]), by omega_using [h0, h1, h2, h3]⟩
  obtain ⟨c0, b0⟩ := c 0 (by decide)
  obtain ⟨c1, b1⟩ := c 1 (by decide)
  obtain ⟨c2, b2⟩ := c 2 (by decide)
  obtain ⟨c3, b3⟩ := c 3 (by decide)
  simp only [hsum]
  rw [toNat_add32 (toNat_add32 c0 c2 (by omega_using [b0, b2])) (toNat_add32 c1 c3 (by omega_using [b1, b3]))
    (by omega_using [b0, b1, b2, b3])]
  simp only [csum]
  omega_using []

theorem mhSumEnd_ok (t : State) :
    WP isa (.block [.movqR .rax .xmm12, .mov32 .rax (.reg .rax)]) t fun s' =>
      (s'.gpr .rax = BitVec.setWidth 64 (BitVec.setWidth 32 ((t.xmm .xmm12).extractLsb' 0 64)) ∧ s'.mem = t.mem) ∧
        Keep [.rax] t s' := by
  refine WP.keep _ ?_ (Proof.MlKem.X86_64.writesOnly_of (by decide))
  xrun

theorem mhSum_val {s s4 s6 s8 : State}
    (h4 : ∀ e < 4, dword (s4.zlane .xmm12 0) e =
      (dword (s.zlane .xmm12 0) e + dword (s.zlane .xmm12 2) e) +
        (dword (s.zlane .xmm12 1) e + dword (s.zlane .xmm12 3) e))
    (h6 : ∀ e < 2, dword (s6.zlane .xmm12 0) e = dword (s4.zlane .xmm12 0) e + dword (s4.zlane .xmm12 0) (e + 2))
    (h8 : dword (s8.zlane .xmm12 0) 0 = dword (s6.zlane .xmm12 0) 0 + dword (s6.zlane .xmm12 0) 1) :
    dword (s8.zlane .xmm12 0) 0 = hsum fun l e => dword (s.zlane .xmm12 l) e := by
  rw [h8, h6 0 (by decide), h6 1 (by decide), h4 0 (by decide), h4 1 (by decide), h4 2 (by decide),
    h4 3 (by decide)]
  rw [hsum_eq]

theorem zadd12 (t : State) {l : Nat} (hl : l < 4) {e : Nat} (he : e < 4) :
    dword (((ZOp.zbin .vpaddd .xmm12 .xmm12 .xmm1).exec t).zlane .xmm12 l) e =
      dword (t.zlane .xmm12 l) e + dword (t.zlane .xmm1 l) e := by
  rw [zlane_zbin _ _ _ _ _ _ hl, ifp rfl, show ZBinOp.vpaddd.sse = .paddd from rfl, dword_paddd _ _ he]

/-- The first two steps of `mhSum`: the upper half of `zmm12` added to its lower half. -/
theorem zsum2 (t : State) {l : Nat} (hl : l < 2) {e : Nat} (he : e < 4) :
    dword (((ZOp.zbin .vpaddd .xmm12 .xmm12 .xmm1).exec ((ZOp.vshufi32x4 .xmm1 .xmm12 .xmm12 0x4E).exec t)).zlane
      .xmm12 l) e = dword (t.zlane .xmm12 l) e + dword (t.zlane .xmm12 (l + 2)) e := by
  rw [zadd12 _ (by omega_using [hl]) he, zlane_vshufi32x4 _ _ _ _ _ _ (by omega_using [hl]), ifn (by decide),
    zlane_vshufi32x4 _ _ _ _ _ _ (by omega_using [hl]), ifp rfl, shuf4Lanes_eq, ite_self]
  rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl
  · rfl
  · rfl

/-- The next two: lane 1 added to lane 0. -/
theorem zsum4 (t : State) {e : Nat} (he : e < 4) :
    dword (((ZOp.zbin .vpaddd .xmm12 .xmm12 .xmm1).exec ((ZOp.vshufi32x4 .xmm1 .xmm12 .xmm12 0xB1).exec t)).zlane
      .xmm12 0) e = dword (t.zlane .xmm12 0) e + dword (t.zlane .xmm12 1) e := by
  rw [zadd12 _ (by decide) he, zlane_vshufi32x4 _ _ _ _ _ _ (by decide), ifn (by decide),
    zlane_vshufi32x4 _ _ _ _ _ _ (by decide), ifp rfl, shuf4Lanes_eq, ite_self]
  rfl

/-- Then doublewords 2 and 3 of lane 0 added to 0 and 1. -/
theorem zsum6 (t : State) {e : Nat} (he : e < 2) :
    dword (((ZOp.zbin .vpaddd .xmm12 .xmm12 .xmm1).exec ((ZOp.vpshufd .xmm1 .xmm12 0x4E).exec t)).zlane .xmm12 0) e =
      dword (t.zlane .xmm12 0) e + dword (t.zlane .xmm12 0) (e + 2) := by
  rw [zadd12 _ (by decide) (by omega_using [he]), zlane_vpshufd _ _ _ _ _ (by decide), ifn (by decide),
    zlane_vpshufd _ _ _ _ _ (by decide), ifp rfl, dword_shufDwords _ _ (by omega_using [he])]
  rcases (by omega_using [he] : e = 0 ∨ e = 1) with rfl | rfl
  · rfl
  · rfl

/-- Then doubleword 1 of lane 0 added to doubleword 0. -/
theorem zsum8 (t : State) :
    dword (((ZOp.zbin .vpaddd .xmm12 .xmm12 .xmm1).exec ((ZOp.vpshufd .xmm1 .xmm12 0xB1).exec t)).zlane .xmm12 0) 0 =
      dword (t.zlane .xmm12 0) 0 + dword (t.zlane .xmm12 0) 1 := by
  rw [zadd12 _ (by decide) (by decide), zlane_vpshufd _ _ _ _ _ (by decide), ifn (by decide),
    zlane_vpshufd _ _ _ _ _ (by decide), ifp rfl, dword_shufDwords _ _ (by decide)]
  rfl

theorem xmm_lo32 (t : State) (r : XReg) :
    BitVec.setWidth 32 ((t.xmm r).extractLsb' 0 64) = dword (t.zlane r 0) 0 := by
  rw [State.zlane_lt2 _ _ (by decide)]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [dword, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
    show j < 64 by omega_using [hj]]
  rfl

/-- `mhSum`: the sum of the doublewords of `zmm12`, in `rax`. -/
theorem mhSum_ok (s : State) :
    WP isa (.block mhSum) s fun s' => s'.gpr .rax = BitVec.setWidth 64 (hsum fun l e => dword (s.zlane .xmm12 l) e) ∧
      s'.mem = s.mem ∧ Keep [.rax] s s' := by
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  generalize hs1 : (ZOp.vshufi32x4 .xmm1 .xmm12 .xmm12 0x4E).exec s = s1
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  generalize hs2 : (ZOp.zbin .vpaddd .xmm12 .xmm12 .xmm1).exec s1 = s2
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  generalize hs3 : (ZOp.vshufi32x4 .xmm1 .xmm12 .xmm12 0xB1).exec s2 = s3
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  generalize hs4 : (ZOp.zbin .vpaddd .xmm12 .xmm12 .xmm1).exec s3 = s4
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  generalize hs5 : (ZOp.vpshufd .xmm1 .xmm12 0x4E).exec s4 = s5
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  generalize hs6 : (ZOp.zbin .vpaddd .xmm12 .xmm12 .xmm1).exec s5 = s6
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  generalize hs7 : (ZOp.vpshufd .xmm1 .xmm12 0xB1).exec s6 = s7
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  generalize hs8 : (ZOp.zbin .vpaddd .xmm12 .xmm12 .xmm1).exec s7 = s8
  obtain h2 : ∀ l < 2, ∀ e < 4, dword (s2.zlane .xmm12 l) e =
      dword (s.zlane .xmm12 l) e + dword (s.zlane .xmm12 (l + 2)) e := fun l hl e he => by
    rw [← hs2, ← hs1]; exact zsum2 s hl he
  obtain h4 : ∀ e < 4, dword (s4.zlane .xmm12 0) e =
      (dword (s.zlane .xmm12 0) e + dword (s.zlane .xmm12 2) e) +
        (dword (s.zlane .xmm12 1) e + dword (s.zlane .xmm12 3) e) := fun e he => by
    rw [← hs4, ← hs3, zsum4 s2 he, h2 0 (by decide) e he, h2 1 (by decide) e he]
  obtain h6 : ∀ e < 2, dword (s6.zlane .xmm12 0) e = dword (s4.zlane .xmm12 0) e + dword (s4.zlane .xmm12 0) (e + 2) :=
    fun e he => by rw [← hs6, ← hs5]; exact zsum6 s4 he
  obtain h8 : dword (s8.zlane .xmm12 0) 0 = dword (s6.zlane .xmm12 0) 0 + dword (s6.zlane .xmm12 0) 1 := by
    rw [← hs8, ← hs7]; exact zsum8 s6
  obtain k8 : s8.gpr = s.gpr ∧ s8.mem = s.mem ∧ s8.rd = s.rd ∧ s8.wr = s.wr := by
    subst hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8
    simp only [ZOp.exec_gpr, ZOp.exec_mem, ZOp.exec_rd, ZOp.exec_wr, and_self]
  refine WP.mono (mhSumEnd_ok s8) fun s' ⟨⟨hax, hm⟩, hk⟩ => ⟨?_, by rw [hm, k8.2.1],
    ⟨fun r hr => by rw [hk.1 r hr, k8.1], by rw [hk.2.1, k8.2.2.1], by rw [hk.2.2, k8.2.2.2]⟩⟩
  rw [hax, xmm_lo32, mhSum_val h4 h6 h8]

/-! ## Sums -/

theorem csum_congr {g g' : Nat → Nat} : ∀ {m : Nat}, (∀ k < m, g k = g' k) → csum g m = csum g' m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [csum]; rw [csum_congr fun k hk => h k (by omega_using [hk]), h m (by omega_using [])]

theorem csum_append (f : Nat → Nat) (a : Nat) : ∀ b, csum f (a + b) = csum f a + csum (fun t => f (a + t)) b
  | 0 => rfl
  | b + 1 => by
    rw [← Nat.add_assoc]; simp only [csum]; rw [csum_append f a b, Nat.add_assoc]

theorem csum_add (g h : Nat → Nat) : ∀ m, csum (fun t => g t + h t) m = csum g m + csum h m
  | 0 => rfl
  | m + 1 => by simp only [csum]; rw [csum_add g h m]; omega_using []

theorem csum44 (g : Nat → Nat) : csum (fun l => csum (fun e => g (4 * l + e)) 4) 4 = csum g 16 := by
  simp only [csum, Nat.reduceMul, Nat.reduceAdd]
  omega_using []

/-- The sum of the first `16m`, by their residues mod 16. -/
theorem csum_split (f : Nat → Nat) : ∀ m, csum f (16 * m) = csum (fun t => csum (fun j => f (16 * j + t)) m) 16
  | 0 => rfl
  | m + 1 => by
    rw [show 16 * (m + 1) = 16 * m + 16 by omega_using [], csum_append, csum_split f m]
    exact (csum_add _ (fun t => f (16 * m + t)) 16).symm

end VG.Proof.MlDsa.X86_64.Round.Z

/-! ## `vg_mldsa_make_hint_avx512` -/

namespace VG.Proof.MlDsa.X86_64.Round

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Round VG.Proof.MlDsa.Round
open VG.Spec.MlDsa VG.Proof.MlDsa
open VG.Proof.MlKem.X86_64 (Keep Keep.gpr WP.keep gprPreserved_of)
open VG.Proof.MlDsa.X86_64.Arith (csum)
open VG.Proof.MlDsa.X86_64.Round.Z

theorem prologue_rdx_rcx (s : State) :
    WP isa (.block (gammaCmp .rdx ++ ([.mov .r10 (.reg .rcx)] : List Instr))) s (Prologue .rdx .rcx s) := by
  refine WP.keep _ ?_ (Proof.MlKem.X86_64.writesOnly_of (by decide))
  unfold gammaCmp
  xrun [List.cons_append, List.nil_append]

section
variable {s₀ : State} (hp : makeHintK.pre s₀)
include hp

theorem makeHintZ_correct : ∃ t s', Exec isa makeHintAvx512 s₀ t s' ∧ abiPreserved s₀ s' ∧ makeHintK.post s₀ s' := by
  have hg : arg32 s₀ .rdx ∈ gamma2s := hp.2.2.2.2.2.2.2.1
  have hz : Reduced s₀.mem (s₀.gpr .rdi) := hp.2.2.2.2.2.2.2.2.1
  have hr : Reduced s₀.mem (s₀.gpr .rsi) := hp.2.2.2.2.2.2.2.2.2
  let f : Nat → Nat := fun k =>
    (mhL (arg32 s₀ .rdx) (coeffAt s₀.mem (s₀.gpr .rdi) k) (coeffAt s₀.mem (s₀.gpr .rsi) k)).toNat
  obtain hle : ∀ k < 256, f k ≤ 1 := fun k hk => mhL_le hg (hz k (by rw [n_eq]; exact hk)) (hr k (by rw [n_eq]; exact hk))
  obtain wp : WP isa makeHintAvx512 s₀ fun s' => Frame [pR (s₀.gpr .rcx)] s₀.mem s'.mem ∧
      (∀ k < 256, coeffAt s'.mem (s₀.gpr .rcx) k =
        mhL (arg32 s₀ .rdx) (coeffAt s₀.mem (s₀.gpr .rdi) k) (coeffAt s₀.mem (s₀.gpr .rsi) k)) ∧
      (s'.gpr .rax).toNat = csum f 256 := by
    unfold makeHintAvx512
    refine WP.seq (WP.mono (prologue_rdx_rcx s₀) fun s₁ ⟨⟨h10, hzf, hm⟩, hk⟩ => ?_)
    obtain go : ∀ g, arg32 s₀ .rdx = g → (g = g32 ∨ g = g88) → WP isa (mhZ g) s₁ fun s' =>
        Frame [pR (s₀.gpr .rcx)] s₀.mem s'.mem ∧
        (∀ k < 256, coeffAt s'.mem (s₀.gpr .rcx) k =
          mhL (arg32 s₀ .rdx) (coeffAt s₀.mem (s₀.gpr .rdi) k) (coeffAt s₀.mem (s₀.gpr .rsi) k)) ∧
        ∀ l < 4, ∀ e < 4, (dword (s'.zlane .xmm12 l) e).toNat = csum (fun j => f (16 * j + (4 * l + e))) 16 :=
      fun g hge hg' => by
        subst hge
        exact Z.ZHintL.loop_ok hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hz hr hg' (hk.gpr (by decide))
          (hk.gpr (by decide)) h10 hk.2.1 hk.2.2 hm
    obtain hite : WP isa (.ite .e (mhZ g32) (mhZ g88)) s₁ fun s' => Frame [pR (s₀.gpr .rcx)] s₀.mem s'.mem ∧
        (∀ k < 256, coeffAt s'.mem (s₀.gpr .rcx) k =
          mhL (arg32 s₀ .rdx) (coeffAt s₀.mem (s₀.gpr .rdi) k) (coeffAt s₀.mem (s₀.gpr .rsi) k)) ∧
        ∀ l < 4, ∀ e < 4, (dword (s'.zlane .xmm12 l) e).toNat = csum (fun j => f (16 * j + (4 * l + e))) 16 := by
      refine WP.ite (M := isa) _ (show isa.eval .e s₁ = _ from hzf) (fun h => ?_) (fun h => ?_)
      · rw [sub_beq_zero32, decide_eq_true_eq] at h
        exact go _ ((gamma_cases hg).1 h) (.inl rfl)
      · rw [sub_beq_zero32, decide_eq_false_iff_not] at h
        exact go _ ((gamma_cases hg).2 h) (.inr rfl)
    refine WP.seq (WP.mono hite fun u ⟨hf, hc, ha⟩ => ?_)
    rw [WP.block_append_iff]
    refine WP.mono (mhSum_ok u) fun u1 ⟨hax, hm1, _⟩ => ?_
    refine WP.mono (Q := fun (u' : State) => u'.mem = u1.mem ∧ u'.gpr .rax = u1.gpr .rax) (by vrund; exact ⟨rfl, rfl⟩)
      fun u' ⟨hm', hax'⟩ => ⟨by rw [hm', hm1]; exact hf, fun k hk => by rw [hm', hm1]; exact hc k hk, ?_⟩
    obtain hb : ∀ l < 4, ∀ e < 4, (dword (u.zlane .xmm12 l) e).toNat ≤ 16 := fun l hl e he => by
      rw [ha l hl e he]
      exact Arith.YHintL.csum_le fun j hj => hle _ (by omega_using [hj, hl, he])
    rw [hax', hax, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide)),
      hsum_toNat hb, csum_congr fun l hl => csum_congr fun e he => ha l hl e he, csum44 (fun t => csum (fun j => f (16 * j + t)) 16),
      ← csum_split]
  obtain ⟨t, s', he, ⟨hf, hv, hax⟩, hk⟩ := WP.keep [.rax, .rcx, .rdx, .rsi, .rdi, .r10] wp
    (Proof.MlKem.X86_64.writesOnly_of (by decide +kernel))
  refine ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he (gprPreserved_of hk (by decide) hf ?_), ?_, ?_⟩
  · simpa using hp.2.2.2.2.2.2.1
  · refine hintIs_of_toNat fun k hk' => ?_
    apply BitVec.eq_of_toNat_eq
    rw [hv k hk', mhL_toNat hg (hz k hk') (hr k hk'), zipWith_get _ _ _ hk', polyAt_get _ _ hk', polyAt_get _ _ hk']
    simp only [BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Bool.toNat_le _) (by decide))).symm
  · have e := csum_onesFrom (Vector.zipWith (makeHint (arg32 s₀ .rdx)) (polyAt s₀.mem (s₀.gpr .rdi))
      (polyAt s₀.mem (s₀.gpr .rsi))) f (fun k hk' => by
        rw [zipWith_get _ _ _ (by rw [n_eq]; exact hk'), polyAt_get _ _ (by rw [n_eq]; exact hk'),
          polyAt_get _ _ (by rw [n_eq]; exact hk')]
        exact mhL_toNat hg (hz k (by rw [n_eq]; exact hk')) (hr k (by rw [n_eq]; exact hk'))) 256 (Nat.le_refl _)
    obtain e0 : onesFrom (Vector.zipWith (makeHint (arg32 s₀ .rdx)) (polyAt s₀.mem (s₀.gpr .rdi))
        (polyAt s₀.mem (s₀.gpr .rsi))) 256 = 0 := onesFrom_n _
    have : (s'.gpr .rax).toNat ≤ 256 := by
      rw [hax]
      exact Arith.YHintL.csum_le hle
    rw [BitVec.toNat_setWidth, hintOnes_single]
    omega_arith

end

theorem makeHintZ_ct : ConstantTime isa makeHintK.pre makeHintK.pub makeHintAvx512 :=
  VG.Taint.constantTime (A := X86_64.taint) (regsLo [.rdi, .rsi, .rcx, .rsp] [.rdx])
    (fun _ _ _ _ hp => agree_regsLo (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      exacts [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1]) fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact hp.2.2.2.2)
    (by taint_decide)

theorem makeHintZ_verified : Verified X86_64.target makeHintAvx512 (makeHintContract X86_64.abi) :=
  Verified.of_correct (fun _ hp => makeHintZ_correct hp) makeHintZ_ct (by
    round_implies [makeHintContract, makeHintSig, makeHintK, hintK, X86_64.abi, X86_64.argRegs] [hintSat]
      using hintSat)

end VG.Proof.MlDsa.X86_64.Round
