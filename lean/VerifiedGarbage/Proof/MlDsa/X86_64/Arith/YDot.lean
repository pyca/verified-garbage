module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.DotCore
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.YBase
public import VerifiedGarbage.Proof.MlDsa.Arith.Representation
public import VerifiedGarbage.Proof.Framework.TacticTemplate
public meta import VerifiedGarbage.Proof.Framework.TacticTemplate
public import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLay
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.DotCore
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.X86_64.YNttLay
public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Montgomery
public import VerifiedGarbage.Proof.MlDsa.Arith.Mem
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Basic
public import VerifiedGarbage.Proof.MlKem.X86_64.YLanes
public import VerifiedGarbage.Proof.MlDsa.MontgomeryContract
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Lazy

/-!
# ML-DSA on x86-64: `vg_mldsa_dot{c}_avx2`

Each of the 32 iterations of the loop sums, in each lane, the `c` products
of eight coefficients of `a[j]` and `b[j]` in quadwords (`dotMac`, `macs_ok`)
and reduces them (`dotRed`, `dot_lane`), storing the sums times `2⁻³²`
(`step`), which the inverse NTT with Montgomery scaling cancels
(`Representation.inverse_encode`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Arith.YDot

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.X86_64.Arith
open VG.Proof.MlKem.X86_64 (writesIn writesOnly_of Keep XOnly YOnly ylanes yld_ok yconst_ok WP.keep writesOnly
  gprPreserved_of ifp ifn GOnly wp_rcxLoopY add_ofNat_zero lane_setReg lane_setFlags sx32 State.setMem_ymm
  mxR)
open VG.Impl.MlKem.X86_64 (xb xmov toY yconst rcxLoop)
open VG.Spec.MlDsa (q n Poly Zq)
open VG.Proof.MlDsa (coeffAt polyAt Reduced PolyIs montgomeryRInv)

/-- `YConsts` after code that changed the vector registers `rs` only, then
nothing in them. -/
theorem ylanes_gpr {s s' : State} (h : ∀ r l, s'.lane r l = s.lane r l) {rs : List XReg} {s₀ : State}
    (o : YOnly rs s₀ s) (hc : YConsts s₀) (h14 : XReg.xmm14 ∉ rs) (h15 : XReg.xmm15 ∉ rs) : YConsts s' :=
  fun l hl => ⟨by rw [State.proj_xmm, h]; exact (yonly_yconsts o hc h14 h15 l hl).q,
    by rw [State.proj_xmm, h]; exact (yonly_yconsts o hc h14 h15 l hl).qinv⟩

theorem lane_dotOp : ∀ j, laneSseBlock (toY (dotOp j)) = some (dotOp j)
  | 0 => by decide +kernel
  | _ + 1 => (by decide +kernel : laneSseBlock (toY dotMac) = some dotMac)

theorem lane_dotRed : laneSseBlock (toY (dotRed ++ vcsubS .xmm5 .xmm2)) = some (dotRed ++ vcsubS .xmm5 .xmm2) := by
  decide +kernel

theorem dotRedC_ok {s : State} (hc : VConsts s) :
    WP isa (.block (dotRed ++ vcsubS .xmm5 .xmm2)) s fun s' =>
      s'.xmm .xmm5 = Lazy.csubVS (redV (s.xmm .xmm5) (s.xmm .xmm6)) ∧ XOnly [.xmm2, .xmm5, .xmm6] s s' := by
  rw [WP.block_append_iff]
  refine WP.mono (dotRed_ok hc) fun s1 ⟨R1, o1⟩ => WP.mono (Q := fun (s2 : State) =>
    s2.xmm .xmm5 = Lazy.csubVS (redV (s.xmm .xmm5) (s.xmm .xmm6)) ∧ XOnly [.xmm2, .xmm5] s1 s2) ?_
    fun s2 ⟨R2, o2⟩ => ⟨R2, (o1.trans o2).mono (by simp)⟩
  obtain hq : s1.xmm .xmm15 = qV := by rw [o1.xmm _ (by decide), hc.q]
  simp only [vcsubS, xmov, xb]
  vrun [eval_movdqa]
  rw [R1, hq]
  exact ⟨rfl, by xonly⟩

/-- The sums of the first `n` products of the eight coefficients `Av j t`,
`Bv j t` (`t < 8`) in the quadwords of the lanes of `ymm5` (even `t`) and
`ymm6` (odd), or for `n = 0` anything. -/
def AccOk (s : State) (Av Bv : Nat → Nat → Nat) (n : Nat) : Prop :=
  ∀ l < 2, ∀ k < 2,
    (qword (acc n (s.lane .xmm5 l)) k).toNat = dsum (fun j => Av j (4 * l + 2 * k)) (fun j => Bv j (4 * l + 2 * k)) n ∧
    (qword (acc n (s.lane .xmm6 l)) k).toNat = dsum (fun j => Av j (4 * l + 2 * k + 1)) (fun j => Bv j (4 * l + 2 * k + 1)) n

/-- The first `n` products. -/
theorem macs_ok {c : Nat} (hc : c ≤ 8) {Av Bv : Nat → Nat → Nat} (hA : ∀ j < c, ∀ t < 8, Av j t < 3 * q)
    (hB : ∀ j < c, ∀ t < 8, Bv j t < 3 * q) {s : State}
    (hr : ∀ j < c, InRegions (s.rd ++ s.wr) (s.gpr .r10 + BitVec.ofNat 64 (1024 * j)) 32)
    (hr' : ∀ j < c, InRegions (s.rd ++ s.wr) (s.gpr .rdx + BitVec.ofNat 64 (1024 * j)) 32)
    (ha : ∀ j < c, ∀ l < 2, ∀ e < 4, (dword (s.mem.readW (s.gpr .r10 + BitVec.ofNat 64 (1024 * j) +
      BitVec.ofNat 64 (16 * l)) 128) e).toNat = Av j (4 * l + e))
    (hb : ∀ j < c, ∀ l < 2, ∀ e < 4, (dword (s.mem.readW (s.gpr .rdx + BitVec.ofNat 64 (1024 * j) +
      BitVec.ofNat 64 (16 * l)) 128) e).toNat = Bv j (4 * l + e)) :
    ∀ n ≤ c, WP isa (.block ((List.range n).flatMap fun j => dotLoads j ++ toY (dotOp j))) s fun s' =>
      AccOk s' Av Bv n ∧ YOnly [.xmm0, .xmm1, .xmm2, .xmm3, .xmm5, .xmm6] s s'
  | 0, _ => by
    simp only [List.range_zero, List.flatMap_nil]
    vrund
    exact ⟨fun _ _ _ _ => ⟨by simp [acc, qword, dsum], by simp [acc, qword, dsum]⟩, YOnly.refl _ s⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      WP.block_append_iff]
    refine WP.mono (macs_ok hc hA hB hr hr' ha hb n (by omega_using [hn])) fun s1 ⟨A1, o1⟩ => ?_
    rw [dotLoads, show ∀ (x y : Instr) (l : List Instr), [x, y] ++ l = [x] ++ ([y] ++ l) from fun _ _ _ => rfl,
      WP.block_append_iff]
    refine WP.mono (yld_ok (by rw [o1.rd, o1.wr, o1.gpr]; exact hr n (by omega_using [hn]))) fun s2 ⟨L2, o2⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (yld_ok (by rw [o2.rd, o2.wr, o2.gpr, o1.rd, o1.wr, o1.gpr]; exact hr' n (by omega_using [hn])))
      fun s3 ⟨L3, o3⟩ => ?_
    refine WP.mono (ylanes (lane_dotOp n) (P := fun l t =>
        t.xmm .xmm5 = macE (acc n ((s3.proj l).xmm .xmm5)) ((s3.proj l).xmm .xmm0) ((s3.proj l).xmm .xmm1) ∧
        t.xmm .xmm6 = macO (acc n ((s3.proj l).xmm .xmm6)) ((s3.proj l).xmm .xmm0) ((s3.proj l).xmm .xmm1))
      fun l _ => WP.mono (dotOp_ok _ n) fun t ⟨h5, h6, ht⟩ => ⟨⟨h5, h6⟩, ht⟩) fun s4 ⟨M4, o4⟩ => ⟨?_, ?_⟩
    · intro l hl k hk
      obtain x0 : (s3.proj l).xmm .xmm0 = s.mem.readW (s.gpr .r10 + BitVec.ofNat 64 (1024 * n) +
          BitVec.ofNat 64 (16 * l)) 128 := by
        rw [State.proj_xmm, o3.lane _ (by decide) l hl, L2 l hl, o1.mem, o1.gpr]
      obtain x1 : (s3.proj l).xmm .xmm1 = s.mem.readW (s.gpr .rdx + BitVec.ofNat 64 (1024 * n) +
          BitVec.ofNat 64 (16 * l)) 128 := by
        rw [State.proj_xmm, L3 l hl, o2.mem, o2.gpr, o1.mem, o1.gpr]
      obtain x5 : (s3.proj l).xmm .xmm5 = s1.lane .xmm5 l := by
        rw [State.proj_xmm, o3.lane _ (by decide) l hl, o2.lane _ (by decide) l hl]
      obtain x6 : (s3.proj l).xmm .xmm6 = s1.lane .xmm6 l := by
        rw [State.proj_xmm, o3.lane _ (by decide) l hl, o2.lane _ (by decide) l hl]
      obtain e5 : s4.lane .xmm5 l = _ := (M4 l hl).1
      obtain e6 : s4.lane .xmm6 l = _ := (M4 l hl).2
      obtain a0 := ha n (by omega_using [hn]) l hl (2 * k) (by omega_using [hk])
      obtain a1 := ha n (by omega_using [hn]) l hl (2 * k + 1) (by omega_using [hk])
      obtain b0 := hb n (by omega_using [hn]) l hl (2 * k) (by omega_using [hk])
      obtain b1 := hb n (by omega_using [hn]) l hl (2 * k + 1) (by omega_using [hk])
      rw [← x0] at a0 a1
      rw [← x1] at b0 b1
      rw [show 4 * l + (2 * k + 1) = 4 * l + 2 * k + 1 by omega_using []] at a1 b1
      refine ⟨?_, ?_⟩
      · rw [e5, acc_succ, qword_macE hk (by rw [x5, (A1 l hl k hk).1, a0, b0]; exact prod_bound hc hA hB (by omega_using [hn]) (by omega_using [hl, hk])), x5,
          (A1 l hl k hk).1, a0, b0]
        rfl
      · rw [e6, acc_succ, qword_macO hk (by rw [x6, (A1 l hl k hk).2, a1, b1]; exact prod_bound hc hA hB (by omega_using [hn]) (by omega_using [hl, hk])), x6,
          (A1 l hl k hk).2, a1, b1]
        rfl
    · exact (((o1.trans o2).trans o3).trans o4).mono (by simp)

/-- Coefficient `k` of the result: the sum of the products, times `2⁻³²`. -/
def dotOut (m : VG.Mem) (a b : Addr) (c k : Nat) : Zq :=
  Fin.ofNat q (dsum (fun j => famV m a j k) (fun j => famV m b j k) c) * montgomeryRInv

/-- After `i` iterations of the loop, from `s₀`. -/
structure DI (o a b : Addr) (c : Nat) (s₀ : State) (i : Nat) (s : State) : Prop where
  r8 : s.gpr .r8 = coeffAddr o (8 * i)
  r10 : s.gpr .r10 = coeffAddr a (8 * i)
  rdx : s.gpr .rdx = coeffAddr b (8 * i)
  keep : Keep [.r8, .r10, .rdx, .rcx, .rax] s₀ s
  yc : YConsts s
  frame : Frame [pR o] s₀.mem s.mem
  done : ∀ k < 8 * i, (coeffAt s.mem o k).toNat = (dotOut s₀.mem a b c k).val

section
variable {o a b : Addr} {c : Nat} {s₀ : State} (hc0 : 0 < c) (hc8 : c ≤ 8) (hwo : pR o ∈ s₀.wr)
  (hra : ∀ j < c, ∀ k, k + 8 ≤ 256 → InRegions (s₀.rd ++ s₀.wr) (coeffAddr (a + BitVec.ofNat 64 (1024 * j)) k) 32)
  (hrb : ∀ j < c, ∀ k, k + 8 ≤ 256 → InRegions (s₀.rd ++ s₀.wr) (coeffAddr (b + BitVec.ofNat 64 (1024 * j)) k) 32)
  (hda : ∀ j < c, (pR (a + BitVec.ofNat 64 (1024 * j))).Disjoint (pR o))
  (hdb : ∀ j < c, (pR (b + BitVec.ofNat 64 (1024 * j))).Disjoint (pR o))
  (hA : ∀ j < c, ∀ k < 256, famV s₀.mem a j k < 3 * q) (hB : ∀ j < c, ∀ k < 256, famV s₀.mem b j k < 3 * q)
include hc0 hc8 hwo hra hrb hda hdb hA hB

theorem step {i : Nat} (hi : i < 32) {s : State} (hI : DI o a b c s₀ i s) :
    WP isa (.block (dotBody c ++ ([.alu .sub .rcx (.imm 1)] : List Instr))) s fun s' =>
      DI o a b c s₀ (i + 1) s' ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) := by
  obtain j0 : 8 * i + 8 ≤ 256 := by omega_using [hi]
  -- the values of the coefficients loaded
  obtain hv : ∀ (p : Addr), (∀ j < c, (pR (p + BitVec.ofNat 64 (1024 * j))).Disjoint (pR o)) → ∀ j < c, ∀ l < 2,
      ∀ e < 4, (dword (s.mem.readW (coeffAddr p (8 * i) + BitVec.ofNat 64 (1024 * j) + BitVec.ofNat 64 (16 * l)) 128)
        e).toNat = famV s₀.mem p j (8 * i + (4 * l + e)) := fun p hd j hj l hl e he => by
    rw [addr_fam, dword_readW _ _ he, lane_load, coeffAddr_add, ← coeffAt_eq, famV, ← Nat.add_assoc,
      coeffAt_frame hI.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd j hj) (by rw [n_eq]; omega_using [hi, hl, he])]
  simp only [dotBody, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (macs_ok hc8 (Av := fun j t => famV s₀.mem a j (8 * i + t)) (Bv := fun j t => famV s₀.mem b j (8 * i + t))
    (fun j hj t ht => hA j hj _ (by omega_using [hi, ht])) (fun j hj t ht => hB j hj _ (by omega_using [hi, ht]))
    (fun j hj => by
      rw [hI.r10, hI.keep.2.1, hI.keep.2.2, addr_fam]; exact hra j hj _ j0)
    (fun j hj => by
      rw [hI.rdx, hI.keep.2.1, hI.keep.2.2, addr_fam]; exact hrb j hj _ j0)
    (fun j hj l hl e he => by rw [hI.r10]; exact hv a hda j hj l hl e he)
    (fun j hj l hl e he => by rw [hI.rdx]; exact hv b hdb j hj l hl e he)
    c (Nat.le_refl _)) fun s2 ⟨A2, o12⟩ => ?_
  simp only [AccOk, acc_pos hc0] at A2
  rw [WP.block_append_iff]
  refine WP.mono (ylanes lane_dotRed (P := fun l t => t.xmm .xmm5 = Lazy.csubVS (redV ((s2.proj l).xmm .xmm5) ((s2.proj l).xmm .xmm6)))
    fun l hl => WP.mono (dotRedC_ok (yonly_yconsts o12 hI.yc (by decide) (by decide) l hl)) fun t ⟨h5, ht⟩ => ⟨h5, ht⟩)
    fun s3 ⟨R3, o3⟩ => ?_
  obtain o13 := o12.trans o3
  -- the eight results
  obtain hres : ∀ l < 2, ∀ e < 4, (dword (s3.lane .xmm5 l) e).toNat = (dotOut s₀.mem a b c (8 * i + 4 * l + e)).val := by
    intro l hl e he
    obtain e3 : s3.lane .xmm5 l = _ := R3 l hl
    obtain ⟨d1, d2⟩ := dot_lane (e := (s2.proj l).xmm .xmm5) (o := (s2.proj l).xmm .xmm6)
      (A := fun j t => famV s₀.mem a j (8 * i + (4 * l + t)))
      (B := fun j t => famV s₀.mem b j (8 * i + (4 * l + t))) hc8
      (fun j hj t ht => hA j hj _ (by omega_using [hi, hl, ht])) (fun j hj t ht => hB j hj _ (by omega_using [hi, hl, ht]))
      (fun k hk => by rw [State.proj_xmm]; exact (A2 l hl k hk).1)
      (fun k hk => by rw [State.proj_xmm, (A2 l hl k hk).2]; simp only [Nat.add_assoc]) he
    rw [e3, Lazy.dword_csubVS _ he, Lazy.csubS_toNat d1]
    refine d2.trans ?_
    simp only [dotOut, Nat.add_assoc]
  obtain g3 : s3.gpr .r8 = coeffAddr o (8 * i) := by rw [o13.gpr, hI.r8]
  obtain w0 : InRegions s3.wr (s3.gpr .r8) 32 := by
    rw [o13.wr, g3, hI.keep.2.2]; exact f_in32 hwo j0
  vrund [State.store256_eq, State.setMem_gpr, State.setMem_wr, State.setMem_mem, State.setMem_rd,
    State.setMem_ymm, w0, sx32]
  rw [g3, o13.mem]
  obtain p8 : coeffAddr o (8 * i) + 32 = coeffAddr o (8 * (i + 1)) := by
    rw [show (32 : BitVec 64) = BitVec.ofNat 64 (4 * 8) from rfl, coeffAddr_add, show 8 * i + 8 = 8 * (i + 1) by omega_using []]
  obtain pa : ∀ p : Addr, coeffAddr p (8 * i) + 32 = coeffAddr p (8 * (i + 1)) := fun p => by
    rw [show (32 : BitVec 64) = BitVec.ofNat 64 (4 * 8) from rfl, coeffAddr_add, show 8 * i + 8 = 8 * (i + 1) by omega_using []]
  refine ⟨⟨?_, ?_, ?_, ⟨fun r hr => ?_, ?_, ?_⟩, ?_, ?_, fun k hk => ?_⟩, by rw [o13.gpr], by rw [o13.gpr]⟩
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq, State.setMem_gpr]
    exact p8
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq, State.setMem_gpr]
    rw [o13.gpr, hI.r10]; exact pa a
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq, State.setMem_gpr]
    rw [o13.gpr, hI.rdx]; exact pa b
  · have hr0 := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, ite_false,
      State.setMem_gpr]
    rw [o13.gpr, hI.keep.1 r hr0]
  · simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags, State.setMem_rd]; rw [o13.rd, hI.keep.2.1]
  · simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags, State.setMem_wr]; rw [o13.wr, hI.keep.2.2]
  · exact ylanes_gpr (s := s3) (fun r l => by simp only [lane_setReg, lane_setFlags, State.setMem_lane]) o13 hI.yc
      (by decide) (by decide)
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags, State.setMem_mem]
    exact hI.frame.writeW (List.mem_singleton_self _) _ (pR_contains32 _ j0)
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags, State.setMem_mem]
    rw [coeffAt_write256 _ _ j0 _ (by omega_using [hi, hk])]
    split
    · rw [State.ymm, extract_ymm _ _ (by omega_using [hk])]
      split
      · have := hres 0 (by decide) (k - 8 * i) (by omega_arith)
        rw [show 8 * i + 4 * 0 + (k - 8 * i) = k by omega_arith] at this; exact this
      · have := hres 1 (by decide) (k - 8 * i - 4) (by omega_using [hk])
        rw [show 8 * i + 4 * 1 + (k - 8 * i - 4) = k by omega_arith] at this; exact this
    · exact hI.done k (by omega_arith)

/-- The loop, from the constants and the pointers, in `s₀`. -/
theorem pass_ok (h8 : s₀.gpr .r8 = o) (h10 : s₀.gpr .r10 = a) (hdx : s₀.gpr .rdx = b) (hc : YConsts s₀) :
    WP isa (rcxLoop 32 (dotBody c)) s₀ fun s' => PolyIs s'.mem o (Vector.ofFn fun k => dotOut s₀.mem a b c k.val) ∧
      Keep [.r8, .r10, .rdx, .rcx, .rax] s₀ s' ∧ Frame [pR o] s₀.mem s'.mem := by
  refine WP.mono (wp_rcxLoopY (N := 32) (by decide) (by decide) (DI o a b c s₀)
    (fun u og hy _ => ⟨by rw [og.keep.gpr (by decide), h8, Nat.mul_zero, coeffAddr, Nat.mul_zero, add_ofNat_zero],
      by rw [og.keep.gpr (by decide), h10, Nat.mul_zero, coeffAddr, Nat.mul_zero, add_ofNat_zero],
      by rw [og.keep.gpr (by decide), hdx, Nat.mul_zero, coeffAddr, Nat.mul_zero, add_ofNat_zero],
      og.keep.mono (by simp), ylanes_gpr (s := s₀) (og.lane hy) (YOnly.refl [] s₀) hc (by decide) (by decide),
      by rw [og.mem]; exact Frame.refl _ _, fun k hk => absurd hk (by omega_using [])⟩)
    (fun i hi u hI => step hc0 hc8 hwo hra hrb hda hdb hA hB hi hI)) fun u hI => ⟨⟨fun k hk => ?_, ?_⟩, hI.keep, hI.frame⟩
  · rw [n_eq] at hk
    rw [hI.done k (by omega_using [hk])]; exact (dotOut s₀.mem a b c k).isLt
  · apply Vector.ext; intro k hk
    rw [polyAt, Vector.getElem_ofFn, Vector.getElem_ofFn]
    apply Fin.ext
    rw [Fin.val_ofNat, hI.done k (by rw [n_eq] at hk; omega_using [hk]), Nat.mod_eq_of_lt (dotOut s₀.mem a b c k).isLt]

end

/-! ## The function -/

/-- The result: the sums times `2⁻³²`, which the inverse transform's factor cancels. -/
theorem dotOut_eq {m m' : VG.Mem} {a b : Addr} {c : Nat}
    (ha : ∀ j < c, ∀ k < 256, coeffAt m' (a + BitVec.ofNat 64 (1024 * j)) k = coeffAt m (a + BitVec.ofNat 64 (1024 * j)) k)
    (hb : ∀ j < c, ∀ k < 256, coeffAt m' (b + BitVec.ofNat 64 (1024 * j)) k = coeffAt m (b + BitVec.ofNat 64 (1024 * j)) k) :
    (Vector.ofFn fun k => dotOut m' a b c k.val) = Representation.encode true (Proof.MlDsa.dotNTT
      (fun j => polyAt m (a + BitVec.ofNat 64 (1024 * j))) (fun j => polyAt m (b + BitVec.ofNat 64 (1024 * j))) c) := by
  apply Vector.ext; intro k hk
  rw [Vector.getElem_ofFn, ← getElem!_pos (Representation.encode true _) k hk]
  change _ = (Montgomery.scale montgomeryRInv _)[k]!
  rw [Montgomery.scale_get, dotNTT_get (A := fun j => famV m' a j k) (B := fun j => famV m' b j k) hk
    (fun j hj => by rw [polyAt_get _ _ hk, famV, ha j hj k hk]) (fun j hj => by rw [polyAt_get _ _ hk, famV, hb j hj k hk])]
  rfl

theorem sum_correct {c : Nat} (hc0 : 0 < c) (hc8 : c ≤ 8)
    (hk : Code.allInstrs (writesIn [.rax, .rcx, .rdx, .r8, .r10]) (dotAvx2 c) = true)
    (hctl : ctlOk (dotAvx2 c) = true) (s : State) (hs : (sumK true c).pre s) :
    ∃ t s', Exec isa (dotAvx2 c) s t s' ∧ abiPreserved s s' ∧ (sumK true c).post s s' := by
  obtain ⟨hrd, hwr, d1, d2, r1, pa, pb⟩ := hs
  have hW : WP isa (dotAvx2 c) s fun s' => PolyIs s'.mem (s.gpr .rdi) (Representation.encode true (Proof.MlDsa.dotNTT
      (fun j => polyAt s.mem (s.gpr .rsi + BitVec.ofNat 64 (1024 * j)))
      (fun j => polyAt s.mem (s.gpr .rdx + BitVec.ofNat 64 (1024 * j))) c)) ∧
      Frame [pR (s.gpr .rdi)] s.mem s'.mem := by
    refine WP.seq ?_
    rw [WP.block_append_iff]
    refine WP.mono (yconsts_ok s) fun s2 ⟨c2, k2, m2, _, _⟩ => ?_
    refine WP.mono (Q := fun (s3 : State) => s3.gpr .r8 = s.gpr .rdi ∧ s3.gpr .r10 = s.gpr .rsi ∧
        GOnly [.r8, .r10] s2 s3 ∧ s3.ymmHi = s2.ymmHi)
      (by vrund [k2.gpr (r := .rdi) (by decide), k2.gpr (r := .rsi) (by decide)]; exact ⟨by gonlyd, rfl⟩)
      fun s3 ⟨h8, h10, og, hy⟩ => ?_
    have c3 : YConsts s3 := ylanes_gpr (s := s2) (GOnly.lane og hy) (YOnly.refl [] s2) c2 (by decide) (by decide)
    have k3 : Keep [.rax, .r8, .r10] s s3 := (k2.trans og.keep).mono (by simp)
    have m3 : s3.mem = s.mem := by rw [og.mem, m2]
    have hr : ∀ p : Addr, famR p c ∈ s.rd → ∀ j < c, ∀ k, k + 8 ≤ 256 →
        InRegions (s3.rd ++ s3.wr) (coeffAddr (p + BitVec.ofNat 64 (1024 * j)) k) 32 := fun p hp j hj k hk =>
      ⟨famR p c, by rw [k3.2.1]; exact List.mem_append_left _ hp, by
        rw [coeffAddr, VG.Offset.add_add]; exact VG.Offset.contains_base _ (by omega_using [hj, hk]) (by omega_using [hc8, hj, hk])⟩
    refine WP.seq (WP.mono (pass_ok (s₀ := s3) hc0 hc8 (by rw [k3.2.2, hwr]; exact List.mem_singleton_self _)
      (hr _ (by rw [hrd]; simp)) (hr _ (by rw [hrd]; simp))
      (fun j hj => (d1.sub_right (fam_sub _ hj)).symm) (fun j hj => (d2.sub_right (fam_sub _ hj)).symm)
      (fun j hj k hk => by rw [famV, m3]; exact pa j hj k (by rw [n_eq]; exact hk))
      (fun j hj k hk => by rw [famV, m3]; exact pb j hj k (by rw [n_eq]; exact hk))
      h8 h10 (k3.gpr (by decide)) c3) fun u ⟨hP, _, fu⟩ => ?_)
    refine WP.mono (Q := fun (v : State) => v.mem = u.mem) (by simp only [yepi]; vrund; rfl) fun v hv => ?_
    rw [hv]
    rw [dotOut_eq (m := s.mem) (fun _ _ _ _ => by rw [m3]) (fun _ _ _ _ => by rw [m3])] at hP
    exact ⟨hP, by rw [← m3]; exact fu⟩
  obtain ⟨tr, s', he, ⟨hP, hf⟩, hk2⟩ := WP.keep [.rax, .rcx, .rdx, .r8, .r10] hW (writesOnly_of hk)
  exact ⟨tr, s', he, abiPreserved_of_ctl hctl he (gprPreserved_of hk2 (by decide) hf (by simpa using r1)), hP⟩

theorem sum_verified4 : Verified X86_64.target (dotAvx2 4) (Representation.dotContract 4 true X86_64.abi) :=
  Verified.of_correct (sum_correct (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (VG.Taint.constantTime (A := taint) sumτ (sum_agree true 4) (by taint_decide)) (by sum_implies 4)

theorem sum_verified5 : Verified X86_64.target (dotAvx2 5) (Representation.dotContract 5 true X86_64.abi) :=
  Verified.of_correct (sum_correct (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (VG.Taint.constantTime (A := taint) sumτ (sum_agree true 5) (by taint_decide)) (by sum_implies 5)

theorem sum_verified6 : Verified X86_64.target (dotAvx2 6) (Representation.dotContract 6 true X86_64.abi) :=
  Verified.of_correct (sum_correct (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (VG.Taint.constantTime (A := taint) sumτ (sum_agree true 6) (by taint_decide)) (by sum_implies 6)

theorem sum_verified7 : Verified X86_64.target (dotAvx2 7) (Representation.dotContract 7 true X86_64.abi) :=
  Verified.of_correct (sum_correct (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (VG.Taint.constantTime (A := taint) sumτ (sum_agree true 7) (by taint_decide)) (by sum_implies 7)

theorem sum_verified8 : Verified X86_64.target (dotAvx2 8) (Representation.dotContract 8 true X86_64.abi) :=
  Verified.of_correct (sum_correct (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (VG.Taint.constantTime (A := taint) sumτ (sum_agree true 8) (by taint_decide)) (by sum_implies 8)

end VG.Proof.MlDsa.X86_64.Arith.YDot
