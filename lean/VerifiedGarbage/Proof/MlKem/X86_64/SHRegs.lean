module

public import VerifiedGarbage.Proof.MlKem.X86_64.SHCT
public import VerifiedGarbage.Proof.MlKem.X86_64.S4Squeeze
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Sha3.X86_64.Permute
import VerifiedGarbage.Proof.Sha3.X86_64.X4.Shake34

-- separate module: the four states in registers are one stage of the samplers' proofs, which `Sample4Impl` puts together

/-!
# ML-KEM on x86-64: `Sample4.squeezesR`, the four states in registers

`RY w16 σ Y n M s` is `SqY w16 σ Y 0 n s` (`SHCT.lean`) with the states in the registers of `X4R.Regs4` instead of
memory, the sponge's `Y` first (`R3`), and `M` a fact about the memory after the states' (the sponge's state and
blocks).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.SH

variable {w16 : Bool}

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Sample4
open VG.Proof.MlKem.X86_64.S4
open VG.Spec.Sha3 (keccakF stateAt)
open VG.Proof.Sha3 (byteOf iterF iterF_succ xorAt)
open VG.Proof.MlKem (xofByte)
open VG.Proof.Sha3.X86_64 (WP.cons wp_nil ea_at)
open VG.Proof.Sha3.X86_64.X4 (la Lanes4 Unz ua unzipR wp_vp20 wp_vp31)
open VG.Proof.Sha3.X86_64.X4R (YUpd Regs4 qz nE wp_ecopy wp_exor wp_evld wp_evst readW_evst lreg_ne qz_lane Same RInv rounds_ok)
open VG.Proof.Sha3.X86_64.Shake34 (lreg_tmp wp_ldK wp_scal)
open VG.Impl.Sha3.X86_64.X4R (lreg copy rounds)

/-! ## Instructions -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem YUpd.half {s s' : State} {d : VReg} {v : Nat → BitVec 64} (u : YUpd true s s' d v) : YUpd false s s' d v :=
  ⟨fun k hk => u.val k (Nat.lt_trans hk (by decide)), fun r hr k hk => u.other r hr k (Nat.lt_trans hk (by decide)), u.gpr, u.mem, u.rd,
    u.wr, u.zf, u.syms⟩

theorem YUpd.keep {w : Bool} {s s' : State} {d : VReg} {v : Nat → BitVec 64} (u : YUpd w s s' d v) : Keep [] s s' :=
  ⟨fun _ _ => congrFun u.gpr _, u.rd, u.wr⟩

theorem wp_ldR {d : XReg} {m : MemOp} {a : Addr} (ha : s.ea m = a) (hin : InRegions (s.rd ++ s.wr) a 8)
    (k : ∀ s', YUpd false s s' (.lo d) (fun i => if i = 0 then s.mem.readW a 64 else 0) → WP isa (.block is) s' Q) :
    WP isa (.block (.vmovqLoad d m :: is)) s Q :=
  wp_ldK ha hin fun s' u => k s' (YUpd.half u)

theorem qword256_eq (x : BitVec 256) (i : Nat) : qword256 x i = qword (lane256 x (i / 2)) (i % 2) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [qword256, qword, lane256, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
    decide_eq_true (show 64 * (i % 2) + j < 128 by omega_using [hj])]
  exact congrArg _ (by omega_using [])

/-- The quadwords of `vpermq`. -/
theorem wp_permR {d a : VReg} {o : BitVec 8} {p : Nat → Nat} (hp : ∀ i < 4, (o.extractLsb' (2 * i) 2).toNat = p i)
    (k : ∀ s', YUpd false s s' d (fun i => qz s a (p i)) → WP isa (.block is) s' Q) :
    WP isa (.block (.eop (.vpermq d a o) :: is)) s Q := by
  refine VG.Proof.Sha3.X86_64.WP.cons rfl (k _ (YUpd.setVy s d _ fun i hi => ?_))
  have hlt : p i < 4 := by rw [← hp i hi]; exact (o.extractLsb' (2 * i) 2).isLt
  rw [← qword256_eq _ i, ← qz_lane _ _ hlt, ← qword256_eq _ (p i), ← hp i hi]
  have e : ∀ x0 x1 x2 x3 : BitVec 64, ∀ l < 4, qword256 (x3 ++ x2 ++ x1 ++ x0) l = if l = 0 then x0 else if l = 1 then x1 else if l = 2 then x2 else x3 := by
    intro x0 x1 x2 x3 l hl
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rcases VG.Proof.Sha3.X86_64.X4.cases4 hl with rfl | rfl | rfl | rfl <;>
      simp only [qword256, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add, ite_true]
    · rw [ite_eq_right (by omega_using []), show 64 * 1 + j - 64 = j by omega_using []]; simp [hj]
    · rw [ite_eq_right (by omega_using []), ite_eq_right (by omega_using []), show 64 * 2 + j - 64 - 64 = j by omega_using []]; simp [hj]
    · rw [ite_eq_right (by omega_using []), ite_eq_right (by omega_using []), ite_eq_right (by omega_using []), show 64 * 3 + j - 64 - 64 - 64 = j by omega_using []]; simp
  rw [permQwords, e _ _ _ _ i hi]
  rcases VG.Proof.Sha3.X86_64.X4.cases4 hi with rfl | rfl | rfl | rfl <;> rfl

/-- A VEX-encoded instruction's result, of all four quadwords. -/
theorem YUpd.ofV (s : State) (d : XReg) (L : Nat → BitVec 128) {v : Nat → BitVec 64}
    (hv : ∀ k < 4, qword (L (k / 2)) (k % 2) = v k) : YUpd false s (s.setV .l256 d (L 0) (L 1)) (.lo d) v := by
  have e : s.setVy (.lo d) (L 1 ++ L 0) = s.setV .l256 d (L 0) (L 1) :=
    congr (congrArg (s.setV .l256 d) (VG.X86_64.lane_app0 _ _)) (VG.X86_64.lane_app1 _ _)
  rw [← e]
  exact YUpd.setVy2 s (.lo d) L hv

/-- Quadwords with the same doublewords. -/
theorem qword_two {x y : BitVec 128} {i : Nat} (h0 : dword x (2 * i) = dword y (2 * i)) (h1 : dword x (2 * i + 1) = dword y (2 * i + 1)) :
    qword x i = qword y i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have a := congrArg (·.getLsbD j) h0
  have b := congrArg (·.getLsbD (j - 32)) h1
  simp only [dword, BitVec.getLsbD_extractLsb'] at a b
  simp only [qword, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
  by_cases h : j < 32
  · simpa [h, show 32 * (2 * i) + j = 64 * i + j by omega_using []] using a
  · simpa [show j - 32 < 32 by omega_using [hj], show 32 * (2 * i + 1) + (j - 32) = 64 * i + j by omega_using [h]] using b

/-- The quadwords of a register's lanes. -/
theorem lane_qz (s : State) (r : XReg) {i : Nat} (hi : i < 4) : qword (s.lane r (i / 2)) (i % 2) = qz s (.lo r) i :=
  (congrArg (qword · (i % 2)) (VG.Proof.Sha3.X86_64.X4.ymm_lane s r (show i / 2 < 2 by omega_using [hi]))).symm.trans (qz_lane s (.lo r) hi)

/-- `vpblendd` of the low quadword. -/
theorem wp_lowR {d a b : XReg}
    (k : ∀ s', YUpd false s s' (.lo d) (fun i => if i = 0 then qz s (.lo b) 0 else qz s (.lo a) i) → WP isa (.block is) s' Q) :
    WP isa (.block (.vop (.vpblendd .l256 d a b 3) :: is)) s Q := by
  have e1 : ∀ x y : BitVec 128, qword (blendDwords x y ((3 : BitVec 8).extractLsb' (4 * 0) 4)) 0 = qword y 0 := fun x y =>
    qword_two (by simp [blendDwords]) (by simp [blendDwords])
  have e2 : ∀ x y : BitVec 128, qword (blendDwords x y ((3 : BitVec 8).extractLsb' (4 * 0) 4)) 1 = qword x 1 := fun x y =>
    qword_two (by simp [blendDwords]) (by simp [blendDwords])
  have e3 : ∀ x y : BitVec 128, blendDwords x y ((3 : BitVec 8).extractLsb' (4 * 1) 4) = x := fun x y =>
    ext_dword (by simp [blendDwords]) (by simp [blendDwords]) (by simp [blendDwords]) (by simp [blendDwords])
  refine VG.Proof.Sha3.X86_64.WP.cons rfl (k _ (YUpd.ofV s d (fun i => blendDwords (s.lane a i) (s.lane b i) ((3 : BitVec 8).extractLsb' (4 * i) 4)) fun i hi => ?_))
  rcases VG.Proof.Sha3.X86_64.X4.cases4 hi with rfl | rfl | rfl | rfl
  · exact (e1 (s.lane a 0) (s.lane b 0)).trans (lane_qz s b (i := 0) (by decide))
  · exact (e2 (s.lane a 0) (s.lane b 0)).trans (lane_qz s a (i := 1) (by decide))
  · exact (congrArg (qword · 0) (e3 (s.lane a 1) (s.lane b 1))).trans (lane_qz s a (i := 2) (by decide))
  · exact (congrArg (qword · 1) (e3 (s.lane a 1) (s.lane b 1))).trans (lane_qz s a (i := 3) (by decide))

/-- The quadwords of `unpR`. -/
theorem wp_unpR {odd : Bool} {d a b : XReg}
    (k : ∀ s', YUpd false s s' (.lo d) (fun j => qz s (.lo (if j % 2 = 0 then a else b)) (2 * (j / 2) + odd.toNat)) → WP isa (.block is) s' Q) :
    WP isa (.block (unpR odd d a b :: is)) s Q := by
  have e : ∀ x y : BitVec 128, ∀ c < 2, qword ((bif odd then VBinOp.vpunpckhqdq else .vpunpcklqdq).sse.eval x y) c =
      qword (if c = 0 then x else y) odd.toNat := fun x y c hc => by
    rcases (by omega_using [hc] : c = 0 ∨ c = 1) with rfl | rfl <;> cases odd
    · exact VG.Proof.Sha3.X86_64.X4.qword_app0 _ _
    · exact VG.Proof.Sha3.X86_64.X4.qword_app0 _ _
    · exact VG.Proof.Sha3.X86_64.X4.qword_app1 _ _
    · exact VG.Proof.Sha3.X86_64.X4.qword_app1 _ _
  refine VG.Proof.Sha3.X86_64.WP.cons rfl (k _ (YUpd.ofV s d (fun i => (bif odd then VBinOp.vpunpckhqdq else .vpunpcklqdq).sse.eval (s.lane a i) (s.lane b i)) fun j hj => ?_))
  have ho : odd.toNat < 2 := by cases odd <;> decide
  have hl : (2 * (j / 2) + odd.toNat) < 4 := by omega_using [ho, hj]
  rw [e _ _ _ (Nat.mod_lt _ (by decide)), ← qz_lane _ _ hl, show (2 * (j / 2) + odd.toNat) / 2 = j / 2 by omega_using [ho],
    show (2 * (j / 2) + odd.toNat) % 2 = odd.toNat by omega_using [ho]]
  have hy : ∀ r : XReg, lane256 (s.vy (.lo r)) (j / 2) = s.lane r (j / 2) := fun r => VG.Proof.Sha3.X86_64.X4.ymm_lane s r (by omega_using [hj])
  rw [hy]
  split <;> rfl

/-- The quadwords of `vperm2i128` of two low halves, or two high ones. -/
theorem wp_haR {hi : Bool} {d a b : XReg}
    (k : ∀ s', YUpd false s s' (.lo d) (fun j => qz s (.lo (if j < 2 then a else b)) (2 * hi.toNat + j % 2)) → WP isa (.block is) s' Q) :
    WP isa (.block (.vop (.vperm2i128 d a b (bif hi then 0x31 else 0x20)) :: is)) s Q := by
  refine VG.Proof.Sha3.X86_64.WP.cons rfl (k _ (YUpd.ofV s d (perm2Lanes (s.lane a) (s.lane b) (bif hi then 0x31 else 0x20)) fun j hj => ?_))
  rcases VG.Proof.Sha3.X86_64.X4.cases4 hj with rfl | rfl | rfl | rfl <;> cases hi
  · exact lane_qz s a (i := 0) (by decide)
  · exact lane_qz s a (i := 2) (by decide)
  · exact lane_qz s a (i := 1) (by decide)
  · exact lane_qz s a (i := 3) (by decide)
  · exact lane_qz s b (i := 0) (by decide)
  · exact lane_qz s b (i := 2) (by decide)
  · exact lane_qz s b (i := 1) (by decide)
  · exact lane_qz s b (i := 3) (by decide)

/-- `vmovq` to memory. -/
theorem wp_qstR {m : MemOp} {r : XReg} {a : Addr} (ha : s.ea m = a) (hout : InRegions s.wr a 8)
    (k : WP isa (.block is) { s with mem := s.mem.writeW a (qz s (.lo r) 0) } Q) :
    WP isa (.block (.vmovqStore m r :: is)) s Q := by
  refine VG.Proof.Sha3.X86_64.WP.cons (s' := s.setMem (s.mem.writeW a (qz s (.lo r) 0))) ?_ k
  have hv : qword (s.xmm r) 0 = qz s (.lo r) 0 := rfl
  simp only [reduceExec, ha, State.store64, hout, ite_true, hv]; rfl

end

/-! ## The states in registers -/

/-- State 0 the sponge's `Y`, and state `k + 1` seed `k`'s after `n` permutations. -/
def R3 (σ : State) (n : Nat) (Y : Spec.Sha3.State) (k : Nat) : Spec.Sha3.State := if k = 0 then Y else iterF n (A0 (B σ (k - 1)))

theorem R3_perm (σ : State) (n : Nat) (Y : Spec.Sha3.State) (k : Nat) : keccakF (R3 σ n Y k) = R3 σ (n + 1) (keccakF Y) k := by
  unfold R3; split <;> rfl

/-- The scalar registers that the squeezes keep. -/
abbrev kept : List Reg := [.rbx, .r12, .r13, .rsp, .rbp, .r14]

/-- After `n` squeezes, the sponge's state `Y`, all in registers. -/
structure RY (w16 : Bool) (σ : State) (Y : Spec.Sha3.State) (n : Nat) (M : Mem → Prop) (s : State) : Prop where
  env : EnvW w16 σ s
  r14 : s.gpr .r14 = 1
  regs : Regs4 false s (R3 σ n Y)
  buf : ∀ k < 3, ∀ p < 168 * n, s.mem (at' σ (oBuf + 504 * k + p)) = xofByte (B σ k) (168 * 0 + p)
  mem : M s.mem

/-- Scalar code that keeps the memory and the vector registers. -/
theorem RY.scal {σ : State} {Y : Spec.Sha3.State} {n : Nat} {M : Mem → Prop} {s s' : State} (h : RY w16 σ Y n M s) (hm : s'.mem = s.mem)
    {rs : List Reg} (hk : Keep rs s s') (hrs : ∀ r ∈ kept, r ∉ rs) (hz : ∀ r k, qz s' r k = qz s r k) : RY w16 σ Y n M s' :=
  ⟨h.env.keep hm hk fun r hr => hrs r (List.mem_append_left [Reg.r14] hr), by rw [hk.gpr (hrs .r14 (by decide)), h.r14],
    fun i hi k hk' => (hz _ _).trans (h.regs i hi k hk'), by rw [hm]; exact h.buf, by rw [hm]; exact h.mem⟩

/-! ### Loading them -/

theorem hloadR_ok {σ : State} (hp : PreW w16 σ) {s : State} (h : SqInvW w16 σ 0 s) (hr : HR σ s.mem) :
    WP isa (.block hloadR) s fun s' => RY w16 σ (hst σ 0) 0 (HR σ) s' := by
  refine WP.mono (wp_range_flatMap (M := isa) (fun I t => Same s t ∧ ∀ i < I, ∀ k < 4, qz t (lreg i) k = (R3 σ 0 (hst σ 0) k)[i]!)
    (fun I t hI ⟨st, rt⟩ => ?_) 25 (Nat.le_refl _) s ⟨Same.refl _, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun t ⟨st, rt⟩ =>
      ⟨h.env.keep st.mem (rs := []) ⟨fun _ _ => congrFun st.gpr _, st.rd, st.wr⟩ (by simp), by rw [st.gpr, h.r14], rt,
        fun _ _ p hp' => absurd hp' (by omega_using []), by rw [st.mem]; exact hr⟩
  have hin : ∀ {t' : State}, Same s t' → ∀ {a n : Nat}, a + n ≤ 8192 → InRegions (t'.rd ++ t'.wr) (at' σ a) n := fun st' _ _ ha =>
    in_scr' hp (st'.rd.trans h.env.rd) (st'.wr.trans h.env.wr) ha
  have hea : ∀ {t' : State}, Same s t' → ∀ a, t'.ea (at_ .rbx a) = at' σ a := fun st' a => by rw [ea_at, st'.gpr, h.env.rbx]
  refine wp_evld (hea st _) (hin st (by omega_using [hI])) fun s₁ u₁ => wp_permR (p := fun i => (i + 3) % 4) (by decide) fun s₂ u₂ => ?_
  have st₂ := (st.trans u₁.same).trans u₂.same
  refine wp_ldR (hea st₂ _) (hin st₂ (by simp only [oHS]; omega_using [hI])) fun s₃ u₃ => wp_lowR fun s₄ u₄ => wp_ecopy fun s₅ u₅ => wp_nil ?_
  refine ⟨((st₂.trans u₃.same).trans u₄.same).trans u₅.same, fun i hi k hk => ?_⟩
  by_cases e : i = I
  · subst e
    rw [u₅.val k hk, u₄.val k hk, R3]
    by_cases e0 : k = 0
    · rw [ite_eq_left e0, ite_eq_left e0, u₃.val 0 (by decide), ite_eq_left rfl, st₂.mem, hr.word (by omega_using [hI])]
      rw [hst, habs, stateAt_lane _ _ hI, hsA, at', at', Offset.add_add]
    · rw [ite_eq_right e0, ite_eq_right e0, u₃.other _ (by decide) k hk, u₂.val k hk, u₁.val _ (show (k + 3) % 4 < 4 by omega_using []), st.mem, Offset.add_add,
        show 32 * i + 8 * ((k + 3) % 4) = 32 * i + 8 * (k - 1) by omega_using [hk, e0]]
      exact h.lanes i hI (k - 1) (by omega_using [hk])
  · have hi' : i < I := by omega_using [hi, e]
    have hi5 : i < 25 := Nat.lt_trans hi' hI
    rw [u₅.other _ (lreg_ne hi5 hI e) k hk, u₄.other _ (lreg_tmp i hi5 _ (by decide)) k hk, u₃.other _ (lreg_tmp i hi5 _ (by decide)) k hk,
      u₂.other _ (lreg_tmp i hi5 _ (by decide)) k hk, u₁.other _ (lreg_tmp i hi5 _ (by decide)) k hk]
    exact rt i hi' k hk

/-! ### Absorbing a block -/

open VG.Proof.Sha3.X86_64 (wp_addi) in
theorem hxorR_ok {σ : State} (hp : PreW w16 σ) {Y : Spec.Sha3.State} {i n : Nat} (hi : i < 3) {s : State}
    (h : RY w16 σ Y n (HR σ) s) (h8 : s.gpr .r8 = hbA σ i) :
    WP isa (.block hxorR) s fun s' => RY w16 σ (xorAt Y 0 (hblk σ i)) n (HR σ) s' ∧ s'.gpr .r8 = hbA σ (i + 1) ∧ Keep [.r8] s s' := by
  unfold hxorR
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (fun J t => Same s t ∧ ∀ j < 25, ∀ k < 4, qz t (lreg j) k =
      if k = 0 ∧ j < J then (xorAt Y 0 (hblk σ i))[j]! else (R3 σ n Y k)[j]!) (fun J t hJ ⟨st, rt⟩ => ?_) 17 (Nat.le_refl _) s
    ⟨Same.refl _, fun j hj k hk => by rw [ite_eq_right (fun h => absurd h.2 (Nat.not_lt_zero _))]; exact h.regs j hj k hk⟩) fun t ⟨st, rt⟩ => ?_
  · have hb : hbA σ i + BitVec.ofNat 64 (8 * J) = at' σ (oHS + (200 + 136 * i + 8 * J)) := by
      rw [hbA, at', at', Offset.add_add, show oHB + 136 * i + 8 * J = oHS + (200 + 136 * i + 8 * J) by simp only [oHB, oHS]; omega_using []]
    refine wp_ldR (a := hbA σ i + BitVec.ofNat 64 (8 * J)) (by rw [ea_at, st.gpr, h8])
      (by rw [hb]; exact in_scr' hp (st.rd.trans h.env.rd) (st.wr.trans h.env.wr) (by simp only [oHS]; omega_using [hi, hJ])) fun s₁ u₁ =>
      wp_exor (w := false) fun s₂ u₂ => wp_nil ⟨(st.trans u₁.same).trans u₂.same, fun j hj k hk => ?_⟩
    have hJ' : J < 25 := Nat.lt_trans hJ (by decide)
    by_cases e : j = J
    · subst e
      rw [u₂.val k hk, u₁.val k hk, u₁.other _ (lreg_tmp j hj _ (by decide)) k hk, rt j hj k hk, ite_eq_right (fun h => absurd h.2 (Nat.lt_irrefl _))]
      by_cases e0 : k = 0
      · rw [ite_eq_left e0, ite_eq_left ⟨e0, Nat.lt_succ_self _⟩, xorAt_lane _ _ _ hj, ite_eq_left hJ, st.mem, hb, h.mem.word (by omega_using [hi, hJ]), ← hb,
          R3, ite_eq_left e0]
      · rw [ite_eq_right e0, ite_eq_right (fun h => e0 h.1)]; exact BitVec.xor_zero
    · rw [u₂.other _ (lreg_ne hj hJ' e) k hk, u₁.other _ (lreg_tmp j hj _ (by decide)) k hk, rt j hj k hk]
      by_cases c : k = 0 ∧ j < J
      · rw [ite_eq_left c, ite_eq_left ⟨c.1, by omega_using [c.2]⟩]
      · rw [ite_eq_right c, ite_eq_right (fun h => c ⟨h.1, by omega_using [h.2, e]⟩)]
  · refine WP.mono (wp_scal (by rfl) (by rfl) (wp_addi (Q := fun t' => Proof.Sha3.X86_64.Upd t t' .r8 (t.gpr .r8 + (136 : BitVec 32).signExtend 64))
      fun _ u => wp_nil u)) fun t' ⟨u, z⟩ => ?_
    have k₁ : Keep [.r8] s t' := ⟨fun r hr => (u.other r (by simpa using hr)).trans (congrFun st.gpr r), u.rd.trans st.rd, u.wr.trans st.wr⟩
    have em : t'.mem = s.mem := u.mem.trans st.mem
    refine ⟨⟨h.env.keep em k₁ (by decide), by rw [k₁.gpr (by decide), h.r14], fun j hj k hk => ?_, by rw [em]; exact h.buf, by rw [em]; exact h.mem⟩, ?_, k₁⟩
    · rw [z, rt j hj k hk, R3, R3]
      by_cases e0 : k = 0
      · rw [ite_eq_left e0, ite_eq_left e0]
        by_cases c : j < 17
        · rw [ite_eq_left ⟨e0, c⟩]
        · rw [ite_eq_right (fun h => c h.2), xorAt_lane _ _ _ hj, ite_eq_right c]
      · rw [ite_eq_right (fun h => e0 h.1), ite_eq_right e0, ite_eq_right e0]
    · rw [u.gpr, st.gpr, h8, hbA, hbA, at', at', show (136 : BitVec 32).signExtend 64 = BitVec.ofNat 64 136 from rfl, Offset.add_add,
        show oHB + 136 * i + 136 = oHB + 136 * (i + 1) by omega_using []]

/-! ### A squeeze -/

/-- During the transposition: the states `F` in the registers, and the quadwords `W` of the seeds' outputs. -/
structure EX (σ : State) (n : Nat) (F : Nat → Spec.Sha3.State) (s₀ : State) (W : Nat → Nat → Prop) (s : State) : Prop where
  keep : Keep [] s₀ s
  regs : ∀ i < 25, ∀ k < 4, qz s (lreg i) k = (F k)[i]!
  out : Unz s₀ (scr σ) (oBuf + 168 * n) 504 21 (fun k i => (F (k + 1))[i]!) W s

section
variable {σ : State} {n : Nat} {F : Nat → Spec.Sha3.State} {s₀ : State} {W : Nat → Nat → Prop}

theorem EX.tmp {s s' : State} (h : EX σ n F s₀ W s) {r : XReg} {v : Nat → BitVec 64} (u : YUpd false s s' (.lo r) v)
    (hr : r ∈ [XReg.xmm10, .xmm11, .xmm12, .xmm13, .xmm14, .xmm15] := by decide) : EX σ n F s₀ W s' :=
  ⟨(h.keep.trans (YUpd.keep u)).mono (by simp), fun i hi k hk => (u.other _ (lreg_tmp i hi _ hr) k hk).trans (h.regs i hi k hk),
    ⟨fun r hr => (congrFun u.gpr r).trans (h.out.gpr r hr), u.rd.trans h.out.rd, u.wr.trans h.out.wr, by rw [u.mem]; exact h.out.fr, by rw [u.mem]; exact h.out.out⟩⟩

variable (hp : PreW w16 σ) (hn : n < 3) (hw : s₀.wr = σ.wr) (h15 : s₀.gpr .r15 = at' σ (oBuf + 168 * n))
include hp hn hw h15

/-- Quadwords `b` to `b + 3` of seed `k`'s output. -/
theorem outR_ok {s : State} (h : EX σ n F s₀ W s) {k b : Nat} (hk : k < 3) (hb : b + 4 ≤ 21) {r : XReg} (hv : ∀ j < 4, qz s (.lo r) j = (F (k + 1))[b + j]!)
    {is : List Instr} {Q : State → Prop} (kont : ∀ s', EX σ n F s₀ (fun k' i' => W k' i' ∨ k' = k ∧ b ≤ i' ∧ i' < b + 4) s' →
      (∀ r k, qz s' r k = qz s r k) → WP isa (.block is) s' Q) : WP isa (.block (outR b k r :: is)) s Q := by
  have ha : s.ea (at_ .r15 (504 * k + 8 * b)) = ua (scr σ) (oBuf + 168 * n) 504 k b := by rw [ea_at, h.keep.gpr (by simp), h15, Offset.add_add]
  refine wp_evst ha (by rw [h.keep.2.2, hw]; exact in_scr hp rfl (by simp only [oBuf]; omega_using [hn, hk, hb])) (kont _ ⟨⟨h.keep.1, h.keep.2.1, h.keep.2.2⟩,
    h.regs, h.out.write (by decide) (by simp only [oBuf]; omega_using [hn]) (Nat.lt_trans hk (by decide)) hb (n := 4) (v := s.vy (.lo r)) rfl
      (fun j hj => (readW_evst _ _ _ _ hj).trans (hv j hj)) (fun _ _ => rfl) rfl rfl⟩ fun _ _ => rfl)

theorem rowR_ok {s : State} {g : Nat} (hg : g < 5) (h : EX σ n F s₀ (fun k i => k < 3 ∧ i < 4 * g) s) :
    WP isa (.block (rowR (4 * g))) s (EX σ n F s₀ fun k i => k < 3 ∧ i < 4 * (g + 1)) := by
  generalize hb : 4 * g = b at *
  have b0 : b < 25 := by omega_using [hg, hb]
  have b1 : b + 1 < 25 := by omega_using [hg, hb]
  have b2 : b + 2 < 25 := by omega_using [hg, hb]
  have b3 : b + 3 < 25 := by omega_using [hg, hb]
  refine wp_ecopy fun s₁ u₁ => wp_ecopy fun s₂ u₂ => wp_ecopy fun s₃ u₃ => wp_ecopy fun s₄ u₄ => ?_
  have h₁ := h.tmp u₁
  have h₂ := h₁.tmp u₂
  have h₃ := h₂.tmp u₃
  have h₄ := h₃.tmp u₄
  have v10 : ∀ k < 4, qz s₄ (.lo .xmm10) k = (F k)[b]! := fun k hk => (u₄.other _ (by decide) k hk).trans ((u₃.other _ (by decide) k hk).trans
    ((u₂.other _ (by decide) k hk).trans ((u₁.val k hk).trans (h.regs _ b0 k hk))))
  have v11 : ∀ k < 4, qz s₄ (.lo .xmm11) k = (F k)[b + 1]! := fun k hk => (u₄.other _ (by decide) k hk).trans ((u₃.other _ (by decide) k hk).trans
    ((u₂.val k hk).trans (h₁.regs _ b1 k hk)))
  have v12 : ∀ k < 4, qz s₄ (.lo .xmm12) k = (F k)[b + 2]! := fun k hk => (u₄.other _ (by decide) k hk).trans ((u₃.val k hk).trans (h₂.regs _ b2 k hk))
  have v13 : ∀ k < 4, qz s₄ (.lo .xmm13) k = (F k)[b + 3]! := fun k hk => (u₄.val k hk).trans (h₃.regs _ b3 k hk)
  refine wp_unpR fun s₅ u₅ => wp_unpR fun s₆ u₆ => wp_unpR fun s₇ u₇ => wp_unpR fun s₈ u₈ => ?_
  have h₈ := (((h₄.tmp u₅).tmp u₆).tmp u₇).tmp u₈
  have w10 : ∀ j < 2, ∀ c < 2, qz s₈ (.lo .xmm10) (2 * c + j) = (F (2 * c + 1))[b + j]! := fun j hj c hc => by
    rw [u₈.other _ (by decide) _ (show 2 * c + j < 4 by omega_using [hj, hc]), u₇.other _ (by decide) _ (show 2 * c + j < 4 by omega_using [hj, hc]),
      u₆.val _ (show 2 * c + j < 4 by omega_using [hj, hc]), show (2 * c + j) / 2 = c by omega_using [hj], show (2 * c + j) % 2 = j by omega_using [hj],
      Bool.toNat_true]
    rcases (by omega_using [hj] : j = 0 ∨ j = 1) with rfl | rfl
    · rw [ite_eq_left rfl, u₅.other _ (by decide) _ (show 2 * c + 1 < 4 by omega_using [hc])]; exact v10 _ (by omega_using [hc])
    · rw [ite_eq_right (by decide), u₅.other _ (by decide) _ (show 2 * c + 1 < 4 by omega_using [hc])]; exact v11 _ (by omega_using [hc])
  have w14 : ∀ j < 2, ∀ c < 2, qz s₈ (.lo .xmm14) (2 * c + j) = (F (2 * c))[b + j]! := fun j hj c hc => by
    rw [u₈.other _ (by decide) _ (show 2 * c + j < 4 by omega_using [hj, hc]), u₇.other _ (by decide) _ (show 2 * c + j < 4 by omega_using [hj, hc]),
      u₆.other _ (by decide) _ (show 2 * c + j < 4 by omega_using [hj, hc]),
      u₅.val _ (show 2 * c + j < 4 by omega_using [hj, hc]), show (2 * c + j) / 2 = c by omega_using [hj], show (2 * c + j) % 2 = j by omega_using [hj],
      Bool.toNat_false]
    rcases (by omega_using [hj] : j = 0 ∨ j = 1) with rfl | rfl
    · rw [ite_eq_left rfl]; exact v10 _ (by omega_using [hc])
    · rw [ite_eq_right (by decide)]; exact v11 _ (by omega_using [hc])
  have w11 : ∀ j < 2, ∀ c < 2, qz s₈ (.lo .xmm11) (2 * c + j) = (F (2 * c + 1))[b + 2 + j]! := fun j hj c hc => by
    rw [u₈.val _ (show 2 * c + j < 4 by omega_using [hj, hc]), show (2 * c + j) / 2 = c by omega_using [hj], show (2 * c + j) % 2 = j by omega_using [hj],
      Bool.toNat_true]
    have hc' : 2 * c + 1 < 4 := by omega_using [hc]
    rcases (by omega_using [hj] : j = 0 ∨ j = 1) with rfl | rfl
    · rw [ite_eq_left rfl, u₇.other _ (by decide) _ hc', u₆.other _ (by decide) _ hc', u₅.other _ (by decide) _ hc']; exact v12 _ hc'
    · rw [ite_eq_right (by decide), u₇.other _ (by decide) _ hc', u₆.other _ (by decide) _ hc', u₅.other _ (by decide) _ hc']; exact v13 _ hc'
  have w15 : ∀ j < 2, ∀ c < 2, qz s₈ (.lo .xmm15) (2 * c + j) = (F (2 * c))[b + 2 + j]! := fun j hj c hc => by
    rw [u₈.other _ (by decide) _ (show 2 * c + j < 4 by omega_using [hj, hc]), u₇.val _ (show 2 * c + j < 4 by omega_using [hj, hc]),
      show (2 * c + j) / 2 = c by omega_using [hj], show (2 * c + j) % 2 = j by omega_using [hj], Bool.toNat_false]
    have hc' : 2 * c + 0 < 4 := by omega_using [hc]
    rcases (by omega_using [hj] : j = 0 ∨ j = 1) with rfl | rfl
    · rw [ite_eq_left rfl, u₆.other _ (by decide) _ hc', u₅.other _ (by decide) _ hc']; exact v12 _ hc'
    · rw [ite_eq_right (by decide), u₆.other _ (by decide) _ hc', u₅.other _ (by decide) _ hc']; exact v13 _ hc'
  have hb4 : b + 4 ≤ 21 := by omega_using [hg, hb]
  refine wp_haR (hi := false) fun s₉ u₉ => ?_
  refine outR_ok hp hn hw h15 (h₈.tmp u₉) (k := 0) (by decide) hb4 (fun j hj => ?_) fun t₁ k₁ z₁ => ?_
  · rw [u₉.val j hj]
    rcases VG.Proof.Sha3.X86_64.X4.cases4 hj with rfl | rfl | rfl | rfl
    · exact w10 0 (by decide) 0 (by decide)
    · exact w10 1 (by decide) 0 (by decide)
    · exact w11 0 (by decide) 0 (by decide)
    · exact w11 1 (by decide) 0 (by decide)
  refine wp_haR (hi := true) fun s₁₀ u₁₀ => ?_
  refine outR_ok hp hn hw h15 (k₁.tmp u₁₀) (k := 1) (by decide) hb4 (fun j hj => ?_) fun t₂ k₂ z₂ => ?_
  · have e : ∀ r, r ≠ .lo .xmm12 → ∀ k < 4, qz t₁ r k = qz s₈ r k := fun r hr k hk => (z₁ r k).trans (u₉.other r hr k hk)
    rw [u₁₀.val j hj]
    rcases VG.Proof.Sha3.X86_64.X4.cases4 hj with rfl | rfl | rfl | rfl
    · exact (e _ (by decide) _ (by decide)).trans (w14 0 (by decide) 1 (by decide))
    · exact (e _ (by decide) _ (by decide)).trans (w14 1 (by decide) 1 (by decide))
    · exact (e _ (by decide) _ (by decide)).trans (w15 0 (by decide) 1 (by decide))
    · exact (e _ (by decide) _ (by decide)).trans (w15 1 (by decide) 1 (by decide))
  refine wp_haR (hi := true) fun s₁₁ u₁₁ => ?_
  refine outR_ok hp hn hw h15 (k₂.tmp u₁₁) (k := 2) (by decide) hb4 (fun j hj => ?_) fun t₃ k₃ _ => wp_nil ⟨k₃.keep, k₃.regs, k₃.out.mono fun k hk i hi hc => ?_⟩
  · have e : ∀ r, r ≠ .lo .xmm12 → ∀ k < 4, qz t₂ r k = qz s₈ r k := fun r hr k hk =>
      (z₂ r k).trans ((u₁₀.other r hr k hk).trans ((z₁ r k).trans (u₉.other r hr k hk)))
    rw [u₁₁.val j hj]
    rcases VG.Proof.Sha3.X86_64.X4.cases4 hj with rfl | rfl | rfl | rfl
    · exact (e _ (by decide) _ (by decide)).trans (w10 0 (by decide) 1 (by decide))
    · exact (e _ (by decide) _ (by decide)).trans (w10 1 (by decide) 1 (by decide))
    · exact (e _ (by decide) _ (by decide)).trans (w11 0 (by decide) 1 (by decide))
    · exact (e _ (by decide) _ (by decide)).trans (w11 1 (by decide) 1 (by decide))
  · obtain ⟨hc₁, hc₂⟩ := hc
    omega_using [hc₁, hc₂, hb]

theorem lastR_ok {s : State} {k : Nat} (hk : k < 3) (h : EX σ n F s₀ (fun k' i => k' < 3 ∧ (i < 20 ∨ k' < k)) s) :
    WP isa (.block (lastR k)) s (EX σ n F s₀ fun k' i => k' < 3 ∧ (i < 20 ∨ k' < k + 1)) := by
  refine wp_permR (p := fun i => if i = 0 then k + 1 else 0) ((by decide : ∀ k < 3, ∀ i < 4, ((BitVec.ofNat 8 (k + 1)).extractLsb' (2 * i) 2).toNat = if i = 0 then k + 1 else 0) k hk) fun s₁ u₁ => ?_
  have h₁ := h.tmp u₁
  have ha : s₁.ea (at_ .r15 (504 * k + 160)) = ua (scr σ) (oBuf + 168 * n) 504 k 20 := by rw [ea_at, h₁.keep.gpr (by simp), h15, Offset.add_add]
  have hv : qz s₁ (.lo .xmm10) 0 = (F (k + 1))[20]! := (u₁.val 0 (by decide)).trans (h.regs 20 (by decide) (k + 1) (by omega_using [hk]))
  refine wp_qstR ha (by rw [h₁.keep.2.2, hw]; exact in_scr hp rfl (by simp only [oBuf]; omega_using [hn, hk])) (wp_nil ⟨⟨h₁.keep.1, h₁.keep.2.1, h₁.keep.2.2⟩,
    h₁.regs, (h₁.out.write (s' := { s₁ with mem := _ }) (by decide) (by simp only [oBuf]; omega_using [hn]) (Nat.lt_trans hk (by decide)) (i := 20) (n := 1) (by decide)
      (v := qz s₁ (.lo .xmm10) 0) rfl (fun j hj => ?_) (fun _ _ => rfl) rfl rfl).mono fun k' _ i hi hc => ?_⟩)
  · obtain rfl : j = 0 := by omega_using [hj]
    rw [Nat.mul_zero, add_ofNat_zero]
    exact (Mem.readW_writeW_self64 _ _ _).trans hv
  · obtain ⟨hc₁, hc₂⟩ := hc
    by_cases c : i < 20 ∨ k' < k
    · exact .inl ⟨hc₁, c⟩
    · exact .inr (by omega_using [hc₂, c, hi])

end

/-- `squeeze3`, to block `n`. -/
theorem squeeze3_ok {σ : State} (hp : PreW w16 σ) {Y : Spec.Sha3.State} {n : Nat} {M : Mem → Prop} (hM : ∀ m m', M m → Frame [lowR σ] m m' → M m')
    (hn : n < 3) {s : State} (h : RY w16 σ Y n M s) (h15 : s.gpr .r15 = at' σ (oBuf + 168 * n)) :
    WP isa squeeze3 s fun s' => RY w16 σ (keccakF Y) (n + 1) M s' ∧ Keep [.rax, .rdx] s s' := by
  refine WP.seq (WP.mono (rounds_ok (Same.refl s) h.regs) fun s₁ r => ?_)
  have k₁ : Keep [.rax, .rdx] s s₁ := ⟨fun g hg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg; exact r.st.rest g hg.1 hg.2, r.st.rd, r.st.wr⟩
  have hw : s₁.wr = σ.wr := k₁.2.2.trans h.env.wr
  have h15' : s₁.gpr .r15 = at' σ (oBuf + 168 * n) := by rw [k₁.gpr (by decide), h15]
  have r₁ : ∀ i < 25, ∀ k < 4, qz s₁ (lreg i) k = (R3 σ (n + 1) (keccakF Y) k)[i]! := fun i hi k hk => by
    rw [← R3_perm]; exact r.regs i hi k hk
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (fun g => EX σ n (R3 σ (n + 1) (keccakF Y)) s₁ fun k i => k < 3 ∧ i < 4 * g)
    (fun g t hg ht => rowR_ok hp hn hw h15' hg ht) 5 (Nat.le_refl _) s₁ ⟨Keep.refl _ _, r₁, fun _ _ => rfl, rfl, rfl, Frame.refl _ _,
      fun _ _ _ _ h => absurd h.2 (Nat.not_lt_zero _)⟩) fun s₂ e₂ => ?_
  refine WP.mono (wp_range_flatMap (M := isa) (fun k => EX σ n (R3 σ (n + 1) (keccakF Y)) s₁ fun k' i => k' < 3 ∧ (i < 20 ∨ k' < k))
    (fun g t hg ht => lastR_ok hp hn hw h15' hg ht) 3 (Nat.le_refl _) s₂ ⟨e₂.keep, e₂.regs, e₂.out.mono fun _ _ _ _ h =>
      ⟨h.1, h.2.resolve_right (Nat.not_lt_zero _)⟩⟩) fun s₃ e₃ => ?_
  have hsub : ∀ r ∈ unzipR (scr σ) (oBuf + 168 * n) 504 21, Region.Sub r (lowR σ) := fun r hr => by
    simp only [unzipR, List.mem_map, List.mem_range] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    exact Offset.sub_base _ (by simp only [oBuf, oSave]; omega_using [hk, hn])
  have k₃ : Keep [.rax, .rdx] s s₃ := (k₁.trans e₃.keep).mono (by simp)
  have f₃ : Frame [lowR σ] s.mem s₃.mem := by rw [← r.st.mem]; exact e₃.out.fr.sub fun r hr => ⟨_, List.mem_singleton_self _, hsub r hr⟩
  refine ⟨⟨EnvW.low (h.env.keep r.st.mem k₁ (by decide)) hsub e₃.out.fr e₃.keep.2.1 e₃.keep.2.2 fun r _ => e₃.keep.gpr (by simp),
    by rw [k₃.gpr (by decide), h.r14], e₃.regs, fun k hk p hp' => ?_, hM _ _ h.mem f₃⟩, k₃⟩
  have hk4 : k < 4 := Nat.lt_trans hk (by decide)
  by_cases c : 168 * n ≤ p
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le c
    have hj : j < 168 := by omega_using [hp']
    rw [show oBuf + 504 * k + (168 * n + j) = oBuf + 168 * n + (504 * k + j) by omega_using [],
      e₃.out.byte hk4 (q := j) hj ⟨hk, .inr hk⟩, Nat.mul_zero, Nat.zero_add, VG.Proof.Sha3.Seed34.xofByte_A0 (B_length σ k) hj]
    rfl
  · rw [e₃.out.old (by decide) (by simp only [oBuf]; omega_using [hn]) (by simp only [oBuf]; omega_using [hn, hk, hp']) (fun j hj => by omega_using [c, hk, hn, hj]),
      r.st.mem]
    exact h.buf k hk p (by omega_using [c])

/-! ### Storing them -/

/-- State 0 to the sponge's. -/
theorem hsaveR_ok {σ : State} (hp : PreW w16 σ) {Y : Spec.Sha3.State} {n : Nat} (hn : n ≤ 3) {M : Mem → Prop} {s : State} (h : RY w16 σ Y n M s) :
    WP isa (.block hsaveR) s fun s' => RY w16 σ Y n (HS σ Y) s' := by
  have hsv : ∀ I < 25, Region.Sub ⟨at' σ (oHS + 8 * I), 8⟩ ⟨hsA σ, 200⟩ := fun I hI => Offset.sub _ (by omega_using []) (by omega_using [hI])
  refine WP.mono (wp_range_flatMap (M := isa) (fun I t => Keep [] s t ∧ Regs4 false t (R3 σ n Y) ∧ Frame [⟨hsA σ, 200⟩] s.mem t.mem ∧
      ∀ i < I, t.mem.readW (at' σ (oHS + 8 * i)) 64 = Y[i]!) (fun I t hI ⟨kt, rt, ft, lt⟩ => ?_) 25 (Nat.le_refl _) s
    ⟨Keep.refl _ _, h.regs, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun t ⟨kt, rt, ft, lt⟩ => ?_
  · refine wp_ecopy (w := false) fun s₁ u₁ => ?_
    have hv : qz s₁ (.lo .xmm10) 0 = Y[I]! := (u₁.val 0 (by decide)).trans (rt I hI 0 (by decide))
    refine wp_qstR (a := at' σ (oHS + 8 * I)) (by rw [ea_at, u₁.gpr, kt.gpr (by simp), h.env.rbx])
      (by rw [u₁.wr, kt.2.2, h.env.wr]; exact in_scr hp rfl (by simp only [oHS]; omega_using [hI])) (wp_nil ?_)
    have hf : Frame [⟨at' σ (oHS + 8 * I), 8⟩] t.mem (s₁.mem.writeW (at' σ (oHS + 8 * I)) (qz s₁ (.lo .xmm10) 0)) := by
      rw [u₁.mem]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
    refine ⟨(kt.trans (rs' := []) ⟨fun _ _ => congrFun u₁.gpr _, u₁.rd, u₁.wr⟩).mono (by simp),
      fun i hi k hk => (u₁.other _ (lreg_tmp i hi _ (by decide)) k hk).trans (rt i hi k hk),
      ft.trans (hf.sub fun r hr => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr]; exact hsv I hI⟩), fun i hi => ?_⟩
    by_cases e : i = I
    · subst e; exact (Mem.readW_writeW_self64 _ _ _).trans hv
    · refine (hf.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)).trans (lt i (by omega_using [hi, e]))
      rw [List.mem_singleton.mp hr]
      exact Offset.disjoint _ (by omega_using [e]) (by simp only [oHS]; omega_using [hi, hI]) (by simp only [oHS]; omega_using [hI])
  · refine ⟨h.env.apart ft (fun r hr => ?_) (fun r hr => ?_) kt.2.1 kt.2.2 fun r _ => kt.gpr (by simp), by rw [kt.gpr (by simp), h.r14], rt, fun k hk p hp' => ?_,
      stateAt_of_lanes fun i hi => by rw [hsA, at', Offset.add_add]; exact lt i hi⟩
    · rw [List.mem_singleton.mp hr]
      exact Offset.disjoint _ (.inl (by simp only [oSave, oHS]; omega_using [])) (by simp only [oSave]; omega_using []) (by simp only [oHS]; omega_using [])
    · rw [List.mem_singleton.mp hr]; exact ⟨scrR σ, by simp, sub_scr (by simp only [oHS]; omega_using [])⟩
    · rw [ft (at' σ (oBuf + 504 * k + p)) fun r' hr' hc => (Offset.disjoint (scr σ) (d := oBuf + 504 * k + p) (n := 1) (e := oHS) (k := 200)
        (.inl (by simp only [oBuf, oHS]; omega_using [hk, hp', hn])) (by simp only [oBuf]; omega_using [hk, hp', hn]) (by simp only [oHS]; omega_using []))
          _ (Region.contains_self _ _) (by rw [← List.mem_singleton.mp hr']; exact hc)]
      exact h.buf k hk p hp'

/-- The four states back to memory, the sponge's the fourth. -/
theorem hstoreR_ok {σ : State} (hp : PreW w16 σ) {Y : Spec.Sha3.State} {n : Nat} {M : Mem → Prop} (hM : ∀ m m', M m → Frame [lowR σ] m m' → M m')
    {s : State} (h : RY w16 σ Y n M s) (hn : n ≤ 3) : WP isa (.block hstoreR) s fun s' => SqY w16 σ Y 0 n s' ∧ M s'.mem := by
  have hsub : Region.Sub ⟨scr σ, 800⟩ (lowR σ) := Region.sub_prefix (by simp only [oSave]; omega_using [])
  refine WP.mono (wp_range_flatMap (M := isa) (fun I t => Keep [] s t ∧ Regs4 false t (R3 σ n Y) ∧ Frame [⟨scr σ, 800⟩] s.mem t.mem ∧
      ∀ i < I, ∀ k < 4, t.mem.readW (la (scr σ) i k) 64 = (L3 σ n Y k)[i]!) (fun I t hI ⟨kt, rt, ft, lt⟩ => ?_) 25 (Nat.le_refl _) s
    ⟨Keep.refl _ _, h.regs, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun t ⟨kt, rt, ft, lt⟩ => ?_
  · refine wp_permR (p := fun i => (i + 1) % 4) (by decide) fun s₁ u₁ => ?_
    have hv : ∀ k < 4, qz s₁ (.lo .xmm10) k = (L3 σ n Y k)[I]! := fun k hk => by
      rw [u₁.val k hk, rt I hI _ (show (k + 1) % 4 < 4 by omega_using []), R3]
      by_cases e : k = 3
      · subst e; rw [ite_eq_left rfl, L3_three]
      · rw [show (k + 1) % 4 = k + 1 by omega_using [hk, e], ite_eq_right (Nat.succ_ne_zero k), L3_lt (by omega_using [hk, e])]; rfl
    refine wp_evst (a := at' σ (32 * I)) (by rw [ea_at, u₁.gpr, kt.gpr (by simp), h.env.rbx])
      (by rw [u₁.wr, kt.2.2, h.env.wr]; exact in_scr hp rfl (by omega_using [hI])) (wp_nil ?_)
    have hf : Frame [⟨at' σ (32 * I), 32⟩] t.mem (s₁.mem.writeW (at' σ (32 * I)) (s₁.vy (.lo .xmm10))) := by
      rw [u₁.mem]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
    refine ⟨(kt.trans (rs' := []) ⟨fun _ _ => congrFun u₁.gpr _, u₁.rd, u₁.wr⟩).mono (by simp),
      fun i hi k hk => (u₁.other _ (lreg_tmp i hi _ (by decide)) k hk).trans (rt i hi k hk),
      ft.trans (hf.sub fun r hr => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (by omega_using [hI])⟩), fun i hi k hk => ?_⟩
    by_cases e : i = I
    · subst e; rw [← VG.Proof.Sha3.X86_64.X4.la_eq]; exact (readW_evst _ _ _ _ hk).trans (hv k hk)
    · refine (hf.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)).trans (lt i (by omega_using [hi, e]) k hk)
      rw [List.mem_singleton.mp hr]
      exact Offset.disjoint _ (by omega_using [e, hk]) (by omega_using [hi, hI, hk]) (by omega_using [hI])
  · have hs' : ∀ r ∈ [(⟨scr σ, 800⟩ : Region)], Region.Sub r (lowR σ) := fun r hr => by rw [List.mem_singleton.mp hr]; exact hsub
    refine ⟨⟨EnvW.low h.env hs' ft kt.2.1 kt.2.2 fun r _ => kt.gpr (by simp), by rw [kt.gpr (by simp), h.r14], fun i hi k hk => ?_, fun k hk p hp' => ?_⟩,
      hM _ _ h.mem (ft.sub fun r hr => ⟨_, List.mem_singleton_self _, hs' r hr⟩)⟩
    · rw [Nat.zero_add]; exact lt i hi k hk
    · rw [buf_frame (by simpa using Offset.disjoint_base (scr σ) (k := 800) (d := oBuf) (n := 2016) (by simp only [oBuf]; omega_using []) (by simp only [oBuf]; omega_using []))
        ft (Nat.lt_trans hk (by decide)) (by omega_using [hp', hn])]
      exact h.buf k hk p hp'

/-! ### The loops -/

open VG.Proof.Sha3.X86_64 (wp_mov wp_addi wp_mov32i wp_subi) in
/-- `blocks_ok`, for a `P` that depends on the vector registers too. -/
theorem blocksR_ok {start step b n : Nat} {body : Prog isa} {P : Nat → State → Prop} {s : State}
    (hn : 0 < n) (hn' : n < 2 ^ 31) (hst : start < 2 ^ 31) (hsp : step < 2 ^ 31)
    (hP : ∀ i s s', P i s → s'.mem = s.mem → Keep [.r15, .r10] s s' → (∀ r k, qz s' r k = qz s r k) → P i s')
    (hbody : ∀ i t, b ≤ i → i < b + n → P i t →
      t.gpr .r15 = s.gpr .rbx + BitVec.ofNat 64 start + BitVec.ofNat 64 (step * (i - b)) →
      WP isa body t fun t' => P (i + 1) t' ∧ t'.gpr .r15 = t.gpr .r15 ∧ t'.gpr .r10 = t.gpr .r10)
    (h : P b s) : WP isa (blocks start step n body) s (P (b + n)) := by
  unfold blocks
  refine WP.seq (WP.mono (wp_scal (by rfl) (by rfl) (Q := fun t => (t.mem = s.mem ∧ Keep [.r15, .r10] s t) ∧
      t.gpr .r15 = s.gpr .rbx + BitVec.ofNat 64 start ∧ t.gpr .r10 = BitVec.ofNat 64 n)
    (wp_mov fun s₁ u₁ => wp_addi fun s₂ u₂ => wp_mov32i fun s₃ u₃ => wp_nil ⟨⟨u₃.mem.trans (u₂.mem.trans u₁.mem), fun r hr => ?_,
      u₃.rd.trans (u₂.rd.trans u₁.rd), u₃.wr.trans (u₂.wr.trans u₁.wr)⟩, ?_, ?_⟩)) fun s₃ ⟨⟨⟨m₃, k₃⟩, a₃, c₃⟩, z₃⟩ => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (u₃.other r hr.2).trans ((u₂.other r hr.1).trans (u₁.other r hr.1))
  · rw [u₃.other _ (by decide), u₂.gpr, u₁.gpr, sx_ofNat hst]
  · rw [u₃.gpr]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega_using [hn']
  refine WP.loop (M := isa) (BInv P (s.gpr .rbx + BitVec.ofNat 64 start) step b n) (fun m t ht => ?_) n s₃
    ⟨b, Nat.le_refl _, by omega_using [hn], by omega_using [], hP _ _ _ h m₃ k₃ z₃, by rw [a₃, Nat.sub_self, Nat.mul_zero, add_ofNat_zero],
      by rw [c₃, Nat.add_sub_cancel_left]⟩
  obtain ⟨i, hb, hi, rfl, hPi, hbp, h10⟩ := ht
  refine WP.seq (WP.mono (hbody i t hb hi hPi hbp) fun t₁ ⟨hP₁, bp₁, r₁⟩ => WP.mono (wp_scal (by rfl) (by rfl)
    (Q := fun t₃ => (t₃.mem = t₁.mem ∧ Keep [.r15, .r10] t₁ t₃) ∧ t₃.gpr .r15 = t₁.gpr .r15 + BitVec.ofNat 64 step ∧
      t₃.gpr .r10 = BitVec.ofNat 64 (b + n - i - 1) ∧ t₃.zf = some (BitVec.ofNat 64 (b + n - i - 1) == 0))
    (wp_addi fun t₂ u₂ => wp_subi fun t₃ u₃ z₃ => wp_nil ?_)) fun t₃ ⟨⟨⟨m₃, k₃⟩, a₃, c₃, z₃⟩, q₃⟩ => ?_)
  · have c₃ : t₂.gpr .r10 - (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 (b + n - i - 1) := by
      rw [u₂.other _ (by decide), r₁, h10, cnt_sub _ (by omega_using [hi])]
    refine ⟨⟨u₃.mem.trans u₂.mem, fun r hr => ?_, u₃.rd.trans u₂.rd, u₃.wr.trans u₂.wr⟩, ?_, by rw [u₃.gpr, c₃], by rw [z₃, c₃]⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact (u₃.other r hr.2).trans (u₂.other r hr.1)
    · rw [u₃.other _ (by decide), u₂.gpr, sx_ofNat hsp]
  have hP₃ : P (i + 1) t₃ := hP _ _ _ hP₁ m₃ k₃ q₃
  rw [eval_ne, z₃, cnt_zero (by omega_using [hi, hn', hb])]
  by_cases hl : b + n - i - 1 = 0
  · left
    refine ⟨by simp [hl], ?_⟩
    rw [show b + n = i + 1 by omega_using [hl, hi]]
    exact hP₃
  · right
    refine ⟨by simp [hl], b + n - (i + 1), by omega_using [hl, hi], i + 1, by omega_using [hb], by omega_using [hl, hi], rfl, hP₃, ?_, ?_⟩
    · rw [a₃, bp₁, hbp, BitVec.add_assoc (s.gpr .rbx + BitVec.ofNat 64 start), BitVec.ofNat_add_ofNat,
        show i + 1 - b = (i - b) + 1 by omega_using [hb], Nat.mul_succ]
    · rw [c₃, show b + n - i - 1 = b + n - (i + 1) by omega_using []]

open VG.Proof.Sha3.X86_64 (wp_mov wp_addi) in
/-- The three squeezes with the states in registers, the first `m` absorbing a block, whose sponge's state is stored back. -/
theorem squeezesR_ok {m : Nat} (hm : m ≤ 3) {σ : State} (hp : PreW w16 σ) {s : State} (h : SqInvW w16 σ 0 s) (hr : HR σ s.mem) :
    WP isa (squeezesR m) s fun s' => SqY w16 σ (iterF (3 - m) (hst σ m)) 0 3 s' ∧ HS σ (hst σ m) s'.mem := by
  have hMr : ∀ m m', HR σ m → Frame [lowR σ] m m' → HR σ m' := fun _ _ h f => h.low f
  have hMs : ∀ m₁ m₂, HS σ (hst σ m) m₁ → Frame [lowR σ] m₁ m₂ → HS σ (hst σ m) m₂ := fun _ _ h f => HS.stab σ _ h f fun r hr => by
    rw [List.mem_singleton.mp hr]; exact (low_hs σ).symm
  have er15 : ∀ {t : State} {i b : Nat}, EnvW w16 σ t → t.gpr .rbx + BitVec.ofNat 64 (oBuf + 168 * b) + BitVec.ofNat 64 (168 * i) = at' σ (oBuf + 168 * (b + i)) :=
    fun h => by rw [h.rbx, Offset.add_add, Nat.mul_add, Nat.add_assoc]
  unfold squeezesR
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (hloadR_ok hp h hr) fun s₁ h₁ => WP.mono (wp_scal (by rfl) (by rfl) (Q := fun t => (t.mem = s₁.mem ∧ Keep [.r8] s₁ t) ∧ t.gpr .r8 = hbA σ 0)
    (wp_mov fun s₂ u₂ => wp_addi fun s₃ u₃ => wp_nil ⟨⟨u₃.mem.trans u₂.mem, fun r hr => by
      rw [u₃.other r (by simpa using hr), u₂.other r (by simpa using hr)], u₃.rd.trans u₂.rd, u₃.wr.trans u₂.wr⟩, by
      rw [u₃.gpr, u₂.gpr, h₁.env.rbx, hbA, at', sx_ofNat (by simp only [oHB]; omega_using []), Nat.mul_zero, Nat.add_zero]⟩)) fun s₂ ⟨⟨⟨m₂, k₂⟩, e₂⟩, z₂⟩ => ?_
  have h₂ := h₁.scal m₂ k₂ (by decide) z₂
  have q₃ : WP isa (if m = 0 then .block [] else blocks oBuf 168 m (.seq (.block hxorR) squeeze3)) s₂ (RY w16 σ (hst σ m) m (HR σ)) := by
    by_cases h0 : m = 0
    · subst h0; rw [ite_eq_left rfl]; exact WP.block_nil h₂
    · rw [ite_eq_right h0]
      refine WP.mono (blocksR_ok (b := 0) (P := fun i t => RY w16 σ (hst σ i) i (HR σ) t ∧ t.gpr .r8 = hbA σ i) (Nat.pos_of_ne_zero h0) (by omega_using [hm])
        (by simp only [oBuf]; omega_using []) (by decide) (fun _ _ _ ⟨h', e'⟩ hm' hk hz => ⟨h'.scal hm' hk (by decide) hz, by rw [hk.gpr (by decide)]; exact e'⟩)
        (fun i t _ hi ⟨hi', ei⟩ hbp => ?_) ⟨h₂, e₂⟩) fun t ⟨ht, _⟩ => by rw [Nat.zero_add] at ht; exact ht
      have hi3 : i < 3 := by omega_using [hi, hm]
      refine WP.seq (WP.mono (hxorR_ok hp hi3 hi' ei) fun t₁ ⟨h₁, e₁, k₁⟩ => ?_)
      refine WP.mono (squeeze3_ok hp hMr hi3 h₁ ?_) fun t₂ ⟨h₃, k₃⟩ => ⟨⟨h₃, by rw [k₃.gpr (by decide), e₁]⟩,
        by rw [k₃.gpr (by decide), k₁.gpr (by decide)], by rw [k₃.gpr (by decide), k₁.gpr (by decide)]⟩
      rw [k₁.gpr (by decide), hbp]
      exact (er15 (b := 0) h₂.env).trans (by rw [Nat.zero_add, Nat.sub_zero])
  refine WP.seq (WP.mono q₃ fun s₃ h₃ => WP.seq (WP.mono (hsaveR_ok hp hm h₃) fun s₄ h₄ => ?_))
  have q₅ : WP isa (if m = 3 then .block [] else blocks (oBuf + 168 * m) 168 (3 - m) squeeze3) s₄ (RY w16 σ (iterF (3 - m) (hst σ m)) 3 (HS σ (hst σ m))) := by
    by_cases h3 : m = 3
    · subst h3; rw [ite_eq_left rfl]; exact WP.block_nil h₄
    · rw [ite_eq_right h3]
      refine WP.mono (blocksR_ok (b := m) (P := fun i t => RY w16 σ (iterF (i - m) (hst σ m)) i (HS σ (hst σ m)) t) (by omega_using [hm, h3]) (by omega_using [])
        (by simp only [oBuf]; omega_using [hm]) (by decide) (fun _ _ _ h' hm' hk hz => h'.scal hm' hk (by decide) hz)
        (fun i t hb hi hi' hbp => ?_) (by rw [Nat.sub_self]; exact h₄)) fun t ht => by rwa [Nat.add_sub_cancel' hm] at ht
      refine WP.mono (squeeze3_ok hp hMs (by omega_using [hi, hm]) hi' ?_) fun t₂ ⟨h₃, k₃⟩ => ⟨by
        rwa [show i + 1 - m = (i - m) + 1 by omega_using [hb], iterF_succ], k₃.gpr (by decide), k₃.gpr (by decide)⟩
      rw [hbp, er15 h₄.env, Nat.add_sub_cancel' hb]
  exact WP.seq (WP.mono q₅ fun s₅ h₅ => hstoreR_ok hp hMs h₅ (Nat.le_refl _))

end VG.Proof.MlKem.X86_64.SH
