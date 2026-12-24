module

public import VerifiedGarbage.Proof.MlKem.X86_64.S4Loop
public import VerifiedGarbage.Proof.MlKem.Accepted
import VerifiedGarbage.Proof.Framework.X86_64.Masked
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Words
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.WriteBytes

/-!
# ML-KEM on x86-64: `vg_mlkem16_sample_ntt4_vbmi2`, the groups with `vpcompressw`

Sixteen iterations of `SampleNTT`'s loop (`Sample4.cgrp`), or eight
(`Sample4.chalf`), add the candidates less than `q` of their chunks, in order,
up to 256 coefficients (`sampleAfter_take`): `vpcompressw` moves them to the
bottom of `zmm0` (`cacc_words`), and the stores write those that end by `a[256]`
(`cput_ok`).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64.S4

open VG.WriteBytes (writeW8_apply)

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Sample4
open VG.Spec.MlKem
open VG.Proof.MlKem (xofByte sampleAfter accN sampleAfter_take cand4)

/-! ## The mask's bits -/

theorem testBit_bsum (p : Nat → Bool) : ∀ n j, (bsum p n).testBit j = (decide (j < n) && p j)
  | 0, j => by simp [bsum]
  | n + 1, j => by
    have hlt := bsum_lt p n
    have e : bsum p (n + 1) = 2 ^ n * (p n).toNat + bsum p n := by rw [bsum, Nat.mul_comm, Nat.add_comm]
    rw [e, Nat.testBit_two_pow_mul_add _ hlt, testBit_bsum p n]
    by_cases h : j < n
    · rw [ite_eq_left h, decide_eq_true h, decide_eq_true (by omega_arith)]
    · rw [ite_eq_right h]
      by_cases h' : j = n
      · subst h'; rw [Nat.sub_self]; cases p j <;> simp
      · rw [decide_eq_false (by omega_arith), Bool.false_and, Nat.testBit_lt_two_pow]
        have : 2 ^ 1 ≤ 2 ^ (j - n) := Nat.pow_le_pow_right (by decide) (by omega_arith)
        cases p n <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega_arith

/-- The count of the bits below 32. -/
theorem countP_low {p f : Nat → Bool} (h : ∀ j < 64, f j = (decide (j < 32) && p j)) :
    (List.range 64).countP f = ((List.range 32).filter p).length := by
  rw [List.countP_eq_length_filter, show 64 = 32 + 32 from rfl, List.range_add, List.filter_append, List.length_append]
  have a : (List.range 32).filter f = (List.range 32).filter p := List.filter_congr fun j hj => by
    have := List.mem_range.mp hj
    rw [h j (by omega_arith), decide_eq_true this, Bool.true_and]
  have b : ((List.range 32).map (32 + ·)).filter f = [] := by
    rw [List.filter_eq_nil_iff]
    intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    have := List.mem_range.mp hi
    rw [h _ (by omega_arith), decide_eq_false (by omega_arith)]; simp
  rw [a, b, List.length_nil, Nat.add_zero]

/-! ## The stores -/

/-- The 512 bits of a register, as words. -/
theorem zmm_wordC (s : State) (r : XReg) {e : Nat} (he : e < 32) :
    (s.zmm r).extractLsb' (8 * (2 * e)) (8 * 2) = s.zword r e := by
  have := s.zmm_extract r (l := e / 8) (q := e % 8 / 2) (by omega_arith) (by omega_arith)
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have t := congrArg (·.getLsbD (16 * (e % 8 % 2) + i)) this
  simp only [dword, BitVec.getLsbD_extractLsb', show 16 * (e % 8 % 2) + i < 8 * 4 by omega_arith,
    decide_true, Bool.true_and] at t
  simp only [State.zword, word, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  rw [show 8 * (2 * e) + i = 8 * (16 * (e / 8) + 4 * (e % 8 / 2)) + (16 * (e % 8 % 2) + i) by omega_arith, t]
  exact congrArg _ (by omega_arith)

theorem foldl_bytes (g : Nat → Byte) (D : Addr) : ∀ (r : Nat) (m : Mem), r < 2 ^ 64 → ∀ j < r,
    (List.range r).foldl (fun m j => m.writeW (D + BitVec.ofNat 64 j) (g j)) m (D + BitVec.ofNat 64 j) = g j
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | r + 1, m, hr, j, hj => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, writeW8_apply]
    by_cases h : j = r
    · rw [h, ite_eq_left rfl]
    · rw [ite_eq_right (fun e => h (by
        have := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp e)
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega_arith)), foldl_bytes g D r m (by omega_arith) j (by omega_arith)]

/-- The coefficients `L ++ A`, up to 256, are stored after a store of `r` words
`V` at `a[|L|]`, which start with `A` and end by `a[256]`, if they are all of `A`
or end at `a[256]`. -/
theorem stored_put {m m' : Mem} {aP : Addr} {L A : List Zq} {r : Nat} (h : Stored true m aP L) (hL : L.length + r ≤ 256)
    (hf : Frame [⟨aP + BitVec.ofNat 64 (2 * L.length), 2 * r⟩] m m') {V : Nat → BitVec 16}
    (hb : ∀ i < r, m'.readW (aP + BitVec.ofNat 64 (2 * L.length) + BitVec.ofNat 64 (2 * i)) 16 = V i)
    (hV : ∀ i < A.length, (V i).toNat = (A.getD i 0).val) (hr : A.length ≤ r ∨ L.length + r = 256) :
    Stored true m' aP ((L ++ A).take 256) := by
  intro k hk
  rw [List.length_take, List.length_append] at hk
  have e : ((L ++ A).take 256).getD k 0 = (L ++ A).getD k 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show k < 256 by omega_arith, ite_true]
  rw [coeffAtW_eq, e]
  by_cases hkL : k < L.length
  · rw [show (L ++ A).getD k 0 = L.getD k 0 by simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hkL], ← h k hkL,
      coeffAtW_eq]
    refine congrArg _ (hf.readW (r := ⟨aP + BitVec.ofNat 64 (2 * k), 2⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide))
    rw [List.mem_singleton.mp hr]
    exact Offset.disjoint aP (.inl (by omega_arith)) (by omega_arith) (by omega_arith)
  · have := hb (k - L.length) (by omega_arith)
    rw [Offset.add_add, show 2 * L.length + 2 * (k - L.length) = 2 * k by omega_arith] at this
    show (m'.readW (aP + BitVec.ofNat 64 (2 * k)) 16).toNat = _
    rw [this, hV _ (by omega_arith)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt hkL)]

/-- The mask of `cmask`. -/
theorem cmask1_ok (s : State) {j : Nat} (h : s.gpr .rdi = BitVec.ofNat 64 j) (hj : 225 ≤ j) (hj' : j ≤ 256) :
    WP isa (.block [.mov32 .rcx (.imm 512), .alu .sub .rcx (.reg .rdi), .alu .sub .rcx (.reg .rdi), .mov32 .rdx (.imm 1),
      .shiftCl .shl .rdx, .alu .sub .rdx (.imm 1)]) s fun s' =>
      (s'.gpr .rdx = BitVec.ofNat 64 (2 ^ (512 - 2 * j) - 1) ∧ s'.mem = s.mem ∧ s'.syms = s.syms ∧
        ∀ x l, s'.zlane x l = s.zlane x l) ∧ Keep [.rcx, .rdx] s s' := by
  refine WP.keep _ ?_ (by decide)
  xrun [h, execShiftCl]
  refine ⟨?_, rfl, fun _ _ => rfl⟩
  have e : (BitVec.setWidth 64 (512 : BitVec 32) - BitVec.ofNat 64 j - BitVec.ofNat 64 j).toNat % 64 = 512 - 2 * j := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, show (BitVec.setWidth 64 (512 : BitVec 32)).toNat = 512 from rfl]
    omega_arith
  rw [e]
  have hp : 2 ^ (512 - 2 * j) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega_arith)
  have h1 : 1 ≤ 2 ^ (512 - 2 * j) := Nat.one_le_two_pow
  apply BitVec.eq_of_toNat_eq
  show (BitVec.setWidth 64 (1 : BitVec 32) <<< (512 - 2 * j) - 1#64).toNat = _
  rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    show (BitVec.setWidth 64 (1 : BitVec 32)).toNat = 1 from rfl, Nat.one_mul]
  generalize 2 ^ (512 - 2 * j) = p at hp h1
  omega_arith

/-- `cmovae`, of two registers. -/
theorem wp_cmovae {s : State} {d r : Reg} {c : Bool} {Q : State → Prop} (hc : s.cf = some c)
    (h : Q (if !c then s.setReg d (s.gpr r) else s)) : WP isa (.block [.cmov .ae d (.reg r)]) s Q :=
  WP.block_cons_iff.mpr ⟨_, show exec (.cmov .ae d (.reg r)) s = some (if !c then s.setReg d (s.gpr r) else s) by
    simp only [reduceExec, execCmov, readSrc, eval, hc, Option.bind_some, Option.map_some], WP.block_nil h⟩

/-- `j` advanced, but not past 256. -/
theorem cmask3_ok (s : State) {j n : Nat} (h : s.gpr .rdi = BitVec.ofNat 64 j) (hx : s.gpr .rax = BitVec.ofNat 64 n)
    (hj' : j ≤ 256) (hn : n ≤ 32) :
    WP isa (.block [.alu .add .rdi (.reg .rax), .mov32 .rcx (.imm 256), .alu .cmp .rdi (.reg .rcx),
      .cmov .ae .rdi (.reg .rcx)]) s fun s' =>
      (s'.gpr .rdi = BitVec.ofNat 64 (min 256 (j + n)) ∧ s'.mem = s.mem ∧ s'.syms = s.syms ∧
        ∀ x l, s'.zlane x l = s.zlane x l) ∧ Keep [.rcx, .rdi] s s' := by
  refine WP.keep _ ?_ (by decide)
  refine (WP.block_append_iff (M := isa) (l₁ := [.alu .add .rdi (.reg .rax), .mov32 .rcx (.imm 256), .alu .cmp .rdi (.reg .rcx)])
    (l₂ := [.cmov .ae .rdi (.reg .rcx)])).mpr (WP.mono (Q := fun s' : State => s'.cf = some (decide (j + n < 256)) ∧
      s'.gpr .rdi = BitVec.ofNat 64 (j + n) ∧ s'.gpr .rcx = BitVec.ofNat 64 256 ∧ s'.mem = s.mem ∧ s'.syms = s.syms ∧
        ∀ x l, s'.zlane x l = s.zlane x l) ?_ fun s' ⟨hc, hd, hr, hm, hy, hz⟩ => wp_cmovae hc ?_)
  · xrun [h, hx]
    refine ⟨?_, (BitVec.ofNat_add _ _).symm, rfl, fun _ _ => rfl⟩
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, show (BitVec.setWidth 64 (256 : BitVec 32)).toNat = 256 from rfl,
      Nat.mod_eq_of_lt (by omega_arith)]
  · by_cases hb : j + n < 256
    · rw [decide_eq_true hb, Nat.min_eq_right (by omega_arith)]
      exact ⟨hd, hm, hy, hz⟩
    · rw [decide_eq_false hb, Nat.min_eq_left (by omega_arith)]
      exact ⟨hr, hm, hy, hz⟩

/-- The mask `2 ^ n - 1` enables the first `n` bytes. -/
theorem bOn_lowC : ∀ n < 64, State.bOn (BitVec.ofNat 64 (2 ^ n - 1)) = List.range n := by decide +kernel

/-- What the two stores write. -/
structure PutS (D : Addr) (n : Nat) (s s' : State) : Prop where
  mem : ∃ m k, s' = { s with mem := m, kreg := k }
  fr : Frame [⟨D, 2 * n⟩] s.mem s'.mem
  out : ∀ i < n, s'.mem.readW (D + BitVec.ofNat 64 (2 * i)) 16 = s.zword .xmm0 i

theorem PutS.keep {D : Addr} {n : Nat} {s s' : State} (h : PutS D n s s') : Keep [] s s' := by
  obtain ⟨m, k, e⟩ := h.mem; subst e; exact ⟨fun _ _ => rfl, rfl, rfl⟩

theorem cstore_ok {s : State} {D : Addr} (hD : s.ea aJ16 = D) (hw : Covers [⟨D, 64⟩] s.wr) :
    WP isa (.block [.vmovdqu32Store aJ16 .xmm0]) s (PutS D 32 s) := by
  refine WP.block_cons_iff.mpr ⟨s.setMem (s.mem.writeW D (s.zmm .xmm0)), ?_, WP.block_nil ⟨⟨_, _, rfl⟩, ?_, fun i hi => ?_⟩⟩
  · simp only [exec, hD, State.store512_eq]
    exact ite_eq_left (hw _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩)
  · exact Frame.writeW (r := ⟨D, 2 * 32⟩) (Frame.refl _ _) (List.mem_singleton_self _) _ (Region.contains_self _ _)
  · show (s.mem.writeW D (s.zmm .xmm0)).readW (D + BitVec.ofNat 64 (2 * i)) (8 * 2) = _
    rw [readW_writeW_inside _ _ _ (by omega_arith) (by decide), zmm_wordC s .xmm0 hi]

theorem ckstore_ok {s : State} {D : Addr} {n : Nat} (hD : s.ea aJ16 = D) (hn : n < 32) (hx : s.gpr .rdx = BitVec.ofNat 64 (2 ^ (2 * n) - 1))
    (hw : Covers [⟨D, 2 * n⟩] s.wr) :
    WP isa (.block [.kStore8 aJ16 .rdx .xmm0]) s (PutS D n s) := by
  have hb := bOn_lowC (2 * n) (by omega_arith)
  have hj : ∀ j ∈ List.range (2 * n), (⟨D, 2 * n⟩ : Region).Contains (D + BitVec.ofNat 64 j) 1 := fun j h =>
    Offset.contains_base _ (List.mem_range.mp h) (by have := List.mem_range.mp h; omega_arith)
  refine WP.block_cons_iff.mpr ⟨{ s with mem := (List.range (2 * n)).foldl (fun m j => m.writeW (D + BitVec.ofNat 64 j) ((s.zmm .xmm0).extractLsb' (8 * j) 8)) s.mem }.setK .k1 (s.gpr .rdx), ?_, WP.block_nil ⟨⟨_, _, rfl⟩, ?_, fun i hi => ?_⟩⟩
  · simp only [exec, State.storeMasked512B, hD, hx, hb]
    rw [ite_eq_left (show ∀ j ∈ List.range (2 * n), InRegions s.wr (D + BitVec.ofNat 64 j) 1 from
      fun j h => hw _ _ ⟨_, List.mem_singleton_self _, hj j h⟩)]
    rfl
  · exact foldl_bwrites_frame (fun j => (s.zmm .xmm0).extractLsb' (8 * j) 8) (List.range (2 * n)) (fun j h => ⟨_, List.mem_singleton_self _, hj j h⟩) (Frame.refl _ _)
  · have hF := foldl_bytes (fun j => (s.zmm .xmm0).extractLsb' (8 * j) 8) D (2 * n) s.mem (by omega_arith)
    generalize (List.range (2 * n)).foldl _ s.mem = m at hF ⊢
    rw [← zmm_wordC s .xmm0 (e := i) (by omega_arith)]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    show (m.readW (D + BitVec.ofNat 64 (2 * i)) 16).getLsbD k = _
    have t := congrArg (·.getLsbD (k % 8)) (hF (2 * i + k / 8) (by omega_arith))
    simp only [BitVec.getLsbD_extractLsb', Nat.mod_lt k (show 0 < 8 by decide), decide_true, Bool.true_and] at t
    simp only [Mem.readW, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and, BitVec.getLsbD_extractLsb']
    rw [VG.X86_64.getLsbD_read _ _ (by omega_arith), Offset.add_add, t]
    exact congrArg _ (by omega_arith)

/-- After a store: the coefficients `L` are stored at `aP`, and only the registers `rs` changed. -/
structure PutC (aP : Addr) (L : List Zq) (rs : List Reg) (s s' : State) : Prop where
  stored : Stored true s'.mem aP L
  fr : Frame [cRegion true aP] s.mem s'.mem
  rdi : s'.gpr .rdi = BitVec.ofNat 64 L.length
  keep : Keep rs s s'
  syms : s'.syms = s.syms
  zl : ∀ x l, s'.zlane x l = s.zlane x l

theorem zword_of_zlane {s s' : State} (h : ∀ x l, s'.zlane x l = s.zlane x l) (x : XReg) (i : Nat) :
    s'.zword x i = s.zword x i := by
  simp only [State.zword, h]

/-- What both stores need: `A` in `zmm0`, its length in `rax`, to be put after `L`. -/
structure CPre (aP : Addr) (L A : List Zq) (s : State) : Prop where
  r15 : s.gpr .r15 = aP
  rdi : s.gpr .rdi = BitVec.ofNat 64 L.length
  rax : s.gpr .rax = BitVec.ofNat 64 A.length
  hL : L.length ≤ 256
  hA : A.length ≤ 32
  hv : ∀ i < A.length, (s.zword .xmm0 i).toNat = (A.getD i 0).val
  wr : Covers [⟨aP, 512⟩] s.wr
  stored : Stored true s.mem aP L

theorem CPre.keep {aP : Addr} {L A : List Zq} {rs : List Reg} {s s' : State} (h : CPre aP L A s) (hm : s'.mem = s.mem)
    (hk : Keep rs s s') (hr : .r15 ∉ rs ∧ .rdi ∉ rs ∧ .rax ∉ rs) (hz : ∀ x l, s'.zlane x l = s.zlane x l) : CPre aP L A s' :=
  ⟨by rw [hk.gpr hr.1, h.r15], by rw [hk.gpr hr.2.1, h.rdi], by rw [hk.gpr hr.2.2, h.rax], h.hL, h.hA,
    fun i hi => by rw [zword_of_zlane hz, h.hv i hi], by rw [hk.2.2]; exact h.wr, by rw [hm]; exact h.stored⟩

theorem CPre.ea {aP : Addr} {L A : List Zq} {s : State} (h : CPre aP L A s) : s.ea aJ16 = aP + BitVec.ofNat 64 (2 * L.length) := by
  have := h.hL
  rw [ea_aJ16, h.r15, h.rdi, ofNat64_toNat (by omega_arith)]

theorem CPre.cov {aP : Addr} {L A : List Zq} {s : State} (h : CPre aP L A s) {n : Nat} (hn : L.length + n ≤ 256) :
    Covers [⟨aP + BitVec.ofNat 64 (2 * L.length), 2 * n⟩] s.wr :=
  (Covers.of_sub fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact ⟨_, List.mem_singleton_self _, _, rfl, show 2 * L.length + 2 * n ≤ 512 by omega_arith⟩).trans h.wr

theorem CPre.put {aP : Addr} {L A : List Zq} {s s' : State} (h : CPre aP L A s) {n : Nat} (hn : L.length + n ≤ 256) (h32 : n ≤ 32)
    (hp : PutS (aP + BitVec.ofNat 64 (2 * L.length)) n s s') (hr : A.length ≤ n ∨ L.length + n = 256) :
    Stored true s'.mem aP ((L ++ A).take 256) ∧ Frame [cRegion true aP] s.mem s'.mem :=
  ⟨stored_put h.stored hn hp.fr hp.out h.hv hr, hp.fr.sub fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ (show 2 * L.length + 2 * n ≤ 512 by omega_arith)⟩⟩

theorem addDiAx_ok (s : State) :
    WP isa (.block [.alu .add .rdi (.reg .rax)]) s fun s' =>
      (s'.gpr .rdi = s.gpr .rdi + s.gpr .rax ∧ s'.mem = s.mem ∧ s'.syms = s.syms ∧ ∀ x l, s'.zlane x l = s.zlane x l) ∧
        Keep [.rdi] s s' := by
  refine WP.keep _ ?_ (by decide)
  xrun
  exact ⟨rfl, fun _ _ => rfl⟩

theorem cplain_ok {s : State} {aP : Addr} {L A : List Zq} (h : CPre aP L A s) (hl : L.length < 225) :
    WP isa (.block cplain) s (PutC aP ((L ++ A).take 256) [.rdi] s) := by
  have hA := h.hA
  refine (WP.block_append_iff (M := isa) (l₁ := [.vmovdqu32Store aJ16 .xmm0]) (l₂ := [.alu .add .rdi (.reg .rax)])).mpr
    (WP.mono (cstore_ok h.ea (h.cov (n := 32) (by omega_arith))) fun t ht => WP.mono (addDiAx_ok t) fun u ⟨⟨di, hm, sy, hz⟩, hk⟩ => ?_)
  have hp := h.put (n := 32) (by omega_arith) (by decide) ht (.inl hA)
  have k1 := ht.keep
  obtain ⟨m, _, rfl⟩ := ht.mem
  refine ⟨by rw [hm]; exact hp.1, by rw [hm]; exact hp.2, ?_, (k1.trans hk).mono (by simp), sy, hz⟩
  rw [di]
  show s.gpr .rdi + s.gpr .rax = _
  rw [h.rdi, h.rax, ← BitVec.ofNat_add, List.length_take, List.length_append, Nat.min_eq_right (by omega_arith)]

theorem cmask_ok {s : State} {aP : Addr} {L A : List Zq} (h : CPre aP L A s) (hl : 225 ≤ L.length) :
    WP isa (.block cmask) s (PutC aP ((L ++ A).take 256) [.rcx, .rdx, .rdi] s) := by
  have hA := h.hA
  have hL := h.hL
  refine (WP.block_append_iff (M := isa) (l₁ := [.mov32 .rcx (.imm 512), .alu .sub .rcx (.reg .rdi), .alu .sub .rcx (.reg .rdi), .mov32 .rdx (.imm 1),
      .shiftCl .shl .rdx, .alu .sub .rdx (.imm 1)]) (l₂ := [.kStore8 aJ16 .rdx .xmm0, .alu .add .rdi (.reg .rax),
      .mov32 .rcx (.imm 256), .alu .cmp .rdi (.reg .rcx), .cmov .ae .rdi (.reg .rcx)])).mpr
    (WP.mono (cmask1_ok s h.rdi hl hL) fun t ⟨⟨dx, m1, sy1, z1⟩, k1⟩ =>
      (WP.block_append_iff (M := isa) (l₁ := [.kStore8 aJ16 .rdx .xmm0]) (l₂ := [.alu .add .rdi (.reg .rax),
      .mov32 .rcx (.imm 256), .alu .cmp .rdi (.reg .rcx), .cmov .ae .rdi (.reg .rcx)])).mpr ?_)
  have h' : CPre aP L A t := h.keep m1 k1 (by decide) z1
  have e : 512 - 2 * L.length = 2 * (256 - L.length) := by omega_arith
  rw [e] at dx
  refine WP.mono (ckstore_ok h'.ea (n := 256 - L.length) (by omega_arith) dx (h'.cov (by omega_arith))) fun u hu => ?_
  have hp := h'.put (n := 256 - L.length) (by omega_arith) (by omega_arith) hu (.inr (by omega_arith))
  have k2 := hu.keep
  obtain ⟨m, _, rfl⟩ := hu.mem
  refine WP.mono (cmask3_ok _ (j := L.length) (n := A.length) h'.rdi h'.rax hL hA) fun v ⟨⟨di, m3, sy3, z3⟩, k3⟩ => ?_
  refine ⟨by rw [m3]; exact hp.1, by rw [m3, ← m1]; exact hp.2, ?_, ((k1.trans k2).trans k3).mono (by simp), sy3.trans sy1,
    fun x l => (z3 x l).trans (z1 x l)⟩
  rw [di, List.length_take, List.length_append]

/-- The two stores, and `j` moved past them. -/
theorem cput_ok {s : State} {aP : Addr} {L A : List Zq} (h : CPre aP L A s) :
    WP isa cput s fun s' => PutC aP ((L ++ A).take 256) [.rcx, .rdx, .rdi, .rsi] s s' ∧
      s'.gpr .rsi = s.gpr .rsi + BitVec.ofNat 64 48 := by
  have hL := h.hL
  refine WP.seq (WP.mono_syms (cmp225_ok s) fun s₁ ⟨hcf, hm, hg, hrd, hwr, _, hl⟩ sy => ?_)
  rw [h.rdi, ofNat64_toNat (by omega_arith)] at hcf
  have k0 : Keep [] s s₁ := ⟨fun _ _ => by rw [hg], hrd, hwr⟩
  have h₁ := h.keep hm k0 (by decide) hl
  refine WP.seq (WP.mono (Q := PutC aP ((L ++ A).take 256) [.rcx, .rdx, .rdi] s₁) (WP.ite _ hcf
    (fun hb => WP.mono (cplain_ok h₁ (of_decide_eq_true hb)) fun t p => { p with keep := p.keep.mono (by simp) })
    fun hb => cmask_ok h₁ (Nat.le_of_not_lt (of_decide_eq_false hb))) fun t p => ?_)
  refine WP.mono (add48_ok t) fun u ⟨⟨m6, si, z6, sy6⟩, k6⟩ => ⟨⟨by rw [m6]; exact p.stored, by rw [m6, ← hm]; exact p.fr,
    by rw [k6.gpr (by decide), p.rdi], ((k0.trans p.keep).trans k6).mono (by simp), (sy6.trans p.syms).trans sy,
    fun x l => (z6 x l).trans ((p.zl x l).trans (hl x l))⟩, ?_⟩
  rw [si, p.keep.gpr (by decide), hg]

/-! ## The compression -/

theorem zword_zupd {s s' : State} {d : XReg} {v : Nat → BitVec 128} (h : ZUpd s s' d v) {i : Nat} (hi : i < 32) :
    s'.zword d i = word (v (i / 8)) (i % 8) := by
  rw [State.zword, h.val _ (by omega_arith)]

/-- The words of `zmm0` whose bits of `rax` are 1 (the `j < 32` with `p j`), and how many they are. -/
theorem compr_ok {s : State} {p : Nat → Bool} (hm : ∀ j < 64, (s.gpr .rax).getLsbD j = (decide (j < 32) && p j)) :
    WP isa (.block compr) s fun s' => s'.gpr .rax = BitVec.ofNat 64 ((List.range 32).filter p).length ∧
      (∀ i < 32, s'.zword .xmm0 i = (((List.range 32).filter p).map (s.zword .xmm0)).getD i 0) ∧
      (∀ r, r ≠ .xmm0 → ∀ l < 4, s'.zlane r l = s.zlane r l) ∧ s'.mem = s.mem ∧ s'.syms = s.syms ∧ Keep [.rax] s s' := by
  have u := ZUpd.setZ s .xmm0 fun i => ofWords fun n => compressWord s (s.gpr .rax) .xmm0 (8 * i + n)
  refine WP.block_cons_iff.mpr ⟨_, rfl, WP.block_cons_iff.mpr ⟨_, rfl, WP.block_nil ?_⟩⟩
  generalize s.setZ .xmm0 _ _ _ _ = t at u ⊢
  refine ⟨?_, fun i hi => ?_, u.other, u.mem, u.syms, ?_, u.rd, u.wr⟩
  · show BitVec.ofNat 64 ((List.range 64).countP fun i => (t.gpr .rax).getLsbD i) = _
    rw [u.gpr, countP_low (p := p) (f := fun i => (s.gpr .rax).getLsbD i) hm]
  · show t.zword .xmm0 i = _
    rw [zword_zupd u hi, word_ofWords _ (Nat.mod_lt _ (by decide)), compressWord, Nat.div_add_mod,
      List.filter_congr (q := p) fun j hj => by
        have := List.mem_range.mp hj
        rw [hm j (by omega_arith), decide_eq_true this, Bool.true_and]]
  · intro r hr
    rw [← u.gpr]
    exact RegUpd.gpr_setReg_of_ne _ _ (by simpa using hr)

/-! ## A group -/

/-- The candidates `k < 32` of the chunks from byte `p` that are less than `q`, from `2 v` on. -/
def selC (out : Nat → Byte) (p v k : Nat) : Bool := decide (2 * v ≤ k) && decide (cand4 out p k < q)

theorem cand4_add (out : Nat → Byte) (p v k : Nat) : cand4 out p (2 * v + k) = cand4 out (p + 3 * v) k := by
  have e : 3 * ((2 * v + k) / 2) = 3 * v + 3 * (k / 2) := by omega_arith
  simp only [cand4, show (2 * v + k) % 2 = k % 2 by omega_arith, e, ← Nat.add_assoc]

/-- The candidates from `2 v` on are those of the chunks from `v` on. -/
theorem selC_accN (out : Nat → Byte) (p : Nat) {v : Nat} (hv : v ≤ 16) :
    (((List.range 32).filter (selC out p v)).map fun k => ofNat (cand4 out p k)) = accN out (p + 3 * v) (16 - v) := by
  have e1 : (List.range (2 * v)).filter (selC out p v) = [] := List.filter_eq_nil_iff.mpr fun k hk => by
    have := List.mem_range.mp hk
    rw [selC, decide_eq_false (by omega_arith), Bool.false_and]; simp
  have e2 : selC out p v ∘ (2 * v + ·) = fun k => decide (cand4 out (p + 3 * v) k < q) := funext fun k => by
    rw [Function.comp, selC, decide_eq_true (by omega_arith), Bool.true_and, cand4_add]
  rw [show (32 : Nat) = 2 * v + 2 * (16 - v) by omega_arith, List.range_add, List.filter_append, e1, List.nil_append,
    List.filter_map, List.map_map, e2, accN]
  exact List.map_congr_left fun k _ => by rw [Function.comp, cand4_add]

section
variable {σ : State} (hp : PreW true σ)
include hp

/-- Before a group whose first `v` iterations were already done: `rsi` is at
iteration `b + e`, and the coefficients are those of `b + e + v` iterations. -/
structure CS (σ s₀ : State) (K b e v : Nat) (s : State) : Prop where
  lb : LBW true σ s₀ K b s
  rsi : s.gpr .rsi = at' σ (oBuf + 504 * K) + BitVec.ofNat 64 (3 * e)
  rdi : s.gpr .rdi = BitVec.ofNat 64 (Lt σ K (b + (e + v))).length
  r15 : s.gpr .r15 = poly4W true (aP σ) K
  stored : Stored true s.mem (poly4W true (aP σ) K) (Lt σ K (b + (e + v)))
  zc : ZC s

/-- The candidates of the group in `zmm0`, and the mask of those less than `q`, from `2 u` on, in `rax`. -/
structure CM (σ s₀ : State) (K b e v u : Nat) (s : State) : Prop where
  cs : CS σ s₀ K b e v s
  rax : ∀ j < 64, (s.gpr .rax).getLsbD j = (decide (j < 32) && selC (xofByte (B σ K)) (3 * (b + e)) u j)
  z0 : ∀ j < 32, (s.zword .xmm0 j).toNat = cand4 (xofByte (B σ K)) (3 * (b + e)) j

omit hp in
theorem CS.keep {s₀ : State} {K b e v : Nat} {s s' : State} (h : CS σ s₀ K b e v s) (m : s'.mem = s.mem)
    {rs : List Reg} (k : Keep rs s s') (sy : s'.syms = s.syms) (hz : ZC s')
    (hrs : ∀ r ∈ [Reg.rbx, .r12, .r13, .rsp, .rbp, .r14, .r11], r ∉ rs := by decide)
    (hrs' : Reg.rsi ∉ rs ∧ Reg.rdi ∉ rs ∧ Reg.r15 ∉ rs := by decide) : CS σ s₀ K b e v s' :=
  ⟨h.lb.keep m k sy hrs, by rw [k.gpr hrs'.1]; exact h.rsi, by rw [k.gpr hrs'.2.1]; exact h.rdi,
    by rw [k.gpr hrs'.2.2]; exact h.r15, by rw [m]; exact h.stored, hz⟩

theorem cvec_ok {s₀ : State} {K b e v : Nat} (hK : K < 4) (he : e + 16 ≤ 168) (hbe : b + e + 16 ≤ 280) {s : State}
    (h : CS σ s₀ K b e v s) :
    WP isa (.block zcand) s fun s' => CM σ s₀ K b e v 0 s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  have hrsi : s.gpr .rsi = at' σ (oBuf + 504 * K + 3 * e) := by rw [h.rsi, at', at', Offset.add_add]
  have hin : InRegions (s.rd ++ s.wr) (s.gpr .rsi) 64 := by
    rw [hrsi]; exact in_scr' hp h.lb.env.rd h.lb.env.wr (by simp only [oBuf]; omega_arith)
  refine WP.mono (zcand_ok h.zc hin) fun s' ⟨ax, z0, zc, m, rd, wr, sy, g⟩ => ?_
  have k : Keep [.rax] s s' := ⟨fun r hr => g r (by simpa using hr), rd, wr⟩
  have hc : ∀ j < 32, candN (fun i => (byteZ (s.mem.readW (s.gpr .rsi) 512) i).toNat) j = cand4 (xofByte (B σ K)) (3 * (b + e)) j := by
    intro j hj
    rw [zcand_eq he hbe h.lb h.rsi hj, show 3 * (b + e) + 12 * (j / 8) = 3 * (b + e) + 3 * (4 * (j / 8)) by omega_arith,
      ← cand4_add]
    exact congrArg _ (by omega_arith)
  rw [← zmask_bsum] at ax
  refine ⟨⟨h.keep m k sy zc, fun j _ => ?_, fun j hj => ?_⟩, g _ (by decide)⟩
  · show (s'.gpr .rax).toNat.testBit j = _
    rw [ax, testBit_bsum]
    by_cases hj : j < 32
    · rw [hc j hj, selC, q_eq, decide_eq_true (show 2 * 0 ≤ j by omega_arith), Bool.true_and]
    · rw [decide_eq_false hj, Bool.false_and, Bool.false_and]
  · rw [State.zword, z0 _ (by omega_arith), zcandW_word _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod, hc j hj]

omit hp in
/-- The coefficients of the group in `zmm0`, at the bottom, and their count in `rax`. -/
structure CE (σ s₀ : State) (K b e v : Nat) (s : State) : Prop where
  lb : LBW true σ s₀ K b s
  rsi : s.gpr .rsi = at' σ (oBuf + 504 * K) + BitVec.ofNat 64 (3 * e)
  pre : CPre (poly4W true (aP σ) K) (Lt σ K (b + (e + v))) (accN (xofByte (B σ K)) (3 * (b + e) + 3 * v) (16 - v)) s
  zc : ZC s

theorem ccomp_ok {s₀ : State} {K b e v : Nat} (hK : K < 4) (hv : v ≤ 16) {s : State} (h : CM σ s₀ K b e v v s) :
    WP isa (.block compr) s fun s₁ => CE σ s₀ K b e v s₁ ∧ s₁.gpr .r10 = s.gpr .r10 := by
  have hL : (Lt σ K (b + (e + v))).length ≤ 256 := sampleAfter_length_le (a := []) (by simp) _ _
  have hA := selC_accN (xofByte (B σ K)) (3 * (b + e)) hv
  refine WP.mono (compr_ok h.rax) fun s₁ ⟨ax, z0, zo, m, sy, k⟩ => ?_
  have hlen : ((List.range 32).filter (selC (xofByte (B σ K)) (3 * (b + e)) v)).length ≤ 32 :=
    Nat.le_trans (List.length_filter_le _ _) (by simp)
  refine ⟨⟨h.cs.lb.keep m k sy, by rw [k.gpr (by decide), h.cs.rsi], ?_,
    h.cs.zc.same fun r hr l hl => zo r (by rintro rfl; revert hr; decide) l hl⟩, k.gpr (by decide)⟩
  refine ⟨by rw [k.gpr (by decide), h.cs.r15], by rw [k.gpr (by decide), h.cs.rdi], by rw [ax, ← hA, List.length_map], hL,
    by rw [← hA, List.length_map]; exact hlen, fun i hi => ?_, ?_, by rw [m]; exact h.cs.stored⟩
  · rw [← hA, List.length_map] at hi
    have hm := List.getElem_mem hi
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hm
    have h3 := List.mem_range.mp h1
    simp only [selC, Bool.and_eq_true, decide_eq_true_eq] at h2
    rw [z0 i (by omega_arith), ← hA]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    rw [h.z0 _ h3, val_ofNat, Nat.mod_eq_of_lt h2.2]
  · rw [k.2.2, h.cs.lb.env.wr, hp.wr]
    exact Covers.of_sub fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact ⟨aRW true σ, by simp, 512 * K, rfl, show 512 * K + 512 ≤ 2048 by omega_arith⟩

theorem cend_ok {s₀ : State} {K b e v : Nat} (hK : K < 4) (hv : v ≤ 16) {s : State} (h : CE σ s₀ K b e v s) :
    WP isa cput s fun s' => CS σ s₀ K b (e + 16) 0 s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  refine WP.mono (cput_ok h.pre) fun s₂ ⟨p, si⟩ => ?_
  have eL : (Lt σ K (b + (e + v)) ++ accN (xofByte (B σ K)) (3 * (b + e) + 3 * v) (16 - v)).take 256 = Lt σ K (b + (e + 16 + 0)) := by
    rw [show b + (e + 16 + 0) = b + (e + v) + (16 - v) by omega_arith, show 3 * (b + e) + 3 * v = 3 * (b + (e + v)) by omega_arith]
    exact (sampleAfter_take (a := []) (by simp) _ _ _).symm
  rw [eL] at p
  refine ⟨⟨h.lb.poly hp hK p.fr p.keep.2.1 p.keep.2.2 (fun r hr => p.keep.gpr ?_) p.syms, ?_, p.rdi,
    by rw [p.keep.gpr (by decide), h.pre.r15], p.stored, h.zc.same fun r hr l _ => p.zl r l⟩, p.keep.gpr (by decide)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [si, h.rsi, Offset.add_add]
    exact congrArg (fun x => at' σ (oBuf + 504 * K) + BitVec.ofNat 64 x) (by omega_arith)

omit hp in
theorem CS.lat {s₀ : State} {K b e v : Nat} {s : State} (h : CS σ s₀ K b e v s) (hv : v = 0) : LAtW true σ s₀ K b e s := by
  subst hv; exact ⟨h.lb, h.rsi, h.rdi, h.r15, h.stored⟩

omit hp in
theorem CS.of_lat {s₀ : State} {K b t : Nat} {s : State} (h : LAtW true σ s₀ K b t s) (hc : ZC s) : CS σ s₀ K b t 0 s :=
  ⟨h.lb, h.rsi, h.rdi, h.r15, h.stored, hc⟩

theorem cgrp_ok {s₀ : State} {K b e : Nat} (hK : K < 4) (he : e + 16 ≤ 168) (hbe : b + e + 16 ≤ 280) {s : State}
    (h : CS σ s₀ K b e 0 s) :
    WP isa cgrp s fun s' => CS σ s₀ K b (e + 16) 0 s' ∧ s'.gpr .r10 = s.gpr .r10 :=
  WP.seq ((WP.block_append_iff (M := isa) (l₁ := zcand) (l₂ := compr)).mpr (WP.mono (cvec_ok hp hK he hbe h) fun _ ⟨c, g⟩ =>
    WP.mono (ccomp_ok hp hK (by decide) c) fun _ ⟨w, g'⟩ => WP.mono (cend_ok hp hK (by decide) w) fun _ ⟨c', g''⟩ =>
      ⟨c', g''.trans (g'.trans g)⟩))

/-- `16 N` iterations. -/
theorem cloop_ok {s₀ : State} {K b N : Nat} (hK : K < 4) (hN : 0 < N) (hN' : 16 * N ≤ 168) (hbN : b + 16 * N ≤ 280) {s : State}
    (h : CS σ s₀ K b 0 0 s) (h10 : s.gpr .r10 = BitVec.ofNat 64 N) :
    WP isa (.loop cbody .ne) s (CS σ s₀ K b (16 * N) 0) := by
  refine wp_countdown (cnt := .r10) (N := N) (by omega_arith) hN (fun i s => CS σ s₀ K b (16 * i) 0 s)
    (fun i hi s hs _ => ?_) (fun _ h => h) h h10
  unfold cbody
  refine WP.seq (WP.mono (cgrp_ok hp hK (by omega_arith) (by omega_arith) hs) fun s₂ ⟨h₂, g₂⟩ =>
      WP.mono_syms (sub10Z_ok s₂) fun s₃ ⟨⟨hm, h10', hz, hl, zl⟩, k⟩ sy => ?_)
  rw [show 16 * i + 16 = 16 * (i + 1) by omega_arith] at h₂
  exact ⟨h₂.keep hm k sy (h₂.zc.same fun r _ j _ => zl r j), by rw [h10', g₂], by rw [hz, g₂]⟩

omit hp in
theorem subSi24_ok (s : State) :
    WP isa (.block [.alu .sub .rsi (.imm 24)]) s fun s' => (s'.mem = s.mem ∧
      s'.gpr .rsi = s.gpr .rsi - BitVec.ofNat 64 24 ∧ (∀ x i, s'.zlane x i = s.zlane x i) ∧ s'.syms = s.syms) ∧
        Keep [.rsi] s s' := by
  refine WP.keep _ ?_ (by decide)
  xrun [show BitVec.signExtend 64 (24 : BitVec 32) = BitVec.ofNat 64 24 by decide]
  exact ⟨fun _ _ => rfl, rfl⟩

omit hp in
theorem andHi_ok (s : State) :
    WP isa (.block [.alu32 .and .rax (.imm 0xffff0000)]) s fun s' => (s'.mem = s.mem ∧
      s'.gpr .rax = ((s.gpr .rax).setWidth 32 &&& 0xffff0000#32).setWidth 64 ∧ (∀ x i, s'.zlane x i = s.zlane x i) ∧ s'.syms = s.syms) ∧
        Keep [.rax] s s' := by
  refine WP.keep _ ?_ (by decide)
  xrun
  exact ⟨rfl, fun _ _ => rfl, rfl⟩

omit hp in
theorem CS.sub24 {s₀ : State} {K b e : Nat} {s : State} (h : CS σ s₀ K b (e + 8) 0 s) :
    WP isa (.block [.alu .sub .rsi (.imm 24)]) s fun s' => CS σ s₀ K b e 8 s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  refine WP.mono (subSi24_ok s) fun s' ⟨⟨m, si, zl, sy⟩, k⟩ => ?_
  refine ⟨⟨h.lb.keep m k sy (by decide), ?_, by rw [k.gpr (by decide)]; exact h.rdi, by rw [k.gpr (by decide)]; exact h.r15,
    by rw [m]; exact h.stored, h.zc.same fun r _ j _ => zl r j⟩, k.gpr (by decide)⟩
  rw [si, h.rsi, show 3 * (e + 8) = 3 * e + 24 by omega_arith, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]

omit hp in
theorem CM.and {s₀ : State} {K b e v : Nat} {s : State} (h : CM σ s₀ K b e v 0 s) :
    WP isa (.block [.alu32 .and .rax (.imm 0xffff0000)]) s fun s' => CM σ s₀ K b e v 8 s' ∧ s'.gpr .r10 = s.gpr .r10 := by
  refine WP.mono (andHi_ok s) fun s' ⟨⟨m, ax, zl, sy⟩, k⟩ => ?_
  refine ⟨⟨h.cs.keep m k sy (h.cs.zc.same fun r _ j _ => zl r j), fun j hj => ?_, fun j hj => by rw [zword_of_zlane zl, h.z0 j hj]⟩,
    k.gpr (by decide)⟩
  have hb : ∀ j < 32, (0xffff0000#32).getLsbD j = decide (2 * 8 ≤ j) := by decide
  rw [ax, BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and, BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
  by_cases h32 : j < 32
  · rw [h.rax j hj, hb j h32, selC, selC, decide_eq_true h32, decide_eq_true (show 2 * 0 ≤ j by omega_arith)]
    simp only [Bool.true_and]; exact Bool.and_comm _ _
  · rw [decide_eq_false h32]; simp only [Bool.false_and]

/-- The vector part of the last eight iterations. -/
theorem cpre_half {s₀ : State} {K b e : Nat} {c : BitVec 64} (hK : K < 4) (he : e + 16 ≤ 168) (hbe : b + e + 16 ≤ 280) {s : State}
    (h : CS σ s₀ K b (e + 8) 0 s) (hc : s.gpr .r10 = c) :
    WP isa (.block (([.alu .sub .rsi (.imm 24)] : List Instr) ++ zcand ++ ([.alu32 .and .rax (.imm 0xffff0000)] : List Instr))) s fun s' =>
      CM σ s₀ K b e 8 8 s' ∧ s'.gpr .r10 = c := by
  refine (WP.block_append_iff (M := isa) (l₂ := [.alu32 .and .rax (.imm 0xffff0000)])).mpr
    ((WP.block_append_iff (M := isa) (l₁ := [.alu .sub .rsi (.imm 24)]) (l₂ := zcand)).mpr ?_)
  exact WP.mono h.sub24 fun _ ⟨h₁, g₁⟩ => WP.mono (cvec_ok hp hK he hbe h₁) fun _ ⟨h₂, g₂⟩ =>
    WP.mono h₂.and fun _ ⟨h₃, g₃⟩ => ⟨h₃, by rw [g₃, g₂, g₁, hc]⟩

/-- The last eight iterations of the 168. -/
theorem chalf_ok {s₀ : State} {K b e : Nat} (hK : K < 4) (he : e + 16 ≤ 168) (hbe : b + e + 16 ≤ 280) {s : State}
    (h : CS σ s₀ K b (e + 8) 0 s) :
    WP isa chalf s (CS σ s₀ K b (e + 16) 0) := by
  refine WP.seq ((WP.block_append_iff (M := isa) (l₂ := compr)).mpr ?_)
  exact WP.mono (cpre_half hp hK he hbe h rfl) fun _ ⟨h₃, _⟩ => WP.mono (ccomp_ok hp hK (by decide) h₃) fun _ ⟨w, _⟩ => WP.mono (cend_ok hp hK (by decide) w) fun _ h => h.1

/-- The setup of the first 168 iterations. -/
theorem setupC_ok {K : Nat} (hK : K < 4) {s : State} (h : LBW true σ s K 0 s) :
    WP isa (.block (setup K true 10 ++ zcstLoad)) s fun s' => CS σ s K 0 0 0 s' ∧ s'.gpr .r10 = BitVec.ofNat 64 10 := by
  rw [WP.block_append_iff]
  exact WP.mono (setupN_ok hp hK (by decide) h) fun s₁ ⟨l₁, h10⟩ =>
    WP.mono (zcst_ok l₁) fun s' ⟨h', c', h10'⟩ => ⟨.of_lat h' c', by rw [h10', h10]⟩

/-- The setup of the 112 more iterations. -/
theorem contSetupC_ok {K : Nat} (hK : K < 4) {s : State} (h : LBW true σ s K 168 s)
    (hj : s.mem.readW (at' σ (oCnt + 8 * K)) 64 = BitVec.ofNat 64 (Lt σ K 168).length)
    (hst : Stored true s.mem (poly4W true (aP σ) K) (Lt σ K 168)) :
    WP isa (.block (contSetup K true 7 ++ zcstLoad)) s fun s' => CS σ s K 168 0 0 s' ∧ s'.gpr .r10 = BitVec.ofNat 64 7 := by
  rw [WP.block_append_iff]
  exact WP.mono (contSetupN_ok hp hK (by decide) h hj hst) fun s₁ ⟨l₁, h10⟩ =>
    WP.mono (zcst_ok l₁) fun s' ⟨h', c', h10'⟩ => ⟨.of_lat h' c', by rw [h10', h10]⟩

end

/-- The first 168 iterations on seed `K`, then `c`. -/
theorem run1C_ok {w16 : Bool} {σ : State} (hp : PreW w16 σ) (hw : w16 = true) {K : Nat} (hK : K < 4) {s : State}
    (h : LBW w16 σ s K 0 s) {c : Prog isa} {Q : State → Prop} (k : ∀ s', LAtW w16 σ s K 0 168 s' → WP isa c s' Q) :
    WP isa (.seq (.block (setup K w16 10 ++ zcstLoad)) (.seq (.loop cbody .ne) (.seq chalf c))) s Q := by
  subst hw
  exact WP.seq (WP.mono (setupC_ok hp hK h) fun s₁ ⟨h₁, h10⟩ =>
    WP.seq (WP.mono (cloop_ok hp hK (N := 10) (by decide) (by decide) (by decide) h₁ h10) fun _ h₂ =>
      WP.seq (WP.mono (chalf_ok hp hK (e := 152) (by decide) (by decide) h₂) fun s' h₃ => k s' (h₃.lat rfl))))

/-! ## Eight iterations with AVX2 and stores past the polynomial -/

section
variable {σ : State} (hp : PreW true σ)
include hp

omit hp in
/-- The end of `obody`'s stores is before that of the four polynomials. -/
theorem ofit {K : Nat} (hK : K < 3) : 512 * K + 2 * 257 + 30 ≤ 2048 := by omega_arith

omit hp in
/-- `j` cut to 256. -/
theorem capJ_ok (s : State) {j : Nat} (h : s.gpr .rdi = BitVec.ofNat 64 j) (h9 : s.gpr .r9 = BitVec.ofNat 64 256)
    (hj : j < 2 ^ 32) :
    WP isa (.block capJ) s fun s' => (s'.gpr .rdi = BitVec.ofNat 64 (min 256 j) ∧ s'.mem = s.mem ∧ s'.syms = s.syms ∧
      ∀ x l, s'.lane x l = s.lane x l) ∧ Keep [.rdi] s s' := by
  refine WP.keep _ ?_ (by decide)
  refine (WP.block_append_iff (M := isa) (l₁ := [.alu .cmp .rdi (.reg .r9)])
    (l₂ := [.cmov .ae .rdi (.reg .r9)])).mpr (WP.mono (Q := fun s' : State => s'.cf = some (decide (j < 256)) ∧
      s'.gpr .rdi = BitVec.ofNat 64 j ∧ s'.gpr .r9 = BitVec.ofNat 64 256 ∧ s'.mem = s.mem ∧ s'.syms = s.syms ∧
        ∀ x l, s'.lane x l = s.lane x l) ?_ fun s' ⟨hc, hd, hr, hm, hy, hz⟩ => wp_cmovae hc ?_)
  · xrun [h, h9]
    refine ⟨?_, rfl, fun _ _ => rfl⟩
    rw [show (256#64).toNat = 256 from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith)]
  · by_cases hb : j < 256
    · rw [decide_eq_true hb, Nat.min_eq_right (by omega_arith)]
      exact ⟨hd, hm, hy, hz⟩
    · rw [decide_eq_false hb, Nat.min_eq_left (by omega_arith)]
      exact ⟨hr, hm, hy, hz⟩

/-- At iteration `t` of the loop on seed `K` with `obody`, from a state `s₁`. -/
structure LOW (σ s₁ : State) (K t : Nat) (s : State) : Prop where
  lat : LAtW true σ s₁ K 0 t s
  vc : VC s
  r9 : s.gpr .r9 = BitVec.ofNat 64 256

omit hp in
/-- Eight iterations cut the coefficients to 256. -/
theorem Lo_take (σ : State) (K t : Nat) : (Lo σ K 0 t).take 256 = Lt σ K (0 + (t + 8)) := by
  rw [← Nat.add_assoc, Lo, List.append_assoc]
  exact ((sampleAfter_take (a := []) (by simp) _ (0 + t) 8).trans
    (congrArg (fun A => (sampleAfter [] (xofByte (B σ K)) (0 + t) ++ A).take 256) (accN_add _ _ 4 4))).symm

/-- The end of eight iterations: `j` cut to 256. -/
theorem ocap_ok {s₀ s₁ : State} {K t : Nat} (hK : K < 3) {s s' : State} (u : UpS true σ s₀ K s₁)
    (h : LAtW true σ s₁ K 0 t s) (v : VOW σ K 0 t s s') (h9 : s'.gpr .r9 = BitVec.ofNat 64 256) :
    WP isa (.block capJ) s' fun s'' => UpS true σ s₀ K s' ∧ LOW σ s' K (t + 8) s'' ∧ s''.gpr .r10 = s'.gpr .r10 := by
  have hl : (Lt σ K (0 + t)).length ≤ 256 := sampleAfter_length_le (a := []) (by simp) _ (0 + t)
  have hL := Lo_length σ K 0 t
  have hf : Frame [upR true σ K] s.mem s'.mem := v.fr.sub fun r hr => ⟨_, List.mem_singleton_self _, by
    rw [List.mem_singleton.mp hr]; exact Region.sub_prefix (by simp only [pBytes, ↓reduceIte]; omega_arith)⟩
  have hg : ∀ r ∈ [Reg.rbx, .r12, .r13, .rsp, .rbp, .r14, .r11], s'.gpr r = s.gpr r := fun r hr => v.gpr r
    (by rintro rfl; simp at hr) (by rintro rfl; simp at hr) (by rintro rfl; simp at hr) (by rintro rfl; simp at hr)
  have lb := h.lb.up hp (by omega_arith) hf v.rd v.wr hg v.syms
  refine WP.mono (capJ_ok s' v.rdi h9 (by omega_arith)) fun s'' ⟨⟨hd, hm, sy, hz⟩, k⟩ => ?_
  refine ⟨⟨by rw [hg .r14 (by simp), h.lb.r14, u.r14], (u.lb (by omega_arith) h.lb).trans hf⟩,
    ⟨⟨lb.keep hm k sy, by rw [k.gpr (by decide), v.rsi], ?_, ?_, ?_⟩, v.vc.same hz, by rw [k.gpr (by decide), h9]⟩,
    k.gpr (by decide)⟩
  · rw [hd, ← Lo_take, List.length_take]
  · rw [k.gpr (by decide), v.gpr _ (by decide) (by decide) (by decide) (by decide), h.r15]
  · rw [hm, ← Lo_take]
    intro i hi
    rw [List.length_take] at hi
    rw [v.stored i (by omega_arith)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show i < 256 by omega_arith, ↓reduceIte]

/-- `21` iterations of `obody`. -/
theorem oloop_ok {s₀ s₁ : State} {K : Nat} (hK : K < 3) {s : State} (u : UpS true σ s₀ K s₁) (h : LOW σ s₁ K 0 s)
    (h10 : s.gpr .r10 = BitVec.ofNat 64 21) :
    WP isa (.loop obody .ne) s fun s' => ∃ s₂, UpS true σ s₀ K s₂ ∧ LAtW true σ s₂ K 0 168 s' := by
  refine wp_countdown (cnt := .r10) (N := 21) (by decide) (by decide)
    (fun i s => ∃ s₂, UpS true σ s₀ K s₂ ∧ LOW σ s₂ K (8 * i) s) (fun i hi s ⟨s₂, u, h⟩ _ => ?_)
    (fun _ ⟨s₂, u, h⟩ => ⟨s₂, u, h.lat⟩) ⟨s₁, u, h⟩ h10
  have hl : (Lt σ K (0 + 8 * i)).length ≤ 256 := sampleAfter_length_le (a := []) (by simp) _ (0 + 8 * i)
  have ht : 8 * i + 8 ≤ 168 := by omega_arith
  refine WP.seq (WP.mono (WP.gpr (vec1_ok hp (by omega_arith) ht h.lat h.vc (lim := 257) (by omega_arith)) (r := .r9) (by decide))
    fun s₃ ⟨⟨h₃, d₃⟩, n₃⟩ => WP.seq ?_)
  rw [show vput = vputA ++ vputB from rfl, WP.block_append_iff]
  refine WP.mono (WP.gpr (vec2a_ok hp rfl (ofit hK) h₃) (r := .r9) (by decide)) fun s₄ ⟨⟨h₄, d₄⟩, n₄⟩ =>
    WP.mono (WP.gpr (WP.gpr (vec2v_ok hp rfl (ofit hK) ht (by omega_arith) h₄) (r := .r9) (by decide)) (r := .r10) (by decide))
      fun s₅ ⟨⟨⟨s, hs, _, v⟩, n₅⟩, d₅⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (ocap_ok hp hK u hs v (by rw [n₅, n₄, n₃, h.r9])) fun s₆ ⟨u₆, h₆, d₆⟩ =>
    WP.mono_syms (sub10_ok s₆) fun s₇ ⟨⟨hm, d₇, hz, hv⟩, k⟩ sy => ?_
  have e : s₆.gpr .r10 = _ := d₆.trans (d₅.trans (d₄.trans d₃))
  exact ⟨⟨s₅, u₆, h₆.lat.same' hm k sy, h₆.vc.same hv, by rw [k.gpr (by decide), h₆.r9]⟩, by rw [d₇, e], by rw [hz, e]⟩

/-- The setup of the loop with `obody`. -/
theorem setupO_ok {K : Nat} (hK : K < 4) {s : State} (h : LBW true σ s K 0 s) :
    WP isa (.block ((setup K true ++ cstLoad) ++ ([.mov32 .r9 (.imm 256)] : List Instr))) s fun s' =>
      LOW σ s K 0 s' ∧ s'.gpr .r10 = BitVec.ofNat 64 21 := by
  rw [WP.block_append_iff]
  refine WP.mono (setup_ok hp hK h) fun s₁ ⟨h₁, h10⟩ => WP.mono_syms (WP.keep [.r9] (Q := fun s' => s'.mem = s₁.mem ∧
      s'.gpr .r9 = BitVec.ofNat 64 256 ∧ ∀ x l, s'.lane x l = s₁.lane x l)
    (by xrun; exact fun _ _ => rfl) (by decide)) fun s' ⟨⟨hm, h9, hl⟩, k⟩ sy => ?_
  exact ⟨⟨h₁.lat.same' hm k sy, (h₁.vc rfl (by simp [sampleAfter])).same hl, h9⟩, by rw [k.gpr (by decide), h10]⟩

end

/-- The first 168 iterations on seed `K` with `obody`, then `c`. -/
theorem run1O_ok {w16 : Bool} {σ : State} (hp : PreW w16 σ) (hw : w16 = true) {K : Nat} (hK : K < 3) {s : State}
    (h : LBW w16 σ s K 0 s) {c : Prog isa} {Q : State → Prop}
    (k : ∀ s₁ s', UpS w16 σ s K s₁ → LAtW w16 σ s₁ K 0 168 s' → WP isa c s' Q) :
    WP isa (.seq (.block ((setup K w16 ++ cstLoad) ++ ([.mov32 .r9 (.imm 256)] : List Instr))) (.seq (.loop obody .ne) c)) s Q := by
  subst hw
  exact WP.seq (WP.mono (setupO_ok hp (by omega_arith) h) fun _ ⟨h₁, h10⟩ =>
    WP.seq (WP.mono (oloop_ok hp hK (UpS.refl σ s K) h₁ h10) fun s' ⟨s₂, u, h₂⟩ => k s₂ s' u h₂))

/-- 112 more iterations on seed `K`, then `c`. -/
theorem run2C_ok {w16 : Bool} {σ : State} (hp : PreW w16 σ) (hw : w16 = true) {K : Nat} (hK : K < 4) {s : State}
    (h : LBW w16 σ s K 168 s) (hj : s.mem.readW (at' σ (oCnt + 8 * K)) 64 = BitVec.ofNat 64 (Lt σ K 168).length)
    (hst : Stored w16 s.mem (poly4W w16 (aP σ) K) (Lt σ K 168)) {c : Prog isa} {Q : State → Prop}
    (k : ∀ s', LAtW w16 σ s K 168 112 s' → WP isa c s' Q) :
    WP isa (.seq (.block (contSetup K w16 7 ++ zcstLoad)) (.seq (.loop cbody .ne) c)) s Q := by
  subst hw
  exact WP.seq (WP.mono (contSetupC_ok hp hK h hj hst) fun s₁ ⟨h₁, h10⟩ =>
    WP.seq (WP.mono (cloop_ok hp hK (N := 7) (by decide) (by decide) (by decide) h₁ h10) fun s' h₂ => k s' (h₂.lat rfl)))

end VG.Proof.MlKem.X86_64.S4
