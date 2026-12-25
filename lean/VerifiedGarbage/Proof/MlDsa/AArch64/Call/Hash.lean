module

import VerifiedGarbage.Proof.MlKem.KPke
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Base
public import VerifiedGarbage.Proof.MlKem.AArch64.HashProof
import VerifiedGarbage.Proof.Framework.Contract

/-!
# ML-DSA on AArch64: `H`, SHAKE256

`hashWith c .x26 0 200 136 0x1f ins [out]` (ML-KEM's `hash` on AArch64,
`Proof/MlKem/AArch64/HashProof.lean`, with the Keccak state and its working
space at the start of `scratch`): if the pieces are in the layout (a check
evaluated on the pointers, `hashChk`), it writes `H` of the concatenation of
the input pieces to the output piece, and changes nothing else but the Keccak
state and working space and the 64 bytes of stack below the stack pointer
(`shake_ok`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64

variable {keccak : VG.Proof.Sha3.AArch64.Permutation}

open VG VG.AArch64
open VG.Impl.MlDsa.AArch64.Call (Ptr sc Arg glue callAt setB and24 seqR movV lea)
open VG.Proof.MlKem.AArch64 (HSetup PieceOk preg pbytes Kept Outs hashWith_ok hashFromWith_ok)
open VG.Spec.Sha3 (bytesAt)

/-- The pointer and length of a piece. -/
abbrev pieceP (q : Impl.MlKem.AArch64.Piece) : Ptr × Nat := ((q.base, q.off), q.len)

/-- A piece in the layout (written if `w`), apart from the Keccak state and working space. -/
def pieceChk (st wk : Nat) (rbs wbs : List (Reg × Nat)) (w : Bool) (q : Impl.MlKem.AArch64.Piece) : Bool :=
  decide (q.off < 65536) && decide (q.len < 65536) &&
    (if w then inB wbs (q.base, q.off) q.len else true) &&
    sepB rbs wbs (q.base, q.off) q.len (sc st) 200 && sepB rbs wbs (q.base, q.off) q.len (sc wk) 640

/-- `H` of the pieces `ins`, to `out`, can run in the layout, with the Keccak
state at `st` and its working space at `wk`. -/
def hashChkAt (st wk : Nat) (rbs wbs : List (Reg × Nat)) (ins : List Impl.MlKem.AArch64.Piece) (out : Impl.MlKem.AArch64.Piece) :
    Bool :=
  inB wbs (sc st) 200 && inB wbs (sc wk) 640 && sepB rbs wbs (sc st) 200 (sc wk) 640 &&
    ins.all (pieceChk st wk rbs wbs false) && pieceChk st wk rbs wbs true out

/-- The same, with the state at 0 and its working space after it. -/
abbrev hashChk := hashChkAt 0 200

theorem hashChk_parts {st wk : Nat} {rbs wbs : List (Reg × Nat)} {ins : List Impl.MlKem.AArch64.Piece}
    {out : Impl.MlKem.AArch64.Piece} (hc : hashChkAt st wk rbs wbs ins out = true) :
    inB wbs (sc st) 200 = true ∧ inB wbs (sc wk) 640 = true ∧ sepB rbs wbs (sc st) 200 (sc wk) 640 = true ∧
      (∀ q ∈ ins, pieceChk st wk rbs wbs false q = true) ∧ pieceChk st wk rbs wbs true out = true := by
  simp only [hashChkAt, Bool.and_eq_true, List.all_eq_true] at hc
  exact ⟨hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩

section
variable {S : Nat} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay S rbs wbs s) (hstk : 64 ≤ S) (hS : S < 2 ^ 64)
include L hstk hS

theorem Lay.stk64 {p : Ptr} {l : Nat} (h : inB (rbs ++ wbs) p l = true) :
    (VG.Proof.MlKem.AArch64.stk s).Disjoint ⟨pa s p, l⟩ :=
  (L.stkD h).sub_left (below_sub hstk hS)

theorem hsetup {st wk : Nat} (hs : st < 65536) (hw : wk < 65536) (hc : inB wbs (sc st) 200 = true) (hc' : inB wbs (sc wk) 640 = true)
    (hd : sepB rbs wbs (sc st) 200 (sc wk) 640 = true) : HSetup .x26 st wk 136 s := by
  have i1 : inB (rbs ++ wbs) (sc st) 200 = true := (sepB_spec hd).1
  have i2 : inB (rbs ++ wbs) (sc wk) 640 = true := (sepB_spec hd).2.1
  have hd' := L.disj hd
  have k1 := L.stk64 hstk hS i1
  have k2 := L.stk64 hstk hS i2
  have cv := Covers.cons (L.cW hc) (L.cW hc')
  simp only [pa] at hd' k1 k2 cv
  have hr : (136 : Nat) ∈ Spec.Sha3.rates := by simp [Spec.Sha3.rates]
  have hsp : 64 ≤ s.sp.toNat := by have := L.spS; omega_using [hstk, this]
  exact ⟨by decide, hs, hw, hr, hd', hsp, k1, k2, cv⟩

theorem pieceOk {st wk : Nat} {w : Bool} {q : Impl.MlKem.AArch64.Piece} (hc : pieceChk st wk rbs wbs w q = true) :
    PieceOk .x26 st wk s w q := by
  simp only [pieceChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨ho, hl⟩, hw⟩, d1⟩, d2⟩ := hc
  have hin : inB (rbs ++ wbs) (q.base, q.off) q.len = true := (sepB_spec d1).1
  have hb : q.base ∈ keptRegs := L.ptrBs hin
  have e1 := L.disj d1
  have e2 := L.disj d2
  have e3 := L.stk64 hstk hS hin
  simp only [pa] at e1 e2 e3
  refine ⟨kept_pres _ hb, ho, hl, e1, e2, e3, ?_⟩
  cases w
  · exact L.cR hin
  · simp only [ite_true] at hw ⊢; exact L.cW hw

end

theorem shake256_eq' (m : List Byte) (d : Nat) :
    Spec.MlDsa.H m d = Spec.Sha3.squeezeFrom 136 (Spec.Sha3.absorb 136 (Spec.Sha3.pad 136 (BitVec.ofNat 8 0x1f) m)) 0 d :=
  Proof.MlKem.shake256_eq m d

/-- The state after whole blocks. -/
theorem repr_of_blocks {m : Mem} {a : Addr} {msg : List Byte}
    (hm : VG.Spec.Sha3.stateAt m a = Spec.Sha3.absorb 136 msg) (hl : msg.length % 136 = 0) :
    VG.Spec.Sha3.Repr m a 136 msg := by
  unfold VG.Spec.Sha3.Repr
  rw [hm, List.drop_eq_nil_of_le (by have := Nat.div_add_mod msg.length 136; omega_using [this, hl]), Proof.Sha3.xorBytes_nil]

/-- What a hash leaves, of the layout. -/
theorem hash_post {S : Nat} (hstk : 64 ≤ S) (hS : S < 2 ^ 64) {st wk : Nat} {s s' : State}
    {out : Impl.MlKem.AArch64.Piece}
    (k : Kept [⟨pa s (sc st), 200⟩, ⟨pa s (sc wk), 640⟩, below s.sp 64, preg s out] s s') :
    PPostB S s s' [(sc st, 200), (sc wk, 640), pieceP out] := by
  refine ⟨k.rd, k.wr, k.sp, fun r hr => k.cs r (kept_pres r hr).1 (kept_pres r hr).2, ?_, k.vcs⟩
  refine k.frame.sub fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨_, List.mem_append_left _ (List.mem_cons_self ..), fun _ h => h⟩
  · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun _ h => h⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), below_sub hstk hS⟩
  · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))),
      fun _ h => h⟩

/-- What an absorb leaves, of the layout. -/
theorem absorb_post {S : Nat} (hstk : 64 ≤ S) (hS : S < 2 ^ 64) {st wk : Nat} {s s' : State}
    (k : Kept [⟨pa s (sc st), 200⟩, ⟨pa s (sc wk), 640⟩, below s.sp 64] s s') :
    PPostB S s s' [(sc st, 200), (sc wk, 640)] := by
  refine ⟨k.rd, k.wr, k.sp, fun r hr => k.cs r (kept_pres r hr).1 (kept_pres r hr).2, ?_, k.vcs⟩
  refine k.frame.sub fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨_, List.mem_append_left _ (List.mem_cons_self ..), fun _ h => h⟩
  · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun _ h => h⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), below_sub hstk hS⟩

/-- The state after whole blocks, from its representation. -/
theorem blocks_of_repr {m : Mem} {a : Addr} {msg : List Byte} (h : VG.Spec.Sha3.Repr m a 136 msg)
    (hl : msg.length % 136 = 0) : VG.Spec.Sha3.stateAt m a = Spec.Sha3.absorb 136 msg := by
  unfold VG.Spec.Sha3.Repr at h
  rwa [List.drop_eq_nil_of_le (by have := Nat.div_add_mod msg.length 136; omega_using [this, hl]),
    Proof.Sha3.xorBytes_nil] at h

/-- The input pieces, absorbed after `msg`, whole blocks both. -/
theorem absorbs_ok {S : Nat} (hstk : 64 ≤ S) (hS : S < 2 ^ 64) {rbs wbs : List (Reg × Nat)} {s : State}
    (L : Lay S rbs wbs s) {st wk : Nat} (hs : st < 65536) (hw : wk < 65536) {ins : List Impl.MlKem.AArch64.Piece}
    {out : Impl.MlKem.AArch64.Piece} (hc : hashChkAt st wk rbs wbs ins out = true) {msg : List Byte}
    (hm : VG.Spec.Sha3.stateAt s.mem (pa s (sc st)) = Spec.Sha3.absorb 136 msg) (hl : msg.length % 136 = 0)
    (hl' : (msg ++ (ins.map (pbytes s)).flatten).length % 136 = 0) :
    WP isa (Impl.MlKem.AArch64.absorbsWith keccak.callee .x26 st wk 136 true ins) s fun s' =>
      PPostB S s s' [(sc st, 200), (sc wk, 640)] ∧ s'.gpr .x24 = s.gpr .x24 ∧
      VG.Spec.Sha3.stateAt s'.mem (pa s (sc st)) = Spec.Sha3.absorb 136 (msg ++ (ins.map (pbytes s)).flatten) := by
  obtain ⟨c1, c2, c3, c4, _⟩ := hashChk_parts hc
  exact WP.mono (VG.Proof.MlKem.AArch64.absorbsWith_ok keccak (hsetup L hstk hS hs hw c1 c2 c3) ins true s msg
    (fun q hq => pieceOk L hstk hS (c4 q hq)) (VG.Proof.MlKem.AArch64.Kept.refl _ _) (repr_of_blocks hm hl) hl.symm)
    fun s' ⟨k', r', _⟩ => ⟨absorb_post hstk hS k', k'.cs .x24 (by decide) (by decide), blocks_of_repr r' hl'⟩

/-- The input pieces, whole blocks, absorbed from the beginning. -/
theorem absorbs0_ok {S : Nat} (hstk : 64 ≤ S) (hS : S < 2 ^ 64) {rbs wbs : List (Reg × Nat)} {s : State}
    (L : Lay S rbs wbs s) {st wk : Nat} (hs : st < 65536) (hw : wk < 65536) {ins : List Impl.MlKem.AArch64.Piece}
    {out : Impl.MlKem.AArch64.Piece} (hc : hashChkAt st wk rbs wbs ins out = true)
    (hl : (ins.map (pbytes s)).flatten.length % 136 = 0) :
    WP isa (.seq (.block (Impl.MlKem.AArch64.zeroState .x26 st))
      (Impl.MlKem.AArch64.absorbsWith keccak.callee .x26 st wk 136 true ins)) s fun s' =>
      PPostB S s s' [(sc st, 200), (sc wk, 640)] ∧ s'.gpr .x24 = s.gpr .x24 ∧
      VG.Spec.Sha3.stateAt s'.mem (pa s (sc st)) = Spec.Sha3.absorb 136 (ins.map (pbytes s)).flatten := by
  obtain ⟨c1, c2, c3, c4, _⟩ := hashChk_parts hc
  have H := hsetup L hstk hS hs hw c1 c2 c3
  refine WP.seq (WP.mono (VG.Proof.MlKem.AArch64.zeroState_ok H ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩) fun s₁ ⟨k₁, z₁⟩ => ?_)
  refine WP.mono (VG.Proof.MlKem.AArch64.absorbsWith_ok keccak H ins true s₁ []
    (fun q hq => pieceOk L hstk hS (c4 q hq))
    (k₁.mono (by simp)) (Proof.MlKem.repr_nil z₁) (Nat.zero_mod _).symm)
    fun s' ⟨k', r', _⟩ => ⟨absorb_post hstk hS k', k'.cs .x24 (by decide) (by decide), ?_⟩
  rw [List.nil_append] at r'
  exact blocks_of_repr r' hl

/-- `H` of the input pieces, to the output piece. -/
theorem shake_ok {S : Nat} (hstk : 64 ≤ S) (hS : S < 2 ^ 64) {rbs wbs : List (Reg × Nat)} {s : State}
    (L : Lay S rbs wbs s) {ins : List Impl.MlKem.AArch64.Piece} {out : Impl.MlKem.AArch64.Piece}
    (hne : ins ≠ []) (hc : hashChk rbs wbs ins out = true) :
    WP isa (Impl.MlKem.AArch64.hashWith keccak.callee .x26 0 200 136 0x1f ins [out]) s fun s' =>
      PPostB S s s' [(sc 0, 200), (sc 200, 640), pieceP out] ∧ s'.gpr .x24 = s.gpr .x24 ∧
      bytesAt s'.mem (pa s (out.base, out.off)) out.len = Spec.MlDsa.H (ins.map (pbytes s)).flatten out.len := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := hashChk_parts hc
  exact WP.mono (hashWith_ok keccak (hsetup L hstk hS (by decide) (by decide) c1 c2 c3) (by decide) hne (fun q hq => pieceOk L hstk hS (c4 q hq))
    (fun q hq => by rw [List.mem_singleton.mp hq]; exact pieceOk L hstk hS c5) (List.pairwise_singleton _ _))
    fun s' ⟨k', o'⟩ => ⟨hash_post hstk hS k', k'.cs .x24 (by decide) (by decide), by rw [shake256_eq']; exact o'.1⟩

/-- The rest of `H` of `msg` and the input pieces, to the output piece, from
the state at `st` that has absorbed `msg`, whole blocks. -/
theorem shakeFrom_ok {S : Nat} (hstk : 64 ≤ S) (hS : S < 2 ^ 64) {rbs wbs : List (Reg × Nat)} {s : State}
    (L : Lay S rbs wbs s) {st wk : Nat} (hs : st < 65536) (hw : wk < 65536) {ins : List Impl.MlKem.AArch64.Piece}
    {out : Impl.MlKem.AArch64.Piece} (hne : ins ≠ []) (hc : hashChkAt st wk rbs wbs ins out = true) {msg : List Byte}
    (hm : VG.Spec.Sha3.stateAt s.mem (pa s (sc st)) = Spec.Sha3.absorb 136 msg) (hl : msg.length % 136 = 0) :
    WP isa (Impl.MlKem.AArch64.hashFromWith keccak.callee .x26 st wk 136 0x1f ins [out]) s fun s' =>
      PPostB S s s' [(sc st, 200), (sc wk, 640), pieceP out] ∧ s'.gpr .x24 = s.gpr .x24 ∧
      bytesAt s'.mem (pa s (out.base, out.off)) out.len = Spec.MlDsa.H (msg ++ (ins.map (pbytes s)).flatten) out.len := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := hashChk_parts hc
  exact WP.mono (hashFromWith_ok keccak (hsetup L hstk hS hs hw c1 c2 c3) (by decide) hne (fun q hq => pieceOk L hstk hS (c4 q hq))
    (fun q hq => by rw [List.mem_singleton.mp hq]; exact pieceOk L hstk hS c5) (List.pairwise_singleton _ _)
    (VG.Proof.MlKem.AArch64.Kept.refl _ _) (repr_of_blocks hm hl) hl)
    fun s' ⟨k', o'⟩ => ⟨hash_post hstk hS k', k'.cs .x24 (by decide) (by decide), by rw [shake256_eq']; exact o'.1⟩

end VG.Proof.MlDsa.AArch64
