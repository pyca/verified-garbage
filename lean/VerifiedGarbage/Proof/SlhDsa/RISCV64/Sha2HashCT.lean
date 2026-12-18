module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Sha2Hash
public import VerifiedGarbage.Proof.Framework.RISCV64.RelCT
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Sha256.RISCV64.Contract
import VerifiedGarbage.Proof.Hmac.Stream.RISCV64.Sha256Family
import VerifiedGarbage.Proof.Framework.RelSteps
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
public meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.Sha2Hash
public meta import VerifiedGarbage.Proof.Framework.RISCV64.RelCT
public meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public meta import VerifiedGarbage.Proof.Framework.RelCT
public meta import VerifiedGarbage.Proof.Sha256.RISCV64.Contract
meta import VerifiedGarbage.Proof.Hmac.Stream.RISCV64.Sha256Family
meta import VerifiedGarbage.Proof.Framework.RelSteps
meta import VerifiedGarbage.Proof.Framework.Covers
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA (SHA2) on RISC-V: the hashes of the message, constant time

As on AArch64 (`Proof/SlhDsa/AArch64/Sha2HashCT.lean`): two runs whose
states are both in a context `HEnv.C` (which for `sign` and `verify` holds of
both runs' states) leak the same while the hashes of the message run. The
moves of the streaming functions' arguments access no memory (`moves_ct`);
the padded key and MGF1's seed are checked by the taint analysis from `s2`
(and `R`'s register); each call of a streaming function by its own
constant-time proof (`RelCT.call`), whose arguments both runs' correctness
determines from the context alone. SHA-256's streaming functions save and
restore registers in their frames, which a taint analysis of their callers
would take to be secret afterwards, so their callers relate these calls
instead.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.Sha2Hash

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64 (Layout movV lea)
open VG.Impl.SlhDsa.RISCV64.Sha2 (oKp oIh oMb oHs)
open VG.Impl.Sha256.RISCV64.Fn (hash256)

/-! ## Moves -/

/-- The instructions the moves of arguments are made of. -/
def moveInstr : Instr → Bool
  | .addi _ _ _ | .li _ _ | .lui _ _ | .addiw _ _ _ | .add _ _ _ => true
  | _ => false

theorem moveInstr_addrs {i : Instr} (h : moveInstr i = true) (s : State) : isa.addrs i s = [] := by
  cases i <;> first | rfl | simp [moveInstr] at h

theorem movV_moves (d : Reg) (v : Nat) : (movV d v).all moveInstr = true := by
  unfold movV
  split <;> rfl

theorem lea_moves (d b : Reg) (o : Nat) : (lea d b o).all moveInstr = true := by
  unfold lea
  split
  · rfl
  · rw [List.all_append, movV_moves]; rfl

/-- A block of moves leaks nothing. -/
theorem moves_ct {is : List Instr} (h : is.all moveInstr = true) {P : State → State → Prop} :
    RelCT isa P (.block is) fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' _ e₁ e₂
  rw [Exec.block_iff] at e₁ e₂
  exact ⟨(execBlock_rel (M := isa) (R := fun _ _ => True) (p := moveInstr)
    (fun i hi _ _ _ _ _ _ _ => ⟨trivial, by rw [moveInstr_addrs hi, moveInstr_addrs hi]⟩) is h _ _ _ _ _ _ trivial
    e₁ e₂).2, trivial⟩

namespace HEnv

variable (E : HEnv)

/-! ## The calls, by their own constant-time proofs -/

/-- A state of the context whose streaming state has absorbed `c` bytes. -/
def HS (c : Nat) (t : State) : Prop := E.C t ∧ ∃ m, Spec.Sha256.Repr t.mem (at' E.S oHs) m ∧ m.length = c

/-- After the arguments of a call of `update`. -/
abbrev UB (A : Addr) (l c : Nat) (s : State) : Prop :=
  E.C s ∧ s.gpr .a0 = at' E.S oHs ∧ s.gpr .a1 = BitVec.ofNat 64 c ∧ s.gpr .a2 = A ∧ s.gpr .a3 = BitVec.ofNat 64 l

theorem upd_args {cnt src len : List Instr} {c l : Nat} {A : Addr}
    (h1 : E.Mv cnt .a1 (BitVec.ofNat 64 c)) (h2 : E.Mv src .a2 A) (h3 : E.Mv len .a3 (BitVec.ofNat 64 l))
    {t : State} (hc : E.C t) :
    WP isa (.block (lea .a0 .s2 oHs ++ cnt ++ src ++ len)) t (E.UB A l c) := by
  have e : lea .a0 .s2 oHs ++ cnt ++ src ++ len =
      ([(lea .a0 .s2 oHs, .a0, at' E.S oHs), (cnt, .a1, BitVec.ofNat 64 c), (src, .a2, A),
        (len, .a3, BitVec.ofNat 64 l)] : List (List Instr × Reg × BitVec 64)).flatMap (·.1) := by simp
  rw [e]
  refine WP.mono (E.mvs [(lea .a0 .s2 oHs, .a0, at' E.S oHs), (cnt, .a1, BitVec.ofNat 64 c), (src, .a2, A),
        (len, .a3, BitVec.ofNat 64 l)] (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact E.mv_lea (d := .a0) (by decide) (by rw [oHs_eq]; omega)
    · exact h1
    · exact h2
    · exact h3)
    (by simp only [List.map_cons, List.map_nil]; decide) hc) fun t₁ ⟨c₁, _, hv⟩ => ?_
  have v : ∀ x ∈ ([(lea .a0 .s2 oHs, .a0, at' E.S oHs), (cnt, .a1, BitVec.ofNat 64 c), (src, .a2, A),
        (len, .a3, BitVec.ofNat 64 l)] : List (List Instr × Reg × BitVec 64)), t₁.gpr x.2.1 = x.2.2 := hv
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at v
  obtain ⟨e0, e1, e2, e3⟩ := v
  exact ⟨c₁, e0, e1, e2, e3⟩

/-- The precondition of `update`, at the call, narrowed to its regions. -/
theorem upd_pre {A : Addr} {l c : Nat} (hp : E.Piece A l) {s : State} (h : E.UB A l c s) :
    Proof.Sha256.updateRISCV64.pre (s.callEntry.withRegions [⟨A, l⟩] [⟨at' E.S oHs, 96⟩]) := by
  obtain ⟨hc, h0, _, h2, h3⟩ := h
  have c0 : s.callEntry.gpr .a0 = at' E.S oHs := (State.callEntry_gpr _ (by decide)).trans h0
  have c2 : s.callEntry.gpr .a2 = A := (State.callEntry_gpr _ (by decide)).trans h2
  have c3 : (s.callEntry.gpr .a3).toNat = l := by
    rw [State.callEntry_gpr _ (by decide), h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp.len]
  simp only [Proof.Sha256.updateRISCV64, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
    State.withRegions_sp, State.callEntry_sp, c0, c2, c3, E.sp hc]
  exact ⟨trivial, trivial, hp.work, E.spAl, E.sp144, E.stk_scr (o := oHs) (l := 96) (by rw [oHs_eq]; omega),
    hp.stk⟩

/-- A call of `update`, in two runs that agree on its arguments. -/
theorem upd_rel {A : Addr} {l c : Nat} (hp : E.Piece A l) :
    RelCT isa (fun a b => E.UB A l c a ∧ E.UB A l c b) hash256.callUpd fun _ _ => True := by
  refine RelCT.call (k := Proof.Sha256.updateRISCV64) Proof.Sha256.RISCV64.Stream.Update.update_verified.1
    Proof.Sha256.RISCV64.Stream.Update.update_verified.2.1 [⟨A, l⟩] [⟨at' E.S oHs, 96⟩] fun a b ⟨ha, hb⟩ => ?_
  have cw : ∀ {s}, E.UB A l c s → Covers [⟨at' E.S oHs, 96⟩] s.wr := fun h => E.covers_scr h.1 (by rw [oHs_eq]; omega)
  refine ⟨E.upd_pre hp ha, E.upd_pre hp hb, ?_, Covers.append_left (hp.cov a ha.1) (Covers.right (cw ha)), cw ha,
    Covers.append_left (hp.cov b hb.1) (Covers.right (cw hb)), cw hb⟩
  simp only [Proof.Sha256.updateRISCV64, State.withRegions_gpr, State.withRegions_sp, State.callEntry_sp,
    State.callEntry_gpr _ (show Reg.a0 ∉ linkRegs by decide), State.callEntry_gpr _ (show Reg.a1 ∉ linkRegs by decide),
    State.callEntry_gpr _ (show Reg.a2 ∉ linkRegs by decide), State.callEntry_gpr _ (show Reg.a3 ∉ linkRegs by decide),
    ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2, E.sp ha.1, E.sp hb.1,
    and_self]

/-- `update`, from a state of `HS`. -/
theorem upd_hs {cnt src len : List Instr} {c l : Nat} {A : Addr}
    (h1 : E.Mv cnt .a1 (BitVec.ofNat 64 c)) (h2 : E.Mv src .a2 A) (h3 : E.Mv len .a3 (BitVec.ofNat 64 l))
    (hp : E.Piece A l) {t : State} (ht : E.HS c t) :
    WP isa (Impl.SlhDsa.RISCV64.Sha2.sUpd cnt src len) t (E.HS (c + l)) := by
  obtain ⟨hc, m, hR, hm⟩ := ht
  exact E.upd_ok h1 h2 h3 hp hc hR hm fun t' c' hR' _ =>
    ⟨c', _, hR', by rw [List.length_append, bytesAt_length, hm]⟩

/-- A call of `update`, in two runs. -/
theorem upd_ct {cnt src len : List Instr} {c l : Nat} {A : Addr}
    (h1 : E.Mv cnt .a1 (BitVec.ofNat 64 c)) (h2 : E.Mv src .a2 A) (h3 : E.Mv len .a3 (BitVec.ofNat 64 l))
    (hp : E.Piece A l) (m1 : cnt.all moveInstr = true) (m2 : src.all moveInstr = true)
    (m3 : len.all moveInstr = true) :
    RelCT isa (fun a b => E.HS c a ∧ E.HS c b) (Impl.SlhDsa.RISCV64.Sha2.sUpd cnt src len) fun _ _ => True :=
  relSeq (B₁ := E.UB A l c) (B₂ := E.UB A l c)
    (moves_ct (by simp only [List.all_append, lea_moves, m1, m2, m3, Bool.and_self]))
    (fun _ ha => E.upd_args h1 h2 h3 ha.1) (fun _ hb => E.upd_args h1 h2 h3 hb.1) (E.upd_rel hp)

/-- After the argument of a call of `init`. -/
abbrev IB (s : State) : Prop := E.C s ∧ s.gpr .a0 = at' E.S oHs

theorem init_args {t : State} (hc : E.C t) : WP isa (.block (lea .a0 .s2 oHs)) t E.IB := by
  rw [← List.append_nil (lea .a0 .s2 oHs)]
  exact (E.mv_lea (d := .a0) (by decide) (o := oHs) (by rw [oHs_eq]; omega)).2 t hc [] _
    fun t₁ o₁ e₁ => WP.block_nil ⟨E.ctx_only hc o₁ (by decide), e₁⟩

theorem init_pre {s : State} (h : E.IB s) :
    (Proof.Sha256.initFromRISCV64 Spec.Sha256.H0).pre (s.callEntry.withRegions [] [⟨at' E.S oHs, 96⟩]) := by
  have c0 : s.callEntry.gpr .a0 = at' E.S oHs := (State.callEntry_gpr _ (by decide)).trans h.2
  simp only [Proof.Sha256.initFromRISCV64, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, c0]
  exact ⟨trivial, trivial⟩

/-- `init`, in two runs. -/
theorem init_ct :
    RelCT isa (fun a b => E.C a ∧ E.C b) Impl.SlhDsa.RISCV64.Sha2.sInit fun _ _ => True := by
  unfold Impl.SlhDsa.RISCV64.Sha2.sInit
  refine relSeq (B₁ := E.IB) (B₂ := E.IB) (moves_ct (lea_moves _ _ _)) (fun _ h => E.init_args h)
    (fun _ h => E.init_args h) ?_
  refine RelCT.call (k := Proof.Sha256.initFromRISCV64 Spec.Sha256.H0) Proof.Sha256.RISCV64.Stream.init_verified.1
    Proof.Sha256.RISCV64.Stream.init_verified.2.1 [] [⟨at' E.S oHs, 96⟩] fun a b ⟨ha, hb⟩ => ?_
  have cw : ∀ {s}, E.IB s → Covers [⟨at' E.S oHs, 96⟩] s.wr := fun h => E.covers_scr h.1 (by rw [oHs_eq]; omega)
  refine ⟨E.init_pre ha, E.init_pre hb, ?_, Covers.right (cw ha), cw ha, Covers.right (cw hb), cw hb⟩
  simp only [Proof.Sha256.initFromRISCV64, State.withRegions_gpr, State.withRegions_sp, State.callEntry_sp,
    State.callEntry_gpr _ (show Reg.a0 ∉ linkRegs by decide), ha.2, hb.2, E.sp ha.1, E.sp hb.1, and_self]

/-- `init`, to `HS 0`. -/
theorem init_hs {t : State} (hc : E.C t) : WP isa Impl.SlhDsa.RISCV64.Sha2.sInit t (E.HS 0) :=
  E.init_ok hc fun _ c' hR _ => ⟨c', [], hR, rfl⟩

/-- After the arguments of a call of `finalize`. -/
abbrev FB (c : Nat) (D : Addr) (s : State) : Prop :=
  E.C s ∧ s.gpr .a0 = at' E.S oHs ∧ s.gpr .a1 = BitVec.ofNat 64 c ∧ s.gpr .a2 = D

theorem fin_args {cnt dst : List Instr} {c : Nat} {D : Addr}
    (h1 : E.Mv cnt .a1 (BitVec.ofNat 64 c)) (h2 : E.Mv dst .a2 D) {t : State} (hc : E.C t) :
    WP isa (.block (lea .a0 .s2 oHs ++ cnt ++ dst)) t (E.FB c D) := by
  have e : lea .a0 .s2 oHs ++ cnt ++ dst =
      ([(lea .a0 .s2 oHs, .a0, at' E.S oHs), (cnt, .a1, BitVec.ofNat 64 c), (dst, .a2, D)] :
        List (List Instr × Reg × BitVec 64)).flatMap (·.1) := by simp
  rw [e]
  refine WP.mono (E.mvs [(lea .a0 .s2 oHs, .a0, at' E.S oHs), (cnt, .a1, BitVec.ofNat 64 c), (dst, .a2, D)]
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact E.mv_lea (d := .a0) (by decide) (by rw [oHs_eq]; omega)
      · exact h1
      · exact h2)
    (by simp only [List.map_cons, List.map_nil]; decide) hc) fun t₁ ⟨c₁, _, hv⟩ => ?_
  have v : ∀ x ∈ ([(lea .a0 .s2 oHs, .a0, at' E.S oHs), (cnt, .a1, BitVec.ofNat 64 c), (dst, .a2, D)] :
        List (List Instr × Reg × BitVec 64)), t₁.gpr x.2.1 = x.2.2 := hv
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at v
  obtain ⟨e0, e1, e2⟩ := v
  exact ⟨c₁, e0, e1, e2⟩

theorem fin_pre {c : Nat} {D : Addr} (hDw : Region.Disjoint ⟨D, 32⟩ (workR E.S))
    (hDk : (below E.SP 144).Disjoint ⟨D, 32⟩) {s : State} (h : E.FB c D s) :
    (Proof.Sha256.finalizeNRISCV64 8).pre (s.callEntry.withRegions [] [⟨at' E.S oHs, 96⟩, ⟨D, 32⟩]) := by
  obtain ⟨hc, h0, _, h2⟩ := h
  have c0 : s.callEntry.gpr .a0 = at' E.S oHs := (State.callEntry_gpr _ (by decide)).trans h0
  have c2 : s.callEntry.gpr .a2 = D := (State.callEntry_gpr _ (by decide)).trans h2
  simp only [Proof.Sha256.finalizeNRISCV64, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
    State.withRegions_sp, State.callEntry_sp, c0, c2, E.sp hc]
  exact ⟨trivial, trivial, hDw.symm, E.spAl, E.sp144, E.stk_scr (o := oHs) (l := 96) (by rw [oHs_eq]; omega), hDk⟩

/-- A call of `finalize`, in two runs. -/
theorem fin_ct {cnt dst : List Instr} {c : Nat} {D : Addr}
    (h1 : E.Mv cnt .a1 (BitVec.ofNat 64 c)) (h2 : E.Mv dst .a2 D) (hDc : ∀ t, E.C t → Covers [⟨D, 32⟩] t.wr)
    (hDw : Region.Disjoint ⟨D, 32⟩ (workR E.S)) (hDk : (below E.SP 144).Disjoint ⟨D, 32⟩)
    (m1 : cnt.all moveInstr = true) (m2 : dst.all moveInstr = true) :
    RelCT isa (fun a b => E.HS c a ∧ E.HS c b) (Impl.SlhDsa.RISCV64.Sha2.sFin cnt dst) fun _ _ => True := by
  unfold Impl.SlhDsa.RISCV64.Sha2.sFin
  refine relSeq (B₁ := E.FB c D) (B₂ := E.FB c D)
    (moves_ct (by simp only [List.all_append, lea_moves, m1, m2, Bool.and_self]))
    (fun _ ha => E.fin_args h1 h2 ha.1) (fun _ hb => E.fin_args h1 h2 hb.1) ?_
  refine RelCT.call (k := Proof.Sha256.finalizeNRISCV64 8) Proof.Sha256.RISCV64.Stream.Finalize.finalize_verified.1
    Proof.Sha256.RISCV64.Stream.Finalize.finalize_verified.2.1 [] [⟨at' E.S oHs, 96⟩, ⟨D, 32⟩]
    fun a b ⟨ha, hb⟩ => ?_
  have cw : ∀ {s}, E.FB c D s → Covers [⟨at' E.S oHs, 96⟩, ⟨D, 32⟩] s.wr := fun h =>
    Covers.pair (E.covers_scr h.1 (by rw [oHs_eq]; omega)) (hDc _ h.1)
  refine ⟨E.fin_pre hDw hDk ha, E.fin_pre hDw hDk hb, ?_, Covers.right (cw ha), cw ha, Covers.right (cw hb), cw hb⟩
  simp only [Proof.Sha256.finalizeNRISCV64, State.withRegions_gpr, State.withRegions_sp, State.callEntry_sp,
    State.callEntry_gpr _ (show Reg.a0 ∉ linkRegs by decide), State.callEntry_gpr _ (show Reg.a1 ∉ linkRegs by decide),
    State.callEntry_gpr _ (show Reg.a2 ∉ linkRegs by decide),
    ha.2.1, ha.2.2.1, ha.2.2.2, hb.2.1, hb.2.2.1, hb.2.2.2, E.sp ha.1, E.sp hb.1, and_self]

/-! ## The pieces and `M′` -/

/-- What a piece of a message needs for the constant-time proof: its moves,
its region, and that its moves access no memory. -/
abbrev PieceM (q : List Instr × Nat × Addr) : Prop :=
  E.Mv q.1 .a2 q.2.2 ∧ E.Piece q.2.2 q.2.1 ∧ q.1.all moveInstr = true

theorem pieces_ct (qs : List (List Instr × Nat × Addr)) :
    ∀ (c : Nat) {K : Prog isa}, (∀ q ∈ qs, E.PieceM q) → c + (qs.map (·.2.1)).sum < 2 ^ 31 →
    RelCT isa (fun a b => E.HS (c + (qs.map (·.2.1)).sum) a ∧ E.HS (c + (qs.map (·.2.1)).sum) b) K
      (fun _ _ => True) →
    RelCT isa (fun a b => E.HS c a ∧ E.HS c b)
      (Impl.SlhDsa.RISCV64.Sha2.sPieces c (qs.map fun q => (q.1, q.2.1)) K) fun _ _ => True := by
  induction qs with
  | nil =>
    intro c K _ _ hK
    simp only [List.map_nil, Impl.SlhDsa.RISCV64.Sha2.sPieces]
    simpa using hK
  | cons q qs ih =>
    obtain ⟨a, l, A⟩ := q
    intro c K hq hsum hK
    obtain ⟨hmv, hp, hm⟩ := hq (a, l, A) List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at hsum hK
    simp only [List.map_cons, Impl.SlhDsa.RISCV64.Sha2.sPieces, Impl.SlhDsa.RISCV64.Sha2.imm]
    have m1 := E.mv_imm (d := .a1) (by decide) (show c < 2 ^ 31 by omega)
    have m3 := E.mv_imm (d := .a3) (by decide) (show l < 2 ^ 31 by omega)
    refine relSeq (B₁ := E.HS (c + l)) (B₂ := E.HS (c + l))
      (E.upd_ct m1 hmv m3 hp (movV_moves _ _) hm (movV_moves _ _))
      (fun _ h => E.upd_hs m1 hmv m3 hp h) (fun _ h => E.upd_hs m1 hmv m3 hp h)
      (ih (c + l) (fun q hq' => hq q (List.mem_cons_of_mem _ hq')) (by omega) (by rw [Nat.add_assoc]; exact hK))

/-- `hashM`, in two runs. -/
theorem hashM_ct (r3 : .s3 ∈ E.R) (r4 : .s4 ∈ E.R) (r5 : .s5 ∈ E.R) (r6 : .s6 ∈ E.R)
    {qs : List (List Instr × Nat × Addr)} (hq : ∀ q ∈ qs, E.PieceM q) (hsum : (qs.map (·.2.1)).sum + 2 < 2048)
    (pctx : E.Piece (E.val .s5) (E.val .s6).toNat) (pmsg : E.Piece (E.val .s3) (E.val .s4).toNat)
    (hlen : (qs.map (·.2.1)).sum + 2 + (E.val .s6).toNat + (E.val .s4).toNat < 2 ^ 64)
    {dst : List Instr} {D : Addr} (hdst : E.Mv dst .a2 D) (hdm : dst.all moveInstr = true)
    (hDc : ∀ t, E.C t → Covers [⟨D, 32⟩] t.wr)
    (hDw : Region.Disjoint ⟨D, 32⟩ (workR E.S)) (hDk : (below E.SP 144).Disjoint ⟨D, 32⟩) :
    RelCT isa (fun a b => E.C a ∧ E.C b)
      (Impl.SlhDsa.RISCV64.Sha2.hashM (qs.map fun q => (q.1, q.2.1)) dst) fun _ _ => True := by
  have es : ((qs.map fun q => (q.1, q.2.1)).map Prod.snd).sum = (qs.map (·.2.1)).sum := by
    simp only [List.map_map, Function.comp_def]
  have phdr : E.Piece (at' E.S Layout.oHdr) 2 := E.piece_scr (by rw [oHs_eq]; decide)
  generalize hcs : (qs.map (·.2.1)).sum = c at hsum hlen
  have hl6 := (E.val .s6).isLt
  have hl4 := (E.val .s4).isLt
  unfold Impl.SlhDsa.RISCV64.Sha2.hashM
  simp only [es, hcs]
  refine relSeq (B₁ := E.HS 0) (B₂ := E.HS 0) E.init_ct (fun _ h => E.init_hs h) (fun _ h => E.init_hs h) ?_
  refine E.pieces_ct qs 0 hq (by omega) ?_
  rw [Nat.zero_add, hcs]
  simp only [Impl.SlhDsa.RISCV64.Sha2.imm]
  -- the moves
  have mh1 := E.mv_imm (d := .a1) (by decide) (show c < 2 ^ 31 by omega)
  have mh2 := E.mv_lea (d := .a2) (by decide) (o := Layout.oHdr) (by simp only [Layout.oHdr, Layout.oTop]; omega)
  have mh3 := E.mv_imm (d := .a3) (by decide) (show 2 < 2 ^ 31 by omega)
  have mc1 := E.mv_imm (d := .a1) (by decide) (show c + 2 < 2 ^ 31 by omega)
  have mc2 := E.mv_reg0 (d := .a2) (by decide) r5
  have mc3 : E.Mv [.addi .a3 .s6 0] .a3 (BitVec.ofNat 64 (E.val .s6).toNat) := by
    rw [ofNat_toNat64]; exact E.mv_reg0 (d := .a3) (by decide) r6
  have mm1 : E.Mv [.addi .a1 .s6 ((c : Int) + 2)] .a1 (BitVec.ofNat 64 (c + 2 + (E.val .s6).toNat)) := by
    have := E.mv_reg (d := .a1) (by decide) r6 (c := c + 2) (i := (c : Int) + 2) (by omega) (by omega)
    have ev : E.val .s6 + BitVec.ofNat 64 (c + 2) = BitVec.ofNat 64 (c + 2 + (E.val .s6).toNat) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rwa [ev] at this
  have mm2 := E.mv_reg0 (d := .a2) (by decide) r3
  have mm3 : E.Mv [.addi .a3 .s4 0] .a3 (BitVec.ofNat 64 (E.val .s4).toNat) := by
    rw [ofNat_toNat64]; exact E.mv_reg0 (d := .a3) (by decide) r4
  have mf1 : E.Mv [.addi .a1 .s6 ((c : Int) + 2), .add .a1 .a1 .s4] .a1
      (BitVec.ofNat 64 (c + 2 + (E.val .s6).toNat + (E.val .s4).toNat)) := by
    have := E.mv_sum (c := c + 2) (i := (c : Int) + 2) (by omega) (by omega) r6 r4
    have ev : E.val .s6 + BitVec.ofNat 64 (c + 2) + E.val .s4 =
        BitVec.ofNat 64 (c + 2 + (E.val .s6).toNat + (E.val .s4).toNat) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rwa [ev] at this
  refine relSeq (B₁ := E.HS (c + 2)) (B₂ := E.HS (c + 2))
    (E.upd_ct mh1 mh2 mh3 phdr (movV_moves _ _) (lea_moves _ _ _) (movV_moves _ _))
    (fun _ h => E.upd_hs mh1 mh2 mh3 phdr h) (fun _ h => E.upd_hs mh1 mh2 mh3 phdr h) ?_
  refine relSeq (B₁ := E.HS (c + 2 + (E.val .s6).toNat)) (B₂ := E.HS (c + 2 + (E.val .s6).toNat))
    (E.upd_ct mc1 mc2 mc3 pctx (movV_moves _ _) rfl rfl)
    (fun _ h => E.upd_hs mc1 mc2 mc3 pctx h) (fun _ h => E.upd_hs mc1 mc2 mc3 pctx h) ?_
  refine relSeq (B₁ := E.HS (c + 2 + (E.val .s6).toNat + (E.val .s4).toNat))
    (B₂ := E.HS (c + 2 + (E.val .s6).toNat + (E.val .s4).toNat))
    (E.upd_ct mm1 mm2 mm3 pmsg rfl rfl rfl)
    (fun _ h => E.upd_hs mm1 mm2 mm3 pmsg h) (fun _ h => E.upd_hs mm1 mm2 mm3 pmsg h) ?_
  exact E.fin_ct mf1 hdst hDc hDw hDk rfl hdm

/-! ## The padded key and MGF1's seed, by the taint analysis -/

/-- The two blocks of the padded key, in two runs. -/
theorem padKey_ct {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {pad : Nat} (hw : pad = 0x36 ∨ pad = 0x5c) :
    RelCT isa (fun a b => E.C a ∧ E.C b) (.block (Impl.SlhDsa.RISCV64.Sha2.padKey p pad)) fun _ _ => True := by
  have hr : ∀ x y, E.C x ∧ E.C y → x.sp = y.sp ∧ ∀ r ∈ [Reg.s2], x.gpr r = y.gpr r := fun x y ⟨hx, hy⟩ =>
    ⟨by rw [E.sp hx, E.sp hy], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [E.s2 hx, E.s2 hy]⟩
  rw [padKey_eq h16]
  rcases hw with rfl | rfl <;> exact taintR _ hr (by taint_decide)

/-- MGF1's seed, in two runs. -/
theorem mgf_ct {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {r : Reg} (hr : r = .s7 ∨ r = .s8) (hR : r ∈ E.R) :
    RelCT isa (fun a b => E.C a ∧ E.C b) (.block (Impl.SlhDsa.RISCV64.Sha2.mgfPrep p r)) fun _ _ => True := by
  have h : ∀ x y, E.C x ∧ E.C y → x.sp = y.sp ∧ ∀ q ∈ [Reg.s2, r], x.gpr q = y.gpr q := fun x y ⟨hx, hy⟩ =>
    ⟨by rw [E.sp hx, E.sp hy], fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [E.s2 hx, E.s2 hy]
      · rw [E.cst hx _ hR, E.cst hy _ hR]⟩
  rw [mgfPrep_eq h16]
  rcases hr with rfl | rfl <;> exact taintR _ h (by taint_decide)

/-! ## The hashes -/

/-- `hashR` for `n = 16`, in two runs. -/
theorem hashR_ct {p : Spec.SlhDsa.Params} (h16 : p.n = 16)
    (r3 : .s3 ∈ E.R) (r4 : .s4 ∈ E.R) (r5 : .s5 ∈ E.R) (r6 : .s6 ∈ E.R) (r7 : .s7 ∈ E.R) (r8 : .s8 ∈ E.R)
    (prnd : E.Piece (E.val .s7) 16) (pctx : E.Piece (E.val .s5) (E.val .s6).toNat)
    (pmsg : E.Piece (E.val .s3) (E.val .s4).toNat)
    (hlen : 82 + (E.val .s6).toNat + (E.val .s4).toNat < 2 ^ 64)
    (hRc : ∀ t, E.C t → Covers [⟨E.val .s8, 32⟩] t.wr) (hRs : Region.Disjoint ⟨E.val .s8, 32⟩ ⟨E.S, 65536⟩)
    (hRk : (below E.SP 144).Disjoint ⟨E.val .s8, 32⟩) :
    RelCT isa (fun a b => E.C a ∧ E.C b) (Impl.SlhDsa.RISCV64.Sha2.hashR p) fun _ _ => True := by
  have pK : E.Piece (at' E.S oKp) 64 := E.piece_scr (by rw [oKp_eq, oHs_eq]; omega)
  have pI : E.Piece (at' E.S oIh) 32 := E.piece_scr (by rw [oIh_eq, oHs_eq]; omega)
  have pk : ∀ {pad : Nat} {pb : Byte}, (∀ i < 8, (padV pad).extractLsb' (8 * i) 8 = pb) → ∀ t, E.C t →
      WP isa (.block (Impl.SlhDsa.RISCV64.Sha2.padKey p pad)) t E.C := fun hpb t hc =>
    E.padKey_ok h16 hpb hc rfl fun _ c _ _ => c
  have l6 := (E.val .s6).isLt
  have l4 := (E.val .s4).isLt
  unfold Impl.SlhDsa.RISCV64.Sha2.hashR
  have e : ([(lea .a2 .s2 oKp, 64), ([.addi .a2 .s7 0], p.n)] : List (List Instr × Nat)) =
      ([(lea .a2 .s2 oKp, 64, at' E.S oKp), ([.addi .a2 .s7 0], 16, E.val .s7)] :
        List (List Instr × Nat × Addr)).map fun q => (q.1, q.2.1) := by simp [h16]
  rw [e]
  have hq : ∀ q ∈ ([(lea .a2 .s2 oKp, 64, at' E.S oKp), ([.addi .a2 .s7 0], 16, E.val .s7)] :
      List (List Instr × Nat × Addr)), E.PieceM q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨E.mv_lea (d := .a2) (o := oKp) (by decide) (by rw [oKp_eq]; omega), pK, lea_moves .a2 .s2 oKp⟩
    · exact ⟨E.mv_reg0 (by decide) r7, prnd, rfl⟩
  have hsq : ((([(lea .a2 .s2 oKp, 64, at' E.S oKp), ([.addi .a2 .s7 0], 16, E.val .s7)] :
      List (List Instr × Nat × Addr)).map (·.2.1)).sum) = 80 := rfl
  have dI : E.Mv (lea .a2 .s2 oIh) .a2 (at' E.S oIh) := E.mv_lea (d := .a2) (by decide) (by rw [oIh_eq]; omega)
  have cI : ∀ t, E.C t → Covers [⟨at' E.S oIh, 32⟩] t.wr := fun _ hc' => E.covers_scr hc' (by rw [oIh_eq]; omega)
  have wI : Region.Disjoint ⟨at' E.S oIh, 32⟩ (workR E.S) :=
    E.disj_scr (.inl (by rw [oIh_eq, oHs_eq]; omega)) (by rw [oIh_eq]; omega) (by rw [oHs_eq]; omega)
  have kI : (below E.SP 144).Disjoint ⟨at' E.S oIh, 32⟩ := E.stk_scr (by rw [oIh_eq]; omega)
  have hM : ∀ t, E.C t → WP isa (Impl.SlhDsa.RISCV64.Sha2.hashM
      (([(lea .a2 .s2 oKp, 64, at' E.S oKp), ([.addi .a2 .s7 0], 16, E.val .s7)] :
        List (List Instr × Nat × Addr)).map fun q => (q.1, q.2.1)) (lea .a2 .s2 oIh)) t E.C := fun t hc =>
    E.hashM_ok r3 r4 r5 r6 (fun q hq' => ⟨(hq q hq').1, (hq q hq').2.1⟩)
      (by rw [hsq]; decide) pctx pmsg (by rw [hsq]; omega) dI cI wI kI
      (E.workFree (by rw [oIh_eq, oKp_eq]; omega) (by rw [oIh_eq, oHs_eq]; omega)) hc fun _ c _ _ => c
  refine relSeq (B₁ := E.C) (B₂ := E.C) (E.padKey_ct h16 (.inl rfl)) (pk padV_ipad) (pk padV_ipad) ?_
  refine relSeq (B₁ := E.C) (B₂ := E.C)
    (E.hashM_ct r3 r4 r5 r6 hq (by rw [hsq]; decide) pctx pmsg (by rw [hsq]; omega) dI
      (lea_moves _ _ _) cI wI kI) hM hM ?_
  refine relSeq (B₁ := E.C) (B₂ := E.C) (E.padKey_ct h16 (.inr rfl)) (pk padV_opad) (pk padV_opad) ?_
  simp only [Impl.SlhDsa.RISCV64.Sha2.imm]
  have m0 := E.mv_imm (d := .a1) (by decide) (show 0 < 2 ^ 31 by decide)
  have m64 := E.mv_imm (d := .a1) (by decide) (show 64 < 2 ^ 31 by decide)
  have m96 := E.mv_imm (d := .a1) (by decide) (show 96 < 2 ^ 31 by decide)
  have mK := E.mv_lea (d := .a2) (by decide) (o := oKp) (by rw [oKp_eq]; omega)
  have l64 := E.mv_imm (d := .a3) (by decide) (show 64 < 2 ^ 31 by decide)
  have l32 := E.mv_imm (d := .a3) (by decide) (show 32 < 2 ^ 31 by decide)
  have mR := E.mv_reg0 (d := .a2) (by decide) r8
  refine relSeq (B₁ := E.HS 0) (B₂ := E.HS 0) E.init_ct (fun _ h => E.init_hs h) (fun _ h => E.init_hs h) ?_
  refine relSeq (B₁ := E.HS (0 + 64)) (B₂ := E.HS (0 + 64))
    (E.upd_ct m0 mK l64 pK (movV_moves _ _) (lea_moves _ _ _) (movV_moves _ _))
    (fun _ h => E.upd_hs m0 mK l64 pK h) (fun _ h => E.upd_hs m0 mK l64 pK h) ?_
  refine relSeq (B₁ := E.HS (0 + 64 + 32)) (B₂ := E.HS (0 + 64 + 32))
    (E.upd_ct m64 dI l32 pI (movV_moves _ _) (lea_moves _ _ _) (movV_moves _ _))
    (fun _ h => E.upd_hs m64 dI l32 pI h) (fun _ h => E.upd_hs m64 dI l32 pI h) ?_
  exact E.fin_ct m96 mR hRc (E.dis_work hRs) hRk (movV_moves _ _) rfl

/-- `hashD` for `n = 16`, with `R` at `s7` or `s8`, in two runs. -/
theorem hashD_ct {p : Spec.SlhDsa.Params} (h16 : p.n = 16)
    (r3 : .s3 ∈ E.R) (r4 : .s4 ∈ E.R) (r5 : .s5 ∈ E.R) (r6 : .s6 ∈ E.R)
    {r : Reg} (hr : r ∈ E.R) (hr2 : r = .s7 ∨ r = .s8)
    (pR : E.Piece (E.val r) 16) (sR : Region.Disjoint ⟨E.val r, 16⟩ ⟨E.S, 65536⟩)
    (pctx : E.Piece (E.val .s5) (E.val .s6).toNat) (pmsg : E.Piece (E.val .s3) (E.val .s4).toNat)
    (hlen : 50 + (E.val .s6).toNat + (E.val .s4).toNat < 2 ^ 64) :
    RelCT isa (fun a b => E.C a ∧ E.C b) (Impl.SlhDsa.RISCV64.Sha2.hashD p r) fun _ _ => True := by
  have oP : Layout.oPkSeed = 704 := rfl
  have oR : Layout.oPkRoot = 736 := rfl
  have oD : Layout.oDigest = 768 := rfl
  have hrp : r ∈ preserved := by rcases hr2 with rfl | rfl <;> decide
  have pB : E.Piece (at' E.S oMb) 68 := E.piece_scr (by rw [oMb_eq, oHs_eq]; omega)
  unfold Impl.SlhDsa.RISCV64.Sha2.hashD
  have e : ([([.addi .a2 r 0], p.n), (lea .a2 .s2 Layout.oPkSeed, p.n), (lea .a2 .s2 Layout.oPkRoot, p.n)] :
      List (List Instr × Nat)) =
      ([([.addi .a2 r 0], 16, E.val r), (lea .a2 .s2 Layout.oPkSeed, 16, at' E.S Layout.oPkSeed),
        (lea .a2 .s2 Layout.oPkRoot, 16, at' E.S Layout.oPkRoot)] : List (List Instr × Nat × Addr)).map
        fun q => (q.1, q.2.1) := by simp [h16]
  rw [e]
  have hq : ∀ q ∈ ([([.addi .a2 r 0], 16, E.val r), (lea .a2 .s2 Layout.oPkSeed, 16, at' E.S Layout.oPkSeed),
      (lea .a2 .s2 Layout.oPkRoot, 16, at' E.S Layout.oPkRoot)] : List (List Instr × Nat × Addr)), E.PieceM q :=
    fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨E.mv_reg0 (by decide) hr, pR, rfl⟩
      · exact ⟨E.mv_lea (d := .a2) (o := Layout.oPkSeed) (by decide) (by rw [oP]; omega),
          E.piece_scr (o := Layout.oPkSeed) (l := 16) (by rw [oP, oHs_eq]; omega), lea_moves .a2 .s2 Layout.oPkSeed⟩
      · exact ⟨E.mv_lea (d := .a2) (o := Layout.oPkRoot) (by decide) (by rw [oR]; omega),
          E.piece_scr (o := Layout.oPkRoot) (l := 16) (by rw [oR, oHs_eq]; omega), lea_moves .a2 .s2 Layout.oPkRoot⟩
  have hsq : ((([([.addi .a2 r 0], 16, E.val r), (lea .a2 .s2 Layout.oPkSeed, 16, at' E.S Layout.oPkSeed),
      (lea .a2 .s2 Layout.oPkRoot, 16, at' E.S Layout.oPkRoot)] : List (List Instr × Nat × Addr)).map
      (·.2.1)).sum) = 48 := rfl
  have dM : E.Mv (lea .a2 .s2 (oMb + 2 * p.n)) .a2 (at' E.S (oMb + 32)) := by
    rw [h16]; exact E.mv_lea (d := .a2) (by decide) (by rw [oMb_eq]; decide)
  have cM : ∀ t, E.C t → Covers [⟨at' E.S (oMb + 32), 32⟩] t.wr := fun _ hc' => E.covers_scr hc' (by rw [oMb_eq]; omega)
  have wM : Region.Disjoint ⟨at' E.S (oMb + 32), 32⟩ (workR E.S) :=
    E.disj_scr (.inl (by rw [oMb_eq, oHs_eq]; omega)) (by rw [oMb_eq]; omega) (by rw [oHs_eq]; omega)
  have kM : (below E.SP 144).Disjoint ⟨at' E.S (oMb + 32), 32⟩ := E.stk_scr (by rw [oMb_eq]; omega)
  have hM : ∀ t, E.C t → WP isa (Impl.SlhDsa.RISCV64.Sha2.hashM
      (([([.addi .a2 r 0], 16, E.val r), (lea .a2 .s2 Layout.oPkSeed, 16, at' E.S Layout.oPkSeed),
        (lea .a2 .s2 Layout.oPkRoot, 16, at' E.S Layout.oPkRoot)] : List (List Instr × Nat × Addr)).map
        fun q => (q.1, q.2.1)) (lea .a2 .s2 (oMb + 2 * p.n))) t E.C := fun t hc =>
    E.hashM_ok r3 r4 r5 r6 (fun q hq' => ⟨(hq q hq').1, (hq q hq').2.1⟩)
      (by rw [hsq]; decide) pctx pmsg (by rw [hsq]; omega) dM cM wM kM
      (E.workFree (by rw [oMb_eq, oKp_eq]; omega) (by rw [oMb_eq, oHs_eq]; omega)) hc fun _ c _ _ => c
  have mg : ∀ t, E.C t → WP isa (.block (Impl.SlhDsa.RISCV64.Sha2.mgfPrep p r)) t E.C :=
    fun t hc => E.mgf_ok h16 hr hrp pR sR hc fun _ c _ _ => c
  refine relSeq (B₁ := E.C) (B₂ := E.C)
    (E.hashM_ct r3 r4 r5 r6 hq (by rw [hsq]; decide) pctx pmsg (by rw [hsq]; omega) dM
      (lea_moves _ _ _) cM wM kM) hM hM ?_
  refine relSeq (B₁ := E.C) (B₂ := E.C) (E.mgf_ct h16 hr2 hr) mg mg ?_
  simp only [Impl.SlhDsa.RISCV64.Sha2.imm, h16]
  have m0 := E.mv_imm (d := .a1) (by decide) (show 0 < 2 ^ 31 by decide)
  have m68 := E.mv_imm (d := .a1) (by decide) (show 68 < 2 ^ 31 by decide)
  have mB := E.mv_lea (d := .a2) (by decide) (o := oMb) (by rw [oMb_eq]; omega)
  have l68 := E.mv_imm (d := .a3) (by decide) (show 68 < 2 ^ 31 by decide)
  have mD := E.mv_lea (d := .a2) (by decide) (o := Layout.oDigest) (by rw [oD]; omega)
  refine relSeq (B₁ := E.HS 0) (B₂ := E.HS 0) E.init_ct (fun _ h => E.init_hs h) (fun _ h => E.init_hs h) ?_
  refine relSeq (B₁ := E.HS (0 + 68)) (B₂ := E.HS (0 + 68))
    (E.upd_ct m0 mB l68 pB (movV_moves _ _) (lea_moves _ _ _) (movV_moves _ _))
    (fun _ h => E.upd_hs m0 mB l68 pB h) (fun _ h => E.upd_hs m0 mB l68 pB h) ?_
  exact E.fin_ct m68 mD (fun _ hc' => E.covers_scr hc' (by rw [oD]; omega))
    (E.disj_scr (.inl (by rw [oD, oHs_eq]; omega)) (by rw [oD]; omega) (by rw [oHs_eq]; omega))
    (E.stk_scr (by rw [oD]; omega)) (movV_moves _ _) (lea_moves _ _ _)

end HEnv

end VG.Proof.SlhDsa.RISCV64.Sha2Hash
