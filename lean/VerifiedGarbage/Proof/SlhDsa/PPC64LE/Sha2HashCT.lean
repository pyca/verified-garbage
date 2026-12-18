module

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Sha2Hash
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TreeBase
public import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.RelSteps
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
public meta import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Sha2Hash
public meta import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TreeBase
public meta import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
public meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.RelSteps
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA (SHA2) on PPC64LE: the hashes of the message, constant time

As on AArch64 (`Proof/SlhDsa/AArch64/Sha2HashCT.lean`): two runs whose
states are both in a context `HEnv.C` (which for `sign` and `verify` holds
of both runs' states) leak the same while the hashes of the message run: the
moves of the streaming functions' arguments access no memory (`moves_ct`),
the padded key and MGF1's seed are checked by the taint analysis from `r19`
(and `R`'s register), and each call of a streaming function by its contract
(`init_rel`, `upd_rel`, `fin_rel`, through SHA-256's PPC64LE streaming
functions' `Verified` proofs), whose arguments both runs' correctness
determines from the context alone.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Sha2Hash

open VG VG.PPC64LE
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout movV)
open VG.Impl.SlhDsa.PPC64LE.Sha2 (oKp oIh oMb oHs oHw)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (relSeq taintR)

/-! ## Moves -/

/-- The instructions the moves of arguments are made of. -/
def moveInstr : Instr → Bool
  | .addi .. | .li .. | .oris .. | .ori .. | .add .. => true
  | _ => false

theorem moveInstr_addrs {i : Instr} (h : moveInstr i = true) (s : State) : isa.addrs i s = [] := by
  cases i <;> first | rfl | simp [moveInstr] at h

theorem movV_moves (d : Reg) (v : Nat) : (movV d v).all moveInstr = true := by
  unfold movV
  split <;> rfl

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

/-! ## The calls -/

/-- A state of the context whose streaming state has absorbed `c` bytes. -/
def HS (c : Nat) (t : State) : Prop := E.C t ∧ ∃ m, Spec.Sha256.Repr t.mem (at' E.S oHs) m ∧ m.length = c

/-- After the arguments of a call of `update`. -/
abbrev UB (A : Addr) (l c : Nat) (s : State) : Prop :=
  E.C s ∧ s.gpr .r3 = at' E.S oHs ∧ s.gpr .r4 = BitVec.ofNat 64 c ∧ s.gpr .r5 = A ∧
    s.gpr .r6 = BitVec.ofNat 64 l ∧ s.gpr .r7 = at' E.S oHw

theorem upd_args {cnt src len : List Instr} {c l : Nat} {A : Addr}
    (h4 : E.Mv cnt .r4 (BitVec.ofNat 64 c)) (h5 : E.Mv src .r5 A) (h6 : E.Mv len .r6 (BitVec.ofNat 64 l))
    {t : State} (hc : E.C t) :
    WP isa (.block (([.addi .r3 .r19 oHs] : List Instr) ++ cnt ++ src ++ len ++
      ([.addi .r7 .r19 oHw] : List Instr))) t (E.UB A l c) := by
  have e : [Instr.addi .r3 .r19 oHs] ++ cnt ++ src ++ len ++ [Instr.addi .r7 .r19 oHw] =
      ([([.addi .r3 .r19 oHs], .r3, at' E.S oHs), (cnt, .r4, BitVec.ofNat 64 c), (src, .r5, A),
        (len, .r6, BitVec.ofNat 64 l), ([.addi .r7 .r19 oHw], .r7, at' E.S oHw)] :
        List (List Instr × Reg × BitVec 64)).flatMap (·.1) := by simp
  rw [e]
  refine WP.mono (E.mvs _ (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact E.mv_lea (d := .r3) (by decide) (by rw [oHs_eq]; decide)
    · exact h4
    · exact h5
    · exact h6
    · exact E.mv_lea (d := .r7) (by decide) (by rw [oHw_eq]; decide))
    (by simp only [List.map_cons, List.map_nil]; decide) hc) fun t₁ ⟨c₁, _, hv⟩ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hv
  obtain ⟨e3, e4, e5, e6, e7⟩ := hv
  exact ⟨c₁, e3, e4, e5, e6, e7⟩

theorem upd_pre {A : Addr} {l c : Nat} (hp : E.Piece A l) {s : State} (h : E.UB A l c s) :
    Proof.Sha256.updatePPC64LE.pre
      (s.callEntry.withRegions [⟨A, l⟩] [⟨at' E.S oHs, 96⟩, ⟨at' E.S oHw, 160⟩]) := by
  obtain ⟨hc, e3, -, e5, e6, e7⟩ := h
  have c3 : s.callEntry.gpr .r3 = at' E.S oHs := (State.callEntry_gpr _ (by decide)).trans e3
  have c5 : s.callEntry.gpr .r5 = A := (State.callEntry_gpr _ (by decide)).trans e5
  have c6 : (s.callEntry.gpr .r6).toNat = l := by
    rw [State.callEntry_gpr _ (by decide), e6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp.len]
  have c7 : s.callEntry.gpr .r7 = at' E.S oHw := (State.callEntry_gpr _ (by decide)).trans e7
  simp only [Proof.Sha256.updatePPC64LE, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
    State.withRegions_sp, State.callEntry_sp, c3, c5, c6, c7, E.sp hc]
  exact ⟨trivial, trivial, E.st_sc, hp.work.sub_right E.st_sub, hp.work.sub_right E.sc_sub, E.sp48, E.stk_st, hp.stk,
    E.stk_sc⟩

/-- A call of `update`, in two runs. -/
theorem upd_rel {A : Addr} {l c : Nat} (hp : E.Piece A l) :
    RelCT isa (fun a b => E.UB A l c a ∧ E.UB A l c b)
      (.call "vg_sha256_update_scratch" Impl.Sha256.PPC64LE.Stream.update) fun _ _ => True :=
  RelCT.call Proof.Sha256.PPC64LE.Stream.Update.update_verified.1
    Proof.Sha256.PPC64LE.Stream.Update.update_verified.2.1 [⟨A, l⟩] [⟨at' E.S oHs, 96⟩, ⟨at' E.S oHw, 160⟩]
    fun s₁ s₂ ⟨h₁, h₂⟩ => by
      have cv : ∀ {s : State}, E.UB A l c s →
          PPC64LE.Covers ([⟨A, l⟩] ++ [⟨at' E.S oHs, 96⟩, ⟨at' E.S oHw, 160⟩]) (s.rd ++ s.wr) ∧
          PPC64LE.Covers [⟨at' E.S oHs, 96⟩, ⟨at' E.S oHw, 160⟩] s.wr := fun h =>
        ⟨covers_cons (hp.cov _ h.1) (covers_cons (E.covers_scr' (l := 96) h.1 (by rw [oHs_eq]; omega))
          (E.covers_scr' (l := 160) h.1 (by rw [oHw_eq]; omega))),
          covers_cons (E.covers_scr (l := 96) h.1 (by rw [oHs_eq]; omega))
            (E.covers_scr (l := 160) h.1 (by rw [oHw_eq]; omega))⟩
      refine ⟨E.upd_pre hp h₁, E.upd_pre hp h₂, ?_, (cv h₁).1, (cv h₁).2, (cv h₂).1, (cv h₂).2⟩
      simp only [Proof.Sha256.updatePPC64LE, State.withRegions_gpr, State.withRegions_sp, State.callEntry_sp,
        State.callEntry_gpr s₁ (r := .r3) (by decide), State.callEntry_gpr s₂ (r := .r3) (by decide),
        State.callEntry_gpr s₁ (r := .r4) (by decide), State.callEntry_gpr s₂ (r := .r4) (by decide),
        State.callEntry_gpr s₁ (r := .r5) (by decide), State.callEntry_gpr s₂ (r := .r5) (by decide),
        State.callEntry_gpr s₁ (r := .r6) (by decide), State.callEntry_gpr s₂ (r := .r6) (by decide),
        State.callEntry_gpr s₁ (r := .r7) (by decide), State.callEntry_gpr s₂ (r := .r7) (by decide),
        h₁.2.1, h₂.2.1, h₁.2.2.1, h₂.2.2.1, h₁.2.2.2.1, h₂.2.2.2.1, h₁.2.2.2.2.1, h₂.2.2.2.2.1, h₁.2.2.2.2.2,
        h₂.2.2.2.2.2, E.sp h₁.1, E.sp h₂.1]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- A call of `update`, from a state of `HS`. -/
theorem upd_hs {cnt src len : List Instr} {c l : Nat} {A : Addr}
    (h4 : E.Mv cnt .r4 (BitVec.ofNat 64 c)) (h5 : E.Mv src .r5 A) (h6 : E.Mv len .r6 (BitVec.ofNat 64 l))
    (hp : E.Piece A l) {t : State} (ht : E.HS c t) :
    WP isa (Impl.SlhDsa.PPC64LE.Sha2.sUpd cnt src len) t (E.HS (c + l)) := by
  obtain ⟨hc, m, hR, hm⟩ := ht
  exact E.upd_ok h4 h5 h6 hp hc hR hm fun t' c' hR' _ =>
    ⟨c', _, hR', by rw [List.length_append, bytesAt_len, hm]⟩

/-- A call of `update`, in two runs. -/
theorem upd_ct {cnt src len : List Instr} {c l : Nat} {A : Addr}
    (h4 : E.Mv cnt .r4 (BitVec.ofNat 64 c)) (h5 : E.Mv src .r5 A) (h6 : E.Mv len .r6 (BitVec.ofNat 64 l))
    (hp : E.Piece A l) (m4 : cnt.all moveInstr = true) (m5 : src.all moveInstr = true)
    (m6 : len.all moveInstr = true) :
    RelCT isa (fun a b => E.HS c a ∧ E.HS c b) (Impl.SlhDsa.PPC64LE.Sha2.sUpd cnt src len) fun _ _ => True :=
  relSeq (B₁ := E.UB A l c) (B₂ := E.UB A l c)
    (moves_ct (by simp only [List.all_append, m4, m5, m6]; rfl))
    (fun _ ha => E.upd_args h4 h5 h6 ha.1) (fun _ hb => E.upd_args h4 h5 h6 hb.1) (E.upd_rel hp)

theorem init_args {t : State} (hc : E.C t) :
    WP isa (.block [.addi .r3 .r19 oHs]) t fun t₁ => E.C t₁ ∧ t₁.gpr .r3 = at' E.S oHs :=
  VG.Proof.X25519.PPC64LE.wp_addi (by decide) (show oHs < 2 ^ 15 by rw [oHs_eq]; decide) fun t₁ u₁ =>
    WP.block_nil ⟨E.ctx_only hc (Only.ofUpd u₁) (by decide), by rw [u₁.gpr, E.r19 hc]⟩

/-- `init`, in two runs. -/
theorem init_ct : RelCT isa (fun a b => E.C a ∧ E.C b) Impl.SlhDsa.PPC64LE.Sha2.sInit fun _ _ => True :=
  relSeq (B₁ := fun t => E.C t ∧ t.gpr .r3 = at' E.S oHs) (B₂ := fun t => E.C t ∧ t.gpr .r3 = at' E.S oHs)
    (moves_ct rfl) (fun _ h => E.init_args h) (fun _ h => E.init_args h)
    (RelCT.call Proof.Sha256.PPC64LE.Stream.init_verified.1 Proof.Sha256.PPC64LE.Stream.init_verified.2.1
      [] [⟨at' E.S oHs, 96⟩] fun s₁ s₂ ⟨⟨c₁, d₁⟩, ⟨c₂, d₂⟩⟩ => by
        have g₁ : s₁.callEntry.gpr .r3 = at' E.S oHs := (State.callEntry_gpr _ (by decide)).trans d₁
        have g₂ : s₂.callEntry.gpr .r3 = at' E.S oHs := (State.callEntry_gpr _ (by decide)).trans d₂
        refine ⟨⟨rfl, by simp [g₁]⟩, ⟨rfl, by simp [g₂]⟩, ?_,
          covers_wr (E.covers_scr (l := 96) c₁ (by rw [oHs_eq]; omega)),
          E.covers_scr (l := 96) c₁ (by rw [oHs_eq]; omega),
          covers_wr (E.covers_scr (l := 96) c₂ (by rw [oHs_eq]; omega)),
          E.covers_scr (l := 96) c₂ (by rw [oHs_eq]; omega)⟩
        simp only [Proof.Sha256.initFromPPC64LE, State.withRegions_gpr, State.withRegions_sp, State.callEntry_sp,
          g₁, g₂, E.sp c₁, E.sp c₂]
        exact ⟨trivial, trivial⟩)

/-- `init`, to `HS 0`. -/
theorem init_hs {t : State} (hc : E.C t) : WP isa Impl.SlhDsa.PPC64LE.Sha2.sInit t (E.HS 0) :=
  E.init_ok hc fun _ c' hR _ => ⟨c', [], hR, rfl⟩

/-- After the arguments of a call of `finalize`. -/
abbrev FB (D : Addr) (c : Nat) (s : State) : Prop :=
  E.C s ∧ s.gpr .r3 = at' E.S oHs ∧ s.gpr .r4 = BitVec.ofNat 64 c ∧ s.gpr .r5 = D ∧ s.gpr .r6 = at' E.S oHw

theorem fin_args {cnt dst : List Instr} {c : Nat} {D : Addr}
    (h4 : E.Mv cnt .r4 (BitVec.ofNat 64 c)) (h5 : E.Mv dst .r5 D) {t : State} (hc : E.C t) :
    WP isa (.block (([.addi .r3 .r19 oHs] : List Instr) ++ cnt ++ dst ++ ([.addi .r6 .r19 oHw] : List Instr))) t
      (E.FB D c) := by
  have e : [Instr.addi .r3 .r19 oHs] ++ cnt ++ dst ++ [Instr.addi .r6 .r19 oHw] =
      ([([.addi .r3 .r19 oHs], .r3, at' E.S oHs), (cnt, .r4, BitVec.ofNat 64 c), (dst, .r5, D),
        ([.addi .r6 .r19 oHw], .r6, at' E.S oHw)] : List (List Instr × Reg × BitVec 64)).flatMap (·.1) := by simp
  rw [e]
  refine WP.mono (E.mvs _ (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact E.mv_lea (d := .r3) (by decide) (by rw [oHs_eq]; decide)
    · exact h4
    · exact h5
    · exact E.mv_lea (d := .r6) (by decide) (by rw [oHw_eq]; decide))
    (by simp only [List.map_cons, List.map_nil]; decide) hc) fun t₁ ⟨c₁, _, hv⟩ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hv
  obtain ⟨e3, e4, e5, e6⟩ := hv
  exact ⟨c₁, e3, e4, e5, e6⟩

theorem fin_pre {D : Addr} {c : Nat} (hDw : Region.Disjoint ⟨D, 32⟩ (workR E.S))
    (hDk : (below E.SP 48).Disjoint ⟨D, 32⟩) {s : State} (h : E.FB D c s) :
    Proof.Sha256.finalizePPC64LE.pre
      (s.callEntry.withRegions [] [⟨at' E.S oHs, 96⟩, ⟨D, 32⟩, ⟨at' E.S oHw, 160⟩]) := by
  obtain ⟨hc, e3, -, e5, e6⟩ := h
  have c3 : s.callEntry.gpr .r3 = at' E.S oHs := (State.callEntry_gpr _ (by decide)).trans e3
  have c5 : s.callEntry.gpr .r5 = D := (State.callEntry_gpr _ (by decide)).trans e5
  have c6 : s.callEntry.gpr .r6 = at' E.S oHw := (State.callEntry_gpr _ (by decide)).trans e6
  simp only [Proof.Sha256.finalizePPC64LE, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
    State.withRegions_sp, State.callEntry_sp, c3, c5, c6, E.sp hc]
  exact ⟨trivial, trivial, (hDw.sub_right E.st_sub).symm, E.st_sc, hDw.sub_right E.sc_sub, E.sp48, E.stk_st, hDk,
    E.stk_sc⟩

/-- A call of `finalize`, in two runs. -/
theorem fin_rel {D : Addr} {c : Nat} (hDc : ∀ t, E.C t → PPC64LE.Covers [⟨D, 32⟩] t.wr)
    (hDw : Region.Disjoint ⟨D, 32⟩ (workR E.S)) (hDk : (below E.SP 48).Disjoint ⟨D, 32⟩) :
    RelCT isa (fun a b => E.FB D c a ∧ E.FB D c b)
      (.call "vg_sha256_finalize_scratch" Impl.Sha256.PPC64LE.Stream.finalize) fun _ _ => True :=
  RelCT.call Proof.Sha256.PPC64LE.Stream.Finalize.finalize_verified.1
    Proof.Sha256.PPC64LE.Stream.Finalize.finalize_verified.2.1 [] [⟨at' E.S oHs, 96⟩, ⟨D, 32⟩, ⟨at' E.S oHw, 160⟩]
    fun s₁ s₂ ⟨h₁, h₂⟩ => by
      have cv : ∀ {s : State}, E.FB D c s →
          PPC64LE.Covers [⟨at' E.S oHs, 96⟩, ⟨D, 32⟩, ⟨at' E.S oHw, 160⟩] s.wr := fun h =>
        covers_cons (E.covers_scr (l := 96) h.1 (by rw [oHs_eq]; omega))
          (covers_cons (hDc _ h.1) (E.covers_scr (l := 160) h.1 (by rw [oHw_eq]; omega)))
      refine ⟨E.fin_pre hDw hDk h₁, E.fin_pre hDw hDk h₂, ?_, covers_wr (cv h₁), cv h₁, covers_wr (cv h₂), cv h₂⟩
      simp only [Proof.Sha256.finalizePPC64LE, State.withRegions_gpr, State.withRegions_sp, State.callEntry_sp,
        State.callEntry_gpr s₁ (r := .r3) (by decide), State.callEntry_gpr s₂ (r := .r3) (by decide),
        State.callEntry_gpr s₁ (r := .r4) (by decide), State.callEntry_gpr s₂ (r := .r4) (by decide),
        State.callEntry_gpr s₁ (r := .r5) (by decide), State.callEntry_gpr s₂ (r := .r5) (by decide),
        State.callEntry_gpr s₁ (r := .r6) (by decide), State.callEntry_gpr s₂ (r := .r6) (by decide),
        h₁.2.1, h₂.2.1, h₁.2.2.1, h₂.2.2.1, h₁.2.2.2.1, h₂.2.2.2.1, h₁.2.2.2.2, h₂.2.2.2.2, E.sp h₁.1, E.sp h₂.1]
      exact ⟨trivial, trivial, trivial, trivial, trivial⟩

/-- A call of `finalize`, in two runs. -/
theorem fin_ct {cnt dst : List Instr} {c : Nat} {D : Addr}
    (h4 : E.Mv cnt .r4 (BitVec.ofNat 64 c)) (h5 : E.Mv dst .r5 D) (hDc : ∀ t, E.C t → PPC64LE.Covers [⟨D, 32⟩] t.wr)
    (hDw : Region.Disjoint ⟨D, 32⟩ (workR E.S)) (hDk : (below E.SP 48).Disjoint ⟨D, 32⟩)
    (m4 : cnt.all moveInstr = true) (m5 : dst.all moveInstr = true) :
    RelCT isa (fun a b => E.HS c a ∧ E.HS c b) (Impl.SlhDsa.PPC64LE.Sha2.sFin cnt dst) fun _ _ => True :=
  relSeq (B₁ := E.FB D c) (B₂ := E.FB D c)
    (moves_ct (by simp only [List.all_append, m4, m5]; rfl))
    (fun _ ha => E.fin_args h4 h5 ha.1) (fun _ hb => E.fin_args h4 h5 hb.1) (E.fin_rel hDc hDw hDk)

/-! ## Pieces and `M′` -/

/-- What a piece of a message needs for the constant-time proof: its moves,
its region, and that its moves access no memory. -/
abbrev PieceM (q : List Instr × Nat × Addr) : Prop :=
  E.Mv q.1 .r5 q.2.2 ∧ E.Piece q.2.2 q.2.1 ∧ q.1.all moveInstr = true

theorem pieces_ct (qs : List (List Instr × Nat × Addr)) :
    ∀ (c : Nat) {K : Prog isa}, (∀ q ∈ qs, E.PieceM q) → c + (qs.map (·.2.1)).sum < 2 ^ 32 →
    RelCT isa (fun a b => E.HS (c + (qs.map (·.2.1)).sum) a ∧ E.HS (c + (qs.map (·.2.1)).sum) b) K
      (fun _ _ => True) →
    RelCT isa (fun a b => E.HS c a ∧ E.HS c b)
      (Impl.SlhDsa.PPC64LE.Sha2.sPieces c (qs.map fun q => (q.1, q.2.1)) K) fun _ _ => True := by
  induction qs with
  | nil =>
    intro c K _ _ hK
    simp only [List.map_nil, Impl.SlhDsa.PPC64LE.Sha2.sPieces]
    simpa using hK
  | cons q qs ih =>
    obtain ⟨a, l, A⟩ := q
    intro c K hq hsum hK
    obtain ⟨hmv, hp, hm⟩ := hq (a, l, A) List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at hsum hK
    simp only [List.map_cons, Impl.SlhDsa.PPC64LE.Sha2.sPieces, Impl.SlhDsa.PPC64LE.Sha2.imm]
    have m4 := E.mv_imm (d := .r4) (by decide) (show c < 2 ^ 32 by omega)
    have m6 := E.mv_imm (d := .r6) (by decide) (show l < 2 ^ 32 by omega)
    refine relSeq (B₁ := E.HS (c + l)) (B₂ := E.HS (c + l))
      (E.upd_ct m4 hmv m6 hp (movV_moves _ _) hm (movV_moves _ _))
      (fun _ h => E.upd_hs m4 hmv m6 hp h) (fun _ h => E.upd_hs m4 hmv m6 hp h)
      (ih (c + l) (fun q hq' => hq q (List.mem_cons_of_mem _ hq')) (by omega) (by rw [Nat.add_assoc]; exact hK))

theorem mov_moves (d r : Reg) : [Impl.SlhDsa.PPC64LE.Thash4.mov d r].all moveInstr = true := rfl

/-- `hashM`, in two runs. -/
theorem hashM_ct (r20 : .r20 ∈ E.R) (r21 : .r21 ∈ E.R) (r22 : .r22 ∈ E.R) (r23 : .r23 ∈ E.R)
    {qs : List (List Instr × Nat × Addr)} (hq : ∀ q ∈ qs, E.PieceM q) (hsum : (qs.map (·.2.1)).sum + 2 < 2 ^ 15)
    (pctx : E.Piece (E.val .r22) (E.val .r23).toNat) (pmsg : E.Piece (E.val .r20) (E.val .r21).toNat)
    (hlen : (qs.map (·.2.1)).sum + 2 + (E.val .r23).toNat + (E.val .r21).toNat < 2 ^ 64)
    {dst : List Instr} {D : Addr} (hdst : E.Mv dst .r5 D) (hdm : dst.all moveInstr = true)
    (hDc : ∀ t, E.C t → PPC64LE.Covers [⟨D, 32⟩] t.wr)
    (hDw : Region.Disjoint ⟨D, 32⟩ (workR E.S)) (hDk : (below E.SP 48).Disjoint ⟨D, 32⟩) :
    RelCT isa (fun a b => E.C a ∧ E.C b)
      (Impl.SlhDsa.PPC64LE.Sha2.hashM (qs.map fun q => (q.1, q.2.1)) dst) fun _ _ => True := by
  have es : ((qs.map fun q => (q.1, q.2.1)).map Prod.snd).sum = (qs.map (·.2.1)).sum := by
    simp only [List.map_map, Function.comp_def]
  have phdr : E.Piece (at' E.S Layout.oHdr) 2 := E.piece_scr (by rw [oHs_eq]; decide)
  generalize hcs : (qs.map (·.2.1)).sum = c at hsum hlen
  have hl23 := (E.val .r23).isLt
  have hl21 := (E.val .r21).isLt
  unfold Impl.SlhDsa.PPC64LE.Sha2.hashM
  simp only [es, hcs]
  refine relSeq (B₁ := E.HS 0) (B₂ := E.HS 0) E.init_ct (fun _ h => E.init_hs h) (fun _ h => E.init_hs h) ?_
  refine E.pieces_ct qs 0 (fun q hq' => hq q hq') (by omega) ?_
  rw [Nat.zero_add, hcs]
  simp only [Impl.SlhDsa.PPC64LE.Sha2.imm]
  -- the moves
  have mh4 := E.mv_imm (d := .r4) (by decide) (show c < 2 ^ 32 by omega)
  have mh5 := E.mv_lea (d := .r5) (by decide) (o := Layout.oHdr) (by decide)
  have mh6 := E.mv_imm (d := .r6) (by decide) (show 2 < 2 ^ 32 by omega)
  have mc4 := E.mv_imm (d := .r4) (by decide) (show c + 2 < 2 ^ 32 by omega)
  have mc5 := E.mv_reg0 (d := .r5) (by decide) (by decide) r22
  have mc6 : E.Mv [Impl.SlhDsa.PPC64LE.Thash4.mov .r6 .r23] .r6 (BitVec.ofNat 64 (E.val .r23).toNat) := by
    rw [ofNat_toNat64]; exact E.mv_reg0 (d := .r6) (by decide) (by decide) r23
  have mm4 : E.Mv [.addi .r4 .r23 (c + 2)] .r4 (BitVec.ofNat 64 (c + 2 + (E.val .r23).toNat)) := by
    have := E.mv_reg (d := .r4) (by decide) (by decide) r23 (c := c + 2) (by omega)
    have ev : E.val .r23 + BitVec.ofNat 64 (c + 2) = BitVec.ofNat 64 (c + 2 + (E.val .r23).toNat) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rwa [ev] at this
  have mm5 := E.mv_reg0 (d := .r5) (by decide) (by decide) r20
  have mm6 : E.Mv [Impl.SlhDsa.PPC64LE.Thash4.mov .r6 .r21] .r6 (BitVec.ofNat 64 (E.val .r21).toNat) := by
    rw [ofNat_toNat64]; exact E.mv_reg0 (d := .r6) (by decide) (by decide) r21
  have mf4 : E.Mv [.addi .r4 .r23 (c + 2), .add .r4 .r4 .r21] .r4
      (BitVec.ofNat 64 (c + 2 + (E.val .r23).toNat + (E.val .r21).toNat)) := by
    have := E.mv_sum (c := c + 2) (by omega) r23 r21
    have ev : E.val .r23 + BitVec.ofNat 64 (c + 2) + E.val .r21 =
        BitVec.ofNat 64 (c + 2 + (E.val .r23).toNat + (E.val .r21).toNat) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rwa [ev] at this
  refine relSeq (B₁ := E.HS (c + 2)) (B₂ := E.HS (c + 2))
    (E.upd_ct mh4 mh5 mh6 phdr (movV_moves _ _) rfl (movV_moves _ _))
    (fun _ h => E.upd_hs mh4 mh5 mh6 phdr h) (fun _ h => E.upd_hs mh4 mh5 mh6 phdr h) ?_
  refine relSeq (B₁ := E.HS (c + 2 + (E.val .r23).toNat)) (B₂ := E.HS (c + 2 + (E.val .r23).toNat))
    (E.upd_ct mc4 mc5 mc6 pctx (movV_moves _ _) rfl rfl)
    (fun _ h => E.upd_hs mc4 mc5 mc6 pctx h) (fun _ h => E.upd_hs mc4 mc5 mc6 pctx h) ?_
  refine relSeq (B₁ := E.HS (c + 2 + (E.val .r23).toNat + (E.val .r21).toNat))
    (B₂ := E.HS (c + 2 + (E.val .r23).toNat + (E.val .r21).toNat))
    (E.upd_ct mm4 mm5 mm6 pmsg rfl rfl rfl)
    (fun _ h => E.upd_hs mm4 mm5 mm6 pmsg h) (fun _ h => E.upd_hs mm4 mm5 mm6 pmsg h) ?_
  exact E.fin_ct mf4 hdst hDc hDw hDk rfl hdm

/-! ## The blocks of the hashes -/

/-- The two blocks of the padded key, in two runs. -/
theorem padKey_ct {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {w : BitVec 16} (hw : w = 0x3636 ∨ w = 0x5c5c) :
    RelCT isa (fun a b => E.C a ∧ E.C b) (.block (Impl.SlhDsa.PPC64LE.Sha2.padKey p w)) fun _ _ => True := by
  have hr : ∀ x y, E.C x ∧ E.C y → x.sp = y.sp ∧ ∀ r ∈ [Reg.r19], x.gpr r = y.gpr r := fun x y ⟨hx, hy⟩ =>
    ⟨by rw [E.sp hx, E.sp hy], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [E.r19 hx, E.r19 hy]⟩
  rw [padKey_eq h16]
  rcases hw with rfl | rfl <;> exact taintR _ hr (by taint_decide)

/-- MGF1's seed, in two runs. -/
theorem mgf_ct {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {r : Reg} (hr : r = .r24 ∨ r = .r25) (hR : r ∈ E.R) :
    RelCT isa (fun a b => E.C a ∧ E.C b) (.block (Impl.SlhDsa.PPC64LE.Sha2.mgfPrep p r)) fun _ _ => True := by
  have h : ∀ x y, E.C x ∧ E.C y → x.sp = y.sp ∧ ∀ q ∈ [Reg.r19, r], x.gpr q = y.gpr q := fun x y ⟨hx, hy⟩ =>
    ⟨by rw [E.sp hx, E.sp hy], fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [E.r19 hx, E.r19 hy]
      · rw [E.cst hx _ hR, E.cst hy _ hR]⟩
  rw [mgfPrep_eq h16]
  rcases hr with rfl | rfl <;> exact taintR _ h (by taint_decide)

/-! ## `R` and the digest -/

/-- `hashR` (`n = 16`), in two runs. -/
theorem hashR_ct {p : Spec.SlhDsa.Params} (h16 : p.n = 16)
    (r20 : .r20 ∈ E.R) (r21 : .r21 ∈ E.R) (r22 : .r22 ∈ E.R) (r23 : .r23 ∈ E.R) (r24 : .r24 ∈ E.R)
    (r25 : .r25 ∈ E.R)
    (prnd : E.Piece (E.val .r24) 16) (pctx : E.Piece (E.val .r22) (E.val .r23).toNat)
    (pmsg : E.Piece (E.val .r20) (E.val .r21).toNat)
    (hlen : 82 + (E.val .r23).toNat + (E.val .r21).toNat < 2 ^ 64)
    (hRc : ∀ t, E.C t → PPC64LE.Covers [⟨E.val .r25, 32⟩] t.wr) (hRs : Region.Disjoint ⟨E.val .r25, 32⟩ ⟨E.S, 65536⟩)
    (hRk : (below E.SP 48).Disjoint ⟨E.val .r25, 32⟩) :
    RelCT isa (fun a b => E.C a ∧ E.C b) (Impl.SlhDsa.PPC64LE.Sha2.hashR p) fun _ _ => True := by
  have pK : E.Piece (at' E.S oKp) 64 := E.piece_scr (by decide)
  have pI : E.Piece (at' E.S oIh) 32 := E.piece_scr (by decide)
  have pk : ∀ {w : BitVec 16} {pb : Byte}, (∀ i < 8, (repV w).extractLsb' (8 * i) 8 = pb) → ∀ t, E.C t →
      WP isa (.block (Impl.SlhDsa.PPC64LE.Sha2.padKey p w)) t E.C := fun hpb t hc =>
    E.padKey_ok h16 hpb hc rfl fun _ c _ _ => c
  have l23 := (E.val .r23).isLt
  have l21 := (E.val .r21).isLt
  unfold Impl.SlhDsa.PPC64LE.Sha2.hashR
  have e : ([([.addi .r5 .r19 oKp], 64), ([Impl.SlhDsa.PPC64LE.Thash4.mov .r5 .r24], p.n)] :
      List (List Instr × Nat)) =
      ([([.addi .r5 .r19 oKp], 64, at' E.S oKp), ([Impl.SlhDsa.PPC64LE.Thash4.mov .r5 .r24], 16, E.val .r24)] :
        List (List Instr × Nat × Addr)).map fun q => (q.1, q.2.1) := by simp [h16]
  rw [e]
  have hq : ∀ q ∈ ([([.addi .r5 .r19 oKp], 64, at' E.S oKp), ([Impl.SlhDsa.PPC64LE.Thash4.mov .r5 .r24], 16,
      E.val .r24)] : List (List Instr × Nat × Addr)), E.PieceM q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨E.mv_lea (d := .r5) (o := oKp) (by decide) (by decide), pK, rfl⟩
    · exact ⟨E.mv_reg0 (by decide) (by decide) r24, prnd, rfl⟩
  have hsq : ((([([.addi .r5 .r19 oKp], 64, at' E.S oKp), ([Impl.SlhDsa.PPC64LE.Thash4.mov .r5 .r24], 16,
      E.val .r24)] : List (List Instr × Nat × Addr)).map (·.2.1)).sum) = 80 := rfl
  have dI : E.Mv [.addi .r5 .r19 oIh] .r5 (at' E.S oIh) := E.mv_lea (d := .r5) (by decide) (by decide)
  have cI : ∀ t, E.C t → PPC64LE.Covers [⟨at' E.S oIh, 32⟩] t.wr :=
    fun _ hc' => E.covers_scr hc' (by rw [oIh_eq]; omega)
  have wI : Region.Disjoint ⟨at' E.S oIh, 32⟩ (workR E.S) :=
    E.disj_scr (.inl (by decide)) (by rw [oIh_eq]; omega) (by rw [oHs_eq]; omega)
  have kI : (below E.SP 48).Disjoint ⟨at' E.S oIh, 32⟩ := E.stk_scr (by rw [oIh_eq]; omega)
  have hM : ∀ t, E.C t → WP isa (Impl.SlhDsa.PPC64LE.Sha2.hashM
      (([([.addi .r5 .r19 oKp], 64, at' E.S oKp), ([Impl.SlhDsa.PPC64LE.Thash4.mov .r5 .r24], 16, E.val .r24)] :
        List (List Instr × Nat × Addr)).map fun q => (q.1, q.2.1)) [.addi .r5 .r19 oIh]) t E.C := fun t hc =>
    E.hashM_ok r20 r21 r22 r23 (fun q hq' => ⟨(hq q hq').1, (hq q hq').2.1⟩)
      (by rw [hsq]; decide) pctx pmsg (by rw [hsq]; omega) dI cI wI kI
      (E.workFree (by decide) (by decide)) hc fun _ c _ _ => c
  refine relSeq (B₁ := E.C) (B₂ := E.C) (E.padKey_ct h16 (.inl rfl)) (pk repV_ipad) (pk repV_ipad) ?_
  refine relSeq (B₁ := E.C) (B₂ := E.C)
    (E.hashM_ct r20 r21 r22 r23 hq (by rw [hsq]; decide) pctx pmsg (by rw [hsq]; omega) dI rfl cI wI kI) hM hM ?_
  refine relSeq (B₁ := E.C) (B₂ := E.C) (E.padKey_ct h16 (.inr rfl)) (pk repV_opad) (pk repV_opad) ?_
  simp only [Impl.SlhDsa.PPC64LE.Sha2.imm]
  have m0 := E.mv_imm (d := .r4) (by decide) (show 0 < 2 ^ 32 by decide)
  have m64 := E.mv_imm (d := .r4) (by decide) (show 64 < 2 ^ 32 by decide)
  have m96 := E.mv_imm (d := .r4) (by decide) (show 96 < 2 ^ 32 by decide)
  have mK := E.mv_lea (d := .r5) (by decide) (o := oKp) (by decide)
  have l64 := E.mv_imm (d := .r6) (by decide) (show 64 < 2 ^ 32 by decide)
  have l32 := E.mv_imm (d := .r6) (by decide) (show 32 < 2 ^ 32 by decide)
  have mR := E.mv_reg0 (d := .r5) (by decide) (by decide) r25
  refine relSeq (B₁ := E.HS 0) (B₂ := E.HS 0) E.init_ct (fun _ h => E.init_hs h) (fun _ h => E.init_hs h) ?_
  refine relSeq (B₁ := E.HS (0 + 64)) (B₂ := E.HS (0 + 64))
    (E.upd_ct m0 mK l64 pK (movV_moves _ _) rfl (movV_moves _ _))
    (fun _ h => E.upd_hs m0 mK l64 pK h) (fun _ h => E.upd_hs m0 mK l64 pK h) ?_
  refine relSeq (B₁ := E.HS (0 + 64 + 32)) (B₂ := E.HS (0 + 64 + 32))
    (E.upd_ct m64 dI l32 pI (movV_moves _ _) rfl (movV_moves _ _))
    (fun _ h => E.upd_hs m64 dI l32 pI h) (fun _ h => E.upd_hs m64 dI l32 pI h) ?_
  exact E.fin_ct m96 mR hRc (E.dis_work hRs) hRk (movV_moves _ _) rfl

/-- `hashD` (`n = 16`), in two runs. -/
theorem hashD_ct {p : Spec.SlhDsa.Params} (h16 : p.n = 16)
    (r20 : .r20 ∈ E.R) (r21 : .r21 ∈ E.R) (r22 : .r22 ∈ E.R) (r23 : .r23 ∈ E.R)
    {r : Reg} (hr : r ∈ E.R) (hr2 : r = .r24 ∨ r = .r25)
    (pR : E.Piece (E.val r) 16) (sR : Region.Disjoint ⟨E.val r, 16⟩ ⟨E.S, 65536⟩)
    (pctx : E.Piece (E.val .r22) (E.val .r23).toNat) (pmsg : E.Piece (E.val .r20) (E.val .r21).toNat)
    (hlen : 50 + (E.val .r23).toNat + (E.val .r21).toNat < 2 ^ 64) :
    RelCT isa (fun a b => E.C a ∧ E.C b) (Impl.SlhDsa.PPC64LE.Sha2.hashD p r) fun _ _ => True := by
  have oD : Layout.oDigest = 1792 := rfl
  have hr7 : r ≠ .r7 := by rcases hr2 with rfl | rfl <;> decide
  have hr0 : r ≠ .r0 := by rcases hr2 with rfl | rfl <;> decide
  have pB : E.Piece (at' E.S oMb) 68 := E.piece_scr (by decide)
  unfold Impl.SlhDsa.PPC64LE.Sha2.hashD
  have e : ([([Impl.SlhDsa.PPC64LE.Thash4.mov .r5 r], p.n), ([.addi .r5 .r19 Layout.oPkSeed], p.n),
      ([.addi .r5 .r19 Layout.oPkRoot], p.n)] : List (List Instr × Nat)) =
      ([([Impl.SlhDsa.PPC64LE.Thash4.mov .r5 r], 16, E.val r),
        ([.addi .r5 .r19 Layout.oPkSeed], 16, at' E.S Layout.oPkSeed),
        ([.addi .r5 .r19 Layout.oPkRoot], 16, at' E.S Layout.oPkRoot)] : List (List Instr × Nat × Addr)).map
        fun q => (q.1, q.2.1) := by simp [h16]
  rw [e]
  have hq : ∀ q ∈ ([([Impl.SlhDsa.PPC64LE.Thash4.mov .r5 r], 16, E.val r),
      ([.addi .r5 .r19 Layout.oPkSeed], 16, at' E.S Layout.oPkSeed),
      ([.addi .r5 .r19 Layout.oPkRoot], 16, at' E.S Layout.oPkRoot)] : List (List Instr × Nat × Addr)), E.PieceM q :=
    fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨E.mv_reg0 (by decide) hr0 hr, pR, rfl⟩
      · exact ⟨E.mv_lea (d := .r5) (o := Layout.oPkSeed) (by decide) (by decide),
          E.piece_scr (o := Layout.oPkSeed) (l := 16) (by decide), rfl⟩
      · exact ⟨E.mv_lea (d := .r5) (o := Layout.oPkRoot) (by decide) (by decide),
          E.piece_scr (o := Layout.oPkRoot) (l := 16) (by decide), rfl⟩
  have hsq : ((([([Impl.SlhDsa.PPC64LE.Thash4.mov .r5 r], 16, E.val r),
      ([.addi .r5 .r19 Layout.oPkSeed], 16, at' E.S Layout.oPkSeed),
      ([.addi .r5 .r19 Layout.oPkRoot], 16, at' E.S Layout.oPkRoot)] : List (List Instr × Nat × Addr)).map
      (·.2.1)).sum) = 48 := rfl
  have dM : E.Mv [.addi .r5 .r19 (oMb + 2 * p.n)] .r5 (at' E.S (oMb + 32)) := by
    rw [h16]; exact E.mv_lea (d := .r5) (by decide) (by decide)
  have cM : ∀ t, E.C t → PPC64LE.Covers [⟨at' E.S (oMb + 32), 32⟩] t.wr :=
    fun _ hc' => E.covers_scr hc' (by rw [oMb_eq]; omega)
  have wM : Region.Disjoint ⟨at' E.S (oMb + 32), 32⟩ (workR E.S) :=
    E.disj_scr (.inl (by decide)) (by rw [oMb_eq]; omega) (by rw [oHs_eq]; omega)
  have kM : (below E.SP 48).Disjoint ⟨at' E.S (oMb + 32), 32⟩ := E.stk_scr (by rw [oMb_eq]; omega)
  have hM : ∀ t, E.C t → WP isa (Impl.SlhDsa.PPC64LE.Sha2.hashM
      (([([Impl.SlhDsa.PPC64LE.Thash4.mov .r5 r], 16, E.val r),
        ([.addi .r5 .r19 Layout.oPkSeed], 16, at' E.S Layout.oPkSeed),
        ([.addi .r5 .r19 Layout.oPkRoot], 16, at' E.S Layout.oPkRoot)] : List (List Instr × Nat × Addr)).map
        fun q => (q.1, q.2.1)) [.addi .r5 .r19 (oMb + 2 * p.n)]) t E.C := fun t hc =>
    E.hashM_ok r20 r21 r22 r23 (fun q hq' => ⟨(hq q hq').1, (hq q hq').2.1⟩)
      (by rw [hsq]; decide) pctx pmsg (by rw [hsq]; omega) dM cM wM kM
      (E.workFree (by decide) (by decide)) hc fun _ c _ _ => c
  have mg : ∀ t, E.C t → WP isa (.block (Impl.SlhDsa.PPC64LE.Sha2.mgfPrep p r)) t E.C :=
    fun t hc => E.mgf_ok h16 hr hr7 hr0 pR sR hc fun _ c _ _ => c
  refine relSeq (B₁ := E.C) (B₂ := E.C)
    (E.hashM_ct r20 r21 r22 r23 hq (by rw [hsq]; decide) pctx pmsg (by rw [hsq]; omega) dM rfl cM wM kM) hM hM ?_
  refine relSeq (B₁ := E.C) (B₂ := E.C) (E.mgf_ct h16 hr2 hr) mg mg ?_
  simp only [Impl.SlhDsa.PPC64LE.Sha2.imm, h16]
  have m0 := E.mv_imm (d := .r4) (by decide) (show 0 < 2 ^ 32 by decide)
  have m68 := E.mv_imm (d := .r4) (by decide) (show 2 * 16 + 36 < 2 ^ 32 by decide)
  have mB := E.mv_lea (d := .r5) (by decide) (o := oMb) (by decide)
  have l68 := E.mv_imm (d := .r6) (by decide) (show 2 * 16 + 36 < 2 ^ 32 by decide)
  have mD := E.mv_lea (d := .r5) (by decide) (o := Layout.oDigest) (by decide)
  refine relSeq (B₁ := E.HS 0) (B₂ := E.HS 0) E.init_ct (fun _ h => E.init_hs h) (fun _ h => E.init_hs h) ?_
  refine relSeq (B₁ := E.HS (0 + 68)) (B₂ := E.HS (0 + 68))
    (E.upd_ct m0 mB l68 pB (movV_moves _ _) rfl (movV_moves _ _))
    (fun _ h => E.upd_hs m0 mB l68 pB h) (fun _ h => E.upd_hs m0 mB l68 pB h) ?_
  exact E.fin_ct m68 mD (fun _ hc' => E.covers_scr hc' (by rw [oD]; omega))
    (E.disj_scr (.inl (by decide)) (by rw [oD]; omega) (by rw [oHs_eq]; omega))
    (E.stk_scr (by rw [oD]; omega)) (movV_moves _ _) rfl

end HEnv

end VG.Proof.SlhDsa.PPC64LE.Sha2Hash
