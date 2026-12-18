module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.Blocks
public import VerifiedGarbage.Proof.Framework.RISCV64.Call
public import VerifiedGarbage.Impl.SlhDsa.RISCV64.Sha2
public import VerifiedGarbage.Spec.Hmac
import VerifiedGarbage.Proof.Hmac.Stream.RISCV64.Sha256Family
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA (SHA2) on RISC-V: the hashes of the message

The code of `Impl.SlhDsa.RISCV64.Sha2` that hashes the message, in any
state that keeps what the bodies of `sign` and `verify` keep (`HEnv`), as on
AArch64 (`Proof/SlhDsa/AArch64/Sha2Hash.lean`): the moves of the streaming
functions' arguments (`Mv`), their calls (`init_ok`, `upd_ok`, `fin_ok`, by
`HashOK.callInit_ok` and the others for SHA-256's streaming functions,
`ok256`, which keep their frames in the 144 bytes below the stack pointer),
SHA-256 of pieces and then `M′` (`hashM_ok`), `R` as HMAC-SHA-256
(`hashR_ok`) and the digest as the first block of MGF1 (`hashD_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.Sha2Hash

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64 (Layout movV lea copyWords copyWordsU)
open VG.Impl.SlhDsa.RISCV64.Sha2 (oKp oIh oMb oHs)
open VG.Impl.Sha256.RISCV64.Fn (hash256)
open VG.Proof.Hmac.Stream.RISCV64.Sha256Family (ok256)

/-- The streaming state. -/
abbrev workR (S : Addr) : Region := ⟨at' S oHs, 96⟩

/-- What the hashes of the message need of the state they run in: where
`scratch` (8-byte aligned) and the stack pointer are, a context `C` that
calls (and moves) changing only caller-saved registers and `Free` regions
keep, and the registers `R` that hold the same values `val` in every state
of `C`. The streaming functions' frames are in the 144 bytes below the
stack pointer. -/
structure HEnv where
  S : Addr
  SP : Addr
  C : State → Prop
  Free : Region → Prop
  R : List Reg
  val : Reg → BitVec 64
  sp : ∀ {t}, C t → t.sp = SP
  s2 : ∀ {t}, C t → t.gpr .s2 = S
  cst : ∀ {t}, C t → ∀ r ∈ R, t.gpr r = val r
  call : ∀ {t t' : State} {rs : List Region}, C t → t'.rd = t.rd → t'.wr = t.wr → t'.sp = t.sp →
    (∀ r ∈ preserved, t'.gpr r = t.gpr r) → Frame rs t.mem t'.mem → (∀ r ∈ rs, Free r) → C t'
  wk : ∀ {t}, C t → (⟨S, 65536⟩ : Region) ∈ t.wr
  workFree : ∀ {o l}, oKp ≤ o → o + l ≤ oHs + 96 → Free ⟨at' S o, l⟩
  stkFree : Free (below SP 144)
  stkScr : (below SP 144).Disjoint ⟨S, 65536⟩
  sp144 : 144 ≤ SP.toNat
  spAl : SP.toNat % 16 = 0
  nS : S.toNat + 65536 ≤ 2 ^ 64
  al : S.toNat % 8 = 0

namespace HEnv

variable (E : HEnv)

theorem oHs_eq : oHs = 32584 := rfl
theorem oKp_eq : oKp = 32416 := rfl
theorem oIh_eq : oIh = 32480 := rfl
theorem oMb_eq : oMb = 32512 := rfl

theorem sub_scr {o l : Nat} (h : o + l ≤ 65536) : Region.Sub ⟨at' E.S o, l⟩ ⟨E.S, 65536⟩ :=
  Offset.sub_base E.S h

theorem covers_scr {t : State} (hc : E.C t) {o l : Nat} (h : o + l ≤ 65536) :
    Covers [⟨at' E.S o, l⟩] t.wr :=
  Covers.of_sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, E.wk hc, o, rfl, h⟩

theorem disj_scr {o l o' l' : Nat} (h : o + l ≤ o' ∨ o' + l' ≤ o) (h₁ : o + l ≤ 65536) (h₂ : o' + l' ≤ 65536) :
    Region.Disjoint ⟨at' E.S o, l⟩ ⟨at' E.S o', l'⟩ :=
  Offset.disjoint E.S h (by omega) (by omega)

theorem stk_scr {o l : Nat} (h : o + l ≤ 65536) : (below E.SP 144).Disjoint ⟨at' E.S o, l⟩ :=
  E.stkScr.sub_right (E.sub_scr h)

theorem in_scr {t : State} (hc : E.C t) {u : State} (hw : u.wr = t.wr) {o n : Nat} (h : o + n ≤ 65536) :
    InRegions u.wr (at' E.S o) n := by
  rw [hw]; exact Blocks.in_scr (E.wk hc) h

theorem in_scr' {t : State} (hc : E.C t) {u : State} (hw : u.wr = t.wr) {o n : Nat} (h : o + n ≤ 65536) :
    InRegions (u.rd ++ u.wr) (at' E.S o) n := InRegions.rdwr (E.in_scr hc hw h)

theorem al8 {o : Nat} (ho : o % 8 = 0) (h : o < 65536) : (at' E.S o).toNat % 8 = 0 :=
  al_at E.al (by have := E.nS; omega) ho

theorem ctx_only {t t' : State} (hc : E.C t) {ds : List Reg} (ho : Only ds t t') (hd : ∀ d ∈ ds, d ∉ preserved) :
    E.C t' :=
  E.call (rs := []) hc ho.rd ho.wr ho.sp (fun r hr => ho.gpr r fun h => hd r h hr)
    (by rw [ho.mem]; exact Frame.refl _ _) fun _ h => absurd h List.not_mem_nil

/-! ## Moves -/

/-- `is` moves `v` into the caller-saved register `d` from every state of `C`. -/
def Mv (is : List Instr) (d : Reg) (v : BitVec 64) : Prop :=
  d ∉ preserved ∧ ∀ t, E.C t → ∀ (is' : List Instr) (Q : State → Prop),
    (∀ t', Only [d] t t' → t'.gpr d = v → WP isa (.block is') t' Q) → WP isa (.block (is ++ is')) t Q

theorem mv_lea {d : Reg} (hd : d ∉ preserved) {o : Nat} (ho : o < 2 ^ 31) :
    E.Mv (lea d .s2 o) d (at' E.S o) :=
  ⟨hd, fun t hc _ _ k => lea_ok (.inr fun e => hd (by rw [e]; decide)) ho fun t' o' e' =>
    k t' o' (by rw [e', E.s2 hc])⟩

theorem mv_imm {d : Reg} (hd : d ∉ preserved) {v : Nat} (hv : v < 2 ^ 31) :
    E.Mv (movV d v) d (BitVec.ofNat 64 v) :=
  ⟨hd, fun _ _ _ _ k => movV_ok hv k⟩

theorem mv_reg {d r : Reg} (hd : d ∉ preserved) (hr : r ∈ E.R) {i : Int} {c : Nat} (hi : i = (c : Int))
    (hc4 : c < 2048) : E.Mv [.addi d r i] d (E.val r + BitVec.ofNat 64 c) := by
  subst hi
  exact ⟨hd, fun t hc _ _ k => wp_addi hc4 fun t' u => k t' (upd_only u) (by rw [u.gpr, E.cst hc r hr])⟩

theorem mv_reg0 {d r : Reg} (hd : d ∉ preserved) (hr : r ∈ E.R) : E.Mv [.addi d r 0] d (E.val r) :=
  ⟨hd, fun t hc _ _ k => wp_mv fun t' u => k t' (upd_only u) (by rw [u.gpr, E.cst hc r hr])⟩

theorem mv_sum {i : Int} {c : Nat} (hi : i = (c : Int)) (hc4 : c < 2048) (h6 : .s6 ∈ E.R) (h4 : .s4 ∈ E.R) :
    E.Mv [.addi .a1 .s6 i, .add .a1 .a1 .s4] .a1 (E.val .s6 + BitVec.ofNat 64 c + E.val .s4) := by
  subst hi
  exact ⟨by decide, fun t hc _ _ k => wp_addi hc4 fun t₁ u₁ => wp_add fun t₂ u₂ =>
    k t₂ (((upd_only u₁).trans (upd_only u₂)).mono (by simp))
      (by rw [u₂.gpr, u₁.gpr, u₁.other .s4 (by decide), E.cst hc _ h6, E.cst hc _ h4])⟩

/-- Moves, one after the other, into distinct registers. -/
theorem mvs : ∀ (ms : List (List Instr × Reg × BitVec 64)), (∀ m ∈ ms, E.Mv m.1 m.2.1 m.2.2) →
    (ms.map (·.2.1)).Nodup → ∀ {t : State}, E.C t →
    WP isa (.block (ms.flatMap (·.1))) t fun t' =>
      E.C t' ∧ Only (ms.map (·.2.1)) t t' ∧ ∀ m ∈ ms, t'.gpr m.2.1 = m.2.2
  | [], _, _, t, hc => WP.block_nil ⟨hc, Only.refl _ _, fun _ h => absurd h List.not_mem_nil⟩
  | (is, d, v) :: ms, hm, hnd, t, hc => by
    simp only [List.flatMap_cons]
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hd, h⟩ := hm (is, d, v) List.mem_cons_self
    refine h t hc _ _ fun t₁ o₁ e₁ => ?_
    have c₁ := E.ctx_only hc o₁ (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hd)
    refine WP.mono (mvs ms (fun m hm' => hm m (List.mem_cons_of_mem _ hm')) hnd.2 c₁)
      fun t' ⟨c', o', hv⟩ => ⟨c', (o₁.trans o').mono (by simp), fun m hm' => ?_⟩
    rcases List.mem_cons.mp hm' with rfl | hm'
    · rw [o'.gpr _ hnd.1, e₁]
    · exact hv m hm'

/-- A piece of a message: where it is, apart from the streaming state and the calls' stack. -/
structure Piece (A : Addr) (l : Nat) : Prop where
  cov : ∀ t, E.C t → Covers [⟨A, l⟩] (t.rd ++ t.wr)
  work : Region.Disjoint ⟨A, l⟩ (workR E.S)
  stk : (below E.SP 144).Disjoint ⟨A, l⟩
  len : l < 2 ^ 64

/-- A piece in `scratch`, below the streaming state. -/
theorem piece_scr {o l : Nat} (h : o + l ≤ oHs) : E.Piece (at' E.S o) l :=
  ⟨fun _ hc => Covers.right (E.covers_scr hc (by have := oHs_eq; omega)),
    E.disj_scr (.inl h) (by have := oHs_eq; omega) (by have := oHs_eq; omega),
    E.stk_scr (by have := oHs_eq; omega), by have := oHs_eq; omega⟩

theorem keep {A : Addr} {l : Nat} (hp : E.Piece A l) {m m' : Mem} (hf : Frame [workR E.S, below E.SP 144] m m') :
    bytesAt m' A l = bytesAt m A l :=
  bytesAt_frame hf (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hp.work
    · exact hp.stk.symm) (Nat.le_of_lt hp.len)

theorem in_piece {A : Addr} {l : Nat} (hp : E.Piece A l) {t : State} (hc : E.C t) : InRegions (t.rd ++ t.wr) A l :=
  hp.cov t hc A l ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩

/-! ## The calls -/

theorem hS : hash256.S = 96 := rfl
theorem hF : hash256.F = 144 := rfl
theorem hD : hash256.D = 32 := rfl

theorem free_call {t : State} (hc : E.C t) {ws : List Region} (hws : ∀ r ∈ ws, ∃ o l, r = ⟨at' E.S o, l⟩ ∧
    oKp ≤ o ∧ o + l ≤ oHs + 96) : ∀ r ∈ ws ++ [below t.sp 144], E.Free r := fun r hr => by
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨o, l, rfl, h₁, h₂⟩ := hws r hr; exact E.workFree h₁ h₂
  · simp only [List.mem_singleton] at hr; subst hr; rw [E.sp hc]; exact E.stkFree

/-- The call of `init`. -/
theorem init_ok {t : State} (hc : E.C t) {Q : State → Prop}
    (k : ∀ t', E.C t' → Spec.Sha256.Repr t'.mem (at' E.S oHs) [] →
      Frame [workR E.S, below E.SP 144] t.mem t'.mem → Q t') :
    WP isa Impl.SlhDsa.RISCV64.Sha2.sInit t Q := by
  unfold Impl.SlhDsa.RISCV64.Sha2.sInit
  rw [← List.append_nil (lea .a0 .s2 oHs)]
  refine WP.seq (WP.mono ((E.mv_lea (d := .a0) (by decide) (o := oHs) (by rw [oHs_eq]; omega)).2 t hc [] _
    fun t₁ o₁ e₁ => WP.block_nil (M := isa) (Q := fun (t₁ : State) => E.C t₁ ∧ Only [Reg.a0] t t₁ ∧ t₁.gpr .a0 = at' E.S oHs)
      ⟨E.ctx_only hc o₁ (by decide), o₁, e₁⟩) fun t₁ ⟨c₁, o₁, e₁⟩ => ?_)
  refine ok256.callInit_ok (st := at' E.S oHs) e₁
    (Covers.right (E.covers_scr (o := oHs) (l := 96) c₁ (by rw [oHs_eq]; omega)))
    (E.covers_scr (o := oHs) (l := 96) c₁ (by rw [oHs_eq]; omega))
    fun t' r' w' s' f' cs hR => k t' (E.call c₁ r' w' s' cs f' (E.free_call c₁ fun r hr => ?_)) hR ?_
  · simp only [List.mem_singleton] at hr; subst hr
    exact ⟨oHs, 96, rfl, by rw [oHs_eq, oKp_eq]; omega, Nat.le_refl _⟩
  · rw [← o₁.mem]
    rw [E.sp c₁] at f'
    exact f'

/-- A call of `update` with the count `c`, the `l` bytes at `A`. -/
theorem upd_ok {cnt src len : List Instr} {c l : Nat} {A : Addr}
    (h1 : E.Mv cnt .a1 (BitVec.ofNat 64 c)) (h2 : E.Mv src .a2 A) (h3 : E.Mv len .a3 (BitVec.ofNat 64 l))
    (hp : E.Piece A l) {t : State} (hc : E.C t) {m : List Byte}
    (hR : Spec.Sha256.Repr t.mem (at' E.S oHs) m) (hm : m.length = c) {Q : State → Prop}
    (k : ∀ t', E.C t' → Spec.Sha256.Repr t'.mem (at' E.S oHs) (m ++ bytesAt t.mem A l) →
      Frame [workR E.S, below E.SP 144] t.mem t'.mem → Q t') :
    WP isa (Impl.SlhDsa.RISCV64.Sha2.sUpd cnt src len) t Q := by
  unfold Impl.SlhDsa.RISCV64.Sha2.sUpd
  have e : lea .a0 .s2 oHs ++ cnt ++ src ++ len =
      ([(lea .a0 .s2 oHs, .a0, at' E.S oHs), (cnt, .a1, BitVec.ofNat 64 c), (src, .a2, A),
        (len, .a3, BitVec.ofNat 64 l)] : List (List Instr × Reg × BitVec 64)).flatMap (·.1) := by simp
  rw [e]
  refine WP.seq (WP.mono (E.mvs [(lea .a0 .s2 oHs, .a0, at' E.S oHs), (cnt, .a1, BitVec.ofNat 64 c), (src, .a2, A),
        (len, .a3, BitVec.ofNat 64 l)] (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact E.mv_lea (d := .a0) (by decide) (by rw [oHs_eq]; omega)
    · exact h1
    · exact h2
    · exact h3)
    (by simp only [List.map_cons, List.map_nil]; decide) hc) fun t₁ ⟨c₁, o₁, hv⟩ => ?_)
  have v : ∀ x ∈ ([(lea .a0 .s2 oHs, .a0, at' E.S oHs), (cnt, .a1, BitVec.ofNat 64 c), (src, .a2, A),
        (len, .a3, BitVec.ofNat 64 l)] : List (List Instr × Reg × BitVec 64)), t₁.gpr x.2.1 = x.2.2 := hv
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at v
  obtain ⟨e0, e1, e2, e3⟩ := v
  have cw : Covers [⟨at' E.S oHs, 96⟩] t₁.wr := E.covers_scr c₁ (by rw [oHs_eq]; omega)
  refine ok256.callUpd_ok (st := at' E.S oHs) (dat := A) (len := l) e0 e2
    (by rw [e3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp.len]) hp.work (by rw [E.sp c₁]; exact E.spAl)
    (by rw [E.sp c₁]; exact E.sp144) (by rw [E.sp c₁]; exact E.stk_scr (o := oHs) (l := 96) (by rw [oHs_eq]; omega))
    (by rw [E.sp c₁]; exact hp.stk) (Covers.append_left (hp.cov t₁ c₁) (Covers.right cw)) cw
    fun t' r' w' s' f' cs hpost => k t' (E.call c₁ r' w' s' cs f' (E.free_call c₁ fun r hr => ?_)) ?_ ?_
  · simp only [List.mem_singleton] at hr; subst hr
    exact ⟨oHs, 96, rfl, by rw [oHs_eq, oKp_eq]; omega, Nat.le_refl _⟩
  · have := hpost m (by rw [o₁.mem]; exact hR) (by rw [e1, hm])
    rw [o₁.mem] at this
    exact this
  · rw [← o₁.mem]
    rw [E.sp c₁] at f'
    exact f'

/-- A call of `finalize` with the count `c`, to the 32 bytes at `D`. -/
theorem fin_ok {cnt dst : List Instr} {c : Nat} {D : Addr}
    (h1 : E.Mv cnt .a1 (BitVec.ofNat 64 c)) (h2 : E.Mv dst .a2 D) (hDc : ∀ t, E.C t → Covers [⟨D, 32⟩] t.wr)
    (hDw : Region.Disjoint ⟨D, 32⟩ (workR E.S)) (hDk : (below E.SP 144).Disjoint ⟨D, 32⟩) (hDf : E.Free ⟨D, 32⟩)
    {t : State} (hc : E.C t) {m : List Byte} (hR : Spec.Sha256.Repr t.mem (at' E.S oHs) m) (hm : m.length = c)
    (hm64 : c < 2 ^ 64) {Q : State → Prop}
    (k : ∀ t', E.C t' → bytesAt t'.mem D 32 = Spec.Sha256.hash m →
      Frame [workR E.S, ⟨D, 32⟩, below E.SP 144] t.mem t'.mem → Q t') :
    WP isa (Impl.SlhDsa.RISCV64.Sha2.sFin cnt dst) t Q := by
  unfold Impl.SlhDsa.RISCV64.Sha2.sFin
  have e : lea .a0 .s2 oHs ++ cnt ++ dst =
      ([(lea .a0 .s2 oHs, .a0, at' E.S oHs), (cnt, .a1, BitVec.ofNat 64 c), (dst, .a2, D)] :
        List (List Instr × Reg × BitVec 64)).flatMap (·.1) := by simp
  rw [e]
  refine WP.seq (WP.mono (E.mvs [(lea .a0 .s2 oHs, .a0, at' E.S oHs), (cnt, .a1, BitVec.ofNat 64 c), (dst, .a2, D)]
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact E.mv_lea (d := .a0) (by decide) (by rw [oHs_eq]; omega)
      · exact h1
      · exact h2)
    (by simp only [List.map_cons, List.map_nil]; decide) hc) fun t₁ ⟨c₁, o₁, hv⟩ => ?_)
  have v : ∀ x ∈ ([(lea .a0 .s2 oHs, .a0, at' E.S oHs), (cnt, .a1, BitVec.ofNat 64 c), (dst, .a2, D)] :
        List (List Instr × Reg × BitVec 64)), t₁.gpr x.2.1 = x.2.2 := hv
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at v
  obtain ⟨e0, e1, e2⟩ := v
  have cw : Covers [⟨at' E.S oHs, 96⟩, ⟨D, 32⟩] t₁.wr :=
    Covers.pair (E.covers_scr c₁ (by rw [oHs_eq]; omega)) (hDc t₁ c₁)
  refine ok256.callFin_ok (st := at' E.S oHs) (o := D) e0 e2 hDw.symm
    (by rw [E.sp c₁]; exact E.spAl) (by rw [E.sp c₁]; exact E.sp144)
    (by rw [E.sp c₁]; exact E.stk_scr (o := oHs) (l := 96) (by rw [oHs_eq]; omega)) (by rw [E.sp c₁]; exact hDk)
    (Covers.right cw) cw fun t' r' w' s' f' cs hpost => k t' (E.call c₁ r' w' s' cs f' fun r hr => ?_) ?_ ?_
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl) | rfl
    · exact E.workFree (by rw [oHs_eq, oKp_eq]; omega) (Nat.le_refl _)
    · exact hDf
    · rw [E.sp c₁]; exact E.stkFree
  · exact hpost m (by rw [o₁.mem]; exact hR) (by omega) (by rw [e1, hm])
  · rw [← o₁.mem]
    rw [E.sp c₁] at f'
    exact f'

/-! ## The pieces and `M′` -/

theorem length_pieces (m : Mem) (qs : List (List Instr × Nat × Addr)) :
    (qs.flatMap fun q => bytesAt m q.2.2 q.2.1).length = (qs.map (·.2.1)).sum := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [List.flatMap_cons, List.length_append, bytesAt_length, ih, List.map_cons, List.sum_cons]

/-- `update` with the pieces `qs`, each its moves into `a2` of its address,
its length and its address, the first after `c` bytes. -/
theorem pieces_ok (qs : List (List Instr × Nat × Addr)) :
    ∀ (c : Nat) {K : Prog isa} {t : State} {m : List Byte} {Q : State → Prop},
    (∀ q ∈ qs, E.Mv q.1 .a2 q.2.2 ∧ E.Piece q.2.2 q.2.1) → c + (qs.map (·.2.1)).sum < 2 ^ 31 → E.C t →
    Spec.Sha256.Repr t.mem (at' E.S oHs) m → m.length = c →
    (∀ t', E.C t' → Spec.Sha256.Repr t'.mem (at' E.S oHs) (m ++ qs.flatMap (fun q => bytesAt t.mem q.2.2 q.2.1)) →
      Frame [workR E.S, below E.SP 144] t.mem t'.mem → WP isa K t' Q) →
    WP isa (Impl.SlhDsa.RISCV64.Sha2.sPieces c (qs.map fun q => (q.1, q.2.1)) K) t Q := by
  induction qs with
  | nil =>
    intro c K t m Q _ _ hc hR _ k
    simp only [List.map_nil, Impl.SlhDsa.RISCV64.Sha2.sPieces]
    exact k t hc (by simpa using hR) (Frame.refl _ _)
  | cons q qs ih =>
    obtain ⟨a, l, A⟩ := q
    intro c K t m Q hq hsum hc hR hm k
    obtain ⟨hmv, hp⟩ := hq (a, l, A) List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at hsum
    simp only [List.map_cons, Impl.SlhDsa.RISCV64.Sha2.sPieces, Impl.SlhDsa.RISCV64.Sha2.imm]
    refine WP.seq (E.upd_ok (c := c) (l := l) (A := A)
      (E.mv_imm (d := .a1) (by decide) (show c < 2 ^ 31 by omega)) hmv
      (E.mv_imm (d := .a3) (by decide) (show l < 2 ^ 31 by omega)) hp hc hR hm fun t₁ c₁ hR₁ hf₁ => ?_)
    refine ih (c + l) (fun q hq' => hq q (List.mem_cons_of_mem _ hq')) (by omega) c₁ hR₁
      (by simp only [List.length_append, bytesAt_length, hm]) fun t' c' hR' hf' => k t' c' ?_ (hf₁.trans hf')
    have e : qs.flatMap (fun q => bytesAt t₁.mem q.2.2 q.2.1) = qs.flatMap (fun q => bytesAt t.mem q.2.2 q.2.1) := by
      simp only [List.flatMap]
      exact congrArg List.flatten (List.map_congr_left fun q hq' => E.keep (hq q (List.mem_cons_of_mem _ hq')).2 hf₁)
    rw [e] at hR'
    simpa only [List.flatMap_cons, List.append_assoc] using hR'

theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

/-- `hashM`: SHA-256 of the pieces `qs`, then of `M′` (the two bytes at
`oHdr`, `ctx_len` bytes at `ctx`, `msg_len` bytes at `msg`, in `s5`, `s6`,
`s3`, `s4`), to the 32 bytes at `D`. -/
theorem hashM_ok (r3 : .s3 ∈ E.R) (r4 : .s4 ∈ E.R) (r5 : .s5 ∈ E.R) (r6 : .s6 ∈ E.R)
    {qs : List (List Instr × Nat × Addr)}
    (hq : ∀ q ∈ qs, E.Mv q.1 .a2 q.2.2 ∧ E.Piece q.2.2 q.2.1) (hsum : (qs.map (·.2.1)).sum + 2 < 2048)
    (pctx : E.Piece (E.val .s5) (E.val .s6).toNat) (pmsg : E.Piece (E.val .s3) (E.val .s4).toNat)
    (hlen : (qs.map (·.2.1)).sum + 2 + (E.val .s6).toNat + (E.val .s4).toNat < 2 ^ 64)
    {dst : List Instr} {D : Addr} (hdst : E.Mv dst .a2 D)
    (hDc : ∀ t, E.C t → Covers [⟨D, 32⟩] t.wr)
    (hDw : Region.Disjoint ⟨D, 32⟩ (workR E.S)) (hDk : (below E.SP 144).Disjoint ⟨D, 32⟩) (hDf : E.Free ⟨D, 32⟩)
    {t : State} (hc : E.C t) {Q : State → Prop}
    (k : ∀ t', E.C t' → bytesAt t'.mem D 32 = Spec.Sha256.hash ((qs.flatMap fun q => bytesAt t.mem q.2.2 q.2.1) ++
        bytesAt t.mem (at' E.S Layout.oHdr) 2 ++ bytesAt t.mem (E.val .s5) (E.val .s6).toNat ++
        bytesAt t.mem (E.val .s3) (E.val .s4).toNat) →
      Frame [workR E.S, ⟨D, 32⟩, below E.SP 144] t.mem t'.mem → Q t') :
    WP isa (Impl.SlhDsa.RISCV64.Sha2.hashM (qs.map fun q => (q.1, q.2.1)) dst) t Q := by
  have es : ((qs.map fun q => (q.1, q.2.1)).map Prod.snd).sum = (qs.map (·.2.1)).sum := by
    simp only [List.map_map, Function.comp_def]
  have phdr : E.Piece (at' E.S Layout.oHdr) 2 := E.piece_scr (by rw [oHs_eq]; decide)
  generalize hcs : (qs.map (·.2.1)).sum = c at hsum hlen
  have hl6 := (E.val .s6).isLt
  have hl4 := (E.val .s4).isLt
  unfold Impl.SlhDsa.RISCV64.Sha2.hashM
  simp only [es, hcs]
  -- `init`
  refine WP.seq (E.init_ok hc fun t₀ c₀ hR₀ hf₀ => ?_)
  -- the pieces
  refine E.pieces_ok qs 0 hq (by omega) c₀ hR₀ rfl fun t₁ c₁ hR₁ hf₁ => ?_
  have hm₁ : ([] ++ qs.flatMap fun (q : List Instr × Nat × Addr) => bytesAt t₀.mem q.2.2 q.2.1).length = c := by
    rw [List.nil_append, length_pieces, hcs]
  simp only [Impl.SlhDsa.RISCV64.Sha2.imm]
  -- the two bytes at `oHdr`
  refine WP.seq (E.upd_ok (c := c) (l := 2) (A := at' E.S Layout.oHdr)
    (E.mv_imm (d := .a1) (by decide) (show c < 2 ^ 31 by omega))
    (E.mv_lea (d := .a2) (by decide) (by simp only [Layout.oHdr, Layout.oTop]; omega))
    (E.mv_imm (d := .a3) (by decide) (show 2 < 2 ^ 31 by omega)) phdr c₁ hR₁ hm₁ fun t₂ c₂ hR₂ hf₂ => ?_)
  -- the context string
  refine WP.seq (E.upd_ok (c := c + 2) (l := (E.val .s6).toNat) (A := E.val .s5)
    (E.mv_imm (d := .a1) (by decide) (show c + 2 < 2 ^ 31 by omega)) (E.mv_reg0 (by decide) r5)
    (by rw [ofNat_toNat64]; exact E.mv_reg0 (d := .a3) (by decide) r6)
    pctx c₂ hR₂ (by rw [List.length_append, hm₁, bytesAt_length]) fun t₃ c₃ hR₃ hf₃ => ?_)
  -- the message
  refine WP.seq (E.upd_ok (c := c + 2 + (E.val .s6).toNat) (l := (E.val .s4).toNat) (A := E.val .s3)
    (by have := E.mv_reg (d := .a1) (by decide) r6 (c := c + 2) (i := (c : Int) + 2) (by omega) (by omega)
        have ev : E.val .s6 + BitVec.ofNat 64 (c + 2) = BitVec.ofNat 64 (c + 2 + (E.val .s6).toNat) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rwa [ev] at this)
    (E.mv_reg0 (by decide) r3)
    (by rw [ofNat_toNat64]; exact E.mv_reg0 (d := .a3) (by decide) r4)
    pmsg c₃ hR₃ (by rw [List.length_append, List.length_append, hm₁, bytesAt_length, bytesAt_length])
    fun t₄ c₄ hR₄ hf₄ => ?_)
  -- `finalize`
  refine E.fin_ok (c := c + 2 + (E.val .s6).toNat + (E.val .s4).toNat)
    (by have := E.mv_sum (c := c + 2) (i := (c : Int) + 2) (by omega) (by omega) r6 r4
        have ev : E.val .s6 + BitVec.ofNat 64 (c + 2) + E.val .s4 =
            BitVec.ofNat 64 (c + 2 + (E.val .s6).toNat + (E.val .s4).toNat) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rwa [ev] at this)
    hdst hDc hDw hDk hDf c₄ hR₄
    (by rw [List.length_append, List.length_append, List.length_append, hm₁, bytesAt_length, bytesAt_length,
      bytesAt_length]) (by omega)
    fun t' c' hd' hf' => k t' c' ?_ ?_
  · have e0 : qs.flatMap (fun q => bytesAt t₀.mem q.2.2 q.2.1) = qs.flatMap (fun q => bytesAt t.mem q.2.2 q.2.1) := by
      simp only [List.flatMap]
      exact congrArg List.flatten (List.map_congr_left fun q hq' => E.keep (hq q hq').2 hf₀)
    have f01 := hf₀.trans hf₁
    have f02 := f01.trans hf₂
    have f03 := f02.trans hf₃
    rw [E.keep phdr f01, E.keep pctx f02, E.keep pmsg f03, e0, List.nil_append] at hd'
    exact hd'
  · refine ((((hf₀.trans hf₁).trans hf₂).trans hf₃).trans hf₄).sub (fun r hr => ?_) |>.trans hf'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
    · exact ⟨below E.SP 144, by simp, fun _ h => h⟩

end HEnv

/-! ## The padded key -/

/-- The byte `pad` in each byte of a doubleword. -/
abbrev padV (pad : Nat) : BitVec 64 := BitVec.ofNat 64 (pad * 0x0101010101010101)

theorem padV_ipad : ∀ i < 8, (padV 0x36).extractLsb' (8 * i) 8 = Spec.Hmac.ipad := by decide
theorem padV_opad : ∀ i < 8, (padV 0x5c).extractLsb' (8 * i) 8 = Spec.Hmac.opad := by decide

/-- Byte `j` of the padded key `K` XORed with `pb`. -/
abbrev kbyte (K : List Byte) (pb : Byte) (j : Nat) : Byte := (K ++ List.replicate 48 0).getD j 0 ^^^ pb

theorem extract_xor (x y : BitVec 64) (k : Nat) :
    (x ^^^ y).extractLsb' k 8 = x.extractLsb' k 8 ^^^ y.extractLsb' k 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

/-- Doubleword `i` of `padKey` for `n = 16`: of the key for `i < 2`, of the pad after it. -/
def kstep (i : Nat) : List Instr :=
  if i < 2 then [.load .d .t2 .s2 (Layout.oSkPrf + 8 * i), .logic .xor .t2 .t2 .t5, .store .d .t2 .t3 (8 * i)]
  else [.store .d .t5 .t3 (8 * i)]

theorem padKey_eq {p : Spec.SlhDsa.Params} (h16 : p.n = 16) (pad : Nat) :
    Impl.SlhDsa.RISCV64.Sha2.padKey p pad =
      Impl.Words64.RISCV64.movImm64 .t5 .t6 (padV pad) ++ (lea .t3 .s2 oKp ++ (List.range 8).flatMap kstep) := by
  simp only [Impl.SlhDsa.RISCV64.Sha2.padKey, h16, List.append_assoc]
  rfl

theorem xorPad_eq {K : List Byte} (hK : K.length = 16) (pb : Byte) :
    (List.range 64).map (kbyte K pb) = Spec.Hmac.xorPad (K ++ List.replicate 48 0) pb := by
  apply List.ext_getElem (by simp [Spec.Hmac.xorPad, hK])
  intro i h₁ h₂
  simp only [List.length_map, List.length_range] at h₁
  simp only [List.getElem_map, List.getElem_range, Spec.Hmac.xorPad, kbyte, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i < (K ++ List.replicate 48 0).length by simp [hK]; omega), Option.getD_some]

theorem hmac_eq {K : List Byte} (hK : K.length = 16) (text : List Byte) :
    Spec.Hmac.hmac Spec.Hmac.sha256 K text =
      Spec.Sha256.hash (Spec.Hmac.xorPad (K ++ List.replicate 48 0) Spec.Hmac.opad ++
        Spec.Sha256.hash (Spec.Hmac.xorPad (K ++ List.replicate 48 0) Spec.Hmac.ipad ++ text)) := by
  simp only [Spec.Hmac.hmac, Spec.Hmac.hmacBlockKey, Spec.Hmac.blockKey, Spec.Hmac.sha256, hK,
    show ¬ (64 < 16) by decide, ite_false]

namespace HEnv
variable (E : HEnv)

theorem notPres : ∀ r ∈ preserved, ∀ x ∈ ([.t2, .t3, .t5, .t6, .a5, .a6, .a7] : List Reg), r ≠ x := by decide

theorem notTmpU : ∀ r ∈ preserved, r ∉ tmpU := by decide

/-- `padKey` for `n = 16`: the key `K` (`SK.prf`), padded to a block and
XORed with the byte `pb` that each byte of `padV pad` is, at `oKp`. -/
theorem padKey_ok {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {pad : Nat} {pb : Byte}
    (hpb : ∀ i < 8, (padV pad).extractLsb' (8 * i) 8 = pb) {t : State} (hc : E.C t) {K : List Byte}
    (hK : bytesAt t.mem (at' E.S Layout.oSkPrf) 16 = K) {Q : State → Prop}
    (k : ∀ t', E.C t' → bytesAt t'.mem (at' E.S oKp) 64 = Spec.Hmac.xorPad (K ++ List.replicate 48 0) pb →
      Frame [⟨at' E.S oKp, 64⟩] t.mem t'.mem → Q t') :
    WP isa (.block (Impl.SlhDsa.RISCV64.Sha2.padKey p pad)) t Q := by
  have hKl : K.length = 16 := by rw [← hK, bytesAt_length]
  have oS : Layout.oSkPrf = 672 := rfl
  rw [padKey_eq h16, WP.block_append_iff]
  refine WP.mono (Words64.movImm64_ok (s := t) (d := .t5) (tmp := .t6) (by decide) (padV pad))
    fun s₁ ⟨g5, go, m₁, rd₁, wr₁, sp₁⟩ => ?_
  refine lea_ok (d := .t3) (b := .s2) (.inr (by decide)) (by rw [oKp_eq]; decide) fun s₂ o₂ e₂ => ?_
  have b2 : s₂.gpr .s2 = E.S := by rw [o₂.get .s2 (by decide), go .s2 (by decide) (by decide), E.s2 hc]
  have b3 : s₂.gpr .t3 = at' E.S oKp := by rw [e₂, go .s2 (by decide) (by decide), E.s2 hc]
  have b5 : s₂.gpr .t5 = padV pad := by rw [o₂.get .t5 (by decide), g5]
  have m₂ : s₂.mem = t.mem := by rw [o₂.mem, m₁]
  have w₂ : s₂.wr = t.wr := by rw [o₂.wr, wr₁]
  refine WP.mono (words_steps (s := s₂) (Rs := [.t2]) (f := kstep) (D := at' E.S oKp) (w := 8) (kbyte K pb)
    (by decide) fun j hj st k₁ f₁ _ => ?_) fun s₃ ⟨k₃, f₃, b₃⟩ => ?_
  · -- one doubleword
    have g2 : st.gpr .s2 = E.S := by rw [k₁.get .s2 (by decide), b2]
    have g3 : st.gpr .t3 = at' E.S oKp := by rw [k₁.get .t3 (by decide), b3]
    have g5' : st.gpr .t5 = padV pad := by rw [k₁.get .t5 (by decide), b5]
    have wst : st.wr = t.wr := by rw [k₁.wr, w₂]
    have alD : (at' E.S oKp + BitVec.ofNat 64 (8 * j)).toNat % 8 = 0 := by
      rw [at_add]; exact E.al8 (by rw [oKp_eq]; omega) (by rw [oKp_eq]; omega)
    have inD : InRegions st.wr (at' E.S oKp + BitVec.ofNat 64 (8 * j)) 8 := by
      rw [at_add]; exact E.in_scr hc wst (by rw [oKp_eq]; omega)
    by_cases hj2 : j < 2
    · rw [kstep]; simp only [hj2, ↓reduceIte]
      refine wp_ldo (a := at' E.S (Layout.oSkPrf + 8 * j)) (by rw [oS]; omega) (by rw [g2])
        (E.al8 (by rw [oS]; omega) (by rw [oS]; omega)) (E.in_scr' hc wst (by rw [oS]; omega)) fun s₄ o₄ e₄ => ?_
      refine wp_xor fun s₅ u₅ => ?_
      refine wp_sdo (a := at' E.S oKp + BitVec.ofNat 64 (8 * j)) (by omega)
        (by rw [u₅.other .t3 (by decide), o₄.get .t3 (by decide), g3]) alD (by rw [u₅.wr, o₄.wr]; exact inD)
        fun s₆ k₆ m₆ => WP.block_nil ⟨((o₄.keep.trans (upd_only u₅).keep).trans k₆).mono (by simp), s₅.gpr .t2,
          by rw [m₆, u₅.mem, o₄.mem], fun r hr => ?_⟩
      rw [u₅.gpr, e₄, o₄.get .t5 (by decide), g5', extract_xor, hpb r hr, byte_readW64 _ _ hr, kbyte,
        List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hKl]; omega), ← List.getD_eq_getElem?_getD,
        ← hK, bytesAt_getD _ _ (show 8 * j + r < 16 by omega), at_add, at_add, Nat.add_assoc]
      congr 1
      rw [byte_frame f₁ (fun q hq => by
        simp only [List.mem_singleton] at hq; subst hq
        exact E.disj_scr (.inl (by rw [oS, oKp_eq]; omega)) (by rw [oS]; omega) (by rw [oKp_eq]; omega)), m₂]
    · rw [kstep]; simp only [hj2, ↓reduceIte]
      refine wp_sdo (a := at' E.S oKp + BitVec.ofNat 64 (8 * j)) (by omega) (by rw [g3]) alD inD
        fun s₆ k₆ m₆ => WP.block_nil ⟨k₆.mono (by simp), st.gpr .t5, by rw [m₆], fun r hr => ?_⟩
      rw [g5', hpb r hr, kbyte, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hKl]; omega), hKl,
        List.getElem?_replicate]
      simp only [show 8 * j + r - 16 < 48 by omega, ite_true, Option.getD_some]
      apply BitVec.eq_of_getLsbD_eq; intro q hq; simp
  · -- the block
    have f₃' : Frame [⟨at' E.S oKp, 64⟩] t.mem s₃.mem := by rw [← m₂]; exact f₃
    refine k s₃ (E.call (rs := [⟨at' E.S oKp, 64⟩]) hc (by rw [k₃.rd, o₂.rd, rd₁]) (by rw [k₃.wr, o₂.wr, wr₁])
      (by rw [k₃.sp, o₂.sp, sp₁]) (fun r hr => ?_) f₃' fun r hr => ?_) ?_ f₃'
    · rw [k₃.get r (by simpa using notPres r hr .t2 (by simp)), o₂.get r (by simpa using notPres r hr .t3 (by simp)),
        go r (notPres r hr .t5 (by simp)) (notPres r hr .t6 (by simp))]
    · simp only [List.mem_singleton] at hr; subst hr
      exact E.workFree (Nat.le_refl _) (by rw [oKp_eq, oHs_eq]; omega)
    · rw [← xorPad_eq hKl]
      simp only [bytesAt]
      exact List.map_congr_left fun q hq => b₃ q (List.mem_range.mp hq)

end HEnv

/-! ## `R` -/

/-- What the hashes of the message write in `scratch`: the padded key, the
inner hash, MGF1's seed and the streaming state. -/
abbrev hashW (S : Addr) : Region := ⟨at' S oKp, 264⟩

/-- The bytes of a region apart from `scratch`, through writes in it. -/
theorem keep_out {X : Region} {S : Addr} (hX : X.Disjoint ⟨S, 65536⟩) (hl : X.len ≤ 2 ^ 64) {m m' : Mem} {o l : Nat}
    (h : o + l ≤ 65536) (hf : Frame [⟨at' S o, l⟩] m m') : bytesAt m' X.base X.len = bytesAt m X.base X.len :=
  bytesAt_frame hf (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact hX.sub_right (Offset.sub_base S h)) hl

namespace HEnv
variable (E : HEnv)

theorem sub_hashW {o l : Nat} (h₁ : oKp ≤ o) (h₂ : o + l ≤ oKp + 264) : Region.Sub ⟨at' E.S o, l⟩ (hashW E.S) :=
  Offset.sub E.S h₁ h₂

theorem work_hashW : Region.Sub (workR E.S) (hashW E.S) :=
  E.sub_hashW (by rw [oKp_eq, oHs_eq]; omega) (by rw [oKp_eq, oHs_eq])

/-- The bytes of `scratch` below `oKp`, through the hashes' writes. -/
theorem keep_lo {m m' : Mem} {rs : List Region} (hf : Frame rs m m')
    (hrs : ∀ r ∈ rs, Region.Sub r (hashW E.S) ∨ r = below E.SP 144)
    {o l : Nat} (h : o + l ≤ oKp) : bytesAt m' (at' E.S o) l = bytesAt m (at' E.S o) l :=
  bytesAt_frame hf (fun r hr => by
    rcases hrs r hr with hs | rfl
    · exact (E.disj_scr (o' := oKp) (l' := 264) (.inl h) (by rw [oKp_eq] at h; omega)
        (by rw [oKp_eq]; omega)).sub_right hs
    · exact (E.stk_scr (by rw [oKp_eq] at h; omega)).symm)
    (by rw [oKp_eq] at h; omega)

theorem dis_work {X : Region} (h : X.Disjoint ⟨E.S, 65536⟩) : X.Disjoint (workR E.S) :=
  h.sub_right (E.sub_scr (by rw [oHs_eq]; omega))

/-- `hashR`: `R = HMAC-SHA-256(SK.prf, addrnd ‖ M′)`, the key `K` at
`oSkPrf`, `addrnd` (16 bytes at `s7`), `M′` as `hashM_ok` has it, to the
32 bytes at `s8`. -/
theorem hashR_ok {p : Spec.SlhDsa.Params} (h16 : p.n = 16)
    (r3 : .s3 ∈ E.R) (r4 : .s4 ∈ E.R) (r5 : .s5 ∈ E.R) (r6 : .s6 ∈ E.R) (r7 : .s7 ∈ E.R) (r8 : .s8 ∈ E.R)
    (prnd : E.Piece (E.val .s7) 16) (srnd : Region.Disjoint ⟨E.val .s7, 16⟩ ⟨E.S, 65536⟩)
    (pctx : E.Piece (E.val .s5) (E.val .s6).toNat)
    (sctx : Region.Disjoint ⟨E.val .s5, (E.val .s6).toNat⟩ ⟨E.S, 65536⟩)
    (pmsg : E.Piece (E.val .s3) (E.val .s4).toNat)
    (smsg : Region.Disjoint ⟨E.val .s3, (E.val .s4).toNat⟩ ⟨E.S, 65536⟩)
    (hlen : 82 + (E.val .s6).toNat + (E.val .s4).toNat < 2 ^ 64)
    (hRc : ∀ t, E.C t → Covers [⟨E.val .s8, 32⟩] t.wr) (hRs : Region.Disjoint ⟨E.val .s8, 32⟩ ⟨E.S, 65536⟩)
    (hRk : (below E.SP 144).Disjoint ⟨E.val .s8, 32⟩) (hRf : E.Free ⟨E.val .s8, 32⟩)
    {t : State} (hc : E.C t) {K : List Byte} (hK : bytesAt t.mem (at' E.S Layout.oSkPrf) 16 = K)
    {Q : State → Prop}
    (k : ∀ t', E.C t' → bytesAt t'.mem (E.val .s8) 32 = Spec.Hmac.hmac Spec.Hmac.sha256 K
        (bytesAt t.mem (E.val .s7) 16 ++ bytesAt t.mem (at' E.S Layout.oHdr) 2 ++
          bytesAt t.mem (E.val .s5) (E.val .s6).toNat ++ bytesAt t.mem (E.val .s3) (E.val .s4).toNat) →
      Frame [hashW E.S, ⟨E.val .s8, 32⟩, below E.SP 144] t.mem t'.mem → Q t') :
    WP isa (Impl.SlhDsa.RISCV64.Sha2.hashR p) t Q := by
  have hKl : K.length = 16 := by rw [← hK, bytesAt_length]
  have l6 := (E.val .s6).isLt
  have l4 := (E.val .s4).isLt
  unfold Impl.SlhDsa.RISCV64.Sha2.hashR
  -- `K₀ ⊕ ipad`
  refine WP.seq (E.padKey_ok h16 padV_ipad hc hK fun t₁ c₁ hb₁ hf₁ => ?_)
  have e : ([(lea .a2 .s2 oKp, 64), ([.addi .a2 .s7 0], p.n)] : List (List Instr × Nat)) =
      ([(lea .a2 .s2 oKp, 64, at' E.S oKp), ([.addi .a2 .s7 0], 16, E.val .s7)] :
        List (List Instr × Nat × Addr)).map fun q => (q.1, q.2.1) := by simp [h16]
  rw [e]
  -- the inner hash
  refine WP.seq (E.hashM_ok r3 r4 r5 r6
    (qs := [(lea .a2 .s2 oKp, 64, at' E.S oKp), ([.addi .a2 .s7 0], 16, E.val .s7)])
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨E.mv_lea (d := .a2) (o := oKp) (by decide) (by rw [oKp_eq]; omega),
          E.piece_scr (o := oKp) (l := 64) (by rw [oKp_eq, oHs_eq]; omega)⟩
      · exact ⟨E.mv_reg0 (by decide) r7, prnd⟩)
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) pctx pmsg
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
      (dst := lea .a2 .s2 oIh) (D := at' E.S oIh) (E.mv_lea (by decide) (by rw [oIh_eq]; omega))
      (fun _ hc' => E.covers_scr hc' (by rw [oIh_eq]; omega))
      (E.disj_scr (.inl (by rw [oIh_eq, oHs_eq]; omega)) (by rw [oIh_eq]; omega) (by rw [oHs_eq]; omega))
      (E.stk_scr (by rw [oIh_eq]; omega))
      (E.workFree (by rw [oIh_eq, oKp_eq]; omega) (by rw [oIh_eq, oHs_eq]; omega)) c₁ fun t₂ c₂ hd₂ hf₂ => ?_)
  -- `K₀ ⊕ opad`
  have hK₂ : bytesAt t₂.mem (at' E.S Layout.oSkPrf) 16 = K := by
    rw [E.keep_lo hf₂ (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact .inl E.work_hashW
        · exact .inl (E.sub_hashW (by rw [oIh_eq, oKp_eq]; omega) (by rw [oIh_eq, oKp_eq]; omega))
        · exact .inr rfl) (by rw [oKp_eq]; decide),
      E.keep_lo hf₁ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact .inl (E.sub_hashW (Nat.le_refl _) (by omega))) (by rw [oKp_eq]; decide), hK]
  refine WP.seq (E.padKey_ok h16 padV_opad c₂ hK₂ fun t₃ c₃ hb₃ hf₃ => ?_)
  -- the outer hash
  simp only [Impl.SlhDsa.RISCV64.Sha2.imm]
  refine WP.seq (E.init_ok c₃ fun t₄ c₄ hR₄ hf₄ => ?_)
  have pKp : E.Piece (at' E.S oKp) 64 := E.piece_scr (by rw [oKp_eq, oHs_eq]; omega)
  have pIh : E.Piece (at' E.S oIh) 32 := E.piece_scr (by rw [oIh_eq, oHs_eq]; omega)
  refine WP.seq (E.upd_ok (c := 0) (l := 64) (A := at' E.S oKp)
    (E.mv_imm (d := .a1) (by decide) (by decide)) (E.mv_lea (by decide) (by rw [oKp_eq]; omega))
    (E.mv_imm (d := .a3) (by decide) (by decide)) pKp c₄ hR₄ rfl fun t₅ c₅ hR₅ hf₅ => ?_)
  refine WP.seq (E.upd_ok (c := 64) (l := 32) (A := at' E.S oIh)
    (E.mv_imm (d := .a1) (by decide) (by decide)) (E.mv_lea (by decide) (by rw [oIh_eq]; omega))
    (E.mv_imm (d := .a3) (by decide) (by decide)) pIh c₅ hR₅ (by rw [List.nil_append, bytesAt_length])
    fun t₆ c₆ hR₆ hf₆ => ?_)
  refine E.fin_ok (c := 96) (E.mv_imm (d := .a1) (by decide) (by decide)) (E.mv_reg0 (by decide) r8)
    hRc (E.dis_work hRs) hRk hRf c₆ hR₆ (by rw [List.length_append, List.nil_append, bytesAt_length, bytesAt_length])
    (by decide) fun t' c' hd' hf' => k t' c' ?_ ?_
  · -- the bytes the outer hash absorbed
    have hkp : bytesAt t₄.mem (at' E.S oKp) 64 = Spec.Hmac.xorPad (K ++ List.replicate 48 0) Spec.Hmac.opad := by
      rw [E.keep pKp hf₄, hb₃]
    have hih : bytesAt t₅.mem (at' E.S oIh) 32 = bytesAt t₂.mem (at' E.S oIh) 32 := by
      rw [E.keep pIh hf₅, E.keep pIh hf₄]
      exact bytesAt_frame hf₃ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact E.disj_scr (.inr (by rw [oIh_eq, oKp_eq])) (by rw [oIh_eq]; omega) (by rw [oKp_eq]; omega))
        (by decide)
    have hx : ∀ {X : Region}, X.Disjoint ⟨E.S, 65536⟩ → X.len ≤ 2 ^ 64 →
        bytesAt t₁.mem X.base X.len = bytesAt t.mem X.base X.len := fun hX hl =>
      keep_out hX hl (o := oKp) (l := 64) (by rw [oKp_eq]; omega) hf₁
    have hhdr : bytesAt t₁.mem (at' E.S Layout.oHdr) 2 = bytesAt t.mem (at' E.S Layout.oHdr) 2 :=
      E.keep_lo hf₁ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact .inl (E.sub_hashW (Nat.le_refl _) (by omega))) (by rw [oKp_eq]; decide)
    rw [List.nil_append, hkp, hih, hd₂, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, hb₁,
      hx (X := ⟨E.val .s7, 16⟩) srnd (show 16 ≤ 2 ^ 64 by decide), hhdr, hx sctx (Nat.le_of_lt l6),
      hx smsg (Nat.le_of_lt l4)] at hd'
    rw [hd', hmac_eq hKl]
    simp only [List.append_assoc]
  · -- the frame
    have lift : ∀ {rs : List Region} {m m' : Mem}, Frame rs m m' →
        (∀ r ∈ rs, ∃ q ∈ [hashW E.S, ⟨E.val .s8, 32⟩, below E.SP 144], Region.Sub r q) →
        Frame [hashW E.S, ⟨E.val .s8, 32⟩, below E.SP 144] m m' := fun hf h => hf.sub h
    have iW : ∃ q ∈ [hashW E.S, ⟨E.val .s8, 32⟩, below E.SP 144], Region.Sub (workR E.S) q :=
      ⟨_, List.mem_cons_self .., E.work_hashW⟩
    have iK : ∃ q ∈ [hashW E.S, ⟨E.val .s8, 32⟩, below E.SP 144], Region.Sub ⟨at' E.S oKp, 64⟩ q :=
      ⟨_, List.mem_cons_self .., E.sub_hashW (Nat.le_refl _) (by omega)⟩
    have iI : ∃ q ∈ [hashW E.S, ⟨E.val .s8, 32⟩, below E.SP 144], Region.Sub ⟨at' E.S oIh, 32⟩ q :=
      ⟨_, List.mem_cons_self .., E.sub_hashW (by rw [oIh_eq, oKp_eq]; omega) (by rw [oIh_eq, oKp_eq]; omega)⟩
    have iR : ∃ q ∈ [hashW E.S, ⟨E.val .s8, 32⟩, below E.SP 144], Region.Sub ⟨E.val .s8, 32⟩ q :=
      ⟨⟨E.val .s8, 32⟩, by simp, fun _ h => h⟩
    have iB : ∃ q ∈ [hashW E.S, ⟨E.val .s8, 32⟩, below E.SP 144], Region.Sub (below E.SP 144) q :=
      ⟨below E.SP 144, by simp, fun _ h => h⟩
    have l1 : ∀ r ∈ [(⟨at' E.S oKp, 64⟩ : Region)], ∃ q ∈ [hashW E.S, ⟨E.val .s8, 32⟩, below E.SP 144],
        Region.Sub r q := fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact iK
    have l2 : ∀ r ∈ [workR E.S, ⟨at' E.S oIh, 32⟩, below E.SP 144],
        ∃ q ∈ [hashW E.S, ⟨E.val .s8, 32⟩, below E.SP 144], Region.Sub r q := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [iW, iI, iB]
    have l3 : ∀ r ∈ [workR E.S, below E.SP 144],
        ∃ q ∈ [hashW E.S, ⟨E.val .s8, 32⟩, below E.SP 144], Region.Sub r q := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [iW, iB]
    have l4 : ∀ r ∈ [workR E.S, ⟨E.val .s8, 32⟩, below E.SP 144],
        ∃ q ∈ [hashW E.S, ⟨E.val .s8, 32⟩, below E.SP 144], Region.Sub r q := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [iW, iR, iB]
    exact (lift hf₁ l1).trans ((lift hf₂ l2).trans ((lift hf₃ l1).trans ((lift hf₄ l3).trans
      ((lift hf₅ l3).trans ((lift hf₆ l3).trans (lift hf' l4))))))

end HEnv

/-! ## The digest -/

theorem bytesAt_add (m : Mem) (A : Addr) (x y : Nat) :
    bytesAt m A (x + y) = bytesAt m A x ++ bytesAt m (A + BitVec.ofNat 64 x) y := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.ofNat_add, BitVec.add_assoc]

theorem mgfPrep_eq {p : Spec.SlhDsa.Params} (h16 : p.n = 16) (r : Reg) :
    Impl.SlhDsa.RISCV64.Sha2.mgfPrep p r = lea .t3 .s2 oMb ++ (copyWordsU .t3 0 r 0 2 ++
      (copyWords .t3 16 .s2 Layout.oPkSeed 2 ++ ([.li .t2 0, .store .w .t2 .t3 64] : List Instr))) := by
  simp only [Impl.SlhDsa.RISCV64.Sha2.mgfPrep, h16, List.append_assoc]

namespace HEnv
variable (E : HEnv)

/-- MGF1's seed around the hash at `oMb + 32`: `R` (16 bytes at `r`, at any
address) and `PK.seed` before it, the counter 0 after it. -/
theorem mgf_ok {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {r : Reg} (hr : r ∈ E.R) (hrp : r ∈ preserved)
    (pR : E.Piece (E.val r) 16) (sR : Region.Disjoint ⟨E.val r, 16⟩ ⟨E.S, 65536⟩)
    {t : State} (hc : E.C t) {Q : State → Prop}
    (k : ∀ t', E.C t' → bytesAt t'.mem (at' E.S oMb) 68 = bytesAt t.mem (E.val r) 16 ++
        bytesAt t.mem (at' E.S Layout.oPkSeed) 16 ++ bytesAt t.mem (at' E.S (oMb + 32)) 32 ++ [0, 0, 0, 0] →
      Frame [⟨at' E.S oMb, 68⟩] t.mem t'.mem → Q t') :
    WP isa (.block (Impl.SlhDsa.RISCV64.Sha2.mgfPrep p r)) t Q := by
  have oP : Layout.oPkSeed = 704 := rfl
  have np := notPres r hrp
  rw [mgfPrep_eq h16]
  refine lea_ok (d := .t3) (b := .s2) (.inr (by decide)) (by rw [oMb_eq]; decide) fun s₁ o₁ e₁ => ?_
  have b3 : s₁.gpr .t3 = at' E.S oMb := by rw [e₁, E.s2 hc]
  have bR : s₁.gpr r = E.val r := by rw [o₁.get r (by simpa using np .t3 (by simp)), E.cst hc r hr]
  have b2 : s₁.gpr .s2 = E.S := by rw [o₁.get .s2 (by decide), E.s2 hc]
  refine copyWordsU_ok (s := s₁) (t := .t3) (sr := r) (d₁ := 0) (d₂ := 0) (w := 2) (by decide)
    (notTmpU r hrp) (by decide) (by decide)
    (by rw [b3, BitVec.add_zero]; exact E.al8 (by rw [oMb_eq]) (by rw [oMb_eq]; omega))
    ⟨by rw [bR, BitVec.add_zero, o₁.rd, o₁.wr]; exact E.in_piece pR hc,
      by rw [b3, BitVec.add_zero]; exact E.in_scr hc o₁.wr (by rw [oMb_eq]; omega),
      by rw [b3, bR, BitVec.add_zero, BitVec.add_zero]
         exact (sR.sub_right (E.sub_scr (o := oMb) (l := 16) (by rw [oMb_eq]; omega))).symm,
      by decide⟩
    fun s₂ k₂ f₂ c₂ => ?_
  have g3 : s₂.gpr .t3 = at' E.S oMb := by rw [k₂.get .t3 (by decide), b3]
  have g2 : s₂.gpr .s2 = E.S := by rw [k₂.get .s2 (by decide), b2]
  have cin : InRegions (s₂.rd ++ s₂.wr) (s₂.gpr .s2 + BitVec.ofNat 64 Layout.oPkSeed) (8 * 2) := by
    rw [g2]; exact E.in_scr' hc (by rw [k₂.wr, o₁.wr]) (by rw [oP]; omega)
  have cout : InRegions s₂.wr (s₂.gpr .t3 + BitVec.ofNat 64 16) (8 * 2) := by
    rw [g3, at_add]; exact E.in_scr hc (by rw [k₂.wr, o₁.wr]) (by rw [oMb_eq]; omega)
  have cdis : Region.Disjoint ⟨s₂.gpr .t3 + BitVec.ofNat 64 16, 8 * 2⟩
      ⟨s₂.gpr .s2 + BitVec.ofNat 64 Layout.oPkSeed, 8 * 2⟩ := by
    rw [g3, g2, at_add]
    exact E.disj_scr (o := oMb + 16) (l := 16) (o' := Layout.oPkSeed) (l' := 16) (.inr (by rw [oMb_eq, oP]; omega))
      (by rw [oMb_eq]; omega) (by rw [oP]; omega)
  refine copyWords_ok (s := s₂) (t := .t3) (sr := .s2) (d₁ := Layout.oPkSeed) (d₂ := 16) (w := 2) (by decide)
    (by decide) (by rw [oP]; decide) (by decide)
    (by rw [g2]; exact E.al8 (by rw [oP]) (by rw [oP]; omega))
    (by rw [g3, at_add]; exact E.al8 (by rw [oMb_eq]) (by rw [oMb_eq]; omega))
    ⟨cin, cout, cdis, by decide⟩ fun s₃ k₃ f₃ c₃ => ?_
  have h3 : s₃.gpr .t3 = at' E.S oMb := by rw [k₃.get .t3 (by decide), g3]
  refine wp_li (imm := 0) (by decide) fun s₄ u₄ => ?_
  refine wp_sw (a := at' E.S (oMb + 64)) (by decide) (by rw [u₄.other .t3 (by decide), h3, at_add])
    (al4_at E.al (by rw [oMb_eq]; have := E.nS; omega) (by rw [oMb_eq]))
    (by rw [u₄.wr]; exact E.in_scr hc (by rw [k₃.wr, k₂.wr, o₁.wr]) (by rw [oMb_eq]; omega)) fun s₅ u₅ =>
      WP.block_nil ?_
  have f₂' : Frame [⟨at' E.S oMb, 16⟩] t.mem s₂.mem := by
    have := f₂; rwa [b3, BitVec.add_zero, o₁.mem] at this
  have f₃' : Frame [⟨at' E.S (oMb + 16), 16⟩] s₂.mem s₃.mem := by
    have := f₃; rwa [g3, at_add] at this
  have f₅ : Frame [⟨at' E.S (oMb + 64), 4⟩] s₃.mem s₅.mem := by
    rw [u₅.mem, u₄.mem]; exact frame_writeW32 _ _ _
  have dis : ∀ {o l o' l' : Nat}, (o + l ≤ o' ∨ o' + l' ≤ o) → o + l ≤ 68 → o' + l' ≤ 68 →
      ∀ q ∈ [(⟨at' E.S (oMb + o'), l'⟩ : Region)], Region.Disjoint ⟨at' E.S (oMb + o), l⟩ q := by
    intro o l o' l' h h₁ h₂ q hq
    simp only [List.mem_singleton] at hq; subst hq
    exact E.disj_scr (by omega) (by rw [oMb_eq]; omega) (by rw [oMb_eq]; omega)
  have e0 : at' E.S oMb = at' E.S (oMb + 0) := rfl
  have sub : ∀ {o l : Nat}, o + l ≤ 68 → ∀ q ∈ [(⟨at' E.S (oMb + o), l⟩ : Region)],
      ∃ q' ∈ [(⟨at' E.S oMb, 68⟩ : Region)], Region.Sub q q' := fun h q hq => by
    simp only [List.mem_singleton] at hq; subst hq
    exact ⟨_, List.mem_singleton_self _, Offset.sub E.S (by omega) (by omega)⟩
  have F : Frame [⟨at' E.S oMb, 68⟩] t.mem s₅.mem :=
    ((f₂'.sub (by rw [e0]; exact sub (o := 0) (by omega))).trans (f₃'.sub (sub (by omega)))).trans
      (f₅.sub (sub (by omega)))
  refine k s₅ (E.call (rs := [⟨at' E.S oMb, 68⟩]) hc (by rw [u₅.rd, u₄.rd, k₃.rd, k₂.rd, o₁.rd])
      (by rw [u₅.wr, u₄.wr, k₃.wr, k₂.wr, o₁.wr]) (by rw [u₅.sp, u₄.sp, k₃.sp, k₂.sp, o₁.sp])
      (fun q hq => by
        have nq := notPres q hq
        rw [u₅.gpr, u₄.other q (nq .t2 (by simp)), k₃.get q (by simpa using nq .t6 (by simp)),
          k₂.get q (notTmpU q hq),
          o₁.get q (by simpa using nq .t3 (by simp))])
      F fun q hq => by
        simp only [List.mem_singleton] at hq; subst hq
        exact E.workFree (by rw [oMb_eq, oKp_eq]; omega) (by rw [oMb_eq, oHs_eq]; omega)) ?_ F
  -- the bytes, in four parts
  rw [show (68 : Nat) = 16 + (16 + (32 + 4)) from rfl, bytesAt_add, bytesAt_add, bytesAt_add, at_add, at_add,
    at_add]
  have p1 : bytesAt s₅.mem (at' E.S oMb) 16 = bytesAt t.mem (E.val r) 16 := by
    rw [bytesAt_frame f₅ (by rw [e0]; exact dis (by omega) (by omega) (by omega)) (by decide),
      bytesAt_frame f₃' (by rw [e0]; exact dis (by omega) (by omega) (by omega)) (by decide)]
    have := c₂; rwa [b3, bR, BitVec.add_zero, BitVec.add_zero, o₁.mem] at this
  have p2 : bytesAt s₅.mem (at' E.S (oMb + 16)) 16 = bytesAt t.mem (at' E.S Layout.oPkSeed) 16 := by
    rw [bytesAt_frame f₅ (dis (by omega) (by omega) (by omega)) (by decide)]
    have := c₃; rw [g3, g2, at_add] at this
    rw [this]
    rw [bytesAt_frame f₂' (fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq
      exact E.disj_scr (.inl (by rw [oMb_eq, oP]; omega)) (by rw [oP]; omega) (by rw [oMb_eq]; omega)) (by decide)]
  have p3 : bytesAt s₅.mem (at' E.S (oMb + 16 + 16)) 32 = bytesAt t.mem (at' E.S (oMb + 32)) 32 := by
    rw [show oMb + 16 + 16 = oMb + 32 from rfl,
      bytesAt_frame f₅ (dis (by omega) (by omega) (by omega)) (by decide),
      bytesAt_frame f₃' (dis (by omega) (by omega) (by omega)) (by decide),
      bytesAt_frame f₂' (by rw [e0]; exact dis (by omega) (by omega) (by omega)) (by decide)]
  have p4 : bytesAt s₅.mem (at' E.S (oMb + 16 + 16 + 32)) 4 = [0, 0, 0, 0] := by
    rw [show oMb + 16 + 16 + 32 = oMb + 64 from rfl, u₅.mem, u₄.gpr, bytesAt_writeW32]
    decide
  rw [p1, p2, p3, p4]
  simp only [List.append_assoc]

/-- `hashD`: the digest `SHA-256(R ‖ PK.seed ‖ D ‖ toByte(0, 4))`, `D` being
`SHA-256(R ‖ PK.seed ‖ PK.root ‖ M′)`, `R` the 16 bytes at `r`, to `oDigest`. -/
theorem hashD_ok {p : Spec.SlhDsa.Params} (h16 : p.n = 16)
    (r3 : .s3 ∈ E.R) (r4 : .s4 ∈ E.R) (r5 : .s5 ∈ E.R) (r6 : .s6 ∈ E.R)
    {r : Reg} (hr : r ∈ E.R) (hrp : r ∈ preserved)
    (pR : E.Piece (E.val r) 16) (sR : Region.Disjoint ⟨E.val r, 16⟩ ⟨E.S, 65536⟩)
    (pctx : E.Piece (E.val .s5) (E.val .s6).toNat) (pmsg : E.Piece (E.val .s3) (E.val .s4).toNat)
    (hlen : 50 + (E.val .s6).toNat + (E.val .s4).toNat < 2 ^ 64)
    (hDf : E.Free ⟨at' E.S Layout.oDigest, 32⟩)
    {t : State} (hc : E.C t) {Q : State → Prop}
    (k : ∀ t', E.C t' → bytesAt t'.mem (at' E.S Layout.oDigest) 32 = Spec.Sha256.hash (bytesAt t.mem (E.val r) 16 ++
        bytesAt t.mem (at' E.S Layout.oPkSeed) 16 ++ Spec.Sha256.hash (bytesAt t.mem (E.val r) 16 ++
          bytesAt t.mem (at' E.S Layout.oPkSeed) 16 ++ bytesAt t.mem (at' E.S Layout.oPkRoot) 16 ++
          bytesAt t.mem (at' E.S Layout.oHdr) 2 ++ bytesAt t.mem (E.val .s5) (E.val .s6).toNat ++
          bytesAt t.mem (E.val .s3) (E.val .s4).toNat) ++ [0, 0, 0, 0]) →
      Frame [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 144] t.mem t'.mem → Q t') :
    WP isa (Impl.SlhDsa.RISCV64.Sha2.hashD p r) t Q := by
  have oP : Layout.oPkSeed = 704 := rfl
  have oR : Layout.oPkRoot = 736 := rfl
  have oD : Layout.oDigest = 768 := rfl
  have l6 := (E.val .s6).isLt
  have l4 := (E.val .s4).isLt
  unfold Impl.SlhDsa.RISCV64.Sha2.hashD
  have e : ([([.addi .a2 r 0], p.n), (lea .a2 .s2 Layout.oPkSeed, p.n), (lea .a2 .s2 Layout.oPkRoot, p.n)] :
      List (List Instr × Nat)) =
      ([([.addi .a2 r 0], 16, E.val r), (lea .a2 .s2 Layout.oPkSeed, 16, at' E.S Layout.oPkSeed),
        (lea .a2 .s2 Layout.oPkRoot, 16, at' E.S Layout.oPkRoot)] : List (List Instr × Nat × Addr)).map
        fun q => (q.1, q.2.1) := by simp [h16]
  rw [e]
  -- the hash of the message
  refine WP.seq (E.hashM_ok r3 r4 r5 r6
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨E.mv_reg0 (by decide) hr, pR⟩
      · exact ⟨E.mv_lea (d := .a2) (o := Layout.oPkSeed) (by decide) (by rw [oP]; omega),
          E.piece_scr (o := Layout.oPkSeed) (l := 16) (by rw [oP, oHs_eq]; omega)⟩
      · exact ⟨E.mv_lea (d := .a2) (o := Layout.oPkRoot) (by decide) (by rw [oR]; omega),
          E.piece_scr (o := Layout.oPkRoot) (l := 16) (by rw [oR, oHs_eq]; omega)⟩)
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) pctx pmsg
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
      (dst := lea .a2 .s2 (oMb + 2 * p.n)) (D := at' E.S (oMb + 32))
      (by rw [h16]; exact E.mv_lea (d := .a2) (by decide) (by rw [oMb_eq]; omega))
      (fun _ hc' => E.covers_scr hc' (by rw [oMb_eq]; omega))
      (E.disj_scr (.inl (by rw [oMb_eq, oHs_eq]; omega)) (by rw [oMb_eq]; omega) (by rw [oHs_eq]; omega))
      (E.stk_scr (by rw [oMb_eq]; omega))
      (E.workFree (by rw [oMb_eq, oKp_eq]; omega) (by rw [oMb_eq, oHs_eq]; omega)) hc fun t₁ c₁ hd₁ hf₁ => ?_)
  -- MGF1's seed
  refine WP.seq (E.mgf_ok h16 hr hrp pR sR c₁ fun t₂ c₂ hb₂ hf₂ => ?_)
  -- its hash
  simp only [Impl.SlhDsa.RISCV64.Sha2.imm, h16]
  refine WP.seq (E.init_ok c₂ fun t₃ c₃ hR₃ hf₃ => ?_)
  have pMb : E.Piece (at' E.S oMb) 68 := E.piece_scr (by rw [oMb_eq, oHs_eq]; omega)
  refine WP.seq (E.upd_ok (c := 0) (l := 68) (A := at' E.S oMb)
    (E.mv_imm (d := .a1) (by decide) (by decide)) (E.mv_lea (by decide) (by rw [oMb_eq]; omega))
    (E.mv_imm (d := .a3) (by decide) (by decide)) pMb c₃ hR₃ rfl fun t₄ c₄ hR₄ hf₄ => ?_)
  refine E.fin_ok (c := 68) (E.mv_imm (d := .a1) (by decide) (by decide))
    (E.mv_lea (d := .a2) (o := Layout.oDigest) (by decide) (by rw [oD]; omega))
    (fun _ hc' => E.covers_scr hc' (by rw [oD]; omega))
    (E.disj_scr (.inl (by rw [oD, oHs_eq]; omega)) (by rw [oD]; omega) (by rw [oHs_eq]; omega))
    (E.stk_scr (by rw [oD]; omega)) hDf c₄ hR₄
    (by rw [List.nil_append, bytesAt_length]) (by decide)
    fun t' c' hd' hf' => k t' c' ?_ ?_
  · -- the bytes
    have hmb : bytesAt t₃.mem (at' E.S oMb) 68 = bytesAt t₂.mem (at' E.S oMb) 68 := E.keep pMb hf₃
    have hx : ∀ {X : Region}, X.Disjoint (workR E.S) → X.Disjoint ⟨at' E.S (oMb + 32), 32⟩ →
        (below E.SP 144).Disjoint X → X.len ≤ 2 ^ 64 →
        bytesAt t₁.mem X.base X.len = bytesAt t.mem X.base X.len := fun hw hd hk hl =>
      bytesAt_frame hf₁ (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        exacts [hw, hd, hk.symm]) hl
    have hRt : bytesAt t₁.mem (E.val r) 16 = bytesAt t.mem (E.val r) 16 :=
      hx (X := ⟨E.val r, 16⟩) pR.work (sR.sub_right (E.sub_scr (by rw [oMb_eq]; omega))) pR.stk
        (show 16 ≤ 2 ^ 64 by decide)
    have hPt : bytesAt t₁.mem (at' E.S Layout.oPkSeed) 16 = bytesAt t.mem (at' E.S Layout.oPkSeed) 16 :=
      hx (X := ⟨at' E.S Layout.oPkSeed, 16⟩)
        (E.disj_scr (.inl (by rw [oP, oHs_eq]; omega)) (by rw [oP]; omega) (by rw [oHs_eq]; omega))
        (E.disj_scr (.inl (by rw [oP, oMb_eq]; omega)) (by rw [oP]; omega) (by rw [oMb_eq]; omega))
        (E.stk_scr (by rw [oP]; omega)) (show 16 ≤ 2 ^ 64 by decide)
    rw [List.nil_append, hmb, hb₂, hRt, hPt, hd₁] at hd'
    rw [hd']
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  · -- the frame
    have lift : ∀ {rs : List Region} {m m' : Mem}, Frame rs m m' →
        (∀ q ∈ rs, ∃ q' ∈ [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 144], Region.Sub q q') →
        Frame [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 144] m m' := fun hf h => hf.sub h
    have iW : ∃ q ∈ [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 144], Region.Sub (workR E.S) q :=
      ⟨_, List.mem_cons_self .., E.work_hashW⟩
    have iB : ∃ q ∈ [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 144], Region.Sub (below E.SP 144) q :=
      ⟨below E.SP 144, by simp, fun _ h => h⟩
    have iD : ∃ q ∈ [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 144],
        Region.Sub ⟨at' E.S Layout.oDigest, 32⟩ q := ⟨⟨at' E.S Layout.oDigest, 32⟩, by simp, fun _ h => h⟩
    have iM : ∀ {o l : Nat}, oMb ≤ o → o + l ≤ oMb + 68 →
        ∃ q ∈ [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 144], Region.Sub ⟨at' E.S o, l⟩ q :=
      fun h₁ h₂ => ⟨_, List.mem_cons_self .., E.sub_hashW (by rw [oKp_eq]; rw [oMb_eq] at h₁; omega)
        (by rw [oKp_eq]; rw [oMb_eq] at h₂; omega)⟩
    have l3 : ∀ q ∈ [workR E.S, below E.SP 144],
        ∃ q' ∈ [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 144], Region.Sub q q' := fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [iW, iB]
    refine (lift hf₁ fun q hq => ?_).trans ((lift hf₂ fun q hq => ?_).trans ((lift hf₃ l3).trans
      ((lift hf₄ l3).trans (lift hf' fun q hq => ?_))))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [iW, iM (by omega) (by omega), iB]
    · simp only [List.mem_singleton] at hq; subst hq; exact iM (Nat.le_refl _) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [iW, iD, iB]

end HEnv

end VG.Proof.SlhDsa.RISCV64.Sha2Hash
