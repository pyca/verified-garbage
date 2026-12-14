module

public import VerifiedGarbage.Proof.SlhDsa.AArch64.TopShared
public import VerifiedGarbage.Proof.Pbkdf2.Md.AArch64.Calls
public import VerifiedGarbage.Impl.SlhDsa.AArch64.Sha2
public import VerifiedGarbage.Proof.SlhDsa.AArch64.Thash4Sha2Build
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA (SHA2) on AArch64: the hashes of the message

The code of `Impl.SlhDsa.AArch64.Sha2` that hashes the message, in any
state that keeps what the bodies of `sign` and `verify` keep (`HEnv`): the
moves of the streaming functions' arguments (`Mv`), their calls (`init_ok`,
`upd_ok`, `fin_ok`), SHA-256 of pieces and then `M′` (`hashM_ok`), `R` as
HMAC-SHA-256 (`hashR_ok`) and the digest as the first block of MGF1
(`hashD_ok`), as on x86-64 (`Proof/SlhDsa/X86_64/Sha2Hash.lean`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.AArch64.Sha2Hash

open VG VG.AArch64
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.AArch64 (Layout movV lea copyWords)
open VG.Impl.SlhDsa.AArch64.Sha2 (oKp oIh oMb oHs oHw)
open VG.Proof.MlKem.AArch64 (Only Keep MemTo wp_nil wp_addImm wp_add)
open VG.Proof.Pbkdf2.Md.AArch64.Calls (StreamOK UpdArgs FinArgs After VecKept init_call upd_call fin_call)
open VG.Proof.Sha3.AArch64 (Upd Mupd)

/-- The streaming state and the working space of its functions. -/
abbrev workR (S : Addr) : Region := ⟨at' S oHs, 256⟩

/-- What the hashes of the message need of the state they run in: where
`scratch` and the stack pointer are, a context `C` that calls (and moves)
changing only caller-saved registers and `Free` regions keep, and the
registers `R` that hold the same values `val` in every state of `C`. -/
structure HEnv where
  S : Addr
  SP : Addr
  C : State → Prop
  Free : Region → Prop
  R : List Reg
  val : Reg → BitVec 64
  sp : ∀ {t}, C t → t.sp = SP
  x19 : ∀ {t}, C t → t.gpr .x19 = S
  cst : ∀ {t}, C t → ∀ r ∈ R, t.gpr r = val r
  call : ∀ {t t' : State} {rs : List Region}, C t → t'.rd = t.rd → t'.wr = t.wr → t'.sp = t.sp →
    (∀ r ∈ preserved, r ≠ .x30 → t'.gpr r = t.gpr r) → VecKept t t' → Frame rs t.mem t'.mem →
    (∀ r ∈ rs, Free r) → C t'
  wk : ∀ {t}, C t → (⟨S, 65536⟩ : Region) ∈ t.wr
  workFree : ∀ {o l}, oKp ≤ o → o + l ≤ oHs + 256 → Free ⟨at' S o, l⟩
  stkFree : Free (below SP 16)
  stkScr : (below SP 16).Disjoint ⟨S, 65536⟩
  sp16 : 16 ≤ SP.toNat
  nS : S.toNat + 65536 ≤ 2 ^ 64

namespace HEnv

variable (E : HEnv)

theorem oHs_eq : oHs = 32744 := rfl
theorem oHw_eq : oHw = 32840 := rfl
theorem oKp_eq : oKp = 32576 := rfl
theorem oIh_eq : oIh = 32640 := rfl
theorem oMb_eq : oMb = 32672 := rfl

theorem sub_scr {o l : Nat} (h : o + l ≤ 65536) : Region.Sub ⟨at' E.S o, l⟩ ⟨E.S, 65536⟩ :=
  Offset.sub_base E.S h

theorem sub_work {o l : Nat} (h₁ : oHs ≤ o) (h₂ : o + l ≤ oHs + 256) : Region.Sub ⟨at' E.S o, l⟩ (workR E.S) :=
  Offset.sub E.S h₁ h₂

theorem covers_scr {t : State} (hc : E.C t) {o l : Nat} (h : o + l ≤ 65536) :
    Covers [⟨at' E.S o, l⟩] t.wr :=
  Covers.of_sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, E.wk hc, o, rfl, h⟩

theorem disj_scr {o l o' l' : Nat} (h : o + l ≤ o' ∨ o' + l' ≤ o) (h₁ : o + l ≤ 65536) (h₂ : o' + l' ≤ 65536) :
    Region.Disjoint ⟨at' E.S o, l⟩ ⟨at' E.S o', l'⟩ :=
  Offset.disjoint E.S h (by omega) (by omega)

theorem stk_scr {o l : Nat} (h : o + l ≤ 65536) : (below E.SP 16).Disjoint ⟨at' E.S o, l⟩ :=
  E.stkScr.sub_right (E.sub_scr h)

theorem stk_eq {t : State} (hc : E.C t) : below t.sp 16 = below E.SP 16 := by rw [E.sp hc]

theorem ctx_only {t t' : State} (hc : E.C t) {ds : List Reg} (ho : Only ds t t') (hd : ∀ d ∈ ds, d ∉ preserved) :
    E.C t' :=
  E.call (rs := []) hc ho.rd ho.wr ho.sp (fun r hr _ => ho.gpr r fun h => hd r h hr) ho.vcs
    (by rw [ho.mem]; exact Frame.refl _ _) fun _ h => absurd h List.not_mem_nil

/-! ## Moves -/

/-- `is` moves `v` into the caller-saved register `d` from every state of `C`. -/
def Mv (is : List Instr) (d : Reg) (v : BitVec 64) : Prop :=
  d ∉ preserved ∧ ∀ t, E.C t → ∀ (is' : List Instr) (Q : State → Prop),
    (∀ t', Only [d] t t' → t'.gpr d = v → WP isa (.block is') t' Q) → WP isa (.block (is ++ is')) t Q

theorem mv_lea {d : Reg} (hd : d ∉ preserved) {o : Nat} (ho : o < 2 ^ 64) :
    E.Mv (lea d .x19 o) d (at' E.S o) :=
  ⟨hd, fun t hc _ _ k => lea_ok (.inr fun e => hd (by rw [e]; decide)) ho fun t' o' e' =>
    k t' o' (by rw [e', E.x19 hc])⟩

theorem mv_imm {d : Reg} (hd : d ∉ preserved) {v : Nat} (hv : v < 2 ^ 64) :
    E.Mv (movV d v) d (BitVec.ofNat 64 v) :=
  ⟨hd, fun _ _ _ _ k => movV_ok hv k⟩

theorem mv_reg {d r : Reg} (hd : d ∉ preserved) (hr : r ∈ E.R) {c : Nat} (hc4 : c < 4096) :
    E.Mv [.addImm .x d r c] d (E.val r + BitVec.ofNat 64 c) :=
  ⟨hd, fun t hc _ _ k => wp_addImm hc4 fun t' o' e' => k t' o' (by rw [e', E.cst hc r hr])⟩

theorem mv_reg0 {d r : Reg} (hd : d ∉ preserved) (hr : r ∈ E.R) : E.Mv [.addImm .x d r 0] d (E.val r) := by
  have := E.mv_reg hd hr (c := 0) (by decide)
  rwa [BitVec.add_zero] at this

theorem mv_sum {c : Nat} (hc4 : c < 4096) (h23 : .x23 ∈ E.R) (h21 : .x21 ∈ E.R) :
    E.Mv [.addImm .x .x1 .x23 c, .add .x .x1 .x1 .x21] .x1 (E.val .x23 + BitVec.ofNat 64 c + E.val .x21) :=
  ⟨by decide, fun t hc _ _ k => wp_addImm hc4 fun t₁ o₁ e₁ => wp_add fun t₂ o₂ e₂ =>
    k t₂ ((o₁.trans o₂).mono (by simp)) (by rw [e₂, e₁, o₁.get .x21 (by decide), E.cst hc _ h23, E.cst hc _ h21])⟩

/-- What a block of moves leaves. -/
structure Moved (t t' : State) : Prop where
  c : E.C t'
  mem : t'.mem = t.mem
  rd : t'.rd = t.rd
  wr : t'.wr = t.wr
  sp : t'.sp = t.sp
  cs : ∀ r ∈ preserved, r ≠ .x30 → t'.gpr r = t.gpr r
  vec : VecKept t t'

theorem Moved.trans {t t' t'' : State} (h₁ : E.Moved t t') (h₂ : E.Moved t' t'') : E.Moved t t'' :=
  ⟨h₂.c, h₂.mem.trans h₁.mem, h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr, h₂.sp.trans h₁.sp,
    fun r hr h => (h₂.cs r hr h).trans (h₁.cs r hr h), h₁.vec.trans h₂.vec⟩

theorem moved_only {t t' : State} (hc : E.C t) {d : Reg} (hd : d ∉ preserved) (o : Only [d] t t') : E.Moved t t' :=
  ⟨E.ctx_only hc o (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hd), o.mem, o.rd, o.wr, o.sp,
    fun r hr _ => o.gpr r fun h => by simp only [List.mem_singleton] at h; subst h; exact hd hr, o.vcs⟩

theorem Moved.of_only {t t' : State} (hc : E.C t') {ds : List Reg} (o : Only ds t t')
    (hd : ∀ d ∈ ds, d ∉ preserved) : E.Moved t t' :=
  ⟨hc, o.mem, o.rd, o.wr, o.sp, fun r hr _ => o.gpr r fun h => hd r h hr, o.vcs⟩

/-- Moves, one after the other, into distinct registers. -/
theorem mvs : ∀ (ms : List (List Instr × Reg × BitVec 64)), (∀ m ∈ ms, E.Mv m.1 m.2.1 m.2.2) →
    (ms.map (·.2.1)).Nodup → ∀ {t : State}, E.C t →
    WP isa (.block (ms.flatMap (·.1))) t fun t' =>
      E.C t' ∧ Only (ms.map (·.2.1)) t t' ∧ ∀ m ∈ ms, t'.gpr m.2.1 = m.2.2
  | [], _, _, t, hc => wp_nil ⟨hc, Only.refl _ _, fun _ h => absurd h List.not_mem_nil⟩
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

theorem bytesAt_len (m : Mem) (a : Addr) (l : Nat) : (bytesAt m a l).length = l := by simp [bytesAt]

theorem b256 (m : Mem) (a : Addr) (n : Nat) : Spec.Sha256.bytesAt m a n = bytesAt m a n := rfl

/-- A piece of a message: where it is, apart from the working space and the calls' stack. -/
structure Piece (A : Addr) (l : Nat) : Prop where
  cov : ∀ t, E.C t → Covers [⟨A, l⟩] (t.rd ++ t.wr)
  work : Region.Disjoint ⟨A, l⟩ (workR E.S)
  stk : (below E.SP 16).Disjoint ⟨A, l⟩
  len : l < 2 ^ 64

/-- A piece in `scratch`, below the working space. -/
theorem piece_scr {o l : Nat} (h : o + l ≤ oHs) : E.Piece (at' E.S o) l :=
  ⟨fun _ hc => Covers.right (E.covers_scr hc (by have := oHs_eq; omega)),
    E.disj_scr (.inl h) (by have := oHs_eq; omega) (by have := oHs_eq; omega),
    E.stk_scr (by have := oHs_eq; omega), by have := oHs_eq; omega⟩

theorem keep {A : Addr} {l : Nat} (hp : E.Piece A l) {m m' : Mem} (hf : Frame [workR E.S, below E.SP 16] m m') :
    bytesAt m' A l = bytesAt m A l :=
  bytesAt_frame hf (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hp.work
    · exact hp.stk.symm) (Nat.le_of_lt hp.len)

section
variable {H : Impl.Pbkdf2.Md.AArch64.Stream} (hH : StreamOK H) (hS : H.S = 96) (hWb : hH.Wb ≤ 160)

theorem st_sub (hS : H.S = 96) : Region.Sub ⟨at' E.S oHs, H.S⟩ (workR E.S) := by
  rw [hS]; exact E.sub_work (Nat.le_refl _) (by omega)

theorem sc_sub (hWb : hH.Wb ≤ 160) : Region.Sub ⟨at' E.S oHw, hH.Wb⟩ (workR E.S) :=
  E.sub_work (by rw [oHw_eq, oHs_eq]; omega) (by rw [oHw_eq, oHs_eq]; omega)

theorem st_sc (hS : H.S = 96) (hWb : hH.Wb ≤ 160) :
    Region.Disjoint ⟨at' E.S oHs, H.S⟩ ⟨at' E.S oHw, hH.Wb⟩ := by
  rw [hS]; exact E.disj_scr (.inl (by rw [oHw_eq, oHs_eq])) (by rw [oHs_eq]; omega) (by rw [oHw_eq]; omega)

theorem frame_work {t t' : State} (hc : E.C t) {ws : List Region} (hws : ∀ r ∈ ws, Region.Sub r (workR E.S))
    (hf : Frame (ws ++ [below t.sp 16]) t.mem t'.mem) : Frame [workR E.S, below E.SP 16] t.mem t'.mem :=
  hf.sub fun r hr => by
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨_, List.mem_cons_self .., hws r hr⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨below E.SP 16, by simp, by rw [E.sp hc]; exact fun _ h => h⟩

theorem free_work {t : State} (hc : E.C t) {ws : List Region} (hws : ∀ r ∈ ws, ∃ o l, r = ⟨at' E.S o, l⟩ ∧
    oHs ≤ o ∧ o + l ≤ oHs + 256) : ∀ r ∈ ws ++ [below t.sp 16], E.Free r := fun r hr => by
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨o, l, rfl, h₁, h₂⟩ := hws r hr; exact E.workFree (by rw [oKp_eq]; rw [oHs_eq] at h₁; omega) h₂
  · simp only [List.mem_singleton] at hr; subst hr; rw [E.sp hc]; exact E.stkFree

include hS in
/-- The call of `init`. -/
theorem init_ok {t : State} (hc : E.C t) {Q : State → Prop}
    (k : ∀ t', E.C t' → hH.SH.Repr t'.mem (at' E.S oHs) [] → Frame [workR E.S, below E.SP 16] t.mem t'.mem → Q t') :
    WP isa (.seq (.block (lea .x0 .x19 oHs)) (.call H.initN H.initC)) t Q := by
  rw [← List.append_nil (lea .x0 .x19 oHs)]
  refine WP.seq (WP.mono ((E.mv_lea (d := .x0) (by decide) (o := oHs) (by rw [oHs_eq]; omega)).2 t hc [] _
    fun t₁ o₁ e₁ => wp_nil (Q := fun t₁ => E.C t₁ ∧ Only [.x0] t t₁ ∧ t₁.gpr .x0 = at' E.S oHs)
      ⟨E.ctx_only hc o₁ (by decide), o₁, e₁⟩) fun t₁ ⟨c₁, o₁, e₁⟩ => ?_)
  refine init_call hH e₁ (by rw [hS]; exact E.covers_scr c₁ (by rw [oHs_eq]; omega)) fun t' af hR =>
    k t' (E.call c₁ af.rd af.wr af.sp af.cs af.vec af.frame (E.free_work c₁ fun r hr => ?_)) hR ?_
  · simp only [List.mem_singleton] at hr; subst hr
    exact ⟨oHs, H.S, rfl, Nat.le_refl _, by rw [hS]; omega⟩
  · rw [← o₁.mem]
    exact E.frame_work c₁ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact E.st_sub hS) af.frame

include hS hWb in
/-- A call of `update` with the count `c`, the `l` bytes at `A`. -/
theorem upd_ok {cnt src len : List Instr} {c l : Nat} {A : Addr}
    (h1 : E.Mv cnt .x1 (BitVec.ofNat 64 c)) (h2 : E.Mv src .x2 A) (h3 : E.Mv len .x3 (BitVec.ofNat 64 l))
    (hp : E.Piece A l) {t : State} (hc : E.C t) {m : List Byte}
    (hR : hH.SH.Repr t.mem (at' E.S oHs) m) (hm : m.length = c) {Q : State → Prop}
    (k : ∀ t', E.C t' → hH.SH.Repr t'.mem (at' E.S oHs) (m ++ bytesAt t.mem A l) →
      Frame [workR E.S, below E.SP 16] t.mem t'.mem → Q t') :
    WP isa (.seq (.block (lea .x0 .x19 oHs ++ cnt ++ src ++ len ++ lea .x4 .x19 oHw)) (.call H.updN H.updC)) t Q := by
  have e : lea .x0 .x19 oHs ++ cnt ++ src ++ len ++ lea .x4 .x19 oHw =
      ([(lea .x0 .x19 oHs, .x0, at' E.S oHs), (cnt, .x1, BitVec.ofNat 64 c), (src, .x2, A),
        (len, .x3, BitVec.ofNat 64 l), (lea .x4 .x19 oHw, .x4, at' E.S oHw)] :
        List (List Instr × Reg × BitVec 64)).flatMap (·.1) := by simp
  rw [e]
  refine WP.seq (WP.mono (E.mvs [(lea .x0 .x19 oHs, .x0, at' E.S oHs), (cnt, .x1, BitVec.ofNat 64 c), (src, .x2, A),
        (len, .x3, BitVec.ofNat 64 l), (lea .x4 .x19 oHw, .x4, at' E.S oHw)] (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact E.mv_lea (d := .x0) (by decide) (by rw [oHs_eq]; omega)
    · exact h1
    · exact h2
    · exact h3
    · exact E.mv_lea (d := .x4) (by decide) (by rw [oHw_eq]; omega))
    (by simp only [List.map_cons, List.map_nil]; decide) hc) fun t₁ ⟨c₁, o₁, hv⟩ => ?_)
  have v : ∀ x ∈ ([(lea .x0 .x19 oHs, .x0, at' E.S oHs), (cnt, .x1, BitVec.ofNat 64 c), (src, .x2, A),
        (len, .x3, BitVec.ofNat 64 l), (lea .x4 .x19 oHw, .x4, at' E.S oHw)] :
        List (List Instr × Reg × BitVec 64)), t₁.gpr x.2.1 = x.2.2 := hv
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at v
  obtain ⟨e0, e1, e2, e3, e4⟩ := v
  have sk : below t₁.sp 16 = below E.SP 16 := E.stk_eq c₁
  have ua : UpdArgs hH t₁ (at' E.S oHs) A (at' E.S oHw) l :=
    { x0 := e0, x2 := e2, x3 := by rw [e3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp.len], x4 := e4,
      cd := hp.cov t₁ c₁,
      cw := Covers.pair (by rw [hS]; exact E.covers_scr c₁ (by rw [oHs_eq]; omega))
        (E.covers_scr c₁ (by rw [oHw_eq]; omega)),
      st_sc := E.st_sc hH hS hWb,
      d_st := hp.work.sub_right (E.st_sub hS),
      d_sc := hp.work.sub_right (E.sc_sub hH hWb),
      sp16 := by rw [E.sp c₁]; exact E.sp16,
      stk_st := by rw [sk]; exact (E.stkScr.sub_right (E.sub_scr (o := oHs) (l := 256) (by have := oHs_eq; omega))).sub_right (E.st_sub hS),
      stk_d := by rw [sk]; exact hp.stk,
      stk_sc := by rw [sk]; exact E.stk_scr (o := oHw) (l := hH.Wb) (by have := oHw_eq; omega) }
  refine upd_call hH ua fun t' af hpost => k t' (E.call c₁ af.rd af.wr af.sp af.cs af.vec af.frame
    (E.free_work c₁ fun r hr => ?_)) ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨oHs, H.S, rfl, Nat.le_refl _, by rw [hS]; omega⟩
    · exact ⟨oHw, hH.Wb, rfl, by rw [oHw_eq, oHs_eq]; omega, by rw [oHw_eq, oHs_eq]; omega⟩
  · have := hpost m (by rw [o₁.mem]; exact hR) (by rw [e1, hm])
    rwa [b256, o₁.mem] at this
  · rw [← o₁.mem]
    exact E.frame_work c₁ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact E.st_sub hS
      · exact E.sc_sub hH hWb) af.frame

include hS hWb in
/-- A call of `finalize` with the count `c`, to the 32 bytes at `D`. -/
theorem fin_ok (hF : H.F = 32) {cnt dst : List Instr} {c : Nat} {D : Addr}
    (h1 : E.Mv cnt .x1 (BitVec.ofNat 64 c)) (h2 : E.Mv dst .x2 D) (hDc : ∀ t, E.C t → Covers [⟨D, 32⟩] t.wr)
    (hDw : Region.Disjoint ⟨D, 32⟩ (workR E.S)) (hDk : (below E.SP 16).Disjoint ⟨D, 32⟩) (hDf : E.Free ⟨D, 32⟩)
    {t : State} (hc : E.C t) {m : List Byte} (hR : hH.SH.Repr t.mem (at' E.S oHs) m) (hm : m.length = c)
    (hm64 : c < 2 ^ 64) {Q : State → Prop}
    (k : ∀ t', E.C t' → (bytesAt t'.mem D 32).take H.D = hH.SH.H.hash m →
      Frame [workR E.S, ⟨D, 32⟩, below E.SP 16] t.mem t'.mem → Q t') :
    WP isa (.seq (.block (lea .x0 .x19 oHs ++ cnt ++ dst ++ lea .x3 .x19 oHw)) (.call H.finN H.finC)) t Q := by
  have e : lea .x0 .x19 oHs ++ cnt ++ dst ++ lea .x3 .x19 oHw =
      ([(lea .x0 .x19 oHs, .x0, at' E.S oHs), (cnt, .x1, BitVec.ofNat 64 c), (dst, .x2, D),
        (lea .x3 .x19 oHw, .x3, at' E.S oHw)] : List (List Instr × Reg × BitVec 64)).flatMap (·.1) := by simp
  rw [e]
  refine WP.seq (WP.mono (E.mvs [(lea .x0 .x19 oHs, .x0, at' E.S oHs), (cnt, .x1, BitVec.ofNat 64 c), (dst, .x2, D),
        (lea .x3 .x19 oHw, .x3, at' E.S oHw)] (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact E.mv_lea (d := .x0) (by decide) (by rw [oHs_eq]; omega)
    · exact h1
    · exact h2
    · exact E.mv_lea (d := .x3) (by decide) (by rw [oHw_eq]; omega))
    (by simp only [List.map_cons, List.map_nil]; decide) hc) fun t₁ ⟨c₁, o₁, hv⟩ => ?_)
  have v : ∀ x ∈ ([(lea .x0 .x19 oHs, .x0, at' E.S oHs), (cnt, .x1, BitVec.ofNat 64 c), (dst, .x2, D),
        (lea .x3 .x19 oHw, .x3, at' E.S oHw)] : List (List Instr × Reg × BitVec 64)), t₁.gpr x.2.1 = x.2.2 := hv
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at v
  obtain ⟨e0, e1, e2, e3⟩ := v
  have sk : below t₁.sp 16 = below E.SP 16 := E.stk_eq c₁
  have fa : FinArgs hH t₁ (at' E.S oHs) D (at' E.S oHw) :=
    { x0 := e0, x2 := e2, x3 := e3,
      cw := Covers.cons (by rw [hS]; exact E.covers_scr c₁ (by rw [oHs_eq]; omega))
        (Covers.pair (by rw [hF]; exact hDc t₁ c₁) (E.covers_scr c₁ (by rw [oHw_eq]; omega))),
      st_o := by rw [hF]; exact (hDw.sub_right (E.st_sub hS)).symm,
      st_sc := E.st_sc hH hS hWb,
      o_sc := by rw [hF]; exact hDw.sub_right (E.sc_sub hH hWb),
      sp16 := by rw [E.sp c₁]; exact E.sp16,
      stk_st := by
        rw [sk]; exact (E.stkScr.sub_right (E.sub_scr (o := oHs) (l := 256) (by have := oHs_eq; omega))).sub_right
          (E.st_sub hS),
      stk_o := by rw [sk, hF]; exact hDk,
      stk_sc := by rw [sk]; exact E.stk_scr (o := oHw) (l := hH.Wb) (by have := oHw_eq; omega) }
  refine fin_call hH fa fun t' af hpost => k t' (E.call c₁ af.rd af.wr af.sp af.cs af.vec af.frame fun r hr => ?_) ?_ ?_
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl) | rfl
    · rw [hS]; exact E.workFree (by rw [oKp_eq, oHs_eq]; omega) (by omega)
    · rw [hF]; exact hDf
    · exact E.workFree (by rw [oHw_eq, oKp_eq]; omega) (by rw [oHw_eq, oHs_eq]; omega)
    · rw [E.sp c₁]; exact E.stkFree
  · have := hpost m (by rw [o₁.mem]; exact hR) (by omega) (by rw [e1, hm])
    rwa [hF, b256] at this
  · rw [← o₁.mem]
    refine af.frame.sub fun r hr => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl) | rfl
    · exact ⟨_, List.mem_cons_self .., E.st_sub hS⟩
    · rw [hF]; exact ⟨⟨D, 32⟩, by simp, fun _ h => h⟩
    · exact ⟨_, List.mem_cons_self .., E.sc_sub hH hWb⟩
    · rw [E.sp c₁]; exact ⟨below E.SP 16, by simp, fun _ h => h⟩

theorem length_pieces (m : Mem) (qs : List (List Instr × Nat × Addr)) :
    (qs.flatMap fun q => bytesAt m q.2.2 q.2.1).length = (qs.map (·.2.1)).sum := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [List.flatMap_cons, List.length_append, bytesAt_len, ih, List.map_cons, List.sum_cons]

include hS hWb in
/-- `update` with the pieces `qs`, each its moves into `x2` of its address,
its length and its address, the first after `c` bytes. -/
theorem pieces_ok {f : Impl.SlhDsa.AArch64.Sha2.Fns} (hf : f.hs = H) (qs : List (List Instr × Nat × Addr)) :
    ∀ (c : Nat) {K : Prog isa} {t : State} {m : List Byte} {Q : State → Prop},
    (∀ q ∈ qs, E.Mv q.1 .x2 q.2.2 ∧ E.Piece q.2.2 q.2.1) → c + (qs.map (·.2.1)).sum < 2 ^ 64 → E.C t →
    hH.SH.Repr t.mem (at' E.S oHs) m → m.length = c →
    (∀ t', E.C t' → hH.SH.Repr t'.mem (at' E.S oHs) (m ++ qs.flatMap (fun q => bytesAt t.mem q.2.2 q.2.1)) →
      Frame [workR E.S, below E.SP 16] t.mem t'.mem → WP isa K t' Q) →
    WP isa (Impl.SlhDsa.AArch64.Sha2.sPieces f c (qs.map fun q => (q.1, q.2.1)) K) t Q := by
  subst hf
  induction qs with
  | nil =>
    intro c K t m Q _ _ hc hR _ k
    simp only [List.map_nil, Impl.SlhDsa.AArch64.Sha2.sPieces]
    exact k t hc (by simpa using hR) (Frame.refl _ _)
  | cons q qs ih =>
    obtain ⟨a, l, A⟩ := q
    intro c K t m Q hq hsum hc hR hm k
    obtain ⟨hmv, hp⟩ := hq (a, l, A) List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at hsum
    simp only [List.map_cons, Impl.SlhDsa.AArch64.Sha2.sPieces, Impl.SlhDsa.AArch64.Sha2.sUpd,
      Impl.SlhDsa.AArch64.Sha2.imm]
    refine WP.seq (E.upd_ok hH hS hWb (c := c) (l := l) (A := A)
      (E.mv_imm (d := .x1) (by decide) (show c < 2 ^ 64 by omega)) hmv
      (E.mv_imm (d := .x3) (by decide) (show l < 2 ^ 64 by omega)) hp hc hR hm fun t₁ c₁ hR₁ hf₁ => ?_)
    refine ih (c + l) (fun q hq' => hq q (List.mem_cons_of_mem _ hq')) (by omega) c₁ hR₁
      (by simp only [List.length_append, bytesAt_len, hm]) fun t' c' hR' hf' => k t' c' ?_ (hf₁.trans hf')
    have e : qs.flatMap (fun q => bytesAt t₁.mem q.2.2 q.2.1) = qs.flatMap (fun q => bytesAt t.mem q.2.2 q.2.1) := by
      simp only [List.flatMap]
      exact congrArg List.flatten (List.map_congr_left fun q hq' => E.keep (hq q (List.mem_cons_of_mem _ hq')).2 hf₁)
    rw [e] at hR'
    simpa only [List.flatMap_cons, List.append_assoc] using hR'

theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

theorem add_ofNat (x : BitVec 64) (n : Nat) : x + BitVec.ofNat 64 n = BitVec.ofNat 64 (x.toNat + n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

include hS hWb in
/-- `hashM`: SHA-256 of the pieces `qs`, then of `M′` (the two bytes at
`oHdr`, `ctx_len` bytes at `ctx`, `msg_len` bytes at `msg`, in `x22`, `x23`,
`x20`, `x21`), to the 32 bytes at `D`. -/
theorem hashM_ok {f : Impl.SlhDsa.AArch64.Sha2.Fns} (hf : f.hs = H) (hF : H.F = 32) (hD : H.D = 32)
    (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x)
    (r20 : .x20 ∈ E.R) (r21 : .x21 ∈ E.R) (r22 : .x22 ∈ E.R) (r23 : .x23 ∈ E.R)
    {qs : List (List Instr × Nat × Addr)}
    (hq : ∀ q ∈ qs, E.Mv q.1 .x2 q.2.2 ∧ E.Piece q.2.2 q.2.1) (hsum : (qs.map (·.2.1)).sum + 2 < 4096)
    (pctx : E.Piece (E.val .x22) (E.val .x23).toNat) (pmsg : E.Piece (E.val .x20) (E.val .x21).toNat)
    (hlen : (qs.map (·.2.1)).sum + 2 + (E.val .x23).toNat + (E.val .x21).toNat < 2 ^ 64)
    {dst : List Instr} {D : Addr} (hdst : E.Mv dst .x2 D)
    (hDc : ∀ t, E.C t → Covers [⟨D, 32⟩] t.wr)
    (hDw : Region.Disjoint ⟨D, 32⟩ (workR E.S)) (hDk : (below E.SP 16).Disjoint ⟨D, 32⟩) (hDf : E.Free ⟨D, 32⟩)
    {t : State} (hc : E.C t) {Q : State → Prop}
    (k : ∀ t', E.C t' → bytesAt t'.mem D 32 = Spec.Sha256.hash ((qs.flatMap fun q => bytesAt t.mem q.2.2 q.2.1) ++
        bytesAt t.mem (at' E.S Layout.oHdr) 2 ++ bytesAt t.mem (E.val .x22) (E.val .x23).toNat ++
        bytesAt t.mem (E.val .x20) (E.val .x21).toNat) →
      Frame [workR E.S, ⟨D, 32⟩, below E.SP 16] t.mem t'.mem → Q t') :
    WP isa (Impl.SlhDsa.AArch64.Sha2.hashM f (qs.map fun q => (q.1, q.2.1)) dst) t Q := by
  have es : ((qs.map fun q => (q.1, q.2.1)).map Prod.snd).sum = (qs.map (·.2.1)).sum := by
    simp only [List.map_map, Function.comp_def]
  have phdr : E.Piece (at' E.S Layout.oHdr) 2 := E.piece_scr (by rw [oHs_eq]; decide)
  generalize hcs : (qs.map (·.2.1)).sum = c at hsum hlen
  have hl23 := (E.val .x23).isLt
  have hl21 := (E.val .x21).isLt
  unfold Impl.SlhDsa.AArch64.Sha2.hashM
  simp only [es, hcs]
  subst hf
  -- `init`
  refine WP.seq (E.init_ok hH hS hc fun t₀ c₀ hR₀ hf₀ => ?_)
  -- the pieces
  refine E.pieces_ok hH hS hWb rfl qs 0 hq (by omega) c₀ hR₀ rfl fun t₁ c₁ hR₁ hf₁ => ?_
  have hm₁ : ([] ++ qs.flatMap fun (q : List Instr × Nat × Addr) => bytesAt t₀.mem q.2.2 q.2.1).length = c := by
    rw [List.nil_append, length_pieces, hcs]
  simp only [Impl.SlhDsa.AArch64.Sha2.sUpd, Impl.SlhDsa.AArch64.Sha2.sFin, Impl.SlhDsa.AArch64.Sha2.imm]
  -- the two bytes at `oHdr`
  refine WP.seq (E.upd_ok hH hS hWb (c := c) (l := 2) (A := at' E.S Layout.oHdr)
    (E.mv_imm (d := .x1) (by decide) (show c < 2 ^ 64 by omega))
    (E.mv_lea (d := .x2) (by decide) (by simp only [Layout.oHdr, Layout.oTop]; omega))
    (E.mv_imm (d := .x3) (by decide) (show 2 < 2 ^ 64 by omega)) phdr c₁ hR₁ hm₁ fun t₂ c₂ hR₂ hf₂ => ?_)
  -- the context string
  refine WP.seq (E.upd_ok hH hS hWb (c := c + 2) (l := (E.val .x23).toNat) (A := E.val .x22)
    (E.mv_imm (d := .x1) (by decide) (show c + 2 < 2 ^ 64 by omega)) (E.mv_reg0 (by decide) r22)
    (by rw [ofNat_toNat64]; exact E.mv_reg0 (d := .x3) (by decide) r23)
    pctx c₂ hR₂ (by rw [List.length_append, hm₁, bytesAt_len]) fun t₃ c₃ hR₃ hf₃ => ?_)
  -- the message
  refine WP.seq (E.upd_ok hH hS hWb (c := c + 2 + (E.val .x23).toNat) (l := (E.val .x21).toNat) (A := E.val .x20)
    (by have := E.mv_reg (d := .x1) (by decide) r23 (c := c + 2) (by omega)
        have ev : E.val .x23 + BitVec.ofNat 64 (c + 2) = BitVec.ofNat 64 (c + 2 + (E.val .x23).toNat) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rwa [ev] at this)
    (E.mv_reg0 (by decide) r20)
    (by rw [ofNat_toNat64]; exact E.mv_reg0 (d := .x3) (by decide) r21)
    pmsg c₃ hR₃ (by rw [List.length_append, List.length_append, hm₁, bytesAt_len, bytesAt_len])
    fun t₄ c₄ hR₄ hf₄ => ?_)
  -- `finalize`
  refine E.fin_ok hH hS hWb hF (c := c + 2 + (E.val .x23).toNat + (E.val .x21).toNat)
    (by have := E.mv_sum (c := c + 2) (by omega) r23 r21
        have ev : E.val .x23 + BitVec.ofNat 64 (c + 2) + E.val .x21 =
            BitVec.ofNat 64 (c + 2 + (E.val .x23).toNat + (E.val .x21).toNat) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rwa [ev] at this)
    hdst hDc hDw hDk hDf c₄ hR₄
    (by rw [List.length_append, List.length_append, List.length_append, hm₁, bytesAt_len, bytesAt_len,
      bytesAt_len]) (by omega)
    fun t' c' hd' hf' => k t' c' ?_ ?_
  · have e0 : qs.flatMap (fun q => bytesAt t₀.mem q.2.2 q.2.1) = qs.flatMap (fun q => bytesAt t.mem q.2.2 q.2.1) := by
      simp only [List.flatMap]
      exact congrArg List.flatten (List.map_congr_left fun q hq' => E.keep (hq q hq').2 hf₀)
    have f01 := hf₀.trans hf₁
    have f02 := f01.trans hf₂
    have f03 := f02.trans hf₃
    rw [E.keep phdr f01, E.keep pctx f02, E.keep pmsg f03, e0, hD, hhash, List.nil_append,
      List.take_of_length_le (by rw [bytesAt_len])] at hd'
    exact hd'
  · refine ((((hf₀.trans hf₁).trans hf₂).trans hf₃).trans hf₄).sub (fun r hr => ?_) |>.trans hf'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
    · exact ⟨below E.SP 16, by simp, fun _ h => h⟩

end

end HEnv

/-! ## The padded key -/

/-- What `rep16` builds. -/
def repV (w : BitVec 16) : BitVec 64 :=
  let m (x : BitVec 64) (hw : Nat) := (x &&& ~~~((0xFFFF : BitVec 64) <<< (16 * hw))) ||| (w.setWidth 64 <<< (16 * hw))
  m (m (m (w.setWidth 64) 1) 2) 3

theorem rep16_ok {d : Reg} (w : BitVec 16) {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ s', Upd s s' d (repV w) → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.AArch64.Sha2.rep16 d w ++ is)) s Q :=
  Proof.Sha3.AArch64.wp_movz fun s₁ u₁ => Thash4Sha2.wp_movk (by decide) fun s₂ u₂ =>
    Thash4Sha2.wp_movk (by decide) fun s₃ u₃ => Thash4Sha2.wp_movk (by decide) fun s₄ u₄ => k s₄ (by
      have e : s₄.gpr d = repV w := by rw [u₄.gpr, u₃.gpr, u₂.gpr, u₁.gpr]; rfl
      exact ⟨e, fun r h => by rw [u₄.other r h, u₃.other r h, u₂.other r h, u₁.other r h],
        by rw [u₄.mem, u₃.mem, u₂.mem, u₁.mem], by rw [u₄.rd, u₃.rd, u₂.rd, u₁.rd], by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr],
        by rw [u₄.sp, u₃.sp, u₂.sp, u₁.sp], by rw [u₄.vec, u₃.vec, u₂.vec, u₁.vec]⟩)

theorem repV_ipad : ∀ i < 8, (repV 0x3636).extractLsb' (8 * i) 8 = Spec.Hmac.ipad := by decide
theorem repV_opad : ∀ i < 8, (repV 0x5c5c).extractLsb' (8 * i) 8 = Spec.Hmac.opad := by decide

/-- Byte `j` of the padded key `K` XORed with `pb`. -/
abbrev kbyte (K : List Byte) (pb : Byte) (j : Nat) : Byte := (K ++ List.replicate 48 0).getD j 0 ^^^ pb

theorem extract_xor (x y : BitVec 64) (k : Nat) :
    (x ^^^ y).extractLsb' k 8 = x.extractLsb' k 8 ^^^ y.extractLsb' k 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

namespace HEnv
variable (E : HEnv)

theorem in_scr {t u : State} (hc : E.C t) (hw : u.wr = t.wr) {o n : Nat} (h : o + n ≤ 65536) :
    InRegions u.wr (at' E.S o) n :=
  ⟨_, by rw [hw]; exact E.wk hc, Offset.contains_base E.S h (by omega)⟩

theorem in_scr' {t u : State} (hc : E.C t) (hw : u.wr = t.wr) {o n : Nat} (h : o + n ≤ 65536) :
    InRegions (u.rd ++ u.wr) (at' E.S o) n :=
  let ⟨r, hr, hc'⟩ := E.in_scr hc hw h
  ⟨r, List.mem_append_right _ hr, hc'⟩

/-- `padKey` after its first `j` bytes, from `t`, with `v` in `x15`. -/
structure PK (t u : State) (v : BitVec 64) (K : List Byte) (pb : Byte) (j : Nat) : Prop where
  g : ∀ r, r ≠ .x9 → r ≠ .x15 → u.gpr r = t.gpr r
  rd : u.rd = t.rd
  wr : u.wr = t.wr
  sp : u.sp = t.sp
  vec : u.v = t.v
  x15 : u.gpr .x15 = v
  cont : Thash4Sha2.Cont u.mem (at' E.S oKp) (kbyte K pb) j
  frame : Frame [⟨at' E.S oKp, 64⟩] t.mem u.mem

theorem frame_kp {t u : State} {v : BitVec 64} {K : List Byte} {pb : Byte} {j : Nat} (h : E.PK t u v K pb j)
    {i : Nat} (hi : i < 8) (x : BitVec 64) :
    Frame [⟨at' E.S oKp, 64⟩] t.mem (u.mem.writeW (at' E.S (oKp + 8 * i)) x) :=
  h.frame.writeW (List.mem_singleton_self _) _ (Offset.contains E.S (Nat.le_add_right _ _) (by omega) (by rw [oKp_eq]; omega))

theorem cont_kp {t u : State} {v : BitVec 64} {K : List Byte} {pb : Byte} {i : Nat} (hi : i < 8)
    (h : E.PK t u v K pb (8 * i)) {x : BitVec 64}
    (hx : ∀ j < 8, x.extractLsb' (8 * j) 8 = kbyte K pb (8 * i + j)) :
    Thash4Sha2.Cont (u.mem.writeW (at' E.S (oKp + 8 * i)) x) (at' E.S oKp) (kbyte K pb) (8 * i + 8) := by
  rw [show at' E.S (oKp + 8 * i) = at' E.S oKp + BitVec.ofNat 64 (8 * i) by rw [Thash4Sha2.add_ofNat]]
  exact Thash4Sha2.cont_writeW64 h.cont (by omega) (by omega) (by omega) fun j hj _ => hx j hj

/-- A word of the key, XORed with the pad. -/
theorem keyWord_ok {t : State} (hc : E.C t) {v : BitVec 64} {pb : Byte} (hpb : ∀ i < 8, v.extractLsb' (8 * i) 8 = pb)
    {K : List Byte} (hK : bytesAt t.mem (at' E.S Layout.oSkPrf) 16 = K) {i : Nat} (hi : i < 2) {u : State}
    (h : E.PK t u v K pb (8 * i)) {is : List Instr} {Q : State → Prop}
    (k : ∀ u', E.PK t u' v K pb (8 * i + 8) → WP isa (.block is) u' Q) :
    WP isa (.block (([.ldr .x .x9 .x19 (Layout.oSkPrf + 8 * i), .logic .eor .x .x9 .x9 .x15,
      .str .x .x9 .x19 (oKp + 8 * i)] : List Instr) ++ is)) u Q := by
  have os : Layout.oSkPrf = 1696 := rfl
  have hb : u.gpr .x19 = E.S := by rw [h.g .x19 (by decide) (by decide), E.x19 hc]
  have hKl : K.length = 16 := by rw [← hK, bytesAt_len]
  simp only [List.cons_append, List.nil_append]
  refine Proof.Sha3.AArch64.wp_ldr (a := at' E.S (Layout.oSkPrf + 8 * i)) ⟨by omega, by omega⟩ (by rw [hb])
    (E.in_scr' hc h.wr (by omega)) fun u₁ v₁ => Proof.Sha3.AArch64.wp_eor fun u₂ v₂ =>
      Proof.Sha3.AArch64.wp_str (a := at' E.S (oKp + 8 * i)) ⟨by rw [oKp_eq]; omega, by rw [oKp_eq]; omega⟩
        (by rw [v₂.other _ (by decide), v₁.other _ (by decide), hb])
        (by rw [v₂.wr, v₁.wr]; exact E.in_scr hc h.wr (by rw [oKp_eq]; omega)) fun u₃ v₃ => k u₃ ?_
  have e9 : u₂.gpr .x9 = u.mem.readW (at' E.S (Layout.oSkPrf + 8 * i)) 64 ^^^ v := by
    rw [v₂.gpr, v₁.gpr, v₁.other _ (by decide), h.x15]
  refine ⟨fun r h9 h15 => by rw [v₃.gpr, v₂.other r h9, v₁.other r h9, h.g r h9 h15], by rw [v₃.rd, v₂.rd, v₁.rd, h.rd],
    by rw [v₃.wr, v₂.wr, v₁.wr, h.wr], by rw [v₃.sp, v₂.sp, v₁.sp, h.sp], by rw [v₃.vec, v₂.vec, v₁.vec, h.vec],
    by rw [v₃.gpr, v₂.other _ (by decide), v₁.other _ (by decide), h.x15], ?_, ?_⟩
  · rw [v₃.mem, v₂.mem, v₁.mem, e9]
    refine E.cont_kp (by omega) h fun j hj => ?_
    rw [extract_xor, hpb j hj, Thash4Sha2.byte_readW64 _ _ hj, Thash4Sha2.add_ofNat]
    have hk := congrArg (fun l => l.getD (8 * i + j) 0) hK
    simp only [bytesAt, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show 8 * i + j < 16 by omega), Option.map_some, Option.getD_some] at hk
    rw [kbyte, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hKl]; omega), ← hk,
      Thash4Sha2.add_ofNat, Nat.add_assoc]
    congr 1
    refine h.frame _ fun r hr hc' => ?_
    simp only [List.mem_singleton] at hr; subst hr
    exact Thash4Sha2.not_contains_off E.S (by rw [oKp_eq]; omega) (by rw [oKp_eq]; omega) (by omega)
      (by rw [oKp_eq]; omega) hc'
  · rw [v₃.mem, v₂.mem, v₁.mem]; exact E.frame_kp h (by omega) _

/-- A word of the pad. -/
theorem padWord_ok {t : State} (hc : E.C t) {v : BitVec 64} {pb : Byte} (hpb : ∀ i < 8, v.extractLsb' (8 * i) 8 = pb)
    {K : List Byte} (hKl : K.length = 16) {i : Nat} (hi₁ : 2 ≤ i) (hi : i < 8) {u : State}
    (h : E.PK t u v K pb (8 * i)) {is : List Instr} {Q : State → Prop}
    (k : ∀ u', E.PK t u' v K pb (8 * i + 8) → WP isa (.block is) u' Q) :
    WP isa (.block (.str .x .x15 .x19 (oKp + 8 * i) :: is)) u Q := by
  have hb : u.gpr .x19 = E.S := by rw [h.g .x19 (by decide) (by decide), E.x19 hc]
  refine Proof.Sha3.AArch64.wp_str (a := at' E.S (oKp + 8 * i)) ⟨by rw [oKp_eq]; omega, by rw [oKp_eq]; omega⟩
    (by rw [hb]) (E.in_scr hc h.wr (by rw [oKp_eq]; omega)) fun u₃ v₃ => k u₃ ?_
  refine ⟨fun r h9 h15 => by rw [v₃.gpr, h.g r h9 h15], by rw [v₃.rd, h.rd], by rw [v₃.wr, h.wr], by rw [v₃.sp, h.sp],
    by rw [v₃.vec, h.vec], by rw [v₃.gpr, h.x15], ?_, ?_⟩
  · rw [v₃.mem, h.x15]
    refine E.cont_kp hi h fun j hj => ?_
    rw [hpb j hj, kbyte, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hKl]; omega), hKl,
      List.getElem?_replicate]
    simp only [show 8 * i + j - 16 < 48 by omega, ite_true, Option.getD_some]
    apply BitVec.eq_of_getLsbD_eq; intro q hq; simp
  · rw [v₃.mem]; exact E.frame_kp h hi _

/-- `padKey` for `n = 16`: the key `K` (`SK.prf`), padded to a block and
XORed with the byte `pb` of which `w` is twice, at `oKp`. -/
theorem padKey_ok {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {w : BitVec 16} {pb : Byte}
    (hpb : ∀ i < 8, (repV w).extractLsb' (8 * i) 8 = pb) {t : State} (hc : E.C t) {K : List Byte}
    (hK : bytesAt t.mem (at' E.S Layout.oSkPrf) 16 = K) {Q : State → Prop}
    (k : ∀ t', E.C t' → Thash4Sha2.Cont t'.mem (at' E.S oKp) (kbyte K pb) 64 →
      Frame [⟨at' E.S oKp, 64⟩] t.mem t'.mem → Q t') :
    WP isa (.block (Impl.SlhDsa.AArch64.Sha2.padKey p w)) t Q := by
  have hKl : K.length = 16 := by rw [← hK, bytesAt_len]
  have e : Impl.SlhDsa.AArch64.Sha2.padKey p w = Impl.SlhDsa.AArch64.Sha2.rep16 .x15 w ++
      ([.ldr .x .x9 .x19 (Layout.oSkPrf + 8 * 0), .logic .eor .x .x9 .x9 .x15, .str .x .x9 .x19 (oKp + 8 * 0)] ++
      ([.ldr .x .x9 .x19 (Layout.oSkPrf + 8 * 1), .logic .eor .x .x9 .x9 .x15, .str .x .x9 .x19 (oKp + 8 * 1)] ++
      [.str .x .x15 .x19 (oKp + 8 * 2), .str .x .x15 .x19 (oKp + 8 * 3), .str .x .x15 .x19 (oKp + 8 * 4),
        .str .x .x15 .x19 (oKp + 8 * 5), .str .x .x15 .x19 (oKp + 8 * 6), .str .x .x15 .x19 (oKp + 8 * 7)])) := by
    simp only [Impl.SlhDsa.AArch64.Sha2.padKey, h16]; rfl
  rw [e, ← List.append_nil [Instr.str .x .x15 .x19 (oKp + 8 * 2), _, _, _, _, _]]
  refine rep16_ok w fun u₀ v₀ => ?_
  have p₀ : E.PK t u₀ (repV w) K pb (8 * 0) :=
    ⟨fun r h9 h15 => v₀.other r h15, v₀.rd, v₀.wr, v₀.sp, v₀.vec, v₀.gpr, Thash4Sha2.cont_zero _ _ _,
      by rw [v₀.mem]; exact Frame.refl _ _⟩
  refine E.keyWord_ok hc hpb hK (i := 0) (by decide) p₀ fun u₁ p₁ => ?_
  refine E.keyWord_ok hc hpb hK (i := 1) (by decide) p₁ fun u₂ p₂ => ?_
  simp only [List.cons_append, List.nil_append]
  refine E.padWord_ok hc hpb hKl (i := 2) (by decide) (by decide) p₂ fun u₃ p₃ => ?_
  refine E.padWord_ok hc hpb hKl (i := 3) (by decide) (by decide) p₃ fun u₄ p₄ => ?_
  refine E.padWord_ok hc hpb hKl (i := 4) (by decide) (by decide) p₄ fun u₅ p₅ => ?_
  refine E.padWord_ok hc hpb hKl (i := 5) (by decide) (by decide) p₅ fun u₆ p₆ => ?_
  refine E.padWord_ok hc hpb hKl (i := 6) (by decide) (by decide) p₆ fun u₇ p₇ => ?_
  refine E.padWord_ok hc hpb hKl (i := 7) (by decide) (by decide) p₇ fun u₈ p₈ => wp_nil ?_
  refine k u₈ (E.call (rs := [⟨at' E.S oKp, 64⟩]) hc p₈.rd p₈.wr p₈.sp (fun r hr h30 => p₈.g r ?_ ?_)
    (fun r _ => by rw [p₈.vec]) p₈.frame fun r hr => ?_) p₈.cont p₈.frame
  · intro e; subst e; revert hr; decide
  · intro e; subst e; revert hr; decide
  · simp only [List.mem_singleton] at hr; subst hr
    exact E.workFree (Nat.le_refl _) (by rw [oKp_eq, oHs_eq]; omega)

end HEnv

/-! ## `R` -/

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

theorem cont_bytesAt {m : Mem} {B : Addr} {f : Nat → Byte} {n : Nat} (h : Thash4Sha2.Cont m B f n) :
    bytesAt m B n = (List.range n).map f :=
  List.map_congr_left fun j hj => h j (List.mem_range.mp hj)

/-- What the hashes of the message write in `scratch`: the padded key, the
inner hash, MGF1's seed, the streaming state and its working space. -/
abbrev hashW (S : Addr) : Region := ⟨at' S oKp, 424⟩

/-- The bytes of a region apart from `scratch`, through writes in it. -/
theorem keep_out {X : Region} {S : Addr} (hX : X.Disjoint ⟨S, 65536⟩) (hl : X.len ≤ 2 ^ 64) {m m' : Mem} {o l : Nat}
    (h : o + l ≤ 65536) (hf : Frame [⟨S + BitVec.ofNat 64 o, l⟩] m m') : bytesAt m' X.base X.len = bytesAt m X.base X.len :=
  bytesAt_frame hf (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact hX.sub_right (Offset.sub_base S h)) hl

namespace HEnv
variable (E : HEnv)

theorem sub_hashW {o l : Nat} (h₁ : oKp ≤ o) (h₂ : o + l ≤ oKp + 424) : Region.Sub ⟨at' E.S o, l⟩ (hashW E.S) :=
  Offset.sub E.S h₁ h₂

theorem work_hashW : Region.Sub (workR E.S) (hashW E.S) :=
  E.sub_hashW (by rw [oKp_eq, oHs_eq]; omega) (by rw [oKp_eq, oHs_eq])

/-- The bytes of `scratch` below `oKp`, through the hashes' writes. -/
theorem keep_lo {m m' : Mem} {rs : List Region} (hf : Frame rs m m')
    (hrs : ∀ r ∈ rs, Region.Sub r (hashW E.S) ∨ r = below E.SP 16)
    {o l : Nat} (h : o + l ≤ oKp) : bytesAt m' (at' E.S o) l = bytesAt m (at' E.S o) l :=
  bytesAt_frame hf (fun r hr => by
    rcases hrs r hr with hs | rfl
    · exact (E.disj_scr (o' := oKp) (l' := 424) (.inl h) (by rw [oKp_eq] at h; omega)
        (by rw [oKp_eq]; omega)).sub_right hs
    · exact (E.stk_scr (by rw [oKp_eq] at h; omega)).symm)
    (by rw [oKp_eq] at h; omega)

theorem dis_work {X : Region} (h : X.Disjoint ⟨E.S, 65536⟩) : X.Disjoint (workR E.S) :=
  h.sub_right (E.sub_scr (by rw [oHs_eq]; omega))

section
variable {H : Impl.Pbkdf2.Md.AArch64.Stream} (hH : StreamOK H) (hS : H.S = 96) (hWb : hH.Wb ≤ 160)

include hS hWb in
/-- `hashR`: `R = HMAC-SHA-256(SK.prf, addrnd ‖ M′)`, the key `K` at
`oSkPrf`, `addrnd` (16 bytes at `x24`), `M′` as `hashM_ok` has it, to the
32 bytes at `x25`. -/
theorem hashR_ok {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {f : Impl.SlhDsa.AArch64.Sha2.Fns} (hf : f.hs = H)
    (hF : H.F = 32) (hD : H.D = 32) (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x)
    (r20 : .x20 ∈ E.R) (r21 : .x21 ∈ E.R) (r22 : .x22 ∈ E.R) (r23 : .x23 ∈ E.R) (r24 : .x24 ∈ E.R)
    (r25 : .x25 ∈ E.R)
    (prnd : E.Piece (E.val .x24) 16) (srnd : Region.Disjoint ⟨E.val .x24, 16⟩ ⟨E.S, 65536⟩)
    (pctx : E.Piece (E.val .x22) (E.val .x23).toNat)
    (sctx : Region.Disjoint ⟨E.val .x22, (E.val .x23).toNat⟩ ⟨E.S, 65536⟩)
    (pmsg : E.Piece (E.val .x20) (E.val .x21).toNat)
    (smsg : Region.Disjoint ⟨E.val .x20, (E.val .x21).toNat⟩ ⟨E.S, 65536⟩)
    (hlen : 82 + (E.val .x23).toNat + (E.val .x21).toNat < 2 ^ 64)
    (hRc : ∀ t, E.C t → Covers [⟨E.val .x25, 32⟩] t.wr) (hRs : Region.Disjoint ⟨E.val .x25, 32⟩ ⟨E.S, 65536⟩)
    (hRk : (below E.SP 16).Disjoint ⟨E.val .x25, 32⟩) (hRf : E.Free ⟨E.val .x25, 32⟩)
    {t : State} (hc : E.C t) {K : List Byte} (hK : bytesAt t.mem (at' E.S Layout.oSkPrf) 16 = K) {Q : State → Prop}
    (k : ∀ t', E.C t' → bytesAt t'.mem (E.val .x25) 32 = Spec.Hmac.hmac Spec.Hmac.sha256 K
        (bytesAt t.mem (E.val .x24) 16 ++ bytesAt t.mem (at' E.S Layout.oHdr) 2 ++
          bytesAt t.mem (E.val .x22) (E.val .x23).toNat ++ bytesAt t.mem (E.val .x20) (E.val .x21).toNat) →
      Frame [hashW E.S, ⟨E.val .x25, 32⟩, below E.SP 16] t.mem t'.mem → Q t') :
    WP isa (Impl.SlhDsa.AArch64.Sha2.hashR p f) t Q := by
  have hKl : K.length = 16 := by rw [← hK, bytesAt_len]
  have l23 := (E.val .x23).isLt
  have l21 := (E.val .x21).isLt
  unfold Impl.SlhDsa.AArch64.Sha2.hashR
  subst hf
  -- `K₀ ⊕ ipad`
  refine WP.seq (E.padKey_ok h16 repV_ipad hc hK fun t₁ c₁ cont₁ hf₁ => ?_)
  have e : ([(lea .x2 .x19 oKp, 64), ([.addImm .x .x2 .x24 0], p.n)] : List (List Instr × Nat)) =
      ([(lea .x2 .x19 oKp, 64, at' E.S oKp), ([.addImm .x .x2 .x24 0], 16, E.val .x24)] :
        List (List Instr × Nat × Addr)).map fun q => (q.1, q.2.1) := by simp [h16]
  rw [e]
  -- the inner hash
  refine WP.seq (E.hashM_ok hH hS hWb rfl hF hD hhash r20 r21 r22 r23
    (qs := [(lea .x2 .x19 oKp, 64, at' E.S oKp), ([.addImm .x .x2 .x24 0], 16, E.val .x24)])
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨E.mv_lea (d := .x2) (o := oKp) (by decide) (by rw [oKp_eq]; omega),
          E.piece_scr (o := oKp) (l := 64) (by rw [oKp_eq, oHs_eq]; omega)⟩
      · exact ⟨E.mv_reg0 (by decide) r24, prnd⟩)
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) pctx pmsg
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
      (dst := lea .x2 .x19 oIh) (D := at' E.S oIh) (E.mv_lea (by decide) (by rw [oIh_eq]; omega))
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
  refine WP.seq (E.padKey_ok h16 repV_opad c₂ hK₂ fun t₃ c₃ cont₃ hf₃ => ?_)
  -- the outer hash
  simp only [Impl.SlhDsa.AArch64.Sha2.sInit, Impl.SlhDsa.AArch64.Sha2.sUpd, Impl.SlhDsa.AArch64.Sha2.sFin,
    Impl.SlhDsa.AArch64.Sha2.imm]
  refine WP.seq (E.init_ok hH hS c₃ fun t₄ c₄ hR₄ hf₄ => ?_)
  have pKp : E.Piece (at' E.S oKp) 64 := E.piece_scr (by rw [oKp_eq, oHs_eq]; omega)
  have pIh : E.Piece (at' E.S oIh) 32 := E.piece_scr (by rw [oIh_eq, oHs_eq]; omega)
  refine WP.seq (E.upd_ok hH hS hWb (c := 0) (l := 64) (A := at' E.S oKp)
    (E.mv_imm (d := .x1) (by decide) (by decide)) (E.mv_lea (by decide) (by rw [oKp_eq]; omega))
    (E.mv_imm (d := .x3) (by decide) (by decide)) pKp c₄ hR₄ rfl fun t₅ c₅ hR₅ hf₅ => ?_)
  refine WP.seq (E.upd_ok hH hS hWb (c := 64) (l := 32) (A := at' E.S oIh)
    (E.mv_imm (d := .x1) (by decide) (by decide)) (E.mv_lea (by decide) (by rw [oIh_eq]; omega))
    (E.mv_imm (d := .x3) (by decide) (by decide)) pIh c₅ hR₅ (by rw [List.nil_append, bytesAt_len])
    fun t₆ c₆ hR₆ hf₆ => ?_)
  refine E.fin_ok hH hS hWb hF (c := 96) (E.mv_imm (d := .x1) (by decide) (by decide)) (E.mv_reg0 (by decide) r25)
    hRc (E.dis_work hRs) hRk hRf c₆ hR₆ (by rw [List.length_append, List.nil_append, bytesAt_len, bytesAt_len])
    (by decide) fun t' c' hd' hf' => k t' c' ?_ ?_
  · -- the bytes the outer hash absorbed
    have hkp : bytesAt t₄.mem (at' E.S oKp) 64 = Spec.Hmac.xorPad (K ++ List.replicate 48 0) Spec.Hmac.opad := by
      rw [E.keep pKp hf₄, cont_bytesAt cont₃, xorPad_eq hKl]
    have hih : bytesAt t₅.mem (at' E.S oIh) 32 = bytesAt t₂.mem (at' E.S oIh) 32 := by
      rw [E.keep pIh hf₅, E.keep pIh hf₄]
      exact bytesAt_frame hf₃ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact E.disj_scr (.inr (by rw [oIh_eq, oKp_eq])) (by rw [oIh_eq]; omega) (by rw [oKp_eq]; omega))
        (by decide)
    have hx : ∀ {X : Region}, X.Disjoint ⟨E.S, 65536⟩ → X.len ≤ 2 ^ 64 →
        bytesAt t₁.mem X.base X.len = bytesAt t.mem X.base X.len := fun hX hl =>
      keep_out hX hl (o := oKp) (l := 64) (by rw [oKp_eq]; omega) hf₁
    have hin : bytesAt t₁.mem (at' E.S oKp) 64 = Spec.Hmac.xorPad (K ++ List.replicate 48 0) Spec.Hmac.ipad := by
      rw [cont_bytesAt cont₁, xorPad_eq hKl]
    have hhdr : bytesAt t₁.mem (at' E.S Layout.oHdr) 2 = bytesAt t.mem (at' E.S Layout.oHdr) 2 :=
      E.keep_lo hf₁ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact .inl (E.sub_hashW (Nat.le_refl _) (by omega))) (by rw [oKp_eq]; decide)
    rw [hD, List.take_of_length_le (by rw [bytesAt_len]), hhash, List.nil_append, hkp, hih, hd₂,
      List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, hin,
      hx (X := ⟨E.val .x24, 16⟩) srnd (show 16 ≤ 2 ^ 64 by decide), hhdr, hx sctx (Nat.le_of_lt l23),
      hx smsg (Nat.le_of_lt l21)] at hd'
    rw [hd', hmac_eq hKl]
    simp only [List.append_assoc]
  · -- the frame
    have lift : ∀ {rs : List Region} {m m' : Mem}, Frame rs m m' →
        (∀ r ∈ rs, ∃ q ∈ [hashW E.S, ⟨E.val .x25, 32⟩, below E.SP 16], Region.Sub r q) →
        Frame [hashW E.S, ⟨E.val .x25, 32⟩, below E.SP 16] m m' := fun hf h => hf.sub h
    have iW : ∃ q ∈ [hashW E.S, ⟨E.val .x25, 32⟩, below E.SP 16], Region.Sub (workR E.S) q :=
      ⟨_, List.mem_cons_self .., E.work_hashW⟩
    have iK : ∃ q ∈ [hashW E.S, ⟨E.val .x25, 32⟩, below E.SP 16], Region.Sub ⟨at' E.S oKp, 64⟩ q :=
      ⟨_, List.mem_cons_self .., E.sub_hashW (Nat.le_refl _) (by omega)⟩
    have iI : ∃ q ∈ [hashW E.S, ⟨E.val .x25, 32⟩, below E.SP 16], Region.Sub ⟨at' E.S oIh, 32⟩ q :=
      ⟨_, List.mem_cons_self .., E.sub_hashW (by rw [oIh_eq, oKp_eq]; omega) (by rw [oIh_eq, oKp_eq]; omega)⟩
    have iR : ∃ q ∈ [hashW E.S, ⟨E.val .x25, 32⟩, below E.SP 16], Region.Sub ⟨E.val .x25, 32⟩ q :=
      ⟨⟨E.val .x25, 32⟩, by simp, fun _ h => h⟩
    have iB : ∃ q ∈ [hashW E.S, ⟨E.val .x25, 32⟩, below E.SP 16], Region.Sub (below E.SP 16) q :=
      ⟨below E.SP 16, by simp, fun _ h => h⟩
    have l1 : ∀ r ∈ [(⟨at' E.S oKp, 64⟩ : Region)], ∃ q ∈ [hashW E.S, ⟨E.val .x25, 32⟩, below E.SP 16],
        Region.Sub r q := fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact iK
    have l2 : ∀ r ∈ [workR E.S, ⟨at' E.S oIh, 32⟩, below E.SP 16],
        ∃ q ∈ [hashW E.S, ⟨E.val .x25, 32⟩, below E.SP 16], Region.Sub r q := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [iW, iI, iB]
    have l3 : ∀ r ∈ [workR E.S, below E.SP 16],
        ∃ q ∈ [hashW E.S, ⟨E.val .x25, 32⟩, below E.SP 16], Region.Sub r q := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [iW, iB]
    have l4 : ∀ r ∈ [workR E.S, ⟨E.val .x25, 32⟩, below E.SP 16],
        ∃ q ∈ [hashW E.S, ⟨E.val .x25, 32⟩, below E.SP 16], Region.Sub r q := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [iW, iR, iB]
    exact (lift hf₁ l1).trans ((lift hf₂ l2).trans ((lift hf₃ l1).trans ((lift hf₄ l3).trans
      ((lift hf₅ l3).trans ((lift hf₆ l3).trans (lift hf' l4))))))

end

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
    Impl.SlhDsa.AArch64.Sha2.mgfPrep p r = copyWords .x19 oMb r 0 2 ++
      (copyWords .x19 (oMb + 16) .x19 Layout.oPkSeed 2 ++
        (lea .x10 .x19 oMb ++ ([.movz .x .x9 0 0, .str .w .x9 .x10 64] : List Instr))) := by
  simp only [Impl.SlhDsa.AArch64.Sha2.mgfPrep, h16, List.append_assoc]

namespace HEnv
variable (E : HEnv)

theorem in_piece {A : Addr} {l : Nat} (hp : E.Piece A l) {t : State} (hc : E.C t) : InRegions (t.rd ++ t.wr) A l :=
  hp.cov t hc A l ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩

/-- MGF1's seed around the hash at `oMb + 32`: `R` (16 bytes at `x_r`) and
`PK.seed` before it, the counter 0 after it. -/
theorem mgf_ok {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {r : Reg} (hr : r ∈ E.R) (hr14 : r ≠ .x14)
    (pR : E.Piece (E.val r) 16) (sR : Region.Disjoint ⟨E.val r, 16⟩ ⟨E.S, 65536⟩)
    {t : State} (hc : E.C t) {Q : State → Prop}
    (k : ∀ t', E.C t' → bytesAt t'.mem (at' E.S oMb) 68 = bytesAt t.mem (E.val r) 16 ++
        bytesAt t.mem (at' E.S Layout.oPkSeed) 16 ++ bytesAt t.mem (at' E.S (oMb + 32)) 32 ++ [0, 0, 0, 0] →
      Frame [⟨at' E.S oMb, 68⟩] t.mem t'.mem → Q t') :
    WP isa (.block (Impl.SlhDsa.AArch64.Sha2.mgfPrep p r)) t Q := by
  have oP : Layout.oPkSeed = 1728 := rfl
  have hb := E.x19 hc
  have hR := E.cst hc r hr
  rw [mgfPrep_eq h16, ← List.append_nil [Instr.movz .x .x9 0 0, _]]
  refine copyWords_ok (s := t) (t := .x19) (sr := r) (d₂ := oMb) (d₁ := 0) (w := 2)
    ⟨by decide, hr14, by decide, by rw [oMb_eq]; decide, by rw [hR, BitVec.add_zero]; exact E.in_piece pR hc,
      by rw [hb]; exact E.in_scr hc rfl (by rw [oMb_eq]; omega),
      by rw [hb, hR, BitVec.add_zero]; exact (sR.sub_right (E.sub_scr (by rw [oMb_eq]; omega))).symm⟩
    fun t₂ c₂ f₂ b₂ => ?_
  have hb₂ : t₂.gpr .x19 = E.S := by rw [c₂.gpr _ (by decide), hb]
  refine copyWords_ok (s := t₂) (t := .x19) (sr := .x19) (d₂ := oMb + 16) (d₁ := Layout.oPkSeed) (w := 2)
    ⟨by decide, by decide, by rw [oP]; decide, by rw [oMb_eq]; decide,
      by rw [hb₂]; exact E.in_scr' hc c₂.wr (by rw [oP]; omega),
      by rw [hb₂]; exact E.in_scr hc c₂.wr (by rw [oMb_eq]; omega),
      by rw [hb₂]; exact E.disj_scr (.inr (by rw [oMb_eq, oP]; omega)) (by rw [oMb_eq]; omega) (by rw [oP]; omega)⟩
    fun t₃ c₃ f₃ b₃ => ?_
  have hb₃ : t₃.gpr .x19 = E.S := by rw [c₃.gpr _ (by decide), hb₂]
  refine lea_ok (d := .x10) (.inr (by decide)) (by rw [oMb_eq]; omega) fun t₄ o₄ e₄ =>
    Proof.MlKem.AArch64.wp_movz fun t₅ o₅ e₅ =>
      Proof.MlKem.AArch64.wp_strw (a := at' E.S (oMb + 64)) (by decide)
        (by rw [o₅.get .x10 (by decide), e₄, hb₃, Thash4Sha2.add_ofNat])
        (by rw [o₅.wr, o₄.wr, c₃.wr, c₂.wr]; exact E.in_scr hc rfl (by rw [oMb_eq]; omega)) fun t₆ u₆ => wp_nil ?_
  have f₃' : Frame [⟨at' E.S (oMb + 16), 16⟩] t₂.mem t₃.mem := by
    have := f₃; rwa [hb₂] at this
  have f₂' : Frame [⟨at' E.S (oMb + 0), 16⟩] t.mem t₂.mem := by
    have := f₂; rwa [hb] at this
  have m₆ : t₆.mem = t₃.mem.writeW (at' E.S (oMb + 64)) ((t₅.gpr .x9).setWidth 32) := by
    rw [u₆.mem, o₅.mem, o₄.mem]
  have f₆ : Frame [⟨at' E.S (oMb + 64), 4⟩] t₃.mem t₆.mem := by
    rw [m₆]
    refine Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _ ?_
    have := Offset.contains_base (at' E.S (oMb + 64)) (d := 0) (n := 4) (k := 4) (by omega) (by decide)
    rwa [BitVec.add_zero] at this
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
  have F : Frame [⟨at' E.S oMb, 68⟩] t.mem t₆.mem :=
    ((f₂'.sub (sub (o := 0) (by omega))).trans (f₃'.sub (sub (by omega)))).trans (f₆.sub (sub (by omega)))
  refine k t₆ (E.call (rs := [⟨at' E.S oMb, 68⟩]) hc (by rw [u₆.rd, o₅.rd, o₄.rd, c₃.rd, c₂.rd])
      (by rw [u₆.wr, o₅.wr, o₄.wr, c₃.wr, c₂.wr]) (by rw [u₆.sp, o₅.sp, o₄.sp, c₃.sp, c₂.sp])
      (fun q hq _ => by
        have n9 : q ≠ .x9 := by intro e; subst e; revert hq; decide
        have n10 : q ≠ .x10 := by intro e; subst e; revert hq; decide
        have n14 : q ≠ .x14 := by intro e; subst e; revert hq; decide
        rw [u₆.gpr, o₅.gpr q (by simpa using n9), o₄.gpr q (by simpa using n10), c₃.gpr q (by simpa using n14),
          c₂.gpr q (by simpa using n14)])
      (fun q hq => by rw [u₆.vcs q hq, o₅.vcs q hq, o₄.vcs q hq, c₃.vcs q hq, c₂.vcs q hq]) F
      fun q hq => by
        simp only [List.mem_singleton] at hq; subst hq
        exact E.workFree (by rw [oMb_eq, oKp_eq]; omega) (by rw [oMb_eq, oHs_eq]; omega)) ?_ F
  -- the bytes, in four parts
  rw [show (68 : Nat) = 16 + (16 + (32 + 4)) from rfl, bytesAt_add, bytesAt_add, bytesAt_add,
    Thash4Sha2.add_ofNat, Thash4Sha2.add_ofNat, Thash4Sha2.add_ofNat]
  show bytesAt t₆.mem (at' E.S oMb) 16 ++ (bytesAt t₆.mem (at' E.S (oMb + 16)) 16 ++
    (bytesAt t₆.mem (at' E.S (oMb + 32)) 32 ++ bytesAt t₆.mem (at' E.S (oMb + 64)) 4)) = _
  have p1 : bytesAt t₆.mem (at' E.S oMb) 16 = bytesAt t.mem (E.val r) 16 := by
    rw [bytesAt_frame f₆ (by rw [e0]; exact dis (by omega) (by omega) (by omega)) (by decide),
      bytesAt_frame f₃' (by rw [e0]; exact dis (by omega) (by omega) (by omega)) (by decide)]
    have := b₂; rwa [hb, hR, BitVec.add_zero] at this
  have p2 : bytesAt t₆.mem (at' E.S (oMb + 16)) 16 = bytesAt t.mem (at' E.S Layout.oPkSeed) 16 := by
    rw [bytesAt_frame f₆ (dis (by omega) (by omega) (by omega)) (by decide)]
    have := b₃; rw [hb₂] at this
    rw [show 8 * 2 = 16 from rfl] at this
    rw [this]
    exact bytesAt_frame f₂' (fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq
      exact E.disj_scr (.inl (by rw [oMb_eq, oP]; omega)) (by rw [oP]; omega) (by rw [oMb_eq]; omega)) (by decide)
  have p3 : bytesAt t₆.mem (at' E.S (oMb + 32)) 32 = bytesAt t.mem (at' E.S (oMb + 32)) 32 := by
    rw [bytesAt_frame f₆ (dis (by omega) (by omega) (by omega)) (by decide),
      bytesAt_frame f₃' (dis (by omega) (by omega) (by omega)) (by decide),
      bytesAt_frame f₂' (dis (by omega) (by omega) (by omega)) (by decide)]
  have p4 : bytesAt t₆.mem (at' E.S (oMb + 64)) 4 = [0, 0, 0, 0] := by
    have c := Thash4Sha2.cont_writeW32 (m := t₃.mem) (B := at' E.S (oMb + 64)) (f := fun _ => 0) (o := 0) (k := 4)
      (v := (t₅.gpr .x9).setWidth 32) (Thash4Sha2.cont_zero _ _ _) (by omega) (by omega) (by decide)
      fun i hi _ => by
        rw [e₅]
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
    rw [BitVec.add_zero, ← m₆] at c
    rw [cont_bytesAt c]; rfl
  rw [p1, p2, p3, p4]
  simp only [List.append_assoc]

section
variable {H : Impl.Pbkdf2.Md.AArch64.Stream} (hH : StreamOK H) (hS : H.S = 96) (hWb : hH.Wb ≤ 160)

include hS hWb in
/-- `hashD`: the digest `SHA-256(R ‖ PK.seed ‖ D ‖ toByte(0, 4))`, `D` being
`SHA-256(R ‖ PK.seed ‖ PK.root ‖ M′)`, `R` the 16 bytes at `x_r`, to `oDigest`. -/
theorem hashD_ok {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {f : Impl.SlhDsa.AArch64.Sha2.Fns} (hf : f.hs = H)
    (hF : H.F = 32) (hD : H.D = 32) (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x)
    (r20 : .x20 ∈ E.R) (r21 : .x21 ∈ E.R) (r22 : .x22 ∈ E.R) (r23 : .x23 ∈ E.R)
    {r : Reg} (hr : r ∈ E.R) (hr14 : r ≠ .x14)
    (pR : E.Piece (E.val r) 16) (sR : Region.Disjoint ⟨E.val r, 16⟩ ⟨E.S, 65536⟩)
    (pctx : E.Piece (E.val .x22) (E.val .x23).toNat) (pmsg : E.Piece (E.val .x20) (E.val .x21).toNat)
    (hlen : 50 + (E.val .x23).toNat + (E.val .x21).toNat < 2 ^ 64)
    (hDf : E.Free ⟨at' E.S Layout.oDigest, 32⟩)
    {t : State} (hc : E.C t) {Q : State → Prop}
    (k : ∀ t', E.C t' → bytesAt t'.mem (at' E.S Layout.oDigest) 32 = Spec.Sha256.hash (bytesAt t.mem (E.val r) 16 ++
        bytesAt t.mem (at' E.S Layout.oPkSeed) 16 ++ Spec.Sha256.hash (bytesAt t.mem (E.val r) 16 ++
          bytesAt t.mem (at' E.S Layout.oPkSeed) 16 ++ bytesAt t.mem (at' E.S Layout.oPkRoot) 16 ++
          bytesAt t.mem (at' E.S Layout.oHdr) 2 ++ bytesAt t.mem (E.val .x22) (E.val .x23).toNat ++
          bytesAt t.mem (E.val .x20) (E.val .x21).toNat) ++ [0, 0, 0, 0]) →
      Frame [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 16] t.mem t'.mem → Q t') :
    WP isa (Impl.SlhDsa.AArch64.Sha2.hashD p f r) t Q := by
  have oP : Layout.oPkSeed = 1728 := rfl
  have oR : Layout.oPkRoot = 1760 := rfl
  have oD : Layout.oDigest = 1792 := rfl
  have l23 := (E.val .x23).isLt
  have l21 := (E.val .x21).isLt
  unfold Impl.SlhDsa.AArch64.Sha2.hashD
  subst hf
  have e : ([([.addImm .x .x2 r 0], p.n), (lea .x2 .x19 Layout.oPkSeed, p.n), (lea .x2 .x19 Layout.oPkRoot, p.n)] :
      List (List Instr × Nat)) =
      ([([.addImm .x .x2 r 0], 16, E.val r), (lea .x2 .x19 Layout.oPkSeed, 16, at' E.S Layout.oPkSeed),
        (lea .x2 .x19 Layout.oPkRoot, 16, at' E.S Layout.oPkRoot)] : List (List Instr × Nat × Addr)).map
        fun q => (q.1, q.2.1) := by simp [h16]
  rw [e, h16]
  -- the hash of the message
  refine WP.seq (E.hashM_ok hH hS hWb rfl hF hD hhash r20 r21 r22 r23
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨E.mv_reg0 (by decide) hr, pR⟩
      · exact ⟨E.mv_lea (d := .x2) (o := Layout.oPkSeed) (by decide) (by rw [oP]; omega),
          E.piece_scr (o := Layout.oPkSeed) (l := 16) (by rw [oP, oHs_eq]; omega)⟩
      · exact ⟨E.mv_lea (d := .x2) (o := Layout.oPkRoot) (by decide) (by rw [oR]; omega),
          E.piece_scr (o := Layout.oPkRoot) (l := 16) (by rw [oR, oHs_eq]; omega)⟩)
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) pctx pmsg
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
      (dst := lea .x2 .x19 (oMb + 2 * 16)) (D := at' E.S (oMb + 32))
      (E.mv_lea (d := .x2) (by decide) (by rw [oMb_eq]; omega))
      (fun _ hc' => E.covers_scr hc' (by rw [oMb_eq]; omega))
      (E.disj_scr (.inl (by rw [oMb_eq, oHs_eq]; omega)) (by rw [oMb_eq]; omega) (by rw [oHs_eq]; omega))
      (E.stk_scr (by rw [oMb_eq]; omega))
      (E.workFree (by rw [oMb_eq, oKp_eq]; omega) (by rw [oMb_eq, oHs_eq]; omega)) hc fun t₁ c₁ hd₁ hf₁ => ?_)
  -- MGF1's seed
  refine WP.seq (E.mgf_ok h16 hr hr14 pR sR c₁ fun t₂ c₂ hb₂ hf₂ => ?_)
  -- its hash
  simp only [Impl.SlhDsa.AArch64.Sha2.sInit, Impl.SlhDsa.AArch64.Sha2.sUpd, Impl.SlhDsa.AArch64.Sha2.sFin,
    Impl.SlhDsa.AArch64.Sha2.imm]
  refine WP.seq (E.init_ok hH hS c₂ fun t₃ c₃ hR₃ hf₃ => ?_)
  have pMb : E.Piece (at' E.S oMb) 68 := E.piece_scr (by rw [oMb_eq, oHs_eq]; omega)
  refine WP.seq (E.upd_ok hH hS hWb (c := 0) (l := 2 * 16 + 36) (A := at' E.S oMb)
    (E.mv_imm (d := .x1) (by decide) (by decide)) (E.mv_lea (by decide) (by rw [oMb_eq]; omega))
    (E.mv_imm (d := .x3) (by decide) (by decide)) pMb c₃ hR₃ rfl fun t₄ c₄ hR₄ hf₄ => ?_)
  refine E.fin_ok hH hS hWb hF (c := 2 * 16 + 36) (E.mv_imm (d := .x1) (by decide) (by decide))
    (E.mv_lea (d := .x2) (o := Layout.oDigest) (by decide) (by rw [oD]; omega))
    (fun _ hc' => E.covers_scr hc' (by rw [oD]; omega))
    (E.disj_scr (.inl (by rw [oD, oHs_eq]; omega)) (by rw [oD]; omega) (by rw [oHs_eq]; omega))
    (E.stk_scr (by rw [oD]; omega)) hDf c₄ hR₄
    (by rw [List.nil_append, bytesAt_len]) (by decide)
    fun t' c' hd' hf' => k t' c' ?_ ?_
  · -- the bytes
    have hmb : bytesAt t₃.mem (at' E.S oMb) 68 = bytesAt t₂.mem (at' E.S oMb) 68 := E.keep pMb hf₃
    have hx : ∀ {X : Region}, X.Disjoint (workR E.S) → X.Disjoint ⟨at' E.S (oMb + 32), 32⟩ →
        (below E.SP 16).Disjoint X → X.len ≤ 2 ^ 64 →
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
    rw [hD, List.take_of_length_le (by rw [bytesAt_len]), hhash, List.nil_append, hmb, hb₂, hRt, hPt, hd₁] at hd'
    rw [hd']
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  · -- the frame
    have lift : ∀ {rs : List Region} {m m' : Mem}, Frame rs m m' →
        (∀ q ∈ rs, ∃ q' ∈ [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 16], Region.Sub q q') →
        Frame [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 16] m m' := fun hf h => hf.sub h
    have iW : ∃ q ∈ [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 16], Region.Sub (workR E.S) q :=
      ⟨_, List.mem_cons_self .., E.work_hashW⟩
    have iB : ∃ q ∈ [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 16], Region.Sub (below E.SP 16) q :=
      ⟨below E.SP 16, by simp, fun _ h => h⟩
    have iD : ∃ q ∈ [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 16],
        Region.Sub ⟨at' E.S Layout.oDigest, 32⟩ q := ⟨⟨at' E.S Layout.oDigest, 32⟩, by simp, fun _ h => h⟩
    have iM : ∀ {o l : Nat}, oMb ≤ o → o + l ≤ oMb + 68 →
        ∃ q ∈ [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 16], Region.Sub ⟨at' E.S o, l⟩ q :=
      fun h₁ h₂ => ⟨_, List.mem_cons_self .., E.sub_hashW (by rw [oKp_eq]; rw [oMb_eq] at h₁; omega)
        (by rw [oKp_eq]; rw [oMb_eq] at h₂; omega)⟩
    have l3 : ∀ q ∈ [workR E.S, below E.SP 16],
        ∃ q' ∈ [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 16], Region.Sub q q' := fun q hq => by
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

end

end HEnv

end VG.Proof.SlhDsa.AArch64.Sha2Hash
