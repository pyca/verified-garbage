module

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.TopShared
public import VerifiedGarbage.Proof.Hmac.Stream.PPC64LE.Sha256
public import VerifiedGarbage.Impl.SlhDsa.PPC64LE.Sha2
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Thash4Sha2Build
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA (SHA2) on PPC64LE: the hashes of the message

The code of `Impl.SlhDsa.PPC64LE.Sha2` that hashes the message, in any
state that keeps what the bodies of `sign` and `verify` keep (`HEnv`), as
on AArch64 (`Proof/SlhDsa/AArch64/Sha2Hash.lean`): the moves of the
streaming functions' arguments (`Mv`), their calls (`init_ok`, `upd_ok`,
`fin_ok`, through SHA-256's PPC64LE streaming functions' proofs,
`Proof.Hmac.Stream.PPC64LE.Sha256.ok`), SHA-256 of pieces and then `M′`
(`hashM_ok`), `R` as HMAC-SHA-256 (`hashR_ok`) and the digest as the first
block of MGF1 (`hashD_ok`). The callees use the 48 bytes below the stack
pointer (a frame saving the link register).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Sha2Hash

open VG VG.PPC64LE
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout movV copyWords)
open VG.Impl.SlhDsa.PPC64LE.Sha2 (oKp oIh oMb oHs oHw)
open VG.Proof.SlhDsa.PPC64LE (Only movV_ok)
open VG.Proof.X25519.PPC64LE (Upd Mupd wp_add wp_addi wp_li wp_ori wp_lsl wp_xor wp_sw)
open VG.Proof.SlhDsa.PPC64LE.Blocks (wp_ld wp_std wp_oris bytesAt_frame)
open VG.Proof.Hmac.Stream.PPC64LE (HashOK)

/-- SHA-256's streaming functions, and the facts about them. -/
abbrev H : Impl.Hmac.Stream.PPC64LE.Hash := Impl.Hmac.Stream.PPC64LE.sha256Hash
abbrev hH : HashOK H := Proof.Hmac.Stream.PPC64LE.Sha256.ok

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
  r19 : ∀ {t}, C t → t.gpr .r19 = S
  cst : ∀ {t}, C t → ∀ r ∈ R, t.gpr r = val r
  call : ∀ {t t' : State} {rs : List Region}, C t → t'.rd = t.rd → t'.wr = t.wr → t'.sp = t.sp →
    (∀ r ∈ preserved, t'.gpr r = t.gpr r) → Frame rs t.mem t'.mem → (∀ r ∈ rs, Free r) → C t'
  wk : ∀ {t}, C t → (⟨S, 65536⟩ : Region) ∈ t.wr
  workFree : ∀ {o l}, oKp ≤ o → o + l ≤ oHs + 256 → Free ⟨at' S o, l⟩
  stkFree : Free (below SP 48)
  stkScr : (below SP 48).Disjoint ⟨S, 65536⟩
  sp48 : 48 ≤ SP.toNat

namespace HEnv

variable (E : HEnv)

theorem oHs_eq : oHs = 2536 := rfl
theorem oHw_eq : oHw = 2632 := rfl
theorem oKp_eq : oKp = 2368 := rfl
theorem oIh_eq : oIh = 2432 := rfl
theorem oMb_eq : oMb = 2464 := rfl

theorem sub_scr {o l : Nat} (h : o + l ≤ 65536) : Region.Sub ⟨at' E.S o, l⟩ ⟨E.S, 65536⟩ :=
  Offset.sub_base E.S h

theorem sub_work {o l : Nat} (h₁ : oHs ≤ o) (h₂ : o + l ≤ oHs + 256) : Region.Sub ⟨at' E.S o, l⟩ (workR E.S) :=
  Offset.sub E.S h₁ h₂

theorem covers_scr {t : State} (hc : E.C t) {o l : Nat} (h : o + l ≤ 65536) :
    PPC64LE.Covers [⟨at' E.S o, l⟩] t.wr :=
  PPC64LE.Covers.of_sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, E.wk hc, o, rfl, h⟩

theorem covers_scr' {t : State} (hc : E.C t) {o l : Nat} (h : o + l ≤ 65536) :
    PPC64LE.Covers [⟨at' E.S o, l⟩] (t.rd ++ t.wr) :=
  PPC64LE.Covers.of_sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_append_right _ (E.wk hc), o, rfl, h⟩

theorem disj_scr {o l o' l' : Nat} (h : o + l ≤ o' ∨ o' + l' ≤ o) (h₁ : o + l ≤ 65536) (h₂ : o' + l' ≤ 65536) :
    Region.Disjoint ⟨at' E.S o, l⟩ ⟨at' E.S o', l'⟩ :=
  Offset.disjoint E.S h (by omega) (by omega)

theorem stk_scr {o l : Nat} (h : o + l ≤ 65536) : (below E.SP 48).Disjoint ⟨at' E.S o, l⟩ :=
  E.stkScr.sub_right (E.sub_scr h)

theorem stk_eq {t : State} (hc : E.C t) : below t.sp 48 = below E.SP 48 := by rw [E.sp hc]

theorem ctx_only {t t' : State} (hc : E.C t) {ds : List Reg} (ho : Only ds t t') (hd : ∀ d ∈ ds, d ∉ preserved) :
    E.C t' :=
  E.call (rs := []) hc ho.rd ho.wr ho.sp (fun r hr => ho.gpr r fun h => hd r h hr)
    (by rw [ho.mem]; exact Frame.refl _ _) fun _ h => absurd h List.not_mem_nil

end HEnv

/-- Regions one at a time. -/
theorem covers_cons {r : Region} {rs rs' : List Region} (h : PPC64LE.Covers [r] rs') (h' : PPC64LE.Covers rs rs') :
    PPC64LE.Covers (r :: rs) rs' := by
  intro a n ⟨q, hq, hc⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h a n ⟨q, List.mem_singleton_self _, hc⟩
  · exact h' a n ⟨q, hq, hc⟩

theorem covers_wr {rs : List Region} {s : State} (h : PPC64LE.Covers rs s.wr) : PPC64LE.Covers rs (s.rd ++ s.wr) :=
  fun a n hi => let ⟨q, hq, hc⟩ := h a n hi; ⟨q, List.mem_append_right _ hq, hc⟩

namespace HEnv

variable (E : HEnv)

/-! ## Moves -/

/-- `is` moves `v` into the caller-saved register `d` from every state of `C`. -/
def Mv (is : List Instr) (d : Reg) (v : BitVec 64) : Prop :=
  d ∉ preserved ∧ ∀ t, E.C t → ∀ (is' : List Instr) (Q : State → Prop),
    (∀ t', Only [d] t t' → t'.gpr d = v → WP isa (.block is') t' Q) → WP isa (.block (is ++ is')) t Q

theorem mv_lea {d : Reg} (hd : d ∉ preserved) {o : Nat} (ho : o < 2 ^ 15) :
    E.Mv [.addi d .r19 o] d (at' E.S o) :=
  ⟨hd, fun t hc _ _ k => by
    rw [List.singleton_append]
    exact wp_addi (by decide) ho fun t' u => k t' (Only.ofUpd u) (by rw [u.gpr, E.r19 hc])⟩

theorem mv_imm {d : Reg} (hd : d ∉ preserved) {v : Nat} (hv : v < 2 ^ 32) :
    E.Mv (movV d v) d (BitVec.ofNat 64 v) :=
  ⟨hd, fun _ _ _ _ k => movV_ok hv k⟩

theorem mv_reg {d r : Reg} (hd : d ∉ preserved) (hr0 : r ≠ .r0) (hr : r ∈ E.R) {c : Nat} (hc15 : c < 2 ^ 15) :
    E.Mv [.addi d r c] d (E.val r + BitVec.ofNat 64 c) :=
  ⟨hd, fun t hc _ _ k => by
    rw [List.singleton_append]
    exact wp_addi hr0 hc15 fun t' u => k t' (Only.ofUpd u) (by rw [u.gpr, E.cst hc r hr])⟩

theorem mv_reg0 {d r : Reg} (hd : d ∉ preserved) (hr0 : r ≠ .r0) (hr : r ∈ E.R) :
    E.Mv [Impl.SlhDsa.PPC64LE.Thash4.mov d r] d (E.val r) := by
  have := E.mv_reg hd hr0 hr (c := 0) (by decide)
  rwa [BitVec.add_zero] at this

theorem mv_sum {c : Nat} (hc15 : c < 2 ^ 15) (h23 : .r23 ∈ E.R) (h21 : .r21 ∈ E.R) :
    E.Mv [.addi .r4 .r23 c, .add .r4 .r4 .r21] .r4 (E.val .r23 + BitVec.ofNat 64 c + E.val .r21) :=
  ⟨by decide, fun t hc _ _ k => by
    simp only [List.cons_append, List.nil_append]
    exact wp_addi (by decide) hc15 fun t₁ u₁ => wp_add fun t₂ u₂ =>
      k t₂ (((Only.ofUpd u₁).trans (Only.ofUpd u₂)).mono (by simp))
        (by rw [u₂.gpr, u₁.gpr, u₁.other .r21 (by decide), E.cst hc _ h23, E.cst hc _ h21])⟩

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
      fun t' ⟨c', o', hv⟩ => ⟨c', Only.trans (rs := d :: ms.map fun (x : List Instr × Reg × BitVec 64) => x.2.1)
        (o₁.mono fun r h => by simp only [List.mem_singleton] at h; subst h; exact List.mem_cons_self ..)
        (o'.mono fun r h => List.mem_cons_of_mem _ h), fun m hm' => ?_⟩
    rcases List.mem_cons.mp hm' with rfl | hm'
    · rw [o'.gpr _ hnd.1, e₁]
    · exact hv m hm'

theorem bytesAt_len (m : Mem) (a : Addr) (l : Nat) : (bytesAt m a l).length = l := by simp [bytesAt]

theorem b256 (m : Mem) (a : Addr) (n : Nat) : Spec.Sha256.bytesAt m a n = bytesAt m a n := rfl

/-- A piece of a message: where it is, apart from the working space and the calls' stack. -/
structure Piece (A : Addr) (l : Nat) : Prop where
  cov : ∀ t, E.C t → PPC64LE.Covers [⟨A, l⟩] (t.rd ++ t.wr)
  work : Region.Disjoint ⟨A, l⟩ (workR E.S)
  stk : (below E.SP 48).Disjoint ⟨A, l⟩
  len : l < 2 ^ 64

/-- A piece in `scratch`, below the working space. -/
theorem piece_scr {o l : Nat} (h : o + l ≤ oHs) : E.Piece (at' E.S o) l :=
  ⟨fun _ hc => E.covers_scr' hc (by have := oHs_eq; omega),
    E.disj_scr (.inl h) (by have := oHs_eq; omega) (by have := oHs_eq; omega),
    E.stk_scr (by have := oHs_eq; omega), by have := oHs_eq; omega⟩

theorem keep {A : Addr} {l : Nat} (hp : E.Piece A l) {m m' : Mem} (hf : Frame [workR E.S, below E.SP 48] m m') :
    bytesAt m' A l = bytesAt m A l :=
  bytesAt_frame hf (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hp.work
    · exact hp.stk.symm) (Nat.le_of_lt hp.len)

/-! ## The calls -/

theorem st_sub : Region.Sub ⟨at' E.S oHs, 96⟩ (workR E.S) := E.sub_work (Nat.le_refl _) (by omega)

theorem sc_sub : Region.Sub ⟨at' E.S oHw, 160⟩ (workR E.S) :=
  E.sub_work (by rw [oHw_eq, oHs_eq]; omega) (by rw [oHw_eq, oHs_eq])

theorem st_sc : Region.Disjoint ⟨at' E.S oHs, 96⟩ ⟨at' E.S oHw, 160⟩ :=
  E.disj_scr (.inl (by rw [oHw_eq, oHs_eq])) (by rw [oHs_eq]; omega) (by rw [oHw_eq]; omega)

theorem stk_st : (below E.SP 48).Disjoint ⟨at' E.S oHs, 96⟩ := E.stk_scr (by rw [oHs_eq]; omega)

theorem stk_sc : (below E.SP 48).Disjoint ⟨at' E.S oHw, 160⟩ := E.stk_scr (by rw [oHw_eq]; omega)

theorem frame_work {t t' : State} (hc : E.C t) {ws : List Region} (hws : ∀ r ∈ ws, Region.Sub r (workR E.S))
    (hf : Frame (ws ++ [below t.sp 48]) t.mem t'.mem) : Frame [workR E.S, below E.SP 48] t.mem t'.mem :=
  hf.sub fun r hr => by
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨_, List.mem_cons_self .., hws r hr⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨below E.SP 48, by simp, by rw [E.sp hc]; exact fun _ h => h⟩

theorem free_work {t : State} (hc : E.C t) {ws : List Region} (hws : ∀ r ∈ ws, ∃ o l, r = ⟨at' E.S o, l⟩ ∧
    oHs ≤ o ∧ o + l ≤ oHs + 256) : ∀ r ∈ ws ++ [below t.sp 48], E.Free r := fun r hr => by
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨o, l, rfl, h₁, h₂⟩ := hws r hr; exact E.workFree (by rw [oKp_eq]; rw [oHs_eq] at h₁; omega) h₂
  · simp only [List.mem_singleton] at hr; subst hr; rw [E.sp hc]; exact E.stkFree

/-- The call of `init`. -/
theorem init_ok {t : State} (hc : E.C t) {Q : State → Prop}
    (k : ∀ t', E.C t' → Spec.Sha256.Repr t'.mem (at' E.S oHs) [] →
      Frame [workR E.S, below E.SP 48] t.mem t'.mem → Q t') :
    WP isa Impl.SlhDsa.PPC64LE.Sha2.sInit t Q := by
  refine WP.seq (wp_addi (is := []) (by decide) (show oHs < 2 ^ 15 by rw [oHs_eq]; decide)
    fun t₁ u₁ => WP.block_nil ?_)
  have c₁ := E.ctx_only hc (Only.ofUpd u₁) (by decide)
  have e₁ : t₁.gpr .r3 = at' E.S oHs := by rw [u₁.gpr, E.r19 hc]
  refine hH.callInit_ok e₁ ⟨by rw [E.sp c₁]; exact E.sp48, by rw [E.sp c₁]; exact E.stk_st⟩
    (E.covers_scr' (l := 96) c₁ (by rw [oHs_eq]; omega)) (E.covers_scr (l := 96) c₁ (by rw [oHs_eq]; omega))
    fun t' hrd hwr hsp hf hcs hR => k t' (E.call c₁ hrd hwr hsp hcs hf (E.free_work c₁ fun r hr => ?_)) hR ?_
  · simp only [List.mem_singleton] at hr; subst hr
    exact ⟨oHs, 96, rfl, Nat.le_refl _, by omega⟩
  · rw [← u₁.mem]
    exact E.frame_work c₁ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact E.st_sub) hf

/-- A call of `update` with the count `c`, the `l` bytes at `A`. -/
theorem upd_ok {cnt src len : List Instr} {c l : Nat} {A : Addr}
    (h4 : E.Mv cnt .r4 (BitVec.ofNat 64 c)) (h5 : E.Mv src .r5 A) (h6 : E.Mv len .r6 (BitVec.ofNat 64 l))
    (hp : E.Piece A l) {t : State} (hc : E.C t) {m : List Byte}
    (hR : Spec.Sha256.Repr t.mem (at' E.S oHs) m) (hm : m.length = c) {Q : State → Prop}
    (k : ∀ t', E.C t' → Spec.Sha256.Repr t'.mem (at' E.S oHs) (m ++ bytesAt t.mem A l) →
      Frame [workR E.S, below E.SP 48] t.mem t'.mem → Q t') :
    WP isa (Impl.SlhDsa.PPC64LE.Sha2.sUpd cnt src len) t Q := by
  have e : [Instr.addi .r3 .r19 oHs] ++ cnt ++ src ++ len ++ [Instr.addi .r7 .r19 oHw] =
      ([([.addi .r3 .r19 oHs], .r3, at' E.S oHs), (cnt, .r4, BitVec.ofNat 64 c), (src, .r5, A),
        (len, .r6, BitVec.ofNat 64 l), ([.addi .r7 .r19 oHw], .r7, at' E.S oHw)] :
        List (List Instr × Reg × BitVec 64)).flatMap (·.1) := by simp
  unfold Impl.SlhDsa.PPC64LE.Sha2.sUpd
  rw [e]
  refine WP.seq (WP.mono (E.mvs _ (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact E.mv_lea (d := .r3) (by decide) (by rw [oHs_eq]; decide)
    · exact h4
    · exact h5
    · exact h6
    · exact E.mv_lea (d := .r7) (by decide) (by rw [oHw_eq]; decide))
    (by simp only [List.map_cons, List.map_nil]; decide) hc) fun t₁ ⟨c₁, o₁, hv⟩ => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hv
  obtain ⟨e3, e4, e5, e6, e7⟩ := hv
  have sk : below t₁.sp 48 = below E.SP 48 := E.stk_eq c₁
  refine hH.callUpd_ok (st := at' E.S oHs) (scr := at' E.S oHw) e3 e5
    (by rw [e6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp.len]) e7 E.st_sc
    (hp.work.sub_right E.st_sub) (hp.work.sub_right E.sc_sub) (by rw [E.sp c₁]; exact E.sp48)
    (by rw [sk]; exact E.stk_st) (by rw [sk]; exact hp.stk) (by rw [sk]; exact E.stk_sc)
    (covers_cons (hp.cov t₁ c₁) (covers_cons (E.covers_scr' (l := 96) c₁ (by rw [oHs_eq]; omega))
      (E.covers_scr' (l := 160) c₁ (by rw [oHw_eq]; omega))))
    (covers_cons (E.covers_scr (l := 96) c₁ (by rw [oHs_eq]; omega))
      (E.covers_scr (l := 160) c₁ (by rw [oHw_eq]; omega)))
    fun t' hrd hwr hsp hf hcs hpost => k t' (E.call c₁ hrd hwr hsp hcs hf (E.free_work c₁ fun r hr => ?_)) ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨oHs, 96, rfl, Nat.le_refl _, by omega⟩
    · exact ⟨oHw, 160, rfl, by rw [oHw_eq, oHs_eq]; omega, by rw [oHw_eq, oHs_eq]⟩
  · have := hpost m (by rw [o₁.mem]; exact hR) (by rw [e4, hm])
    rwa [b256, o₁.mem] at this
  · rw [← o₁.mem]
    exact E.frame_work c₁ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact E.st_sub
      · exact E.sc_sub) hf

/-- A call of `finalize` with the count `c`, to the 32 bytes at `D`. -/
theorem fin_ok {cnt dst : List Instr} {c : Nat} {D : Addr}
    (h4 : E.Mv cnt .r4 (BitVec.ofNat 64 c)) (h5 : E.Mv dst .r5 D)
    (hDc : ∀ t, E.C t → PPC64LE.Covers [⟨D, 32⟩] t.wr)
    (hDw : Region.Disjoint ⟨D, 32⟩ (workR E.S)) (hDk : (below E.SP 48).Disjoint ⟨D, 32⟩) (hDf : E.Free ⟨D, 32⟩)
    {t : State} (hc : E.C t) {m : List Byte} (hR : Spec.Sha256.Repr t.mem (at' E.S oHs) m) (hm : m.length = c)
    (hm64 : c < 2 ^ 64) {Q : State → Prop}
    (k : ∀ t', E.C t' → bytesAt t'.mem D 32 = Spec.Sha256.hash m →
      Frame [workR E.S, ⟨D, 32⟩, below E.SP 48] t.mem t'.mem → Q t') :
    WP isa (Impl.SlhDsa.PPC64LE.Sha2.sFin cnt dst) t Q := by
  have e : [Instr.addi .r3 .r19 oHs] ++ cnt ++ dst ++ [Instr.addi .r6 .r19 oHw] =
      ([([.addi .r3 .r19 oHs], .r3, at' E.S oHs), (cnt, .r4, BitVec.ofNat 64 c), (dst, .r5, D),
        ([.addi .r6 .r19 oHw], .r6, at' E.S oHw)] : List (List Instr × Reg × BitVec 64)).flatMap (·.1) := by simp
  unfold Impl.SlhDsa.PPC64LE.Sha2.sFin
  rw [e]
  refine WP.seq (WP.mono (E.mvs _ (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact E.mv_lea (d := .r3) (by decide) (by rw [oHs_eq]; decide)
    · exact h4
    · exact h5
    · exact E.mv_lea (d := .r6) (by decide) (by rw [oHw_eq]; decide))
    (by simp only [List.map_cons, List.map_nil]; decide) hc) fun t₁ ⟨c₁, o₁, hv⟩ => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hv
  obtain ⟨e3, e4, e5, e6⟩ := hv
  have sk : below t₁.sp 48 = below E.SP 48 := E.stk_eq c₁
  have cv : PPC64LE.Covers [⟨at' E.S oHs, 96⟩, ⟨D, 32⟩, ⟨at' E.S oHw, 160⟩] t₁.wr :=
    covers_cons (E.covers_scr c₁ (by rw [oHs_eq]; omega))
      (covers_cons (hDc t₁ c₁) (E.covers_scr c₁ (by rw [oHw_eq]; omega)))
  refine hH.callFin_ok (st := at' E.S oHs) (o := D) (scr := at' E.S oHw) e3 e5 e6
    (hDw.sub_right E.st_sub).symm E.st_sc (hDw.sub_right E.sc_sub) (by rw [E.sp c₁]; exact E.sp48)
    (by rw [sk]; exact E.stk_st) (by rw [sk]; exact hDk) (by rw [sk]; exact E.stk_sc)
    (covers_wr cv) cv
    fun t' hrd hwr hsp hf hcs hpost => k t' (E.call c₁ hrd hwr hsp hcs hf fun r hr => ?_) ?_ ?_
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl) | rfl
    · exact E.workFree (by decide) (by decide)
    · exact hDf
    · exact E.workFree (by decide) (by decide)
    · rw [E.sp c₁]; exact E.stkFree
  · have := hpost m (by rw [o₁.mem]; exact hR) (by omega) (by rw [e4, hm])
    exact this
  · rw [← o₁.mem]
    refine hf.sub fun r hr => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl) | rfl
    · exact ⟨_, List.mem_cons_self .., E.st_sub⟩
    · exact ⟨⟨D, 32⟩, by simp, fun _ h => h⟩
    · exact ⟨_, List.mem_cons_self .., E.sc_sub⟩
    · rw [E.sp c₁]; exact ⟨below E.SP 48, by simp, fun _ h => h⟩

end HEnv

end VG.Proof.SlhDsa.PPC64LE.Sha2Hash
