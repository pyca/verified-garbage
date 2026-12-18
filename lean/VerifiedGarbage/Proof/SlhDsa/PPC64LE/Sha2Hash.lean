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

theorem length_pieces (m : Mem) (qs : List (List Instr × Nat × Addr)) :
    (qs.flatMap fun q => bytesAt m q.2.2 q.2.1).length = (qs.map (·.2.1)).sum := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [List.flatMap_cons, List.length_append, bytesAt_len, ih, List.map_cons, List.sum_cons]

/-- `update` with the pieces `qs`, each its moves into `r5` of its address,
its length and its address, the first after `c` bytes. -/
theorem pieces_ok (qs : List (List Instr × Nat × Addr)) :
    ∀ (c : Nat) {K : Prog isa} {t : State} {m : List Byte} {Q : State → Prop},
    (∀ q ∈ qs, E.Mv q.1 .r5 q.2.2 ∧ E.Piece q.2.2 q.2.1) → c + (qs.map (·.2.1)).sum < 2 ^ 32 → E.C t →
    Spec.Sha256.Repr t.mem (at' E.S oHs) m → m.length = c →
    (∀ t', E.C t' → Spec.Sha256.Repr t'.mem (at' E.S oHs) (m ++ qs.flatMap (fun q => bytesAt t.mem q.2.2 q.2.1)) →
      Frame [workR E.S, below E.SP 48] t.mem t'.mem → WP isa K t' Q) →
    WP isa (Impl.SlhDsa.PPC64LE.Sha2.sPieces c (qs.map fun q => (q.1, q.2.1)) K) t Q := by
  induction qs with
  | nil =>
    intro c K t m Q _ _ hc hR _ k
    simp only [List.map_nil, Impl.SlhDsa.PPC64LE.Sha2.sPieces]
    exact k t hc (by simpa using hR) (Frame.refl _ _)
  | cons q qs ih =>
    obtain ⟨a, l, A⟩ := q
    intro c K t m Q hq hsum hc hR hm k
    obtain ⟨hmv, hp⟩ := hq (a, l, A) List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at hsum
    simp only [List.map_cons, Impl.SlhDsa.PPC64LE.Sha2.sPieces, Impl.SlhDsa.PPC64LE.Sha2.imm]
    refine WP.seq (E.upd_ok (c := c) (l := l) (A := A)
      (E.mv_imm (d := .r4) (by decide) (show c < 2 ^ 32 by omega)) hmv
      (E.mv_imm (d := .r6) (by decide) (show l < 2 ^ 32 by omega)) hp hc hR hm fun t₁ c₁ hR₁ hf₁ => ?_)
    refine ih (c + l) (fun q hq' => hq q (List.mem_cons_of_mem _ hq')) (by omega) c₁ hR₁
      (by simp only [List.length_append, bytesAt_len, hm]) fun t' c' hR' hf' => k t' c' ?_ (hf₁.trans hf')
    have e : qs.flatMap (fun q => bytesAt t₁.mem q.2.2 q.2.1) = qs.flatMap (fun q => bytesAt t.mem q.2.2 q.2.1) := by
      simp only [List.flatMap]
      exact congrArg List.flatten (List.map_congr_left fun q hq' => E.keep (hq q (List.mem_cons_of_mem _ hq')).2 hf₁)
    rw [e] at hR'
    simpa only [List.flatMap_cons, List.append_assoc] using hR'

theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

/-- `hashM`: SHA-256 of the pieces `qs`, then of `M′` (the two bytes at
`oHdr`, `ctx_len` bytes at `ctx`, `msg_len` bytes at `msg`, in `r22`, `r23`,
`r20`, `r21`), to the 32 bytes at `D`. -/
theorem hashM_ok (r20 : .r20 ∈ E.R) (r21 : .r21 ∈ E.R) (r22 : .r22 ∈ E.R) (r23 : .r23 ∈ E.R)
    {qs : List (List Instr × Nat × Addr)}
    (hq : ∀ q ∈ qs, E.Mv q.1 .r5 q.2.2 ∧ E.Piece q.2.2 q.2.1) (hsum : (qs.map (·.2.1)).sum + 2 < 2 ^ 15)
    (pctx : E.Piece (E.val .r22) (E.val .r23).toNat) (pmsg : E.Piece (E.val .r20) (E.val .r21).toNat)
    (hlen : (qs.map (·.2.1)).sum + 2 + (E.val .r23).toNat + (E.val .r21).toNat < 2 ^ 64)
    {dst : List Instr} {D : Addr} (hdst : E.Mv dst .r5 D)
    (hDc : ∀ t, E.C t → PPC64LE.Covers [⟨D, 32⟩] t.wr)
    (hDw : Region.Disjoint ⟨D, 32⟩ (workR E.S)) (hDk : (below E.SP 48).Disjoint ⟨D, 32⟩) (hDf : E.Free ⟨D, 32⟩)
    {t : State} (hc : E.C t) {Q : State → Prop}
    (k : ∀ t', E.C t' → bytesAt t'.mem D 32 = Spec.Sha256.hash ((qs.flatMap fun q => bytesAt t.mem q.2.2 q.2.1) ++
        bytesAt t.mem (at' E.S Layout.oHdr) 2 ++ bytesAt t.mem (E.val .r22) (E.val .r23).toNat ++
        bytesAt t.mem (E.val .r20) (E.val .r21).toNat) →
      Frame [workR E.S, ⟨D, 32⟩, below E.SP 48] t.mem t'.mem → Q t') :
    WP isa (Impl.SlhDsa.PPC64LE.Sha2.hashM (qs.map fun q => (q.1, q.2.1)) dst) t Q := by
  have es : ((qs.map fun q => (q.1, q.2.1)).map Prod.snd).sum = (qs.map (·.2.1)).sum := by
    simp only [List.map_map, Function.comp_def]
  have phdr : E.Piece (at' E.S Layout.oHdr) 2 := E.piece_scr (by rw [oHs_eq]; decide)
  generalize hcs : (qs.map (·.2.1)).sum = c at hsum hlen
  have hl23 := (E.val .r23).isLt
  have hl21 := (E.val .r21).isLt
  unfold Impl.SlhDsa.PPC64LE.Sha2.hashM
  simp only [es, hcs]
  -- `init`
  refine WP.seq (E.init_ok hc fun t₀ c₀ hR₀ hf₀ => ?_)
  -- the pieces
  refine E.pieces_ok qs 0 hq (by omega) c₀ hR₀ rfl fun t₁ c₁ hR₁ hf₁ => ?_
  have hm₁ : ([] ++ qs.flatMap fun (q : List Instr × Nat × Addr) => bytesAt t₀.mem q.2.2 q.2.1).length = c := by
    rw [List.nil_append, length_pieces, hcs]
  simp only [Impl.SlhDsa.PPC64LE.Sha2.imm]
  -- the two bytes at `oHdr`
  refine WP.seq (E.upd_ok (c := c) (l := 2) (A := at' E.S Layout.oHdr)
    (E.mv_imm (d := .r4) (by decide) (show c < 2 ^ 32 by omega))
    (E.mv_lea (d := .r5) (by decide) (by decide))
    (E.mv_imm (d := .r6) (by decide) (show 2 < 2 ^ 32 by omega)) phdr c₁ hR₁ hm₁ fun t₂ c₂ hR₂ hf₂ => ?_)
  -- the context string
  refine WP.seq (E.upd_ok (c := c + 2) (l := (E.val .r23).toNat) (A := E.val .r22)
    (E.mv_imm (d := .r4) (by decide) (show c + 2 < 2 ^ 32 by omega)) (E.mv_reg0 (by decide) (by decide) r22)
    (by rw [ofNat_toNat64]; exact E.mv_reg0 (d := .r6) (by decide) (by decide) r23)
    pctx c₂ hR₂ (by rw [List.length_append, hm₁, bytesAt_len]) fun t₃ c₃ hR₃ hf₃ => ?_)
  -- the message
  refine WP.seq (E.upd_ok (c := c + 2 + (E.val .r23).toNat) (l := (E.val .r21).toNat) (A := E.val .r20)
    (by have := E.mv_reg (d := .r4) (by decide) (by decide) r23 (c := c + 2) (by omega)
        have ev : E.val .r23 + BitVec.ofNat 64 (c + 2) = BitVec.ofNat 64 (c + 2 + (E.val .r23).toNat) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rwa [ev] at this)
    (E.mv_reg0 (by decide) (by decide) r20)
    (by rw [ofNat_toNat64]; exact E.mv_reg0 (d := .r6) (by decide) (by decide) r21)
    pmsg c₃ hR₃ (by rw [List.length_append, List.length_append, hm₁, bytesAt_len, bytesAt_len])
    fun t₄ c₄ hR₄ hf₄ => ?_)
  -- `finalize`
  refine E.fin_ok (c := c + 2 + (E.val .r23).toNat + (E.val .r21).toNat)
    (by have := E.mv_sum (c := c + 2) (by omega) r23 r21
        have ev : E.val .r23 + BitVec.ofNat 64 (c + 2) + E.val .r21 =
            BitVec.ofNat 64 (c + 2 + (E.val .r23).toNat + (E.val .r21).toNat) := by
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
    rw [E.keep phdr f01, E.keep pctx f02, E.keep pmsg f03, e0, List.nil_append] at hd'
    exact hd'
  · refine ((((hf₀.trans hf₁).trans hf₂).trans hf₃).trans hf₄).sub (fun r hr => ?_) |>.trans hf'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
    · exact ⟨below E.SP 48, by simp, fun _ h => h⟩

end HEnv

/-! ## The padded key -/

/-- What `rep16` builds. -/
def repV (w : BitVec 16) : BitVec 64 :=
  let x := (BitVec.ofNat 64 0 ||| w.setWidth 64 <<< 16) ||| w.setWidth 64
  (x <<< 32 ||| w.setWidth 64 <<< 16) ||| w.setWidth 64

theorem rep16_ok {d : Reg} (w : BitVec 16) {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ s', Upd s s' d (repV w) → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Sha2.rep16 d w ++ is)) s Q := by
  unfold Impl.SlhDsa.PPC64LE.Sha2.rep16
  simp only [List.cons_append, List.nil_append]
  exact wp_li (by decide) fun s₁ u₁ => wp_oris fun s₂ u₂ => wp_ori fun s₃ u₃ => wp_lsl (by decide) fun s₄ u₄ =>
    wp_oris fun s₅ u₅ => wp_ori fun s₆ u₆ => k s₆
      ⟨by rw [u₆.gpr, u₅.gpr, u₄.gpr, u₃.gpr, u₂.gpr, u₁.gpr]; rfl,
        fun r h => by rw [u₆.other r h, u₅.other r h, u₄.other r h, u₃.other r h, u₂.other r h, u₁.other r h],
        by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem], by rw [u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd],
        by rw [u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr], by rw [u₆.sp, u₅.sp, u₄.sp, u₃.sp, u₂.sp, u₁.sp]⟩

theorem repV_ipad : ∀ i < 8, (repV 0x3636).extractLsb' (8 * i) 8 = Spec.Hmac.ipad := by decide
theorem repV_opad : ∀ i < 8, (repV 0x5c5c).extractLsb' (8 * i) 8 = Spec.Hmac.opad := by decide

/-- Byte `j` of the padded key `K` XORed with `pb`. -/
abbrev kbyte (K : List Byte) (pb : Byte) (j : Nat) : Byte := (K ++ List.replicate 48 0).getD j 0 ^^^ pb

theorem extract_xor (x y : BitVec 64) (k : Nat) :
    (x ^^^ y).extractLsb' k 8 = x.extractLsb' k 8 ^^^ y.extractLsb' k 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

/-- `padKey` for `n = 16`, its instructions. -/
theorem padKey_eq {p : Spec.SlhDsa.Params} (h16 : p.n = 16) (w : BitVec 16) :
    Impl.SlhDsa.PPC64LE.Sha2.padKey p w = Impl.SlhDsa.PPC64LE.Sha2.rep16 .r6 w ++
      (([.load .d .r9 .r19 (Layout.oSkPrf + 8 * 0), .logic .xor .r9 .r9 .r6, .store .d .r9 .r19 (oKp + 8 * 0)] :
        List Instr) ++
      (([.load .d .r9 .r19 (Layout.oSkPrf + 8 * 1), .logic .xor .r9 .r9 .r6, .store .d .r9 .r19 (oKp + 8 * 1)] :
        List Instr) ++
      ([.store .d .r6 .r19 (oKp + 8 * 2), .store .d .r6 .r19 (oKp + 8 * 3), .store .d .r6 .r19 (oKp + 8 * 4),
        .store .d .r6 .r19 (oKp + 8 * 5), .store .d .r6 .r19 (oKp + 8 * 6), .store .d .r6 .r19 (oKp + 8 * 7)] :
        List Instr))) := by
  simp only [Impl.SlhDsa.PPC64LE.Sha2.padKey, h16]; rfl

namespace HEnv
variable (E : HEnv)

theorem in_scr {t u : State} (hc : E.C t) (hw : u.wr = t.wr) {o n : Nat} (h : o + n ≤ 65536) :
    InRegions u.wr (at' E.S o) n :=
  ⟨_, by rw [hw]; exact E.wk hc, Offset.contains_base E.S h (by omega)⟩

theorem in_scr' {t u : State} (hc : E.C t) (hw : u.wr = t.wr) {o n : Nat} (h : o + n ≤ 65536) :
    InRegions (u.rd ++ u.wr) (at' E.S o) n :=
  let ⟨r, hr, hc'⟩ := E.in_scr hc hw h
  ⟨r, List.mem_append_right _ hr, hc'⟩

/-- `padKey` after its first `j` bytes, from `t`, with `v` in `r6`. -/
structure PK (t u : State) (v : BitVec 64) (K : List Byte) (pb : Byte) (j : Nat) : Prop where
  g : ∀ r, r ≠ .r9 → r ≠ .r6 → u.gpr r = t.gpr r
  rd : u.rd = t.rd
  wr : u.wr = t.wr
  sp : u.sp = t.sp
  r6 : u.gpr .r6 = v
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
    WP isa (.block (([.load .d .r9 .r19 (Layout.oSkPrf + 8 * i), .logic .xor .r9 .r9 .r6,
      .store .d .r9 .r19 (oKp + 8 * i)] : List Instr) ++ is)) u Q := by
  have os : Layout.oSkPrf = 1696 := rfl
  have hb : u.gpr .r19 = E.S := by rw [h.g .r19 (by decide) (by decide), E.r19 hc]
  have hKl : K.length = 16 := by rw [← hK, bytesAt_len]
  simp only [List.cons_append, List.nil_append]
  refine wp_ld (a := at' E.S (Layout.oSkPrf + 8 * i)) (by decide) ⟨by rw [os]; omega, by rw [os]; omega⟩
    (by rw [hb]) (E.in_scr' hc h.wr (by rw [os]; omega)) fun u₁ v₁ => wp_xor fun u₂ v₂ =>
      wp_std (a := at' E.S (oKp + 8 * i)) (by decide) ⟨by rw [oKp_eq]; omega, by rw [oKp_eq]; omega⟩
        (by rw [v₂.other _ (by decide), v₁.other _ (by decide), hb])
        (by rw [v₂.wr, v₁.wr]; exact E.in_scr hc h.wr (by rw [oKp_eq]; omega)) fun u₃ v₃ => k u₃ ?_
  have e9 : u₂.gpr .r9 = u.mem.readW (at' E.S (Layout.oSkPrf + 8 * i)) 64 ^^^ v := by
    rw [v₂.gpr, v₁.gpr, v₁.other .r6 (by decide), h.r6]
  refine ⟨fun r h9 h6 => by rw [v₃.gpr, v₂.other r h9, v₁.other r h9, h.g r h9 h6], by rw [v₃.rd, v₂.rd, v₁.rd, h.rd],
    by rw [v₃.wr, v₂.wr, v₁.wr, h.wr], by rw [v₃.sp, v₂.sp, v₁.sp, h.sp],
    by rw [v₃.gpr, v₂.other _ (by decide), v₁.other _ (by decide), h.r6], ?_, ?_⟩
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
    exact Thash4Sha2.not_contains_off E.S (by rw [oKp_eq, os]; omega) (by rw [oKp_eq]; omega) (by rw [os]; omega)
      (by rw [oKp_eq]; omega) hc'
  · rw [v₃.mem, v₂.mem, v₁.mem]; exact E.frame_kp h (by omega) _

/-- A word of the pad. -/
theorem padWord_ok {t : State} (hc : E.C t) {v : BitVec 64} {pb : Byte} (hpb : ∀ i < 8, v.extractLsb' (8 * i) 8 = pb)
    {K : List Byte} (hKl : K.length = 16) {i : Nat} (hi₁ : 2 ≤ i) (hi : i < 8) {u : State}
    (h : E.PK t u v K pb (8 * i)) {is : List Instr} {Q : State → Prop}
    (k : ∀ u', E.PK t u' v K pb (8 * i + 8) → WP isa (.block is) u' Q) :
    WP isa (.block (.store .d .r6 .r19 (oKp + 8 * i) :: is)) u Q := by
  have hb : u.gpr .r19 = E.S := by rw [h.g .r19 (by decide) (by decide), E.r19 hc]
  refine wp_std (a := at' E.S (oKp + 8 * i)) (by decide) ⟨by rw [oKp_eq]; omega, by rw [oKp_eq]; omega⟩
    (by rw [hb]) (E.in_scr hc h.wr (by rw [oKp_eq]; omega)) fun u₃ v₃ => k u₃ ?_
  refine ⟨fun r h9 h6 => by rw [v₃.gpr, h.g r h9 h6], by rw [v₃.rd, h.rd], by rw [v₃.wr, h.wr], by rw [v₃.sp, h.sp],
    by rw [v₃.gpr, h.r6], ?_, ?_⟩
  · rw [v₃.mem, h.r6]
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
    WP isa (.block (Impl.SlhDsa.PPC64LE.Sha2.padKey p w)) t Q := by
  have hKl : K.length = 16 := by rw [← hK, bytesAt_len]
  rw [padKey_eq h16, ← List.append_nil [Instr.store .d .r6 .r19 (oKp + 8 * 2), _, _, _, _, _]]
  refine rep16_ok w fun u₀ v₀ => ?_
  have p₀ : E.PK t u₀ (repV w) K pb (8 * 0) :=
    ⟨fun r h9 h6 => v₀.other r h6, v₀.rd, v₀.wr, v₀.sp, v₀.gpr, Thash4Sha2.cont_zero _ _ _,
      by rw [v₀.mem]; exact Frame.refl _ _⟩
  refine E.keyWord_ok hc hpb hK (i := 0) (by decide) p₀ fun u₁ p₁ => ?_
  refine E.keyWord_ok hc hpb hK (i := 1) (by decide) p₁ fun u₂ p₂ => ?_
  simp only [List.cons_append, List.nil_append]
  refine E.padWord_ok hc hpb hKl (i := 2) (by decide) (by decide) p₂ fun u₃ p₃ => ?_
  refine E.padWord_ok hc hpb hKl (i := 3) (by decide) (by decide) p₃ fun u₄ p₄ => ?_
  refine E.padWord_ok hc hpb hKl (i := 4) (by decide) (by decide) p₄ fun u₅ p₅ => ?_
  refine E.padWord_ok hc hpb hKl (i := 5) (by decide) (by decide) p₅ fun u₆ p₆ => ?_
  refine E.padWord_ok hc hpb hKl (i := 6) (by decide) (by decide) p₆ fun u₇ p₇ => ?_
  refine E.padWord_ok hc hpb hKl (i := 7) (by decide) (by decide) p₇ fun u₈ p₈ => WP.block_nil ?_
  refine k u₈ (E.call (rs := [⟨at' E.S oKp, 64⟩]) hc p₈.rd p₈.wr p₈.sp (fun r hr => p₈.g r ?_ ?_)
    p₈.frame fun r hr => ?_) p₈.cont p₈.frame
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
    (hrs : ∀ r ∈ rs, Region.Sub r (hashW E.S) ∨ r = below E.SP 48)
    {o l : Nat} (h : o + l ≤ oKp) : bytesAt m' (at' E.S o) l = bytesAt m (at' E.S o) l :=
  bytesAt_frame hf (fun r hr => by
    rcases hrs r hr with hs | rfl
    · exact (E.disj_scr (o' := oKp) (l' := 424) (.inl h) (by rw [oKp_eq] at h; omega)
        (by rw [oKp_eq]; omega)).sub_right hs
    · exact (E.stk_scr (by rw [oKp_eq] at h; omega)).symm)
    (by rw [oKp_eq] at h; omega)

theorem dis_work {X : Region} (h : X.Disjoint ⟨E.S, 65536⟩) : X.Disjoint (workR E.S) :=
  h.sub_right (E.sub_scr (by rw [oHs_eq]; omega))

/-- `hashR`: `R = HMAC-SHA-256(SK.prf, addrnd ‖ M′)`, the key `K` at
`oSkPrf`, `addrnd` (16 bytes at `r24`), `M′` as `hashM_ok` has it, to the
32 bytes at `r25`. -/
theorem hashR_ok {p : Spec.SlhDsa.Params} (h16 : p.n = 16)
    (r20 : .r20 ∈ E.R) (r21 : .r21 ∈ E.R) (r22 : .r22 ∈ E.R) (r23 : .r23 ∈ E.R) (r24 : .r24 ∈ E.R)
    (r25 : .r25 ∈ E.R)
    (prnd : E.Piece (E.val .r24) 16) (srnd : Region.Disjoint ⟨E.val .r24, 16⟩ ⟨E.S, 65536⟩)
    (pctx : E.Piece (E.val .r22) (E.val .r23).toNat)
    (sctx : Region.Disjoint ⟨E.val .r22, (E.val .r23).toNat⟩ ⟨E.S, 65536⟩)
    (pmsg : E.Piece (E.val .r20) (E.val .r21).toNat)
    (smsg : Region.Disjoint ⟨E.val .r20, (E.val .r21).toNat⟩ ⟨E.S, 65536⟩)
    (hlen : 82 + (E.val .r23).toNat + (E.val .r21).toNat < 2 ^ 64)
    (hRc : ∀ t, E.C t → PPC64LE.Covers [⟨E.val .r25, 32⟩] t.wr) (hRs : Region.Disjoint ⟨E.val .r25, 32⟩ ⟨E.S, 65536⟩)
    (hRk : (below E.SP 48).Disjoint ⟨E.val .r25, 32⟩) (hRf : E.Free ⟨E.val .r25, 32⟩)
    {t : State} (hc : E.C t) {K : List Byte} (hK : bytesAt t.mem (at' E.S Layout.oSkPrf) 16 = K) {Q : State → Prop}
    (k : ∀ t', E.C t' → bytesAt t'.mem (E.val .r25) 32 = Spec.Hmac.hmac Spec.Hmac.sha256 K
        (bytesAt t.mem (E.val .r24) 16 ++ bytesAt t.mem (at' E.S Layout.oHdr) 2 ++
          bytesAt t.mem (E.val .r22) (E.val .r23).toNat ++ bytesAt t.mem (E.val .r20) (E.val .r21).toNat) →
      Frame [hashW E.S, ⟨E.val .r25, 32⟩, below E.SP 48] t.mem t'.mem → Q t') :
    WP isa (Impl.SlhDsa.PPC64LE.Sha2.hashR p) t Q := by
  have hKl : K.length = 16 := by rw [← hK, bytesAt_len]
  have l23 := (E.val .r23).isLt
  have l21 := (E.val .r21).isLt
  unfold Impl.SlhDsa.PPC64LE.Sha2.hashR
  -- `K₀ ⊕ ipad`
  refine WP.seq (E.padKey_ok h16 repV_ipad hc hK fun t₁ c₁ cont₁ hf₁ => ?_)
  have e : ([([.addi .r5 .r19 oKp], 64), ([Impl.SlhDsa.PPC64LE.Thash4.mov .r5 .r24], p.n)] :
      List (List Instr × Nat)) =
      ([([.addi .r5 .r19 oKp], 64, at' E.S oKp), ([Impl.SlhDsa.PPC64LE.Thash4.mov .r5 .r24], 16, E.val .r24)] :
        List (List Instr × Nat × Addr)).map fun q => (q.1, q.2.1) := by simp [h16]
  rw [e]
  -- the inner hash
  refine WP.seq (E.hashM_ok r20 r21 r22 r23
    (qs := [([.addi .r5 .r19 oKp], 64, at' E.S oKp), ([Impl.SlhDsa.PPC64LE.Thash4.mov .r5 .r24], 16, E.val .r24)])
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨E.mv_lea (d := .r5) (o := oKp) (by decide) (by decide),
          E.piece_scr (o := oKp) (l := 64) (by decide)⟩
      · exact ⟨E.mv_reg0 (by decide) (by decide) r24, prnd⟩)
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; decide) pctx pmsg
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
      (dst := [.addi .r5 .r19 oIh]) (D := at' E.S oIh) (E.mv_lea (by decide) (by decide))
      (fun _ hc' => E.covers_scr hc' (by rw [oIh_eq]; omega))
      (E.disj_scr (.inl (by decide)) (by rw [oIh_eq]; omega) (by rw [oHs_eq]; omega))
      (E.stk_scr (by rw [oIh_eq]; omega))
      (E.workFree (by decide) (by decide)) c₁ fun t₂ c₂ hd₂ hf₂ => ?_)
  -- `K₀ ⊕ opad`
  have hK₂ : bytesAt t₂.mem (at' E.S Layout.oSkPrf) 16 = K := by
    rw [E.keep_lo hf₂ (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact .inl E.work_hashW
        · exact .inl (E.sub_hashW (by decide) (by decide))
        · exact .inr rfl) (by decide),
      E.keep_lo hf₁ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact .inl (E.sub_hashW (Nat.le_refl _) (by omega))) (by decide), hK]
  refine WP.seq (E.padKey_ok h16 repV_opad c₂ hK₂ fun t₃ c₃ cont₃ hf₃ => ?_)
  -- the outer hash
  simp only [Impl.SlhDsa.PPC64LE.Sha2.imm]
  refine WP.seq (E.init_ok c₃ fun t₄ c₄ hR₄ hf₄ => ?_)
  have pKp : E.Piece (at' E.S oKp) 64 := E.piece_scr (by decide)
  have pIh : E.Piece (at' E.S oIh) 32 := E.piece_scr (by decide)
  refine WP.seq (E.upd_ok (c := 0) (l := 64) (A := at' E.S oKp)
    (E.mv_imm (d := .r4) (by decide) (by decide)) (E.mv_lea (by decide) (by decide))
    (E.mv_imm (d := .r6) (by decide) (by decide)) pKp c₄ hR₄ rfl fun t₅ c₅ hR₅ hf₅ => ?_)
  refine WP.seq (E.upd_ok (c := 64) (l := 32) (A := at' E.S oIh)
    (E.mv_imm (d := .r4) (by decide) (by decide)) (E.mv_lea (by decide) (by decide))
    (E.mv_imm (d := .r6) (by decide) (by decide)) pIh c₅ hR₅ (by rw [List.nil_append, bytesAt_len])
    fun t₆ c₆ hR₆ hf₆ => ?_)
  refine E.fin_ok (c := 96) (E.mv_imm (d := .r4) (by decide) (by decide))
    (E.mv_reg0 (by decide) (by decide) r25)
    hRc (E.dis_work hRs) hRk hRf c₆ hR₆ (by rw [List.length_append, List.nil_append, bytesAt_len, bytesAt_len])
    (by decide) fun t' c' hd' hf' => k t' c' ?_ ?_
  · -- the bytes the outer hash absorbed
    have hkp : bytesAt t₄.mem (at' E.S oKp) 64 = Spec.Hmac.xorPad (K ++ List.replicate 48 0) Spec.Hmac.opad := by
      rw [E.keep pKp hf₄, cont_bytesAt cont₃, xorPad_eq hKl]
    have hih : bytesAt t₅.mem (at' E.S oIh) 32 = bytesAt t₂.mem (at' E.S oIh) 32 := by
      rw [E.keep pIh hf₅, E.keep pIh hf₄]
      exact bytesAt_frame hf₃ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact E.disj_scr (.inr (by decide)) (by rw [oIh_eq]; omega) (by rw [oKp_eq]; omega))
        (by decide)
    have hx : ∀ {X : Region}, X.Disjoint ⟨E.S, 65536⟩ → X.len ≤ 2 ^ 64 →
        bytesAt t₁.mem X.base X.len = bytesAt t.mem X.base X.len := fun hX hl =>
      keep_out hX hl (o := oKp) (l := 64) (by rw [oKp_eq]; omega) hf₁
    have hin : bytesAt t₁.mem (at' E.S oKp) 64 = Spec.Hmac.xorPad (K ++ List.replicate 48 0) Spec.Hmac.ipad := by
      rw [cont_bytesAt cont₁, xorPad_eq hKl]
    have hhdr : bytesAt t₁.mem (at' E.S Layout.oHdr) 2 = bytesAt t.mem (at' E.S Layout.oHdr) 2 :=
      E.keep_lo hf₁ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact .inl (E.sub_hashW (Nat.le_refl _) (by omega))) (by decide)
    rw [List.nil_append, hkp, hih, hd₂,
      List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, hin,
      hx (X := ⟨E.val .r24, 16⟩) srnd (show 16 ≤ 2 ^ 64 by decide), hhdr, hx sctx (Nat.le_of_lt l23),
      hx smsg (Nat.le_of_lt l21)] at hd'
    rw [hd', hmac_eq hKl]
    simp only [List.append_assoc]
  · -- the frame
    have lift : ∀ {rs : List Region} {m m' : Mem}, Frame rs m m' →
        (∀ r ∈ rs, ∃ q ∈ [hashW E.S, ⟨E.val .r25, 32⟩, below E.SP 48], Region.Sub r q) →
        Frame [hashW E.S, ⟨E.val .r25, 32⟩, below E.SP 48] m m' := fun hf h => hf.sub h
    have iW : ∃ q ∈ [hashW E.S, ⟨E.val .r25, 32⟩, below E.SP 48], Region.Sub (workR E.S) q :=
      ⟨_, List.mem_cons_self .., E.work_hashW⟩
    have iK : ∃ q ∈ [hashW E.S, ⟨E.val .r25, 32⟩, below E.SP 48], Region.Sub ⟨at' E.S oKp, 64⟩ q :=
      ⟨_, List.mem_cons_self .., E.sub_hashW (Nat.le_refl _) (by omega)⟩
    have iI : ∃ q ∈ [hashW E.S, ⟨E.val .r25, 32⟩, below E.SP 48], Region.Sub ⟨at' E.S oIh, 32⟩ q :=
      ⟨_, List.mem_cons_self .., E.sub_hashW (by decide) (by decide)⟩
    have iR : ∃ q ∈ [hashW E.S, ⟨E.val .r25, 32⟩, below E.SP 48], Region.Sub ⟨E.val .r25, 32⟩ q :=
      ⟨⟨E.val .r25, 32⟩, by simp, fun _ h => h⟩
    have iB : ∃ q ∈ [hashW E.S, ⟨E.val .r25, 32⟩, below E.SP 48], Region.Sub (below E.SP 48) q :=
      ⟨below E.SP 48, by simp, fun _ h => h⟩
    have l1 : ∀ r ∈ [(⟨at' E.S oKp, 64⟩ : Region)], ∃ q ∈ [hashW E.S, ⟨E.val .r25, 32⟩, below E.SP 48],
        Region.Sub r q := fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact iK
    have l2 : ∀ r ∈ [workR E.S, ⟨at' E.S oIh, 32⟩, below E.SP 48],
        ∃ q ∈ [hashW E.S, ⟨E.val .r25, 32⟩, below E.SP 48], Region.Sub r q := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [iW, iI, iB]
    have l3 : ∀ r ∈ [workR E.S, below E.SP 48],
        ∃ q ∈ [hashW E.S, ⟨E.val .r25, 32⟩, below E.SP 48], Region.Sub r q := fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [iW, iB]
    have l4 : ∀ r ∈ [workR E.S, ⟨E.val .r25, 32⟩, below E.SP 48],
        ∃ q ∈ [hashW E.S, ⟨E.val .r25, 32⟩, below E.SP 48], Region.Sub r q := fun r hr => by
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
    Impl.SlhDsa.PPC64LE.Sha2.mgfPrep p r = copyWords .r19 oMb r 0 2 ++
      (copyWords .r19 (oMb + 16) .r19 Layout.oPkSeed 2 ++
        ([.li .r9 0, .store .w .r9 .r19 (oMb + 64)] : List Instr)) := by
  simp only [Impl.SlhDsa.PPC64LE.Sha2.mgfPrep, h16, List.append_assoc]

namespace HEnv
variable (E : HEnv)

theorem in_piece {A : Addr} {l : Nat} (hp : E.Piece A l) {t : State} (hc : E.C t) : InRegions (t.rd ++ t.wr) A l :=
  hp.cov t hc A l ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩

/-- MGF1's seed around the hash at `oMb + 32`: `R` (16 bytes at `r`) and
`PK.seed` before it, the counter 0 after it. -/
theorem mgf_ok {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {r : Reg} (hr : r ∈ E.R) (hr7 : r ≠ .r7) (hr0 : r ≠ .r0)
    (pR : E.Piece (E.val r) 16) (sR : Region.Disjoint ⟨E.val r, 16⟩ ⟨E.S, 65536⟩)
    {t : State} (hc : E.C t) {Q : State → Prop}
    (k : ∀ t', E.C t' → bytesAt t'.mem (at' E.S oMb) 68 = bytesAt t.mem (E.val r) 16 ++
        bytesAt t.mem (at' E.S Layout.oPkSeed) 16 ++ bytesAt t.mem (at' E.S (oMb + 32)) 32 ++ [0, 0, 0, 0] →
      Frame [⟨at' E.S oMb, 68⟩] t.mem t'.mem → Q t') :
    WP isa (.block (Impl.SlhDsa.PPC64LE.Sha2.mgfPrep p r)) t Q := by
  have oP : Layout.oPkSeed = 1728 := rfl
  have hb := E.r19 hc
  have hR := E.cst hc r hr
  rw [mgfPrep_eq h16]
  refine WP.block_append (WP.mono (Blocks.copyWords_ok (s := t) (t := .r19) (sr := r) (d₁ := 0) (d₂ := oMb) (w := 2)
    ⟨by decide, by decide⟩ ⟨hr7, hr0⟩ (by decide) (by decide)
    (by rw [hR, BitVec.add_zero]; exact E.in_piece pR hc)
    (by rw [hb]; exact E.in_scr hc rfl (by rw [oMb_eq]; omega))
    (by rw [hb, hR, BitVec.add_zero]; exact (sR.sub_right (E.sub_scr (by rw [oMb_eq]; omega))).symm)
    (by decide) (by decide)) fun t₂ c₂ => ?_)
  have hb₂ : t₂.gpr .r19 = E.S := by rw [c₂.gpr _ (by decide), hb]
  refine WP.block_append (WP.mono (Blocks.copyWords_ok (s := t₂) (t := .r19) (sr := .r19) (d₁ := Layout.oPkSeed)
    (d₂ := oMb + 16) (w := 2) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide) (by decide)
    (by rw [hb₂]; exact E.in_scr' hc c₂.wr (by rw [oP]; omega))
    (by rw [hb₂]; exact E.in_scr hc c₂.wr (by rw [oMb_eq]; omega))
    (by rw [hb₂]; exact E.disj_scr (.inr (by rw [oMb_eq, oP]; omega)) (by rw [oMb_eq]; omega) (by rw [oP]; omega))
    (by decide) (by decide)) fun t₃ c₃ => ?_)
  have hb₃ : t₃.gpr .r19 = E.S := by rw [c₃.gpr _ (by decide), hb₂]
  refine wp_li (is := [.store .w .r9 .r19 (oMb + 64)]) (by decide) fun t₄ u₄ =>
    wp_sw (a := at' E.S (oMb + 64)) (by decide) (by decide) (by rw [u₄.other _ (by decide), hb₃])
      (by rw [u₄.wr, c₃.wr, c₂.wr]; exact E.in_scr hc rfl (by rw [oMb_eq]; omega)) fun t₆ u₆ => WP.block_nil ?_
  have f₂ : Frame [⟨at' E.S oMb, 16⟩] t.mem t₂.mem := by have := c₂.frame; rwa [hb] at this
  have f₃ : Frame [⟨at' E.S (oMb + 16), 16⟩] t₂.mem t₃.mem := by have := c₃.frame; rwa [hb₂] at this
  have m₆ : t₆.mem = t₃.mem.writeW (at' E.S (oMb + 64)) ((BitVec.ofNat 64 0).setWidth 32) := by
    rw [u₆.mem, u₄.gpr, u₄.mem]
  have f₆ : Frame [⟨at' E.S (oMb + 64), 4⟩] t₃.mem t₆.mem := by
    rw [m₆]; exact Blocks.frame_writeW (w := 32) _ _ _ (by decide)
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
    ((f₂.sub (sub (o := 0) (by omega))).trans (f₃.sub (sub (by omega)))).trans (f₆.sub (sub (by omega)))
  refine k t₆ (E.call (rs := [⟨at' E.S oMb, 68⟩]) hc (by rw [u₆.rd, u₄.rd, c₃.rd, c₂.rd])
      (by rw [u₆.wr, u₄.wr, c₃.wr, c₂.wr]) (by rw [u₆.sp, u₄.sp, c₃.sp, c₂.sp])
      (fun q hq => by
        have n9 : q ≠ .r9 := by intro e; subst e; revert hq; decide
        have n7 : q ≠ .r7 := by intro e; subst e; revert hq; decide
        rw [u₆.gpr, u₄.other q n9, c₃.gpr q n7, c₂.gpr q n7]) F
      fun q hq => by
        simp only [List.mem_singleton] at hq; subst hq
        exact E.workFree (by decide) (by decide)) ?_ F
  -- the bytes, in four parts
  rw [show (68 : Nat) = 16 + (16 + (32 + 4)) from rfl, bytesAt_add, bytesAt_add, bytesAt_add,
    Thash4Sha2.add_ofNat, Thash4Sha2.add_ofNat, Thash4Sha2.add_ofNat]
  show bytesAt t₆.mem (at' E.S oMb) 16 ++ (bytesAt t₆.mem (at' E.S (oMb + 16)) 16 ++
    (bytesAt t₆.mem (at' E.S (oMb + 32)) 32 ++ bytesAt t₆.mem (at' E.S (oMb + 64)) 4)) = _
  have p1 : bytesAt t₆.mem (at' E.S oMb) 16 = bytesAt t.mem (E.val r) 16 := by
    rw [bytesAt_frame f₆ (by rw [e0]; exact dis (by omega) (by omega) (by omega)) (by decide),
      bytesAt_frame f₃ (by rw [e0]; exact dis (by omega) (by omega) (by omega)) (by decide)]
    exact Blocks.bytesAt_ext fun q hq => by
      have := c₂.bytes q hq; rwa [hb, hR, BitVec.add_zero] at this
  have p2 : bytesAt t₆.mem (at' E.S (oMb + 16)) 16 = bytesAt t.mem (at' E.S Layout.oPkSeed) 16 := by
    rw [bytesAt_frame f₆ (dis (by omega) (by omega) (by omega)) (by decide)]
    have e3 : bytesAt t₃.mem (at' E.S (oMb + 16)) 16 = bytesAt t₂.mem (at' E.S Layout.oPkSeed) 16 :=
      Blocks.bytesAt_ext fun q hq => by have := c₃.bytes q hq; rwa [hb₂] at this
    rw [e3]
    exact bytesAt_frame f₂ (fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq
      exact E.disj_scr (.inl (by rw [oMb_eq, oP]; omega)) (by rw [oP]; omega) (by rw [oMb_eq]; omega)) (by decide)
  have p3 : bytesAt t₆.mem (at' E.S (oMb + 32)) 32 = bytesAt t.mem (at' E.S (oMb + 32)) 32 := by
    rw [bytesAt_frame f₆ (dis (by omega) (by omega) (by omega)) (by decide),
      bytesAt_frame f₃ (dis (by omega) (by omega) (by omega)) (by decide),
      bytesAt_frame f₂ (by rw [e0]; exact dis (by omega) (by omega) (by omega)) (by decide)]
  have p4 : bytesAt t₆.mem (at' E.S (oMb + 64)) 4 = [0, 0, 0, 0] := by
    rw [m₆, Blocks.bytesAt_writeW32]; rfl
  rw [p1, p2, p3, p4]
  simp only [List.append_assoc]

/-- `hashD`: the digest `SHA-256(R ‖ PK.seed ‖ D ‖ toByte(0, 4))`, `D` being
`SHA-256(R ‖ PK.seed ‖ PK.root ‖ M′)`, `R` the 16 bytes at `r`, to `oDigest`. -/
theorem hashD_ok {p : Spec.SlhDsa.Params} (h16 : p.n = 16)
    (r20 : .r20 ∈ E.R) (r21 : .r21 ∈ E.R) (r22 : .r22 ∈ E.R) (r23 : .r23 ∈ E.R)
    {r : Reg} (hr : r ∈ E.R) (hr7 : r ≠ .r7) (hr0 : r ≠ .r0)
    (pR : E.Piece (E.val r) 16) (sR : Region.Disjoint ⟨E.val r, 16⟩ ⟨E.S, 65536⟩)
    (pctx : E.Piece (E.val .r22) (E.val .r23).toNat) (pmsg : E.Piece (E.val .r20) (E.val .r21).toNat)
    (hlen : 50 + (E.val .r23).toNat + (E.val .r21).toNat < 2 ^ 64)
    (hDf : E.Free ⟨at' E.S Layout.oDigest, 32⟩)
    {t : State} (hc : E.C t) {Q : State → Prop}
    (k : ∀ t', E.C t' → bytesAt t'.mem (at' E.S Layout.oDigest) 32 = Spec.Sha256.hash (bytesAt t.mem (E.val r) 16 ++
        bytesAt t.mem (at' E.S Layout.oPkSeed) 16 ++ Spec.Sha256.hash (bytesAt t.mem (E.val r) 16 ++
          bytesAt t.mem (at' E.S Layout.oPkSeed) 16 ++ bytesAt t.mem (at' E.S Layout.oPkRoot) 16 ++
          bytesAt t.mem (at' E.S Layout.oHdr) 2 ++ bytesAt t.mem (E.val .r22) (E.val .r23).toNat ++
          bytesAt t.mem (E.val .r20) (E.val .r21).toNat) ++ [0, 0, 0, 0]) →
      Frame [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 48] t.mem t'.mem → Q t') :
    WP isa (Impl.SlhDsa.PPC64LE.Sha2.hashD p r) t Q := by
  have oP : Layout.oPkSeed = 1728 := rfl
  have oD : Layout.oDigest = 1792 := rfl
  have l23 := (E.val .r23).isLt
  have l21 := (E.val .r21).isLt
  unfold Impl.SlhDsa.PPC64LE.Sha2.hashD
  have e : ([([Impl.SlhDsa.PPC64LE.Thash4.mov .r5 r], p.n), ([.addi .r5 .r19 Layout.oPkSeed], p.n),
      ([.addi .r5 .r19 Layout.oPkRoot], p.n)] : List (List Instr × Nat)) =
      ([([Impl.SlhDsa.PPC64LE.Thash4.mov .r5 r], 16, E.val r),
        ([.addi .r5 .r19 Layout.oPkSeed], 16, at' E.S Layout.oPkSeed),
        ([.addi .r5 .r19 Layout.oPkRoot], 16, at' E.S Layout.oPkRoot)] : List (List Instr × Nat × Addr)).map
        fun q => (q.1, q.2.1) := by simp [h16]
  rw [e, h16]
  -- the hash of the message
  refine WP.seq (E.hashM_ok r20 r21 r22 r23
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨E.mv_reg0 (by decide) hr0 hr, pR⟩
      · exact ⟨E.mv_lea (d := .r5) (o := Layout.oPkSeed) (by decide) (by decide),
          E.piece_scr (o := Layout.oPkSeed) (l := 16) (by decide)⟩
      · exact ⟨E.mv_lea (d := .r5) (o := Layout.oPkRoot) (by decide) (by decide),
          E.piece_scr (o := Layout.oPkRoot) (l := 16) (by decide)⟩)
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; decide) pctx pmsg
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
      (dst := [.addi .r5 .r19 (oMb + 2 * 16)]) (D := at' E.S (oMb + 32))
      (E.mv_lea (d := .r5) (by decide) (by decide))
      (fun _ hc' => E.covers_scr hc' (by rw [oMb_eq]; omega))
      (E.disj_scr (.inl (by decide)) (by rw [oMb_eq]; omega) (by rw [oHs_eq]; omega))
      (E.stk_scr (by rw [oMb_eq]; omega))
      (E.workFree (by decide) (by decide)) hc fun t₁ c₁ hd₁ hf₁ => ?_)
  -- MGF1's seed
  refine WP.seq (E.mgf_ok h16 hr hr7 hr0 pR sR c₁ fun t₂ c₂ hb₂ hf₂ => ?_)
  -- its hash
  simp only [Impl.SlhDsa.PPC64LE.Sha2.imm]
  refine WP.seq (E.init_ok c₂ fun t₃ c₃ hR₃ hf₃ => ?_)
  have pMb : E.Piece (at' E.S oMb) 68 := E.piece_scr (by decide)
  refine WP.seq (E.upd_ok (c := 0) (l := 2 * 16 + 36) (A := at' E.S oMb)
    (E.mv_imm (d := .r4) (by decide) (by decide)) (E.mv_lea (by decide) (by decide))
    (E.mv_imm (d := .r6) (by decide) (by decide)) pMb c₃ hR₃ rfl fun t₄ c₄ hR₄ hf₄ => ?_)
  refine E.fin_ok (c := 2 * 16 + 36) (E.mv_imm (d := .r4) (by decide) (by decide))
    (E.mv_lea (d := .r5) (o := Layout.oDigest) (by decide) (by decide))
    (fun _ hc' => E.covers_scr hc' (by rw [oD]; omega))
    (E.disj_scr (.inl (by decide)) (by rw [oD]; omega) (by rw [oHs_eq]; omega))
    (E.stk_scr (by rw [oD]; omega)) hDf c₄ hR₄
    (by rw [List.nil_append, bytesAt_len]) (by decide)
    fun t' c' hd' hf' => k t' c' ?_ ?_
  · -- the bytes
    have hmb : bytesAt t₃.mem (at' E.S oMb) 68 = bytesAt t₂.mem (at' E.S oMb) 68 := E.keep pMb hf₃
    have hx : ∀ {X : Region}, X.Disjoint (workR E.S) → X.Disjoint ⟨at' E.S (oMb + 32), 32⟩ →
        (below E.SP 48).Disjoint X → X.len ≤ 2 ^ 64 →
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
        (∀ q ∈ rs, ∃ q' ∈ [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 48], Region.Sub q q') →
        Frame [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 48] m m' := fun hf h => hf.sub h
    have iW : ∃ q ∈ [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 48], Region.Sub (workR E.S) q :=
      ⟨_, List.mem_cons_self .., E.work_hashW⟩
    have iB : ∃ q ∈ [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 48], Region.Sub (below E.SP 48) q :=
      ⟨below E.SP 48, by simp, fun _ h => h⟩
    have iD : ∃ q ∈ [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 48],
        Region.Sub ⟨at' E.S Layout.oDigest, 32⟩ q := ⟨⟨at' E.S Layout.oDigest, 32⟩, by simp, fun _ h => h⟩
    have iM : ∀ {o l : Nat}, oMb ≤ o → o + l ≤ oMb + 68 →
        ∃ q ∈ [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 48], Region.Sub ⟨at' E.S o, l⟩ q :=
      fun h₁ h₂ => ⟨_, List.mem_cons_self .., E.sub_hashW (by rw [oKp_eq]; rw [oMb_eq] at h₁; omega)
        (by rw [oKp_eq]; rw [oMb_eq] at h₂; omega)⟩
    have l3 : ∀ q ∈ [workR E.S, below E.SP 48],
        ∃ q' ∈ [hashW E.S, ⟨at' E.S Layout.oDigest, 32⟩, below E.SP 48], Region.Sub q q' := fun q hq => by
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

end VG.Proof.SlhDsa.PPC64LE.Sha2Hash
