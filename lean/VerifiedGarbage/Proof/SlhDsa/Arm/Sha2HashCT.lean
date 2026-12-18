module

public import VerifiedGarbage.Proof.SlhDsa.Arm.Sha2Hash
public import VerifiedGarbage.Proof.Framework.Arm.Taint
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Omega
public meta import VerifiedGarbage.Proof.SlhDsa.Arm.Sha2Hash
public meta import VerifiedGarbage.Proof.Framework.Arm.Taint
meta import VerifiedGarbage.Proof.Framework.Arm.Exec
meta import VerifiedGarbage.Proof.Framework.Arm.RegUpd
meta import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA (SHA2) on ARMv7: the hashes of the message, constant time

Two runs whose states are both in a context `HEnv.C` (which for `sign` and
`verify` holds of both runs' states) leak the same while the hashes of the
message run, as on AArch64 (`Proof/SlhDsa/AArch64/Sha2HashCT.lean`): the
padded key and MGF1's seed are checked by the taint analysis from `r4` (and
`R`'s register); each call of a streaming function by its contract, whose
arguments both runs' correctness determines from the context alone
(`init_ct`, `upd_ct`, `fin_ct`); the frame of a call leaks nothing
(`relAlloc`), and the moves of its arguments, which store some through `r12`
after `r12 ← sp`, leak only the stack pointer (`spRel`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Sha2Hash

open VG VG.Arm VG.Arm.Steps VG.Arm.RegUpd
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Impl.SlhDsa.Arm.Shake (Arg)
open VG.Impl.SlhDsa.Arm.Sha2 (oKp oIh oMb oHs oHw)
open VG.Proof.SlhDsa.Arm (at')
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.Pbkdf2.Stream.Arm (sha256H sha256OK updK finK ce0 ce2 ce3)

/-! ## Blocks that address memory through `r12 ← sp` -/

/-- Instructions that write neither `sp` nor `r12` but by `r12 ← sp + imm`,
and access memory only through `r12`. -/
def SpI : Instr → Bool
  | .mov d _ => d != .r12
  | .mvn d _ => d != .r12
  | .movw d _ => d != .r12
  | .movt d _ => d != .r12
  | .dp _ d _ _ => d != .r12
  | .addSp d _ => d == .r12
  | .str _ n _ => n == .r12
  | _ => false

theorem spI_step {i : Instr} (hi : SpI i = true) {a b a' b' : State} (ha : exec i a = some a')
    (hb : exec i b = some b') (hsp : a.sp = b.sp) (h12 : a.gpr .r12 = b.gpr .r12) :
    addrs i a = addrs i b ∧ a'.sp = b'.sp ∧ a'.gpr .r12 = b'.gpr .r12 := by
  cases i <;> simp only [SpI, Bool.false_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hi
  case mov d op2 =>
    simp only [exec, Option.map_eq_some_iff] at ha hb
    obtain ⟨x, -, rfl⟩ := ha; obtain ⟨y, -, rfl⟩ := hb
    exact ⟨rfl, hsp, by rw [gpr_setReg_of_ne _ _ (Ne.symm hi), gpr_setReg_of_ne _ _ (Ne.symm hi), h12]⟩
  case mvn d op2 =>
    simp only [exec, Option.map_eq_some_iff] at ha hb
    obtain ⟨x, -, rfl⟩ := ha; obtain ⟨y, -, rfl⟩ := hb
    exact ⟨rfl, hsp, by rw [gpr_setReg_of_ne _ _ (Ne.symm hi), gpr_setReg_of_ne _ _ (Ne.symm hi), h12]⟩
  case movw d imm =>
    simp only [exec, Option.some.injEq] at ha hb
    subst ha hb
    exact ⟨rfl, hsp, by rw [gpr_setReg_of_ne _ _ (Ne.symm hi), gpr_setReg_of_ne _ _ (Ne.symm hi), h12]⟩
  case movt d imm =>
    simp only [exec, Option.some.injEq] at ha hb
    subst ha hb
    exact ⟨rfl, hsp, by rw [gpr_setReg_of_ne _ _ (Ne.symm hi), gpr_setReg_of_ne _ _ (Ne.symm hi), h12]⟩
  case dp op d n op2 =>
    simp only [exec, Option.map_eq_some_iff] at ha hb
    obtain ⟨x, -, rfl⟩ := ha; obtain ⟨y, -, rfl⟩ := hb
    exact ⟨rfl, hsp, by rw [gpr_setReg_of_ne _ _ (Ne.symm hi), gpr_setReg_of_ne _ _ (Ne.symm hi), h12]⟩
  case addSp d imm =>
    subst hi
    by_cases h : imm < 256
    · simp only [exec, h, ↓reduceIte, Option.some.injEq] at ha hb
      subst ha hb
      exact ⟨rfl, hsp, by rw [gpr_setReg_self, gpr_setReg_self, hsp]⟩
    · simp only [exec, h, ↓reduceIte, reduceCtorEq] at ha
  case str t n off =>
    subst hi
    by_cases h : off < 4096
    · simp only [exec, h, ↓reduceIte, State.store32] at ha hb
      by_cases ia : InRegions a.wr (State.addr (a.gpr .r12 + BitVec.ofNat 32 off)) 4 <;>
        simp only [ia, ↓reduceIte, reduceCtorEq, Option.some.injEq] at ha
      by_cases ib : InRegions b.wr (State.addr (b.gpr .r12 + BitVec.ofNat 32 off)) 4 <;>
        simp only [ib, ↓reduceIte, reduceCtorEq, Option.some.injEq] at hb
      subst ha hb
      exact ⟨by simp only [addrs, h12], hsp, h12⟩
    · simp only [exec, h, ↓reduceIte, reduceCtorEq] at ha

theorem spBlock {l : List Instr} (h : l.all SpI = true) :
    ∀ {a b a' b' : State} {ta tb : List Leak}, a.sp = b.sp → a.gpr .r12 = b.gpr .r12 →
      execBlock isa l a = some (a', ta) → execBlock isa l b = some (b', tb) → ta = tb := by
  induction l with
  | nil =>
    intro a b a' b' ta tb _ _ ea eb
    simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at ea eb
    rw [← ea.2, ← eb.2]
  | cons i is ih =>
    intro a b a' b' ta tb hsp h12 ea eb
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [execBlock] at ea eb
    split at ea
    · cases ea
    rename_i a₁ ha
    split at eb
    · cases eb
    rename_i b₁ hb
    obtain ⟨⟨a₂, ta₂⟩, ea₂, he₁⟩ := Option.map_eq_some_iff.mp ea
    obtain ⟨⟨b₂, tb₂⟩, eb₂, he₂⟩ := Option.map_eq_some_iff.mp eb
    simp only [Prod.mk.injEq] at he₁ he₂
    obtain ⟨hd, hs, hr⟩ := spI_step h.1 ha hb hsp h12
    rw [← he₁.2, ← he₂.2]
    show (addrs i a).map Leak.addr ++ _ = (addrs i b).map Leak.addr ++ _
    rw [hd, ih h.2 hs hr ea₂ eb₂]

/-- A block of such instructions, in two runs with the same stack pointer and `r12`. -/
theorem spRel {l : List Instr} (h : l.all SpI = true) {P : State → State → Prop}
    (hP : ∀ a b, P a b → a.sp = b.sp ∧ a.gpr .r12 = b.gpr .r12) : RelCT isa P (.block l) fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  rw [Exec.block_iff] at e₁ e₂
  obtain ⟨h1, h2⟩ := hP _ _ hp
  exact ⟨spBlock h h1 h2 e₁ e₂, trivial⟩

theorem movI_spI {d : Reg} (hd : d ≠ .r12) (v : Nat) : (Impl.SlhDsa.Arm.movI d v).all SpI = true := by
  simp only [Impl.SlhDsa.Arm.movI]
  split
  · simp [SpI, hd]
  · split
    · simp [SpI, hd]
    · split <;> simp [SpI, hd]

theorem lea_spI {d : Reg} (hd : d ≠ .r12) (b : Reg) (o : Nat) : (Impl.SlhDsa.Arm.lea d b o).all SpI = true := by
  simp only [Impl.SlhDsa.Arm.lea]
  split
  · simp [Impl.SlhDsa.Arm.mov, SpI, hd]
  · split
    · simp [SpI, hd]
    · simp only [List.all_append, movI_spI hd, Bool.true_and]; simp [SpI, hd]

theorem argMov_spI (a : Arg) {d : Reg} (hd : d ≠ .r12) : (a.mov d).all SpI = true := by
  cases a with
  | reg r => simp [Arg.mov, Impl.SlhDsa.Arm.mov, SpI, hd]
  | scr o => exact lea_spI hd _ _
  | imm v => exact movI_spI hd _
  | ret => simp [Arg.mov, Impl.SlhDsa.Arm.mov, SpI, hd]
  | regImm r v => simp [Arg.mov, SpI, hd]
  | sum a b v => simp [Arg.mov, SpI, hd]

/-- Allocating and freeing a frame leaks nothing (as `RelCT.allocFrame`). -/
theorem relAlloc {bytes : Nat} {body : Prog isa} {P : State → State → Prop}
    (hb : RelCT isa (fun a b => ∃ s₁ s₂, P s₁ s₂ ∧ a = allocated bytes s₁ ∧ b = allocated bytes s₂)
      body fun _ _ => True) :
    RelCT isa P (.frame (.alloc bytes) body (.free bytes)) fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  cases e₁ with
  | frame p₁ b₁ q₁ =>
    cases e₂ with
    | frame p₂ b₂ q₂ =>
      have ea : ∀ {s a : State}, isa.push (.alloc bytes) s = some a → a = allocated bytes s := by
        intro s a h
        simp only [isa, push] at h
        split at h <;> [cases h; cases h]
        rfl
      obtain ⟨ht, -⟩ := hb _ _ _ _ _ _ ⟨s₁, s₂, hp, ea p₁, ea p₂⟩ b₁ b₂
      refine ⟨?_, trivial⟩
      rw [ht]
      simp only [addrs]

/-- Two runs of `c₁` then `c₂`, from the states each run's correctness proof describes. -/
theorem relSeq {A₁ A₂ B₁ B₂ : State → Prop} {c₁ c₂ : Prog isa} {Q : State → State → Prop}
    (hct : RelCT isa (fun a b => A₁ a ∧ A₂ b) c₁ fun _ _ => True)
    (h₁ : ∀ a, A₁ a → WP isa c₁ a B₁) (h₂ : ∀ b, A₂ b → WP isa c₁ b B₂)
    (hr : RelCT isa (fun a b => B₁ a ∧ B₂ b) c₂ Q) : RelCT isa (fun a b => A₁ a ∧ A₂ b) (.seq c₁ c₂) Q :=
  RelCT.seq (RelCT.mono (RelCT.wp hct fun a b h => ⟨h₁ a h.1, h₂ b h.2⟩) (fun _ _ h => h) fun _ _ h => h.2) hr

/-- Code the taint analysis proves constant time from the registers `rs`. -/
abbrev Ck (rs : List Reg) (c : Prog isa) : Prop := ∃ hc, (VG.Taint.check taint (Taint.ofRegs rs) c hc).isSome = true

/-- Code the taint analysis proves constant time from the registers `rs`,
public in both runs. -/
theorem taintR {P : State → State → Prop} {c : Prog isa} (rs : List Reg)
    (hr : ∀ x y, P x y → ∀ r ∈ rs, x.gpr r = y.gpr r) (h : Ck rs c) : RelCT isa P c fun _ _ => True := by
  obtain ⟨_, h⟩ := h
  exact RelCT.taint (A := taint) (Taint.ofRegs rs) (fun x y hp => Taint.agree_ofRegs (hr x y hp)) h

/-! ## The calls, in two runs -/

namespace HEnv
variable (E : HEnv)

/-- A state of the context whose streaming state has absorbed `c` bytes. -/
def HS (c : Nat) (t : State) : Prop := E.C t ∧ ∃ m, Rp t.mem (at' E.S oHs) m ∧ m.length = c

theorem init_hs {t : State} (hc : E.C t) : WP isa Impl.SlhDsa.Arm.Sha2.sInit t (E.HS 0) :=
  E.init_ok hc fun _ c' hR _ => ⟨c', [], hR, rfl⟩

section
variable {cnt src len : Arg} (hcn : ArgOk cnt) (hsr : ArgOk src) (hln : ArgOk len) {c l : Nat}
  {A : BitVec 32} (vc : ∀ t, E.C t → argVal t cnt = BitVec.ofNat 32 c) (vs : ∀ t, E.C t → argVal t src = A)
  (vl : ∀ t, E.C t → argVal t len = BitVec.ofNat 32 l) (hp : E.Piece A l)
include hcn hsr hln vc vs vl hp

theorem upd_hs (hc32 : c < 2 ^ 32) {t : State} (h : E.HS c t) :
    WP isa (Impl.SlhDsa.Arm.Sha2.sUpd cnt src len) t (E.HS (c + l)) := by
  obtain ⟨hc, m, hR, hm⟩ := h
  exact E.upd_ok hcn hsr hln vc vs vl hc32 hp hc hR hm fun t' c' hR' _ =>
    ⟨c', _, hR', by rw [List.length_append, hm, bytesAt_len]⟩

/-- A call of `update`, in two runs. -/
theorem upd_ct : RelCT isa (fun a b => E.C a ∧ E.C b) (Impl.SlhDsa.Arm.Sha2.sUpd cnt src len) fun _ _ => True := by
  rw [sUpd_eq]
  refine relAlloc (RelCT.seq (R := fun a b => (∃ t, E.C t ∧ UpdMv (allocated 16 t) cnt src len a) ∧
    (∃ t, E.C t ∧ UpdMv (allocated 16 t) cnt src len b)) ?_ ?_)
  · refine RelCT.mono (RelCT.wp (F₁ := fun a => ∃ t, E.C t ∧ UpdMv (allocated 16 t) cnt src len a)
      (F₂ := fun a => ∃ t, E.C t ∧ UpdMv (allocated 16 t) cnt src len a) (spRel ?_ ?_) ?_)
      (fun _ _ h => h) fun _ _ h => h.2
    · simp only [List.all_append, List.all_cons, List.all_nil, argMov_spI _ (show Reg.r2 ≠ .r12 by decide),
        argMov_spI _ (show Reg.r0 ≠ .r12 by decide), argMov_spI _ (show Reg.r3 ≠ .r12 by decide),
        argMov_spI _ (show Reg.lr ≠ .r12 by decide)]
      rfl
    · rintro a b ⟨s₁, s₂, ⟨h₁, h₂⟩, rfl, rfl⟩
      exact ⟨by show s₁.sp - _ = s₂.sp - _; rw [E.sp h₁, E.sp h₂], by rw [allocated_r12, allocated_r12]⟩
    · rintro a b ⟨s₁, s₂, ⟨h₁, h₂⟩, rfl, rfl⟩
      exact ⟨WP.mono (E.upd_pre hcn hsr hln h₁) fun _ h => ⟨s₁, h₁, h⟩,
        WP.mono (E.upd_pre hcn hsr hln h₂) fun _ h => ⟨s₂, h₂, h⟩⟩
  · refine RelCT.call sha256OK.upd.1 sha256OK.upd.2.1 (E.updRd A l) E.updWr fun a b ⟨⟨t₁, h₁, m₁⟩, ⟨t₂, h₂, m₂⟩⟩ => ?_
    have U₁ := E.upd_at hcn hsr hln vc vs vl hp h₁ m₁
    have U₂ := E.upd_at hcn hsr hln vc vs vl hp h₂ m₂
    refine ⟨U₁.pre, U₂.pre, ?_, U₁.cov, U₁.covW, U₂.cov, U₂.covW⟩
    simp only [updK, State.withRegions_sp, State.callEntry_sp, State.withRegions_gpr, ce0, ce2, ce3, stackArg_cw,
      U₁.sp, U₂.sp, U₁.r0, U₂.r0, U₁.r2, U₂.r2, U₁.r3, U₂.r3, U₁.a0, U₂.a0, U₁.a1, U₂.a1, U₁.a2, U₂.a2, and_self]

end

section
variable {cnt dst : Arg} (hcn : ArgOk cnt) (hds : ArgOk dst) {c : Nat} {D : BitVec 32}
  (vc : ∀ t, E.C t → argVal t cnt = BitVec.ofNat 32 c) (vd : ∀ t, E.C t → argVal t dst = D) (hD : E.Out D)
include hcn hds vc vd hD

theorem fin_c (hc32 : c < 2 ^ 32) {t : State} (h : E.HS c t) :
    WP isa (Impl.SlhDsa.Arm.Sha2.sFin cnt dst) t E.C := by
  obtain ⟨hc, m, hR, hm⟩ := h
  exact E.fin_ok hcn hds vc vd hc32 hD hc hR hm fun t' c' _ _ => c'

/-- A call of `finalize`, in two runs. -/
theorem fin_ct : RelCT isa (fun a b => E.C a ∧ E.C b) (Impl.SlhDsa.Arm.Sha2.sFin cnt dst) fun _ _ => True := by
  rw [sFin_eq]
  refine relAlloc (RelCT.seq (R := fun a b => (∃ t, E.C t ∧ FinMv (allocated 8 t) cnt dst a) ∧
    (∃ t, E.C t ∧ FinMv (allocated 8 t) cnt dst b)) ?_ ?_)
  · refine RelCT.mono (RelCT.wp (F₁ := fun a => ∃ t, E.C t ∧ FinMv (allocated 8 t) cnt dst a)
      (F₂ := fun a => ∃ t, E.C t ∧ FinMv (allocated 8 t) cnt dst a) (spRel ?_ ?_) ?_)
      (fun _ _ h => h) fun _ _ h => h.2
    · simp only [List.all_append, List.all_cons, List.all_nil, argMov_spI _ (show Reg.r2 ≠ .r12 by decide),
        argMov_spI _ (show Reg.r0 ≠ .r12 by decide), argMov_spI _ (show Reg.r3 ≠ .r12 by decide),
        argMov_spI _ (show Reg.lr ≠ .r12 by decide)]
      rfl
    · rintro a b ⟨s₁, s₂, ⟨h₁, h₂⟩, rfl, rfl⟩
      exact ⟨by show s₁.sp - _ = s₂.sp - _; rw [E.sp h₁, E.sp h₂], by rw [allocated_r12, allocated_r12]⟩
    · rintro a b ⟨s₁, s₂, ⟨h₁, h₂⟩, rfl, rfl⟩
      exact ⟨WP.mono (E.fin_pre hcn hds h₁) fun _ h => ⟨s₁, h₁, h⟩,
        WP.mono (E.fin_pre hcn hds h₂) fun _ h => ⟨s₂, h₂, h⟩⟩
  · refine RelCT.call sha256OK.fin.1 sha256OK.fin.2.1 E.finRd (E.finWr D) fun a b ⟨⟨t₁, h₁, m₁⟩, ⟨t₂, h₂, m₂⟩⟩ => ?_
    have U₁ := E.fin_at hcn hds vc vd hD h₁ m₁
    have U₂ := E.fin_at hcn hds vc vd hD h₂ m₂
    refine ⟨U₁.pre, U₂.pre, ?_, U₁.cov, U₁.covW, U₂.cov, U₂.covW⟩
    simp only [finK, State.withRegions_sp, State.callEntry_sp, State.withRegions_gpr, ce0, ce2, ce3, stackArg_cw,
      U₁.sp, U₂.sp, U₁.r0, U₂.r0, U₁.r2, U₂.r2, U₁.r3, U₂.r3, U₁.a0, U₂.a0, U₁.a1, U₂.a1, and_self]

end

theorem ck_initLea : Ck [] (.block (Impl.SlhDsa.Arm.lea .r0 .r4 oHs)) := ⟨_, by taint_decide⟩

/-- `init`, in two runs. -/
theorem init_ct : RelCT isa (fun a b => E.C a ∧ E.C b) Impl.SlhDsa.Arm.Sha2.sInit fun _ _ => True := by
  have lea : ∀ t, E.C t → WP isa (.block (Impl.SlhDsa.Arm.lea .r0 .r4 oHs)) t
      (fun t' => E.C t' ∧ t'.gpr .r0 = E.S + BitVec.ofNat 32 oHs) := fun t hc => by
    rw [← List.append_nil (Impl.SlhDsa.Arm.lea .r0 .r4 oHs)]
    exact lea_ok (.inl (by decide)) fun t₁ u₁ => WP.block_nil ⟨E.ctx_upd hc u₁ (by decide), by rw [u₁.gpr, E.r4 hc]⟩
  refine relSeq (taintR [] (fun _ _ _ r hr => absurd hr List.not_mem_nil) ck_initLea) (lea · ·) (lea · ·) ?_
  refine Pbkdf2.Stream.Arm.init_rel sha256OK (st := E.S + BitVec.ofNat 32 oHs) fun a b ⟨⟨ha, ea⟩, ⟨hb, eb⟩⟩ => ?_
  have aSt : State.addr (E.S + BitVec.ofNat 32 oHs) = at' E.S oHs := E.addr_scr (by decide)
  refine ⟨ea, eb, by show _ + 96 ≤ _; rw [E.toNat_scr (by decide), oHs_eq]; have := E.nS; omega_using [this], ?_, ?_⟩
  · rw [aSt]; exact E.covers_scr ha (by decide)
  · rw [aSt]; exact E.covers_scr hb (by decide)

end HEnv

/-! ## The hashes, in two runs -/

theorem ck_padIn : Ck [.r4] (.block (Impl.SlhDsa.Arm.Sha2.padKey Spec.SlhDsa.sha2_128s 0x36)) := ⟨_, by taint_decide⟩
theorem ck_padOut : Ck [.r4] (.block (Impl.SlhDsa.Arm.Sha2.padKey Spec.SlhDsa.sha2_128s 0x5c)) := ⟨_, by taint_decide⟩
theorem ck_mgf : Ck [.r4, .r10] (.block (Impl.SlhDsa.Arm.Sha2.mgfPrep Spec.SlhDsa.sha2_128s .r10)) :=
  ⟨_, by taint_decide⟩

namespace HEnv
variable (E : HEnv)

theorem hs_c {c : Nat} {P : State → State → Prop} {cd : Prog isa}
    (h : RelCT isa (fun a b => E.C a ∧ E.C b) cd P) : RelCT isa (fun a b => E.HS c a ∧ E.HS c b) cd P :=
  RelCT.mono h (fun _ _ h => ⟨h.1.1, h.2.1⟩) fun _ _ h => h

theorem r4_agree : ∀ x y, (E.C x ∧ E.C y) → ∀ r ∈ [Reg.r4], x.gpr r = y.gpr r := fun x y h r hr => by
  simp only [List.mem_singleton] at hr; subst hr; rw [E.r4 h.1, E.r4 h.2]

/-- `update` with the pieces `qs`, in two runs. -/
theorem pieces_ct (qs : List (Arg × Nat × BitVec 32)) :
    ∀ (c : Nat) {K : Prog isa} {Q : State → State → Prop}, (∀ q ∈ qs, E.PieceA q) →
    c + (qs.map (·.2.1)).sum < 2 ^ 32 →
    RelCT isa (fun a b => E.HS (c + (qs.map (·.2.1)).sum) a ∧ E.HS (c + (qs.map (·.2.1)).sum) b) K Q →
    RelCT isa (fun a b => E.HS c a ∧ E.HS c b)
      (Impl.SlhDsa.Arm.Sha2.sPieces c (qs.map fun q => (q.1, q.2.1)) K) Q := by
  induction qs with
  | nil =>
    intro c K Q _ _ hK
    simpa only [List.map_nil, Impl.SlhDsa.Arm.Sha2.sPieces, List.sum_nil, Nat.add_zero] using hK
  | cons q qs ih =>
    obtain ⟨a, l, A⟩ := q
    intro c K Q hq hsum hK
    obtain ⟨ha, hv, hp⟩ := hq (a, l, A) List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at hsum hK
    simp only [List.map_cons, Impl.SlhDsa.Arm.Sha2.sPieces]
    refine relSeq (E.hs_c (E.upd_ct (cnt := .imm c) (len := .imm l) trivial ha trivial (fun _ _ => rfl) hv
      (fun _ _ => rfl) hp)) (fun _ h => E.upd_hs (cnt := .imm c) (len := .imm l) trivial ha trivial (fun _ _ => rfl) hv
      (fun _ _ => rfl) hp (by omega_using [hsum]) h) (fun _ h => E.upd_hs (cnt := .imm c) (len := .imm l) trivial ha
      trivial (fun _ _ => rfl) hv (fun _ _ => rfl) hp (by omega_using [hsum]) h) ?_
    refine ih (c + l) (fun q hq' => hq q (List.mem_cons_of_mem _ hq')) (by omega_using [hsum]) ?_
    rwa [Nat.add_assoc]

/-- `hashM`, in two runs. -/
theorem hashM_ct (hM : E.MsgRegs) {qs : List (Arg × Nat × BitVec 32)} (hq : ∀ q ∈ qs, E.PieceA q)
    (henc : encodable (BitVec.ofNat 32 ((qs.map (·.2.1)).sum + 2)) = true)
    (hlen : (qs.map (·.2.1)).sum + 2 + (E.val .r8).toNat + (E.val .r6).toNat < 2 ^ 32)
    {dst : Arg} {D : BitVec 32} (hds : ArgOk dst) (vd : ∀ t, E.C t → argVal t dst = D) (hD : E.Out D) :
    RelCT isa (fun a b => E.C a ∧ E.C b) (Impl.SlhDsa.Arm.Sha2.hashM (qs.map fun q => (q.1, q.2.1)) dst)
      fun _ _ => True := by
  have es : ((qs.map fun q => (q.1, q.2.1)).map Prod.snd).sum = (qs.map (·.2.1)).sum := by
    simp only [List.map_map, Function.comp_def]
  have phdr : E.Piece (E.S + BitVec.ofNat 32 Layout.oHdr) 2 := E.piece_scr (by rw [oHs_eq]; decide)
  generalize hcs : (qs.map (·.2.1)).sum = c at henc hlen
  have v8 := (E.val .r8).isLt
  have v6 := (E.val .r6).isLt
  unfold Impl.SlhDsa.Arm.Sha2.hashM
  simp only [es, hcs]
  refine relSeq E.init_ct (fun _ h => E.init_hs h) (fun _ h => E.init_hs h) ?_
  refine E.pieces_ct qs 0 hq (by omega_using [hcs, hlen]) ?_
  rw [hcs, Nat.zero_add]
  -- the header
  have uH := fun {t : State} (h : E.HS c t) => E.upd_hs (cnt := .imm c) (src := .scr Layout.oHdr) (len := .imm 2)
    trivial trivial trivial (fun _ _ => rfl) (fun _ hc' => E.argScr hc' _) (fun _ _ => rfl) phdr
    (by omega_using [hlen]) h
  refine relSeq (E.hs_c (E.upd_ct (cnt := .imm c) (src := .scr Layout.oHdr) (len := .imm 2) trivial trivial trivial
    (fun _ _ => rfl) (fun _ hc' => E.argScr hc' _) (fun _ _ => rfl) phdr)) (fun _ h => uH h) (fun _ h => uH h) ?_
  -- `ctx`
  have vl8 : ∀ t, E.C t → argVal t (.reg .r8) = BitVec.ofNat 32 (E.val .r8).toNat := fun _ hc' => by
    rw [E.argReg hc' hM.r8]; simp
  have uC := fun {t : State} (h : E.HS (c + 2) t) => E.upd_hs (cnt := .imm (c + 2)) (src := .reg .r7)
    (len := .reg .r8) trivial (show Reg.r7 ∉ callRegs by decide) (show Reg.r8 ∉ callRegs by decide)
    (fun _ _ => rfl) (fun _ hc' => E.argReg hc' hM.r7) vl8 hM.ctx (by omega_using [hlen]) h
  refine relSeq (E.hs_c (E.upd_ct (cnt := .imm (c + 2)) (src := .reg .r7) (len := .reg .r8) trivial
    (show Reg.r7 ∉ callRegs by decide) (show Reg.r8 ∉ callRegs by decide) (fun _ _ => rfl)
    (fun _ hc' => E.argReg hc' hM.r7) vl8 hM.ctx)) (fun _ h => uC h) (fun _ h => uC h) ?_
  -- `M`
  have vc8 : ∀ t, E.C t → argVal t (.regImm .r8 (c + 2)) = BitVec.ofNat 32 (c + 2 + (E.val .r8).toNat) :=
    fun _ hc' => by
      show _ + _ = _
      rw [E.cst hc' _ hM.r8]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega_using [hlen, v8]
  have vl6 : ∀ t, E.C t → argVal t (.reg .r6) = BitVec.ofNat 32 (E.val .r6).toNat := fun _ hc' => by
    rw [E.argReg hc' hM.r6]; simp
  have uM := fun {t : State} (h : E.HS (c + 2 + (E.val .r8).toNat) t) => E.upd_hs (cnt := .regImm .r8 (c + 2))
    (src := .reg .r5) (len := .reg .r6) ⟨by decide, henc⟩ (show Reg.r5 ∉ callRegs by decide)
    (show Reg.r6 ∉ callRegs by decide) vc8 (fun _ hc' => E.argReg hc' hM.r5) vl6 hM.msg (by omega_using [hlen]) h
  refine relSeq (E.hs_c (E.upd_ct (cnt := .regImm .r8 (c + 2)) (src := .reg .r5) (len := .reg .r6)
    ⟨by decide, henc⟩ (show Reg.r5 ∉ callRegs by decide) (show Reg.r6 ∉ callRegs by decide) vc8
    (fun _ hc' => E.argReg hc' hM.r5) vl6 hM.msg)) (fun _ h => uM h) (fun _ h => uM h) ?_
  -- `finalize`
  have vcs : ∀ t, E.C t → argVal t (.sum .r8 .r6 (c + 2)) =
      BitVec.ofNat 32 (c + 2 + (E.val .r8).toNat + (E.val .r6).toNat) := fun _ hc' => by
    show _ + _ + _ = _
    rw [E.cst hc' _ hM.r8, E.cst hc' _ hM.r6]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega_using [hlen, v8, v6]
  exact E.hs_c (E.fin_ct (cnt := .sum .r8 .r6 (c + 2)) ⟨by decide, by decide, henc⟩ hds vcs vd hD)

/-- The padded key, in two runs. -/
theorem padKey_ct {pad : Nat} (hpad : pad = 0x36 ∨ pad = 0x5c) :
    RelCT isa (fun a b => E.C a ∧ E.C b) (.block (Impl.SlhDsa.Arm.Sha2.padKey Spec.SlhDsa.sha2_128s pad))
      fun _ _ => True := by
  rcases hpad with rfl | rfl
  · exact taintR [.r4] E.r4_agree ck_padIn
  · exact taintR [.r4] E.r4_agree ck_padOut

theorem padKey_c {pad : Nat} {pb : Byte} (hpb : ∀ q < 4, (BitVec.ofNat 32 (pad * 0x01010101)).extractLsb' (8 * q) 8 = pb)
    {t : State} (hc : E.C t) : WP isa (.block (Impl.SlhDsa.Arm.Sha2.padKey Spec.SlhDsa.sha2_128s pad)) t E.C :=
  E.padKey_ok rfl hpb hc fun _ c _ _ => c

/-- `hashR` of SLH-DSA-SHA2-128s, in two runs. -/
theorem hashR_ct (hM : E.MsgRegs) (r9 : .r9 ∈ E.R) (r10 : .r10 ∈ E.R) (prnd : E.Piece (E.val .r9) 16)
    (hlen : 82 + (E.val .r8).toNat + (E.val .r6).toNat < 2 ^ 32) (hR : E.Out (E.val .r10)) :
    RelCT isa (fun a b => E.C a ∧ E.C b) (Impl.SlhDsa.Arm.Sha2.hashR Spec.SlhDsa.sha2_128s) fun _ _ => True := by
  unfold Impl.SlhDsa.Arm.Sha2.hashR
  have e : ([(.scr oKp, 64), (.reg .r9, Spec.SlhDsa.sha2_128s.n)] : List (Arg × Nat)) =
      ([(.scr oKp, 64, E.S + BitVec.ofNat 32 oKp), (.reg .r9, 16, E.val .r9)] : List (Arg × Nat × BitVec 32)).map
        fun q => (q.1, q.2.1) := rfl
  rw [e]
  have hq : ∀ q ∈ ([(.scr oKp, 64, E.S + BitVec.ofNat 32 oKp), (.reg .r9, 16, E.val .r9)] :
      List (Arg × Nat × BitVec 32)), E.PieceA q := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨trivial, fun _ hc' => E.argScr hc' _, E.piece_scr (by show oKp + 64 ≤ oHs; decide)⟩
    · exact ⟨show Reg.r9 ∉ callRegs by decide, fun _ hc' => E.argReg hc' r9, prnd⟩
  have henc : encodable (BitVec.ofNat 32 (((([(.scr oKp, 64, E.S + BitVec.ofNat 32 oKp), (.reg .r9, 16, E.val .r9)] :
      List (Arg × Nat × BitVec 32)).map (·.2.1)).sum) + 2)) = true := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; decide
  have hl : (([(.scr oKp, 64, E.S + BitVec.ofNat 32 oKp), (.reg .r9, 16, E.val .r9)] :
      List (Arg × Nat × BitVec 32)).map (·.2.1)).sum + 2 + (E.val .r8).toNat + (E.val .r6).toNat < 2 ^ 32 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega_using [hlen]
  have hO := E.out_scr (o := oIh) (by decide) (by decide)
  have hM' : ∀ t, E.C t → WP isa (Impl.SlhDsa.Arm.Sha2.hashM
      (([(.scr oKp, 64, E.S + BitVec.ofNat 32 oKp), (.reg .r9, 16, E.val .r9)] : List (Arg × Nat × BitVec 32)).map
        fun q => (q.1, q.2.1)) (.scr oIh)) t E.C := fun _ hc =>
    E.hashM_ok hM hq henc hl (dst := .scr oIh) trivial (fun _ hc' => E.argScr hc' _) hO hc fun _ c _ _ => c
  refine relSeq (E.padKey_ct (.inl rfl)) (fun _ h => E.padKey_c Sha2Hash.pad_ipad h)
    (fun _ h => E.padKey_c Sha2Hash.pad_ipad h) ?_
  refine relSeq (E.hashM_ct hM hq henc hl (dst := .scr oIh) trivial (fun _ hc' => E.argScr hc' _) hO) hM' hM' ?_
  refine relSeq (E.padKey_ct (.inr rfl)) (fun _ h => E.padKey_c Sha2Hash.pad_opad h)
    (fun _ h => E.padKey_c Sha2Hash.pad_opad h) ?_
  refine relSeq E.init_ct (fun _ h => E.init_hs h) (fun _ h => E.init_hs h) ?_
  have pK : E.Piece (E.S + BitVec.ofNat 32 oKp) 64 := E.piece_scr (by decide)
  have pI : E.Piece (E.S + BitVec.ofNat 32 oIh) 32 := E.piece_scr (by decide)
  have u₁ := fun {t : State} (h : E.HS 0 t) => E.upd_hs (cnt := .imm 0) (src := .scr oKp) (len := .imm 64) trivial
    trivial trivial (fun _ _ => rfl) (fun _ hc' => E.argScr hc' _) (fun _ _ => rfl) pK (by decide) h
  refine relSeq (E.hs_c (E.upd_ct (cnt := .imm 0) (src := .scr oKp) (len := .imm 64) trivial trivial trivial
    (fun _ _ => rfl) (fun _ hc' => E.argScr hc' _) (fun _ _ => rfl) pK)) (fun _ h => u₁ h) (fun _ h => u₁ h) ?_
  have u₂ := fun {t : State} (h : E.HS (0 + 64) t) => E.upd_hs (cnt := .imm 64) (src := .scr oIh) (len := .imm 32)
    trivial trivial trivial (fun _ _ => rfl) (fun _ hc' => E.argScr hc' _) (fun _ _ => rfl) pI (by decide) h
  refine relSeq (E.hs_c (E.upd_ct (cnt := .imm 64) (src := .scr oIh) (len := .imm 32) trivial trivial trivial
    (fun _ _ => rfl) (fun _ hc' => E.argScr hc' _) (fun _ _ => rfl) pI)) (fun _ h => u₂ h) (fun _ h => u₂ h) ?_
  exact E.hs_c (E.fin_ct (cnt := .imm 96) (dst := .reg .r10) trivial (show Reg.r10 ∉ callRegs by decide)
    (fun _ _ => rfl) (fun _ hc' => E.argReg hc' r10) hR)

/-- MGF1's seed, in two runs. -/
theorem mgf_ct (r10 : .r10 ∈ E.R) :
    RelCT isa (fun a b => E.C a ∧ E.C b) (.block (Impl.SlhDsa.Arm.Sha2.mgfPrep Spec.SlhDsa.sha2_128s .r10))
      fun _ _ => True :=
  taintR [.r4, .r10] (fun x y h r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [E.r4 h.1, E.r4 h.2]
    · rw [E.cst h.1 _ r10, E.cst h.2 _ r10]) ck_mgf

/-- `hashD` of SLH-DSA-SHA2-128s, with `R` at `r10`, in two runs. -/
theorem hashD_ct (hM : E.MsgRegs) (r10 : .r10 ∈ E.R) (pR : E.Piece (E.val .r10) 16)
    (xR : E.Ext ⟨State.addr (E.val .r10), 16⟩) (hlen : 50 + (E.val .r8).toNat + (E.val .r6).toNat < 2 ^ 32)
    (hDf : E.Free ⟨at' E.S Layout.oDigest, 32⟩) :
    RelCT isa (fun a b => E.C a ∧ E.C b) (Impl.SlhDsa.Arm.Sha2.hashD Spec.SlhDsa.sha2_128s .r10) fun _ _ => True := by
  unfold Impl.SlhDsa.Arm.Sha2.hashD
  have e : ([(.reg .r10, Spec.SlhDsa.sha2_128s.n), (.scr Layout.oPkSeed, Spec.SlhDsa.sha2_128s.n),
      (.scr Layout.oPkRoot, Spec.SlhDsa.sha2_128s.n)] : List (Arg × Nat)) =
      ([(.reg .r10, 16, E.val .r10), (.scr Layout.oPkSeed, 16, E.S + BitVec.ofNat 32 Layout.oPkSeed),
        (.scr Layout.oPkRoot, 16, E.S + BitVec.ofNat 32 Layout.oPkRoot)] : List (Arg × Nat × BitVec 32)).map
        fun q => (q.1, q.2.1) := rfl
  rw [e]
  have hq : ∀ q ∈ ([(.reg .r10, 16, E.val .r10), (.scr Layout.oPkSeed, 16, E.S + BitVec.ofNat 32 Layout.oPkSeed),
      (.scr Layout.oPkRoot, 16, E.S + BitVec.ofNat 32 Layout.oPkRoot)] : List (Arg × Nat × BitVec 32)), E.PieceA q :=
    fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨show Reg.r10 ∉ callRegs by decide, fun _ hc' => E.argReg hc' r10, pR⟩
      · exact ⟨trivial, fun _ hc' => E.argScr hc' _, E.piece_scr (by show Layout.oPkSeed + 16 ≤ oHs; decide)⟩
      · exact ⟨trivial, fun _ hc' => E.argScr hc' _, E.piece_scr (by show Layout.oPkRoot + 16 ≤ oHs; decide)⟩
  have henc : encodable (BitVec.ofNat 32 (((([(.reg .r10, 16, E.val .r10),
      (.scr Layout.oPkSeed, 16, E.S + BitVec.ofNat 32 Layout.oPkSeed),
      (.scr Layout.oPkRoot, 16, E.S + BitVec.ofNat 32 Layout.oPkRoot)] : List (Arg × Nat × BitVec 32)).map
        (·.2.1)).sum) + 2)) = true := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; decide
  have hl : (([(.reg .r10, 16, E.val .r10), (.scr Layout.oPkSeed, 16, E.S + BitVec.ofNat 32 Layout.oPkSeed),
      (.scr Layout.oPkRoot, 16, E.S + BitVec.ofNat 32 Layout.oPkRoot)] : List (Arg × Nat × BitVec 32)).map
        (·.2.1)).sum + 2 + (E.val .r8).toNat + (E.val .r6).toNat < 2 ^ 32 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega_using [hlen]
  have hO := E.out_scr (o := oMb + 2 * Spec.SlhDsa.sha2_128s.n) (by decide) (by decide)
  have hM' : ∀ t, E.C t → WP isa (Impl.SlhDsa.Arm.Sha2.hashM
      (([(.reg .r10, 16, E.val .r10), (.scr Layout.oPkSeed, 16, E.S + BitVec.ofNat 32 Layout.oPkSeed),
        (.scr Layout.oPkRoot, 16, E.S + BitVec.ofNat 32 Layout.oPkRoot)] : List (Arg × Nat × BitVec 32)).map
        fun q => (q.1, q.2.1)) (.scr (oMb + 2 * Spec.SlhDsa.sha2_128s.n))) t E.C := fun _ hc =>
    E.hashM_ok hM hq henc hl (dst := .scr (oMb + 2 * Spec.SlhDsa.sha2_128s.n)) trivial (fun _ hc' => E.argScr hc' _) hO hc
      fun _ c _ _ => c
  refine relSeq (E.hashM_ct hM hq henc hl (dst := .scr (oMb + 2 * Spec.SlhDsa.sha2_128s.n)) trivial
    (fun _ hc' => E.argScr hc' _) hO) hM' hM' ?_
  have mg : ∀ t, E.C t → WP isa (.block (Impl.SlhDsa.Arm.Sha2.mgfPrep Spec.SlhDsa.sha2_128s .r10)) t E.C :=
    fun _ hc => E.mgf_ok rfl r10 (by decide) (by decide) pR xR hc fun _ c _ _ => c
  refine relSeq (E.mgf_ct r10) mg mg ?_
  refine relSeq E.init_ct (fun _ h => E.init_hs h) (fun _ h => E.init_hs h) ?_
  have pB : E.Piece (E.S + BitVec.ofNat 32 oMb) 68 := E.piece_scr (by decide)
  have u₁ := fun {t : State} (h : E.HS 0 t) => E.upd_hs (cnt := .imm 0) (src := .scr oMb)
    (len := .imm (2 * Spec.SlhDsa.sha2_128s.n + 36)) trivial trivial trivial (fun _ _ => rfl)
    (fun _ hc' => E.argScr hc' _) (fun _ _ => rfl) pB (by decide) h
  refine relSeq (E.hs_c (E.upd_ct (cnt := .imm 0) (src := .scr oMb) (len := .imm (2 * Spec.SlhDsa.sha2_128s.n + 36))
    trivial trivial trivial (fun _ _ => rfl) (fun _ hc' => E.argScr hc' _) (fun _ _ => rfl) pB))
    (fun _ h => u₁ h) (fun _ h => u₁ h) ?_
  exact E.hs_c (E.fin_ct (cnt := .imm (2 * Spec.SlhDsa.sha2_128s.n + 36)) (dst := .scr Layout.oDigest) trivial trivial
    (fun _ _ => rfl) (fun _ hc' => E.argScr hc' _) (E.out_digest hDf))

end HEnv

end VG.Proof.SlhDsa.Arm.Sha2Hash
