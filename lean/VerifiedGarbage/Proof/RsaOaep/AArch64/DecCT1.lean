module

public import VerifiedGarbage.Proof.RsaOaep.AArch64.DecEntry
public import VerifiedGarbage.Proof.RsaOaep.AArch64.DecCorrect
import VerifiedGarbage.Proof.RsaOaep.AArch64.LabelT
import VerifiedGarbage.Proof.RsaOaep.AArch64.Mgf
import VerifiedGarbage.Proof.RsaPkcs1Enc.AArch64.EncVerified
import VerifiedGarbage.Proof.RsaPkcs1Enc.AArch64.EncCorrect
import VerifiedGarbage.Proof.Mgf1.Bytes
import VerifiedGarbage.Proof.Framework.AArch64.RelCT
import VerifiedGarbage.Proof.Framework.AArch64.Syms
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.OmegaLit
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.RsaOaep.AArch64.DecEntry
meta import VerifiedGarbage.Proof.RsaOaep.AArch64.DecCorrect
meta import VerifiedGarbage.Proof.RsaOaep.AArch64.LabelT
meta import VerifiedGarbage.Proof.RsaOaep.AArch64.Mgf
meta import VerifiedGarbage.Proof.RsaPkcs1Enc.AArch64.EncVerified
meta import VerifiedGarbage.Proof.RsaPkcs1Enc.AArch64.EncCorrect
meta import VerifiedGarbage.Proof.Mgf1.Bytes
meta import VerifiedGarbage.Proof.Framework.AArch64.RelCT
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.OmegaLit
meta import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.HashTable.AArch64
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.AArch64.Syms
meta import VerifiedGarbage.Proof.HashTable.AArch64

/-! ### `RsaOaep.AArch64.DecCTBase`, which only this module used -/

section

/-!
# RSAES-OAEP decryption on AArch64: two runs

As for RSAES-PKCS1-v1_5 (`Proof/RsaPkcs1Enc/AArch64/DecCTBase.lean`): two
runs whose public data agree (the pointers and lengths, `n` and `e`) have
the same layout, so between the frames' pushes and pops they are related by
`Two`: both satisfy what correctness says of that point (`Φ`), with the same
layout, whatever their secrets, and what the contract says of MGF1's table,
one of `ts` (`TabAgree`), which holds at every point as no code changes the
addresses of the functions.

Inside the decoding, two runs in a layout are related by `PW`: each is `In`
the frames (`Ctx`, the pieces' `Rep` with our arguments in their slots) and
satisfies `X`, which fixes the registers the next piece's addresses and
arguments depend on as functions of the layout. A block is checked by the
taint analysis from those registers; one that dereferences a pointer it
loads is split there (`pw_seq`), the registers its second part
dereferences fixed by its first part.
-/

@[expose] public section

namespace VG.Proof.RsaOaep.AArch64.Dec

open VG VG.AArch64 VG.Impl.RsaOaep.AArch64
open VG.Proof.HashTable.AArch64 (TabAgree)

/-- `n` and `e` agree in the two runs' memories, and what else the contract
lets the function leak. -/
def LeakEq (L : DLay) (m₁ m₂ : Mem) : Prop :=
  Spec.Rsa.bytesAt m₁ L.n L.k.toNat = Spec.Rsa.bytesAt m₂ L.n L.k.toNat ∧
    Spec.Rsa.bytesAt m₁ L.e L.el.toNat = Spec.Rsa.bytesAt m₂ L.e L.el.toNat ∧ L.lk m₁ = L.lk m₂

/-- The layout of two runs, and what each has on entry. -/
structure Env where
  L : DLay
  g₁ : Reg → BitVec 64
  g₂ : Reg → BitVec 64
  v₁ : VReg → BitVec 128
  v₂ : VReg → BitVec 128
  m₁ : Mem
  m₂ : Mem

/-- What correctness says of a point of the code. -/
abbrev Inv := DLay → (Reg → BitVec 64) → (VReg → BitVec 128) → Mem → State → Prop

/-- Two runs in the layout of `e`, each satisfying `Φ`, with the label's hash
function's table and MGF1's each one of `ts`. -/
def TwoE (S : Nat) (ts : List FnTable) (Φ : Inv) (e : Env) (a b : State) : Prop :=
  e.L.Ok ∧ e.L.P = S + 1 ∧ (LeakEq e.L e.m₁ e.m₂ ∧ TabAgree ts e.L.tabL e.m₁ e.m₂ a b ∧
    TabAgree ts e.L.tab e.m₁ e.m₂ a b) ∧ Φ e.L e.g₁ e.v₁ e.m₁ a ∧ Φ e.L e.g₂ e.v₂ e.m₂ b

/-- Two runs with the same layout, each satisfying `Φ`. -/
def Two (S : Nat) (ts : List FnTable) (Φ : Inv) (a b : State) : Prop := ∃ e : Env, TwoE S ts Φ e a b

/-- A piece of code, from two runs each satisfying `Φ`: constant time for a
fixed layout, and establishing `Ψ` by correctness. -/
theorem two_wp {S : Nat} {ts : List FnTable} {c : Prog isa} {Φ Ψ : Inv}
    (hct : ∀ e, RelCT isa (TwoE S ts Φ e) c fun _ _ => True)
    (hw : ∀ (L : DLay) g vv m₀ (t : State), L.Ok → L.P = S + 1 → Φ L g vv m₀ t → WP isa c t (Ψ L g vv m₀)) :
    RelCT isa (Two S ts Φ) c (Two S ts Ψ) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨e, hp⟩ e₁ e₂
  obtain ⟨ht, -⟩ := hct e _ _ _ _ _ _ hp e₁ e₂
  obtain ⟨hL, hP, hk, f₁, f₂⟩ := hp
  obtain ⟨_, u₁, x₁, y₁⟩ := hw _ _ _ _ s₁ hL hP f₁
  obtain ⟨_, u₂, x₂, y₂⟩ := hw _ _ _ _ s₂ hL hP f₂
  obtain ⟨-, rfl⟩ := Exec.det e₁ x₁
  obtain ⟨-, rfl⟩ := Exec.det e₂ x₂
  exact ⟨ht, e, hL, hP, ⟨hk.1, hk.2.1.congr (Exec.syms e₁) (Exec.syms e₂),
    hk.2.2.congr (Exec.syms e₁) (Exec.syms e₂)⟩, y₁, y₂⟩

/-- `Φ`, with `T` the table of the label's hash function and the addresses
of the functions of `ts` apart. -/
def WithL (ts : List FnTable) (T : FnTable) (Φ : Inv) : Inv := fun L g vv m₀ t =>
  Φ L g vv m₀ t ∧ Abi.tableHeld 64 m₀ L.tabL (T.words isa t) ∧
    (Proof.HashTable.AArch64.tabFns ts).Pairwise fun f g => f ≠ g → t.syms f ≠ t.syms g

/-- Two runs hold the same table of the label's hash function, one of `ts`. -/
theorem two_split {S : Nat} {ts : List FnTable} {c : Prog isa} {Φ : Inv} {Q : State → State → Prop}
    (h : ∀ T ∈ ts, RelCT isa (Two S ts (WithL ts T Φ)) c Q) : RelCT isa (Two S ts Φ) c Q := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨e, hL, hP, ⟨hk, ta, tb⟩, f₁, f₂⟩ e₁ e₂
  obtain ⟨⟨⟨T, hT, hh₁⟩, hd₁⟩, ⟨-, hd₂⟩, -, hiff⟩ := id ta
  exact h T hT _ _ _ _ _ _ ⟨e, hL, hP, ⟨hk, ta, tb⟩, ⟨f₁, hh₁, hd₁⟩, ⟨f₂, (hiff T hT).mp hh₁, hd₂⟩⟩ e₁ e₂

/-- `WithL`, after code that keeps the addresses of the functions. -/
theorem WithL.of {ts : List FnTable} {T : FnTable} {Φ Ψ : Inv} {L : DLay} {g : Reg → BitVec 64}
    {vv : VReg → BitVec 128} {m₀ : Mem} {t u : State} (h : WithL ts T Φ L g vv m₀ t) (hs : u.syms = t.syms)
    (hΨ : Ψ L g vv m₀ u) : WithL ts T Ψ L g vv m₀ u := by
  refine ⟨hΨ, ?_, ?_⟩
  · rw [Proof.HashTable.AArch64.words_congr hs]; exact h.2.1
  · rw [hs]; exact h.2.2

/-- Code checked by the taint analysis from the registers `rs`, which `Φ`
fixes as functions of the layout, with `sp`. -/
theorem two {S : Nat} {ts : List FnTable} {c : Prog isa} {Φ Ψ : Inv} (rs : List Reg) {hc : VG.Taint.Hint VG.AArch64.Taint.T}
    (h : (taint.check (Taint.ofRegs rs) c hc).isSome = true)
    (hag : ∀ (L : DLay) g₁ g₂ v₁ v₂ m₁ m₂ (a b : State), L.Ok → Φ L g₁ v₁ m₁ a → Φ L g₂ v₂ m₂ b →
      a.sp = b.sp ∧ ∀ r ∈ rs, a.gpr r = b.gpr r)
    (hw : ∀ (L : DLay) g vv m₀ (t : State), L.Ok → L.P = S + 1 → Φ L g vv m₀ t → WP isa c t (Ψ L g vv m₀)) :
    RelCT isa (Two S ts Φ) c (Two S ts Ψ) :=
  two_wp (fun _ => RelCT.taint (A := taint) (Taint.ofRegs rs) (fun _ _ ⟨hL, _, _, f₁, f₂⟩ => by
    obtain ⟨hsp, hr⟩ := hag _ _ _ _ _ _ _ _ _ hL f₁ f₂
    exact ⟨hsp, fun r hr' => hr r (Taint.mem_ofRegs.mp hr')⟩) h) hw

/-! ## Inside the frames -/

/-- `Ctx`, the pieces' `Rep` with our arguments in their slots, and `X` of
the frame's words and the state. -/
def In (L : DLay) (g : Reg → BitVec 64) (vv : VReg → BitVec 128) (m₀ : Mem)
    (X : (Nat → BitVec 64) → State → Prop) (t : State) : Prop :=
  Ctx L g vv m₀ t ∧ ∃ V W, Rep t.mem L.Q L.scr V W ∧ Slots L W ∧ X W t

/-- Two runs in the layout of `e`, each `In` the frames with `X`. -/
def PW (S : Nat) (e : Env) (X : (Nat → BitVec 64) → State → Prop) (a b : State) : Prop :=
  e.L.Ok ∧ e.L.P = S + 1 ∧ In e.L e.g₁ e.v₁ e.m₁ X a ∧ In e.L e.g₂ e.v₂ e.m₂ X b

/-- What a piece establishes, by correctness. -/
abbrev PWStep (S : Nat) (e : Env) (c : Prog isa) (X X' : (Nat → BitVec 64) → State → Prop) : Prop :=
  ∀ g vv m₀ (t : State) V W, e.L.Ok → e.L.P = S + 1 → Ctx e.L g vv m₀ t → Rep t.mem e.L.Q e.L.scr V W →
    Slots e.L W → X W t → WP isa c t (In e.L g vv m₀ X')

theorem pw_wp {S : Nat} {e : Env} {c : Prog isa} {X X' : (Nat → BitVec 64) → State → Prop}
    (hct : RelCT isa (PW S e X) c fun _ _ => True) (hw : PWStep S e c X X') :
    RelCT isa (PW S e X) c (PW S e X') := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨ht, -⟩ := hct _ _ _ _ _ _ hp e₁ e₂
  obtain ⟨hL, hP, ⟨c₁, V₁, W₁, R₁, S₁, x₁⟩, ⟨c₂, V₂, W₂, R₂, S₂, x₂⟩⟩ := hp
  obtain ⟨_, u₁, y₁, z₁⟩ := hw _ _ _ s₁ _ _ hL hP c₁ R₁ S₁ x₁
  obtain ⟨_, u₂, y₂, z₂⟩ := hw _ _ _ s₂ _ _ hL hP c₂ R₂ S₂ x₂
  obtain ⟨-, rfl⟩ := Exec.det e₁ y₁
  obtain ⟨-, rfl⟩ := Exec.det e₂ y₂
  exact ⟨ht, hL, hP, z₁, z₂⟩

theorem pw_sp {S : Nat} {e : Env} {X : (Nat → BitVec 64) → State → Prop} {a b : State} (h : PW S e X a b) :
    a.sp = b.sp :=
  h.2.2.1.1.sp.trans h.2.2.2.1.sp.symm

/-- Code whose second part `c₂` dereferences the registers `rs`, which its
first part `c₁` sets to `pin` in both runs. -/
theorem pw_seq_tr {S : Nat} {e : Env} {c₁ c₂ : Prog isa} {X : (Nat → BitVec 64) → State → Prop}
    (rs : List Reg) (pin : Reg → BitVec 64) {h₁ h₂ : VG.Taint.Hint VG.AArch64.Taint.T}
    (t₁ : (taint.check (Taint.ofRegs []) c₁ h₁).isSome = true)
    (t₂ : (taint.check (Taint.ofRegs rs) c₂ h₂).isSome = true)
    (hA : ∀ g vv m₀ (t : State) V W, e.L.Ok → e.L.P = S + 1 → Ctx e.L g vv m₀ t → Rep t.mem e.L.Q e.L.scr V W →
      Slots e.L W → X W t → WP isa c₁ t fun u => u.sp = t.sp ∧ ∀ r ∈ rs, u.gpr r = pin r) :
    RelCT isa (PW S e X) (.seq c₁ c₂) fun _ _ => True := by
  have h1 : RelCT isa (PW S e X) c₁ fun a b => a.sp = b.sp ∧ ∀ r ∈ rs, a.gpr r = b.gpr r := by
    have hw := (RelCT.taint (A := taint) (P := PW S e X) (Taint.ofRegs []) (fun _ _ hp =>
      ⟨pw_sp hp, fun r hr => absurd (Taint.mem_ofRegs.mp hr) List.not_mem_nil⟩) t₁).wpDep
      (F := fun (s u : State) => u.sp = s.sp ∧ ∀ r ∈ rs, u.gpr r = pin r) fun s₁ s₂ hp => by
        obtain ⟨hL, hP, ⟨c₁, V₁, W₁, R₁, S₁, x₁⟩, ⟨c₂, V₂, W₂, R₂, S₂, x₂⟩⟩ := hp
        exact ⟨hA _ _ _ _ _ _ hL hP c₁ R₁ S₁ x₁, hA _ _ _ _ _ _ hL hP c₂ R₂ S₂ x₂⟩
    refine hw.mono (fun _ _ h => h) fun a b ⟨_, σ₁, σ₂, hσ, ⟨sa, ra⟩, ⟨sb, rb⟩⟩ =>
      ⟨by rw [sa, sb]; exact pw_sp hσ, fun r hr => (ra r hr).trans (rb r hr).symm⟩
  have h2 : RelCT isa (fun a b => a.sp = b.sp ∧ ∀ r ∈ rs, a.gpr r = b.gpr r) c₂ fun _ _ => True :=
    RelCT.taint (A := taint) (Taint.ofRegs rs) (fun _ _ ⟨hs, hr⟩ =>
      ⟨hs, fun r h => hr r (Taint.mem_ofRegs.mp h)⟩) t₂
  exact h1.seq h2

/-- `pw_seq_tr`, with what the whole establishes by correctness. -/
theorem pw_seq {S : Nat} {e : Env} {c₁ c₂ : Prog isa} {X X' : (Nat → BitVec 64) → State → Prop}
    (rs : List Reg) (pin : Reg → BitVec 64) {h₁ h₂ : VG.Taint.Hint VG.AArch64.Taint.T}
    (t₁ : (taint.check (Taint.ofRegs []) c₁ h₁).isSome = true)
    (t₂ : (taint.check (Taint.ofRegs rs) c₂ h₂).isSome = true)
    (hA : ∀ g vv m₀ (t : State) V W, e.L.Ok → e.L.P = S + 1 → Ctx e.L g vv m₀ t → Rep t.mem e.L.Q e.L.scr V W →
      Slots e.L W → X W t → WP isa c₁ t fun u => u.sp = t.sp ∧ ∀ r ∈ rs, u.gpr r = pin r)
    (hw : PWStep S e (.seq c₁ c₂) X X') :
    RelCT isa (PW S e X) (.seq c₁ c₂) (PW S e X') :=
  pw_wp (pw_seq_tr rs pin t₁ t₂ hA) hw

/-- `In`, from a piece's `Lay`, `Step` and `Rep`. -/
theorem In.of_step {L : DLay} {g : Reg → BitVec 64} {vv : VReg → BitVec 128} {m₀ : Mem} {t u : State}
    (hL : L.Ok) (hP : 16 ≤ L.P) (hc : Ctx L g vv m₀ t) {ws : List Region} (S : Step L.Q L.scr ws t u)
    (hws : ∀ r ∈ ws, r = L.OUT ∨ r = L.ML) {V : Nat → Byte} {W : Nat → BitVec 64} (R : Rep u.mem L.Q L.scr V W)
    (hS : Slots L W) {X : (Nat → BitVec 64) → State → Prop} (hx : X W u) : In L g vv m₀ X u :=
  ⟨hc.step hL hP S hws, V, W, R, hS, hx⟩

theorem nil_ws {L : DLay} : ∀ r ∈ ([] : List Region), r = L.OUT ∨ r = L.ML :=
  fun _ h => absurd h List.not_mem_nil

end VG.Proof.RsaOaep.AArch64.Dec

end

end

/-!
# RSAES-OAEP decryption on AArch64: constant time, to the decoding

The prologue and the private-key operation's arguments (`head_ct`), from two
entry states whose public data agree; the private-key operation
(`priv_ct`); the address of the table of the label's hash function to its
slot (`tabSlot_ct`) and its digest length to its own (`lenSlot_ct`), which
both runs take as that of the same table (`WithL`); the private-key operation's result to its
slot and the check of `k` (`resK_ct`); and the failure for a short `k`
(`decFail_tr`).
-/

@[expose] public section

namespace VG.Proof.RsaOaep.AArch64.Dec

open VG VG.AArch64 VG.Impl.RsaOaep.AArch64
open VG.Proof.RsaPkcs1Enc.AArch64 (PrivImpl privK)
open VG.Proof.RsaPkcs1Enc.AArch64.Enc (gpr_ce stackArg_ce leak_split bytesAt_length)
open VG.Proof.Mgf1 (ifp ifn)
open VG.Proof.HashTable.AArch64 (tables tableOf Coh tabOK_of held_tableOf)
open VG.Proof.Pbkdf2.Md.AArch64 (MdHash)

/-! ## The private-key operation -/

/-- After the call. -/
abbrev CalledI : Inv := fun L g vv m₀ t => ∃ W, Called L g vv m₀ W t ∧ Slots L W

/-! ## The table of the label's hash function -/

/-- After the private-key operation, with the address of the table of the
label's hash function in its slot. -/
abbrev SlotI : Inv := fun L g vv m₀ t => In L g vv m₀ (fun W _ => W 32 = L.tabL) t

/-- And its digest length `D` in its own slot. -/
abbrev LenI (D : Nat) : Inv := fun L g vv m₀ t =>
  In L g vv m₀ (fun W _ => W 32 = L.tabL ∧ W 11 = BitVec.ofNat 64 D) t

section
variable {vs : List MdHash} (hc : Coh vs) {w₁ : MdHash} (hw₁ : w₁ ∈ vs)

include hc hw₁ in
theorem tabSlot_ct {S : Nat} (hS : 15 ≤ S) :
    RelCT isa (Two S (tables vs) (WithL (tables vs) (tableOf w₁) CalledI)) (.block (tabSlot 15))
      (Two S (tables vs) (WithL (tables vs) (tableOf w₁) SlotI)) :=
  two [] (by taint_decide)
    (fun _ _ _ _ _ _ _ _ _ _ ⟨⟨_, f₁, _⟩, _⟩ ⟨⟨_, f₂, _⟩, _⟩ =>
      ⟨f₁.ctx.sp.trans f₂.ctx.sp.symm, fun _ h => absurd h List.not_mem_nil⟩)
    fun L g vv m₀ t hL hP h => by
      obtain ⟨⟨W, hcl, hSl⟩, hh, hd⟩ := h
      have hP16 : 16 ≤ L.P := by omega_arith
      obtain ⟨hmL, -, hDL⟩ := held_tableOf hh
      have TL := hcl.ctx.tabL hL hP16 (tabOK_of hc hd hw₁) hmL hDL
      exact WP.mono (Table.wp_sy (tabSlot_ok (by decide) (hcl.ctx.lay hL hP16 hcl.rep hSl.scr) hcl.rep TL))
        fun u ⟨⟨_, Su, Ru, _⟩, sy⟩ => WithL.of (Φ := CalledI) (Ψ := SlotI) ⟨⟨W, hcl, hSl⟩, hh, hd⟩ sy
          (In.of_step hL hP16 hcl.ctx Su nil_ws Ru (hSl.of fun j _ h2 _ => by simp only [upd]; rw [ifn (by omega_arith)])
            (X := fun W _ => W 32 = L.tabL) (by simp [upd]))

include hc hw₁ in
theorem lenSlot_ct {S : Nat} (hS : 15 ≤ S) :
    RelCT isa (Two S (tables vs) (WithL (tables vs) (tableOf w₁) SlotI)) (.block lenSlot)
      (Two S (tables vs) (WithL (tables vs) (tableOf w₁) (LenI w₁.H.D))) := by
  refine two_wp (fun e => ?_) fun L g vv m₀ t hL hP h => ?_
  · show RelCT isa _ (.block ([.ldrSp .x16 sTab] ++ [.ldr .x .x16 .x16 48, .addSp .x9 0, .str .x .x16 .x9 sH])) _
    refine (RelCT.block_append (pw_seq_tr (X := fun W _ => W 32 = e.L.tabL) [.x16] (fun _ => e.L.tabL)
      (by taint_decide) (by taint_decide) fun g vv m₀ t V W hL hP hc R hS h32 => ?_)).mono
      (fun _ _ ⟨hL, hP, _, f₁, f₂⟩ => ⟨hL, hP, f₁.1, f₂.1⟩) fun _ _ h => h
    have Ly := hc.lay hL (by omega_arith) R hS.scr
    have h256 : InRegions (t.rd ++ t.wr) (e.L.Q + BitVec.ofNat 64 256) 8 := Ly.ld (d := 256) (by decide)
    have r32 := R.rd8 (d := 256) (k := 32) rfl (by decide) h32
    oaep_run [sTab, h256, Ly.sp, r32]
    and_intros <;> first | trivial | rfl | (intro r hr; rw [List.mem_singleton.mp hr]; rfl)
  · obtain ⟨⟨hcx, V, W, R, hSl, h32⟩, hh, hd⟩ := h
    have hP16 : 16 ≤ L.P := by omega_arith
    obtain ⟨hmL, -, hDL⟩ := held_tableOf hh
    have TL := hcx.tabL hL hP16 (tabOK_of hc hd hw₁) hmL hDL
    exact WP.mono (Table.wp_sy (lenSlot_ok (hcx.lay hL hP16 R hSl.scr) R h32 TL.rdD (TL.mem _ (Frame.refl _ _)).2.1))
      fun u ⟨⟨_, Su, Ru, _⟩, sy⟩ => WithL.of (Φ := SlotI) (Ψ := LenI w₁.H.D) ⟨⟨hcx, V, W, R, hSl, h32⟩, hh, hd⟩ sy
        (In.of_step hL hP16 hcx Su nil_ws Ru (hSl.of fun j _ h2 _ => by simp only [upd]; rw [ifn (by omega_arith)])
          (X := fun W _ => W 32 = L.tabL ∧ W 11 = BitVec.ofNat 64 w₁.H.D)
          ⟨by simp only [upd]; rw [ifn (by decide)]; exact h32, by simp [upd]; rfl⟩)

end

/-! ## The result and the check of `k` -/

/-- After the check of `k`: `x11` all ones iff `k < 2 hLen + 2`. -/
abbrev KReady (D : Nat) : Inv := fun L g vv m₀ t =>
  In L g vv m₀ (fun W t => (W 32 = L.tabL ∧ W 11 = BitVec.ofNat 64 D) ∧
    t.gpr .x11 = if 2 * D + 2 ≤ L.k.toNat then 0 else BitVec.allOnes 64) t

theorem resK_ct {D : Nat} (hD : D ≤ 64) {S : Nat} (hS : 15 ≤ S) (ts : List FnTable) (T : FnTable) :
    RelCT isa (Two S ts (WithL ts T (LenI D)))
      (.block (([.logic .orr .w .x0 .x0 .x0, .addSp .x9 0, .str .x .x0 .x9 sR] : List Instr) ++ chkK))
      (Two S ts (WithL ts T (KReady D))) :=
  two [] (by taint_decide)
    (fun _ _ _ _ _ _ _ _ _ _ ⟨⟨c₁, _⟩, _⟩ ⟨⟨c₂, _⟩, _⟩ => ⟨c₁.sp.trans c₂.sp.symm, fun _ h => absurd h List.not_mem_nil⟩)
    fun L g vv m₀ t hL hP h => by
      obtain ⟨⟨hcx, V, W, R, hS, h32, h11⟩, _⟩ := id h
      have hP16 : 16 ≤ L.P := by omega_arith
      have hk3 : W 21 = BitVec.ofNat 64 L.k.toNat := by rw [hS.k, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact WP.mono (Table.wp_sy (resK_ok (hcx.lay hL hP16 R hS.scr) R h11 hk3 hL.k1024 (by omega_arith)))
        fun u ⟨⟨_, S4, R4, x11⟩, sy⟩ => WithL.of h sy (In.of_step hL hP16 hcx S4 nil_ws R4
          (hS.of fun j _ _ h3 => by simp only [upd]; rw [ifn (by omega_arith)])
          ⟨⟨by simp only [upd]; rw [ifn (by decide)]; exact h32,
            by simp only [upd]; rw [ifn (by decide)]; exact h11⟩, x11⟩)

/-! ## A short `k` -/

theorem zeroHead_ok {L : DLay} {g : Reg → BitVec 64} {vv : VReg → BitVec 128} {m₀ : Mem} {t : State}
    (hL : L.Ok) (hP : 16 ≤ L.P) (hc : Ctx L g vv m₀ t) {V : Nat → Byte} {W : Nat → BitVec 64}
    (R : Rep t.mem L.Q L.scr V W) (hS : Slots L W) :
    WP isa (.block [.ldrSp .x11 sOut, .ldrSp .x12 sK, .movz .x .x13 0 0]) t fun u => u.sp = t.sp ∧
      u.gpr .x11 = L.out ∧ u.gpr .x12 = L.k ∧ u.gpr .x13 = 0 := by
  have Ly := hc.lay hL hP R hS.scr
  have h152 : InRegions (t.rd ++ t.wr) (L.Q + BitVec.ofNat 64 152) 8 := Ly.ld (d := 152) (by decide)
  have h168 : InRegions (t.rd ++ t.wr) (L.Q + BitVec.ofNat 64 168) 8 := Ly.ld (d := 168) (by decide)
  have ro := R.rd8 (d := 152) (k := 19) rfl (by decide) hS.out
  have rk := R.rd8 (d := 168) (k := 21) rfl (by decide) hS.k
  oaep_run [sOut, sK, h152, h168, Ly.sp, ro, rk]
  and_intros <;> first | trivial | rfl

theorem decFail_tr {S : Nat} (hS : 15 ≤ S) (e : Env) :
    RelCT isa (PW S e fun _ _ => True) decFail fun _ _ => True := by
  refine RelCT.seq (R := PW S e fun _ _ => True) (pw_seq (X' := fun _ _ => True) [.x11, .x12, .x13]
    (fun r => if r = .x11 then e.L.out else if r = .x12 then e.L.k else 0)
    (by taint_decide) (by taint_decide)
    (fun _ _ _ t _ _ hL hP hc R hS _ => WP.mono (zeroHead_ok hL (by omega_arith) hc R hS) fun u ⟨hs, x11, x12, x13⟩ =>
      ⟨hs, by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl | rfl) <;> simp [*]⟩)
    fun g vv m₀ t V W hL hP hc R hS _ => ?_) ?_
  · have hP16 : 16 ≤ e.L.P := by omega_arith
    have Ly := hc.lay hL hP16 R hS.scr
    have O := hc.outAt hL hP16 hS
    have hk : W 21 = BitVec.ofNat 64 e.L.k.toNat := by rw [hS.k, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact WP.mono (zeroOut_ok Ly R O.ho hk (by have := hL.k64; omega_arith) hL.k1024 O.hw O.hnw O.ha)
      fun u ⟨_, Su, Ru, _⟩ => In.of_step hL hP16 hc Su (fun r h => by simp at h; exact .inl h) Ru hS trivial
  · show RelCT isa _ (.block ([.ldrSp .x11 sMl] ++ (.str .x .x13 .x11 0 :: faultBit))) _
    refine RelCT.block_append (pw_seq_tr [.x11] (fun _ => e.L.ml) (by taint_decide) (by taint_decide)
      fun g vv m₀ t V W hL hP hc R hS _ => ?_)
    have Ly := hc.lay hL (by omega_arith) R hS.scr
    have h216 : InRegions (t.rd ++ t.wr) (e.L.Q + BitVec.ofNat 64 216) 8 := Ly.ld (d := 216) (by decide)
    have rml := R.rd8 (d := 216) (k := 27) rfl (by decide) hS.ml
    oaep_run [sMl, h216, Ly.sp, rml]
    and_intros <;> first | trivial | rfl | (intro r hr; rw [List.mem_singleton.mp hr]; rfl)

end VG.Proof.RsaOaep.AArch64.Dec
