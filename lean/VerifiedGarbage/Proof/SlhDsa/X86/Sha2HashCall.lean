module

public import VerifiedGarbage.Proof.MlKem.X86.Piece
public import VerifiedGarbage.Proof.Pbkdf2.Stream.X86.Hash
public import VerifiedGarbage.Impl.SlhDsa.X86.Sha2
public import VerifiedGarbage.Proof.Framework.X86.Wp
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Impl.SlhDsa.X86.Sha2
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
import VerifiedGarbage.Proof.Framework.X86.RegUpd
public import VerifiedGarbage.Proof.Framework.X86.SseTaint

-- separate module: the environment and the streaming calls, generic over the frame, for the hashes of both
-- `sign` and `verify` (`Sha2HashR`, `Sha2HashD`) and their top levels

/-!
# SLH-DSA (SHA2) on x86 (32-bit): the calls of SHA-256's streaming functions

Untrusted: everything here is checked by Lean. The hashes of the message
(`Impl/SlhDsa/X86/Sha2.lean`) run in the body of a leaf (`sign`'s or
`verify`'s), which `HEnv` describes, so that both can use them: the entry
state's facts (`Pre`) and public data (`Pub`), a context `C` that holds in
the body, where `ebx` is `scratch` and `esp` the body's, which register
moves keep and writes to `Free` regions (the hashes' working space among
them, and the 48 bytes below `esp`) keep too, and the words of the body's
arguments.

`init`, `update` and `finalize` (`Proof.Pbkdf2.Stream.X86`, any streaming
hash function `HashOK` verifies, with SHA-256's sizes), each with the block
that sets its arguments, are pieces (`init_piece`, `upd_piece`,
`fin_piece`): from the streaming state holding a message `P s₀` and a fact
`K` that the calls' writes keep, to the state holding `P s₀` followed by the
data (`update`), or the hash of `P s₀` in the output (`finalize`). The
arguments' blocks are moves (`Mv`), whose values are functions of the entry
state, public when `Pub` says so; then a block puts the working space in
`ebx` (`toHw`), and between it and `unHw` after the call, `C` holds of the
state with `ebx` back at `scratch`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Sha2Hash

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece)
open VG.Spec.Sha256 (bytesAt)
open VG.Impl.SlhDsa.X86.Sha2 (oHs oHw updBlk finBlk updRegs finRegs toHw unHw)
open VG.Proof.Pbkdf2.Stream.X86 (HashOK UpdArgs FinArgs InitArgs After upd6 fin5 upd_frame fin_frame init_frame
  upd_rel fin_rel init_rel)

/-- The bytes of `scratch` from `oHs` that the streaming functions use: the
state and the working space. -/
abbrev hashLen : Nat := 256

/-- See the module documentation. -/
structure HEnv where
  Pre : State → Prop
  Pub : State → State → Prop
  C : State → State → Prop
  Free : State → Region → Prop
  /-- `scratch`, `esp` in the body, and the body's arguments. -/
  S : State → BitVec 32
  E : State → BitVec 32
  A : State → Nat → BitVec 32
  ebx : ∀ {s₀ t}, Pre s₀ → C s₀ t → t.gpr .ebx = S s₀
  esp : ∀ {s₀ t}, Pre s₀ → C s₀ t → t.gpr .esp = E s₀
  keep : ∀ {s₀ t t'} {rs : List Region}, Pre s₀ → C s₀ t → t'.rd = t.rd → t'.wr = t.wr →
    t'.gpr .ebx = t.gpr .ebx → t'.gpr .esp = t.gpr .esp → Frame rs t.mem t'.mem → (∀ r ∈ rs, Free s₀ r) → C s₀ t'
  scrW : ∀ {s₀ t}, Pre s₀ → C s₀ t → (⟨(S s₀).setWidth 64, 65536⟩ : Region) ∈ t.wr
  nS : ∀ {s₀}, Pre s₀ → (S s₀).toNat + 65536 ≤ 2 ^ 32
  workFree : ∀ {s₀ o l}, Pre s₀ → oHs ≤ o → o + l ≤ oHs + hashLen →
    Free s₀ ⟨(S s₀).setWidth 64 + BitVec.ofNat 64 o, l⟩
  sp : ∀ {s₀}, Pre s₀ → 48 ≤ (E s₀).toNat
  stkFree : ∀ {s₀}, Pre s₀ → Free s₀ (below (E s₀) 48)
  stkScr : ∀ {s₀}, Pre s₀ → (below (E s₀) 48).Disjoint ⟨(S s₀).setWidth 64, 65536⟩
  argIn : ∀ {s₀ t}, Pre s₀ → C s₀ t → ∀ i < 8, InRegions (t.rd ++ t.wr) (addr (E s₀) (20 + 4 * i)) 4
  argV : ∀ {s₀ t}, Pre s₀ → C s₀ t → ∀ i < 8, t.mem.readW (addr (E s₀) (20 + 4 * i)) 32 = A s₀ i
  pub : ∀ {s₀ s₀'}, Pre s₀ → Pre s₀' → Pub s₀ s₀' → S s₀ = S s₀' ∧ E s₀ = E s₀' ∧ ∀ i < 8, A s₀ i = A s₀' i

namespace HEnv

variable (E : HEnv)

/-- `scratch` as an address, and the address at `o` in it. -/
abbrev SA (s₀ : State) : Addr := (E.S s₀).setWidth 64
abbrev sat (s₀ : State) (o : Nat) : Addr := E.SA s₀ + BitVec.ofNat 64 o

/-- The streaming state, the working space, and the stack the calls use. -/
abbrev stR (s₀ : State) : Region := ⟨E.sat s₀ oHs, 96⟩
abbrev wkR (s₀ : State) : Region := ⟨E.sat s₀ oHw, 160⟩
abbrev KB (s₀ : State) : Region := below (E.E s₀) 48

/-- What the calls may change, with the output `O` of `finalize`. -/
abbrev HF (s₀ : State) (O : Addr) : List Region := [E.stR s₀, E.wkR s₀, E.KB s₀, ⟨O, 32⟩]

theorem sat_eq {s₀ : State} (h₀ : E.Pre s₀) {o : Nat} (ho : o < 65536) :
    (E.S s₀ + BitVec.ofNat 32 o).setWidth 64 = E.sat s₀ o :=
  Proof.MlKem.X86.ea_off (by have := E.nS h₀; omega_arith)

theorem sat_toNat {s₀ : State} (h₀ : E.Pre s₀) {o : Nat} (ho : o < 65536) :
    (E.S s₀ + BitVec.ofNat 32 o).toNat = (E.S s₀).toNat + o := by
  have := E.nS h₀
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega_arith),
    Nat.mod_eq_of_lt (by omega_arith)]

/-- A part of `scratch` is writable. -/
theorem covScr {s₀ t : State} (h₀ : E.Pre s₀) (hc : E.C s₀ t) {o l : Nat} (h : o + l ≤ 65536) :
    Covers [⟨E.sat s₀ o, l⟩] t.wr :=
  Covers.of_sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, E.scrW h₀ hc, o, rfl, h⟩

theorem disjScr (s₀ : State) {d a e b : Nat} (h : d + a ≤ e ∨ e + b ≤ d) (hd : d + a ≤ 65536)
    (he : e + b ≤ 65536) : Region.Disjoint ⟨E.sat s₀ d, a⟩ ⟨E.sat s₀ e, b⟩ :=
  Offset.disjoint _ h (by omega_arith) (by omega_arith)

theorem subScr (s₀ : State) {o l : Nat} (h : o + l ≤ 65536) :
    Region.Sub ⟨E.sat s₀ o, l⟩ ⟨E.SA s₀, 65536⟩ :=
  Offset.sub_base _ h

theorem kbScr {s₀ : State} (h₀ : E.Pre s₀) {o l : Nat} (h : o + l ≤ 65536) :
    (E.KB s₀).Disjoint ⟨E.sat s₀ o, l⟩ :=
  (E.stkScr h₀).sub_right (E.subScr s₀ h)

theorem wFree {s₀ : State} (h₀ : E.Pre s₀) {o l : Nat} (h₁ : oHs ≤ o) (h₂ : o + l ≤ oHs + hashLen) :
    E.Free s₀ ⟨E.sat s₀ o, l⟩ := E.workFree h₀ h₁ h₂

theorem subHash (s₀ : State) {o l : Nat} (h₁ : oHs ≤ o) (h₂ : o + l ≤ oHs + hashLen) :
    Region.Sub ⟨E.sat s₀ o, l⟩ ⟨E.sat s₀ oHs, hashLen⟩ :=
  Offset.sub _ h₁ h₂

/-- The environment with the `R s₀` bytes pinned to `V s₀`: `C` and those
bytes, and the free regions apart from them. -/
def pin (R : State → Region) (V : State → List Byte)
    (hw : ∀ s₀, E.Pre s₀ → Region.Disjoint ⟨E.sat s₀ oHs, hashLen⟩ (R s₀))
    (hk : ∀ s₀, E.Pre s₀ → (E.KB s₀).Disjoint (R s₀)) (hn : ∀ s₀, (R s₀).len ≤ 2 ^ 64) : HEnv where
  Pre := E.Pre
  Pub := E.Pub
  C s₀ s := E.C s₀ s ∧ bytesAt s.mem (R s₀).base (R s₀).len = V s₀
  Free s₀ r := E.Free s₀ r ∧ r.Disjoint (R s₀)
  S := E.S
  E := E.E
  A := E.A
  ebx h₀ hc := E.ebx h₀ hc.1
  esp h₀ hc := E.esp h₀ hc.1
  keep {s₀ t t' rs} h₀ hc hrd hwr hb hs hf hfr := ⟨E.keep h₀ hc.1 hrd hwr hb hs hf fun r hr => (hfr r hr).1, by
    rw [← hc.2]
    simp only [bytesAt]
    exact List.map_congr_left fun i hi => hf.bytes (R := R s₀) (fun r hr => (hfr r hr).2.symm) (hn s₀)
      (List.mem_range.mp hi)⟩
  scrW h₀ hc := E.scrW h₀ hc.1
  nS h₀ := E.nS h₀
  workFree h₀ h₁ h₂ := ⟨E.workFree h₀ h₁ h₂, (hw _ h₀).sub_left (E.subHash _ h₁ h₂)⟩
  sp h₀ := E.sp h₀
  stkFree h₀ := ⟨E.stkFree h₀, hk _ h₀⟩
  stkScr h₀ := E.stkScr h₀
  argIn h₀ hc := E.argIn h₀ hc.1
  argV h₀ hc := E.argV h₀ hc.1
  pub h₀ h₀' hq := E.pub h₀ h₀' hq

/-! ## Moves -/

/-- `is` moves `v s₀` into `d`, which is neither `ebx` nor `esp`, from every
state of `C`, changing nothing else but the flags. -/
def Mv (is : List Instr) (d : Reg) (v : State → BitVec 32) : Prop :=
  d ≠ .ebx ∧ d ≠ .esp ∧ ∀ s₀ t, E.Pre s₀ → E.C s₀ t → ∀ (is' : List Instr) (Q : State → Prop),
    (∀ t', Upd t t' d (v s₀) → WP isa (.block is') t' Q) → WP isa (.block (is ++ is')) t Q

theorem ctx_upd {s₀ t t' : State} (h₀ : E.Pre s₀) (hc : E.C s₀ t) {d : Reg} {v : BitVec 32}
    (h1 : d ≠ .ebx) (h2 : d ≠ .esp) (u : Upd t t' d v) : E.C s₀ t' :=
  E.keep (rs := []) h₀ hc u.rd u.wr (u.other _ (Ne.symm h1)) (u.other _ (Ne.symm h2))
    (fun x _ => by rw [u.mem]) (fun _ h => absurd h List.not_mem_nil)

theorem mv_imm {d : Reg} (h1 : d ≠ .ebx) (h2 : d ≠ .esp) (v : BitVec 32) :
    E.Mv [.mov d (.imm v)] d (fun _ => v) :=
  ⟨h1, h2, fun _ _ _ _ _ _ k => wp_movi k⟩

theorem mv_scr {d : Reg} (h1 : d ≠ .ebx) (h2 : d ≠ .esp) (o : Nat) :
    E.Mv (Impl.SlhDsa.X86.scr d o) d (fun s₀ => E.S s₀ + BitVec.ofNat 32 o) := by
  refine ⟨h1, h2, fun s₀ t h₀ hc is' Q k => wp_mov fun t₁ u₁ => wp_addi fun t₂ u₂ => k t₂ ?_⟩
  refine ⟨by rw [u₂.gpr, u₁.gpr, E.ebx h₀ hc], fun r h => by rw [u₂.other r h, u₁.other r h],
    by rw [u₂.mem, u₁.mem], by rw [u₂.rd, u₁.rd], by rw [u₂.wr, u₁.wr], by rw [u₂.syms, u₁.syms]⟩

theorem mv_arg {d : Reg} (h1 : d ≠ .ebx) (h2 : d ≠ .esp) {i : Nat} (hi : i < 8) :
    E.Mv [.mov d (.mem (Impl.SlhDsa.X86.argAt i))] d (fun s₀ => E.A s₀ i) :=
  ⟨h1, h2, fun s₀ t h₀ hc is' Q k => wp_ldm (B := E.E s₀) (o := 20 + 4 * i) (E.esp h₀ hc) (E.argIn h₀ hc i hi)
    fun t' u => by rw [E.argV h₀ hc i hi] at u; exact k t' u⟩

/-- An argument word plus an immediate. -/
theorem mv_argAdd {d : Reg} (h1 : d ≠ .ebx) (h2 : d ≠ .esp) {i : Nat} (hi : i < 8) (v : BitVec 32) :
    E.Mv [.mov d (.mem (Impl.SlhDsa.X86.argAt i)), .alu .add d (.imm v)] d (fun s₀ => E.A s₀ i + v) := by
  refine ⟨h1, h2, fun s₀ t h₀ hc is' Q k => wp_ldm (B := E.E s₀) (o := 20 + 4 * i) (E.esp h₀ hc)
    (E.argIn h₀ hc i hi) fun t₁ u₁ => wp_addi fun t₂ u₂ => k t₂ ?_⟩
  refine ⟨by rw [u₂.gpr, u₁.gpr, E.argV h₀ hc i hi], fun r h => by rw [u₂.other r h, u₁.other r h],
    by rw [u₂.mem, u₁.mem], by rw [u₂.rd, u₁.rd], by rw [u₂.wr, u₁.wr], by rw [u₂.syms, u₁.syms]⟩

/-- Two argument words plus an immediate. -/
theorem mv_argSum {d : Reg} (h1 : d ≠ .ebx) (h2 : d ≠ .esp) {i j : Nat} (hi : i < 8) (hj : j < 8) (v : BitVec 32) :
    E.Mv [.mov d (.mem (Impl.SlhDsa.X86.argAt i)), .alu .add d (.mem (Impl.SlhDsa.X86.argAt j)), .alu .add d (.imm v)] d
      (fun s₀ => E.A s₀ i + E.A s₀ j + v) := by
  refine ⟨h1, h2, fun s₀ t h₀ hc is' Q k => wp_ldm (B := E.E s₀) (o := 20 + 4 * i) (E.esp h₀ hc)
    (E.argIn h₀ hc i hi) fun t₁ u₁ => ?_⟩
  have c₁ := E.ctx_upd h₀ hc h1 h2 u₁
  refine wp_addm (B := E.E s₀) (o := 20 + 4 * j) (E.esp h₀ c₁) (E.argIn h₀ c₁ j hj) fun t₂ u₂ =>
    wp_addi fun t₃ u₃ => k t₃ ?_
  refine ⟨by rw [u₃.gpr, u₂.gpr, u₁.gpr, E.argV h₀ hc i hi, E.argV h₀ c₁ j hj],
    fun r h => by rw [u₃.other r h, u₂.other r h, u₁.other r h],
    by rw [u₃.mem, u₂.mem, u₁.mem], by rw [u₃.rd, u₂.rd, u₁.rd], by rw [u₃.wr, u₂.wr, u₁.wr],
    by rw [u₃.syms, u₂.syms, u₁.syms]⟩

theorem mv_congr {is : List Instr} {d : Reg} {v v' : State → BitVec 32} (h : E.Mv is d v)
    (e : ∀ s₀, E.Pre s₀ → v s₀ = v' s₀) : E.Mv is d v' :=
  ⟨h.1, h.2.1, fun s₀ t h₀ hc is' Q k => h.2.2 s₀ t h₀ hc is' Q fun t' u => k t' (by rw [← e s₀ h₀]; exact u)⟩

/-- A list of moves to distinct registers, then what follows. -/
theorem mvs_ok : ∀ (ms : List (List Instr × Reg × (State → BitVec 32))), (∀ m ∈ ms, E.Mv m.1 m.2.1 m.2.2) →
    (ms.map (·.2.1)).Nodup → ∀ {s₀ t : State} {Q : State → Prop}, E.Pre s₀ → E.C s₀ t →
    (∀ t', E.C s₀ t' → t'.mem = t.mem → t'.rd = t.rd → t'.wr = t.wr →
      (∀ r, r ∉ ms.map (·.2.1) → t'.gpr r = t.gpr r) → (∀ m ∈ ms, t'.gpr m.2.1 = m.2.2 s₀) → Q t') →
    WP isa (.block (ms.flatMap (·.1))) t Q
  | [], _, _, s₀, t, _, _, hc, k => WP.block_nil (k t hc rfl rfl rfl (fun _ _ => rfl) fun _ h => absurd h List.not_mem_nil)
  | (is, d, v) :: ms, hm, hnd, s₀, t, Q, h₀, hc, k => by
    simp only [List.flatMap_cons]
    obtain ⟨h1, h2, hmv⟩ := hm (is, d, v) (List.mem_cons_self ..)
    simp only [List.map_cons, List.nodup_cons] at hnd
    refine hmv s₀ t h₀ hc _ _ fun t₁ u₁ => ?_
    refine mvs_ok ms (fun m hm' => hm m (List.mem_cons_of_mem _ hm')) hnd.2 h₀ (E.ctx_upd h₀ hc h1 h2 u₁)
      fun t' c' hm' hr' hw' hg hv => k t' c' (by rw [hm', u₁.mem]) (by rw [hr', u₁.rd]) (by rw [hw', u₁.wr])
        (fun r hr => ?_) fun m hm'' => ?_
    · simp only [List.map_cons, List.mem_cons, not_or] at hr
      rw [hg r hr.2, u₁.other r hr.1]
    · rcases List.mem_cons.mp hm'' with rfl | hm''
      · rw [hg d hnd.1, u₁.gpr]
      · exact hv m hm''

/-! ## `ebx` as the calls' working space -/

/-- `esp` of a state whose `ebx` set to anything gives a state of `C`. -/
theorem espB {s₀ s : State} {v : BitVec 32} (h₀ : E.Pre s₀) (hc : E.C s₀ (s.setReg .ebx v)) :
    s.gpr .esp = E.E s₀ := by
  rw [← RegUpd.gpr_setReg_of_ne s v (show Reg.esp ≠ .ebx by decide)]; exact E.esp h₀ hc

/-- `toHw` after a state of `C`: `ebx` at the working space, and `C` of the
state with `ebx` back at `scratch`. -/
theorem toHw_wp {s₀ t : State} (h₀ : E.Pre s₀) (hc : E.C s₀ t) {Q : State → Prop}
    (k : ∀ t', t'.gpr .ebx = E.S s₀ + BitVec.ofNat 32 oHw → E.C s₀ (t'.setReg .ebx (E.S s₀)) → t'.mem = t.mem →
      (∀ r, r ≠ .ebx → t'.gpr r = t.gpr r) → Q t') :
    WP isa (.block toHw) t Q :=
  wp_addi fun t' u => WP.block_nil <| k t' (by rw [u.gpr, E.ebx h₀ hc])
    (E.keep (rs := []) h₀ hc (by rw [RegUpd.rd_setReg, u.rd]) (by rw [RegUpd.wr_setReg, u.wr])
      (by rw [RegUpd.gpr_setReg_self, E.ebx h₀ hc])
      (by rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), u.other _ (by decide)])
      (fun x _ => by rw [RegUpd.mem_setReg, u.mem]) (fun _ h => absurd h List.not_mem_nil))
    u.mem fun r hr => u.other r hr

/-- `toHw` as a piece. -/
theorem toHw_piece {A B : State → State → Prop} (hA : ∀ s₀ s, E.Pre s₀ → A s₀ s → E.C s₀ s)
    (hQ : ∀ s₀ s s', E.Pre s₀ → A s₀ s → s'.gpr .ebx = E.S s₀ + BitVec.ofNat 32 oHw →
      E.C s₀ (s'.setReg .ebx (E.S s₀)) → s'.mem = s.mem → (∀ r, r ≠ .ebx → s'.gpr r = s.gpr r) → B s₀ s') :
    Piece E.Pre E.Pub A B (.block toHw) :=
  pieceSse [.ebx] (fun s₀ s h₀ ha => E.toHw_wp h₀ (hA s₀ s h₀ ha) fun t hb hc hm ho => hQ s₀ s t h₀ ha hb hc hm ho)
    (fun s₀ s₀' s s' h₀ h₀' hq ha ha' r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      rw [E.ebx h₀ (hA s₀ s h₀ ha), E.ebx h₀' (hA s₀' s' h₀' ha'), (E.pub h₀ h₀' hq).1]) (hc := .block [] 1024) rfl

/-- `ebx` back at `scratch` (`unHw`) after a call. -/
theorem unHw_piece {A B : State → State → Prop}
    (hA : ∀ s₀ s, E.Pre s₀ → A s₀ s → s.gpr .ebx = E.S s₀ + BitVec.ofNat 32 oHw ∧ E.C s₀ (s.setReg .ebx (E.S s₀)))
    (hQ : ∀ s₀ s s', E.Pre s₀ → A s₀ s → E.C s₀ s' → s'.mem = s.mem → B s₀ s') :
    Piece E.Pre E.Pub A B (.block unHw) :=
  pieceSse [.ebx] (fun s₀ s h₀ ha => by
      obtain ⟨hb, hc⟩ := hA s₀ s h₀ ha
      refine wp_subi fun s₁ u _ _ => WP.block_nil ?_
      refine hQ s₀ s s₁ h₀ ha (E.keep (rs := []) h₀ hc (by rw [RegUpd.rd_setReg, u.rd]) (by rw [RegUpd.wr_setReg, u.wr])
        ?_ (by rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), u.other _ (by decide)])
        (fun x _ => by rw [RegUpd.mem_setReg, u.mem]) (fun _ h => absurd h List.not_mem_nil)) u.mem
      rw [RegUpd.gpr_setReg_self, u.gpr, hb, BitVec.add_sub_cancel])
    (fun s₀ s₀' s s' h₀ h₀' hq ha ha' r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      rw [(hA s₀ s h₀ ha).1, (hA s₀' s' h₀' ha').1, (E.pub h₀ h₀' hq).1]) (hc := .block [] 1024) rfl

/-! ## The calls -/

section
variable {H : Impl.Pbkdf2.Stream.X86.Hash} (hH : HashOK H) (hS : H.S = 96) (hWb : hH.Wb ≤ 160)

/-- The streaming state, holding the message `P s₀`, and the facts `C` and `K`. -/
abbrev HA (K : State → State → Prop) (P : State → List Byte) (s₀ s : State) : Prop :=
  E.C s₀ s ∧ K s₀ s ∧ hH.SH.Repr s.mem (E.sat s₀ oHs) (P s₀)

theorem ebx_agree {s₀ s₀' s s' : State} (h₀ : E.Pre s₀) (h₀' : E.Pre s₀') (hq : E.Pub s₀ s₀')
    (hc : E.C s₀ s) (hc' : E.C s₀' s') : ∀ r ∈ [Reg.esp, .ebx], s.gpr r = s'.gpr r := by
  intro r hr
  obtain ⟨eS, eE, _⟩ := E.pub h₀ h₀' hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [E.esp h₀ hc, E.esp h₀' hc', eE]
  · rw [E.ebx h₀ hc, E.ebx h₀' hc', eS]

/-- `C` after a call that kept the callee-saved registers and changed only
free regions. -/
theorem ctx_after {s₀ s s' : State} (h₀ : E.Pre s₀) (hc : E.C s₀ s) {ws : List Region} (af : After s ws s')
    (hf : ∀ r ∈ ws, E.Free s₀ r) : E.C s₀ s' := by
  refine E.keep h₀ hc af.rd af.wr (af.cs .ebx (by decide)) (af.cs .esp (by decide)) af.frame fun r hr => ?_
  rcases List.mem_append.mp hr with hr | hr
  · exact hf r hr
  · simp only [List.mem_singleton] at hr; subst hr
    show E.Free s₀ (below (s.gpr .esp) 48)
    rw [E.esp h₀ hc]; exact E.stkFree h₀

/-- `ctx_after` for the states with `ebx` set to the same value. -/
theorem ctx_afterB {s₀ s s' : State} {v : BitVec 32} (h₀ : E.Pre s₀) (hc : E.C s₀ (s.setReg .ebx v)) {ws : List Region}
    (af : After s ws s') (hf : ∀ r ∈ ws, E.Free s₀ r) : E.C s₀ (s'.setReg .ebx v) := by
  refine E.keep h₀ hc af.rd af.wr (by rw [RegUpd.gpr_setReg_self, RegUpd.gpr_setReg_self])
    (by rw [RegUpd.gpr_setReg_of_ne _ _ (by decide), RegUpd.gpr_setReg_of_ne _ _ (by decide)]
        exact af.cs .esp (by decide)) af.frame fun r hr => ?_
  rcases List.mem_append.mp hr with hr | hr
  · exact hf r hr
  · simp only [List.mem_singleton] at hr; subst hr
    show E.Free s₀ (below (s.gpr .esp) 48)
    rw [E.espB h₀ hc]; exact E.stkFree h₀

/-- The state's and the working space's regions, as the calls see them. -/
theorem stA_eq {s₀ : State} (h₀ : E.Pre s₀) : (E.S s₀ + BitVec.ofNat 32 oHs).setWidth 64 = E.sat s₀ oHs :=
  E.sat_eq h₀ (by decide)
theorem wkA_eq {s₀ : State} (h₀ : E.Pre s₀) : (E.S s₀ + BitVec.ofNat 32 oHw).setWidth 64 = E.sat s₀ oHw :=
  E.sat_eq h₀ (by decide)

include hS hWb in
/-- `update`'s arguments, in the state after its block. -/
theorem updArgs {s₀ s : State} {v : BitVec 32} (h₀ : E.Pre s₀) (hc : E.C s₀ (s.setReg .ebx v)) {D c : BitVec 32}
    {l : Nat} (esi : s.gpr .esi = E.S s₀ + BitVec.ofNat 32 oHs) (edi : s.gpr .edi = c) (eax : s.gpr .eax = 0)
    (edx : s.gpr .edx = D) (ecx : s.gpr .ecx = BitVec.ofNat 32 l) (ebx : s.gpr .ebx = E.S s₀ + BitVec.ofNat 32 oHw)
    (hl : l < 2 ^ 32) (hnd : D.toNat + l ≤ 2 ^ 32) (hcov : Covers [⟨D.setWidth 64, l⟩] (s.rd ++ s.wr))
    (hst : Region.Disjoint ⟨D.setWidth 64, l⟩ (E.stR s₀)) (hwk : Region.Disjoint ⟨D.setWidth 64, l⟩ (E.wkR s₀))
    (hkb : (E.KB s₀).Disjoint ⟨D.setWidth 64, l⟩) :
    UpdArgs hH s .edi .esi (E.S s₀ + BitVec.ofNat 32 oHs) D (E.S s₀ + BitVec.ofNat 32 oHw) c l .ebx := by
  have o1 : oHs = 36864 := rfl
  have o2 : oHw = 36960 := rfl
  have hn := E.nS h₀
  have hk : Pbkdf2.Stream.X86.stk s = E.KB s₀ := by
    show below (s.gpr .esp) 48 = _; rw [E.espB h₀ hc]
  refine ⟨esi, edi, eax, ecx, edx, ebx, by decide, by decide, hl, by rw [E.espB h₀ hc]; exact E.sp h₀, hcov,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnd, ?_, by decide⟩
  · rw [E.stA_eq h₀, E.wkA_eq h₀, hS]
    exact Covers.pair (E.covScr h₀ hc (by omega_arith)) (E.covScr h₀ hc (by omega_arith))
  · rw [E.stA_eq h₀, E.wkA_eq h₀, hS]
    exact E.disjScr s₀ (.inl (by omega_arith)) (by omega_arith) (by omega_arith)
  · rw [E.stA_eq h₀, hS]; exact hst
  · rw [E.wkA_eq h₀]; exact hwk.sub_right (Offset.sub _ (Nat.le_refl _) (by omega_arith))
  · rw [E.stA_eq h₀, hS, hk]; exact E.kbScr h₀ (by omega_arith)
  · rw [hk]; exact hkb
  · rw [E.wkA_eq h₀, hk]; exact (E.kbScr h₀ (o := oHw) (l := 160) (by omega_arith)).sub_right
      (Offset.sub _ (Nat.le_refl _) (by omega_arith))
  · rw [E.sat_toNat h₀ (by decide), hS]; omega_arith
  · rw [E.sat_toNat h₀ (by decide)]; omega_arith

include hS hWb in
/-- `update` of the streaming state, holding `P s₀` of `c s₀` bytes, with
the `l s₀` bytes at `D s₀`, whose bytes are `V s₀` in every state of `C`, as
a piece: its block (`updBlk`, whose moves are `Mv`) and its call. -/
theorem upd_piece {K : State → State → Prop} {O : State → Addr}
    (hK : ∀ s₀ s s', E.Pre s₀ → K s₀ s → E.C s₀ s' → Frame (E.HF s₀ (O s₀)) s.mem s'.mem → K s₀ s')
    {cnt src len : List Instr} (c : State → Nat) (D : State → BitVec 32) (l : State → Nat)
    (h1 : E.Mv cnt .edi (fun s₀ => BitVec.ofNat 32 (c s₀))) (h2 : E.Mv src .edx D)
    (h3 : E.Mv len .ecx (fun s₀ => BitVec.ofNat 32 (l s₀)))
    {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (updBlk cnt src len)) ht).isSome = true)
    (hpub : ∀ s₀ s₀', E.Pre s₀ → E.Pre s₀' → E.Pub s₀ s₀' → c s₀ = c s₀' ∧ D s₀ = D s₀' ∧ l s₀ = l s₀')
    (hb : ∀ s₀, E.Pre s₀ → c s₀ < 2 ^ 32 ∧ l s₀ < 2 ^ 32 ∧ (D s₀).toNat + l s₀ ≤ 2 ^ 32 ∧
      Region.Disjoint ⟨(D s₀).setWidth 64, l s₀⟩ (E.stR s₀) ∧ Region.Disjoint ⟨(D s₀).setWidth 64, l s₀⟩ (E.wkR s₀) ∧
      (E.KB s₀).Disjoint ⟨(D s₀).setWidth 64, l s₀⟩)
    (hcov : ∀ s₀ s, E.Pre s₀ → E.C s₀ s → Covers [⟨(D s₀).setWidth 64, l s₀⟩] (s.rd ++ s.wr))
    (P V : State → List Byte) (hP : ∀ s₀, E.Pre s₀ → (P s₀).length = c s₀)
    (hV : ∀ s₀ s, E.Pre s₀ → E.C s₀ s → bytesAt s.mem ((D s₀).setWidth 64) (l s₀) = V s₀) :
    Piece E.Pre E.Pub (E.HA hH K P) (E.HA hH K (fun s₀ => P s₀ ++ V s₀))
      (.seq (.block (updBlk cnt src len))
        (.seq (.block toHw) (.seq (.frame (.push updRegs) (.call H.updN H.updC) (.pop .eax 6)) (.block unHw)))) := by
  have o1 : oHs = 36864 := rfl
  have o2 : oHw = 36960 := rfl
  let M : State → State → Prop := fun s₀ s => E.HA hH K P s₀ (s.setReg .ebx (E.S s₀)) ∧
    s.gpr .esi = E.S s₀ + BitVec.ofNat 32 oHs ∧
    s.gpr .edi = BitVec.ofNat 32 (c s₀) ∧ s.gpr .eax = 0 ∧ s.gpr .edx = D s₀ ∧
    s.gpr .ecx = BitVec.ofNat 32 (l s₀) ∧ s.gpr .ebx = E.S s₀ + BitVec.ofNat 32 oHw
  have hargs : ∀ s₀ s, E.Pre s₀ → M s₀ s → UpdArgs hH s .edi .esi (E.S s₀ + BitVec.ofNat 32 oHs) (D s₀)
      (E.S s₀ + BitVec.ofNat 32 oHw) (BitVec.ofNat 32 (c s₀)) (l s₀) .ebx := by
    intro s₀ s h₀ ⟨⟨hc, _, _⟩, esi, edi, eax, edx, ecx, ebx⟩
    obtain ⟨_, hl, hnd, hst, hwk, hkb⟩ := hb s₀ h₀
    exact E.updArgs hH hS hWb h₀ hc esi edi eax edx ecx ebx hl hnd (hcov s₀ (s.setReg .ebx (E.S s₀)) h₀ hc) hst hwk hkb
  let M0 : State → State → Prop := fun s₀ s => E.HA hH K P s₀ s ∧
    s.gpr .esi = E.S s₀ + BitVec.ofNat 32 oHs ∧
    s.gpr .edi = BitVec.ofNat 32 (c s₀) ∧ s.gpr .eax = 0 ∧ s.gpr .edx = D s₀ ∧
    s.gpr .ecx = BitVec.ofNat 32 (l s₀)
  refine Piece.seq (B := M0) (pieceSse [.esp, .ebx] (fun s₀ s h₀ ⟨hc, hk, hR⟩ => ?_)
      (fun s₀ s₀' s s' h₀ h₀' hq ⟨hc, _⟩ ⟨hc', _⟩ => E.ebx_agree h₀ h₀' hq hc hc') tt)
    (Piece.seq (B := M) (E.toHw_piece (fun _ _ _ h => h.1.1) fun s₀ s s' h₀ ⟨⟨_, hk, hR⟩, v1, v5, v6, v3, v4⟩ hb c₂ m₂ o₂ =>
      ⟨⟨c₂, hK s₀ s _ h₀ hk c₂ (fun x _ => by rw [RegUpd.mem_setReg, m₂]), by rw [RegUpd.mem_setReg, m₂]; exact hR⟩,
        by rw [o₂ _ (by decide)]; exact v1, by rw [o₂ _ (by decide)]; exact v5,
        by rw [o₂ _ (by decide)]; exact v6, by rw [o₂ _ (by decide)]; exact v3,
        by rw [o₂ _ (by decide)]; exact v4, hb⟩)
    (Piece.seq (B := fun s₀ s => s.gpr .ebx = E.S s₀ + BitVec.ofNat 32 oHw ∧
      E.HA hH K (fun s₀ => P s₀ ++ V s₀) s₀ (s.setReg .ebx (E.S s₀))) ⟨?_, ?_⟩
    (E.unHw_piece (fun _ _ _ h => ⟨h.1, h.2.1⟩) fun s₀ s s' h₀ ⟨_, _, hk, hR⟩ c' hm =>
      ⟨c', hK s₀ _ s' h₀ hk c' (fun x _ => by rw [hm]; rfl), by rw [hm]; exact hR⟩)))
  · -- the block
    have e : updBlk cnt src len = List.flatMap (·.1) [(Impl.SlhDsa.X86.scr .esi oHs, Reg.esi,
        fun s₀ => E.S s₀ + BitVec.ofNat 32 oHs),
        (src, .edx, D), (len, .ecx, fun s₀ => BitVec.ofNat 32 (l s₀)),
        (cnt, .edi, fun s₀ => BitVec.ofNat 32 (c s₀)), ([.mov .eax (.imm 0)], .eax, fun _ => 0)] := by
      simp only [updBlk, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [e]
    refine E.mvs_ok _ (fun m hm => ?_) (by simp only [List.map_cons, List.map_nil]; decide) h₀ hc fun t' c' hm' _ _ _ hv => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      · exact E.mv_scr (by decide) (by decide) oHs
      · exact h2
      · exact h3
      · exact h1
      · exact E.mv_imm (by decide) (by decide) 0
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hv
      obtain ⟨v1, v3, v4, v5, v6⟩ := hv
      exact ⟨⟨c', hK s₀ s t' h₀ hk c' (fun x _ => by rw [hm']), by rw [hm']; exact hR⟩, v1, v5, v6, v3, v4⟩
  · -- the call
    intro s₀ s h₀ hM
    have ⟨⟨hc, hk, hR⟩, _, _, _, _, _, hbx⟩ := hM
    obtain ⟨hcl, _, _, hst, hwk, hkb⟩ := hb s₀ h₀
    have hl5 : hashLen = 256 := rfl
    have ua := hargs s₀ s h₀ hM
    refine upd_frame hH ua fun s' af hpost => ?_
    have hstk : Pbkdf2.Stream.X86.stk s = E.KB s₀ := by show below (s.gpr .esp) 48 = _; rw [E.espB h₀ hc]
    have c' : E.C s₀ (s'.setReg .ebx (E.S s₀)) := E.ctx_afterB h₀ hc af fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [E.stA_eq h₀, hS]; exact E.wFree h₀ (Nat.le_refl _) (by omega_arith)
      · rw [E.wkA_eq h₀]; exact E.wFree h₀ (by omega_arith) (by omega_arith)
    refine ⟨by rw [af.cs .ebx (by decide)]; exact hbx, c', hK s₀ _ _ h₀ hk c' (af.frame.sub fun r hr => ?_), ?_⟩
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [E.stA_eq h₀, hS]; exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
      · rw [E.wkA_eq h₀]
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Offset.sub _ (Nat.le_refl _) (by omega_arith)⟩
      · rw [hstk]; exact ⟨_, by simp, fun _ h => h⟩
    · have := hpost (P s₀) (by rw [E.stA_eq h₀]; exact hR)
        (by rw [Pbkdf2.Stream.X86.zero_append_ofNat hcl, hP s₀ h₀])
      have hv := hV s₀ _ h₀ hc
      rw [RegUpd.mem_setReg] at hv
      rw [E.stA_eq h₀, hv] at this
      exact this
  · -- two runs of the call
    intro s₀ s₀' h₀ h₀' hq
    obtain ⟨eS, eE, _⟩ := E.pub h₀ h₀' hq
    obtain ⟨ec, eD, el⟩ := hpub s₀ s₀' h₀ h₀' hq
    refine upd_rel hH (sp := E.E s₀) fun s s' ⟨hM, hM'⟩ => ⟨hargs s₀ s h₀ hM, ?_, E.espB h₀ hM.1.1, ?_⟩
    · have := hargs s₀' s' h₀' hM'
      rw [← eS, ← ec, ← eD, ← el] at this
      exact this
    · rw [E.espB h₀' hM'.1.1, eE]

include hS in
/-- `init` of the streaming state, as a piece. -/
theorem init_piece {K : State → State → Prop} {O : State → Addr}
    (hK : ∀ s₀ s s', E.Pre s₀ → K s₀ s → E.C s₀ s' → Frame (E.HF s₀ (O s₀)) s.mem s'.mem → K s₀ s') :
    Piece E.Pre E.Pub (fun s₀ s => E.C s₀ s ∧ K s₀ s) (E.HA hH K fun _ => [])
      (.seq (.block (Impl.SlhDsa.X86.scr .esi oHs)) (H.callInit .esi)) := by
  have o1 : oHs = 36864 := rfl
  have hl5 : hashLen = 256 := rfl
  let M : State → State → Prop := fun s₀ s => E.C s₀ s ∧ K s₀ s ∧ s.gpr .esi = E.S s₀ + BitVec.ofNat 32 oHs
  have hargs : ∀ s₀ s, E.Pre s₀ → M s₀ s → InitArgs (H := H) s .esi (E.S s₀ + BitVec.ofNat 32 oHs) := by
    intro s₀ s h₀ ⟨hc, _, esi⟩
    have hk : Pbkdf2.Stream.X86.stk s = E.KB s₀ := by show below (s.gpr .esp) 48 = _; rw [E.esp h₀ hc]
    refine ⟨esi, by decide, by rw [E.esp h₀ hc]; exact E.sp h₀, ?_, ?_, ?_⟩
    · rw [E.stA_eq h₀, hS]; exact E.covScr h₀ hc (by omega_arith)
    · rw [E.stA_eq h₀, hS, hk]; exact E.kbScr h₀ (by omega_arith)
    · rw [E.sat_toNat h₀ (by decide), hS]; have := E.nS h₀; omega_arith
  refine Piece.seq (B := M) (pieceSse [.esp, .ebx] (fun s₀ s h₀ ⟨hc, hk⟩ => ?_)
    (fun s₀ s₀' s s' h₀ h₀' hq ⟨hc, _⟩ ⟨hc', _⟩ => E.ebx_agree h₀ h₀' hq hc hc') (hc := .block [] 1024) rfl) ⟨?_, ?_⟩
  · rw [← List.append_nil (Impl.SlhDsa.X86.scr .esi oHs)]
    exact (E.mv_scr (by decide) (by decide) oHs).2.2 s₀ s h₀ hc [] _ fun t' u => WP.block_nil
      ⟨E.ctx_upd h₀ hc (by decide) (by decide) u, hK s₀ s t' h₀ hk (E.ctx_upd h₀ hc (by decide) (by decide) u)
        (fun x _ => by rw [u.mem]), u.gpr⟩
  · intro s₀ s h₀ hM
    have ⟨hc, hk, _⟩ := hM
    refine init_frame hH (hargs s₀ s h₀ hM) fun s' af hR => ?_
    have hstk : Pbkdf2.Stream.X86.stk s = E.KB s₀ := by show below (s.gpr .esp) 48 = _; rw [E.esp h₀ hc]
    have c' : E.C s₀ s' := E.ctx_after h₀ hc af fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; rw [E.stA_eq h₀, hS]; exact E.wFree h₀ (Nat.le_refl _) (by omega_arith)
    refine ⟨c', hK s₀ s s' h₀ hk c' (af.frame.sub fun r hr => ?_), by rw [← E.stA_eq h₀]; exact hR⟩
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [E.stA_eq h₀, hS]; exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
    · rw [hstk]; exact ⟨_, by simp, fun _ h => h⟩
  · intro s₀ s₀' h₀ h₀' hq
    obtain ⟨eS, eE, _⟩ := E.pub h₀ h₀' hq
    refine init_rel hH (sp := E.E s₀) fun s s' ⟨hM, hM'⟩ => ⟨hargs s₀ s h₀ hM, ?_, E.esp h₀ hM.1, ?_⟩
    · have := hargs s₀' s' h₀' hM'
      rw [← eS] at this
      exact this
    · rw [E.esp h₀' hM'.1, eE]

include hS hWb in
/-- `finalize` of the streaming state, holding `P s₀` of `c s₀` bytes, to
the 32 bytes at `O s₀`, a free region, as a piece: its block (`finBlk`) and
its call. -/
theorem fin_piece {K : State → State → Prop} {O : State → Addr}
    (hK : ∀ s₀ s s', E.Pre s₀ → K s₀ s → E.C s₀ s' → Frame (E.HF s₀ (O s₀)) s.mem s'.mem → K s₀ s')
    (hF : H.F = 32) (hD : H.D = 32) (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x)
    {cnt dst : List Instr} (c : State → Nat) (Op : State → BitVec 32)
    (h1 : E.Mv cnt .eax (fun s₀ => BitVec.ofNat 32 (c s₀))) (h2 : E.Mv dst .edx Op)
    {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (finBlk cnt dst)) ht).isSome = true)
    (hpub : ∀ s₀ s₀', E.Pre s₀ → E.Pre s₀' → E.Pub s₀ s₀' → c s₀ = c s₀' ∧ Op s₀ = Op s₀')
    (hO : ∀ s₀, E.Pre s₀ → (Op s₀).setWidth 64 = O s₀)
    (hb : ∀ s₀, E.Pre s₀ → c s₀ < 2 ^ 32 ∧ (Op s₀).toNat + 32 ≤ 2 ^ 32 ∧
      Region.Disjoint ⟨O s₀, 32⟩ (E.stR s₀) ∧ Region.Disjoint ⟨O s₀, 32⟩ (E.wkR s₀) ∧
      (E.KB s₀).Disjoint ⟨O s₀, 32⟩ ∧ E.Free s₀ ⟨O s₀, 32⟩)
    (hcov : ∀ s₀ s, E.Pre s₀ → E.C s₀ s → Covers [⟨O s₀, 32⟩] s.wr)
    (P : State → List Byte) (hP : ∀ s₀, E.Pre s₀ → (P s₀).length = c s₀) :
    Piece E.Pre E.Pub (E.HA hH K P)
      (fun s₀ s => E.C s₀ s ∧ K s₀ s ∧ bytesAt s.mem (O s₀) 32 = Spec.Sha256.hash (P s₀))
      (.seq (.block (finBlk cnt dst))
        (.seq (.block toHw) (.seq (.frame (.push finRegs) (.call H.finN H.finC) (.pop .eax 5)) (.block unHw)))) := by
  have o1 : oHs = 36864 := rfl
  have o2 : oHw = 36960 := rfl
  have hl5 : hashLen = 256 := rfl
  let M : State → State → Prop := fun s₀ s => E.HA hH K P s₀ (s.setReg .ebx (E.S s₀)) ∧
    s.gpr .esi = E.S s₀ + BitVec.ofNat 32 oHs ∧
    s.gpr .eax = BitVec.ofNat 32 (c s₀) ∧ s.gpr .ecx = 0 ∧ s.gpr .edx = Op s₀ ∧
    s.gpr .ebx = E.S s₀ + BitVec.ofNat 32 oHw
  have hargs : ∀ s₀ s, E.Pre s₀ → M s₀ s → FinArgs hH s .esi (E.S s₀ + BitVec.ofNat 32 oHs) (Op s₀)
      (E.S s₀ + BitVec.ofNat 32 oHw) (BitVec.ofNat 32 (c s₀)) 0 .ebx := by
    intro s₀ s h₀ ⟨⟨hc, _, _⟩, esi, eax, ecx, edx, ebx⟩
    obtain ⟨_, hno, hst, hwk, hkb, _⟩ := hb s₀ h₀
    have hk : Pbkdf2.Stream.X86.stk s = E.KB s₀ := by show below (s.gpr .esp) 48 = _; rw [E.espB h₀ hc]
    have hn := E.nS h₀
    refine ⟨esi, eax, ecx, edx, ebx, by decide, by rw [E.espB h₀ hc]; exact E.sp h₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by
      rw [hF]; exact hno, ?_, by decide⟩
    · rw [E.stA_eq h₀, E.wkA_eq h₀, hS, hF, hO s₀ h₀]
      exact Covers.cons (E.covScr h₀ hc (by omega_arith)) (Covers.pair (hcov s₀ (s.setReg .ebx (E.S s₀)) h₀ hc)
        (E.covScr h₀ hc (by omega_arith)))
    · rw [E.stA_eq h₀, hS, hF, hO s₀ h₀]; exact hst.symm
    · rw [E.stA_eq h₀, E.wkA_eq h₀, hS]
      exact E.disjScr s₀ (.inl (by omega_arith)) (by omega_arith) (by omega_arith)
    · rw [E.wkA_eq h₀, hF, hO s₀ h₀]; exact hwk.sub_right (Offset.sub _ (Nat.le_refl _) (by omega_arith))
    · rw [E.stA_eq h₀, hS, hk]; exact E.kbScr h₀ (by omega_arith)
    · rw [hF, hO s₀ h₀, hk]; exact hkb
    · rw [E.wkA_eq h₀, hk]; exact (E.kbScr h₀ (o := oHw) (l := 160) (by omega_arith)).sub_right
        (Offset.sub _ (Nat.le_refl _) (by omega_arith))
    · rw [E.sat_toNat h₀ (by decide), hS]; omega_arith
    · rw [E.sat_toNat h₀ (by decide)]; omega_arith
  let M0 : State → State → Prop := fun s₀ s => E.HA hH K P s₀ s ∧
    s.gpr .esi = E.S s₀ + BitVec.ofNat 32 oHs ∧
    s.gpr .eax = BitVec.ofNat 32 (c s₀) ∧ s.gpr .ecx = 0 ∧ s.gpr .edx = Op s₀
  refine Piece.seq (B := M0) (pieceSse [.esp, .ebx] (fun s₀ s h₀ ⟨hc, hk, hR⟩ => ?_)
      (fun s₀ s₀' s s' h₀ h₀' hq ⟨hc, _⟩ ⟨hc', _⟩ => E.ebx_agree h₀ h₀' hq hc hc') tt)
    (Piece.seq (B := M) (E.toHw_piece (fun _ _ _ h => h.1.1) fun s₀ s s' h₀ ⟨⟨_, hk, hR⟩, v1, v4, v5, v3⟩ hb c₂ m₂ o₂ =>
      ⟨⟨c₂, hK s₀ s _ h₀ hk c₂ (fun x _ => by rw [RegUpd.mem_setReg, m₂]), by rw [RegUpd.mem_setReg, m₂]; exact hR⟩,
        by rw [o₂ _ (by decide)]; exact v1, by rw [o₂ _ (by decide)]; exact v4,
        by rw [o₂ _ (by decide)]; exact v5, by rw [o₂ _ (by decide)]; exact v3, hb⟩)
    (Piece.seq (B := fun s₀ s => s.gpr .ebx = E.S s₀ + BitVec.ofNat 32 oHw ∧
      E.C s₀ (s.setReg .ebx (E.S s₀)) ∧ K s₀ (s.setReg .ebx (E.S s₀)) ∧
      bytesAt s.mem (O s₀) 32 = Spec.Sha256.hash (P s₀)) ⟨?_, ?_⟩
    (E.unHw_piece (fun _ _ _ h => ⟨h.1, h.2.1⟩) fun s₀ s s' h₀ ⟨_, _, hk, hR⟩ c' hm =>
      ⟨c', hK s₀ _ s' h₀ hk c' (fun x _ => by rw [hm]; rfl), by rw [hm]; exact hR⟩)))
  · -- the block
    have e : finBlk cnt dst = List.flatMap (·.1) [(Impl.SlhDsa.X86.scr .esi oHs, Reg.esi,
        fun s₀ => E.S s₀ + BitVec.ofNat 32 oHs),
        (dst, .edx, Op), (cnt, .eax, fun s₀ => BitVec.ofNat 32 (c s₀)), ([.mov .ecx (.imm 0)], .ecx, fun _ => 0)] := by
      simp only [finBlk, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [e]
    refine E.mvs_ok _ (fun m hm => ?_) (by simp only [List.map_cons, List.map_nil]; decide) h₀ hc
      fun t' c' hm' _ _ _ hv => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact E.mv_scr (by decide) (by decide) oHs
      · exact h2
      · exact h1
      · exact E.mv_imm (by decide) (by decide) 0
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hv
      obtain ⟨v1, v3, v4, v5⟩ := hv
      exact ⟨⟨c', hK s₀ s t' h₀ hk c' (fun x _ => by rw [hm']), by rw [hm']; exact hR⟩, v1, v4, v5, v3⟩
  · -- the call
    intro s₀ s h₀ hM
    have ⟨⟨hc, hk, hR⟩, _, _, _, _, hbx⟩ := hM
    obtain ⟨hcl, _, _, _, _, hfo⟩ := hb s₀ h₀
    refine fin_frame hH (hargs s₀ s h₀ hM) fun s' af hpost => ?_
    have hstk : Pbkdf2.Stream.X86.stk s = E.KB s₀ := by show below (s.gpr .esp) 48 = _; rw [E.espB h₀ hc]
    have c' : E.C s₀ (s'.setReg .ebx (E.S s₀)) := E.ctx_afterB h₀ hc af fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [E.stA_eq h₀, hS]; exact E.wFree h₀ (Nat.le_refl _) (by omega_arith)
      · rw [hF, hO s₀ h₀]; exact hfo
      · rw [E.wkA_eq h₀]; exact E.wFree h₀ (by omega_arith) (by omega_arith)
    refine ⟨by rw [af.cs .ebx (by decide)]; exact hbx, c', hK s₀ _ _ h₀ hk c' (af.frame.sub fun r hr => ?_), ?_⟩
    · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [E.stA_eq h₀, hS]; exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
      · rw [hF, hO s₀ h₀]; exact ⟨_, by simp, fun _ h => h⟩
      · rw [E.wkA_eq h₀]
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Offset.sub _ (Nat.le_refl _) (by omega_arith)⟩
      · rw [hstk]; exact ⟨_, by simp, fun _ h => h⟩
    · have hl : (P s₀).length < 2 ^ 64 := by rw [hP s₀ h₀]; omega_arith
      have := hpost (P s₀) (by rw [E.stA_eq h₀]; exact hR) hl
        (by rw [Pbkdf2.Stream.X86.zero_append_ofNat hcl, hP s₀ h₀])
      rw [hF, hD, hO s₀ h₀, hhash, List.take_of_length_le (by rw [Spec.Sha256.bytesAt, List.length_map,
        List.length_range])] at this
      exact this
  · -- two runs of the call
    intro s₀ s₀' h₀ h₀' hq
    obtain ⟨eS, eE, _⟩ := E.pub h₀ h₀' hq
    obtain ⟨ec, eO⟩ := hpub s₀ s₀' h₀ h₀' hq
    refine fin_rel hH (sp := E.E s₀) fun s s' ⟨hM, hM'⟩ => ⟨hargs s₀ s h₀ hM, ?_, E.espB h₀ hM.1.1, ?_⟩
    · have := hargs s₀' s' h₀' hM'
      rw [← eS, ← ec, ← eO] at this
      exact this
    · rw [E.espB h₀' hM'.1.1, eE]

end

end HEnv

/-! ## The hash of pieces and `M′` -/

open VG.Impl.SlhDsa.X86.Shake (Arg)

/-- The taint checks of the arguments' blocks: the analysis does not look
at immediates, so each holds for any. -/
theorem tt_hdr (c : Nat) : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (updBlk [.mov .edi (.imm (BitVec.ofNat 32 c))]
    (Arg.set .edx (.scr Impl.SlhDsa.X86.Shake.oHdr)) [.mov .ecx (.imm 2)])) (.block [] 1024)).isSome = true := rfl
theorem tt_ctx (c : Nat) : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (updBlk [.mov .edi (.imm (BitVec.ofNat 32 c))]
    [.mov .edx (.mem (Impl.SlhDsa.X86.argAt 3))] [.mov .ecx (.mem (Impl.SlhDsa.X86.argAt 4))])) (.block [] 1024)).isSome =
    true := rfl
theorem tt_msg (c : Nat) : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (updBlk [.mov .edi (.mem (Impl.SlhDsa.X86.argAt 4)),
    .alu .add .edi (.imm (BitVec.ofNat 32 c))] [.mov .edx (.mem (Impl.SlhDsa.X86.argAt 1))]
    [.mov .ecx (.mem (Impl.SlhDsa.X86.argAt 2))])) (.block [] 1024)).isSome = true := rfl

namespace HEnv

variable (E : HEnv)

/-- A piece of the message: the argument `a` that sets its address `D s₀`
in `edx`, of `l` bytes, which are `V s₀` in every state of `C`, apart from
the hashes' state, working space and stack. -/
structure PieceOk (a : Arg) (l : Nat) (D : State → BitVec 32) (V : State → List Byte) : Prop where
  mv : E.Mv (a.set .edx) .edx D
  tt : ∀ c, (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (updBlk [.mov .edi (.imm (BitVec.ofNat 32 c))] (a.set .edx)
    [.mov .ecx (.imm (BitVec.ofNat 32 l))])) (.block [] 1024)).isSome = true
  len : l < 2 ^ 31
  pubD : ∀ s₀ s₀', E.Pre s₀ → E.Pre s₀' → E.Pub s₀ s₀' → D s₀ = D s₀'
  fit : ∀ s₀, E.Pre s₀ → (D s₀).toNat + l ≤ 2 ^ 32
  dst : ∀ s₀, E.Pre s₀ → Region.Disjoint ⟨(D s₀).setWidth 64, l⟩ (E.stR s₀)
  dwk : ∀ s₀, E.Pre s₀ → Region.Disjoint ⟨(D s₀).setWidth 64, l⟩ (E.wkR s₀)
  dkb : ∀ s₀, E.Pre s₀ → (E.KB s₀).Disjoint ⟨(D s₀).setWidth 64, l⟩
  cov : ∀ s₀ s, E.Pre s₀ → E.C s₀ s → Covers [⟨(D s₀).setWidth 64, l⟩] (s.rd ++ s.wr)
  vlen : ∀ s₀, E.Pre s₀ → (V s₀).length = l
  val : ∀ s₀ s, E.Pre s₀ → E.C s₀ s → bytesAt s.mem ((D s₀).setWidth 64) l = V s₀

/-- The context string or the message: the arguments `i` (its address) and
`j` (its length), whose bytes are `V s₀` in every state of `C`, apart from
the hashes' state, working space and stack. -/
structure DataOk (i j : Nat) (V : State → List Byte) : Prop where
  fit : ∀ s₀, E.Pre s₀ → (E.A s₀ i).toNat + (E.A s₀ j).toNat ≤ 2 ^ 32
  dst : ∀ s₀, E.Pre s₀ → Region.Disjoint ⟨(E.A s₀ i).setWidth 64, (E.A s₀ j).toNat⟩ (E.stR s₀)
  dwk : ∀ s₀, E.Pre s₀ → Region.Disjoint ⟨(E.A s₀ i).setWidth 64, (E.A s₀ j).toNat⟩ (E.wkR s₀)
  dkb : ∀ s₀, E.Pre s₀ → (E.KB s₀).Disjoint ⟨(E.A s₀ i).setWidth 64, (E.A s₀ j).toNat⟩
  cov : ∀ s₀ s, E.Pre s₀ → E.C s₀ s → Covers [⟨(E.A s₀ i).setWidth 64, (E.A s₀ j).toNat⟩] (s.rd ++ s.wr)
  vlen : ∀ s₀, E.Pre s₀ → (V s₀).length = (E.A s₀ j).toNat
  val : ∀ s₀ s, E.Pre s₀ → E.C s₀ s → bytesAt s.mem ((E.A s₀ i).setWidth 64) (E.A s₀ j).toNat = V s₀

/-- The output of `finalize`: the argument `dst` that sets its address
`Op s₀` in `edx`, 32 free bytes at `O s₀`, apart from the hashes' state,
working space and stack; `tt` the taint check of `finalize`'s block with
the count `cnt`. -/
structure OutOk (cnt : Nat → List Instr) (dst : Arg) (Op : State → BitVec 32) (O : State → Addr) : Prop where
  mv : E.Mv (dst.set .edx) .edx Op
  tt : ∀ c, (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (finBlk (cnt c) (dst.set .edx))) (.block [] 1024)).isSome = true
  pubO : ∀ s₀ s₀', E.Pre s₀ → E.Pre s₀' → E.Pub s₀ s₀' → Op s₀ = Op s₀'
  hO : ∀ s₀, E.Pre s₀ → (Op s₀).setWidth 64 = O s₀
  fit : ∀ s₀, E.Pre s₀ → (Op s₀).toNat + 32 ≤ 2 ^ 32
  dst : ∀ s₀, E.Pre s₀ → Region.Disjoint ⟨O s₀, 32⟩ (E.stR s₀)
  dwk : ∀ s₀, E.Pre s₀ → Region.Disjoint ⟨O s₀, 32⟩ (E.wkR s₀)
  dkb : ∀ s₀, E.Pre s₀ → (E.KB s₀).Disjoint ⟨O s₀, 32⟩
  free : ∀ s₀, E.Pre s₀ → E.Free s₀ ⟨O s₀, 32⟩
  cov : ∀ s₀ s, E.Pre s₀ → E.C s₀ s → Covers [⟨O s₀, 32⟩] s.wr

section
variable {H : Impl.Pbkdf2.Stream.X86.Hash} (hH : HashOK H) (hS : H.S = 96) (hWb : hH.Wb ≤ 160)

theorem toNat_ofNat32 {n : Nat} (h : n < 2 ^ 32) : (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem ofNat_toNat32 (x : BitVec 32) : BitVec.ofNat 32 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_ofNat32 x.isLt]

theorem add_ofNat32 (x : BitVec 32) {c : Nat} (h : c + x.toNat < 2 ^ 32) :
    x + BitVec.ofNat 32 c = BitVec.ofNat 32 (c + x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_ofNat32 (by omega_arith), toNat_ofNat32 h, Nat.mod_eq_of_lt (by omega_arith)]
  omega_arith

theorem pieces_len (qs : List (Arg × Nat × (State → BitVec 32) × (State → List Byte)))
    (hq : ∀ q ∈ qs, E.PieceOk q.1 q.2.1 q.2.2.1 q.2.2.2) {s₀ : State} (h₀ : E.Pre s₀) :
    (qs.flatMap fun q => q.2.2.2 s₀).length = (qs.map (·.2.1)).sum := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.flatMap_cons, List.length_append, (hq q (List.mem_cons_self ..)).vlen s₀ h₀,
      ih fun q' h' => hq q' (List.mem_cons_of_mem _ h'), List.map_cons, List.sum_cons]

include hS hWb in
/-- `update` with the pieces `qs`, after `Pf s₀` of `c` bytes, then `k`. -/
theorem pieces_piece {f : Impl.SlhDsa.X86.Sha2.Fns} (hf : f.hs = H) {K : State → State → Prop} {O : State → Addr}
    (hK : ∀ s₀ s s', E.Pre s₀ → K s₀ s → E.C s₀ s' → Frame (E.HF s₀ (O s₀)) s.mem s'.mem → K s₀ s')
    (qs : List (Arg × Nat × (State → BitVec 32) × (State → List Byte))) (c : Nat) (Pf : State → List Byte)
    {k : Prog isa} {B : State → State → Prop}
    (hq : ∀ q ∈ qs, E.PieceOk q.1 q.2.1 q.2.2.1 q.2.2.2) (hsum : c + (qs.map (·.2.1)).sum < 2 ^ 31)
    (hPf : ∀ s₀, E.Pre s₀ → (Pf s₀).length = c)
    (hk : Piece E.Pre E.Pub (E.HA hH K fun s₀ => Pf s₀ ++ qs.flatMap fun q => q.2.2.2 s₀) B k) :
    Piece E.Pre E.Pub (E.HA hH K Pf) B (Impl.SlhDsa.X86.Sha2.sPieces f c (qs.map fun q => (q.1, q.2.1)) k) := by
  subst hf
  induction qs generalizing c Pf with
  | nil =>
    simp only [List.map_nil, Impl.SlhDsa.X86.Sha2.sPieces]
    exact hk.mono (fun s₀ s _ h => by simpa only [List.flatMap_nil, List.append_nil] using h) fun _ _ _ h => h
  | cons q qs ih =>
    obtain ⟨a, l, D, V⟩ := q
    have hp := hq (a, l, D, V) (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons] at hsum
    simp only [List.map_cons, Impl.SlhDsa.X86.Sha2.sPieces]
    have hl := hp.len
    refine Piece.seq (E.upd_piece hH hS hWb hK (fun _ => c) D (fun _ => l)
      (E.mv_imm (by decide) (by decide) _) hp.mv (E.mv_imm (by decide) (by decide) _) (hp.tt c)
      (fun s₀ s₀' h₀ h₀' hq' => ⟨rfl, hp.pubD s₀ s₀' h₀ h₀' hq', rfl⟩)
      (fun s₀ h₀ => ⟨by omega_arith, by omega_arith, hp.fit s₀ h₀, hp.dst s₀ h₀, hp.dwk s₀ h₀, hp.dkb s₀ h₀⟩)
      hp.cov Pf V hPf hp.val) ?_
    refine ih (c + l) (fun s₀ => Pf s₀ ++ V s₀) (fun q hq' => hq q (List.mem_cons_of_mem _ hq')) (by omega_arith)
      (fun s₀ h₀ => by rw [List.length_append, hPf s₀ h₀, hp.vlen s₀ h₀]) (hk.mono ?_ fun _ _ _ h => h)
    intro s₀ s _ h
    simpa only [List.flatMap_cons, List.append_assoc] using h

include hS hWb in
/-- `hashM`: SHA-256 of the pieces `qs`, then of `M′` (the two bytes at
`oHdr`, the context string and the message), to the 32 bytes at `O s₀`. -/
theorem hashM_piece {f : Impl.SlhDsa.X86.Sha2.Fns} (hf : f.hs = H) (hF : H.F = 32) (hD : H.D = 32)
    (hhash : ∀ x, hH.SH.H.hash x = Spec.Sha256.hash x) {K : State → State → Prop} {O : State → Addr}
    (hK : ∀ s₀ s s', E.Pre s₀ → K s₀ s → E.C s₀ s' → Frame (E.HF s₀ (O s₀)) s.mem s'.mem → K s₀ s')
    (qs : List (Arg × Nat × (State → BitVec 32) × (State → List Byte)))
    (hq : ∀ q ∈ qs, E.PieceOk q.1 q.2.1 q.2.2.1 q.2.2.2) (hsum : (qs.map (·.2.1)).sum + 2 < 2 ^ 31)
    {Hdr Ctx Msg : State → List Byte}
    (hh : E.PieceOk (.scr Impl.SlhDsa.X86.Shake.oHdr) 2 (fun s₀ => E.S s₀ + BitVec.ofNat 32 Impl.SlhDsa.X86.Shake.oHdr)
      Hdr)
    (hc : E.DataOk 3 4 Ctx) (hm : E.DataOk 1 2 Msg)
    (hlen : ∀ s₀, E.Pre s₀ → (qs.map (·.2.1)).sum + 2 + (E.A s₀ 4).toNat + (E.A s₀ 2).toNat < 2 ^ 32)
    {dst : Arg} {Op : State → BitVec 32}
    (ho : E.OutOk (fun c => [.mov .eax (.mem (Impl.SlhDsa.X86.argAt 4)), .alu .add .eax (.mem (Impl.SlhDsa.X86.argAt 2)),
      .alu .add .eax (.imm (BitVec.ofNat 32 c))]) dst Op O) :
    Piece E.Pre E.Pub (fun s₀ s => E.C s₀ s ∧ K s₀ s)
      (fun s₀ s => E.C s₀ s ∧ K s₀ s ∧ bytesAt s.mem (O s₀) 32 =
        Spec.Sha256.hash ((qs.flatMap fun q => q.2.2.2 s₀) ++ Hdr s₀ ++ Ctx s₀ ++ Msg s₀))
      (Impl.SlhDsa.X86.Sha2.hashM f (qs.map fun q => (q.1, q.2.1)) dst) := by
  have es : ((qs.map fun q => (q.1, q.2.1)).map Prod.snd).sum = (qs.map (·.2.1)).sum := by
    simp only [List.map_map, Function.comp_def]
  unfold Impl.SlhDsa.X86.Sha2.hashM
  simp only [es]
  generalize hcs : (qs.map (·.2.1)).sum = c at hsum hlen
  have hPl : ∀ s₀, E.Pre s₀ → (qs.flatMap fun q => q.2.2.2 s₀).length = c := fun s₀ h₀ => by
    rw [← hcs]; exact E.pieces_len qs hq h₀
  have hHl : ∀ s₀, E.Pre s₀ → (Hdr s₀).length = 2 := hh.vlen
  have hn4 : ∀ s₀, E.Pre s₀ → (E.A s₀ 4).toNat < 2 ^ 32 := fun s₀ _ => (E.A s₀ 4).isLt
  have hn2 : ∀ s₀, E.Pre s₀ → (E.A s₀ 2).toNat < 2 ^ 32 := fun s₀ _ => (E.A s₀ 2).isLt
  have hK' : ∀ s₀ s s', E.Pre s₀ → K s₀ s → E.C s₀ s' → Frame (E.HF s₀ (O s₀)) s.mem s'.mem → K s₀ s' := hK
  subst hf
  -- `init`
  refine Piece.seq (E.init_piece hH hS hK) ?_
  -- the pieces
  refine E.pieces_piece hH hS hWb rfl hK qs 0 (fun _ => []) (fun q h => hq q h) (by omega_arith) (fun _ _ => rfl) ?_
  -- the two bytes
  refine Piece.seq (E.upd_piece hH hS hWb hK' (fun _ => c) _ (fun _ => 2) (E.mv_imm (by decide) (by decide) _) hh.mv
    (E.mv_imm (by decide) (by decide) _) (tt_hdr c) (fun s₀ s₀' h₀ h₀' hq' => ⟨rfl, hh.pubD s₀ s₀' h₀ h₀' hq', rfl⟩)
    (fun s₀ h₀ => ⟨by omega_arith, by decide, hh.fit s₀ h₀, hh.dst s₀ h₀, hh.dwk s₀ h₀, hh.dkb s₀ h₀⟩) hh.cov
    _ Hdr (fun s₀ h₀ => by rw [List.nil_append, hPl s₀ h₀]) hh.val) ?_
  -- the context string
  refine Piece.seq (E.upd_piece hH hS hWb hK' (fun _ => c + 2) (fun s₀ => E.A s₀ 3) (fun s₀ => (E.A s₀ 4).toNat)
    (E.mv_imm (by decide) (by decide) _) (E.mv_arg (by decide) (by decide) (by decide))
    (E.mv_congr (E.mv_arg (by decide) (by decide) (by decide)) fun s₀ _ => (ofNat_toNat32 _).symm) (tt_ctx (c + 2))
    (fun s₀ s₀' h₀ h₀' hq' => by
      obtain ⟨-, -, eA⟩ := E.pub h₀ h₀' hq'
      exact ⟨rfl, eA 3 (by decide), by rw [eA 4 (by decide)]⟩)
    (fun s₀ h₀ => ⟨by omega_arith, hn4 s₀ h₀, hc.fit s₀ h₀, hc.dst s₀ h₀, hc.dwk s₀ h₀, hc.dkb s₀ h₀⟩) hc.cov
    _ Ctx (fun s₀ h₀ => by rw [List.length_append, List.nil_append, hPl s₀ h₀, hHl s₀ h₀]) hc.val) ?_
  -- the message
  refine Piece.seq (E.upd_piece hH hS hWb hK' (fun s₀ => c + 2 + (E.A s₀ 4).toNat) (fun s₀ => E.A s₀ 1)
    (fun s₀ => (E.A s₀ 2).toNat)
    (E.mv_congr (E.mv_argAdd (by decide) (by decide) (by decide) _) fun s₀ h₀ => by
      rw [add_ofNat32 _ (by have := hlen s₀ h₀; omega_arith)])
    (E.mv_arg (by decide) (by decide) (by decide))
    (E.mv_congr (E.mv_arg (by decide) (by decide) (by decide)) fun s₀ _ => (ofNat_toNat32 _).symm) (tt_msg (c + 2))
    (fun s₀ s₀' h₀ h₀' hq' => by
      obtain ⟨-, -, eA⟩ := E.pub h₀ h₀' hq'
      exact ⟨by rw [eA 4 (by decide)], eA 1 (by decide), by rw [eA 2 (by decide)]⟩)
    (fun s₀ h₀ => ⟨by have := hlen s₀ h₀; omega_arith, hn2 s₀ h₀, hm.fit s₀ h₀, hm.dst s₀ h₀, hm.dwk s₀ h₀,
      hm.dkb s₀ h₀⟩) hm.cov
    _ Msg (fun s₀ h₀ => by
      rw [List.length_append, List.length_append, List.nil_append, hPl s₀ h₀, hHl s₀ h₀,
        hc.vlen s₀ h₀]) hm.val) ?_
  -- `finalize`
  refine (E.fin_piece hH hS hWb hK' hF hD hhash (fun s₀ => c + 2 + (E.A s₀ 4).toNat + (E.A s₀ 2).toNat) Op
    (E.mv_congr (E.mv_argSum (by decide) (by decide) (by decide) (by decide) _) fun s₀ h₀ => by
      have := hlen s₀ h₀
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, toNat_ofNat32 (by omega_arith), toNat_ofNat32 (by omega_arith)]
      omega_arith)
    ho.mv (ho.tt (c + 2))
    (fun s₀ s₀' h₀ h₀' hq' => by
      obtain ⟨-, -, eA⟩ := E.pub h₀ h₀' hq'
      exact ⟨by rw [eA 4 (by decide), eA 2 (by decide)], ho.pubO s₀ s₀' h₀ h₀' hq'⟩) ho.hO
    (fun s₀ h₀ => ⟨by have := hlen s₀ h₀; omega_arith, ho.fit s₀ h₀, ho.dst s₀ h₀, ho.dwk s₀ h₀, ho.dkb s₀ h₀,
      ho.free s₀ h₀⟩) ho.cov _ (fun s₀ h₀ => ?_)).mono (fun _ _ _ h => h) fun s₀ s _ h => ?_
  · simp only [List.length_append, List.nil_append, hPl s₀ h₀, hHl s₀ h₀, hc.vlen s₀ h₀, hm.vlen s₀ h₀]
  · simpa only [List.nil_append] using h

end

/-! ## Pinned environments -/

section
variable {R : State → Region} {V : State → List Byte}
  {hw : ∀ s₀, E.Pre s₀ → Region.Disjoint ⟨E.sat s₀ oHs, hashLen⟩ (R s₀)}
  {hk : ∀ s₀, E.Pre s₀ → (E.KB s₀).Disjoint (R s₀)} {hn : ∀ s₀, (R s₀).len ≤ 2 ^ 64}

theorem Mv.pin {is : List Instr} {d : Reg} {v : State → BitVec 32} (h : E.Mv is d v) :
    (E.pin R V hw hk hn).Mv is d v :=
  ⟨h.1, h.2.1, fun s₀ t h₀ hc => h.2.2 s₀ t h₀ hc.1⟩

theorem PieceOk.pin {a : Arg} {l : Nat} {D : State → BitVec 32} {W : State → List Byte} (h : E.PieceOk a l D W) :
    (E.pin R V hw hk hn).PieceOk a l D W :=
  ⟨Mv.pin E h.mv, h.tt, h.len, h.pubD, h.fit, h.dst, h.dwk, h.dkb, fun s₀ s h₀ hc => h.cov s₀ s h₀ hc.1, h.vlen,
    fun s₀ s h₀ hc => h.val s₀ s h₀ hc.1⟩

theorem DataOk.pin {i j : Nat} {W : State → List Byte} (h : E.DataOk i j W) : (E.pin R V hw hk hn).DataOk i j W :=
  ⟨h.fit, h.dst, h.dwk, h.dkb, fun s₀ s h₀ hc => h.cov s₀ s h₀ hc.1, h.vlen, fun s₀ s h₀ hc => h.val s₀ s h₀ hc.1⟩

theorem OutOk.pin {cnt : Nat → List Instr} {dst : Arg} {Op : State → BitVec 32} {O : State → Addr}
    (h : E.OutOk cnt dst Op O) (hd : ∀ s₀, E.Pre s₀ → Region.Disjoint ⟨O s₀, 32⟩ (R s₀)) :
    (E.pin R V hw hk hn).OutOk cnt dst Op O :=
  ⟨Mv.pin E h.mv, h.tt, h.pubO, h.hO, h.fit, h.dst, h.dwk, h.dkb, fun s₀ h₀ => ⟨h.free s₀ h₀, hd s₀ h₀⟩,
    fun s₀ s h₀ hc => h.cov s₀ s h₀ hc.1⟩

end

end HEnv

end VG.Proof.SlhDsa.X86.Sha2Hash
