module

public import VerifiedGarbage.Spec.SlhDsa.Contract
public import VerifiedGarbage.TCB.X86.Target
public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.MlKem.X86.Leaf
public import VerifiedGarbage.Proof.Framework.X86.Wp
public import VerifiedGarbage.Impl.SlhDsa.X86.Layout
public import VerifiedGarbage.Proof.SlhDsa.X86.Contracts
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Bswap
public import VerifiedGarbage.Proof.SlhDsa.X86.XmssTBase
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Framework.Contract

-- separate module: the entry state's facts and the tools every piece of verify uses; apart so that editing a later piece does not re-elaborate them

/-!
# SLH-DSA (SHAKE) on x86 (32-bit), `verify`: the contract, a fact at a time

`verifyContract p X86.abi stack`'s precondition (`VPre`) and public data
(`VPub`), spelled out from `Sig.contract`: the eight arguments on the stack,
`pk`, `msg`, `msg_len`, `ctx`, `ctx_len`, `sig`, `sig_len` and `scratch`.
Verification may leak its inputs, so two runs with the same public data
read the same public key, message, context string and signature
(`VPub.inputs`). The parameter sets the proof is for (`PS3`, and with
SLH-DSA-SHA2-128s, whose verification shares all but the digest, `PSV`),
with `vstk p` bytes of stack (92 for SHAKE, 100 for SHA2).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.VerifyTop

open VG VG.X86
open VG VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece P0 frameR retR)
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)

/-- SHAKE-128s, SHAKE-128f and SHAKE-256s. -/
def PS3 (p : Params) : Prop := p = shake_128s ∨ p = shake_128f ∨ p = shake_256s

/-- The parameter sets whose verification shares the code around the digest:
SHAKE's and SLH-DSA-SHA2-128s (`Impl.SlhDsa.X86.FnSha2.verifyBody`). -/
def PSV (p : Params) : Prop := PS3 p ∨ p = sha2_128s

/-- The bytes of stack below the stack pointer verification uses: 92 for
SHAKE, and 100 for SHA2, whose `thash4` takes 8 bytes more. -/
def vstk (p : Params) : Nat :=
  match p.family with
  | .shake => 92
  | .sha2 => 100

theorem vstk_ge (p : Params) : 92 ≤ vstk p := by unfold vstk; split <;> decide
theorem vstk_le (p : Params) : vstk p ≤ 100 := by unfold vstk; split <;> decide
theorem vstk_shake {p : Params} (h : p.family = .shake) : vstk p = 92 := by simp only [vstk, h]

section
variable (s : State)

/-- Argument `i`, a pointer to `n` bytes. -/
abbrev aR (i n : Nat) : Region := ⟨(arg s i).setWidth 64, n⟩
abbrev msgRg : Region := ⟨(arg s 1).setWidth 64, (arg s 2).toNat⟩
abbrev ctxRg : Region := ⟨(arg s 3).setWidth 64, (arg s 4).toNat⟩
abbrev sigRg : Region := ⟨(arg s 5).setWidth 64, (arg s 6).toNat⟩
/-- The `n` bytes of arguments. -/
abbrev sArgs (n : Nat) : Region := ⟨argAddr s 0, n⟩
/-- The return address. -/
abbrev sRet : Region := ⟨(s.gpr .esp).setWidth 64, 4⟩
/-- The `n` bytes of stack the contract gives. -/
abbrev sStk (n : Nat) : Region := ⟨(s.gpr .esp).setWidth 64 - BitVec.ofNat 64 n, n⟩

end

/-- The size of `scratch`. -/
abbrev scrLen : Nat := scratchWords * 8

/-- The precondition of `verifyContract p X86.abi stack`. -/
structure VPre (p : Params) (stack : Nat) (s : State) : Prop where
  sp : stack ≤ (s.gpr .esp).toNat
  spA : (s.gpr .esp).toNat + 4 + 32 ≤ 2 ^ 32
  rd : s.rd = [aR s 0 p.pkLen, msgRg s, ctxRg s, sigRg s]
  wr : s.wr = [aR s 7 scrLen, sArgs s 32]
  pkScr : (aR s 0 p.pkLen).Disjoint (aR s 7 scrLen)
  pkArgs : (aR s 0 p.pkLen).Disjoint (sArgs s 32)
  msgScr : (msgRg s).Disjoint (aR s 7 scrLen)
  msgArgs : (msgRg s).Disjoint (sArgs s 32)
  ctxScr : (ctxRg s).Disjoint (aR s 7 scrLen)
  ctxArgs : (ctxRg s).Disjoint (sArgs s 32)
  sigScr : (sigRg s).Disjoint (aR s 7 scrLen)
  sigArgs : (sigRg s).Disjoint (sArgs s 32)
  scrArgs : (aR s 7 scrLen).Disjoint (sArgs s 32)
  rPk : (sRet s).Disjoint (aR s 0 p.pkLen)
  rMsg : (sRet s).Disjoint (msgRg s)
  rCtx : (sRet s).Disjoint (ctxRg s)
  rSig : (sRet s).Disjoint (sigRg s)
  rScr : (sRet s).Disjoint (aR s 7 scrLen)
  rArgs : (sRet s).Disjoint (sArgs s 32)
  kPk : (sStk s stack).Disjoint (aR s 0 p.pkLen)
  kMsg : (sStk s stack).Disjoint (msgRg s)
  kCtx : (sStk s stack).Disjoint (ctxRg s)
  kSig : (sStk s stack).Disjoint (sigRg s)
  kScr : (sStk s stack).Disjoint (aR s 7 scrLen)
  kArgs : (sStk s stack).Disjoint (sArgs s 32)
  nPk : (arg s 0).toNat + p.pkLen ≤ 2 ^ 32
  nMsg : (arg s 1).toNat + (arg s 2).toNat ≤ 2 ^ 32
  nCtx : (arg s 3).toNat + (arg s 4).toNat ≤ 2 ^ 32
  nSig : (arg s 5).toNat + (arg s 6).toNat ≤ 2 ^ 32
  nScr : (arg s 7).toNat + scrLen ≤ 2 ^ 32

theorem vPre_of {p : Params} {stack : Nat} (hs : 0 < stack) {s : State} (h : (verifyContract p X86.abi stack).pre s) :
    VPre p stack s := by
  obtain ⟨k, rfl⟩ : ∃ k, stack = k + 1 := ⟨stack - 1, by omega⟩
  sig_pre [verifyContract, verifySig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22,
    a23, a24, a25, a26, a27, a28, a29, a30⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22,
    a23, a24, a25, a26, a27, a28, a29, a30⟩

/-! ## The public data -/

section
variable (p : Params) (s : State)

/-- The inputs, as the state holds them. -/
def pkB : List Byte := bytesAt s.mem ((arg s 0).setWidth 64) p.pkLen
def msgB : List Byte := bytesAt s.mem ((arg s 1).setWidth 64) (arg s 2).toNat
def ctxB : List Byte := bytesAt s.mem ((arg s 3).setWidth 64) (arg s 4).toNat
def sigB : List Byte := bytesAt s.mem ((arg s 5).setWidth 64) (arg s 6).toNat

end

/-- The public data of `verifyContract p X86.abi stack`. -/
structure VPub (p : Params) (s s' : State) : Prop where
  esp : s.gpr .esp = s'.gpr .esp
  leak : leakBytes (pkB p s ++ msgB s ++ ctxB s ++ sigB s) = leakBytes (pkB p s' ++ msgB s' ++ ctxB s' ++ sigB s')
  args : ∀ i < 8, arg s i = arg s' i

theorem vpub_of {p : Params} {stack : Nat} {s s' : State} (h : (verifyContract p X86.abi stack).pub s s') :
    VPub p s s' := by
  sig_pub [verifyContract, verifySig, X86.abi, X86.argSlots, X86.argVal, X86.argBytes] at h
  obtain ⟨e₁, e₂, a0, a1, a2, a3, a4, a5, a6, a7⟩ := h
  refine ⟨e₁, e₂, fun i hi => ?_⟩
  match i, hi with
  | 0, _ => exact a0
  | 1, _ => exact a1
  | 2, _ => exact a2
  | 3, _ => exact a3
  | 4, _ => exact a4
  | 5, _ => exact a5
  | 6, _ => exact a6
  | 7, _ => exact a7

theorem leakBytes_inj : ∀ {a b : List Byte}, leakBytes a = leakBytes b → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [leakBytes] at h
  | _ :: _, [], h => by simp [leakBytes] at h
  | x :: a, y :: b, h => by
    simp only [leakBytes, List.map_cons, List.cons.injEq] at h
    rw [BitVec.eq_of_toNat_eq h.1, leakBytes_inj (a := a) (b := b) h.2]

/-- Two runs with the same public data read the same inputs. -/
theorem VPub.inputs {p : Params} {s s' : State} (h : VPub p s s') :
    pkB p s = pkB p s' ∧ msgB s = msgB s' ∧ ctxB s = ctxB s' ∧ sigB s = sigB s' := by
  have e := leakBytes_inj h.leak
  have l : ∀ (m : Mem) (a : Addr) (n : Nat), (bytesAt m a n).length = n := fun _ _ _ => by simp [bytesAt]
  have e2 : (arg s 2).toNat = (arg s' 2).toNat := by rw [h.args 2 (by decide)]
  have e4 : (arg s 4).toNat = (arg s' 4).toNat := by rw [h.args 4 (by decide)]
  have e6 : (arg s 6).toNat = (arg s' 6).toNat := by rw [h.args 6 (by decide)]
  obtain ⟨e₁, e₂⟩ := List.append_inj e (by simp only [pkB, msgB, ctxB, List.length_append, l, e2, e4])
  obtain ⟨e₃, e₄⟩ := List.append_inj e₁ (by simp only [pkB, msgB, List.length_append, l, e2])
  obtain ⟨e₅, e₆⟩ := List.append_inj e₃ (by simp only [pkB, l])
  exact ⟨e₅, e₆, e₄, e₂⟩


/-! ## The entry, and the body's states -/

section
variable (p : Params) (s₀ : State)

/-- `scratch`, as an address, and its region. -/
abbrev SA : Addr := (arg s₀ 7).setWidth 64
abbrev scR : Region := aR s₀ 7 scrLen
/-- The stack the body's calls use, below the leaf's frame. -/
abbrev cStk : Region := below (s₀.gpr .esp - 16) (vstk p - 16)
/-- What the body may change: `scratch` and the calls' stack. -/
def W : List Region := [scR s₀, cStk p s₀]

end

/-- The entry state of a run the proof is for. -/
structure Ent (p : Params) (s₀ : State) : Prop where
  pre : VPre p (vstk p) s₀
  ps : PSV p

/-- The body's states, from the leaf's push on: `esp`, the permissions, and
memory changed only in `W`. -/
structure Ctx (p : Params) (s₀ s : State) : Prop where
  sp : s.gpr .esp = s₀.gpr .esp - 16
  rd : s.rd = s₀.rd
  wr : s.wr = frameR s₀ :: s₀.wr
  fr : Frame (W p s₀) (P0 s₀).mem s.mem

theorem Ctx.init (p : Params) (s₀ : State) : Ctx p s₀ (P0 s₀) :=
  ⟨Proof.MlKem.X86.P0_esp s₀, pushed_rd _ _, Proof.MlKem.X86.P0_wr s₀, Frame.refl _ _⟩

theorem Ctx.step {p : Params} {s₀ s s' : State} (hc : Ctx p s₀ s) (hs : s'.gpr .esp = s.gpr .esp) (hrd : s'.rd = s.rd)
    (hwr : s'.wr = s.wr) {rs : List Region} (hf : Frame rs s.mem s'.mem)
    (hsub : ∀ r ∈ rs, ∃ R ∈ W p s₀, Region.Sub r R) : Ctx p s₀ s' :=
  ⟨by rw [hs, hc.sp], by rw [hrd, hc.rd], by rw [hwr, hc.wr], hc.fr.trans (hf.sub hsub)⟩

/-- Code that writes only registers. -/
theorem Ctx.regs {p : Params} {s₀ s s' : State} (hc : Ctx p s₀ s) (hs : s'.gpr .esp = s.gpr .esp) (hrd : s'.rd = s.rd)
    (hwr : s'.wr = s.wr) (hm : s'.mem = s.mem) : Ctx p s₀ s' :=
  hc.step (rs := []) hs hrd hwr (by rw [hm]; exact Frame.refl _ _) fun _ h => absurd h List.not_mem_nil

namespace Ent
variable {p : Params} {s₀ : State} (he : Ent p s₀)
include he

theorem sp : vstk p ≤ (s₀.gpr .esp).toNat := he.pre.sp
theorem sp92 : 92 ≤ (s₀.gpr .esp).toNat := Nat.le_trans (vstk_ge p) he.pre.sp
theorem spA : (s₀.gpr .esp).toNat + 36 ≤ 2 ^ 32 := he.pre.spA
theorem fit : (arg s₀ 7).toNat + 65536 ≤ 2 ^ 32 := he.pre.nScr

theorem stk_eq : sStk s₀ (vstk p) = below (s₀.gpr .esp) (vstk p) := by
  simp only [sStk, below]; rw [Taint.sub_setWidth he.sp]

theorem frameSub : Region.Sub (frameR s₀) (below (s₀.gpr .esp) (vstk p)) :=
  below_sub (by have := vstk_ge p; omega) he.sp

theorem cStkSub : Region.Sub (cStk p s₀) (below (s₀.gpr .esp) (vstk p)) :=
  Proof.SlhDsa.X86.XmssT.below_in (k := 16) (by have := vstk_ge p; omega) he.sp

/-- A part of the stack the contract gives is apart from a region it is apart from. -/
theorem stkD {r : Region} (hr : (sStk s₀ (vstk p)).Disjoint r) {q : Region} (hq : Region.Sub q (below (s₀.gpr .esp) (vstk p))) :
    q.Disjoint r := by
  rw [he.stk_eq] at hr; exact hr.sub_left hq

theorem frame_cStk : (frameR s₀).Disjoint (cStk p s₀) := by
  show Region.Disjoint ⟨(s₀.gpr .esp - BitVec.ofNat 32 16).setWidth 64, 16⟩
    ⟨(s₀.gpr .esp - 16 - BitVec.ofNat 32 (vstk p - 16)).setWidth 64, vstk p - 16⟩
  rw [Proof.SlhDsa.X86.XmssT.sub16]
  have := he.sp; have := vstk_ge p
  have := vstk_ge p
  exact Proof.SlhDsa.X86.XmssT.bdisj (by omega) (by omega) (.inr (by omega)) (by omega) (by omega)

theorem ret_stk : (sRet s₀).Disjoint (below (s₀.gpr .esp) (vstk p)) := by
  show Region.Disjoint ⟨(s₀.gpr .esp).setWidth 64, 4⟩
    ⟨(s₀.gpr .esp - BitVec.ofNat 32 (vstk p)).setWidth 64, vstk p⟩
  rw [Taint.sub_setWidth he.sp]
  have := (s₀.gpr .esp).isLt
  have := he.sp; have := vstk_ge p
  exact Offset.base_disjoint_below _ (by omega)

/-- `W` is apart from the leaf's frame and the return address. -/
theorem wApart : ∀ r ∈ W p s₀, (frameR s₀).Disjoint r ∧ (retR s₀).Disjoint r := by
  intro r hr
  simp only [W, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨he.stkD he.pre.kScr he.frameSub, he.pre.rScr⟩
  · exact ⟨he.frame_cStk, he.ret_stk.sub_right he.cStkSub⟩

/-- A region apart from `scratch` and the stack is apart from everything the body changes. -/
theorem apartW {r : Region} (hs : (scR s₀).Disjoint r) (hk : (sStk s₀ (vstk p)).Disjoint r) :
    ∀ q ∈ W p s₀ ++ [frameR s₀], q.Disjoint r := by
  intro q hq
  simp only [W, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact hs
  · exact he.stkD hk he.cStkSub
  · exact he.stkD hk he.frameSub

end Ent

section
variable {p : Params} {s₀ s : State} (he : Ent p s₀) (hc : Ctx p s₀ s)
include he hc

/-- What the body changed, from the entry state. -/
theorem Ctx.frame0 : Frame (W p s₀ ++ [frameR s₀]) s₀.mem s.mem := by
  have hp := pushed_frame (rs := Impl.MlKem.X86.saveRegs) (s := s₀) (by decide)
    (by rw [Proof.MlKem.X86.saveRegs_len]; have := he.sp; have := vstk_ge p; omega)
  rw [Proof.MlKem.X86.saveRegs_len] at hp
  refine (hp.mono fun r hr => ?_).trans (hc.fr.mono fun r hr => List.mem_append_left _ hr)
  simp only [List.mem_singleton] at hr; subst hr; simp

/-- Bytes apart from `scratch` and the stack are as on entry. -/
theorem Ctx.bytes {a : Addr} {n : Nat} (hs : (scR s₀).Disjoint ⟨a, n⟩) (hk : (sStk s₀ (vstk p)).Disjoint ⟨a, n⟩)
    (hn : n ≤ 2 ^ 64) : bytesAt s.mem a n = bytesAt s₀.mem a n :=
  Proof.MlKem.bytesAt_frame (hc.frame0 he) (fun q hq => (he.apartW hs hk q hq).symm) hn

theorem Ctx.pk : bytesAt s.mem ((arg s₀ 0).setWidth 64) p.pkLen = pkB p s₀ :=
  hc.bytes he he.pre.pkScr.symm he.pre.kPk (by have := he.pre.nPk; omega)
theorem Ctx.msg : bytesAt s.mem ((arg s₀ 1).setWidth 64) (arg s₀ 2).toNat = msgB s₀ :=
  hc.bytes he he.pre.msgScr.symm he.pre.kMsg (by have := he.pre.nMsg; omega)
theorem Ctx.ctx : bytesAt s.mem ((arg s₀ 3).setWidth 64) (arg s₀ 4).toNat = ctxB s₀ :=
  hc.bytes he he.pre.ctxScr.symm he.pre.kCtx (by have := he.pre.nCtx; omega)
theorem Ctx.sig : bytesAt s.mem ((arg s₀ 5).setWidth 64) (arg s₀ 6).toNat = sigB s₀ :=
  hc.bytes he he.pre.sigScr.symm he.pre.kSig (by have := he.pre.nSig; omega)

/-- The arguments. -/
theorem Ctx.arg {i : Nat} (hi : i < 8) : s.mem.readW (argAddr s₀ i) 32 = arg s₀ i :=
  (hc.frame0 he).readW (r := sArgs s₀ 32) (Proof.MlKem.X86.arg_contains (n := 8) hi (by have := he.spA; omega))
    (fun q hq => (he.apartW he.pre.scrArgs he.pre.kArgs q hq).symm) (by decide)

theorem Ctx.argIn {i : Nat} (hi : i < 8) : InRegions (s.rd ++ s.wr) (argAddr s₀ i) 4 := by
  refine ⟨sArgs s₀ 32, List.mem_append_right _ ?_,
    Proof.MlKem.X86.arg_contains (n := 8) hi (by have := he.spA; omega)⟩
  rw [hc.wr, he.pre.wr]; simp

theorem Ctx.scrW : (⟨SA s₀, 65536⟩ : Region) ∈ s.wr := by
  rw [hc.wr, he.pre.wr]; simp [scrLen, scratchWords]

theorem Ctx.espNat : (s.gpr .esp).toNat = (s₀.gpr .esp).toNat - 16 := by
  rw [hc.sp]; exact sub_toNat (by have := he.sp; have := vstk_ge p; omega)

end

/-- Argument `i`, as the body addresses it. -/
theorem addr_arg {p : Params} {s₀ s : State} (hc : Ctx p s₀ s) (i : Nat) : addr (s.gpr .esp) (20 + 4 * i) = argAddr s₀ i := by
  rw [hc.sp]; exact Proof.SlhDsa.X86.XmssT.addr_arg s₀ i

/-- An address in `scratch`, as an instruction computes it from `ebx`. -/
theorem addr_scr {p : Params} {s₀ : State} (he : Ent p s₀) {o : Nat} (ho : o < 65536) :
    addr (arg s₀ 7) o = at' (SA s₀) o := Proof.SlhDsa.X86.XmssT.addr_scr he.fit ho

theorem in_scr {p : Params} {s₀ s : State} (he : Ent p s₀) (hc : Ctx p s₀ s) {o l : Nat} (h : o + l ≤ 65536) :
    InRegions s.wr (at' (SA s₀) o) l := Proof.SlhDsa.X86.XmssT.in_scr (hc.scrW he) h

theorem in_scr' {p : Params} {s₀ s : State} (he : Ent p s₀) (hc : Ctx p s₀ s) {o l : Nat} (h : o + l ≤ 65536) :
    InRegions (s.rd ++ s.wr) (at' (SA s₀) o) l := Proof.SlhDsa.X86.XmssT.in_scr' (hc.scrW he) h


/-! The tools below are those of the proofs of `sign` (`SignBase.lean`). -/

/-! ## Pieces -/

theorem exec_blockApp {a b : List Instr} {s s' : State} {t : List Leak} :
    Exec isa (.block (a ++ b)) s t s' ↔ Exec isa (.seq (.block a) (.block b)) s t s' := by
  constructor
  · intro h
    rw [Exec.block_iff, execBlock_append] at h
    cases ha : execBlock isa a s with
    | none => rw [ha] at h; cases h
    | some p =>
      rw [ha, Option.bind_some] at h
      cases hb : execBlock isa b p.1 with
      | none => rw [hb] at h; cases h
      | some q =>
        rw [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .seq (.block ha) (.block hb)
  · intro h
    cases h with
    | seq h₁ h₂ =>
      rw [Exec.block_iff] at h₁ h₂ ⊢
      rw [execBlock_append, h₁, Option.bind_some, h₂, Option.map_some]

namespace Piece

variable {Pre : State → Prop} {Pub : State → State → Prop}

/-- A block, as two. -/
theorem blockApp {A B : State → State → Prop} {a b : List Instr}
    (h : Piece Pre Pub A B (.seq (.block a) (.block b))) : Piece Pre Pub A B (.block (a ++ b)) where
  wp s₀ s h₀ ha := by
    obtain ⟨t, s', e, hb⟩ := h.wp s₀ s h₀ ha
    exact ⟨t, s', exec_blockApp.mpr e, hb⟩
  ct s₀ s₀' h₀ h₀' hp := fun s₁ s₂ t₁ t₂ s₁' s₂' hr e₁ e₂ =>
    h.ct s₀ s₀' h₀ h₀' hp s₁ s₂ t₁ t₂ s₁' s₂' hr (exec_blockApp.mp e₁) (exec_blockApp.mp e₂)

/-- A piece proven for each value of a public function of the entry state. -/
theorem cases {A B : State → State → Prop} {c : Prog isa} {α : Sort _} (f : State → α)
    (hf : ∀ s₀ s₀', Pre s₀ → Pre s₀' → Pub s₀ s₀' → f s₀ = f s₀')
    (h : ∀ v, Piece (fun s₀ => Pre s₀ ∧ f s₀ = v) Pub A B c) : Piece Pre Pub A B c where
  wp s₀ s h₀ ha := (h (f s₀)).wp s₀ s ⟨h₀, rfl⟩ ha
  ct s₀ s₀' h₀ h₀' hp := (h (f s₀)).ct s₀ s₀' ⟨h₀, rfl⟩ ⟨h₀', (hf _ _ h₀ h₀' hp).symm⟩ hp

/-- Nothing to run. -/
theorem skip {A B : State → State → Prop} (h : ∀ s₀ s, Pre s₀ → A s₀ s → B s₀ s) :
    Piece Pre Pub A B (.block []) :=
  Piece.taint [] (fun s₀ s h₀ ha => WP.block_nil (h s₀ s h₀ ha)) (fun _ _ _ _ _ _ _ _ _ _ hr => nomatch hr)
    (hc := .block [] 1) rfl

end Piece

/-! ## The taint analysis of blocks -/

/-- A block's check, with no intermediate taints. -/
theorem check_block (τ : VG.X86.Taint.T) (is : List Instr) (cs : Nat) :
    VG.X86.taint.check τ (.block is) (.block [] cs) = VG.X86.taint.checkBlock τ is := rfl

theorem checkBlock_app {M : ISA} {A : Taint M} {τ τ' : A.T} {a : List M.Instr} (h : A.checkBlock τ a = some τ')
    (b : List M.Instr) : A.checkBlock τ (a ++ b) = A.checkBlock τ' b := by
  induction a generalizing τ with
  | nil => cases Option.some.inj h; rfl
  | cons i a ih =>
    rw [List.cons_append, Taint.checkBlock_cons]
    rw [Taint.checkBlock_cons] at h
    cases hs : A.step τ i with
    | none => rw [hs] at h; cases h
    | some σ => rw [hs] at h; rw [Option.bind_some]; exact ih h

/-- Repeated parts that leave the taint as they found it. -/
theorem checkBlock_flatMap {M : ISA} {A : Taint M} {τ : A.T} {f : Nat → List M.Instr}
    (h : ∀ i, A.checkBlock τ (f i) = some τ) (w : Nat) (rest : List M.Instr) :
    A.checkBlock τ ((List.range w).flatMap f ++ rest) = A.checkBlock τ rest := by
  induction w generalizing rest with
  | zero => rfl
  | succ w ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc, ih, checkBlock_app (h w)]

/-- A copy of words keeps the taint, when `eax` is secret and the pointers
are public. -/
theorem checkBlock_copy {τ : VG.X86.taint.T} {t s : Reg}
    (h : ∀ d₁ d₂, VG.X86.taint.checkBlock τ
      [.mov .eax (.mem (Impl.MlKem.X86.at_ s d₁)), .store (Impl.MlKem.X86.at_ t d₂) .eax] = some τ)
    (d₂ d₁ w : Nat) (rest : List Instr) :
    VG.X86.taint.checkBlock τ (Impl.SlhDsa.X86.copyWords t d₂ s d₁ w ++ rest) =
      VG.X86.taint.checkBlock τ rest :=
  checkBlock_flatMap (fun _ => h _ _) w rest

/-! ## Single instructions -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `movzx d, byte [b + o]` -/
theorem wp_movzx8 {d b : Reg} {B : BitVec 32} {o : Nat} (hb : s.gpr b = B)
    (hin : InRegions (s.rd ++ s.wr) (addr B o) 1)
    (k : ∀ s', Upd s s' d ((s.mem (addr B o)).setWidth 32) → WP isa (.block is) s' Q) :
    WP isa (.block (.movzx8 d ⟨b, o⟩ :: is)) s Q :=
  cons (s' := s.setReg d _) (by simp only [exec, State.load8, ea_mk, hb, hin, ite_true, Option.map_some])
    (k _ (Upd.setReg _ _ _))

/-- `mov byte [b + o], r8` -/
theorem wp_store8 {b : Reg} {r : Reg8} {B : BitVec 32} {o : Nat} (hb : s.gpr b = B)
    (hout : InRegions s.wr (addr B o) 1)
    (k : ∀ s', Mupd s s' (s.mem.writeW (addr B o) ((s.gpr r.reg).setWidth 8)) → WP isa (.block is) s' Q) :
    WP isa (.block (.store8 ⟨b, o⟩ r :: is)) s Q := by
  refine cons (s' := { s with mem := s.mem.writeW (addr B o) ((s.gpr r.reg).setWidth 8) }) ?_
    (k _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  simp only [exec, State.store8, ea_mk, hb, hout, ite_true]

/-- `cmp d, [b + o]`: CF is `d < [b + o]` (unsigned), ZF is `d = [b + o]`. -/
theorem wp_cmpm {d b : Reg} {B : BitVec 32} {o : Nat} (hb : s.gpr b = B)
    (hin : InRegions (s.rd ++ s.wr) (addr B o) 4)
    (k : ∀ s', Fupd s s' → s'.cf = some (decide ((s.gpr d).toNat < (s.mem.readW (addr B o) 32).toNat)) →
      s'.zf = some (s.gpr d - s.mem.readW (addr B o) 32 == 0) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .cmp d (.mem ⟨b, o⟩) :: is)) s Q :=
  cons (s' := arithFlags s (s.gpr d - s.mem.readW (addr B o) 32)
      (decide ((s.gpr d).toNat < (s.mem.readW (addr B o) 32).toNat))
      (subOverflow (s.gpr d) (s.mem.readW (addr B o) 32) (s.gpr d - s.mem.readW (addr B o) 32)))
    (by simp only [exec, execAlu, readSrc_mem hb hin, Option.bind_some])
    (k _ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl)

/-- `and d, imm`, with ZF. -/
theorem wp_andiZ {d : Reg} {v : BitVec 32}
    (k : ∀ s', Upd s s' d (s.gpr d &&& v) → s'.zf = some (s.gpr d &&& v == 0) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .and d (.imm v) :: is)) s Q :=
  cons rfl (k _ (Upd.flags _ _ _ _ _ _) rfl)

/-- `add d, imm`, with CF. -/
theorem wp_addiC {d : Reg} {v : BitVec 32}
    (k : ∀ s', Upd s s' d (s.gpr d + v) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .add d (.imm v) :: is)) s Q :=
  wp_addi k

end

/-! ## Bytes of memory -/

theorem bytesAt_length' (m : Mem) (a : Addr) (n : Nat) : (bytesAt m a n).length = n := by simp [bytesAt]

theorem bytesAt_getD (m : Mem) (a : Addr) {n i : Nat} (hi : i < n) :
    (bytesAt m a n).getD i 0 = m (a + BitVec.ofNat 64 i) := by
  simp [bytesAt, List.getD_eq_getElem?_getD, hi]

theorem bytesAt_ext {m m' : Mem} {a a' : Addr} {n : Nat}
    (h : ∀ i < n, m' (a' + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i)) : bytesAt m' a' n = bytesAt m a n := by
  simp only [bytesAt]
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem bytesAt_eq_of {m : Mem} {a : Addr} {n : Nat} {L : List Byte} (hl : L.length = n)
    (h : ∀ i < n, m (a + BitVec.ofNat 64 i) = L.getD i 0) : bytesAt m a n = L := by
  apply List.ext_getElem (by rw [bytesAt_length', hl])
  intro i h₁ h₂
  rw [bytesAt_length'] at h₁
  have e := h i h₁
  simp only [bytesAt, List.getElem_map, List.getElem_range]
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some]

/-- Bytes a frame does not meet are unchanged. -/
theorem bytesAt_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {a : Addr} {n : Nat}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, n⟩ r) (hn : n ≤ 2 ^ 64) : bytesAt m' a n = bytesAt m a n :=
  bytesAt_ext fun _ hi => hf.bytes (R := ⟨a, n⟩) hd hn hi

/-- A word a frame does not meet is unchanged. -/
theorem readW_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {a : Addr}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, 4⟩ r) : m'.readW a 32 = m.readW a 32 :=
  hf.readW (Region.contains_self a 4) hd (by decide)

/-- Byte `i < 4` of a word store. -/
theorem writeW_byte (m : Mem) (a : Addr) (v : BitVec 32) {i : Nat} (hi : i < 4) :
    m.writeW a v (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  rw [Mem.readW_byte (m.writeW a v) a hi, Mem.readW_writeW_self32]

/-- A byte outside a word store. -/
theorem writeW_out (m : Mem) (a : Addr) (v : BitVec 32) {x : Addr} (hx : ¬ (x - a).toNat < 4) :
    m.writeW a v x = m x := by
  simp only [Mem.writeW, Mem.write, Nat.reduceDiv]
  exact ite_eq_right hx

/-- A byte store. -/
theorem writeB_self (m : Mem) (a : Addr) (v : Byte) : m.writeW a v a = v := by
  simp [Mem.writeW, Mem.write]

theorem writeB_out (m : Mem) (a : Addr) (v : Byte) {x : Addr} (hx : x ≠ a) : m.writeW a v x = m x := by
  simp only [Mem.writeW, Mem.write, Nat.reduceDiv]
  refine ite_eq_right fun h => hx ?_
  have : (x - a).toNat = 0 := by omega_using [h]
  have e : x - a = 0 := BitVec.eq_of_toNat_eq (by rw [this]; rfl)
  have := BitVec.sub_add_cancel x a
  rw [e] at this
  rw [← this]; exact BitVec.zero_add a

/-- The frame of a word store. -/
theorem frame_writeW (m : Mem) (a : Addr) {w : Nat} (v : BitVec w) : Frame [⟨a, w / 8⟩] m (m.writeW a v) :=
  (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (by
    simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; omega_arith)

/-- The four bytes a word store writes. -/
theorem bytesAt_writeW (m : Mem) (a : Addr) (v : BitVec 32) :
    bytesAt (m.writeW a v) a 4 = (List.range 4).map fun d => v.extractLsb' (8 * d) 8 := by
  simp only [bytesAt]
  exact List.map_congr_left fun d hd => writeW_byte _ _ _ (List.mem_range.mp hd)

/-! ## Fields of an address -/

theorem bswap_byte (x : BitVec 32) : ∀ d < 4, (bswap x).extractLsb' (8 * d) 8 = x.extractLsb' (8 * (3 - d)) 8 := by
  intro d hd
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega_using [hd]
  rcases this with rfl | rfl | rfl | rfl <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [bswap, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega_using [hi]
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem toByte4_getD (x : BitVec 32) {d : Nat} (hd : d < 4) :
    (Spec.SlhDsa.toByte x.toNat 4).getD d 0 = x.extractLsb' (8 * (3 - d)) 8 := by
  simp only [Spec.SlhDsa.toByte, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hd,
    Option.map_some, Option.getD_some]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [show (256 : Nat) ^ (4 - 1 - d) = 2 ^ (8 * (3 - d)) by rw [Nat.pow_mul]]

/-- A word stored byte-reversed holds its value's bytes most significant first. -/
theorem bytesAt_bswap (m : Mem) (a : Addr) (x : BitVec 32) :
    bytesAt (m.writeW a (bswap x)) a 4 = Spec.SlhDsa.toByte x.toNat 4 := by
  rw [bytesAt_writeW]
  apply List.ext_getElem (by simp [Spec.SlhDsa.toByte])
  intro d h₁ _
  simp only [List.length_map, List.length_range] at h₁
  rw [List.getElem_map, List.getElem_range, bswap_byte _ _ h₁, ← toByte4_getD x h₁,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [Spec.SlhDsa.toByte]; omega_using [h₁]),
    Option.getD_some]

/-- What a field's store does: `toByte v 4` at `a`, nothing else. -/
structure FieldPost (s s' : State) (a : Addr) (v : Nat) : Prop where
  gpr : ∀ r, r ≠ .eax → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  bytes : bytesAt s'.mem a 4 = Spec.SlhDsa.toByte v 4
  frame : Frame [⟨a, 4⟩] s.mem s'.mem

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `setField b d v`: the field at `[b + d]` set to `v`. -/
theorem setField_ok {b : Reg} (hb : b ≠ .eax) {d v : Nat} {a : Addr} (hv : v < 2 ^ 32)
    (ha : addr (s.gpr b) d = a) (hin : InRegions s.wr a 4)
    (k : ∀ s', FieldPost s s' a v → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.X86.setField b d v ++ is)) s Q := by
  simp only [Impl.SlhDsa.X86.setField, List.cons_append, List.nil_append]
  refine wp_movi fun s₁ u₁ => wp_bswap fun s₂ u₂ => ?_
  refine wp_stm (B := s.gpr b) (by rw [u₂.other _ hb, u₁.other _ hb]) (by rw [u₂.wr, u₁.wr, ha]; exact hin)
    fun s₃ u₃ => k s₃ ⟨fun r h => by rw [u₃.gpr, u₂.other _ h, u₁.other _ h], by rw [u₃.rd, u₂.rd, u₁.rd],
      by rw [u₃.wr, u₂.wr, u₁.wr], ?_, ?_⟩
  · rw [u₃.mem, ha, u₂.gpr, u₁.gpr, u₂.mem, u₁.mem, bytesAt_bswap, toNat_ofNat_lt hv]
  · rw [u₃.mem, ha, u₂.mem, u₁.mem]; exact frame_writeW (w := 32) _ _ _

/-- `setFieldR b d r`: the field at `[b + d]` set to the register `r`. -/
theorem setFieldR_ok {b r : Reg} (hb : b ≠ .eax) {d : Nat} {a : Addr}
    (ha : addr (s.gpr b) d = a) (hin : InRegions s.wr a 4)
    (k : ∀ s', FieldPost s s' a (s.gpr r).toNat → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.X86.setFieldR b d r ++ is)) s Q := by
  simp only [Impl.SlhDsa.X86.setFieldR, List.cons_append, List.nil_append]
  refine wp_mov fun s₁ u₁ => wp_bswap fun s₂ u₂ => ?_
  refine wp_stm (B := s.gpr b) (by rw [u₂.other _ hb, u₁.other _ hb]) (by rw [u₂.wr, u₁.wr, ha]; exact hin)
    fun s₃ u₃ => k s₃ ⟨fun r h => by rw [u₃.gpr, u₂.other _ h, u₁.other _ h], by rw [u₃.rd, u₂.rd, u₁.rd],
      by rw [u₃.wr, u₂.wr, u₁.wr], ?_, ?_⟩
  · rw [u₃.mem, ha, u₂.gpr, u₁.gpr, u₂.mem, u₁.mem, bytesAt_bswap]
  · rw [u₃.mem, ha, u₂.mem, u₁.mem]; exact frame_writeW (w := 32) _ _ _

/-- `setFieldM b d sr e`: the field at `[b + d]` set to the word at `[sr + e]`. -/
theorem setFieldM_ok {b sr : Reg} (hb : b ≠ .eax) {d e : Nat} {a : Addr}
    (ha : addr (s.gpr b) d = a) (hin : InRegions s.wr a 4)
    (hsrc : InRegions (s.rd ++ s.wr) (addr (s.gpr sr) e) 4)
    (k : ∀ s', FieldPost s s' a (s.mem.readW (addr (s.gpr sr) e) 32).toNat → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.X86.setFieldM b d sr e ++ is)) s Q := by
  simp only [Impl.SlhDsa.X86.setFieldM, List.cons_append, List.nil_append]
  refine wp_ldm rfl hsrc fun s₁ u₁ => wp_bswap fun s₂ u₂ => ?_
  refine wp_stm (B := s.gpr b) (by rw [u₂.other _ hb, u₁.other _ hb]) (by rw [u₂.wr, u₁.wr, ha]; exact hin)
    fun s₃ u₃ => k s₃ ⟨fun r h => by rw [u₃.gpr, u₂.other _ h, u₁.other _ h], by rw [u₃.rd, u₂.rd, u₁.rd],
      by rw [u₃.wr, u₂.wr, u₁.wr], ?_, ?_⟩
  · rw [u₃.mem, ha, u₂.gpr, u₁.gpr, u₂.mem, u₁.mem, bytesAt_bswap]
  · rw [u₃.mem, ha, u₂.mem, u₁.mem]; exact frame_writeW (w := 32) _ _ _

end

/-! ## Copies -/

/-- What `copyWords` from `src` to `dst` does, for `len` bytes. -/
structure CopyPost (s s' : State) (dst src : Addr) (len : Nat) : Prop where
  gpr : ∀ r, r ≠ .eax → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  bytes : bytesAt s'.mem dst len = bytesAt s.mem src len
  frame : Frame [⟨dst, len⟩] s.mem s'.mem

theorem copyWords_succ (t : Reg) (d₂ : Nat) (src : Reg) (d₁ j : Nat) :
    Impl.SlhDsa.X86.copyWords t d₂ src d₁ (j + 1) = Impl.SlhDsa.X86.copyWords t d₂ src d₁ j ++
      ([.mov .eax (.mem (Impl.MlKem.X86.at_ src (d₁ + 4 * j))),
        .store (Impl.MlKem.X86.at_ t (d₂ + 4 * j)) .eax] : List Instr) := by
  simp [Impl.SlhDsa.X86.copyWords, List.range_succ, List.flatMap_append]

theorem ofNat_add' (p : Addr) (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- `copyWords t d₂ src d₁ w`: the `4w` bytes at `[src + d₁]` (at `S`) copied
to `[t + d₂]` (at `D`), the two ranges apart. -/
theorem copyWords_ok {t src : Reg} (ht : t ≠ .eax) (hs : src ≠ .eax) {d₂ d₁ w : Nat} {s : State} {D S : Addr}
    (hD : ∀ j < w, addr (s.gpr t) (d₂ + 4 * j) = D + BitVec.ofNat 64 (4 * j))
    (hS : ∀ j < w, addr (s.gpr src) (d₁ + 4 * j) = S + BitVec.ofNat 64 (4 * j))
    (hdst : ∀ j < w, InRegions s.wr (D + BitVec.ofNat 64 (4 * j)) 4)
    (hsrc : ∀ j < w, InRegions (s.rd ++ s.wr) (S + BitVec.ofNat 64 (4 * j)) 4)
    (hdis : Region.Disjoint ⟨D, 4 * w⟩ ⟨S, 4 * w⟩) (hw : 4 * w < 2 ^ 32) :
    WP isa (.block (Impl.SlhDsa.X86.copyWords t d₂ src d₁ w)) s (fun s' => CopyPost s s' D S (4 * w)) := by
  suffices h : ∀ j ≤ w, WP isa (.block (Impl.SlhDsa.X86.copyWords t d₂ src d₁ j)) s
      (fun s' => CopyPost s s' D S (4 * j) ∧ ∀ q < 4 * j, s'.mem (D + BitVec.ofNat 64 q) = s.mem (S + BitVec.ofNat 64 q)) from
    (h w (Nat.le_refl _)).mono fun _ h => h.1
  intro j
  induction j with
  | zero =>
    intro _
    exact WP.block_nil ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, by simpa using Frame.refl [⟨D, 0⟩] s.mem⟩,
      fun q hq => absurd hq (by omega_using [])⟩
  | succ j ih =>
    intro hj
    rw [copyWords_succ]
    refine WP.block_append (WP.mono (ih (by omega_using [hj])) fun s₁ ⟨c₁, b₁⟩ => ?_)
    refine wp_ldm (B := s.gpr src) (c₁.gpr _ hs) (by rw [c₁.rd, c₁.wr, hS j (by omega_using [hj])]; exact hsrc j (by omega_using [hj]))
      fun s₂ u₂ => ?_
    refine wp_stm (B := s.gpr t) (by rw [u₂.other _ ht, c₁.gpr _ ht])
      (by rw [u₂.wr, c₁.wr, hD j (by omega_using [hj])]; exact hdst j (by omega_using [hj])) fun s₃ u₃ => WP.block_nil ?_
    rw [hS j (by omega_using [hj])] at u₂
    rw [hD j (by omega_using [hj])] at u₃
    have hsrcb : ∀ q < 4 * w, s₁.mem (S + BitVec.ofNat 64 q) = s.mem (S + BitVec.ofNat 64 q) := fun q hq =>
      c₁.frame.bytes (R := ⟨S, 4 * w⟩) (by
        intro r hr; simp only [List.mem_singleton] at hr; subst hr
        exact (hdis.symm).sub_right (Region.sub_prefix (by omega_using [hj]))) (by show 4 * w ≤ 2 ^ 64; omega_using [hw])
        (by show q < 4 * w; omega_using [hq, hj])
    have hb : ∀ q < 4 * (j + 1), s₃.mem (D + BitVec.ofNat 64 q) = s.mem (S + BitVec.ofNat 64 q) := by
      intro q hq
      rw [u₃.mem, u₂.gpr, u₂.mem]
      by_cases c : q < 4 * j
      · rw [writeW_out _ _ _ (by
            rw [Offset.sub_toNat' _ (by omega_using [hw, hj]) (by omega_using [hw, hj, hq])]
            split <;> rename_i hh <;> omega_using [c, hh, hw, hj, hq]), b₁ q c]
      · rw [show D + BitVec.ofNat 64 q = D + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 (q - 4 * j) by
            rw [ofNat_add', show 4 * j + (q - 4 * j) = q by omega_using [c]],
          writeW_byte _ _ _ (by omega_using [hq, c]), ← Mem.readW_byte _ _ (by omega_using [hq, c]),
          ofNat_add', show 4 * j + (q - 4 * j) = q by omega_using [c], hsrcb q (by omega_using [hq, hj])]
    refine ⟨⟨fun r h => by rw [u₃.gpr, u₂.other _ h, c₁.gpr _ h], by rw [u₃.rd, u₂.rd, c₁.rd],
      by rw [u₃.wr, u₂.wr, c₁.wr], bytesAt_ext hb, ?_⟩, hb⟩
    rw [u₃.mem, u₂.mem]
    refine Frame.writeW (c₁.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      simp only [List.mem_singleton] at hr; subst hr; exact Region.sub_prefix (by omega_using [])⟩)
      (List.mem_singleton_self _) _ ?_
    exact Offset.contains_base _ (by omega_using []) (by omega_using [hw, hj])


/-- A piece of the code that runs under a condition on the entry state, which
both runs satisfy. -/
theorem Piece.cond {Pre : State → Prop} {Pub : State → State → Prop} {A B : State → State → Prop} {c : Prog isa}
    (φ : State → Prop) (h : Piece (fun s₀ => Pre s₀ ∧ φ s₀) Pub A B c) :
    Piece Pre Pub (fun s₀ s => A s₀ s ∧ φ s₀) B c where
  wp s₀ s h₀ ha := h.wp s₀ s ⟨h₀, ha.2⟩ ha.1
  ct s₀ s₀' h₀ h₀' hp := by
    by_cases hφ : φ s₀ ∧ φ s₀'
    · exact (h.ct s₀ s₀' ⟨h₀, hφ.1⟩ ⟨h₀', hφ.2⟩ hp).mono (fun _ _ ⟨a, a'⟩ => ⟨a.1, a'.1⟩) fun _ _ h => h
    · exact RelCT.of_false fun _ _ ⟨a, a'⟩ => hφ ⟨a.2, a'.2⟩

end VG.Proof.SlhDsa.X86.VerifyTop
