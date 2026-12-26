module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.SignPre
public import VerifiedGarbage.Spec.MlDsa.MatrixKey
public import VerifiedGarbage.Spec.MlDsa.CachedVerify
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Bitslice.Anf
import VerifiedGarbage.Proof.Sha3.X86_64.Permute
public import VerifiedGarbage.Proof.MlDsa.X86_64.Message.Rel
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Top
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Sha3.X86_64.Round

/-! ### `MlDsa.X86_64.Message.VerifyPre`, which only this module used -/

section

/-!
# ML-DSA on x86-64, `verify_message_cached`: the precondition and the layout

Untrusted: everything here is checked by Lean. The precondition of
`verifyMessageCachedContract p X86_64.abi 240`, spelled out (`VPre`), and
the layout of a run from a state satisfying it (`vlay`): the key is `pk`,
`scratch` and `tr` are the arguments on the stack, and the slot of `rnd`
holds `tr`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Message

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Message
open VG.Proof.MlDsa.Message
open VG.Spec.MlDsa
open VG.Impl.MlDsa (KeyForm)
open VG.Spec.Sha3 (bytesAt)

/-- The length of the public key: by the form of the key, `key`. -/
abbrev keyLenV (p : Params) (key : KeyForm) : Nat := keySize p p.pkLen key

/-- The size of `scratch` in bytes. -/
abbrev vScrLen (p : Params) : Nat := verifyMessageScratchWords p * 8

theorem vScr_eq (p : Params) : vScrLen p = oE (verifyScratchWords p) + 1024 := by
  simp only [vScrLen, verifyMessageScratchWords, oE]; omega_using []

theorem oEV_lt {p : Params} (hp : p ∈ params) : oE (verifyScratchWords p) + 1024 < 2 ^ 31 := by
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> decide

section
variable (p : Params) (key : KeyForm) (s : State)

abbrev vPk : Region := ⟨s.gpr .rdi, keyLenV p key⟩
abbrev vSigR : Region := ⟨s.gpr .r9, p.sigLen⟩
abbrev vArgs : Region := ⟨stackArgAddr s 0, 16⟩
abbrev vScr : Region := ⟨stackArg s 0, vScrLen p⟩
abbrev vTr : Region := ⟨stackArg s 1, 64⟩

end

/-- The precondition of `verifyMessageCachedContract p X86_64.abi 240` or of
`matrixVerifyMessageContract p X86_64.abi 240`, by the form of the key, `key`. -/
structure VPre (p : Params) (key : KeyForm) (s : State) : Prop where
  sp : 240 ≤ (s.gpr .rsp).toNat
  sp2 : (s.gpr .rsp).toNat + 24 ≤ 2 ^ 64
  rd : s.rd = [vPk p key s, rMsg s, rCtx s, vSigR p s, vTr s, vArgs s]
  wr : s.wr = [vScr p s]
  pkScr : (vPk p key s).Disjoint (vScr p s)
  msgScr : (rMsg s).Disjoint (vScr p s)
  ctxScr : (rCtx s).Disjoint (vScr p s)
  sigScr : (vSigR p s).Disjoint (vScr p s)
  scrTr : (vScr p s).Disjoint (vTr s)
  scrArgs : (vScr p s).Disjoint (vArgs s)
  retPk : (rRet s).Disjoint (vPk p key s)
  retMsg : (rRet s).Disjoint (rMsg s)
  retCtx : (rRet s).Disjoint (rCtx s)
  retSig : (rRet s).Disjoint (vSigR p s)
  retScr : (rRet s).Disjoint (vScr p s)
  retTr : (rRet s).Disjoint (vTr s)
  retArgs : (rRet s).Disjoint (vArgs s)
  stkPk : (rStk s).Disjoint (vPk p key s)
  stkMsg : (rStk s).Disjoint (rMsg s)
  stkCtx : (rStk s).Disjoint (rCtx s)
  stkSig : (rStk s).Disjoint (vSigR p s)
  stkScr : (rStk s).Disjoint (vScr p s)
  stkTr : (rStk s).Disjoint (vTr s)
  stkArgs : (rStk s).Disjoint (vArgs s)
  nPk : (s.gpr .rdi).toNat + keyLenV p key ≤ 2 ^ 64
  nMsg : (s.gpr .rsi).toNat + (s.gpr .rdx).toNat ≤ 2 ^ 64
  nCtx : (s.gpr .rcx).toNat + (s.gpr .r8).toNat ≤ 2 ^ 64
  nSig : (s.gpr .r9).toNat + p.sigLen ≤ 2 ^ 64
  nScr : (stackArg s 0).toNat + vScrLen p ≤ 2 ^ 64
  nTr : (stackArg s 1).toNat + 64 ≤ 2 ^ 64
  tr : bytesAt s.mem (stackArg s 1) 64 = pkTr (bytesAt s.mem (s.gpr .rdi) p.pkLen)
  holds : PublicHolds p key s.mem (s.gpr .rdi)

theorem vPre_of {p : Params} {s : State} (h : (verifyMessageCachedContract p X86_64.abi 240).pre s) :
    VPre p .encoded s := by
  sig_pre [verifyMessageCachedContract, verifyMessageCachedSig, X86_64.abi, X86_64.argRegs, List.range,
    List.range.loop] at h
  obtain ⟨sp, sp2, rd, wr, pkScr, msgScr, ctxScr, sigScr, scrTr, scrArgs, retPk, retMsg, retCtx, retSig,
    retScr, retTr, retArgs, stkPk, stkMsg, stkCtx, stkSig, stkScr, stkTr, stkArgs, nPk, nMsg, nCtx, nSig,
    nScr, nTr, tr⟩ := h
  exact ⟨sp, sp2, rd, wr, pkScr, msgScr, ctxScr, sigScr, scrTr, scrArgs, retPk, retMsg, retCtx, retSig,
    retScr, retTr, retArgs, stkPk, stkMsg, stkCtx, stkSig, stkScr, stkTr, stkArgs, nPk, nMsg, nCtx, nSig,
    nScr, nTr, tr, trivial⟩

theorem vPreM_of {p : Params} {s : State} (h : (matrixVerifyMessageContract p X86_64.abi 240).pre s) :
    VPre p .matrix s := by
  sig_pre [matrixVerifyMessageContract, matrixVerifyMessageSig, X86_64.abi, X86_64.argRegs, List.range,
    List.range.loop] at h
  obtain ⟨sp, sp2, rd, wr, pkScr, msgScr, ctxScr, sigScr, scrTr, scrArgs, retPk, retMsg, retCtx, retSig,
    retScr, retTr, retArgs, stkPk, stkMsg, stkCtx, stkSig, stkScr, stkTr, stkArgs, nPk, nMsg, nCtx, nSig,
    nScr, nTr, hk, tr⟩ := h
  exact ⟨sp, sp2, rd, wr, pkScr, msgScr, ctxScr, sigScr, scrTr, scrArgs, retPk, retMsg, retCtx, retSig,
    retScr, retTr, retArgs, stkPk, stkMsg, stkCtx, stkSig, stkScr, stkTr, stkArgs, nPk, nMsg, nCtx, nSig,
    nScr, nTr, tr, hk⟩

theorem keyLenV_ge {p : Params} (hp : p ∈ params) (key : KeyForm) :
    128 ≤ keyLenV p key ∧ keyLenV p key < 2 ^ 31 ∧ p.pkLen ≤ keyLenV p key := by
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> cases key <;> decide

/-- The layout of a run of `verify_message` from `s`. -/
def vlay (p : Params) (key : KeyForm) (s : State) : Lay where
  B := s.gpr .rsp - BitVec.ofNat 64 240
  key := s.gpr .rdi
  keyLen := keyLenV p key
  msg := s.gpr .rsi
  len := s.gpr .rdx
  ctx := s.gpr .rcx
  ctxLen := s.gpr .r8
  rnd := stackArg s 1
  sig := s.gpr .r9
  scr := stackArg s 0
  E := oE (verifyScratchWords p)
  rd := s.rd
  wr := s.wr

theorem vlay_B (p : Params) (key : KeyForm) (s : State) :
    (vlay p key s).B + BitVec.ofNat 64 240 = s.gpr .rsp := BitVec.sub_add_cancel _ _

theorem vlay_X (p : Params) (key : KeyForm) (s : State) : Within (vlay p key s).XS (vScr p s) :=
  ⟨oE (verifyScratchWords p), rfl, by show oE (verifyScratchWords p) + 1024 ≤ vScrLen p; rw [vScr_eq]⟩

/-- The stack the layout uses is the contract's. -/
theorem vlay_stk (p : Params) (key : KeyForm) (s : State) : (vlay p key s).STK = rStk s := by
  simp only [Lay.STK, vlay, BitVec.sub_zero]

theorem vlay_ok {p : Params} {key : KeyForm} (hp : p ∈ params) {s : State} (h : VPre p key s)
    (h8 : (s.gpr .r8).toNat < 256) : (vlay p key s).Ok := by
  have hX := vlay_X p key s
  have hXs := hX.sub
  have eS := vlay_stk p key s
  refine ⟨h8, oEV_lt hp, ⟨(keyLenV_ge hp key).1, (keyLenV_ge hp key).2.1⟩, ?_, Nat.zero_le _,
    ⟨vScr p s, by simp [vlay, h.wr], hX⟩, by simp [vlay, h.rd],
    by simp [vlay, h.rd], by simp [vlay, h.rd], h.pkScr.symm.sub_left hXs, h.msgScr.symm.sub_left hXs,
    h.ctxScr.symm.sub_left hXs, eS ▸ h.stkScr.sub_right hXs, eS ▸ h.stkPk, eS ▸ h.stkMsg, eS ▸ h.stkCtx, h.nPk,
    h.nMsg, h.nCtx, ?_⟩
  · have := h.sp; have := (s.gpr .rsp).isLt
    simp only [vlay, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega_arith
  · intro R hR
    simp only [vlay, h.wr, List.mem_cons, List.not_mem_nil, or_false] at hR
    have := h.nScr
    subst hR; simp only; omega_using [this]

end VG.Proof.MlDsa.X86_64.Message

end

end


/-!
# ML-DSA on x86-64, `verify_message_cached`: the call of the verification function on `μ`

Untrusted: everything here is checked by Lean. Any code that meets the
contract the proof of `vg_mldsa*_verify` is written against (`verifyK p`),
never writes `rsp` and whose calls nest at most three deep (`VerifyFn`): its
call from the frame, on `pk`, `μ` at `X + 840`, `sig` and the first
`verifyScratchWords p` words of `scratch` (`verifyCall_ok`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Message

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Message
open VG.Proof.MlDsa.Message
open VG.Proof.MlDsa.X86_64.Verify (verifyK)
open VG.Spec.MlDsa
open VG.Impl.MlDsa (KeyForm)
open VG.Spec.Sha3 (bytesAt)

/-- A verification function on `μ` that `verify_message_cached` can call. -/
structure VerifyFn (p : Params) (c : Prog isa) : Prop where
  ok : ∀ s, (verifyK p).pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ (verifyK p).post s s'
  ct : ConstantTime isa (verifyK p).pre (verifyK p).pub c
  nosp : NoSp c
  depth : c.depth ≤ 4

/-- The arguments of the call of the verification function on `μ`, before the flag. -/
abbrev verifyArgs (p : Params) : List Arg := [.slot fKey, aMu (verifyScratchWords p), .slot fSig, .slot fScr]

theorem verifyArgs_ok {p : Params} (hp : p ∈ params) : (verifyArgs p).all Arg.ok = true := by
  have := oEV_lt hp
  simp only [verifyArgs, Impl.MlDsa.X86_64.Message.aMu, List.all_cons, List.all_nil, Arg.ok, fKey, fSig,
    fScr, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  omega_arith

theorem verifyArgs_flag (p : Params) : ∀ da ∈ argRegs6.zip (verifyArgs p), da.1 ≠ .r8 := by
  simp [verifyArgs, argRegs6]

/-- What the moves of the arguments, and the load of the flag of the key in the memory `m`, leave. -/
abbrev VMoved (p : Params) (key : KeyForm) (L : Lay) (m : Mem) (t t1 : State) : Prop :=
  MovedK (verifyArgs p) .r8 (keyFlag p.pkLen key m L.key) t t1

/-- The working space of the verification function on `μ`. -/
abbrev rScrV (p : Params) (L : Lay) : Region := ⟨L.scr, Verify.scrLen p⟩

/-- The regions the verification function on `μ` reads and writes. -/
abbrev verifyRd (p : Params) (key : KeyForm) (L : Lay) (m : Mem) : List Region :=
  [⟨L.key, keyUse p p.pkLen (keyFlag p.pkLen key m L.key)⟩, ⟨L.MU, 64⟩, ⟨L.sig, p.sigLen⟩]
abbrev verifyWr (p : Params) (L : Lay) : List Region := [rScrV p L]

/-- What a layout of `verify_message_cached` says of `sig`, `scratch` and `tr`. -/
structure VFacts (p : Params) (key : KeyForm) (L : Lay) : Prop where
  key : L.keyLen = keyLenV p key
  e : oE (verifyScratchWords p) = L.E
  inSig : (⟨L.sig, p.sigLen⟩ : Region) ∈ L.rd
  inScr : ∃ R ∈ L.wr, Within (rScrV p L) R
  inMu : ∃ R ∈ L.wr, Within ⟨L.MU, 64⟩ R
  sigScr : Region.Disjoint ⟨L.sig, p.sigLen⟩ ⟨L.scr, vScrLen p⟩
  keyScr : Region.Disjoint ⟨L.key, L.keyLen⟩ ⟨L.scr, vScrLen p⟩
  kSig : L.STK.Disjoint ⟨L.sig, p.sigLen⟩
  kScr : L.STK.Disjoint ⟨L.scr, vScrLen p⟩
  nSig : L.sig.toNat + p.sigLen ≤ 2 ^ 64
  nScr : L.scr.toNat + vScrLen p ≤ 2 ^ 64
  inTr : (⟨L.rnd, 64⟩ : Region) ∈ L.rd
  xTr : L.XS.Disjoint ⟨L.rnd, 64⟩
  kTr : L.STK.Disjoint ⟨L.rnd, 64⟩

/-- The layout is that of a run of `verify_message_cached` from a state with the
memory `m`, past the branch on `ctx_len`. -/
def VOk (p : Params) (key : KeyForm) (L : Lay) (m : Mem) : Prop :=
  ∃ σ, VPre p key σ ∧ (σ.gpr .r8).toNat < 256 ∧ vlay p key σ = L ∧ σ.mem = m

theorem scrV_sub (p : Params) (L : Lay) : Region.Sub (rScrV p L) ⟨L.scr, vScrLen p⟩ :=
  Region.sub_prefix (by rw [vScr_eq]; simp only [Verify.scrLen, oE]; omega_using [])

theorem VOk.facts {p : Params} {key : KeyForm} {L : Lay} {m : Mem} (h : VOk p key L m) : VFacts p key L := by
  obtain ⟨σ, hσ, _, rfl, -⟩ := h
  exact ⟨rfl, rfl, by simp [vlay, hσ.rd],
    ⟨vScr p σ, by simp [vlay, hσ.wr], within_base _ (by rw [vScr_eq]; simp only [Verify.scrLen, oE]; omega_using [])⟩,
    ⟨vScr p σ, by simp [vlay, hσ.wr],
      (within_off (vlay p key σ).X (d := 840) (n := 64) (k := 1024) (by omega_using [])).trans (vlay_X p key σ)⟩,
    hσ.sigScr, hσ.pkScr, vlay_stk p key σ ▸ hσ.stkSig, vlay_stk p key σ ▸ hσ.stkScr, hσ.nSig, hσ.nScr,
    by simp [vlay, hσ.rd], hσ.scrTr.sub_left (vlay_X p key σ).sub, vlay_stk p key σ ▸ hσ.stkTr⟩

/-- `tr = H(pk, 64)`, in the memory of the run. -/
theorem VOk.tr {p : Params} {key : KeyForm} {L : Lay} {m : Mem} (h : VOk p key L m) :
    bytesAt m L.rnd 64 = pkTr (bytesAt m L.key p.pkLen) := by
  obtain ⟨σ, hσ, _, rfl, rfl⟩ := h
  exact hσ.tr

/-- What the key holds, in the memory of the run. -/
theorem VOk.holds {p : Params} {key : KeyForm} {L : Lay} {m : Mem} (h : VOk p key L m) : PublicHolds p key m L.key := by
  obtain ⟨σ, hσ, _, rfl, rfl⟩ := h
  exact hσ.holds

/-- The registers after the moves of the arguments of the verification function on `μ`. -/
theorem verifyRegsL {p : Params} {L : Lay} (hE : oE (verifyScratchWords p) = L.E) {g : Reg → BitVec 64} {mx : BitVec 32} {m₀ : Mem}
    {key : KeyForm} {t t1 : State} (hc : Ctx L g mx m₀ t) (hm : VMoved p key L m₀ t t1) :
    t1.gpr .rdi = L.key ∧ t1.gpr .rsi = L.MU ∧ t1.gpr .rdx = L.sig ∧ t1.gpr .rcx = L.scr ∧
      t1.gpr .r8 = keyFlag p.pkLen key m₀ L.key := by
  obtain ⟨e1, e2, e3, e4⟩ := argsIn4 hm.args
  rw [hc.slot, fKey, hc.pKey] at e1
  rw [hc.aMu _ hE] at e2
  rw [hc.slot, fSig, hc.pSig] at e3
  rw [hc.slot, fScr, hc.pScr] at e4
  exact ⟨e1, e2, e3, e4, hm.val⟩

theorem mu_scrV {p : Params} (hp : p ∈ params) {L : Lay} (hE : oE (verifyScratchWords p) = L.E) :
    Region.Disjoint ⟨L.MU, 64⟩ (rScrV p L) := by
  show Region.Disjoint ⟨L.scr + BitVec.ofNat 64 L.E + BitVec.ofNat 64 840, 64⟩ ⟨L.scr, Verify.scrLen p⟩
  rw [add_add, ← hE]
  exact Offset.disjoint_base _ (by simp only [Verify.scrLen, oE]; omega_using []) (by have := oEV_lt hp; omega_using [this])

/-- The precondition of the verification function on `μ`, on entry to it. -/
theorem verifyK_pre {p : Params} {key : KeyForm} (hp : p ∈ params) {L : Lay} (hL : L.Ok) (F : VFacts p key L)
    {g : Reg → BitVec 64} {mx : BitVec 32} {m₀ : Mem} {t t1 : State} (hc : Ctx L g mx m₀ t)
    (hh : PublicHolds p key m₀ L.key) (hm : VMoved p key L m₀ t t1) :
    (verifyK p).pre (t1.callEntry.withRegions (verifyRd p key L m₀) (verifyWr p L)) := by
  have hc1 : Ctx L g mx m₀ t1 := hm.ctx hc
  obtain ⟨e1, e2, e3, e4, e5⟩ := verifyRegsL F.e hc hm
  have hle := keyUse_le p p.pkLen key m₀ L.key
  rw [← keyLenV, ← F.key] at hle
  have hksub : Region.Sub ⟨L.key, keyUse p p.pkLen (keyFlag p.pkLen key m₀ L.key)⟩ L.KEY := Region.sub_prefix hle
  have hL8 : ∀ rd wr, Verify.pkL p (t1.callEntry.withRegions rd wr) =
      keyUse p p.pkLen (keyFlag p.pkLen key m₀ L.key) := fun rd wr => by
    rw [Verify.pkL, State.withRegions_gpr, State.callEntry_gpr _ (by decide : Reg.r8 ≠ .rsp), e5]; rfl
  have hb : bytesAt t1.callEntry.mem L.key (keySize p p.pkLen key) = bytesAt m₀ L.key (keySize p p.pkLen key) := by
    rw [← keyLenV, ← F.key]; exact hc1.key_ce hL
  have hsub := scrV_sub p L
  have hX : Within L.XS ⟨L.scr, vScrLen p⟩ := ⟨L.E, rfl, by rw [vScr_eq, F.e]⟩
  have hmu : Region.Sub ⟨L.MU, 64⟩ ⟨L.scr, vScrLen p⟩ :=
    ((within_off L.X (d := 840) (n := 64) (k := 1024) (by omega_using [])).trans hX).sub
  have hB := hL.nB
  have hE := oEV_lt hp
  have hrsp : t1.callEntry.gpr .rsp = L.B + BitVec.ofNat 64 160 := by
    rw [State.callEntry_rsp, hc1.rsp, Lay.SP]; exact sp_sub8 _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [hL8, State.withRegions_rd, State.withRegions_wr, State.withRegions_gpr,
    State.callEntry_gpr _ (by decide : Reg.rdi ≠ .rsp), State.callEntry_gpr _ (by decide : Reg.rsi ≠ .rsp),
    State.callEntry_gpr _ (by decide : Reg.rdx ≠ .rsp), State.callEntry_gpr _ (by decide : Reg.rcx ≠ .rsp),
    hrsp, e1, e2, e3, e4, below160_32]
  · rw [toNat_add_ofNat (by omega_using [hB])]; omega_using []
  · exact (F.keyScr.sub_right hsub).sub_left hksub
  · exact mu_scrV hp F.e
  · exact F.sigScr.sub_right hsub
  · exact (hL.stk_r hL.kKey (by omega_using [])).sub_right hksub
  · exact hL.stk_x (d := 160) (n := 8) (e := 840) (k := 64) (by omega_using []) (by omega_using [])
  · exact hL.stk_r F.kSig (by omega_using [])
  · exact hL.stk_r (F.kScr.sub_right hsub) (by omega_using [])
  · exact (hL.kKey.sub_left (hL.stk_sub (by omega_using []))).sub_right hksub
  · exact (hL.kX.sub_left (hL.stk_sub (by omega_using []))).sub_right (Offset.sub_base _ (by omega_using []))
  · exact F.kSig.sub_left (hL.stk_sub (by omega_using []))
  · exact (F.kScr.sub_right hsub).sub_left (hL.stk_sub (by omega_using []))
  · have := hL.nKey; omega_using [this, hle]
  · show L.MU.toNat + 64 ≤ 2 ^ 64
    have hn : L.scr.toNat + (L.E + 1024) ≤ 2 ^ 64 := by rw [← F.e, ← vScr_eq]; exact F.nScr
    show (L.scr + BitVec.ofNat 64 L.E + BitVec.ofNat 64 840).toNat + 64 ≤ 2 ^ 64
    rw [add_add]
    generalize L.E = e at hn ⊢
    generalize L.scr = x at hn ⊢
    clear hc hc1 hm e1 e2 e3 e4 e5 hsub hX hmu hrsp F hL hL8 hb hle hksub hh
    have hlt : x.toNat + (e + 840) < x.toNat + (e + 1024) :=
      Nat.add_lt_add_left (Nat.add_lt_add_left (by decide : 840 < 1024) e) _
    rw [toNat_add_ofNat (Nat.lt_of_lt_of_le hlt hn), Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (by decide : 840 + 64 ≤ 1024) e) _) hn
  · exact F.nSig
  · have := F.nScr; simp only [vScrLen, Verify.scrLen, verifyMessageScratchWords] at this ⊢; omega_using [this]
  · intro h
    rw [State.callEntry_gpr _ (by decide : Reg.r8 ≠ .rsp), e5] at h
    exact KeyHolds.rows (m := t1.callEntry.mem) (PublicHolds.congr hb hh) (by rw [keyFlag_congr hb]; exact h)

/-- The call of the verification function on `μ`. -/
theorem verifyCall_ok {p : Params} {key : KeyForm} {n : String} {c : Prog isa} (hV : VerifyFn p c)
    (hp : p ∈ params) {L : Lay} (hL : L.Ok) (F : VFacts p key L) {g : Reg → BitVec 64} {mx : BitVec 32}
    {m₀ : Mem} {t : State} (hc : Ctx L g mx m₀ t) (hh : PublicHolds p key m₀ L.key) :
    WP isa (callK n c (verifyArgs p) .r8 p.pkLen key) t fun s' =>
      s'.rd = t.rd ∧ s'.wr = t.wr ∧ s'.gpr .rsp = t.gpr .rsp ∧ (∀ r ∈ calleeSaved, s'.gpr r = t.gpr r) ∧
      s'.mxcsr.extractLsb' 6 10 = t.mxcsr.extractLsb' 6 10 ∧
      Frame [rScrV p L, ⟨L.B, 168⟩] t.mem s'.mem ∧
      (let v := fun b => verifyMu p b (bytesAt t.mem L.key p.pkLen) (bytesAt t.mem L.MU 64)
          (bytesAt t.mem L.sig p.sigLen);
        (Verify.res s' = 1 ∧ ∃ b, v b = some true) ∨ (Verify.res s' = 0 ∧ v minBounds ≠ some true)) := by
  refine WP.seq (WP.mono (setKey_ok (verifyArgs_ok hp) (by decide) (verifyArgs_flag p) hL F.key hc) fun t0 h0 =>
    WP.seq (WP.mono h0.2 fun t1 ⟨hm, _⟩ => ?_))
  have hc1 : Ctx L g mx m₀ t1 := hm.ctx hc
  obtain ⟨e1, e2, e3, e4, -⟩ := verifyRegsL F.e hc hm
  have hpre := verifyK_pre hp hL F hc hh hm
  obtain ⟨-, -, hm', hx, k⟩ := hm
  have hdep := hV.depth
  have hrsp1 : t1.gpr .rsp = L.SP := hc1.rsp
  have hK := keyLenV_ge hp key
  have hkl : p.pkLen ≤ L.keyLen := by rw [F.key]; exact hK.2.2
  refine WP.call_mx hV.ok hV.nosp (by omega_using [hdep]) hpre ?_ ?_ fun s' hrd hwr hcs hf _ hpost hmx => ?_
  · rw [hc1.rd, hc1.wr]
    refine covers_of_within fun r hr => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨L.KEY, List.mem_append_left _ hL.inKey, within_base _ (by
        rw [F.key]; exact keyUse_le p p.pkLen key m₀ L.key)⟩
    · obtain ⟨R, hR, hw⟩ := F.inMu; exact ⟨R, by simp [hR], hw⟩
    · exact ⟨_, by simp [F.inSig], within_self _⟩
    · obtain ⟨R, hR, hw⟩ := F.inScr; exact ⟨R, by simp [hR], hw⟩
  · rw [hc1.wr]
    refine covers_of_within fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    obtain ⟨R, hR, hw⟩ := F.inScr; exact ⟨R, List.mem_cons_of_mem _ hR, hw⟩
  obtain ⟨s₂, hm₂, hg₂, hq⟩ := hpost
  refine ⟨hrd.trans k.2.1, hwr.trans k.2.2, by rw [hcs .rsp (by decide), k.gpr (by decide)],
    fun r hr => by rw [hcs r hr, k.gpr (argRegs_cs r hr)], by rw [hmx, hx], ?_, ?_⟩
  · rw [← hm']
    refine Frame.sub hf fun r hr => ?_
    rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      exact ⟨rScrV p L, List.mem_cons_self .., fun _ h => h⟩
    · simp only [List.mem_singleton] at hr; subst hr
      refine ⟨⟨L.B, 168⟩, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
      rw [hrsp1]
      exact below_call_sub _ (by omega)
  · simp only [verifyK, Verify.vPk, Verify.vMu, Verify.vSig, State.withRegions_mem,
      gpr_ce t1 _ _ (by decide : Reg.rdi ≠ .rsp), gpr_ce t1 _ _ (by decide : Reg.rsi ≠ .rsp),
      gpr_ce t1 _ _ (by decide : Reg.rdx ≠ .rsp), e1, e2, e3, Verify.res] at hq
    rw [hc1.ce_bytesAt (p := L.key) (n := p.pkLen) ((hL.stk_r hL.kKey (by omega_using [])).sub_right (Region.sub_prefix hkl))
      (by have := hL.nKey; omega_using [hK]),
      hc1.ce_bytesAt (p := L.MU) (hL.stk_x (d := 160) (n := 8) (e := 840) (k := 64) (by omega_using []) (by omega_using [])) (by omega_using []),
      hc1.ce_bytesAt (p := L.sig) (hL.stk_r F.kSig (by omega_using [])) (by have := F.nSig; omega_using [this]), hm',
      hg₂ _ (by decide)] at hq
    exact hq

end VG.Proof.MlDsa.X86_64.Message
