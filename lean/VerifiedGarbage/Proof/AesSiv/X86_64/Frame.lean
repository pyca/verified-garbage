module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Impl.AesSiv.X86_64.Fn
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
import VerifiedGarbage.Proof.Framework.X86_64.SatOf
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.AesSiv.Scratch
public import VerifiedGarbage.Proof.AesSiv.X86_64.Verified
public import VerifiedGarbage.Impl.StackScratch.X86_64
public import VerifiedGarbage.Proof.Framework.X86_64.StackArgScratch
public import VerifiedGarbage.Proof.Framework.X86_64.GoScratch
import VerifiedGarbage.Proof.Framework.PublicOut
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubChunks
public import VerifiedGarbage.Proof.Framework.X86_64.Registration
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.Framework.Registration

/-!
# AES-SIV on x86-64, with its working space on the stack

`vg_aes_siv_init` runs its code, proved with the working space as an argument
(`Verified.lean`), in a frame of 2568 bytes that allocates it
(`Verified.stackScratch`): the 2560 bytes of working space, and 8 more to
keep `rsp` aligned. Its own calls use 16 bytes below it: two return
addresses, as `vg_aes_ctr32` and `vg_aes_expand_key_scratch` use no stack.
Over the bitsliced AES given its working space 512 bytes into
`vg_cmac_aes_subkeys`'s scratch buffer (`initS`), it needs only 1920 bytes,
in a frame of 1928 (`initS_framed`).
Over implementations of AES that need no working space (`initF`), it needs
only 72 bytes of it, in a frame of 88 (`initF_framed`), which
`Impl.Scrub.X86_64.scrubAll` wipes whole on return (`initF_scrubbed`).

`encrypt` and `decrypt` run their code, proved with the working space as
their last argument, in a frame that allocates it
(`Verified.stackArgScratchLG`), all inside a frame record in Go's shape
inside which `siv` sits 16 bytes higher (`goVerifiedScrubbedFillGL`): their working space is passed on the stack
after `siv`, so the frame of 2600 bytes holds the 2576 bytes of working
space, a copy of `siv`, the word that stands for the return address and the
address of the working space. The code's own calls use 16 bytes below it.
The frame copies `siv`, so the postconditions and `decrypt`'s leak must read
the memory on entry only within the buffers and the list of slices
(`encryptPost_local`, `decryptPost_local`, `decryptLeak_local`).
Over implementations of `vg_cmac_aes_update` and `vg_aes_ctr32` that never
touch their scratch buffers (`UpdateImpl.free` and `Ctr32Impl.free`), the
working space is 288 bytes (`Lay.free`: the code's own 256, the counter block
of `vg_cmac_aes_finalize` and S2V's state), in a frame of 312
(`encryptF_scrubbed`, `decryptF_scrubbed`). Over implementations that give the
bitsliced AES its working space 512 bytes into their scratch buffers
(`UpdateImpl.small` and `Ctr32Impl.small`), the working space is 1936 bytes
(`Lay.small`), in a frame of 1960 (`encryptS_scrubbed`, `decryptS_scrubbed`).

Over the bitsliced AES (`Ctr32Impl.free` is `none`), the frames of `init`,
`encrypt` and `decrypt` are mostly the working space of the functions they
call, which AES writes, and are wiped whole on return
(`Impl.Scrub.X86_64.scrubAll`); the frames of 312 bytes over the others
are wiped whole too, in aligned 16-byte stores; their
postconditions read the memory on return only within the key context, or
the data and the synthetic IV (`initOut`, `encryptPostOut_local`,
`decryptPostOut_local`).
-/

@[expose] public section

namespace VG.Proof.AesSiv.X86_64

open VG VG.X86_64 VG.Impl.AesSiv.X86_64
open VG.Proof.Aes.X86_64 (Ctr32Impl)
open VG.Proof.CmacAes.X86_64 (UpdateImpl)
open VG.Proof.CmacAes.Stream.X86_64 (ekF)

theorem init_xdepth (v : Ctr32Impl) : (init v.expand v.callee v.suffix).x86_64Depth ≤ 16 := by
  simp only [init, initAt, Impl.CmacAes.X86_64.subkeys, Code.x86_64Depth,
    Proof.CmacAes.X86_64.ctrCall_xdepth, v.noStack, v.expandNoStack]
  decide +kernel

theorem initF_xdepth (v : Ctr32Impl) : (initF ekF v.callee v.suffix).x86_64Depth ≤ 16 := by
  have h : ekF.code.x86_64Depth = 0 := Ctr32Impl.aesni.expandNoStack
  simp only [initF, initAt, Impl.CmacAes.X86_64.subkeys, Code.x86_64Depth,
    Proof.CmacAes.X86_64.ctrCall_xdepth, v.noStack, h]
  decide +kernel

/-- A state satisfying `vg_aes_siv_init`'s precondition, without the working
space. -/
def initFrameSat : State := { initSat with wr := [⟨0x2000, 512⟩] }

theorem initFrameSat_pre : ∃ s, (Spec.Siv.initContract X86_64.abi 2584).pre s := by
  implies_sat [Spec.Siv.initContract, Spec.Siv.initSig, Spec.Siv.initPre, Spec.Siv.initPost,
    X86_64.abi, X86_64.argRegs] [initFrameSat, initSat] using initFrameSat

theorem init_framed (v : Ctr32Impl) :
    Verified X86_64.target
      (Impl.StackScratch.X86_64.withStackScratch 2568 .rcx (init v.expand v.callee v.suffix))
      (Spec.Siv.initContract X86_64.abi 2584) :=
  X86_64.Verified.stackScratch (hpostOut := Proof.AesSiv.initPostOut_local _) (sig := Spec.Siv.initSig) (nm := "scratch") (e := .u64) (n := 320)
    (pre := Spec.Siv.initPre X86_64.abi.ptrBits) (post := Spec.Siv.initPost X86_64.abi.ptrBits)
    (wa := true) (stack := 16) (bytes := 2568) (init_verified v) (by decide) (by decide) (by decide)
    (init_spSafe v) (init_xdepth v) initFrameSat_pre

theorem initS_xdepth (v : Ctr32Impl) : (initS v.expand v.callee v.suffix).x86_64Depth ≤ 16 := by
  have := init_xdepth v
  simp only [initS, init, initAt, Code.x86_64Depth] at this ⊢
  exact this

theorem initFrameSatS_pre : ∃ s, (Spec.Siv.initContract X86_64.abi 1944).pre s := by
  implies_sat [Spec.Siv.initContract, Spec.Siv.initSig, Spec.Siv.initPre, Spec.Siv.initPost,
    X86_64.abi, X86_64.argRegs] [initFrameSat, initSat] using initFrameSat

/-- `init_framed`, over an implementation of `vg_aes_ctr32` given its working
space 512 bytes in (`initS`): a frame of the 1920 bytes of working space,
and 8 more to keep `rsp` aligned. -/
theorem initS_framed (v : Ctr32Impl) (g : Proof.Aes.X86_64.Ctr32Small v.callee) :
    Verified X86_64.target
      (Impl.StackScratch.X86_64.withStackScratch 1928 .rcx (initS v.expand v.callee v.suffix))
      (Spec.Siv.initContract X86_64.abi 1944) :=
  X86_64.Verified.stackScratch (hpostOut := Proof.AesSiv.initPostOut_local _) (sig := Spec.Siv.initSig) (nm := "scratch") (e := .u64) (n := 240)
    (pre := Spec.Siv.initPre X86_64.abi.ptrBits) (post := Spec.Siv.initPost X86_64.abi.ptrBits)
    (wa := true) (stack := 16) (bytes := 1928) (initS_verified v g) (by decide) (by decide) (by decide)
    (initS_spSafe v) (initS_xdepth v) initFrameSatS_pre

theorem initFrameSatF_pre : ∃ s, (Spec.Siv.initContract X86_64.abi 104).pre s := by
  implies_sat [Spec.Siv.initContract, Spec.Siv.initSig, Spec.Siv.initPre, Spec.Siv.initPost,
    X86_64.abi, X86_64.argRegs] [initFrameSat, initSat] using initFrameSat

/-- `init_framed`, over implementations of AES that need no working space
(`initF`): a frame of the 72 bytes of the registers saved, and 16 more to
keep `rsp` aligned. -/
theorem initF_framed (v : Ctr32Impl) (f : Proof.Aes.X86_64.Ctr32Free v.callee) :
    Verified X86_64.target
      (Impl.StackScratch.X86_64.withStackScratch 88 .rcx (initF ekF v.callee v.suffix))
      (Spec.Siv.initContract X86_64.abi 104) :=
  X86_64.Verified.stackScratch (hpostOut := Proof.AesSiv.initPostOut_local _) (sig := Spec.Siv.initSig) (nm := "scratch") (e := .u64) (n := 9)
    (pre := Spec.Siv.initPre X86_64.abi.ptrBits) (post := Spec.Siv.initPost X86_64.abi.ptrBits)
    (wa := true) (stack := 16) (bytes := 88) (initF_verified v f) (by decide) (by decide) (by decide)
    (initF_spSafe v) (initF_xdepth v) initFrameSatF_pre

theorem encrypt_xdepth {g : Lay} (hg : g.Ok) (v : UpdateImpl) :
    (encrypt g.x g.n v.callee v.ctr.callee v.ctr.suffix).x86_64Depth ≤ 16 := by
  have := v.xdepth
  rcases hg with rfl | rfl | rfl
  all_goals
  simp only [encrypt, encryptCore, encS2v, s2vAds, cmacOf, cmacPre, finish, shortTail, longTail, shortMac, longMac,
    copy, ctr, ctrWhole, ctrBody, ctrMin, xorBytes, callUpdate, callFinalize,
    Impl.CmacAes.X86_64.finalize, Impl.CmacAes.X86_64.finPre,
    Impl.CmacAes.Stream.X86_64.copy, Code.x86_64Depth, Proof.CmacAes.X86_64.ctrCall_xdepth, v.ctr.noStack]
  generalize v.callee.code.x86_64Depth = d at this ⊢
  revert d
  decide +kernel

theorem decrypt_xdepth {g : Lay} (hg : g.Ok) (v : UpdateImpl) :
    (decrypt g.x g.n v.callee v.ctr.callee v.ctr.suffix).x86_64Depth ≤ 16 := by
  have := v.xdepth
  rcases hg with rfl | rfl | rfl
  all_goals
  simp only [decrypt, openTail, encS2v, s2vAds, cmacOf, cmacPre, finish, shortTail, longTail, shortMac, longMac,
    copy, ctr, ctrWhole, ctrBody, ctrMin, xorBytes, maskData, callUpdate, callFinalize,
    Impl.CmacAes.X86_64.finalize, Impl.CmacAes.X86_64.finPre,
    Impl.CmacAes.Stream.X86_64.copy, Code.x86_64Depth, Proof.CmacAes.X86_64.ctrCall_xdepth, v.ctr.noStack]
  generalize v.callee.code.x86_64Depth = d at this ⊢
  revert d
  decide +kernel

/-- A state satisfying `vg_aes_siv_encrypt`'s precondition, without the
working space. -/
def encFrameSat : State :=
  { encSat with rd := [⟨0x1000, 512⟩, ⟨0x2000, 0⟩, ⟨0x8008, 8⟩], wr := [⟨0x3000, 0⟩, ⟨0x5000, 16⟩] }

theorem encFrameSat_pre : ∃ s, (Proof.AesSiv.encryptRoundsContract X86_64.abi 2632).pre s := by
  implies_sat [Proof.AesSiv.encryptRoundsContract, Spec.Siv.encryptSig, Spec.Siv.encryptPre, X86_64.abi, X86_64.argRegs,
    X86_64.stackArg, X86_64.stackArgAddr, List.getD, List.range, List.range.loop]
    [encFrameSat, encSat, Mem.readW, Mem.read] using encFrameSat

theorem encFrameSatF_pre : ∃ s, (Proof.AesSiv.encryptRoundsContract X86_64.abi 344).pre s := by
  implies_sat [Proof.AesSiv.encryptRoundsContract, Spec.Siv.encryptSig, Spec.Siv.encryptPre, X86_64.abi, X86_64.argRegs,
    X86_64.stackArg, X86_64.stackArgAddr, List.getD, List.range, List.range.loop]
    [encFrameSat, encSat, Mem.readW, Mem.read] using encFrameSat

theorem encFrameSatS_pre : ∃ s, (Proof.AesSiv.encryptRoundsContract X86_64.abi 1992).pre s := by
  implies_sat [Proof.AesSiv.encryptRoundsContract, Spec.Siv.encryptSig, Spec.Siv.encryptPre, X86_64.abi, X86_64.argRegs,
    X86_64.stackArg, X86_64.stackArgAddr, List.getD, List.range, List.range.loop]
    [encFrameSat, encSat, Mem.readW, Mem.read] using encFrameSat

/-- A state satisfying `vg_aes_siv_decrypt`'s precondition, without the
working space. -/
def decFrameSat : State :=
  { encSat with rd := [⟨0x1000, 512⟩, ⟨0x5000, 16⟩, ⟨0x2000, 0⟩, ⟨0x8008, 8⟩], wr := [⟨0x3000, 0⟩] }

theorem decFrameSat_pre : ∃ s, (Proof.AesSiv.decryptRoundsContract X86_64.abi 2632).pre s := by
  implies_sat [Proof.AesSiv.decryptRoundsContract, Spec.Siv.decryptSig, Spec.Siv.decryptPre, Proof.AesSiv.decryptRoundsPost,
    Spec.Siv.decryptLeak, X86_64.abi, X86_64.argRegs, X86_64.stackArg, X86_64.stackArgAddr, List.getD, List.range,
    List.range.loop] [decFrameSat, encSat, Mem.readW, Mem.read] using decFrameSat

theorem decFrameSatF_pre : ∃ s, (Proof.AesSiv.decryptRoundsContract X86_64.abi 344).pre s := by
  implies_sat [Proof.AesSiv.decryptRoundsContract, Spec.Siv.decryptSig, Spec.Siv.decryptPre, Proof.AesSiv.decryptRoundsPost,
    Spec.Siv.decryptLeak, X86_64.abi, X86_64.argRegs, X86_64.stackArg, X86_64.stackArgAddr, List.getD, List.range,
    List.range.loop] [decFrameSat, encSat, Mem.readW, Mem.read] using decFrameSat

theorem decFrameSatS_pre : ∃ s, (Proof.AesSiv.decryptRoundsContract X86_64.abi 1992).pre s := by
  implies_sat [Proof.AesSiv.decryptRoundsContract, Spec.Siv.decryptSig, Spec.Siv.decryptPre, Proof.AesSiv.decryptRoundsPost,
    Spec.Siv.decryptLeak, X86_64.abi, X86_64.argRegs, X86_64.stackArg, X86_64.stackArgAddr, List.getD, List.range,
    List.range.loop] [decFrameSat, encSat, Mem.readW, Mem.read] using decFrameSat

/-! ## Without secret residue -/

section
open VG.X86_64.Scrub

theorem keyRepr_local {m₁ m₂ : Mem} {p : Addr} {key : List Byte}
    (h : ∀ a, Region.Contains ⟨p, 512⟩ a 1 → m₁ a = m₂ a) (hr : Spec.Siv.KeyRepr m₁ p key) :
    Spec.Siv.KeyRepr m₂ p key := by
  have e {d n : Nat} (hn : d + n ≤ 512) :
      Spec.Aes.bytesAt m₂ (p + BitVec.ofNat 64 d) n = Spec.Aes.bytesAt m₁ (p + BitVec.ofNat 64 d) n := by
    simp only [Spec.Aes.bytesAt]
    refine List.map_congr_left fun i hi => (h _ ?_).symm
    have := List.mem_range.mp hi
    rw [VG.Offset.add_add]; exact VG.Offset.contains_base _ (by omega_using [hn, this]) (by omega_using [hn, this])
  obtain ⟨hl, h1, h2, h3, h4⟩ := hr
  have hn : 16 * (Spec.Aes.rounds (key.length / 8) + 1) ≤ 240 := by
    simp only [Spec.Aes.rounds]; rcases hl with h | h | h <;> rw [h] <;> decide
  refine ⟨hl, ?_, ?_, ?_, ?_⟩
  · have := e (d := 0) (n := 16 * (Spec.Aes.rounds (key.length / 8) + 1)) (by omega_using [hn])
    rw [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero p] at this
    rw [this]; exact h1
  · rw [show p + 240 = p + BitVec.ofNat 64 240 from rfl, e (by decide)]; exact h2
  · rw [show p + 256 = p + BitVec.ofNat 64 256 from rfl, e (by decide)]; exact h3
  · rw [show p + 272 = p + BitVec.ofNat 64 272 from rfl, e (by omega_using [hn])]; exact h4

theorem initOut (stack : Nat) :
    PostOut (Spec.Siv.initContract X86_64.abi stack) (Spec.Siv.initSig.retBits 64) :=
  postOut_of_local (leak := none) ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [key, kl, ctx], _ =>
      simp only [Spec.Siv.initSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hb
      exact keyRepr_local hb.2 h

theorem initF_scrubbed.body (v : Ctr32Impl) (f : Proof.Aes.X86_64.Ctr32Free v.callee) :
    VerifiedScrubbed target (Impl.AesSiv.X86_64.Fn.initF.body v.level v.callee v.suffix)
      (Spec.Siv.initApi.contract X86_64.abi 104) 0 := by
  have := calleeSide_mono (Nat.le_refl _) (Nat.le_refl _) v.side
  have := v.expandSide
  exact verifiedScrubbedAllFill (api := Spec.Siv.initApi) (ks := 0) (n := fun _ => 0)
    (a := Impl.StackScratch.X86_64.withStackScratch 88 .rcx (initF .aesni ⟨"", .block [], v.callee.scrOff⟩ ""))
    { suffix := v.suffix
      code := Impl.StackScratch.X86_64.withStackScratch 88 .rcx (initF ekF v.callee v.suffix)
      stack := 104
      verified := initF_framed v f
      spSafe := VG.X86_64.withStackScratch_spSafe_of (initF_spSafe v) }
    _ (initOut _) (by fill_calls) (Nat.zero_le _) (Nat.le_refl _)
    (ha := by rcases v.scrOk with h | h <;> rw [h] <;> lit_decide)

theorem initF_scrubbed (v : Ctr32Impl) (f : Proof.Aes.X86_64.Ctr32Free v.callee) :
    VerifiedScrubbed target (Impl.AesSiv.X86_64.Fn.initF v.level v.callee v.suffix)
      (Spec.Siv.initApi.contract X86_64.abi (104 + 16)) 0 := by
  have := calleeSide_mono (Nat.le_refl _) (Nat.le_refl _) v.side
  have := v.expandSide
  have hf := fill_facts (ks := 0) (stack := 104) (n := fun _ => 0) (k := v.level.level)
    (a := Impl.StackScratch.X86_64.withStackScratch 88 .rcx (initF .aesni ⟨"", .block [], v.callee.scrOff⟩ ""))
    (by fill_calls : Fill _ _ _ (Impl.StackScratch.X86_64.withStackScratch 88 .rcx (initF ekF v.callee v.suffix)))
    (by rcases v.scrOk with h | h <;> rw [h] <;> lit_decide)
  unfold Impl.AesSiv.X86_64.Fn.initF
  exact VG.X86_64.Scrub.framed_scrubKs (c := Impl.StackScratch.X86_64.withStackScratch 88 .rcx (initF ekF v.callee v.suffix)) (n := 104) (initF_scrubbed.body v f) (initOut _)
    (VG.X86_64.withStackScratch_spSafe_of (initF_spSafe v)) hf.1 (Nat.le_refl _) hf.2
    (hsat := by exact VG.X86_64.sat_regsOf [0, 32, 0] (by decide) (by decide) (by decide +kernel) (by exact Or.inl (by decide)))

theorem initF_spSafeFn (v : Ctr32Impl) :
    (Impl.AesSiv.X86_64.Fn.initF v.level v.callee v.suffix).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.AesSiv.X86_64.Fn.initF
  exact VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe (VG.X86_64.withStackScratch_spSafe_of (initF_spSafe v)))

theorem initS_scrubbed.body (v : Ctr32Impl) (g : Proof.Aes.X86_64.Ctr32Small v.callee) :
    VerifiedScrubbed target (Impl.AesSiv.X86_64.Fn.initS.body v.level v.expand v.callee v.suffix)
      (Spec.Siv.initApi.contract X86_64.abi 1944) 0 := by
  have := calleeSide_mono (Nat.le_refl _) (Nat.le_refl _) v.side
  have := v.expandSide
  exact verifiedScrubbedAllFill (api := Spec.Siv.initApi) (ks := 0) (n := fun _ => 0)
    (a := Impl.StackScratch.X86_64.withStackScratch 1928 .rcx (initS ⟨"", .block []⟩ ⟨"", .block [], v.callee.scrOff⟩ ""))
    { suffix := v.suffix
      code := Impl.StackScratch.X86_64.withStackScratch 1928 .rcx (initS v.expand v.callee v.suffix)
      stack := 1944
      verified := initS_framed v g
      spSafe := VG.X86_64.withStackScratch_spSafe_of (initS_spSafe v) }
    _ (initOut _) (by fill_calls) (Nat.zero_le _) (Nat.le_refl _)
    (ha := by rcases v.scrOk with h | h <;> rw [h] <;> lit_decide)

theorem initS_scrubbed (v : Ctr32Impl) (g : Proof.Aes.X86_64.Ctr32Small v.callee) :
    VerifiedScrubbed target (Impl.AesSiv.X86_64.Fn.initS v.level v.expand v.callee v.suffix)
      (Spec.Siv.initApi.contract X86_64.abi (1944 + 16)) 0 := by
  have := calleeSide_mono (Nat.le_refl _) (Nat.le_refl _) v.side
  have := v.expandSide
  have hf := fill_facts (ks := 0) (stack := 1944) (n := fun _ => 0) (k := v.level.level)
    (a := Impl.StackScratch.X86_64.withStackScratch 1928 .rcx (initS ⟨"", .block []⟩ ⟨"", .block [], v.callee.scrOff⟩ ""))
    (by fill_calls : Fill _ _ _ (Impl.StackScratch.X86_64.withStackScratch 1928 .rcx (initS v.expand v.callee v.suffix)))
    (by rcases v.scrOk with h | h <;> rw [h] <;> lit_decide)
  unfold Impl.AesSiv.X86_64.Fn.initS
  exact VG.X86_64.Scrub.framed_scrubKs (c := Impl.StackScratch.X86_64.withStackScratch 1928 .rcx (initS v.expand v.callee v.suffix)) (n := 1944) (initS_scrubbed.body v g) (initOut _)
    (VG.X86_64.withStackScratch_spSafe_of (initS_spSafe v)) hf.1 (Nat.le_refl _) hf.2
    (hsat := by exact VG.X86_64.sat_regsOf [0, 32, 0] (by decide) (by decide) (by decide +kernel) (by exact Or.inl (by decide)))

theorem initS_spSafeFn (v : Ctr32Impl) :
    (Impl.AesSiv.X86_64.Fn.initS v.level v.expand v.callee v.suffix).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.AesSiv.X86_64.Fn.initS
  exact VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe (VG.X86_64.withStackScratch_spSafe_of (initS_spSafe v)))

theorem init_scrubbed.body (v : Ctr32Impl) :
    VerifiedScrubbed target (Impl.AesSiv.X86_64.Fn.init.body v.level v.expand v.callee v.suffix)
      (Spec.Siv.initApi.contract X86_64.abi 2584) 0 := by
  have := calleeSide_mono (Nat.le_refl _) (Nat.le_refl _) v.side
  have := v.expandSide
  exact verifiedScrubbedAllFill (api := Spec.Siv.initApi) (ks := 0) (n := fun _ => 0)
    (a := Impl.StackScratch.X86_64.withStackScratch 2568 .rcx (init ⟨"", .block []⟩ ⟨"", .block [], v.callee.scrOff⟩ ""))
    { suffix := v.suffix
      code := Impl.StackScratch.X86_64.withStackScratch 2568 .rcx (init v.expand v.callee v.suffix)
      stack := 2584
      verified := init_framed v
      spSafe := VG.X86_64.withStackScratch_spSafe_of (init_spSafe v) }
    _ (initOut _) (by fill_calls) (Nat.zero_le _) (Nat.le_refl _)
    (ha := by rcases v.scrOk with h | h <;> rw [h] <;> lit_decide)

theorem init_scrubbed (v : Ctr32Impl) :
    VerifiedScrubbed target (Impl.AesSiv.X86_64.Fn.init v.level v.expand v.callee v.suffix)
      (Spec.Siv.initApi.contract X86_64.abi (2584 + 16)) 0 := by
  have := calleeSide_mono (Nat.le_refl _) (Nat.le_refl _) v.side
  have := v.expandSide
  have hf := fill_facts (ks := 0) (stack := 2584) (n := fun _ => 0) (k := v.level.level)
    (a := Impl.StackScratch.X86_64.withStackScratch 2568 .rcx (init ⟨"", .block []⟩ ⟨"", .block [], v.callee.scrOff⟩ ""))
    (by fill_calls : Fill _ _ _ (Impl.StackScratch.X86_64.withStackScratch 2568 .rcx (init v.expand v.callee v.suffix)))
    (by rcases v.scrOk with h | h <;> rw [h] <;> lit_decide)
  unfold Impl.AesSiv.X86_64.Fn.init
  exact VG.X86_64.Scrub.framed_scrubKs (c := Impl.StackScratch.X86_64.withStackScratch 2568 .rcx (init v.expand v.callee v.suffix)) (n := 2584) (init_scrubbed.body v) (initOut _)
    (VG.X86_64.withStackScratch_spSafe_of (init_spSafe v)) hf.1 (Nat.le_refl _) hf.2
    (hsat := by exact VG.X86_64.sat_regsOf [0, 32, 0] (by decide) (by decide) (by decide +kernel) (by exact Or.inl (by decide)))

theorem init_spSafeFn (v : Ctr32Impl) :
    (Impl.AesSiv.X86_64.Fn.init v.level v.expand v.callee v.suffix).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  unfold Impl.AesSiv.X86_64.Fn.init
  exact VG.X86_64.Scrub.framed_spSafe (scrubKs_spSafe (VG.X86_64.withStackScratch_spSafe_of (init_spSafe v)))

theorem encryptF_scrubbed (v : UpdateImpl) (f : Proof.CmacAes.X86_64.UpdateFree v.callee) (fc : Proof.Aes.X86_64.Ctr32Free v.ctr.callee) :
    VerifiedScrubbed target (Impl.AesSiv.X86_64.Fn.encryptF (v.level.join v.ctr.level) v.callee v.ctr.callee v.ctr.suffix)
      (Spec.Siv.encryptApi.contract X86_64.abi 344) 0 := by
  have := calleeSide_mono (level_join_left v.level v.ctr.level) (Nat.le_refl _) v.side
  have := calleeSide_mono (level_join_right v.level v.ctr.level) (Nat.le_refl _) v.ctr.side
  exact (goVerifiedScrubbedFillGL (lm := Impl.Scrub.X86_64.loopMin) (sig := Spec.Siv.encryptSig) (nm := "work")
    (e := .u64) (n := 36) (pre := Spec.Siv.encryptPre 64) (post := Proof.AesSiv.encryptRoundsPost 64) (wa := true)
    (stack := 16) (bytes := 312) (ks := 0) (nf := fun s => if s = "u" then 8 else 0)
    (a := Impl.StackScratch.X86_64.withStackArgScratchG 312 16 1
      (encrypt csImmF dOffF ⟨"u", .block []⟩ ⟨"", .block [], v.ctr.callee.scrOff⟩ ""))
    (v.level.join v.ctr.level) (encryptF_verified v f fc) (by decide) (by decide) (encrypt_spSafe (.inr (.inl rfl)) v) (encrypt_xdepth (.inr (.inl rfl)) v)
    (by fill_calls) (Nat.zero_le _) (Nat.le_refl _) (Proof.AesSiv.encryptPre_local _) (Proof.AesSiv.encryptPost_local _)
    (fun vs m m₁ m₂ r hl _ hb => Proof.AesSiv.encryptPostOut_local _ vs m m₁ m₂ r hl hb) encFrameSatF_pre
    (ha := by rcases v.ctr.scrOk with h | h <;> rw [h] <;> lit_decide)).post_mono id
    (Proof.AesSiv.encrypt_keyedImp 64)

theorem encryptF_spSafeFn (v : UpdateImpl) :
    (Impl.AesSiv.X86_64.Fn.encryptF (v.level.join v.ctr.level) v.callee v.ctr.callee v.ctr.suffix).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (X86_64.withStackArgScratchG_spSafe (encrypt_spSafe (.inr (.inl rfl)) v)))

theorem encryptS_scrubbed (v : UpdateImpl) (f : Proof.CmacAes.X86_64.UpdateSmall v.callee) (fc : Proof.Aes.X86_64.Ctr32Small v.ctr.callee) :
    VerifiedScrubbed target (Impl.AesSiv.X86_64.Fn.encryptS (v.level.join v.ctr.level) v.callee v.ctr.callee v.ctr.suffix)
      (Spec.Siv.encryptApi.contract X86_64.abi 1992) 0 := by
  have := calleeSide_mono (level_join_left v.level v.ctr.level) (Nat.le_refl _) v.side
  have := calleeSide_mono (level_join_right v.level v.ctr.level) (Nat.le_refl _) v.ctr.side
  exact (goVerifiedScrubbedFillGL (lm := Impl.Scrub.X86_64.loopMin) (sig := Spec.Siv.encryptSig) (nm := "work")
    (e := .u64) (n := 242) (pre := Spec.Siv.encryptPre 64) (post := Proof.AesSiv.encryptRoundsPost 64) (wa := true)
    (stack := 16) (bytes := 1960) (ks := 0) (nf := fun s => if s = "u" then 8 else 0)
    (a := Impl.StackScratch.X86_64.withStackArgScratchG 1960 16 1
      (encrypt csImmS dOffS ⟨"u", .block []⟩ ⟨"", .block [], v.ctr.callee.scrOff⟩ ""))
    (v.level.join v.ctr.level) (encryptS_verified v f fc) (by decide) (by decide) (encrypt_spSafe (.inr (.inr rfl)) v) (encrypt_xdepth (.inr (.inr rfl)) v)
    (by fill_calls) (Nat.zero_le _) (Nat.le_refl _) (Proof.AesSiv.encryptPre_local _) (Proof.AesSiv.encryptPost_local _)
    (fun vs m m₁ m₂ r hl _ hb => Proof.AesSiv.encryptPostOut_local _ vs m m₁ m₂ r hl hb) encFrameSatS_pre
    (ha := by rcases v.ctr.scrOk with h | h <;> rw [h] <;> lit_decide)).post_mono id
    (Proof.AesSiv.encrypt_keyedImp 64)

theorem encryptS_spSafeFn (v : UpdateImpl) :
    (Impl.AesSiv.X86_64.Fn.encryptS (v.level.join v.ctr.level) v.callee v.ctr.callee v.ctr.suffix).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (X86_64.withStackArgScratchG_spSafe (encrypt_spSafe (.inr (.inr rfl)) v)))

theorem encrypt_scrubbed (v : UpdateImpl) :
    VerifiedScrubbed target (Impl.AesSiv.X86_64.Fn.encrypt (v.level.join v.ctr.level) v.callee v.ctr.callee v.ctr.suffix)
      (Spec.Siv.encryptApi.contract X86_64.abi 2632) 0 := by
  have := calleeSide_mono (level_join_left v.level v.ctr.level) (Nat.le_refl _) v.side
  have := calleeSide_mono (level_join_right v.level v.ctr.level) (Nat.le_refl _) v.ctr.side
  exact (goVerifiedScrubbedFillGL (lm := Impl.Scrub.X86_64.loopMin) (sig := Spec.Siv.encryptSig) (nm := "work")
    (e := .u64) (n := 322) (pre := Spec.Siv.encryptPre 64) (post := Proof.AesSiv.encryptRoundsPost 64) (wa := true)
    (stack := 16) (bytes := 2600) (ks := 0) (nf := fun s => if s = "u" then 8 else 0)
    (a := Impl.StackScratch.X86_64.withStackArgScratchG 2600 16 1
      (encrypt csImm dOff ⟨"u", .block []⟩ ⟨"", .block [], v.ctr.callee.scrOff⟩ ""))
    (v.level.join v.ctr.level) (encrypt_verified v) (by decide) (by decide) (encrypt_spSafe (.inl rfl) v) (encrypt_xdepth (.inl rfl) v)
    (by fill_calls) (Nat.zero_le _) (Nat.le_refl _) (Proof.AesSiv.encryptPre_local _) (Proof.AesSiv.encryptPost_local _)
    (fun vs m m₁ m₂ r hl _ hb => Proof.AesSiv.encryptPostOut_local _ vs m m₁ m₂ r hl hb) encFrameSat_pre
    (ha := by rcases v.ctr.scrOk with h | h <;> rw [h] <;> lit_decide)).post_mono id
    (Proof.AesSiv.encrypt_keyedImp 64)

theorem encrypt_spSafeFn (v : UpdateImpl) :
    (Impl.AesSiv.X86_64.Fn.encrypt (v.level.join v.ctr.level) v.callee v.ctr.callee v.ctr.suffix).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (X86_64.withStackArgScratchG_spSafe (encrypt_spSafe (.inl rfl) v)))

theorem decryptF_scrubbed (v : UpdateImpl) (f : Proof.CmacAes.X86_64.UpdateFree v.callee) (fc : Proof.Aes.X86_64.Ctr32Free v.ctr.callee) :
    VerifiedScrubbed target (Impl.AesSiv.X86_64.Fn.decryptF (v.level.join v.ctr.level) v.callee v.ctr.callee v.ctr.suffix)
      (Spec.Siv.decryptApi.contract X86_64.abi 344) 32 := by
  have := calleeSide_mono (level_join_left v.level v.ctr.level) (Nat.le_refl _) v.side
  have := calleeSide_mono (level_join_right v.level v.ctr.level) (Nat.le_refl _) v.ctr.side
  exact (goVerifiedScrubbedFillGL (lm := Impl.Scrub.X86_64.loopMin) (sig := Spec.Siv.decryptSig) (nm := "work")
    (e := .u64) (n := 36) (pre := Spec.Siv.decryptPre 64) (post := Proof.AesSiv.decryptRoundsPost 64) (wa := true)
    (stack := 16) (bytes := 312)
    (leak := some (Spec.Siv.decryptLeak 64)) (ks := 0) (nf := fun s => if s = "u" then 8 else 0)
    (a := Impl.StackScratch.X86_64.withStackArgScratchG 312 16 1
      (decrypt csImmF dOffF ⟨"u", .block []⟩ ⟨"", .block [], v.ctr.callee.scrOff⟩ ""))
    (v.level.join v.ctr.level) (decryptF_verified v f fc) (by decide) (by decide) (decrypt_spSafe (.inr (.inl rfl)) v) (decrypt_xdepth (.inr (.inl rfl)) v)
    (by fill_calls) (Nat.zero_le _) (Nat.le_refl _) (Proof.AesSiv.decryptPre_local _) (Proof.AesSiv.decryptPost_local _)
    (fun vs m m₁ m₂ r hl _ hb => Proof.AesSiv.decryptPostOut_local _ vs m m₁ m₂ r hl hb) decFrameSatF_pre (hleak := Proof.AesSiv.decryptLeak_local _)
    (ha := by rcases v.ctr.scrOk with h | h <;> rw [h] <;> lit_decide)).post_mono id
    (Proof.AesSiv.decrypt_keyedImp 64)

theorem decryptF_spSafeFn (v : UpdateImpl) :
    (Impl.AesSiv.X86_64.Fn.decryptF (v.level.join v.ctr.level) v.callee v.ctr.callee v.ctr.suffix).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (X86_64.withStackArgScratchG_spSafe (decrypt_spSafe (.inr (.inl rfl)) v)))

theorem decryptS_scrubbed (v : UpdateImpl) (f : Proof.CmacAes.X86_64.UpdateSmall v.callee) (fc : Proof.Aes.X86_64.Ctr32Small v.ctr.callee) :
    VerifiedScrubbed target (Impl.AesSiv.X86_64.Fn.decryptS (v.level.join v.ctr.level) v.callee v.ctr.callee v.ctr.suffix)
      (Spec.Siv.decryptApi.contract X86_64.abi 1992) 32 := by
  have := calleeSide_mono (level_join_left v.level v.ctr.level) (Nat.le_refl _) v.side
  have := calleeSide_mono (level_join_right v.level v.ctr.level) (Nat.le_refl _) v.ctr.side
  exact (goVerifiedScrubbedFillGL (lm := Impl.Scrub.X86_64.loopMin) (sig := Spec.Siv.decryptSig) (nm := "work")
    (e := .u64) (n := 242) (pre := Spec.Siv.decryptPre 64) (post := Proof.AesSiv.decryptRoundsPost 64) (wa := true)
    (stack := 16) (bytes := 1960)
    (leak := some (Spec.Siv.decryptLeak 64)) (ks := 0) (nf := fun s => if s = "u" then 8 else 0)
    (a := Impl.StackScratch.X86_64.withStackArgScratchG 1960 16 1
      (decrypt csImmS dOffS ⟨"u", .block []⟩ ⟨"", .block [], v.ctr.callee.scrOff⟩ ""))
    (v.level.join v.ctr.level) (decryptS_verified v f fc) (by decide) (by decide) (decrypt_spSafe (.inr (.inr rfl)) v) (decrypt_xdepth (.inr (.inr rfl)) v)
    (by fill_calls) (Nat.zero_le _) (Nat.le_refl _) (Proof.AesSiv.decryptPre_local _) (Proof.AesSiv.decryptPost_local _)
    (fun vs m m₁ m₂ r hl _ hb => Proof.AesSiv.decryptPostOut_local _ vs m m₁ m₂ r hl hb) decFrameSatS_pre (hleak := Proof.AesSiv.decryptLeak_local _)
    (ha := by rcases v.ctr.scrOk with h | h <;> rw [h] <;> lit_decide)).post_mono id
    (Proof.AesSiv.decrypt_keyedImp 64)

theorem decryptS_spSafeFn (v : UpdateImpl) :
    (Impl.AesSiv.X86_64.Fn.decryptS (v.level.join v.ctr.level) v.callee v.ctr.callee v.ctr.suffix).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (X86_64.withStackArgScratchG_spSafe (decrypt_spSafe (.inr (.inr rfl)) v)))

theorem decrypt_scrubbed (v : UpdateImpl) :
    VerifiedScrubbed target (Impl.AesSiv.X86_64.Fn.decrypt (v.level.join v.ctr.level) v.callee v.ctr.callee v.ctr.suffix)
      (Spec.Siv.decryptApi.contract X86_64.abi 2632) 32 := by
  have := calleeSide_mono (level_join_left v.level v.ctr.level) (Nat.le_refl _) v.side
  have := calleeSide_mono (level_join_right v.level v.ctr.level) (Nat.le_refl _) v.ctr.side
  exact (goVerifiedScrubbedFillGL (lm := Impl.Scrub.X86_64.loopMin) (sig := Spec.Siv.decryptSig) (nm := "work")
    (e := .u64) (n := 322) (pre := Spec.Siv.decryptPre 64) (post := Proof.AesSiv.decryptRoundsPost 64) (wa := true)
    (stack := 16) (bytes := 2600)
    (leak := some (Spec.Siv.decryptLeak 64)) (ks := 0) (nf := fun s => if s = "u" then 8 else 0)
    (a := Impl.StackScratch.X86_64.withStackArgScratchG 2600 16 1
      (decrypt csImm dOff ⟨"u", .block []⟩ ⟨"", .block [], v.ctr.callee.scrOff⟩ ""))
    (v.level.join v.ctr.level) (decrypt_verified v) (by decide) (by decide) (decrypt_spSafe (.inl rfl) v) (decrypt_xdepth (.inl rfl) v)
    (by fill_calls) (Nat.zero_le _) (Nat.le_refl _) (Proof.AesSiv.decryptPre_local _) (Proof.AesSiv.decryptPost_local _)
    (fun vs m m₁ m₂ r hl _ hb => Proof.AesSiv.decryptPostOut_local _ vs m m₁ m₂ r hl hb) decFrameSat_pre (hleak := Proof.AesSiv.decryptLeak_local _)
    (ha := by rcases v.ctr.scrOk with h | h <;> rw [h] <;> lit_decide)).post_mono id
    (Proof.AesSiv.decrypt_keyedImp 64)

theorem decrypt_spSafeFn (v : UpdateImpl) :
    (Impl.AesSiv.X86_64.Fn.decrypt (v.level.join v.ctr.level) v.callee v.ctr.callee v.ctr.suffix).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  goFramed_spSafe (scrubKs_spSafe (X86_64.withStackArgScratchG_spSafe (decrypt_spSafe (.inl rfl) v)))

end

end VG.Proof.AesSiv.X86_64
