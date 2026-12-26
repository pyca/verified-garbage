module

public import VerifiedGarbage.Impl.Sm3.PPC64LE.Fn
public import VerifiedGarbage.Impl.Sm3.PPC64LE.Stream
public import VerifiedGarbage.Impl.StackScratch.PPC64LE
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubProved
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.MdStream.PPC64LE.Finalize
public import VerifiedGarbage.Proof.Sm3.Md
public import VerifiedGarbage.Proof.Sm3.PPC64LE.Compress
public import VerifiedGarbage.Proof.Sm3.Scratch
public import VerifiedGarbage.Spec.Sm3.Contract
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Inline
import VerifiedGarbage.Proof.Framework.PPC64LE.Residue
import VerifiedGarbage.Proof.Framework.PPC64LE.StackScratch
import VerifiedGarbage.Proof.Framework.PPC64LE.TaintMono
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.MdStream.PPC64LE.Common
import VerifiedGarbage.Proof.MdStream.PPC64LE.Words
import VerifiedGarbage.Proof.Sm3.Stream
meta import VerifiedGarbage.Impl.Sm3.PPC64LE.Stream
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Residue
meta import VerifiedGarbage.Proof.Framework.PPC64LE.TaintMono
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MdStream.PPC64LE.Common
meta import VerifiedGarbage.Proof.MdStream.PPC64LE.Finalize
meta import VerifiedGarbage.Proof.MdStream.PPC64LE.Words
meta import VerifiedGarbage.Proof.Sm3.Md
meta import VerifiedGarbage.Proof.Sm3.PPC64LE.Compress
meta import VerifiedGarbage.Proof.Sm3.Stream
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedScrub

/-!
# Streaming SM3 on PPC64LE: `init`
-/

@[expose] public section

namespace VG.Proof.Sm3.PPC64LE.Stream

open VG VG.PPC64LE VG.Impl.Sm3.PPC64LE.Stream
open VG.Proof.Sm3.PPC64LE (writeState stateAt_writeState contains_offset)
open VG.Proof.MdStream.PPC64LE (WP.cons)
open VG.Spec.Sm3 (stateAt iv)

/-- The three instructions storing the 32-bit word `x` at `off(r3)`. -/
def word (x : BitVec 32) (off : Nat) : List Instr :=
  [.lis .r8 (x.extractLsb' 16 16), .ori .r8 .r8 (x.extractLsb' 0 16), .store .w .r8 .r3 off]

theorem init_eq : init = .block (word iv[0] 0 ++ word iv[1] 4 ++ word iv[2] 8 ++ word iv[3] 12 ++
    word iv[4] 16 ++ word iv[5] 20 ++ word iv[6] 24 ++ word iv[7] 28) := rfl

theorem word_ok {x : BitVec 32} {off : Nat} (ho : off < 2 ^ 15) {rest : List Instr}
    {s : State} {Q : State → Prop} (hout : InRegions s.wr (s.gpr .r3 + BitVec.ofNat 64 off) 4)
    (k : ∀ s', (∀ r, r ≠ .r8 → s'.gpr r = s.gpr r) → s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp →
      s'.mem = s.mem.writeW (s.gpr .r3 + BitVec.ofNat 64 off) x → WP isa (.block rest) s' Q) :
    WP isa (.block (word x off ++ rest)) s Q := by
  simp only [word, List.cons_append, List.nil_append]
  refine WP.cons exec_lis (WP.cons exec_ori (WP.cons (exec_store_w (by decide) ho ?_)
    (k _ ?_ rfl rfl rfl ?_)))
  · simpa [State.write] using hout
  · intro r hr; simp [State.write, hr]
  · simp only [State.write, ite_true, show Reg.r3 ≠ .r8 by decide, ite_false]
    congr 1
    exact lis_ori x

theorem init_correct {s₀ : State} (hp : Proof.Sm3.initPPC64LE.pre s₀) :
    WP isa init s₀ fun s' => ((∀ r ∈ preserved, s'.gpr r = s₀.gpr r) ∧ s'.sp = s₀.sp) ∧
      Proof.Sm3.initPPC64LE.post s₀ s' := by
  obtain ⟨-, hwr⟩ := hp
  have o : ∀ k, k < 8 → InRegions s₀.wr (s₀.gpr .r3 + BitVec.ofNat 64 (4 * k)) 4 :=
    fun k hk => ⟨⟨s₀.gpr .r3, 96⟩, by simp [hwr], contains_offset (by omega_using [hk]) (by omega_using [hk])⟩
  rw [init_eq, ← List.append_nil (_ ++ word iv[7] 28)]
  simp only [List.append_assoc]
  refine word_ok (by omega_using []) (o 0 (by omega_using [])) fun s1 g1 _ wr1 sp1 m1 => ?_
  refine word_ok (by omega_using []) (by rw [wr1, g1 _ (by decide)]; exact o 1 (by omega_using []))
    fun s2 g2 _ wr2 sp2 m2 => ?_
  refine word_ok (by omega_using []) (by rw [wr2, wr1, g2 _ (by decide), g1 _ (by decide)]; exact o 2 (by omega_using []))
    fun s3 g3 _ wr3 sp3 m3 => ?_
  refine word_ok (by omega_using [])
    (by rw [wr3, wr2, wr1, g3 _ (by decide), g2 _ (by decide), g1 _ (by decide)]; exact o 3 (by omega_using []))
    fun s4 g4 _ wr4 sp4 m4 => ?_
  refine word_ok (by omega_using [])
    (by rw [wr4, wr3, wr2, wr1, g4 _ (by decide), g3 _ (by decide), g2 _ (by decide), g1 _ (by decide)]
        exact o 4 (by omega_using []))
    fun s5 g5 _ wr5 sp5 m5 => ?_
  refine word_ok (by omega_using [])
    (by rw [wr5, wr4, wr3, wr2, wr1, g5 _ (by decide), g4 _ (by decide), g3 _ (by decide),
          g2 _ (by decide), g1 _ (by decide)]
        exact o 5 (by omega_using []))
    fun s6 g6 _ wr6 sp6 m6 => ?_
  have w6 : s6.wr = s₀.wr := by rw [wr6, wr5, wr4, wr3, wr2, wr1]
  have k6 : s6.gpr .r3 = s₀.gpr .r3 := by
    rw [g6 _ (by decide), g5 _ (by decide), g4 _ (by decide), g3 _ (by decide), g2 _ (by decide),
      g1 _ (by decide)]
  refine word_ok (by omega_using []) (by rw [w6, k6]; exact o 6 (by omega_using [])) fun s7 g7 _ wr7 sp7 m7 => ?_
  have w7 : s7.wr = s₀.wr := by rw [wr7, w6]
  have k7 : s7.gpr .r3 = s₀.gpr .r3 := by rw [g7 _ (by decide), k6]
  refine word_ok (by omega_using []) (by rw [w7, k7]; exact o 7 (by omega_using [])) fun s8 g8 _ _ sp8 m8 =>
    WP.block_nil ?_
  have k8 : ∀ r, r ≠ .r8 → s8.gpr r = s₀.gpr r := fun r h => by
    rw [g8 r h, g7 r h, g6 r h, g5 r h, g4 r h, g3 r h, g2 r h, g1 r h]
  have hm : s8.mem = writeState s₀.mem (s₀.gpr .r3) iv := by
    rw [m8, m7, m6, m5, m4, m3, m2, m1]
    simp only [g7 _ (show Reg.r3 ≠ .r8 by decide), g6 _ (show Reg.r3 ≠ .r8 by decide),
      g5 _ (show Reg.r3 ≠ .r8 by decide), g4 _ (show Reg.r3 ≠ .r8 by decide),
      g3 _ (show Reg.r3 ≠ .r8 by decide), g2 _ (show Reg.r3 ≠ .r8 by decide),
      g1 _ (show Reg.r3 ≠ .r8 by decide)]
    rfl
  refine ⟨⟨fun r hr => k8 r ?_, by rw [sp8, sp7, sp6, sp5, sp4, sp3, sp2, sp1]⟩, ?_⟩
  · revert r; decide
  · show Spec.Sm3.Repr s8.mem (s₀.gpr .r3) []
    rw [hm]
    exact Proof.Sm3.Stream.repr_nil (stateAt_writeState _ _ _)

/-- A state satisfying the precondition. -/
def initSat : State where
  gpr r := match r with
    | .r3 => 0x1000 | _ => 0
  lr := 0
  sp := 0x4000
  mem _ := 0
  rd := []
  wr := [⟨0x1000, 96⟩]

theorem init_verified : Verified PPC64LE.target init Proof.Sm3.initPPC64LE := by
  refine ⟨fun s hs => ?_, ?_, ⟨initSat, rfl, rfl⟩⟩
  · obtain ⟨t, s', he, ⟨hk, hsp⟩, h⟩ := init_correct hs
    exact ⟨t, s', he, ⟨hk, hsp, Exec.lr he (by decide +kernel)
      (by rw [← Code.allInstrs_eq]; decide +kernel)⟩, h⟩
  · refine VG.Taint.constantTime (A := taint) (Taint.ofRegs [.r3]) ?_ (by taint_decide)
    intro s₁ s₂ _ _ h
    refine ⟨h.2, fun r hr => ?_⟩
    simp only [VG.PPC64LE.Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; exact h.1

/-- `vg_sm3_init` returns without secret residue: it reads no memory, so what it leaves is a function of its arguments (`Residue.noResidue_of_blind`). -/
theorem init_noResidue (k : Contract isa) (r : Nat) : NoResidue init k r :=
  Residue.noResidue_of_blind (by decide) k r

end VG.Proof.Sm3.PPC64LE.Stream

end

/-! ### `Sm3.PPC64LE.Stream.Md`, which only this module used -/

section

/-!
# Streaming SM3 on PPC64LE: `update` and `finalize`

`update` and `finalize` are the generic streaming code
(`Impl/MdStream/PPC64LE.lean`), so they are verified by the generic proofs
(`Proof/MdStream/PPC64LE/`) for SM3's instance (`Proof/Sm3/Md.lean`), given
what SM3's own pieces do: its length field and digest (`shape`), that its
compression function is verified (`callee`), and that the taint analysis
accepts its code.
-/

@[expose] public section

namespace VG.Proof.Sm3.PPC64LE.Stream

open VG VG.PPC64LE VG.Proof.MdStream VG.Proof.MdStream.PPC64LE

abbrev params := Impl.Sm3.PPC64LE.Stream.params

theorem dims : Dims params := ⟨by decide, by decide, by decide, by decide⟩

theorem shape : ShapeD (P := params) md 32 where
  le := by decide
  len _ hout := len64_ok (d := params.N + params.B - params.L) (be := true) (by decide) hout
  out _ hin hout hd := by
    refine (out32_ok (n := 8) true (by decide) hin hout hd).mono fun s' ⟨g, rd, wr, sp, m⟩ =>
      ⟨g, rd, wr, sp, ?_⟩
    rw [m, digest_eq, List.take_of_length_le (by simp only [List.length_flatMap, bytes32_length]; decide)]

theorem callee : CalleeOk (P := params) md Impl.Sm3.PPC64LE.compress :=
  ⟨compress_verified.1, by decide +kernel⟩

namespace Update

theorem update_verified : Verified PPC64LE.target Impl.Sm3.PPC64LE.Stream.update Proof.Sm3.updatePPC64LE :=
  have h := MdStream.PPC64LE.Update.verified (name := "vg_sm3_compress") dims callee
    (VG.Taint.constantTime_of_exists (A := taint) (Taint.ofRegs [.r3, .r4, .r5, .r6, .r7])
      (fun _ _ _ _ hp => MdStream.PPC64LE.Update.agree₀ hp) (by taint_decide_sum [VG.Proof.Sm3.PPC64LE.compressSum]))
    (by decide +kernel) (by decide +kernel)
  Verified.of_implies h ⟨fun _ h => h, fun _ _ _ h m hr hc => h Spec.Sm3.iv m hr hc, fun _ _ _ _ h => h, h.2.2⟩

/-- A state satisfying `update`'s precondition. -/
abbrev sat : State := MdStream.PPC64LE.Update.sat params

end Update

namespace Finalize

theorem finalize_verified : Verified PPC64LE.target Impl.Sm3.PPC64LE.Stream.finalize Proof.Sm3.finalizePPC64LE :=
  have h := MdStream.PPC64LE.Finalize.verifiedD (name := "vg_sm3_compress") dims shape callee
    (VG.Taint.constantTime_of_exists (A := taint) (Taint.ofRegs [.r3, .r4, .r5, .r6])
      (fun _ _ _ _ hp => MdStream.PPC64LE.Finalize.agree₀D hp) (by taint_decide_sum [VG.Proof.Sm3.PPC64LE.compressSum]))
    (by decide +kernel) (by decide +kernel)
  Verified.of_implies h
    ⟨fun _ h => h, fun _ _ _ h m hr hc => by
      have := h Spec.Sm3.iv m hr trivial hc
      exact this.trans (List.take_of_length_le (Nat.le_of_eq (md.digest_length _))),
      fun _ _ _ _ h => h, h.2.2⟩

/-- A state satisfying `finalize`'s precondition. -/
abbrev sat : State := MdStream.PPC64LE.Finalize.satD params 32

end Finalize

end VG.Proof.Sm3.PPC64LE.Stream

end

end

/-!
# SM3 on PPC64LE: the shared contracts

The proofs are written against per-target contracts
(`Proof/Sm3/PPC64LE/Compress.lean`); these theorems move them to the shared
contracts of `Spec/Sm3/Contract.lean`, which the artifacts are emitted with.

`update` and `finalize` keep their working space (20 words: the compression
function's 112 bytes, then the registers the streaming code saves) in a frame
of their own: they are `updateScratch` and `finalizeScratch` (the shared
contracts with the working space as an argument, `Proof/Sm3/Scratch.lean`)
run in a frame that allocates it (`Verified.stackScratch`).
-/

@[expose] public section

namespace VG.Proof.Sm3.PPC64LE.Shared

open _root_.VG.PPC64LE

theorem init :
    Verified PPC64LE.target Impl.Sm3.PPC64LE.Stream.init (Spec.Sm3.initContract PPC64LE.abi) :=
  Proof.Sm3.PPC64LE.Stream.init_verified.of_implies (by
    contract_implies [Spec.Sm3.initContract, Spec.Sm3.initSig, Proof.Sm3.initPPC64LE,
      PPC64LE.abi, PPC64LE.argRegs]
      [Proof.Sm3.PPC64LE.Stream.initSat] using Proof.Sm3.PPC64LE.Stream.initSat)

theorem updateScratch :
    Verified PPC64LE.target Impl.Sm3.PPC64LE.Stream.update (Proof.Sm3.updateScratchContract PPC64LE.abi 20 48) :=
  Proof.Sm3.PPC64LE.Stream.Update.update_verified.of_implies (by
    sig_implies [Proof.Sm3.updateScratchContract, Proof.Sm3.updateScratchSig, Spec.Sm3.updateSig,
      Proof.Sm3.updatePPC64LE, PPC64LE.abi, PPC64LE.argRegs]
      [Proof.Sm3.PPC64LE.Stream.Update.sat,
        MdStream.PPC64LE.Update.sat, Impl.Sm3.PPC64LE.Stream.params] using Proof.Sm3.PPC64LE.Stream.Update.sat)

theorem finalizeScratch :
    Verified PPC64LE.target Impl.Sm3.PPC64LE.Stream.finalize (Proof.Sm3.finalizeScratchContract PPC64LE.abi 20 48) :=
  Proof.Sm3.PPC64LE.Stream.Finalize.finalize_verified.of_implies (by
    sig_implies [Proof.Sm3.finalizeScratchContract, Proof.Sm3.finalizeScratchSig, Spec.Sm3.finalizeSig,
      Proof.Sm3.finalizePPC64LE, PPC64LE.abi, PPC64LE.argRegs]
      [Proof.Sm3.PPC64LE.Stream.Finalize.sat,
        MdStream.PPC64LE.Finalize.satD, Impl.Sm3.PPC64LE.Stream.params] using Proof.Sm3.PPC64LE.Stream.Finalize.sat)

theorem update : Verified PPC64LE.target
    (Impl.StackScratch.PPC64LE.withStackScratch 192 .r7 Impl.Sm3.PPC64LE.Stream.update)
    (Spec.Sm3.updateContract PPC64LE.abi (48 + 192)) :=
  PPC64LE.Verified.stackScratch (sig := Spec.Sm3.updateSig) (nm := "scratch") (e := .u64) (n := 20)
    (stack := 48) (bytes := 192)
    (by rw [← Proof.Sm3.updateScratchContract_eq]; exact updateScratch) (by decide) (by decide)
    (fun _ _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Sm3.updatePost_local _)
    (fun vs m m₁ m₂ r hl _ hb h => Proof.Sm3.updatePostOut_local _ vs m m₁ m₂ r hl hb h)
    (PPC64LE.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

theorem finalize : Verified PPC64LE.target
    (Impl.StackScratch.PPC64LE.withStackScratch 192 .r6 Impl.Sm3.PPC64LE.Stream.finalize)
    (Spec.Sm3.finalizeContract PPC64LE.abi (48 + 192)) :=
  PPC64LE.Verified.stackScratch (sig := Spec.Sm3.finalizeSig) (nm := "scratch") (e := .u64) (n := 20)
    (stack := 48) (bytes := 192)
    (by rw [← Proof.Sm3.finalizeScratchContract_eq]; exact finalizeScratch) (by decide) (by decide)
    (fun _ _ _ _ _ => by rw [Curry.apply_const]; trivial) (Proof.Sm3.finalizePost_local _)
    (fun vs m m₁ m₂ r hl _ hb h => Proof.Sm3.finalizePostOut_local _ vs m m₁ m₂ r hl hb h)
    (PPC64LE.sat_regs (by decide) (by decide) (by decide +kernel) (by rw [Curry.apply_const]; trivial))

end VG.Proof.Sm3.PPC64LE.Shared

end

/-!
# SM3 on PPC64LE, without secret residue

The streaming functions with frames, followed by
`Impl.Scrub.PPC64LE.scrubTail` (`PPC64LE.Scrub.verifiedScrubbedAll`), which clears the
volatile registers and the stack their frames used. Their postconditions
read the memory on return only within their buffers. HMAC, PBKDF2 and the
other functions built on the hash call their code as internal functions of
their own (`*_scratch`), not these. The `init` functions read no memory, and
need no clearing (`Proof/Sm3/PPC64LE/Stream/Init.lean`).
-/

@[expose] public section

namespace VG.Proof.Sm3.PPC64LE

open VG.PPC64LE VG.PPC64LE.Scrub

/-- `vg_sm3_update` as emitted (`Impl.Sm3.PPC64LE.Fn.update`) meets its contract
in constant time and returns without secret residue. -/
theorem update_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Sm3.PPC64LE.Fn.update
      (Spec.Sm3.updateContract PPC64LE.abi (48 + 192 + 56)) 0 :=
  framedScrubbedAll (api := Spec.Sm3.updateApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 192 .r7 Impl.Sm3.PPC64LE.Stream.update
      verified := Shared.update }
    240 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm3.updatePostOut_local 64))
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_sm3_finalize` as emitted (`Impl.Sm3.PPC64LE.Fn.finalize`) meets its
contract in constant time and returns without secret residue. -/
theorem finalize_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Sm3.PPC64LE.Fn.finalize
      (Spec.Sm3.finalizeContract PPC64LE.abi (48 + 192 + 56)) 0 :=
  framedScrubbedAll (api := Spec.Sm3.finalizeApi) {
      code := Impl.StackScratch.PPC64LE.withStackScratch 192 .r6 Impl.Sm3.PPC64LE.Stream.finalize
      verified := Shared.finalize }
    240 ⟨true, true, [.r4, .r5, .r6, .r7, .r8, .r9, .r10, .r11, .r12], false, [], []⟩
    (postOut_of_local (leak := none) ScrubAbi.plain (Proof.Sm3.finalizePostOut_local 64))
    (by dsimp only; lit_decide)
    (hsat := by ppc_frame_sat)

/-- `vg_sm3_init` needs no cleanup: it reads no memory, so what it leaves is a function of its
arguments. It meets its contract in constant time and returns without secret residue. -/
theorem init_scrubbed :
    VerifiedScrubbed PPC64LE.target Impl.Sm3.PPC64LE.Stream.init
      (Spec.Sm3.initContract PPC64LE.abi) 0 :=
  ⟨Proof.Sm3.PPC64LE.Shared.init, Proof.Sm3.PPC64LE.Stream.init_noResidue _ _, (fun _ _ _ h => by cases h),
    Code.fpSafe_of_forall (fun _ => rfl) _⟩

end VG.Proof.Sm3.PPC64LE
