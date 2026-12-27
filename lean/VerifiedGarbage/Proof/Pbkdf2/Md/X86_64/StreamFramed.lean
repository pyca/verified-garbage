module

public import VerifiedGarbage.Proof.Pbkdf2.Md.X86_64.Variant
public import VerifiedGarbage.Proof.Framework.X86_64.Framed
public import VerifiedGarbage.Proof.Framework.X86_64.FramedScrub
import VerifiedGarbage.Proof.Framework.X86_64.KeepFp

/-! # A streaming hash function in a frame with a record (x86-64)

`StreamFn.framed`: a hash function's streaming `update`, `finalize` or
one-shot `digest` whose code saves a frame record (`push rbp; mov rbp, rsp`),
so that a profiler that walks frame pointers sees its caller, with 16 more
bytes of stack. Its cleanup, which the registration files write after its
code, then runs after the record is restored.
-/

@[expose] public section

namespace VG.Proof.Pbkdf2.Md.X86_64

open VG.X86_64 VG.X86_64.Scrub VG.Impl.Frame.X86_64

/-- The instructions of `framed c` keep the frame pointer as `FpSafe` asks,
if `c` never writes it. -/
theorem framed_codeFpSafe {c : Prog isa} (h : noFp c = true) :
    (framed c).fpSafe isa.KeepsFp isa.setsFp isa.savesFp false := by
  simp only [framed, Code.fpSafe]
  exact ⟨trivial, trivial, fun h => absurd h (by decide), ⟨by simp only [ite_true],
    fun _ h => absurd h List.not_mem_nil⟩, trivial, trivial, fun _ => ⟨keepsFp_of rfl, keepsFp_of rfl⟩,
    Code.fpSafe_of_instrs fun i hi =>
      have hi : Taint.clobbers i .rbp = false := by simpa using Code.all_instrs h i hi
      ⟨keepsFp_of hi, savesFp_of hi⟩⟩

/-- `PostOut` of a contract with more stack, from the same contract with
less: the larger contract's precondition implies the smaller's. -/
theorem postOut_stack {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)}
    {post : sig.Post abi.ptrBits} {wa : Bool} {n N rb : Nat}
    {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}
    (hk : (sig.words abi.ptrBits).length ≤ 6) (hn : n ≤ N)
    (h : PostOut (sig.contract abi pre post wa n leak) rb) :
    PostOut (sig.contract abi pre post wa N leak) rb :=
  fun s u u' hs hp hm hr => h s u u' (FrameAbi.plain.preMono hk hn hs) hp hm hr

/-- `f` in a frame with a record, with 16 more bytes of stack. -/
def StreamFn.framed (f : StreamFn) (post : f.api.sig.Post abi.ptrBits)
    {rb : Nat}
    (hpost : PostOut f.contract rb)
    (hd : f.code.x86_64Depth ≤ f.stack)
    (pre : Curry (f.api.sig.words abi.ptrBits) (Mem → Prop) := Curry.const (fun _ => True) _)
    (leak : Option (Curry (f.api.sig.words abi.ptrBits) (Mem → List Nat)) := none)
    (he : f.contract = f.api.sig.contract abi pre post f.api.writeArgs f.stack leak := by exact rfl)
    (hsat : ∃ s, (f.api.sig.contract abi pre post f.api.writeArgs (f.stack + 16) leak).pre s)
    (he' : f.api.contract abi (f.stack + 16) =
      f.api.sig.contract abi pre post f.api.writeArgs (f.stack + 16) leak := by exact rfl)
    (hk : (f.api.sig.words 64).length ≤ 6 := by decide)
    (h64 : f.stack + 24 ≤ 2 ^ 64 := by decide) : StreamFn where
  api := f.api
  code := Impl.Frame.X86_64.framed f.code
  contract := f.api.contract abi (f.stack + 16)
  stack := f.stack + 16
  verified := he' ▸ Verified.framed FrameAbi.plain (he ▸ f.verified) hk (SpSafe.of_all f.spSafe) hd
    (he ▸ hpost) hsat h64
  ofSig := ⟨pre, post, leak, he'⟩
  ofApi := rfl
  spSafe := framed_spSafe f.spSafe

/-- `PostOut` of `f.framed`, from `f`'s. -/
theorem StreamFn.framed_post (f : StreamFn) (post : f.api.sig.Post abi.ptrBits)
    {rb : Nat}
    (hpost : PostOut f.contract rb)
    (hd : f.code.x86_64Depth ≤ f.stack)
    (pre : Curry (f.api.sig.words abi.ptrBits) (Mem → Prop) := Curry.const (fun _ => True) _)
    (leak : Option (Curry (f.api.sig.words abi.ptrBits) (Mem → List Nat)) := none)
    (he : f.contract = f.api.sig.contract abi pre post f.api.writeArgs f.stack leak := by exact rfl)
    (hsat : ∃ s, (f.api.sig.contract abi pre post f.api.writeArgs (f.stack + 16) leak).pre s)
    (he' : f.api.contract abi (f.stack + 16) =
      f.api.sig.contract abi pre post f.api.writeArgs (f.stack + 16) leak := by exact rfl)
    (hk : (f.api.sig.words 64).length ≤ 6 := by decide)
    (h64 : f.stack + 24 ≤ 2 ^ 64 := by decide) :
    PostOut (f.framed post hpost hd pre leak he hsat he' hk h64).contract rb := by
  show PostOut (f.api.contract abi (f.stack + 16)) rb
  rw [he']
  exact postOut_stack hk (Nat.le_add_right _ _) (he ▸ hpost)

/-- Granules cover in a stack of 16 bytes more what they cover in one that is
wiped in one chunk below its top 8 bytes. -/
theorem cov_chunksA_add {n : Nat} (hn : 8 < n ∧ n ≤ 4072) (ks : List Nat) {o : Nat} (ho : o < n)
    (h : cov ks (Impl.Scrub.X86_64.chunksA n) o = true) :
    cov ks (Impl.Scrub.X86_64.chunksA (n + 16)) o = true := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  have e : ∀ k, k + 1 ≤ 4080 → Impl.Scrub.X86_64.chunksA (k + 9) = [8, k + 1] := fun k hk => by
    simp only [Impl.Scrub.X86_64.chunksA, show ¬ k + 9 ≤ 8 by omega, ↓reduceIte,
      show k + 9 - 8 = k + 1 by omega, Impl.Scrub.X86_64.chunks, Impl.Scrub.X86_64.chunksAux, hk]
  rw [e m (by omega)] at h
  rw [show m + 9 + 16 = (m + 16) + 9 by omega, e (m + 16) (by omega)]
  have hr : (m + 16 + 1) % 16 = (m + 1) % 16 := by omega
  simp only [cov, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
    show o < m + 16 + 1 by omega, decide_true, Bool.true_and, covC, hr, Nat.zero_add] at h ⊢
  by_cases hm : o < m + 1
  · simpa only [hm, ↓reduceIte, decide_true, Bool.true_and] using h
  · simp only [hm, ↓reduceIte, show o - (m + 1) < 8 by omega, decide_true, Bool.true_and, Nat.reduceMod,
      BEq.rfl] at h
    rw [ite_eq_right (by omega), show (m + 1) % 16 + 16 * ((o - (m + 1) % 16) / 16) = m + 1 by omega]
    exact h

/-- `ResOk` of `f.framed` with the cleanup wiping the granules `runs`, from
the residue analysis of `f`'s code (`hok`, as `SelScrub.ok`): those granules
cover in the larger stack what they cover in `f`'s (`cov_chunksA_add`). -/
theorem StreamFn.framed_res (f : StreamFn) (post : f.api.sig.Post abi.ptrBits)
    {rb : Nat}
    (hpost : PostOut f.contract rb)
    (hd : f.code.x86_64Depth ≤ f.stack)
    (pre : Curry (f.api.sig.words abi.ptrBits) (Mem → Prop))
    (leak : Option (Curry (f.api.sig.words abi.ptrBits) (Mem → List Nat)))
    (he : f.contract = f.api.sig.contract abi pre post f.api.writeArgs f.stack leak)
    (hsat : ∃ s, (f.api.sig.contract abi pre post f.api.writeArgs (f.stack + 16) leak).pre s)
    (he' : f.api.contract abi (f.stack + 16) =
      f.api.sig.contract abi pre post f.api.writeArgs (f.stack + 16) leak)
    (hk : (f.api.sig.words 64).length ≤ 6)
    (h64 : f.stack + 24 ≤ 2 ^ 64) (runs : List (Nat × Nat))
    (hok : ∃ h : VG.Taint.Hint RTaint.FT,
      (VG.Taint.check RTaint.rtaint (RScrub.init f.api.sig f.stack []) f.code h).any
        (RScrub.resOkB · f.stack (Impl.Scrub.X86_64.runKs runs) (Impl.Scrub.X86_64.chunksA f.stack)) = true)
    (hn : 8 < f.stack ∧ f.stack ≤ 4072) :
    ResOk (f.framed post hpost hd pre leak he hsat he' hk h64).code
      (f.framed post hpost hd pre leak he hsat he' hk h64).contract
      (f.framed post hpost hd pre leak he hsat he' hk h64).stack
      (Impl.Scrub.X86_64.runKs runs)
      (Impl.Scrub.X86_64.chunksA (f.framed post hpost hd pre leak he hsat he' hk h64).stack) := by
  obtain ⟨h, hc⟩ := hok
  have hv : Verified target f.code (f.api.sig.contract abi pre post f.api.writeArgs f.stack leak) :=
    he ▸ f.verified
  have hb := RScrub.resOk_of_check ScrubAbi.plain hv (chunksA_sum _) rfl (RScrub.pubOk_nil _) hc
  show ResOk (Impl.Frame.X86_64.framed f.code) (f.api.contract abi (f.stack + 16)) (f.stack + 16) _ _
  rw [he']
  exact resOk_framed FrameAbi.plain hv hk (SpSafe.of_all f.spSafe) hd hb (chunksA_sum _) (chunksA_sum _)
    (fun _ ho hc => cov_chunksA_add hn _ ho hc) h64

end VG.Proof.Pbkdf2.Md.X86_64
