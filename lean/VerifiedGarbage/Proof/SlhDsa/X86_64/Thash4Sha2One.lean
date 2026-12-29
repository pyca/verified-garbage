module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Sha2Verified
public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Sha2Seq
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Steps

-- separate module: the variant list's records (`Thash4Sha2Impls.lean`) evaluate the emitted code, which a change here need not repeat

/-!
# SLH-DSA on x86-64: SHA2's `thash1`

`thash1` (`Impl/SlhDsa/X86_64/Thash4Sha2.lean`) with one call of a
compression function writes lane 0's output (`one_correct`), by the lemmas
about `thash4`'s parts, so it meets `thash4Contract` for one lane
(`one_verified`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Thash4Sha2

open VG VG.X86_64
open VG.Impl.SlhDsa.X86_64.Thash4Sha2
open VG.Proof.SlhDsa.Thash4Sha2
open VG.Proof.Sha256 (md)
open VG.Proof.MdStream.X86_64 (CalleeOk)
open VG.Proof.SlhDsa.X86_64 (sha2Fam Thash4Pre thash4Contract thash4Changes msg outAt workLen retR)

variable {stk : Nat} {σ : State}

theorem one_correct (hp : Thash4Pre sha2Fam 16 stk σ) (hstk : 8 ≤ stk) {so : Nat} (hso : so ≤ 208) {name : String}
    {code : Prog isa} (hf : CalleeOk (P := Proof.Sha256.X86_64.Stream.paramsS so) md code) :
    WP isa (thash1 name code) σ (fun s' =>
      (∀ pk, MidTable pk σ.mem (σ.gpr .r8) → ∀ k < 1, Spec.Sha3.bytesAt s'.mem (outAt σ k) 16 = sha2Th pk (msg σ k) 16) ∧
      Frame (thash4Changes 16 stk σ) σ.mem s'.mem ∧ ∀ r ∈ calleeSaved, s'.gpr r = σ.gpr r) := by
  refine WP.seq (WP.mono (pro_ok hp) fun t₀ ⟨b₀, h₀, _, l₀, d₀⟩ => ?_)
  exact lane_ok hp hstk hso hf (k := 0) (by decide) b₀ h₀ l₀ d₀ fun t b _ _ _ d => WP.mono (epi_ok hp b) fun u ⟨m, c⟩ =>
    ⟨fun pk hm k hk => by rw [m]; exact d pk hm k hk, by rw [m]; exact b.frame, c⟩

/-- `thash1` over a compression function, once it is constant time and never
loads MXCSR. -/
theorem one_verified {so : Nat} (hso : so ≤ 208) {name : String} {code : Prog isa}
    (hf : CalleeOk (P := Proof.Sha256.X86_64.Stream.paramsS so) md code)
    (hmx : (thash1 name code).allInstrs (fun i => !loadsMxcsr i) = true)
    (hct : ConstantTime isa (thash4Contract sha2Fam 16 8).pre (thash4Contract sha2Fam 16 8).pub (thash1 name code)) :
    Verified X86_64.target (thash1 name code) (thash4Contract sha2Fam 16 8 1) :=
  ⟨fun s hs => by
    obtain ⟨t, s', he, h1, h2, h3⟩ := one_correct hs (Nat.le_refl 8) hso (name := name) hf
    exact ⟨t, s', he, abiPreserved_of_exec hmx he ⟨h3, h2.readW (r := retR s) (by simp [Region.Contains])
      (ret_changes hs (by decide)) (by decide)⟩, h1, h2⟩, hct, ⟨_, sat_pre⟩⟩

end VG.Proof.SlhDsa.X86_64.Thash4Sha2
