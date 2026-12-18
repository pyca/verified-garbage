module

public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSaved
import VerifiedGarbage.Proof.Ed25519.X86_64.Ifma.CombLit
import VerifiedGarbage.Proof.X25519.X86_64.Ifma.Lit
import VerifiedGarbage.Proof.X25519.X86_64.Base.Lit
import VerifiedGarbage.Proof.X25519.X86_64.InvCallLit
import VerifiedGarbage.Proof.X25519.X86_64.Adx.Lit
import VerifiedGarbage.Proof.X25519.X86_64.Base.Ifma
import VerifiedGarbage.Proof.X25519.X86_64.Base.Adx
public import VerifiedGarbage.Proof.X25519.X86_64.Base.Verified
import VerifiedGarbage.Proof.X25519.X86_64.Exchange
import VerifiedGarbage.Proof.X25519.X86_64.Verified
import VerifiedGarbage.Proof.Framework.X86_64.Save
public import VerifiedGarbage.Impl.Xdh.X86_64
public import VerifiedGarbage.Impl.X25519.X86_64.Base
public import VerifiedGarbage.TCB.Registration
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Spec.X25519.Contract
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
import VerifiedGarbage.Proof.Framework.Offset

/-!
# X25519 on x86-64, without secret residue

The postconditions of `vg_x25519_base` and `vg_x25519_exchange` read the
memory on return only within `out` (`X86_64.Scrub.PostOut`), whatever tables
of constants the code takes: each implementation returns with its whole
stack wiped (`Impl.Scrub.X86_64.scrubAll`).
-/

@[expose] public section

namespace VG.Proof.X25519.X86_64.Scrub

open VG.X86_64 VG.X86_64.Scrub

/-- The 32 bytes at `o` read the memory only within `⟨o, n⟩`, for `32 ≤ n`. -/
theorem bytesAt_of {m₁ m₂ : Mem} {o : Addr} {n : Nat} (hn : 32 ≤ n)
    (h : ∀ a, Region.Contains ⟨o, n⟩ a 1 → m₁ a = m₂ a) :
    Spec.X25519.bytesAt m₂ o 32 = Spec.X25519.bytesAt m₁ o 32 := by
  simp only [Spec.X25519.bytesAt]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  exact (h _ (Offset.contains_base _ (by omega_using [hn, this]) (by omega_using [this]))).symm

theorem baseOut (cs : List (String × List (BitVec 64))) (stack : Nat) :
    PostOut (Spec.X25519.x25519BaseContract (X86_64.abi.withConsts cs) stack) (Spec.X25519.x25519BaseSig.retBits 64) :=
  postOut_of_local (leak := none) (ScrubAbi.consts cs) fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨o, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 2) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨sc, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [Spec.X25519.x25519BaseSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hb
    show Spec.X25519.bytesAt m₂ o 32 = _
    rw [bytesAt_of (by simp only [Elem.size]; omega_using []) hb.1]; exact h

theorem exchangeOut (cs : List (String × List (BitVec 64))) (stack : Nat) :
    PostOut (Spec.X25519.exchangeContract (X86_64.abi.withConsts cs) stack) (Spec.X25519.exchangeSig.retBits 64) :=
  postOut_of_local (leak := none) (ScrubAbi.consts cs) fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨o, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 3) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨k, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨u, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨sc, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [Spec.X25519.exchangeSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hb
    show Spec.X25519.bytesAt m₂ o 32 = _ ∧ _
    rw [bytesAt_of (by simp only [Elem.size]; omega_using []) hb.1]; exact h


/-! ## The functions as emitted -/

theorem exchangeIfma_codeSp : (Impl.Xdh.X86_64.exchange "vg_x25519_ifma" Impl.X25519.X86_64.x25519IfmaC 32).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_x25519_exchange_ifma` as emitted (`Impl.Xdh.X86_64.Fn.exchangeEvex`), its cleanup included, meets its contract
in constant time and returns without secret residue. -/
theorem exchangeIfma_scrubbed [VG.Proof.X25519.X86_64.DivstepInv] :
    VerifiedScrubbed X86_64.target (Impl.Xdh.X86_64.Fn.exchangeEvex "vg_x25519_ifma" Impl.X25519.X86_64.x25519IfmaC 32)
      (Spec.X25519.exchangeApi.contract X86_64.abi 32) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.X25519.exchangeApi)
    { code := Impl.Xdh.X86_64.exchange "vg_x25519_ifma" Impl.X25519.X86_64.x25519IfmaC 32
      stack := 32
      verified := Proof.X25519.X86_64.Exchange.exchange_ifma
      spSafe := exchangeIfma_codeSp } .evex (exchangeOut [] 32)

theorem exchangeIfma_spSafe : (Impl.Xdh.X86_64.Fn.exchangeEvex "vg_x25519_ifma" Impl.X25519.X86_64.x25519IfmaC 32).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.Scrub.scrubKs_spSafe exchangeIfma_codeSp

theorem exchangeAdx_codeSp : (Impl.Xdh.X86_64.exchange "vg_x25519_adx" Impl.X25519.X86_64.x25519AdxC 32).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_x25519_exchange_adx` as emitted (`Impl.Xdh.X86_64.Fn.exchange`), its cleanup included, meets its contract
in constant time and returns without secret residue. -/
theorem exchangeAdx_scrubbed [VG.Proof.X25519.X86_64.DivstepInv] :
    VerifiedScrubbed X86_64.target (Impl.Xdh.X86_64.Fn.exchange "vg_x25519_adx" Impl.X25519.X86_64.x25519AdxC 32)
      (Spec.X25519.exchangeApi.contract X86_64.abi 32) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.X25519.exchangeApi)
    { code := Impl.Xdh.X86_64.exchange "vg_x25519_adx" Impl.X25519.X86_64.x25519AdxC 32
      stack := 32
      verified := Proof.X25519.X86_64.Exchange.exchange_adx
      spSafe := exchangeAdx_codeSp } .sse (exchangeOut [] 32)

theorem exchangeAdx_spSafe : (Impl.Xdh.X86_64.Fn.exchange "vg_x25519_adx" Impl.X25519.X86_64.x25519AdxC 32).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.Scrub.scrubKs_spSafe exchangeAdx_codeSp

theorem exchange_codeSp : (Impl.Xdh.X86_64.exchange "vg_x25519" Impl.X25519.X86_64.x25519C 32).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_x25519_exchange` as emitted (`Impl.Xdh.X86_64.Fn.exchange`), its cleanup included, meets its contract
in constant time and returns without secret residue. -/
theorem exchange_scrubbed [VG.Proof.X25519.X86_64.DivstepInv] :
    VerifiedScrubbed X86_64.target (Impl.Xdh.X86_64.Fn.exchange "vg_x25519" Impl.X25519.X86_64.x25519C 32)
      (Spec.X25519.exchangeApi.contract X86_64.abi 32) 32 :=
  X86_64.Scrub.verifiedScrubbedAll (api := Spec.X25519.exchangeApi)
    { code := Impl.Xdh.X86_64.exchange "vg_x25519" Impl.X25519.X86_64.x25519C 32
      stack := 32
      verified := Proof.X25519.X86_64.Exchange.exchange_baseline
      spSafe := exchange_codeSp } .sse (exchangeOut [] 32)

theorem exchange_spSafe : (Impl.Xdh.X86_64.Fn.exchange "vg_x25519" Impl.X25519.X86_64.x25519C 32).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.Scrub.scrubKs_spSafe exchange_codeSp

theorem baseIfma_codeSp : (Impl.X25519.X86_64.Base.x25519BaseIfmaC).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_x25519_base_ifma` as emitted (`Impl.X25519.X86_64.Base.Fn.x25519BaseIfma`), its cleanup included, meets its contract
in constant time and returns without secret residue. -/
theorem baseIfma_scrubbed [VG.Proof.X25519.X86_64.DivstepInv] :
    VerifiedScrubbed X86_64.target (Impl.X25519.X86_64.Base.Fn.x25519BaseIfma)
      (Spec.X25519.x25519BaseApi.contract (X86_64.abi.withConsts Impl.Ed25519.X86_64.combConsts) 24) 0 :=
  X86_64.Scrub.verifiedScrubbedAllS (api := Spec.X25519.x25519BaseApi)
    { code := Impl.X25519.X86_64.Base.x25519BaseIfmaC
      stack := 16
      verified := Proof.X25519.X86_64.Base.x25519BaseIfmaC_verified
      spSafe := baseIfma_codeSp } .avx (baseOut Impl.Ed25519.X86_64.combConsts 16)

theorem baseIfma_spSafe : (Impl.X25519.X86_64.Base.Fn.x25519BaseIfma).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.withSave_spSafe _ (X86_64.Scrub.scrubKs_spSafe baseIfma_codeSp)

theorem baseAdx_codeSp : (Impl.X25519.X86_64.Base.x25519BaseAdxC).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_x25519_base_adx` as emitted (`Impl.X25519.X86_64.Base.Fn.x25519BaseAdx`), its cleanup included, meets its contract
in constant time and returns without secret residue. -/
theorem baseAdx_scrubbed [VG.Proof.X25519.X86_64.DivstepInv] :
    VerifiedScrubbed X86_64.target (Impl.X25519.X86_64.Base.Fn.x25519BaseAdx)
      (Spec.X25519.x25519BaseApi.contract (X86_64.abi.withConsts Impl.Ed25519.X86_64.combConsts) 24) 0 :=
  X86_64.Scrub.verifiedScrubbedAllS (api := Spec.X25519.x25519BaseApi)
    { code := Impl.X25519.X86_64.Base.x25519BaseAdxC
      stack := 16
      verified := Proof.X25519.X86_64.Base.x25519BaseAdxC_verified
      spSafe := baseAdx_codeSp } .avx (baseOut Impl.Ed25519.X86_64.combConsts 16)

theorem baseAdx_spSafe : (Impl.X25519.X86_64.Base.Fn.x25519BaseAdx).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.withSave_spSafe _ (X86_64.Scrub.scrubKs_spSafe baseAdx_codeSp)

theorem base_codeSp : (Impl.X25519.X86_64.Base.x25519BaseC Impl.X25519.X86_64.baseline).all (fun i => !VG.X86_64.isa.writesSp i) = true := by
  sp_safe

/-- `vg_x25519_base` as emitted (`Impl.X25519.X86_64.Base.Fn.x25519Base`), its cleanup included, meets its contract
in constant time and returns without secret residue. -/
theorem base_scrubbed [VG.Proof.X25519.X86_64.DivstepInv] :
    VerifiedScrubbed X86_64.target (Impl.X25519.X86_64.Base.Fn.x25519Base)
      (Spec.X25519.x25519BaseApi.contract (X86_64.abi.withConsts Impl.Ed25519.X86_64.combConsts) 24) 0 :=
  X86_64.Scrub.verifiedScrubbedAllS (api := Spec.X25519.x25519BaseApi)
    { code := Impl.X25519.X86_64.Base.x25519BaseC Impl.X25519.X86_64.baseline
      stack := 16
      verified := Proof.X25519.X86_64.Base.x25519BaseC_verified
      spSafe := base_codeSp } .sse (baseOut Impl.Ed25519.X86_64.combConsts 16)

theorem base_spSafe : (Impl.X25519.X86_64.Base.Fn.x25519Base).all (fun i => !VG.X86_64.isa.writesSp i) = true :=
  X86_64.withSave_spSafe _ (X86_64.Scrub.scrubKs_spSafe base_codeSp)


/-! ## The exchanges in a frame that saves `rbp`

Each exchange as emitted saves `rbp`, which its callee writes, in a frame
(`Impl.Xdh.X86_64.Fn.exchangeSaved`): its unwind rules then say where the
caller's is at every instruction, so that a stack walk from inside it, or
from inside the functions it calls, goes on to its caller. -/

theorem exchangeSaveSat : ∃ s, (Spec.X25519.exchangeContract X86_64.abi (32 + 8 * 1)).pre s := by
  implies_sat [Spec.X25519.exchangeContract, Spec.X25519.exchangeSig, X86_64.abi, X86_64.argRegs]
    [Proof.X25519.X86_64.satState] using Proof.X25519.X86_64.satState

/-- `vg_x25519_exchange_ifma` as emitted (`Impl.Xdh.X86_64.Fn.exchangeEvexSaved`), its
cleanup and the frame that saves `rbp` included, meets its contract in constant time and
returns without secret residue. -/
theorem exchangeIfmaSaved_scrubbed [VG.Proof.X25519.X86_64.DivstepInv] :
    VerifiedScrubbed X86_64.target
      (Impl.Xdh.X86_64.Fn.exchangeEvexSaved "vg_x25519_ifma" Impl.X25519.X86_64.x25519IfmaC 32)
      (Spec.X25519.exchangeApi.contract X86_64.abi (32 + 8 * 1)) 32 :=
  VerifiedScrubbed.withSaveRegs (sig := Spec.X25519.exchangeSig) (stack := 32) saveRegs_rbp
    exchangeIfma_scrubbed (by decide) (by decide) exchangeIfma_spSafe (by lit_decide) (by lit_decide)
    (exchangeOut [] _) exchangeSaveSat

theorem exchangeIfmaSaved_spSafe :
    (Impl.Xdh.X86_64.Fn.exchangeEvexSaved "vg_x25519_ifma" Impl.X25519.X86_64.x25519IfmaC 32).all
      (fun i => !VG.X86_64.isa.writesSp i) = true :=
  withSave_spSafe _ exchangeIfma_spSafe

/-- `vg_x25519_exchange_adx` as emitted (`Impl.Xdh.X86_64.Fn.exchangeSaved`), as
`exchangeIfmaSaved_scrubbed`. -/
theorem exchangeAdxSaved_scrubbed [VG.Proof.X25519.X86_64.DivstepInv] :
    VerifiedScrubbed X86_64.target
      (Impl.Xdh.X86_64.Fn.exchangeSaved "vg_x25519_adx" Impl.X25519.X86_64.x25519AdxC 32)
      (Spec.X25519.exchangeApi.contract X86_64.abi (32 + 8 * 1)) 32 :=
  VerifiedScrubbed.withSaveRegs (sig := Spec.X25519.exchangeSig) (stack := 32) saveRegs_rbp
    exchangeAdx_scrubbed (by decide) (by decide) exchangeAdx_spSafe (by lit_decide) (by lit_decide)
    (exchangeOut [] _) exchangeSaveSat

theorem exchangeAdxSaved_spSafe :
    (Impl.Xdh.X86_64.Fn.exchangeSaved "vg_x25519_adx" Impl.X25519.X86_64.x25519AdxC 32).all
      (fun i => !VG.X86_64.isa.writesSp i) = true :=
  withSave_spSafe _ exchangeAdx_spSafe

/-- `vg_x25519_exchange` as emitted (`Impl.Xdh.X86_64.Fn.exchangeSaved`), as
`exchangeIfmaSaved_scrubbed`. -/
theorem exchangeSaved_scrubbed [VG.Proof.X25519.X86_64.DivstepInv] :
    VerifiedScrubbed X86_64.target
      (Impl.Xdh.X86_64.Fn.exchangeSaved "vg_x25519" Impl.X25519.X86_64.x25519C 32)
      (Spec.X25519.exchangeApi.contract X86_64.abi (32 + 8 * 1)) 32 :=
  VerifiedScrubbed.withSaveRegs (sig := Spec.X25519.exchangeSig) (stack := 32) saveRegs_rbp
    exchange_scrubbed (by decide) (by decide) exchange_spSafe (by lit_decide) (by lit_decide)
    (exchangeOut [] _) exchangeSaveSat

theorem exchangeSaved_spSafe :
    (Impl.Xdh.X86_64.Fn.exchangeSaved "vg_x25519" Impl.X25519.X86_64.x25519C 32).all
      (fun i => !VG.X86_64.isa.writesSp i) = true :=
  withSave_spSafe _ exchange_spSafe

end VG.Proof.X25519.X86_64.Scrub
