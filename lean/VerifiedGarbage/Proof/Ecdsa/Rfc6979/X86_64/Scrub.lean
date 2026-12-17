module

public import VerifiedGarbage.Impl.Ecdsa.Rfc6979.X86_64
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Table
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
import VerifiedGarbage.Proof.Framework.Lit
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Reduce
public import VerifiedGarbage.Proof.Variants.MdHash.X86_64
public import VerifiedGarbage.Proof.HmacTable.X86_64.Up
public import VerifiedGarbage.Proof.Framework.X86_64.TableFill
public import VerifiedGarbage.Spec.Ecdsa.Rfc6979.Table
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out

/-!
# Deterministic ECDSA on x86-64: the signing code with stubs of HMAC's functions

What the cleanup of `vg_ecdsa_<curve>_sign` needs of its signing code
(`signCode`) is evaluated on that code with stubs of the functions of its
table `hmac` (`cfgS`), once for each curve: `sign_tfill` relates the two.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.X86_64

open VG.X86_64 VG.X86_64.Scrub
open VG.Proof.HmacTable.X86_64 (HmacUp variants_up)

/-! The signing code calls HMAC's functions through its table `hmac`, of
every variant of `Proof.Variants.MdHash.X86_64.variants`, and has each
variant's code where it calls them (`Code.icalls`). A cleanup of the level
`sse`, in the baseline ISA, needs no more of the AVX code it may run through
the table than that its upper halves agree after it
(`X86_64.Scrub.verifiedScrubbedAllUp`). -/

/-- The table's functions, each a stub (`X86_64.Scrub.tableStub`). -/
def stubFns : Impl.Mgf1.X86_64.Table.Fns :=
  ⟨[("t", tableStub 24)], [("t", tableStub 24)], [("t", tableStub 24)]⟩

/-- `cfgT`, with stubs of the table's functions. -/
abbrev cfgS (R : RfcCurve) (tries : Nat) : Impl.Ecdsa.Rfc6979.X86_64.Cfg :=
  { cfgT R tries [] with f := stubFns }

theorem sign_tfill (R : RfcCurve) (tries : Nat) (vs : List Proof.Pbkdf2.Md.X86_64.MdHash)
    (hv : ∀ w ∈ vs, HmacUp w) (hcore : UpperLock.inames R.coreC = []) :
    TFill 24 (Proof.HmacTable.X86_64.names vs) (Impl.Ecdsa.Rfc6979.X86_64.signCode (cfgS R tries))
      (signCodeT R tries vs) := by
  have hI : ∀ q ∈ (Proof.HmacTable.X86_64.fnsOf vs).init,
      upCallee q.2 24 = true ∧ q.1 ∈ Proof.HmacTable.X86_64.names vs := by
    intro q hq; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
    exact ⟨(hv w hw).1, (Proof.HmacTable.X86_64.mem_names hw).1⟩
  have hU : ∀ q ∈ (Proof.HmacTable.X86_64.fnsOf vs).upd,
      upCallee q.2 24 = true ∧ q.1 ∈ Proof.HmacTable.X86_64.names vs := by
    intro q hq; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
    exact ⟨(hv w hw).2.1, (Proof.HmacTable.X86_64.mem_names hw).2.1⟩
  have hF : ∀ q ∈ (Proof.HmacTable.X86_64.fnsOf vs).fin,
      upCallee q.2 24 = true ∧ q.1 ∈ Proof.HmacTable.X86_64.names vs := by
    intro q hq; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
    exact ⟨(hv w hw).2.2, (Proof.HmacTable.X86_64.mem_names hw).2.2⟩
  tfill_calls

/-- The functions of the table `hmac` are those of `vs`. -/
theorem hmac_tables {vs : List Proof.Pbkdf2.Md.X86_64.MdHash} {ts : List (String × List FnTable)}
    (ht : ts = [("hmac", Proof.HmacTable.X86_64.tables vs)]) {f : String} (hf : f ∈ Proof.HmacTable.X86_64.names vs) :
    f ∈ tableFns ts := by
  rw [ht]
  simp only [Proof.HmacTable.X86_64.names, List.mem_flatten, List.mem_map] at hf
  obtain ⟨l, ⟨a, ha, rfl⟩, hl⟩ := hf
  simp only [tableFns, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_flatMap]
  exact ⟨a, ha, hl⟩

end VG.Proof.Ecdsa.Rfc6979.X86_64
