module

public import VerifiedGarbage.Proof.HmacTable.AArch64
public import VerifiedGarbage.Proof.Variants.MdHash.AArch64
public import VerifiedGarbage.Proof.Framework.AArch64.TableFill
public import VerifiedGarbage.Impl.MdHashTable.AArch64
import VerifiedGarbage.Proof.Sha1.AArch64.Lit
import VerifiedGarbage.Proof.Sha1.AArch64.Sha2.Lit
import VerifiedGarbage.Proof.Sha256.AArch64.Lit
import VerifiedGarbage.Proof.Sha256.AArch64.Sha2.Lit
import VerifiedGarbage.Proof.Sha512.AArch64.Lit
import VerifiedGarbage.Proof.Sha512.AArch64.Sha3.Lit
import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.LitHidden
meta import VerifiedGarbage.Proof.Variants.MdHash.AArch64
meta import VerifiedGarbage.Proof.Framework.AArch64.TableFill
meta import VerifiedGarbage.Impl.MdHashTable.AArch64
meta import VerifiedGarbage.Proof.Sha1.AArch64.Lit
meta import VerifiedGarbage.Proof.Sha1.AArch64.Sha2.Lit
meta import VerifiedGarbage.Proof.Sha256.AArch64.Lit
meta import VerifiedGarbage.Proof.Sha256.AArch64.Sha2.Lit
meta import VerifiedGarbage.Proof.Sha512.AArch64.Lit
meta import VerifiedGarbage.Proof.Sha512.AArch64.Sha3.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.ScrubProved
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.LitHidden

/-!
# Tables of the interface `Hmac` on AArch64: what a caller's cleanup needs

What the cleanup of a function that calls HMAC's functions through a table of
`Hmac` needs of each variant's (`AArch64.Scrub.tabCallee`, with 16 bytes of
stack), which the kernel evaluates once for every variant (`variants_up`),
for every function that takes the tables.
-/

@[expose] public section

namespace VG.Proof.HmacTable.AArch64

open VG.AArch64 VG.AArch64.Scrub
open VG.Proof.Pbkdf2.Md.AArch64 (MdHash)
open VG.Impl.RsaOaep.AArch64.Mgf1.Table (Fns)
open VG.Impl.MdStream.AArch64 (compressAt)
open VG.Proof.Variants.MdHash.AArch64 (variants)

/-- What the cleanup of a caller through a table needs of the HMAC functions of `w`. -/
def HmacUp (w : MdHash) : Prop :=
  tabCallee w.H.hmacInitAny 1 = true ∧ tabCallee w.H.updC 1 = true ∧ tabCallee w.H.hmacFin 1 = true

/-- What the cleanup of a caller through a table of `MdHash` needs of the functions of `w` it
calls. -/
structure MdUp (w : MdHash) : Prop where
  init : tabCallee w.H.initC 1 = true
  upd : tabCallee w.H.updC 1 = true
  fin : tabCallee w.H.finC 1 = true
  comp : tabCallee w.H.compC 1 = true
  dig : tabCallee (Impl.MdHashTable.AArch64.digest w.H.P) 1 = true

kernel_fn tabCallee

theorem tabCallee_seq {a b : Prog isa} {m : Nat} (ha : tabCallee a m = true) (hb : tabCallee b m = true) :
    tabCallee (.seq a b) m = true := by
  simp only [tabCallee, Bool.and_eq_true] at *
  refine ⟨by rw [sideAll, ha.1, hb.1]; rfl, Nat.ble_eq_true_of_le ?_⟩
  simp only [Code.aarch64Depth]
  exact Nat.max_le.mpr ⟨Nat.le_of_ble_eq_true ha.2, Nat.le_of_ble_eq_true hb.2⟩

theorem tabCallee_call {n : String} {a : Prog isa} {m : Nat} (ha : tabCallee a m = true) :
    tabCallee (.call n a) m = true := by
  simp only [tabCallee, Bool.and_eq_true] at *
  exact ⟨by rw [sideAll]; exact ha.1, by simpa only [Code.aarch64Depth] using ha.2⟩

/-- `HmacUp` and `MdUp` of every variant, evaluated once. HMAC's `init` is
checked in pieces, without the name it gives `initKeys`, which the kernel
would have to print. -/
theorem variants_parts : (variants.all fun w =>
    (tabCallee (.block w.H.anyEntry) 1 && tabCallee w.H.key 1 && tabCallee (.block w.H.exit) 1 &&
      tabCallee (.block w.H.initPrologue) 1 && tabCallee (w.H.stream.callInit .x19) 1 &&
      tabCallee (w.H.stream.callInit .x21) 1 && tabCallee w.H.initKeys 1 &&
      tabCallee (compressAt w.H.compN w.H.compC) 1 && tabCallee (.block w.H.initOuter) 1 &&
      tabCallee (.block w.H.stream.restore) 1) &&
    (tabCallee w.H.updC 1 && tabCallee w.H.hmacFin 1 && tabCallee w.H.initC 1 &&
      tabCallee w.H.finC 1 && tabCallee w.H.compC 1 && tabCallee (Impl.MdHashTable.AArch64.digest w.H.P) 1)) = true := by
  simp only [variants, Variants.MdHash.AArch64.md5Variants, Variants.MdHash.AArch64.sha1Variants,
    Variants.MdHash.AArch64.sha224Variants, Variants.MdHash.AArch64.sha256Variants,
    Variants.MdHash.AArch64.sha384Variants, Variants.MdHash.AArch64.sha512Variants,
    Variants.MdHash.AArch64.sha512_224Variants, Variants.MdHash.AArch64.sha512_256Variants,
    List.cons_append, List.nil_append, List.all_cons, List.all_nil]
  lit_decide_lit

theorem variants_up : ∀ w ∈ variants, HmacUp w := fun w hw => by
  have h := List.all_eq_true.mp variants_parts w hw
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h⟩ := h
  refine ⟨?_, h.1.1.1.1.1, h.1.1.1.1.2⟩
  exact tabCallee_seq h1 (tabCallee_seq h2 (tabCallee_seq rfl (tabCallee_seq (tabCallee_call
    (tabCallee_seq h4 (tabCallee_seq h5 (tabCallee_seq h6 (tabCallee_seq (tabCallee_call h7)
      (tabCallee_seq h8 (tabCallee_seq h9 (tabCallee_seq h8 h10)))))))) h3)))

theorem variants_mdUp : ∀ w ∈ variants, MdUp w := fun w hw => by
  have h := List.all_eq_true.mp variants_parts w hw
  simp only [Bool.and_eq_true] at h
  exact ⟨h.2.1.1.1.2, h.2.1.1.1.1.1, h.2.1.1.2, h.2.1.2, h.2.2⟩

/-- A stub in the place of each of HMAC's functions. -/
def stubFns : Fns := ⟨[("t", tableStub 1)], [("t", tableStub 1)], [("t", tableStub 1)]⟩

theorem fnsOf_up {vs : List MdHash} (hv : ∀ w ∈ vs, HmacUp w) :
    (∀ q ∈ (fnsOf vs).init, tabCallee q.2 1 = true ∧ q.1 ∈ names vs) ∧
      (∀ q ∈ (fnsOf vs).upd, tabCallee q.2 1 = true ∧ q.1 ∈ names vs) ∧
      (∀ q ∈ (fnsOf vs).fin, tabCallee q.2 1 = true ∧ q.1 ∈ names vs) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro q hq <;> obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
  · exact ⟨(hv w hw).1, (mem_names hw).1⟩
  · exact ⟨(hv w hw).2.1, (mem_names hw).2.1⟩
  · exact ⟨(hv w hw).2.2, (mem_names hw).2.2⟩

theorem mem_tableFns {vs : List MdHash} {f : String} (h : f ∈ names vs) :
    f ∈ tableFns [("hmac", tables vs)] := by
  simp only [tableFns, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_flatMap]
  simp only [names, List.mem_flatten, List.mem_map] at h
  obtain ⟨_, ⟨t, ht, rfl⟩, hf⟩ := h
  exact ⟨t, ht, hf⟩

end VG.Proof.HmacTable.AArch64
