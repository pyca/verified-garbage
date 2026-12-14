module

public import VerifiedGarbage.Proof.Framework.X86_64.ScrubSavedFns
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
# Deterministic ECDSA on x86-64: the postcondition local to the buffers

The postcondition of `vg_ecdsa_<curve>_sign` reads the memory on return
only within `out` (`X86_64.Scrub.PostOut`), for any tables of constants,
tables of `hmac` and stack, as `X86_64.Scrub.verifiedScrubbedAllUpFill`
needs to scrub its implementations.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.X86_64

open VG.X86_64 VG.X86_64.Scrub
open VG.Proof.HmacTable.X86_64 (HmacUp variants_up)

/-- `TableInstance.signContract`'s postcondition reads the memory on return
only in `out`. -/
theorem signOut (T : Spec.Ecdsa.Rfc6979.TableInstance) (cs : List (String × List (BitVec 64)))
    (ts : List FnTable) (stack : Nat) :
    PostOut (T.signContract ((X86_64.abi.withConsts cs).withTables T.signSig [("hmac", ts)]) stack)
      (T.signSig.retBits ((X86_64.abi.withConsts cs).withTables T.signSig [("hmac", ts)]).ptrBits) :=
  postOut_of_local (leak := some _) ((ScrubAbi.consts cs).tables _ _) fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨out, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 5) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨d, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dg, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dl, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨sc, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨hm, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [Spec.Ecdsa.Rfc6979.TableInstance.signSig, Sig.bufs, List.mem_cons, forall_eq_or_imp] at hb
    have e := EcKey.X86_64.Scrub.bytesAt_congr (n := 2 * T.ecdsa.curve.len) (by simp only [Elem.size]; omega)
      hb.1
    intro H F hH hF
    have h := h H F hH hF
    revert h
    split <;> exact fun h => ⟨h.1, e.trans h.2⟩

/-! ## The function as emitted

`vg_ecdsa_<curve>_sign` calls HMAC's functions through its table `hmac`, of
every variant of `Proof.Variants.MdHash.X86_64.variants`; its code has each
variant's code where it calls them (`Code.icalls`). It clears at the level
`sse`, in the baseline ISA, which the AVX code it may run through the table
needs no more of than that its upper halves agree after it
(`X86_64.Scrub.verifiedScrubbedAllUp`). -/

/-- The table's functions, each a stub (`X86_64.Scrub.tableStub`). -/
def stubFns : Impl.Mgf1.X86_64.Table.Fns :=
  ⟨[("t", tableStub 24)], [("t", tableStub 24)], [("t", tableStub 24)]⟩

/-- `cfgT`, with stubs of the table's functions. -/
abbrev cfgS (R : RfcCurve) (tries : Nat) : Impl.Ecdsa.Rfc6979.X86_64.Cfg :=
  { cfgT R tries [] with f := stubFns }

/-- What the cleanup of `vg_ecdsa_<curve>_sign` on the curve `R` needs of its
code with stubs of the table's functions, which the kernel evaluates once for
each curve. -/
def SignStub (R : RfcCurve) (tries : Nat) : Prop :=
  stubUp (Impl.Ecdsa.Rfc6979.X86_64.signCode (cfgS R tries)) (stackT R.xs) = true ∧ UpperLock.inames R.coreC = []

theorem litSide_stackT (R : RfcCurve) : litSide (stackT R.xs) 32 = true := by
  rcases R.hxs with h | h <;> rw [h] <;> decide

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

/-- `vg_ecdsa_<curve>_sign` on the curve `R`, with the tables of `vs`, as
emitted (`Impl.Ecdsa.Rfc6979.X86_64.Fn.sign`), its cleanup included, meets
its contract in constant time and returns without secret residue, from its
registration's facts `r`, of its code. -/
theorem sign_scrubbed {api : Api} {R : RfcCurve} {tries : Nat} {vs : List Proof.Pbkdf2.Md.X86_64.MdHash}
    (r : Unscrubbed api target) (hpost : PostOut r.contract (retBitsOf r)) (hc : r.code = signCodeT R tries vs)
    (ht : r.tables = [("hmac", Proof.HmacTable.X86_64.tables vs)])
    (hv : ∀ w ∈ vs, HmacUp w) (hs : SignStub R tries)
    (hn : r.stack = stackT R.xs := by rfl) (hb : retBitsOf r = 32 := by rfl)
    (hsf : SaveFacts (artAbi r.consts api.sig r.tables) api r.stack) {kc : Contract isa}
    (hkc : api.contract (artAbi r.consts api.sig r.tables) (r.stack + 8) = kc := by exact rfl) :
    VerifiedScrubbed target (Impl.Ecdsa.Rfc6979.X86_64.Fn.sign (cfgT R tries vs))
      kc 32 := by
  subst hkc
  have h := verifiedScrubbedAllUpFillS r hpost (hc ▸ sign_tfill R tries vs hv hs.2) (fun _ => hmac_tables ht) hn hb hs.1
    (litSide_stackT R) hsf
  rw [hc] at h
  exact h

/-- `SignStub`, for a signature whose instructions are of the level `v`. -/
def SignStubV (v : Impl.Scrub.X86_64.VecLevel) (R : RfcCurve) (tries : Nat) : Prop :=
  (Nat.ble (depthK (Impl.Ecdsa.Rfc6979.X86_64.signCode (cfgS R tries))) (stackT R.xs) &&
    lvAll v.level (Impl.Ecdsa.Rfc6979.X86_64.signCode (cfgS R tries))) = true ∧ UpperLock.inames R.coreC = []

/-- `SignStub`, for a signature that uses `EVEX` instructions. -/
abbrev SignStubE (R : RfcCurve) (tries : Nat) : Prop := SignStubV .evex R tries

/-- `SignStub`, for a signature that uses `VEX.256` instructions. -/
abbrev SignStubA (R : RfcCurve) (tries : Nat) : Prop := SignStubV .avx R tries

/-- `sign_scrubbed` for code whose instructions are of the level `v`, at least `avx`'s, with its cleanup of that level. -/
theorem signV_scrubbed {api : Api} {R : RfcCurve} {tries : Nat} {vs : List Proof.Pbkdf2.Md.X86_64.MdHash} (v : Impl.Scrub.X86_64.VecLevel)
    (hv1 : 1 ≤ v.level) (r : Unscrubbed api target) (hpost : PostOut r.contract (retBitsOf r)) (hc : r.code = signCodeT R tries vs)
    (ht : r.tables = [("hmac", Proof.HmacTable.X86_64.tables vs)])
    (hv : ∀ w ∈ vs, HmacUp w) (hs : SignStubV v R tries)
    (hn : r.stack = stackT R.xs := by rfl) (hb : retBitsOf r = 32 := by rfl)
    (hsf : SaveFacts (artAbi r.consts api.sig r.tables) api r.stack) {kc : Contract isa}
    (hkc : api.contract (artAbi r.consts api.sig r.tables) (r.stack + 8) = kc := by exact rfl) :
    VerifiedScrubbed target (Impl.Save.X86_64.withSave [.rbp]
      (Impl.Scrub.X86_64.scrubAll v 32 (stackT R.xs) (Impl.Ecdsa.Rfc6979.X86_64.signCode (cfgT R tries vs))))
      kc 32 := by
  subst hkc
  have hf := sign_tfill R tries vs hv hs.2
  have h1 := hs.1
  simp only [Bool.and_eq_true, Nat.ble_eq, depthK_eq, lvAll_eq] at h1
  obtain ⟨hlv, hmx⟩ := allInstrs_level (v := v) (Nat.le_refl _) (hf.all (fun c h => by
    simp only [upCallee, Bool.and_eq_true, lvAll_eq] at h
    exact side_mono hv1 h.1.1.2) h1.2)
  have hd : r.code.x86_64Depth ≤ stackT R.xs := by rw [hc]; exact Nat.le_trans hf.depth_le h1.1
  have hic : tablesCall r.code r.tables = true := by
    rw [hc]
    exact List.all_eq_true.mpr fun f h => decide_eq_true (hmac_tables ht (hf.inames f h))
  have h := verifiedScrubbedAllF r v hpost (by rw [hn]; exact hd) (by rw [hc]; exact hlv)
    (by rw [hc]; exact mxSame_of_noLoad hmx) hic (by rw [hn, hb]; exact litSide_stackT R) hn hb
  have hl := litSide_stackT R
  simp only [litSide, Bool.and_eq_true, beq_iff_eq] at hl
  have h' := Unscrubbed.saved r h (scrubKs_spSafe r.spSafe)
    (by rw [hn]; exact scrubKs_depth_of hd hl.1.1.2) (scrubKs_inames_eq ..) hic hpost hsf
  rw [hc] at h'
  exact h'

/-- `sign_scrubbed` for `Impl.Ecdsa.Rfc6979.X86_64.Fn.signEvex`. -/
theorem signEvex_scrubbed {api : Api} {R : RfcCurve} {tries : Nat} {vs : List Proof.Pbkdf2.Md.X86_64.MdHash}
    (r : Unscrubbed api target) (hpost : PostOut r.contract (retBitsOf r)) (hc : r.code = signCodeT R tries vs)
    (ht : r.tables = [("hmac", Proof.HmacTable.X86_64.tables vs)])
    (hv : ∀ w ∈ vs, HmacUp w) (hs : SignStubE R tries)
    (hn : r.stack = stackT R.xs := by rfl) (hb : retBitsOf r = 32 := by rfl)
    (hsf : SaveFacts (artAbi r.consts api.sig r.tables) api r.stack) {kc : Contract isa}
    (hkc : api.contract (artAbi r.consts api.sig r.tables) (r.stack + 8) = kc := by exact rfl) :
    VerifiedScrubbed target (Impl.Ecdsa.Rfc6979.X86_64.Fn.signEvex (cfgT R tries vs))
      kc 32 :=
  signV_scrubbed .evex (by decide) r hpost hc ht hv hs hn hb hsf hkc

/-- `sign_scrubbed` for `Impl.Ecdsa.Rfc6979.X86_64.Fn.signAvx`. -/
theorem signAvx_scrubbed {api : Api} {R : RfcCurve} {tries : Nat} {vs : List Proof.Pbkdf2.Md.X86_64.MdHash}
    (r : Unscrubbed api target) (hpost : PostOut r.contract (retBitsOf r)) (hc : r.code = signCodeT R tries vs)
    (ht : r.tables = [("hmac", Proof.HmacTable.X86_64.tables vs)])
    (hv : ∀ w ∈ vs, HmacUp w) (hs : SignStubA R tries)
    (hn : r.stack = stackT R.xs := by rfl) (hb : retBitsOf r = 32 := by rfl)
    (hsf : SaveFacts (artAbi r.consts api.sig r.tables) api r.stack) {kc : Contract isa}
    (hkc : api.contract (artAbi r.consts api.sig r.tables) (r.stack + 8) = kc := by exact rfl) :
    VerifiedScrubbed target (Impl.Ecdsa.Rfc6979.X86_64.Fn.signAvx (cfgT R tries vs))
      kc 32 :=
  signV_scrubbed .avx (by decide) r hpost hc ht hv hs hn hb hsf hkc

end VG.Proof.Ecdsa.Rfc6979.X86_64
