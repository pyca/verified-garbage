module

import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Top
public import VerifiedGarbage.Impl.MlDsa.X86_64.KeyGen.Inst
import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttShortCT
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejBoundedShortCT
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Backend
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Same
public import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Call
import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Montgomery
import VerifiedGarbage.Proof.Sha3.X86_64.Stream.Pad

/-!
# ML-DSA key generation on x86-64, with this library's primitives

The x86-64 implementations of the primitives (`prims`) are verified, use at
most 16 bytes of stack (24 for `vg_mldsa_rej_ntt_poly8`), and never write
`rsp` but by calls nested at most twice (three times for
`vg_mldsa_rej_ntt_poly8`), with any implementation `v` of the polynomial
arithmetic (`prims_okWith`), so key generation with them is verified
(`keyGen_verifiedWith`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.KeyGen

open VG VG.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.MlDsa.X86_64.KeyGen

open VG.Proof.MlDsa.X86_64 (FnOk ArithImpl Comp Same Same.ok Code.allInstrs_of_all)
open VG.Impl.MlDsa.X86_64.Arith (Backend)

/-- A function of the polynomial arithmetic satisfies what the proofs of key generation need of it. -/
theorem calleeOf {k : Nat → Contract isa} {c : Prog isa} (h : FnOk k c) : Callee c k :=
  ⟨⟨0, by decide, h.ver⟩, h.nosp, h.mx, h.depth⟩

theorem prims_okWith (v : ArithImpl) (Q : Proof.Sha3.X86_64.Permutation := .scalar) :
    PrimsOk (primsWith v.code Q.callee) where
  ntt := calleeOf v.ok.ntt
  rejBounded := ⟨⟨16, by decide, v.ok.rejBounded.ver⟩, v.ok.rejBounded.nosp, v.ok.rejBounded.mx, v.ok.rejBounded.depth⟩
  rowPack := calleeOf v.ok.rowPack
  bitPack := calleeOf v.ok.bitPack
  rej8 := ⟨v.ok.rej8.ver, v.ok.rej8.nosp, v.ok.rej8.mx, v.ok.rej8.depth⟩
  rej8Ret := v.ok.rej8.retPub
  streams4 := v.ok.streams4.imp fun _ h => calleeOf h
  dot := fun c hc => calleeOf (v.ok.dot c hc)
  invNtt := calleeOf v.ok.invNtt
  keccak := .of_permutation Q rfl rfl rfl

/-! For any implementation of the polynomial arithmetic and of the
permutation, that key generation never writes `rsp` is checked by evaluating
it with every function of them empty (`keyGen_same`, as `sign_same`). -/

/-- The primitives with every function's code empty. -/
def primsEmpty : Prims :=
  { primsWith .empty with absorb := .block [], pad := .block [], squeeze := .block [] }

theorem keyGen_same {m mc : Prog isa → Bool} (hm : Comp m mc) {B : Backend} (h1 : mc B.ntt = true)
    (h5 : mc B.rowPack = true) (h6 : mc B.rej8 = true) (h7 : mc B.dot4 = true) (h8 : mc B.dot5 = true)
    (h9 : mc B.dot7 = true) (h10 : mc B.streams4 = true) (h11 : mc B.invNtt = true)
    (h13 : mc B.bitPack = true) (h15 : mc B.rejBounded = true) {K : Impl.Sha3.X86_64.Stream.Callee}
    (h16 : mc (Impl.Sha3.X86_64.Stream.absorbWith K) = true) (h17 : mc (Impl.Sha3.X86_64.Stream.padWith K) = true)
    (h18 : mc (Impl.Sha3.X86_64.Stream.squeezeWith K) = true) (p : Spec.MlDsa.Params) :
    Same m (keyGen (primsWith B K) p) (keyGen primsEmpty p) := by
  have hd : mc ((primsWith B K).dot p.ℓ) = true := by
    unfold Prims.dot; split
    · exact h7
    · split
      · exact h8
      · exact h9
  have he : primsEmpty.dot p.ℓ = .block [] := by
    unfold Prims.dot; split
    · rfl
    · split <;> rfl
  unfold keyGen
  same_tac hm
  all_goals rw [he]; exact Same.call hm hd _ _

theorem keyGen0_sp {p : Spec.MlDsa.Params}
    (hp : p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87) :
    (keyGen primsEmpty p).allInstrs (fun i => !isa.writesSp i) = true := by
  rcases hp with rfl | rfl | rfl <;> decide +kernel

/-- The sponge's functions over `Q` never write `rsp`. -/
theorem keccak_sp (Q : Proof.Sha3.X86_64.Permutation) :
    (Impl.Sha3.X86_64.Stream.absorbWith Q.callee).allInstrs (fun i => !isa.writesSp i) = true ∧
      (Impl.Sha3.X86_64.Stream.padWith Q.callee).allInstrs (fun i => !isa.writesSp i) = true ∧
        (Impl.Sha3.X86_64.Stream.squeezeWith Q.callee).allInstrs (fun i => !isa.writesSp i) = true :=
  ⟨Code.allInstrs_of_all (Code.all_of_fillDeep (Proof.Sha3.X86_64.Stream.Absorb.absorb_fill _) Q.spSafe (by decide +kernel)),
    Code.allInstrs_of_all (Code.all_of_fillDeep (Proof.Sha3.X86_64.Stream.Pad.pad_fill _) Q.spSafe (by decide +kernel)),
    Code.allInstrs_of_all (Code.all_of_fillDeep (Proof.Sha3.X86_64.Stream.Squeeze.squeeze_fill _) Q.spSafe (by decide +kernel))⟩

variable (v : ArithImpl) (Q : Proof.Sha3.X86_64.Permutation) {p : Spec.MlDsa.Params}
  (hp : p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87)
include hp

theorem keyGen_spSafe : (keyGen (primsWith v.code Q.callee) p).all (fun i => !isa.writesSp i) = true :=
  Code.all_of_allInstrs (Same.ok (keyGen_same (Comp.all _) (Code.allInstrs_of_all v.ok.ntt.sp)
    (Code.allInstrs_of_all v.ok.rowPack.sp) (Code.allInstrs_of_all v.ok.rej8.sp)
    (Code.allInstrs_of_all (v.ok.dot 4 (.inl rfl)).sp) (Code.allInstrs_of_all (v.ok.dot 5 (.inr (.inl rfl))).sp)
    (Code.allInstrs_of_all (v.ok.dot 7 (.inr (.inr rfl))).sp) (v.ok.streams4.elim fun _ h => Code.allInstrs_of_all h.sp)
    (Code.allInstrs_of_all v.ok.invNtt.sp) (Code.allInstrs_of_all v.ok.bitPack.sp)
    (Code.allInstrs_of_all v.ok.rejBounded.sp) (keccak_sp Q).1 (keccak_sp Q).2.1 (keccak_sp Q).2.2 p) (keyGen0_sp hp))

theorem keyGen_verifiedWith :
    Verified X86_64.target (keyGen (primsWith v.code Q.callee) p) (Spec.MlDsa.keyGenContract p X86_64.abi 32) :=
  keyGen_verified (prims_okWith v Q) p hp

end VG.Proof.MlDsa.X86_64.KeyGen
