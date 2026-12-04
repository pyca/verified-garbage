module

import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Top
public import VerifiedGarbage.Impl.MlDsa.X86_64.KeyGen.Inst
import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttShortCT
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejBoundedShortCT
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Backend
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Same
public import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Call
import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Montgomery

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

theorem prims_okWith (v : ArithImpl) : PrimsOk (primsWith v.code) where
  ntt := calleeOf v.ok.ntt
  add := calleeOf v.ok.add
  rejBounded := ⟨⟨16, by decide, v.ok.rejBounded.ver⟩, v.ok.rejBounded.nosp, v.ok.rejBounded.mx, v.ok.rejBounded.depth⟩
  power2Round := calleeOf v.ok.power2Round
  simpleBitPack := calleeOf v.ok.simpleBitPack
  bitPack := calleeOf v.ok.bitPack
  rej8 := ⟨v.ok.rej8.ver, v.ok.rej8.nosp, v.ok.rej8.mx, v.ok.rej8.depth⟩
  rej8Ret := v.ok.rej8.retPub
  streams4 := v.ok.streams4.imp fun _ h => calleeOf h
  dot := fun c hc => calleeOf (v.ok.dot c hc)
  invNtt := calleeOf v.ok.invNtt

/-! For any implementation of the polynomial arithmetic, that key
generation never writes `rsp` is checked by evaluating it with every
function of it empty (`keyGen_same`, as `sign_same`). -/

theorem keyGen_same {m mc : Prog isa → Bool} (hm : Comp m mc) {B : Backend} (h1 : mc B.ntt = true)
    (h5 : mc B.add = true) (h6 : mc B.rej8 = true) (h7 : mc B.dot4 = true) (h8 : mc B.dot5 = true)
    (h9 : mc B.dot7 = true) (h10 : mc B.streams4 = true) (h11 : mc B.invNtt = true)
    (h12 : mc B.simpleBitPack = true) (h13 : mc B.bitPack = true)
    (h14 : mc B.power2Round = true) (h15 : mc B.rejBounded = true) (p : Spec.MlDsa.Params) : Same m (keyGen (primsWith B) p) (keyGen (primsWith .empty) p) := by
  have hd : mc ((primsWith B).dot p.ℓ) = true := by
    unfold Prims.dot; split
    · exact h7
    · split
      · exact h8
      · exact h9
  have he : (primsWith Backend.empty).dot p.ℓ = .block [] := by
    unfold Prims.dot; split
    · rfl
    · split <;> rfl
  unfold keyGen
  same_tac hm
  all_goals rw [he]; exact Same.call hm hd _ _

theorem keyGen0_sp {p : Spec.MlDsa.Params}
    (hp : p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87) :
    (keyGen (primsWith .empty) p).allInstrs (fun i => !isa.writesSp i) = true := by
  rcases hp with rfl | rfl | rfl <;> decide +kernel

variable (v : ArithImpl) {p : Spec.MlDsa.Params}
  (hp : p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87)
include hp

theorem keyGen_spSafe : (keyGen (primsWith v.code) p).all (fun i => !isa.writesSp i) = true :=
  Code.all_of_allInstrs (Same.ok (keyGen_same (Comp.all _) (Code.allInstrs_of_all v.ok.ntt.sp)
    (Code.allInstrs_of_all v.ok.add.sp) (Code.allInstrs_of_all v.ok.rej8.sp)
    (Code.allInstrs_of_all (v.ok.dot 4 (.inl rfl)).sp) (Code.allInstrs_of_all (v.ok.dot 5 (.inr (.inl rfl))).sp)
    (Code.allInstrs_of_all (v.ok.dot 7 (.inr (.inr rfl))).sp) (v.ok.streams4.elim fun _ h => Code.allInstrs_of_all h.sp)
    (Code.allInstrs_of_all v.ok.invNtt.sp) (Code.allInstrs_of_all v.ok.simpleBitPack.sp) (Code.allInstrs_of_all v.ok.bitPack.sp)
    (Code.allInstrs_of_all v.ok.power2Round.sp) (Code.allInstrs_of_all v.ok.rejBounded.sp) p) (keyGen0_sp hp))

theorem keyGen_verifiedWith :
    Verified X86_64.target (keyGen (primsWith v.code) p) (Spec.MlDsa.keyGenContract p X86_64.abi 32) :=
  keyGen_verified (prims_okWith v) p hp

end VG.Proof.MlDsa.X86_64.KeyGen
