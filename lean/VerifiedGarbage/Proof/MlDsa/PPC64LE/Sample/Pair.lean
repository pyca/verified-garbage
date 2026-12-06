module

public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sample.Pair
public import VerifiedGarbage.Proof.MlKem.PPC64LE.PairCT
public import VerifiedGarbage.Proof.MlDsa.Sample.RejNtt
import VerifiedGarbage.Proof.MlDsa.PPC64LE.Sample.RejNttCT
import VerifiedGarbage.Proof.MlDsa.PPC64LE.Sample.Pro
public import VerifiedGarbage.Proof.MlDsa.Sign.Mem
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sample.Pair
meta import VerifiedGarbage.Proof.MlKem.PPC64LE.PairCT
meta import VerifiedGarbage.Proof.MlDsa.Sample.RejNtt
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.Sample.RejNttCT
meta import VerifiedGarbage.Proof.Framework.Lit

/-!
# ML-DSA on PPC64LE: `vg_mldsa_rej_ntt_x2`

`vg_mldsa_rej_ntt_from`'s contract (`kFrom`): `RejNTTPoly` of the seed,
from the first 840 bytes of the seed's XOF output already in its working
space, which `RejNtt.correctFrom` and `RejNtt.from_ct` prove; and so the
sampler of ML-KEM's two-stream function that it is (`mldsaFrom`), whose
contract and proofs are that function's for any such sampler (`kPair`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Sample.Pair

open VG VG.PPC64LE
open VG.Proof.MlKem.PPC64LE (mkK mkK_ok regsEq)
open VG.Proof.MlKem.PPC64LE.Pair (FromFn FromCT kPairOf kPairOf_ok kPairOf_ct)
open VG.Proof.MlDsa.Sample (rnFold toPoly)
open VG.Proof.MlDsa (PolyIs)
open VG.Spec.MlDsa (Zq G)

/-- The coefficients `vg_mldsa_rej_ntt_from` samples from the seed `B`:
those of the first 840 bytes of output if there are 256 of them, and those
of 1008 bytes otherwise. -/
def Lr (B : List Byte) : List Zq :=
  if (rnFold [] (G B (3 * 280))).length = 256 then rnFold [] (G B (3 * 280)) else rnFold [] (G B (3 * 336))

/-- Its result. -/
def R (B : List Byte) (r : BitVec 64) : Prop := r = if (Lr B).length = 256 then 1 else 0

/-- Its output. -/
def P (B : List Byte) (m : Mem) (O : Addr) : Prop := (Lr B).length = 256 → PolyIs m O (toPoly (Lr B))

/-- `vg_mldsa_rej_ntt_from`'s contract. -/
def kFrom : Contract isa := mkK
  (fun s => MlKem.PPC64LE.Sample.Pre s ∧
    Spec.Sha3.bytesAt s.mem (MlKem.PPC64LE.Sample.S s + BitVec.ofNat 64 840) 840 =
      Spec.MlKem.xof (MlKem.PPC64LE.Sample.B s) 840)
  (fun s₀ s => R (MlKem.PPC64LE.Sample.B s₀) (s.gpr .r3) ∧
    P (MlKem.PPC64LE.Sample.B s₀) s.mem (MlKem.PPC64LE.Sample.A s₀))
  (fun a b => regsEq [.r3, .r4, .r5] a b ∧ MlKem.PPC64LE.Sample.B a = MlKem.PPC64LE.Sample.B b)

private theorem spOk_of {s : State} (hp : MlKem.PPC64LE.Sample.Pre s) : SpOk (RejNtt.spOf s) s :=
  ⟨by rw [hp.rd]; exact List.mem_singleton_self _, hp.wr, hp.seed_a, hp.seed_s, hp.a_s, hp.b_seed, hp.b_a,
    hp.b_s, show (34 : Nat) < 2 ^ 64 by decide, hp.fa, hp.fs, hp.sp48⟩

theorem kFrom_ok : ∀ s, kFrom.pre s →
    ∃ t s', Exec isa Impl.MlDsa.PPC64LE.Sample.rejFrom s t s' ∧ abiPreserved s s' ∧ kFrom.post s s' :=
  mkK_ok fun _ ⟨hp, hb⟩ => WP.mono (RejNtt.correctFrom (spOk_of hp) hb) fun _ ⟨h3, hpoly, ha⟩ =>
    ⟨ha.1, ha.2.1, ha.2.2, h3, hpoly⟩

theorem from_sdepth : sdepth Impl.MlDsa.PPC64LE.Sample.rejFrom ≤ 48 := by lit_decide

/-- `vg_mldsa_rej_ntt_from`, on five blocks of each stream. -/
def mldsaFrom : FromFn false where
  name := Impl.MlDsa.PPC64LE.Sample.fromName
  code := Impl.MlDsa.PPC64LE.Sample.rejFrom
  nb := 5
  nb_pos := by decide
  nb_le := by decide
  R := R
  P := P
  P_frame hf hd h hl := Sign.polyIs_frame hf hd (h hl)
  k := kFrom
  k_ok := kFrom_ok
  depth := from_sdepth
  view _ hp hb := ⟨hp.pre, by rw [MlKem.PPC64LE.Pair.out_false] at hb; exact hb⟩
  post _ _ _ h := h

theorem kFrom_ct : ConstantTime isa kFrom.pre kFrom.pub Impl.MlDsa.PPC64LE.Sample.rejFrom :=
  fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ ⟨⟨hsp, hr⟩, hb⟩ e₁ e₂ =>
    (RejNtt.from_ct ⟨spOk_of h₁.1, spOk_of h₂.1, hsp, hr .r3 (by simp), hr .r4 (by simp), hr .r5 (by simp), hb⟩
      h₁.2 h₂.2 s₁ s₂ t₁ t₂ s₁' s₂' ⟨rfl, rfl⟩ e₁ e₂).1

theorem mldsaFrom_ct : FromCT mldsaFrom Eq := ⟨kFrom_ct, fun _ _ hr hb => ⟨hr, hb⟩⟩

/-- `vg_mldsa_rej_ntt_x2`'s contract: `RejNTTPoly` of each seed, as
`vg_mldsa_rej_ntt_from` samples it, whether each finished in `r3` and `r4`. -/
abbrev kPair : Contract isa := kPairOf mldsaFrom

theorem kPair_ok : ∀ s, kPair.pre s →
    ∃ t s', Exec isa Impl.MlDsa.PPC64LE.Sample.rejPair s t s' ∧ abiPreserved s s' ∧ kPair.post s s' :=
  kPairOf_ok mldsaFrom

theorem kPair_ct : ConstantTime isa kPair.pre kPair.pub Impl.MlDsa.PPC64LE.Sample.rejPair :=
  kPairOf_ct mldsaFrom_ct

theorem pair_sdepth : sdepth Impl.MlDsa.PPC64LE.Sample.rejPair ≤ 48 := by lit_decide

end VG.Proof.MlDsa.PPC64LE.Sample.Pair
