module

public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSTopA
import VerifiedGarbage.Proof.SlhDsa.X86.ForsSLane
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.SlhDsa.ForsSpec

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): `forsSign`, a tree's end

After a tree's heights (`TS`): its whole authentication path in the
signature and its root (`TS_of` from the call of `levels` above the
subtrees, `TS_of_ge` when there is one subtree); its root to lane 0 of the
lanes `B` (`bT3_wp`), its part of the signature (`tree_part`), the next tree
(`bRE_wp`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.ForsS

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.MlKem.X86 (E0 P0 frameR)
open VG.Proof.SlhDsa (upNodes pick xorB)

/-- The bytes of `c` strings of `L` bytes from `A`. -/
theorem bytesAt_flat (m : Mem) (A : Addr) (L : Nat) : ∀ c,
    bytesAt m A (c * L) = (List.range c).flatMap fun t => bytesAt m (A + BitVec.ofNat 64 (t * L)) L
  | 0 => by simp [bytesAt]
  | c + 1 => by
    rw [Nat.succ_mul, Proof.MlKem.bytesAt_add, bytesAt_flat m A L c, List.range_succ, List.flatMap_append,
      List.flatMap_singleton]

section
variable (p stack) (s₀ : State)

/-- After a tree's heights. -/
structure TS (tt : Nat) (s : State) : Prop extends RB s₀ s where
  esi : s.gpr .esi = BitVec.ofNat 32 tt
  ks : KS p stack s₀ tt s.mem
  sk : SkF p s₀ tt (2 ^ (p.a - sA p) * 2 ^ sA p) s.mem
  auth : ∀ r < p.a, bytesAt s.mem (sigT p s₀ tt (p.n + r * p.n)) p.n =
    nd p s₀ (tt * 2 ^ (p.a - r) + (ixS p s₀ tt / 2 ^ r ^^^ 1)) r
  root : bytesAt s.mem (at' (Sa s₀) (Impl.SlhDsa.X86.Fors.rootOff p.a)) p.n = nd p s₀ tt p.a

/-- After a tree's root is in lane 0 of the lanes `B`. -/
structure TE (tt : Nat) (s : State) : Prop extends RB s₀ s where
  esi : s.gpr .esi = BitVec.ofNat 32 tt
  kt : KT p stack s₀ s.mem
  trees : TreesF p s₀ (tt + 1) s.mem
  roots : RootsF p s₀ (tt + 1) s.mem

end

section
variable {p stack} {s₀ : State}

/-- A tree's part of the signature, from its private key value and path. -/
theorem tree_part {tt : Nat} {m : Mem} (hsk : SkF p s₀ tt (2 ^ p.a) m)
    (hau : ∀ r < p.a, bytesAt m (sigT p s₀ tt (p.n + r * p.n)) p.n =
      nd p s₀ (tt * 2 ^ (p.a - r) + (ixS p s₀ tt / 2 ^ r ^^^ 1)) r) :
    bytesAt m (sigT p s₀ tt 0) (D p) = forsSigPart (p := p) (mdS p s₀) (skS p s₀) (pkS p s₀) (adS p s₀) tt := by
  rw [show D p = p.n + p.a * p.n by simp only [D]; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm], Proof.MlKem.bytesAt_add,
    bytesAt_flat, forsSigPart]
  congr 1
  · exact hsk.trans (ite_eq_left (ixS_lt tt))
  · refine Proof.SlhDsa.flatMap_range_congr fun r hr => ?_
    have := hau r hr
    rw [show sigT p s₀ tt (p.n + r * p.n) = sigT p s₀ tt 0 + BitVec.ofNat 64 p.n + BitVec.ofNat 64 (r * p.n) by
      show Ga s₀ + _ = Ga s₀ + BitVec.ofNat 64 (tt * D p + 0) + _ + _
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat, Nat.add_zero]] at this
    exact this

variable (hp : PF p) (hst : 36 ≤ stack) (h₀ : FP p stack s₀)
include hp hst h₀

/-- What the call of `levels` above the subtrees gives. -/
theorem TS_of {tt : Nat} (htt : tt < p.k) (hlt : sA p < p.a) {s s' : State} (H : TQ p stack s₀ tt s)
    (L : LvPost p stack tt (sA p) (p.a - sA p) (tt * 2 ^ p.a) 0 (ixS p s₀ tt) s₀ s s') : TS p stack s₀ tt s' := by
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have hs : sA p ≤ p.a := Nat.min_le_left _ _
  have hix := ixS_lt (p := p) (s₀ := s₀) tt
  have hok := lvP_ok hp hst h₀ htt (z0 := sA p) (h := p.a - sA p) (by omega_using [hs])
  have fr := L.frame
  have cs : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r := L.cs
  have hap : ∀ x ∈ lvP p stack s₀ tt (sA p) (p.a - sA p), x.apG (tt * D p) (p.n + sA p * p.n) := fun x hx => by
    simp only [lvP, lanesA, workL, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with ((⟨_, _, rfl⟩ | rfl | rfl | rfl) | rfl | rfl | rfl | rfl) <;> simp only [Pt.apG] <;>
      first | trivial | omega_using []
  -- the nodes `levels` computes
  have hU := X86_64.Fors.up_node p (skS p s₀) (pkS p s₀) (a16S p s₀) (KP s₀) (base := tt * 2 ^ p.a)
    (z := sA p) (m := p.a - sA p) (L := nodesAt p s.mem (at' (Sa s₀) Layout.oN) (2 ^ (p.a - sA p)))
    (by simp [nodesAt])
    (by rw [Nat.add_sub_cancel' hs]; exact Nat.dvd_mul_left _ _)
    (fun j hj => by
      rw [nodesAt_getD p _ _ hj, mul_pow_div hs, at', BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact H.nodes j hj)
  rw [show FORS_TREE = 3 from rfl] at hU
  have root := L.root
  refine ⟨⟨by rw [cs _ (by decide), H.esp], by rw [cs _ (by decide), H.ebx], by rw [L.rd, H.rd], by rw [L.wr, H.wr]⟩,
    by rw [cs _ (by decide), H.esi], KS.frame h₀ hp hst htt H.ks (Frame.pts fr (lvP_sub (by omega_using [hs]))),
    SkF.keep h₀ htt H.sk fr hok (fun x hx => Pt.apG_mono (hap x hx) (Nat.le_refl _) (by omega_using [])),
    fun r hr => ?_, ?_⟩
  · by_cases hrs : r < sA p
    · -- a node of a subtree
      have := AuthF.keep h₀ htt H.auth fr hok (fun x hx => Pt.apG_mono (hap x hx) (by omega_using []) (by omega_using []))
        r hrs
      rw [this, X86_64.Fors.acc_all _ _ _ _ _ hix hs hrs]
      rfl
    · -- a node above the subtrees
      obtain ⟨r', rfl⟩ : ∃ r', r = sA p + r' := ⟨r - sA p, by omega_using [hrs]⟩
      have hr' : r' < p.a - sA p := by omega_using [hr]
      obtain ⟨hlen, hget⟩ := hU r' (Nat.le_of_lt hr')
      have la := L.auth r' hr'
      have hi := H.high (sA p + r') (by omega_using []) hr
      rw [show tt * D p + p.n + sA p * p.n + r' * p.n = tt * D p + (p.n + (sA p + r') * p.n) by
        rw [Nat.add_mul]; omega_using [], Nat.zero_div] at la
      rw [show sigT p s₀ tt (p.n + (sA p + r') * p.n) = Ga s₀ + BitVec.ofNat 64 (tt * D p + (p.n + (sA p + r') * p.n))
        from rfl] at hi ⊢
      rw [la, hi, X86_64.Fors.pick_eq hlen (fun x => nd p s₀ (tt * 2 ^ (p.a - (sA p + r')) + x) (sA p + r'))
        fun j hj => by rw [hget j hj, mul_pow_div (by omega_using [hr]), Nat.zero_add]; rfl,
        ite_eq_left ⟨Nat.zero_le _, by
          have := X86_64.Fors.sib_lt hix hr
          rw [Nat.zero_add, Nat.sub_sub]; exact this⟩]
      exact X86_64.Fors.xorB_zero_left (forsNode_length hn32 _ _ _ _ _)
  · -- the root
    obtain ⟨-, hget⟩ := hU (p.a - sA p) (Nat.le_refl _)
    rw [show Impl.SlhDsa.X86.Fors.rootOff p.a = Layout.oN from ite_eq_left hlt, root,
      hget 0 (by rw [Nat.sub_self]; decide), Nat.add_sub_cancel' hs, Nat.mul_div_cancel _ (Nat.two_pow_pos _),
      Nat.add_zero]
    rfl

omit hp hst h₀ in
/-- With one subtree, its root is the tree's. -/
theorem TS_of_ge {tt : Nat} (hge : ¬ sA p < p.a) {s : State} (H : SI p stack s₀ tt (2 ^ (p.a - sA p)) s) :
    TS p stack s₀ tt s := by
  have hs : sA p ≤ p.a := Nat.min_le_left _ _
  have es : sA p = p.a := by omega_using [hs, hge]
  have hix := ixS_lt (p := p) (s₀ := s₀) tt
  refine ⟨H.toRB, H.esi, H.kl.toKS, H.sk, fun r hr => ?_, ?_⟩
  · rw [H.kl.auth r (by omega_using [hr, es]), X86_64.Fors.acc_all _ _ _ _ _ hix hs (by omega_using [hr, es])]
    rfl
  · have := H.kl.subRoots 0 (by rw [es, Nat.sub_self]; decide)
    rw [Nat.zero_mul, Nat.add_zero, es, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.add_zero] at this
    rw [show Impl.SlhDsa.X86.Fors.rootOff p.a = Layout.oRoots from ite_eq_right hge]
    exact this

end

end VG.Proof.SlhDsa.X86.ForsS
