module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.Response
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseVec
public import VerifiedGarbage.Proof.MlDsa.AArch64.Round.Arith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Butterfly
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResponseMath
import VerifiedGarbage.Proof.MlDsa.KeyGen.Poly


@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.HighPack
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Round
open VG.Proof.MlDsa.Round
open VG.Proof.MlDsa.AArch64.Round

/-- The high product by `dMul g`: `sqdmulh` of a word and it. -/
def highProduct (g : Nat) (x : BitVec 32) : BitVec 32 :=
  BitVec.ofInt 32 ((2 * x.toInt * (BitVec.ofNat 32 (dMul g)).toInt) >>> 32)

theorem sqdmulh_dMul {g : Nat} (hg : IsG g) (x : BitVec 32) :
    sqdmulhLane x (BitVec.ofNat 32 (dMul g)) = some (highProduct g x) := by
  have hn : BitVec.ofNat 32 (dMul g) ≠ 0x80000000#32 := by rcases hg with rfl | rfl <;> decide
  simp only [sqdmulhLane, hn, and_false, ite_false, highProduct]

/-- The rounded quotient by `2γ₂`. -/
def quot (g : Nat) (x : BitVec 32) : BitVec 32 :=
  (highProduct g x + BitVec.ofNat 32 (2 ^ (dShift g - 1))).sshiftRight (dShift g)

/-- Whether the quotient is `m`, which stands for 0. -/
def wrap (g : Nat) (x : BitVec 32) : BitVec 32 :=
  if quot g x = BitVec.ofNat 32 (dMod g) then BitVec.allOnes 32 else 0

def highWord (g : Nat) (x : BitVec 32) : BitVec 32 := quot g x &&& ~~~wrap g x

def lowWord (g : Nat) (x : BitVec 32) : BitVec 32 :=
  x - quot g x * BitVec.ofNat 32 (2 * g) + wrap g x

/-- The quotient, with its remainder centered, a little beyond `[0, q)` too. -/
theorem quot_spec {g : Nat} (hg : g = 261888 ∨ g = 95232) {x : BitVec 32} (hl : -4096 ≤ x.toInt) (hh : x.toInt < 8384513) :
    ∃ k : Nat, quot g x = BitVec.ofNat 32 k ∧ k ≤ dMod g ∧
      -(g : Int) < x.toInt - 2 * g * k ∧ x.toInt - 2 * g * k ≤ g := by
  have hi := BitVec.toInt_sshiftRight (x := highProduct g x + BitVec.ofNat 32 (2 ^ (dShift g - 1))) (n := dShift g)
  have hp : (highProduct g x).toInt = 2 * x.toInt * (BitVec.ofNat 32 (dMul g)).toInt / 4294967296 := by
    unfold highProduct
    rw [Int.shiftRight_eq_div_pow]
    apply BitVec.toInt_ofInt_eq_self (by decide) <;>
      rcases hg with rfl | rfl
    · change -2147483648 ≤ 2 * x.toInt * 1074791425 / 4294967296; omega_using [hl]
    · change -2147483648 ≤ 2 * x.toInt * 1477838209 / 4294967296; omega_using [hl]
    · change 2 * x.toInt * 1074791425 / 4294967296 < 2147483648; omega_using [hh]
    · change 2 * x.toInt * 1477838209 / 4294967296 < 2147483648; omega_using [hh]
  change (quot g x).toInt = _ at hi
  have hk {k : Int} (h0 : 0 ≤ k) (h : (quot g x).toInt = k) : quot g x = BitVec.ofNat 32 k.toNat := by
    rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg h0, ← h, BitVec.ofInt_toInt]
  rcases hg with rfl | rfl
  · change (highProduct 261888 x).toInt = 2 * x.toInt * 1074791425 / 4294967296 at hp
    have ha : (highProduct 261888 x + BitVec.ofNat 32 (2 ^ (dShift 261888 - 1))).toInt =
        2 * x.toInt * 1074791425 / 4294967296 + 131072 := by
      rw [← hp]
      exact addWord_int _ _ (by change -2147483648 ≤ _ + 131072; omega_using [hp, hl])
        (by change _ + 131072 < 2147483648; omega_using [hp, hh])
    rw [Int.shiftRight_eq_div_pow, ha] at hi
    change (quot 261888 x).toInt = (2 * x.toInt * 1074791425 / 4294967296 + 131072) / 262144 at hi
    refine ⟨((2 * x.toInt * 1074791425 / 4294967296 + 131072) / 262144).toNat, hk (by omega_using [hl]) hi, ?_, ?_, ?_⟩
    · change _ ≤ 16; omega_using [hh]
    all_goals omega_using [hl, hh]
  · change (highProduct 95232 x).toInt = 2 * x.toInt * 1477838209 / 4294967296 at hp
    have ha : (highProduct 95232 x + BitVec.ofNat 32 (2 ^ (dShift 95232 - 1))).toInt =
        2 * x.toInt * 1477838209 / 4294967296 + 65536 := by
      rw [← hp]
      exact addWord_int _ _ (by change -2147483648 ≤ _ + 65536; omega_using [hp, hl])
        (by change _ + 65536 < 2147483648; omega_using [hp, hh])
    rw [Int.shiftRight_eq_div_pow, ha] at hi
    change (quot 95232 x).toInt = (2 * x.toInt * 1477838209 / 4294967296 + 65536) / 131072 at hi
    refine ⟨((2 * x.toInt * 1477838209 / 4294967296 + 65536) / 131072).toNat, hk (by omega_using [hl]) hi, ?_, ?_, ?_⟩
    · change _ ≤ 44; omega_using [hh]
    all_goals omega_using [hl, hh]

/-- Both parts are the specification's, of the residue of a word a little beyond `[0, q)` too. -/
theorem split_spec {g : Nat} (hg : IsG g) {x : BitVec 32} (hl : -4096 ≤ x.toInt) (hh : x.toInt < 8384513) :
    (highWord g x).toNat = (highBits g (ofInt x.toInt)).toNat ∧ (lowWord g x).toInt = lowBits g (ofInt x.toInt) := by
  replace hg : g = 261888 ∨ g = 95232 := hg
  obtain ⟨k, hk, hm, h1, h2⟩ := quot_spec hg hl hh
  have hv := VG.Proof.MlDsa.KeyGen.ofInt_val x.toInt
  rw [highBits_eq (mem_of_isG hg), lowBits_eq (mem_of_isG hg)]
  simp only [highWord, lowWord, wrap, hk]
  generalize (ofInt x.toInt).val = r at hv ⊢
  replace hv : (r : Int) = x.toInt ∧ 0 ≤ x.toInt ∧ x.toInt < 8380417 ∨ (r : Int) = x.toInt + 8380417 ∧ x.toInt < 0 ∨
      (r : Int) = x.toInt - 8380417 ∧ 8380417 ≤ x.toInt := by omega_using [hv, hl, hh]
  replace hg : g = 261888 ∧ dMod g = 16 ∨ g = 95232 ∧ dMod g = 44 := hg.imp (fun h => ⟨h, by rw [h]; rfl⟩) fun h => ⟨h, by rw [h]; rfl⟩
  generalize dMod g = m at hg hm ⊢
  have hm44 : m ≤ 44 := by omega_using [hg]
  have hg' : g ≤ 261888 := by omega_using [hg]
  have hsub : (x - BitVec.ofNat 32 k * BitVec.ofNat 32 (2 * g)).toInt = x.toInt - 2 * g * k := by
    have e : x - BitVec.ofNat 32 k * BitVec.ofNat 32 (2 * g) = BitVec.ofInt 32 (x.toInt - 2 * g * k) := by
      rw [← BitVec.ofNat_mul, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_toInt, ← BitVec.sub_eq_add_neg,
        show (2 * (g : Int) * k) = ((k * (2 * g) : Nat) : Int) from Int.mul_comm _ _, BitVec.ofInt_natCast]
    rw [e]
    apply BitVec.toInt_ofInt_eq_self (by decide)
    · change -2147483648 ≤ _; omega_using [h1, hg']
    · change _ < (2147483648 : Int); omega_using [h2, hg']
  by_cases h : k = m
  · subst h
    simp only [ite_true]
    refine ⟨?_, ?_⟩
    · rw [BitVec.not_allOnes, BitVec.and_zero]
      change 0 = _
      rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hbF, hbM, q_eq] <;>
        rcases hv with hv | hv | hv <;> omega_using [hv, hl, hh, h1, h2, hm]
    · rw [show BitVec.allOnes 32 = (-1 : BitVec 32) from rfl,
        addWord_int _ _ (by rw [hsub]; change -2147483648 ≤ _ + -1; omega_using [h1, hg'])
          (by rw [hsub]; change _ + -1 < (2147483648 : Int); omega_using [h2, hg']), hsub]
      change _ + -1 = _
      rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hbF, hbM, q_eq] <;>
        rcases hv with hv | hv | hv <;> omega_using [hv, hl, hh, h1, h2, hm]
  · have hne : BitVec.ofNat 32 k ≠ BitVec.ofNat 32 m := by
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hm, hm44]),
        Nat.mod_eq_of_lt (by omega_using [hm44])] at this
      exact h this
    simp only [hne, ite_false]
    refine ⟨?_, ?_⟩
    · rw [show ~~~(0 : BitVec 32) = BitVec.allOnes 32 from rfl, BitVec.and_allOnes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hm, hm44])]
      rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hbF, hbM, q_eq] <;>
        rcases hv with hv | hv | hv <;> omega_using [hv, hl, hh, h1, h2, h, hm]
    · rw [show ∀ y : BitVec 32, y + 0 = y from BitVec.add_zero, hsub]
      rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hbF, hbM, q_eq] <;>
        rcases hv with hv | hv | hv <;> omega_using [hv, hl, hh, h1, h2, h, hm]

end VG.Proof.MlDsa.AArch64.Optimized.HighPack

namespace VG.Proof.MlDsa.AArch64.Optimized.Response
open VG VG.AArch64 VG.Spec.MlDsa
open VG.Proof.MlDsa.Round
open VG.Proof.MlDsa.AArch64.Round

theorem lowBits_bounds {g : Nat} (hg : IsG g) (r : Zq) :
    -(g:Int)≤lowBits g r ∧ lowBits g r≤(g:Int) := by
  rw [lowBits_eq (mem_of_isG hg)]
  have hr := r.isLt
  rcases hg with rfl | rfl <;>
    simp only [hbF,hbM,q,Impl.MlDsa.AArch64.Round.g32,Impl.MlDsa.AArch64.Round.g88] at * <;> omega_using []

/-- The difference of a canonical coefficient and one of a product by the challenge. -/
theorem sub_word {a b : BitVec 32} (ha : a.toNat<q) (bl : -4096≤b.toInt) (bh : b.toInt≤4096) :
    (a-b).toInt=(a.toNat:Int)-b.toInt ∧ -4096≤(a-b).toInt ∧ (a-b).toInt<8384513 := by
  have hat := BitVec.toInt_eq_toNat_cond a
  have ha' : a.toNat<8380417 := ha
  have hai : a.toInt=(a.toNat:Int) := by omega_using [hat, ha']
  have hab := subWord_int a b (by rw [hai]; omega_using [bh]) (by rw [hai]; omega_using [bl, ha'])
  rw [hai] at hab
  exact ⟨hab,by omega_using [hab, bh],by omega_using [hab, bl, ha']⟩

theorem subLow_word {g : Nat} (hg : IsG g) {a b : BitVec 32} (ha : a.toNat<q)
    (bl : -4096≤b.toInt) (bh : b.toInt≤4096) :
    (HighPack.lowWord g (a-b)).toInt=lowBits g (ofInt ((a.toNat:Int)-b.toInt)) := by
  obtain ⟨h,hl,hh⟩ := sub_word ha bl bh
  rw [(HighPack.split_spec hg hl hh).2,h]

theorem subHigh_word {g : Nat} (hg : IsG g) {a b : BitVec 32} (ha : a.toNat<q)
    (bl : -4096≤b.toInt) (bh : b.toInt≤4096) :
    (HighPack.highWord g (a-b)).toNat=(highBits g (ofInt ((a.toNat:Int)-b.toInt))).toNat := by
  obtain ⟨h,hl,hh⟩ := sub_word ha bl bh
  rw [(HighPack.split_spec hg hl hh).1,h]

theorem subLow_norm {g B : Nat} (hg : IsG g) {a b : BitVec 32} (ha : a.toNat<q)
    (bl : -4096≤b.toInt) (bh : b.toInt≤4096) (hB : 1≤B) (hB' : B≤524288) :
    normMask (HighPack.lowWord g (a-b)) (BitVec.ofNat 32 (B-1)) (BitVec.ofNat 32 (2*B-1))=
      if normZq (ofInt (lowBits g (ofInt ((a.toNat:Int)-b.toInt))))<B then 0 else -1 := by
  have hi := subLow_word hg ha bl bh
  have hbnd := lowBits_bounds hg (ofInt ((a.toNat:Int)-b.toInt))
  have hg' : g≤261888 := by rcases hg with rfl | rfl <;> decide
  rw [normMask_value (hB:=hB) (hB':=hB') (by rw [hi]; omega_using [hbnd, hg']) (by rw [hi]; omega_using [hbnd, hg']),hi]
  have hn := reduced_norm_iff (lowBits g (ofInt ((a.toNat:Int)-b.toInt))) B (by omega_using [hbnd, hg']) (by omega_using [hbnd, hg']) hB'
  by_cases h : normZq (ofInt (lowBits g (ofInt ((a.toNat:Int)-b.toInt))))<B
  · rw [ite_eq_left h,ite_eq_left (hn.mp h)]
  · rw [ite_eq_right h,ite_eq_right (fun he => h (hn.mpr he))]

end VG.Proof.MlDsa.AArch64.Optimized.Response
