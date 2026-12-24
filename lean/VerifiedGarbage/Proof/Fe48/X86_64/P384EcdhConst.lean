module

public import VerifiedGarbage.Impl.Fe48.X86_64.P384Ecdh
public import VerifiedGarbage.Proof.Fe48.X86_64.P384N
public import VerifiedGarbage.Proof.Fe48.X86_64.FldS
public import VerifiedGarbage.Proof.Fe48.X86_64.Pts
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Sel
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Loop
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

-- separate module: its proofs build in parallel with the odd tables' and the chain's, which `P384EcdhWin` also imports

/-!
# P-384 on x86-64 with AVX512_IFMA: the comb's constants as elements

A place whose words are those of a number `x` (as `setConst` leaves them, `constSteps_ok`) holds, in each lane, the
element of the limbs it reads there (`hdS_words`), within the bounds they meet. With the constants of
`Impl/Fe48/X86_64/P384Ecdh.lean`: the biases (zero, `cLo_bias`, `cHi_bias`), 1 (`cHi_one`), `2^-384` and 1 in the entry's
place (`cLo_ri`, `cLo_one`), and the chain's end's `3 b`, 3 and `2^384` (`cExit_hd`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384Ecdh

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384N
open VG.Impl.Fe48.X86_64.P384Ecdh
open VG.Proof.Mont (word)
open VG.Proof.Fe48.X86_64.P384Sel (numL_congrS)

/-- The `toInt` of word `i` of `x`. -/
def wi (x i : Nat) : Int := (BitVec.ofNat 64 (x >>> (64 * i))).toInt

/-- A lane of a place whose words are `x`'s, from word `i0`, is the element of the limbs it reads. -/
theorem hdS_words {m : Nat} [NeZero m] {s : State} {base : Addr} (hdi : s.gpr .rdi = base) {o n x : Nat}
    (hw : ∀ j < n, word s.mem base (o + 8 * j) = BitVec.ofNat 64 (x >>> (64 * j))) {q k i0 : Nat} (hq : 32 ≤ q)
    (hi0 : 32 * (q - 32) = o + 8 * i0) (hk : k < 4) (hn : i0 + 32 ≤ n) {hi lo : Int} {v : Fin m}
    (hb : ∀ j < 8, -(lo * U) ≤ wi x (i0 + 4 * j + k) ∧ wi x (i0 + 4 * j + k) ≤ hi * U)
    (hv : ofI m (numL (fun j => wi x (i0 + 4 * j + k)) 8) = v) :
    HdS U 0 8 s ⟨q, k, hi, lo⟩ v := by
  have e : ∀ j < 8, pl 0 s (q + j) k = wi x (i0 + 4 * j + k) := fun j hj => by
    rw [pl_slot hdi (by omega), show 32 * (q + j - 32) + 8 * k = o + 8 * (i0 + 4 * j + k) by omega, hw _ (by omega)]
    rfl
  refine ⟨fun j hj => ?_, ?_⟩
  · show _ ≤ pl 0 s (q + j) k ∧ pl 0 s (q + j) k ≤ _
    rw [e j hj]; exact hb j hj
  · show ofI m (numL (fun j => pl 0 s (q + j) k) 8) = v
    rw [numL_congrS e]; exact hv

/-! ## The constants' limbs -/

/-- `cLo`'s words: the bias in every lane of place 52 (word 0 on), lanes 2 and 3 of place 68 (word 64 on). -/
theorem lo_bias : ∀ k < 4, (∀ j < 8, -((-7 : Int) * U) ≤ wi (wordsNum loW 96) (0 + 4 * j + k) ∧
    wi (wordsNum loW 96) (0 + 4 * j + k) ≤ 8 * U) ∧
    ofI Spec.P384.p (numL (fun j => wi (wordsNum loW 96) (0 + 4 * j + k)) 8) = 0 := by decide +kernel

theorem lo_ri : (∀ j < 8, -((0 : Int) * U) ≤ wi (wordsNum loW 96) (64 + 4 * j + 2) ∧
    wi (wordsNum loW 96) (64 + 4 * j + 2) ≤ 1 * U) ∧
    ofI Spec.P384.p (numL (fun j => wi (wordsNum loW 96) (64 + 4 * j + 2)) 8) = Fin.ofNat _ VG.Impl.Fe48.X86_64.P384.rInv := by decide +kernel

theorem lo_one : (∀ j < 8, -((0 : Int) * U) ≤ wi (wordsNum loW 96) (64 + 4 * j + 3) ∧
    wi (wordsNum loW 96) (64 + 4 * j + 3) ≤ 1 * U) ∧
    ofI Spec.P384.p (numL (fun j => wi (wordsNum loW 96) (64 + 4 * j + 3)) 8) = 1 := by decide +kernel

/-- `cHi`'s words: the second bias in every lane of place 142 (word 0 on), 1 in every lane of place 150 (word 32 on). -/
theorem hi_bias : ∀ k < 4, (∀ j < 8, -((-1 : Int) * U) ≤ wi (wordsNum hiW 64) (0 + 4 * j + k) ∧
    wi (wordsNum hiW 64) (0 + 4 * j + k) ≤ 2 * U) ∧
    ofI Spec.P384.p (numL (fun j => wi (wordsNum hiW 64) (0 + 4 * j + k)) 8) = 0 := by decide +kernel

theorem hi_one : ∀ k < 4, (∀ j < 8, -((0 : Int) * U) ≤ wi (wordsNum hiW 64) (32 + 4 * j + k) ∧
    wi (wordsNum hiW 64) (32 + 4 * j + k) ≤ 1 * U) ∧
    ofI Spec.P384.p (numL (fun j => wi (wordsNum hiW 64) (32 + 4 * j + k)) 8) = 1 := by decide +kernel

/-- `cExit`'s words: `3 b`, 3 and `2^384` modulo `p` in lanes 0 to 2. -/
theorem ex_lanes : ∀ k < 3, (∀ j < 8, -((0 : Int) * U) ≤ wi (wordsNum exW 32) (0 + 4 * j + k) ∧
    wi (wordsNum exW 32) (0 + 4 * j + k) ≤ 1 * U) ∧
    ofI Spec.P384.p (numL (fun j => wi (wordsNum exW 32) (0 + 4 * j + k)) 8) =
      [Fin.ofNat _ b3, 3, Fin.ofNat _ rModP].getD k 0 := by decide +kernel

/-! ## The entry: the point's words as limbs -/

section
open VG.Proof.Fe48.X86_64.P384 (l3 l3_lt l3_val w4 split3_ok)
open VG.Proof.Mont (wordsVal)
open VG.Proof.Mont.X86_64 (Scr KeepRegs)
open VG.Proof.Weierstrass (Unch)

/-- The limbs of six words, in lane `l` of place `q`, as an element. -/
theorem hdS_ent {t : State} {base : Addr} (hdi : t.gpr .rdi = base) {q l : Nat} (hq : 32 ≤ q) {m : Mem} {a : Nat}
    (h0 : ∀ i < 4, word t.mem base (32 * (q - 32) + 8 * l + 32 * i) =
      l3 (word m base a) (word m base (a + 8)) (word m base (a + 16)) i)
    (h1 : ∀ i < 4, word t.mem base (32 * (q - 32) + 128 + 8 * l + 32 * i) =
      l3 (word m base (a + 24)) (word m base (a + 32)) (word m base (a + 40)) i) :
    HdS U 0 8 t ⟨q, l, 1, 0⟩ (Fin.ofNat Spec.P384.p (wordsVal m base a 6)) := by
  have ti (x : BitVec 64) (h : x.toNat < 2 ^ 48) : x.toInt = (x.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have e0 (j : Nat) (hj : j < 4) : pl 0 t (q + j) l =
      ((l3 (word m base a) (word m base (a + 8)) (word m base (a + 16)) j).toNat : Int) := by
    rw [pl_slot hdi (by omega), show 32 * (q + j - 32) + 8 * l = 32 * (q - 32) + 8 * l + 32 * j by omega, h0 j hj,
      ti _ (l3_lt _ _ _ _)]
  have e1 (j : Nat) (hj : j < 4) : pl 0 t (q + (4 + j)) l =
      ((l3 (word m base (a + 24)) (word m base (a + 32)) (word m base (a + 40)) j).toNat : Int) := by
    rw [pl_slot hdi (by omega), show 32 * (q + (4 + j) - 32) + 8 * l = 32 * (q - 32) + 128 + 8 * l + 32 * j by omega,
      h1 j hj, ti _ (l3_lt _ _ _ _)]
  have b0 := l3_lt (word m base a) (word m base (a + 8)) (word m base (a + 16))
  have b1 := l3_lt (word m base (a + 24)) (word m base (a + 32)) (word m base (a + 40))
  have hU : (2 : Int) ^ 48 ≤ (U : Int) := by decide
  refine ⟨fun j hj => ?_, ?_⟩
  · show _ ≤ pl 0 t (q + j) l ∧ pl 0 t (q + j) l ≤ _
    by_cases h : j < 4
    · rw [e0 j h]; have := b0 j; dsimp only; omega
    · obtain ⟨i, rfl⟩ : ∃ i, j = 4 + i := ⟨j - 4, by omega⟩
      rw [e1 i (by omega)]; have := b1 i; dsimp only; omega
  · have ev : numL (fun j => pl 0 t (q + j) l) 8 = ((wordsVal m base a 6 : Nat) : Int) := by
      show pl 0 t (q + 0) l + 2 ^ 48 * (pl 0 t (q + 1) l + 2 ^ 48 * (pl 0 t (q + 2) l + 2 ^ 48 * (pl 0 t (q + 3) l +
        2 ^ 48 * (pl 0 t (q + (4 + 0)) l + 2 ^ 48 * (pl 0 t (q + (4 + 1)) l + 2 ^ 48 * (pl 0 t (q + (4 + 2)) l +
        2 ^ 48 * (pl 0 t (q + (4 + 3)) l + 2 ^ 48 * 0))))))) = _
      rw [e0 0 (by decide), e0 1 (by decide), e0 2 (by decide), e0 3 (by decide), e1 0 (by decide), e1 1 (by decide),
        e1 2 (by decide), e1 3 (by decide)]
      have v0 := l3_val (word m base a) (word m base (a + 8)) (word m base (a + 16))
      have v1 := l3_val (word m base (a + 24)) (word m base (a + 32)) (word m base (a + 40))
      simp only [wordsVal, Nat.add_assoc, Nat.reduceAdd]
      clear e0 e1 h0 h1 b0 b1
      omega
    show ofI Spec.P384.p (numL (fun j => pl 0 t (q + j) l) 8) = _
    rw [ev, ofI_natCast]

/-- What `entryP` writes. -/
def eWP : List (Nat × Nat) := w4 1152 ++ w4 1280 ++ w4 1160 ++ w4 1288

/-- The entry: the words of `x` at `a` and `y` at `a + 48` as elements in lanes 0 and 1 of place 68. -/
theorem entryP_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) (hz : 1408 ≤ size) {a b : Nat}
    (ha : a + 48 ≤ size) (ha' : a + 48 ≤ 1152 ∨ 1408 ≤ a) (hb : b + 48 ≤ size) (hb' : b + 48 ≤ 1152 ∨ 1408 ≤ b) :
    WP isa (.block (entryP a b)) s fun t => (HdS U 0 8 t ⟨68, 0, 1, 0⟩ (Fin.ofNat Spec.P384.p (wordsVal s.mem base a 6)) ∧
      HdS U 0 8 t ⟨68, 1, 1, 0⟩ (Fin.ofNat Spec.P384.p (wordsVal s.mem base b 6)) ∧ Unch base eWP s.mem t.mem) ∧
      KeepRegs [.rax, .rcx, .rdx, .r8, .r9] s t := by
  have hn := hs.nowrap
  refine wpk _ ?_ rfl
  have sp {t : State} (ht : Scr t base size) (h9 : t.gpr .r9 = BitVec.ofNat 64 (2 ^ 48 - 1)) (b o : Nat) (hb : b + 24 ≤ size)
      (ho : o + 104 ≤ size) := WP.mono (wpk [.rax, .rcx, .rdx, .r8] (split3_ok ht hb ho h9) rfl) fun u ⟨⟨h, hu, h9⟩, k⟩ =>
        show (∀ i < 4, word u.mem base (o + 32 * i) = l3 (word t.mem base b) (word t.mem base (b + 8)) (word t.mem base (b + 16)) i) ∧
          Unch base (w4 o) t.mem u.mem ∧ u.gpr .r9 = BitVec.ofNat 64 (2 ^ 48 - 1) ∧ Scr u base size from
        ⟨h, hu, h9, ht.of_keepRegs k (by decide)⟩
  have kw {m m' : Mem} {W : List (Nat × Nat)} (h : Unch base W m m') (hW : ∀ w ∈ W, 1152 ≤ w.1 ∧ w.1 + w.2 ≤ 1408)
      (d : Nat) (hd : d + 8 ≤ size ∧ (d + 8 ≤ 1152 ∨ 1408 ≤ d)) :
      word m' base d = word m base d := h.word (fun w hw => by have := hW w hw; omega) (by omega)
  have kl {m m' : Mem} {o : Nat} (h : Unch base (w4 o) m m') (d : Nat) (hd : d + 8 ≤ size)
      (hW : ∀ w ∈ w4 o, d + 8 ≤ w.1 ∨ w.1 + w.2 ≤ d) : word m' base d = word m base d := h.word hW (by omega)
  have e0 : entryP a b = [.mov .r9 (.imm (-1)), .shift .shr .r9 16] ++ (VG.Impl.Fe48.X86_64.P384.split3 a 1152 ++
      (VG.Impl.Fe48.X86_64.P384.split3 (a + 24) 1280 ++ (VG.Impl.Fe48.X86_64.P384.split3 b 1160 ++ VG.Impl.Fe48.X86_64.P384.split3 (b + 24) 1288))) := by
    simp only [entryP, List.append_assoc]
  rw [e0, WP.block_append_iff]
  have hd : WP isa (.block [.mov .r9 (.imm (-1)), .shift .shr .r9 16]) s fun t =>
      (t.gpr .r9 = BitVec.ofNat 64 (2 ^ 48 - 1) ∧ t.mem = s.mem) ∧ KeepRegs [.r9] s t := by
    refine wpk _ ?_ rfl
    xrun []
  refine WP.mono hd fun t₀ ⟨⟨h9, hm⟩, k₀⟩ => ?_
  have h0 := hs.of_keepRegs k₀ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (sp h0 h9 a 1152 (by omega) (by omega)) fun t₁ ⟨l1, u1, h9, h1⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (sp h1 h9 (a + 24) 1280 (by omega) (by omega)) fun t₂ ⟨l2, u2, h9, h2⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (sp h2 h9 b 1160 (by omega) (by omega)) fun t₃ ⟨l3, u3, h9, h3⟩ => ?_
  refine WP.mono (sp h3 h9 (b + 24) 1288 (by omega) (by omega)) fun t₄ ⟨l4, u4, h9, h4⟩ => ?_
  have U1 := u1; have U2 := u1.trans u2; have U3 := U2.trans u3
  rw [hm] at U1 U2 U3 l1
  refine ⟨hdS_ent h4.rdi (q := 68) (l := 0) (by decide) (fun i hi => ?_) (fun i hi => ?_),
    hdS_ent h4.rdi (q := 68) (l := 1) (by decide) (fun i hi => ?_) (fun i hi => ?_), ?_⟩
  · rw [kl u4 _ (by omega) (by simp [w4]; omega), kl u3 _ (by omega) (by simp [w4]; omega),
      kl u2 _ (by omega) (by simp [w4]; omega)]
    exact l1 i hi
  · rw [kl u4 _ (by omega) (by simp [w4]; omega), kl u3 _ (by omega) (by simp [w4]; omega),
      show 32 * (68 - 32) + 128 + 8 * 0 + 32 * i = 1280 + 32 * i by omega, l2 i hi,
      kw U1 (by simp [w4]) _ (by omega), kw U1 (by simp [w4]) _ (by omega), kw U1 (by simp [w4]) _ (by omega)]
  · rw [kl u4 _ (by omega) (by simp [w4]; omega), show 32 * (68 - 32) + 8 * 1 + 32 * i = 1160 + 32 * i by omega, l3 i hi,
      kw U2 (by simp [w4]) _ (by omega), kw U2 (by simp [w4]) _ (by omega), kw U2 (by simp [w4]) _ (by omega)]
  · rw [show 32 * (68 - 32) + 128 + 8 * 1 + 32 * i = 1288 + 32 * i by omega, l4 i hi,
      kw U3 (by simp [w4]) _ (by omega), kw U3 (by simp [w4]) _ (by omega), kw U3 (by simp [w4]) _ (by omega)]
  · exact (U3.trans u4).mono (by simp [eWP, w4])

end

end VG.Proof.Fe48.X86_64.P384Ecdh
