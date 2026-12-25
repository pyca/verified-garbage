module

-- separate module: no target's, for every target whose signing multiplies by windows
public import VerifiedGarbage.Proof.MlDsa.SmallContract
public import VerifiedGarbage.Proof.MlDsa.Arith.Negacyclic
import VerifiedGarbage.Proof.MlDsa.Arith.Mem
import VerifiedGarbage.Proof.MlDsa.Pack.Coeffs
import VerifiedGarbage.Proof.MlDsa.KeyGen.Poly
import VerifiedGarbage.Proof.MlDsa.Verify.Norm
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# ML-DSA: products by a challenge, as sums of windows

A challenge `c` has coefficients 0, 1 and -1, `τ` of them not 0 (`Chal`,
`sampleInBall_chal`), so the windows of `winOffs` add up to `c · s`
(`add_windows`, `sub_windows`).
-/

@[expose] public section

namespace VG.Proof.MlDsa

open VG VG.Spec VG.Spec.MlDsa
open VG.Proof.MlDsa.Arith
open VG.Spec.Sha3 (bytesAt)

/-! ## Challenges -/

/-- The `i` below `n` with `f i`. -/
def cnt (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => cnt f n + (f n).toNat

theorem cnt_congr {f g : Nat → Bool} : ∀ {n}, (∀ k < n, f k = g k) → cnt f n = cnt g n
  | 0, _ => rfl
  | n + 1, h => by rw [cnt, cnt, cnt_congr fun k hk => h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)]

theorem cnt_false : ∀ n, cnt (fun _ => false) n = 0
  | 0 => rfl
  | n + 1 => by rw [cnt, cnt_false n]; rfl

theorem cnt_upd (f : Nat → Bool) (v : Bool) {k : Nat} : ∀ {n}, k < n →
    cnt (fun i => if i = k then v else f i) n + (f k).toNat = cnt f n + v.toNat
  | n + 1, h => by
    rw [cnt, cnt]
    by_cases e : k = n
    · subst e
      rw [cnt_congr (g := f) fun i hi => ite_eq_right (Nat.ne_of_lt hi), ite_eq_left rfl]; omega_using []
    · have := cnt_upd f v (k := k) (n := n) (by omega_using [h, e])
      rw [ite_eq_right (Ne.symm e)]; omega_using [this]

theorem winOffs_length (c : Nat → Nat) : ∀ n, (winOffs c n).length = cnt (fun i => c i != 0) n
  | 0 => rfl
  | n + 1 => by
    rw [winOffs, cnt, List.length_append, winOffs_length c n]
    by_cases h : c n = 0
    · simp [h]
    · simp only [h, ↓reduceIte, List.length_singleton, bne_iff_ne.mpr h, Bool.toNat_true]

theorem winOffs_congr {c c' : Nat → Nat} : ∀ {n}, (∀ i < n, c i = c' i) → winOffs c n = winOffs c' n
  | 0, _ => rfl
  | n + 1, h => by rw [winOffs, winOffs, winOffs_congr fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

/-- The coefficients of a challenge in `R_q`, as numbers. -/
abbrev chal (c : IPoly) (i : Nat) : Nat := ((toRq c)[i]!).val

/-- `c` is a challenge with `τ` coefficients that are not 0. -/
structure Chal (τ : Nat) (c : IPoly) : Prop where
  co : ∀ i < 256, c[i]! = 0 ∨ c[i]! = 1 ∨ c[i]! = -1
  wt : cnt (fun i => c[i]! != 0) 256 = τ

private theorem Array_set!_get {c : IPoly} {i k : Nat} {v : Int} (hk : k < 256) : (c.set! i v)[k]! = if k = i then v else c[k]! := by
  rw [getElem!_pos _ k hk, getElem!_pos _ k hk, Vector.getElem_set!]
  by_cases h : i = k
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem ballLoop_chal {τ : Nat} (hτ : τ ≤ 256) (h : Array Bool) : ∀ (out : List Byte) (c : IPoly) (i : Nat) (x : IPoly), 256 ≤ i + τ → i ≤ 256 →
    Chal (i + τ - 256) c → (∀ k < 256, i ≤ k → c[k]! = 0) → ballLoop τ h c i out = some x → Chal τ x
  | [], c, i, x, _, hi', hc, _, e => by
    rw [ballLoop.eq_1] at e
    split at e
    · rename_i hi
      have hi : i = 256 := Nat.le_antisymm hi' hi
      subst hi
      cases e
      rwa [Nat.add_sub_cancel_left] at hc
    · cases e
  | j :: out, c, i, x, hi0, hi', hc, hz, e => by
    rw [ballLoop.eq_2] at e
    split at e
    · rename_i hi
      have hi : i = 256 := Nat.le_antisymm hi' hi
      subst hi
      cases e
      rwa [Nat.add_sub_cancel_left] at hc
    rename_i hi
    have hi : i < 256 := Nat.lt_of_not_le hi
    split at e
    · exact ballLoop_chal hτ h out c i x hi0 hi' hc hz e
    rename_i hj
    have hj : j.toNat ≤ i := Nat.le_of_not_lt hj
    generalize j.toNat = j at e hj
    have hv : (if h.getD (i + τ - 256) false then (-1 : Int) else 1) = 1 ∨ (if h.getD (i + τ - 256) false then (-1 : Int) else 1) = -1 := by
      split
      · exact .inr rfl
      · exact .inl rfl
    generalize (if h.getD (i + τ - 256) false then (-1 : Int) else 1) = v at e hv
    have hg : ∀ k < 256, ((c.set! i c[j]!).set! j v)[k]! = if k = j then v else if k = i then c[j]! else c[k]! := fun k hk => by
      rw [Array_set!_get hk, Array_set!_get hk]
    refine ballLoop_chal hτ h out _ (i + 1) x (Nat.le_trans hi0 (by omega_using [])) hi ⟨fun k hk => ?_, ?_⟩ (fun k hk hk' => ?_) e
    · rw [hg k hk]
      split
      · exact .inr hv
      · split
        · exact hc.co j (by omega_using [hi, hj])
        · exact hc.co k hk
    · have h1 := cnt_upd (fun k => c[k]! != 0) (c[j]! != 0) hi
      have h2 := cnt_upd (fun k => if k = i then c[j]! != 0 else c[k]! != 0) true (k := j) (n := 256) (by omega_using [hi, hj])
      have h3 : cnt (fun k => ((c.set! i c[j]!).set! j v)[k]! != 0) 256
          = cnt (fun k => if k = j then true else if k = i then c[j]! != 0 else c[k]! != 0) 256 := cnt_congr fun k hk => by
        rw [hg k hk]
        split
        · rcases hv with rfl | rfl <;> rfl
        · split <;> rfl
      have h4 : (if j = i then c[j]! != 0 else c[j]! != 0) = (c[j]! != 0) := ite_self _
      have h5 : (c[i]! != 0) = false := by rw [hz i hi (Nat.le_refl _)]; rfl
      simp only [h4] at h2
      rw [h3]
      simp only [h5, Bool.toNat_false, Bool.toNat_true] at h1 h2
      have := hc.wt
      omega_using [this, h1, h2, hi0, hi]
    · rw [hg k hk, ite_eq_right (by omega_using [hk', hj]), ite_eq_right (by omega_using [hk'])]
      exact hz k hk (Nat.le_of_succ_le hk')

theorem sampleInBall_chal {τ b : Nat} (hτ : τ ≤ 256) {ρ : List Byte} {c : IPoly} (h : sampleInBall τ b ρ = some c) : Chal τ c := by
  unfold sampleInBall at h
  dsimp only at h
  split at h
  · cases h
  · have hz : ∀ i < 256, (Vector.replicate 256 (0 : Int))[i]! = 0 := fun i hi => by
      rw [getElem!_pos (Vector.replicate 256 (0 : Int)) i hi, Vector.getElem_replicate]
    refine ballLoop_chal hτ _ _ _ _ _ (by omega_using [hτ]) (by omega_using []) ⟨fun i hi => .inl (hz i hi), ?_⟩ (fun k hk _ => hz k hk) h
    rw [cnt_congr (g := fun _ => false) fun k hk => by rw [hz k hk]; rfl]
    have : 256 - τ + τ - 256 = 0 := by omega_using [hτ]
    rw [this, cnt_false]

/-! ## Windows -/

/-- The offsets of the windows of the challenge `c` are at `w`. -/
def WinAt (m : Mem) (w : Addr) (c : IPoly) : Prop :=
  ∀ k < (winOffs (chal c) 256).length, (coeffAt m w k).toNat = (winOffs (chal c) 256).getD k 0

/-- The windows of the values `V` are of `s`, plus `b`. -/
def WinFn (V : Nat → Nat) (b : Nat) (s : Nat → Zq) : Prop :=
  ∀ i < 768, ofNat (V i) = ofNat b + if i / 256 % 2 = 0 then -s (i % 256) else s (i % 256)

/-- The windows of the bytes at `e` are of `s`, plus `b`. -/
abbrev WinOf (m : Mem) (e : Addr) (b : Nat) (s : Nat → Zq) : Prop := WinFn (fun i => (m (e + BitVec.ofNat 64 i)).toNat) b s

theorem ofNat_add (a b : Nat) : ofNat (a + b) = ofNat a + ofNat b := Fin.ext (by
  rw [val_ofNat, val_add', val_ofNat, val_ofNat, ← Nat.add_mod])

theorem winOffs_le (c : Nat → Nat) : ∀ n ≤ 256, ∀ x ∈ winOffs c n, x ≤ 512
  | 0, _, x, h => by cases h
  | n + 1, hn, x, h => by
    rw [winOffs, List.mem_append] at h
    rcases h with h | h
    · exact winOffs_le c n (Nat.le_of_succ_le hn) x h
    · split at h
      · cases h
      · rw [List.mem_singleton] at h
        subst h
        split <;> omega_using []

theorem win_rot {V : Nat → Nat} {b : Nat} {s : Nat → Zq} (h : WinFn V b s) {i j : Nat} (hi : i < 256) (hj : j < 256) :
    ofNat (V (256 - i + j)) = ofNat b + rot s i j ∧ ofNat (V (512 - i + j)) = ofNat b - rot s i j := by
  unfold rot
  constructor
  · rw [h _ (by omega_using [hi, hj])]
    by_cases hij : i ≤ j
    · rw [ite_eq_left hij, ite_eq_right (by omega_using [hi, hj, hij]), show (256 - i + j) % 256 = j - i by omega_using [hi, hj, hij]]
    · rw [ite_eq_right hij, ite_eq_left (by omega_using [hi, hj, hij]), show (256 - i + j) % 256 = 256 + j - i by omega_using [hi, hj, hij]]
  · rw [h _ (by omega_using [hi, hj])]
    by_cases hij : i ≤ j
    · rw [ite_eq_left hij, ite_eq_left (by omega_using [hi, hj, hij]), show (512 - i + j) % 256 = j - i by omega_using [hi, hj, hij]]
      grind
    · rw [ite_eq_right hij, ite_eq_right (by omega_using [hi, hj, hij]), show (512 - i + j) % 256 = 256 + j - i by omega_using [hi, hj, hij]]
      grind

/-- The windows of the first `n` coefficients. -/
theorem windows_sum {V : Nat → Nat} {b : Nat} {s : Nat → Zq} (h : WinFn V b s) (C : Nat → Zq)
    (hC : ∀ i < 256, C i = 0 ∨ C i = 1 ∨ C i = -1) {j : Nat} (hj : j < 256) : ∀ n ≤ 256,
    ofNat (sumNat (fun k => V ((winOffs (fun i => (C i).val) n).getD k 0 + j)) (winOffs (fun i => (C i).val) n).length) =
      ofNat (b * (winOffs (fun i => (C i).val) n).length) + sumN (fun i => C i * rot s i j) n
  | 0, _ => by
    rw [winOffs, List.length_nil, sumNat, sumN, Nat.mul_zero]
    grind
  | n + 1, hn => by
    have ih := windows_sum h C hC hj n (Nat.le_of_succ_le hn)
    obtain ⟨hp, hm⟩ := win_rot h (i := n) hn hj
    rw [winOffs, sumN]
    generalize winOffs (fun i => (C i).val) n = l at ih ⊢
    have key : ∀ x, ofNat (sumNat (fun k => V ((l ++ [x]).getD k 0 + j)) (l ++ [x]).length) =
        ofNat (b * l.length) + sumN (fun i => C i * rot s i j) n + ofNat (V (x + j)) := fun x => by
      rw [List.length_append, List.length_singleton, sumNat, ofNat_add, ← ih,
        sumNat_congr (h := fun k => V (l.getD k 0 + j)) fun k hk => by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    have len : ∀ x, ofNat (b * (l ++ [x]).length) = ofNat (b * l.length) + ofNat b := fun x => by
      rw [List.length_append, List.length_singleton, Nat.mul_succ, ofNat_add]
    rcases hC n hn with h0 | h0 | h0
    · simp only [h0]
      rw [ite_eq_left (by rfl), List.append_nil, ih]
      grind
    · simp only [h0]
      rw [ite_eq_right (by decide), ite_eq_left (by rfl), Nat.add_zero, key, len, hp]
      grind
    · simp only [h0]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), show 256 - n + 256 = 512 - n by omega_using [hn], key, len, hm]
      grind

theorem toRq_get (c : IPoly) {i : Nat} (hi : i < 256) : (toRq c)[i]! = ofInt c[i]! := by
  rw [getElem!_pos (toRq c) i hi, getElem!_pos c i hi]
  exact Vector.getElem_map ..

theorem Chal.len {τ : Nat} {c : IPoly} (h : Chal τ c) : (winOffs (chal c) 256).length = τ := by
  rw [winOffs_length, ← h.wt]
  refine cnt_congr fun i hi => ?_
  unfold chal
  rw [toRq_get c hi]
  rcases h.co i hi with e | e | e <;> rw [e] <;> rfl

theorem ofNat_int {N b : Nat} {v : Int} (h : (N : Int) = b + v) : ofNat N = ofNat b + ofInt v := Fin.ext (by
  have := KeyGen.ofInt_val v
  rw [val_add', val_ofNat, val_ofNat]
  generalize (ofInt v).val = x at this ⊢
  rw [q_eq]
  omega_using [h, this])

theorem ofInt_neg (v : Int) : ofInt (-v) = -ofInt v := Fin.ext (by
  have h := KeyGen.ofInt_val v
  have h' := KeyGen.ofInt_val (-v)
  rw [val_neg]
  generalize (ofInt v).val = x at h ⊢
  generalize (ofInt (-v)).val = y at h' ⊢
  rw [q_eq]
  omega_using [h, h'])

/-- The table of `v` holds the windows of `v`. -/
theorem TableOf.win {m : Mem} {e : Addr} {b : Nat} {v : IPoly} (h : TableOf 1024 m e b fun i => v[i]!) :
    WinOf m e b ((toRq v)[·]!) := fun i hi => by
  have := ofNat_int (h i (Nat.lt_trans hi (by decide)))
  rw [this]
  simp only [toRq_get v (Nat.mod_lt i (by decide : 256 > 0))]
  split
  · rw [ofInt_neg]
  · rfl

/-- From the second window on, it holds those of `-v`. -/
theorem TableOf.win256 {m : Mem} {e : Addr} {b : Nat} {v : IPoly} (h : TableOf 1024 m e b fun i => v[i]!) :
    WinOf m (e + 256) b (fun i => -(toRq v)[i]!) := fun i hi => by
  have := ofNat_int (h (256 + i) (by omega_using [hi]))
  dsimp only
  rw [show e + 256 + BitVec.ofNat 64 i = e + BitVec.ofNat 64 (256 + i) by rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl, this]
  simp only [toRq_get v (Nat.mod_lt i (by decide : 256 > 0)), Nat.add_mod_left]
  by_cases h2 : i / 256 % 2 = 0
  · rw [ite_eq_left h2, ite_eq_right (by omega_using [h2])]
    grind
  · rw [ite_eq_right h2, ite_eq_left (by omega_using [h2]), ofInt_neg]

theorem mulR_neg (c s : Nat → Zq) (j : Nat) : mulR c (fun i => -s i) j = -mulR c s j := by
  have : mulR c (fun i => -s i) j = -1 * mulR c s j := by
    unfold mulR
    rw [← sumN_mul]
    refine sumN_congr fun i _ => ?_
    unfold rot
    split <;> grind
  grind

/-- The sum of a challenge's windows, in `R_q`. -/
theorem winFn_get {m : Mem} {w : Addr} {V : Nat → Nat} {τ b : Nat} {c : IPoly} {s : Nat → Zq} (hc : Chal τ c) (hw : WinAt m w c)
    (hs : WinFn V b s) {j : Nat} (hj : j < 256) : ofNat (sumNat (fun k => V ((coeffAt m w k).toNat + j)) τ) = ofNat (b * τ) + mulR ((toRq c)[·]!) s j := by
  have h := windows_sum hs (fun i => (toRq c)[i]!) (fun i hi => by
    rw [toRq_get c hi]
    rcases hc.co i hi with e | e | e <;> rw [e]
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)) hj 256 (Nat.le_refl _)
  have e : sumNat (fun k => V ((coeffAt m w k).toNat + j)) τ =
      sumNat (fun k => V ((winOffs (chal c) 256).getD k 0 + j)) (winOffs (chal c) 256).length := by
    rw [hc.len]
    exact sumNat_congr fun k hk => by rw [hw k (by rw [hc.len]; exact hk)]
  rwa [show winOffs (fun i => ((toRq c)[i]!).val) 256 = winOffs (chal c) 256 from rfl, ← e, hc.len] at h

/-- The sum of a challenge's windows of bytes, in `R_q`. -/
theorem winSum_get {m : Mem} {w e : Addr} {τ b : Nat} {c : IPoly} {s : Nat → Zq} (hc : Chal τ c) (hw : WinAt m w c)
    (hs : WinOf m e b s) {j : Nat} (hj : j < 256) : ofNat (winSum m w e τ j) = ofNat (b * τ) + mulR ((toRq c)[·]!) s j :=
  winFn_get hc hw hs hj

/-- What adding the values' windows writes, in `R_q`. -/
theorem winFn_add {m m' : Mem} {f w : Addr} {V : Nat → Nat} {τ b : Nat} {c : IPoly} {s : Nat → Zq} (hc : Chal τ c) (hw : WinAt m w c)
    (hs : WinFn V b s) (hb : b * τ ≤ q)
    (hp : ∀ j < 256, (coeffAt m' f j).toNat =
      ((coeffAt m f j).toNat + sumNat (fun k => V ((coeffAt m w k).toNat + j)) τ + q - b * τ) % q) :
    Reduced m' f ∧ ∀ j < 256, (polyAt m' f)[j]! = (polyAt m f)[j]! + mulR ((toRq c)[·]!) s j := by
  refine ⟨fun j hj => by rw [hp j hj]; exact Nat.mod_lt _ (by decide), fun j hj => ?_⟩
  have h := winFn_get hc hw hs hj
  rw [polyAt_get m' f hj, polyAt_get m f hj, hp j hj]
  generalize mulR _ s j = M at h ⊢
  generalize sumNat (fun k => V ((coeffAt m w k).toNat + j)) τ = S at h ⊢
  generalize (coeffAt m f j).toNat = x
  have h1 : ofNat (b * τ) + M + ofNat (x + S + q - b * τ) = ofNat (b * τ) + (ofNat x + M) + M := by
    have : ofNat (b * τ) + ofNat (x + S + q - b * τ) = ofNat x + ofNat S + ofNat q := by
      rw [← ofNat_add, ← ofNat_add, ← ofNat_add]
      exact congrArg ofNat (by omega_using [hb])
    have q0 : ofNat q = 0 := rfl
    grind
  have h2 : ofNat ((x + S + q - b * τ) % q) = ofNat (x + S + q - b * τ) := Fin.ext (Nat.mod_mod _ _)
  refine Eq.trans (b := ofNat ((x + S + q - b * τ) % q)) rfl (Eq.trans ?_ (show ofNat x + M = _ from rfl))
  grind

/-- What `vg_mldsa_add_windows` writes, in `R_q`. -/
theorem addWindows_get {m m' : Mem} {f w e : Addr} {τ b : Nat} {c : IPoly} {s : Nat → Zq} (hc : Chal τ c) (hw : WinAt m w c)
    (hs : WinOf m e b s) (hb : b * τ ≤ q)
    (hp : ∀ j < 256, (coeffAt m' f j).toNat = ((coeffAt m f j).toNat + winSum m w e τ j + q - b * τ) % q) :
    Reduced m' f ∧ ∀ j < 256, (polyAt m' f)[j]! = (polyAt m f)[j]! + mulR ((toRq c)[·]!) s j :=
  winFn_add hc hw hs hb hp

/-- Adding the windows of the table of `v` adds `c · v`. -/
theorem add_windows {m m' : Mem} {f w e : Addr} {τ b : Nat} {c v : IPoly} {F : Poly} (hc : Chal τ c) (hw : WinAt m w c)
    (hs : TableOf 1024 m e b fun i => v[i]!) (hb : b * τ ≤ q) (hF : PolyIs m f F)
    (hp : ∀ j < 256, (coeffAt m' f j).toNat = ((coeffAt m f j).toNat + winSum m w e τ j + q - b * τ) % q) :
    PolyIs m' f (add F (nttInv (multiplyNTT (ntt (toRq c)) (ntt (toRq v))))) := by
  obtain ⟨r, h⟩ := addWindows_get hc hw hs.win hb hp
  refine ⟨r, ext_getElem! fun j hj => ?_⟩
  rw [h j hj, hF.2, add_get _ _ hj, inv_mul _ _ hj]

/-- Adding those of the table from its second window on subtracts it. -/
theorem sub_windows {m m' : Mem} {f w e : Addr} {τ b : Nat} {c v : IPoly} {F : Poly} (hc : Chal τ c) (hw : WinAt m w c)
    (hs : TableOf 1024 m e b fun i => v[i]!) (hb : b * τ ≤ q) (hF : PolyIs m f F)
    (hp : ∀ j < 256, (coeffAt m' f j).toNat = ((coeffAt m f j).toNat + winSum m w (e + 256) τ j + q - b * τ) % q) :
    PolyIs m' f (sub F (nttInv (multiplyNTT (ntt (toRq c)) (ntt (toRq v))))) := by
  obtain ⟨r, h⟩ := addWindows_get hc hw hs.win256 hb hp
  refine ⟨r, ext_getElem! fun j hj => ?_⟩
  rw [h j hj, hF.2, sub_get _ _ hj, inv_mul _ _ hj, mulR_neg]
  grind

/-- The bytes of the table of a polynomial that `BitUnpack` gives. -/
theorem TableOf.le {m : Mem} {e : Addr} {η : Nat} {l : List Byte} (hη : η = 2 ∨ η = 4)
    (h : TableOf 1024 m e (tabB η) fun i => (bitUnpack l η η)[i]!) {i : Nat} (hi : i < 1024) :
    (m (e + BitVec.ofNat 64 i)).toNat ≤ 2 * tabB η := by
  have h := h i hi
  have hb := Verify.bitUnpack_bounds l η η (Nat.mod_lt i (by decide : n > 0))
  rw [← getElem!_pos] at hb
  change _ < (bitUnpack l η η)[i % 256]! ∧ (bitUnpack l η η)[i % 256]! ≤ _ at hb
  have e : (η : Int) - 2 ^ bitlen (η + η) = -(tabB η : Int) - 1 ∧ η ≤ tabB η := by rcases hη with rfl | rfl <;> decide
  rw [e.1] at hb
  have := e.2
  dsimp only at h
  split at h <;> omega_using [h, hb, this]

/-- The windows of a table and a challenge. -/
theorem winsPre {m : Mem} {w e : Addr} {τ η group : Nat} {c : IPoly} {l : List Byte} (hη : η = 2 ∨ η = 4)
    (hc : Chal τ c) (hw : WinAt m w c) (hs : TableOf 1024 m e (tabB η) fun i => (bitUnpack l η η)[i]!)
    (hg : 0 < τ ∧ τ ≤ 61 ∧ 0 < group ∧ tabB η * τ ≤ 4096 ∧ group * (2 * tabB η) ≤ 255 ∧ τ * (2 * tabB η) ≤ 4096) :
    WinsPre m w e τ group (tabB η * τ) ∧ WinsPre m w (e + 256) τ group (tabB η * τ) := by
  have off : ∀ i < τ, (coeffAt m w i).toNat ≤ 512 := fun i hi => by
    rw [← hc.len] at hi
    rw [hw i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact winOffs_le _ 256 (Nat.le_refl _) _ (List.getElem_mem hi)
  refine ⟨⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, off, _, hg.2.2.2.2.1, hg.2.2.2.2.2, fun i hi => hs.le hη (Nat.lt_trans hi (by decide))⟩,
    ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, off, _, hg.2.2.2.2.1, hg.2.2.2.2.2, fun i hi => ?_⟩⟩
  rw [show e + 256 + BitVec.ofNat 64 i = e + BitVec.ofNat 64 (256 + i) by rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl]
  exact hs.le hη (by omega_using [hi])

/-- `vg_mldsa_add_windows`'s preconditions, of a table and a challenge. -/
theorem windowsPre {m : Mem} {f w e : Addr} {τ η group : Nat} {c : IPoly} {l : List Byte} (hη : η = 2 ∨ η = 4)
    (hf : Reduced m f) (hc : Chal τ c) (hw : WinAt m w c) (hs : TableOf 1024 m e (tabB η) fun i => (bitUnpack l η η)[i]!)
    (hg : 0 < τ ∧ τ ≤ 61 ∧ 0 < group ∧ tabB η * τ ≤ 4096 ∧ group * (2 * tabB η) ≤ 255 ∧ τ * (2 * tabB η) ≤ 4096) :
    WindowsPre m f w e τ group (tabB η * τ) ∧ WindowsPre m f w (e + 256) τ group (tabB η * τ) := by
  have := winsPre hη hc hw hs hg
  exact ⟨⟨this.1, hf⟩, ⟨this.2, hf⟩⟩

/-- A challenge in memory. -/
theorem Chal.at {m : Mem} {p : Addr} {τ : Nat} {c : IPoly} (hc : Chal τ c) (hτ : τ ≤ 60) (h : PolyIs m p (toRq c)) : ChalAt m p := by
  have e : ∀ i < 256, (coeffAt m p i).toNat = chal c i := fun i hi => polyIs_toNat h hi
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [e i hi]
    unfold chal
    rw [toRq_get c hi]
    rcases hc.co i hi with e | e | e <;> rw [e]
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · rw [winOffs_congr e, hc.len]; exact hτ

/-- What `vg_mldsa_windows` writes. -/
theorem winAt_of {m m' : Mem} {p w : Addr} {c : IPoly} (h : PolyIs m p (toRq c))
    (hp : ∀ k < (winOffs (fun i => (coeffAt m p i).toNat) 256).length,
      (coeffAt m' w k).toNat = (winOffs (fun i => (coeffAt m p i).toNat) 256).getD k 0) : WinAt m' w c := by
  rw [winOffs_congr fun i hi => polyIs_toNat h hi] at hp
  exact hp

/-! ## Memory whose bytes are the same -/

theorem TableOf.congr {m m' : Mem} {e : Addr} {k b : Nat} {s : Nat → Int}
    (h : ∀ i < k, m' (e + BitVec.ofNat 64 i) = m (e + BitVec.ofNat 64 i)) (hs : TableOf k m e b s) : TableOf k m' e b s :=
  fun i hi => by rw [h i hi]; exact hs i hi

theorem WinAt.congr {m m' : Mem} {w : Addr} {τ : Nat} {c : IPoly} (hc : Chal τ c) (hτ : τ ≤ 61)
    (h : ∀ i < 244, m' (w + BitVec.ofNat 64 i) = m (w + BitVec.ofNat 64 i)) (hw : WinAt m w c) : WinAt m' w c :=
  fun k hk => by
    have hk' := hk
    rw [hc.len] at hk'
    have e : coeffAt m' w k = coeffAt m w k := Mem.readW_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h _ (by omega_using [hi, hk', hτ])
    rw [e]; exact hw k hk

/-- The offsets of a challenge's windows are the same bytes in every memory. -/
theorem WinAt.bytes {m m' : Mem} {w : Addr} {τ : Nat} {c : IPoly} (hc : Chal τ c) (hτ : τ ≤ 61) (h : WinAt m w c)
    (h' : WinAt m' w c) : bytesAt m w (4 * τ) = bytesAt m' w (4 * τ) := by
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  refine Pack.bytes_of_words (N := τ) (List.map_congr_left fun k hk => ?_)
    (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi, hτ]))
  rw [List.mem_range, ← hc.len] at hk
  rw [h k hk, h' k hk]

/-- A polynomial is the same bytes in every memory. -/
theorem polyIs_bytes {m m' : Mem} {p : Addr} {f : Poly} (h : PolyIs m p f) (h' : PolyIs m' p f) :
    bytesAt m p 1024 = bytesAt m' p 1024 := by
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  refine Pack.bytes_of_words (N := 256) (List.map_congr_left fun k hk => ?_)
    (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi]))
  rw [List.mem_range] at hk
  rw [polyIs_toNat h hk, polyIs_toNat h' hk]

end VG.Proof.MlDsa
