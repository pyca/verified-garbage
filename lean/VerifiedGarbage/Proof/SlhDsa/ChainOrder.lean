module

/-!
# SLH-DSA: the WOTS⁺ chains in the order of their digits

The chains `c < len` in the order of their digits `dg c`, those of digit 0
first, each digit's in order (`sortedBelow len dg 16`), which holds every
chain once (`sorted_perm`), and the table after the chains below `c` of
digit `d` (`lst`). The verification code of each target builds this table
so that the four chains a group of lanes computes have digits close
together, and its steps, from the least of them, are few.
-/

@[expose] public section

namespace VG.Proof.SlhDsa

/-- The chains `c < len` whose digit `dg c` is `d`, in order. -/
def chainsOf (len : Nat) (dg : Nat → Nat) (d : Nat) : List Nat := (List.range len).filter fun c => dg c = d

/-- The chains whose digit is below `d`, in the order of their digits. -/
def sortedBelow (len : Nat) (dg : Nat → Nat) (d : Nat) : List Nat := (List.range d).flatMap (chainsOf len dg)

theorem sortedBelow_succ (len : Nat) (dg : Nat → Nat) (d : Nat) :
    sortedBelow len dg (d + 1) = sortedBelow len dg d ++ chainsOf len dg d := by
  simp [sortedBelow, List.range_succ, List.flatMap_append]

theorem sortedBelow_perm (len : Nat) (dg : Nat → Nat) : ∀ d,
    (sortedBelow len dg d ++ (List.range len).filter fun c => d ≤ dg c).Perm (List.range len)
  | 0 => by
    simp only [sortedBelow, List.range_zero, List.flatMap_nil, List.nil_append, Nat.zero_le, decide_true]
    rw [List.filter_eq_self.mpr fun _ _ => rfl]
  | d + 1 => by
    refine List.Perm.trans ?_ (sortedBelow_perm len dg d)
    rw [sortedBelow_succ, List.append_assoc]
    refine List.Perm.append_left _ ?_
    have h := List.filter_append_perm (fun c => decide (dg c = d)) ((List.range len).filter fun c => d ≤ dg c)
    refine List.Perm.trans ?_ h
    rw [chainsOf, List.filter_filter, List.filter_filter]
    have e1 : ((List.range len).filter fun c => decide (dg c = d)) =
        (List.range len).filter fun c => decide (dg c = d) && decide (d ≤ dg c) :=
      List.filter_congr fun c _ => by by_cases h : dg c = d <;> simp [h]
    have e2 : ((List.range len).filter fun c => decide (d + 1 ≤ dg c)) =
        (List.range len).filter fun c => !decide (dg c = d) && decide (d ≤ dg c) :=
      List.filter_congr fun c _ => by by_cases h : dg c = d <;> simp [h] <;> omega
    rw [e1, e2]

/-- With every digit at most 15, the order holds every chain once. -/
theorem sorted_perm {len : Nat} {dg : Nat → Nat} (hD : ∀ c < len, dg c ≤ 15) :
    (sortedBelow len dg 16).Perm (List.range len) := by
  have h := sortedBelow_perm len dg 16
  have e : ((List.range len).filter fun c => 16 ≤ dg c) = [] :=
    List.filter_eq_nil_iff.mpr fun c hc => by have := hD c (List.mem_range.mp hc); simp; omega
  rwa [e, List.append_nil] at h

theorem sorted_length {len : Nat} {dg : Nat → Nat} (hD : ∀ c < len, dg c ≤ 15) :
    (sortedBelow len dg 16).length = len := by
  rw [(sorted_perm hD).length_eq, List.length_range]

theorem sorted_lt {len : Nat} {dg : Nat → Nat} (d : Nat) {x : Nat} (h : x ∈ sortedBelow len dg d) : x < len := by
  simp only [sortedBelow, chainsOf, List.mem_flatMap, List.mem_filter, List.mem_range] at h
  obtain ⟨_, _, h, _⟩ := h; exact h

theorem sorted_surj {len : Nat} {dg : Nat → Nat} (hD : ∀ c < len, dg c ≤ 15) {c : Nat} (hc : c < len) :
    ∃ i, ∃ h : i < len, (sortedBelow len dg 16)[i]'(by rw [sorted_length hD]; exact h) = c := by
  have hm : c ∈ sortedBelow len dg 16 := (sorted_perm hD).mem_iff.mpr (List.mem_range.mpr hc)
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hm
  exact ⟨i, by rw [sorted_length hD] at hi; exact hi, e⟩

/-- The table after the chains below `c` of digit `d`. -/
def lst (len : Nat) (dg : Nat → Nat) (d c : Nat) : List Nat :=
  sortedBelow len dg d ++ (List.range c).filter fun c' => dg c' = d

theorem lst_succ (len : Nat) (dg : Nat → Nat) (d c : Nat) :
    lst len dg d (c + 1) = lst len dg d c ++ (if dg c = d then [c] else []) := by
  simp only [lst, List.range_succ, List.filter_append, List.append_assoc]
  by_cases h : dg c = d <;> simp [h]

theorem lst_len_le {len : Nat} {dg : Nat → Nat} {d c : Nat} (hc : c ≤ len) : (lst len dg d c).length ≤ len := by
  have h := (sortedBelow_perm len dg d).length_eq
  rw [List.length_append, List.length_range] at h
  rw [lst, List.length_append]
  have : ((List.range c).filter fun c' => decide (dg c' = d)).length ≤
      ((List.range len).filter fun c => decide (d ≤ dg c)).length := by
    refine List.Sublist.length_le ?_
    refine List.Sublist.trans (List.Sublist.filter _ (List.range_sublist.mpr hc)) ?_
    have e : ((List.range len).filter fun c' => decide (dg c' = d)) =
        ((List.range len).filter fun c => decide (d ≤ dg c)).filter fun c' => decide (dg c' = d) := by
      rw [List.filter_filter]; exact List.filter_congr fun c _ => by by_cases h : dg c = d <;> simp [h]
    rw [e]; exact List.filter_sublist
  omega

end VG.Proof.SlhDsa
