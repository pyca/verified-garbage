module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Slice
public import VerifiedGarbage.Proof.Framework.Mem

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64

theorem writeBank_frame (values : Vector (BitVec 128) 8) (base : Addr) (stride : Nat)
    {W : List Region} {r : Region} (hr : r ∈ W)
    (hc : ∀ i : Fin 8, r.Contains (base+BitVec.ofNat 64 (stride*i.val)) 16)
    {m m' : Mem} (hf : Frame W m m') : Frame W m (writeBank values base stride m') := by
  have fold (is : List (Fin 8)) : ∀ m', Frame W m m' →
      Frame W m (is.foldl
        (fun m i => m.write (base+BitVec.ofNat 64 (stride*i.val)) 16 values[i.val]) m') := by
    induction is with
    | nil => intro m' h; exact h
    | cons i is ih =>
      intro m' h
      exact ih _ (h.write hr _ (hc i))
  exact fold _ m' hf

/-- A bank is read unchanged after another, apart from it, is stored. -/
theorem readBank_writeBank (values : Vector (BitVec 128) 8) (p src : Addr) (stride : Nat) (m : Mem)
    (hd : ∀ i j : Fin 8, (⟨src+BitVec.ofNat 64 (stride*i.val),16⟩ : Region).Disjoint
      ⟨p+BitVec.ofNat 64 (stride*j.val),16⟩) :
    readBank (writeBank values p stride m) src stride = readBank m src stride := by
  apply Vector.ext
  intro i hi
  simp only [readBank,Vector.getElem_ofFn]
  have fold (is : List (Fin 8)) : ∀ m' : Mem, (is.foldl
      (fun (m : Mem) j => m.write (p+BitVec.ofNat 64 (stride*j.val)) 16 values[j.val]) m').read
        (src+BitVec.ofNat 64 (stride*i)) 16 = m'.read (src+BitVec.ofNat 64 (stride*i)) 16 := by
    induction is with
    | nil => intro m'; rfl
    | cons j is ih =>
      intro m'
      rw [List.foldl_cons,ih]
      have hf := (Frame.refl [(⟨p+BitVec.ofNat 64 (stride*j.val),16⟩ : Region)] m').write
        (List.mem_singleton.mpr rfl) values[j.val] (Region.contains_self _ _)
      exact hf.read (Region.contains_self _ _) (by
        intro r hr
        have he := List.mem_singleton.mp hr
        subst r
        exact hd ⟨i,hi⟩ j) (by decide)
  exact fold _ m

end VG.Proof.MlDsa.AArch64.Optimized
