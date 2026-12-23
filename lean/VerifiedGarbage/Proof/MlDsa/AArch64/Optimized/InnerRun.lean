module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.PackedBank
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Vec

/-! # The forward transform's last five layers, two slices at a time -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64 VG.AArch64.Interleave
open VG.Proof.MlKem.AArch64 (VChg VMem wp_vop)
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

theorem lanesRun_ok {L : List VReg} {o : Nat} (ho : o%16=0 ∧ o<32768) {r : Regs} (hr : Good L r)
    {len : Nat} (hl : len=1 ∨ len=2) (gs : List (Fin 4))
    {s : State} {rest : List Instr} {Q : State → Prop} {v : Vector (BitVec 128) 8} {p : Addr}
    {zi zt : Nat → Nat → Nat → Int} (hp : s.gpr .x3+BitVec.ofNat 64 o=p)
    (hb : Bank s r.data v) (hz : SliceRoots s p zi zt) (hq : Modulus s)
    (k : ∀ t, VChg (Regs.all L r) s t → Bank t r.data (gs.foldl (laneValues len zt) v) →
      WP isa (.block rest) t Q) :
    WP isa (.block (gs.flatMap (lanes o r len) ++ rest)) s Q := by
  induction gs generalizing s v with
  | nil => exact k s (VChg.refl _ _) hb
  | cons g gs ih =>
    simp only [List.flatMap_cons,List.append_assoc]
    refine lanes_ok ho hr hl g hp hb hz hq fun s₁ hc₁ h₁ => ?_
    refine ih (by rw [hc₁.gpr]; exact hp) h₁ (hz.keep hc₁) (hq.keep hc₁ hr.modulusApart) fun t hc hb => ?_
    exact k t ((hc₁.trans hc).mono (by intro w hw; simpa only [List.mem_append,or_self] using hw)) hb

theorem unzip_ok {L : List VReg} {r : Regs} (hr : Good L r) (g : Fin 4)
    {s : State} {rest : List Instr} {Q : State → Prop} {v : Vector (BitVec 128) 8} (hb : Bank s r.data v)
    (k : ∀ t, VChg L s t → Bank t (r.move ⟨2*g.val,by omega⟩).data (unzipValues v g) → WP isa (.block rest) t Q) :
    WP isa (.block (unzip r g ++ rest)) s Q := by
  let i : Fin 8 := ⟨2*g.val,by omega_using []⟩
  let j : Fin 8 := ⟨2*g.val+1,by omega_using []⟩
  have hij : i≠j := by intro h; have := congrArg Fin.val h; simp only [i,j] at this; omega_using [this]
  have ab : r.data[i.val]≠r.data[j.val] := fun h => hij (hr.injective h)
  have ha := hr.apart i
  have hb' := hr.apart j
  change WP isa (.block (.vop (.perm .zip1 .s4 r.free r.data[i.val] r.data[j.val]) ::
    .vop (.perm .zip2 .s4 r.data[j.val] r.data[i.val] r.data[j.val]) :: rest)) s Q
  refine wp_vop (d := r.free) rfl fun s₁ h₁ => wp_vop (d := r.data[j.val]) rfl fun s₂ h₂ => ?_
  have hc := h₁.chg.trans h₂.chg
  refine k s₂ (hc.mono ?_) ?_
  · intro w hw
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · exact hr.free
    · exact hr.data j
  · intro a
    change s₂.v (r.data.set i.val r.free)[a.val] = (unzipValues v g)[a.val]
    simp only [unzipValues,Vector.getElem_set]
    by_cases hai : i.val=a.val
    · have haj : ¬ 2*g.val+1=a.val := by simp only [i] at hai; omega_using [hai]
      rw [ite_eq_left hai,ite_eq_right haj,ite_eq_left (show 2*g.val=a.val from hai),
        h₂.get _ (Ne.symm hb'),h₁.v,hb i,hb j]
      rfl
    · rw [ite_eq_right hai]
      by_cases haj : j.val=a.val
      · rw [ite_eq_left (show 2*g.val+1=a.val from haj)]
        have he : r.data[a.val]=r.data[j.val] := by simp only [haj]
        rw [he,h₂.v,h₁.get _ ha,h₁.get _ hb',hb i,hb j]
        rfl
      · rw [ite_eq_right (show ¬ 2*g.val+1=a.val from haj),ite_eq_right (show ¬ 2*g.val=a.val from hai)]
        rw [h₂.get _ (fun h => haj (congrArg Fin.val (hr.injective h)).symm),h₁.get _ (hr.apart a)]
        exact hb a

theorem unzips_ok {L : List VReg} {r : Regs} (hr : Good L r) (gs : List (Fin 4))
    {s : State} {rest : List Instr} {Q : State → Prop} {v : Vector (BitVec 128) 8} (hb : Bank s r.data v)
    (k : ∀ t, VChg L s t → Bank t (afterUnzips r gs).data (gs.foldl unzipValues v) → WP isa (.block rest) t Q) :
    WP isa (.block (unzips r gs ++ rest)) s Q := by
  induction gs generalizing r s v with
  | nil => exact k s (VChg.refl _ _) hb
  | cons g gs ih =>
    simp only [unzips,List.append_assoc]
    refine unzip_ok hr g hb fun s₁ hc₁ h₁ => ih (hr.move _) h₁ fun t hc hb => ?_
    exact k t ((hc₁.trans hc).mono (by intro w hw; simpa only [List.mem_append,or_self] using hw)) hb

theorem Good.unzips {L : List VReg} {r : Regs} (h : Good L r) (gs : List (Fin 4)) :
    Good L (afterUnzips r gs) := by
  induction gs generalizing r with
  | nil => exact h
  | cons g gs ih => exact ih (h.move _)

/-! ## Values -/

def tailSteps : List (Fin 4 × Nat) := [(0,2),(0,1),(1,2),(1,1),(2,2),(2,1),(3,2),(3,1)]

theorem tailSteps_valid : ∀ p ∈ tailSteps, p.2=1 ∨ p.2=2 := by
  simp only [tailSteps,List.mem_cons,List.not_mem_nil,or_false]
  intro p hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def tailValues (v : Vector (BitVec 128) 8) (z : Nat → Nat → Nat → Int) :
    List (Fin 4 × Nat) → Vector (BitVec 128) 8
  | [] => v
  | (g,len)::ps => tailValues
      (packedValues v ⟨2*g.val,by omega_using []⟩ ⟨2*g.val+1,by omega_using []⟩ len (z g.val len)) z ps

/-- One pair of registers replaced by a function of the two. -/
def pairStep (f : Nat → Bool → BitVec 128 → BitVec 128 → BitVec 128) (v : Vector (BitVec 128) 8) (g : Fin 4) :
    Vector (BitVec 128) 8 :=
  (v.set (2*g.val) (f g.val false v[2*g.val] v[2*g.val+1])).set (2*g.val+1) (f g.val true v[2*g.val] v[2*g.val+1])

/-- All four pairs at once. -/
def pairAll (f : Nat → Bool → BitVec 128 → BitVec 128 → BitVec 128) (v : Vector (BitVec 128) 8) :
    Vector (BitVec 128) 8 :=
  .ofFn fun i => f (i.val/2) (i.val%2==1) (v[2*(i.val/2)]'(by omega_using [])) (v[2*(i.val/2)+1]'(by omega_using []))

theorem pairSteps (f) (v : Vector (BitVec 128) 8) :
    (List.finRange 4).foldl (pairStep f) v = pairAll f v := by
  have hr : List.finRange 4 = [0,1,2,3] := by decide
  have l0 : (0 : Fin 4).val = 0 := rfl
  have l1 : (1 : Fin 4).val = 1 := rfl
  have l2 : (2 : Fin 4).val = 2 := rfl
  have l3 : (3 : Fin 4).val = 3 := rfl
  rw [hr]
  simp only [List.foldl_cons,List.foldl_nil,pairStep,pairAll,l0,l1,l2,l3]
  apply Vector.ext
  intro i hi
  have hi' : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega_using [hi]
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

theorem pairAll_comp (h f) (v : Vector (BitVec 128) 8) :
    pairAll h (pairAll f v) = pairAll (fun g s a b => h g s (f g false a b) (f g true a b)) v := by
  apply Vector.ext
  intro i hi
  have e0 : 2*(i/2)/2=i/2 := by omega_using []
  have e1 : (2*(i/2)+1)/2=i/2 := by omega_using []
  have m0 : (2*(i/2)%2==1)=false := by rw [Nat.mul_mod_right]; rfl
  have m1 : ((2*(i/2)+1)%2==1)=true := by rw [Nat.mul_add_mod]; rfl
  simp only [pairAll,Vector.getElem_ofFn,e0,e1,m0,m1]

theorem pairStep_comp (h f) (v : Vector (BitVec 128) 8) (g : Fin 4) :
    pairStep h (pairStep f v g) g = pairStep (fun g s a b => h g s (f g false a b) (f g true a b)) v g := by
  have n0 : 2*g.val+1≠2*g.val := by omega_using []
  apply Vector.ext
  intro i hi
  simp only [pairStep,Vector.getElem_set]
  by_cases h1 : 2*g.val+1=i
  · subst h1
    simp only [ite_true,ite_eq_right n0]
  · simp only [ite_eq_right h1,ite_eq_right n0,ite_true]
    split <;> rfl

/-- Layer by layer, or register pair by register pair. -/
theorem laneSteps_values (v : Vector (BitVec 128) 8) (zt : Nat → Nat → Nat → Int) :
    (List.finRange 4).foldl unzipValues ((List.finRange 4).foldl (laneValues 1 zt)
      ((List.finRange 4).foldl (laneValues 2 zt) v)) = tailValues v zt tailSteps := by
  have hu : unzipValues = pairStep fun _ s a b => scatterWord 1 s a b := rfl
  have hl (len : Nat) : laneValues len zt = pairStep fun g s a b => laneResult len s a b (zt g len) := rfl
  have ht : tailValues v zt tailSteps =
      (List.finRange 4).foldl (pairStep fun g s a b => packedResult 1 s
        (packedResult 2 false a b (zt g 2)) (packedResult 2 true a b (zt g 2)) (zt g 1)) v := by
    have hr : List.finRange 4 = [0,1,2,3] := by decide
    have hp (v : Vector (BitVec 128) 8) (g : Fin 4) (len : Nat) :
        packedValues v ⟨2*g.val,by omega_using []⟩ ⟨2*g.val+1,by omega_using []⟩ len (zt g.val len) =
          pairStep (fun g s a b => packedResult len s a b (zt g len)) v g := rfl
    simp only [tailSteps,tailValues,hp,pairStep_comp,hr,List.foldl_cons,List.foldl_nil]
  rw [ht,hu,hl,hl]
  simp only [pairSteps,pairAll_comp]
  exact congrArg (fun f => pairAll f v) (funext fun g => funext fun s => funext fun a => funext fun b =>
    laneResult_packed a b (zt g 2) (zt g 1) s)

def positiveVector (v : BitVec 128) : BitVec 128 :=
  ofVWords (positiveWord (vword v 0)) (positiveWord (vword v 1))
    (positiveWord (vword v 2)) (positiveWord (vword v 3))

theorem positiveVector_word (v : BitVec 128) {e : Nat} (he : e < 4) :
    vword (positiveVector v) e = positiveWord (vword v e) := by
  rw [positiveVector, VG.AArch64.vword_ofVWords _ _ _ _ he]
  rcases (show e=0 ∨ e=1 ∨ e=2 ∨ e=3 by omega_using [he]) with rfl | rfl | rfl | rfl <;> rfl

/-- Normalizing the complete bank neither assumes nor establishes canonical
representatives: the exact outputs are positive and below 3q. -/
theorem positive_many_ok (tmp : VReg) (ht : tmp ≠ .v16) (regs : List VReg) (hd : regs.Nodup)
    (ha : ∀ d ∈ regs, d ≠ tmp ∧ d ≠ .v16)
    {s : State} {rest : List Instr} {Q : State → Prop} (hq : Modulus s)
    (k : ∀ t, VChg (tmp::regs) s t →
      (∀ d ∈ regs, t.v d = positiveVector (s.v d)) → WP isa (.block rest) t Q) :
    WP isa (.block (regs.flatMap (fun d => Impl.MlDsa.AArch64.Optimized.positive d tmp .v16) ++ rest)) s Q := by
  induction regs generalizing s with
  | nil => exact k s (VChg.refl _ _) (by simp)
  | cons d regs ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    refine positive_ok (ha d (by simp)).1 (ha d (by simp)).2 ht hq fun s₁ hc₁ hv₁ => ?_
    have hdv : s₁.v d = positiveVector (s.v d) := by
      apply VG.AArch64.vec_ext
      intro e he
      rw [hv₁ e he,positiveVector_word _ he]
    have hq₁ := hq.keep hc₁ (by simp [(ha d (by simp)).2.symm,ht.symm])
    refine ih (List.nodup_cons.mp hd).2 (fun d hp => ha d (List.mem_cons_of_mem _ hp)) hq₁
      fun s₂ hc₂ hv₂ => k s₂ (VChg.mono (hc₁.trans hc₂) ?_) ?_
    · intro v hv
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hv ⊢
      grind only
    · intro a hm
      rcases List.mem_cons.mp hm with he | hm
      · subst a
        rw [hc₂.get d (by simp [(ha d (by simp)).1, (List.nodup_cons.mp hd).1]),hdv]
      · rw [hv₂ a hm,hc₁.get a ?_]
        have had : a ≠ d := by
          intro he
          exact (List.nodup_cons.mp hd).1 (he ▸ hm)
        simp [had,(ha a (List.mem_cons_of_mem _ hm)).1]

theorem positiveBank_ok {L : List VReg} {r : Regs} (hr : Good L r)
    {s : State} {rest : List Instr} {Q : State → Prop} {v : Vector (BitVec 128) 8}
    (hb : Bank s r.data v) (hq : Modulus s)
    (k : ∀ t, VChg L s t → Bank t r.data (v.map positiveVector) → WP isa (.block rest) t Q) :
    WP isa (.block (r.data.toList.flatMap (fun d => Impl.MlDsa.AArch64.Optimized.positive d r.free .v16) ++ rest)) s Q := by
  have mem : ∀ w ∈ r.data.toList, ∃ i : Fin 8, w=r.data[i.val] := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hw
    have hi' : i<8 := by simpa using hi
    exact ⟨⟨i,hi'⟩,by simp only [Vector.getElem_toList]⟩
  refine positive_many_ok r.free (hr.ne hr.free).2.2 r.data.toList ?_ ?_ hq fun t hc hv => k t (hc.mono ?_) ?_
  · refine List.pairwise_iff_getElem.mpr fun a b ha hb hab h => ?_
    have ha : a<8 := by simpa using ha
    have hb : b<8 := by simpa using hb
    have he : r.data[(⟨a,ha⟩ : Fin 8).val]=r.data[(⟨b,hb⟩ : Fin 8).val] := by
      simpa only [Vector.getElem_toList] using h
    exact absurd (congrArg Fin.val (hr.injective he)) (Nat.ne_of_lt hab)
  · intro w hw
    obtain ⟨i,rfl⟩ := mem w hw
    exact ⟨hr.apart i,(hr.ne (hr.data i)).2.2⟩
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | h
    · exact hr.free
    · obtain ⟨i,rfl⟩ := mem w h
      exact hr.data i
  · intro i
    have hm : r.data[i.val] ∈ r.data.toList := by
      have hi : i.val < r.data.toList.length := by simp
      simpa only [Vector.getElem_toList] using List.getElem_mem hi
    rw [hv _ hm,Vector.getElem_map]
    exact congrArg positiveVector (hb i)

def fiveValues (v : Vector (BitVec 128) 8) (zi zt : Nat → Nat → Nat → Int) : Vector (BitVec 128) 8 :=
  (tailValues (innerValues v zi steps) zt tailSteps).map positiveVector

/-! ## One slice -/

theorem afterSteps_root (r : Regs) (ps : List (Nat × Nat)) :
    (afterSteps r ps).root = r.root ∧ (afterSteps r ps).bar = r.bar := by
  induction ps generalizing r with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    have h := ih (afterPairs r (groupPairs p.1 p.2))
    have h' := afterPairs_root r (groupPairs p.1 p.2)
    exact ⟨h.1.trans h'.1,h.2.trans h'.2⟩

theorem Good.five {L : List VReg} {r : Regs} (h : Good L r) : Good L (fiveRegs r) := (h.steps _).unzips _

theorem innerSlice_ok {L : List VReg} {start o : Nat} (hs : start%16=0 ∧ start<32768)
    (ho : o%16=0 ∧ o<32768) {r : Regs} (hr : Good L r)
    {s : State} {rest : List Instr} {Q : State → Prop} {p d : Addr}
    {zi zt : Nat → Nat → Nat → Int} (hp : s.gpr .x3+BitVec.ofNat 64 o=p) (hd : s.gpr .x2+BitVec.ofNat 64 start=d)
    (hin : ∀ i : Fin 8, InRegions (s.rd++s.wr) (d+BitVec.ofNat 64 (16*i.val)) 16)
    (hz : SliceRoots s p zi zt) (hq : Modulus s)
    (k : ∀ t, VChg (Regs.all L r) s t →
      Bank t (fiveRegs r).data (fiveValues (readBank s.mem d 16) zi zt) → WP isa (.block rest) t Q) :
    WP isa (.block (innerSlice r start o ++ rest)) s Q := by
  have n16 := List.not_mem_of_not_mem_cons (List.not_mem_of_not_mem_cons hr.modulus)
  have root := afterSteps_root r steps
  have hr' := hr.steps steps
  have hall : Regs.all L (afterSteps r steps) = Regs.all L r := by simp only [Regs.all,root.1,root.2]
  have mem : ∀ v ∈ r.data.toList, v ∈ L := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
    have hi' : i<8 := by simpa using hi
    simpa only [Vector.getElem_toList] using hr.data ⟨i,hi'⟩
  simp only [innerSlice,laneSteps,List.append_assoc]
  refine loads_ok r hr.injective .x2 start 16 (by intro i; omega_using [hs]) hd hin fun s₁ hc₁ h₁ => ?_
  have hc₁ := hc₁.mono mem
  have hz₁ := hz.keep hc₁
  have hq₁ := hq.keep hc₁ n16
  refine innerSteps_ok ho hr steps steps_valid (by rw [hc₁.gpr]; exact hp) h₁ hz₁ hq₁ fun s₂ hc₂ h₂ => ?_
  have hz₂ := hz₁.keep hc₂
  have hq₂ := hq₁.keep hc₂ hr.modulusApart
  refine lanesRun_ok ho hr' (Or.inr rfl) _ (by rw [hc₂.gpr,hc₁.gpr]; exact hp) h₂ hz₂ hq₂ fun s₃ hc₃ h₃ => ?_
  rw [hall] at hc₃
  have hq₃ := hq₂.keep hc₃ hr.modulusApart
  refine lanesRun_ok ho hr' (Or.inl rfl) _ (by rw [hc₃.gpr,hc₂.gpr,hc₁.gpr]; exact hp) h₃ (hz₂.keep hc₃) hq₃
    fun s₄ hc₄ h₄ => ?_
  rw [hall] at hc₄
  have hq₄ := hq₃.keep hc₄ hr.modulusApart
  refine unzips_ok hr' _ h₄ fun s₅ hc₅ h₅ => ?_
  rw [laneSteps_values] at h₅
  have hq₅ := hq₄.keep hc₅ n16
  refine positiveBank_ok hr.five h₅ hq₅ fun s₆ hc₆ h₆ => ?_
  refine k s₆ (((((hc₁.trans hc₂).trans hc₃).trans hc₄).trans (hc₅.trans hc₆)).mono ?_) h₆
  intro w hw
  simp only [List.mem_append] at hw
  have sub : w ∈ L → w ∈ Regs.all L r := fun h => List.mem_append_right _ h
  rcases hw with (((h | h) | h) | h) | h | h
  · exact sub h
  · exact h
  · exact h
  · exact h
  · exact sub h
  · exact sub h

/-! ## Two slices -/

theorem oddGood : Good oddList oddRegs := by
  refine ⟨?_,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  change ∀ i j : Fin 8, _ → i = j
  decide

def innerRegs : List VReg := Regs.all evenList evenRegs ++ Regs.all oddList oddRegs

/-- What two slices leave at `d`. -/
def innerPairMem (m : Mem) (d : Addr) (zi zt zi' zt' : Nat → Nat → Nat → Int) : Mem :=
  writeBank (fiveValues (readBank m (d+BitVec.ofNat 64 128) 16) zi' zt') (d+BitVec.ofNat 64 128) 16
    (writeBank (fiveValues (readBank m d 16) zi zt) d 16 m)

theorem innerPair_indep : Indeps .x2 (innerSlice evenRegs 0 0) (innerSlice oddRegs 128 480) :=
  indeps_of_check (by decide +kernel)

theorem innerPair_ok {s : State} {rest : List Instr} {Q : State → Prop}
    {zi zt zi' zt' : Nat → Nat → Nat → Int}
    (hz : SliceRoots s (s.gpr .x3) zi zt) (hz' : SliceRoots s (s.gpr .x3+BitVec.ofNat 64 480) zi' zt')
    (hq : Modulus s)
    (hw : ∀ u < 2, ∀ i : Fin 8, InRegions s.wr
      ((s.gpr .x2+BitVec.ofNat 64 (128*u))+BitVec.ofNat 64 (16*i.val)) 16)
    (k : ∀ t, (∃ u, VChg innerRegs s u ∧ VMem u t (innerPairMem s.mem (s.gpr .x2) zi zt zi' zt')) →
      WP isa (.block rest) t Q) :
    WP isa (.block (innerPair ++ rest)) s Q := by
  have zero (p : Addr) : p+BitVec.ofNat 64 0=p := BitVec.add_zero p
  have hw0 := hw 0 (by decide)
  simp only [Nat.mul_zero,zero] at hw0
  have hw1 := hw 1 (by decide)
  have rd {p : Addr} {n : Nat} (h : InRegions s.wr p n) : InRegions (s.rd++s.wr) p n := by
    obtain ⟨r,hr,hc⟩ := h
    exact ⟨r,List.mem_append_right _ hr,hc⟩
  have ho : ∀ i : Fin 8, (0+16*i.val)%16=0 ∧ 0+16*i.val<65536 := by intro i; omega_using []
  have ho' : ∀ i : Fin 8, (128+16*i.val)%16=0 ∧ 128+16*i.val<65536 := by intro i; omega_using []
  simp only [innerPair,List.append_assoc]
  refine weave_ok innerPair_indep ?_
  refine innerSlice_ok (by decide) (by decide) evenGood (zero _) (zero _) (fun i => rd (hw0 i)) hz hq
    fun s₁ hc₁ h₁ => ?_
  refine innerSlice_ok (by decide) (by decide) oddGood rfl rfl ?_ (by rw [hc₁.gpr]; exact hz'.keep hc₁)
    (hq.keep hc₁ evenGood.modulusApart) fun s₂ hc₂ h₂ => ?_
  · intro i
    simpa only [hc₁.rd,hc₁.wr,hc₁.gpr] using rd (hw1 i)
  have hc := hc₁.trans hc₂
  have apart : ∀ v ∈ evenList, v ∉ Regs.all oddList oddRegs := by decide
  refine stores_ok _ .x2 0 16 ho (zero _) (h₁.keep hc₂ fun i => apart _ (evenGood.five.data i))
    (by simpa only [hc.wr,hc.gpr] using hw0) fun s₃ hm₃ => ?_
  refine stores_ok _ .x2 128 16 ho' rfl
    (values := fiveValues (readBank s₁.mem (s₁.gpr .x2+BitVec.ofNat 64 128) 16) zi' zt') ?_ ?_ fun s₄ hm₄ => ?_
  · intro i
    rw [hm₃.v]
    exact h₂ i
  · simpa only [hm₃.wr,hm₃.gpr,hc.wr,hc.gpr] using hw1
  · refine k s₄ ⟨s₂,hc,?_⟩
    refine ⟨hm₄.gpr.trans hm₃.gpr,hm₄.v.trans hm₃.v,?_,hm₄.rd.trans hm₃.rd,hm₄.wr.trans hm₃.wr,hm₄.sp.trans hm₃.sp⟩
    rw [hm₄.mem,hm₃.mem,hm₃.gpr,hc.gpr,hc.mem,hc₁.gpr,hc₁.mem]
    rfl

end VG.Proof.MlDsa.AArch64.Optimized
