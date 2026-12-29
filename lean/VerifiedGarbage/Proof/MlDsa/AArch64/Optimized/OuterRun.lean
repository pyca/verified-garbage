module

public import VerifiedGarbage.Proof.Framework.AArch64.Interleave
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Registers
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Slice
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.Schedule
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Lit

/-! # The forward transform's first three layers, two slices at a time -/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized
open VG VG.AArch64 VG.AArch64.Interleave
open VG.Proof.MlKem.AArch64 (VChg VMem wp_vop wp_ldrq)
open VG.Impl.AArch64Weave (weave)
open VG.Impl.MlDsa.AArch64.Optimized.Ntt

/-- Interleaved independent blocks run one after the other. -/
theorem weave_ok {xb : Reg} {a b rest : List Instr} (hi : Indeps xb a b) {s : State} {Q : State → Prop}
    (h : WP isa (.block (a ++ (b ++ rest))) s Q) : WP isa (.block (weave a b ++ rest)) s Q := by
  rw [WP.block_append_iff] at h ⊢
  exact WP.weave hi (WP.mono h fun t ht => WP.block_append_iff.mp ht)

theorem loads_ok (r : Regs) (hi : Function.Injective (fun i : Fin 8 => r.data[i.val]))
    (base : Reg) (start stride : Nat)
    (ho : ∀ i : Fin 8, (start+stride*i.val)%16=0 ∧ start+stride*i.val<65536)
    {s : State} {p : Addr} (hp : s.gpr base+BitVec.ofNat 64 start=p) {rest : List Instr} {Q : State → Prop}
    (hr : ∀ i : Fin 8, InRegions (s.rd++s.wr) (p+BitVec.ofNat 64 (stride*i.val)) 16)
    (k : ∀ t, VChg r.data.toList s t → Bank t r.data (readBank s.mem p stride) → WP isa (.block rest) t Q) :
    WP isa (.block (loads r base start stride ++ rest)) s Q := by
  have addr (j : Nat) : s.gpr base+BitVec.ofNat 64 (start+j)=p+BitVec.ofNat 64 j := by
    rw [BitVec.ofNat_add,← BitVec.add_assoc,hp]
  have run := load_many_ok (rest := rest) (s := s) (Q := Q)
    ((List.finRange 8).map fun i : Fin 8 => (r.data[i.val],start+stride*i.val)) base ?_ ?_ ?_ ?_
  · simpa only [loads,List.map_map,Function.comp_def] using run
  · simp only [List.map_map,Function.comp_def]
    exact List.Pairwise.map (S := fun a b : VReg => a ≠ b) (fun i : Fin 8 => r.data[i.val])
      (fun _ _ hne he => hne (hi he)) (List.nodup_finRange 8)
  · intro q hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact ho i
  · intro q hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    change InRegions _ (s.gpr base+BitVec.ofNat 64 (start+stride*i.val)) 16
    rw [addr]
    exact hr i
  · intro t hc hv
    refine k t (hc.mono ?_) ?_
    · intro v hm
      simp only [List.map_map,Function.comp_def] at hm
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
      have hi : i.val < r.data.toList.length := by simp
      simpa only [Vector.getElem_toList] using List.getElem_mem hi
    · intro i
      rw [hv _ (List.mem_map_of_mem (f := fun i : Fin 8 => (r.data[i.val],start+stride*i.val)) (List.mem_finRange i))]
      simp only [addr,readBank,Vector.getElem_ofFn]

theorem stores_ok (r : Regs) (base : Reg) (start stride : Nat)
    (ho : ∀ i : Fin 8, (start+stride*i.val)%16=0 ∧ start+stride*i.val<65536)
    {s : State} {p : Addr} (hp : s.gpr base+BitVec.ofNat 64 start=p) {rest : List Instr} {Q : State → Prop}
    {values : Vector (BitVec 128) 8} (hb : Bank s r.data values)
    (hr : ∀ i : Fin 8, InRegions s.wr (p+BitVec.ofNat 64 (stride*i.val)) 16)
    (k : ∀ t, VMem s t (writeBank values p stride s.mem) → WP isa (.block rest) t Q) :
    WP isa (.block (stores r base start stride ++ rest)) s Q := by
  have addr (j : Nat) : s.gpr base+BitVec.ofNat 64 (start+j)=p+BitVec.ofNat 64 j := by
    rw [BitVec.ofNat_add,← BitVec.add_assoc,hp]
  have run := store_many_ok (rest := rest) (s := s) (Q := Q)
    ((List.finRange 8).map fun i : Fin 8 => (r.data[i.val],start+stride*i.val)) base ?_ ?_ ?_
  · simpa only [stores,List.map_map,Function.comp_def] using run
  · intro q hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact ho i
  · intro q hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    change InRegions _ (s.gpr base+BitVec.ofNat 64 (start+stride*i.val)) 16
    rw [addr]
    exact hr i
  · intro t ht
    have he : writeSlice ((List.finRange 8).map fun i : Fin 8 => (r.data[i.val],start+stride*i.val))
        (s.gpr base) s.v s.mem = writeBank values p stride s.mem := by
      simp only [writeSlice,List.foldl_map,writeBank]
      congr 1
      funext m i
      rw [hb i,addr]
    rw [he] at ht
    exact k t ht

/-! ## The roots -/

/-- The first three layers' roots, at the end of the table at `x1`: each with
its reciprocal, two to a vector. -/
structure HoistedMem (s : State) (z : Nat → Int) : Prop where
  range : ∀ i < 8, 0 ≤ z (i+1) ∧ z (i+1) < 8380417
  read : ∀ i : Fin 4, InRegions (s.rd++s.wr)
    (s.gpr .x1+BitVec.ofNat 64 (3840+16*i.val)) 16
  roots : ∀ g < 4, ∀ e < 4,
    vword (s.mem.read (s.gpr .x1+BitVec.ofNat 64 (3840+16*g)) 16) e =
    if e%2=0 then BitVec.ofInt 32 (z (2*g+e/2+1))
    else BitVec.ofInt 32 (reciprocal (z (2*g+e/2+1)))

theorem HoistedMem.keep {vs : List VReg} {s t : State} {z : Nat → Int} (h : HoistedMem s z)
    (hc : VChg vs s t) : HoistedMem t z := by
  refine ⟨h.range,?_,?_⟩
  · simpa only [hc.rd,hc.wr,hc.gpr] using h.read
  · simpa only [hc.mem,hc.gpr] using h.roots

theorem sharedRoot_ok (i : Nat) (hi : 1 ≤ i) (hi' : i ≤ 8)
    {s : State} {rest : List Instr} {Q : State → Prop} {z : Nat → Int} (h : HoistedMem s z)
    (k : ∀ t, VChg [.v19,.v18] s t →
      (∀ e < 4, vword (t.v .v18) e = BitVec.ofInt 32 (z i)) →
      (∀ e < 4, vword (t.v .v19) e = BitVec.ofInt 32 (reciprocal (z i))) → WP isa (.block rest) t Q) :
    WP isa (.block (sharedRoot i ++ rest)) s Q := by
  have hg : (i-1)/2 < 4 := by omega_using [hi']
  have he (t : State) (d : VReg) (j : Nat) (hj : j < 4) :
      (VOp.dupE .s4 d .v19 j).eval t = some (d,
        VArr.s4.map2 (fun w _ _ => (t.v .v19).extractLsb' (w*j) w) 0 0) := by
    simp only [reduceVOpEval,VArr.esize,show 128/32=4 by decide,hj,ite_true]
  refine wp_ldrq (by omega_using [hg]) rfl (h.read ⟨_,hg⟩) fun s₁ h₁ => ?_
  refine wp_vop (he s₁ .v18 (2*((i-1)%2)) (by omega_using [])) fun s₂ h₂ =>
    wp_vop (he s₂ .v19 (2*((i-1)%2)+1) (by omega_using [])) fun s₃ h₃ => ?_
  refine k s₃ (((h₁.chg.trans h₂.chg).trans h₃.chg).mono) ?_ ?_
  · intro e he4
    rw [h₃.get .v18,h₂.v,VG.AArch64.vword_map2 _ _ _ he4,h₁.v]
    have hr := h.roots _ hg (2*((i-1)%2)) (by omega_using [])
    rw [ite_eq_left (by omega_using []),
      show 2*((i-1)/2)+(2*((i-1)%2))/2+1=i by omega_using [hi]] at hr
    exact hr
  · intro e he4
    rw [h₃.v,VG.AArch64.vword_map2 _ _ _ he4,h₂.get .v19,h₁.v]
    have hr := h.roots _ hg (2*((i-1)%2)+1) (by omega_using [])
    rw [ite_eq_right (by omega_using []),
      show 2*((i-1)/2)+(2*((i-1)%2)+1)/2+1=i by omega_using [hi]] at hr
    exact hr

/-! ## Two slices -/

def evenList : List VReg := [.v0,.v1,.v2,.v3,.v4,.v5,.v6,.v7,.v28]
def oddList : List VReg := [.v20,.v21,.v22,.v23,.v24,.v25,.v26,.v27,.v29]

theorem evenGood : Good evenList evenRegs := by
  refine ⟨?_,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  change ∀ i j : Fin 8, _ → i = j
  decide

theorem outerOddGood : Good oddList outerOdd := by
  refine ⟨?_,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  change ∀ i j : Fin 8, _ → i = j
  decide

def outerValues (v : Vector (BitVec 128) 8) (z : Nat → Int) : List (Nat × Nat) → Vector (BitVec 128) 8
  | [] => v
  | (gap,g) :: ps => outerValues (coreValues v gap g (fun _ => z (4/gap+g))) z ps

theorem ValidGroup.root_index {gap g : Nat} (h : ValidGroup gap g) :
    1 ≤ 4/gap+g ∧ 4/gap+g ≤ 8 := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩
  · decide
  · rcases hg with rfl | rfl <;> decide
  · omega_using [hg]

/-- The two slices' butterflies are independent, group by group. -/
def outerIndep (r r' : Regs) : List (Nat × Nat) → Bool
  | [] => true
  | (gap,g)::ps =>
    ((blockFp .x2 (butterflies r (groupPairs gap g))).bind fun A =>
      (blockFp .x2 (butterflies r' (groupPairs gap g))).map fun B => A.indep .x2 B) == some true &&
    outerIndep (afterPairs r (groupPairs gap g)) (afterPairs r' (groupPairs gap g)) ps

theorem outerSteps_ok {L L' : List VReg} (hL : ∀ v ∈ L, v ∉ L') {r r' : Regs}
    (hr : Good L r) (hr' : Good L' r') (hroot : r.root=.v18 ∧ r.bar=.v19) (hroot' : r'.root=.v18 ∧ r'.bar=.v19)
    (ps : List (Nat × Nat)) (hv : ∀ p ∈ ps, ValidGroup p.1 p.2) (hi : outerIndep r r' ps = true)
    {s : State} {rest : List Instr} {Q : State → Prop} {v v' : Vector (BitVec 128) 8} {z : Nat → Int}
    (hb : Bank s r.data v) (hb' : Bank s r'.data v') (hz : HoistedMem s z) (hq : Modulus s)
    (k : ∀ t, VChg (([.v19,.v18] : List VReg) ++ (L ++ L')) s t → Bank t (afterSteps r ps).data (outerValues v z ps) →
      Bank t (afterSteps r' ps).data (outerValues v' z ps) → WP isa (.block rest) t Q) :
    WP isa (.block (outerSteps r r' ps ++ rest)) s Q := by
  have hL' : ∀ v ∈ L', v ∉ L := fun v h' h => hL v h h'
  induction ps generalizing r r' s v v' with
  | nil => exact k s (VChg.refl _ _) hb hb'
  | cons p ps ih =>
    obtain ⟨gap,g⟩ := p
    have hvg := hv (gap,g) (by simp)
    have hx : 1 ≤ 4/gap+g ∧ 4/gap+g ≤ 8 := hvg.root_index
    simp only [outerIndep,Bool.and_eq_true,beq_iff_eq] at hi
    have n18 : VReg.v18 ∉ L ∧ VReg.v18 ∉ L' := ⟨hroot.1 ▸ hr.root,hroot'.1 ▸ hr'.root⟩
    have n19 : VReg.v19 ∉ L ∧ VReg.v19 ∉ L' := ⟨hroot.2 ▸ hr.bar,hroot'.2 ▸ hr'.bar⟩
    have n16 : VReg.v16 ∉ L ∧ VReg.v16 ∉ L' :=
      ⟨fun h => hr.modulus (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)),
        fun h => hr'.modulus (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))⟩
    have rootsApart {K : List VReg} (h18 : VReg.v18 ∉ K) (h19 : VReg.v19 ∉ K) :
        ∀ v ∈ K, v ∉ [VReg.v19,.v18] := by
      intro v hv hm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl | rfl
      · exact h19 hv
      · exact h18 hv
    simp only [outerSteps,List.append_assoc]
    refine sharedRoot_ok _ hx.1 hx.2 hz fun s₁ hc₁ hz₁ hw₁ => ?_
    have range : ∀ e < 4, 0 ≤ z (4/gap+g) ∧ z (4/gap+g) < 8380417 := by
      intro e _
      have h := hz.range (4/gap+g-1) (by omega_using [hx])
      rwa [Nat.sub_add_cancel hx.1] at h
    have hR : Rooted s₁ r (fun _ => z (4/gap+g)) :=
      ⟨range,by rw [hroot.1]; exact hz₁,by rw [hroot.2]; exact hw₁⟩
    have hR' : Rooted s₁ r' (fun _ => z (4/gap+g)) :=
      ⟨range,by rw [hroot'.1]; exact hz₁,by rw [hroot'.2]; exact hw₁⟩
    have hq₁ := hq.keep hc₁ (by decide)
    refine weave_ok (indeps_of_check hi.1) ?_
    refine butterflies_ok hr _ (hb.keep hc₁ fun i => rootsApart n18.1 n19.1 _ (hr.data i)) hR hq₁
      fun s₂ hc₂ h₂ => ?_
    refine butterflies_ok hr' _
      ((hb'.keep hc₁ fun i => rootsApart n18.2 n19.2 _ (hr'.data i)).keep hc₂ fun i => hL' _ (hr'.data i))
      (hR'.keep hc₂ (hroot'.1 ▸ n18.1) (hroot'.2 ▸ n19.1)) (hq₁.keep hc₂ n16.1) fun s₃ hc₃ h₃ => ?_
    have h₂' := h₂.keep hc₃ fun i => hL _ ((hr.pairs _).data i)
    rw [butterfliesValues _ _ hvg] at h₂' h₃
    have root (r : Regs) := afterPairs_root r (groupPairs gap g)
    refine ih (hr.pairs _) (hr'.pairs _) (by rwa [(root r).1,(root r).2])
      (by rwa [(root r').1,(root r').2]) (fun p hp => hv p (List.mem_cons_of_mem _ hp)) hi.2 h₂' h₃
      (((hz.keep hc₁).keep hc₂).keep hc₃) ((hq₁.keep hc₂ n16.1).keep hc₃ n16.2) fun t hc hb hb' => ?_
    refine k t ((((hc₁.trans hc₂).trans hc₃).trans hc).mono ?_) hb hb'
    intro w hw
    simp only [List.mem_append] at hw ⊢
    grind only

def outerRegs : List VReg := [.v19,.v18] ++ (evenList ++ oddList)

/-- What two slices from `src` leave at `p`. -/
def outerPairMem (m : Mem) (p src : Addr) (z : Nat → Int) : Mem :=
  writeBank (outerValues (readBank m (src+BitVec.ofNat 64 16) 128) z steps) (p+BitVec.ofNat 64 16) 128
    (writeBank (outerValues (readBank m src 128) z steps) p 128 m)

private theorem outerOrder_ok {src : Reg} (hsrc : src=.x2 ∨ src=.x11) :
    Schedule.ok .x2 outerOrder (outerPair src)=true := by rcases hsrc with rfl | rfl <;> lit_decide

theorem outerBody_ok (src : Reg) (hsrc : src=.x2 ∨ src=.x11)
    {s : State} {rest : List Instr} {Q : State → Prop} {z : Nat → Int}
    (hz : HoistedMem s z) (hq : Modulus s)
    (hr : ∀ u < 2, ∀ i : Fin 8, InRegions (s.rd++s.wr)
      ((s.gpr src+BitVec.ofNat 64 (16*u))+BitVec.ofNat 64 (128*i.val)) 16)
    (hw : ∀ u < 2, ∀ i : Fin 8, InRegions s.wr
      ((s.gpr .x2+BitVec.ofNat 64 (16*u))+BitVec.ofNat 64 (128*i.val)) 16)
    (k : ∀ t, (∃ u, VChg outerRegs s u ∧ VMem u t (outerPairMem s.mem (s.gpr .x2) (s.gpr src) z)) →
      WP isa (.block rest) t Q) :
    WP isa (.block (outerBody src ++ rest)) s Q := by
  refine Schedule.WP.schedule (outerOrder_ok hsrc) ?_
  have hL : ∀ v ∈ evenList, v ∉ oddList := by decide
  have ho : ∀ i : Fin 8, (0+128*i.val)%16=0 ∧ 0+128*i.val<65536 := by intro i; omega_using []
  have ho' : ∀ i : Fin 8, (16+128*i.val)%16=0 ∧ 16+128*i.val<65536 := by intro i; omega_using []
  have zero (p : Addr) : p+BitVec.ofNat 64 0=p := BitVec.add_zero p
  have hr0 := hr 0 (by decide)
  have hw0 := hw 0 (by decide)
  simp only [Nat.mul_zero,zero] at hr0 hw0
  simp only [outerPair,List.append_assoc]
  refine weave_ok (xb := src) (indeps_of_check (by rcases hsrc with rfl | rfl <;> decide +kernel)) ?_
  refine loads_ok evenRegs evenGood.injective src 0 128 ho (zero _) hr0 fun s₁ hc₁ h₁ => ?_
  refine loads_ok outerOdd outerOddGood.injective src 16 128 ho' rfl ?_ fun s₂ hc₂ h₂ => ?_
  · simpa only [hc₁.rd,hc₁.wr,hc₁.gpr] using hr 1 (by decide)
  have hc₁₂ := hc₁.trans hc₂
  refine outerSteps_ok hL evenGood outerOddGood (by decide) (by decide) steps steps_valid
    (by decide +kernel) (h₁.keep hc₂ (by decide)) h₂ (hz.keep hc₁₂) (hq.keep hc₁₂ (by decide))
    fun s₃ hc₃ h₃ h₃' => ?_
  have hc := hc₁₂.trans hc₃
  refine weave_ok (xb := .x2) (indeps_of_check (by decide +kernel)) ?_
  refine stores_ok _ .x2 0 128 ho (zero _) h₃ (by simpa only [hc.wr,hc.gpr] using hw0) fun s₄ hm₄ => ?_
  refine stores_ok _ .x2 16 128 ho' rfl (values := outerValues (readBank s₁.mem (s₁.gpr src+BitVec.ofNat 64 16) 128) z steps)
    ?_ ?_ fun s₅ hm₅ => ?_
  · intro i
    rw [hm₄.v]
    exact h₃' i
  · simpa only [hm₄.wr,hm₄.gpr,hc.wr,hc.gpr] using hw 1 (by decide)
  · refine k s₅ ⟨s₃,hc.mono,?_⟩
    refine ⟨hm₅.gpr.trans hm₄.gpr,hm₅.v.trans hm₄.v,?_,hm₅.rd.trans hm₄.rd,hm₅.wr.trans hm₄.wr,hm₅.sp.trans hm₄.sp⟩
    rw [hm₅.mem,hm₄.mem,hm₄.gpr,hc.gpr,hc.mem,hc₁.gpr,hc₁.mem]
    rfl

end VG.Proof.MlDsa.AArch64.Optimized
