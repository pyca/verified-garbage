module
public import VerifiedGarbage.Proof.MlKem.Accepted
public import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Prefix
public import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Probe
public import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Table
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.MlKem.AArch64.Coeff16
import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Halves
import VerifiedGarbage.Proof.MlKem.Arith
import VerifiedGarbage.Proof.Rc4.AArch64.Vec

/-! # An eight-candidate step appends its accepted candidates

A step stores all eight compacted halfwords, whether or not there is room for
them, so the invariant (`RunW`) holds the coefficients accepted so far without
cutting them off at 256: the polynomial is their first 256, and the stores past
it stay in its 1,024-byte slot.
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Rej8
open VG VG.AArch64 VG.Proof.MlKem.AArch64 VG.Spec.MlKem VG.Proof.MlKem
open VG.Impl.MlKem.AArch64.Rej8
open VG.Proof.MlKem.AArch64.Sample (cvW)

def storeCode : List Instr := [.ldrq .v2 .x7 0,.vop (.tbl .v0 .v0 .v2),.strq .v0 .x3 0]
def advanceCode : List Instr := [.lsr .x .x6 .x6 8,.addShift .lsl .x .x3 .x3 .x6 1,.addImm .x .x2 .x2 12]

def acceptedCount (s : State) : Nat := (acceptedLanes (maskAt s)).length

structure BatchPost (s t : State) : Prop where
  keep : Keep [.x2,.x3,.x6,.x7] s t
  other : ∀ r, r ∉ [.v0,.v1,.v2] → t.v r=s.v r
  mem : t.mem=s.mem.write (s.gpr .x3) 16 (compactValue (candidatesAt s) (maskAt s))
  output : t.gpr .x3=s.gpr .x3+BitVec.ofNat 64 (cs true*acceptedCount s)
  input : t.gpr .x2=s.gpr .x2+12

theorem batch_ok (s : State) (hc : Constants s)
    (hr : InRegions (s.rd++s.wr) (s.gpr .x2) 16)
    (hw : InRegions s.wr (s.gpr .x3) 16)
    (hread : ∀ mask<256, InRegions (s.rd++s.wr) (s.gpr .x16+BitVec.ofNat 64 (16*mask)) 16)
    (htbl : ∀ mask<256, s.mem.read (s.gpr .x16+BitVec.ofNat 64 (16*mask)) 16=tableVec mask) :
    WP isa (.block rejEight) s (fun t => BatchPost s t) := by
  rw [show rejEight=probeCode++(storeCode++advanceCode) from rfl,WP.block_append_iff]
  refine WP.mono (probe_ok s hc hr) fun a ha => ?_
  have hm : maskAt s<256 := acceptanceMask_bound _
  have hn : acceptedCount s≤8 := accepted_length _
  refine wp_ldrq (a := a.gpr .x7) (by decide) (ptr_zero _)
    (by rw [ha.keep.rd,ha.keep.wr,ha.index]; exact hread _ hm) fun b hb =>
    wp_vop (d := .v0) rfl fun c hc => ?_
  have hv : c.v .v0=compactValue (candidatesAt s) (maskAt s) := by
    rw [hc.v,hb.v,hb.get .v0,ha.values,ha.mem,ha.index,htbl _ hm]
    rfl
  refine wp_strq (a := s.gpr .x3) (by decide) (by rw [hc.gpr,hb.gpr,ha.keep.get .x3]; exact ptr_zero _)
    (by rw [hc.wr,hb.wr,ha.keep.wr]; exact hw) fun d hd => ?_
  have hk := ((ha.keep.trans hb.chg.keep).trans hc.chg.keep).trans hd.keep
  have hg : d.gpr=a.gpr := hd.gpr.trans (hc.gpr.trans hb.gpr)
  have tail : WP isa (.block advanceCode) d fun t => Only [.x2,.x3,.x6] d t ∧
      t.gpr .x3=s.gpr .x3+BitVec.ofNat 64 (cs true*acceptedCount s) ∧ t.gpr .x2=s.gpr .x2+12 := by
    refine wp_lsr (by decide) fun e he ee => wp_addLsl (by decide) fun f hf ef =>
      wp_addImm (by decide) fun t ht et => wp_nil ⟨((he.trans hf).trans ht).mono (by decide),?_,?_⟩
    · have en : (e.gpr .x6).toNat=acceptedCount s := by rw [ee,hg]; exact ha.count
      have es : e.gpr .x6 <<< 1=BitVec.ofNat 64 (cs true*acceptedCount s) := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_lsl_n (by rw [en]; omega_using [hn]),en,BitVec.toNat_ofNat]
        simp only [cs_eq,ite_true]
        omega_using [hn]
      rw [ht.get .x3,ef,es,he.get .x3,hg,ha.keep.get .x3]
    · rw [et,hf.get .x2,he.get .x2,hg,ha.keep.get .x2]
      rfl
  refine WP.mono (WP.keepV (by rfl) tail) fun t ⟨⟨ht,h3,h2⟩,hv'⟩ => ⟨(hk.trans ht.keep).mono (by decide),?_,?_,h3,h2⟩
  · intro r hr0
    rw [hv',hd.v,hc.chg.v r (by simp only [List.mem_cons,not_or] at hr0 ⊢; exact ⟨hr0.1,by simp⟩),
      hb.chg.v r (by simp only [List.mem_cons,not_or] at hr0 ⊢; exact ⟨hr0.2.2.1,by simp⟩),ha.other r hr0]
  · rw [ht.mem,hd.mem,hv,hc.mem,hb.mem,ha.mem]

/-! ## The accepted candidates -/

private theorem three_toNat (m : Mem) (p : Addr) :
    (m.read p 3).toNat = (m p).toNat+256*(m (p+1)).toNat+65536*(m (p+2)).toNat := by
  simp only [Mem.read,BitVec.toNat_append]
  have he : p+1+1=p+2 := by bv_omega
  rw [he]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (m p).isLt,
      ← Nat.shiftLeft_add_eq_or_of_lt (m (p+1)).isLt,
      ← Nat.shiftLeft_add_eq_or_of_lt (m (p+2)).isLt]
  simp only [Nat.shiftLeft_eq,show (0#0).toNat=0 from rfl]
  omega

theorem candidate_even (m : Mem) (p : Addr) (j : Nat) :
    (candidate m p (2*j)).toNat =
      (m (p+BitVec.ofNat 64 (3*j))).toNat +
        256*((m (p+BitVec.ofNat 64 (3*j)+1)).toNat%16) := by
  simp only [candidate, Nat.mul_div_cancel_left _ (by decide : 0<2),
    Nat.mul_mod_right, Nat.mul_zero,BitVec.toNat_setWidth_of_le (by decide : 12≤16),
    BitVec.extractLsb'_toNat,Nat.shiftRight_zero,three_toNat]
  have h0 := (m (p+BitVec.ofNat 64 (3*j))).isLt
  omega

theorem candidate_odd (m : Mem) (p : Addr) (j : Nat) :
    (candidate m p (2*j+1)).toNat =
      (m (p+BitVec.ofNat 64 (3*j)+1)).toNat/16 +
        16*(m (p+BitVec.ofNat 64 (3*j)+2)).toNat := by
  have hd : (2*j+1)/2=j := by omega
  have hm : (2*j+1)%2=1 := by omega
  simp only [candidate,hd,hm,Nat.mul_one,BitVec.toNat_setWidth_of_le (by decide : 12≤16),
    BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,three_toNat]
  have h0 := (m (p+BitVec.ofNat 64 (3*j))).isLt
  have h1 := (m (p+BitVec.ofNat 64 (3*j)+1)).isLt
  have h2 := (m (p+BitVec.ofNat 64 (3*j)+2)).isLt
  omega

def acceptedValues (s : State) : List Zq :=
  (acceptedLanes (maskAt s)).map fun i => ofNat (vhalf (candidatesAt s) i).toNat

theorem acceptedValues_length (s : State) : (acceptedValues s).length=acceptedCount s := by
  simp only [acceptedValues,acceptedCount,List.length_map]

theorem accepted_value_lt (s : State) {k : Nat} (hk : k<acceptedCount s) :
    (vhalf (candidatesAt s) ((acceptedLanes (maskAt s)).getD k 0)).toNat < 3329 := by
  have hm : (acceptedLanes (maskAt s)).getD k 0 ∈ acceptedLanes (maskAt s) := by
    have h := List.getElem_mem (l := acceptedLanes (maskAt s)) hk
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,Option.getD_some] using h
  have hi := accepted_mem hm
  have hb := (List.mem_filter.mp hm).2
  change ((acceptanceMask (candidatesAt s) / 2^((acceptedLanes (maskAt s)).getD k 0))%2 == 1) = true at hb
  rw [acceptanceMask_bits _ hi] at hb
  exact of_decide_eq_true hb

private theorem acceptedValues_filter (s : State) :
    acceptedValues s =
      ((List.range 8).filter fun i => decide ((candidate s.mem (s.gpr .x2) i).toNat<q)).map
        fun i => ofNat (candidate s.mem (s.gpr .x2) i).toNat := by
  unfold acceptedValues acceptedLanes
  have hf : (List.range 8).filter (fun i => (maskAt s / 2^i)%2 == 1) =
      (List.range 8).filter (fun i => decide ((candidate s.mem (s.gpr .x2) i).toNat<q)) := by
    apply List.filter_congr
    intro i hi
    have hb : i<8 := List.mem_range.mp hi
    rw [maskAt,acceptanceMask_bits _ hb]
    rw [candidatesAt,parsed_candidate _ _ hb]
  rw [hf]
  apply List.map_congr_left
  intro i hi
  have hb : i<8 := List.mem_range.mp (List.mem_filter.mp hi).1
  rw [candidatesAt,parsed_candidate _ _ hb]

/-- The accepted candidates are those of the four chunks at `x2`. -/
theorem acceptedValues_eq (s : State) {B : Nat → Byte} {p : Nat}
    (hb : ∀i<12,s.mem (s.gpr .x2+BitVec.ofNat 64 i)=B (p+i)) : acceptedValues s=accN B p 4 := by
  have hc : ∀ k<8,(candidate s.mem (s.gpr .x2) k).toNat=cand4 B p k := by
    intro k hk
    obtain ⟨j,hj,h⟩ : ∃ j<4,k=2*j ∨ k=2*j+1 := ⟨k/2,by omega_using [hk],by omega_using []⟩
    have b0 := hb (3*j) (by omega_using [hj])
    have b1 := hb (3*j+1) (by omega_using [hj])
    have b2 := hb (3*j+2) (by omega_using [hj])
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at b1 b2
    rcases h with rfl|rfl
    · rw [candidate_even,b0,show (1 : BitVec 64)=BitVec.ofNat 64 1 from rfl,b1,cand4,
        ite_eq_left (Nat.mul_mod_right 2 j),Nat.mul_div_cancel_left _ (by decide : 0<2)]
      rfl
    · rw [candidate_odd,show (1 : BitVec 64)=BitVec.ofNat 64 1 from rfl,show (2 : BitVec 64)=BitVec.ofNat 64 2 from rfl,
        b1,b2,cand4,ite_eq_right (by omega_using []),show (2*j+1)/2=j by omega_using []]
      rfl
  rw [acceptedValues_filter,accN,List.filter_congr (fun k hk => by rw [hc k (List.mem_range.mp hk)])]
  exact List.map_congr_left fun k hk => by rw [hc k (List.mem_range.mp (List.mem_filter.mp hk).1)]

/-! ## The invariant -/

structure EnvW (N : Nat) (B : Nat → Byte) (bP aP : Addr) (s : State) : Prop where
  buf : ∀ p < 3 * N, s.mem (bP + BitVec.ofNat 64 p) = B p
  disj : (⟨bP, 3 * N⟩ : Region).Disjoint (slotRegion aP)
  bound : N ≤ 280
  input16 : ∀t,t+4≤N → InRegions (s.rd++s.wr) (bP+BitVec.ofNat 64 (3*t)) 16
  /-- The second of two steps from 255 coefficients stores at most at 263. -/
  output16 : ∀i≤264, InRegions s.wr (cAddr true aP i) 16
  tableRead : ∀mask<256,InRegions (s.rd++s.wr) (s.gpr .x16+BitVec.ofNat 64 (16*mask)) 16
  tableData : ∀mask<256,s.mem.read (s.gpr .x16+BitVec.ofNat 64 (16*mask)) 16=tableVec mask
  tableDisj : ∀mask<256,(⟨s.gpr .x16+BitVec.ofNat 64 (16*mask),16⟩ : Region).Disjoint (slotRegion aP)

/-- Room for the words that clear a coefficient. -/
theorem EnvW.ina {N : Nat} {B : Nat → Byte} {bP aP : Addr} {s : State} (h : EnvW N B bP aP s) :
    ∀ i<256,InRegions s.wr (cAddr true aP i) 4 := by
  intro i hi
  obtain ⟨r,hr,hc⟩ := h.output16 i (by omega_using [hi])
  exact ⟨r,hr,by unfold Region.Contains at hc ⊢; omega_using [hc]⟩

/-- The candidates accepted in the first `t` chunks, after `initial`, not cut off at 256. -/
abbrev RL (initial : List Zq) (B : Nat → Byte) (t : Nat) : List Zq := initial++accN B 0 t

/-- After `t` chunks, with `r` in the loop's counter. -/
structure RunW (initial : List Zq) (B : Nat → Byte) (bP aP : Addr) (s₀ : State) (t r : Nat) (u : State) :
    Prop where
  keep : Keep lRegs s₀ u
  constants : Constants u
  x2 : u.gpr .x2=bP+BitVec.ofNat 64 (3*t)
  x3 : u.gpr .x3=cAddr true aP (RL initial B t).length
  x5 : (u.gpr .x5).toNat=r
  x15 : u.gpr .x15=cAddr true aP 256
  coeffs : ∀ i<(RL initial B t).length,i<256 → coeffAtW (cw true) u.mem aP i=cvW (RL initial B t) i
  frame : Frame [slotRegion aP] s₀.mem u.mem

theorem Constants.of_v {s u : State} (h : Constants s)
    (hv : ∀ r∈[VReg.v16,.v17,.v19,.v20],u.v r=s.v r) : Constants u :=
  ⟨by rw [hv .v16 (by simp)]; exact h.index,by rw [hv .v17 (by simp)]; exact h.mask,
    by rw [hv .v19 (by simp)]; exact h.q,by rw [hv .v20 (by simp)]; exact h.weights⟩

theorem step_ok {initial : List Zq} {N t r : Nat} {B : Nat → Byte} {bP aP : Addr}
    {s₀ s : State} (hp : EnvW N B bP aP s₀) (h : RunW initial B bP aP s₀ t r s)
    (ht : t+4≤N) (hl : (RL initial B t).length≤264) :
    WP isa (.block rejEight) s (RunW initial B bP aP s₀ (t+4) r) := by
  have hb : ∀i<12,s.mem (s.gpr .x2+BitVec.ofNat 64 i)=B (3*t+i) := by
    intro i hi
    rw [h.x2,ptr_add]
    rw [byte_frame h.frame (fun r hr => by
      simp only [List.mem_singleton] at hr; subst r; exact hp.disj)
      (by have := hp.bound; omega_using [this]) (by omega_using [ht, hi]),hp.buf _ (by omega_using [ht, hi])]
  refine WP.mono (batch_ok s h.constants (by rw [h.keep.rd,h.keep.wr,h.x2]; exact hp.input16 t ht)
    (by rw [h.keep.wr,h.x3]; exact hp.output16 _ hl)
    (fun mask hm => by rw [h.keep.rd,h.keep.wr,h.keep.get .x16]; exact hp.tableRead mask hm)
    (fun mask hm => by
      rw [h.keep.get .x16,h.frame.read (r := ⟨s₀.gpr .x16+BitVec.ofNat 64 (16*mask),16⟩)
        (Region.contains_self _ 16)
        (by intro r hr; simp only [List.mem_singleton] at hr; subst r; exact hp.tableDisj mask hm)
        (by decide)]
      exact hp.tableData mask hm)) fun u hu => ?_
  have hA := acceptedValues_eq s hb
  have hL : RL initial B (t+4)=RL initial B t++acceptedValues s := by
    rw [RL,accN_add,Nat.zero_add,← List.append_assoc,hA]
  have hn : acceptedCount s≤8 := accepted_length _
  have hlen : (RL initial B (t+4)).length=(RL initial B t).length+acceptedCount s := by
    rw [hL,List.length_append,acceptedValues_length]
  have hm : maskAt s<256 := acceptanceMask_bound _
  refine ⟨(h.keep.trans hu.keep).mono (by decide),
    h.constants.of_v fun r hr => hu.other r (by revert r; decide),?_,?_,by rw [hu.keep.get .x5,h.x5],
    by rw [hu.keep.get .x15,h.x15],?_,?_⟩
  · rw [hu.input,h.x2]
    change bP+BitVec.ofNat 64 (3*t)+BitVec.ofNat 64 12=_
    rw [ptr_add]
    exact congrArg (fun k => bP+BitVec.ofNat 64 k) (by omega_using [])
  · rw [hu.output,h.x3,cAddr_add,hlen]
  · intro i hi hi256
    rw [hlen] at hi
    rw [hL,hu.mem,h.x3]
    show coeffAtW 16 (s.mem.write (aP+BitVec.ofNat 64 (2*(RL initial B t).length)) 16 _) aP i=_
    rw [coeffAtW16_write _ _ (by omega_using [hl]) hi256]
    have hco := h.coeffs
    generalize RL initial B t=L at *
    by_cases c : i<L.length
    · rw [ite_eq_right (by omega_using [c])]
      refine (hco i c hi256).trans ?_
      simp only [cvW,List.getD_eq_getElem?_getD,List.getElem?_append_left c]
    · have hk : i-L.length<acceptedCount s := by omega_using [hi, c]
      rw [ite_eq_left ⟨by omega_using [c],by omega_using [hi, hn]⟩,compact_half _ hm (by omega_using [hk, hn]),
        ite_eq_left (show _<(acceptedLanes (maskAt s)).length from hk)]
      have he : (acceptedValues s).getD (i-L.length) 0 =
          ofNat (vhalf (candidatesAt s) ((acceptedLanes (maskAt s)).getD (i-L.length) 0)).toNat := by
        simp only [acceptedValues,List.getD_eq_getElem?_getD,List.getElem?_map,
          List.getElem?_eq_getElem (show i-L.length<(acceptedLanes (maskAt s)).length from hk),
          Option.map_some,Option.getD_some]
      have hv := accepted_value_lt s hk
      have e : (L++acceptedValues s).getD i 0=(acceptedValues s).getD (i-L.length) 0 := by
        simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega_using [c] : L.length≤i)]
      rw [cvW,e,he,val_ofNat,Nat.mod_eq_of_lt hv]
      exact (BitVec.setWidth_eq _).symm.trans (BitVec.ofNat_toNat 16 _).symm
  · rw [hu.mem,h.x3]
    exact h.frame.trans (Frame.write (r := slotRegion aP) (Frame.refl _ _) (by simp) _
      (contains_off (by simp only [cs_eq, ite_true]; omega_using [hl]) (by decide)))

end VG.Proof.MlKem.AArch64.Rej8
