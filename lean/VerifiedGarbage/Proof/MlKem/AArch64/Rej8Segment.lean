module

public import VerifiedGarbage.Proof.Framework.AArch64.Taint
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Vector
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.MlKem.AArch64.Ntt16.Halves
import VerifiedGarbage.Proof.Rc4.AArch64.Vec
meta import VerifiedGarbage.Proof.Framework.AArch64.Taint
meta import VerifiedGarbage.Proof.MlKem.AArch64.Rej8Vector

/-! # A reusable rejection segment with an existing accepted prefix

The loop takes two eight-candidate steps at a time and stops once there are
256 coefficients. Its counter is cleared by a mask, not a branch, and the up
to 16 coefficients too many are cut off after the loop (`rejClamp`).
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Rej8
open VG VG.AArch64 VG.Proof.MlKem.AArch64 VG.Spec.MlKem VG.Proof.MlKem
open VG.Impl.MlKem.AArch64.Rej8
open VG.Proof.MlKem.AArch64.Sample (cvW)

/-! ## Functional correctness -/

private theorem sub_base (p a b : Addr) : (p+a)-(p+b)=a-b := by bv_omega

/-- The mask of the coefficients still missing. -/
private theorem next_mask : ∀ l<273,(BitVec.ofNat 64 (2*l)-BitVec.ofNat 64 512).sshiftRight 63 =
    if l<256 then BitVec.allOnes 64 else 0 := by decide +kernel

private theorem next_ok {initial : List Zq} {t r : Nat} {B : Nat → Byte} {bP aP : Addr}
    {s₀ s : State} (h : RunW initial B bP aP s₀ t r s) (hr : 8≤r) (hl : (RL initial B t).length<273) :
    WP isa (.block rejNext) s
      (RunW initial B bP aP s₀ t (if (RL initial B t).length<256 then r-8 else 0)) := by
  have hw : WP isa (.block rejNext) s fun u => Only [.x5,.x6] s u ∧
      (u.gpr .x5).toNat=if (RL initial B t).length<256 then r-8 else 0 := by
    refine wp_sub fun a ha ea => wp_asr (by decide) fun b hb eb => wp_subImm (by decide) fun c hc ec =>
      wp_and fun u hu eu => wp_nil ⟨(((ha.trans hb).trans hc).trans hu).mono (by decide),?_⟩
    have h6 : c.gpr .x6=if (RL initial B t).length<256 then BitVec.allOnes 64 else 0 := by
      rw [hc.get .x6,eb,ea,h.x3,h.x15]
      exact (congrArg (·.sshiftRight 63) (sub_base _ _ _)).trans (next_mask _ hl)
    have h5 : (c.gpr .x5).toNat=r-8 := by
      have e : (b.gpr .x5).toNat=r := by rw [hb.get .x5,ha.get .x5,h.x5]
      rw [ec,toNat_sub_n (by rw [e]; exact hr),e]
      rfl
    rw [eu,h6]
    split
    · rw [BitVec.and_allOnes,h5]
    · exact congrArg BitVec.toNat BitVec.and_zero
  refine WP.mono (WP.keepV (by rfl) hw) fun u ⟨⟨hk,x5⟩,hv⟩ => ?_
  exact ⟨(h.keep.trans hk.keep).mono (by decide),h.constants.of_v fun r _ => by rw [hv],
    by rw [hk.get .x2,h.x2],by rw [hk.get .x3,h.x3],x5,by rw [hk.get .x15,h.x15],
    by rw [hk.mem]; exact h.coeffs,by rw [hk.mem]; exact h.frame⟩

/-- One iteration of the loop. -/
def body : Prog isa := .seq (.block rejEight) (.seq (.block rejEight) (.block rejNext))

theorem RL_length {initial : List Zq} (B : Nat → Byte) (t k : Nat) :
    (RL initial B (t+k)).length≤(RL initial B t).length+2*k := by
  have := accN_length B (0+3*t) k
  rw [RL,accN_add,← List.append_assoc,List.length_append]
  exact Nat.add_le_add_left this _

theorem body_ok {initial : List Zq} {N t : Nat} {B : Nat → Byte} {bP aP : Addr}
    {s₀ s : State} (hp : EnvW N B bP aP s₀) (h : RunW initial B bP aP s₀ t (N-t) s) (ht : t+8≤N)
    (hl : (RL initial B t).length≤256) :
    WP isa body s (RunW initial B bP aP s₀ (t+8)
      (if (RL initial B (t+8)).length<256 then N-(t+8) else 0)) := by
  have l4 := RL_length (initial := initial) B t 4
  have l8 := RL_length (initial := initial) B t 8
  refine WP.seq (WP.mono (step_ok hp h (by omega_using [ht]) (by omega_using [hl])) fun a ha => ?_)
  refine WP.seq (WP.mono (step_ok hp ha (by omega_using [ht]) (by omega_using [hl, l4])) fun b hb => ?_)
  have hn := next_ok hb (by omega_using [ht]) (Nat.lt_of_le_of_lt l8 (by omega_using [hl]))
  rwa [Nat.sub_sub] at hn

/-- After the loop: all `N` chunks are done, or there are enough coefficients. -/
structure DoneW (initial : List Zq) (N : Nat) (B : Nat → Byte) (bP aP : Addr) (s₀ : State) (t : Nat)
    (u : State) : Prop where
  run : RunW initial B bP aP s₀ t 0 u
  le : t≤N
  len : (RL initial B t).length<273
  done : t=N ∨ 256≤(RL initial B t).length

/-- What the loop's condition says after an iteration. -/
private theorem body_next {initial : List Zq} {N t : Nat} {B : Nat → Byte} {bP aP : Addr}
    {s₀ u : State} (ht : t<N) (htm : t%8=0) (hm : N%8=0) (hl : (RL initial B t).length≤256)
    (h : RunW initial B bP aP s₀ (t+8) (if (RL initial B (t+8)).length<256 then N-(t+8) else 0) u) :
    if (RL initial B (t+8)).length<256 ∧ t+8<N then
      isa.eval (.nonzero .x .x5) u=some true ∧ RunW initial B bP aP s₀ (t+8) (N-(t+8)) u
    else isa.eval (.nonzero .x .x5) u=some false ∧ DoneW initial N B bP aP s₀ (t+8) u := by
  have l8 := RL_length (initial := initial) B t 8
  have ht8 : t+8≤N := by omega_using [ht, htm, hm]
  have hx := h.x5
  split
  · rename_i hc
    rw [ite_eq_left hc.1] at h hx
    exact ⟨by rw [eval_nonzero,ne_zero_iff,hx]; exact congrArg some (decide_eq_true (by omega_using [hc])),h⟩
  · rename_i hc
    have h0 : (if (RL initial B (t+8)).length<256 then N-(t+8) else 0)=0 := by
      split
      · rename_i h1; have := fun h2 => hc ⟨h1,h2⟩; omega_using [this]
      · rfl
    rw [h0] at h hx
    refine ⟨by rw [eval_nonzero,ne_zero_iff,hx]; rfl,h,ht8,by omega_using [hl, l8],?_⟩
    by_cases h1 : (RL initial B (t+8)).length<256
    · have := fun h2 => hc ⟨h1,h2⟩; exact .inl (by omega_using [this, ht8])
    · exact .inr (Nat.le_of_not_lt h1)

theorem iters_ok {initial : List Zq} {N : Nat} {B : Nat → Byte} {bP aP : Addr}
    {s₀ s : State} (hp : EnvW N B bP aP s₀) (hi : initial.length≤256) (hN : 0<N) (hm : N%8=0)
    (h : RunW initial B bP aP s₀ 0 N s) :
    WP isa (.loop body (.nonzero .x .x5)) s fun u => ∃ t,DoneW initial N B bP aP s₀ t u := by
  refine WP.loop (M := isa)
    (fun m u => ∃t,m=N-t ∧ t<N ∧ t%8=0 ∧ (RL initial B t).length≤256 ∧ RunW initial B bP aP s₀ t (N-t) u)
    ?_ N s ⟨0,rfl,hN,rfl,by simpa [RL,accN] using hi,h⟩
  rintro m u ⟨t,rfl,ht,htm,hl,hr⟩
  refine WP.mono (body_ok hp hr (by omega_using [ht, htm, hm]) hl) fun v hv => ?_
  have hn := body_next ht htm hm hl hv
  split at hn
  · rename_i hc
    exact .inr ⟨hn.1,N-(t+8),by omega_using [ht],t+8,rfl,hc.2,by omega_using [htm],
      Nat.le_of_lt hc.1,hn.2⟩
  · exact .inl ⟨hn.1,t+8,hn.2⟩

structure PostW (initial : List Zq) (N : Nat) (B : Nat → Byte) (aP : Addr) (s₀ u : State) :
    Prop where
  acc : AccW aP s₀ (sampleAfter initial B N) u
  keep : Keep (.x0::lRegs) s₀ u
  status : (u.gpr .x0).toNat=if (sampleAfter initial B N).length=256 then 1 else 0

/-- The cursor cut off at 256, and what is missing. -/
private theorem clamp_arith : ∀ l<273,
    let d := BitVec.ofNat 64 512-BitVec.ofNat 64 (2*l)
    let e := d.sshiftRight 63 &&& d
    BitVec.ofNat 64 (2*l)+e=BitVec.ofNat 64 (2*min 256 l) ∧ ((d-e)>>>1).toNat=256-min 256 l ∧
      ((((d-e)>>>1)-1#64)>>>63).toNat=if min 256 l=256 then 1 else 0 := by decide +kernel

/-- The end of the segment: the cursor cut off, and the status. -/
def finish : List Instr := rejClamp ++ [.subImm .x .x0 .x4 1,.lsr .x .x0 .x0 63]

theorem finish_ok {initial : List Zq} {N t : Nat} {B : Nat → Byte} {bP aP : Addr}
    {s₀ s : State} (hi : initial.length≤256) (h : DoneW initial N B bP aP s₀ t s) :
    WP isa (.block finish) s (PostW initial N B aP s₀) := by
  obtain ⟨hr,htN,hl,hd⟩ := h
  have hF : sampleAfter initial B N=(RL initial B t).take 256 := by
    have e : sampleAfter initial B t=(RL initial B t).take 256 :=
      (congrArg _ (Nat.zero_add t).symm).trans (sampleAfter_take hi B 0 t)
    rcases hd with rfl | hd
    · exact e
    · rw [← e]
      exact sampleAfter_full (by rw [e,List.length_take]; exact Nat.min_eq_left hd) N htN
  have hlen : (sampleAfter initial B N).length=min 256 (RL initial B t).length := by
    rw [hF,List.length_take]
  obtain ⟨a3,a4,a0⟩ := clamp_arith _ hl
  refine wp_sub fun a ha ea => wp_asr (by decide) fun b hb eb => wp_and fun c hc ec =>
    wp_add fun d hd ed => wp_sub fun e he ee => wp_lsr (by decide) fun f hf ef =>
    wp_subImm (by decide) fun g hg eg => wp_lsr (by decide) fun u hu eu => wp_nil ?_
  have hk := ((((((ha.trans hb).trans hc).trans hd).trans he).trans hf).trans hg).trans hu
  have v4 : a.gpr .x4=BitVec.ofNat 64 512-BitVec.ofNat 64 (2*(RL initial B t).length) := by
    rw [ea,hr.x3,hr.x15]; exact sub_base _ _ _
  have v6 : c.gpr .x6=(a.gpr .x4).sshiftRight 63 &&& a.gpr .x4 := by rw [ec,eb,hb.get .x4]
  have v3 : u.gpr .x3=cAddr true aP (min 256 (RL initial B t).length) := by
    rw [hu.get .x3,hg.get .x3,hf.get .x3,he.get .x3,ed,hc.get .x3,hb.get .x3,ha.get .x3,hr.x3,v6,v4]
    exact (BitVec.add_assoc _ _ _).trans (congrArg (aP + ·) a3)
  have w4 : f.gpr .x4=(a.gpr .x4-c.gpr .x6)>>>1 := by
    rw [ef,ee,hd.get .x4,hd.get .x6,hc.get .x4,hb.get .x4]
  refine ⟨⟨hk.rd.trans hr.keep.rd,hk.wr.trans hr.keep.wr,hk.sp.trans hr.keep.sp,?_,?_,?_,?_,?_⟩,
    (hr.keep.trans hk.keep).mono (by decide),?_⟩
  · rw [hlen]; exact Nat.min_le_left _ _
  · rw [hlen]; exact v3
  · rw [hlen,hu.get .x4,hg.get .x4,w4,v6,v4]; exact a4
  · intro i hi
    rw [hlen] at hi
    rw [hk.mem,hr.coeffs i (by omega_using [hi]) (by omega_using [hi]),hF]
    simp only [cvW,List.getD_eq_getElem?_getD,List.getElem?_take_of_lt (show i<256 by omega_using [hi])]
  · rw [hk.mem]; exact hr.frame
  · rw [hlen,eu,eg,w4,v6,v4]; exact a0

theorem EnvW.transfer {N : Nat} {B : Nat → Byte} {bP aP : Addr} {s u : State}
    (h : EnvW N B bP aP s) (hm : u.mem=s.mem) (hr : u.rd=s.rd) (hw : u.wr=s.wr)
    (h16 : u.gpr .x16=s.gpr .x16) : EnvW N B bP aP u := by
  refine ⟨?_,h.disj,h.bound,?_,?_,?_,?_,?_⟩
  · simpa only [hm] using h.buf
  · simpa only [hr,hw] using h.input16
  · simpa only [hw] using h.output16
  · simpa only [hr,hw,h16] using h.tableRead
  · simpa only [hm,h16] using h.tableData
  · simpa only [h16] using h.tableDisj

structure EntryW (initial : List Zq) (N : Nat) (B : Nat → Byte) (bP aP : Addr) (s : State) :
    Prop where
  env : EnvW N B bP aP s
  constants : Constants s
  len : initial.length≤256
  coeffs : CoeffsW s.mem aP initial
  x2 : s.gpr .x2=bP
  x3 : s.gpr .x3=cAddr true aP initial.length
  x4 : (s.gpr .x4).toNat=256-initial.length
  x5 : (s.gpr .x5).toNat=N

/-- The end of the polynomial. -/
def start : List Instr := [.addShift .lsl .x .x15 .x3 .x4 1]

theorem start_ok {initial : List Zq} {N : Nat} {B : Nat → Byte} {bP aP : Addr} {s : State}
    (h : EntryW initial N B bP aP s) : WP isa (.block start) s (RunW initial B bP aP s 0 N) := by
  have hw : WP isa (.block start) s fun u => Only [.x15] s u ∧ u.gpr .x15=cAddr true aP 256 := by
    refine wp_addLsl (by decide) fun u hu eu => wp_nil ⟨hu,?_⟩
    have hl := h.len
    have h4 : s.gpr .x4 <<< 1=BitVec.ofNat 64 (cs true*(256-initial.length)) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_lsl_n (by rw [h.x4]; omega_using []),h.x4,BitVec.toNat_ofNat]
      simp only [cs_eq,ite_true]
      omega_using []
    rw [eu,h.x3,h4,cAddr_add]
    exact congrArg (cAddr true aP) (by omega_using [hl])
  refine WP.mono (WP.keepV (by rfl) hw) fun u ⟨⟨hk,x15⟩,hv⟩ => ?_
  have hL : RL initial B 0=initial := List.append_nil _
  refine ⟨hk.keep.mono (by decide),h.constants.of_v fun r _ => by rw [hv],
    by rw [hk.get .x2,h.x2]; exact (ptr_zero _).symm,by rw [hk.get .x3,h.x3,hL],by rw [hk.get .x5,h.x5],
    x15,?_,by rw [hk.mem]; exact Frame.refl _ _⟩
  rw [hL,hk.mem]
  exact fun i hi _ => h.coeffs i hi

theorem rejLoop_eq : rejLoop=.seq (.block start) (.seq (.loop body (.nonzero .x .x5)) (.block finish)) := rfl

theorem segment_ok {initial : List Zq} {N : Nat} {B : Nat → Byte} {bP aP : Addr} {s : State}
    (h : EntryW initial N B bP aP s) (hN : 0<N) (hm : N%8=0) :
    WP isa rejLoop s (PostW initial N B aP s) := by
  rw [rejLoop_eq]
  exact WP.seq (WP.mono (start_ok h) fun a ha =>
    WP.seq (WP.mono (iters_ok h.env h.len hN hm ha) fun b ⟨_,hb⟩ => finish_ok h.len hb))

/-! ## Timing: it depends only on the public candidates and cursors -/

theorem probe_ct : ConstantTime isa (fun _ => True)
    (VG.AArch64.Taint.Agree (Taint.ofRegs [.x2])) (.block probeCode) :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x2])
    (fun _ _ _ _ h => h) (by taint_decide)

theorem storeAdvance_ct : ConstantTime isa (fun _ => True)
    (VG.AArch64.Taint.Agree (Taint.ofRegs [.x3,.x7])) (.block (storeCode++advanceCode)) :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs [.x3,.x7])
    (fun _ _ _ _ h => h) (by taint_decide)

theorem start_ct : ConstantTime isa (fun _ => True) (VG.AArch64.Taint.Agree (Taint.ofRegs [])) (.block start) :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs []) (fun _ _ _ _ h => h) (by taint_decide)

theorem next_ct : ConstantTime isa (fun _ => True) (VG.AArch64.Taint.Agree (Taint.ofRegs [])) (.block rejNext) :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs []) (fun _ _ _ _ h => h) (by taint_decide)

theorem finish_ct : ConstantTime isa (fun _ => True) (VG.AArch64.Taint.Agree (Taint.ofRegs [])) (.block finish) :=
  VG.Taint.constantTime (A := taint) (Taint.ofRegs []) (fun _ _ _ _ h => h) (by taint_decide)

/-- Code whose timing needs nothing but the stack pointer. -/
private theorem relCT_quiet {c : List Instr} {P : State → State → Prop}
    (h : ConstantTime isa (fun _ => True) (VG.AArch64.Taint.Agree (Taint.ofRegs [])) (.block c))
    (hsp : ∀ s u,P s u → s.sp=u.sp) : RelCT isa P (.block c) (fun _ _ => True) :=
  fun s u tr ur s' u' hp es eu => ⟨h s u tr ur s' u' trivial trivial
    ⟨hsp s u hp,by simp [Taint.ofRegs,RegSet.mem_ofList]⟩ es eu,trivial⟩

/-- Each run's postcondition, beside equal timing. -/
private theorem relCT_post {c : Prog isa} {P : State → State → Prop} {Q R : State → Prop}
    (h : RelCT isa P c (fun _ _ => True)) (hs : ∀ s u,P s u → WP isa c s Q)
    (hu : ∀ s u,P s u → WP isa c u R) : RelCT isa P c (fun s u => Q s ∧ R u) := by
  intro s u tr ur s' u' hp es eu
  obtain ⟨_,a,ea,ha⟩ := hs s u hp
  obtain ⟨_,b,eb,hb⟩ := hu s u hp
  obtain ⟨_,rfl⟩ := Exec.det es ea
  obtain ⟨_,rfl⟩ := Exec.det eu eb
  exact ⟨(h s u tr ur _ _ hp es eu).1,ha,hb⟩

structure BatchPublic (s t : State) : Prop where
  cs : Constants s
  ct : Constants t
  candidates : candidatesAt s=candidatesAt t
  rs : InRegions (s.rd++s.wr) (s.gpr .x2) 16
  rt : InRegions (t.rd++t.wr) (t.gpr .x2) 16
  sp : s.sp=t.sp
  x2 : s.gpr .x2=t.gpr .x2
  x3 : s.gpr .x3=t.gpr .x3
  table : s.gpr .x16=t.gpr .x16

theorem batch_relCT : RelCT isa BatchPublic (.block rejEight) (fun _ _ => True) := by
  rw [show (.block rejEight : Prog isa)=.block (probeCode++(storeCode++advanceCode)) from rfl]
  apply RelCT.block_append
  intro s t tr ur s' t' hp es et
  cases es with
  | @seq _ _ _ a _ tr₁ tr₂ ep er =>
    cases et with
    | @seq _ _ _ b _ ur₁ ur₂ fp fr =>
      have htr := probe_ct s t tr₁ ur₁ a b trivial trivial
        ⟨hp.sp,fun r hr => by
          have hr' : r=.x2 := by simpa only [Taint.ofRegs,RegSet.mem_ofList,List.mem_singleton] using hr
          subst r; exact hp.x2⟩ ep fp
      obtain ⟨_,a',epa,ha⟩ := probe_ok s hp.cs hp.rs
      obtain ⟨_,b',fpb,hb⟩ := probe_ok t hp.ct hp.rt
      obtain ⟨_,rfl⟩ := Exec.det ep epa
      obtain ⟨_,rfl⟩ := Exec.det fp fpb
      have hm : maskAt s=maskAt t := congrArg acceptanceMask hp.candidates
      have hrest := storeAdvance_ct a b tr₂ ur₂ s' t' trivial trivial
        ⟨ha.keep.sp.trans (hp.sp.trans hb.keep.sp.symm),fun r hr => by
          have hr' : r=.x3 ∨ r=.x7 := by
            simpa only [Taint.ofRegs,RegSet.mem_ofList,List.mem_cons,List.not_mem_nil,or_false] using hr
          rcases hr' with rfl|rfl
          · rw [ha.keep.get .x3,hb.keep.get .x3,hp.x3]
          · rw [ha.index,hb.index,hp.table,hm]⟩ er fr
      exact ⟨by rw [htr,hrest],trivial⟩

theorem candidates_eq {s u : State} (h2 : s.gpr .x2=u.gpr .x2)
    (h : ∀i<12,s.mem (s.gpr .x2+BitVec.ofNat 64 i)=u.mem (u.gpr .x2+BitVec.ofNat 64 i)) :
    candidatesAt s=candidatesAt u := by
  apply Ntt16.vhalf_ext
  intro e he
  rw [candidatesAt,candidatesAt,parsed_candidate _ _ he,parsed_candidate _ _ he,candidate,candidate]
  have hr : s.mem.read (s.gpr .x2+BitVec.ofNat 64 (3*(e/2))) 3 =
      u.mem.read (u.gpr .x2+BitVec.ofNat 64 (3*(e/2))) 3 := by
    rw [←h2]
    apply Mem.read_congr
    intro i hi
    simp only [ptr_add]
    have hh := h (3*(e/2)+i) (by omega_using [he, hi])
    rwa [←h2] at hh
  rw [hr]


theorem run_candidates {initial : List Zq} {N t r : Nat} {B : Nat → Byte} {bP aP : Addr}
    {s₀ u₀ s u : State} (ps : EnvW N B bP aP s₀) (pu : EnvW N B bP aP u₀)
    (hs : RunW initial B bP aP s₀ t r s) (hu : RunW initial B bP aP u₀ t r u)
    (ht : t+4≤N) : candidatesAt s=candidatesAt u := by
  apply candidates_eq (by rw [hs.x2,hu.x2])
  intro i hi
  rw [hs.x2,hu.x2,ptr_add]
  rw [byte_frame hs.frame (fun r hr => by
      simp only [List.mem_singleton] at hr; subst r; exact ps.disj)
      (by have := ps.bound; omega_using [this]) (by omega_using [ht, hi]),ps.buf _ (by omega_using [ht, hi])]
  rw [byte_frame hu.frame (fun r hr => by
      simp only [List.mem_singleton] at hr; subst r; exact pu.disj)
      (by have := pu.bound; omega_using [this]) (by omega_using [ht, hi]),pu.buf _ (by omega_using [ht, hi])]

/-- Two runs at the same place. -/
def PairW (initial : List Zq) (B : Nat → Byte) (bP aP : Addr) (s₀ u₀ : State) (t r : Nat) (s u : State) :
    Prop := RunW initial B bP aP s₀ t r s ∧ RunW initial B bP aP u₀ t r u

theorem PairW.sp {initial : List Zq} {t r : Nat} {B : Nat → Byte} {bP aP : Addr} {s₀ u₀ s u : State}
    (h : PairW initial B bP aP s₀ u₀ t r s u) (hsp : s₀.sp=u₀.sp) : s.sp=u.sp :=
  h.1.keep.sp.trans (hsp.trans h.2.keep.sp.symm)

theorem step_relCT {initial : List Zq} {N t r : Nat} {B : Nat → Byte} {bP aP : Addr}
    {s₀ u₀ : State} (ps : EnvW N B bP aP s₀) (pu : EnvW N B bP aP u₀)
    (hsp : s₀.sp=u₀.sp) (htab : s₀.gpr .x16=u₀.gpr .x16) (ht : t+4≤N)
    (hl : (RL initial B t).length≤264) :
    RelCT isa (PairW initial B bP aP s₀ u₀ t r) (.block rejEight) (PairW initial B bP aP s₀ u₀ (t+4) r) :=
  relCT_post (RelCT.mono batch_relCT (fun s u h => ⟨h.1.constants,h.2.constants,
      run_candidates ps pu h.1 h.2 ht,by rw [h.1.keep.rd,h.1.keep.wr,h.1.x2]; exact ps.input16 t ht,
      by rw [h.2.keep.rd,h.2.keep.wr,h.2.x2]; exact pu.input16 t ht,h.sp hsp,by rw [h.1.x2,h.2.x2],
      by rw [h.1.x3,h.2.x3],by rw [h.1.keep.get .x16,h.2.keep.get .x16,htab]⟩) (fun _ _ h => h))
    (fun _ _ h => step_ok ps h.1 ht hl) (fun _ _ h => step_ok pu h.2 ht hl)

theorem body_relCT {initial : List Zq} {N t : Nat} {B : Nat → Byte} {bP aP : Addr}
    {s₀ u₀ : State} (ps : EnvW N B bP aP s₀) (pu : EnvW N B bP aP u₀)
    (hsp : s₀.sp=u₀.sp) (htab : s₀.gpr .x16=u₀.gpr .x16) (ht : t+8≤N)
    (hl : (RL initial B t).length≤256) :
    RelCT isa (PairW initial B bP aP s₀ u₀ t (N-t)) body (PairW initial B bP aP s₀ u₀ (t+8)
      (if (RL initial B (t+8)).length<256 then N-(t+8) else 0)) := by
  have l4 := RL_length (initial := initial) B t 4
  refine relCT_post (RelCT.seq (step_relCT ps pu hsp htab (by omega_using [ht]) (by omega_using [hl]))
    (RelCT.seq (step_relCT ps pu hsp htab (by omega_using [ht]) (by omega_using [hl, l4]))
      (relCT_quiet next_ct fun _ _ h => h.sp hsp)))
    (fun _ _ h => body_ok ps h.1 ht hl) (fun _ _ h => body_ok pu h.2 ht hl)

theorem iters_relCT {initial : List Zq} {N : Nat} {B : Nat → Byte} {bP aP : Addr}
    {s₀ u₀ : State} (ps : EnvW N B bP aP s₀) (pu : EnvW N B bP aP u₀)
    (hsp : s₀.sp=u₀.sp) (htab : s₀.gpr .x16=u₀.gpr .x16) (hi : initial.length≤256) (hN : 0<N)
    (hm : N%8=0) :
    RelCT isa (PairW initial B bP aP s₀ u₀ 0 N) (.loop body (.nonzero .x .x5))
      (fun s u => ∃ t,PairW initial B bP aP s₀ u₀ t 0 s u) := by
  let I := fun m s u => ∃t,m=N-t ∧ t<N ∧ t%8=0 ∧ (RL initial B t).length≤256 ∧
    PairW initial B bP aP s₀ u₀ t (N-t) s u
  refine RelCT.mono (RelCT.loop I ?_ N)
    (fun _ _ h => ⟨0,rfl,hN,rfl,by simpa [RL,accN] using hi,h⟩) (fun _ _ h => h)
  intro m s u tr ur s' u' hp es eu
  obtain ⟨t,rfl,ht,htm,hl,hp⟩ := hp
  obtain ⟨htr,hs,hu⟩ := body_relCT ps pu hsp htab (by omega_using [ht, htm, hm]) hl s u tr ur s' u' hp es eu
  have ns := body_next ht htm hm hl hs
  have nu := body_next ht htm hm hl hu
  refine ⟨htr,?_⟩
  split at ns
  · rename_i hc
    rw [ite_eq_left hc] at nu
    exact ⟨ns.1.trans nu.1.symm,fun h => (by rw [ns.1] at h; cases h),fun _ =>
      ⟨N-(t+8),by omega_using [ht],t+8,rfl,hc.2,by omega_using [htm],Nat.le_of_lt hc.1,ns.2,nu.2⟩⟩
  · rename_i hc
    rw [ite_eq_right hc] at nu
    exact ⟨ns.1.trans nu.1.symm,fun _ => ⟨t+8,ns.2.run,nu.2.run⟩,fun h => by rw [ns.1] at h; cases h⟩

theorem segment_relCT {initial : List Zq} {N : Nat} {B : Nat → Byte} {bP aP : Addr}
    {s u : State} (hs : EntryW initial N B bP aP s) (hu : EntryW initial N B bP aP u)
    (hsp : s.sp=u.sp) (htab : s.gpr .x16=u.gpr .x16) (hN : 0<N) (hm : N%8=0) :
    RelCT isa (fun a b => a=s ∧ b=u) rejLoop
      (fun a b => PostW initial N B aP s a ∧ PostW initial N B aP u b) := by
  refine relCT_post ?_ (fun _ _ h => by rw [h.1]; exact segment_ok hs hN hm)
    (fun _ _ h => by rw [h.2]; exact segment_ok hu hN hm)
  rw [rejLoop_eq]
  refine RelCT.seq (R := PairW initial B bP aP s u 0 N)
    (relCT_post (relCT_quiet start_ct fun _ _ h => by rw [h.1,h.2,hsp])
      (fun _ _ h => by rw [h.1]; exact start_ok hs) (fun _ _ h => by rw [h.2]; exact start_ok hu)) ?_
  exact RelCT.seq (iters_relCT hs.env hu.env hsp htab hs.len hN hm)
    (relCT_quiet finish_ct fun _ _ ⟨_,h⟩ => h.sp hsp)

end VG.Proof.MlKem.AArch64.Rej8
