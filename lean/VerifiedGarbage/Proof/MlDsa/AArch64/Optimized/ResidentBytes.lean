module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.ResidentMemory
public import VerifiedGarbage.Proof.Sha3.AArch64.Neon.Pair
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Simd64
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem64
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset

/-! ## From `ResidentBody.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Resident
open VG VG.AArch64
open VG.Proof.Sha3.AArch64.Neon (Pairs)

/-- The inline body including public address and counter advancement. -/
theorem bodyWith_ok (core : Core) {s : State} {a b : Addr} {ra rb : Reg} {n : Nat}
    {A B : Spec.Sha3.State} (hn : n ≤ 10) (hp : Pairs s A B)
    (ha : s.gpr ra = a) (hb : s.gpr rb = b)
    (ha6 : ra ≠ .x6) (ha7 : ra ≠ .x7) (ha16 : (ra ≠ .x16 ∧ ra ≠ .x17)) (ha28 : ra ≠ .x28)
    (hb6 : rb ≠ .x6) (hb7 : rb ≠ .x7) (hb16 : (rb ≠ .x16 ∧ rb ≠ .x17)) (hb28 : rb ≠ .x28)
    (hab : ra ≠ rb)
    (hd : (Region.mk a (16*n+8)).Disjoint ⟨b,16*n+8⟩)
    (hwa : ∀ i < n, InRegions s.wr (a+BitVec.ofNat 64 (16*i)) 16)
    (hwb : ∀ i < n, InRegions s.wr (b+BitVec.ofNat 64 (16*i)) 16)
    (hwal : InRegions s.wr (a+BitVec.ofNat 64 (16*n)) 8)
    (hwbl : InRegions s.wr (b+BitVec.ofNat 64 (16*n)) 8)
    (htab : VG.Proof.Sha3.AArch64.Sha3.Vector.RcTable s (s.gpr .x15)) :
    WP isa (.seq core.code
      (.block (Impl.MlDsa.AArch64.Optimized.Resident.squeeze (2*n+1) ra rb ++
        ([.addImm .x ra ra (8*(2*n+1)),.addImm .x rb rb (8*(2*n+1)),
          .subImm .x .x28 .x28 1] : List Instr)))) s fun t =>
      Pairs t (Spec.Sha3.keccakF A) (Spec.Sha3.keccakF B) ∧
      RateBlock t.mem a n (Spec.Sha3.keccakF A) ∧
      RateBlock t.mem b n (Spec.Sha3.keccakF B) ∧
      Frame [⟨a,16*n+8⟩,⟨b,16*n+8⟩] s.mem t.mem ∧
      t.gpr ra = a+BitVec.ofNat 64 (16*n+8) ∧
      t.gpr rb = b+BitVec.ofNat 64 (16*n+8) ∧
      t.gpr .x28 = s.gpr .x28-1 ∧
      (∀ r, r ≠ ra → r ≠ rb → r ≠ .x28 → r ≠ .x6 → r ≠ .x7 → (r ≠ .x16 ∧ r ≠ .x17) →
        t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
  rw [show 8*(2*n+1)=16*n+8 by omega_using []]
  apply WP.seq
  refine WP.mono (core.correct hp htab) ?_
  intro u hu
  rw [WP.block_append_iff]
  refine WP.mono (squeeze_ok hn hu.2
    ((hu.1.gpr ra ha16.1 ha16.2).trans ha) ((hu.1.gpr rb hb16.1 hb16.2).trans hb)
    ha6 ha7 hb6 hb7 hd
    (by simpa only [hu.1.wr] using hwa) (by simpa only [hu.1.wr] using hwb)
    (by simpa only [hu.1.wr] using hwal) (by simpa only [hu.1.wr] using hwbl)) ?_
  intro v hv
  refine WP.mono (advance_ok (rate := 16*n+8) (by omega_using [hn]) hab ha28 hb28) ?_
  intro t ht
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [ht.2.2.2.2.1]
    exact hv.2.1 i hi
  · simpa only [ht.2.2.2.2.2.1] using hv.2.2.1
  · simpa only [ht.2.2.2.2.2.1] using hv.2.2.2.1
  · simpa only [ht.2.2.2.2.2.1,hu.1.mem] using hv.2.2.2.2
  · rw [ht.1,hv.1.gpr ra ha6 ha7,hu.1.gpr ra ha16.1 ha16.2,ha]
  · rw [ht.2.1,hv.1.gpr rb hb6 hb7,hu.1.gpr rb hb16.1 hb16.2,hb]
  · rw [ht.2.2.1,hv.1.gpr .x28 (by decide) (by decide),hu.1.gpr .x28 (by decide) (by decide)]
  · intro r hra hrb hr28 hr6 hr7 hr16
    exact (ht.2.2.2.1 r hra hrb hr28).trans ((hv.1.gpr r hr6 hr7).trans (hu.1.gpr r hr16.1 hr16.2))
  · exact ht.2.2.2.2.2.2.1.trans (hv.1.rd.trans hu.1.rd)
  · exact ht.2.2.2.2.2.2.2.1.trans (hv.1.wr.trans hu.1.wr)
  · exact ht.2.2.2.2.2.2.2.2.trans (hv.1.sp.trans hu.1.sp)

end VG.Proof.MlDsa.AArch64.Optimized.Resident

end

/-! ## From `ResidentStream.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Resident
open VG VG.AArch64
open VG.Proof.Sha3.AArch64.Neon (Pairs)

structure StreamState (s₀ : State) (T a b : Addr) (n blocks : Nat) (ra rb : Reg)
    (A B : Spec.Sha3.State) (j : Nat) (s : State) : Prop where
  bound : j ≤ blocks
  pairs : Pairs s (permuted A j) (permuted B j)
  outA : StreamOutput s.mem a n j A
  outB : StreamOutput s.mem b n j B
  frame : Frame [⟨a,(16*n+8)*blocks⟩,⟨b,(16*n+8)*blocks⟩,⟨T,384⟩] s₀.mem s.mem
  ptrA : s.gpr ra = a+BitVec.ofNat 64 ((16*n+8)*j)
  ptrB : s.gpr rb = b+BitVec.ofNat 64 ((16*n+8)*j)
  count : s.gpr .x28 = BitVec.ofNat 64 (blocks-j)
  gpr : ∀ r, r ≠ ra → r ≠ rb → r ≠ .x28 → r ≠ .x6 → r ≠ .x7 → (r ≠ .x16 ∧ r ≠ .x17) → r ≠ .x15 → s.gpr r=s₀.gpr r
  rd : s.rd=s₀.rd
  wr : s.wr=s₀.wr
  sp : s.sp=s₀.sp
  ptrT : s.gpr .x15=T
  tbl : VG.Proof.Sha3.AArch64.Sha3.Vector.RcTable s T

/-- One iteration extends both exact output streams and decreases the public
remaining-block count. -/
theorem streamStepWith_ok (core : Core) {s₀ s : State} {T a b : Addr} {n blocks j : Nat} {ra rb : Reg}
    {A B : Spec.Sha3.State} (hn : n ≤ 10) (hblocks : blocks < 65536)
    (hj : j < blocks) (h : StreamState s₀ T a b n blocks ra rb A B j s)
    (ha6 : ra ≠ .x6) (ha7 : ra ≠ .x7) (ha16 : (ra ≠ .x16 ∧ ra ≠ .x17)) (ha28 : ra ≠ .x28)
    (hb6 : rb ≠ .x6) (hb7 : rb ≠ .x7) (hb16 : (rb ≠ .x16 ∧ rb ≠ .x17)) (hb28 : rb ≠ .x28)
    (hab : ra ≠ rb)
    (hd : (Region.mk a ((16*n+8)*blocks)).Disjoint ⟨b,(16*n+8)*blocks⟩)
    (hwa : ∀ j < blocks, ∀ i < n,
      InRegions s₀.wr ((a+BitVec.ofNat 64 ((16*n+8)*j))+BitVec.ofNat 64 (16*i)) 16)
    (hwb : ∀ j < blocks, ∀ i < n,
      InRegions s₀.wr ((b+BitVec.ofNat 64 ((16*n+8)*j))+BitVec.ofNat 64 (16*i)) 16)
    (hwal : ∀ j < blocks,
      InRegions s₀.wr ((a+BitVec.ofNat 64 ((16*n+8)*j))+BitVec.ofNat 64 (16*n)) 8)
    (hwbl : ∀ j < blocks,
      InRegions s₀.wr ((b+BitVec.ofNat 64 ((16*n+8)*j))+BitVec.ofNat 64 (16*n)) 8)
    (ha15 : ra ≠ .x15) (hb15 : rb ≠ .x15)
    (hTa : (Region.mk T 384).Disjoint ⟨a,(16*n+8)*blocks⟩)
    (hTb : (Region.mk T 384).Disjoint ⟨b,(16*n+8)*blocks⟩) :
    WP isa (.seq core.code
      (.block (Impl.MlDsa.AArch64.Optimized.Resident.squeeze (2*n+1) ra rb ++
        ([.addImm .x ra ra (8*(2*n+1)),.addImm .x rb rb (8*(2*n+1)),
          .subImm .x .x28 .x28 1] : List Instr)))) s
      (StreamState s₀ T a b n blocks ra rb A B (j+1)) := by
  have sub (p : Addr) :
      (Region.mk (p+BitVec.ofNat 64 ((16*n+8)*j)) (16*n+8)).Sub
        ⟨p,(16*n+8)*blocks⟩ := by
    apply Offset.sub_base
    simpa only [Nat.mul_succ] using Nat.mul_le_mul_left (16*n+8) hj
  refine WP.mono (bodyWith_ok core hn h.pairs h.ptrA h.ptrB ha6 ha7 ha16 ha28 hb6 hb7 hb16 hb28 hab
    ((hd.sub_left (sub a)).sub_right (sub b))
    (by simpa only [h.wr] using hwa j hj) (by simpa only [h.wr] using hwb j hj)
    (by simpa only [h.wr] using hwal j hj) (by simpa only [h.wr] using hwbl j hj)
    (by rw [h.ptrT]; exact h.tbl)) ?_
  intro t ht
  have hout := StreamOutput.append hn hj (by omega_using [hblocks]) hd h.outA h.outB ht.2.1 ht.2.2.1 ht.2.2.2.1
  have h15 : t.gpr .x15 = s.gpr .x15 :=
    ht.2.2.2.2.2.2.2.1 .x15 ha15.symm hb15.symm (by decide) (by decide) (by decide) (by decide)
  refine ⟨by omega_using [hj],ht.1,hout.1,hout.2,?_,?_,?_,?_,?_,ht.2.2.2.2.2.2.2.2.1.trans h.rd,
    ht.2.2.2.2.2.2.2.2.2.1.trans h.wr,ht.2.2.2.2.2.2.2.2.2.2.trans h.sp,h15.trans h.ptrT,
    h.tbl.frame ht.2.2.2.1 (fun r hr => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl
      exacts [hTa.sub_right (sub a), hTb.sub_right (sub b)])
      ht.2.2.2.2.2.2.2.2.1 ht.2.2.2.2.2.2.2.2.2.1⟩
  · apply h.frame.trans
    apply ht.2.2.2.1.sub
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_,by simp,sub a⟩
    · exact ⟨_,by simp,sub b⟩
  · simpa only [BitVec.add_assoc,BitVec.ofNat_add_ofNat,Nat.mul_add,Nat.mul_one] using ht.2.2.2.2.1
  · simpa only [BitVec.add_assoc,BitVec.ofNat_add_ofNat,Nat.mul_add,Nat.mul_one] using ht.2.2.2.2.2.1
  · rw [ht.2.2.2.2.2.2.1,h.count]
    have he : blocks-j = blocks-(j+1)+1 := by omega_using [hj]
    rw [he,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ (1 : BitVec 64)
  · intro r hra hrb hr28 hr6 hr7 hr16 hr15
    exact (ht.2.2.2.2.2.2.2.1 r hra hrb hr28 hr6 hr7 hr16).trans
      (h.gpr r hra hrb hr28 hr6 hr7 hr16 hr15)

/-- The resident loop terminates after the public number of blocks and writes
both complete streams, without reloading or spilling either Keccak state. -/
theorem streamLoopWith_ok (core : Core) {s₀ s : State} {T a b : Addr} {n blocks start : Nat} {ra rb : Reg}
    {A B : Spec.Sha3.State} (hn : n ≤ 10) (hblocks : blocks < 65536)
    (hstart : start < blocks) (h : StreamState s₀ T a b n blocks ra rb A B start s)
    (ha6 : ra ≠ .x6) (ha7 : ra ≠ .x7) (ha16 : (ra ≠ .x16 ∧ ra ≠ .x17)) (ha28 : ra ≠ .x28)
    (hb6 : rb ≠ .x6) (hb7 : rb ≠ .x7) (hb16 : (rb ≠ .x16 ∧ rb ≠ .x17)) (hb28 : rb ≠ .x28)
    (hab : ra ≠ rb)
    (hd : (Region.mk a ((16*n+8)*blocks)).Disjoint ⟨b,(16*n+8)*blocks⟩)
    (hwa : ∀ j < blocks, ∀ i < n,
      InRegions s₀.wr ((a+BitVec.ofNat 64 ((16*n+8)*j))+BitVec.ofNat 64 (16*i)) 16)
    (hwb : ∀ j < blocks, ∀ i < n,
      InRegions s₀.wr ((b+BitVec.ofNat 64 ((16*n+8)*j))+BitVec.ofNat 64 (16*i)) 16)
    (hwal : ∀ j < blocks,
      InRegions s₀.wr ((a+BitVec.ofNat 64 ((16*n+8)*j))+BitVec.ofNat 64 (16*n)) 8)
    (hwbl : ∀ j < blocks,
      InRegions s₀.wr ((b+BitVec.ofNat 64 ((16*n+8)*j))+BitVec.ofNat 64 (16*n)) 8)
    (ha15 : ra ≠ .x15) (hb15 : rb ≠ .x15)
    (hTa : (Region.mk T 384).Disjoint ⟨a,(16*n+8)*blocks⟩)
    (hTb : (Region.mk T 384).Disjoint ⟨b,(16*n+8)*blocks⟩) :
    WP isa (.loop (.seq core.code
      (.block (Impl.MlDsa.AArch64.Optimized.Resident.squeeze (2*n+1) ra rb ++
        ([.addImm .x ra ra (8*(2*n+1)),.addImm .x rb rb (8*(2*n+1)),
          .subImm .x .x28 .x28 1] : List Instr)))) (.nonzero .x .x28)) s
      (StreamState s₀ T a b n blocks ra rb A B blocks) := by
  let Inv : Nat → State → Prop := fun left t => ∃ j, j < blocks ∧ left=blocks-j ∧
    StreamState s₀ T a b n blocks ra rb A B j t
  refine WP.loop (M := isa) Inv (fun left t ⟨j,hj,hl,ht⟩ => ?_) (blocks-start) s ⟨start,hstart,rfl,h⟩
  refine WP.mono (streamStepWith_ok core hn hblocks hj ht ha6 ha7 ha16 ha28 hb6 hb7 hb16 hb28 hab
    hd hwa hwb hwal hwbl ha15 hb15 hTa hTb) ?_
  intro u hu
  by_cases hend : j+1=blocks
  · left
    refine ⟨?_,hend ▸ hu⟩
    simp only [eval,State.read,Size.bits,BitVec.setWidth_eq,hu.count,hend,Nat.sub_self]
    rfl
  · right
    refine ⟨?_,blocks-(j+1),by omega_using [hj, hl],j+1,by omega_using [hj, hend],rfl,hu⟩
    have hv : BitVec.ofNat 64 (blocks-(j+1)) ≠ 0 := by
      intro he
      have he' := congrArg BitVec.toNat he
      change (blocks-(j+1)) % 2^64 = 0 at he'
      have hb : blocks-(j+1) < 2^64 := by omega_using [hblocks]
      rw [Nat.mod_eq_of_lt hb] at he'
      omega_using [hj, hend, he']
    simp only [eval,State.read,Size.bits,BitVec.setWidth_eq,hu.count]
    simp only [Option.some.injEq,bne_iff_ne]
    exact hv

/-- Complete resident stream, including initialization of its public counter
and of the table of the round constants, at `T`. -/
theorem streamWith_ok (core : Core) {s : State} {T a b : Addr} {n blocks : Nat} {ra rb base : Reg}
    {A B : Spec.Sha3.State} (hn : n ≤ 10) (hblocks : blocks < 65536) (hpos : 0 < blocks)
    (hp : Pairs s A B) (ha : s.gpr ra=a) (hb : s.gpr rb=b)
    (ha6 : ra ≠ .x6) (ha7 : ra ≠ .x7) (ha16 : (ra ≠ .x16 ∧ ra ≠ .x17)) (ha28 : ra ≠ .x28)
    (hb6 : rb ≠ .x6) (hb7 : rb ≠ .x7) (hb16 : (rb ≠ .x16 ∧ rb ≠ .x17)) (hb28 : rb ≠ .x28)
    (hab : ra ≠ rb)
    (hd : (Region.mk a ((16*n+8)*blocks)).Disjoint ⟨b,(16*n+8)*blocks⟩)
    (hwa : ∀ j < blocks, ∀ i < n,
      InRegions s.wr ((a+BitVec.ofNat 64 ((16*n+8)*j))+BitVec.ofNat 64 (16*i)) 16)
    (hwb : ∀ j < blocks, ∀ i < n,
      InRegions s.wr ((b+BitVec.ofNat 64 ((16*n+8)*j))+BitVec.ofNat 64 (16*i)) 16)
    (hwal : ∀ j < blocks,
      InRegions s.wr ((a+BitVec.ofNat 64 ((16*n+8)*j))+BitVec.ofNat 64 (16*n)) 8)
    (hwbl : ∀ j < blocks,
      InRegions s.wr ((b+BitVec.ofNat 64 ((16*n+8)*j))+BitVec.ofNat 64 (16*n)) 8)
    (ha15 : ra ≠ .x15) (hb15 : rb ≠ .x15)
    (hTa : (Region.mk T 384).Disjoint ⟨a,(16*n+8)*blocks⟩)
    (hTb : (Region.mk T 384).Disjoint ⟨b,(16*n+8)*blocks⟩)
    (hbase : base ≠ .x28) (hT : s.gpr base + BitVec.ofNat 64 7296 = T)
    (hwT16 : ∀ r < 24, InRegions s.wr (T + BitVec.ofNat 64 (16 * r)) 16) :
    WP isa (Impl.MlDsa.AArch64.Optimized.Resident.streamWith core.code (2*n+1) blocks ra rb base) s
      (StreamState s T a b n blocks ra rb A B blocks) := by
  unfold Impl.MlDsa.AArch64.Optimized.Resident.streamWith
  rw [ite_eq_right (by omega_using [hpos])]
  apply WP.seq
  let t := s.write .x .x28 (BitVec.ofNat 64 blocks)
  have he : isa.exec (.movz .x .x28 (BitVec.ofNat 16 blocks) 0) s = some t := by
    simp only [isa,reduceExec,Size.bits,Nat.mul_zero,show (0 : Nat)<64 by decide,ite_true,
      BitVec.shiftLeft_zero]
    have hv : BitVec.setWidth 64 (BitVec.ofNat 16 blocks) = BitVec.ofNat 64 blocks := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hblocks]
    rw [hv]
  have h28 : t.gpr .x28 = BitVec.ofNat 64 blocks := by
    simp only [t,RegUpd.gpr_write_self,Size.bits,BitVec.setWidth_eq]
  have ht : ∀ r, r ≠ .x28 → t.gpr r = s.gpr r := fun r hr => by
    simp only [t,RegUpd.gpr_write,hr,ite_false]
  simp only [List.cons_append, List.nil_append]
  refine WP.block_cons_iff.mpr ⟨t,he,?_⟩
  refine VG.Proof.Sha3.AArch64.wp_addImm (by decide) fun t₁ d₁ => VG.Proof.Sha3.AArch64.wp_addImm (by decide) fun t₂ d₂ => ?_
  have v₂ : t₂.v = t.v := d₂.vec.trans d₁.vec
  have m₂ : t₂.mem = t.mem := d₂.mem.trans d₁.mem
  have rd₂ : t₂.rd = t.rd := d₂.rd.trans d₁.rd
  have wr₂ : t₂.wr = t.wr := d₂.wr.trans d₁.wr
  have sp₂ : t₂.sp = t.sp := d₂.sp.trans d₁.sp
  have g₂ : ∀ g, g ≠ .x15 → t₂.gpr g = t.gpr g := fun g hg => (d₂.other g hg).trans (d₁.other g hg)
  have hT₂ : t₂.gpr .x15 = T := by
    rw [d₂.gpr, d₁.gpr, ht base hbase, Offset.add_add, ← hT]; rfl
  refine WP.mono (VG.Proof.Sha3.AArch64.Sha3.Vector.rcStore_ok (T := T) (by decide) (by decide) (by decide)
    (by rw [hT₂, BitVec.add_zero]) (by rw [wr₂]; exact hwT16)) fun u ⟨gu,vu,rdu,wru,spu,fu,tu⟩ => ?_
  have hu : ∀ r, r ≠ .x16 → r ≠ .x15 → r ≠ .x28 → u.gpr r = s.gpr r := fun r h16 h15 h28 => by
    rw [gu r h16, g₂ r h15, ht r h28]
  apply streamLoopWith_ok core hn hblocks hpos ?_ ha6 ha7 ha16 ha28 hb6 hb7 hb16 hb28 hab hd hwa hwb hwal hwbl
    ha15 hb15 hTa hTb
  refine ⟨Nat.zero_le _,?_,?_,?_,?_,?_,?_,?_,?_,by rw [rdu,rd₂]; rfl,by rw [wru,wr₂]; rfl,
    by rw [spu,sp₂]; rfl,by rw [gu .x15 (by decide), hT₂],tu⟩
  · intro i hi; rw [vu _ (by revert i; decide), v₂]; exact hp i hi
  · intro i hi; omega
  · intro i hi; omega
  · have : t₂.mem = s.mem := m₂
    rw [← this]
    exact fu.mono (by intro r hr; simp only [List.mem_singleton] at hr; subst r; simp)
  · rw [hu ra ha16.1 ha15 ha28, ha, Nat.mul_zero, BitVec.add_zero]
  · rw [hu rb hb16.1 hb15 hb28, hb, Nat.mul_zero, BitVec.add_zero]
  · rw [gu .x28 (by decide), g₂ .x28 (by decide), h28, Nat.sub_zero]
  · intro r _ _ hr28 _ _ hr16 hr15
    exact hu r hr16.1 hr15 hr28

end VG.Proof.MlDsa.AArch64.Optimized.Resident

end

end

/-! ## From `ResidentPair.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Resident
open VG VG.AArch64
open VG.Proof.Sha3.AArch64.Neon (PairAt pairR wordAddr)

/-- Five SHAKE256 blocks with one initial state load and one final state store.
This is an internal fragment; its enclosing sampler saves the ABI registers. -/
theorem maskPairWith_ok (core : Core) {s : State} {p a b T : Addr} {rp ra rb base : Reg} {A B : Spec.Sha3.State}
    (hp : PairAt s.mem p A B) (hrp : s.gpr rp=p) (ha : s.gpr ra=a) (hb : s.gpr rb=b)
    (hra : rp ≠ ra) (hrb : rp ≠ rb) (hr28 : rp ≠ .x28)
    (hr6 : rp ≠ .x6) (hr7 : rp ≠ .x7) (hr16 : (rp ≠ .x16 ∧ rp ≠ .x17))
    (ha6 : ra ≠ .x6) (ha7 : ra ≠ .x7) (ha16 : (ra ≠ .x16 ∧ ra ≠ .x17)) (ha28 : ra ≠ .x28)
    (hb6 : rb ≠ .x6) (hb7 : rb ≠ .x7) (hb16 : (rb ≠ .x16 ∧ rb ≠ .x17)) (hb28 : rb ≠ .x28)
    (hab : ra ≠ rb)
    (hd : (Region.mk a 680).Disjoint ⟨b,680⟩)
    (hpa : (Region.mk a 680).Disjoint (pairR p))
    (hpb : (Region.mk b 680).Disjoint (pairR p))
    (hin : ∀ i < 25, InRegions (s.rd++s.wr) (wordAddr p i) 16)
    (hw : ∀ i < 25, InRegions s.wr (wordAddr p i) 16)
    (hwa : ∀ j < 5, ∀ i < 8, InRegions s.wr ((a+BitVec.ofNat 64 (136*j))+BitVec.ofNat 64 (16*i)) 16)
    (hwb : ∀ j < 5, ∀ i < 8, InRegions s.wr ((b+BitVec.ofNat 64 (136*j))+BitVec.ofNat 64 (16*i)) 16)
    (hwal : ∀ j < 5, InRegions s.wr ((a+BitVec.ofNat 64 (136*j))+BitVec.ofNat 64 128) 8)
    (hwbl : ∀ j < 5, InRegions s.wr ((b+BitVec.ofNat 64 (136*j))+BitVec.ofNat 64 128) 8)
    (hrp15 : rp ≠ .x15) (ha15 : ra ≠ .x15) (hb15 : rb ≠ .x15)
    (hbase : base ≠ .x28) (hT : s.gpr base + BitVec.ofNat 64 7296 = T)
    (hwT16 : ∀ r < 24, InRegions s.wr (T + BitVec.ofNat 64 (16 * r)) 16)
    (hTa : (Region.mk T 384).Disjoint ⟨a,680⟩) (hTb : (Region.mk T 384).Disjoint ⟨b,680⟩) :
    WP isa (Impl.MlDsa.AArch64.Optimized.Resident.maskPairWith core.code rp ra rb base) s fun t =>
      PairAt t.mem p (permuted A 5) (permuted B 5) ∧
      StreamOutput t.mem a 8 5 A ∧ StreamOutput t.mem b 8 5 B ∧
      Frame [⟨a,680⟩,⟨b,680⟩,pairR p,⟨T,384⟩] s.mem t.mem ∧
      (∀ r, r ≠ ra → r ≠ rb → r ≠ .x28 → r ≠ .x6 → r ≠ .x7 → (r ≠ .x16 ∧ r ≠ .x17) → r ≠ .x15 → t.gpr r=s.gpr r) ∧
      t.rd=s.rd ∧ t.wr=s.wr ∧ t.sp=s.sp := by
  unfold Impl.MlDsa.AArch64.Optimized.Resident.maskPairWith
  apply WP.seq
  refine WP.mono (VG.Proof.Sha3.AArch64.Neon.load_ok hrp hp hin) ?_
  intro u hu
  apply WP.seq
  refine WP.mono (streamWith_ok core (n := 8) (blocks := 5) (by decide) (by decide) (by decide) hu.2
    (by rw [hu.1.gpr]; exact ha) (by rw [hu.1.gpr]; exact hb)
    ha6 ha7 ha16 ha28 hb6 hb7 hb16 hb28 hab hd
    (by simpa only [hu.1.wr] using hwa) (by simpa only [hu.1.wr] using hwb)
    (by simpa only [hu.1.wr] using hwal) (by simpa only [hu.1.wr] using hwbl)
    ha15 hb15 hTa hTb hbase (by rw [hu.1.gpr]; exact hT)
    (by simpa only [hu.1.wr] using hwT16)) ?_
  intro v hv
  refine WP.mono (VG.Proof.Sha3.AArch64.Neon.store_ok (p := p) (r := rp)
    (by rw [hv.gpr rp hra hrb hr28 hr6 hr7 hr16 hrp15,hu.1.gpr]; exact hrp) hv.pairs
    (by simpa only [hv.wr,hu.1.wr] using hw)) ?_
  intro t ht
  refine ⟨ht.2.1,?_,?_,?_,?_,ht.1.rd.trans (hv.rd.trans hu.1.rd),
    ht.1.wr.trans (hv.wr.trans hu.1.wr),ht.1.sp.trans (hv.sp.trans hu.1.sp)⟩
  · intro i hi
    refine (hv.outA i hi).keep (by decide) ht.2.2 ?_
    intro r hr
    have he : r=pairR p := by simpa only [List.mem_singleton] using hr
    subst r
    exact hpa.sub_left (Offset.sub_base a (by omega_using [hi]))
  · intro i hi
    refine (hv.outB i hi).keep (by decide) ht.2.2 ?_
    intro r hr
    have he : r=pairR p := by simpa only [List.mem_singleton] using hr
    subst r
    exact hpb.sub_left (Offset.sub_base b (by omega_using [hi]))
  · have hfirst : Frame [⟨a,680⟩,⟨b,680⟩,pairR p,⟨T,384⟩] s.mem v.mem := by
      have h := hv.frame.mono (rs' := [⟨a,680⟩,⟨b,680⟩,pairR p,⟨T,384⟩]) (by
        intro r hr
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr ⊢
        rcases hr with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h)))
      simpa only [hu.1.mem] using h
    exact hfirst.trans (ht.2.2.mono (by intro r hr; simp only [List.mem_singleton] at hr; subst r; simp))
  · intro r h1 h2 h3 h4 h5 h6 h7
    rw [ht.1.gpr,hv.gpr r h1 h2 h3 h4 h5 h6 h7,hu.1.gpr]

end VG.Proof.MlDsa.AArch64.Optimized.Resident

end

/-! ## From `ResidentBytes.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.Resident
open VG VG.AArch64

/-- The vectorized rate block has the same little-endian words as scalar
SHAKE serialization. -/
theorem RateBlock.word {m : Mem} {a : Addr} {n : Nat} {A : Spec.Sha3.State}
    (h : RateBlock m a n A) {i : Nat} (hi : i < 2*n+1) :
    m.readW (a+BitVec.ofNat 64 (8*i)) 64 = A[i]! := by
  by_cases he : i = 2*n
  · subst i
    simpa only [show 8*(2*n)=16*n by omega_using []] using h.2
  · have hp := h.1 (i/2) (by omega_using [hi, he])
    have hv := congrArg (fun v => vdword v (i%2)) hp
    rw [vdword_read16 _ _ (by omega_using [])] at hv
    rcases (show i%2=0 ∨ i%2=1 by omega_using []) with hm | hm
    · rw [hm,vdword_ofVDwords_0] at hv
      simpa only [BitVec.add_assoc,BitVec.ofNat_add_ofNat,
        show 16*(i/2)+8*0=8*i by omega_using [hm],show 2*(i/2)=i by omega_using [hm]] using hv
    · rw [hm,vdword_ofVDwords_1] at hv
      simpa only [BitVec.add_assoc,BitVec.ofNat_add_ofNat,
        show 16*(i/2)+8*1=8*i by omega_using [hm],show 2*(i/2)+1=i by omega_using [hm]] using hv

/-- The caller's byte parser sees exactly the specification's state bytes. -/
theorem RateBlock.byte {m : Mem} {a : Addr} {n : Nat} {A : Spec.Sha3.State}
    (h : RateBlock m a n A) {j : Nat} (hj : j < 16*n+8) :
    m (a+BitVec.ofNat 64 j) = VG.Proof.Sha3.byteOf A j := by
  have hw := h.word (i := j/8) (by omega_using [hj])
  have he := congrArg (fun v : BitVec 64 => v.extractLsb' (8*(j%8)) 8) hw
  change (m.read (a+BitVec.ofNat 64 (8*(j/8))) 8).extractLsb' (8*(j%8)) 8 = _ at he
  rw [Mem.extractLsb'_read m _ (by omega_using [])] at he
  rw [BitVec.add_assoc,← BitVec.ofNat_add,show 8*(j/8)+j%8=j by omega_using []] at he
  exact he

theorem permuted_eq_iterF (A : Spec.Sha3.State) (j : Nat) :
    permuted A j = VG.Proof.Sha3.iterF j A := by
  induction j with
  | zero => rfl
  | succ j ih => rw [permuted,VG.Proof.Sha3.iterF_succ,ih]

/-- Complete byte serialization agrees with the SHAKE specification, starting
with the first resident permutation. The caller supplies the absorbed state. -/
theorem StreamOutput.byte {m : Mem} {a : Addr} {n blocks : Nat} {A : Spec.Sha3.State}
    (h : StreamOutput m a n blocks A) (hn : n ≤ 10) {j : Nat}
    (hj : j < (16*n+8)*blocks) :
    m (a+BitVec.ofNat 64 j) =
      (Spec.Sha3.squeezeBlocks (16*n+8) (Spec.Sha3.keccakF A) blocks)[j]'(by
        rw [VG.Proof.Sha3.length_squeezeBlocks (by omega_using [hn])]; exact hj) := by
  have hk : j/(16*n+8) < blocks := (Nat.div_lt_iff_lt_mul (by omega_using [])).mpr (by simpa only [Nat.mul_comm] using hj)
  have hb := (h _ hk).byte (j := j%(16*n+8)) (Nat.mod_lt _ (by omega_using []))
  rw [BitVec.add_assoc,← BitVec.ofNat_add,Nat.div_add_mod] at hb
  rw [hb,VG.Proof.Sha3.getElem_squeezeBlocks (by omega_using []) (by omega_using [hn]),permuted_eq_iterF,
    VG.Proof.Sha3.iterF_keccakF]

end VG.Proof.MlDsa.AArch64.Optimized.Resident

end
