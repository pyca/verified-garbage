module

public import VerifiedGarbage.Proof.Camellia.AArch64.Serial.Lookup
public import VerifiedGarbage.Proof.Camellia.AArch64.Serial.Rounds
public import VerifiedGarbage.Proof.Camellia.AArch64.Serial.State
public import VerifiedGarbage.Proof.Camellia.Common
public import VerifiedGarbage.Spec.Camellia.Ctr
import VerifiedGarbage.Proof.Camellia.CtrCipher
import VerifiedGarbage.Proof.Camellia.Layout
import VerifiedGarbage.Proof.Camellia.SerialPure
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem
import VerifiedGarbage.Proof.Framework.AArch64.Tbl
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Bswap
import VerifiedGarbage.Proof.Framework.Interleave
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Sm4.AArch64.Imm
import VerifiedGarbage.Proof.Sm4.AArch64.Serial.Load
import VerifiedGarbage.Proof.Sm4.AArch64.Serial.Lookup

/-! # Loading and whitening the serial core's two 64-bit halves -/

@[expose] public section
namespace VG.Proof.Camellia.AArch64.Serial
open VG VG.AArch64 VG.AArch64.RegUpd
open VG.Impl.Camellia.AArch64.Serial

theorem loadBE_run {s : State} {r : Reg} {off : Nat}
    (hoff : off % 8 = 0 ∧ off < 32768)
    (hr : InRegions (s.rd ++ s.wr) (s.gpr .x5+BitVec.ofNat 64 off) 8) :
    ∃ t, runBlock isa (loadBE r off) s = some t ∧
      t.gpr r = rev64 (s.mem.readW (s.gpr .x5+BitVec.ofNat 64 off) 64) ∧
      (∀ q, q ≠ r → t.gpr q = s.gpr q) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.v = s.v := by
  let a := s.write .x r (s.mem.readW (s.gpr .x5+BitVec.ofNat 64 off) 64)
  let t := a.write .x r (rev64 (a.read .x r))
  refine ⟨t,?_,?_,fun q hq => ?_,rfl,rfl,rfl,rfl,rfl⟩
  · rw [loadBE,runBlock_cons,exec_ldr_x hoff hr,runStep_some,runBlock_cons,
      exec_rev,runStep_some,runBlock_nil]
  · simp only [t,a,gpr_write_self,State.read,Size.bits,BitVec.setWidth_eq]
  · simp only [t,a,gpr_write_of_ne _ _ _ hq]

theorem xorKey_run {s : State} {r : Reg} {k : Nat}
    (hr : r ≠ .x10) (hk : k < 34)
    (hread : InRegions (s.rd ++ s.wr) (s.gpr .x2+BitVec.ofNat 64 (256+8*k)) 8) :
    ∃ t, runBlock isa (xorKey r k) s = some t ∧
      t.gpr r = s.gpr r ^^^ keyWord s k ∧
      (∀ q, q ≠ r → q ≠ .x10 → t.gpr q = s.gpr q) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.v = s.v := by
  let a := s.write .x .x10 (s.mem.readW (s.gpr .x2+BitVec.ofNat 64 (256+8*k)) 64)
  let b := a.write .x .x10 (rev64 (a.read .x .x10))
  let t := b.write .x r (b.read .x r ^^^ b.read .x .x10)
  refine ⟨t,?_,?_,?_,rfl,rfl,rfl,rfl,rfl⟩
  · rw [xorKey,runBlock_cons,exec_ldr_x ⟨by omega_using [],by omega_using [hk]⟩ hread,runStep_some,
      runBlock_cons,exec_rev,runStep_some]
    rfl
  · simp only [t,b,a,gpr_write_self,State.read,Size.bits,BitVec.setWidth_eq,gpr_write_of_ne _ _ _ hr,keyWord]
  · intro q hqr hq10
    simp only [t,b,a,gpr_write_of_ne _ _ _ hqr,gpr_write_of_ne _ _ _ hq10]

theorem loadBlock_run (s : State)
    (hr : ∀ off ∈ [256,264,768,776],
      InRegions (s.rd ++ s.wr) (s.gpr .x5+BitVec.ofNat 64 off) 8) :
    ∃ t, runBlock isa loadBlock s = some t ∧
      halves t = (rev64 (s.mem.readW (s.gpr .x5+BitVec.ofNat 64 768) 64) ^^^ keyWord t 0,
        rev64 (s.mem.readW (s.gpr .x5+BitVec.ofNat 64 776) 64) ^^^ keyWord t 1) ∧
      t.gpr .x2 = s.gpr .x5 ∧
      (∀ r, r ∉ [.x2,.x6,.x7,.x10] → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.v = s.v := by
  let z := s.write .x .x2 (s.gpr .x5)
  have ze : runBlock isa [.addImm .x .x2 .x5 0] s = some z := by
    rw [runBlock_cons,exec_addImm_x (by decide),runStep_some,runBlock_nil]
    simp only [z,State.read,Size.bits,BitVec.setWidth_eq,show ∀ x : BitVec 64, x+BitVec.ofNat 64 0 = x from
      fun x => BitVec.add_zero x]
  have zg : ∀ q, q ≠ .x2 → z.gpr q = s.gpr q := fun q hq => gpr_write_of_ne _ _ _ hq
  have z2 : z.gpr .x2 = s.gpr .x5 := by simp only [z,gpr_write_self,BitVec.setWidth_eq]
  obtain ⟨a,ae,av,ag,am,ard,awr,asp,avec⟩ :=
    loadBE_run (s := z) (r := .x6) (off := 768) ⟨by decide,by decide⟩ (by rw [zg _ (by decide)]; exact hr 768 (by decide))
  have ar : InRegions (a.rd ++ a.wr) (a.gpr .x5+BitVec.ofNat 64 776) 8 := by
    rw [ard,awr,ag _ (by decide),zg _ (by decide)]
    exact hr 776 (by decide)
  obtain ⟨b,be,bv,bg,bm,brd,bwr,bsp,bvec⟩ := loadBE_run (r := .x7) ⟨by decide,by decide⟩ ar
  have b2 : b.gpr .x2 = s.gpr .x5 := by rw [bg _ (by decide),ag _ (by decide),z2]
  have br : InRegions (b.rd ++ b.wr) (b.gpr .x2+BitVec.ofNat 64 (256+8*0)) 8 := by
    rw [brd,bwr,ard,awr,b2]
    exact hr 256 (by decide)
  obtain ⟨c,ce,cv,cg,cm,crd,cwr,csp,cvec⟩ := xorKey_run (r := .x6) (by decide) (by decide) br
  have c2 : c.gpr .x2 = b.gpr .x2 := cg _ (by decide) (by decide)
  have cr : InRegions (c.rd ++ c.wr) (c.gpr .x2+BitVec.ofNat 64 (256+8*1)) 8 := by
    rw [crd,cwr,brd,bwr,ard,awr,c2,b2]
    exact hr 264 (by decide)
  obtain ⟨d,de,dv,dg,dm,drd,dwr,dsp,dvec⟩ := xorKey_run (r := .x7) (by decide) (by decide) cr
  have d2 : d.gpr .x2 = c.gpr .x2 := dg _ (by decide) (by decide)
  have kb : keyWord b = keyWord d := by funext j; simp only [keyWord,d2,c2,dm,cm]
  have kc : keyWord c = keyWord d := by funext j; simp only [keyWord,d2,dm]
  refine ⟨d,?_,?_,d2.trans (c2.trans b2),?_,dm.trans (cm.trans (bm.trans am)),
    drd.trans (crd.trans (brd.trans ard)),dwr.trans (cwr.trans (bwr.trans awr)),
    dsp.trans (csp.trans (bsp.trans asp)),dvec.trans (cvec.trans (bvec.trans avec))⟩
  · rw [loadBlock,VG.Interleave.runBlock_append,VG.Interleave.runBlock_append,VG.Interleave.runBlock_append,
      VG.Interleave.runBlock_append,ze,Option.bind_some,ae,Option.bind_some,be,Option.bind_some,ce,Option.bind_some,de]
  · simp only [halves]
    rw [dg .x6 (by decide) (by decide),dv,cv,bg .x6 (by decide),av,
      cg .x7 (by decide) (by decide),bv,kb,kc,ag .x5 (by decide),zg .x5 (by decide),am]
    rfl
  · intro r hn
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
    rw [dg _ hn.2.2.1 hn.2.2.2,cg _ hn.2.1 hn.2.2.2,bg _ hn.2.2.1,ag _ hn.2.1,zg _ hn.1]

/-- The two big-endian words in the block buffer are exactly the decoded block. -/
theorem decoded_halves (m : Mem) (p : Addr) :
    (Spec.Camellia.decodeBlock (Spec.Camellia.blockAt m p) >>> 64).setWidth 64 =
      rev64 (m.readW p 64) ∧
    (Spec.Camellia.decodeBlock (Spec.Camellia.blockAt m p)).setWidth 64 =
      rev64 (m.readW (p+BitVec.ofNat 64 8) 64) := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · rw [readBE,VG.Proof.Camellia.getLsbD_wordAt _ _ hi]
    have h := congrArg (fun b : Byte => b.getLsbD (i%8))
      (VG.Proof.Camellia.byteOf_hi (Spec.Camellia.blockAt m p) (i := 7-i/8) (by omega_using []))
    simp only [VG.Proof.Camellia.byteOf,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,
      show i%8 < 8 by omega_using [],decide_true,Bool.true_and,
      show 56-8*(7-i/8)+i%8=i by omega_using [hi],Spec.Camellia.blockAt,Vector.getElem_ofFn] at h
    simpa only [BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,
      hi,decide_true,Bool.true_and,Spec.Camellia.blockAt] using h
  · rw [readBE,VG.Proof.Camellia.getLsbD_wordAt _ _ hi]
    have h := congrArg (fun b : Byte => b.getLsbD (i%8))
      (VG.Proof.Camellia.byteOf_lo (Spec.Camellia.blockAt m p) (i := 7-i/8) (by omega_using []))
    simp only [VG.Proof.Camellia.byteOf,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,
      show i%8 < 8 by omega_using [],decide_true,Bool.true_and,
      show 56-8*(7-i/8)+i%8=i by omega_using [hi],Spec.Camellia.blockAt,Vector.getElem_ofFn] at h
    rw [VG.Offset.add_add]
    simpa only [show 8+(7-i/8)=8+7-i/8 by omega_using [hi],
      BitVec.getLsbD_setWidth,hi,decide_true,Bool.true_and,Spec.Camellia.blockAt] using h

theorem storeBlock_run (s : State)
    (hw0 : InRegions s.wr (s.gpr .x5+BitVec.ofNat 64 768) 8)
    (hw1 : InRegions s.wr (s.gpr .x5+BitVec.ofNat 64 776) 8) :
    ∃ t, runBlock isa storeBlock s = some t ∧
      t.mem.readW (s.gpr .x5+BitVec.ofNat 64 768) 64 = rev64 (s.gpr .x7) ∧
      t.mem.readW (s.gpr .x5+BitVec.ofNat 64 776) 64 = rev64 (s.gpr .x6) ∧
      (∀ r, r ≠ .x6 → r ≠ .x7 → t.gpr r = s.gpr r) ∧
      Frame [⟨s.gpr .x5+BitVec.ofNat 64 768,16⟩] s.mem t.mem ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.v = s.v := by
  let a := s.write .x .x7 (rev64 (s.read .x .x7))
  let b := a.write .x .x6 (rev64 (a.read .x .x6))
  let c := { b with mem := b.mem.writeW (b.gpr .x5+BitVec.ofNat 64 768) (b.gpr .x7) }
  let t := { c with mem := c.mem.writeW (c.gpr .x5+BitVec.ofNat 64 776) (c.gpr .x6) }
  have base : b.gpr .x5 = s.gpr .x5 := by
    simp only [b,a,gpr_write,↓reduceIte,reduceCtorEq]
  have mem : t.mem = (s.mem.writeW (s.gpr .x5+BitVec.ofNat 64 768) (rev64 (s.gpr .x7))).writeW
      (s.gpr .x5+BitVec.ofNat 64 776) (rev64 (s.gpr .x6)) := by
    simp only [t,c,b,a,State.read,Size.bits,gpr_write,BitVec.setWidth_eq,
      mem_write,↓reduceIte,reduceCtorEq]
  refine ⟨t,?_,?_,?_,?_,?_,rfl,rfl,rfl,rfl⟩
  · rw [storeBlock,runBlock_cons,exec_rev,runStep_some,runBlock_cons,exec_rev,runStep_some,
      runBlock_cons,exec_str_x ⟨by decide,by decide⟩ (by rw [base]; exact hw0),runStep_some,
      runBlock_cons,exec_str_x ⟨by decide,by decide⟩ (by change InRegions c.wr _ _; rw [show c.gpr .x5 = s.gpr .x5 from base]; exact hw1),
      runStep_some,runBlock_nil]
  · rw [mem,Mem.readW_writeW_sep (VG.Offset.disjoint (s.gpr .x5)
      (Or.inl (by decide : 768+8 ≤ 776)) (by decide) (by decide)) (by decide),
      Mem.readW_writeW_self64]
  · rw [mem,Mem.readW_writeW_self64]
  · intro r h6 h7
    simp only [t,c,b,a,gpr_write_of_ne _ _ _ h6,gpr_write_of_ne _ _ _ h7]
  · rw [mem]
    apply Frame.trans
      (VG.Proof.Camellia.frame_writeW _ (Region.sub_prefix (by decide : 8 ≤ 16)))
    apply VG.Proof.Camellia.frame_writeW
    rw [← VG.Offset.add_add (s.gpr .x5) 768 8]
    exact VG.Offset.sub_base _ (by decide : 8+8 ≤ 16)

/-- Two stored little-endian words represent the standard big-endian output block. -/
theorem stored_bytes {m : Mem} {p : Addr} {hi lo : BitVec 64}
    (h0 : m.readW p 64 = rev64 hi)
    (h1 : m.readW (p+BitVec.ofNat 64 8) 64 = rev64 lo) :
    Spec.Aes.bytesAt m p 16 = (Spec.Camellia.encodeBlock (hi ++ lo)).toList := by
  apply List.ext_getElem (by simp [Spec.Aes.bytesAt])
  intro i hi16 hi'
  have hn : i < 16 := by simpa [Spec.Aes.bytesAt] using hi16
  simp only [Spec.Aes.bytesAt,List.getElem_map,List.getElem_range,Vector.getElem_toList]
  rw [VG.Proof.Camellia.encodeBlock_getElem _ _ hn]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  by_cases h : i < 8
  · simp only [h,ite_true]
    have b : m (p+BitVec.ofNat 64 i) = (m.readW p 64).extractLsb' (8*i) 8 := by
      change m (p+BitVec.ofNat 64 i) = (m.read p 8).extractLsb' (8*i) 8
      exact (Mem.extractLsb'_read m p h).symm
    rw [h0] at b
    rw [b]
    simp only [BitVec.getLsbD_extractLsb',hj,decide_true,Bool.true_and]
    change (byteRev64 hi).getLsbD (8*i+j) = _
    rw [byteRev64_getLsbD _ (by omega_using [hj, h]),VG.Proof.Camellia.getLsbD_byteOf _ h hj]
    congr 1 <;> omega_using [hj]
  · simp only [h,ite_false]
    have b : m (p+BitVec.ofNat 64 8+BitVec.ofNat 64 (i-8)) =
        (m.readW (p+BitVec.ofNat 64 8) 64).extractLsb' (8*(i-8)) 8 := by
      change m _ = (m.read (p+BitVec.ofNat 64 8) 8).extractLsb' (8*(i-8)) 8
      exact (Mem.extractLsb'_read m _ (by omega_using [hn] : i-8 < 8)).symm
    rw [h1,VG.Offset.add_add,show 8+(i-8)=i by omega_using [h]] at b
    rw [b]
    simp only [BitVec.getLsbD_extractLsb',hj,decide_true,Bool.true_and]
    change (byteRev64 lo).getLsbD (8*(i-8)+j) = _
    rw [byteRev64_getLsbD _ (by omega_using [hn, hj]),VG.Proof.Camellia.getLsbD_byteOf _ (by omega_using [hn]) hj]
    congr 1 <;> omega_using [hj]

theorem whitening_run {s : State}
    (hr : ∀ j < 34, InRegions (s.rd ++ s.wr) (s.gpr .x2+BitVec.ofNat 64 (256+8*j)) 8)
    (hw0 : InRegions s.wr (s.gpr .x5+BitVec.ofNat 64 768) 8)
    (hw1 : InRegions s.wr (s.gpr .x5+BitVec.ofNat 64 776) 8) :
    ∃ t, runBlock isa whitening s = some t ∧
      Spec.Aes.bytesAt t.mem (s.gpr .x5+BitVec.ofNat 64 768) 16 =
        (Spec.Camellia.encodeBlock ((s.gpr .x7 ^^^ keyWord s 8) ++
          (s.gpr .x6 ^^^ keyWord s 9))).toList ∧
      (∀ r, r ∉ written → t.gpr r = s.gpr r) ∧
      Frame [⟨s.gpr .x5+BitVec.ofNat 64 768,16⟩] s.mem t.mem ∧
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
  obtain ⟨a,ae,av,ag,am,ard,awr,asp,_⟩ := xorKey_run (r := .x7) (by decide) (by decide) (hr 8 (by decide))
  have ar : InRegions (a.rd ++ a.wr) (a.gpr .x2+BitVec.ofNat 64 (256+8*9)) 8 := by
    rw [ard,awr,ag _ (by decide) (by decide)]
    exact hr 9 (by decide)
  obtain ⟨b,be,bv,bg,bm,brd,bwr,bsp,_⟩ := xorKey_run (r := .x6) (by decide) (by decide) ar
  have bbase : b.gpr .x5 = s.gpr .x5 := (bg _ (by decide) (by decide)).trans (ag _ (by decide) (by decide))
  obtain ⟨t,te,t0,t1,tg,tf,trd,twr,tsp,_⟩ := storeBlock_run b
    (by rw [bwr,awr,bbase]; exact hw0) (by rw [bwr,awr,bbase]; exact hw1)
  have out := stored_bytes (p := b.gpr .x5+BitVec.ofNat 64 768) t0
    (by rw [VG.Offset.add_add]; exact t1)
  refine ⟨t,?_,?_,?_,?_,trd.trans (brd.trans ard),twr.trans (bwr.trans awr),tsp.trans (bsp.trans asp)⟩
  · rw [whitening,VG.Interleave.runBlock_append,VG.Interleave.runBlock_append,
      ae,Option.bind_some,be,Option.bind_some,te]
  · rw [bbase,bg .x7 (by decide) (by decide),av,bv,ag .x6 (by decide) (by decide)] at out
    simpa only [keyWord,am,ag .x2 (by decide) (by decide)] using out
  · intro r hn
    simp only [written,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
    rw [tg _ hn.1 hn.2.1,bg _ hn.1 hn.2.2.2.1,ag _ hn.2.1 hn.2.2.2.1]
  · simpa only [bbase,bm,am] using tf

end VG.Proof.Camellia.AArch64.Serial

end

/-! ### `Camellia.AArch64.Serial.Body`, which only this module used -/

section

/-! ### `Camellia.AArch64.Serial.Kernel`, which only this module used -/

section

/-! # Composition of the serial core's read-only arithmetic kernel -/

@[expose] public section
namespace VG.Proof.Camellia.AArch64.Serial
open VG VG.AArch64 VG.Impl.Camellia.AArch64.Serial

structure Stable (s t : State) : Prop where
  regs : ∀ r, r ∉ written → t.gpr r = s.gpr r
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp

theorem Stable.trans {s t u : State} (h : Stable s t) (g : Stable t u) : Stable s u :=
  ⟨fun r hr => (g.regs r hr).trans (h.regs r hr),g.mem.trans h.mem,
    g.rd.trans h.rd,g.wr.trans h.wr,g.sp.trans h.sp⟩

theorem Stable.keys {s t : State} (h : Stable s t) : keyWord t = keyWord s := by
  funext j
  simp only [keyWord,h.mem,h.regs .x2 (by decide)]

structure Context (s : State) : Prop where
  constants : Constants s
  masks : Masks s
  table : Table s
  read : ∀ j < 34, InRegions (s.rd ++ s.wr) (s.gpr .x2+BitVec.ofNat 64 (256+8*j)) 8

theorem Context.read_stable {s t : State} (h : Context s) (hs : Stable s t) :
    ∀ j < 34, InRegions (t.rd ++ t.wr) (t.gpr .x2+BitVec.ofNat 64 (256+8*j)) 8 := by
  intro j hj
  rw [hs.rd,hs.wr,hs.regs .x2 (by decide)]
  exact h.read j hj

theorem six_step {s : State} (h : Context s) (k : Nat) (hk : k+6 ≤ 34) :
    ∃ t, runBlock isa (six k) s = some t ∧ Context t ∧ Stable s t ∧
      halves t = pairs (keyWord s) k 3 (halves s) := by
  obtain ⟨t,he,hv,hc,hm,ht,hg,hmem,hrd,hwr,hsp⟩ :=
    six_run s k hk h.constants h.masks h.table h.read
  have hs : Stable s t := ⟨hg,hmem,hrd,hwr,hsp⟩
  exact ⟨t,he,⟨hc,hm,ht,h.read_stable hs⟩,hs,hv⟩

theorem fl_step {s : State} (h : Context s) (k : Nat) (hk : k+1 < 34) :
    ∃ t, runBlock isa (flPair k) s = some t ∧ Context t ∧ Stable s t ∧
      halves t = (Spec.Camellia.fl (halves s).1 (keyWord s k),
        Spec.Camellia.flinv (halves s).2 (keyWord s (k+1))) := by
  obtain ⟨t,he,hv,hc,hm,ht,hg,hmem,hrd,hwr,hsp⟩ :=
    flPair_run s k hk h.constants h.masks h.table h.read
  have hs : Stable s t := ⟨hg,hmem,hrd,hwr,hsp⟩
  exact ⟨t,he,⟨hc,hm,ht,h.read_stable hs⟩,hs,hv⟩

end VG.Proof.Camellia.AArch64.Serial

end

end

/-! # The complete 18- or 24-round serial kernel and output whitening -/

@[expose] public section
namespace VG.Proof.Camellia.AArch64.Serial
open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.Camellia.AArch64.Serial

/-- The subkeys in reach, for `x2` moved over up to three groups. -/
def Reach (s : State) : Prop :=
  ∀ j < 58, InRegions (s.rd ++ s.wr) (s.gpr .x2+BitVec.ofNat 64 (256+8*j)) 8

/-- `u` comes after `s`, with `x2` moved on over `i` groups. -/
structure Moved (s : State) (i : Nat) (u : State) : Prop where
  ctx : Context u
  x2 : u.gpr .x2 = s.gpr .x2+BitVec.ofNat 64 (64*i)
  regs : ∀ r, r ∉ written → r ≠ .x2 → u.gpr r = s.gpr r
  mem : u.mem = s.mem
  rd : u.rd = s.rd
  wr : u.wr = s.wr

theorem Moved.stable {s u v : State} {i : Nat} (h : Moved s i u) (hc : Context v) (hs : Stable u v) : Moved s i v :=
  ⟨hc,(hs.regs _ (by decide)).trans h.x2,fun r hr h2 => (hs.regs r hr).trans (h.regs r hr h2),
    hs.mem.trans h.mem,hs.rd.trans h.rd,hs.wr.trans h.wr⟩

theorem Moved.key {s u : State} {i : Nat} (h : Moved s i u) (j : Nat) : keyWord u j = keyWord s (j+8*i) := by
  simp only [keyWord,h.mem,h.x2]
  rw [VG.Offset.add_add,show 64*i+(256+8*j) = 256+8*(j+8*i) by omega_using []]

/-- A write of `x8`. -/
theorem write8 {s : State} (h : Context s) (v : BitVec 64) :
    Context (s.write .x .x8 v) ∧ Stable s (s.write .x .x8 v) := by
  have hs : Stable s (s.write .x .x8 v) := ⟨fun r hr => gpr_write_of_ne _ _ _ fun h =>
    hr (h ▸ (by decide : Reg.x8 ∈ written)),rfl,rfl,rfl,rfl⟩
  exact ⟨⟨h.constants,h.masks.of_regs fun r hr => hs.regs r (by revert r; decide),h.table,h.read_stable hs⟩,hs⟩

theorem test18 : ∀ i < 18/6, (BitVec.ofNat 64 18 >>> 3 <<< 6-BitVec.ofNat 64 (64*i) != 0) = decide (i+1 < 18/6) := by
  decide

theorem test24 : ∀ i < 24/6, (BitVec.ofNat 64 24 >>> 3 <<< 6-BitVec.ofNat 64 (64*i) != 0) = decide (i+1 < 24/6) := by
  decide

/-- How far `x2` is from the last group's base. -/
theorem groupTest_run {s u : State} {R i : Nat} (hR : R = 18 ∨ R = 24) (h1 : s.gpr .x1 = BitVec.ofNat 64 R)
    (h25 : s.gpr .x2 = s.gpr .x5) (hi : i < R/6) (h : Moved s i u) :
    ∃ t, runBlock isa groupTest u = some t ∧ Context t ∧ Stable u t ∧ halves t = halves u ∧
      (t.gpr .x8 != 0) = decide (i+1 < R/6) := by
  let a := u.write .x .x8 (u.gpr .x1 >>> 3)
  let b := a.write .x .x8 (a.gpr .x8 <<< 6)
  let c := b.write .x .x8 (b.gpr .x8+b.gpr .x5)
  let t := c.write .x .x8 (c.gpr .x8-c.gpr .x2)
  obtain ⟨ac,as⟩ := write8 h.ctx (u.gpr .x1 >>> 3)
  obtain ⟨bc,bs⟩ := write8 ac (a.gpr .x8 <<< 6)
  obtain ⟨cc,cs⟩ := write8 bc (b.gpr .x8+b.gpr .x5)
  obtain ⟨tc,ts⟩ := write8 cc (c.gpr .x8-c.gpr .x2)
  have hs := ((as.trans bs).trans cs).trans ts
  refine ⟨t,rfl,tc,hs,?_,?_⟩
  · simp only [halves,t,c,b,a,gpr_write_of_ne _ _ _ (by decide : Reg.x6 ≠ .x8),
      gpr_write_of_ne _ _ _ (by decide : Reg.x7 ≠ .x8)]
  · have e : t.gpr .x8 = BitVec.ofNat 64 R >>> 3 <<< 6-BitVec.ofNat 64 (64*i) := by
      simp only [t,c,b,a,gpr_write_self,BitVec.setWidth_eq,gpr_write_of_ne _ _ _ (by decide : Reg.x5 ≠ .x8),
        gpr_write_of_ne _ _ _ (by decide : Reg.x2 ≠ .x8)]
      rw [h.regs .x1 (by decide) (by decide),h.regs .x5 (by decide) (by decide),h1,h.x2,h25,
        BitVec.add_comm (_ <<< _),VG.Offset.add_sub_add_left]
    rw [e]
    rcases hR with rfl | rfl
    · exact test18 i hi
    · exact test24 i hi

/-- A group of six rounds. -/
theorem group_wp {s u : State} {R i : Nat} (hR : R = 18 ∨ R = 24) (h1 : s.gpr .x1 = BitVec.ofNat 64 R)
    (h25 : s.gpr .x2 = s.gpr .x5) (hi : i < R/6) (hr : Reach s) (h : Moved s i u)
    (hh : halves u = VG.Proof.Camellia.groupsN (R/6) (keyWord s) i (halves s)) :
    WP isa groupBody u fun t => Moved s (if i+1 < R/6 then i+1 else i) t ∧
      (t.gpr .x8 != 0) = decide (i+1 < R/6) ∧
      halves t = VG.Proof.Camellia.groupsN (R/6) (keyWord s) (i+1) (halves s) := by
  have hg : R/6 ≤ 4 := by rcases hR with rfl | rfl <;> decide
  obtain ⟨a,ae,ac,as,av⟩ := six_step h.ctx 2 (by decide)
  obtain ⟨b,be,bc,bs,bh,b8⟩ := groupTest_run hR h1 h25 hi (h.stable ac as)
  have bm := (h.stable ac as).stable bc bs
  have hv : halves b = pairs (keyWord u) 2 3 (halves u) := bh.trans av
  have hg6 : VG.Proof.Camellia.groupsN (R/6) (keyWord s) (i+1) (halves s) =
      if i+1 < R/6 then (Spec.Camellia.fl (halves b).1 (keyWord s (8+8*i)),
        Spec.Camellia.flinv (halves b).2 (keyWord s (9+8*i))) else halves b := by
    rw [VG.Proof.Camellia.groupsN_succ,← hh,hv]
    simp only [VG.Proof.Camellia.group,pairs,List.range_succ,List.range_zero,List.foldl_append,List.foldl_cons,
      List.foldl_nil,List.nil_append,Nat.reduceAdd,Nat.reduceMul,h.key]
  refine WP.seq (WP.of_runBlock ⟨b,by rw [VG.Interleave.runBlock_append,ae,Option.bind_some,be],?_⟩)
  have ev : isa.eval (.nonzero .x .x8) b = some (decide (i+1 < R/6)) := by
    change some (b.read .x .x8 != 0) = _
    simp only [State.read,Size.bits,BitVec.setWidth_eq,b8]
  refine WP.ite _ ev (fun hl => ?_) (fun hl => ?_)
  · have hl := of_decide_eq_true hl
    obtain ⟨c,ce,cc,cs,cv⟩ := fl_step bm.ctx 8 (by decide)
    have cm := bm.stable cc cs
    let e := c.write .x .x2 (c.gpr .x2+BitVec.ofNat 64 64)
    have e2 : e.gpr .x2 = s.gpr .x2+BitVec.ofNat 64 (64*(i+1)) := by
      simp only [e,gpr_write_self,BitVec.setWidth_eq]
      rw [cm.x2,VG.Offset.add_add,show 64*i+64 = 64*(i+1) by omega_using []]
    have eo : ∀ q, q ≠ .x2 → e.gpr q = c.gpr q := fun q hn => gpr_write_of_ne _ _ _ hn
    have em : Moved s (i+1) e := by
      refine ⟨⟨cm.ctx.constants,cm.ctx.masks.of_regs fun q hm => eo q (by revert q; decide),cm.ctx.table,
        fun j hj => ?_⟩,e2,fun q hn h2 => (eo q h2).trans (cm.regs q hn h2),cm.mem,cm.rd,cm.wr⟩
      rw [e2,rd_write,wr_write,cm.rd,cm.wr,VG.Offset.add_add,
        show 64*(i+1)+(256+8*j) = 256+8*(j+8*(i+1)) by omega_using []]
      exact hr _ (by omega_using [hg,hl,hj])
    let t := e.write .x .x8 ((1 : BitVec 16).setWidth 64 <<< (16*0))
    obtain ⟨tc,ts⟩ := write8 em.ctx ((1 : BitVec 16).setWidth 64 <<< (16*0))
    refine WP.of_runBlock ⟨t,by
      rw [VG.Interleave.runBlock_append,ce,Option.bind_some,runBlock_cons,exec_addImm_x (by decide),runStep_some]
      simp only [State.read,Size.bits,BitVec.setWidth_eq]
      rfl,?_,?_,?_⟩
    · rw [ite_eq_left hl]; exact em.stable tc ts
    · rw [decide_eq_true hl,show t.gpr .x8 = _ from gpr_write_self _ _ _ _]; decide
    · rw [hg6,ite_eq_left hl,show halves t = halves c by
        simp only [halves,t,e,gpr_write_of_ne _ _ _ (by decide : Reg.x6 ≠ .x8),
          gpr_write_of_ne _ _ _ (by decide : Reg.x7 ≠ .x8),gpr_write_of_ne _ _ _ (by decide : Reg.x6 ≠ .x2),
          gpr_write_of_ne _ _ _ (by decide : Reg.x7 ≠ .x2)],cv,bm.key,bm.key]
  · have hl := of_decide_eq_false hl
    refine WP.block_nil ⟨?_,b8,?_⟩
    · rw [ite_eq_right hl]; exact bm
    · rw [hg6,ite_eq_right hl]

theorem body_wp {s : State} {R : Nat} (hR : R = 18 ∨ R = 24)
    (hx1 : s.gpr .x1 = BitVec.ofNat 64 R) (h25 : s.gpr .x2 = s.gpr .x5) (hc : Context s) (hr : Reach s)
    (hw0 : InRegions s.wr (s.gpr .x5+BitVec.ofNat 64 768) 8)
    (hw1 : InRegions s.wr (s.gpr .x5+BitVec.ofNat 64 776) 8)
    (m : BitVec 128)
    (initial : halves s = ((m >>> 64).setWidth 64 ^^^ keyWord s 0,m.setWidth 64 ^^^ keyWord s 1)) :
    WP isa cryptBody s fun t =>
      (∀ r, r ∉ written → r ≠ .x2 → t.gpr r = s.gpr r) ∧
      Frame [⟨s.gpr .x5+BitVec.ofNat 64 768,16⟩] s.mem t.mem ∧
      Spec.Aes.bytesAt t.mem (s.gpr .x5+BitVec.ofNat 64 768) 16 =
        (Spec.Camellia.encodeBlock (VG.Proof.Camellia.cryptWords (R/6) (keyWord s) m)).toList ∧
      t.rd = s.rd ∧ t.wr = s.wr := by
  have hg : 3 ≤ R/6 := by rcases hR with rfl | rfl <;> decide
  refine WP.seq (WP.mono (Q := fun u : State => Moved s (R/6-1) u ∧
      halves u = VG.Proof.Camellia.groups (R/6) (keyWord s) (halves s)) ?_ fun u ⟨um,hu⟩ => ?_)
  · refine WP.loop (M := isa) (fun n u => ∃ i, n = R/6-i ∧ i < R/6 ∧ Moved s i u ∧
      halves u = VG.Proof.Camellia.groupsN (R/6) (keyWord s) i (halves s))
      (fun n u hn => ?_) (R/6) s
      ⟨0,rfl,by omega_using [hg],⟨hc,(BitVec.add_zero _).symm,fun _ _ _ => rfl,rfl,rfl,rfl⟩,rfl⟩
    obtain ⟨i,rfl,hi,um,uh⟩ := hn
    refine WP.mono (group_wp hR hx1 h25 hi hr um uh) fun t ⟨tm,t8,th⟩ => ?_
    have te : isa.eval (.nonzero .x .x8) t = some (decide (i+1 < R/6)) := by
      change some (t.read .x .x8 != 0) = _
      simp only [State.read,Size.bits,BitVec.setWidth_eq,t8]
    by_cases hl : i+1 < R/6
    · right
      rw [ite_eq_left hl] at tm
      exact ⟨by rw [te,decide_eq_true hl],R/6-(i+1),by omega_using [hl],i+1,rfl,hl,tm,th⟩
    · left
      rw [ite_eq_right hl] at tm
      refine ⟨by rw [te,decide_eq_false hl],?_,?_⟩
      · rw [show R/6-1 = i by omega_using [hl,hi]]; exact tm
      · rw [th,show i+1 = R/6 by omega_using [hl,hi]]; rfl
  · have u5 : u.gpr .x5 = s.gpr .x5 := um.regs _ (by decide) (by decide)
    obtain ⟨t,te,to,tg,tf,trd,twr,_⟩ := whitening_run um.ctx.read
      (by rw [um.wr,u5]; exact hw0) (by rw [um.wr,u5]; exact hw1)
    refine WP.of_runBlock ⟨t,te,fun r hn h2 => (tg r hn).trans (um.regs r hn h2),?_,?_,
      trd.trans um.rd,twr.trans um.wr⟩
    · simpa only [um.mem,u5] using tf
    · change _ = (Spec.Camellia.encodeBlock (((halves u).2 ^^^ keyWord u 8) ++
          ((halves u).1 ^^^ keyWord u 9))).toList at to
      rw [hu,um.key,um.key,initial,show 8+8*(R/6-1) = 8*(R/6) by omega_using [hg],
        show 9+8*(R/6-1) = 8*(R/6)+1 by omega_using [hg],u5] at to
      exact to

end VG.Proof.Camellia.AArch64.Serial

end

end

/-! ### `Camellia.AArch64.Serial.Cipher`, which only this module used -/

section

/-! # Relating the raw memory kernel to the existing public Camellia cipher -/

@[expose] public section
namespace VG.Proof.Camellia.AArch64.Serial
open VG VG.AArch64

theorem cipher_eq_words {s : State} {B : Addr} {k : Nat × List (BitVec 64)}
    (hb : s.gpr .x2 = B) (h : Ready s.mem B k) :
    Spec.Camellia.cipher (Spec.Camellia.subkeysOfWords k.1 k.2)
      (Spec.Aes.bytesAt s.mem (B+BitVec.ofNat 64 768) 16) =
    (Spec.Camellia.encodeBlock (VG.Proof.Camellia.cryptWords (k.1/6) (keyWord s)
      (Spec.Camellia.decodeBlock (Spec.Camellia.blockAt s.mem (B+BitVec.ofNat 64 768))))).toList := by
  rw [VG.Proof.Camellia.cipher_bytes h.rounds]
  apply congrArg (fun x : BitVec 128 => (Spec.Camellia.encodeBlock x).toList)
  apply VG.Proof.Camellia.Serial.cryptWords_congr _ (by rcases h.rounds with hr | hr <;> simp [hr])
  intro i hi
  rw [keyWord,hb,readBE,h.keys i (by simpa only [Spec.Camellia.scheduleLength] using hi)]

end VG.Proof.Camellia.AArch64.Serial

end

end

/-! ### `Camellia.AArch64.Serial.Constants`, which only this module used -/

section

/-! # Loading the public substitution table and rotation masks -/

@[expose] public section
namespace VG.Proof.Camellia.AArch64.Serial
open VG VG.AArch64 VG.AArch64.RegUpd VG.AArch64.Tbl
open VG.Impl.Camellia.AArch64.Serial

theorem quarterConstants_run (s : State) :
    ∃ t, runBlock isa quarterConstants s = some t ∧ Constants t ∧
      (∀ r, r ≠ .x15 → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧
      (∀ v, v ≠ .v4 → v ≠ .v5 → v ≠ .v6 → t.v v = s.v v) :=
  VG.Proof.Sm4.AArch64.Serial.quarterConstants_run s

theorem loadSbox_ok (s : State)
    (readable : InRegions (s.rd ++ s.wr) (s.gpr .x5) 256)
    (bytes : ∀ k < 256, s.mem (s.gpr .x5 + BitVec.ofNat 64 k) =
      Spec.Camellia.sbox1Table.getD k 0) :
    WP isa (.block loadSbox) s fun t => Table t ∧ t = { s with v := t.v } := by
  refine WP.mono (VG.Proof.Sm4.AArch64.Serial.loads_ok s readable 16 (by decide))
    fun t ⟨ht,_,he⟩ => ⟨?_,he⟩
  intro k hk
  rw [tbyte,ht _ (by omega_using [hk])]
  change (s.mem.read _ 16).extractLsb' (8*(k%16)) 8 = _
  rw [Mem.extractLsb'_read s.mem _ (by omega_using []),VG.Offset.add_add,
    show 16*(k/16)+k%16 = k by omega_using []]
  exact bytes k hk

theorem maskConstants_run (s : State) :
    ∃ t, runBlock isa maskConstants s = some t ∧ Masks t ∧
      (∀ r, r ∉ maskRegs → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.v = s.v := by
  obtain ⟨a,ae,av,ag,am,ard,awr⟩ := VG.Proof.Sm4.AArch64.imm_ok s .x0 keepIn
  obtain ⟨b,be,bv,bg,bm,brd,bwr⟩ := VG.Proof.Sm4.AArch64.imm_ok a .x3 inHigh
  obtain ⟨c,ce,cv,cg,cm,crd,cwr⟩ := VG.Proof.Sm4.AArch64.imm_ok b .x4 inLow
  obtain ⟨d,de,dv,dg,dm,drd,dwr⟩ := VG.Proof.Sm4.AArch64.imm_ok c .x9 keepOut
  obtain ⟨e,ee,ev,eg,em,erd,ewr⟩ := VG.Proof.Sm4.AArch64.imm_ok d .x13 outHigh
  obtain ⟨f,fe,fv,fg,fm,frd,fwr⟩ := VG.Proof.Sm4.AArch64.imm_ok e .x14 outLow
  obtain ⟨t,te,tv,tg,tm,trd,twr⟩ := VG.Proof.Sm4.AArch64.imm_ok f .x15 downLow
  have run : runBlock isa maskConstants s = some t := by
    rw [maskConstants,VG.Interleave.runBlock_append,VG.Interleave.runBlock_append,
      VG.Interleave.runBlock_append,VG.Interleave.runBlock_append,VG.Interleave.runBlock_append,
      VG.Interleave.runBlock_append,ae,Option.bind_some,be,Option.bind_some,ce,Option.bind_some,
      de,Option.bind_some,ee,Option.bind_some,fe,Option.bind_some,te]
  have hsp : t.sp = s.sp := by
    obtain ⟨_,t',hex,rfl⟩ := (WP.of_runBlock ⟨t,run,rfl⟩ : WP isa (.block maskConstants) s (· = t))
    exact Exec.sp hex
  refine ⟨t,run,?_,?_,by rw [tm,fm,em,dm,cm,bm,am],by rw [trd,frd,erd,drd,crd,brd,ard],
    by rw [twr,fwr,ewr,dwr,cwr,bwr,awr],hsp,VG.AArch64.Tbl.runBlock_v (by decide) run⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,tv⟩
    · rw [tg _ (by decide),fg _ (by decide),eg _ (by decide),dg _ (by decide),cg _ (by decide),
        bg _ (by decide),av]
    · rw [tg _ (by decide),fg _ (by decide),eg _ (by decide),dg _ (by decide),cg _ (by decide),bv]
    · rw [tg _ (by decide),fg _ (by decide),eg _ (by decide),dg _ (by decide),cv]
    · rw [tg _ (by decide),fg _ (by decide),eg _ (by decide),dv]
    · rw [tg _ (by decide),fg _ (by decide),ev]
    · rw [tg _ (by decide),fv]
  · intro r hr
    simp only [maskRegs,List.mem_cons,List.not_mem_nil,or_false,not_or] at hr
    rw [tg r hr.2.2.2.2.2.2,fg r hr.2.2.2.2.2.1,eg r hr.2.2.2.2.1,dg r hr.2.2.2.1,cg r hr.2.2.1,
      bg r hr.2.1,ag r hr.1]

theorem constants_wp (s : State)
    (readable : InRegions (s.rd ++ s.wr) (s.gpr .x5) 256)
    (bytes : ∀ k < 256, s.mem (s.gpr .x5+BitVec.ofNat 64 k) = Spec.Camellia.sbox1Table.getD k 0) :
    WP isa (.block constants) s fun t => Constants t ∧ Masks t ∧ Table t ∧
      (∀ r, r ∉ maskRegs → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp := by
  rw [constants,WP.block_append_iff,WP.block_append_iff]
  refine WP.mono (loadSbox_ok s readable bytes) fun a ⟨atab,ae⟩ => ?_
  obtain ⟨b,be,bc,bg,bm,brd,bwr,bsp,bvec⟩ := quarterConstants_run a
  refine WP.of_runBlock ⟨b,be,?_⟩
  obtain ⟨c,ce,cmask,cg,cm,crd,cwr,csp,cvec⟩ := maskConstants_run b
  refine WP.of_runBlock ⟨c,ce,?_,cmask,?_,?_,?_,?_,?_,?_⟩
  · simpa only [Constants,cvec] using bc
  · intro j hj
    rw [cvec,tbyte_congr' (fun i hi => by
      have hn := VG.AArch64.Tbl.treg_ne8 i hi
      exact bvec _ hn.2.2.2.2.1 hn.2.2.2.2.2.1 hn.2.2.2.2.2.2.1) j hj]
    exact atab j hj
  · intro r hr
    rw [cg _ hr,bg _ (fun h => hr (by rw [h]; decide)),ae]
  · rw [cm,bm,ae]
  · rw [crd,brd,ae]
  · rw [cwr,bwr,ae]
  · rw [csp,bsp,ae]

end VG.Proof.Camellia.AArch64.Serial

end

end

/-! # The serial Camellia core meets the existing cipher and workspace contract -/

@[expose] public section
namespace VG.Proof.Camellia.AArch64.Serial
open VG VG.AArch64 VG.Impl.Camellia.AArch64.Serial
open VG.Proof.Modes.AArch64 (ScrIn coreRegion bufRegion)

theorem crypt_wp {s : State} {B : Addr} {k : Nat × List (BitVec 64)}
    (hB : s.gpr .x5 = B) (hs : ScrIn s B core.total) (ready : Ready s.mem B k)
    (hx1 : s.gpr .x1 = BitVec.ofNat 64 k.1) :
    WP isa core.crypt s fun t => t.gpr .x5 = B ∧
      t.gpr .x23 = s.gpr .x23 ∧ t.gpr .x24 = s.gpr .x24 ∧
      Ready t.mem B k ∧ t.gpr .x1 = BitVec.ofNat 64 k.1 ∧
      Frame [bufRegion core B] s.mem t.mem ∧
      Spec.Aes.bytesAt t.mem (B+BitVec.ofNat 64 768) 16 =
        Spec.Camellia.cipher (Spec.Camellia.subkeysOfWords k.1 k.2)
          (Spec.Aes.bytesAt s.mem (B+BitVec.ofNat 64 768) 16) ∧
      t.rd = s.rd ∧ t.wr = s.wr := by
  have readable : InRegions (s.rd ++ s.wr) (s.gpr .x5) 256 := by
    rw [hB]
    exact ⟨_,List.mem_append_right _ hs.wr,by
      change (⟨B,3344⟩ : Region).Contains B 256
      simp [Region.Contains]⟩
  have bytes : ∀ j < 256, s.mem (s.gpr .x5+BitVec.ofNat 64 j) = Spec.Camellia.sbox1Table.getD j 0 := by
    rw [hB]; exact ready.sbox
  change WP isa (.seq (.block (constants ++ loadBlock)) cryptBody) s _
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (constants_wp s readable bytes) fun a ⟨ac,amask,atab,ag,am,ard,awr,_⟩ => ?_
  have abase : a.gpr .x5 = B := (ag _ (by decide)).trans hB
  have ar : ∀ off ∈ [256,264,768,776], InRegions (a.rd ++ a.wr) (a.gpr .x5+BitVec.ofNat 64 off) 8 := by
    intro off hoff
    have bound : off+8 ≤ 3344 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hoff; omega_using [hoff]
    rw [ard,awr,abase]
    exact ⟨_,List.mem_append_right _ hs.wr,VG.Offset.contains_base B bound (by omega_using [bound])⟩
  obtain ⟨c,ce,cv,c2,cg,cm,crd,cwr,_,cvec⟩ := loadBlock_run a ar
  refine WP.of_runBlock ⟨c,ce,?_⟩
  have cbase : c.gpr .x5 = B := (cg _ (by decide)).trans abase
  have c2B : c.gpr .x2 = B := c2.trans abase
  have cmem : c.mem = s.mem := cm.trans am
  have crd' : c.rd = s.rd := crd.trans ard
  have cwr' : c.wr = s.wr := cwr.trans awr
  have cctx : Context c := by
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [Constants,cvec] using ac
    · exact amask.of_regs fun r hr => cg r (by revert r; decide)
    · simpa only [Table,cvec] using atab
    · intro j hj
      rw [crd',cwr',c2B]
      exact ⟨_,List.mem_append_right _ hs.wr,VG.Offset.contains_base B
        (by omega_using [hj] : 256+8*j+8 ≤ 3344) (by omega_using [hj])⟩
  have cx1 : c.gpr .x1 = BitVec.ofNat 64 k.1 :=
    (cg _ (by decide)).trans ((ag _ (by decide)).trans hx1)
  let m := Spec.Camellia.decodeBlock (Spec.Camellia.blockAt s.mem (B+BitVec.ofNat 64 768))
  have initial : halves c = ((m >>> 64).setWidth 64 ^^^ keyWord c 0,m.setWidth 64 ^^^ keyWord c 1) := by
    rw [cv,am,abase]
    have d := decoded_halves s.mem (B+BitVec.ofNat 64 768)
    rw [VG.Offset.add_add] at d
    rw [show (m >>> 64).setWidth 64 = _ from d.1,show m.setWidth 64 = _ from d.2]
  have creach : Reach c := fun j hj => by
    rw [crd',cwr',c2B]
    exact ⟨_,List.mem_append_right _ hs.wr,VG.Offset.contains_base B
      (by omega_using [hj] : 256+8*j+8 ≤ 3344) (by omega_using [hj])⟩
  refine WP.mono (body_wp ready.rounds cx1 (c2B.trans cbase.symm) cctx creach
    (by rw [cwr',cbase]; exact ⟨_,hs.wr,VG.Offset.contains_base B (by decide : 768+8 ≤ 3344) (by decide)⟩)
    (by rw [cwr',cbase]; exact ⟨_,hs.wr,VG.Offset.contains_base B (by decide : 776+8 ≤ 3344) (by decide)⟩)
    m initial) fun t ⟨tg,tf,to,trd,twr⟩ => ?_
  have frame : Frame [bufRegion core B] s.mem t.mem := by
    change Frame [⟨B+BitVec.ofNat 64 768,16⟩] s.mem t.mem
    simpa only [cbase,cmem] using tf
  have rt : Ready t.mem B k := ready.frame frame (fun r hr => by
    simp only [List.mem_singleton] at hr; subst r
    exact Or.inr (fun _ h => h))
  refine ⟨(tg _ (by decide) (by decide)).trans cbase,?_,?_,rt,?_,?_,?_,trd.trans crd',twr.trans cwr'⟩
  · exact (tg _ (by decide) (by decide)).trans ((cg _ (by decide)).trans (ag _ (by decide)))
  · exact (tg _ (by decide) (by decide)).trans ((cg _ (by decide)).trans (ag _ (by decide)))
  · exact (tg _ (by decide) (by decide)).trans cx1
  · exact frame
  · rw [cbase] at to
    have e := cipher_eq_words (s := c) c2B (by rw [cmem]; exact ready)
    rw [cmem] at e
    rw [e]
    exact to

end VG.Proof.Camellia.AArch64.Serial
