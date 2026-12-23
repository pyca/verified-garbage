module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Optimized.ResidentRejParser
public import VerifiedGarbage.Proof.Framework.PowLit
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sample.RejNttLoop
public import VerifiedGarbage.Proof.MlDsa.Sample.RejNtt
public import VerifiedGarbage.Proof.MlKem.AArch64.Vec
public import VerifiedGarbage.TCB.AArch64.Simd
public import VerifiedGarbage.TCB.Mem
import VerifiedGarbage.Proof.Framework.AArch64.Reduce
import VerifiedGarbage.Proof.Framework.AArch64.Simd
import VerifiedGarbage.Proof.Framework.AArch64.SimdMem
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.InstancePriority
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlDsa.AArch64.Arith.Neon.Mem
import VerifiedGarbage.Proof.Sha3.AArch64.Sums


/-! ### `MlDsa.AArch64.Optimized.ResidentRejTry`, which this module and modules that import it used -/

section

/-! ## From `ResidentRejVec.lean` -/

-- Formerly `VerifiedGarbage/Proof/MlDsa/AArch64/Optimized/ResidentRejGather.lean`, which only this module imported.
section

/-! ## From `ResidentRejWord.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64

/-- A masked 23-bit candidate makes the high bit of its difference from q
an exact acceptance bit. No modular wraparound is mistaken for acceptance. -/
theorem candidate_bit (z : BitVec 32) (hz : z.toNat < 2^23) :
    (z - 8380417) >>> 31 = if z.toNat < 8380417 then 1 else 0 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight,BitVec.toNat_sub]
  have hq : (8380417 : BitVec 32).toNat = 8380417 := rfl
  have h1 : (1 : BitVec 32).toNat = 1 := rfl
  have h0 : (0 : BitVec 32).toNat = 0 := rfl
  by_cases h : z.toNat < 8380417
  · rw [ite_eq_left h]
    simp only [hq, h1, Nat.shiftRight_eq_div_pow, Nat.reducePow] at hz ⊢
    omega_using [h]
  · rw [ite_eq_right h]
    simp only [hq, h0, Nat.shiftRight_eq_div_pow, Nat.reducePow] at hz ⊢
    omega_using [hz, h]

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

/-! ## From `ResidentRejGather.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64

/-- Four consecutive three-byte candidates, with an out-of-range index for
 each zero top byte. This is the exact table installed by the parser. -/
def gatherIndex : BitVec 128 := 0xff0b0a09ff080706ff050403ff020100

theorem gatherIndex_byte {e : Nat} (he : e<16) :
    (vbyte gatherIndex e).toNat = if e%4<3 then 3*(e/4)+e%4 else 255 := by
  have h : ∀ e<16, (vbyte gatherIndex e).toNat =
      if e%4<3 then 3*(e/4)+e%4 else 255 := by decide +kernel
  exact h e he

def gatherValue (x : BitVec 128) : BitVec 128 :=
  ofVBytes fun e =>
    let i := (vbyte gatherIndex e).toNat
    if i<16 then vbyte x i else 0

/-- The vector table lookup reads exactly the three bytes of each candidate. -/
theorem gather_byte (m : Mem) (p : Addr) {e : Nat} (he : e<16) :
    vbyte (gatherValue (m.read p 16)) e =
      if e%4<3 then m (p+BitVec.ofNat 64 (3*(e/4)+e%4)) else 0 := by
  rw [gatherValue,vbyte_ofVBytes _ he,gatherIndex_byte he]
  split
  · rw [ite_eq_left (by omega_using [he])]
    exact Mem.extractLsb'_read m p (by omega_using [he])
  · rfl

/-- Masking the top bit of each gathered word gives exactly a 23-bit read,
 independent of the byte following the candidate. -/
theorem gather_word (m : Mem) (p : Addr) {e : Nat} (he : e<4) :
    vword (gatherValue (m.read p 16)) e =
      (m.read (p+BitVec.ofNat 64 (3*e)) 3).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [vword,BitVec.getLsbD_extractLsb']
  rw [show 32*e+i=8*(4*e+i/8)+i%8 by omega_arith]
  have hb := congrArg (fun x : BitVec 8 => x.getLsbD (i%8))
    (gather_byte m p (e := 4*e+i/8) (by omega_arith))
  simp only [vbyte,BitVec.getLsbD_extractLsb', show i%8<8 by omega_arith,decide_true,Bool.true_and] at hb
  simp only [hi,decide_true,Bool.true_and]
  rw [hb]
  simp only [show (4*e+i/8)%4=i/8 by omega_arith,show (4*e+i/8)/4=e by omega_arith,
    BitVec.getLsbD_setWidth]
  by_cases hl : i<24
  · rw [ite_eq_left (by omega_arith : i/8<3),getLsbD_read m 3 _ i hl,Offset.add_add]
    simp only [hi,decide_true,Bool.true_and]
  · rw [ite_eq_right (by omega_arith : ¬i/8<3),
      BitVec.getLsbD_of_ge (m.read (p+BitVec.ofNat 64 (3*e)) 3) i (by omega_arith)]
    simp [BitVec.getLsbD]

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end
end

end

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64 (VChg wp_vop)

def candidates (x mask : BitVec 128) : BitVec 128 := gatherValue x &&& mask

def accepted (x q : BitVec 128) : BitVec 128 :=
  let d := VArr.s4.map2 (fun _ a b => a-b) x q
  VArr.s4.map2 (fun _ _ a => a >>> 31) d d

/-- The common four-instruction vector decoder works both on the four-value
path and on each quarter of the sixteen-value path. -/
theorem decode_ok {s : State} {d : VReg}
    (h2 : d≠.v2) (h4 : d≠.v4) (h5 : d≠.v5)
    (hi : s.v .v3=gatherIndex) :
    WP isa (.block [.vop (.tbl d .v0 .v3),.vop (.logic .and d d .v4),
      .vop (.sub .s4 .v2 d .v5),.vop (.shift .ushr .s4 .v2 .v2 31)]) s fun t =>
      VChg [d,.v2] s t ∧ t.v d=candidates (s.v .v0) (s.v .v4) ∧
      t.v .v2=accepted (candidates (s.v .v0) (s.v .v4)) (s.v .v5) := by
  refine wp_vop (d := d) (x := gatherValue (s.v .v0)) (by
    simp only [reduceVOpEval,hi]; rfl) fun a ha =>
    wp_vop (d := d) rfl fun b hb => wp_vop (d := .v2) rfl fun c hc =>
    wp_vop (d := .v2) rfl fun t ht => WP.block_nil_iff.mpr ?_
  refine ⟨(((ha.chg.trans hb.chg).trans hc.chg).trans ht.chg).mono ?_,?_,?_⟩
  · intro r hr
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at *
    grind only
  · rw [ht.other d h2,hc.other d h2,hb.v,ha.v,ha.other .v4 (Ne.symm h4)]
    rfl
  · rw [ht.v,hc.v,hb.v,ha.v,ha.other .v4 (Ne.symm h4),
      hb.other .v5 (Ne.symm h5),ha.other .v5 (Ne.symm h5)]
    rfl

theorem accepted_word (x modulus : BitVec 128) {e : Nat} (he : e<4)
    (hq : vword modulus e=8380417#32) (hx : (vword x e).toNat<2^23) :
    vword (accepted x modulus) e=if (vword x e).toNat<8380417 then 1 else 0 := by
  simp only [accepted,VG.AArch64.vword_map2 _ _ _ he,hq]
  exact candidate_bit _ hx

/-- The two 64-bit ANDs used by the fast path accept precisely when all four
lane acceptance bits are one. -/
theorem reduce_accept_bits (a b c d : Bool) :
    let x := ofVWords (if a then 1 else 0) (if b then 1 else 0)
      (if c then 1 else 0) (if d then 1 else 0)
    ((vdword x 0 &&& vdword x 1) ^^^ 0x100000001)=0 ↔ a ∧ b ∧ c ∧ d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Exact branch condition of the four-candidate fast path. -/
theorem accepted_all (x modulus : BitVec 128)
    (hq : ∀e<4,vword modulus e=8380417#32)
    (hx : ∀e<4,(vword x e).toNat<2^23) :
    ((vdword (accepted x modulus) 0 &&& vdword (accepted x modulus) 1) ^^^
      0x100000001)=0 ↔ ∀e<4,(vword x e).toNat<8380417 := by
  rw [← ofVWords_vword (accepted x modulus)]
  rw [accepted_word x modulus (by decide) (hq 0 (by decide)) (hx 0 (by decide)),
      accepted_word x modulus (by decide) (hq 1 (by decide)) (hx 1 (by decide)),
      accepted_word x modulus (by decide) (hq 2 (by decide)) (hx 2 (by decide)),
      accepted_word x modulus (by decide) (hq 3 (by decide)) (hx 3 (by decide))]
  have h := reduce_accept_bits
    (decide ((vword x 0).toNat<8380417)) (decide ((vword x 1).toNat<8380417))
    (decide ((vword x 2).toNat<8380417)) (decide ((vword x 3).toNat<8380417))
  simp only [decide_eq_true_eq] at h
  rw [h]
  constructor
  · rintro ⟨h0,h1,h2,h3⟩ e he
    rcases (show e=0 ∨ e=1 ∨ e=2 ∨ e=3 by omega_using [he]) with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · intro h
    exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)⟩

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

/-! ## From `ResidentRejTry.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

def reduceRegisterCode (r : VReg) : List Instr :=
 [.umov .x .x6 r 0,.umov .x .x7 r 1,.logic .and .x .x6 .x6 .x7,
  .logic .eor .x .x6 .x6 .x12]

theorem reduceRegister_ok (s : State) (r : VReg) :
    WP isa (.block (reduceRegisterCode r)) s fun t => Only [.x6,.x7] s t ∧ t.v=s.v ∧
      t.gpr .x6=(vdword (s.v r) 0 &&& vdword (s.v r) 1) ^^^ s.gpr .x12 := by
  have h : WP isa (.block (reduceRegisterCode r)) s fun t => Only [.x6,.x7] s t ∧
      t.gpr .x6=(vdword (s.v r) 0 &&& vdword (s.v r) 1) ^^^ s.gpr .x12 := by
    let a := s.write .x .x6 (vdword (s.v r) 0)
    let b := a.write .x .x7 (vdword (s.v r) 1)
    have ha : Only [.x6] s a := only_write _ _ _ _
    have hb : Only [.x7] a b := only_write _ _ _ _
    refine WP.cons (s' := a) rfl (WP.cons (s' := b) rfl ?_)
    refine wp_and fun c hc ec => wp_eor fun t ht et => wp_nil ?_
    refine ⟨(((ha.trans hb).trans hc).trans ht).mono (by decide),?_⟩
    rw [et,ec,hb.get .x6,hc.get .x12,hb.get .x12,ha.get .x12]
    rfl
  exact WP.mono (WP.keepV (by rfl : (reduceRegisterCode r).all (fun i => !writesV i)=true) h)
    fun _ ⟨⟨hk,hv⟩,hvec⟩ => ⟨hk,hvec,hv⟩

def reduceCode : List Instr := reduceRegisterCode .v2

theorem reduce_ok (s : State) :
    WP isa (.block reduceCode) s fun t => Only [.x6,.x7] s t ∧ t.v=s.v ∧
      t.gpr .x6=(vdword (s.v .v2) 0 &&& vdword (s.v .v2) 1) ^^^ s.gpr .x12 :=
  reduceRegister_ok s .v2

/-- Complete four-candidate probe, with an exact branch flag and vector
frame suitable for composing probes into the sixteen-candidate path. -/
theorem vectorTry_ok {s : State}
    (hr : InRegions (s.rd++s.wr) (s.gpr .x2) 16)
    (hi : s.v .v3=gatherIndex) :
    WP isa (.block vectorTry) s fun t =>
      Keep [.x6,.x7] s t ∧ t.mem=s.mem ∧
      (∀r,r≠.v0 → r≠.v1 → r≠.v2 → t.v r=s.v r) ∧
      t.v .v1=candidates (s.mem.read (s.gpr .x2) 16) (s.v .v4) ∧
      t.gpr .x6=
        (vdword (accepted (candidates (s.mem.read (s.gpr .x2) 16) (s.v .v4)) (s.v .v5)) 0 &&&
         vdword (accepted (candidates (s.mem.read (s.gpr .x2) 16) (s.v .v4)) (s.v .v5)) 1) ^^^ s.gpr .x12 := by
  refine wp_ldrq (a := s.gpr .x2) (by decide) (ptr_zero _) hr fun a ha => ?_
  rw [show ([Instr.vop (.tbl .v1 .v0 .v3),.vop (.logic .and .v1 .v1 .v4),
      .vop (.sub .s4 .v2 .v1 .v5),.vop (.shift .ushr .s4 .v2 .v2 31),
      .umov .x .x6 .v2 0,.umov .x .x7 .v2 1,.logic .and .x .x6 .x6 .x7,
      .logic .eor .x .x6 .x6 .x12] : List Instr) =
      ([.vop (.tbl .v1 .v0 .v3),.vop (.logic .and .v1 .v1 .v4),
      .vop (.sub .s4 .v2 .v1 .v5),.vop (.shift .ushr .s4 .v2 .v2 31)] : List Instr)++reduceCode from rfl,
    WP.block_append_iff]
  refine WP.mono (decode_ok (d := .v1) (by decide) (by decide) (by decide)
    (by rw [ha.other .v3 (by decide)]; exact hi)) fun b ⟨hb,hv,hflag⟩ => ?_
  refine WP.mono (reduce_ok b) fun t ⟨ht,hvec,hx⟩ => ?_
  refine ⟨((ha.chg.keep.trans hb.keep).trans ht.keep).mono (by decide),
    ht.mem.trans (hb.mem.trans ha.mem),?_,?_,?_⟩
  · intro r h0 h1 h2
    rw [hvec,hb.v r (by simpa using And.intro h1 h2),ha.other r h0]
  · rw [hvec,hv,ha.v,ha.other .v4 (by decide)]
  · rw [hx,hflag,ha.v,ha.other .v4 (by decide),ha.other .v5 (by decide),hb.gpr,ha.gpr]

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlDsa.Sample

/-- Canonical integer represented by three source bytes. -/
def candidate (m : Mem) (p : Addr) : Nat := rnZ (m p) (m (p+1)) (m (p+2))

theorem candidate_bound (m : Mem) (p : Addr) : candidate m p<2^23 := by
  have h0 := (m p).isLt
  have h1 := (m (p+1)).isLt
  have h2 := (m (p+2)).isLt
  simp only [candidate,rnZ]
  omega_using []

private theorem three_toNat (m : Mem) (p : Addr) :
    (m.read p 3).toNat = (m p).toNat+256*(m (p+1)).toNat+65536*(m (p+2)).toNat := by
  simp only [Mem.read,BitVec.toNat_append]
  have he : p+1+1=p+2 := by bv_omega
  rw [he]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (m p).isLt,
      ← Nat.shiftLeft_add_eq_or_of_lt (m (p+1)).isLt,
      ← Nat.shiftLeft_add_eq_or_of_lt (m (p+2)).isLt]
  simp only [Nat.shiftLeft_eq,show (0#0).toNat=0 from rfl]
  omega_using []

theorem candidate_read (m : Mem) (p : Addr) :
    (((m.read p 3).setWidth 32) &&& 0x7fffff).toNat = candidate m p := by
  have hmask (x : BitVec 32) : (x &&& 0x7fffff).toNat=x.toNat%2^23 := by
    rw [BitVec.toNat_and,show (0x7fffff : BitVec 32).toNat=2^23-1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  rw [hmask,BitVec.toNat_setWidth_of_le (by decide),three_toNat]
  have h0 := (m p).isLt
  have h1 := (m (p+1)).isLt
  simp only [candidate,rnZ]
  omega_using []

/-- The same candidate is obtained by the scalar unaligned word load. -/
theorem scalar_candidate (m : Mem) (p : Addr) :
    (((m.readW p 32).setWidth 64) &&& 0x7fffff).toNat=candidate m p := by
  have he : (((m.readW p 32).setWidth 64) &&& 0x7fffff)=
      ((((m.read p 3).setWidth 32) &&& 0x7fffff).setWidth 64) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_setWidth,Mem.readW]
    by_cases hb : i<23
    · have hm64 : (0x7fffff : BitVec 64).getLsbD i=true := by
        rw [show (0x7fffff : BitVec 64)=BitVec.ofNat 64 (2^23-1) from rfl]
        simp only [BitVec.getLsbD_ofNat,Nat.testBit_two_pow_sub_one,hb,hi,decide_true,Bool.and_true]
      have hm32 : (0x7fffff : BitVec 32).getLsbD i=true := by
        rw [show (0x7fffff : BitVec 32)=BitVec.ofNat 32 (2^23-1) from rfl]
        simp only [BitVec.getLsbD_ofNat,Nat.testBit_two_pow_sub_one,hb,show i<32 by omega_using [hb],decide_true,Bool.and_true]
      simp only [hm64,hm32,Bool.and_true]
      rw [getLsbD_read m 4 p i (by omega_using [hb]),getLsbD_read m 3 p i (by omega_using [hb])]
    · have hm64 : (0x7fffff : BitVec 64).getLsbD i=false := by
        rw [show (0x7fffff : BitVec 64)=BitVec.ofNat 64 (2^23-1) from rfl]
        simp only [BitVec.getLsbD_ofNat,Nat.testBit_two_pow_sub_one,hb,decide_false,Bool.and_false]
      have hm32 : (0x7fffff : BitVec 32).getLsbD i=false := by
        rw [show (0x7fffff : BitVec 32)=BitVec.ofNat 32 (2^23-1) from rfl]
        simp only [BitVec.getLsbD_ofNat,Nat.testBit_two_pow_sub_one,hb,decide_false,Bool.and_false]
      simp only [hm64,hm32,Bool.and_false]
  rw [he,BitVec.toNat_setWidth_of_le (by decide),candidate_read]

/-- Gathered and scalar fallback candidates agree exactly. -/
theorem candidates_word (m : Mem) (p : Addr) (mask : BitVec 128) {e : Nat} (he : e<4)
    (hm : vword mask e=0x7fffff) :
    (vword (candidates (m.read p 16) mask) e).toNat=candidate m (p+BitVec.ofNat 64 (3*e)) := by
  rw [candidates,vword,BitVec.extractLsb'_and]
  change ((vword (gatherValue (m.read p 16)) e) &&& vword mask e).toNat=_
  rw [hm,gather_word m p he,candidate_read]

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

/-! ### `MlDsa.AArch64.Optimized.ResidentRejChoice`, which this module and modules that import it used -/

section

/-! ## From `ResidentRejStore.lean` -/

@[expose] public section

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Proof.MlDsa.Sample
open VG.Spec.MlDsa (Zq)
open VG.Proof.MlDsa (coeffAt)
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej
open VG.Proof.MlDsa.AArch64.Arith.Neon (coeffAt_write16)

/-- A vector store appends four accepted coefficients without touching an
already accepted prefix. -/
theorem stored_append_four {m : Mem} {p : Addr} {L W : List Zq} {v : BitVec 128}
    (hL : Stored m p L) (hsize : L.length+4≤256) (hlen : W.length=4)
    (hv : ∀e<4,(vword v e).toNat=(W.getD e 0).val) :
    Stored (m.write (coeffAddr p L.length) 16 v) p (L++W) := by
  intro i hi
  have hb : i<256 := by rw [List.length_append,hlen] at hi; omega_using [hsize, hi]
  rw [coeffAt_write16 _ _ hsize _ hb]
  by_cases h : i<L.length
  · rw [ite_eq_right (by omega_using [h]),List.getD_eq_getElem?_getD,List.getElem?_append_left h]
    exact hL i h
  · rw [ite_eq_left (by rw [List.length_append,hlen] at hi; omega_using [hi, h]),
      List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega_using [h])]
    apply BitVec.eq_of_toNat_eq
    rw [zw_toNat]
    exact hv (i-L.length) (by rw [List.length_append,hlen] at hi; omega_using [hi])

/-- Successful vector acceptance stores all four values in one write and
advances exactly as four scalar acceptances would. -/
theorem vectorAccept_ok {s : State} {p : Addr} {L W : List Zq}
    (hL : Stored s.mem p L) (hsize : L.length+4≤256) (hlen : W.length=4)
    (hv : ∀e<4,(vword (s.v .v1) e).toNat=(W.getD e 0).val)
    (h3 : s.gpr .x3=coeffAddr p L.length)
    (h4 : (s.gpr .x4).toNat=256-L.length)
    (hw : InRegions s.wr (s.gpr .x3) 16) :
    WP isa (.block vectorAccept) s fun t =>
      Keep [.x3,.x4] s t ∧ Frame [polyR p] s.mem t.mem ∧
      t.mem=s.mem.write (s.gpr .x3) 16 (s.v .v1) ∧
      t.gpr .x3=coeffAddr p (L++W).length ∧
      (t.gpr .x4).toNat=256-(L++W).length ∧ Stored t.mem p (L++W) := by
  refine wp_strq (a := s.gpr .x3) (by decide) (ptr_zero _) hw fun a ha =>
    wp_addImm (by decide) fun b hb eb => wp_subImm (by decide) fun t ht et => wp_nil ?_
  have hm : t.mem=s.mem.write (s.gpr .x3) 16 (s.v .v1) := by rw [ht.mem,hb.mem,ha.mem]
  refine ⟨((ha.keep.trans hb.keep).trans ht.keep).mono (by decide),?_,hm,?_,?_,?_⟩
  · rw [hm,h3]
    exact (Frame.refl _ _).write (List.mem_singleton_self _) _
      (Offset.contains_base p (by omega_using [hsize]) (by omega_using [hsize]))
  · rw [ht.get .x3,eb,ha.gpr,h3,List.length_append,hlen,coeffAddr,coeffAddr]
    rw [Offset.add_add]
    congr 1
  · rw [et,hb.get .x4,ha.gpr,toNat_sub_c _ 4 (by decide),h4,List.length_append,hlen,
      ite_eq_left (by omega_using [hsize])]
    omega_using []
  · rw [hm,h3]
    exact stored_append_four hL hsize hlen hv

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

/-! ## From `ResidentRejLane.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Proof.MlDsa.Sample
open VG.Impl.MlDsa.AArch64.Sample
open VG.Proof.MlDsa.AArch64.Sample.RejNtt (acc accept_ok)
open VG.Spec.MlDsa (Zq q)

/-- Scalar fallback on one already gathered lane. The selected lane is
zero-extended, and every vector (including unprocessed lanes) is preserved. -/
theorem lane_ok {s : State} {r : VReg} {e : Nat} {p : Addr} {L : List Zq}
    (he : e<4) (hz : (vword (s.v r) e).toNat<2^23)
    (h9 : (s.gpr .x9).toNat=q) (h3 : s.gpr .x3=coeffAddr p L.length)
    (h4 : (s.gpr .x4).toNat=256-L.length) (hL : L.length<256)
    (hst : Stored s.mem p L) (hw : InRegions s.wr (coeffAddr p L.length) 4) :
    WP isa (.block (.umov .w .x11 r e :: rnAccept)) s fun t =>
      Keep [.x11,.x3,.x4,.x13,.x14,.x15] s t ∧ t.v=s.v ∧
      Frame [polyR p] s.mem t.mem ∧
      t.gpr .x3=coeffAddr p (acc L (vword (s.v r) e).toNat).length ∧
      (t.gpr .x4).toNat=256-(acc L (vword (s.v r) e).toNat).length ∧
      Stored t.mem p (acc L (vword (s.v r) e).toNat) := by
  have h : WP isa (.block (.umov .w .x11 r e :: rnAccept)) s fun t =>
      Keep [.x11,.x3,.x4,.x13,.x14,.x15] s t ∧
      Frame [polyR p] s.mem t.mem ∧
      t.gpr .x3=coeffAddr p (acc L (vword (s.v r) e).toNat).length ∧
      (t.gpr .x4).toNat=256-(acc L (vword (s.v r) e).toNat).length ∧
      Stored t.mem p (acc L (vword (s.v r) e).toNat) := by
    refine wp_x (d := .x11) (v := (vword (s.v r) e).setWidth 64)
      (by simp only [reduceExec,Size.bits,show e*32<128 by omega_using [he],ite_true]; rfl) fun a ha ea => ?_
    refine WP.mono (accept_ok (aP := p) (L := L) (z := (vword (s.v r) e).toNat)
      (by rw [ea,BitVec.toNat_setWidth_of_le (by decide)]) hz
      (by rw [ha.get .x9]; exact h9) (by rw [ha.get .x3]; exact h3)
      (by rw [ha.get .x4]; exact h4) hL (by rw [ha.mem]; exact hst)
      (by rw [ha.wr]; exact hw)) fun t ⟨hk,hf,hp,hcount,hstored⟩ => ?_
    exact ⟨(ha.keep.trans hk).mono (by decide),by rw [←ha.mem]; exact hf,hp,hcount,hstored⟩
  refine WP.mono (WP.keepV (by rfl) h) ?_
  rintro t ⟨⟨hk,hf,hp,hcount,hstored⟩,hv⟩
  exact ⟨hk,hv,hf,hp,hcount,hstored⟩

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

/-! ## From `ResidentRejFallback.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Proof.MlDsa.Sample
open VG.Impl.MlDsa.AArch64.Sample
open VG.Proof.MlDsa.AArch64.Sample.RejNtt (acc acc_length)
open VG.Spec.MlDsa (Zq q)

def laneFold (v : VReg → BitVec 128) : List (VReg×Nat) → List Zq → List Zq
 | [], L => L
 | (r,e)::rs, L => laneFold v rs (acc L (vword (v r) e).toNat)

/-- On the all-accepted branch the fallback's logical result is an append,
which is exactly the result written by the vector store. -/
theorem laneFold_all {v : VReg → BitVec 128} (rs : List (VReg×Nat)) (L : List Zq)
    (h : ∀r e,(r,e)∈rs → (vword (v r) e).toNat<q) :
    laneFold v rs L=L++rs.map (fun (r,e) => Fin.ofNat q (vword (v r) e).toNat) := by
  induction rs generalizing L with
  | nil => simp only [laneFold,List.map_nil,List.append_nil]
  | cons re rs ih =>
    rcases re with ⟨r,e⟩
    rw [laneFold,acc,ite_eq_left (h r e List.mem_cons_self),
      ih _ (fun r' e' hm => h r' e' (List.mem_cons_of_mem _ hm))]
    simp only [List.map_cons,List.append_assoc,List.singleton_append]

def lanesCode (rs : List (VReg×Nat)) : List Instr :=
 rs.flatMap fun (r,e) => .umov .w .x11 r e :: rnAccept

abbrev fallbackRegs : List Reg := [.x11,.x3,.x4,.x13,.x14,.x15]

/-- Fixed-size scalar fallback is ordered identically to the source byte
stream, even when any subset of candidates is rejected. -/
theorem lanes_ok (rs : List (VReg×Nat)) {s : State} {p : Addr} {L : List Zq}
    (hr : ∀r e,(r,e)∈rs → e<4 ∧ (vword (s.v r) e).toNat<2^23)
    (h9 : (s.gpr .x9).toNat=q) (h3 : s.gpr .x3=coeffAddr p L.length)
    (h4 : (s.gpr .x4).toNat=256-L.length) (hL : L.length+rs.length≤256)
    (hst : Stored s.mem p L) (hw : ∀i<256,InRegions s.wr (coeffAddr p i) 4) :
    WP isa (.block (lanesCode rs)) s fun t =>
      Keep fallbackRegs s t ∧ t.v=s.v ∧ Frame [polyR p] s.mem t.mem ∧
      t.gpr .x3=coeffAddr p (laneFold s.v rs L).length ∧
      (t.gpr .x4).toNat=256-(laneFold s.v rs L).length ∧
      Stored t.mem p (laneFold s.v rs L) := by
  induction rs generalizing s L with
  | nil =>
    exact WP.block_nil_iff.mpr ⟨Keep.refl _ _,rfl,Frame.refl _ _,h3,h4,hst⟩
  | cons re rs ih =>
    rcases re with ⟨r,e⟩
    have hb := hr r e (List.mem_cons_self)
    have hl : L.length<256 := by simp only [List.length_cons] at hL; omega_using [hL]
    have hnext : (acc L (vword (s.v r) e).toNat).length+rs.length≤256 := by
      rw [acc_length]
      simp only [List.length_cons] at hL
      split <;> omega_using [hL]
    rw [lanesCode,List.flatMap_cons,WP.block_append_iff]
    refine WP.mono (lane_ok hb.1 hb.2 h9 h3 h4 hl hst (hw _ hl))
      fun a ⟨ha,hvec,hframe,hptr,hcount,hstored⟩ => ?_
    refine WP.mono (ih (s := a) (L := acc L (vword (s.v r) e).toNat)
      (fun r' e' hm => by rw [hvec]; exact hr r' e' (List.mem_cons_of_mem _ hm))
      (by rw [ha.get .x9]; exact h9) hptr hcount hnext hstored
      (fun i hi => by rw [ha.wr]; exact hw i hi)) fun t ⟨ht,hvec',hf,hp,hc,hs⟩ => ?_
    rw [hvec] at hp hc hs
    exact ⟨(ha.trans ht).mono (by simp [fallbackRegs]),hvec'.trans hvec,hframe.trans hf,hp,hc,hs⟩

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

/-! ## From `ResidentRejChoice.lean` -/

section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Proof.MlDsa.Sample
open VG.Spec.MlDsa (Zq q)
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

def fourLanes : List (VReg×Nat) := [(.v1,0),(.v1,1),(.v1,2),(.v1,3)]

def fourValues (v : BitVec 128) : List Zq :=
 [Fin.ofNat q (vword v 0).toNat,Fin.ofNat q (vword v 1).toNat,
  Fin.ofNat q (vword v 2).toNat,Fin.ofNat q (vword v 3).toNat]

theorem fourLanes_all {s : State} {L : List Zq}
    (h : ∀e<4,(vword (s.v .v1) e).toNat<q) :
    laneFold s.v fourLanes L=L++fourValues (s.v .v1) := by
  rw [laneFold_all _ _ (by
    intro r e hr
    simp only [fourLanes,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hr
    rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact h _ (by decide))]
  rfl

def ChoicePost (s : State) (p : Addr) (L : List Zq) (t : State) : Prop :=
 Keep fallbackRegs s t ∧ t.v=s.v ∧ Frame [polyR p] s.mem t.mem ∧
 t.gpr .x3=coeffAddr p (laneFold s.v fourLanes L).length ∧
 (t.gpr .x4).toNat=256-(laneFold s.v fourLanes L).length ∧
 Stored t.mem p (laneFold s.v fourLanes L)

/-- The vector fast store and ordered scalar fallback have the same logical
result. No assumption about which candidates are accepted is imposed. -/
theorem fourChoice_ok {s : State} {p : Addr} {L : List Zq}
    (hz : ∀e<4,(vword (s.v .v1) e).toNat<2^23)
    (hf : s.gpr .x6=0 ↔ ∀e<4,(vword (s.v .v1) e).toNat<q)
    (h9 : (s.gpr .x9).toNat=q) (h3 : s.gpr .x3=coeffAddr p L.length)
    (h4 : (s.gpr .x4).toNat=256-L.length) (hL : L.length+4≤256)
    (hst : Stored s.mem p L)
    (hw : ∀i<256,InRegions s.wr (coeffAddr p i) 4)
    (hw16 : InRegions s.wr (s.gpr .x3) 16) :
    WP isa (.ite (.zero .x .x6) (.block vectorAccept) (.block vectorReject)) s
      (ChoicePost s p L) := by
  by_cases he : s.gpr .x6=0
  · have ha := hf.mp he
    refine WP.ite true (by rw [eval_zero,he]; rfl) (fun _ => ?_) (fun h => Bool.noConfusion h)
    have hv (e : Nat) (he' : e<4) :
        (vword (s.v .v1) e).toNat=((fourValues (s.v .v1)).getD e 0).val := by
      have hh := ha e he'
      rcases (show e=0 ∨ e=1 ∨ e=2 ∨ e=3 by omega_using [he']) with rfl | rfl | rfl | rfl
      all_goals exact (Nat.mod_eq_of_lt hh).symm
    refine WP.mono (WP.keepV (by decide) (vectorAccept_ok hst hL (by rfl) hv h3 h4 hw16))
      fun t ⟨⟨hk,hframe,_,hp,hcount,hs⟩,hvec⟩ => ?_
    unfold ChoicePost
    rw [fourLanes_all ha]
    exact ⟨hk.mono (by decide),hvec,hframe,hp,hcount,hs⟩
  · refine WP.ite false (by rw [eval_zero,show (s.gpr .x6 == 0)=false from beq_eq_false_iff_ne.mpr he])
      (fun h => Bool.noConfusion h) (fun _ => ?_)
    have hcode : vectorReject=lanesCode fourLanes := rfl
    rw [hcode]
    refine WP.mono (lanes_ok fourLanes (s := s) (p := p) (L := L) (by
      intro r e hr
      simp only [fourLanes,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hr
      rcases hr with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      all_goals exact ⟨by decide,hz _ (by decide)⟩) h9 h3 h4 hL hst hw)
      fun t ⟨hk,hvec,hframe,hp,hcount,hs⟩ => ⟨hk,hvec,hframe,hp,hcount,hs⟩

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej

end

end

end

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
open VG VG.AArch64
open VG.Proof.MlKem.AArch64
open VG.Proof.MlDsa.Sample
open VG.Proof.MlDsa.AArch64.Sample.RejNtt (acc)
open VG.Spec.MlDsa (Zq q)
open VG.Impl.MlDsa.AArch64.Optimized.ResidentRej

def fourResult (m : Mem) (p : Addr) (L : List Zq) : List Zq :=
 acc (acc (acc (acc L (candidate m p)) (candidate m (p+3)))
   (candidate m (p+6))) (candidate m (p+9))

/-- `gatherIndex` with `4 k` added to each byte; the carry out of a top byte
is lost, so that what it selects is arbitrary. -/
def wideIndex : Nat → BitVec 128
 | 1 => 0x030f0e0d030c0b0a0309080703060504
 | 2 => 0x0713121107100f0e070d0c0b070a0908
 | _ => 0x0b1716150b1413120b11100f0b0e0d0c

structure Constants (s : State) : Prop where
 index : s.v .v3=gatherIndex
 wide : s.v .v23=wideIndex 1 ∧ s.v .v22=wideIndex 2 ∧ s.v .v21=wideIndex 3
 mask : ∀e<4,vword (s.v .v4) e=0x7fffff
 modulus : ∀e<4,vword (s.v .v5) e=8380417
 ones : s.gpr .x12=0x100000001
 qreg : (s.gpr .x9).toNat=q

/-- Four decoded coefficients are consumed in their original stream order,
regardless of whether the vector fast path or scalar fallback executes. -/
theorem fourStep_ok {s : State} {p : Addr} {L : List Zq}
    (hconst : Constants s)
    (hr : InRegions (s.rd++s.wr) (s.gpr .x2) 16)
    (h3 : s.gpr .x3=coeffAddr p L.length)
    (h4 : (s.gpr .x4).toNat=256-L.length) (hL : L.length+4≤256)
    (hst : Stored s.mem p L)
    (hw : ∀i<256,InRegions s.wr (coeffAddr p i) 4)
    (hw16 : InRegions s.wr (s.gpr .x3) 16) :
    WP isa (.seq (.block vectorTry)
      (.ite (.zero .x .x6) (.block vectorAccept) (.block vectorReject))) s fun t =>
      Keep (([.x6,.x7] : List Reg)++fallbackRegs) s t ∧
      Frame [polyR p] s.mem t.mem ∧ Constants t ∧
      t.gpr .x3=coeffAddr p (fourResult s.mem (s.gpr .x2) L).length ∧
      (t.gpr .x4).toNat=256-(fourResult s.mem (s.gpr .x2) L).length ∧
      Stored t.mem p (fourResult s.mem (s.gpr .x2) L) := by
  refine WP.seq (WP.mono (vectorTry_ok hr hconst.index)
    fun a ⟨ha,hm,hvec,hv,hflag⟩ => ?_)
  have hval (e : Nat) (he : e<4) :
      (vword (a.v .v1) e).toNat=candidate s.mem (s.gpr .x2+BitVec.ofNat 64 (3*e)) := by
    rw [hv]
    exact candidates_word s.mem _ _ he (hconst.mask e he)
  have hbound (e : Nat) (he : e<4) : (vword (a.v .v1) e).toNat<2^23 := by
    rw [hval e he]; exact candidate_bound _ _
  have hbranch : a.gpr .x6=0 ↔ ∀e<4,(vword (a.v .v1) e).toNat<q := by
    rw [hflag,hconst.ones]
    have hh := accepted_all (candidates (s.mem.read (s.gpr .x2) 16) (s.v .v4)) (s.v .v5)
      hconst.modulus (by intro e he; rw [←hv]; exact hbound e he)
    simpa only [hv] using hh
  have hresult : laneFold a.v fourLanes L=fourResult s.mem (s.gpr .x2) L := by
    simp only [laneFold,fourLanes]
    rw [hval 0 (by decide),hval 1 (by decide),hval 2 (by decide),hval 3 (by decide)]
    rw [show s.gpr .x2+BitVec.ofNat 64 (3*0)=s.gpr .x2 by bv_omega_arith]
    rfl
  refine WP.mono (fourChoice_ok (p := p) (L := L) hbound hbranch (by rw [ha.get .x9]; exact hconst.qreg)
    (by rw [ha.get .x3]; exact h3) (by rw [ha.get .x4]; exact h4) hL
    (by rw [hm]; exact hst) (fun i hi => by rw [ha.wr]; exact hw i hi)
    (by rw [ha.wr,ha.get .x3]; exact hw16)) fun t ⟨ht,hvfinal,hframe,hp,hcount,hstored⟩ => ?_
  rw [hresult] at hp hcount hstored
  refine ⟨ha.trans ht,by rw [←hm]; exact hframe,?_,hp,hcount,hstored⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [hvfinal,hvec .v3 (by decide) (by decide) (by decide)]; exact hconst.index
  · rw [hvfinal,hvec .v21 (by decide) (by decide) (by decide),hvec .v22 (by decide) (by decide) (by decide),
      hvec .v23 (by decide) (by decide) (by decide)]
    exact hconst.wide
  · intro e he
    rw [hvfinal,hvec .v4 (by decide) (by decide) (by decide)]; exact hconst.mask e he
  · intro e he
    rw [hvfinal,hvec .v5 (by decide) (by decide) (by decide)]; exact hconst.modulus e he
  · rw [ht.get .x12,ha.get .x12]; exact hconst.ones
  · rw [ht.get .x9,ha.get .x9]; exact hconst.qreg

end VG.Proof.MlDsa.AArch64.Optimized.ResidentRej
