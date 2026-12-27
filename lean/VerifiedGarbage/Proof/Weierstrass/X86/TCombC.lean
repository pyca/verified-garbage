module

public import VerifiedGarbage.Impl.Weierstrass.X86.TCombC
public import VerifiedGarbage.Proof.Weierstrass.X86.TCombB
public import VerifiedGarbage.Proof.Weierstrass.HambCheckS
import VerifiedGarbage.Proof.Weierstrass.X86.TCombDigit
import VerifiedGarbage.Proof.Weierstrass.X86.TCombOne
import VerifiedGarbage.Proof.Weierstrass.X86.Loop
import VerifiedGarbage.Proof.Weierstrass.X86.Copy
import VerifiedGarbage.Proof.Weierstrass.CombFrame
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Weierstrass.Unch
import VerifiedGarbage.Proof.Mont.X86.Instr

/-!
# Hamburg's signed comb with the top combs undoubled, on x86 (32-bit)

`TCombCfg.combC` (`Impl/Weierstrass/X86/TCombC.lean`): `combB` of
`Proof/Weierstrass/X86/TCombB.lean`, but round `i`'s top entry is read,
already `2^i` times, from row `nc - 1 + i` of `tbl ++ S` (`HambS`), and its
accumulator `D` is never doubled (`CInv`: `D` holds `2^i` times what `combB`'s
does). The entry (`hentryC_ok`) is `hentry_ok`'s, from the row `rowC` that the
code puts in `esi` around the selection; `combC_ok` ends as `combH_ok` does.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86.TCombC

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Mont VG.Impl.Weierstrass.X86 VG.Impl.Weierstrass
open VG.Proof.Mont.X86 VG.Proof.Mont VG.Proof.Weierstrass VG.Proof.Weierstrass.X86
open VG.Proof.Weierstrass.X86.TCombH VG.Proof.Weierstrass.X86.TCombB
open Spec.Weierstrass

/-! ## The entry's row -/

/-- The row of comb `c` in round `i`: `nc - 1 + i` for the top comb, else `c`. -/
def rowC (nc c i : Nat) : Nat := if c = nc - 1 then nc - 1 + i else c

/-- What comb `c`'s entry in round `i` stands for: `2^i` times the top digit,
else the digit. -/
def zC (B t s nc c i : Nat) : Int := if c = nc - 1 then 2 ^ i * hDig B t s (nc - 1) i else hDig B t s c i

theorem zC_pt {C : Curve} {P : Point C} {nc t s : Nat} {tbl S : List (List (Nat × Nat))}
    (hT : HambOk C P nc t s tbl) (hS : HambS C P nc t s S) (ht : 1 ≤ t) {B i c : Nat} (hi : i < s)
    (hc : c < nc) :
    zmul (zC B t s nc c i) P = if hTop B t s c i then ptN C (combAt (tbl ++ S) (rowC nc c i) (hIdx B t s c i))
      else negPt (ptN C (combAt (tbl ++ S) (rowC nc c i) (hIdx B t s c i))) := by
  unfold zC rowC
  split
  · rename_i h; subst h; exact hDig_topF hT hS ht (by omega_using [hc]) hi B
  · exact hDig_ptF hT ht hc B i

/-- The row to `eax`, from `esi = c + 2²² i`. -/
theorem rowC_ok (s : State) {nc c i : Nat} (hc : c < 256) (hi : i < 1024) (hnc : nc ≤ 256)
    (g : s.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr c i)) :
    WP isa (hrowC nc) s fun t => t.gpr .eax = BitVec.ofNat 32 (rowC nc c i) ∧ CKeeps [.eax, .ecx] s t := by
  unfold hrowC
  refine WP.seq (WP.mono (hcIs_ok s (v := nc - 1) hc (by omega_arith) g) fun u ⟨zu, ku⟩ => ?_)
  obtain gu : u.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [ku.1 _ (by decide), g]
  refine WP.ite _ zu (fun h => ?_) (fun h => ?_)
  · obtain ht : c = nc - 1 := of_decide_eq_true h
    crun [gu]
    refine ⟨?_, fun r hr => ?_,
      by simp only [RegUpd.mem_setReg, RegUpd.mem_arithFlags, RegUpd.mem_setFlags, ku.2.1],
      by simp only [RegUpd.rd_setReg, RegUpd.rd_arithFlags, RegUpd.rd_setFlags, ku.2.2.1],
      by simp only [RegUpd.wr_setReg, RegUpd.wr_arithFlags, RegUpd.wr_setFlags, ku.2.2.2]⟩
    · rw [hctr_and hc, hctr_shr hc hi, rowC, ite_eq_left ht, ← BitVec.ofNat_add, ht, Nat.add_comm]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [RegUpd.gpr_arithFlags, RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr.1, hr.2, ite_false]
      exact ku.1 r (by simp only [List.mem_singleton]; exact hr.1)
  · obtain ht : c ≠ nc - 1 := of_decide_eq_false h
    crun [gu]
    refine ⟨?_, fun r hr => ?_,
      by simp only [RegUpd.mem_setReg, RegUpd.mem_arithFlags, ku.2.1],
      by simp only [RegUpd.rd_setReg, RegUpd.rd_arithFlags, ku.2.2.1],
      by simp only [RegUpd.wr_setReg, RegUpd.wr_arithFlags, ku.2.2.2]⟩
    · rw [hctr_and hc, rowC, ite_eq_right ht]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [RegUpd.gpr_arithFlags, RegUpd.gpr_setReg, hr.1]
      exact ku.1 r (by simp only [List.mem_singleton]; exact hr.1)

/-- `selSetupE`: `selSetup_ok`'s, from the row in `eax`. -/
theorem selSetupE_ok (K : TCombCfg) {s : State} {base : Addr} {size v j : Nat} {T : BitVec 32}
    {dd : Nat} (hs : Scr s base size dd) (hptr : K.ptr + 4 ≤ size)
    (hb : s.gpr .eax = BitVec.ofNat 32 v) (hrow : v * K.tblBytes % 2 ^ 32 = j * K.tblBytes % 2 ^ 32)
    (hT : s.mem.readW (off base K.ptr) 32 = T) (htb : K.tblBytes < 2 ^ 32) :
    WP isa (.block K.selSetupE) s fun t => t.gpr .edx = T + BitVec.ofNat 32 (j * K.tblBytes) ∧
      CKeeps [.eax, .ecx, .edx] s t := by
  have hea : (s.gpr .edi + BitVec.ofNat 32 K.ptr).setWidth 64 = off base K.ptr :=
    hs.ea (d := K.ptr) (by omega_using [hptr])
  have hread := hs.read hptr
  apply WP.of_runBlock
  simp only [TCombCfg.selSetupE, runBlock_cons, runStep_some, runBlock_nil, exec, readSrc,
    execAlu, execMul, State.load32, State.ea, sc, at_, hb, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
    RegUpd.gpr_setFlags, RegUpd.rd_setReg, RegUpd.wr_setReg, RegUpd.mem_setReg,
    RegUpd.rd_setFlags, RegUpd.wr_setFlags, RegUpd.mem_setFlags, hea, hread, hT,
    Option.map_some, Option.bind_some, ite_true, ite_false, reduceCtorEq,
    Option.some.injEq, exists_eq_left']
  refine ⟨?_, fun r hr => ?_, rfl, rfl, rfl⟩
  · congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt htb, Nat.mod_mul_mod]
    exact hrow
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, hr.1, hr.2.1, hr.2.2,
      ite_false]

/-- `selectE`: `selectWith_ok` for `selSetupE`. -/
theorem selectE_ok (K : TCombCfg) {s : State} {base : Addr} {size : Nat} {dd : Nat} (hs : Scr s base size dd)
    (hn : 1 ≤ K.M.n ∧ K.M.n ≤ 12) (hH : K.H < 2 ^ 31) (htb : K.tblBytes < 2 ^ 32)
    (hptr : K.ptr + 4 ≤ size) (hexy : K.E.y = K.E.x + 8 * K.M.n)
    (hy : K.E.y + 8 * K.M.n ≤ size) (hz : K.E.z + 8 * K.M.n ≤ size)
    (hxz : K.E.x + 16 * K.M.n ≤ K.E.z ∨ K.E.z + 8 * K.M.n ≤ K.E.x)
    (hzero : K.zero + 8 * K.M.n ≤ size)
    (h0xy : K.zero + 8 * K.M.n ≤ K.E.x ∨ K.E.x + 16 * K.M.n ≤ K.zero)
    (h0z : K.zero + 8 * K.M.n ≤ K.E.z ∨ K.E.z + 8 * K.M.n ≤ K.zero)
    (hone : K.one < 2 ^ (64 * K.M.n)) (h0 : wordsVal s.mem base K.zero K.M.n = 0)
    {v j a : Nat} {T : BitVec 32} (hb : s.gpr .eax = BitVec.ofNat 32 v)
    (hrow : v * K.tblBytes % 2 ^ 32 = j * K.tblBytes % 2 ^ 32) (h8 : s.gpr .ebx = BitVec.ofNat 32 a) (ha : a ≤ K.H)
    (hT : s.mem.readW (off base K.ptr) 32 = T)
    (hreg : InRegions (s.rd ++ s.wr) ((T + BitVec.ofNat 32 (j * K.tblBytes)).setWidth 64) K.tblBytes)
    (hX : ((T + BitVec.ofNat 32 (j * K.tblBytes)).setWidth 64).toNat + K.tblBytes ≤ 2 ^ 32)
    (hout : ∀ d < K.tblBytes, size ≤ ofs base ((T + BitVec.ofNat 32 (j * K.tblBytes)).setWidth 64 + BitVec.ofNat 64 d)) :
    WP isa (.block K.selectE) s
      (SelPost K base s a ((T + BitVec.ofNat 32 (j * K.tblBytes)).setWidth 64)) :=
  selectWith_ok K hs hn hH htb hexy hy hz hxz hzero h0xy h0z hone h0 (selSetupE_ok K hs hptr hb hrow hT htb)
    h8 ha hreg hX hout

/-! ## The entry -/

/-- The signed entry of comb `c` in round `i` (`esi = c + 2²² i`): selected
from row `rowC` of `tbl ++ S`, and negated for a clear top tooth. -/
theorem hentryC_ok {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size B st nc i c : Nat} {T : Addr}
    {tbl S : List (List (Nat × Nat))} (hH : HLay K size st nc) (hC : Law C)
    (hV : HVals K C P st nc tbl) (hS4 : HambS C P nc K.w st S) (hpn : C.p < 2 ^ (64 * K.M.n))
    {s : State} (hs : Scr s base size (Mont.mulDepth K.F))
    (hM : ModOkW K.M size C.p s.mem base) (hi : i < st) (hc : c < nc)
    (hx : s.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr c i))
    (hbits : ∀ t < K.kbytes, s.mem (off base (K.bits + t)) = if B.testBit t then 1 else 0)
    (hz : wordsVal s.mem base K.zero K.M.n = 0) (hTs : (s.mem.readW (off base K.ptr) 32).setWidth 64 = T)
    (hTM : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl ++ S)))
    (hout : ∀ q < (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl ++ S)).length, ∀ b < 8,
      size ≤ ofs base (T + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 b)) :
    WP isa (K.hentryC st nc) s fun s' => EPost K C P base size (zC B K.w st nc c i) s s' ∧
      tmv C K.M.n base s' K.E.z = 1 := by
  have hL := hH.lay
  have hn := hs.nowrap
  have hsz := hL.sz
  have hw := hL.w
  have hw2 := hH.w2
  have hnn := hL.n
  have hbits' := hL.bits
  have hkb := hH.kbytes
  have hnc8 := hH.nc8
  have hst10 := hH.st10
  have hc8 : c < 256 := by omega_arith
  have hi10 : i < 1024 := by omega_arith
  have hHle : K.H ≤ 128 := by
    unfold TCombCfg.H; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show K.w - 1 ≤ 7 by omega_using [hw]))
      (by decide)
  have hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have htmp : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ K.M.tmp ∨ K.M.tmp + 8 * K.M.n ≤ x :=
    fun x hx => hL.comb.lay.tmp x hx
  have hmo : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ K.M.mo ∨ K.M.mo + 8 * K.M.n ≤ x :=
    fun x hx => hL.comb.lay.mo x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have ap : ∀ {x y : Nat}, x ∈ combWs K.toComb → y ∈ combWs K.toComb → x ≠ y →
      x + 8 * K.M.n ≤ y ∨ y + 8 * K.M.n ≤ x := fun hx hy h => hL.comb.apart₂ hx hy h
  have hexy := hL.exy
  have hEx := hle K.E.x (by tcomb_mem)
  have hEy := hle K.E.y (by tcomb_mem)
  have hEz := hle K.E.z (by tcomb_mem)
  have hneg := hle K.neg (by tcomb_mem)
  have hzl := hle K.zero (by tcomb_mem)
  have hbN : K.bits + K.w * st * nc ≤ size := by omega_using [hbits', hkb]
  have hbitsN : ∀ q < K.w * st * nc, s.mem (off base (K.bits + q)) = if B.testBit q then 1 else 0 :=
    fun q hq => hbits q (by omega_using [hq, hkb])
  have hws : K.w * st < 2 ^ 32 := by
    have := Nat.mul_le_mul (show K.w ≤ 8 by omega_arith) (show st ≤ 1023 from hst10); omega_arith
  unfold TCombCfg.hentryC
  refine WP.seq (WP.mono (hdigit_ok K hs (B := B) hw2 hw.2 hws hi hc hbN hc8 hi10 hx hbitsN)
    fun s₁ ⟨m₁, k₁⟩ => ?_)
  have hs₁ := hs.of_keeps k₁.keeps (by decide)
  have hx₁ : s₁.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr c i) := by rw [k₁.1 _ (by decide), hx]
  -- The row `j` to `eax`.
  refine WP.seq (WP.mono (rowC_ok (nc := nc) s₁ hc8 hi10 (by omega_arith) hx₁) fun s₁b ⟨gb, kb⟩ => ?_)
  obtain hrows : rowC nc c i < nc + (st - 1) := by unfold rowC; split <;> omega_arith
  have hs₁b : Scr s₁b base size _ := hs₁.of_keeps kb.keeps (by decide) (by decide)
  have m₁b : s₁b.gpr .ebx = BitVec.ofNat 32 (hIdx B K.w st c i + 1) := by
    rw [kb.1 _ (by decide), m₁]
  have mm : s₁b.mem = s₁.mem := kb.2.1
  have rr : s₁b.rd ++ s₁b.wr = s₁.rd ++ s₁.wr := by rw [kb.2.2.1, kb.2.2.2]
  have hidx := hIdx_lt B K.w st c i
  have hmag : hIdx B K.w st c i + 1 ≤ K.H := hidx
  have hlen := tcombWords_length (n := K.M.n) (R := 2 ^ (64 * K.M.n)) (p := C.p) (lenF hV.hamb hS4).1 (lenF hV.hamb hS4).2
  have hreg : InRegions (s₁b.rd ++ s₁b.wr) (T + BitVec.ofNat 64 (rowC nc c i * K.tblBytes)) K.tblBytes := by
    obtain ⟨r, hr, hc'⟩ := hTM.rd
    refine ⟨r, by rw [rr, k₁.2.2.1, k₁.2.2.2]; exact hr, Region.contains_off hc' ?_⟩
    rw [hlen, TCombCfg.tblBytes]
    have h2 := Nat.mul_le_mul_right (16 * K.M.n * K.H) (show rowC nc c i + 1 ≤ nc + (st - 1) from hrows)
    rw [Nat.succ_mul] at h2
    have e : 16 * K.M.n * K.H = 8 * (2 ^ (K.w - 1) * (2 * K.M.n)) := by
      rw [TCombCfg.H, Nat.mul_comm (2 ^ (K.w - 1)), ← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [Nat.mul_left_comm 8 (nc + (st - 1)), ← e]
    omega_using [h2]
  have hbytes : 8 * (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl ++ S)).length = (nc + (st - 1)) * K.tblBytes := by
    rw [hlen, TCombCfg.tblBytes, TCombCfg.H]
    calc
      _ = (8 * 2) * ((nc + (st - 1)) * 2 ^ (K.w - 1) * K.M.n) := by ac_rfl
      _ = (nc + (st - 1)) * (16 * K.M.n * 2 ^ (K.w - 1)) := by change 16 * _ = _; ac_rfl
  have hbound : T.toNat + rowC nc c i * K.tblBytes + K.tblBytes ≤ 2 ^ 32 := by
    have ht := hTM.nowrap
    rw [hbytes] at ht
    have hb := Nat.mul_le_mul_right K.tblBytes (show rowC nc c i + 1 ≤ nc + (st - 1) from hrows)
    rw [Nat.add_mul, Nat.one_mul] at hb; omega_using [ht, hb]
  have hptrnat : (s.mem.readW (off base K.ptr) 32).toNat = T.toNat := by
    rw [← hTs, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
      have := (s.mem.readW (off base K.ptr) 32).isLt; omega_using [])]
  have hpos : 0 < K.tblBytes := by
    unfold TCombCfg.tblBytes TCombCfg.H
    exact Nat.mul_pos (by omega_using [hnn]) (Nat.two_pow_pos _)
  have haddr : ((s.mem.readW (off base K.ptr) 32 + BitVec.ofNat 32 (rowC nc c i * K.tblBytes)).setWidth 64) =
      T + BitVec.ofNat 64 (rowC nc c i * K.tblBytes) := by
    change addr _ _ = _
    rw [addr_eq (by omega_using [hbound, hptrnat, hpos]), hTs]
  have haddrNat : (T + BitVec.ofNat 64 (rowC nc c i * K.tblBytes)).toNat = T.toNat + rowC nc c i * K.tblBytes := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega_using [hbound] : rowC nc c i * K.tblBytes < 2 ^ 64), Nat.mod_eq_of_lt (by omega_using [hbound])]
  have h0x := combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb])
    (K.E.x, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb])
  have h0y := combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb])
    (K.E.y, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb])
  have h0z := combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb])
    (K.E.z, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb])
  refine WP.seq (WP.mono (selectE_ok K hs₁b hnn (by omega_using [hHle]) (by have := hL.tbl; omega_using [this]) hL.ptr_le hexy hEy hEz
    (by
      have := ap (x := K.E.x) (y := K.E.z) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)
      have := ap (x := K.E.y) (y := K.E.z) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); omega_arith) hzl (by dsimp only [TCombCfg.toComb] at h0x h0y; omega_using [hexy, h0x, h0y]) h0z (Nat.lt_trans hV.one_lt hpn)
    (by rw [mm, k₁.2.1]; exact hz) gb rfl m₁b hmag (T := s.mem.readW (off base K.ptr) 32)
    (by rw [mm, k₁.2.1]) (by rw [haddr]; exact hreg) (by rw [haddr, haddrNat]; exact hbound)
    (by rw [haddr]; exact tbl_out_at hout hbytes hrows)) fun s₂ S₂₀ => ?_)
  rw [haddr] at S₂₀
  obtain ⟨ex₂, ey₂, ez₂, k₂, U₂⟩ : wordsVal s₂.mem base K.E.x K.M.n = (if 1 ≤ hIdx B K.w st c i + 1 then
        wordsVal s₁b.mem (T + BitVec.ofNat 64 (rowC nc c i * K.tblBytes)) (16 * K.M.n * (hIdx B K.w st c i + 1 - 1))
          K.M.n else 0) ∧
      wordsVal s₂.mem base K.E.y K.M.n = (if 1 ≤ hIdx B K.w st c i + 1 then
        wordsVal s₁b.mem (T + BitVec.ofNat 64 (rowC nc c i * K.tblBytes))
          (16 * K.M.n * (hIdx B K.w st c i + 1 - 1) + 8 * K.M.n) K.M.n else K.one) ∧
      wordsVal s₂.mem base K.E.z K.M.n = (if 1 ≤ hIdx B K.w st c i + 1 then K.one else 0) ∧
      Keeps [.eax, .ecx, .edx] s₁ s₂ ∧
      Unch base [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n)] s₁.mem s₂.mem := by
    refine ⟨S₂₀.x, S₂₀.y, S₂₀.z,
      ⟨fun r hr => ?_, by rw [S₂₀.keep.2.1, kb.2.2.1], by rw [S₂₀.keep.2.2, kb.2.2.2]⟩,
      by rw [← mm]; exact S₂₀.unch⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨ra, rc, rd⟩ := hr
    have h1 : r ∉ [Reg.eax, .ecx, .edx] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨ra, rc, rd⟩
    have h2 : r ∉ [Reg.eax, .ecx] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨ra, rc⟩
    rw [S₂₀.keep.1 _ h1, kb.1 _ h2]
  rw [mm, k₁.2.1] at ex₂ ey₂
  rw [k₁.2.1] at U₂
  have h1 : 1 ≤ hIdx B K.w st c i + 1 := Nat.le_add_left 1 _
  rw [ite_eq_left h1, Nat.add_sub_cancel] at ex₂ ey₂
  rw [ite_eq_left h1] at ez₂
  have hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  have hent := tbl_entry hTM (lenF hV.hamb hS4).1 (lenF hV.hamb hS4).2 hrows hidx
    (Nat.lt_trans (Nat.mod_lt _ hp0) hpn) (Nat.lt_trans (Nat.mod_lt _ hp0) hpn)
  rw [← TCombCfg.H, ← TCombCfg.tblBytes] at hent
  rw [hent.1] at ex₂
  rw [hent.2] at ey₂
  have hs₂ := hs₁.of_keeps k₂ (by decide)
  have hmoE : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n)],
      K.M.mo + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.M.mo := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · have := hmo K.E.x (by tcomb_mem); dsimp only; omega_using [this]
    · have := hmo K.E.y (by tcomb_mem); dsimp only; omega_using [this]
    · have := hmo K.E.z (by tcomb_mem); dsimp only; omega_using [this]
  have hM₂ : ModOkW K.M size C.p s₂.mem base := hM.unch U₂ hmoE (by omega_using [hn])
  have hz₂ : wordsVal s₂.mem base K.zero K.M.n = 0 := by
    have hzW := combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb])
    rw [U₂.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;>
        exact hzW _ (by simp [combW, combWs, TCombCfg.toComb])) (by omega_using [hsz, hzl]), hz]
  have hEy₂ : wordsVal s₂.mem base K.E.y K.M.n < C.p := by rw [ey₂]; exact Nat.mod_lt _ hp0
  refine WP.seq (WP.mono (subC_ok (hL.wkOk hV.fn).toCallCfg hs₂ (o := K.neg) (a := K.zero) (b := K.E.y)
    (hL.wsl _ (by tcomb_mem)) (hL.wsl _ (by tcomb_mem)) (hL.wsl _ (by tcomb_mem))
    (by rw [hz₂]; exact hp0) hEy₂) fun s₃ ⟨k₃, e₃⟩ => ?_)
  have hs₃ : Scr s₃ base size _ := k₃.scr hs₂
  have U₃ := k₃.unch
  have hwkx := hL.wsl K.E.x (by tcomb_mem)
  have hwky := hL.wsl K.E.y (by tcomb_mem)
  have hwkz := hL.wsl K.E.z (by tcomb_mem)
  have hwkbits := hL.wk_bits
  have hx₃ : s₃.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr c i) := by
    rw [k₃.gpr _ esi_not_clob, k₂.1 _ (by decide), hx₁]
  have hbits₃ : ∀ t < K.w * st * nc, s₃.mem (off base (K.bits + t)) = if B.testBit t then 1 else 0 := by
    intro t ht
    have ht' : t < K.kbytes := by omega_using [ht, hkb]
    have hbw := hL.bits_w
    rw [U₃.byte (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · have := hbw (K.neg, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [ht', this]
        · have := hbw (K.M.tmp, 8 * K.M.n) (by simp [combW, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [ht', this]
        · dsimp only; omega_using [hwkbits, ht']
        · dsimp only [Mont.outW]; omega_using [hsz, hbits', ht']) (by omega_using [hsz, hbits', ht']),
      U₂.byte (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        · have := hbw (K.E.x, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [ht', this]
        · have := hbw (K.E.y, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [ht', this]
        · have := hbw (K.E.z, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [ht', this]) (by omega_using [hsz, hbits', ht'])]
    exact hbits t ht'
  refine WP.seq (WP.mono (hsignMask_ok K hs₃ (B := B) (by omega_arith) hws hi hc hbN hc8 hi10 hx₃ hbits₃)
    fun s₄ ⟨x₄, k₄⟩ => ?_)
  have hs₄ := hs₃.of_keeps k₄.keeps (by decide)
  refine WP.mono (selWords_ok hs₄ (!hTop B K.w st c i) x₄ (o := K.E.y)
    (a := K.E.y) (b := K.neg) hEy hEy hneg (Or.inl (Nat.le_refl _))
      (by have := ap (x := K.E.y) (y := K.neg) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); omega_using [this])) fun s₅ ⟨e₅, k₅, O₅⟩ => ?_
  -- The values.
  have m₄ : s₄.mem = s₃.mem := k₄.2.1
  have vx : wordsVal s₅.mem base K.E.x K.M.n = wordsVal s₂.mem base K.E.x K.M.n := by
    rw [O₅.wordsVal (ap (x := K.E.x) (y := K.E.y) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)) (by omega_using [hsz, hEx]), m₄, U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · have := ap (x := K.E.x) (y := K.neg) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); dsimp only; omega_using [this]
      · have := htmp K.E.x (by tcomb_mem); dsimp only; omega_using [this]
      · dsimp only; omega_using [hwkx]
      · dsimp only [Mont.outW]; omega_using [hsz, hEx]) (by omega_using [hsz, hEx])]
  have vz : wordsVal s₅.mem base K.E.z K.M.n = wordsVal s₂.mem base K.E.z K.M.n := by
    rw [O₅.wordsVal (ap (x := K.E.z) (y := K.E.y) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)) (by omega_using [hsz, hEz]), m₄, U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · have := ap (x := K.E.z) (y := K.neg) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); dsimp only; omega_using [this]
      · have := htmp K.E.z (by tcomb_mem); dsimp only; omega_using [this]
      · dsimp only; omega_using [hwkz]
      · dsimp only [Mont.outW]; omega_using [hsz, hEz]) (by omega_using [hsz, hEz])]
  have vy₃ : wordsVal s₃.mem base K.E.y K.M.n = wordsVal s₂.mem base K.E.y K.M.n :=
    U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · have := ap (x := K.E.y) (y := K.neg) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); dsimp only; omega_using [this]
      · have := htmp K.E.y (by tcomb_mem); dsimp only; omega_using [this]
      · dsimp only; omega_using [hwky]
      · dsimp only [Mont.outW]; omega_using [hsz, hEy]) (by omega_using [hsz, hEy])
  have vy : wordsVal s₅.mem base K.E.y K.M.n = if (!hTop B K.w st c i) then
      (0 + C.p - wordsVal s₂.mem base K.E.y K.M.n) % C.p else wordsVal s₂.mem base K.E.y K.M.n := by
    rw [e₅, m₄, e₃, hz₂, vy₃]
  -- The point the selected entry represents.
  have hR : Rep C (tmv C K.M.n base s₂ K.E.x) (tmv C K.M.n base s₂ K.E.y) (tmv C K.M.n base s₂ K.E.z)
      (ptN C (combAt (tbl ++ S) (rowC nc c i) (hIdx B K.w st c i))) := by
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [ex₂, ey₂, ez₂, toM_mont hV.unit, toM_mont hV.unit, hV.one]
    exact rep_affine' hC _ _
  have hcl : ∀ r ∈ [Reg.eax, .ecx, .edx, .ebx, .ebp], r ∈ clob := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · simp [clob]
    · simp [clob]
    · simp [clob]
    · simp [clob]
    · simp [clob]
  refine ⟨⟨hs₄.of_keeps k₅ (by decide), ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (((((CKeeps.regs k₁).mono fun r hr => hcl r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h | h | h <;> simp [h])).trans (k₂.mono fun r hr => hcl r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h | h <;> simp [h]))).trans
      ⟨k₃.gpr, k₃.rd, k₃.wr⟩).trans ((CKeeps.regs k₄).mono fun r hr => hcl r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h | h <;> simp [h]))).trans
      (k₅.mono fun r hr => hcl r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h <;> simp [h]))
  · refine ((U₂.trans (U₃.trans (m₄ ▸ O₅.unch))).mono ?_)
    intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hw ⊢
    (repeat' (obtain rfl | hw := hw)) <;> simp only [true_or, or_true]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [vx, ex₂]; exact Nat.mod_lt _ hp0
    · rw [vy]; split
      · exact Nat.mod_lt _ hp0
      · exact hEy₂
    · rw [vz, ez₂]; exact hV.one_lt
  · have ex : tmv C K.M.n base s₅ K.E.x = tmv C K.M.n base s₂ K.E.x := by
      show toM _ _ _ = toM _ _ _; rw [vx]
    have ez : tmv C K.M.n base s₅ K.E.z = tmv C K.M.n base s₂ K.E.z := by
      show toM _ _ _ = toM _ _ _; rw [vz]
    rw [ex, ez, zC_pt hV.hamb hS4 (by omega_arith) hi hc]
    cases ht : hTop B K.w st c i
    · have hy : tmv C K.M.n base s₅ K.E.y = -tmv C K.M.n base s₂ K.E.y := by
        show toM _ _ _ = -toM _ _ _
        rw [vy, ht]
        simp only [Bool.not_false, ↓reduceIte]
        rw [toM_sub (by omega_using [hEy₂]), toM_zero]
        grind
      rw [hy]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Rep.negY hR
    · have hy : tmv C K.M.n base s₅ K.E.y = tmv C K.M.n base s₂ K.E.y := by
        show toM _ _ _ = toM _ _ _
        rw [vy, ht]; rfl
      rw [hy]
      simp only [↓reduceIte]
      exact hR
  · show toM _ _ _ = 1
    rw [vz, ez₂, hV.one]


/-! ## A comb's step -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size st nc B : Nat} {T : Addr}
  {tbl S : List (List (Nat × Nat))}
theorem topC_ok (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl) (hS : HSafe C nc K.w st)
    (hnc2 : 2 ≤ nc) {s₀ w : State} (hM : ModOkW K.M size C.p s₀.mem base) {i : Nat} (hi : i < st)
    (I : HPre K base size s₀ (TCombCfg.hctr (nc - 1) i) w)
    (le : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal w.mem base x K.M.n < C.p)
    (re : Rep C (tmv C K.M.n base w K.E.x) (tmv C K.M.n base w K.E.y) (tmv C K.M.n base w K.E.z)
      (zmul (2 ^ i * hDig B K.w st (nc - 1) i) P))
    (ze : tmv C K.M.n base w K.E.z = 1) {Xa : Point C} (ja : JA K C base w K.A Xa)
    (jd : i + 1 < st → JA K C base w K.D (zmul (2 ^ i * (2 * hAccT B K.w st nc (i + 1))) P)) :
    WP isa (.seq (.block (hIs (nc - 1) (st - 1))) (.ite .e (.block (copyPt K.M.n K.D K.E))
      (fprog K.F (jmaddIP K.S K.D K.E)))) w fun a => HPre K base size s₀ (TCombCfg.hctr (nc - 1) i) a ∧
        JA K C base a K.A Xa ∧
        JA K C base a K.D (zmul (2 ^ i * (2 * hAccT B K.w st nc (i + 1)) + 2 ^ i * hDig B K.w st (nc - 1) i) P) := by
  have hL := hH.lay
  have hnc8 := hH.nc8
  have hst10 := hH.st10
  obtain hP := hV.hamb.onP
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  refine WP.seq (hIs_ok (by unfold TCombCfg.hctr; omega_arith) (by unfold TCombCfg.hctr; omega_arith) I.esi
    fun w₂ f₂ z₂ => ?_)
  obtain I₂ := hpreFlags I f₂
  obtain e₂ : ∀ p, SameP K base w₂ w p p := fun _ => ⟨by rw [f₂.mem], by rw [f₂.mem], by rw [f₂.mem]⟩
  obtain le₂ : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal w₂.mem base x K.M.n < C.p := fun x hx => by
    rw [f₂.mem]; exact le x hx
  obtain tm : ∀ x, tmv C K.M.n base w₂ x = tmv C K.M.n base w x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [f₂.mem]
  refine WP.ite _ z₂ (fun h => ?_) (fun h => ?_)
  · -- Round `st - 1`: `D = E`.
    obtain hl : i = st - 1 := by have := of_decide_eq_true h; unfold TCombCfg.hctr at this; omega_arith
    refine WP.mono (copyC_ok hH I₂ d_ws e_ws (fun x hx y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> nd_ne hnd) (by nd_ne hnd))
      fun a ⟨Ia, ea, ua⟩ => ⟨Ia, ?_, ?_⟩
    · refine (ja.congr (e₂ _)).congr (sameP_of hL d_ws ua a_ws fun x hx y hy => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> nd_ne hnd
    · rw [show i + 1 = st by omega_arith, hAccT_top, Int.mul_zero, Int.mul_zero, Int.zero_add]
      refine JA.congr (p' := K.E) ea (entry_ja le₂ ?_ (by rw [tm]; exact ze))
      rw [tm, tm, tm]; exact re
  · -- Below: `D = D + E` in place.
    obtain hi1 : i + 1 < st := by
      have := of_decide_eq_false h; unfold TCombCfg.hctr at this; omega_arith
    obtain ⟨hne, -, hT0⟩ := hamb_topC_ne hC hP hV.hamb.dbl hS.nG hS.n0 hS.cop hS.odd (t := K.w) (s := st)
      (nc := nc) hH.st1 (by have := hH.w2; omega_arith)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega_arith))) hS.bound) hi B
    refine WP.mono (jmadd_ok hH hC hV hS.am3 hM I₂ (apartD hL) dw_ws (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> tcomb_mem)
      (hC.onCurve_zmul hP _) (hC.onCurve_zmul hP _) ((jd hi1).congr (e₂ _))
      (fun x hx => le₂ x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega_arith))
      (entry_affine hC (by rw [tm, tm, tm]; exact re) (by rw [tm]; exact ze)) (hT0 hi1) hne)
      fun a ⟨Ia, ka, ja'⟩ => ⟨Ia, ?_, ?_⟩
    · refine (ja.congr (e₂ _)).congr (sameP_of hL dw_ws ka.unch a_ws fun x hx y hy => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [rcbW, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        nd_ne hnd
    · rw [← hC.add_zmul hP]; exact ja'


/-- `BInv`, but `D` holds `2^i` times what it holds there, and the tables are
`tbl ++ S`. -/
def CInv (K : TCombCfg) (C : Curve) (P : Point C) (base : Addr) (size B st nc : Nat) (T : Addr)
    (tbl S : List (List (Nat × Nat))) (s₀ : State) (i c : Nat) (s : State) : Prop :=
  HPre K base size s₀ (TCombCfg.hctr c i) s ∧
  TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl ++ S)) ∧
  ((1 ≤ c ∨ i + 1 < st) → JA K C base s K.A
    (zmul (2 * hAccJ B K.w st nc (i + 1) + hPre B K.w st i (min c (nc - 1))) P)) ∧
  ((i + 1 < st ∨ c = nc) → JA K C base s K.D
    (zmul (2 ^ i * (2 * hAccT B K.w st nc (i + 1)) +
      (if c = nc then 2 ^ i * hDig B K.w st (nc - 1) i else 0)) P))

/-- Comb `c` of round `i`: its entry, then the branch, then the counter. -/
theorem stepC_ok (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) (hS : HSafe C nc K.w st) (hnc2 : 2 ≤ nc) {s₀ : State}
    (hM : ModOkW K.M size C.p s₀.mem base)
    (hS4 : HambS C P nc K.w st S)
    (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl ++ S)))
    (hsp : SpOk (K.stepC st nc) (20 + Mont.mulDepth K.F)) {s : State} {i c : Nat} (hi : i < st) (hc : c < nc)
    (I : CInv K C P base size B st nc T tbl S s₀ i c s) :
    WP isa (K.stepC st nc) s fun t =>
      CInv K C P base size B st nc T tbl S s₀ i (c + 1) t ∧ t.zf = some (decide (c + 1 = nc)) := by
  obtain ⟨Ip, tb, Ia, Id⟩ := I
  have hL := hH.lay
  have hnc8 := hH.nc8
  have hst10 := hH.st10
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hsp₀ : s.gpr .esp = s₀.gpr .esp := Ip.keep.1 _ (by decide)
  have hwr₀ : s.wr = s₀.wr := Ip.keep.2.2
  refine WP.withSp hsp (by rw [hsp₀]; exact hF.sp_lo) ?_
  unfold TCombCfg.stepC
  refine WP.seq (WP.mono (hentryC_ok hH hC hV hS4 hpn Ip.scr (Ip.mod hL hM) hi hc Ip.esi (Ip.bits hL hH.kJ hF)
    (Ip.zero hL hF) (Ip.tsym hL hF) tb hF.out) fun s₃ ⟨E₃, zE₃⟩ => ?_)
  obtain hEW : ∀ w ∈ progW K.M K.wk [K.E.x, K.E.y, K.E.z, K.neg], w ∈ combWx K :=
    progW_combWx' en_ws
  obtain P₃ : HPre K base size s₀ (TCombCfg.hctr c i) s₃ :=
    ⟨E₃.scr, by rw [E₃.keep.1 _ esi_not_clob]; exact Ip.esi, Ip.keep.trans (E₃.keep.mono clob_powClob),
      (Ip.unch.trans (E₃.unch.mono hEW)).mono fun w hw => by
        rcases List.mem_append.mp hw with hw | hw <;> exact hw⟩
  obtain eA₃ : SameP K base s₃ s K.A K.A := sameP_of hL en_ws E₃.unch a_ws fun x hx y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> nd_ne hnd
  obtain eD₃ : SameP K base s₃ s K.D K.D := sameP_of hL en_ws E₃.unch d_ws fun x hx y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> nd_ne hnd
  refine WP.seq (WP.mono (hcIs_ok s₃ (v := nc - 1) (by omega_arith) (by omega_arith) P₃.esi) fun s₄ ⟨z₄, k₄⟩ => ?_)
  obtain P₄ : HPre K base size s₀ (TCombCfg.hctr c i) s₄ :=
    ⟨P₃.scr.of_keeps k₄.keeps (by decide) (by decide), by rw [k₄.1 _ (by decide)]; exact P₃.esi,
      P₃.keep.trans (k₄.keeps.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact clob_powClob _ (by simp [clob])),
      by rw [k₄.2.1]; exact P₃.unch⟩
  obtain e₄ : ∀ p, SameP K base s₄ s₃ p p := fun _ => ⟨by rw [k₄.2.1], by rw [k₄.2.1], by rw [k₄.2.1]⟩
  obtain tm₄ : ∀ x, tmv C K.M.n base s₄ x = tmv C K.M.n base s₃ x := fun x => by
    show toM _ _ _ = toM _ _ _; rw [k₄.2.1]
  obtain le₄ : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s₄.mem base x K.M.n < C.p := fun x hx => by
    rw [k₄.2.1]; exact E₃.lt x hx
  obtain re₄ : Rep C (tmv C K.M.n base s₄ K.E.x) (tmv C K.M.n base s₄ K.E.y) (tmv C K.M.n base s₄ K.E.z)
      (zmul (zC B K.w st nc c i) P) := by rw [tm₄, tm₄, tm₄]; exact E₃.rep
  obtain ze₄ : tmv C K.M.n base s₄ K.E.z = 1 := by rw [tm₄]; exact zE₃
  obtain branch : WP isa (.ite .e
      (.seq (.block (hIs (nc - 1) (st - 1))) (.ite .e (.block (copyPt K.M.n K.D K.E))
        (fprog K.F (jmaddIP K.S K.D K.E))))
      (.seq (.block (hIs 0 (st - 1))) (.ite .e (.block (copyPt K.M.n K.A K.E))
        (fprog K.F (jmaddIP K.S K.A K.E))))) s₄ fun a =>
      HPre K base size s₀ (TCombCfg.hctr c i) a ∧
      ((1 ≤ c + 1 ∨ i + 1 < st) → JA K C base a K.A
        (zmul (2 * hAccJ B K.w st nc (i + 1) + hPre B K.w st i (min (c + 1) (nc - 1))) P)) ∧
      ((i + 1 < st ∨ c + 1 = nc) → JA K C base a K.D
        (zmul (2 ^ i * (2 * hAccT B K.w st nc (i + 1)) +
          (if c + 1 = nc then 2 ^ i * hDig B K.w st (nc - 1) i else 0)) P)) := by
    refine WP.ite _ z₄ (fun h => ?_) (fun h => ?_)
    · obtain ht : c = nc - 1 := of_decide_eq_true h
      subst ht
      obtain ja : JA K C base s₄ K.A
          (zmul (2 * hAccJ B K.w st nc (i + 1) + hPre B K.w st i (min (nc - 1) (nc - 1))) P) :=
        ((Ia (.inl (by omega_arith))).congr eA₃).congr (e₄ _)
      refine WP.mono (topC_ok (B := B) hH hC hV hS hnc2 hM hi P₄ le₄ (by rw [zC, ite_eq_left rfl] at re₄; exact re₄)
        ze₄ ja fun hi1 => ?_) fun a ⟨Ia', ja', jd'⟩ => ⟨Ia', fun _ => ?_, fun _ => ?_⟩
      · obtain j := Id (.inl hi1)
        rw [ite_eq_right (by omega_arith : ¬ nc - 1 = nc), Int.add_zero] at j
        exact (j.congr eD₃).congr (e₄ _)
      · rw [show min (nc - 1 + 1) (nc - 1) = min (nc - 1) (nc - 1) by omega_arith]; exact ja'
      · rw [ite_eq_left (by omega_arith : nc - 1 + 1 = nc)]; exact jd'
    · obtain ht : c ≠ nc - 1 := of_decide_eq_false h
      refine WP.mono (lowB_ok (B := B) hH hC hV hS hnc2 hM hi (by omega_arith) P₄ le₄ (by rw [zC, ite_eq_right ht] at re₄; exact re₄) ze₄ (fun hg => ?_)
        (Xd := zmul (2 ^ i * (2 * hAccT B K.w st nc (i + 1)) + 0) P) fun hi1 => ?_)
        fun a ⟨Ia', ja', jd'⟩ => ⟨Ia', fun _ => ?_, fun hg => ?_⟩
      · obtain j := Ia hg
        rw [show min c (nc - 1) = c by omega_arith] at j
        exact (j.congr eA₃).congr (e₄ _)
      · obtain j := Id (.inl hi1)
        rw [ite_eq_right (by omega_arith : ¬ c = nc)] at j
        exact (j.congr eD₃).congr (e₄ _)
      · rw [show min (c + 1) (nc - 1) = c + 1 by omega_arith]; exact ja'
      · rw [ite_eq_right (by omega_arith : ¬ c + 1 = nc)]
        exact jd' (hg.resolve_right (by omega_arith))
  refine WP.seq (WP.mono branch fun a ⟨Ia', ja', jd'⟩ => ?_)
  refine WP.mono (incr_ok hc hnc8 (by omega_arith) Ia'.esi) fun t ⟨gt, zt, kt⟩ fr => ⟨⟨?_, ?_, ?_, ?_⟩, zt⟩
  · exact ⟨Ia'.scr.of_keeps kt.keeps (by decide) (by decide), gt,
      Ia'.keep.trans (kt.keeps.mono fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact clob_powClob _ (by simp [clob])
        · exact List.mem_cons_self ..), by rw [kt.2.1]; exact Ia'.unch⟩
  · exact hF.tblAt hwr₀ hsp₀ tb (by rw [kt.2.2.1, kt.2.2.2, Ia'.keep.2.1, Ia'.keep.2.2, Ip.keep.2.1, Ip.keep.2.2]) fr
  · intro g; exact (ja' g).congr ⟨by rw [kt.2.1], by rw [kt.2.1], by rw [kt.2.1]⟩
  · intro g; exact (jd' g).congr ⟨by rw [kt.2.1], by rw [kt.2.1], by rw [kt.2.1]⟩

/-- `stepC_ok`, counted down: comb `nc - j` of round `i`. -/
theorem stepJC_ok (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) (hS : HSafe C nc K.w st) (hnc2 : 2 ≤ nc) {s₀ : State}
    (hM : ModOkW K.M size C.p s₀.mem base)
    (hS4 : HambS C P nc K.w st S)
    (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl ++ S)))
    (hsp : SpOk (K.stepC st nc) (20 + Mont.mulDepth K.F)) {i : Nat} (hi : i < st) {j : Nat} {s : State} (h1 : 1 ≤ j) (h2 : j ≤ nc)
    (L : CInv K C P base size B st nc T tbl S s₀ i (nc - j) s) :
    WP isa (K.stepC st nc) s fun t =>
      CInv K C P base size B st nc T tbl S s₀ i (nc - (j - 1)) t ∧ t.zf = some (decide (j - 1 = 0)) := by
  refine WP.mono (stepC_ok hH hC hV hpn hS hnc2 hM hS4 hF hsp (c := nc - j) hi (by omega_arith) L)
    fun t' ⟨I', z'⟩ => ⟨?_, ?_⟩
  · rw [show nc - (j - 1) = nc - j + 1 by omega_arith]; exact I'
  · rw [z']; exact congrArg some (decide_eq_decide.mpr ⟨fun e => by omega_arith, fun e => by omega_arith⟩)

/-- A round's combs from the first up. -/
theorem stepLoopC_ok (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) (hS : HSafe C nc K.w st) (hnc2 : 2 ≤ nc) {s₀ : State}
    (hM : ModOkW K.M size C.p s₀.mem base)
    (hS4 : HambS C P nc K.w st S)
    (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl ++ S)))
    (hsp : SpOk (K.stepC st nc) (20 + Mont.mulDepth K.F)) {s : State} {i : Nat} (hi : i < st)
    (I : CInv K C P base size B st nc T tbl S s₀ i 0 s) :
    WP isa (.loop (K.stepC st nc) .ne) s fun t => CInv K C P base size B st nc T tbl S s₀ i nc t :=
  countLoop_ok (Inv := fun j t => CInv K C P base size B st nc T tbl S s₀ i (nc - j) t)
    (n := nc) (fun _ _ h1 h2 L => stepJC_ok hH hC hV hpn hS hnc2 hM hS4 hF hsp hi h1 h2 L)
    (fun t L => by rw [Nat.sub_zero] at L; exact L) (by omega_arith) (by rw [Nat.sub_self]; exact I)


end

/-! ## The rounds, and the comb -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size st nc B : Nat} {T : Addr}
  {tbl S : List (List (Nat × Nat))}

/-- `BRounds`, but `D` holds `[2^k hAccT k]P`, and the tables are `tbl ++ S`. -/
def CRounds (K : TCombCfg) (C : Curve) (P : Point C) (base : Addr) (size B st nc : Nat) (T : Addr)
    (tbl S : List (List (Nat × Nat))) (s₀ : State) (k : Nat) (s : State) : Prop :=
  HPre K base size s₀ (TCombCfg.hctr 0 k) s ∧
  TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl ++ S)) ∧
  (k < st → JA K C base s K.A (zmul (hAccJ B K.w st nc k) P) ∧
    JA K C base s K.D (zmul (2 ^ k * hAccT B K.w st nc k) P))

/-- `A = 2 A` in place, `D` kept. -/
theorem dblA_ok (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl) (ha : AM3 C)
    {s₀ : State} (hM : ModOkW K.M size C.p s₀.mem base) {ws : List (BitVec 64)}
    (hF : TCombFixed K C base size s₀ B T ws)
    (hsp : SpOk (fprog K.F (dblJMulT K.S K.A)) (20 + Mont.mulDepth K.F)) {s : State} {j : Nat} (I : HPre K base size s₀ j s)
    (tb : TblMem s T ws) {X Y : Point C}
    (hX : onCurve C X = true) (ja : JA K C base s K.A X) (jd : JA K C base s K.D Y) :
    WP isa (fprog K.F (dblJMulT K.S K.A)) s fun t => HPre K base size s₀ j t ∧ TblMem t T ws ∧
      JA K C base t K.A (Spec.Weierstrass.add X X) ∧ JA K C base t K.D Y := by
  have hL := hH.lay
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hsp₀ : s.gpr .esp = s₀.gpr .esp := I.keep.1 _ (by decide)
  have hwr₀ : s.wr = s₀.wr := I.keep.2.2
  refine WP.withSp hsp (by rw [hsp₀]; exact hF.sp_lo) ?_
  obtain dS : ∀ x ∈ [K.D.x, K.D.y], x ∈ combSlots K.toComb := fun x hx =>
    combWs_slots _ x (d_ws x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega_arith))
  refine WP.mono (dbl_ok hH hC hV ha hM I (apartAD hL) aw_ws dS hX ja
    (fun x hx => jd.1 x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; omega_arith)))
    fun t ⟨It, kt, jt⟩ fr => ⟨It, hF.tblAt hwr₀ hsp₀ tb
      (by rw [It.keep.2.1, It.keep.2.2, I.keep.2.1, I.keep.2.2]) fr, jt, jd.congr (sameP_of hL aw_ws kt.unch d_ws
        fun x hx y hy => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          simp only [rcbW, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            nd_ne hnd)⟩

theorem headC_ok (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl)
    (hS : HSafe C nc K.w st) (hnc2 : 2 ≤ nc) {s₀ : State}
    (hM : ModOkW K.M size C.p s₀.mem base)
    (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl ++ S)))
    (hsp : SpOk (K.headC st) (20 + Mont.mulDepth K.F)) {k : Nat} (h1 : 1 ≤ k) (h2 : k ≤ st) {s : State}
    (I : CRounds K C P base size B st nc T tbl S s₀ k s) :
    WP isa (K.headC st) s (CInv K C P base size B st nc T tbl S s₀ (k - 1) 0) := by
  obtain ⟨Ip, tb, Ia⟩ := I
  have hst10 := hH.st10
  have hnc8 := hH.nc8
  obtain hP := hV.hamb.onP
  unfold TCombCfg.headC
  refine WP.seq (wp_subS rfl fun u uu _ => ?_)
  obtain gu : u.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr 0 (k - 1)) := by
    rw [uu.gpr, Ip.esi]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, TCombCfg.hctr]
    omega_arith
  obtain Iu : HPre K base size s₀ (TCombCfg.hctr 0 (k - 1)) u :=
    ⟨Ip.scr.of_keeps uu.keeps (by decide) (by decide), gu,
      Ip.keep.trans (uu.keeps.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..),
      by rw [uu.mem]; exact Ip.unch⟩
  obtain tbu := tb.unch (by rw [uu.rd, uu.wr]) (fun _ _ _ _ => by rw [uu.mem])
  obtain eu : ∀ p, SameP K base u s p p := fun _ => ⟨by rw [uu.mem], by rw [uu.mem], by rw [uu.mem]⟩
  refine hIs_ok (by unfold TCombCfg.hctr; omega_arith) (by unfold TCombCfg.hctr; omega_arith) gu
    fun v fv zv => ?_
  obtain Iv := hpreFlags Iu fv
  obtain tbv := tbu.unch (by rw [fv.rd, fv.wr]) (fun _ _ _ _ => by rw [fv.mem])
  obtain ev : ∀ p, SameP K base v s p p := fun p => ⟨by rw [fv.mem]; exact (eu p).1,
    by rw [fv.mem]; exact (eu p).2.1, by rw [fv.mem]; exact (eu p).2.2⟩
  -- The doublings, below round `st - 1`.
  refine WP.ite _ zv (fun h => ?_) (fun h => ?_)
  · obtain hl : k - 1 = st - 1 := by have := of_decide_eq_true h; unfold TCombCfg.hctr at this; omega_arith
    exact WP.block_nil ⟨by rw [show TCombCfg.hctr 0 (k - 1) = TCombCfg.hctr 0 (k - 1) from rfl]; exact Iv, tbv,
      fun g => absurd g (by omega_arith), fun g => absurd g (by omega_arith)⟩
  · obtain hk : k < st := by have := of_decide_eq_false h; unfold TCombCfg.hctr at this; omega_arith
    obtain ⟨ja, jd⟩ := Ia hk
    refine WP.mono (dblA_ok hH hC hV hS.am3 hM hF (spOk_ofIteE hsp.right) Iv tbv
      (hC.onCurve_zmul hP _) (ja.congr (ev _)) (jd.congr (ev _)))
      fun w ⟨Iw, tbw, jaw, jdw⟩ => ⟨Iw, tbw, fun _ => ?_, fun _ => ?_⟩
    · rw [Nat.sub_add_cancel h1, Nat.zero_min, show hPre B K.w st (k - 1) 0 = 0 by simp [hPre, isum],
        Int.add_zero, Int.two_mul, ← hC.add_zmul hP]
      exact jaw
    · rw [Nat.sub_add_cancel h1, ite_eq_right (by omega_arith : ¬ 0 = nc), Int.add_zero, ← Int.mul_assoc,
        ← Int.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
      exact jdw

/-- The end of round `k - 1`: the counter, and `ZF` for round `0`. -/
theorem tailC_ok (hH : HLay K size st nc) {s₀ : State} {k : Nat} (h1 : 1 ≤ k) (h2 : k ≤ st) {s : State}
    (Ix : CInv K C P base size B st nc T tbl S s₀ (k - 1) nc s) :
    WP isa (TCombCfg.tailB nc) s fun t =>
      CRounds K C P base size B st nc T tbl S s₀ (k - 1) t ∧ t.zf = some (decide (k - 1 = 0)) := by
  have hst10 := hH.st10
  have hnc8 := hH.nc8
  have hnc1 := hH.nc1
  unfold TCombCfg.tailB
  obtain ⟨Ixp, tbx, jax, jdx⟩ := Ix
  refine wp_subS rfl fun y uy _ => ?_
  obtain gy : y.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr 0 (k - 1)) := by
    rw [uy.gpr, Ixp.esi]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, TCombCfg.hctr]
    omega_arith
  refine wp_testCounter (by unfold TCombCfg.hctr; omega_arith) gy fun t ft zt => WP.block_nil ⟨⟨?_, ?_, fun _ => ⟨?_, ?_⟩⟩, ?_⟩
  · exact ⟨Ixp.scr.of_keeps (uy.keeps.trans (ft.keeps [.esi])) (by decide) (by decide), by rw [ft.gpr]; exact gy,
      Ixp.keep.trans ((uy.keeps.trans (ft.keeps [.esi])).mono fun r hr => by
        rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..),
      by rw [ft.mem, uy.mem]; exact Ixp.unch⟩
  · exact (tbx.unch (by rw [uy.rd, uy.wr]) (fun _ _ _ _ => by rw [uy.mem])).unch (by rw [ft.rd, ft.wr])
      (fun _ _ _ _ => by rw [ft.mem])
  · obtain j := jax (.inl (by omega_arith))
    rw [show 2 * hAccJ B K.w st nc (k - 1 + 1) + hPre B K.w st (k - 1) (min nc (nc - 1)) =
      hAccJ B K.w st nc (k - 1) by
        rw [hAccJ_step (by omega_arith : k - 1 < st), show min nc (nc - 1) = nc - 1 by omega_arith]
        omega_arith] at j
    exact j.congr ⟨by rw [ft.mem, uy.mem], by rw [ft.mem, uy.mem], by rw [ft.mem, uy.mem]⟩
  · obtain j := jdx (.inr rfl)
    rw [ite_eq_left rfl, show 2 ^ (k - 1) * (2 * hAccT B K.w st nc (k - 1 + 1)) +
      2 ^ (k - 1) * hDig B K.w st (nc - 1) (k - 1) = 2 ^ (k - 1) * hAccT B K.w st nc (k - 1) by
        rw [hAccT_step (by omega_arith : k - 1 < st), ← Int.mul_add, Int.add_comm]] at j
    exact j.congr ⟨by rw [ft.mem, uy.mem], by rw [ft.mem, uy.mem], by rw [ft.mem, uy.mem]⟩
  · rw [zt]; exact congrArg some (decide_eq_decide.mpr ⟨fun e => by unfold TCombCfg.hctr at e; omega_arith,
      fun e => by unfold TCombCfg.hctr; omega_arith⟩)


/-- Round `k - 1`: its start, its combs, and its end. -/
theorem roundC_ok (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) (hS : HSafe C nc K.w st) (hnc2 : 2 ≤ nc) {s₀ : State}
    (hM : ModOkW K.M size C.p s₀.mem base)
    (hS4 : HambS C P nc K.w st S)
    (hF : TCombFixed K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl ++ S)))
    (hsp : SpOk (K.roundC st nc) (20 + Mont.mulDepth K.F)) {k : Nat} (h1 : 1 ≤ k) (h2 : k ≤ st) {s : State}
    (I : CRounds K C P base size B st nc T tbl S s₀ k s) :
    WP isa (K.roundC st nc) s fun t =>
      CRounds K C P base size B st nc T tbl S s₀ (k - 1) t ∧ t.zf = some (decide (k - 1 = 0)) := by
  unfold TCombCfg.roundC
  refine WP.seq (WP.mono (headC_ok hH hC hV hS hnc2 hM hF hsp.left h1 h2 I) fun w Iw => ?_)
  refine WP.seq (WP.mono (stepLoopC_ok hH hC hV hpn hS hnc2 hM hS4 hF (spOk_ofLoop hsp.right.left)
    (by omega_arith) Iw) fun x Ix => ?_)
  exact tailC_ok hH h1 h2 Ix

end

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size st nc B : Nat} {T : Addr}
  {tbl S : List (List (Nat × Nat))}
/-- The rounds' start: `esi = 2²² st`. -/
theorem combCInit_ok {s : State} (hs : Scr s base size (Mont.mulDepth K.F))
    (hF : TCombFixed K C base size s B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl ++ S))) :
    WP isa (.block [.mov .esi (.imm (BitVec.ofNat 32 (4194304 * st)))]) s
      (CRounds K C P base size B st nc T tbl S s st) :=
  wp_movi fun s₁ u₁ => WP.block_nil
    ⟨⟨hs.of_keeps u₁.keeps (by decide) (by decide), by rw [u₁.gpr, TCombCfg.hctr, Nat.zero_add],
      u₁.keeps.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..,
      by rw [u₁.mem]; exact Unch.refl _ _ _⟩,
      hF.tbl.unch (by rw [u₁.rd, u₁.wr]) (fun _ _ _ _ => by rw [u₁.mem]), fun g => absurd g (Nat.lt_irrefl _)⟩

/-- Hamburg's signed comb with incomplete additions: `A = [hHi 0]P` from the
`w st nc` bits of `B` at `K.bits`, reduced, with only the registers of
`powClob` and the memory of `combWx` changed: what `combH_ok` shows of
`combH`. -/
theorem combC_ok (hH : HLay K size st nc) (hC : Law C) (hV : HVals K C P st nc tbl)
    (hpn : C.p < 2 ^ (64 * K.M.n)) (hS : HSafe C nc K.w st) (hnc2 : 2 ≤ nc) {s : State}
    (hs : Scr s base size (Mont.mulDepth K.F)) (hM : ModOkW K.M size C.p s.mem base)
    (hS4 : HambS C P nc K.w st S)
    (hF : TCombFixed K C base size s B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl ++ S)))
    {f : CombForm} (hf : FormOk C f) (hb3 : tmv C K.M.n base s K.S.b3 = Fin.ofNat C.p (f.b3 C.b))
    (hsp : SpOk (K.combC st nc f) (20 + Mont.mulDepth K.F)) :
    WP isa (K.combC st nc f) s fun s' => KeepRegs (powClob) s s' ∧ Unch base (combWx K) s.mem s'.mem ∧
      ModOkW K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (zmul (hHi B K.w st nc 0) P) := by
  have hL := hH.lay
  have hst1 := hH.st1
  have hst10 := hH.st10
  obtain hP := hV.hamb.onP
  obtain hw1 : 1 ≤ K.w := by have := hH.w2; omega_arith
  unfold TCombCfg.combC
  refine WP.seq (WP.mono (combCInit_ok (P := P) (nc := nc) hs hF) fun s₁ I₀ => ?_)
  refine WP.seq (countLoop_ok (Inv := CRounds K C P base size B st nc T tbl S s)
    (fun k t h1 h2 I => roundC_ok hH hC hV hpn hS hnc2 hM hS4 hF (spOk_ofLoop hsp.right.left) h1 h2 I)
    (fun t I => ?_) hst1 I₀)
  obtain ⟨It, _, Ia⟩ := I
  obtain ⟨ja, jd⟩ := Ia hst1
  rw [Int.pow_zero, Int.one_mul] at jd
  -- Neither accumulator is `O`.
  obtain hA0 : zmul (hAccJ B K.w st nc 0) P ≠ .infinity := by
    obtain ⟨-, hne, -⟩ := hamb_acc_ne (c := nc - 2) hC hP hV.hamb.dbl hS.nG hS.n0 hS.cop hS.odd hst1 hw1 hnc2
      hS.bound hst1 (by omega_arith) B
    obtain e := zmul_add_ne_inf hC hP hne
    rwa [Int.add_assoc, ← hPre_succ, show nc - 2 + 1 = nc - 1 by omega_arith, Int.add_comm,
      Nat.zero_add, ← hAccJ_step hst1] at e
  obtain hT0 : zmul (hAccT B K.w st nc 0) P ≠ .infinity := by
    obtain ⟨-, hne, -⟩ := hamb_top_ne (nc := nc) hC hP hV.hamb.dbl hS.nG hS.n0 hS.cop hS.odd hst1 hw1
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega_arith))) hS.bound) hst1 B
    obtain e := zmul_add_ne_inf hC hP hne
    rwa [Int.add_comm, Nat.zero_add, ← hAccT_step hst1] at e
  refine WP.mono (sumB_ok hH hC hV hM hF hf hb3 It ja jd hA0 hT0) fun t' Ct => ⟨Ct.keep, Ct.unch,
    Ct.toHPre.mod hL hM, Ct.lt, ?_⟩
  rw [hHi_split (by omega_arith)]
  exact Ct.rep

end

end VG.Proof.Weierstrass.X86.TCombC
