module

public import VerifiedGarbage.Impl.Rsa.AArch64.WindowDispatch
public import VerifiedGarbage.Proof.Bignum.AArch64.CrtExp
public import VerifiedGarbage.Proof.Bignum.AArch64.CrtQ
public import VerifiedGarbage.Proof.Bignum.AArch64.CrtWindowBody
public import VerifiedGarbage.Proof.Bignum.AArch64.CrtWindowPrefixInv
public import VerifiedGarbage.Proof.Bignum.CrtWindowFiveLayout
import VerifiedGarbage.Proof.Bignum.AArch64.CrtBuild
public import VerifiedGarbage.Proof.Bignum.AArch64.CrtFront
public import VerifiedGarbage.Proof.Bignum.AArch64.CrtBack
public import VerifiedGarbage.Proof.Bignum.AArch64.PdRest
public import VerifiedGarbage.Proof.Bignum.CrtResult
import VerifiedGarbage.Proof.Bignum.AArch64.CrtWindowBuild
import VerifiedGarbage.Proof.Bignum.AArch64.CrtWindowExp
import VerifiedGarbage.Proof.Bignum.AArch64.CrtWindowMain
import VerifiedGarbage.Proof.Bignum.AArch64.CrtRedc
import VerifiedGarbage.Proof.Bignum.AArch64.CrtSetup
import VerifiedGarbage.Proof.Bignum.CrtRedc
import VerifiedGarbage.Proof.Bignum.Math
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.LaneSave
public import VerifiedGarbage.Proof.Framework.AArch64.LaneRestore
import VerifiedGarbage.Proof.Bignum.CrtMath
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec

/-!
# RSA with the CRT on AArch64: a prime's exponentiation as a call

`WindowFive.expCall`: the exponentiation's first block, then a call of `vg_rsa_crt_exp`
(`WindowFive.expBody`), which chooses 4-bit or 5-bit windows by public lengths (`expGuard`) and runs
the rest of `Crt.expLoop` or of `WindowFive.expLoop`. `expCall_powOk` is its `PowOk`, from each
exponentiation's own proof after its first block (`rest4_ok`, `rest5_ok`).
-/

@[expose] public section

namespace VG.Proof.Bignum.AArch64.ExpCall

open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Impl.Bignum.Crt VG.Impl.Rsa.AArch64.Crt
open VG.Proof.Bignum VG.Proof.Bignum.AArch64
open VG.Proof.MlKem.AArch64 (Keep count_loop eval_zero)

/-- The prime's header after the exponentiation's first block: the exponent's pointer and length,
and byte index 0. -/
abbrev initMem (m : Mem) (B : Addr) (o : Nat) (ep : Addr) (L : Nat) : Mem :=
  ((m.writeW (off (off B o) (8 * Crt.sExp)) ep).writeW (off (off B o) (8 * Crt.sExpLen))
    (BitVec.ofNat 64 L)).writeW (off (off B o) (8 * Crt.sI)) (BitVec.ofNat 64 0)

/-- The registers `vg_rsa_crt_exp` may change, as seen by its caller before its first block: those
of the Montgomery multiplications and the link register. -/
abbrev callRegs : List Reg := mmRegs ++ [.x30]

/-- What a prime's exponentiation leaves, from the state `s` before its first block. -/
def ExpPost (s : State) (B : Addr) (Z o w wx : Nat) (mx : BitVec 64) (X N C : Nat) (eb : List Byte)
    (t : State) : Prop :=
  SubCtx t B Z o w wx mx ∧ XVals t B o wx mx X ∧ wv t.mem (off B o) (slot wx Public.aY) wx < X ∧
    (X ∣ N → wv t.mem (off B o) (slot wx Public.aY) wx % X = C ^ Spec.Rsa.os2ip eb * 2 ^ (64 * wx) % X) ∧
    word t.mem (off B o) (8 * sMaskX) = word s.mem (off B o) (8 * sMaskX) ∧
    Frm B [xRange o wx] s.mem t.mem ∧ Keep callRegs s t

theorem byteLoop_eq (mul : Nat → Nat → Nat → Prog isa) :
    VG.Impl.Rsa.AArch64.WindowFive.byteLoop mul = expBytes mul := rfl

theorem initMem_frm {s : State} {B : Addr} {Z o w wx : Nat} {mx : BitVec 64} (hc : SubCtx s B Z o w wx mx)
    (ep : Addr) (L : Nat) : Frm (off B o) (crtExpRanges wx) s.mem (initMem s.mem B o ep L) := by
  have hi := hc.hi
  have hPn := hc.scrT.nowrap
  obtain o1 := writeW_outside s.mem (off B o) (d := 8 * Crt.sExp) ep (by decide)
  obtain o2 := writeW_outside (s.mem.writeW (off (off B o) (8 * Crt.sExp)) ep) (off B o) (d := 8 * Crt.sExpLen)
    (BitVec.ofNat 64 L) (by decide)
  obtain o3 := writeW_outside ((s.mem.writeW (off (off B o) (8 * Crt.sExp)) ep).writeW
    (off (off B o) (8 * Crt.sExpLen)) (BitVec.ofNat 64 L)) (off B o) (d := 8 * Crt.sI)
    (BitVec.ofNat 64 0) (by decide)
  exact ((Frm.of_outside o1 (by simp [crtExpRanges])).trans (Frm.of_outside o2 (by simp [crtExpRanges]))).trans
    (Frm.of_outside o3 (by simp [crtExpRanges]))

theorem initMem_frm5 {s : State} {B : Addr} {Z o w wx : Nat} {mx : BitVec 64} (hc : SubCtx s B Z o w wx mx)
    (ep : Addr) (L : Nat) : Frm (off B o) (CrtWindowFive.crtExpRanges wx) s.mem (initMem s.mem B o ep L) := by
  have hi := hc.hi
  obtain o1 := writeW_outside s.mem (off B o) (d := 8 * Crt.sExp) ep (by decide)
  obtain o2 := writeW_outside (s.mem.writeW (off (off B o) (8 * Crt.sExp)) ep) (off B o) (d := 8 * Crt.sExpLen)
    (BitVec.ofNat 64 L) (by decide)
  obtain o3 := writeW_outside ((s.mem.writeW (off (off B o) (8 * Crt.sExp)) ep).writeW
    (off (off B o) (8 * Crt.sExpLen)) (BitVec.ofNat 64 L)) (off B o) (d := 8 * Crt.sI)
    (BitVec.ofNat 64 0) (by decide)
  exact ((Frm.of_outside o1 (by simp [CrtWindowFive.crtExpRanges])).trans (Frm.of_outside o2 (by simp [CrtWindowFive.crtExpRanges]))).trans
    (Frm.of_outside o3 (by simp [CrtWindowFive.crtExpRanges]))

/-- The 4-bit exponentiation's table, after its first block, from a state `u` that is `s` after it but
for the registers `callRegs`: the bytes' invariant, from `u`. -/
theorem head4_ok (M : Mont) {s u : State} {B : Addr} {Z o w wx : Nat} {mx : BitVec 64} {X x : Nat} {Q : Prop}
    (hc : SubCtx s B Z o w wx mx) (hw2 : 2 ≤ wx) (hwx : wx ≤ w) (hw30 : w < 2 ^ 30)
    (hn : wv s.mem (off B o) (slot wx Public.aN) wx = X)
    (hinv : ((word s.mem (off B o) (slot wx Public.aN)).toNat * mx.toNat + 1) % 2 ^ 64 = 0) (hodd : X % 2 = 1)
    (hxl : wv s.mem (off B o) (slot wx Crt.aXc) wx < X)
    (hxc : Q → wv s.mem (off B o) (slot wx Crt.aXc) wx % X = x * 2 ^ (64 * wx) % X)
    (hyl : wv s.mem (off B o) (slot wx Public.aY) wx < X)
    (hyc : Q → wv s.mem (off B o) (slot wx Public.aY) wx % X = 2 ^ (64 * wx) % X)
    {ep : Addr} {eb : List Byte} (hm : u.mem = initMem s.mem B o ep eb.length) (hk : Keep callRegs s u) :
    WP isa (seqs (tabBuild M.mm)) u
      (CByteInv u (off B o) wx mx X (wv s.mem (off B o) (slot wx Crt.aXc) wx) Q x ep eb.length eb 0) := by
  have hi := hc.hi
  have hPn := hc.scrT.nowrap
  obtain h256 : 256 ≤ slot wx 8 := by unfold slot hdrBytes; omega_arith
  obtain hR : Nat.Coprime (2 ^ (64 * wx)) X := VG.Proof.Bignum.coprime_pow2 hodd _
  obtain o1 := writeW_outside s.mem (off B o) (d := 8 * Crt.sExp) ep (by decide)
  obtain o2 := writeW_outside (s.mem.writeW (off (off B o) (8 * Crt.sExp)) ep) (off B o) (d := 8 * Crt.sExpLen)
    (BitVec.ofNat 64 eb.length) (by decide)
  obtain o3 := writeW_outside ((s.mem.writeW (off (off B o) (8 * Crt.sExp)) ep).writeW
    (off (off B o) (8 * Crt.sExpLen)) (BitVec.ofNat 64 eb.length)) (off B o) (d := 8 * Crt.sI)
    (BitVec.ofNat 64 0) (by decide)
  dsimp only [initMem] at hm
  rw [← hm] at o3
  obtain f₁ : Frm (off B o) (crtExpRanges wx) s.mem u.mem :=
    ((Frm.of_outside o1 (by simp [crtExpRanges])).trans (Frm.of_outside o2 (by simp [crtExpRanges]))).trans
      (Frm.of_outside o3 (by simp [crtExpRanges]))
  obtain hc₀ : CExpCtx s (off B o) wx mx X (wv s.mem (off B o) (slot wx Crt.aXc) wx) :=
    ⟨hc.good, hc.scrT, hn, hinv, rfl⟩
  obtain hc₁ := hc₀.of_frm f₁ hk.wr (hk.gpr .x0 (by decide))
  obtain hY0 := slot_le (w := wx) (show Public.aY < 8 by decide)
  obtain hY1 := hdr_lt_slot wx Public.aY (show 31 < 32 by decide)
  obtain hYe₁ : wv u.mem (off B o) (slot wx Public.aY) wx = wv s.mem (off B o) (slot wx Public.aY) wx := by
    rw [o3.wv (by unfold Crt.sI sFn at *; omega_arith) (by omega_arith),
      o2.wv (by unfold Crt.sExpLen sFn at *; omega_arith) (by omega_arith),
      o1.wv (by unfold Crt.sExp sFn at *; omega_arith) (by omega_arith)]
  refine WP.mono (tabBuild_ok M (Q := Q) (x := x) hc₁ hw2 (by omega_arith) hR hxl hxc
    (by rw [hYe₁]; exact hyl) (fun hq => by rw [hYe₁]; exact hyc hq))
    fun t₂ ⟨hc₂, htab₂, hYe₂, hh₂, f₂, k₂⟩ => ?_
  refine ⟨hc₂, htab₂, by rw [hYe₂, hYe₁]; exact hyl, fun hq => ?_, ?_, ?_, ?_, f₂, k₂⟩
  · rw [hYe₂, hYe₁, hyc hq, pre_zero, Nat.pow_zero, Nat.one_mul]
  · rw [hh₂ _ (by decide) (by decide) (by decide) (by decide), hm, word_writeW_self]
  · rw [hh₂ _ (by decide) (by decide) (by decide) (by decide), hm,
      hdrStore_hdr (i := Crt.sI) _ _ _ (by decide) (by decide) (by decide),
      hdrStore_hdr (i := Crt.sExpLen) _ _ _ (by decide) (by decide) (by decide), word_writeW_self]
  · rw [hh₂ _ (by decide) (by decide) (by decide) (by decide), hm,
      hdrStore_hdr (i := Crt.sI) _ _ _ (by decide) (by decide) (by decide), word_writeW_self]

/-- The 4-bit exponentiation after its first block, from a state `u` that is `s` after it but for
the registers `callRegs`. -/
theorem rest4_ok (M : Mont) {s u : State} {B : Addr} {Z o w wx : Nat} {mx : BitVec 64} {N X C : Nat}
    (hc : SubCtx s B Z o w wx mx) (hX : XVals s B o wx mx X) (hw2 : 2 ≤ wx) (hwx : wx ≤ w)
    (hw30 : w < 2 ^ 30) (hodd : X % 2 = 1)
    (hxl : wv s.mem (off B o) (slot wx Crt.aXc) wx < X)
    (hxc : X ∣ N → wv s.mem (off B o) (slot wx Crt.aXc) wx % X = C * 2 ^ (64 * wx) % X)
    (hyl : wv s.mem (off B o) (slot wx Public.aY) wx < X)
    (hyc : X ∣ N → wv s.mem (off B o) (slot wx Public.aY) wx % X = 2 ^ (64 * wx) % X)
    {ep : Addr} {eb : List Byte} (hL1 : 1 ≤ eb.length) (hL2 : eb.length ≤ 1024) (he : Src u B Z ep eb)
    (hm : u.mem = initMem s.mem B o ep eb.length) (hk : Keep callRegs s u) :
    WP isa (seqs (tabBuild M.mm ++ [VG.Impl.Rsa.AArch64.WindowFive.byteLoop M.mm])) u
      fun t => ExpPost s B Z o w wx mx X N C eb t ∧ t.gpr .x30 = u.gpr .x30 := by
  have hi := hc.hi
  have hlo := hc.lo
  have hBn := hc.scr.nowrap
  have hPn := hc.scrT.nowrap
  obtain h256 : 256 ≤ slot wx 8 := by unfold slot hdrBytes; omega_arith
  obtain hR : Nat.Coprime (2 ^ (64 * wx)) X := VG.Proof.Bignum.coprime_pow2 hodd _
  obtain f₁ : Frm (off B o) (crtExpRanges wx) s.mem u.mem := by rw [hm]; exact initMem_frm hc ep _
  obtain hcu : SubCtx u B Z o w wx mx :=
    hc.of_frmT f₁ (crtExpRanges_ok wx) hk.wr (hk.gpr .x0 (by decide))
  obtain hout : ∀ i < eb.length, slot wx 8 + tabBytes wx ≤ ofs (off B o) (ep + BitVec.ofNat 64 i) := fun i hi' => by
    have := he.out i hi'
    rcases ofs_rebase B (ep + BitVec.ofNat 64 i) (o := o) (by omega_arith) with ⟨_, h2⟩ | ⟨h1, _⟩
    · omega_arith
    · omega_arith
  refine wp_seqs_append (by simp [tabBuild_eq, tabPre]) (by simp) ?_
  refine WP.mono (head4_ok M (Q := X ∣ N) (x := C) hc hw2 hwx hw30 hX.n hX.inv hodd hxl hxc hyl hyc hm hk)
    fun t₂ hI => ?_
  rw [byteLoop_eq]
  simp only [seqs, expBytes]
  refine WP.mono (count_loop (cr := .x3) (n := eb.length) (by omega_arith)
    (CByteInv u (off B o) wx mx X (wv s.mem (off B o) (slot wx Crt.aXc) wx) (X ∣ N) C ep eb.length eb)
    (fun i hi' t hI => crtByte_ok M hw2 (by omega_arith) hR rfl (by omega_arith) hi' he.rd he.val hout hI) hI)
    fun t hI => ?_
  obtain f₀ := f₁.trans hI.frm
  refine ⟨⟨hcu.of_frmT hI.frm (crtExpRanges_ok wx) hI.keep.wr (hI.keep.gpr .x0 (by decide)),
    hX.of_exp f₀ (by omega_arith), hI.ylt, fun hq => by rw [hI.y hq, pre_len], ?_,
    f₀.to_xT (crtExpRanges_ok wx) (by omega_arith) (List.mem_singleton_self _), (hk.trans hI.keep).mono (by decide)⟩,
    hI.keep.gpr .x30 (by decide)⟩
  rw [f₀.word_eq (fun r hr => by
    simp only [crtExpRanges, crtWinRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    have := hdr_lt_slot wx Public.aAcc (show 31 < 32 by decide)
    have := hdr_lt_slot wx Public.aTmp (show 31 < 32 by decide)
    have := hdr_lt_slot wx Public.aY (show 31 < 32 by decide)
    have := hdr_lt_slot wx aT (show 31 < 32 by decide)
    have := hdr_lt_slot wx 8 (show 31 < 32 by decide)
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [sMaskX, sExp, sExpLen, sI, sTab, sV, sBit, sNib, sEnt, sJ, sFn] <;> omega_arith)
    (by unfold sMaskX sFn; omega_arith)]

/-- The 5-bit exponentiation's table, after its first block, from a state `u` that is `s` after it but
for the registers `callRegs`: the exponent loop's invariant, from `u`. -/
theorem head5_ok (M : Mont) {s u : State} {B : Addr} {Z o w wx : Nat} {mx : BitVec 64} {X x : Nat} {Q : Prop}
    (hc : SubCtx s B Z o w wx mx) (hwide : o + slot wx 8 + CrtWindowFive.tabBytes32 wx ≤ Z) (hw2 : 2 ≤ wx)
    (hwx : wx ≤ w) (hw30 : w < 2 ^ 30)
    (hn : wv s.mem (off B o) (slot wx Public.aN) wx = X)
    (hinv : ((word s.mem (off B o) (slot wx Public.aN)).toNat * mx.toNat + 1) % 2 ^ 64 = 0) (hodd : X % 2 = 1)
    (hxl : wv s.mem (off B o) (slot wx Crt.aXc) wx < X)
    (hxc : Q → wv s.mem (off B o) (slot wx Crt.aXc) wx % X = x * 2 ^ (64 * wx) % X)
    (hyl : wv s.mem (off B o) (slot wx Public.aY) wx < X)
    (hyc : Q → wv s.mem (off B o) (slot wx Public.aY) wx % X = 2 ^ (64 * wx) % X)
    {ep : Addr} {eb : List Byte} (hm : u.mem = initMem s.mem B o ep eb.length) (hk : Keep callRegs s u) :
    WP isa (.seq (seqs (VG.Impl.Rsa.AArch64.WindowFive.tabBuild32 M.mm))
      (.block VG.Impl.Rsa.AArch64.WindowFive.resetWindow)) u
      (WindowFive.PrefixInv u (off B o) wx mx X (wv s.mem (off B o) (slot wx Crt.aXc) wx) Q x ep eb 0 0) := by
  have hlo := hc.lo
  have hBn := hc.scr.nowrap
  have hT : Scr s (off B o) (slot wx 8 + CrtWindowFive.tabBytes32 wx) :=
    hc.scr.sub (by omega_arith) (by unfold slot hdrBytes; omega_arith)
  have hPn := hT.nowrap
  obtain h256 : 256 ≤ slot wx 8 := by unfold slot hdrBytes; omega_arith
  obtain hR : Nat.Coprime (2 ^ (64 * wx)) X := VG.Proof.Bignum.coprime_pow2 hodd _
  obtain hc₀ : WindowFive.TableCtx s (off B o) wx mx X (wv s.mem (off B o) (slot wx Crt.aXc) wx) :=
    ⟨hc.good, hT, hn, hinv, rfl⟩
  dsimp only [initMem] at hm
  obtain o1 := writeW_outside s.mem (off B o) (d := 8 * Crt.sExp) ep (by decide)
  obtain o2 := writeW_outside (s.mem.writeW (off (off B o) (8 * Crt.sExp)) ep) (off B o) (d := 8 * Crt.sExpLen)
    (BitVec.ofNat 64 eb.length) (by decide)
  obtain o3 := writeW_outside ((s.mem.writeW (off (off B o) (8 * Crt.sExp)) ep).writeW
    (off (off B o) (8 * Crt.sExpLen)) (BitVec.ofNat 64 eb.length)) (off B o) (d := 8 * Crt.sI)
    (BitVec.ofNat 64 0) (by decide)
  rw [← hm] at o3
  obtain f₁ : Frm (off B o) (CrtWindowFive.crtExpRanges wx) s.mem u.mem :=
    ((Frm.of_outside o1 (by simp [CrtWindowFive.crtExpRanges])).trans
      (Frm.of_outside o2 (by simp [CrtWindowFive.crtExpRanges]))).trans
      (Frm.of_outside o3 (by simp [CrtWindowFive.crtExpRanges]))
  obtain hc₁ := hc₀.of_frm f₁ hk.wr (hk.gpr .x0 (by decide))
  obtain hY0 := slot_le (w := wx) (show Public.aY < 8 by decide)
  obtain hY1 := hdr_lt_slot wx Public.aY (show 31 < 32 by decide)
  obtain hYe₁ : wv u.mem (off B o) (slot wx Public.aY) wx = wv s.mem (off B o) (slot wx Public.aY) wx := by
    rw [o3.wv (by unfold Crt.sI sFn at *; omega_arith) (by omega_arith),
      o2.wv (by unfold Crt.sExpLen sFn at *; omega_arith) (by omega_arith),
      o1.wv (by unfold Crt.sExp sFn at *; omega_arith) (by omega_arith)]
  refine WP.seq (WP.mono (WindowFive.tabBuild_ok M (Q := Q) (x := x) hc₁ hw2 (by omega_arith) hR
    hxl hxc (by rw [hYe₁]; exact hyl) (fun hq => by rw [hYe₁]; exact hyc hq))
    fun t₂ ⟨hc₂, ht₂, ye₂, hh₂, f₂, k₂⟩ => WP.mono (WindowFive.resetWindow_ok hc₂)
      fun t₃ ⟨hc₃, ye₃, nb₃, bc₃, f₃, k₃, hh₃⟩ => ?_)
  refine ⟨hc₃, ht₂.of_win f₃ hc₂.scrT.nowrap, ?_, ?_, ?_, ?_,
    f₂.trans (f₃.mono (CrtWindowFive.crtWinRanges_sub wx)), (k₂.trans k₃).mono (by decide)⟩
  · refine ⟨0, 0, by decide, by decide, by simp [pre_zero], ?_, ?_, nb₃, bc₃⟩
    · rw [ye₃, ye₂, hYe₁]; exact hyl
    · intro hq
      rw [ye₃, ye₂, hYe₁, hyc hq, Nat.pow_zero, Nat.one_mul]
  · rw [hh₃ _ (by decide) (by decide) (by decide), hh₂ _ (by decide) (by decide) (by decide) (by decide),
      hm, word_writeW_self]
  · rw [hh₃ _ (by decide) (by decide) (by decide), hh₂ _ (by decide) (by decide) (by decide) (by decide), hm,
      hdrStore_hdr (i := Crt.sI) _ _ _ (by decide) (by decide) (by decide),
      hdrStore_hdr (i := Crt.sExpLen) _ _ _ (by decide) (by decide) (by decide), word_writeW_self]
  · rw [hh₃ _ (by decide) (by decide) (by decide), hh₂ _ (by decide) (by decide) (by decide) (by decide), hm,
      hdrStore_hdr (i := Crt.sI) _ _ _ (by decide) (by decide) (by decide), word_writeW_self]

/-- The 5-bit exponentiation after its first block, from a state `u` that is `s` after it but for
the registers `callRegs`. -/
theorem rest5_ok (W : WindowFive.Window) (M : Mont) (S : WindowFive.Selector) {s u : State} {B : Addr}
    {Z o w wx : Nat} {mx : BitVec 64} {N X C : Nat}
    (hc : SubCtx s B Z o w wx mx) (hwide : o + slot wx 8 + CrtWindowFive.tabBytes32 wx ≤ Z)
    (hX : XVals s B o wx mx X) (hw2 : 2 ≤ wx) (hwx : wx ≤ w)
    (hw30 : w < 2 ^ 30) (hodd : X % 2 = 1)
    (hxl : wv s.mem (off B o) (slot wx Crt.aXc) wx < X)
    (hxc : X ∣ N → wv s.mem (off B o) (slot wx Crt.aXc) wx % X = C * 2 ^ (64 * wx) % X)
    (hyl : wv s.mem (off B o) (slot wx Public.aY) wx < X)
    (hyc : X ∣ N → wv s.mem (off B o) (slot wx Public.aY) wx % X = 2 ^ (64 * wx) % X)
    {ep : Addr} {eb : List Byte} (hL2 : eb.length ≤ 1024) (he : Src u B Z ep eb)
    (hm : u.mem = initMem s.mem B o ep eb.length) (hk : Keep callRegs s u) :
    WP isa (VG.Impl.Rsa.AArch64.WindowFive.expRest W.code S.code M.mm) u
      fun t => ExpPost s B Z o w wx mx X N C eb t ∧ t.gpr .x30 = u.gpr .x30 := by
  have hlo := hc.lo
  have hBn := hc.scr.nowrap
  have hT : Scr s (off B o) (slot wx 8 + CrtWindowFive.tabBytes32 wx) :=
    hc.scr.sub (by omega_arith) (by unfold slot hdrBytes; omega_arith)
  have hPn := hT.nowrap
  obtain h256 : 256 ≤ slot wx 8 := by unfold slot hdrBytes; omega_arith
  obtain hR : Nat.Coprime (2 ^ (64 * wx)) X := VG.Proof.Bignum.coprime_pow2 hodd _
  obtain hout : ∀ i < eb.length, slot wx 8 + CrtWindowFive.tabBytes32 wx ≤
      ofs (off B o) (ep + BitVec.ofNat 64 i) := fun i hi' => by
    have := he.out i hi'
    rcases ofs_rebase B (ep + BitVec.ofNat 64 i) (o := o) (by omega_arith) with ⟨_, h2⟩ | ⟨h1, _⟩
    · omega_arith
    · omega_arith
  obtain f₁ : Frm (off B o) (CrtWindowFive.crtExpRanges wx) s.mem u.mem := by
    rw [hm]; exact initMem_frm5 hc ep _
  obtain hcu : SubCtx u B Z o w wx mx :=
    WindowFive.subCtx_of_wide hc hwide f₁ (CrtWindowFive.crtExpRanges_ok wx) hk.wr (hk.gpr .x0 (by decide))
  unfold VG.Impl.Rsa.AArch64.WindowFive.expRest
  refine WP.seq (WP.mono (head5_ok M (Q := X ∣ N) (x := C) hc hwide hw2 hwx hw30 hX.n hX.inv hodd hxl hxc hyl hyc
    hm hk) fun t₃ hI => ?_)
  refine WP.mono (WindowFive.expRun_ok W M S hw2 (by omega_arith) hR (by omega_arith) he.rd he.val hout hI)
    fun t ⟨_, _, yt, vt, ft, kt⟩ => ?_
  obtain f₀ := f₁.trans ft
  obtain ex : CrtWindowFive.xRange32 o wx = xRange o wx := rfl
  refine ⟨⟨WindowFive.subCtx_of_wide hcu hwide ft (CrtWindowFive.crtExpRanges_ok wx) kt.wr (kt.gpr .x0 (by decide)),
    WindowFive.XVals.of_exp hX f₀ (by omega_arith), yt, vt, ?_,
    ex ▸ CrtWindowFive.to_xT32 f₀ (CrtWindowFive.crtExpRanges_ok wx) (by omega_arith) (List.mem_singleton_self _),
    (hk.trans kt).mono (by decide)⟩, kt.gpr .x30 (by decide)⟩
  rw [f₀.word_eq (fun r hr => by
    simp only [CrtWindowFive.crtExpRanges, crtWinRanges, List.mem_cons, List.not_mem_nil, or_false] at hr
    have := hdr_lt_slot wx Public.aAcc (show 31 < 32 by decide)
    have := hdr_lt_slot wx Public.aTmp (show 31 < 32 by decide)
    have := hdr_lt_slot wx Public.aY (show 31 < 32 by decide)
    have := hdr_lt_slot wx aT (show 31 < 32 by decide)
    have := hdr_lt_slot wx 8 (show 31 < 32 by decide)
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [sMaskX, sExp, sExpLen, sI, sTab, sV, sBit, sNib, sEnt, sJ, sFn] <;> omega_arith)
    (by unfold sMaskX sFn; omega_arith)]

/-! ## The choice of window -/

/-- What `expGuard` leaves in `x9`, for `n` of `w` words and an exponent of `L` bytes: not zero
(5-bit windows) when `L` is a multiple of 64 and `w ≥ 16`. -/
def guardValue (w L : Nat) : BitVec 64 :=
  if (BitVec.ofNat 64 L &&& 63) = 0 then BitVec.ofNat 64 w >>> 4 else 0

private theorem exec_tst_x' (s : State) (n m : Reg) :
    exec (.tst .x n m) s = some { s with
      nf := (s.read .x n &&& s.read .x m).msb
      zf := decide ((s.read .x n &&& s.read .x m) = 0)
      c := false
      vf := false } := rfl

private theorem exec_csel_eq' (s : State) (d n m : Reg) :
    exec (.cselc .x d n m .eq) s =
      some (s.write .x d (if s.zf then s.read .x n else s.read .x m)) := rfl

/-- `expGuard`, in a prime's workspace whose header holds the exponent's length `L`. -/
theorem guard_ok {u : State} {B : Addr} {Z o w wx : Nat} {mx : BitVec 64} {L : Nat}
    (hc : SubCtx u B Z o w wx mx) (hL : word u.mem (off B o) (8 * Crt.sExpLen) = BitVec.ofNat 64 L) :
    WP isa (.block VG.Impl.Rsa.AArch64.WindowFive.expGuard) u fun t =>
      t.gpr .x9 = guardValue w L ∧ t.mem = u.mem ∧ Keep [.x5, .x9, .x10, .x11] u t := by
  have hL' : word u.mem B (o + 8 * Crt.sExpLen) = BitVec.ofNat 64 L := by rw [← word_off]; exact hL
  exact WP.mono (WP.keep [.x5, .x9, .x10, .x11] (Q := fun t => t.gpr .x9 = guardValue w L ∧ t.mem = u.mem)
    (by brun [VG.Impl.Rsa.AArch64.WindowFive.expGuard, ldw, hc.x0, hdr_enc (show Crt.sLink < 32 by decide),
      hdr_enc (show sW < 32 by decide), hdr_enc (show Crt.sExpLen < 32 by decide),
      hc.ld' (show Crt.sLink < 32 by decide), hc.link', hc.ldn (show sW < 32 by decide), hc.nw,
      hc.ld' (show Crt.sExpLen < 32 by decide), hL', guardValue, CondCode.holds, exec_tst_x', exec_csel_eq',
      RegUpd.zf_write]
        simp only [decide_eq_true_eq]
        rfl)
    (by decide) (by decide)) fun _ ⟨⟨hv, hm⟩, kk⟩ => ⟨hv, hm, kk⟩

/-! ## The exponentiation as a call -/

/-- The 5-bit exponentiation's table fits the room for one. -/
theorem wide_of_wsTab {o wx Z : Nat} (h : o + slot wx 8 + wsTab wx ≤ Z) :
    o + slot wx 8 + CrtWindowFive.tabBytes32 wx ≤ Z := h

theorem link_call : ∀ r ∈ linkRegs, r ∈ callRegs := by decide

theorem x35_call : ∀ r ∈ ([.x3, .x5] : List Reg), r ∈ callRegs := by decide

theorem not_mem_call {r : Reg} (h : r ∉ mmRegs ++ ([.x0] : List Reg)) (h30 : r ≠ .x30) :
    r ∉ callRegs ∧ r ∉ ([.x0] : List Reg) ++ mmRegs := by
  simp only [callRegs, List.mem_append, List.mem_singleton, not_or] at h ⊢
  exact ⟨⟨h.1, h30⟩, ⟨h.2, h.1⟩⟩

/-- `expCall`'s `PowOk`, given that `vg_rsa_crt_exp` keeps the high half of `v26`. -/
theorem expCall_powOk (W : WindowFive.Window) (M : Mont) (S : WindowFive.Selector)
    (hlane : ∀ i ∈ instrs (VG.Impl.Rsa.AArch64.WindowFive.expBody W.code S.code M.mm), keepsLane .v26 1 i = true) :
    PowOk M (VG.Impl.Rsa.AArch64.WindowFive.expCall W.code S.code M.mm) := by
  intro s B Z w minv mx N X C sl o wx sd slen ep eb hg hw28 hlo hhi hwx2 hwx hsl hslv hws hX hX1 hXodd hnY hyl hyc
    hsd hsln hep hel hL1 hL2 he
  have hs := hg.scr
  have hn := hs.nowrap
  have h8 := hdr_lt_slot w 8 (show 31 < 32 by decide)
  have hX8 : 256 ≤ slot wx 8 := by unfold slot hdrBytes; omega_arith
  have ho64 : o < 2 ^ 64 := by omega_arith
  have hoL : o + slot wx 8 ≤ 2 ^ 64 := by omega_arith
  simp only [List.append_assoc]
  refine wp_seqs_append (by simp) (by simp [redc]) ?_
  refine WP.mono (WP.keep [.x0] (Q := fun t => t.gpr .x0 = off B o ∧ t.mem = s.mem)
    (by brun [hg.x0, hdr_enc hsl, hs.ld (d := 8 * sl) (by omega_arith), hslv]) rfl rfl rfl)
    fun s₁ ⟨⟨hdi₁, hm₁⟩, k₁⟩ => ?_
  have hc₁ : SubCtx s₁ B Z o w wx mx :=
    SubCtx.mk' (hs.congr k₁.wr) (by rw [hm₁]; exact hg.hdr) (by rw [hm₁]; exact hws) hdi₁ hlo
      (by have := tabBytes_le_wsTab wx; omega_arith)
  have hX₁ : XVals s₁ B o wx mx X := ⟨by rw [hm₁]; exact hX.n, by rw [hm₁]; exact hX.inv, by rw [hm₁]; exact hX.one⟩
  refine wp_seqs_append (by simp [redc]) (by simp [VG.Impl.Rsa.AArch64.WindowFive.expCall]) ?_
  refine WP.mono (redc_ok M hc₁ hX₁ hwx2 hwx (by omega_arith) hX1 (j := Public.aY) (by decide))
    fun s₂ ⟨hc₂, hX₂, hlt₂, hv₂, f₂, k₂⟩ => ?_
  have fx₂ : Frm B [xRange o wx] s₁.mem s₂.mem := f₂.to_x (redcRanges_ok wx) hoL (List.mem_singleton_self _)
  have hb₂ : ∀ d, d + 8 ≤ o → word s₂.mem B d = word s.mem B d := fun d hd => by
    rw [fx₂.x_below hd ho64, hm₁]
  have hY₂ : wv s₂.mem (off B o) (slot wx Public.aY) wx = wv s.mem (off B o) (slot wx Public.aY) wx := by
    have rY := redcRanges_arr wx (j := Public.aY) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have := slot_le (w := wx) (show Public.aY < 8 by decide)
    have := hc₁.good.scr.nowrap
    rw [f₂.wv_eq (fun r hr => by have := rY r hr; omega_arith) (by omega_arith), hm₁]
  have hR : Nat.Coprime (2 ^ (64 * wx)) X := VG.Proof.Bignum.coprime_pow2 hXodd _
  have i02 : InScr B Z s.mem s₂.mem := by
    rw [← hm₁]
    exact InScr.of_frm fx₂ fun r hr => by rw [List.mem_singleton.mp hr]; simp only [xRange]; omega_arith
  have k02 := k₁.trans k₂
  have hsrc₂ : Src s₂ B Z ep eb := he.congrK i02 k02
  have hxc : X ∣ N → wv s₂.mem (off B o) (slot wx aXc) wx % X = C * 2 ^ (64 * wx) % X := fun hd => by
    apply VG.Proof.Bignum.redc_cancel hR
    rw [Nat.pow_mul] at hv₂
    rw [hv₂, hm₁, ← Nat.mod_mod_of_dvd _ hd, hnY, Nat.mod_mod_of_dvd _ hd, ← Nat.pow_mul]
  have hyl₂ : wv s₂.mem (off B o) (slot wx Public.aY) wx < X := by rw [hY₂]; exact hyl
  have hyc₂ : X ∣ N → wv s₂.mem (off B o) (slot wx Public.aY) wx % X = 2 ^ (64 * wx) % X := fun hd => by
    rw [hY₂]; exact hyc hd
  have hM₂ : word s₂.mem (off B o) (8 * sMaskX) = word s.mem (off B o) (8 * sMaskX) := by
    rw [f₂.word_eq (sMaskX_redc wx) (by unfold sMaskX sFn; omega_arith), hm₁]
  -- The exponentiation's first block.
  simp only [VG.Impl.Rsa.AArch64.WindowFive.expCall, seqs]
  refine WP.seq (WP.mono (crtExpInit_ok (ep := ep) (L := eb.length) hc₂ hsd hsln
    (by rw [hb₂ _ (by omega_arith)]; exact hep) (by rw [hb₂ _ (by omega_arith)]; exact hel))
    fun t₁ ⟨hm₁', k₁'⟩ => ?_)
  -- The link into `v26`'s high half.
  unfold linked
  refine WP.seq (WP.mono (insOf_ok [(.x30, .v26, 1)] t₁ (by decide) (by decide))
    fun t₂ ⟨hg₂, hm₂, hrd₂, hwr₂, hsp₂, hl₂, ho₂⟩ => ?_)
  have hl₂' : laneOf t₂ .v26 1 = t₁.gpr .x30 := hl₂ _ List.mem_cons_self
  -- What `vg_rsa_crt_exp` starts from.
  have kE : Keep callRegs s₂ t₂.callEntry := by
    refine ⟨fun r hr => ?_, by rw [State.callEntry_rd, hrd₂, k₁'.rd], by rw [State.callEntry_wr, hwr₂, k₁'.wr],
      by rw [State.callEntry_sp, hsp₂, k₁'.sp], fun r hr => ?_⟩
    · rw [State.callEntry_gpr _ (fun h => hr (link_call r h)), hg₂, k₁'.gpr r (fun h => hr (x35_call r h))]
    · rw [State.callEntry_v, ← k₁'.vcs r hr]
      exact ho₂ r 0 (by decide) (by
        simp only [List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq, not_and]
        intro h; subst h; revert hr; decide)
  have hmE : t₂.callEntry.mem = initMem s₂.mem B o ep eb.length := by rw [State.callEntry_mem, hm₂, hm₁']
  have fE : Frm (off B o) (crtExpRanges wx) s₂.mem t₂.callEntry.mem := by rw [hmE]; exact initMem_frm hc₂ ep _
  have iE : InScr B Z s₂.mem t₂.callEntry.mem :=
    InScr.of_frm (fE.to_xT (crtExpRanges_ok wx) (by have := tabBytes_le_wsTab wx; omega_arith)
      (List.mem_singleton_self _)) fun r hr => by rw [List.mem_singleton.mp hr]; simp only [xRange]; omega_arith
  have hsrcE : Src t₂.callEntry B Z ep eb := hsrc₂.congrK iE kE
  have hcE : SubCtx t₂.callEntry B Z o w wx mx :=
    hc₂.of_frmT fE (crtExpRanges_ok wx) kE.wr (kE.gpr .x0 (by decide))
  have hLE : word t₂.callEntry.mem (off B o) (8 * Crt.sExpLen) = BitVec.ofNat 64 eb.length := by
    rw [hmE]; simp only [initMem]
    rw [hdrStore_hdr (i := Crt.sI) _ _ _ (by decide) (by decide) (by decide),
      word_writeW_self]
  -- `vg_rsa_crt_exp`.
  obtain ⟨tr, a, eb', ⟨ha, ha30⟩⟩ : WP isa (VG.Impl.Rsa.AArch64.WindowFive.expBody W.code S.code M.mm)
      t₂.callEntry fun a => ExpPost s₂ B Z o w wx mx X N C eb a ∧ a.gpr .x30 = t₂.callEntry.gpr .x30 := by
    unfold VG.Impl.Rsa.AArch64.WindowFive.expBody
    refine WP.seq (WP.mono (guard_ok hcE hLE) fun u ⟨_, hmu, ku⟩ => ?_)
    have kU : Keep callRegs s₂ u := (kE.trans ku).mono (by decide)
    have hmU : u.mem = initMem s₂.mem B o ep eb.length := by rw [hmu, hmE]
    have hsrcU : Src u B Z ep eb := hsrcE.congrK (by rw [hmu]; exact InScr.refl _ _ _) ku
    have h30 : u.gpr .x30 = t₂.callEntry.gpr .x30 := ku.gpr .x30 (by decide)
    refine WP.ite (u.gpr .x9 == 0) (by rw [eval_zero]) (fun _ => ?_) (fun _ => ?_)
    · exact WP.mono (rest4_ok M (N := N) (C := C) hc₂ hX₂ hwx2 hwx (by omega_arith) hXodd hlt₂ hxc hyl₂ hyc₂
        hL1 hL2 hsrcU hmU kU) fun t ⟨hp, h⟩ => ⟨hp, h.trans h30⟩
    · exact WP.mono (rest5_ok W M S (N := N) (C := C) hc₂ (wide_of_wsTab hhi) hX₂ hwx2 hwx (by omega_arith) hXodd
        hlt₂ hxc hyl₂ hyc₂ hL2 hsrcU hmU kU) fun t ⟨hp, h⟩ => ⟨hp, h.trans h30⟩
  obtain ⟨hca, hXa, hla, hva, hMa, fa, ka⟩ := ha
  have hret : isa.ret t₂.callEntry a = some a := by
    simp only [isa, VG.AArch64.ret, ha30, ite_true]
  refine WP.seq ⟨_, a, Exec.call (name := "vg_rsa_crt_exp") (call_callEntry t₂) eb' hret, ?_⟩
  dsimp only
  -- The link back.
  have hla26 : laneOf a .v26 1 = s.gpr .x30 := by
    rw [Exec.lane (by decide) hlane eb', laneOf, State.callEntry_v, ← laneOf, hl₂',
      k₁'.gpr .x30 (by decide), k02.gpr .x30 (by decide)]
  refine WP.of_runBlock ⟨a.write .x .x30 (laneOf a .v26 1), by
    simp only [runBlock_cons, exec_umov (show 1 < 2 by decide), runStep_some, runBlock_nil], ?_⟩
  have h30f : (a.write .x .x30 (laneOf a .v26 1)).gpr .x30 = s.gpr .x30 := by
    rw [RegUpd.gpr_write_self, BitVec.setWidth_eq, hla26]
  have hof' : ∀ r, r ≠ .x30 → (a.write .x .x30 (laneOf a .v26 1)).gpr r = a.gpr r := fun r hr => by
    rw [RegUpd.gpr_write, ite_eq_right_iff.mpr (fun h => absurd h hr)]
  refine ⟨hca.of_frmT (rs := []) (Frm.refl (off B o) [] a.mem) (by simp) rfl (hof' .x0 (by decide)), ⟨hXa.n, hXa.inv, hXa.one⟩, hla, hva,
    by rw [RegUpd.mem_write, hMa, hM₂], by rw [RegUpd.mem_write, ← hm₁]; exact fx₂.trans fa, ?_⟩
  refine ⟨fun r hr => ?_, by rw [RegUpd.rd_write, ka.rd, k02.rd], by rw [RegUpd.wr_write, ka.wr, k02.wr],
    by rw [RegUpd.sp_write, ka.sp, k02.sp], fun r hr => ?_⟩
  · by_cases h : r = .x30
    · subst h; exact h30f
    · obtain ⟨h1, h2⟩ := not_mem_call hr h
      rw [hof' r h, ka.gpr r h1, k02.gpr r h2]
  · rw [RegUpd.v_write, ka.vcs r hr, k02.vcs r hr]

/-! ## The computation for a valid modulus -/

theorem mainCall_eq (chk : List (Prog isa)) (window select : Prog isa) (mul : Nat → Nat → Nat → Prog isa) :
    VG.Impl.Rsa.AArch64.WindowFive.mainCall chk window select mul =
      seqs ((nSetup mul ++ primesSetup ++ chk) ++
        (qPhaseG mul (VG.Impl.Rsa.AArch64.WindowFive.expCall window select mul) ++
          pPhaseG mul (VG.Impl.Rsa.AArch64.WindowFive.expCall window select mul) ++ finish)) := by
  simp only [VG.Impl.Rsa.AArch64.WindowFive.mainCall, List.append_assoc]
  rfl

/-- `mainCall`, for a valid modulus: the result `r`, `some` exactly if the mask is set. -/
theorem mainCall_ok (W : WindowFive.Window) (M : Mont) (S : WindowFive.Selector)
    (hlane : ∀ i ∈ instrs (VG.Impl.Rsa.AArch64.WindowFive.expBody W.code S.code M.mm), keepsLane .v26 1 i = true)
    {s : State} {B : Addr} {Z k : Nat} {op np ip pp qp dpp dqp qip : Addr}
    {pl ql : Nat} {nb xb pb qb dpb dqb qib : List Byte}
    (h : CrtPre s B Z k op np ip pp qp dpp dqp qip pl ql nb xb pb qb dpb dqb qib)
    (hv : Spec.Rsa.modulusValid (Spec.Rsa.os2ip nb) k = true) {C : List (Prog isa)} {G : Nat → Nat → Nat → Prop}
    (hC : ChecksOk C G) (hG : G (Spec.Rsa.os2ip nb) (Spec.Rsa.os2ip pb) (Spec.Rsa.os2ip qb)) :
    WP isa (VG.Impl.Rsa.AArch64.WindowFive.mainCall C W.code S.code M.mm) s fun t => ∃ Mk : Bool,
      MainPost s t B Z k op
        (if Mk then crtResult (Spec.Rsa.os2ip pb) (Spec.Rsa.os2ip qb) (Spec.Rsa.os2ip dpb) (Spec.Rsa.os2ip dqb)
          (Spec.Rsa.os2ip qib) (Spec.Rsa.os2ip xb) else 0) Mk ∧
      (Mk = true ↔ Spec.Rsa.os2ip xb < Spec.Rsa.os2ip nb ∧ Spec.Rsa.os2ip pb * Spec.Rsa.os2ip qb =
        Spec.Rsa.os2ip nb ∧ Spec.Rsa.os2ip qib < Spec.Rsa.os2ip pb) := by
  have hE : PowOk M (VG.Impl.Rsa.AArch64.WindowFive.expCall W.code S.code M.mm) := expCall_powOk W M S hlane
  rw [mainCall_eq]
  refine wp_seqs_append (by simp [nSetup]) (by simp [qPhaseG, unitSteps, gPow]) (WP.mono (front_ok M h hv hC hG)
    fun t₀ ⟨minv, mp, mq, hr⟩ => ?_)
  rw [List.append_assoc]
  refine wp_seqs_append (by simp [qPhaseG, unitSteps, gPow]) (by simp [pPhaseG, unitSteps, gPow])
    (WP.mono (qPart_gen M _ hE h hv hr rfl) fun _ hq =>
      wp_seqs_append (by simp [pPhaseG, unitSteps, gPow]) (by simp [finish, zeroAccs])
        (WP.mono (pPart_gen M _ hE h hv hq rfl) fun _ hp => WP.mono (finPart_ok h hv hp rfl)
          fun t ht => ⟨_, ht, ?_⟩))
  simp only [keyMask, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

end VG.Proof.Bignum.AArch64.ExpCall
