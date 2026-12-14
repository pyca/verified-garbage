module

public import VerifiedGarbage.Impl.Rsa.AArch64.WindowDispatch
public import VerifiedGarbage.Impl.Rsa.AArch64.WindowFive
public import VerifiedGarbage.Proof.Bignum.AArch64.CrtCTDefs
public import VerifiedGarbage.Proof.Bignum.AArch64.CrtCTMain
public import VerifiedGarbage.Proof.Bignum.AArch64.CrtCTP
public import VerifiedGarbage.Proof.Bignum.AArch64.CrtCTRows
public import VerifiedGarbage.Proof.Bignum.AArch64.CrtCode
public import VerifiedGarbage.Proof.Bignum.AArch64.CrtFront
public import VerifiedGarbage.Proof.Bignum.AArch64.CrtQ
public import VerifiedGarbage.Proof.Bignum.AArch64.CrtWindowBody
public import VerifiedGarbage.Proof.Bignum.AArch64.CrtWindowExpCT
public import VerifiedGarbage.Proof.Bignum.AArch64.CrtWindowMain
public import VerifiedGarbage.Proof.Bignum.AArch64.PdRest
public import VerifiedGarbage.Proof.Bignum.CrtResult
public import VerifiedGarbage.Proof.Bignum.CrtWindowFiveLayout
public import VerifiedGarbage.Proof.Bignum.AArch64.CrtExpCall
import VerifiedGarbage.Proof.Bignum.AArch64.CTR2
import VerifiedGarbage.Proof.Bignum.AArch64.Copy
import VerifiedGarbage.Proof.Bignum.AArch64.CrtCTExp
import VerifiedGarbage.Proof.Bignum.AArch64.CrtCTGPow
import VerifiedGarbage.Proof.Bignum.AArch64.CrtCTRedc
import VerifiedGarbage.Proof.Bignum.AArch64.CrtCTSetupLoad
import VerifiedGarbage.Proof.Bignum.AArch64.CrtChecks
import VerifiedGarbage.Proof.Bignum.AArch64.CrtGPow
import VerifiedGarbage.Proof.Bignum.AArch64.CrtSetup
import VerifiedGarbage.Proof.Bignum.AArch64.PubValid
import VerifiedGarbage.Proof.Bignum.AArch64.Store
import VerifiedGarbage.Proof.Bignum.CrtMath
import VerifiedGarbage.Proof.Bignum.Math
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.LaneSave
import VerifiedGarbage.Proof.Framework.AArch64.Call
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.StackArgScratch
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.TaintBatch
meta import VerifiedGarbage.Impl.Rsa.AArch64.WindowDispatch
meta import VerifiedGarbage.Impl.Rsa.AArch64.WindowFive
meta import VerifiedGarbage.Proof.Bignum.AArch64.CTR2
meta import VerifiedGarbage.Proof.Bignum.AArch64.Copy
meta import VerifiedGarbage.Proof.Bignum.AArch64.CrtCTDefs
meta import VerifiedGarbage.Proof.Bignum.AArch64.CrtCTExp
meta import VerifiedGarbage.Proof.Bignum.AArch64.CrtCTGPow
meta import VerifiedGarbage.Proof.Bignum.AArch64.CrtCTMain
meta import VerifiedGarbage.Proof.Bignum.AArch64.CrtCTP
meta import VerifiedGarbage.Proof.Bignum.AArch64.CrtCTRedc
meta import VerifiedGarbage.Proof.Bignum.AArch64.CrtCTRows
meta import VerifiedGarbage.Proof.Bignum.AArch64.CrtCTSetupLoad
meta import VerifiedGarbage.Proof.Bignum.AArch64.CrtChecks
meta import VerifiedGarbage.Proof.Bignum.AArch64.CrtCode
meta import VerifiedGarbage.Proof.Bignum.AArch64.CrtFront
meta import VerifiedGarbage.Proof.Bignum.AArch64.CrtGPow
meta import VerifiedGarbage.Proof.Bignum.AArch64.CrtQ
meta import VerifiedGarbage.Proof.Bignum.AArch64.CrtSetup
meta import VerifiedGarbage.Proof.Bignum.AArch64.CrtWindowBody
meta import VerifiedGarbage.Proof.Bignum.AArch64.CrtWindowExpCT
meta import VerifiedGarbage.Proof.Bignum.AArch64.CrtWindowMain
meta import VerifiedGarbage.Proof.Bignum.AArch64.PdRest
meta import VerifiedGarbage.Proof.Bignum.AArch64.PubValid
meta import VerifiedGarbage.Proof.Bignum.AArch64.Store
meta import VerifiedGarbage.Proof.Bignum.CrtMath
meta import VerifiedGarbage.Proof.Bignum.CrtResult
meta import VerifiedGarbage.Proof.Bignum.CrtWindowFiveLayout
meta import VerifiedGarbage.Proof.Bignum.Math
meta import VerifiedGarbage.Proof.Bignum.Octets
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
meta import VerifiedGarbage.Proof.Framework.AArch64.StackArgScratch
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.TaintBatch

/-!
# RSA with the CRT on AArch64: constant time of `q`'s phase

The start of a prime's phase (`unit_ct`, `unitPhase_ok`), its power
(`pow_ct`, `powPhase_ok`) and `q`'s phase (`qPhase_ct`), from
the claims about their parts (`GPowCT`, `RedcCT`, `ExpCT`). Between the
parts, each state predicate fixes the public data and keeps of the secrets
only what the next part's claim and the correctness of the parts after it
need.
-/

@[expose] public section

namespace VG.Proof.Bignum.AArch64

open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Impl.Bignum.Crt VG.Impl.Rsa.AArch64.Crt
open VG.Proof.Bignum
open VG.Proof.MlKem.AArch64 (Keep)

namespace CrtCTQ

/-! ## The start of a prime's phase -/

/-- `gPow`'s public data. -/
def gp (p : UPub) : GPub := ⟨p.B, p.Z, p.w, p.minv, p.N, off p.B p.o, p.wx⟩

/-- The prime's workspace. -/
def xp (p : UPub) : XPub := ⟨p.B, p.Z, p.o, p.w, p.wx⟩

theorem gPre {sl : Nat} {p : UPub} {s : State} (h : UPre sl p s) : GPre sl (gp p) s := by
  obtain ⟨mx, X, hg, hw, hw28, hlo, hhi, hwx2, hwx, hsl, -, -, hslv, hws, hN, hodd, hN1, -⟩ := h
  have hs := hg.scr
  have hn := hs.nowrap
  have h8 := hdr_lt_slot p.w 8 (show 31 < 32 by decide)
  have hX8 : 256 ≤ slot p.wx 8 := by unfold slot hdrBytes; omega_arith
  dsimp only [GPre, gp]
  exact ⟨hg, by omega_arith, by omega_arith, by omega_arith, hN.n, hN.inv, hodd, hN1, hN.r2, hN.one, hsl, hslv, hws.hdr.hw,
    (hs.sub (o := p.o) (n := slot p.wx 8) (by omega_arith) (by omega_arith)).ld (d := 8 * sW) (by unfold sW; omega_arith), by omega_arith, hwx⟩

/-- After `gPow`. -/
def U1 (sl : Nat) (p : UPub) (t : State) : Prop :=
  ∃ (mx : BitVec 64) (X : Nat), Good t p.B p.Z p.w p.minv ∧ p.w < 2 ^ 28 ∧ slot p.w 8 ≤ p.o ∧
    p.o + slot p.wx 8 + wsTab p.wx ≤ p.Z ∧ 2 ≤ p.wx ∧ p.wx ≤ p.w ∧ sl < 32 ∧ word t.mem p.B (8 * sl) = off p.B p.o ∧
    WsAt t.mem p.B p.o p.wx mx ∧ XVals t p.B p.o p.wx mx X ∧ 1 < X

theorem gPow_u1 (M : Mont) {sl : Nat} {p : UPub} {s : State} (h : UPre sl p s) :
    WP isa (seqs (gPow M.mm sl)) s (U1 sl p) := by
  obtain ⟨mx, X, hg, hw, hw28, hlo, hhi, hwx2, hwx, hsl, hsl1, hsl2, hslv, hws, hN, hodd, hN1, hX, hX1, -⟩ := h
  have hs := hg.scr
  have hn := hs.nowrap
  have h8 := hdr_lt_slot p.w 8 (show 31 < 32 by decide)
  have hX8 : 256 ≤ slot p.wx 8 := by unfold slot hdrBytes; omega_arith
  have hoL : p.o + slot p.wx 8 ≤ 2 ^ 64 := by omega_arith
  refine WP.mono (gPow_ok M hg (by omega_arith) (by omega_arith) (by omega_arith) hN.n hN.inv hodd hN1 hN.r2 hN.one hsl hslv
    hws.hdr.hw ((hs.sub (o := p.o) (n := slot p.wx 8) (by omega_arith) (by omega_arith)).ld (d := 8 * sW) (by unfold sW; omega_arith))
    (by omega_arith) hwx) fun s₁ ⟨hg₁, _, _, f₁, _⟩ => ?_
  have f₁' : Frm p.B (gRanges p.w) s.mem s₁.mem := f₁
  have fx : Frm p.B (gRanges p.w ++ [xRange p.o p.wx]) s.mem s₁.mem :=
    Frm.mono f₁' fun r hr => List.mem_append_left _ hr
  exact ⟨mx, X, hg₁, hw28, hlo, hhi, hwx2, hwx, hsl, by rw [Frm.gx_hdr fx hlo hsl hsl1 hsl2]; exact hslv,
    WsAt.of_g hws f₁' hlo (by omega_arith), hX.of_below f₁' (fun r hr => Nat.le_trans (gRanges_le _ r hr) hlo) hoL, hX1⟩

theorem blk_rpre {sl : Nat} {p : UPub} {s : State} (h : U1 sl p s) :
    WP isa (.block [ldh .x0 sl]) s (RPre Public.aY (xp p)) := by
  obtain ⟨mx, X, hg, hw28, hlo, hhi, hwx2, hwx, hsl, hslv, hws, hX, hX1⟩ := h
  have hs := hg.scr
  have hn := hs.nowrap
  have h8 := hdr_lt_slot p.w 8 (show 31 < 32 by decide)
  refine WP.mono (WP.keep [.x0] (Q := fun t => t.gpr .x0 = off p.B p.o ∧ t.mem = s.mem)
    (by brun [hg.x0, hdr_enc hsl, hs.ld (d := 8 * sl) (by omega_arith), hslv]) rfl rfl rfl)
    fun t ⟨⟨hdi, hm⟩, k⟩ => ⟨mx, X, SubCtx.mk' (hs.congr k.wr) (by rw [hm]; exact hg.hdr)
      (by rw [hm]; exact hws) hdi hlo (hi_of_wsTab hhi), ⟨by rw [hm]; exact hX.n, by rw [hm]; exact hX.inv,
      by rw [hm]; exact hX.one⟩, hwx2, hwx, (by omega_arith : p.w < 2 ^ 30), hX1, by decide⟩

/-- A prime's workspace, its base in `x0`, and its size. -/
def XG (p : XPub) (t : State) : Prop :=
  ∃ minv : BitVec 64, Good t (off p.B p.o) (slot p.wx 8) p.wx minv ∧ 2 ≤ p.wx ∧ p.wx < 2 ^ 30

/-- `Y := X_c` in a prime's workspace, and back to the modulus'. -/
theorem copyLeave_ct :
    RelCT isa (Two XG) (seqs (copyArr Public.aY aXc ++ ([.block [leave]] : List (Prog isa))))
      fun _ _ => True := by
  refine RelCT.seqs_append (by simp [copyArr]) (by simp) (RelCT.seq (two_post
    (Ψ := fun p t => t.gpr .x0 = off p.B p.o)
    (two_map (fun p : XPub => (⟨off p.B p.o, slot p.wx 8, p.wx⟩ : Ws))
      (fun _ _ ⟨minv, hg, _⟩ => ⟨minv, hg, Nat.le_refl _⟩)
      (copyArr_ct (by decide) (by decide) (by taint_decide)))
    fun p s ⟨_, hg, hwx2, hwx⟩ => WP.mono (copyArr_ok hg (Nat.le_refl _) (by omega_arith) (by omega_arith)
      (o := Public.aY) (a := aXc) (by decide) (by decide) (by decide))
      fun t ⟨_, _, k⟩ => (k.gpr .x0 (by decide)).trans hg.x0) ?_)
  exact two_taint [.x0] (pins_x0B (fun p : XPub => off p.B p.o) fun _ _ h => h) (by taint_decide)

/-- `redc`, `Y := X_c` and back to the modulus'. -/
theorem redcCopy_ct (M : Mont) (hR : RedcCT M Public.aY) :
    RelCT isa (Two (RPre Public.aY))
      (seqs (redc M.mm Public.aY ++ (copyArr Public.aY aXc ++ ([.block [leave]] : List (Prog isa)))))
      fun _ _ => True :=
  RelCT.seqs_append (by simp [redc]) (by simp [copyArr]) (RelCT.seq (two_post (Ψ := XG) hR
    fun _ _ ⟨minv, _, hc, hX, hwx2, hwx, hw30, hX1, hj⟩ =>
      WP.mono (redc_ok M hc hX hwx2 hwx hw30 hX1 hj) fun _ ⟨hc', _⟩ => ⟨minv, hc'.good, hwx2, by omega_arith⟩)
    copyLeave_ct)

end CrtCTQ

open CrtCTQ in
/-- The start of a prime's phase is constant time. -/
theorem unit_ct (M : Mont) {sl : Nat} (hG : GPowCT M sl) (hR : RedcCT M Public.aY)
    {hc : VG.Taint.Hint VG.AArch64.Taint.T}
    (hT : (taint.check (Taint.ofRegs [.x0]) (.block [ldh .x0 sl]) hc).isSome = true) :
    UnitCT M sl := by
  unfold UnitCT
  simp only [List.append_assoc]
  refine RelCT.seqs_append (by simp [gPow]) (by simp) (RelCT.seq (two_post (Ψ := U1 sl)
    (two_map gp (fun _ _ h => gPre h) hG) fun _ _ h => gPow_u1 M h) ?_)
  refine RelCT.seqs_append (by simp) (by simp [redc]) (RelCT.seq (two_piece
    (Ψ := fun p => RPre Public.aY (xp p)) [.x0]
    (pins_x0B (fun p : UPub => p.B) fun _ _ ⟨_, _, hg, _⟩ => hg.x0) hT fun _ _ h => blk_rpre h) ?_)
  exact two_map xp (fun _ _ h => h) (redcCopy_ct M hR)

namespace CrtCTQ

/-- After entering the prime's workspace. -/
def P1 (sd slen : Nat) (p : BPub) (t : State) : Prop :=
  ∃ (mx : BitVec 64) (X : Nat) (eb : List Byte), SubCtx t p.x.B p.x.Z p.x.o p.x.w p.x.wx mx ∧
    p.x.o + slot p.x.wx 8 + wsTab p.x.wx ≤ p.x.Z ∧ XVals t p.x.B p.x.o p.x.wx mx X ∧ 2 ≤ p.x.wx ∧ p.x.wx ≤ p.x.w ∧ p.x.w < 2 ^ 28 ∧ 1 < X ∧ X % 2 = 1 ∧
    wv t.mem (off p.x.B p.x.o) (slot p.x.wx Public.aY) p.x.wx < X ∧ sd < 32 ∧ slen < 32 ∧
    word t.mem p.x.B (8 * sd) = p.ptr ∧ word t.mem p.x.B (8 * slen) = BitVec.ofNat 64 eb.length ∧
    eb.length = p.len ∧ 1 ≤ eb.length ∧ eb.length ≤ 1024 ∧ Src t p.x.B p.x.Z p.ptr eb

theorem blk_p1 {sl sd slen : Nat} {p : BPub} {s : State} (h : PwPre sl sd slen p s) :
    WP isa (.block [ldh .x0 sl]) s (P1 sd slen p) := by
  obtain ⟨_, mx, _, X, _, eb, hg, hw28, hlo, hhi, hwx2, hwx, hsl, hslv, hws, hX, hX1, hXodd, -, hyl, -, hsd, hsln,
    hep, hel, hlen, hL1, hL2, he⟩ := h
  have hs := hg.scr
  have hn := hs.nowrap
  have h8 := hdr_lt_slot p.x.w 8 (show 31 < 32 by decide)
  refine WP.mono (WP.keep [.x0] (Q := fun t => t.gpr .x0 = off p.x.B p.x.o ∧ t.mem = s.mem)
    (by brun [hg.x0, hdr_enc hsl, hs.ld (d := 8 * sl) (by omega_arith), hslv]) rfl rfl rfl)
    fun t ⟨⟨hdi, hm⟩, k⟩ => ⟨mx, X, eb, SubCtx.mk' (hs.congr k.wr) (by rw [hm]; exact hg.hdr)
      (by rw [hm]; exact hws) hdi hlo (hi_of_wsTab hhi), hhi, ⟨by rw [hm]; exact hX.n, by rw [hm]; exact hX.inv,
      by rw [hm]; exact hX.one⟩, hwx2, hwx, hw28, hX1, hXodd, by rw [hm]; exact hyl, hsd, hsln,
      by rw [hm]; exact hep, by rw [hm]; exact hel, hlen, hL1, hL2,
      he.congrK (by rw [hm]; exact InScr.refl _ _ _) k⟩

theorem redc_ePre (M : Mont) {sd slen : Nat} {p : BPub} {s : State} (h : P1 sd slen p s) :
    WP isa (seqs (redc M.mm Public.aY)) s (EPre sd slen p) := by
  obtain ⟨mx, X, eb, hc, hT, hX, hwx2, hwx, hw28, hX1, hXodd, hyl, hsd, hsln, hep, hel, hlen, hL1, hL2, he⟩ := h
  have hn := hc.scr.nowrap
  have hlo := hc.lo
  have hhi := hc.hi
  have h8 := hdr_lt_slot p.x.w 8 (show 31 < 32 by decide)
  have hX8 : 256 ≤ slot p.x.wx 8 := by unfold slot hdrBytes; omega_arith
  have ho64 : p.x.o < 2 ^ 64 := by omega_arith
  have hoL : p.x.o + slot p.x.wx 8 ≤ 2 ^ 64 := by omega_arith
  refine WP.mono (redc_ok M hc hX hwx2 hwx (by omega_arith) hX1 (j := Public.aY) (by decide))
    fun t ⟨hc₂, hX₂, hlt₂, _, f₂, k₂⟩ => ?_
  have fx₂ : Frm p.x.B [xRange p.x.o p.x.wx] s.mem t.mem :=
    f₂.to_x (redcRanges_ok _) hoL (List.mem_singleton_self _)
  have hY₂ : wv t.mem (off p.x.B p.x.o) (slot p.x.wx Public.aY) p.x.wx =
      wv s.mem (off p.x.B p.x.o) (slot p.x.wx Public.aY) p.x.wx := by
    have rY := redcRanges_arr p.x.wx (j := Public.aY) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
    have := slot_le (w := p.x.wx) (show Public.aY < 8 by decide)
    have := hc.good.scr.nowrap
    exact f₂.wv_eq (fun r hr => by have := rY r hr; omega_arith) (by omega_arith)
  have hR : Nat.Coprime (2 ^ (64 * p.x.wx)) X := VG.Proof.Bignum.coprime_pow2 hXodd _
  obtain ⟨x, hx⟩ := VG.Proof.Bignum.exists_mont hR (by omega_arith)
    (wv t.mem (off p.x.B p.x.o) (slot p.x.wx aXc) p.x.wx)
  obtain ⟨y, hy⟩ := VG.Proof.Bignum.exists_mont hR (by omega_arith)
    (wv t.mem (off p.x.B p.x.o) (slot p.x.wx Public.aY) p.x.wx)
  exact ⟨mx, X, x, y, eb, hc₂, hwx2, hwx, by omega_arith, hX₂.n, hX₂.inv, hXodd, hlt₂, hx,
    by rw [hY₂]; exact hyl, hy,
    hsd, hsln, by rw [fx₂.x_below (by omega_arith) ho64]; exact hep, by rw [fx₂.x_below (by omega_arith) ho64]; exact hel,
    hlen, hL1, hL2, he.congrK (InScr.of_frm fx₂ fun r hr => by
      rw [List.mem_singleton.mp hr]; simp only [xRange]; omega_arith) k₂⟩

end CrtCTQ

open CrtCTQ in
/-- The power in a prime's phase is constant time. -/
theorem pow_ct (M : Mont) {sl sd slen : Nat} (hR : RedcCT M Public.aY) (hE : ExpCT M sd slen)
    {hc : VG.Taint.Hint VG.AArch64.Taint.T}
    (hT : (taint.check (Taint.ofRegs [.x0]) (.block [ldh .x0 sl]) hc).isSome = true) :
    PowCT M sl sd slen := by
  unfold PowCT
  simp only [List.append_assoc]
  refine RelCT.seqs_append (by simp) (by simp [redc]) (RelCT.seq (two_piece (Ψ := P1 sd slen) [.x0]
    (pins_x0B (fun p : BPub => p.x.B) fun _ _ ⟨_, _, _, _, _, _, hg, _⟩ => hg.x0) hT
    fun _ _ h => blk_p1 h) ?_)
  exact RelCT.seqs_append (by simp [redc]) (by simp [expLoop]) (RelCT.seq (two_post (Ψ := EPre sd slen)
    (two_map BPub.x (fun _ _ ⟨mx, X, _, hc, _, hX, hwx2, hwx, hw28, hX1, _⟩ =>
      ⟨mx, X, hc, hX, hwx2, hwx, by omega_arith, hX1, by decide⟩) hR) fun _ _ h => redc_ePre M h) hE)

namespace CrtCTQ

/-- The start of `q`'s phase's public data. -/
def up (p : PhasePub) : UPub := ⟨p.B, p.Z, p.w, p.minv, p.N, p.o, p.wx⟩

/-- The power's public data. -/
def sp (p : PhasePub) : BPub := ⟨⟨p.B, p.Z, p.o, p.w, p.wx⟩, p.ep, p.len⟩

theorem uPre {p : PhasePub} {s : State} (h : QPre p s) : UPre sWsQ (up p) s := by
  obtain ⟨mx, X, _, _, hg, hw, hw28, hlo, hhi, hwx2, hwx, hslv, hws, hN, hodd, hN1, -, hX, hX1, hXodd, -⟩ := h
  exact ⟨mx, X, hg, hw, hw28, hlo, hhi, hwx2, hwx, by decide, by decide, by decide, hslv, hws, hN, hodd, hN1,
    hX, hX1, hXodd⟩

/-- After the start of `q`'s phase. -/
def Q1 (p : PhasePub) (t : State) : Prop :=
  ∃ (mx : BitVec 64) (X : Nat) (eb : List Byte), Good t p.B p.Z p.w p.minv ∧ 8 ≤ p.w ∧ p.w < 2 ^ 28 ∧
    slot p.w 8 ≤ p.o ∧ p.o + slot p.wx 8 + wsTab p.wx ≤ p.Z ∧ 2 ≤ p.wx ∧ p.wx ≤ p.w ∧
    word t.mem p.B (8 * sWsQ) = off p.B p.o ∧ WsAt t.mem p.B p.o p.wx mx ∧ NVals t p.B p.w p.minv p.N ∧
    wv t.mem p.B (slot p.w Public.aY) p.w < p.N ∧ XVals t p.B p.o p.wx mx X ∧ 1 < X ∧ X % 2 = 1 ∧
    wv t.mem (off p.B p.o) (slot p.wx Public.aY) p.wx < X ∧ word t.mem p.B (8 * sDq) = p.ep ∧
    word t.mem p.B (8 * sQlen) = BitVec.ofNat 64 eb.length ∧ eb.length = p.len ∧ 1 ≤ eb.length ∧
    eb.length ≤ 1024 ∧ Src t p.B p.Z p.ep eb

theorem unit_q1 (M : Mont) {p : PhasePub} {s : State} (h : QPre p s) :
    WP isa (seqs (unitSteps M.mm sWsQ)) s (Q1 p) := by
  obtain ⟨mx, X, _, eb, hg, hw, hw28, hlo, hhi, hwx2, hwx, hslv, hws, hN, hodd, hN1, -, hX, hX1, hXodd, hep,
    hel, hlen, hL1, hL2, he⟩ := h
  have hn := hg.scr.nowrap
  have h8 := hdr_lt_slot p.w 8 (show 31 < 32 by decide)
  have hz : p.B.toNat + slot p.w 8 ≤ 2 ^ 64 := by omega_arith
  refine WP.mono (unitPhase_ok M hg hw hw28 hlo hhi hwx2 hwx (by decide) (by decide) (by decide) hslv hws hN
    hodd hN1 hX hX1 hXodd) fun t ⟨hg₁, hws₁, hX₁, hlt₁, _, hlq₁, _, _, f₁, k₁⟩ => ?_
  have hX8 : 8 * 17 ≤ slot p.wx 8 := by unfold slot hdrBytes; omega_arith
  exact ⟨mx, X, eb, hg₁, hw, hw28, hlo, hhi, hwx2, hwx,
    by rw [Frm.gx_hdr f₁ hlo (by decide) (by decide) (by decide)]; exact hslv, hws₁,
    hN.of_frm f₁ hlo hz (by omega_arith), hlt₁, hX₁, hX1, hXodd, hlq₁,
    by rw [Frm.gx_hdr f₁ hlo (by decide) (by decide) (by decide)]; exact hep,
    by rw [Frm.gx_hdr f₁ hlo (by decide) (by decide) (by decide)]; exact hel, hlen, hL1, hL2,
    he.congrK (InScr.of_frm f₁ fun r hr => Nat.le_trans (gxRanges_le hlo r hr) hhi) k₁⟩

theorem mm_pwPre (M : Mont) {p : PhasePub} {s : State} (h : Q1 p s) :
    WP isa (M.mm Public.aY Public.aXm Public.aY) s (PwPre sWsQ sDq sQlen (sp p)) := by
  obtain ⟨mx, X, eb, hg, hw, hw28, hlo, hhi, hwx2, hwx, hslv, hws, hN, hlt, hX, hX1, hXodd, hyl, hep, hel, hlen,
    hL1, hL2, he⟩ := h
  have hn := hg.scr.nowrap
  have h8 := hdr_lt_slot p.w 8 (show 31 < 32 by decide)
  have hX8 : 256 ≤ slot p.wx 8 := by unfold slot hdrBytes; omega_arith
  have hoL : p.o + slot p.wx 8 ≤ 2 ^ 64 := by omega_arith
  refine WP.mono (mmY_ok M hg (by omega_arith) (by omega_arith) (by omega_arith) (a := Public.aXm) (by decide) (by decide)
    (by decide) hN hlt) fun t ⟨hg₂, _, _, f₂, k₂⟩ => ?_
  have f₂' : Frm p.B (gRanges p.w ++ [xRange p.o p.wx]) s.mem t.mem :=
    Frm.mono f₂ fun r hr => List.mem_append_left _ hr
  have hY₂ : wv t.mem (off p.B p.o) (slot p.wx Public.aY) p.wx =
      wv s.mem (off p.B p.o) (slot p.wx Public.aY) p.wx := by
    have := slot_le (w := p.wx) (show Public.aY < 8 by decide)
    rw [wv_off, wv_off]
    exact f₂.wv_eq (fun r hr => Or.inr (by have := gRanges_le p.w r hr; omega_arith)) (by omega_arith)
  -- `N := 1` makes the facts about the modulus trivial: the power's time does not depend on them.
  dsimp only [PwPre, sp]
  refine ⟨p.minv, mx, 1, X, 0, eb, hg₂, hw28, hlo, hhi, hwx2, hwx, by decide,
    by rw [Frm.gx_hdr f₂' hlo (by decide) (by decide) (by decide)]; exact hslv, WsAt.of_g hws f₂ hlo (by omega_arith),
    hX.of_below f₂ (fun r hr => Nat.le_trans (gRanges_le _ r hr) hlo) hoL, hX1, hXodd, by simp only [Nat.mod_one],
    by rw [hY₂]; exact hyl, fun hd => absurd (Nat.le_of_dvd Nat.one_pos hd) (by omega_arith), by decide, by decide,
    by rw [Frm.gx_hdr f₂' hlo (by decide) (by decide) (by decide)]; exact hep,
    by rw [Frm.gx_hdr f₂' hlo (by decide) (by decide) (by decide)]; exact hel, hlen, hL1, hL2,
    he.congrK (InScr.of_frm f₂' fun r hr => Nat.le_trans (gxRanges_le hlo r hr) hhi) k₂⟩

/-- After the power: in the prime's workspace. -/
def Q3 (p : PhasePub) (t : State) : Prop :=
  ∃ (mx : BitVec 64) (X : Nat), SubCtx t p.B p.Z p.o p.w p.wx mx ∧ XVals t p.B p.o p.wx mx X ∧ 1 < X ∧
    2 ≤ p.wx ∧ p.wx < 2 ^ 28

theorem pow_q3 (M : Mont) {p : PhasePub} {s : State} (h : PwPre sWsQ sDq sQlen (sp p) s) :
    WP isa (seqs (powSteps M.mm sWsQ sDq sQlen)) s (Q3 p) := by
  obtain ⟨_, mx, _, X, _, eb, hg, hw28, hlo, hhi, hwx2, hwx, hsl, hslv, hws, hX, hX1, hXodd, hnY, hyl, hyc, hsd,
    hsln, hep, hel, _, hL1, hL2, he⟩ := h
  exact WP.mono (powPhase_ok M hg hw28 hlo hhi hwx2 hwx hsl hslv hws hX hX1 hXodd hnY hyl hyc hsd hsln hep hel
    hL1 hL2 he) fun _ ⟨hc, hX', _⟩ => ⟨mx, X, hc, hX', hX1, hwx2, (by omega_arith : (sp p).x.wx < 2 ^ 28)⟩

/-- Back to `Y`'s value, and to the modulus' workspace. -/
theorem mmLeave_ct (M : Mont) :
    RelCT isa (Two Q3) (seqs [M.mm Public.aY Public.aY Public.aOne, .block [leave]]) fun _ _ => True := by
  show RelCT isa _ (.seq _ _) _
  refine RelCT.seq (two_post (Ψ := fun p t => t.gpr .x0 = off p.B p.o)
    (two_map (fun p : PhasePub => (⟨off p.B p.o, slot p.wx 8, p.wx⟩ : Ws))
      (fun _ _ ⟨mx, _, hc, _⟩ => ⟨mx, hc.good, Nat.le_refl _⟩) (M.ct (by unfold MmUse; decide)))
    fun _ _ ⟨_, _, hc, hX, hX1, hwx2, hwx⟩ => WP.mono (M.mm_ok hc.good (Nat.le_refl _) hwx2 (by omega_arith)
      (o := Public.aY) (a := Public.aY) (b := Public.aOne) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hX.inv (by rw [hX.one, hX.n]; exact hX1))
      fun _ h => h.1.x0) ?_
  exact two_taint [.x0] (pins_x0B (fun p : PhasePub => off p.B p.o) fun _ _ h => h) (by taint_decide)

end CrtCTQ

open CrtCTQ in
/-- `q`'s phase is constant time. -/
theorem qPhase_ct (M : Mont) (hU : UnitCT M sWsQ) (hP : PowCT M sWsQ sDq sQlen) : QPhaseCT M := by
  unfold QPhaseCT
  rw [qPhase_eq]
  refine RelCT.seqs_append (by simp [unitSteps, gPow]) (by simp) (RelCT.seq (two_post (Ψ := Q1)
    (two_map up (fun _ _ h => uPre h) hU) fun _ _ h => unit_q1 M h) ?_)
  refine RelCT.seqs_append (by simp) (by simp [powSteps]) (RelCT.seq (two_post
    (Ψ := fun p => PwPre sWsQ sDq sQlen (sp p))
    (two_map (fun p : PhasePub => (⟨p.B, p.Z, p.w⟩ : Ws))
      (fun _ _ ⟨_, _, _, hg, _, _, hlo, hhi, _⟩ =>
        ⟨_, hg, by dsimp only; omega_arith⟩)
      (M.ct (by unfold MmUse; decide))) fun _ _ h => mm_pwPre M h) ?_)
  exact RelCT.seqs_append (by simp [powSteps]) (by simp) (RelCT.seq (two_post (Ψ := Q3)
    (two_map sp (fun _ _ h => h) hP) fun _ _ h => pow_q3 M h) (mmLeave_ct M))

end VG.Proof.Bignum.AArch64

end

/-! ### `Bignum.AArch64.CrtCTFin`, which only this module used -/

section

/-!
# RSA with the CRT on AArch64: the result in constant time

`finish` sums `m_q + q h` into the modulus' accumulators (`finishSum`), whose
parts keep the header and the primes' workspaces (`FA`), and stores it masked
(`outArr_ct`): `crtFinish_ct`.
-/

@[expose] public section

namespace VG.Proof.Bignum.AArch64

open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Impl.Bignum.Public VG.Impl.Rsa.AArch64.Crt
open VG.Proof.Bignum
open VG.Proof.MlKem.AArch64 (Keep)

/-! ## The store -/

/-- The public data of the result, without `-n⁻¹`. -/
structure OPubW where
  B : Addr
  Z : Nat
  w : Nat
  k : Nat
  op : Addr

/-- `outArr_ok`'s hypotheses, for some `-n⁻¹` and mask. -/
def OPreW (p : OPubW) (s : State) : Prop :=
  ∃ (minv : BitVec 64) (c : Bool), Good s p.B p.Z p.w minv ∧ p.w = (p.k + 7) / 8 ∧ slot p.w 8 ≤ p.Z ∧ 1 ≤ p.k ∧
    p.k < 2 ^ 31 ∧ word s.mem p.B (8 * sOut) = p.op ∧ word s.mem p.B (8 * sK) = BitVec.ofNat 64 p.k ∧
    word s.mem p.B (8 * sMask) = mask c ∧ (∀ i < p.k, InRegions s.wr (p.op + BitVec.ofNat 64 i) 1) ∧
    (∀ i < p.k, p.Z ≤ ofs p.B (p.op + BitVec.ofNat 64 i))

/-- Before `storeBE`, from array `j`. -/
def O1Arr (j : Nat) (p : OPubW) (s : State) : Prop :=
  ∃ c : Bool, Scr s p.B p.Z ∧ s.gpr .x0 = p.B ∧ p.w = (p.k + 7) / 8 ∧ slot p.w 8 ≤ p.Z ∧ 1 ≤ p.k ∧
    p.k < 2 ^ 31 ∧ s.gpr .x8 = off p.B (slot p.w j) ∧ s.gpr .x1 = p.op + BitVec.ofNat 64 p.k ∧
    s.gpr .x9 = BitVec.ofNat 64 p.k ∧ s.gpr .x15 = mask c ∧
    (∀ i < p.k, InRegions s.wr (p.op + BitVec.ofNat 64 i) 1) ∧
    (∀ i < p.k, p.Z ≤ ofs p.B (p.op + BitVec.ofNat 64 i))

/-- The result's store from array `j`, given that the taint analysis checks
its loads. -/
theorem outArr_ct {j : Nat} (hj : j < 8) {hc : VG.Taint.Hint VG.AArch64.Taint.T}
    (hT : (taint.check (Taint.ofRegs [.x0]) (.block [ldh .x8 (sArr j), ldh .x1 sOut, ldh .x9 sK,
      .add .x .x1 .x1 .x9, ldh .x15 sMask]) hc).isSome = true) :
    RelCT isa (Two OPreW) (seqs (outStepsArr j)) fun _ _ => True := by
  unfold outStepsArr
  simp only [seqs]
  refine RelCT.seq (two_piece (Ψ := O1Arr j) [.x0]
    (pins_x0B (fun p : OPubW => p.B) fun _ _ ⟨_, _, hg, _⟩ => hg.x0) hT ?_) ?_
  · rintro p s ⟨minv, c, hg, hw, hZ, hk1, hk, hO, hK, hM, hout, hsep⟩
    have hs := hg.scr
    refine WP.mono (WP.keep [.x1, .x8, .x9, .x15] (Q := fun t => t.gpr .x8 = off p.B (slot p.w j) ∧
        t.gpr .x1 = p.op + BitVec.ofNat 64 p.k ∧ t.gpr .x9 = BitVec.ofNat 64 p.k ∧ t.gpr .x15 = mask c)
      (by brun [hg.x0, hdr_enc (sArr_lt hj), hdr_enc (show sOut < 32 by decide), hdr_enc (show sK < 32 by decide),
        hdr_enc (show sMask < 32 by decide), hg.ld hZ (sArr_lt hj), hg.ld hZ (show sOut < 32 by decide),
        hg.ld hZ (show sK < 32 by decide), hg.ld hZ (show sMask < 32 by decide), hg.hdr.harr j hj, hO, hK, hM])
      rfl rfl rfl) fun t ⟨⟨h8, h1, h9, h15⟩, k⟩ => ⟨c, hs.congr k.wr, (k.gpr .x0 (by decide)).trans hg.x0, hw, hZ,
        hk1, hk, h8, h1, h9, h15, fun i hi => by rw [k.wr]; exact hout i hi, hsep⟩
  refine RelCT.seq (two_piece (Ψ := fun p s => s.gpr .x0 = p.B) [.x8, .x1, .x9]
    (fun p s₁ s₂ ⟨_, _, _, _, _, _, _, a₁, b₁, c₁, _⟩ ⟨_, _, _, _, _, _, _, a₂, b₂, c₂, _⟩ r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [a₁, a₂]
      · rw [b₁, b₂]
      · rw [c₁, c₂]) (by taint_decide) ?_) ?_
  · rintro p s ⟨c, hs, h0, hw, hZ, hk1, hk, h8, h1, h9, h15, hout, hsep⟩
    exact WP.mono (storeBE_ok hs h8 h1 h9 h15 hk1 hk hw (by have := slot_le (w := p.w) hj; omega_arith) hout hsep)
      fun t ⟨_, _, _, _, k⟩ => (k.gpr .x0 (by decide)).trans h0
  exact two_taint [.x0] (pins_x0B (fun p : OPubW => p.B) fun _ _ h => h) (by taint_decide)

/-! ## The sum -/

/-- What `finishSum`'s parts need, which they keep: the workspaces, `m_q`'s
base and the sizes. -/
def FA (p : RowsPub) (s : State) : Prop :=
  GoodW ⟨p.B, p.Z, p.w⟩ s ∧ RowsPre aY p s ∧
    word s.mem p.B (p.oq + 8 * sArr aY) = off p.B (p.oq + slot p.wq aY) ∧ 1 ≤ p.wq ∧ p.wq ≤ p.w ∧
    p.w < 2 ^ 29

/-- `FA` after changes to the modulus' accumulators only. -/
theorem FA.outside {p : RowsPub} {s t : State} (h : FA p s) {n : Nat} (ho : Outside p.B (slot p.w aAcc) n s.mem t.mem)
    (hn : n ≤ 8 * (2 * p.w + 2)) {regs : List Reg} (k : Keep regs s t) (hr : .x0 ∉ regs) : FA p t := by
  obtain ⟨⟨minv, hg, hZ⟩, ⟨hs, h0, hacc, hp, hq, hpw, hqw, hpa, hqa, hja, hlo, hop, hoq⟩, hqy, hwq, hwq', hw⟩ := h
  have hZ' : slot p.w 8 ≤ p.Z := hZ
  have hnw := hs.nowrap
  have eW : sW = 6 := rfl
  have eN : sArr aN = 8 := rfl
  have eY : sArr aY = 14 := rfl
  have hA := accs_le p.w
  have hh : ∀ i < 32, word t.mem p.B (8 * i) = word s.mem p.B (8 * i) := fun i hi =>
    ho.word (Or.inl (by have := hdr_lt_slot p.w aAcc hi; omega_arith)) (by omega_arith)
  have hab : ∀ {d : Nat}, slot p.w 8 ≤ d → d + 8 ≤ 2 ^ 64 → word t.mem p.B d = word s.mem p.B d :=
    fun h1 h2 => ho.word (Or.inr (by omega_arith)) h2
  have h8p := hdr_lt_slot p.wp 8 (show 31 < 32 by decide)
  have h8q := hdr_lt_slot p.wq 8 (show 31 < 32 by decide)
  exact ⟨⟨minv, ⟨hg.scr.congr k.wr, (k.gpr .x0 hr).trans hg.x0, ⟨(hh _ (by decide)).trans hg.hdr.hw,
      (hh _ (by decide)).trans hg.hdr.hminv, fun j hj => (hh _ (by unfold sArr; omega_arith)).trans (hg.hdr.harr j hj)⟩⟩,
      hZ⟩,
    ⟨hs.congr k.wr, (k.gpr .x0 hr).trans h0, (hh _ (by decide)).trans hacc, (hh _ (by decide)).trans hp,
      (hh _ (by decide)).trans hq, (hab (by omega_arith) (by omega_arith)).trans hpw, (hab (by omega_arith) (by omega_arith)).trans hqw,
      (hab (by omega_arith) (by omega_arith)).trans hpa, (hab (by omega_arith) (by omega_arith)).trans hqa, hja, hlo,
      hop, hoq⟩,
    (hab (by omega_arith) (by omega_arith)).trans hqy, hwq, hwq', hw⟩

/-- `finishSum`'s copy of `m_q`, in two parts: `q`'s workspace's base, then
its header through it. -/
theorem finishCopy_split : finishCopy = ([ldh .x5 Crt.sWsQ] : List Instr) ++
    ([ldw .x16 .x5 (sArr aY), ldw .x12 .x5 sW, ldh .x17 (sArr aAcc)] : List Instr) := rfl

/-- After the copy's loads. -/
def FC (p : RowsPub) (s : State) : Prop :=
  FA p s ∧ s.gpr .x16 = off p.B (p.oq + slot p.wq aY) ∧ s.gpr .x12 = BitVec.ofNat 64 p.wq ∧
    s.gpr .x17 = off p.B (slot p.w aAcc)

/-- `finishSum` leaks the same in runs that agree on the workspaces. -/
theorem finSum_ct : RelCT isa (Two FA) (seqs finishSum) fun _ _ => True := by
  unfold finishSum
  refine RelCT.seqs_append (by simp [zeroAccs]) (by simp) (RelCT.seq (R := Two FA) ?_ ?_)
  · refine two_post (two_map (fun p : RowsPub => (⟨p.B, p.Z, p.w⟩ : Ws)) (fun _ _ h => h.1) zeroAccs_ct)
      fun p s h => ?_
    obtain ⟨⟨minv, hg, hZ⟩, -, -, -, -, hw⟩ := id h
    exact WP.mono (zeroAccs_ok hg hZ (show p.w < 2 ^ 30 by omega_arith)) fun t ⟨_, ho, k⟩ =>
      h.outside ho (Nat.le_refl _) k (by decide)
  simp only [seqs]
  refine RelCT.seq (R := Two FC) ?_ (RelCT.seq (R := Two FA) ?_
    (two_map id (fun _ _ h => h.2.1) (rows_ct (ja := aY) (by taint_decide))))
  · rw [finishCopy_split]
    refine RelCT.block_append (RelCT.seq (R := Two fun (p : RowsPub) t => FA p t ∧ t.gpr .x5 = off p.B p.oq)
      (two_piece [.x0] (pins_of (fun p _ => p.B) fun p s h r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact h.2.1.2.1) (by taint_decide) fun p s h => ?_)
      (two_piece [.x0, .x5] (pins_of (fun p r => if r = .x0 then p.B else off p.B p.oq) fun p s h r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact h.1.2.1.2.1
        · exact h.2) (by taint_decide) fun p s h => ?_))
    · obtain ⟨hl, -, -⟩ := h.2.1.hl
      obtain ⟨-, ⟨-, h0, -, -, hq, -⟩, -⟩ := id h
      exact WP.mono (WP.keep [.x5] (Q := fun t => t.gpr .x5 = off p.B p.oq ∧ t.mem = s.mem)
        (by brun [h0, hdr_enc (show Crt.sWsQ < 32 by decide), hl Crt.sWsQ (by decide), hq])
        (by decide) (by decide) (by decide +kernel))
        fun t ⟨⟨h5, hm⟩, k⟩ => ⟨h.outside (n := 0) (by rw [hm]; exact Outside.refl _ _ _ _) (by omega_arith) k
          (by decide), h5⟩
    · obtain ⟨h, h5⟩ := h
      obtain ⟨hl, -, hlq⟩ := h.2.1.hl
      obtain ⟨-, ⟨-, h0, hacc, -, -, -, hqw, -⟩, hqy, -⟩ := id h
      have l1 := hl (sArr aAcc) (by decide)
      have l2 := hlq (sArr aY) (by decide)
      have l3 := hlq sW (by decide)
      exact WP.mono (WP.keep [.x12, .x16, .x17] (Q := fun t => t.gpr .x16 = off p.B (p.oq + slot p.wq aY) ∧
          t.gpr .x12 = BitVec.ofNat 64 p.wq ∧ t.gpr .x17 = off p.B (slot p.w aAcc) ∧ t.mem = s.mem)
        (by brun [ldw, h0, h5, hdr_enc (sArr_lt (show aY < 8 by decide)), hdr_enc (show sW < 32 by decide),
          hdr_enc (sArr_lt (show aAcc < 8 by decide)), l1, l2, l3, hqy, hqw, hacc])
        (by decide) (by decide) (by decide +kernel))
        fun t ⟨⟨h16, h12, h17, hm⟩, k⟩ => ⟨h.outside (n := 0) (by rw [hm]; exact Outside.refl _ _ _ _) (by omega_arith) k
          (by decide), h16, h12, h17⟩
  · refine two_post (two_taint [.x16, .x17, .x12] (pins_of (fun p r => if r = .x16 then
        off p.B (p.oq + slot p.wq aY) else if r = .x17 then off p.B (slot p.w aAcc) else BitVec.ofNat 64 p.wq)
        fun p s h r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · exact h.2.1
          · exact h.2.2.2
          · exact h.2.2.1) (by taint_decide)) fun p s h => ?_
    obtain ⟨hf, h16, h12, h17⟩ := h
    obtain ⟨-, ⟨hs, -, -, -, -, -, -, -, -, -, hlo, hop, hoq⟩, -, hwq, hwq', hw⟩ := id hf
    have hn := hs.nowrap
    have hA := accs_le p.w
    have hqY := slot_le (w := p.wq) (show aY < 8 by decide)
    refine WP.mono (copyWords_ok h16 h17 h12 hwq (by omega_arith) (by omega_arith)
      (fun j hj => hs.ld (by omega_arith)) (fun j hj => hs.st (by omega_arith))
      (fun j hj b hb => by rw [ofs_off p.B (by omega_arith)]; omega_arith)) fun t ⟨_, _, ho, _, _, k⟩ =>
        hf.outside ho (by omega_arith) k (by decide)

/-- `finishSum`'s hypotheses after `p`'s phase. -/
theorem stage5_fa {p : CrtPub} {t : State} (h : Stage R5 p t) :
    FA ⟨p.B, p.Z, p.w, offP p.w, offQ p.w p.pl, wsWords p.pl, wsWords p.ql⟩ t := by
  unfold CrtPub.w
  obtain ⟨σ, xb, pb, qb, dpb, dqb, qib, h, hv, minv, mp, mq, hr⟩ := h
  have hk1 := h.k1
  have hk2 := h.k2
  have hpl2 := h.pl2
  have hql2 := h.ql2
  have hZq := h.z
  have hP8 : 256 ≤ slot (wsWords p.pl) 8 := by unfold slot hdrBytes; omega_arith
  have hQ8 : 256 ≤ slot (wsWords p.ql) 8 := by unfold slot hdrBytes; omega_arith
  have hwq2 : 2 ≤ wsWords p.ql := by unfold wsWords; omega_arith
  have hwq := wsWords_le (len := p.ql) (w := (p.k + 7) / 8) (by omega_arith) (by omega_arith)
  have hZ : slot ((p.k + 7) / 8) 8 ≤ p.Z := by unfold offQ at hZq; omega_arith
  unfold FA RowsPre
  dsimp only
  exact ⟨⟨minv, hr.good, hZ⟩, ⟨hr.good.scr, hr.good.x0, hr.good.hdr.harr aAcc (by decide), hr.wsP, hr.wsQ,
      by rw [← word_off]; exact hr.pws.hdr.hw, by rw [← word_off]; exact hr.qws.hdr.hw,
      by rw [← word_off, hr.pws.hdr.harr _ (by decide), off_off],
      by rw [← word_off, hr.qws.hdr.harr _ (by decide), off_off], by decide, Nat.le_refl _,
      by unfold offQ offP; omega_arith, by omega_arith⟩,
    by rw [← word_off, hr.qws.hdr.harr _ (by decide), off_off], by omega_arith, hwq, by omega_arith⟩

/-- `finishSum` leaves what the store needs. -/
theorem finSum_out {p : CrtPub} {t₂ : State} (h : Stage R5 p t₂) :
    WP isa (seqs finishSum) t₂ (OPreW ⟨p.B, p.Z, p.w, p.k, p.op⟩) := by
  have hfa := stage5_fa h
  obtain ⟨σ, xb, pb, qb, dpb, dqb, qib, h, hv, minv, mp, mq, hr⟩ := h
  obtain ⟨-, ⟨-, -, -, -, -, -, -, -, -, -, hlo, hop, hoq⟩, -, hwq, hwq', hw⟩ := hfa
  have hk1 := h.k1
  have hk2 := h.k2
  have hpl2 := h.pl2
  have hpl1 := h.pl1
  have hZq := h.z
  have hn := hr.good.scr.nowrap
  have hwp2 : 2 ≤ wsWords p.pl := by unfold wsWords; omega_arith
  have hwp := wsWords_le (len := p.pl) (w := (p.k + 7) / 8) (by omega_arith) (by omega_arith)
  have hZ : slot ((p.k + 7) / 8) 8 ≤ p.Z := by unfold offQ at hZq; omega_arith
  refine WP.mono (finishSum_ok hr.good (by unfold CrtPub.w at hw; omega_arith) hr.wsP hr.wsQ
    (by rw [← word_off]; exact hr.pws.hdr.hw) (by rw [← word_off]; exact hr.qws.hdr.hw)
    (by rw [← word_off, hr.pws.hdr.harr _ (by decide), off_off]) (by rw [← word_off, hr.qws.hdr.harr _ (by decide), off_off])
    (by rw [← word_off, hr.qws.hdr.harr _ (by decide), off_off]) (Nat.le_refl _) (by unfold offQ offP; omega_arith) hZq
    (by omega_arith) hwp (by omega_arith) hwq') fun t₃ ⟨_, ho₃, k₃⟩ => ?_
  have hacc := accs_le ((p.k + 7) / 8)
  have hb₃ : ∀ i < 32, word t₃.mem p.B (8 * i) = word t₂.mem p.B (8 * i) := fun i hi =>
    ho₃.word (Or.inl (by have := hdr_lt_slot ((p.k + 7) / 8) Public.aAcc hi; omega_arith)) (by omega_arith)
  have hfx : ∀ i < 32, hFixed i = true → word t₃.mem p.B (8 * i) = word σ.mem p.B (8 * i) := fun i hi hf => by
    rw [hb₃ i hi]; exact hr.hfix i hi hf
  have k03 := hr.keep.trans k₃
  unfold OPreW
  dsimp only
  exact ⟨minv, p.mask xb pb qb qib, ⟨hr.good.scr.congr k₃.wr, (k₃.gpr .x0 (by decide)).trans hr.good.x0,
      ⟨(hb₃ _ (by decide)).trans hr.good.hdr.hw, (hb₃ _ (by decide)).trans hr.good.hdr.hminv,
        fun j hj => (hb₃ _ (by unfold sArr; omega_arith)).trans (hr.good.hdr.harr j hj)⟩⟩, rfl, hZ, by omega_arith,
    by omega_arith, by rw [hfx _ (by decide) (by decide)]; exact h.hO, by rw [hfx _ (by decide) (by decide)]; exact h.hK,
    by rw [hb₃ _ (by decide)]; exact hr.msk, fun j hj => by rw [k03.wr]; exact h.out j hj, h.outSep⟩

/-- `finish` leaks the same in runs that agree on the public data. -/
theorem crtFinish_ct : RelCT isa (Two (Stage R5)) (seqs finish) fun _ _ => True := by
  rw [finish_out]
  refine RelCT.seqs_append (by simp [finishSum, zeroAccs]) (by simp [outStepsArr])
    (RelCT.seq (R := Two OPreW) ?_ (outArr_ct (j := Public.aAcc) (by decide) (by taint_decide)))
  refine (two_post (Ψ := fun (p : CrtPub) t => OPreW ⟨p.B, p.Z, p.w, p.k, p.op⟩ t)
    (two_map (fun p : CrtPub => (⟨p.B, p.Z, p.w, offP p.w, offQ p.w p.pl, wsWords p.pl, wsWords p.ql⟩ : RowsPub))
      (fun _ _ h => stage5_fa h) finSum_ct) fun p t h => finSum_out h).mono (fun _ _ h => h)
    fun _ _ h => two_bind (fun (p : CrtPub) _ _ h₁ h₂ => ⟨(⟨p.B, p.Z, p.w, p.k, p.op⟩ : OPubW), h₁, h₂⟩) h

end VG.Proof.Bignum.AArch64

end

end

/-! ### `Bignum.AArch64.CrtCTCode`, which only this module used -/

section

/-!
# `vg_rsa_private_crt` on AArch64: constant time

`entry` and the modulus' check leak the same in runs that agree on the
public data (the arguments but the input and the key's values, and `n`),
and so do `fail` and `main` (`crtMain_ct`), given that `n`'s setup is
constant time.
-/

@[expose] public section

namespace VG.Proof.Bignum.AArch64

open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Impl.Bignum.Crt VG.Impl.Rsa.AArch64
open VG.Impl.Rsa.AArch64.Crt
open VG.Proof.Bignum
open VG.Proof.MlKem.AArch64 (Keep eval_zero)
open VG.Proof.Rsa.AArch64 (crtA stackArgs_ten)

/-- The public data of `vg_rsa_private_crt`: `main`'s and the stack pointer. -/
structure CCPub where
  m : CrtPub
  sp : Addr

/-- A state the contract allows, with the public data `p`, for a key whose
modulus and factors satisfy `G`. -/
def CCRel (G : Nat → Nat → Nat → Prop) (p : CCPub) (s : State) : Prop :=
  crtA.pre s ∧ s.sp = p.sp ∧ stackArg s 8 = p.m.B ∧ (stackArg s 9).toNat * 8 = p.m.Z ∧
    (s.gpr .x3).toNat = p.m.k ∧ s.gpr .x0 = p.m.op ∧ s.gpr .x2 = p.m.np ∧ s.gpr .x4 = p.m.ip ∧
    s.gpr .x6 = p.m.pp ∧ stackArg s 0 = p.m.qp ∧ stackArg s 2 = p.m.dpp ∧ stackArg s 4 = p.m.dqp ∧
    stackArg s 6 = p.m.qip ∧ (s.gpr .x7).toNat = p.m.pl ∧ (stackArg s 1).toNat = p.m.ql ∧
    Spec.Rsa.bytesAt s.mem (s.gpr .x2) (s.gpr .x3).toNat = p.m.nb ∧
    G (Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (s.gpr .x2) (s.gpr .x3).toNat))
      (Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (s.gpr .x6) (s.gpr .x7).toNat))
      (Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (stackArg s 0) (stackArg s 1).toNat))

theorem CCRel.x3 {G : Nat → Nat → Nat → Prop} {p : CCPub} {s : State} (h : CCRel G p s) : s.gpr .x3 = BitVec.ofNat 64 p.m.k := by
  rw [← h.2.2.2.2.1, ofNat_toNat64]

/-- After `entry` and the modulus' check, from `s`. -/
def HeadPost (s t : State) : Prop :=
  ∃ t₁, CrtHeadPost s t₁ ∧ t.gpr .x9 = BitVec.ofNat 64 (Spec.Rsa.modulusValid
      (Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (s.gpr .x2) (s.gpr .x3).toNat)) (s.gpr .x3).toNat).toNat ∧
    t.mem = t₁.mem ∧ Keep [.x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12] t₁ t

/-- `entry` and the modulus' check. -/
theorem crtHeadChk_ok {s : State} (c : CrtCtx s) : WP isa (.block (entry ++ invalid)) s (HeadPost s) := by
  have hk1 := c.hk1
  have hk2 := c.hk2
  rw [WP.block_append_iff]
  refine WP.mono (crtHead_ok c) fun t₁ h₁ => ?_
  have hnb₁ := c.hnb.congrK h₁.inScr h₁.keep
  exact WP.mono (WP.keep [.x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12] (invalid_ok (h₁.keep.gpr .x2 (by decide))
    (by rw [h₁.keep.gpr .x3 (by decide), ofNat_toNat64]) hk1 hk2 (bytesAt_length _ _ _)
    (fun i hi => hnb₁.rd i (by rw [bytesAt_length]; exact hi)) (fun i hi => hnb₁.val i _))
    (by decide) (by decide) (by decide +kernel)) fun t₂ ⟨⟨hz₂, hm₂, _⟩, k₂⟩ => ⟨t₁, h₁, hz₂, hm₂, k₂⟩

theorem head_split : entry ++ invalid = ([.ldrSp .x8 64] : List Instr) ++ (entry.drop 1 ++ invalid) := rfl

/-- After `entry`'s first instruction. -/
def CC1 (G : Nat → Nat → Nat → Prop) (p : CCPub) (t : State) : Prop :=
  ∃ s, CCRel G p s ∧ t.gpr .x8 = p.m.B ∧ t.gpr .x2 = p.m.np ∧ t.gpr .x3 = BitVec.ofNat 64 p.m.k ∧
    WP isa (.block (entry.drop 1 ++ invalid)) t (HeadPost s)

/-- After `entry` and the modulus' check. -/
def CC3 (G : Nat → Nat → Nat → Prop) (p : CCPub) (t : State) : Prop := ∃ s, CCRel G p s ∧ HeadPost s t

/-- `main`'s hypotheses after the head and the modulus' check. -/
theorem cc3_pre {G : Nat → Nat → Nat → Prop} {p : CCPub} {t : State} (h : CC3 G p t) :
    ∃ xb pb qb dpb dqb qib, CrtPre t p.m.B p.m.Z p.m.k p.m.op p.m.np p.m.ip p.m.pp p.m.qp p.m.dpp p.m.dqp
      p.m.qip p.m.pl p.m.ql p.m.nb xb pb qb dpb dqb qib ∧ G p.m.N (Spec.Rsa.os2ip pb) (Spec.Rsa.os2ip qb) := by
  obtain ⟨s, ⟨hpre, -, hB, hZ, hk, hop, hnp, hip, hpp, hqp, hdpp, hdqp, hqip, hpl, hql, hnb, hg⟩, t₁, h, -, hm, k⟩ := h
  have := crtPre_of (crtCtx_of hpre) h hm k
  rw [hnb] at this hg
  rw [hB, hZ, hk, hop, hnp, hip, hpp, hqp, hdpp, hdqp, hqip, hpl, hql] at this
  rw [hpp, hqp, hpl, hql] at hg
  exact ⟨_, _, _, _, _, _, this, hg⟩

/-- The validity of `n`, in `x9`. -/
theorem cc3_x9 {G : Nat → Nat → Nat → Prop} {p : CCPub} {t : State} (h : CC3 G p t) :
    t.gpr .x9 = BitVec.ofNat 64 (Spec.Rsa.modulusValid p.m.N p.m.k).toNat := by
  obtain ⟨s, ⟨-, -, -, -, hk, -, -, -, -, -, -, -, -, -, -, hnb, -⟩, t₁, -, hz, -⟩ := h
  rw [hz, hnb, hk]

variable (M : Mont)

/-- The public data of a state. -/
def ccPubOf (s : State) : CCPub :=
  ⟨⟨stackArg s 8, (stackArg s 9).toNat * 8, (s.gpr .x3).toNat, s.gpr .x0, s.gpr .x2, s.gpr .x4, s.gpr .x6,
    stackArg s 0, stackArg s 2, stackArg s 4, stackArg s 6, (s.gpr .x7).toNat, (stackArg s 1).toNat,
    Spec.Rsa.bytesAt s.mem (s.gpr .x2) (s.gpr .x3).toNat⟩, s.sp⟩

end VG.Proof.Bignum.AArch64

end

end


/-! ### `Bignum.AArch64.CrtWindowConstantTime`, which only this module used -/

section

/-! ### `Bignum.AArch64.CrtWindowFinCT`, which this module and modules that import it used -/

section

/-! ### `Bignum.AArch64.CrtWindowMainCT`, which this module and modules that import it used -/

section

/-! ### `Bignum.AArch64.CrtWindowPCT`, which only this module used -/

section

/-! ### `Bignum.AArch64.CrtWindowPowCT`, which this module and modules that import it used -/

section

/-! Constant time for conversion followed by five-bit exponentiation. -/

@[expose] public section
namespace VG.Proof.Bignum.AArch64.WindowFive
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Impl.Bignum.Crt VG.Impl.Rsa.AArch64.Crt
open VG.Proof.Bignum

def Wide (p : XPub) : Prop := p.o + slot p.wx 8 + CrtWindowFive.tabBytes32 p.wx ≤ p.Z

def PwPreWide (sl sd slen : Nat) (p : BPub) (s : State) : Prop :=
  PwPre sl sd slen p s ∧ Wide p.x

def P1Wide (sd slen : Nat) (p : BPub) (s : State) : Prop :=
  CrtCTQ.P1 sd slen p s ∧ Wide p.x

theorem blk_p1_wide {sl sd slen : Nat} {p : BPub} {s : State} (h : PwPreWide sl sd slen p s) :
    WP isa (.block [ldh .x0 sl]) s (P1Wide sd slen p) :=
  WP.mono (CrtCTQ.blk_p1 h.1) fun _ ht => ⟨ht,h.2⟩

theorem redc_ePre_wide (M : Mont) {sd slen : Nat} {p : BPub} {s : State}
    (h : P1Wide sd slen p s) :
    WP isa (seqs (redc M.mm Public.aY)) s (EPreWide sd slen p) :=
  WP.mono (CrtCTQ.redc_ePre M h.1) fun _ ht => ⟨ht,h.2⟩

end VG.Proof.Bignum.AArch64.WindowFive

end

end

end



end

end

end

/-!
# RSA with the CRT on AArch64: `vg_rsa_crt_exp` and the computation in constant time

Each prime's exponentiation is its first block and a call of `vg_rsa_crt_exp` (`WindowFive.expCall`), which
chooses 4-bit or 5-bit windows by public lengths. `expCall_ct` is its constant time, from each
exponentiation's after its first block (`rest4_ct`, `rest5_ct`); `mainCall_ct` the computation's, from
the phases' with any exponentiation (`qPhase_ctE`, `pPhase_ctE`, `crtMain_ctE`).
-/

@[expose] public section

namespace VG.Proof.Bignum.AArch64

open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Impl.Bignum.Crt VG.Impl.Rsa.AArch64.Crt
open VG.Proof.Bignum
open VG.Proof.MlKem.AArch64 (Keep)

/-! ## The phases with any exponentiation -/

open CrtCTQ in
theorem pow_q3E (M : Mont) {E : Nat → Nat → List (Prog isa)} (hE : PowOk M E) {p : PhasePub} {s : State}
    (h : PwPre sWsQ sDq sQlen (sp p) s) :
    WP isa (seqs (([.block [ldh .x0 sWsQ]] : List (Prog isa)) ++ redc M.mm Public.aY ++ E sDq sQlen)) s
      (Q3 p) := by
  obtain ⟨_, mx, _, X, _, eb, hg, hw28, hlo, hhi, hwx2, hwx, hsl, hslv, hws, hX, hX1, hXodd, hnY, hyl, hyc, hsd,
    hsln, hep, hel, _, hL1, hL2, he⟩ := h
  exact WP.mono (hE hg hw28 hlo hhi hwx2 hwx hsl hslv hws hX hX1 hXodd hnY hyl hyc hsd hsln hep hel hL1 hL2 he)
    fun _ ⟨hc, hX', _⟩ => ⟨mx, X, hc, hX', hX1, hwx2, (by omega_arith : (sp p).x.wx < 2 ^ 28)⟩

open CrtCTQ in
/-- `q`'s phase with the exponentiation `E` is constant time. -/
theorem qPhase_ctE (M : Mont) {E : Nat → Nat → List (Prog isa)} (hE : PowOk M E) (hU : UnitCT M sWsQ)
    (hP : RelCT isa (Two (PwPre sWsQ sDq sQlen))
      (seqs (([.block [ldh .x0 sWsQ]] : List (Prog isa)) ++ redc M.mm Public.aY ++ E sDq sQlen)) fun _ _ => True) :
    RelCT isa (Two QPre) (seqs (qPhaseG M.mm E)) fun _ _ => True := by
  refine RelCT.seqs_append (by simp [unitSteps, gPow]) (by simp) (RelCT.seq (two_post (Ψ := Q1)
    (two_map up (fun _ _ h => uPre h) hU) fun _ _ h => unit_q1 M h) ?_)
  refine RelCT.seqs_append (by simp) (by simp) (RelCT.seq (two_post
    (Ψ := fun p => PwPre sWsQ sDq sQlen (sp p))
    (two_map (fun p : PhasePub => (⟨p.B, p.Z, p.w⟩ : Ws))
      (fun _ _ ⟨_, _, _, hg, _, _, hlo, hhi, _⟩ =>
        ⟨_, hg, by dsimp only; omega_arith⟩)
      (M.ct (by unfold MmUse; decide))) fun _ _ h => mm_pwPre M h) ?_)
  exact RelCT.seqs_append (by simp) (by simp) (RelCT.seq (two_post (Ψ := Q3)
    (two_map sp (fun _ _ h => h) hP) fun _ _ h => pow_q3E M hE h) (mmLeave_ct M))

/-- Before `p`'s exponentiation, with the exponentiation `E`. -/
def PO3E (M : Mont) (E : Nat → Nat → List (Prog isa)) (p : PPhasePub) (s : State) : Prop :=
  PwPre sWsP sDp sPlen p.pw s ∧
    WP isa (seqs (([.block [ldh .x0 sWsP]] : List (Prog isa)) ++ redc M.mm Public.aY ++ E sDp sPlen)) s (PO4 M p)

/-- `o3_of` with the exponentiation `E`. -/
theorem o3_ofE (M : Mont) {E : Nat → Nat → List (Prog isa)} (hE : PowOk M E) : O3Ok (PO3E M E) := by
  intro s B Z w minv mx N X C o wx oq wq ep qp eb qib c hg hw28 hlo hhi hwx2 hwx hslv hws hX hX1 hXodd hcg hpl hpy
    hep hel hL1 hL2 he hmask hqp hql hqs hqw hqi
  have hs := hg.scr
  have hn := hs.nowrap
  obtain h8 := hdr_lt_slot w 8 (show 31 < 32 by decide)
  obtain hX8 : 256 ≤ slot wx 8 := by unfold slot hdrBytes; omega_arith
  obtain ho64 : o < 2 ^ 64 := by omega_arith
  refine ⟨⟨minv, mx, N, X, C, eb, hg, hw28, hlo, hhi, hwx2, hwx, by decide, hslv, hws, hX, hX1, hXodd, hcg, hpl,
      hpy, by decide, by decide, hep, hel, rfl, hL1, hL2, he⟩,
    WP.mono (hE hg hw28 hlo hhi hwx2 hwx (sl := sWsP) (by decide) hslv hws hX hX1 hXodd hcg hpl hpy
      (sd := sDp) (slen := sPlen) (by decide) (by decide) hep hel hL1 hL2 he)
      fun s₄ ⟨hc₄, hX₄, hlt₄, _, hM₄, fx₄, k₄⟩ => ?_⟩
  refine ⟨hc₄.x0, WP.mono (WP.keep [.x0] (Q := fun t => t.gpr .x0 = B ∧ t.mem = s₄.mem)
    (by brun [leave, hc₄.x0, hdr_enc (show sLink < 32 by decide), hc₄.ld' (show sLink < 32 by decide), hc₄.link'])
    (by decide) (by decide)) fun s₅ ⟨⟨hdi₅, hm₅⟩, k₅⟩ => ?_⟩
  obtain fx₅ : Frm B [xRange o wx] s.mem s₅.mem := by rw [hm₅]; exact fx₄
  obtain k05 := k₄.trans k₅
  obtain hb₅ : ∀ d, d + 8 ≤ o → word s₅.mem B d = word s.mem B d := fun d hd => fx₅.x_below hd ho64
  obtain hg₅ : Good s₅ B Z w minv := ⟨hs.congr k05.wr, hdi₅, ⟨(hb₅ _ (by unfold sW; omega_arith)).trans hg.hdr.hw,
    (hb₅ _ (by unfold sMinv; omega_arith)).trans hg.hdr.hminv,
    fun j hj => (hb₅ _ (by have := hdr_lt_slot w 8 (show sArr j < 32 by unfold sArr; omega_arith); omega_arith)).trans
      (hg.hdr.harr j hj)⟩⟩
  obtain hX₅ : XVals s₅ B o wx mx X := ⟨by rw [hm₅]; exact hX₄.n, by rw [hm₅]; exact hX₄.inv, by rw [hm₅]; exact hX₄.one⟩
  obtain i05 : InScr B Z s.mem s₅.mem := InScr.of_frm fx₅ fun r hr => by
    rw [List.mem_singleton.mp hr]; simp only [xRange]; omega_arith
  obtain a1 : word s₅.mem B (8 * sWsP) = off B o := by rw [hb₅ _ (by unfold sWsP sFn; omega_arith)]; exact hslv
  obtain a2 : WsAt s₅.mem B o wx mx := by rw [hm₅]; exact hc₄.ws
  obtain a3 : wv s₅.mem (off B o) (slot wx Public.aY) wx < X := by rw [hm₅]; exact hlt₄
  obtain a5 : word s₅.mem (off B o) (8 * sMaskX) = mask c := by rw [hm₅, hM₄]; exact hmask
  obtain a6 : word s₅.mem B (8 * sQinv) = qp := by rw [hb₅ _ (by unfold sQinv sFn; omega_arith)]; exact hqp
  obtain a7 : word s₅.mem B (8 * sPlen) = BitVec.ofNat 64 qib.length := by
    rw [hb₅ _ (by unfold sPlen sFn; omega_arith), hql]; exact hel
  have := h_chain M hg₅ hw28 hlo hhi hwx2 hwx a1 a2 hX₅ hX1 a3 a5 a6 a7 (hqs.congrK i05 k05) (by omega_arith)
    (by omega_arith) hqw hqi
  rw [hql] at this
  exact this

/-- `p`'s phase with the exponentiation `E` is constant time. -/
theorem pPhase_ctE (M : Mont) {E : Nat → Nat → List (Prog isa)} (hE : PowOk M E) (hU : UnitCT M sWsP)
    (hP : RelCT isa (Two (PwPre sWsP sDp sPlen))
      (seqs (([.block [ldh .x0 sWsP]] : List (Prog isa)) ++ redc M.mm Public.aY ++ E sDp sPlen)) fun _ _ => True)
    (hRX : RedcCT M Public.aX) (hL : LoadCT aChunk sQinv sPlen) :
    RelCT isa (Two PPre) (seqs (pPhaseG M.mm E)) fun _ _ => True := by
  refine two_map (Φ' := fun p s => UPre sWsP p.u s ∧ WP isa (seqs (unitSteps M.mm sWsP)) s fun s =>
      Mq0 M p.mq s ∧ WP isa (seqs (mqSteps M.mm)) s fun s =>
        GoodW p.nw s ∧ WP isa (M.mm Public.aY Public.aXm Public.aY) s (PO3E M E p)) id
    (fun _ _ h => o0_gen M (PO3E M E) (o3_ofE M hE) h) ?_
  refine ct_steps (by simp [unitSteps]) (by simp [mqSteps]) PPhasePub.u (fun _ _ h => h.1) (fun _ _ h => h.2)
    hU ?_
  refine ct_steps (by simp [mqSteps]) (by simp) PPhasePub.mq (fun _ _ h => h.1) (fun _ _ h => h.2) (mq_ct M) ?_
  refine ct_steps (by simp) (by simp) PPhasePub.nw (fun _ _ h => h.1) (fun _ _ h => h.2)
    (M.ct (by unfold MmUse; decide)) ?_
  refine ct_steps (by simp) (by simp) PPhasePub.pw (fun _ _ h => h.1) (fun _ _ h => h.2) hP ?_
  refine RelCT.seqs_append (by simp) (by simp [hSteps]) (ct_taint [.x0] (fun p s₁ s₂ h₁ h₂ r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [h₁.1, h₂.1]) (by taint_decide) (fun _ _ h => h.2) ?_)
  exact two_map PPhasePub.h (fun _ _ h => h) (h_ct M hRX hL)

/-- `q`'s phase with the exponentiation `E` goes from stage 3 to stage 4. -/
theorem qS_ctE (M : Mont) {E : Nat → Nat → List (Prog isa)} (hE : PowOk M E)
    (hQ : RelCT isa (Two QPre) (seqs (qPhaseG M.mm E)) fun _ _ => True) :
    RelCT isa (Two (Stage R3)) (seqs (qPhaseG M.mm E)) (Two (Stage R4)) := by
  refine stage_step (hQ.mono (fun _ _ h => two_stage (fun p minv => (⟨p.B, p.Z, p.w, minv, p.N, offQ p.w p.pl,
    wsWords p.ql, p.dqp, p.ql⟩ : PhasePub)) (fun p σ xb pb qb dpb dqb qib t h hv ⟨minv, mp, mq, hr⟩ => ?_) h)
      fun _ _ h => h)
    fun p σ xb pb qb dpb dqb qib t h hv ⟨minv, mp, mq, hr⟩ => WP.mono (qPart_gen M E hE h hv hr rfl) fun _ h' =>
      ⟨minv, mp, mq, h'⟩
  obtain ⟨hodd, hN1, hPN, hQN⟩ := crt_bounds h hv
  obtain ⟨-, -, hQ'⟩ := mask_facts (Mk := p.mask xb pb qb qib) rfl hodd hPN hQN
  have hk1 := h.k1
  have hk2 := h.k2
  have hql2 := h.ql2
  have hql1 := h.ql1
  have hZq := h.z
  have hQ8 : 256 ≤ slot (wsWords p.ql) 8 := by unfold slot hdrBytes; omega_arith
  have hwq2 : 2 ≤ wsWords p.ql := by unfold wsWords; omega_arith
  have hh : ∀ i < 32, hFixed i = true → word t.mem p.B (8 * i) = word σ.mem p.B (8 * i) := hr.hfix
  refine ⟨minv, hr.nv, ?_⟩
  unfold QPre
  dsimp only [CrtPub.w]
  exact ⟨mq, _, _, dqb, hr.good, by omega_arith, by omega_arith,
    by unfold offQ; omega_arith, hZq, hwq2, wsWords_le (by omega_arith) (by omega_arith), hr.wsQ, hr.qws, hr.nv,
    hodd, hN1, hr.xm, hr.qxv, hQ'.1, hQ'.2, by rw [hh _ (by decide) (by decide)]; exact h.hDq,
    by rw [hh _ (by decide) (by decide), h.dql]; exact h.hQl, h.dql, by rw [h.dql]; omega_arith,
    by rw [h.dql]; omega_arith, h.dq.congrK hr.iscr hr.keep⟩

/-- `p`'s phase with the exponentiation `E` goes from stage 4 to stage 5. -/
theorem pS_ctE (M : Mont) {E : Nat → Nat → List (Prog isa)} (hE : PowOk M E)
    (hP : RelCT isa (Two PPre) (seqs (pPhaseG M.mm E)) fun _ _ => True) :
    RelCT isa (Two (Stage R4)) (seqs (pPhaseG M.mm E)) (Two (Stage R5)) := by
  refine stage_step (hP.mono (fun _ _ h => two_stage (fun p minv => (⟨⟨p.B, p.Z, p.w, minv, p.N, offP p.w,
    wsWords p.pl, p.dpp, p.pl⟩, offQ p.w p.pl, wsWords p.ql, p.qip⟩ : PPhasePub))
      (fun p σ xb pb qb dpb dqb qib t h hv ⟨minv, mp, mq, hr⟩ => ?_) h) fun _ _ h => h)
    fun p σ xb pb qb dpb dqb qib t h hv ⟨minv, mp, mq, hr⟩ => WP.mono (pPart_gen M E hE h hv hr rfl) fun _ h' =>
      ⟨minv, mp, mq, h'⟩
  obtain ⟨hodd, hN1, hPN, hQN⟩ := crt_bounds h hv
  obtain ⟨hMk', hP', -⟩ := mask_facts (Mk := p.mask xb pb qb qib) rfl hodd hPN hQN
  have hk1 := h.k1
  have hk2 := h.k2
  have hpl2 := h.pl2
  have hql2 := h.ql2
  have hpl1 := h.pl1
  have hql1 := h.ql1
  have hZq := h.z
  have hP8 : 256 ≤ slot (wsWords p.pl) 8 := by unfold slot hdrBytes; omega_arith
  have hQ8 : 256 ≤ slot (wsWords p.ql) 8 := by unfold slot hdrBytes; omega_arith
  have hwp2 : 2 ≤ wsWords p.pl := by unfold wsWords; omega_arith
  have hh : ∀ i < 32, hFixed i = true → word t.mem p.B (8 * i) = word σ.mem p.B (8 * i) := hr.hfix
  refine ⟨minv, hr.nv, ?_⟩
  unfold PPre
  dsimp only [CrtPub.w]
  refine ⟨mp, mq, _, _, dpb, qib, p.mask xb pb qb qib, hr.good, by omega_arith,
    by omega_arith, show slot ((p.k + 7) / 8) 8 ≤ offP ((p.k + 7) / 8) from Nat.le_refl _, by unfold offQ offP; omega_arith, hZq, hwp2,
    wsWords_le (by omega_arith) (by omega_arith), by unfold wsWords; omega_arith,
    wsWords_le (by omega_arith) (by omega_arith), hr.wsP, hr.pws, hr.wsQ, hr.qws, hr.nv, hodd, hN1, hr.xm,
    hr.pxv, hP'.1, hP'.2, hr.pmask, fun hm => ?_, by rw [hh _ (by decide) (by decide)]; exact h.hDp,
    by rw [hh _ (by decide) (by decide), h.dpl]; exact h.hPl, h.dpl, by rw [h.dpl]; omega_arith, by rw [h.dpl]; omega_arith,
    h.dp.congrK hr.iscr hr.keep, by rw [hh _ (by decide) (by decide)]; exact h.hQi, by rw [h.qil, h.dpl],
    h.qi.congrK hr.iscr hr.keep, by rw [h.qil]; unfold wsWords; omega_arith, fun hm => ?_⟩
  · obtain ⟨_, hpq, _⟩ := hMk' hm; simp only [hm, ↓reduceIte]; exact ⟨_, hpq.symm⟩
  · obtain ⟨_, _, hqi⟩ := hMk' hm; simp only [hm, ↓reduceIte]; exact hqi

/-- The computation with the exponentiation `E` leaks the same in runs that agree on the public data,
given that its parts do. -/
theorem crtMain_ctE (M : Mont) {E : Nat → Nat → List (Prog isa)} (hE : PowOk M E) {C : List (Prog isa)}
    {G : Nat → Nat → Nat → Prop}
    (hN : RelCT isa (Two (Stage R0)) (seqs (nSetup M.mm)) fun _ _ => True)
    (hS : SetupCT) (hC : ChecksCTOf C) (hok : ChecksOk C G)
    (hQ : RelCT isa (Two QPre) (seqs (qPhaseG M.mm E)) fun _ _ => True)
    (hP : RelCT isa (Two PPre) (seqs (pPhaseG M.mm E)) fun _ _ => True)
    (hF : RelCT isa (Two (Stage R5)) (seqs finish) fun _ _ => True) :
    RelCT isa (Two (Stage (RG G R0)))
      (seqs ((nSetup M.mm ++ primesSetup ++ C) ++ (qPhaseG M.mm E ++ pPhaseG M.mm E ++ finish))) fun _ _ => True := by
  refine RelCT.seqs_append (by simp [nSetup]) (by simp [unitSteps, gPow]) (RelCT.seq (R := Two (Stage R3)) ?_ ?_)
  · refine RelCT.seqs_append (by simp [nSetup]) hok.ne
      (RelCT.seq (R := Two (Stage (RG G R2))) ?_ (checksS_ct hC hok))
    refine RelCT.seqs_append (by simp [nSetup]) (by simp [primesSetup])
      (RelCT.seq (R := Two (Stage (RG G R1))) ?_ (setupS_ct G hS))
    exact stage_step (two_map id (fun _ _ h => stage_forget h) hN) fun p σ xb _ _ _ _ _ t h hv ⟨hg, ht⟩ => by
      subst ht; exact WP.mono (nPart_ok M h hv) fun _ ⟨minv, hr⟩ => ⟨hg, minv, hr⟩
  rw [List.append_assoc]
  refine RelCT.seqs_append (by simp [unitSteps, gPow]) (by simp [unitSteps, gPow]) (RelCT.seq (qS_ctE M hE hQ) ?_)
  exact RelCT.seqs_append (by simp [unitSteps, gPow]) (by simp [finish, zeroAccs]) (RelCT.seq (pS_ctE M hE hP) hF)

end VG.Proof.Bignum.AArch64

/-! ## `vg_rsa_crt_exp` -/

namespace VG.Proof.Bignum.AArch64.ExpCall

open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Impl.Bignum.Crt VG.Impl.Rsa.AArch64.Crt
open VG.Proof.Bignum VG.Proof.Bignum.AArch64
open VG.Proof.MlKem.AArch64 (Keep eval_zero)
open VG.Proof.Bignum.AArch64.WindowFive (EPreWide runPub RunInv)

/-- `u` is a state of a run from `s` after the exponentiation's first block, but for `callRegs`. -/
def After (sd slen : Nat) (rs : List Reg) (a : BPub) (u : State) : Prop :=
  ∃ s, EPreWide sd slen a s ∧ u.mem = initMem s.mem a.x.B a.x.o a.ptr a.len ∧ Keep rs s u

/-- The prime's `Y` past the first block. -/
theorem initMem_wvY {s : State} {B : Addr} {Z o w wx : Nat} {mx : BitVec 64} (hc : SubCtx s B Z o w wx mx)
    (ep : Addr) (L : Nat) :
    wv (initMem s.mem B o ep L) (off B o) (slot wx Public.aY) wx = wv s.mem (off B o) (slot wx Public.aY) wx := by
  have hi := hc.hi
  have hPn := hc.scrT.nowrap
  obtain o1 := writeW_outside s.mem (off B o) (d := 8 * Crt.sExp) ep (by decide)
  obtain o2 := writeW_outside (s.mem.writeW (off (off B o) (8 * Crt.sExp)) ep) (off B o) (d := 8 * Crt.sExpLen)
    (BitVec.ofNat 64 L) (by decide)
  obtain o3 := writeW_outside ((s.mem.writeW (off (off B o) (8 * Crt.sExp)) ep).writeW
    (off (off B o) (8 * Crt.sExpLen)) (BitVec.ofNat 64 L)) (off B o) (d := 8 * Crt.sI)
    (BitVec.ofNat 64 0) (by decide)
  obtain hY0 := slot_le (w := wx) (show Public.aY < 8 by decide)
  obtain hY1 := hdr_lt_slot wx Public.aY (show 31 < 32 by decide)
  rw [o3.wv (by unfold Crt.sI sFn at *; omega_arith) (by omega_arith),
    o2.wv (by unfold Crt.sExpLen sFn at *; omega_arith) (by omega_arith),
    o1.wv (by unfold Crt.sExp sFn at *; omega_arith) (by omega_arith)]

/-- The exponent's bytes past the first block. -/
theorem src_init {s u : State} {B : Addr} {Z o w wx : Nat} {mx : BitVec 64} {rs : List Reg} {ep ep' : Addr}
    {L : Nat} {eb : List Byte} (hc : SubCtx s B Z o w wx mx) (hwide : o + slot wx 8 + CrtWindowFive.tabBytes32 wx ≤ Z)
    (he : Src s B Z ep eb) (hm : u.mem = initMem s.mem B o ep' L) (hk : Keep rs s u) : Src u B Z ep eb := by
  have hlo := hc.lo
  have hBn := hc.scr.nowrap
  have hPn := hc.scrT.nowrap
  have hi := hc.hi
  have h256 : 256 ≤ slot wx 8 := by unfold slot hdrBytes; omega_arith
  have e : wsTab wx = CrtWindowFive.tabBytes32 wx := rfl
  have := tabBytes_le_wsTab wx
  exact he.congrK (by
    rw [hm]
    exact InScr.of_frm ((initMem_frm hc ep' L).to_xT (crtExpRanges_ok wx) (by omega_arith) (List.mem_singleton_self _))
      fun r hr => by rw [List.mem_singleton.mp hr]; simp only [xRange]; omega_arith) hk

/-- The exponent's length in the prime's header past the first block. -/
theorem initMem_len (m : Mem) (B : Addr) (o : Nat) (ep : Addr) (L : Nat) :
    word (initMem m B o ep L) (off B o) (8 * Crt.sExpLen) = BitVec.ofNat 64 L := by
  simp only [initMem]
  rw [hdrStore_hdr (i := Crt.sI) _ _ _ (by decide) (by decide) (by decide), word_writeW_self]

theorem tpre4 {sd slen : Nat} {a : BPub} {u : State} (h : After sd slen callRegs a u) : TPre a.x u := by
  obtain ⟨s, ⟨⟨minv, X, x, y, eb, hc, hw2, hwx, hw30, hn, hinv, hodd, hxl, -, hyl, -⟩, -⟩, hm, hk⟩ := h
  have hc₀ : CExpCtx s (off a.x.B a.x.o) a.x.wx minv X (wv s.mem (off a.x.B a.x.o) (slot a.x.wx Crt.aXc) a.x.wx) :=
    ⟨hc.good, hc.scrT, hn, hinv, rfl⟩
  exact ⟨minv, X, _, hc₀.of_frm (by rw [hm]; exact initMem_frm hc _ _) hk.wr (hk.gpr .x0 (by decide)), hxl,
    by rw [hm, initMem_wvY hc]; exact hyl, hw2, by omega_arith, VG.Proof.Bignum.coprime_pow2 hodd _⟩

theorem tpre5 {sd slen : Nat} {a : BPub} {u : State} (h : After sd slen callRegs a u) : WindowFive.TPre a.x u := by
  obtain ⟨s, ⟨⟨minv, X, x, y, eb, hc, hw2, hwx, hw30, hn, hinv, hodd, hxl, -, hyl, -⟩, hwide⟩, hm, hk⟩ := h
  have hT : Scr s (off a.x.B a.x.o) (slot a.x.wx 8 + CrtWindowFive.tabBytes32 a.x.wx) :=
    hc.scr.sub (by omega_arith) (by unfold slot hdrBytes; omega_arith)
  have hc₀ : WindowFive.TableCtx s (off a.x.B a.x.o) a.x.wx minv X
      (wv s.mem (off a.x.B a.x.o) (slot a.x.wx Crt.aXc) a.x.wx) := ⟨hc.good, hT, hn, hinv, rfl⟩
  exact ⟨minv, X, _, hc₀.of_frm (by rw [hm]; exact initMem_frm5 hc _ _) hk.wr (hk.gpr .x0 (by decide)), hxl,
    by rw [hm, initMem_wvY hc]; exact hyl, hw2, by omega_arith, VG.Proof.Bignum.coprime_pow2 hodd _⟩

/-- The 4-bit exponentiation after its first block is constant time. -/
theorem rest4_ct (M : Mont) {sd slen : Nat} :
    RelCT isa (Two (After sd slen callRegs))
      (seqs (tabBuild M.mm ++ [VG.Impl.Rsa.AArch64.WindowFive.byteLoop M.mm])) fun _ _ => True := by
  refine RelCT.seqs_append (by simp [tabBuild_eq, tabPre]) (by simp) (RelCT.seq (two_post
    (Ψ := fun a s => 0 < a.len ∧ CBytesInv a 0 s)
    (two_map (fun a : BPub => a.x) (fun _ _ h => tpre4 h) (tabBuild_ct M)) fun a u h => ?_) ?_)
  · obtain ⟨s, ⟨⟨minv, X, x, y, eb, hc, hw2, hwx, hw30, hn, hinv, hodd, hxl, -, hyl, -, hsp, hsl, hep, hel, hL,
      hL1, hL2, he⟩, hwide⟩, hm, hk⟩ := h
    have hlo := hc.lo
    have hi := hc.hi
    have hBn := hc.scr.nowrap
    have hPn := hc.scrT.nowrap
    have h256 : 256 ≤ slot a.x.wx 8 := by unfold slot hdrBytes; omega_arith
    have hout : ∀ i < eb.length, slot a.x.wx 8 + tabBytes a.x.wx ≤ ofs (off a.x.B a.x.o) (a.ptr + BitVec.ofNat 64 i) :=
      fun i hi' => by
        have := he.out i hi'
        rcases ofs_rebase a.x.B (a.ptr + BitVec.ofNat 64 i) (o := a.x.o) (by omega_arith) with ⟨_, h2⟩ | ⟨h1, _⟩
        · omega_arith
        · omega_arith
    have hm' : u.mem = initMem s.mem a.x.B a.x.o a.ptr eb.length := by rw [hm, hL]
    exact WP.mono (head4_ok M (Q := False) (x := 0) hc hw2 hwx hw30 hn hinv hodd hxl False.elim hyl False.elim hm' hk)
      fun t hI => ⟨by omega_arith, u, minv, X, _, eb, hI, hw2, by omega_arith, VG.Proof.Bignum.coprime_pow2 hodd _,
        hxl, hL, by omega_arith, src_init hc hwide he hm hk, hout⟩
  rw [byteLoop_eq]
  simp only [seqs, expBytes]
  refine (two_loop (Φ := CBytesInv) (Ψ := fun _ _ => True) (fun a => a.len) (crtByte_ct M) ?_).mono
    (fun _ _ h => h) fun _ _ _ => trivial
  rintro a i s hi ⟨t₀, minv, X, Xc, eb, hI, hw, hw', hR, hXN, hL, hL', he, hout⟩
  exact WP.mono (crtByte_ok M hw hw' hR rfl hL' (by omega_arith) he.rd he.val hout hI)
    fun s' ⟨hI', hz⟩ => ⟨eval_nz_count hi (by rw [← hL]; exact hz), fun _ => ⟨t₀, minv, X, Xc, eb, hI', hw, hw', hR,
      hXN, hL, hL', he, hout⟩, fun _ => trivial⟩

/-- The 5-bit exponentiation after its first block is constant time. -/
theorem rest5_ct (W : WindowFive.Window) (M : Mont) (S : WindowFive.Selector) {sd slen : Nat} :
    RelCT isa (Two (After sd slen callRegs))
      (VG.Impl.Rsa.AArch64.WindowFive.expRest W.code S.code M.mm) fun _ _ => True := by
  unfold VG.Impl.Rsa.AArch64.WindowFive.expRest
  refine RelCT.seq (two_post (Ψ := fun a => RunInv (runPub a) 0 0) ?_ fun a u h => ?_)
    (two_map runPub (fun _ _ h => h) (WindowFive.expRun_ct W M S))
  · refine RelCT.seq (two_map (fun a : BPub => a.x) (fun _ _ h => tpre5 h)
      (two_post (Ψ := fun (p : XPub) s => s.gpr .x0 = off p.B p.o) (WindowFive.tabBuild_ct M) ?_)) ?_
    · rintro p s ⟨mi, X, Xc, hctx, hxl, hyl, hw, hw', hR⟩
      exact WP.mono (WindowFive.tabBuild_ok M hctx hw hw' hR hxl (Q := False) (x := 0) False.elim hyl False.elim)
        fun t ⟨ct, _⟩ => ct.good.x0
    · exact two_map (fun p : XPub => off p.B p.o) (fun _ _ h => h) WindowFive.resetWindow_ct
  obtain ⟨s, ⟨⟨minv, X, x, y, bs, hc, hw2, hwx, hw30, hn, hinv, hodd, hxl, -, hyl, -, hsp, hsl, hep, hel, hL, _,
    hL2, he⟩, hwide⟩, hm, hk⟩ := h
  have hT : Scr s (off a.x.B a.x.o) (slot a.x.wx 8 + CrtWindowFive.tabBytes32 a.x.wx) :=
    hc.scr.sub (by omega_using [hwide]) (by unfold slot hdrBytes; omega_using [])
  have hout : ∀ i < bs.length, slot a.x.wx 8 + CrtWindowFive.tabBytes32 a.x.wx ≤
      ofs (off a.x.B a.x.o) (a.ptr + BitVec.ofNat 64 i) := by
    intro i hi
    have := he.out i hi
    have hn := hc.scr.nowrap
    have hp := hT.nowrap
    have hslot : 0 < slot a.x.wx 8 := by unfold slot hdrBytes; omega_using []
    rcases ofs_rebase a.x.B (a.ptr + BitVec.ofNat 64 i) (o := a.x.o) (by omega_using [hwide, hn, hslot]) with
      ⟨_, h2⟩ | ⟨h1, _⟩
    · omega_using [hwide, this, h2]
    · omega_using [hwide, this, h1]
  have hm' : u.mem = initMem s.mem a.x.B a.x.o a.ptr bs.length := by rw [hm, hL]
  have hsrc := src_init hc hwide he hm hk
  exact WP.mono (head5_ok M (Q := False) (x := 0) hc hwide hw2 hwx hw30 hn hinv hodd hxl False.elim hyl
    False.elim hm' hk) fun t ht => ⟨u, minv, X, _, bs, ht, hw2, by dsimp [runPub]; omega_using [hwx, hw30],
      VG.Proof.Bignum.coprime_pow2 hodd _, hL, by dsimp [runPub]; omega, hsrc.rd, hsrc.val, hout⟩

theorem after_ctx {sd slen : Nat} {a : BPub} {rs : List Reg} {u : State} (h : After sd slen rs a u)
    (hx0 : .x0 ∉ rs) : ∃ mx, SubCtx u a.x.B a.x.Z a.x.o a.x.w a.x.wx mx := by
  obtain ⟨s, ⟨⟨mx, X, x, y, eb, hc, -⟩, -⟩, hm, hk⟩ := h
  exact ⟨mx, hc.of_frmT (by rw [hm]; exact initMem_frm hc _ _) (crtExpRanges_ok _) hk.wr (hk.gpr .x0 hx0)⟩

/-- `expGuard`'s load of the link. -/
theorem link_wp {sd slen : Nat} {a : BPub} {u : State} (h : After sd slen callRegs a u) :
    WP isa (.block [ldh .x5 Crt.sLink]) u fun t => t.gpr .x0 = off a.x.B a.x.o ∧ t.gpr .x5 = a.x.B := by
  obtain ⟨_, hc⟩ := after_ctx h (by decide)
  exact WP.mono (WP.keep [.x5] (Q := fun t => t.gpr .x5 = a.x.B)
    (by brun [hc.x0, hdr_enc (show Crt.sLink < 32 by decide), hc.ld' (show Crt.sLink < 32 by decide), hc.link'])
    (by decide) (by decide)) fun t ⟨h1, k⟩ => ⟨(k.gpr .x0 (by decide)).trans hc.x0, h1⟩

theorem guard_ct {sd slen : Nat} :
    RelCT isa (Two (After sd slen callRegs)) (.block VG.Impl.Rsa.AArch64.WindowFive.expGuard) fun _ _ => True := by
  have e : VG.Impl.Rsa.AArch64.WindowFive.expGuard = ([ldh .x5 Crt.sLink] : List Instr) ++
      [ldw .x9 .x5 sW, .lsr .x .x9 .x9 4, ldh .x10 Crt.sExpLen, movi .x11 63, .tst .x .x10 .x11, movi .x11 0,
        .cselc .x .x9 .x9 .x11 .eq] := rfl
  rw [e]
  exact RelCT.block_append (RelCT.seq (two_piece (Ψ := fun (a : BPub) t => t.gpr .x0 = off a.x.B a.x.o ∧
      t.gpr .x5 = a.x.B) [.x0]
    (pins_x0B (fun a : BPub => off a.x.B a.x.o) fun _ _ h => let ⟨_, hc⟩ := after_ctx h (by decide); hc.x0) (by taint_decide)
    fun _ _ h => link_wp h)
    (two_taint [.x0, .x5] (pins_of (fun a r => if r = .x0 then off a.x.B a.x.o else a.x.B)
      fun a s h r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact h.1
        · exact h.2) (by taint_decide)))

/-- `vg_rsa_crt_exp` is constant time. -/
theorem body_ct (W : WindowFive.Window) (M : Mont) (S : WindowFive.Selector) {sd slen : Nat} :
    RelCT isa (Two (After sd slen callRegs)) (VG.Impl.Rsa.AArch64.WindowFive.expBody W.code S.code M.mm)
      fun _ _ => True := by
  unfold VG.Impl.Rsa.AArch64.WindowFive.expBody
  refine RelCT.seq (two_post (Ψ := fun a t => After sd slen callRegs a t ∧ t.gpr .x9 = guardValue a.x.w a.len)
    guard_ct fun a u h => ?_) ?_
  · obtain ⟨_, hc⟩ := after_ctx h (by decide)
    obtain ⟨s, hE, hm, hk⟩ := h
    exact WP.mono (guard_ok hc (by rw [hm]; exact initMem_len _ _ _ _ _)) fun t ⟨h9, hmt, kt⟩ =>
      ⟨⟨s, hE, by rw [hmt, hm], (hk.trans kt).mono (by decide)⟩, h9⟩
  exact two_ite (fun _ _ _ h₁ h₂ => by rw [eval_zero, eval_zero, h₁.2, h₂.2])
    (two_map id (fun _ _ h => h.1.1) (rest4_ct M)) (two_map id (fun _ _ h => h.1.1) (rest5_ct W M S))

/-- A call of code constant time from the callee's start. -/
theorem call_ct {α : Type} {Φ Ψ : α → State → Prop} {body : Prog isa} {name : String}
    (hE : ∀ a s, Φ a s → Ψ a s.callEntry) (hc : RelCT isa (Two Ψ) body fun _ _ => True) :
    RelCT isa (Two Φ) (.call name body) fun s t => s.sp = t.sp := by
  intro s t ts tt s' t' hp es et
  have sp : s'.sp = t'.sp := by
    obtain ⟨_, _, _, hsp⟩ := hp
    rw [(Exec.rdwr es).2.2, (Exec.rdwr et).2.2, hsp]
  have hentry : Two Ψ s.callEntry t.callEntry := by
    obtain ⟨a, hs, ht, hsp⟩ := hp
    exact ⟨a, hE a s hs, hE a t ht, hsp⟩
  cases es with
  | call hs eb hr =>
    cases et with
    | call ht eb' hr' =>
      rw [call_callEntry, Option.some.injEq] at hs ht
      subst hs ht
      obtain ⟨he, _⟩ := hc _ _ _ _ _ _ hentry eb eb'
      exact ⟨by simpa only [isa, List.map_nil, List.nil_append, List.append_nil] using he, sp⟩

theorem umov_ct : RelCT isa (fun s t => s.sp = t.sp) (.block [.umov .x .x30 .v26 1]) fun _ _ => True := by
  apply RelCT.taint (A := taint) (Taint.ofRegs [])
  · intro s t h
    refine ⟨h, ?_⟩
    intro r hr
    have := RegSet.mem_ofList.mp hr
    contradiction
  · exact (by taint_decide)

/-- `expCall` is constant time, given that the taint analysis checks its first block after the link's
load. -/
theorem expCall_ct (W : WindowFive.Window) (M : Mont) (S : WindowFive.Selector) {sd slen : Nat}
    {hc : VG.Taint.Hint VG.AArch64.Taint.T}
    (hT : (taint.check (Taint.ofRegs [.x0, .x5]) (.block [ldw .x3 .x5 sd, sth .x3 Crt.sExp,
      ldw .x3 .x5 slen, sth .x3 Crt.sExpLen, movi .x3 0, sth .x3 Crt.sI]) hc).isSome = true) :
    RelCT isa (Two (EPreWide sd slen)) (seqs (VG.Impl.Rsa.AArch64.WindowFive.expCall W.code S.code M.mm sd slen))
      fun _ _ => True := by
  simp only [VG.Impl.Rsa.AArch64.WindowFive.expCall, seqs]
  refine RelCT.seq (R := Two (After sd slen [.x3, .x5])) (two_post (WindowFive.expInit_ct hT) fun a s h => ?_) ?_
  · obtain ⟨⟨minv, X, x, y, eb, hc, hw2, hwx, hw30, hn, hinv, hodd, hxl, -, hyl, -, hsp, hsl, hep, hel, hL, -⟩, -⟩ :=
      id h
    exact WP.mono (crtExpInit_ok (ep := a.ptr) (L := eb.length) hc hsp hsl hep hel) fun t ⟨hm, k⟩ =>
      ⟨s, h, by rw [hm, hL], k⟩
  unfold linked
  refine RelCT.seq (R := Two (After sd slen [.x3, .x5])) (two_piece [] (fun _ _ _ _ _ _ h => by cases h)
    (by taint_decide) fun a t h => ?_) (RelCT.seq (call_ct (Ψ := After sd slen callRegs) (fun a t h => ?_) (body_ct W M S (sd := sd) (slen := slen))) umov_ct)
  · obtain ⟨s, hE, hm, hk⟩ := h
    refine WP.mono (insOf_ok [(.x30, .v26, 1)] t (by decide) (by decide))
      fun t₂ ⟨hg₂, hm₂, hrd₂, hwr₂, hsp₂, _, ho₂⟩ => ⟨s, hE, by rw [hm₂, hm], ?_⟩
    refine ⟨fun r hr => by rw [hg₂, hk.gpr r hr], by rw [hrd₂, hk.rd], by rw [hwr₂, hk.wr], by rw [hsp₂, hk.sp],
      fun r hr => ?_⟩
    rw [← hk.vcs r hr]
    exact ho₂ r 0 (by decide) (by
      simp only [List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq, not_and]
      intro h; subst h; revert hr; decide)
  · obtain ⟨s, hE, hm, hk⟩ := h
    refine ⟨s, hE, by rw [State.callEntry_mem, hm], fun r hr => ?_, by rw [State.callEntry_rd, hk.rd],
      by rw [State.callEntry_wr, hk.wr], by rw [State.callEntry_sp, hk.sp], fun r hr => ?_⟩
    · rw [State.callEntry_gpr _ (fun h => hr (link_call r h)), hk.gpr r (fun h => hr (x35_call r h))]
    · rw [State.callEntry_v]; exact hk.vcs r hr

/-- A prime's power, with the exponentiation `expCall`, is constant time. -/
theorem powCall_ct (W : WindowFive.Window) (M : Mont) (S : WindowFive.Selector) {sl sd slen : Nat}
    (hR : RedcCT M Public.aY)
    (hE : RelCT isa (Two (EPreWide sd slen)) (seqs (VG.Impl.Rsa.AArch64.WindowFive.expCall W.code S.code M.mm sd slen))
      fun _ _ => True)
    {hc : VG.Taint.Hint VG.AArch64.Taint.T}
    (hT : (taint.check (Taint.ofRegs [.x0]) (.block [ldh .x0 sl]) hc).isSome = true) :
    RelCT isa (Two (PwPre sl sd slen)) (seqs (([.block [ldh .x0 sl]] : List (Prog isa)) ++ redc M.mm Public.aY ++
      VG.Impl.Rsa.AArch64.WindowFive.expCall W.code S.code M.mm sd slen)) fun _ _ => True := by
  simp only [List.append_assoc]
  refine RelCT.seqs_append (by simp) (by simp [redc]) (RelCT.seq
    (two_piece (Ψ := WindowFive.P1Wide sd slen) [.x0]
      (pins_x0B (fun p : BPub => p.x.B) fun _ _ ⟨_, _, _, _, _, _, hg, _⟩ => hg.x0)
      hT fun _ _ h => WindowFive.blk_p1_wide ⟨h, let ⟨_, _, _, _, _, _, _, _, _, hhi, _⟩ := h; hhi⟩) ?_)
  exact RelCT.seqs_append (by simp [redc]) (by simp [VG.Impl.Rsa.AArch64.WindowFive.expCall]) (RelCT.seq
    (two_post (Ψ := EPreWide sd slen)
      (two_map BPub.x (fun _ _ ⟨⟨mx, X, _, hc, _, hX, hwx2, hwx, hw28, hX1, _⟩, _⟩ =>
        ⟨mx, X, hc, hX, hwx2, hwx, by omega_using [hw28], hX1, by decide⟩) hR)
      fun _ _ h => WindowFive.redc_ePre_wide M h) hE)

/-! ## The computation -/

theorem mainCall_ct (W : WindowFive.Window) (M : Mont) (S : WindowFive.Selector)
    (hlane : ∀ i ∈ instrs (VG.Impl.Rsa.AArch64.WindowFive.expBody W.code S.code M.mm), keepsLane .v26 1 i = true)
    {C : List (Prog isa)} {G : Nat → Nat → Nat → Prop} (hC : ChecksCTOf C) (hok : ChecksOk C G) :
    RelCT isa (Two (Stage (RG G R0))) (VG.Impl.Rsa.AArch64.WindowFive.mainCall C W.code S.code M.mm)
      fun _ _ => True := by
  have hE : PowOk M (VG.Impl.Rsa.AArch64.WindowFive.expCall W.code S.code M.mm) := expCall_powOk W M S hlane
  rw [mainCall_eq]
  exact crtMain_ctE M hE (nSetup_ct M) setup_ct hC hok
    (qPhase_ctE M hE (unit_ct M (gPow_ct_Q M) (redc_ct_Y M) (by taint_decide))
      (powCall_ct W M S (redc_ct_Y M) (expCall_ct W M S (by taint_decide)) (by taint_decide)))
    (pPhase_ctE M hE (unit_ct M (gPow_ct_P M) (redc_ct_Y M) (by taint_decide))
      (powCall_ct W M S (redc_ct_Y M) (expCall_ct W M S (by taint_decide)) (by taint_decide))
      (redc_ct_X M) loadArr_ct_pI)
    crtFinish_ct

end VG.Proof.Bignum.AArch64.ExpCall

end


/-!
# `vg_rsa_private_crt` on AArch64: constant time

`entry` and the modulus' check leak the same in runs that agree on the
public data (the arguments but the input and the key's values, and `n`),
and so do `fail` and `main` (`crtMain_ct`): `crtCode_ct`, and the contract's
`ConstantTime` (`crtCode_constantTime_of`), given that `n`'s setup is
constant time.
-/

@[expose] public section

namespace VG.Proof.Bignum.AArch64.WindowFive

open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Impl.Bignum.Crt VG.Impl.Rsa.AArch64
open VG.Impl.Rsa.AArch64.Crt
open VG.Proof.Bignum
open VG.Proof.MlKem.AArch64 (Keep eval_zero)
open VG.Proof.Rsa.AArch64 (crtA stackArgs_ten)

/-- `vg_rsa_private_crt` with the key checks `C` leaks the same in runs that
agree on the public data, for keys with `G`. -/
theorem crtCode_ct (W : Window) (M : Mont) (S : Selector)
    (hlane : ∀ i ∈ instrs (VG.Impl.Rsa.AArch64.WindowFive.expBody W.code S.code M.mm), keepsLane .v26 1 i = true)
    {C : List (Prog isa)} {G : Nat → Nat → Nat → Prop}
    (hC : ChecksCTOf C) (hok : ChecksOk C G) :
    RelCT isa (Two (CCRel G)) (VG.Impl.Rsa.AArch64.WindowFive.codeWith C W.code S.code M.mm) (fun _ _ => True) := by
  unfold VG.Impl.Rsa.AArch64.WindowFive.codeWith
  refine RelCT.seq (R := Two (CC3 G)) ?_ ?_
  · rw [head_split]
    refine RelCT.block_append (RelCT.seq (two_piece (Ψ := CC1 G) [.x2, .x3] (fun p s₁ s₂ h₁ h₂ r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [h₁.2.2.2.2.2.2.1, h₂.2.2.2.2.2.2.1]
      · rw [h₁.x3, h₂.x3]) (by taint_decide) ?_)
      (two_piece [.x8, .x2, .x3] (fun p s₁ s₂ ⟨_, _, a₁, b₁, c₁, _⟩ ⟨_, _, a₂, b₂, c₂, _⟩ r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · rw [a₁, a₂]
        · rw [b₁, b₂]
        · rw [c₁, c₂]) (by taint_decide) fun p t ⟨s, hs, _, _, _, hw⟩ => WP.mono hw fun t' h => ⟨s, hs, h⟩))
    intro p s hs
    have c := crtCtx_of hs.1
    have hh : WP isa (.block (([.ldrSp .x8 64] : List Instr) ++ (entry.drop 1 ++ invalid))) s (HeadPost s) := by
      rw [← head_split]; exact crtHeadChk_ok c
    have hB' : s.mem.readW (s.sp + BitVec.ofNat 64 64) 64 = stackArg s 8 := rfl
    have ha8 : InRegions (s.rd ++ s.wr) (s.sp + BitVec.ofNat 64 64) 8 := c.ha 8 (by decide)
    have ho : 64 % 8 = 0 ∧ 64 < 32768 := ⟨rfl, by decide⟩
    refine WP.mono (wp_and (WP.block_append_iff.mp hh) (WP.keep [.x8] (Q := fun t => t.gpr .x8 = stackArg s 8)
      (by brun [exec_ldrSp ho ha8, hB']) (by decide) (by decide) (by decide +kernel))) fun t ⟨hw, h8, k⟩ =>
        ⟨s, hs, h8.trans hs.2.2.1, (k.gpr .x2 (by decide)).trans hs.2.2.2.2.2.2.1,
          (k.gpr .x3 (by decide)).trans hs.x3, hw⟩
  -- `fail` or `main`.
  refine two_ite (fun p s₁ s₂ h₁ h₂ => by rw [eval_zero, eval_zero, cc3_x9 h₁, cc3_x9 h₂]) ?_ ?_
  · -- `fail`.
    unfold Precomputed.fail
    have pin : ∀ p t, (CC3 G p t ∧ isa.eval (.zero .x .x9) t = some true) → t.gpr .x0 = p.m.B := fun p t ⟨h, _⟩ => by
      obtain ⟨_, _, _, _, _, _, hpre, -⟩ := cc3_pre h
      exact hpre.x0
    refine RelCT.seq (two_piece (Ψ := fun (p : CCPub) t => t.gpr .x1 = p.m.op + BitVec.ofNat 64 0 ∧
        t.gpr .x2 = BitVec.ofNat 64 p.m.k ∧ t.gpr .x0 = p.m.B) [.x0]
      (pins_x0B (fun p : CCPub => p.m.B) pin) (by taint_decide) ?_)
      (two_taint [.x1, .x2, .x0] (fun p s₁ s₂ h₁ h₂ r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · rw [h₁.1, h₂.1]
        · rw [h₁.2.1, h₂.2.1]
        · rw [h₁.2.2, h₂.2.2]) (by taint_decide))
    rintro p t ⟨h, -⟩
    obtain ⟨_, _, _, _, _, _, hpre, -⟩ := cc3_pre h
    have hn := hpre.scr.nowrap
    have hk1 := hpre.k1
    have hk2 := hpre.k2
    have hZq := hpre.z
    have h8 := hdr_lt_slot ((p.m.k + 7) / 8) 8 (show 31 < 32 by decide)
    have hZ : 8 * 32 ≤ p.m.Z := by unfold offQ at hZq; omega_using [hZq, h8]
    have hl : ∀ i < 32, InRegions (t.rd ++ t.wr) (off p.m.B (8 * i)) 8 := fun i hi => hpre.scr.ld (by omega_using [hZ, hi])
    refine WP.mono (WP.keep [.x1, .x2, .x3] (Q := fun t' => t'.gpr .x1 = p.m.op + BitVec.ofNat 64 0 ∧
        t'.gpr .x2 = BitVec.ofNat 64 p.m.k) (by
      brun [hpre.x0, hdr_enc (show Public.sOut < 32 by decide), hdr_enc (show Public.sK < 32 by decide),
        hl Public.sOut (by decide), hl Public.sK (by decide), hpre.hO, hpre.hK]) (by decide) (by decide)
      (by decide +kernel))
      fun t' ⟨⟨h1, h2⟩, k'⟩ => ⟨h1, h2, (k'.gpr .x0 (by decide)).trans hpre.x0⟩
  · -- `main`.
    have toM : ∀ p t, CC3 G p t ∧ isa.eval (.zero .x .x9) t = some false →
        VG.Proof.Bignum.AArch64.Stage (VG.Proof.Bignum.AArch64.RG G VG.Proof.Bignum.AArch64.R0) p.m t := by
      rintro p t ⟨h, he⟩
      obtain ⟨xb, pb, qb, dpb, dqb, qib, hpre, hg⟩ := cc3_pre h
      have hv : Spec.Rsa.modulusValid p.m.N p.m.k = true := by
        rw [eval_zero, cc3_x9 h] at he
        revert he
        cases Spec.Rsa.modulusValid p.m.N p.m.k <;> decide
      exact ⟨t, xb, pb, qb, dpb, dqb, qib, hpre, hv, hg, rfl⟩
    exact (ExpCall.mainCall_ct W M S hlane hC hok).mono (fun _ _ h => two_bind (fun p t₁ t₂ h₁ h₂ =>
      ⟨p.m, toM p t₁ h₁, toM p t₂ h₂⟩) h) fun _ _ h => h

/-- The key of a state has `G`. -/
def KeyG (G : Nat → Nat → Nat → Prop) (s : State) : Prop :=
  G (Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (s.gpr .x2) (s.gpr .x3).toNat))
    (Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (s.gpr .x6) (s.gpr .x7).toNat))
    (Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (stackArg s 0) (stackArg s 1).toNat))

/-- `vg_rsa_private_crt` with the key checks `C` is constant time for keys
with `G`. -/
theorem crtCodeWith_constantTime (W : Window) (M : Mont) (S : Selector)
    (hlane : ∀ i ∈ instrs (VG.Impl.Rsa.AArch64.WindowFive.expBody W.code S.code M.mm), keepsLane .v26 1 i = true)
    {C : List (Prog isa)}
    {G : Nat → Nat → Nat → Prop} (hC : ChecksCTOf C) (hok : ChecksOk C G) :
    ConstantTime isa (fun s => crtA.pre s ∧ KeyG G s) crtA.pub
      (VG.Impl.Rsa.AArch64.WindowFive.codeWith C W.code S.code M.mm) := by
  refine RelCT.constantTime ((crtCode_ct W M S hlane hC hok).mono
    (fun s₁ s₂ ⟨⟨h₁, g₁⟩, ⟨h₂, g₂⟩, hp⟩ => ⟨ccPubOf s₁, ?_, ?_, hp.2.1⟩) fun _ _ h => h)
  · exact ⟨h₁, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, g₁⟩
  · obtain ⟨hr, hsp, ha, hn⟩ := hp
    simp only [stackArgs_ten, List.cons.injEq, and_true] at ha
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := ha
    have r : ∀ r ∈ argRegs, s₂.gpr r = s₁.gpr r := fun r h => (hr r h).symm
    exact ⟨h₂, hsp.symm, a8.symm, by rw [← a9]; rfl, by rw [r .x3 (by decide)]; rfl, r .x0 (by decide), r .x2 (by decide),
      r .x4 (by decide), r .x6 (by decide), a0.symm, a2.symm, a4.symm, a6.symm, by rw [r .x7 (by decide)]; rfl,
      by rw [← a1]; rfl, hn.symm, g₂⟩

/-- `vg_rsa_private_crt` is constant time, given that `main`'s parts are. -/
theorem crtCode_constantTime_of (W : Window) (M : Mont) (S : Selector)
    (hlane : ∀ i ∈ instrs (VG.Impl.Rsa.AArch64.WindowFive.expBody W.code S.code M.mm), keepsLane .v26 1 i = true) :
    ConstantTime isa crtA.pre crtA.pub (VG.Impl.Rsa.AArch64.WindowFive.code W.code S.code M.mm) :=
  fun _ _ _ _ _ _ h₁ h₂ => crtCodeWith_constantTime W M S hlane checks_ct checks_okG _ _ _ _ _ _ ⟨h₁, trivial⟩ ⟨h₂, trivial⟩

end VG.Proof.Bignum.AArch64.WindowFive
