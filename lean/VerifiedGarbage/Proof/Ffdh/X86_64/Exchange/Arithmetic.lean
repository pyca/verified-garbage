module

public import VerifiedGarbage.Proof.Bignum.X86_64.R2Impl
public import VerifiedGarbage.Proof.Ffdh.X86_64.Front
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Ffdh.X86_64.R2
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub


/-! # FFDH exchange on x86-64: data retained across arithmetic -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Exchange

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Ffdh.X86_64.Domain
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64

/-- Pointers, lengths, domain and peer bytes. The scalar bytes remain secret. -/
structure ExP where
  B : Addr
  Z : Nat
  k : Nat
  dl : Nat
  dp : Addr
  dom : List Byte
  op : Addr
  xp : Addr
  xl : Nat
  yp : Addr
  yb : List Byte
  sp : Addr

abbrev ExP.w (p : ExP) : Nat := (p.k + 7) / 8
abbrev ExP.pb (p : ExP) : List Byte := p.dom.take p.k
abbrev ExP.P (p : ExP) : Nat := Spec.Rsa.os2ip p.pb
abbrev ExP.mv (p : ExP) : Bool := Spec.Rsa.modulusValid p.P p.k
abbrev ExP.z (p : ExP) (xb : List Byte) : Nat := Spec.Rsa.os2ip p.yb ^ Spec.Rsa.os2ip xb % p.P
abbrev ExP.fl (p : ExP) (xb : List Byte) : Prop := 1 < p.z xb ∧ 2 * (p.z xb / 2) + 1 < p.P

/-- The outer argument header. -/
def ExP.headers (p : ExP) : List (Nat × BitVec 64) :=
  [(sDom, p.dp), (sDomLen, BitVec.ofNat 64 p.dl), (sK, BitVec.ofNat 64 p.k), (sY, p.yp),
    (sX, p.xp), (sXl, BitVec.ofNat 64 p.xl), (VG.Impl.Ffdh.X86_64.Domain.sOut, p.op)]

private theorem headers_lt (p : ExP) : ∀ e ∈ p.headers, e.1 < 32 := by
  simp [ExP.headers, sDom, sDomLen, sK, sY, sX, sXl, VG.Impl.Ffdh.X86_64.Domain.sOut, sFn]

structure Base (p : ExP) (xb : List Byte) (s : State) : Prop where
  k1 : 64 ≤ p.k
  k2 : p.k ≤ 1024
  dl : p.dl = 2 * p.k ∨ p.dl = 3 * p.k
  doml : p.dom.length = p.dl
  ylen : p.yb.length = p.k
  xlen : xb.length = p.xl
  xl1 : 1 ≤ p.xl
  xl2 : p.xl ≤ p.k
  hZ : 128 * p.k + 256 ≤ p.Z
  scr : Scr s p.B p.Z
  dom : Src s p.B p.Z p.dp p.dom
  x : Src s p.B p.Z p.xp xb
  y : Src s p.B p.Z p.yp p.yb
  hdr : Slots s.mem p.B p.headers
  out : ∀ i < p.k, InRegions s.wr (p.op + BitVec.ofNat 64 i) 1
  sep : ∀ i < p.k, p.Z ≤ ofs p.B (p.op + BitVec.ofNat 64 i)

theorem Base.plen {p : ExP} {xb : List Byte} {s : State} (h : Base p xb s) : p.pb.length = p.k := by
  simp only [ExP.pb, List.length_take, h.doml]
  rcases h.dl with hd | hd <;> rw [hd] <;> omega_using []

theorem Base.keep {p : ExP} {xb : List Byte} {s t : State} {rs : List Reg} (h : Base p xb s)
    (hf : InScr p.B p.Z s.mem t.mem) (k : Keep rs s t)
    (hh : ∀ e ∈ p.headers, word t.mem p.B (8 * e.1) = word s.mem p.B (8 * e.1)) : Base p xb t :=
  ⟨h.k1, h.k2, h.dl, h.doml, h.ylen, h.xlen, h.xl1, h.xl2, h.hZ, h.scr.congr k.2.2,
    h.dom.congrK hf k, h.x.congrK hf k, h.y.congrK hf k,
    fun e he => (hh e he).trans (h.hdr e he), fun i hi => by rw [k.2.2]; exact h.out i hi, h.sep⟩

theorem Base.child {p : ExP} {xb : List Byte} {s t : State} {mi : BitVec 64} {rs : List (Nat × Nat)}
    {regs : List Reg} (h : Base p xb s)
    (hc : SubCtx s p.B p.Z (inner p.w) p.w p.w mi)
    (hf : Frm (off p.B (inner p.w)) rs s.mem t.mem)
    (hr : ∀ r ∈ rs, r.1 + r.2 ≤ slot p.w 8 + tabBytes p.w 32) (k : Keep regs s t) :
    Base p xb t ∧ InScr p.B p.Z s.mem t.mem ∧
      (∀ i < 6, word t.mem p.B (8 * i) = word s.mem p.B (8 * i)) := by
  have hw := room_k h.k1 h.hZ
  obtain ⟨hh, hi⟩ := child_frm hc (by unfold inner at hw; omega) hf hr
  exact ⟨h.keep hi k (fun e he => hh e.1 (headers_lt p e he)), hi, fun i hi => hh i (by omega_using [hi])⟩

/-- The setup writes only the layout and the inner workspace. -/
theorem setup_frame {p : ExP} {s t : State} (hk : 64 ≤ p.k) (hZ : 128 * p.k + 256 ≤ p.Z)
    (hf : Frm p.B (setupR p.w) s.mem t.mem) :
    InScr p.B p.Z s.mem t.mem ∧
      (∀ e ∈ p.headers, word t.mem p.B (8 * e.1) = word s.mem p.B (8 * e.1)) ∧
      (∀ i < 6, word t.mem p.B (8 * i) = word s.mem p.B (8 * i)) := by
  have hw := room_k hk hZ
  change inner p.w + slot p.w 8 + tabBytes p.w 32 ≤ p.Z at hw
  have hi8 : 8 * 32 ≤ inner p.w := by simp only [inner, slot, hdrBytes]; omega_using []
  have hh : ∀ i < 32, i ≠ sW → i ≠ sWs → (i < sArr 0 ∨ sArr 0 + 8 ≤ i) →
      word t.mem p.B (8 * i) = word s.mem p.B (8 * i) := fun i hi h1 h2 h3 =>
    hf.word_eq (fun r hr => by
      simp only [setupR, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp only <;> unfold sW sWs sArr sFn at * <;> omega_arith) (by omega_using [hi])
  refine ⟨InScr.of_frm hf ?_, ?_, ?_⟩
  · simp only [setupR, List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl | rfl) <;> simp only <;> unfold sW sWs sArr sFn at * <;> omega_arith
  · intro e he
    simp only [ExP.headers, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hh _ (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide)
  · intro i hi
    exact hh i (by omega_using [hi]) (by unfold sW; omega_using [hi]) (by unfold sWs sFn; omega_using [hi]) (by unfold sArr; omega_using [hi])

end VG.Proof.Ffdh.X86_64.Exchange

end

/-! # FFDH exchange on x86-64: the arithmetic stages -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Exchange

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Ffdh.X86_64.Domain
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64

def Entered (p : ExP) (xb : List Byte) (s : State) : Prop :=
  ∃ mi, Base p xb s ∧ SubCtx s p.B p.Z (inner p.w) p.w p.w mi ∧ XVals s p.B (inner p.w) p.w mi p.P

def Ready (p : ExP) (xb : List Byte) (s : State) : Prop :=
  ∃ mi, Base p xb s ∧ ModCtx s p.B p.Z (inner p.w) p.w mi p.P

def Value (p : ExP) (xb : List Byte) (s : State) : Prop :=
  Ready p xb s ∧ wv s.mem (off p.B (inner p.w)) (slot p.w aY) p.w = p.z xb

def Checked (p : ExP) (xb : List Byte) (s : State) : Prop :=
  (∃ mi, Base p xb s ∧ SubCtx s p.B p.Z (inner p.w) p.w p.w mi) ∧
    wv s.mem (off p.B (inner p.w)) (slot p.w aY) p.w = p.z xb ∧
    s.gpr .rax = bit (p.fl xb) ∧ word s.mem (off p.B (inner p.w)) (8 * sF) = bit (p.fl xb)

/-- Frames returned by the internal stages keep the saved ABI registers. -/
def StepPost (p : ExP) (s : State) (P : State → Prop) (t : State) : Prop :=
  P t ∧ InScr p.B p.Z s.mem t.mem ∧
    (∀ i < 6, word t.mem p.B (8 * i) = word s.mem p.B (8 * i)) ∧ Keep (.rdi :: mmRegs) s t

theorem setup_entered {p : ExP} {xb : List Byte} {s : State} (h : Base p xb s)
    (hdi : s.gpr .rdi = p.B) (hm : p.mv = true) :
    WP isa (seqs (([.block VG.Impl.Rsa.X86_64.head] : List (Prog isa)) ++ pSetup)) s
      (StepPost p s (Entered p xb)) := by
  obtain ⟨ho, _⟩ := valid_facts hm h.k1
  exact WP.mono (setup_ok (B := p.B) (Z := p.Z) (k := p.k) (dp := p.dp) (pb := p.pb) h.scr hdi h.k1 h.k2 h.hZ
    (h.hdr (sDom, p.dp) (by simp [ExP.headers])) (h.hdr (sK, BitVec.ofNat 64 p.k) (by simp [ExP.headers]))
    (h.dom.take p.k) h.plen ho) fun t ⟨mi, hc, hv, _, hf, k⟩ => by
      obtain ⟨hi, hh, hs⟩ := setup_frame h.k1 h.hZ hf
      exact ⟨⟨mi, h.keep hi k hh, hc, hv⟩, hi, hs, k⟩

theorem entered_ready (M : Mont) (R : R2Impl M) {p : ExP} {xb : List Byte} {s : State}
    (h : Entered p xb s) (hm : p.mv = true) :
    WP isa (.seq (.block r2Head) R.code) s (StepPost p s (Ready p xb)) := by
  obtain ⟨mi, hb, hc, hv⟩ := h
  exact WP.mono (r2_ctx M R hc hv hm hb.k1 hb.k2 hb.hZ)
    fun t ⟨hc', hf, k⟩ => by
      obtain ⟨hb, hi, hs⟩ := hb.child hc hf
        (fun r hr => by have := r2Ranges_le p.w r hr; omega_using [this]) k
      exact ⟨⟨mi, hb, hc'⟩, hi, hs, k.mono (by decide)⟩

theorem ready_value (M : Mont) (E : CrtExpL M) {p : ExP} {xb : List Byte} {s : State}
    (h : Ready p xb s) :
    WP isa (seqs (pow M.mm E.code sY sK sX sXl)) s (StepPost p s (Value p xb)) := by
  obtain ⟨mi, hb, hc⟩ := h
  refine WP.mono (pow_ok M E hc (bp := sY) (bl := sK) (ep := sX) (el := sXl)
    (pb := p.yp) (pe := p.xp) (bb := p.yb) (eb := xb) (by decide) (by decide) (by decide) (by decide)
    (hb.hdr (sY, p.yp) (by simp [ExP.headers]))
    (by rw [hb.ylen]; exact hb.hdr (sK, BitVec.ofNat 64 p.k) (by simp [ExP.headers])) hb.y
    (by rw [hb.ylen]; exact Nat.le_trans (by decide) hb.k1) (by rw [hb.ylen])
    (hb.hdr (sX, p.xp) (by simp [ExP.headers]))
    (by rw [hb.xlen]; exact hb.hdr (sXl, BitVec.ofNat 64 p.xl) (by simp [ExP.headers])) hb.x
    (by rw [hb.xlen]; exact hb.xl1) (by rw [hb.xlen]; exact Nat.le_trans hb.xl2 hb.k2))
    fun t ⟨hc', hy, hf, k⟩ => ?_
  obtain ⟨hb', hi, hs⟩ := hb.child hc.sub hf (fun r hr => (powRanges_ok p.w r hr).2) k
  exact ⟨⟨⟨mi, hb', hc'⟩, hy⟩, hi, hs, k.mono (by decide)⟩

def rangeRanges (w : Nat) : List (Nat × Nat) := [(slot w aTmp, 8 * w), (8 * sF, 8)]

theorem rangeRanges_ok (w : Nat) : ∀ r ∈ rangeRanges w, 8 * 17 ≤ r.1 ∧ r.1 + r.2 ≤ slot w 8 := by
  have hT := slot_le (w := w) (show aTmp < 8 by decide)
  have hT0 := hdr_lt_slot w aTmp (show 31 < 32 by decide)
  have hF := hdr_lt_slot w 8 (show sF < 32 by decide)
  simp only [rangeRanges, List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl) <;> simp only <;> unfold sF sFn at * <;> omega_arith

theorem value_checked {p : ExP} {xb : List Byte} {s : State} (h : Value p xb s) :
    WP isa (seqs (range aY)) s (StepPost p s (Checked p xb)) := by
  obtain ⟨⟨mi, hb, hc⟩, hy⟩ := h
  have hn := hc.sub.good.scr.nowrap
  have hYle := slot_le (w := p.w) (show aY < 8 by decide)
  have hw := hc.w2
  have hw' := hc.w28
  refine WP.mono (range_ok hc.sub.good (Nat.le_refl _) (by omega_using [hw]) (by omega_using [hw'])
    (show aY < 8 by decide) (by decide) hc.xv.one) fun t ⟨ha, hF, hf, k⟩ => ?_
  rw [hy, hc.xv.n] at ha
  obtain ⟨hb, hi, hs⟩ := hb.child hc.sub hf
    (fun r hr => by have := (rangeRanges_ok p.w r hr).2; omega_using [this]) k
  have hc' := hc.sub.of_frm hf (rangeRanges_ok p.w) k.2.2 (k.gpr (by decide))
  have hy' : wv t.mem (off p.B (inner p.w)) (slot p.w aY) p.w = p.z xb := by
    rw [hf.wv_eq (fun r hr => ?_) (by omega_using [hn, hYle]), hy]
    have sTY := slot_sep (w := p.w) (show aTmp ≠ aY by decide)
    have hsY := hdr_lt_slot p.w aY (show sF < 32 by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp only; omega_using [sTY]
    · exact Or.inr hsY
  exact ⟨⟨⟨mi, hb, hc'⟩, hy', ha, hF.trans ha⟩, hi, hs, k.mono (by decide)⟩

end VG.Proof.Ffdh.X86_64.Exchange
