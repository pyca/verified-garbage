module

public import Aesop.BuiltinRules
public import VerifiedGarbage.Impl.Ffdh.X86_64.Exchange
public import VerifiedGarbage.Proof.Bignum.X86_64.PubSetup
public import VerifiedGarbage.Proof.Ffdh.X86_64.ChecksCT
public import VerifiedGarbage.Proof.Ffdh.X86_64.Exchange.Arithmetic
public import VerifiedGarbage.Proof.Ffdh.X86_64.Exchange.Data
public import VerifiedGarbage.Proof.Ffdh.X86_64.Front
public import VerifiedGarbage.Proof.Ffdh.X86_64.PowCT
public import VerifiedGarbage.Proof.Ffdh.X86_64.SetupCT
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.PowLit
public import VerifiedGarbage.Spec.Ffdh.Contract
public import VerifiedGarbage.TCB.X86_64.Target
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Bignum.X86_64.CrtSel
import VerifiedGarbage.Proof.Bignum.X86_64.PubCode
import VerifiedGarbage.Proof.Ffdh.X86_64.DomainHead
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import Mathlib.Data.Int.ModEq
meta import VerifiedGarbage.Proof.Bignum.Math
meta import VerifiedGarbage.Proof.Bignum.Octets
meta import VerifiedGarbage.Proof.Ffdh.X86_64.ChecksCT
meta import VerifiedGarbage.Proof.Ffdh.X86_64.Exchange.Arithmetic
meta import VerifiedGarbage.Proof.Ffdh.X86_64.PowCT
meta import VerifiedGarbage.Proof.Ffdh.X86_64.SetupCT
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc

/-! # FFDH exchange on x86-64: the internal contract -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Exchange

open VG VG.X86_64 VG.Spec.Ffdh
open VG.Spec.Rsa (bytesAt os2ip written)

def exPre (s : State) : Prop :=
  let out : Region := ⟨s.gpr .rdi, (s.gpr .rsi).toNat⟩
  let dom : Region := ⟨s.gpr .rdx, (s.gpr .rcx).toNat⟩
  let xr : Region := ⟨s.gpr .r9, (stackArg s 0).toNat⟩
  let peer : Region := ⟨stackArg s 1, (stackArg s 2).toNat⟩
  let scr : Region := ⟨stackArg s 3, (stackArg s 4).toNat * 8⟩
  let args : Region := ⟨stackArgAddr s 0, 40⟩
  (s.gpr .rsp).toNat + 48 ≤ 2 ^ 64 ∧ s.rd = [dom, xr, peer, args] ∧ s.wr = [out, scr] ∧
    out.Disjoint dom ∧ out.Disjoint xr ∧ out.Disjoint peer ∧ out.Disjoint scr ∧ out.Disjoint args ∧
    dom.Disjoint scr ∧ xr.Disjoint scr ∧ peer.Disjoint scr ∧ scr.Disjoint args ∧
    (s.gpr .rdi).toNat + (s.gpr .rsi).toNat ≤ 2 ^ 64 ∧ (s.gpr .rdx).toNat + (s.gpr .rcx).toNat ≤ 2 ^ 64 ∧
    (s.gpr .r9).toNat + (stackArg s 0).toNat ≤ 2 ^ 64 ∧ (stackArg s 1).toNat + (stackArg s 2).toNat ≤ 2 ^ 64 ∧
    (stackArg s 3).toNat + (stackArg s 4).toNat * 8 ≤ 2 ^ 64 ∧
    (⟨s.gpr .rsp, 8⟩ : Region).Disjoint out ∧ (⟨s.gpr .rsp, 8⟩ : Region).Disjoint dom ∧
    (⟨s.gpr .rsp, 8⟩ : Region).Disjoint xr ∧ (⟨s.gpr .rsp, 8⟩ : Region).Disjoint peer ∧
    (⟨s.gpr .rsp, 8⟩ : Region).Disjoint scr ∧ (⟨s.gpr .rsp, 8⟩ : Region).Disjoint args ∧
    pLenValid (s.gpr .r8).toNat ∧ domainLenValid (s.gpr .r8).toNat (s.gpr .rcx).toNat ∧
    (s.gpr .rsi).toNat = (s.gpr .r8).toNat ∧ (stackArg s 2).toNat = (s.gpr .r8).toNat ∧ 1 ≤ (stackArg s 0).toNat ∧
    (stackArg s 0).toNat ≤ (s.gpr .r8).toNat ∧ Spec.Rsa.scratchWords (s.gpr .r8).toNat ≤ (stackArg s 4).toNat

/-- The domain on entry. -/
abbrev exDom (s : State) : List Byte := bytesAt s.mem (s.gpr .rdx) (s.gpr .rcx).toNat

/-- The peer's value on entry. -/
abbrev exY (s : State) : List Byte := bytesAt s.mem (stackArg s 1) (stackArg s 2).toNat

/-- The scalar on entry. -/
abbrev exX (s : State) : List Byte := bytesAt s.mem (s.gpr .r9) (stackArg s 0).toNat

def exPost (s s' : State) : Prop :=
  domainValid (s.gpr .r8).toNat (exDom s) → publicValid ⟨domainOf (s.gpr .r8).toNat (exDom s), os2ip (exY s)⟩ →
    written s'.mem (s.gpr .rdi) (s.gpr .rsi).toNat ((s'.gpr .rax).setWidth 32)
      (exchangeOp (domainOf (s.gpr .r8).toNat (exDom s)) (os2ip (exX s)) (os2ip (exY s)))

def exLeak (s : State) : List Nat :=
  (exDom s).map (·.toNat) ++ (exY s).map (·.toNat) ++
    [if (exchangeOp (domainOf (s.gpr .r8).toNat (exDom s)) (os2ip (exX s)) (os2ip (exY s))).isSome then 1 else 0]

def exPub (s₁ s₂ : State) : Prop :=
  s₁.gpr .rsp = s₂.gpr .rsp ∧ exLeak s₁ = exLeak s₂ ∧
    s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .r9 = s₂.gpr .r9 ∧
    stackArg s₁ 0 = stackArg s₂ 0 ∧ stackArg s₁ 1 = stackArg s₂ 1 ∧ stackArg s₁ 2 = stackArg s₂ 2 ∧
    stackArg s₁ 3 = stackArg s₂ 3 ∧ stackArg s₁ 4 = stackArg s₂ 4

def exContract : Contract isa where
  pre := exPre
  post := exPost
  pub := exPub

def exSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 64 | .rdx => 0x2000 | .rcx => 128 | .r8 => 64 | .r9 => 0x3000
    | .rsp => 0x6000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := if a = 0x6008 then 1 else if a = 0x6010 then 0x00 else if a = 0x6011 then 0x31
    else if a = 0x6018 then 64 else if a = 0x6021 then 0x80 else if a = 0x6028 then 0x20
    else if a = 0x6029 then 0x04 else 0
  rd := [⟨0x2000, 128⟩, ⟨0x3000, 1⟩, ⟨0x3100, 64⟩, ⟨0x6008, 40⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x8000, 1056 * 8⟩]

theorem stackArgs_five (s : State) : List.map (stackArg s) (List.range 5) =
    [stackArg s 0, stackArg s 1, stackArg s 2, stackArg s 3, stackArg s 4] := rfl

theorem ex_implies : exContract.Implies (exchangeContract abi) where
  pre := by
    intro s h
    sig_pre [exchangeContract, exchangeSig, abi, argRegs, stackArgs_five, List.append_eq, pLenValid, domainLenValid] at h
    sig_pre [exchangeContract, exchangeSig, abi, argRegs, stackArgs_five, List.append_eq, pLenValid, domainLenValid] at h
    sig_split h
    sig_reduce [exContract, exPre, pLenValid, domainLenValid]
    sig_and_intros
    sig_close
    all_goals first | with_reducible assumption | with_reducible exact Region.Disjoint.symm ‹_›
  post := by
    intro s t _ h
    sig_post [exchangeContract, exchangeSig, abi, argRegs, stackArgs_five, List.append_eq]
    sig_reduce [exContract, exPost, exDom, exX, exY] at h
    exact h
  pub := by
    intro s₁ s₂ _ _ h
    sig_pub [exchangeContract, exchangeSig, abi, argRegs, stackArgs_five, List.append_eq, pLenValid, domainLenValid] at h
    simp only [List.getD_cons_succ, List.getD_cons_zero] at h
    exact h
  sat := by
    sig_implies_sat [exchangeContract, exchangeSig, abi, argRegs, stackArgs_five, List.append_eq, pLenValid, domainLenValid]
      [exSat, stackArg, stackArgAddr, Mem.readW, Mem.read] using exSat

end VG.Proof.Ffdh.X86_64.Exchange

end

/-! ### `Ffdh.X86_64.Exchange.Entry`, which only this module used -/

section

/-! # FFDH public-key validation on x86-64: save the arguments and ABI registers -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Exchange

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Rsa.X86_64.Crt (ws)
open VG.Impl.Ffdh.X86_64.Domain
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64

private def entryMem (s : State) (B : Addr) : Mem :=
  (((((((((((((s.mem.writeW (off B (8 * 0)) (s.gpr .rbx)).writeW (off B (8 * 1)) (s.gpr .rbp)).writeW (off B (8 * 2)) (s.gpr .r12)).writeW (off B (8 * 3)) (s.gpr .r13)).writeW (off B (8 * 4)) (s.gpr .r14)).writeW (off B (8 * 5)) (s.gpr .r15)).writeW (off B (8 * VG.Impl.Ffdh.X86_64.Domain.sOut)) (s.gpr .rdi)).writeW (off B (8 * sDom)) (s.gpr .rdx)).writeW (off B (8 * sDomLen)) (s.gpr .rcx)).writeW (off B (8 * sK)) (s.gpr .r8)).writeW (off B (8 * sX)) (s.gpr .r9)).writeW (off B (8 * sXl)) (stackArg s 0)).writeW (off B (8 * sY)) (stackArg s 1))

private theorem entryMem_facts (s : State) (B : Addr) :
    let m := entryMem s B
    word m B (8 * 0) = s.gpr .rbx ∧
    word m B (8 * 1) = s.gpr .rbp ∧
    word m B (8 * 2) = s.gpr .r12 ∧
    word m B (8 * 3) = s.gpr .r13 ∧
    word m B (8 * 4) = s.gpr .r14 ∧
    word m B (8 * 5) = s.gpr .r15 ∧
    word m B (8 * VG.Impl.Ffdh.X86_64.Domain.sOut) = s.gpr .rdi ∧
    word m B (8 * sDom) = s.gpr .rdx ∧
    word m B (8 * sDomLen) = s.gpr .rcx ∧
    word m B (8 * sK) = s.gpr .r8 ∧
    word m B (8 * sX) = s.gpr .r9 ∧
    word m B (8 * sXl) = stackArg s 0 ∧
    word m B (8 * sY) = stackArg s 1 ∧ Outside B 0 (8 * 23) s.mem m := by
  intro m
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold m entryMem
  all_goals first
    | (repeat (first | refine word_skip ?_ (by decide) (by decide) (by decide) |
        exact word_writeW_self _ _ _ _)); done
    | (repeat (first | exact Outside.refl _ _ _ _ | refine Outside.store_hdr ?_ (by decide) (by decide) _))

theorem exEntry_ok {s : State} {B : Addr} (hB : stackArg s 3 = B)
    (hw : ∀ i < 23, InRegions s.wr (off B (8 * i)) 8)
    (ha : ∀ i < 5, InRegions (s.rd ++ s.wr) (stackArgAddr s i) 8) :
    WP isa (.block VG.Impl.Ffdh.X86_64.Domain.Exchange.entry) s fun t => t.gpr .rdi = B ∧
      (∀ i < 6, word t.mem B (8 * i) = s.gpr (saved.getD i .rax)) ∧
      Slots t.mem B [(VG.Impl.Ffdh.X86_64.Domain.sOut, s.gpr .rdi), (sDom, s.gpr .rdx), (sDomLen, s.gpr .rcx),
        (sK, s.gpr .r8), (sX, s.gpr .r9), (sXl, stackArg s 0), (sY, stackArg s 1)] ∧
      Outside B 0 (8 * 23) s.mem t.mem ∧ Keep [.rax, .r10, .r11, .rdi] s t := by
  have hB' : s.mem.readW (off (s.gpr .rsp) (8 * 4)) 64 = B := hB
  refine WP.mono (WP.keep [.rax, .r10, .r11, .rdi] (Q := fun t => t.gpr .rdi = B ∧ t.mem = entryMem s B)
    (by
      unfold VG.Impl.Ffdh.X86_64.Domain.Exchange.entry save
      simp only [saved, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append]
      dsimp only [VG.Impl.Rsa.X86_64.Crt.stk, stackArgAddr] at ha ⊢
      xrun [State.ea, ws, hdrOff, stackArg, stackArgAddr, hB',
          hw 0 (by decide),
          hw 1 (by decide),
          hw 2 (by decide),
          hw 3 (by decide),
          hw 4 (by decide),
          hw 5 (by decide),
          hw VG.Impl.Ffdh.X86_64.Domain.sOut (by decide),
          hw sDom (by decide),
          hw sDomLen (by decide),
          hw sK (by decide),
          hw sX (by decide),
          hw sXl (by decide),
          hw sY (by decide), ha 3 (by decide), ha 0 (by decide), ha 1 (by decide)]; rfl) rfl)
    fun t ⟨⟨hdi, hm⟩, k⟩ => ?_
  obtain ⟨h0, h1, h2, h3, h4, h5, hO, hD, hL, hK, hX, hXl, hY, ho⟩ := entryMem_facts s B
  rw [← hm] at h0 h1 h2 h3 h4 h5 hO hD hL hK hX hXl hY ho
  refine ⟨hdi, ?_, ?_, ho, k⟩
  · intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega_using [hi]) with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h0, h1, h2, h3, h4, h5]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hO, hD, hL, hK, hX, hXl, hY]

end VG.Proof.Ffdh.X86_64.Exchange

end

end

/-! # FFDH exchange on x86-64: entry and modulus validation -/

-- Formerly `VerifiedGarbage/Proof/Ffdh/X86_64/Exchange/Context.lean`, which only this module imported.
section

/-! # FFDH exchange on x86-64: memory and lengths -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Exchange

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64

structure ExCtx (s : State) : Prop where
  k1 : 64 ≤ (s.gpr .r8).toNat
  k2 : (s.gpr .r8).toNat ≤ 1024
  dl : (s.gpr .rcx).toNat = 2 * (s.gpr .r8).toNat ∨ (s.gpr .rcx).toNat = 3 * (s.gpr .r8).toNat
  ol : (s.gpr .rsi).toNat = (s.gpr .r8).toNat
  yl : (stackArg s 2).toNat = (s.gpr .r8).toNat
  xl1 : 1 ≤ (stackArg s 0).toNat
  xl2 : (stackArg s 0).toNat ≤ (s.gpr .r8).toNat
  hZ : 128 * (s.gpr .r8).toNat + 256 ≤ (stackArg s 4).toNat * 8
  hs : Scr s (stackArg s 3) ((stackArg s 4).toNat * 8)
  dom : Src s (stackArg s 3) ((stackArg s 4).toNat * 8) (s.gpr .rdx) (exDom s)
  x : Src s (stackArg s 3) ((stackArg s 4).toNat * 8) (s.gpr .r9) (exX s)
  y : Src s (stackArg s 3) ((stackArg s 4).toNat * 8) (stackArg s 1) (exY s)
  ha : ∀ i < 5, InRegions (s.rd ++ s.wr) (stackArgAddr s i) 8
  out : ∀ i < (s.gpr .r8).toNat, InRegions s.wr (s.gpr .rdi + BitVec.ofNat 64 i) 1
  sep : ∀ i < (s.gpr .r8).toNat, (stackArg s 4).toNat * 8 ≤
    ofs (stackArg s 3) (s.gpr .rdi + BitVec.ofNat 64 i)

theorem exCtx_of {s : State} (h : exPre s) : ExCtx s := by
  obtain ⟨hsp, hrd, hwr, _, _, _, dos, _, dds, dxs, dys, _, wO, wD, wX, wY, wS,
    _, _, _, _, _, _, ⟨hk1, hk2⟩, hdl, hol, hyl, hxl1, hxl2, hsl⟩ := h
  unfold Spec.Rsa.scratchWords at hsl
  refine ⟨hk1, hk2, hdl, hol, hyl, hxl1, hxl2, by omega_using [hsl], Scr.of_mem (by rw [hwr]; simp) wS,
    src_of_region (by rw [hrd]; simp) (by omega_using []) dds,
    src_of_region (by rw [hrd]; simp) (by omega_using []) dxs,
    src_of_region (by rw [hrd]; simp) (by omega_using []) dys, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨⟨stackArgAddr s 0, 40⟩, by rw [hrd]; simp, ?_⟩
    rw [show stackArgAddr s i = stackArgAddr s 0 + BitVec.ofNat 64 (8 * i) by
      simp only [stackArgAddr, Nat.zero_add, Nat.mul_one, Offset.add_add]
      congr 2
      omega_using []]
    exact Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])
  · intro i hi
    rw [hwr]
    exact ⟨⟨s.gpr .rdi, (s.gpr .rsi).toNat⟩, by simp, contains_byte _ (by omega_using [hol, hi]) (by omega_using [])⟩
  · intro i hi
    exact out_scr dos (contains_byte _ (by omega_using [hol, hi]) (by omega_using []))

end VG.Proof.Ffdh.X86_64.Exchange
end

end

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Exchange

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Ffdh.X86_64.Domain
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64

def exOf (s : State) : ExP :=
  ⟨stackArg s 3, (stackArg s 4).toNat * 8, (s.gpr .r8).toNat, (s.gpr .rcx).toNat, s.gpr .rdx,
    exDom s, s.gpr .rdi, s.gpr .r9, (stackArg s 0).toNat, stackArg s 1, exY s, s.gpr .rsp⟩

theorem entry_base {s : State} (c : ExCtx s) :
    WP isa (.block VG.Impl.Ffdh.X86_64.Domain.Exchange.entry) s fun t =>
      Base (exOf s) (exX s) t ∧ t.gpr .rdi = (exOf s).B ∧
      InScr (exOf s).B (exOf s).Z s.mem t.mem ∧
      (∀ i < 6, word t.mem (exOf s).B (8 * i) = s.gpr (saved.getD i .rax)) ∧
      Keep (.rdi :: mmRegs) s t := by
  have hZ := c.hZ
  have hk := c.k1
  refine WP.mono (exEntry_ok rfl (fun i hi => c.hs.st (by omega_using [hZ, hi])) c.ha)
    fun t ⟨hd, hs, hh, hf, k⟩ => ?_
  have hi : InScr (exOf s).B (exOf s).Z s.mem t.mem := InScr.of_outside hf (by dsimp only [exOf]; omega_using [hZ])
  refine ⟨⟨c.k1, c.k2, c.dl, bytesAt_length _ _ _, ?_, bytesAt_length _ _ _,
    c.xl1, c.xl2, c.hZ, c.hs.congr k.2.2, c.dom.congrK hi k, c.x.congrK hi k, c.y.congrK hi k,
    ?_, (fun i hi => by rw [k.2.2]; exact c.out i hi), c.sep⟩, hd, hi, hs, k.mono (by decide)⟩
  · change (Spec.Rsa.bytesAt s.mem (stackArg s 1) (stackArg s 2).toNat).length = (s.gpr .r8).toNat
    rw [bytesAt_length, c.yl]
  · change Slots t.mem (stackArg s 3) (exOf s).headers
    simp only [ExP.headers, exOf, ofNat_toNat64]
    intro e he
    apply hh e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem dom_base {p : ExP} {xb : List Byte} {s : State} (h : Base p xb s) (hdi : s.gpr .rdi = p.B) :
    WP isa (.block domHead) s fun t => Base p xb t ∧ t.zf = some p.mv ∧ t.gpr .rdi = p.B ∧
      InScr p.B p.Z s.mem t.mem ∧
      (∀ i < 6, word t.mem p.B (8 * i) = word s.mem p.B (8 * i)) ∧ Keep (.rdi :: mmRegs) s t := by
  have hZ := h.hZ
  have hk := h.k1
  refine WP.mono (domHead_ok h.scr hdi (by omega_using [hZ]) h.k1 h.k2
    (h.hdr (sDom, p.dp) (by simp [ExP.headers]))
    (h.hdr (sK, BitVec.ofNat 64 p.k) (by simp [ExP.headers])) (h.dom.take p.k) h.plen)
    fun t ⟨hz, _, _, hf, hd, k⟩ => ?_
  have hi : InScr p.B p.Z s.mem t.mem := InScr.of_frm hf (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> simp only <;> unfold sG sQ sFn at * <;> omega_using [hZ])
  have hh : ∀ i < 32, i ≠ sG → i ≠ sQ → word t.mem p.B (8 * i) = word s.mem p.B (8 * i) :=
    fun i hi hg hq => hf.word_eq (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl) <;> simp only <;> unfold sG sQ sFn at * <;> omega_arith) (by omega_using [hi])
  refine ⟨h.keep hi k ?_, hz, hd, hi, ?_, k.mono (by decide)⟩
  · intro e he
    simp only [ExP.headers, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hh _ (by dsimp only; decide) (by dsimp only; decide) (by dsimp only; decide)
  · intro i hi
    exact hh i (by omega_using [hi]) (by unfold sG sFn; omega_using [hi]) (by unfold sQ sFn; omega_using [hi])

end VG.Proof.Ffdh.X86_64.Exchange

end

/-! # FFDH exchange on x86-64: public stages for the timing proof -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Exchange

open VG VG.X86_64 VG.Impl.Bignum.X86_64 VG.Impl.Bignum.X86_64.Public
open VG.Impl.Ffdh.X86_64.Domain
open VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64

abbrev ExP.d (p : ExP) : DPub := ⟨p.B, p.Z, p.k, p.dp⟩
abbrev ExP.ws (p : ExP) : Ws := ⟨off p.B (inner p.w), slot p.w 8, p.w⟩
abbrev ExP.pw (p : ExP) : PowPub := ⟨⟨p.B, p.Z, inner p.w, p.w, p.w⟩, p.yp, p.k, p.xp, p.xl⟩

def CR (p : ExP) (s : State) : Prop := exPre s ∧ exOf s = p

def E1 (p : ExP) (s : State) : Prop := ∃ xb, Base p xb s ∧ s.gpr .rdi = p.B

def CE (p : ExP) (s : State) : Prop := E1 p s ∧ s.zf = some p.mv

def C1 (p : ExP) (s : State) : Prop := (∃ xb, Entered p xb s) ∧ p.mv = true

def C2 (p : ExP) (s : State) : Prop := ∃ xb, Ready p xb s

def C3 (p : ExP) (s : State) : Prop := ∃ xb, Value p xb s

def C4 (p : ExP) (s : State) : Prop := ∃ xb, Checked p xb s

private def loads : List Instr :=
  [.mov .rax (.mem (VG.Impl.Rsa.X86_64.Crt.stk 4)), .mov .r10 (.mem (VG.Impl.Rsa.X86_64.Crt.stk 1)),
    .mov .r11 (.mem (VG.Impl.Rsa.X86_64.Crt.stk 2))]

private def entryTail : List Instr := save .rax ++
  [.store (VG.Impl.Rsa.X86_64.Crt.ws .rax VG.Impl.Ffdh.X86_64.Domain.sOut) .rdi,
    .store (VG.Impl.Rsa.X86_64.Crt.ws .rax sDom) .rdx,
    .store (VG.Impl.Rsa.X86_64.Crt.ws .rax sDomLen) .rcx, .store (VG.Impl.Rsa.X86_64.Crt.ws .rax sK) .r8,
    .store (VG.Impl.Rsa.X86_64.Crt.ws .rax sX) .r9, .store (VG.Impl.Rsa.X86_64.Crt.ws .rax sXl) .r10,
    .store (VG.Impl.Rsa.X86_64.Crt.ws .rax sY) .r11, .mov .rdi (.reg .rax)]

private def EL (p : ExP) (s : State) : Prop := s.gpr .rax = p.B ∧ WP isa (.block entryTail) s (E1 p)

private theorem loads_ok (s : State) (c : ExCtx s) : WP isa (.block loads) s
    fun t => t.gpr .rax = stackArg s 3 := by
  have h3 : InRegions (s.rd ++ s.wr) (off (s.gpr .rsp) 32) 8 := c.ha 3 (by decide)
  have h0 : InRegions (s.rd ++ s.wr) (off (s.gpr .rsp) 8) 8 := c.ha 0 (by decide)
  have h1 : InRegions (s.rd ++ s.wr) (off (s.gpr .rsp) 16) 8 := c.ha 1 (by decide)
  unfold loads VG.Impl.Rsa.X86_64.Crt.stk
  xrun [State.ea, hdrOff, h3, h0, h1]
  rfl

theorem entry_ct : RelCT isa (Two CR) (.block VG.Impl.Ffdh.X86_64.Domain.Exchange.entry) (Two E1) := by
  change RelCT isa (Two CR) (.block (loads ++ entryTail)) (Two E1)
  refine RelCT.block_append (RelCT.seq (R := Two EL)
    (two_piece [.rsp] (pins_of (fun p _ => p.sp) fun p s h r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact congrArg ExP.sp h.2) (by taint_decide) ?_) ?_)
  · intro p s h
    have c := exCtx_of h.1
    have he : WP isa (.block VG.Impl.Ffdh.X86_64.Domain.Exchange.entry) s (E1 p) :=
      WP.mono (entry_base c) fun t ⟨hb, hd, _⟩ => by rw [h.2] at hb hd; exact ⟨exX s, hb, hd⟩
    change WP isa (.block (loads ++ entryTail)) s (E1 p) at he
    refine WP.and ?_ (WP.block_append_iff.mp he)
    exact WP.mono (loads_ok s c) fun t hh => by rw [← h.2]; exact hh
  exact two_piece [.rax] (pins_of (fun p _ => p.B) fun _ _ h _ hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact h.1) (by taint_decide) fun _ _ h => h.2

theorem e1_dhp (p : ExP) (s : State) (h : E1 p s) : DHP p.d s := by
  obtain ⟨xb, hb, hd⟩ := h
  have := hb.hZ
  exact ⟨hb.scr, hd, by change 256 ≤ p.Z; omega_using [this], hb.hdr (sDom, p.dp) (by simp [ExP.headers]),
    hb.hdr (sK, BitVec.ofNat 64 p.k) (by simp [ExP.headers])⟩

theorem e1_ce (p : ExP) (s : State) (h : E1 p s) : WP isa (.block domHead) s (CE p) := by
  obtain ⟨xb, hb, hd⟩ := h
  exact WP.mono (dom_base hb hd) fun t ⟨hb', hz, hd', _⟩ => ⟨⟨xb, hb', hd'⟩, hz⟩

theorem ce_eval {p : ExP} {s : State} (h : CE p s) : isa.eval .ne s = some (!p.mv) := by
  simp [eval, h.2]

theorem ce_valid {p : ExP} {s : State} (h : CE p s) (he : isa.eval .ne s = some false) : p.mv = true := by
  rw [ce_eval h] at he
  simpa using he

theorem ce_setup (p : ExP) (s : State) (h : CE p s ∧ isa.eval .ne s = some false) : SetupP p.d s := by
  obtain ⟨⟨xb, hb, hd⟩, _⟩ := h.1
  obtain ⟨hodd, _⟩ := valid_facts (ce_valid h.1 h.2) hb.k1
  exact ⟨p.pb, hb.scr, hd, hb.k1, hb.k2, hb.hZ,
    hb.hdr (sDom, p.dp) (by simp [ExP.headers]), hb.hdr (sK, BitVec.ofNat 64 p.k) (by simp [ExP.headers]),
    hb.dom.take p.k, hb.plen, hodd⟩

theorem ce_c1 (p : ExP) (s : State) (h : CE p s ∧ isa.eval .ne s = some false) :
    WP isa (seqs (([.block VG.Impl.Rsa.X86_64.head] : List (Prog isa)) ++ pSetup)) s (C1 p) := by
  obtain ⟨⟨xb, hb, hd⟩, _⟩ := h.1
  have hm := ce_valid h.1 h.2
  exact WP.mono (setup_entered hb hd hm) fun t ⟨hh, _⟩ => ⟨⟨xb, hh⟩, hm⟩

theorem c2_ps0 (p : ExP) (s : State) (h : C2 p s) : PS0 sY sK sX sXl p.pw s := by
  obtain ⟨xb, mi, hb, hc⟩ := h
  have hk := hb.k1
  have hk' := hb.k2
  simpa only [ExP.pw, hb.ylen, hb.xlen] using ps0_of hc
    (bp := sY) (bl := sK) (ep := sX) (el := sXl) (pb := p.yp) (pe := p.xp) (bb := p.yb) (eb := xb) (by decide) (by decide) (by decide) (by decide)
    (hb.hdr (sY, p.yp) (by simp [ExP.headers]))
    (by rw [hb.ylen]; exact hb.hdr (sK, BitVec.ofNat 64 p.k) (by simp [ExP.headers])) hb.y
    (by rw [hb.ylen]; omega_using [hk]) (by rw [hb.ylen])
    (hb.hdr (sX, p.xp) (by simp [ExP.headers]))
    (by rw [hb.xlen]; exact hb.hdr (sXl, BitVec.ofNat 64 p.xl) (by simp [ExP.headers]))
    hb.x (by rw [hb.xlen]; exact hb.xl1) (by rw [hb.xlen]; exact hb.xl2.trans hk')

theorem c2_c3 (M : Mont) (E : CrtExpL M) (p : ExP) (s : State) (h : C2 p s) :
    WP isa (seqs (pow M.mm E.code sY sK sX sXl)) s (C3 p) := by
  obtain ⟨xb, hh⟩ := h
  exact WP.mono (ready_value M E hh) fun _ ⟨hv, _⟩ => ⟨xb, hv⟩

theorem c3_good (p : ExP) (s : State) (h : C3 p s) : GoodW1 p.ws s := by
  obtain ⟨xb, ⟨mi, hb, hc⟩, _⟩ := h
  have hw := hc.w2
  have hw' := hc.w28
  exact ⟨⟨mi, hc.sub.good, Nat.le_refl _⟩, by change 1 ≤ p.w; omega_using [hw], by change p.w < 2 ^ 31; omega_using [hw']⟩

theorem c3_c4 (p : ExP) (s : State) (h : C3 p s) : WP isa (seqs (range aY)) s (C4 p) := by
  obtain ⟨xb, hh⟩ := h
  exact WP.mono (value_checked hh) fun _ ⟨hv, _⟩ => ⟨xb, hv⟩

end VG.Proof.Ffdh.X86_64.Exchange
