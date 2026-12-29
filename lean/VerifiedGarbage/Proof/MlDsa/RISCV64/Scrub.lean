module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Impl.MlDsa.RISCV64.Fn
public import VerifiedGarbage.Impl.MlDsa.RISCV64.PkTr
public import VerifiedGarbage.Proof.Framework.RISCV64.Scrub
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
public import VerifiedGarbage.Proof.Framework.Registration
public import VerifiedGarbage.Proof.MlDsa.RISCV64.KeyGen.Inst
public import VerifiedGarbage.Proof.MlDsa.RISCV64.KeyGen.Piece
public import VerifiedGarbage.Proof.MlDsa.RISCV64.KeyGen.StepsCT
public import VerifiedGarbage.Proof.MlDsa.RISCV64.Message.Verified
public import VerifiedGarbage.Proof.MlDsa.RISCV64.PreparedKey.Inst
public import VerifiedGarbage.Proof.MlKem.RISCV64.TopSave
public import VerifiedGarbage.Spec.MlDsa.CachedVerify
public import VerifiedGarbage.Spec.MlDsa.Contract
public import VerifiedGarbage.Spec.MlDsa.Deterministic
public import VerifiedGarbage.Impl.MlDsa.RISCV64.Deterministic
public import VerifiedGarbage.Proof.MlDsa.Deterministic
public import VerifiedGarbage.Spec.MlDsa.PkTr
public import VerifiedGarbage.Spec.MlDsa.MatrixKey
import VerifiedGarbage.Proof.Sha3.RISCV64.Lit
import VerifiedGarbage.Proof.Framework.PublicOut
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.MlDsa.RISCV64.Deterministic
import VerifiedGarbage.Proof.Framework.RISCV64.CallRa
import VerifiedGarbage.Proof.MlDsa.MessageLocal
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RISCV64.MRun
import VerifiedGarbage.Proof.Framework.RISCV64.Taint
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.MlDsa.Verify.Bounds
import VerifiedGarbage.Proof.MlKem.KPke
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.RISCV64.SampleCT
import VerifiedGarbage.Proof.Framework.RISCV64.FramedScrub
import VerifiedGarbage.Proof.Framework.LitHidden
import VerifiedGarbage.Proof.Framework.RISCV64.CallWipe
import VerifiedGarbage.Proof.Zeroize.RISCV64
public import VerifiedGarbage.Proof.MlDsa.Sign.Wiped
meta import VerifiedGarbage.Impl.MlDsa.RISCV64.PkTr
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.RISCV64.MRun
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.MlDsa.RISCV64.KeyGen.Piece
meta import VerifiedGarbage.Proof.MlDsa.RISCV64.KeyGen.StepsCT
meta import VerifiedGarbage.Proof.MlKem.KPke
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.MlKem.RISCV64.SampleCT
meta import VerifiedGarbage.Proof.MlKem.RISCV64.TopSave
meta import VerifiedGarbage.Spec.MlDsa.PkTr

/-!
# ML-DSA on RISC-V: `vg_mldsa*_pk_tr`

Untrusted: everything here is checked by Lean. The function
(`Impl/MlDsa/RISCV64/PkTr.lean`) in the setting of key generation's top-level
proof (`Proof/MlDsa/RISCV64/KeyGen/`): five buffers (`lay`: `scratch`, the
1168 bytes of stack the sponge uses, `pk` twice, as key generation's
read-only argument and as the buffer of `s9`, and `tr`), of which `scratch`,
the stack and `tr` are written (`Wb`); what holds throughout (`KC`: the
layout, our caller's registers saved in `scratch`, and the bytes of `pk`);
the prologue (`pro_piece`), the sponge (`hash_piece`, from `hashS`), and the
return (`epi_piece`, from `topEnd_ok`). It meets
`pkTrContract p RISCV64.abi 1168` (`pkTr_verified`), and leaks nothing.
-/

@[expose] public section

namespace VG.Proof.MlDsa.RISCV64.PkTr

open VG VG.RISCV64 VG.Proof.MlKem.RISCV64
open VG.Proof.MlDsa.RISCV64.KeyGen (Site OkW disjW disjW' hashS hashS_tr pieceS hashLay hashLay_ptr ix ix_ne1 Two
  taint31 Piece rel_of relStart)
open VG.Impl.MlDsa.RISCV64.PkTr
open VG.Impl.MlKem.RISCV64 (topEnd topSave)
open VG.Impl.Sha3.RISCV64.Stream (mov)
open VG.Spec.MlDsa (Params pkTrScratchWords mlDsa44 mlDsa65 mlDsa87)
open VG.Spec.Sha3 (bytesAt)

/-- The `l` bytes at `a`. -/
abbrev reg (a : Addr) (l : Nat) : Region := ⟨a, l⟩

/-- The size of `scratch`, in bytes. -/
abbrev scrLen (_ : Params) : Nat := pkTrScratchWords * 8

section
variable (σ : State)
abbrev pPk : Addr := σ.gpr .a0
abbrev pTr : Addr := σ.gpr .a1
abbrev pScr : Addr := σ.gpr .a2
end

/-- The precondition of `pkTrContract` with 1168 bytes of stack. -/
structure Pre (p : Params) (σ : State) : Prop where
  al : σ.sp.toNat % 16 = 0
  stk : 1168 ≤ σ.sp.toNat
  rd : σ.rd = [reg (pPk σ) p.pkLen]
  wr : σ.wr = [reg (pTr σ) 64, reg (pScr σ) (scrLen p)]
  d_pt : (reg (pPk σ) p.pkLen).Disjoint (reg (pTr σ) 64)
  d_pc : (reg (pPk σ) p.pkLen).Disjoint (reg (pScr σ) (scrLen p))
  d_tc : (reg (pTr σ) 64).Disjoint (reg (pScr σ) (scrLen p))
  b_p : (below σ.sp 1168).Disjoint (reg (pPk σ) p.pkLen)
  b_t : (below σ.sp 1168).Disjoint (reg (pTr σ) 64)
  b_c : (below σ.sp 1168).Disjoint (reg (pScr σ) (scrLen p))
  f_p : (pPk σ).toNat + p.pkLen ≤ 2 ^ 64
  f_t : (pTr σ).toNat + 64 ≤ 2 ^ 64
  f_c : (pScr σ).toNat + scrLen p ≤ 2 ^ 64
  al_c : (pScr σ).toNat % 8 = 0

theorem pre_of {p : Params} {σ : State} (h : (Spec.MlDsa.pkTrContract p RISCV64.abi 1168).pre σ) : Pre p σ := by
  sig_pre [Spec.MlDsa.pkTrContract, Spec.MlDsa.pkTrSig, RISCV64.abi, RISCV64.argRegs] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- The public data of `pkTrContract`: the stack pointer and the pointers. -/
def Pub (σ₁ σ₂ : State) : Prop :=
  σ₁.sp = σ₂.sp ∧ pPk σ₁ = pPk σ₂ ∧ pTr σ₁ = pTr σ₂ ∧ pScr σ₁ = pScr σ₂

/-! ## The buffers -/

/-- The sizes of the buffers. -/
def sizes (p : Params) : List Nat := [scrLen p, 1168, p.pkLen, p.pkLen, 64]

/-- `scratch` (0), the stack (1), `pk` (2 and 3) and `tr` (4). -/
def lay (p : Params) (σ : State) : Lay :=
  ⟨fun i => [pScr σ, σ.sp - BitVec.ofNat 64 1168, pPk σ, pPk σ, pTr σ].getD i 0, sizes p⟩

theorem lay_sizes (p : Params) (σ : State) : (lay p σ).sizes = sizes p := rfl

/-- The buffers written: `scratch`, the stack and `tr`. -/
abbrev Wb : List Nat := [0, 1, 4]

theorem lay_pub {p : Params} {σ₁ σ₂ : State} (h : Pub σ₁ σ₂) : lay p σ₁ = lay p σ₂ := by
  obtain ⟨e0, e1, e2, e3⟩ := h
  simp only [lay, pPk, pTr, pScr] at *
  rw [e0, e1, e2, e3]

/-- What the proof uses of a parameter set: facts about the sizes, decided. -/
structure Chk (p : Params) : Prop where
  scr : 1408 ≤ scrLen p ∧ scrLen p < 2 ^ 31
  pk : 1024 < p.pkLen ∧ p.pkLen - 1024 < 2048 ∧ p.pkLen < 32768
  sav_pk : sepB (sizes p) (3, 0, p.pkLen) (0, 1288, 80) = true
  p1 : sepAll ([scrLen p, 1168, 0, p.pkLen, 64]) (3, 0, 1024) kRegs = true
  p2 : sepAll ([scrLen p, 1168, 0, p.pkLen, 64]) (3, 1024, p.pkLen - 1024) kRegs = true
  q : sepAll ([scrLen p, 1168, 0, p.pkLen, 64]) (4, 0, 64) kRegs = true
  w_sav : sepAll (sizes p) (0, 1288, 80) [(0, 0, 200), (1, 0, 1168), (4, 0, 64)] = true
  w_pk : sepAll (sizes p) (3, 0, p.pkLen) [(0, 0, 200), (1, 0, 1168), (4, 0, 64)] = true

theorem chk {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) : Chk p := by
  rcases hp with rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem lay_ok {p : Params} {σ : State} (hp : Pre p σ) : OkW (lay p σ) Wb := by
  have es : (⟨σ.sp - BitVec.ofNat 64 1168, 1168⟩ : Region) = below σ.sp 1168 := rfl
  refine ⟨fun i hi => ?_, fun i hi j hj hij hw => ?_⟩
  · simp only [lay, sizes, List.length_cons, List.length_nil] at hi
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · exact hp.f_c
    · show (σ.sp - BitVec.ofNat 64 1168).toNat + 1168 ≤ 2 ^ 64
      have := hp.stk; have := σ.sp.isLt; bv_omega
    · exact hp.f_p
    · exact hp.f_p
    · exact hp.f_t
  · simp only [lay, sizes, List.length_cons, List.length_nil] at hi hj
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Lay.buf, lay, sizes, Lay.size, List.getD_cons_zero, List.getD_cons_succ] <;>
    first
      | exact absurd rfl hij
      | (exfalso; simp [Wb] at hw; done)
      | (rw [es]; exact hp.b_c.symm) | (rw [es]; exact hp.b_c) | (rw [es]; exact hp.b_p)
      | (rw [es]; exact hp.b_p.symm) | (rw [es]; exact hp.b_t) | (rw [es]; exact hp.b_t.symm)
      | exact hp.d_pt | exact hp.d_pt.symm | exact hp.d_pc | exact hp.d_pc.symm
      | exact hp.d_tc | exact hp.d_tc.symm

/-! ## What holds throughout -/

/-- What holds throughout, from the entry state `σ`. -/
structure KC (p : Params) (σ s : State) : Prop where
  site : Site (lay p σ) Wb 1168 s
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  sp : s.sp = σ.sp
  pres : ∀ r ∈ preserved, r ∉ savedTop → s.gpr r = σ.gpr r
  sav : TopSaved s.mem (pScr σ) σ
  pk : bytesAt s.mem ((lay p σ).A 3 0) p.pkLen = bytesAt σ.mem (pPk σ) p.pkLen

theorem saveR_lay (p : Params) (σ : State) : saveR (pScr σ) = (lay p σ).R 0 1288 80 := rfl

theorem pk_A (p : Params) (σ : State) : (lay p σ).A 3 0 = pPk σ := by
  simp only [Lay.A, BitVec.add_zero]; rfl

/-! ## The prologue -/

theorem pro_ok {p : Params} (hC : Chk p) {σ : State} (hp : Pre p σ) :
    WP isa (.block pro) σ (KC p σ) := by
  have hL := lay_ok hp
  have fc := hp.f_c
  obtain ⟨hs1, -⟩ := hC.scr
  have w0 : (lay p σ).buf 0 ∈ σ.wr := by
    rw [show (lay p σ).buf 0 = reg (pScr σ) (scrLen p) from rfl, hp.wr]
    exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have wS : ∀ {o n : Nat}, o + n ≤ 1408 → InRegions σ.wr (pScr σ + BitVec.ofNat 64 o) n := fun {o n} h =>
    Lay.covers (L := lay p σ) (o := o) (l := n) w0 (by show o + n ≤ scrLen p; omega_arith) _ _
      ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩
  rw [pro, WP.block_append_iff]
  refine WP.mono (topSave_ok rfl hp.al_c fun o _ h₂ => wS (by omega_arith))
    fun s₁ ⟨sav, fr, g₁, rd₁, wr₁, sp₁⟩ => ?_
  have g3 : s₁.gpr .a0 = pPk σ := by rw [g₁]
  have g4 : s₁.gpr .a1 = pTr σ := by rw [g₁]
  have g6 : s₁.gpr .a2 = pScr σ := by rw [g₁]
  have hmv : WP isa (.block [mov .s10 .a0, mov .s9 .a0, mov .s8 .a1, mov .s11 .a2]) s₁ fun s =>
      s.gpr .s10 = pPk σ ∧ s.gpr .s9 = pPk σ ∧ s.gpr .s8 = pTr σ ∧ s.gpr .s11 = pScr σ ∧
      (∀ r ∈ preserved, r ∉ savedTop → s.gpr r = s₁.gpr r) ∧
      s.mem = s₁.mem ∧ s.rd = s₁.rd ∧ s.wr = s₁.wr ∧ s.sp = s₁.sp := by
    mrun [mov, g3, g4, g6]
    intro r _ hs
    simp only [savedTop, List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
    obtain ⟨-, -, -, -, -, a8, a9, a10, a11⟩ := hs
    simp only [a8, a9, a10, a11, ite_false]
  refine WP.mono hmv fun s ⟨g30, g29, g28, g31, cs, m, rd, wr, sp⟩ => ⟨⟨hL, rfl, by decide, by decide,
    by show 1408 ≤ scrLen p; omega_arith, rfl, by rw [sp, sp₁]; rfl, Nat.le_refl _, by rw [sp, sp₁]; exact hp.stk,
    by rw [sp, sp₁]; exact hp.al, hp.al_c, g31, g30, g29, g28,
    fun i hi hi1 => ?_, fun i hi hi1 => ?_⟩, rd.trans rd₁, wr.trans wr₁, sp.trans sp₁,
    fun r hr hs => (cs r hr hs).trans (by rw [g₁]), by rw [m]; exact sav, ?_⟩
  · show _ ∈ s.wr
    rw [wr, wr₁, hp.wr]
    simp only [Wb, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · simp [Lay.buf, lay, sizes]
    · exact absurd rfl hi1
    · simp [Lay.buf, lay, sizes]
  · show _ ∈ s.rd ++ s.wr
    rw [rd, rd₁, wr, wr₁, hp.rd, hp.wr]
    rcases (by omega_arith : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl <;>
      simp [Lay.buf, lay, sizes]
  · rw [m, pk_A]
    rw [← pk_A p σ]
    exact Proof.MlKem.bytesAt_frame fr (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      rw [saveR_lay p σ]
      exact disjW' (i := 3) (o := 0) (l := p.pkLen) (j := 0) (o' := 1288) (l' := 80) hL
        (by rw [lay_sizes]; exact hC.sav_pk) (.inr (.inl (by decide))))
      (by obtain ⟨-, -, h⟩ := hC.pk; omega_using [h])

theorem pro_piece {p : Params} (hC : Chk p) :
    Piece (Pre p) Pub (fun σ s => s = σ) (KC p) (.block pro) :=
  ⟨fun σ s hp hs => by subst hs; exact pro_ok hC hp,
    Sample.taint_block [.a0, .a1, .a2] (fun x y ⟨σ₁, σ₂, _, _, pub, h₁, h₂⟩ => by
      subst h₁ h₂; exact pub.1)
      (fun x y ⟨σ₁, σ₂, _, _, pub, h₁, h₂⟩ r hr => by
      subst h₁ h₂
      obtain ⟨-, e0, e1, e2⟩ := pub
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [e0, e1, e2]) (by taint_decide)⟩

/-! ## `tr = H(pk, 64)` -/

/-- The sponge reads the buffers but `pk`'s first copy. -/
def K (i : Nat) : Bool := i != 2

theorem hK : ∀ i < 5, ∀ j < 5, i ≠ j → 2 ≤ i → 2 ≤ j → K i = true → K j = true → i ∈ Wb ∨ j ∈ Wb :=
  fun i _ j _ hij _ _ hi hj => by
    simp only [K, bne_iff_ne, ne_eq] at hi hj
    simp only [Wb, List.mem_cons, List.not_mem_nil, or_false]; omega_arith

theorem hashLay_sizes (p : Params) (σ s : State) :
    (hashLay (lay p σ) s K).sizes = [scrLen p, 1168, 0, p.pkLen, 64] := rfl

theorem trPieces {p : Params} (hC : Chk p) {σ s : State} (hs : Site (lay p σ) Wb 1168 s) :
    (∀ pc ∈ ([⟨.s9, 0, 1024⟩, ⟨.s9, 1024, p.pkLen - 1024⟩] : List Impl.MlKem.RISCV64.Piece),
      PieceOk (hashLay (lay p σ) s K) ix s false pc) ∧
    PieceOk (hashLay (lay p σ) s K) ix s true (⟨.s8, 0, 64⟩ : Impl.MlKem.RISCV64.Piece) := by
  obtain ⟨h1, h2, h3⟩ := hC.pk
  refine ⟨fun pc hpc => ?_, pieceS hs rfl (by decide) (by decide) (by decide)
    (by rw [hashLay_sizes]; exact hC.q) (.inr rfl) fun _ => by decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with rfl | rfl
  · exact pieceS hs rfl (show (0 : Nat) < 32768 by decide) (by decide) (by decide)
      (by rw [hashLay_sizes]; exact hC.p1) (.inr rfl) fun h => absurd h (by decide)
  · exact pieceS hs rfl (show (1024 : Nat) < 32768 by decide) h2 (by dsimp only; omega_using [h1])
      (by rw [hashLay_sizes]; exact hC.p2) (.inr rfl) fun h => absurd h (by decide)

/-- After the sponge: `tr = H(pk, 64)`. -/
def KFin (p : Params) (σ s : State) : Prop :=
  KC p σ s ∧ bytesAt s.mem ((lay p σ).A 4 0) 64 = Spec.MlDsa.H (bytesAt σ.mem (pPk σ) p.pkLen) 64

theorem shake31 : BitVec.ofNat 8 31 = Spec.Sha3.shakeSuffix := by decide

theorem trHash_ok {p : Params} (hC : Chk p) {σ s : State} (h : KC p σ s) :
    WP isa (trHash p) s (KFin p σ) := by
  have hs := h.site
  have hL := hs.ok
  obtain ⟨hin, hq⟩ := trPieces hC hs
  unfold trHash
  refine WP.mono (hashS hs hK (rate := 136) (sfx := 0x1f) (by decide) (by decide) (by simp) hin hq)
    fun s' ⟨k', o'⟩ => ⟨?_, ?_⟩
  · have hd : ∀ {i o l : Nat}, sepAll (sizes p) (i, o, l) [(0, 0, 200), (1, 0, 1168), (4, 0, 64)] = true →
        ∀ r ∈ (lay p σ).RL [(0, 0, 200), (1, 0, 1168), (4, 0, 64)], ((lay p σ).R i o l).Disjoint r :=
      fun {i o l} hc r hr => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
        refine disjW hL (List.all_eq_true.mp hc w hw) (.inr ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> decide
    refine ⟨hs.kept k', k'.rd.trans h.rd, k'.wr.trans h.wr, k'.sp.trans h.sp,
      fun r hr hs' => (k'.cs r hr).trans (h.pres r hr hs'),
      h.sav.keep k'.frame (by rw [saveR_lay p σ]; exact hd hC.w_sav), ?_⟩
    rw [Proof.MlKem.bytesAt_frame k'.frame (hd hC.w_pk) (by obtain ⟨-, -, h⟩ := hC.pk; omega_using [h])]; exact h.pk
  · have o₃ : bytesAt s'.mem ((lay p σ).A 4 0) 64 = _ := o'
    rw [o₃]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, Lay.pb,
      hashLay_ptr _ _ _ (ix_ne1 _)]
    obtain ⟨h1024', -, -⟩ := hC.pk
    have h1024 : 1024 ≤ p.pkLen := Nat.le_of_lt h1024'
    have e' : bytesAt s.mem ((lay p σ).ptr (ix Reg.s9) + BitVec.ofNat 64 0) 1024 ++
        bytesAt s.mem ((lay p σ).ptr (ix Reg.s9) + BitVec.ofNat 64 1024) (p.pkLen - 1024) =
        bytesAt σ.mem (pPk σ) p.pkLen := by
      rw [← h.pk, show (lay p σ).ptr (ix Reg.s9) + BitVec.ofNat 64 1024 =
        (lay p σ).ptr (ix Reg.s9) + BitVec.ofNat 64 0 + BitVec.ofNat 64 1024 by rw [BitVec.add_zero],
        ← Proof.MlKem.bytesAt_add, Nat.add_sub_cancel' h1024]
      rfl
    rw [e', shake31]
    exact (Proof.MlKem.shake256_eq _ _).symm

theorem two_of {p : Params} {σ₁ σ₂ x y : State} (pub : Pub σ₁ σ₂) (h₁ : KC p σ₁ x) (h₂ : KC p σ₂ y) :
    ∃ σ, Two (lay p σ) Wb 1168 x y :=
  ⟨σ₁, h₁.site, lay_pub pub ▸ h₂.site, by rw [h₁.sp, h₂.sp, pub.1]⟩

theorem hash_piece {p : Params} (hC : Chk p) : Piece (Pre p) Pub (KC p) (KFin p) (trHash p) :=
  ⟨fun _ _ _ h => trHash_ok hC h,
    rel_of (RelCT.exists_ fun σ => hashS_tr hK (rate := 136) (sfx := 0x1f) (by decide) (by decide) (by simp)
      (fun s hs => (trPieces hC hs).1) (fun s hs => (trPieces hC hs).2) fun _ _ h => h)
      fun _ _ _ _ _ _ pub h₁ h₂ => two_of pub h₁ h₂⟩

/-! ## The return -/

theorem epi_ok {p : Params} (hC : Chk p) {σ s : State} (h : KFin p σ s) :
    WP isa (.block topEnd) s fun s' =>
      RISCV64.target.abiPreserved σ s' ∧ (Spec.MlDsa.pkTrContract p RISCV64.abi 1168).post σ s' := by
  obtain ⟨h, htr⟩ := h
  have hs := h.site
  obtain ⟨hscr, -⟩ := hC.scr
  have hin : ∀ o, 1288 ≤ o → o + 8 ≤ 1368 → InRegions (s.rd ++ s.wr) (pScr σ + BitVec.ofNat 64 o) 8 :=
    fun o h₁ h₂ => mem_rd_wr' (Lay.covers (L := lay p σ) (o := o) (l := 8) (hs.cw 0 (by decide) (by decide))
      (by show o + 8 ≤ scrLen p; omega_arith) _ _ ⟨_, List.mem_singleton_self _, Region.contains_self _ _⟩)
  refine WP.mono (topEnd_ok hs.s11 hs.al0 h.sav hin h.pres)
    fun s' ⟨pr, lr, _, m', sp', _, _⟩ => ⟨⟨pr, sp'.trans h.sp, lr⟩, ?_⟩
  sig_post [Spec.MlDsa.pkTrContract, Spec.MlDsa.pkTrSig, RISCV64.abi, RISCV64.argRegs]
  have e4 : σ.gpr .a1 = (lay p σ).A 4 0 := by simp only [Lay.A, BitVec.add_zero]; rfl
  rw [m', e4, htr]
  rfl

theorem epi_tr (p : Params) (σ : State) : RelCT isa (Two (lay p σ) Wb 1168) (.block topEnd) fun _ _ => True :=
  taint31 (fun _ _ h => h) (by taint_decide)

theorem epi_piece {p : Params} (hC : Chk p) :
    Piece (Pre p) Pub (KFin p)
      (fun σ s => RISCV64.target.abiPreserved σ s ∧ (Spec.MlDsa.pkTrContract p RISCV64.abi 1168).post σ s)
      (.block topEnd) :=
  ⟨fun _ _ _ h => epi_ok hC h, rel_of (RelCT.exists_ (epi_tr p))
    fun _ _ _ _ _ _ pub h₁ h₂ => two_of pub h₁.1 h₂.1⟩

/-! ## The function -/

theorem pkTr_piece {p : Params} (hC : Chk p) :
    Piece (Pre p) Pub (fun σ s => s = σ)
      (fun σ s => RISCV64.target.abiPreserved σ s ∧ (Spec.MlDsa.pkTrContract p RISCV64.abi 1168).post σ s)
      (pkTr p) :=
  (pro_piece hC).seq ((hash_piece hC).seq (epi_piece hC))

/-- A state satisfying `pkTrContract`'s precondition. -/
def pkTrSat (p : Params) : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 0x2000 | .a2 => 0x10000 | _ => 0
  sp := 0x80000
  mem _ := 0
  rd := [⟨0x1000, p.pkLen⟩]
  wr := [⟨0x2000, 64⟩, ⟨0x10000, scrLen p⟩]

theorem pkTr_verified (p : Params) (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87)
    (hsat : (Spec.MlDsa.pkTrContract p RISCV64.abi 1168).pre (pkTrSat p)) :
    Verified RISCV64.target (pkTr p) (Spec.MlDsa.pkTrContract p RISCV64.abi 1168) := by
  have hk := pkTr_piece (chk hp)
  refine ⟨fun s hs => hk.ok s s (pre_of hs) rfl, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂ => ?_,
    ⟨pkTrSat p, hsat⟩⟩
  sig_pub [Spec.MlDsa.pkTrContract, Spec.MlDsa.pkTrSig, RISCV64.abi, RISCV64.argRegs] at hpub
  exact relStart hk.tr s₁ s₂ t₁ t₂ s₁' s₂' (pre_of h₁) (pre_of h₂) hpub e₁ e₂

theorem pkTr44_verified :
    Verified RISCV64.target (pkTr mlDsa44) (Spec.MlDsa.pkTrContract mlDsa44 RISCV64.abi 1168) :=
  pkTr_verified _ (.inl rfl) (by
    sig_sat_check [Spec.MlDsa.pkTrContract, Spec.MlDsa.pkTrSig, RISCV64.abi, RISCV64.argRegs, pkTrSat])

theorem pkTr65_verified :
    Verified RISCV64.target (pkTr mlDsa65) (Spec.MlDsa.pkTrContract mlDsa65 RISCV64.abi 1168) :=
  pkTr_verified _ (.inr (.inl rfl)) (by
    sig_sat_check [Spec.MlDsa.pkTrContract, Spec.MlDsa.pkTrSig, RISCV64.abi, RISCV64.argRegs, pkTrSat])

theorem pkTr87_verified :
    Verified RISCV64.target (pkTr mlDsa87) (Spec.MlDsa.pkTrContract mlDsa87 RISCV64.abi 1168) :=
  pkTr_verified _ (.inr (.inr rfl)) (by
    sig_sat_check [Spec.MlDsa.pkTrContract, Spec.MlDsa.pkTrSig, RISCV64.abi, RISCV64.argRegs, pkTrSat])

end VG.Proof.MlDsa.RISCV64.PkTr

end

/-!
# ML-DSA on RISC-V, `sign_message` and `verify_message_cached`, with this library's functions on `μ`

`vg_mldsa*_sign_message` and `vg_mldsa*_verify_message_cached` calling the
code of the RISCV64 `vg_mldsa*_sign` and `vg_mldsa*_verify`
(`PreparedKey/Inst.lean`), without the clearing their registrations add
(`Scrub.lean`), as the internal `vg_mldsa*_sign_core`, … (an `_core` suffix
to each name, and so for the matrix keys'), verified with 1168
and 1184 bytes of stack, whose frames use no more (`sign44Fn`, …): so the
functions on messages are verified with as many (`signMessage44_verified`,
`verifyMessageCached44_verified`, …).
-/

@[expose] public section

namespace VG.Proof.MlDsa.RISCV64.Message

open VG VG.RISCV64
open VG.Proof.MlDsa.RISCV64.KeyGen (Callee)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

theorem sign44Fn : Callee Impl.MlDsa.RISCV64.Sign.sign44 (fun stk => signContract mlDsa44 RISCV64.abi stk) 1168 :=
  ⟨⟨1168, Nat.le_refl _, PreparedKey.sign44_verified⟩, by decide +kernel⟩

theorem verify44Fn :
    Callee Impl.MlDsa.RISCV64.Verify.verify44 (fun stk => verifyContract mlDsa44 RISCV64.abi stk) 1184 :=
  ⟨⟨1184, Nat.le_refl _, PreparedKey.verify44_verified⟩, by decide +kernel⟩

theorem signMessage44_sat : (signMessageContract mlDsa44 RISCV64.abi 1168).pre (msSat mlDsa44) := by
  sig_sat_check [signMessageContract, signMessageSig, RISCV64.abi, RISCV64.argRegs, msSat]

theorem signMessage44_verified :
    Verified RISCV64.target
      (Impl.MlDsa.RISCV64.Message.signMessage (sign44Api.name ++ "_core") Impl.MlDsa.RISCV64.Sign.sign44 mlDsa44)
      (signMessageContract mlDsa44 RISCV64.abi 1168) :=
  signMessage_verified (.inl rfl) (q := .encoded) (by decide) sign44Fn _ ⟨_, signMessage44_sat⟩

/-- `tr` of `mvcSat` is `H` of its key by `mvcMem_tr`; the rest by evaluation. -/
theorem verifyMessageCached44_sat :
    (verifyMessageCachedContract mlDsa44 RISCV64.abi 1184).pre (mvcSat mlDsa44) := by
  sig_pre [verifyMessageCachedContract, verifyMessageCachedSig, RISCV64.abi, RISCV64.argRegs, mvcSat]
  sig_and_intros
  all_goals first
    | exact mvcMem_tr (by decide)
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

/-- The same state, with the frame record's 16 more bytes of stack. -/
theorem verifyMessageCached44_sat1200 :
    (verifyMessageCachedContract mlDsa44 RISCV64.abi 1200).pre (mvcSat mlDsa44) := by
  sig_pre [verifyMessageCachedContract, verifyMessageCachedSig, RISCV64.abi, RISCV64.argRegs, mvcSat]
  sig_and_intros
  all_goals first
    | exact mvcMem_tr (by decide)
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

theorem verifyMessageCached44_verified :
    Verified RISCV64.target
      (Impl.MlDsa.RISCV64.Message.verifyMessageCached (verify44Api.name ++ "_core") Impl.MlDsa.RISCV64.Verify.verify44 mlDsa44)
      (verifyMessageCachedContract mlDsa44 RISCV64.abi 1184) :=
  verifyMessageCached_verified (.inl rfl) (q := .encoded) (by decide) verify44Fn _ ⟨_, verifyMessageCached44_sat⟩

theorem sign65Fn : Callee Impl.MlDsa.RISCV64.Sign.sign65 (fun stk => signContract mlDsa65 RISCV64.abi stk) 1168 :=
  ⟨⟨1168, Nat.le_refl _, PreparedKey.sign65_verified⟩, by decide +kernel⟩

theorem verify65Fn :
    Callee Impl.MlDsa.RISCV64.Verify.verify65 (fun stk => verifyContract mlDsa65 RISCV64.abi stk) 1184 :=
  ⟨⟨1184, Nat.le_refl _, PreparedKey.verify65_verified⟩, by decide +kernel⟩

theorem signMessage65_sat : (signMessageContract mlDsa65 RISCV64.abi 1168).pre (msSat mlDsa65) := by
  sig_sat_check [signMessageContract, signMessageSig, RISCV64.abi, RISCV64.argRegs, msSat]

theorem signMessage65_verified :
    Verified RISCV64.target
      (Impl.MlDsa.RISCV64.Message.signMessage (sign65Api.name ++ "_core") Impl.MlDsa.RISCV64.Sign.sign65 mlDsa65)
      (signMessageContract mlDsa65 RISCV64.abi 1168) :=
  signMessage_verified (.inr (.inl rfl)) (q := .encoded) (by decide) sign65Fn _ ⟨_, signMessage65_sat⟩

/-- `tr` of `mvcSat` is `H` of its key by `mvcMem_tr`; the rest by evaluation. -/
theorem verifyMessageCached65_sat :
    (verifyMessageCachedContract mlDsa65 RISCV64.abi 1184).pre (mvcSat mlDsa65) := by
  sig_pre [verifyMessageCachedContract, verifyMessageCachedSig, RISCV64.abi, RISCV64.argRegs, mvcSat]
  sig_and_intros
  all_goals first
    | exact mvcMem_tr (by decide)
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

/-- The same state, with the frame record's 16 more bytes of stack. -/
theorem verifyMessageCached65_sat1200 :
    (verifyMessageCachedContract mlDsa65 RISCV64.abi 1200).pre (mvcSat mlDsa65) := by
  sig_pre [verifyMessageCachedContract, verifyMessageCachedSig, RISCV64.abi, RISCV64.argRegs, mvcSat]
  sig_and_intros
  all_goals first
    | exact mvcMem_tr (by decide)
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

theorem verifyMessageCached65_verified :
    Verified RISCV64.target
      (Impl.MlDsa.RISCV64.Message.verifyMessageCached (verify65Api.name ++ "_core") Impl.MlDsa.RISCV64.Verify.verify65 mlDsa65)
      (verifyMessageCachedContract mlDsa65 RISCV64.abi 1184) :=
  verifyMessageCached_verified (.inr (.inl rfl)) (q := .encoded) (by decide) verify65Fn _ ⟨_, verifyMessageCached65_sat⟩

theorem sign87Fn : Callee Impl.MlDsa.RISCV64.Sign.sign87 (fun stk => signContract mlDsa87 RISCV64.abi stk) 1168 :=
  ⟨⟨1168, Nat.le_refl _, PreparedKey.sign87_verified⟩, by decide +kernel⟩

theorem verify87Fn :
    Callee Impl.MlDsa.RISCV64.Verify.verify87 (fun stk => verifyContract mlDsa87 RISCV64.abi stk) 1184 :=
  ⟨⟨1184, Nat.le_refl _, PreparedKey.verify87_verified⟩, by decide +kernel⟩

theorem signMessage87_sat : (signMessageContract mlDsa87 RISCV64.abi 1168).pre (msSat mlDsa87) := by
  sig_sat_check [signMessageContract, signMessageSig, RISCV64.abi, RISCV64.argRegs, msSat]

theorem signMessage87_verified :
    Verified RISCV64.target
      (Impl.MlDsa.RISCV64.Message.signMessage (sign87Api.name ++ "_core") Impl.MlDsa.RISCV64.Sign.sign87 mlDsa87)
      (signMessageContract mlDsa87 RISCV64.abi 1168) :=
  signMessage_verified (.inr (.inr rfl)) (q := .encoded) (by decide) sign87Fn _ ⟨_, signMessage87_sat⟩

/-- `tr` of `mvcSat` is `H` of its key by `mvcMem_tr`; the rest by evaluation. -/
theorem verifyMessageCached87_sat :
    (verifyMessageCachedContract mlDsa87 RISCV64.abi 1184).pre (mvcSat mlDsa87) := by
  sig_pre [verifyMessageCachedContract, verifyMessageCachedSig, RISCV64.abi, RISCV64.argRegs, mvcSat]
  sig_and_intros
  all_goals first
    | exact mvcMem_tr (by decide)
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

/-- The same state, with the frame record's 16 more bytes of stack. -/
theorem verifyMessageCached87_sat1200 :
    (verifyMessageCachedContract mlDsa87 RISCV64.abi 1200).pre (mvcSat mlDsa87) := by
  sig_pre [verifyMessageCachedContract, verifyMessageCachedSig, RISCV64.abi, RISCV64.argRegs, mvcSat]
  sig_and_intros
  all_goals first
    | exact mvcMem_tr (by decide)
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)

theorem verifyMessageCached87_verified :
    Verified RISCV64.target
      (Impl.MlDsa.RISCV64.Message.verifyMessageCached (verify87Api.name ++ "_core") Impl.MlDsa.RISCV64.Verify.verify87 mlDsa87)
      (verifyMessageCachedContract mlDsa87 RISCV64.abi 1184) :=
  verifyMessageCached_verified (.inr (.inr rfl)) (q := .encoded) (by decide) verify87Fn _ ⟨_, verifyMessageCached87_sat⟩

/-! ## With matrix keys -/

/-- A state that satisfies `matrixSignMessageContract`'s precondition, with the matrix key in `m`. -/
def mspSat (p : Params) (m : Mem) : State where
  gpr r := match r with
    | .a0 => 0x200000 | .a1 => 0x10000 | .a3 => 0x10100 | .a5 => 0x10200 | .a6 => 0x11000 | .a7 => 0x20000
    | _ => 0
  sp := 0x100000
  mem := m
  rd := [⟨0x200000, matrixSecretKeyBytes p⟩, ⟨0x10000, 0⟩, ⟨0x10100, 0⟩, ⟨0x10200, 32⟩]
  wr := [⟨0x11000, p.sigLen⟩, ⟨0x20000, matrixMessageScratchWords p * 8⟩]

/-- `m`, with `H` of the encoded key at `0x200000` written to `tr`, at `0x12000`. -/
def trMem (p : Params) (m : Mem) : Mem := fun a =>
  if 0x12000 ≤ a.toNat ∧ a.toNat < 0x12040 then (pkTr (bytesAt m 0x200000 p.pkLen)).getD (a.toNat - 0x12000) 0
  else m a

/-- A state that satisfies `matrixVerifyMessageContract`'s precondition, with the matrix key in `m`. -/
def mvpSat (p : Params) (m : Mem) : State where
  gpr r := match r with
    | .a0 => 0x200000 | .a1 => 0x10000 | .a3 => 0x10100 | .a5 => 0x11000 | .a6 => 0x20000 | .a7 => 0x12000
    | _ => 0
  sp := 0x100000
  mem := trMem p m
  rd := [⟨0x200000, matrixPublicKeyBytes p⟩, ⟨0x10000, 0⟩, ⟨0x10100, 0⟩, ⟨0x11000, p.sigLen⟩, ⟨0x12000, 64⟩]
  wr := [⟨0x20000, (Impl.MlDsa.verifyWords p .matrix + 128) * 8⟩]

theorem trMem_key {p : Params} {m : Mem} {L : Nat} (hp : L ≤ 0x100000) :
    bytesAt (trMem p m) 0x200000 L = bytesAt m 0x200000 L := by
  apply Proof.MlKem.bytesAt_congr
  intro i hi
  have he : ((0x200000 : Addr) + BitVec.ofNat 64 i).toNat = 0x200000 + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega_using [hp, hi]
  simp only [trMem, he]
  split
  · rename_i h; omega
  · rfl

theorem trMem_tr {p : Params} {m : Mem} (hp : p.pkLen ≤ 0x100000) :
    bytesAt (trMem p m) 0x12000 64 = pkTr (bytesAt (trMem p m) 0x200000 p.pkLen) := by
  rw [trMem_key hp]
  have hl : (pkTr (bytesAt m 0x200000 p.pkLen)).length = 64 := Proof.MlDsa.Verify.H_length _ _
  apply Proof.MlKem.bytesAt_eq hl
  intro i hi
  have he : ((0x12000 : Addr) + BitVec.ofNat 64 i).toNat = 0x12000 + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]
    omega_using [hi]
  simp only [trMem, he, show 0x12000 ≤ 0x12000 + i ∧ 0x12000 + i < 0x12040 by omega_using [hi], and_self, ite_true,
    Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega_using [hl, hi]), Option.getD_some]

theorem mspSat_pre {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {m : Mem}
    (hk : SecretHolds p .matrix m 0x200000) : (signMessageEK p .matrix 1168).pre (mspSat p m) := by
  simp only [signMessageEK]
  rcases hp3 with rfl | rfl | rfl
  all_goals
    sig_pre [matrixSignMessageContract, matrixSignMessageSig, RISCV64.abi, RISCV64.argRegs, mspSat]
    sig_and_intros
    all_goals first
      | exact hk
      | rfl
      | decide
      | exact Region.disjoint_of_sep (by decide)

/-- `mspSat_pre`, with the 32 more bytes of the frame that calls signing, then wipes `scratch`. -/
theorem mspSat_pre1200 {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {m : Mem}
    (hk : SecretHolds p .matrix m 0x200000) : (signMessageEK p .matrix 1200).pre (mspSat p m) := by
  simp only [signMessageEK]
  rcases hp3 with rfl | rfl | rfl
  all_goals
    sig_pre [matrixSignMessageContract, matrixSignMessageSig, RISCV64.abi, RISCV64.argRegs, mspSat]
    sig_and_intros
    all_goals first
      | exact hk
      | rfl
      | decide
      | exact Region.disjoint_of_sep (by decide)

/-- `mspSat_pre1200`, with the frame record's 16 more bytes of stack. -/
theorem mspSat_pre1216 {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {m : Mem}
    (hk : SecretHolds p .matrix m 0x200000) : (signMessageEK p .matrix 1216).pre (mspSat p m) := by
  simp only [signMessageEK]
  rcases hp3 with rfl | rfl | rfl
  all_goals
    sig_pre [matrixSignMessageContract, matrixSignMessageSig, RISCV64.abi, RISCV64.argRegs, mspSat]
    sig_and_intros
    all_goals first
      | exact hk
      | rfl
      | decide
      | exact Region.disjoint_of_sep (by decide)

theorem mvpSat_pre {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {m : Mem}
    (hk : PublicHolds p .matrix m 0x200000) : (verifyMessageEK p .matrix 1184).pre (mvpSat p m) := by
  have hk' : PublicHolds p .matrix (trMem p m) 0x200000 := by
    refine PublicHolds.congr (trMem_key ?_) hk
    rcases hp3 with rfl | rfl | rfl <;> decide
  have ht : p.pkLen ≤ 0x100000 := by rcases hp3 with rfl | rfl | rfl <;> decide
  simp only [verifyMessageEK]
  rcases hp3 with rfl | rfl | rfl
  all_goals
    sig_pre [matrixVerifyMessageContract, matrixVerifyMessageSig, RISCV64.abi, RISCV64.argRegs, mvpSat]
    sig_and_intros
    all_goals first
      | exact hk'
      | exact trMem_tr ht
      | rfl
      | decide
      | exact Region.disjoint_of_sep (by decide)

/-- `mvpSat_pre`, with the frame record's 16 more bytes of stack. -/
theorem mvpSat_pre1200 {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {m : Mem}
    (hk : PublicHolds p .matrix m 0x200000) : (verifyMessageEK p .matrix (1184 + 16)).pre (mvpSat p m) := by
  have hk' : PublicHolds p .matrix (trMem p m) 0x200000 := by
    refine PublicHolds.congr (trMem_key ?_) hk
    rcases hp3 with rfl | rfl | rfl <;> decide
  have ht : p.pkLen ≤ 0x100000 := by rcases hp3 with rfl | rfl | rfl <;> decide
  simp only [verifyMessageEK]
  rcases hp3 with rfl | rfl | rfl
  all_goals
    sig_pre [matrixVerifyMessageContract, matrixVerifyMessageSig, RISCV64.abi, RISCV64.argRegs, mvpSat]
    sig_and_intros
    all_goals first
      | exact hk'
      | exact trMem_tr ht
      | rfl
      | decide
      | exact Region.disjoint_of_sep (by decide)

theorem signPrepared44Fn :
    Callee (Impl.MlDsa.RISCV64.Sign.sign44E .matrix) (fun stk => PreparedKey.signEK mlDsa44 .matrix stk) 1168 :=
  ⟨⟨1168, Nat.le_refl _, PreparedKey.signMatrix44_verified⟩, by decide +kernel⟩

theorem verifyPrepared44Fn :
    Callee (Impl.MlDsa.RISCV64.Verify.verify44E .matrix) (fun stk => PreparedKey.verifyEK mlDsa44 .matrix stk) 1184 :=
  ⟨⟨1184, Nat.le_refl _, PreparedKey.verifyMatrix44_verified⟩, by decide +kernel⟩

theorem signMessagePrepared44_verified :
    Verified RISCV64.target
      (Impl.MlDsa.RISCV64.Message.signMessage (s!"vg_{"mldsa44"}_sign_prepared_matrix" ++ "_core")
        (Impl.MlDsa.RISCV64.Sign.sign44E .matrix) mlDsa44 .matrix)
      (matrixSignMessageContract mlDsa44 RISCV64.abi 1168) :=
  signMessage_verified (.inl rfl) (q := .matrix) (by decide) signPrepared44Fn _
    ⟨mspSat _ _, mspSat_pre (.inl rfl) (secretMem_holds (m₀ := fun _ => 0) (by decide))⟩

theorem verifyMessagePrepared44_verified :
    Verified RISCV64.target
      (Impl.MlDsa.RISCV64.Message.verifyMessageCached (s!"vg_{"mldsa44"}_verify_prepared_matrix" ++ "_core")
        (Impl.MlDsa.RISCV64.Verify.verify44E .matrix) mlDsa44 .matrix)
      (matrixVerifyMessageContract mlDsa44 RISCV64.abi 1184) :=
  verifyMessageCached_verified (.inl rfl) (q := .matrix) (by decide) verifyPrepared44Fn _
    ⟨mvpSat _ _, mvpSat_pre (.inl rfl) (publicMem_holds (m₀ := fun _ => 0) (by decide))⟩

theorem signPrepared65Fn :
    Callee (Impl.MlDsa.RISCV64.Sign.sign65E .matrix) (fun stk => PreparedKey.signEK mlDsa65 .matrix stk) 1168 :=
  ⟨⟨1168, Nat.le_refl _, PreparedKey.signMatrix65_verified⟩, by decide +kernel⟩

theorem verifyPrepared65Fn :
    Callee (Impl.MlDsa.RISCV64.Verify.verify65E .matrix) (fun stk => PreparedKey.verifyEK mlDsa65 .matrix stk) 1184 :=
  ⟨⟨1184, Nat.le_refl _, PreparedKey.verifyMatrix65_verified⟩, by decide +kernel⟩

theorem signMessagePrepared65_verified :
    Verified RISCV64.target
      (Impl.MlDsa.RISCV64.Message.signMessage (s!"vg_{"mldsa65"}_sign_prepared_matrix" ++ "_core")
        (Impl.MlDsa.RISCV64.Sign.sign65E .matrix) mlDsa65 .matrix)
      (matrixSignMessageContract mlDsa65 RISCV64.abi 1168) :=
  signMessage_verified (.inr (.inl rfl)) (q := .matrix) (by decide) signPrepared65Fn _
    ⟨mspSat _ _, mspSat_pre (.inr (.inl rfl)) (secretMem_holds (m₀ := fun _ => 0) (by decide))⟩

theorem verifyMessagePrepared65_verified :
    Verified RISCV64.target
      (Impl.MlDsa.RISCV64.Message.verifyMessageCached (s!"vg_{"mldsa65"}_verify_prepared_matrix" ++ "_core")
        (Impl.MlDsa.RISCV64.Verify.verify65E .matrix) mlDsa65 .matrix)
      (matrixVerifyMessageContract mlDsa65 RISCV64.abi 1184) :=
  verifyMessageCached_verified (.inr (.inl rfl)) (q := .matrix) (by decide) verifyPrepared65Fn _
    ⟨mvpSat _ _, mvpSat_pre (.inr (.inl rfl)) (publicMem_holds (m₀ := fun _ => 0) (by decide))⟩

theorem signPrepared87Fn :
    Callee (Impl.MlDsa.RISCV64.Sign.sign87E .matrix) (fun stk => PreparedKey.signEK mlDsa87 .matrix stk) 1168 :=
  ⟨⟨1168, Nat.le_refl _, PreparedKey.signMatrix87_verified⟩, by decide +kernel⟩

theorem verifyPrepared87Fn :
    Callee (Impl.MlDsa.RISCV64.Verify.verify87E .matrix) (fun stk => PreparedKey.verifyEK mlDsa87 .matrix stk) 1184 :=
  ⟨⟨1184, Nat.le_refl _, PreparedKey.verifyMatrix87_verified⟩, by decide +kernel⟩

theorem signMessagePrepared87_verified :
    Verified RISCV64.target
      (Impl.MlDsa.RISCV64.Message.signMessage (s!"vg_{"mldsa87"}_sign_prepared_matrix" ++ "_core")
        (Impl.MlDsa.RISCV64.Sign.sign87E .matrix) mlDsa87 .matrix)
      (matrixSignMessageContract mlDsa87 RISCV64.abi 1168) :=
  signMessage_verified (.inr (.inr rfl)) (q := .matrix) (by decide) signPrepared87Fn _
    ⟨mspSat _ _, mspSat_pre (.inr (.inr rfl)) (secretMem_holds (m₀ := fun _ => 0) (by decide))⟩

theorem verifyMessagePrepared87_verified :
    Verified RISCV64.target
      (Impl.MlDsa.RISCV64.Message.verifyMessageCached (s!"vg_{"mldsa87"}_verify_prepared_matrix" ++ "_core")
        (Impl.MlDsa.RISCV64.Verify.verify87E .matrix) mlDsa87 .matrix)
      (matrixVerifyMessageContract mlDsa87 RISCV64.abi 1184) :=
  verifyMessageCached_verified (.inr (.inr rfl)) (q := .matrix) (by decide) verifyPrepared87Fn _
    ⟨mvpSat _ _, mvpSat_pre (.inr (.inr rfl)) (publicMem_holds (m₀ := fun _ => 0) (by decide))⟩

end VG.Proof.MlDsa.RISCV64.Message

end

/-!
# ML-DSA on RISC-V, without secret residue

Key generation, `pk_tr`, the preparation of keys, signing and verification
(of a message representative or of a message, with an encoded key or a matrix key),
each as emitted (`Impl.MlDsa.RISCV64.Fn`): followed by
`Impl.Scrub.RISCV64.scrubTail`, which clears the caller-saved registers and
the stack their frames used (1168 to 1200 bytes). Each theorem below states
that one meets its contract in constant time and returns without secret
residue (`VerifiedScrubbed`, by `RISCV64.Scrub.verifiedScrubbedAll`), which is
what its registration binds. The postconditions of all but verification read the memory on return
only within their outputs, and those of verification not at all
(`RISCV64.Scrub.PostOut`); the proofs are PPC64LE's (`Proof/MlDsa/PPC64LE/Scrub.lean`), for this target's
scrub.

Signing and verifying a message call the signing or verification of a
message representative as the internal `vg_mldsa*_sign_core`, … (an `_core`
suffix to each name), whose code is that of the exported functions without
the clearing (`Message/Inst.lean`), so that the stack is cleared once.
-/

@[expose] public section

namespace VG.Proof.MlDsa.RISCV64.Scrub

open VG.RISCV64 VG.RISCV64.Scrub VG.Spec.MlDsa
open VG.Impl.MlDsa (KeyKind)

theorem agreeBuf {m₁ m₂ : Mem} {q : Addr} {N : Nat} (hN : N < 2 ^ 64)
    (h : ∀ a, Region.Contains ⟨q, N⟩ a 1 → m₁ a = m₂ a) :
    ∀ i < N, m₂ (q + BitVec.ofNat 64 i) = m₁ (q + BitVec.ofNat 64 i) := fun i hi =>
  (h _ (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hN, hi]))).symm

theorem key_lt {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) (k : KeyKind) :
    Proof.MlDsa.Prepare.keyB p k < 2 ^ 64 := by
  rcases hp with rfl | rfl | rfl <;> cases k <;> decide

/-- A prepared key, in memories that agree on its bytes. -/
theorem prepared_agree {p : Params} {k : KeyKind} {key : List Byte} {m₁ m₂ : Mem} {q : Addr}
    (hN : Proof.MlDsa.Prepare.keyB p k < 2 ^ 64)
    (h : ∀ a, Region.Contains ⟨q, Proof.MlDsa.Prepare.keyB p k⟩ a 1 → m₁ a = m₂ a)
    (hp : Proof.MlDsa.Prepare.Prepared p k key m₁ q) : Proof.MlDsa.Prepare.Prepared p k key m₂ q :=
  hp.congr (agreeBuf hN h)

/-- The `n` bytes at `q` read the memory only within a region at `q` of at
least `n` bytes. -/
theorem bytesAt_of {m₁ m₂ : Mem} {q : Addr} {N n : Nat} (hn : n ≤ N)
    (h : ∀ a, Region.Contains ⟨q, N⟩ a 1 → m₁ a = m₂ a) :
    Spec.Sha3.bytesAt m₂ q n = Spec.Sha3.bytesAt m₁ q n := by
  simp only [Spec.Sha3.bytesAt]
  refine List.map_congr_left fun i hi => (h _ ?_).symm
  have hi := List.mem_range.mp hi
  simp only [Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
  have := Nat.mod_le i (2 ^ 64)
  omega_using [hn, hi]

/-! ## Signing a message, a call of the shared code -/

/-- Preparing a private key, called in a frame that keeps the return address (`callRa`). -/
theorem prepareCall_verified {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {c : Prog isa}
    (hv : Verified target c (Proof.MlDsa.Prepare.secretContract p abi 1168)) (hd : sdepth c ≤ 1168) (name : String) :
    Verified target (Impl.CallRa.RISCV64.callRa name c) (Proof.MlDsa.Prepare.secretContract p abi 1184) :=
  Verified.callRa (stack := 1168) hv (Nat.le_of_ble_eq_true rfl) rfl hd
    (fun vs _ _ hl' _ _ => by
      match vs, hl' with
      | [_, _, _], _ => trivial)
    (fun vs m₁ m₂ m' r hl' hb h => by
      match vs, hl' with
      | [sk, prep, sc], _ =>
        simp only [prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show Proof.MlDsa.Prepare.Prepared p .signing (Spec.Sha3.bytesAt m₂ sk p.skLen) m' prep
        rw [bytesAt_of (Nat.le_refl _) hb.1]
        exact h)
    (fun vs m m₁ m₂ r hl' hb h => by
      match vs, hl' with
      | [sk, prep, sc], _ =>
        simp only [prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        exact prepared_agree (key_lt hp .signing) hb.2.1 h)
    (by
      rcases hp with rfl | rfl | rfl <;> frame_sat)
    (fun vs m₁ m₂ hl' hb => by
      match vs, hl' with
      | [sk, prep, sc], _ =>
        simp only [prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, Elem.size, Nat.mul_one] at hb
        show leakBytes (skDecode p (Spec.Sha3.bytesAt m₁ sk p.skLen)).1 =
          leakBytes (skDecode p (Spec.Sha3.bytesAt m₂ sk p.skLen)).1
        rw [bytesAt_of (Nat.le_refl _) hb.1])

theorem pubOut (stack : Nat) {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    PostOut (Proof.MlDsa.Prepare.publicContract p RISCV64.abi stack) ((preparePublicKeyMatrixSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [pk, prep, sc], _ =>
      simp only [preparePublicKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      exact prepared_agree (key_lt hp .verifying) hb.2.1 h

theorem secOut (stack : Nat) {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) :
    PostOut (Proof.MlDsa.Prepare.secretContract p RISCV64.abi stack) ((prepareSecretKeyMatrixSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [sk, prep, sc], _ =>
      simp only [prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      exact prepared_agree (key_lt hp .signing) hb.2.1 h

section
variable (p : Params) (stack : Nat)

theorem keyGenOut : PostOut (keyGenContract p RISCV64.abi stack) ((keyGenSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [seed, pk, sk, sc], _ =>
      simp only [keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Outcome _ r (Spec.Sha3.bytesAt m₂ pk p.pkLen, Spec.Sha3.bytesAt m₂ sk p.skLen)
      rw [bytesAt_of (Nat.le_refl _) hb.2.1, bytesAt_of (Nat.le_refl _) hb.2.2.1]
      exact h

theorem pkTrOut : PostOut (pkTrContract p RISCV64.abi stack) ((pkTrSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [pk, tr, sc], _ =>
      simp only [pkTrSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.Sha3.bytesAt m₂ tr 64 = _
      rw [bytesAt_of (Nat.le_refl _) hb.2.1]
      exact h

end

section
variable (p : Params) (stack : Nat)

theorem verifyOut : PostOut (verifyContract p RISCV64.abi stack) ((verifySig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match_len vs, hlen with
    | [_, _, _, _], _ => exact h

theorem preparedVerifyOut : PostOut (Spec.MlDsa.matrixVerifyContract p RISCV64.abi stack) ((Spec.MlDsa.matrixVerifySig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match_len vs, hlen with
    | [_, _, _, _], _ => exact h

theorem verifyMessageCachedOut :
    PostOut (verifyMessageCachedContract p RISCV64.abi stack) ((verifyMessageCachedSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match_len vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h

theorem preparedVerifyMessageOut :
    PostOut (matrixVerifyMessageContract p RISCV64.abi stack) ((matrixVerifyMessageSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen _ h => by
    match_len vs, hlen with
    | [_, _, _, _, _, _, _, _], _ => exact h

end

/-! ## The functions as emitted -/

/-- What `framedScrubbedAll` needs of the code `c` of a function that uses `W` bytes of stack and has a result
of `rb` bits. -/
abbrev Side (W rb : Nat) (c : Prog isa) : Prop := scrubSide c W rb [] = true

/-- `Side` of each function below: one kernel evaluation (`lit_decide_all`), which walks the code that they
share once. -/
structure Sides : Prop where
  keyGen44 : Side 1168 32 Impl.MlDsa.RISCV64.KeyGen.keyGen44
  keyGen65 : Side 1168 32 Impl.MlDsa.RISCV64.KeyGen.keyGen65
  keyGen87 : Side 1168 32 Impl.MlDsa.RISCV64.KeyGen.keyGen87
  pkTr44 : Side 1168 0 (Impl.MlDsa.RISCV64.PkTr.pkTr mlDsa44)
  pkTr65 : Side 1168 0 (Impl.MlDsa.RISCV64.PkTr.pkTr mlDsa65)
  pkTr87 : Side 1168 0 (Impl.MlDsa.RISCV64.PkTr.pkTr mlDsa87)
  preparePublic44 : Side 1168 0
      (Impl.MlDsa.RISCV64.PreparedKey.prepare Impl.MlDsa.RISCV64.Verify.prims mlDsa44 .verifying)
  prepareSecret44 : Side 1184 0
      (Impl.CallRa.RISCV64.callRa "vg_mldsa44_prepare_signing_key_matrix_core"
        (Impl.MlDsa.RISCV64.PreparedKey.prepare Impl.MlDsa.RISCV64.Verify.prims mlDsa44 .signing))
  preparePublic65 : Side 1168 0
      (Impl.MlDsa.RISCV64.PreparedKey.prepare Impl.MlDsa.RISCV64.Verify.prims mlDsa65 .verifying)
  prepareSecret65 : Side 1184 0
      (Impl.CallRa.RISCV64.callRa "vg_mldsa65_prepare_signing_key_matrix_core"
        (Impl.MlDsa.RISCV64.PreparedKey.prepare Impl.MlDsa.RISCV64.Verify.prims mlDsa65 .signing))
  preparePublic87 : Side 1168 0
      (Impl.MlDsa.RISCV64.PreparedKey.prepare Impl.MlDsa.RISCV64.Verify.prims mlDsa87 .verifying)
  prepareSecret87 : Side 1184 0
      (Impl.CallRa.RISCV64.callRa "vg_mldsa87_prepare_signing_key_matrix_core"
        (Impl.MlDsa.RISCV64.PreparedKey.prepare Impl.MlDsa.RISCV64.Verify.prims mlDsa87 .signing))
  sign44 : Side 1200 32
      (Impl.MlDsa.RISCV64.Fn.wiped .a4 (8 * scratchWords mlDsa44) (Spec.MlDsa.sign44Api.name ++ "_core")
        Impl.MlDsa.RISCV64.Sign.sign44)
  signPrepared44 : Side 1200 32
      (Impl.MlDsa.RISCV64.Fn.wiped .a4 (8 * matrixScratchWords mlDsa44) "vg_mldsa44_sign_prepared_matrix_core"
        (Impl.MlDsa.RISCV64.Sign.sign44E .matrix))
  verify44 : Side 1184 32 Impl.MlDsa.RISCV64.Verify.verify44
  verifyPrepared44 : Side 1184 32 (Impl.MlDsa.RISCV64.Verify.verify44E .matrix)
  signMessage44 : Side 1200 32
      (Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * messageScratchWords mlDsa44) "vg_mldsa44_sign_message_core"
        (Impl.MlDsa.RISCV64.Message.signMessage (Spec.MlDsa.sign44Api.name ++ "_core")
          Impl.MlDsa.RISCV64.Sign.sign44 mlDsa44))
  preparedSignMessage44 : Side 1200 32
      (Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * matrixMessageScratchWords mlDsa44)
        "vg_mldsa44_sign_message_prepared_matrix_core"
        (Impl.MlDsa.RISCV64.Message.signMessage (s!"vg_{"mldsa44"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.RISCV64.Sign.sign44E .matrix) mlDsa44 .matrix))
  verifyMessageCached44 : Side 1184 32
      (Impl.MlDsa.RISCV64.Message.verifyMessageCached (Spec.MlDsa.verify44Api.name ++ "_core")
        Impl.MlDsa.RISCV64.Verify.verify44 mlDsa44)
  preparedVerifyMessage44 : Side 1184 32
      (Impl.MlDsa.RISCV64.Message.verifyMessageCached (s!"vg_{"mldsa44"}_verify_prepared_matrix" ++ "_core")
        (Impl.MlDsa.RISCV64.Verify.verify44E .matrix) mlDsa44 .matrix)
  sign65 : Side 1200 32
      (Impl.MlDsa.RISCV64.Fn.wiped .a4 (8 * scratchWords mlDsa65) (Spec.MlDsa.sign65Api.name ++ "_core")
        Impl.MlDsa.RISCV64.Sign.sign65)
  signPrepared65 : Side 1200 32
      (Impl.MlDsa.RISCV64.Fn.wiped .a4 (8 * matrixScratchWords mlDsa65) "vg_mldsa65_sign_prepared_matrix_core"
        (Impl.MlDsa.RISCV64.Sign.sign65E .matrix))
  verify65 : Side 1184 32 Impl.MlDsa.RISCV64.Verify.verify65
  verifyPrepared65 : Side 1184 32 (Impl.MlDsa.RISCV64.Verify.verify65E .matrix)
  signMessage65 : Side 1200 32
      (Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * messageScratchWords mlDsa65) "vg_mldsa65_sign_message_core"
        (Impl.MlDsa.RISCV64.Message.signMessage (Spec.MlDsa.sign65Api.name ++ "_core")
          Impl.MlDsa.RISCV64.Sign.sign65 mlDsa65))
  preparedSignMessage65 : Side 1200 32
      (Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * matrixMessageScratchWords mlDsa65)
        "vg_mldsa65_sign_message_prepared_matrix_core"
        (Impl.MlDsa.RISCV64.Message.signMessage (s!"vg_{"mldsa65"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.RISCV64.Sign.sign65E .matrix) mlDsa65 .matrix))
  verifyMessageCached65 : Side 1184 32
      (Impl.MlDsa.RISCV64.Message.verifyMessageCached (Spec.MlDsa.verify65Api.name ++ "_core")
        Impl.MlDsa.RISCV64.Verify.verify65 mlDsa65)
  preparedVerifyMessage65 : Side 1184 32
      (Impl.MlDsa.RISCV64.Message.verifyMessageCached (s!"vg_{"mldsa65"}_verify_prepared_matrix" ++ "_core")
        (Impl.MlDsa.RISCV64.Verify.verify65E .matrix) mlDsa65 .matrix)
  sign87 : Side 1200 32
      (Impl.MlDsa.RISCV64.Fn.wiped .a4 (8 * scratchWords mlDsa87) (Spec.MlDsa.sign87Api.name ++ "_core")
        Impl.MlDsa.RISCV64.Sign.sign87)
  signPrepared87 : Side 1200 32
      (Impl.MlDsa.RISCV64.Fn.wiped .a4 (8 * matrixScratchWords mlDsa87) "vg_mldsa87_sign_prepared_matrix_core"
        (Impl.MlDsa.RISCV64.Sign.sign87E .matrix))
  verify87 : Side 1184 32 Impl.MlDsa.RISCV64.Verify.verify87
  verifyPrepared87 : Side 1184 32 (Impl.MlDsa.RISCV64.Verify.verify87E .matrix)
  signMessage87 : Side 1200 32
      (Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * messageScratchWords mlDsa87) "vg_mldsa87_sign_message_core"
        (Impl.MlDsa.RISCV64.Message.signMessage (Spec.MlDsa.sign87Api.name ++ "_core")
          Impl.MlDsa.RISCV64.Sign.sign87 mlDsa87))
  preparedSignMessage87 : Side 1200 32
      (Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * matrixMessageScratchWords mlDsa87)
        "vg_mldsa87_sign_message_prepared_matrix_core"
        (Impl.MlDsa.RISCV64.Message.signMessage (s!"vg_{"mldsa87"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.RISCV64.Sign.sign87E .matrix) mlDsa87 .matrix))
  verifyMessageCached87 : Side 1184 32
      (Impl.MlDsa.RISCV64.Message.verifyMessageCached (Spec.MlDsa.verify87Api.name ++ "_core")
        Impl.MlDsa.RISCV64.Verify.verify87 mlDsa87)
  preparedVerifyMessage87 : Side 1184 32
      (Impl.MlDsa.RISCV64.Message.verifyMessageCached (s!"vg_{"mldsa87"}_verify_prepared_matrix" ++ "_core")
        (Impl.MlDsa.RISCV64.Verify.verify87E .matrix) mlDsa87 .matrix)
  signMessageDeterministic44 : Side 1200 32
      (.seq (.block Impl.MlDsa.RISCV64.Deterministic.setup)
        (Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * messageScratchWords mlDsa44) "vg_mldsa44_sign_message_core"
          (Impl.MlDsa.RISCV64.Message.signMessage (Spec.MlDsa.sign44Api.name ++ "_core")
            Impl.MlDsa.RISCV64.Sign.sign44 mlDsa44)))
  preparedSignMessageDeterministic44 : Side 1200 32
      (.seq (.block Impl.MlDsa.RISCV64.Deterministic.setup)
        (Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * matrixMessageScratchWords mlDsa44)
          "vg_mldsa44_sign_message_prepared_matrix_core"
          (Impl.MlDsa.RISCV64.Message.signMessage (s!"vg_{"mldsa44"}_sign_prepared_matrix" ++ "_core")
            (Impl.MlDsa.RISCV64.Sign.sign44E .matrix) mlDsa44 .matrix)))
  signMessageDeterministic65 : Side 1200 32
      (.seq (.block Impl.MlDsa.RISCV64.Deterministic.setup)
        (Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * messageScratchWords mlDsa65) "vg_mldsa65_sign_message_core"
          (Impl.MlDsa.RISCV64.Message.signMessage (Spec.MlDsa.sign65Api.name ++ "_core")
            Impl.MlDsa.RISCV64.Sign.sign65 mlDsa65)))
  preparedSignMessageDeterministic65 : Side 1200 32
      (.seq (.block Impl.MlDsa.RISCV64.Deterministic.setup)
        (Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * matrixMessageScratchWords mlDsa65)
          "vg_mldsa65_sign_message_prepared_matrix_core"
          (Impl.MlDsa.RISCV64.Message.signMessage (s!"vg_{"mldsa65"}_sign_prepared_matrix" ++ "_core")
            (Impl.MlDsa.RISCV64.Sign.sign65E .matrix) mlDsa65 .matrix)))
  signMessageDeterministic87 : Side 1200 32
      (.seq (.block Impl.MlDsa.RISCV64.Deterministic.setup)
        (Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * messageScratchWords mlDsa87) "vg_mldsa87_sign_message_core"
          (Impl.MlDsa.RISCV64.Message.signMessage (Spec.MlDsa.sign87Api.name ++ "_core")
            Impl.MlDsa.RISCV64.Sign.sign87 mlDsa87)))
  preparedSignMessageDeterministic87 : Side 1200 32
      (.seq (.block Impl.MlDsa.RISCV64.Deterministic.setup)
        (Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * matrixMessageScratchWords mlDsa87)
          "vg_mldsa87_sign_message_prepared_matrix_core"
          (Impl.MlDsa.RISCV64.Message.signMessage (s!"vg_{"mldsa87"}_sign_prepared_matrix" ++ "_core")
            (Impl.MlDsa.RISCV64.Sign.sign87E .matrix) mlDsa87 .matrix)))

theorem sides : Sides := by lit_decide_all

theorem keyGen44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.keyGen44
      (Spec.MlDsa.keyGenContract mlDsa44 abi (1168 + 16)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.keyGen44Api) (W := 1168)
    { code := Impl.MlDsa.RISCV64.KeyGen.keyGen44
      verified := Proof.MlDsa.RISCV64.KeyGen.keyGen44_verified }
    (by exact keyGenOut mlDsa44 _) sides.keyGen44
    (hsat := by frame_sat)

theorem keyGen65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.keyGen65
      (Spec.MlDsa.keyGenContract mlDsa65 abi (1168 + 16)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.keyGen65Api) (W := 1168)
    { code := Impl.MlDsa.RISCV64.KeyGen.keyGen65
      verified := Proof.MlDsa.RISCV64.KeyGen.keyGen65_verified }
    (by exact keyGenOut mlDsa65 _) sides.keyGen65
    (hsat := by frame_sat)

theorem keyGen87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.keyGen87
      (Spec.MlDsa.keyGenContract mlDsa87 abi (1168 + 16)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.keyGen87Api) (W := 1168)
    { code := Impl.MlDsa.RISCV64.KeyGen.keyGen87
      verified := Proof.MlDsa.RISCV64.KeyGen.keyGen87_verified }
    (by exact keyGenOut mlDsa87 _) sides.keyGen87
    (hsat := by frame_sat)

theorem pkTr44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.pkTr44
      (Spec.MlDsa.pkTrContract mlDsa44 abi (1168 + 16)) 0 :=
  framedScrubbedAll (api := Spec.MlDsa.pkTr44Api) (W := 1168)
    { code := Impl.MlDsa.RISCV64.PkTr.pkTr mlDsa44
      verified := Proof.MlDsa.RISCV64.PkTr.pkTr44_verified }
    (by exact pkTrOut mlDsa44 _) sides.pkTr44
    (hsat := by frame_sat)

theorem pkTr65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.pkTr65
      (Spec.MlDsa.pkTrContract mlDsa65 abi (1168 + 16)) 0 :=
  framedScrubbedAll (api := Spec.MlDsa.pkTr65Api) (W := 1168)
    { code := Impl.MlDsa.RISCV64.PkTr.pkTr mlDsa65
      verified := Proof.MlDsa.RISCV64.PkTr.pkTr65_verified }
    (by exact pkTrOut mlDsa65 _) sides.pkTr65
    (hsat := by frame_sat)

theorem pkTr87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.pkTr87
      (Spec.MlDsa.pkTrContract mlDsa87 abi (1168 + 16)) 0 :=
  framedScrubbedAll (api := Spec.MlDsa.pkTr87Api) (W := 1168)
    { code := Impl.MlDsa.RISCV64.PkTr.pkTr mlDsa87
      verified := Proof.MlDsa.RISCV64.PkTr.pkTr87_verified }
    (by exact pkTrOut mlDsa87 _) sides.pkTr87
    (hsat := by frame_sat)

/-- `vg_mldsa44_prepare_verifying_key_matrix`, with what the key's flag is. -/
theorem preparePublic44V :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.preparePublic44
      (Proof.MlDsa.Prepare.publicContract mlDsa44 abi (1168 + 16)) 0 :=
  framedScrubbedAll (W := 1168)
    (api := { preparePublicKeyMatrix44Api with contracts := some fun A st => Proof.MlDsa.Prepare.publicContract mlDsa44 A st })
    { code := Impl.MlDsa.RISCV64.PreparedKey.prepare Impl.MlDsa.RISCV64.Verify.prims mlDsa44 .verifying
      verified := Proof.MlDsa.RISCV64.PreparedKey.preparePublic_verified (.inl rfl) }
    (by exact pubOut _ (.inl rfl)) sides.preparePublic44
    (hsat := by frame_sat)

theorem preparePublic44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.preparePublic44
      (preparePublicKeyMatrixContract mlDsa44 abi (1168 + 16)) 0 :=
  VerifiedScrubbed.post_mono preparePublic44V id fun _ _ _ _ _ _ h => Proof.MlDsa.Prepare.Prepared.public h

/-- `vg_mldsa44_prepare_signing_key_matrix`, with what the key's flag is. -/
theorem prepareSecret44V :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.prepareSecret44
      (Proof.MlDsa.Prepare.secretContract mlDsa44 abi (1184 + 16)) 0 :=
  framedScrubbedAll (W := 1184)
    (api := { prepareSecretKeyMatrix44Api with contracts := some fun A st => Proof.MlDsa.Prepare.secretContract mlDsa44 A st })
    { code := Impl.CallRa.RISCV64.callRa "vg_mldsa44_prepare_signing_key_matrix_core"
        (Impl.MlDsa.RISCV64.PreparedKey.prepare Impl.MlDsa.RISCV64.Verify.prims mlDsa44 .signing)
      verified := prepareCall_verified (.inl rfl) (Proof.MlDsa.RISCV64.PreparedKey.prepareSecret_verified (.inl rfl))
        (by lit_decide) _ }
    (by exact secOut _ (.inl rfl)) sides.prepareSecret44
    (hsat := by frame_sat)

theorem prepareSecret44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.prepareSecret44
      (prepareSecretKeyMatrixContract mlDsa44 abi (1184 + 16)) 0 :=
  VerifiedScrubbed.post_mono prepareSecret44V id fun _ _ _ _ _ _ h => Proof.MlDsa.Prepare.Prepared.secret h

/-- The flag of the private matrix key is public. -/
theorem prepareSecret44_public :
    (prepareSecretKeyMatrixOut mlDsa44).Of abi Impl.MlDsa.RISCV64.Fn.prepareSecret44
      (prepareSecretKeyMatrixContract mlDsa44 abi (1184 + 16)) :=
  Proof.MlDsa.Prepare.secret_public prepareSecret44V.verified

/-- `vg_mldsa65_prepare_verifying_key_matrix`, with what the key's flag is. -/
theorem preparePublic65V :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.preparePublic65
      (Proof.MlDsa.Prepare.publicContract mlDsa65 abi (1168 + 16)) 0 :=
  framedScrubbedAll (W := 1168)
    (api := { preparePublicKeyMatrix65Api with contracts := some fun A st => Proof.MlDsa.Prepare.publicContract mlDsa65 A st })
    { code := Impl.MlDsa.RISCV64.PreparedKey.prepare Impl.MlDsa.RISCV64.Verify.prims mlDsa65 .verifying
      verified := Proof.MlDsa.RISCV64.PreparedKey.preparePublic_verified (.inr (.inl rfl)) }
    (by exact pubOut _ (.inr (.inl rfl))) sides.preparePublic65
    (hsat := by frame_sat)

theorem preparePublic65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.preparePublic65
      (preparePublicKeyMatrixContract mlDsa65 abi (1168 + 16)) 0 :=
  VerifiedScrubbed.post_mono preparePublic65V id fun _ _ _ _ _ _ h => Proof.MlDsa.Prepare.Prepared.public h

/-- `vg_mldsa65_prepare_signing_key_matrix`, with what the key's flag is. -/
theorem prepareSecret65V :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.prepareSecret65
      (Proof.MlDsa.Prepare.secretContract mlDsa65 abi (1184 + 16)) 0 :=
  framedScrubbedAll (W := 1184)
    (api := { prepareSecretKeyMatrix65Api with contracts := some fun A st => Proof.MlDsa.Prepare.secretContract mlDsa65 A st })
    { code := Impl.CallRa.RISCV64.callRa "vg_mldsa65_prepare_signing_key_matrix_core"
        (Impl.MlDsa.RISCV64.PreparedKey.prepare Impl.MlDsa.RISCV64.Verify.prims mlDsa65 .signing)
      verified := prepareCall_verified (.inr (.inl rfl)) (Proof.MlDsa.RISCV64.PreparedKey.prepareSecret_verified (.inr (.inl rfl)))
        (by lit_decide) _ }
    (by exact secOut _ (.inr (.inl rfl))) sides.prepareSecret65
    (hsat := by frame_sat)

theorem prepareSecret65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.prepareSecret65
      (prepareSecretKeyMatrixContract mlDsa65 abi (1184 + 16)) 0 :=
  VerifiedScrubbed.post_mono prepareSecret65V id fun _ _ _ _ _ _ h => Proof.MlDsa.Prepare.Prepared.secret h

/-- The flag of the private matrix key is public. -/
theorem prepareSecret65_public :
    (prepareSecretKeyMatrixOut mlDsa65).Of abi Impl.MlDsa.RISCV64.Fn.prepareSecret65
      (prepareSecretKeyMatrixContract mlDsa65 abi (1184 + 16)) :=
  Proof.MlDsa.Prepare.secret_public prepareSecret65V.verified

/-- `vg_mldsa87_prepare_verifying_key_matrix`, with what the key's flag is. -/
theorem preparePublic87V :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.preparePublic87
      (Proof.MlDsa.Prepare.publicContract mlDsa87 abi (1168 + 16)) 0 :=
  framedScrubbedAll (W := 1168)
    (api := { preparePublicKeyMatrix87Api with contracts := some fun A st => Proof.MlDsa.Prepare.publicContract mlDsa87 A st })
    { code := Impl.MlDsa.RISCV64.PreparedKey.prepare Impl.MlDsa.RISCV64.Verify.prims mlDsa87 .verifying
      verified := Proof.MlDsa.RISCV64.PreparedKey.preparePublic_verified (.inr (.inr rfl)) }
    (by exact pubOut _ (.inr (.inr rfl))) sides.preparePublic87
    (hsat := by frame_sat)

theorem preparePublic87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.preparePublic87
      (preparePublicKeyMatrixContract mlDsa87 abi (1168 + 16)) 0 :=
  VerifiedScrubbed.post_mono preparePublic87V id fun _ _ _ _ _ _ h => Proof.MlDsa.Prepare.Prepared.public h

/-- `vg_mldsa87_prepare_signing_key_matrix`, with what the key's flag is. -/
theorem prepareSecret87V :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.prepareSecret87
      (Proof.MlDsa.Prepare.secretContract mlDsa87 abi (1184 + 16)) 0 :=
  framedScrubbedAll (W := 1184)
    (api := { prepareSecretKeyMatrix87Api with contracts := some fun A st => Proof.MlDsa.Prepare.secretContract mlDsa87 A st })
    { code := Impl.CallRa.RISCV64.callRa "vg_mldsa87_prepare_signing_key_matrix_core"
        (Impl.MlDsa.RISCV64.PreparedKey.prepare Impl.MlDsa.RISCV64.Verify.prims mlDsa87 .signing)
      verified := prepareCall_verified (.inr (.inr rfl)) (Proof.MlDsa.RISCV64.PreparedKey.prepareSecret_verified (.inr (.inr rfl)))
        (by lit_decide) _ }
    (by exact secOut _ (.inr (.inr rfl))) sides.prepareSecret87
    (hsat := by frame_sat)

theorem prepareSecret87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.prepareSecret87
      (prepareSecretKeyMatrixContract mlDsa87 abi (1184 + 16)) 0 :=
  VerifiedScrubbed.post_mono prepareSecret87V id fun _ _ _ _ _ _ h => Proof.MlDsa.Prepare.Prepared.secret h

/-- The flag of the private matrix key is public. -/
theorem prepareSecret87_public :
    (prepareSecretKeyMatrixOut mlDsa87).Of abi Impl.MlDsa.RISCV64.Fn.prepareSecret87
      (prepareSecretKeyMatrixContract mlDsa87 abi (1184 + 16)) :=
  Proof.MlDsa.Prepare.secret_public prepareSecret87V.verified

theorem verify44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.verify44
      (Spec.MlDsa.verifyContract mlDsa44 abi (1184 + 16)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.verify44Api) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Verify.verify44
      verified := Proof.MlDsa.RISCV64.PreparedKey.verify44_verified }
    (by exact verifyOut mlDsa44 _) sides.verify44
    (hsat := by frame_sat)

theorem verifyPrepared44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.verifyPrepared44
      (Spec.MlDsa.matrixVerifyContract mlDsa44 abi (1184 + 16)) 32 :=
  framedScrubbedAll (api := (matrixVerifyApi mlDsa44 "mldsa44" "ML-DSA-44")) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Verify.verify44E .matrix
      verified := Proof.MlDsa.RISCV64.PreparedKey.verifyMatrix44_verified }
    (by exact preparedVerifyOut mlDsa44 _) sides.verifyPrepared44
    (hsat := ⟨_, Proof.MlDsa.RISCV64.PreparedKey.mvSat_pre (.inl rfl)⟩)

theorem verifyMessageCached44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.verifyMessageCached44
      (Spec.MlDsa.verifyMessageCachedContract mlDsa44 abi (1184 + 16)) 32 :=
  framedScrubbedAll (api := (verifyMessageCachedApi mlDsa44 "mldsa44" "ML-DSA-44")) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Message.verifyMessageCached (Spec.MlDsa.verify44Api.name ++ "_core")
        Impl.MlDsa.RISCV64.Verify.verify44 mlDsa44
      verified := Proof.MlDsa.RISCV64.Message.verifyMessageCached44_verified }
    (by exact verifyMessageCachedOut mlDsa44 _) sides.verifyMessageCached44
    (hsat := by exact ⟨_, Proof.MlDsa.RISCV64.Message.verifyMessageCached44_sat1200⟩)

theorem preparedVerifyMessage44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.preparedVerifyMessage44
      (Spec.MlDsa.matrixVerifyMessageContract mlDsa44 abi (1184 + 16)) 32 :=
  framedScrubbedAll (api := (matrixVerifyMessageApi mlDsa44 "mldsa44" "ML-DSA-44")) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Message.verifyMessageCached (s!"vg_{"mldsa44"}_verify_prepared_matrix" ++ "_core")
        (Impl.MlDsa.RISCV64.Verify.verify44E .matrix) mlDsa44 .matrix
      verified := Proof.MlDsa.RISCV64.Message.verifyMessagePrepared44_verified }
    (by exact preparedVerifyMessageOut mlDsa44 _) sides.preparedVerifyMessage44
    (hsat := by exact ⟨_, Proof.MlDsa.RISCV64.Message.mvpSat_pre1200 (p := mlDsa44) (.inl rfl)
          (publicMem_holds (m₀ := fun _ => 0) (by decide))⟩)

theorem verify65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.verify65
      (Spec.MlDsa.verifyContract mlDsa65 abi (1184 + 16)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.verify65Api) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Verify.verify65
      verified := Proof.MlDsa.RISCV64.PreparedKey.verify65_verified }
    (by exact verifyOut mlDsa65 _) sides.verify65
    (hsat := by frame_sat)

theorem verifyPrepared65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.verifyPrepared65
      (Spec.MlDsa.matrixVerifyContract mlDsa65 abi (1184 + 16)) 32 :=
  framedScrubbedAll (api := (matrixVerifyApi mlDsa65 "mldsa65" "ML-DSA-65")) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Verify.verify65E .matrix
      verified := Proof.MlDsa.RISCV64.PreparedKey.verifyMatrix65_verified }
    (by exact preparedVerifyOut mlDsa65 _) sides.verifyPrepared65
    (hsat := ⟨_, Proof.MlDsa.RISCV64.PreparedKey.mvSat_pre (.inr (.inl rfl))⟩)

theorem verifyMessageCached65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.verifyMessageCached65
      (Spec.MlDsa.verifyMessageCachedContract mlDsa65 abi (1184 + 16)) 32 :=
  framedScrubbedAll (api := (verifyMessageCachedApi mlDsa65 "mldsa65" "ML-DSA-65")) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Message.verifyMessageCached (Spec.MlDsa.verify65Api.name ++ "_core")
        Impl.MlDsa.RISCV64.Verify.verify65 mlDsa65
      verified := Proof.MlDsa.RISCV64.Message.verifyMessageCached65_verified }
    (by exact verifyMessageCachedOut mlDsa65 _) sides.verifyMessageCached65
    (hsat := by exact ⟨_, Proof.MlDsa.RISCV64.Message.verifyMessageCached65_sat1200⟩)

theorem preparedVerifyMessage65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.preparedVerifyMessage65
      (Spec.MlDsa.matrixVerifyMessageContract mlDsa65 abi (1184 + 16)) 32 :=
  framedScrubbedAll (api := (matrixVerifyMessageApi mlDsa65 "mldsa65" "ML-DSA-65")) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Message.verifyMessageCached (s!"vg_{"mldsa65"}_verify_prepared_matrix" ++ "_core")
        (Impl.MlDsa.RISCV64.Verify.verify65E .matrix) mlDsa65 .matrix
      verified := Proof.MlDsa.RISCV64.Message.verifyMessagePrepared65_verified }
    (by exact preparedVerifyMessageOut mlDsa65 _) sides.preparedVerifyMessage65
    (hsat := by exact ⟨_, Proof.MlDsa.RISCV64.Message.mvpSat_pre1200 (p := mlDsa65) (.inr (.inl rfl))
          (publicMem_holds (m₀ := fun _ => 0) (by decide))⟩)

theorem verify87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.verify87
      (Spec.MlDsa.verifyContract mlDsa87 abi (1184 + 16)) 32 :=
  framedScrubbedAll (api := Spec.MlDsa.verify87Api) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Verify.verify87
      verified := Proof.MlDsa.RISCV64.PreparedKey.verify87_verified }
    (by exact verifyOut mlDsa87 _) sides.verify87
    (hsat := by frame_sat)

theorem verifyPrepared87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.verifyPrepared87
      (Spec.MlDsa.matrixVerifyContract mlDsa87 abi (1184 + 16)) 32 :=
  framedScrubbedAll (api := (matrixVerifyApi mlDsa87 "mldsa87" "ML-DSA-87")) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Verify.verify87E .matrix
      verified := Proof.MlDsa.RISCV64.PreparedKey.verifyMatrix87_verified }
    (by exact preparedVerifyOut mlDsa87 _) sides.verifyPrepared87
    (hsat := ⟨_, Proof.MlDsa.RISCV64.PreparedKey.mvSat_pre (.inr (.inr rfl))⟩)

theorem verifyMessageCached87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.verifyMessageCached87
      (Spec.MlDsa.verifyMessageCachedContract mlDsa87 abi (1184 + 16)) 32 :=
  framedScrubbedAll (api := (verifyMessageCachedApi mlDsa87 "mldsa87" "ML-DSA-87")) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Message.verifyMessageCached (Spec.MlDsa.verify87Api.name ++ "_core")
        Impl.MlDsa.RISCV64.Verify.verify87 mlDsa87
      verified := Proof.MlDsa.RISCV64.Message.verifyMessageCached87_verified }
    (by exact verifyMessageCachedOut mlDsa87 _) sides.verifyMessageCached87
    (hsat := by exact ⟨_, Proof.MlDsa.RISCV64.Message.verifyMessageCached87_sat1200⟩)

theorem preparedVerifyMessage87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.preparedVerifyMessage87
      (Spec.MlDsa.matrixVerifyMessageContract mlDsa87 abi (1184 + 16)) 32 :=
  framedScrubbedAll (api := (matrixVerifyMessageApi mlDsa87 "mldsa87" "ML-DSA-87")) (W := 1184)
    { code := Impl.MlDsa.RISCV64.Message.verifyMessageCached (s!"vg_{"mldsa87"}_verify_prepared_matrix" ++ "_core")
        (Impl.MlDsa.RISCV64.Verify.verify87E .matrix) mlDsa87 .matrix
      verified := Proof.MlDsa.RISCV64.Message.verifyMessagePrepared87_verified }
    (by exact preparedVerifyMessageOut mlDsa87 _) sides.preparedVerifyMessage87
    (hsat := by exact ⟨_, Proof.MlDsa.RISCV64.Message.mvpSat_pre1200 (p := mlDsa87) (.inr (.inr rfl))
          (publicMem_holds (m₀ := fun _ => 0) (by decide))⟩)

/-! ## Deterministic signing

`vg_mldsa*_sign_message_deterministic` and
`vg_mldsa*_sign_message_prepared_deterministic_matrix`: the code of
`vg_mldsa*_sign_message` (or `_prepared_matrix`) with `setup` before its core, which
passes the address of the table of 32 zero bytes (`Det.zeroRnd`) as `rnd`
(`Proof/MlDsa/RISCV64/Deterministic.lean`). -/

open VG.Proof.MlDsa.Det (zeroRnd bytesAt_zero)

/-- The postcondition of signing a message, of the bytes it reads. -/
private def SignPost (p : Params) (sk msg ctx rnd sg sg' : List Byte) (r : BitVec 32) : Prop :=
  match formatMessage ctx msg with
  | none => r = 2 ∧ sg' = sg
  | some M' => Outcome (fun b => signInternal p b sk M' rnd) r sg'

/-- The prepared deterministic contract can be met. -/
theorem detPreparedSat {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {stack : Nat}
    (hst : stack = 1200 ∨ stack = 1200 + 16 := by decide) :
    ∃ s, (matrixSignMessageDeterministicContract p (abi.withConsts [zeroRnd]) stack).pre s := by
  have hs : (Proof.MlDsa.RISCV64.Message.signMessageEK p .matrix stack).pre
      (Proof.MlDsa.RISCV64.Message.mspSat p (secretMem p (fun _ => 0) 0x200000)) := by
    have hk := secretMem_holds (p := p) (m₀ := fun _ => 0) (key := 0x200000)
      (by rcases hp with rfl | rfl | rfl <;> decide)
    rcases hst with rfl | rfl
    · exact Proof.MlDsa.RISCV64.Message.mspSat_pre1200 hp hk
    · exact Proof.MlDsa.RISCV64.Message.mspSat_pre1216 hp hk
  simp only [Proof.MlDsa.RISCV64.Message.signMessageEK] at hs
  refine Proof.MlDsa.RISCV64.Det.sat_of_hed (k := ⟨.u64, matrixSecretKeyWords p⟩) (L := p.sigLen)
    (W := matrixMessageScratchWords p) hs (by show (0x10200 : BitVec 64).toNat % 64 = 0; decide) ?_
    (fun m' hm' h => SecretHolds.congr (p := p) (k := .matrix) (bytesAt_of (Nat.le_refl _)
      fun a ha => (hm' _ (List.mem_cons_self ..) a (by exact ha)).symm) h)
  intro R hR
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hp with rfl | rfl | rfl <;>
    rcases hR with rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide)

/-! ## Signing, wiping `scratch`

Each signing function calls its code, then zeroes the whole of `scratch` (`Fn.wiped`, `wipedV`): it meets the contract
with `scratch` left zero (`Proof.MlDsa.Sign.signContractK` and the like, `*V`), and so the registration's contract
(`*_scrubbed`), and what it leaves in `scratch` is public (`*_public`). -/

/-- `PreparedKey.matrix_sat` with the 32 more bytes of the frame that calls signing then wipes `scratch`, and with
the 16 more of a frame record. -/
theorem matrixWipedSat {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {stack : Nat}
    (hst : stack = 1200 ∨ stack = 1200 + 16 := by decide) :
    ∃ s, (matrixSignContract p RISCV64.abi stack).pre s := by
  refine ⟨Proof.MlDsa.RISCV64.PreparedKey.msSat p (matrixScratchWords p * 8), ?_⟩
  rcases hp3 with rfl | rfl | rfl <;> rcases hst with rfl | rfl
  all_goals
    sig_pre [matrixSignContract, matrixSignSig, RISCV64.abi, RISCV64.argRegs, Proof.MlDsa.RISCV64.PreparedKey.msSat]
    sig_and_intros
    all_goals first
      | exact Proof.MlDsa.secretMem_holds (by decide)
      | rfl
      | decide
      | exact Region.disjoint_of_sep (by decide)

open VG.Proof.MlDsa.Sign.Wiped (Reads Wipes) in
/-- Signing's code `body`, verified with 1168 bytes of stack, called by `Fn.wiped`, which then zeroes the `n` bytes of
`scratch`: verified with 1200, and with `post'`, `post` with those bytes zero. -/
theorem wipedV {sg : Sig} {pre : Curry (sg.words 64) (Mem → Prop)} {post post' : sg.Post 64}
    {leak : Option (Curry (sg.words 64) (Mem → List Nat))} {i k n : Nat} {name : String} {body : Prog isa}
    (h : Verified target body (sg.contract abi pre post true 1168 leak)) (hr : Reads 64 sg pre post leak)
    (hw : Wipes 64 sg post post' i k n) (hd : sdepth body ≤ 1168)
    (hsat : ∃ s, (sg.contract abi pre post' true 1200 leak).pre s)
    (hk : (sg.words 64).length ≤ 8 := by decide) (hl : Sig.noLists sg.params = true := by decide)
    (hn : n < 2 ^ 31 - 2048 := by decide) :
    Verified target (Impl.MlDsa.RISCV64.Fn.wiped (argRegs.getD i .a0) n name body)
      (sg.contract abi pre post' true 1200 leak) := by
  obtain ⟨ps₁, ps₂, nm, hps, hi⟩ := hw.params
  exact Verified.callWipe' (stack := 1168) h Proof.Zeroize.RISCV64.verified hk hl hps hi hw.le hn hd
    (by decide) (Nat.zero_le _) hr.onPre hr.onPost hw.out hw.wiped hsat hr.onLeak

open VG.Proof.MlDsa.Det (zeroRnd bytesAt_zero) in
/-- Code verified against `signMessageContractK`, with `setup` before it, is verified against
`signMessageDetContractK`: with `scratch` zeroed on return. -/
theorem detVerifiedK {p : Params} {c : Prog isa}
    (hv : Verified target c (Proof.MlDsa.Sign.signMessageContractK p (Proof.MlDsa.Sign.Wiped.messageZeros p) abi 1200))
    (hsat : ∃ s, (Proof.MlDsa.Sign.signMessageDetContractK p (Proof.MlDsa.Sign.Wiped.messageZeros p)
      (abi.withConsts [zeroRnd]) 1200).pre s) :
    Verified target (.seq (.block Impl.MlDsa.RISCV64.Deterministic.setup) c)
      (Proof.MlDsa.Sign.signMessageDetContractK p (Proof.MlDsa.Sign.Wiped.messageZeros p)
        (abi.withConsts [zeroRnd]) 1200) :=
  Proof.MlDsa.RISCV64.Det.verified (k := ⟨.u8, p.skLen⟩) (L := p.sigLen) (W := messageScratchWords p) hv
    (fun vs z m hl _ _ => by
      match_len vs, hl with
      | [_, _, _, _, _, _, _], _ => trivial)
    (fun vs z m m' r hl hz h => by
      match_len vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        have h' : SignPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m z 32)
          (Spec.Sha3.bytesAt m sg p.sigLen) (Spec.Sha3.bytesAt m' sg p.sigLen) r := h.1
        rw [bytesAt_zero hz] at h'
        exact ⟨h', h.2⟩)
    (fun vs z m hl hz => by
      match_len vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        show signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m z 32) =
          signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) deterministicRnd
        rw [bytesAt_zero hz]) hsat

open VG.Proof.MlDsa.Det (zeroRnd bytesAt_zero) in
/-- `detVerifiedK`, with a matrix key. -/
theorem detPreparedVerifiedK {p : Params} {c : Prog isa}
    (hv : Verified target c (Proof.MlDsa.Sign.matrixSignMessageContractK p
      (Proof.MlDsa.Sign.Wiped.matrixMessageZeros p) abi 1200))
    (hsat : ∃ s, (Proof.MlDsa.Sign.matrixSignMessageDetContractK p (Proof.MlDsa.Sign.Wiped.matrixMessageZeros p)
      (abi.withConsts [zeroRnd]) 1200).pre s) :
    Verified target (.seq (.block Impl.MlDsa.RISCV64.Deterministic.setup) c)
      (Proof.MlDsa.Sign.matrixSignMessageDetContractK p (Proof.MlDsa.Sign.Wiped.matrixMessageZeros p)
        (abi.withConsts [zeroRnd]) 1200) :=
  Proof.MlDsa.RISCV64.Det.verified (k := ⟨.u64, matrixSecretKeyWords p⟩) (L := p.sigLen)
    (W := matrixMessageScratchWords p) hv
    (fun vs z m hl _ h => by
      match_len vs, hl with
      | [_, _, _, _, _, _, _], _ => exact h)
    (fun vs z m m' r hl hz h => by
      match_len vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        have h' : SignPost p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m z 32)
          (Spec.Sha3.bytesAt m sg p.sigLen) (Spec.Sha3.bytesAt m' sg p.sigLen) r := h.1
        rw [bytesAt_zero hz] at h'
        exact ⟨h', h.2⟩)
    (fun vs z m hl hz => by
      match_len vs, hl with
      | [sk, msg, ml, ctx, cl, sg, sc], _ =>
        refine congrArg (matrixKeyLeak p.skLen m sk ++ ·) ?_
        show signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) (Spec.Sha3.bytesAt m z 32) =
          signMessageLeak p (Spec.Sha3.bytesAt m sk p.skLen) (Spec.Sha3.bytesAt m msg ((ArgWord.int abi.ptrBits).ofRaw ml).toNat)
          (Spec.Sha3.bytesAt m ctx ((ArgWord.int abi.ptrBits).ofRaw cl).toNat) deterministicRnd
        rw [bytesAt_zero hz]) hsat

open VG.Proof.MlDsa.Sign.Wiped
open VG.Proof.MlDsa.Det (zeroRnd)

section
variable (p : Params) (stack : Nat)

theorem signOutK :
    PostOut (Proof.MlDsa.Sign.signContractK p (signZeros p) RISCV64.abi stack) ((signSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain (sign_readsK p 64).onExit

theorem preparedSignOutK :
    PostOut (Proof.MlDsa.Sign.matrixSignContractK p (matrixSignZeros p) RISCV64.abi stack)
      ((matrixSignSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain (matrixSign_readsK p 64).onExit

theorem signMessageOutK :
    PostOut (Proof.MlDsa.Sign.signMessageContractK p (messageZeros p) RISCV64.abi stack)
      ((signMessageSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain (signMessage_readsK p 64).onExit

theorem preparedSignMessageOutK :
    PostOut (Proof.MlDsa.Sign.matrixSignMessageContractK p (matrixMessageZeros p) RISCV64.abi stack)
      ((matrixSignMessageSig p).retBits 64) :=
  postOut_of_local ScrubAbi.plain (matrixSignMessage_readsK p 64).onExit

theorem detSignMessageOutK :
    PostOut (Proof.MlDsa.Sign.signMessageDetContractK p (messageZeros p) (RISCV64.abi.withConsts [zeroRnd]) stack)
      ((signMessageDeterministicSig p).retBits 64) :=
  postOut_of_local (ScrubAbi.consts _) (signMessageDet_readsK p 64).onExit

theorem detPreparedSignMessageOutK :
    PostOut (Proof.MlDsa.Sign.matrixSignMessageDetContractK p (matrixMessageZeros p)
      (RISCV64.abi.withConsts [zeroRnd]) stack) ((matrixSignMessageDeterministicSig p).retBits 64) :=
  postOut_of_local (ScrubAbi.consts _) (matrixSignMessageDet_readsK p 64).onExit

end

theorem sign44V :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.sign44
      (Proof.MlDsa.Sign.signContractK mlDsa44 (signZeros mlDsa44) abi (1200 + 16)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.signApiK Spec.MlDsa.sign44Api mlDsa44 (signZeros mlDsa44)) (W := 1200)
    { code := Impl.MlDsa.RISCV64.Fn.wiped .a4 (8 * scratchWords mlDsa44) (Spec.MlDsa.sign44Api.name ++ "_core")
        Impl.MlDsa.RISCV64.Sign.sign44
      verified := wipedV Proof.MlDsa.RISCV64.PreparedKey.sign44_verified (sign_reads _ _) (sign_wipes _ _)
        (by lit_decide) (by frame_sat) }
    (by exact signOutK mlDsa44 _) sides.sign44
    (hsat := by frame_sat)

theorem sign44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.sign44 (Spec.MlDsa.signContract mlDsa44 abi (1200 + 16)) 32 :=
  VerifiedScrubbed.post_mono sign44V id fun _ _ _ _ _ _ _ _ h => h.1

theorem sign44_public :
    (signScratchOut mlDsa44).Of abi Impl.MlDsa.RISCV64.Fn.sign44 (Spec.MlDsa.signContract mlDsa44 abi (1200 + 16)) :=
  Proof.MlDsa.Sign.sign_public sign44V.verified

theorem signPrepared44V :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.signPrepared44
      (Proof.MlDsa.Sign.matrixSignContractK mlDsa44 (matrixSignZeros mlDsa44) abi (1200 + 16)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.matrixSignApiK (matrixSignApi mlDsa44 "mldsa44" "ML-DSA-44") mlDsa44
      (matrixSignZeros mlDsa44)) (W := 1200)
    { code := Impl.MlDsa.RISCV64.Fn.wiped .a4 (8 * matrixScratchWords mlDsa44) "vg_mldsa44_sign_prepared_matrix_core"
        (Impl.MlDsa.RISCV64.Sign.sign44E .matrix)
      verified := wipedV Proof.MlDsa.RISCV64.PreparedKey.signMatrix44_verified (matrixSign_reads _ _)
        (matrixSign_wipes _ _) (by lit_decide) (matrixWipedSat (.inl rfl)) }
    (by exact preparedSignOutK mlDsa44 _) sides.signPrepared44
    (hsat := matrixWipedSat (.inl rfl))

theorem signPrepared44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.signPrepared44
      (Spec.MlDsa.matrixSignContract mlDsa44 abi (1200 + 16)) 32 :=
  VerifiedScrubbed.post_mono signPrepared44V id fun _ _ _ _ _ _ _ _ h => h.1

theorem signPrepared44_public :
    (matrixSignScratchOut mlDsa44).Of abi Impl.MlDsa.RISCV64.Fn.signPrepared44
      (Spec.MlDsa.matrixSignContract mlDsa44 abi (1200 + 16)) :=
  Proof.MlDsa.Sign.matrixSign_public signPrepared44V.verified

/-- The message signing code, called then wiping `scratch`. -/
theorem signMessageCore44 :
    Verified target
      (Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * messageScratchWords mlDsa44) "vg_mldsa44_sign_message_core"
        (Impl.MlDsa.RISCV64.Message.signMessage (Spec.MlDsa.sign44Api.name ++ "_core")
          Impl.MlDsa.RISCV64.Sign.sign44 mlDsa44))
      (Proof.MlDsa.Sign.signMessageContractK mlDsa44 (messageZeros mlDsa44) abi 1200) :=
  wipedV Proof.MlDsa.RISCV64.Message.signMessage44_verified (signMessage_reads _ _) (signMessage_wipes _ _)
    (by lit_decide) (by frame_sat)

theorem signMessage44V :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.signMessage44
      (Proof.MlDsa.Sign.signMessageContractK mlDsa44 (messageZeros mlDsa44) abi (1200 + 16)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.signMessageApiK Spec.MlDsa.signMessage44Api mlDsa44
      (messageZeros mlDsa44)) (W := 1200)
    { code := Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * messageScratchWords mlDsa44) "vg_mldsa44_sign_message_core"
        (Impl.MlDsa.RISCV64.Message.signMessage (Spec.MlDsa.sign44Api.name ++ "_core")
          Impl.MlDsa.RISCV64.Sign.sign44 mlDsa44)
      verified := signMessageCore44 }
    (by exact signMessageOutK mlDsa44 _) sides.signMessage44
    (hsat := by frame_sat)

theorem signMessage44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.signMessage44
      (Spec.MlDsa.signMessageContract mlDsa44 abi (1200 + 16)) 32 :=
  VerifiedScrubbed.post_mono signMessage44V id fun _ _ _ _ _ _ _ _ _ _ _ h => h.1

theorem signMessage44_public :
    (signMessageScratchOut mlDsa44).Of abi Impl.MlDsa.RISCV64.Fn.signMessage44
      (Spec.MlDsa.signMessageContract mlDsa44 abi (1200 + 16)) :=
  Proof.MlDsa.Sign.signMessage_public signMessage44V.verified

/-- The message signing code with a matrix key, called then wiping `scratch`. -/
theorem preparedSignMessageCore44 :
    Verified target
      (Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * matrixMessageScratchWords mlDsa44)
        "vg_mldsa44_sign_message_prepared_matrix_core"
        (Impl.MlDsa.RISCV64.Message.signMessage (s!"vg_{"mldsa44"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.RISCV64.Sign.sign44E .matrix) mlDsa44 .matrix))
      (Proof.MlDsa.Sign.matrixSignMessageContractK mlDsa44 (matrixMessageZeros mlDsa44) abi 1200) :=
  wipedV Proof.MlDsa.RISCV64.Message.signMessagePrepared44_verified (matrixSignMessage_reads _ _)
    (matrixSignMessage_wipes _ _) (by lit_decide)
    ⟨_, Proof.MlDsa.RISCV64.Message.mspSat_pre1200 (.inl rfl) (secretMem_holds (m₀ := fun _ => 0) (by decide))⟩

theorem preparedSignMessage44V :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.preparedSignMessage44
      (Proof.MlDsa.Sign.matrixSignMessageContractK mlDsa44 (matrixMessageZeros mlDsa44) abi (1200 + 16)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.matrixSignMessageApiK (matrixSignMessageApi mlDsa44 "mldsa44" "ML-DSA-44")
      mlDsa44 (matrixMessageZeros mlDsa44)) (W := 1200)
    { code := Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * matrixMessageScratchWords mlDsa44)
        "vg_mldsa44_sign_message_prepared_matrix_core"
        (Impl.MlDsa.RISCV64.Message.signMessage (s!"vg_{"mldsa44"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.RISCV64.Sign.sign44E .matrix) mlDsa44 .matrix)
      verified := preparedSignMessageCore44 }
    (by exact preparedSignMessageOutK mlDsa44 _) sides.preparedSignMessage44
    (hsat := ⟨_, Proof.MlDsa.RISCV64.Message.mspSat_pre1216 (.inl rfl) (secretMem_holds (m₀ := fun _ => 0) (by decide))⟩)

theorem preparedSignMessage44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.preparedSignMessage44
      (Spec.MlDsa.matrixSignMessageContract mlDsa44 abi (1200 + 16)) 32 :=
  VerifiedScrubbed.post_mono preparedSignMessage44V id fun _ _ _ _ _ _ _ _ _ _ _ h => h.1

theorem preparedSignMessage44_public :
    (matrixSignMessageScratchOut mlDsa44).Of abi Impl.MlDsa.RISCV64.Fn.preparedSignMessage44
      (Spec.MlDsa.matrixSignMessageContract mlDsa44 abi (1200 + 16)) :=
  Proof.MlDsa.Sign.matrixSignMessage_public preparedSignMessage44V.verified

theorem signMessageDeterministic44V :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Deterministic.signMessage44
      (Proof.MlDsa.Sign.signMessageDetContractK mlDsa44 (messageZeros mlDsa44) (abi.withConsts [zeroRnd])
        (1200 + 16)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.signMessageDetApiK Spec.MlDsa.signMessageDeterministic44Api mlDsa44
      (messageZeros mlDsa44)) (W := 1200)
    { code := .seq (.block Impl.MlDsa.RISCV64.Deterministic.setup)
        (Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * messageScratchWords mlDsa44) "vg_mldsa44_sign_message_core"
          (Impl.MlDsa.RISCV64.Message.signMessage (Spec.MlDsa.sign44Api.name ++ "_core")
          Impl.MlDsa.RISCV64.Sign.sign44 mlDsa44))
      verified := detVerifiedK signMessageCore44 (by frame_sat) }
    (by exact detSignMessageOutK mlDsa44 _) sides.signMessageDeterministic44
    (hsat := by frame_sat)

theorem signMessageDeterministic44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Deterministic.signMessage44
      (Spec.MlDsa.signMessageDeterministicContract mlDsa44 (abi.withConsts [zeroRnd]) (1200 + 16)) 32 :=
  VerifiedScrubbed.post_mono signMessageDeterministic44V id fun _ _ _ _ _ _ _ _ _ _ h => h.1

theorem signMessageDeterministic44_public :
    (signMessageDeterministicScratchOut mlDsa44).Of (abi.withConsts [zeroRnd])
      Impl.MlDsa.RISCV64.Deterministic.signMessage44
      (Spec.MlDsa.signMessageDeterministicContract mlDsa44 (abi.withConsts [zeroRnd]) (1200 + 16)) :=
  Proof.MlDsa.Sign.signMessageDet_public signMessageDeterministic44V.verified

theorem preparedSignMessageDeterministic44V :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Deterministic.preparedSignMessage44
      (Proof.MlDsa.Sign.matrixSignMessageDetContractK mlDsa44 (matrixMessageZeros mlDsa44)
        (abi.withConsts [zeroRnd]) (1200 + 16)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.matrixSignMessageDetApiK
      Spec.MlDsa.matrixSignMessageDeterministic44Api mlDsa44 (matrixMessageZeros mlDsa44)) (W := 1200)
    { code := .seq (.block Impl.MlDsa.RISCV64.Deterministic.setup)
        (Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * matrixMessageScratchWords mlDsa44)
          "vg_mldsa44_sign_message_prepared_matrix_core"
          (Impl.MlDsa.RISCV64.Message.signMessage (s!"vg_{"mldsa44"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.RISCV64.Sign.sign44E .matrix) mlDsa44 .matrix))
      verified := detPreparedVerifiedK preparedSignMessageCore44 (detPreparedSat (.inl rfl)) }
    (by exact detPreparedSignMessageOutK mlDsa44 _)
    sides.preparedSignMessageDeterministic44
    (hsat := detPreparedSat (.inl rfl))

theorem preparedSignMessageDeterministic44_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Deterministic.preparedSignMessage44
      (Spec.MlDsa.matrixSignMessageDeterministicContract mlDsa44 (abi.withConsts [zeroRnd]) (1200 + 16)) 32 :=
  VerifiedScrubbed.post_mono preparedSignMessageDeterministic44V id fun _ _ _ _ _ _ _ _ _ _ h => h.1

theorem preparedSignMessageDeterministic44_public :
    (matrixSignMessageDeterministicScratchOut mlDsa44).Of (abi.withConsts [zeroRnd])
      Impl.MlDsa.RISCV64.Deterministic.preparedSignMessage44
      (Spec.MlDsa.matrixSignMessageDeterministicContract mlDsa44 (abi.withConsts [zeroRnd]) (1200 + 16)) :=
  Proof.MlDsa.Sign.matrixSignMessageDet_public preparedSignMessageDeterministic44V.verified

theorem sign65V :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.sign65
      (Proof.MlDsa.Sign.signContractK mlDsa65 (signZeros mlDsa65) abi (1200 + 16)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.signApiK Spec.MlDsa.sign65Api mlDsa65 (signZeros mlDsa65)) (W := 1200)
    { code := Impl.MlDsa.RISCV64.Fn.wiped .a4 (8 * scratchWords mlDsa65) (Spec.MlDsa.sign65Api.name ++ "_core")
        Impl.MlDsa.RISCV64.Sign.sign65
      verified := wipedV Proof.MlDsa.RISCV64.PreparedKey.sign65_verified (sign_reads _ _) (sign_wipes _ _)
        (by lit_decide) (by frame_sat) }
    (by exact signOutK mlDsa65 _) sides.sign65
    (hsat := by frame_sat)

theorem sign65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.sign65 (Spec.MlDsa.signContract mlDsa65 abi (1200 + 16)) 32 :=
  VerifiedScrubbed.post_mono sign65V id fun _ _ _ _ _ _ _ _ h => h.1

theorem sign65_public :
    (signScratchOut mlDsa65).Of abi Impl.MlDsa.RISCV64.Fn.sign65 (Spec.MlDsa.signContract mlDsa65 abi (1200 + 16)) :=
  Proof.MlDsa.Sign.sign_public sign65V.verified

theorem signPrepared65V :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.signPrepared65
      (Proof.MlDsa.Sign.matrixSignContractK mlDsa65 (matrixSignZeros mlDsa65) abi (1200 + 16)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.matrixSignApiK (matrixSignApi mlDsa65 "mldsa65" "ML-DSA-65") mlDsa65
      (matrixSignZeros mlDsa65)) (W := 1200)
    { code := Impl.MlDsa.RISCV64.Fn.wiped .a4 (8 * matrixScratchWords mlDsa65) "vg_mldsa65_sign_prepared_matrix_core"
        (Impl.MlDsa.RISCV64.Sign.sign65E .matrix)
      verified := wipedV Proof.MlDsa.RISCV64.PreparedKey.signMatrix65_verified (matrixSign_reads _ _)
        (matrixSign_wipes _ _) (by lit_decide) (matrixWipedSat (.inr (.inl rfl))) }
    (by exact preparedSignOutK mlDsa65 _) sides.signPrepared65
    (hsat := matrixWipedSat (.inr (.inl rfl)))

theorem signPrepared65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.signPrepared65
      (Spec.MlDsa.matrixSignContract mlDsa65 abi (1200 + 16)) 32 :=
  VerifiedScrubbed.post_mono signPrepared65V id fun _ _ _ _ _ _ _ _ h => h.1

theorem signPrepared65_public :
    (matrixSignScratchOut mlDsa65).Of abi Impl.MlDsa.RISCV64.Fn.signPrepared65
      (Spec.MlDsa.matrixSignContract mlDsa65 abi (1200 + 16)) :=
  Proof.MlDsa.Sign.matrixSign_public signPrepared65V.verified

/-- The message signing code, called then wiping `scratch`. -/
theorem signMessageCore65 :
    Verified target
      (Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * messageScratchWords mlDsa65) "vg_mldsa65_sign_message_core"
        (Impl.MlDsa.RISCV64.Message.signMessage (Spec.MlDsa.sign65Api.name ++ "_core")
          Impl.MlDsa.RISCV64.Sign.sign65 mlDsa65))
      (Proof.MlDsa.Sign.signMessageContractK mlDsa65 (messageZeros mlDsa65) abi 1200) :=
  wipedV Proof.MlDsa.RISCV64.Message.signMessage65_verified (signMessage_reads _ _) (signMessage_wipes _ _)
    (by lit_decide) (by frame_sat)

theorem signMessage65V :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.signMessage65
      (Proof.MlDsa.Sign.signMessageContractK mlDsa65 (messageZeros mlDsa65) abi (1200 + 16)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.signMessageApiK Spec.MlDsa.signMessage65Api mlDsa65
      (messageZeros mlDsa65)) (W := 1200)
    { code := Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * messageScratchWords mlDsa65) "vg_mldsa65_sign_message_core"
        (Impl.MlDsa.RISCV64.Message.signMessage (Spec.MlDsa.sign65Api.name ++ "_core")
          Impl.MlDsa.RISCV64.Sign.sign65 mlDsa65)
      verified := signMessageCore65 }
    (by exact signMessageOutK mlDsa65 _) sides.signMessage65
    (hsat := by frame_sat)

theorem signMessage65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.signMessage65
      (Spec.MlDsa.signMessageContract mlDsa65 abi (1200 + 16)) 32 :=
  VerifiedScrubbed.post_mono signMessage65V id fun _ _ _ _ _ _ _ _ _ _ _ h => h.1

theorem signMessage65_public :
    (signMessageScratchOut mlDsa65).Of abi Impl.MlDsa.RISCV64.Fn.signMessage65
      (Spec.MlDsa.signMessageContract mlDsa65 abi (1200 + 16)) :=
  Proof.MlDsa.Sign.signMessage_public signMessage65V.verified

/-- The message signing code with a matrix key, called then wiping `scratch`. -/
theorem preparedSignMessageCore65 :
    Verified target
      (Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * matrixMessageScratchWords mlDsa65)
        "vg_mldsa65_sign_message_prepared_matrix_core"
        (Impl.MlDsa.RISCV64.Message.signMessage (s!"vg_{"mldsa65"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.RISCV64.Sign.sign65E .matrix) mlDsa65 .matrix))
      (Proof.MlDsa.Sign.matrixSignMessageContractK mlDsa65 (matrixMessageZeros mlDsa65) abi 1200) :=
  wipedV Proof.MlDsa.RISCV64.Message.signMessagePrepared65_verified (matrixSignMessage_reads _ _)
    (matrixSignMessage_wipes _ _) (by lit_decide)
    ⟨_, Proof.MlDsa.RISCV64.Message.mspSat_pre1200 (.inr (.inl rfl)) (secretMem_holds (m₀ := fun _ => 0) (by decide))⟩

theorem preparedSignMessage65V :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.preparedSignMessage65
      (Proof.MlDsa.Sign.matrixSignMessageContractK mlDsa65 (matrixMessageZeros mlDsa65) abi (1200 + 16)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.matrixSignMessageApiK (matrixSignMessageApi mlDsa65 "mldsa65" "ML-DSA-65")
      mlDsa65 (matrixMessageZeros mlDsa65)) (W := 1200)
    { code := Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * matrixMessageScratchWords mlDsa65)
        "vg_mldsa65_sign_message_prepared_matrix_core"
        (Impl.MlDsa.RISCV64.Message.signMessage (s!"vg_{"mldsa65"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.RISCV64.Sign.sign65E .matrix) mlDsa65 .matrix)
      verified := preparedSignMessageCore65 }
    (by exact preparedSignMessageOutK mlDsa65 _) sides.preparedSignMessage65
    (hsat := ⟨_, Proof.MlDsa.RISCV64.Message.mspSat_pre1216 (.inr (.inl rfl)) (secretMem_holds (m₀ := fun _ => 0) (by decide))⟩)

theorem preparedSignMessage65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.preparedSignMessage65
      (Spec.MlDsa.matrixSignMessageContract mlDsa65 abi (1200 + 16)) 32 :=
  VerifiedScrubbed.post_mono preparedSignMessage65V id fun _ _ _ _ _ _ _ _ _ _ _ h => h.1

theorem preparedSignMessage65_public :
    (matrixSignMessageScratchOut mlDsa65).Of abi Impl.MlDsa.RISCV64.Fn.preparedSignMessage65
      (Spec.MlDsa.matrixSignMessageContract mlDsa65 abi (1200 + 16)) :=
  Proof.MlDsa.Sign.matrixSignMessage_public preparedSignMessage65V.verified

theorem signMessageDeterministic65V :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Deterministic.signMessage65
      (Proof.MlDsa.Sign.signMessageDetContractK mlDsa65 (messageZeros mlDsa65) (abi.withConsts [zeroRnd])
        (1200 + 16)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.signMessageDetApiK Spec.MlDsa.signMessageDeterministic65Api mlDsa65
      (messageZeros mlDsa65)) (W := 1200)
    { code := .seq (.block Impl.MlDsa.RISCV64.Deterministic.setup)
        (Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * messageScratchWords mlDsa65) "vg_mldsa65_sign_message_core"
          (Impl.MlDsa.RISCV64.Message.signMessage (Spec.MlDsa.sign65Api.name ++ "_core")
          Impl.MlDsa.RISCV64.Sign.sign65 mlDsa65))
      verified := detVerifiedK signMessageCore65 (by frame_sat) }
    (by exact detSignMessageOutK mlDsa65 _) sides.signMessageDeterministic65
    (hsat := by frame_sat)

theorem signMessageDeterministic65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Deterministic.signMessage65
      (Spec.MlDsa.signMessageDeterministicContract mlDsa65 (abi.withConsts [zeroRnd]) (1200 + 16)) 32 :=
  VerifiedScrubbed.post_mono signMessageDeterministic65V id fun _ _ _ _ _ _ _ _ _ _ h => h.1

theorem signMessageDeterministic65_public :
    (signMessageDeterministicScratchOut mlDsa65).Of (abi.withConsts [zeroRnd])
      Impl.MlDsa.RISCV64.Deterministic.signMessage65
      (Spec.MlDsa.signMessageDeterministicContract mlDsa65 (abi.withConsts [zeroRnd]) (1200 + 16)) :=
  Proof.MlDsa.Sign.signMessageDet_public signMessageDeterministic65V.verified

theorem preparedSignMessageDeterministic65V :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Deterministic.preparedSignMessage65
      (Proof.MlDsa.Sign.matrixSignMessageDetContractK mlDsa65 (matrixMessageZeros mlDsa65)
        (abi.withConsts [zeroRnd]) (1200 + 16)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.matrixSignMessageDetApiK
      Spec.MlDsa.matrixSignMessageDeterministic65Api mlDsa65 (matrixMessageZeros mlDsa65)) (W := 1200)
    { code := .seq (.block Impl.MlDsa.RISCV64.Deterministic.setup)
        (Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * matrixMessageScratchWords mlDsa65)
          "vg_mldsa65_sign_message_prepared_matrix_core"
          (Impl.MlDsa.RISCV64.Message.signMessage (s!"vg_{"mldsa65"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.RISCV64.Sign.sign65E .matrix) mlDsa65 .matrix))
      verified := detPreparedVerifiedK preparedSignMessageCore65 (detPreparedSat (.inr (.inl rfl))) }
    (by exact detPreparedSignMessageOutK mlDsa65 _)
    sides.preparedSignMessageDeterministic65
    (hsat := detPreparedSat (.inr (.inl rfl)))

theorem preparedSignMessageDeterministic65_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Deterministic.preparedSignMessage65
      (Spec.MlDsa.matrixSignMessageDeterministicContract mlDsa65 (abi.withConsts [zeroRnd]) (1200 + 16)) 32 :=
  VerifiedScrubbed.post_mono preparedSignMessageDeterministic65V id fun _ _ _ _ _ _ _ _ _ _ h => h.1

theorem preparedSignMessageDeterministic65_public :
    (matrixSignMessageDeterministicScratchOut mlDsa65).Of (abi.withConsts [zeroRnd])
      Impl.MlDsa.RISCV64.Deterministic.preparedSignMessage65
      (Spec.MlDsa.matrixSignMessageDeterministicContract mlDsa65 (abi.withConsts [zeroRnd]) (1200 + 16)) :=
  Proof.MlDsa.Sign.matrixSignMessageDet_public preparedSignMessageDeterministic65V.verified

theorem sign87V :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.sign87
      (Proof.MlDsa.Sign.signContractK mlDsa87 (signZeros mlDsa87) abi (1200 + 16)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.signApiK Spec.MlDsa.sign87Api mlDsa87 (signZeros mlDsa87)) (W := 1200)
    { code := Impl.MlDsa.RISCV64.Fn.wiped .a4 (8 * scratchWords mlDsa87) (Spec.MlDsa.sign87Api.name ++ "_core")
        Impl.MlDsa.RISCV64.Sign.sign87
      verified := wipedV Proof.MlDsa.RISCV64.PreparedKey.sign87_verified (sign_reads _ _) (sign_wipes _ _)
        (by lit_decide) (by frame_sat) }
    (by exact signOutK mlDsa87 _) sides.sign87
    (hsat := by frame_sat)

theorem sign87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.sign87 (Spec.MlDsa.signContract mlDsa87 abi (1200 + 16)) 32 :=
  VerifiedScrubbed.post_mono sign87V id fun _ _ _ _ _ _ _ _ h => h.1

theorem sign87_public :
    (signScratchOut mlDsa87).Of abi Impl.MlDsa.RISCV64.Fn.sign87 (Spec.MlDsa.signContract mlDsa87 abi (1200 + 16)) :=
  Proof.MlDsa.Sign.sign_public sign87V.verified

theorem signPrepared87V :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.signPrepared87
      (Proof.MlDsa.Sign.matrixSignContractK mlDsa87 (matrixSignZeros mlDsa87) abi (1200 + 16)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.matrixSignApiK (matrixSignApi mlDsa87 "mldsa87" "ML-DSA-87") mlDsa87
      (matrixSignZeros mlDsa87)) (W := 1200)
    { code := Impl.MlDsa.RISCV64.Fn.wiped .a4 (8 * matrixScratchWords mlDsa87) "vg_mldsa87_sign_prepared_matrix_core"
        (Impl.MlDsa.RISCV64.Sign.sign87E .matrix)
      verified := wipedV Proof.MlDsa.RISCV64.PreparedKey.signMatrix87_verified (matrixSign_reads _ _)
        (matrixSign_wipes _ _) (by lit_decide) (matrixWipedSat (.inr (.inr rfl))) }
    (by exact preparedSignOutK mlDsa87 _) sides.signPrepared87
    (hsat := matrixWipedSat (.inr (.inr rfl)))

theorem signPrepared87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.signPrepared87
      (Spec.MlDsa.matrixSignContract mlDsa87 abi (1200 + 16)) 32 :=
  VerifiedScrubbed.post_mono signPrepared87V id fun _ _ _ _ _ _ _ _ h => h.1

theorem signPrepared87_public :
    (matrixSignScratchOut mlDsa87).Of abi Impl.MlDsa.RISCV64.Fn.signPrepared87
      (Spec.MlDsa.matrixSignContract mlDsa87 abi (1200 + 16)) :=
  Proof.MlDsa.Sign.matrixSign_public signPrepared87V.verified

/-- The message signing code, called then wiping `scratch`. -/
theorem signMessageCore87 :
    Verified target
      (Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * messageScratchWords mlDsa87) "vg_mldsa87_sign_message_core"
        (Impl.MlDsa.RISCV64.Message.signMessage (Spec.MlDsa.sign87Api.name ++ "_core")
          Impl.MlDsa.RISCV64.Sign.sign87 mlDsa87))
      (Proof.MlDsa.Sign.signMessageContractK mlDsa87 (messageZeros mlDsa87) abi 1200) :=
  wipedV Proof.MlDsa.RISCV64.Message.signMessage87_verified (signMessage_reads _ _) (signMessage_wipes _ _)
    (by lit_decide) (by frame_sat)

theorem signMessage87V :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.signMessage87
      (Proof.MlDsa.Sign.signMessageContractK mlDsa87 (messageZeros mlDsa87) abi (1200 + 16)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.signMessageApiK Spec.MlDsa.signMessage87Api mlDsa87
      (messageZeros mlDsa87)) (W := 1200)
    { code := Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * messageScratchWords mlDsa87) "vg_mldsa87_sign_message_core"
        (Impl.MlDsa.RISCV64.Message.signMessage (Spec.MlDsa.sign87Api.name ++ "_core")
          Impl.MlDsa.RISCV64.Sign.sign87 mlDsa87)
      verified := signMessageCore87 }
    (by exact signMessageOutK mlDsa87 _) sides.signMessage87
    (hsat := by frame_sat)

theorem signMessage87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.signMessage87
      (Spec.MlDsa.signMessageContract mlDsa87 abi (1200 + 16)) 32 :=
  VerifiedScrubbed.post_mono signMessage87V id fun _ _ _ _ _ _ _ _ _ _ _ h => h.1

theorem signMessage87_public :
    (signMessageScratchOut mlDsa87).Of abi Impl.MlDsa.RISCV64.Fn.signMessage87
      (Spec.MlDsa.signMessageContract mlDsa87 abi (1200 + 16)) :=
  Proof.MlDsa.Sign.signMessage_public signMessage87V.verified

/-- The message signing code with a matrix key, called then wiping `scratch`. -/
theorem preparedSignMessageCore87 :
    Verified target
      (Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * matrixMessageScratchWords mlDsa87)
        "vg_mldsa87_sign_message_prepared_matrix_core"
        (Impl.MlDsa.RISCV64.Message.signMessage (s!"vg_{"mldsa87"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.RISCV64.Sign.sign87E .matrix) mlDsa87 .matrix))
      (Proof.MlDsa.Sign.matrixSignMessageContractK mlDsa87 (matrixMessageZeros mlDsa87) abi 1200) :=
  wipedV Proof.MlDsa.RISCV64.Message.signMessagePrepared87_verified (matrixSignMessage_reads _ _)
    (matrixSignMessage_wipes _ _) (by lit_decide)
    ⟨_, Proof.MlDsa.RISCV64.Message.mspSat_pre1200 (.inr (.inr rfl)) (secretMem_holds (m₀ := fun _ => 0) (by decide))⟩

theorem preparedSignMessage87V :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.preparedSignMessage87
      (Proof.MlDsa.Sign.matrixSignMessageContractK mlDsa87 (matrixMessageZeros mlDsa87) abi (1200 + 16)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.matrixSignMessageApiK (matrixSignMessageApi mlDsa87 "mldsa87" "ML-DSA-87")
      mlDsa87 (matrixMessageZeros mlDsa87)) (W := 1200)
    { code := Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * matrixMessageScratchWords mlDsa87)
        "vg_mldsa87_sign_message_prepared_matrix_core"
        (Impl.MlDsa.RISCV64.Message.signMessage (s!"vg_{"mldsa87"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.RISCV64.Sign.sign87E .matrix) mlDsa87 .matrix)
      verified := preparedSignMessageCore87 }
    (by exact preparedSignMessageOutK mlDsa87 _) sides.preparedSignMessage87
    (hsat := ⟨_, Proof.MlDsa.RISCV64.Message.mspSat_pre1216 (.inr (.inr rfl)) (secretMem_holds (m₀ := fun _ => 0) (by decide))⟩)

theorem preparedSignMessage87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Fn.preparedSignMessage87
      (Spec.MlDsa.matrixSignMessageContract mlDsa87 abi (1200 + 16)) 32 :=
  VerifiedScrubbed.post_mono preparedSignMessage87V id fun _ _ _ _ _ _ _ _ _ _ _ h => h.1

theorem preparedSignMessage87_public :
    (matrixSignMessageScratchOut mlDsa87).Of abi Impl.MlDsa.RISCV64.Fn.preparedSignMessage87
      (Spec.MlDsa.matrixSignMessageContract mlDsa87 abi (1200 + 16)) :=
  Proof.MlDsa.Sign.matrixSignMessage_public preparedSignMessage87V.verified

theorem signMessageDeterministic87V :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Deterministic.signMessage87
      (Proof.MlDsa.Sign.signMessageDetContractK mlDsa87 (messageZeros mlDsa87) (abi.withConsts [zeroRnd])
        (1200 + 16)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.signMessageDetApiK Spec.MlDsa.signMessageDeterministic87Api mlDsa87
      (messageZeros mlDsa87)) (W := 1200)
    { code := .seq (.block Impl.MlDsa.RISCV64.Deterministic.setup)
        (Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * messageScratchWords mlDsa87) "vg_mldsa87_sign_message_core"
          (Impl.MlDsa.RISCV64.Message.signMessage (Spec.MlDsa.sign87Api.name ++ "_core")
          Impl.MlDsa.RISCV64.Sign.sign87 mlDsa87))
      verified := detVerifiedK signMessageCore87 (by frame_sat) }
    (by exact detSignMessageOutK mlDsa87 _) sides.signMessageDeterministic87
    (hsat := by frame_sat)

theorem signMessageDeterministic87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Deterministic.signMessage87
      (Spec.MlDsa.signMessageDeterministicContract mlDsa87 (abi.withConsts [zeroRnd]) (1200 + 16)) 32 :=
  VerifiedScrubbed.post_mono signMessageDeterministic87V id fun _ _ _ _ _ _ _ _ _ _ h => h.1

theorem signMessageDeterministic87_public :
    (signMessageDeterministicScratchOut mlDsa87).Of (abi.withConsts [zeroRnd])
      Impl.MlDsa.RISCV64.Deterministic.signMessage87
      (Spec.MlDsa.signMessageDeterministicContract mlDsa87 (abi.withConsts [zeroRnd]) (1200 + 16)) :=
  Proof.MlDsa.Sign.signMessageDet_public signMessageDeterministic87V.verified

theorem preparedSignMessageDeterministic87V :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Deterministic.preparedSignMessage87
      (Proof.MlDsa.Sign.matrixSignMessageDetContractK mlDsa87 (matrixMessageZeros mlDsa87)
        (abi.withConsts [zeroRnd]) (1200 + 16)) 32 :=
  framedScrubbedAll (api := Proof.MlDsa.Sign.matrixSignMessageDetApiK
      Spec.MlDsa.matrixSignMessageDeterministic87Api mlDsa87 (matrixMessageZeros mlDsa87)) (W := 1200)
    { code := .seq (.block Impl.MlDsa.RISCV64.Deterministic.setup)
        (Impl.MlDsa.RISCV64.Fn.wiped .a7 (8 * matrixMessageScratchWords mlDsa87)
          "vg_mldsa87_sign_message_prepared_matrix_core"
          (Impl.MlDsa.RISCV64.Message.signMessage (s!"vg_{"mldsa87"}_sign_prepared_matrix" ++ "_core")
          (Impl.MlDsa.RISCV64.Sign.sign87E .matrix) mlDsa87 .matrix))
      verified := detPreparedVerifiedK preparedSignMessageCore87 (detPreparedSat (.inr (.inr rfl))) }
    (by exact detPreparedSignMessageOutK mlDsa87 _)
    sides.preparedSignMessageDeterministic87
    (hsat := detPreparedSat (.inr (.inr rfl)))

theorem preparedSignMessageDeterministic87_scrubbed :
    VerifiedScrubbed target Impl.MlDsa.RISCV64.Deterministic.preparedSignMessage87
      (Spec.MlDsa.matrixSignMessageDeterministicContract mlDsa87 (abi.withConsts [zeroRnd]) (1200 + 16)) 32 :=
  VerifiedScrubbed.post_mono preparedSignMessageDeterministic87V id fun _ _ _ _ _ _ _ _ _ _ h => h.1

theorem preparedSignMessageDeterministic87_public :
    (matrixSignMessageDeterministicScratchOut mlDsa87).Of (abi.withConsts [zeroRnd])
      Impl.MlDsa.RISCV64.Deterministic.preparedSignMessage87
      (Spec.MlDsa.matrixSignMessageDeterministicContract mlDsa87 (abi.withConsts [zeroRnd]) (1200 + 16)) :=
  Proof.MlDsa.Sign.matrixSignMessageDet_public preparedSignMessageDeterministic87V.verified

end VG.Proof.MlDsa.RISCV64.Scrub
