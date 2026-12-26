module

public import VerifiedGarbage.Proof.Dsa.RISCV64.Prime.CT
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.ConstMem
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.RISCV64.RelCT
import VerifiedGarbage.Proof.Framework.RISCV64.CallAny
import VerifiedGarbage.Proof.Framework.RISCV64.Keep
import VerifiedGarbage.Proof.Framework.RISCV64.RegUpd
import VerifiedGarbage.Proof.Bignum.RISCV64.Run
meta import VerifiedGarbage.Proof.Bignum.RISCV64.Run
meta import VerifiedGarbage.Impl.Dsa.RISCV64.ProbablePrime
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
import VerifiedGarbage.Proof.Dsa.Arithmetic
import VerifiedGarbage.Proof.Dsa.BitLengthBounds
import VerifiedGarbage.Proof.RsaKeyGen.TrialTable32

-- separate module: the probable-prime tests' contract, which builds beside the search's proofs, both of which the search's instances import

/-!
# DSA's probable-prime test on RISC-V: verified

The test every width calls, `vg_dsa_probable_prime`, meets `sk`: from
`CIn` of one of DSA's widths (its parameters in `a5`–`a7`, 496 bytes of
stack, of which the round uses 96) and the table, `COut` (`sk_ok`, from
`code_ok`), in constant time (`sk_ct`, from `code_ct`). A per-width
function, `vg_dsa_probable_prime_{bits}`, pushes a frame of 16 bytes for
its return address, sets the parameters (`args_ok`) and calls it by `sk`
(`code_wp`, `code_ct'`): the test starts in a state that meets `CIn`, with
the frame's bytes apart from `ws`, the tape and `used` (`entry_p0`).
`correct`: the contract's postcondition (with the table, `abi.withConsts`,
and 512 bytes of stack). `constantTime`: the contract's public data (the
arguments, the stack pointer, the candidate, the tape's octets and the
table's address) giving the same `PD` in both runs. `satisfiable`: an
all-ones candidate and an empty tape. `verified`; `stack_le`: the code
uses at most the contract's stack.
-/

@[expose] public section

namespace VG.Proof.Dsa.RISCV64.Prime
open VG VG.RISCV64
open VG.Impl.Dsa.RISCV64.ProbablePrime
open VG.Proof.MillerRabin.RISCV64 (RoundImpl)
open VG.Proof.RsaPkcs1Sig.RISCV64 (Two two_post two_taint)
open VG.Impl.RsaKeyGen (TrialTable32.symbol)

/-- The contract, with the table. -/
abbrev contract (bits : Nat) : Contract isa :=
  Proof.Dsa.ProbablePrime.contract (layout bits) (abi.withConsts VG.Impl.RsaKeyGen.TrialTable32.consts) 512

theorem consts_eq : VG.Impl.RsaKeyGen.TrialTable32.consts =
    [(VG.Impl.RsaKeyGen.TrialTable32.symbol, VG.Impl.RsaKeyGen.TrialTable32.packed)] := rfl

theorem packed_regions (f : String → Addr) :
    Abi.constRegions f [(VG.Impl.RsaKeyGen.TrialTable32.symbol, VG.Impl.RsaKeyGen.TrialTable32.packed)] =
      [⟨f VG.Impl.RsaKeyGen.TrialTable32.symbol, 8192⟩] := by
  rw [Abi.constRegions_cons, Abi.constRegions_nil, VG.Proof.RsaKeyGen.TrialTable32.packed_length]

/-! ## The test every width calls -/

/-- The contract of `vg_dsa_probable_prime`, which only the per-width
functions call: `CIn` of one of DSA's widths, with the table. -/
def sk : Contract isa where
  pre s := ∃ bits, Bits bits ∧ CIn bits s ∧ Tab s
  post s s' := ∀ bits, Bits bits → CIn bits s → COut bits s s'
  pub s₁ s₂ := ∃ bits d, P0 bits d s₁ ∧ P0 bits d s₂

/-- The parameters in `a6` tell the widths apart. -/
theorem bits_unique {b₁ b₂ : Nat} {s : State} (h₁ : Bits b₁) (h₂ : Bits b₂) (c₁ : CIn b₁ s) (c₂ : CIn b₂ s) :
    b₁ = b₂ := by
  have e := c₁.a6.symm.trans c₂.a6
  rcases h₁ with rfl | rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | exact absurd e (by decide)

/-- The test leaves `s0` alone, as the round does. -/
theorem shared_noFp (Ri : RoundImpl) : noFp (shared Ri.name Ri.code) = true := by
  have h : noFp (shared "" (.block [])) = true := by lit_decide
  have hv := Ri.noFp
  simp only [noFp, shared, body, Impl.MillerRabin.RISCV64.Blinded.millerRabin, Impl.MillerRabin.RISCV64.Blinded.draw,
    Impl.MillerRabin.RISCV64.Blinded.round, Impl.MillerRabin.RISCV64.Search.roundCall, Code.all, Bool.and_eq_true,
    List.all_nil, true_and] at h hv ⊢
  simp only [hv, true_and]
  exact h

theorem sk_ok (Ri : RoundImpl) :
    ∀ s, sk.pre s → ∃ t s', Exec isa (shared Ri.name Ri.code) s t s' ∧ abiPreserved s s' ∧ sk.post s s' := by
  rintro s ⟨bits, hb, h, hk⟩
  obtain ⟨t, s', he, hc⟩ := code_ok Ri hb h hk
  exact ⟨t, s', he, hc.abi.of_fp (Exec.fp (shared_noFp Ri) he), fun b' hb' h' => bits_unique hb hb' h h' ▸ hc⟩

theorem sk_ct (Ri : RoundImpl) : ConstantTime isa sk.pre sk.pub (shared Ri.name Ri.code) :=
  RelCT.constantTime (Q := fun _ _ => True) fun s₁ s₂ t₁ t₂ s₁' s₂' ⟨_, _, bits, d, p₁, p₂⟩ e₁ e₂ =>
    code_ct Ri (bits := bits) s₁ s₂ t₁ t₂ s₁' s₂' ⟨d, p₁, p₂⟩ e₁ e₂

/-- The test uses the stack of the round it calls. -/
theorem shared_stack (name : String) (rc : Prog isa) : sdepth (shared name rc) ≤ sdepth rc := by
  simp only [shared, body, loadC, exit, sdepth, VG.Impl.MillerRabin.RISCV64.Blinded.millerRabin,
    VG.Impl.MillerRabin.RISCV64.Blinded.draw, VG.Impl.MillerRabin.RISCV64.Blinded.round,
    VG.Impl.RsaKeyGen.RISCV64.Trial.trial, VG.Impl.MillerRabin.RISCV64.Search.roundCall, Nat.max_le,
    Nat.zero_le, Nat.le_refl, true_and, and_true]
  have z : ∀ c, sdepth c = 0 → sdepth c ≤ sdepth rc := fun _ h => h ▸ Nat.zero_le _
  exact ⟨z _ (by decide), z _ (by decide), z _ (by decide), z _ (by decide), z _ (by decide), z _ (by decide)⟩

/-! ## The per-width functions -/

/-- The 512 bytes of stack of the per-width functions' contract. -/
abbrev wS (s : State) : Region := ⟨s.sp - 512#64, 512⟩

/-- The precondition of the per-width functions' contract. -/
structure WIn (bits : Nat) (s : State) : Prop where
  sp16 : s.sp.toNat % 16 = 0
  spLo : 512 ≤ s.sp.toNat
  rd : cR s ∈ s.rd
  wr : s.wr = [cW s, cU s]
  wR : (cW s).Disjoint (cR s)
  wU : (cW s).Disjoint (cU s)
  rU : (cR s).Disjoint (cU s)
  sW : (wS s).Disjoint (cW s)
  sR : (wS s).Disjoint (cR s)
  sU : (wS s).Disjoint (cU s)
  fw : (s.gpr .a0).toNat + (s.gpr .a1).toNat * 8 ≤ 2 ^ 64
  fr : (s.gpr .a2).toNat + (s.gpr .a3).toNat ≤ 2 ^ 64
  fu : (s.gpr .a4).toNat + 8 ≤ 2 ^ 64
  size : keyOff + 8 * keyWords bits ≤ 8 * (s.gpr .a1).toNat
  odd : Proof.Dsa.ProbablePrime.candidateAt (layout bits) s.mem (s.gpr .a0) % 2 = 1
  bl : Spec.Dsa.bitLength (Proof.Dsa.ProbablePrime.candidateAt (layout bits) s.mem (s.gpr .a0)) = bits
  alW : (s.gpr .a0).toNat % 8 = 0
  alU : (s.gpr .a4).toNat % 8 = 0

theorem win_of_pre (bits : Nat) (s : State) (h : (Proof.Dsa.ProbablePrime.contract (layout bits) abi 512).pre s) :
    WIn bits s := by
  sig_pre [Proof.Dsa.ProbablePrime.contract, Proof.Dsa.ProbablePrime.sig, abi, argRegs] at h
  obtain ⟨sp16, spLo, rd, wr, wR, wU, rU, sW, sR, sU, fw, fr, fu, size, odd, bl, alW, alU⟩ := h
  exact ⟨sp16, spLo, by rw [rd]; exact List.mem_singleton_self _, wr, wR, wU, rU, sW, sR, sU, fw, fr, fu, size,
    odd, bl, alW, alU⟩

/-- `WIn` of the state without the table's region gives it of the state. -/
theorem WIn.ofStrip {bits : Nat} {σ : State} (h : WIn bits (stripConsts K σ)) : WIn bits σ :=
  ⟨h.sp16, h.spLo, List.mem_of_mem_take h.rd, h.wr, h.wR, h.wU, h.rU, h.sW, h.sR, h.sU, h.fw, h.fr, h.fu, h.size,
    h.odd, h.bl, h.alW, h.alU⟩

theorem pre_of {bits : Nat} {s : State} (hs : (contract bits).pre s) : WIn bits s ∧ ConstsOk K 512 s := by
  unfold contract Proof.Dsa.ProbablePrime.contract at hs
  rw [consts_eq] at hs
  obtain ⟨hp, hk⟩ := pre_consts.mp hs
  exact ⟨WIn.ofStrip (win_of_pre bits _ hp), hk⟩

/-- A per-width function's start, with public data `d`. -/
structure W0 (bits : Nat) (d : PD) (σ : State) : Prop where
  hb : Bits bits
  win : WIn bits σ
  hk : ConstsOk K 512 σ
  a0 : σ.gpr .a0 = d.a0
  a1 : σ.gpr .a1 = d.a1
  a2 : σ.gpr .a2 = d.a2
  a3 : σ.gpr .a3 = d.a3
  a4 : σ.gpr .a4 = d.a4
  sp : σ.sp = d.sp
  T : σ.syms TrialTable32.symbol = d.T
  c : cand bits σ = d.c
  tape : tape σ = d.tape

/-- After the parameters, from the state `σ` the frame was pushed from. -/
structure AF (bits : Nat) (σ c : State) : Prop where
  a5 : c.gpr .a5 = BitVec.ofNat 64 (words bits)
  a6 : c.gpr .a6 = BitVec.ofNat 64 (len bits)
  a7 : c.gpr .a7 = BitVec.ofNat 64 (count bits + checks bits)
  gpr : ∀ r, r ∉ [.a5, .a6, .a7] → c.gpr r = σ.gpr r
  mem : c.mem = σ.mem.write (σ.sp - 16 + 8) 8 (σ.gpr .ra)
  sp : c.sp = σ.sp - 16
  rd : c.rd = σ.rd
  wr : c.wr = ⟨σ.sp - 16, 16⟩ :: σ.wr
  syms : c.syms = σ.syms

theorem args_ok {bits : Nat} (hb : Bits bits) (σ : State) :
    WP isa (.block (args bits)) (pushed .ra σ) (AF bits σ) := by
  obtain hw : words bits < 2048 := by rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain hl : len bits < 2048 := by rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain hc : count bits + checks bits < 2048 := by rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
  refine wp_sp_syms (WP.mono (WP.keep [.a5, .a6, .a7] (Q := fun (c : State) =>
      c.gpr .a5 = BitVec.ofNat 64 (words bits) ∧ c.gpr .a6 = BitVec.ofNat 64 (len bits) ∧
      c.gpr .a7 = BitVec.ofNat 64 (count bits + checks bits) ∧ c.mem = (pushed .ra σ).mem)
    (by simp only [args]; brun [hw, hl, hc]) (by rfl) (by rfl)) fun c ⟨⟨c5, c6, c7, cm⟩, kc⟩ csp csy =>
    ⟨c5, c6, c7, fun r hr => kc.gpr hr, cm, csp, kc.2.1, kc.2.2, csy⟩)

/-- The state the test starts in. -/
abbrev entry (σ c : State) : State := c.callEntry.withRegions σ.rd [cW σ, cU σ]

/-- The public data of the test, from a per-width function's. -/
def dE (d : PD) : PD := { d with sp := d.sp - 16 }

theorem slot_sub (σ : State) (h : 512 ≤ σ.sp.toNat) : Region.Sub ⟨σ.sp - 16, 16⟩ (wS σ) := by
  intro x hx
  simp only [Region.Contains] at hx ⊢
  have e : x - (σ.sp - 512#64) = (x - (σ.sp - 16)) + 496#64 := by bv_omega
  rw [e, BitVec.toNat_add]
  have := (x - (σ.sp - 16)).isLt
  simp only [BitVec.toNat_ofNat] at *
  omega

theorem stk_sub (σ : State) (h : 512 ≤ σ.sp.toNat) : Region.Sub ⟨σ.sp - 16 - 496#64, 496⟩ (wS σ) := by
  intro x hx
  simp only [Region.Contains] at hx ⊢
  rw [show σ.sp - 16 - 496#64 = σ.sp - 512#64 by bv_omega] at hx
  omega

theorem below_sub' (σ : State) (h : 512 ≤ σ.sp.toNat) {n : Nat} (hn : n ≤ 496) :
    Region.Sub (below (σ.sp - 16) n) (wS σ) := by
  intro x hx
  simp only [Region.Contains] at hx ⊢
  have e : x - (σ.sp - 512#64) = (x - (σ.sp - 16 - BitVec.ofNat 64 n)) + BitVec.ofNat 64 (496 - n) := by
    have : BitVec.ofNat 64 (496 - n) = 496#64 - BitVec.ofNat 64 n := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.toNat_sub]; omega
    rw [this]; bv_omega
  rw [e, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat] at *
  omega

theorem covers_mem {rs rs' : List Region} (h : ∀ r ∈ rs, r ∈ rs') : Covers rs rs' :=
  fun _ _ ⟨r, hr, hc⟩ => ⟨r, h r hr, hc⟩

/-- A byte of `ws`, the tape or `used` is not in the stack. -/
theorem byte_eq {bits : Nat} {σ : State} (h : WIn bits σ) {m m' : Mem} {rs : List Region} (hf : Frame rs m m')
    (hrs : ∀ r ∈ rs, Region.Sub r (wS σ)) {x : Addr}
    (hx : (cW σ).Contains x 1 ∨ (cR σ).Contains x 1 ∨ (cU σ).Contains x 1) : m' x = m x :=
  hf x fun r hr hc => by
    rcases hx with hx | hx | hx
    · exact h.sW x (hrs r hr x hc) hx
    · exact h.sR x (hrs r hr x hc) hx
    · exact h.sU x (hrs r hr x hc) hx

/-- The candidate and the tape do not change. -/
theorem cand_tape {bits : Nat} {σ : State} (hb : Bits bits) (h : WIn bits σ) {m : Mem} {rs : List Region}
    (hf : Frame rs σ.mem m) (hrs : ∀ r ∈ rs, Region.Sub r (wS σ)) :
    Proof.Dsa.ProbablePrime.candidateAt (layout bits) m (σ.gpr .a0) = cand bits σ ∧
      Spec.Rsa.bytesAt m (σ.gpr .a2) (σ.gpr .a3).toNat = tape σ := by
  obtain hs := shape_of hb
  have hsz := h.size
  have hfw := h.fw
  have hfr := h.fr
  refine ⟨?_, ?_⟩
  · simp only [cand, Proof.Dsa.ProbablePrime.candidateAt, Spec.Rsa.bytesAt]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    have : i < 384 := by simp only [layout] at hi; have := hs.hlenw; have := hs.w48; rw [hs.hlen] at *; omega
    refine byte_eq h hf hrs (.inl ?_)
    simp only [layout, BitVec.add_zero, Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; simp only [keyOff] at hsz; omega
  · simp only [tape, Spec.Rsa.bytesAt]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    refine byte_eq h hf hrs (.inr (.inl ?_))
    simp only [Region.Contains, Offset.add_sub_cancel_left, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem push_frame {σ c : State} {bits : Nat} (hlo : 512 ≤ σ.sp.toNat) (af : AF bits σ c) :
    Frame [⟨σ.sp - 16, 16⟩] σ.mem c.mem := by
  rw [af.mem]
  refine Frame.write (Frame.refl _ _) (List.mem_singleton_self _) _ ?_
  simp only [Region.Contains]
  rw [show σ.sp - 16 + 8 - (σ.sp - 16) = BitVec.ofNat 64 8 by bv_omega]
  decide

/-- The test's start meets its precondition, with the public data of the
per-width function's. -/
theorem entry_p0 {bits : Nat} {d : PD} {σ c : State} (w : W0 bits d σ) (af : AF bits σ c) :
    P0 bits (dE d) (entry σ c) := by
  obtain h := w.win
  have hlo := h.spLo
  have h16 := h.sp16
  obtain eg : ∀ r, r ∉ linkRegs → r ∉ [.a5, .a6, .a7] → (entry σ c).gpr r = σ.gpr r := fun r h₁ h₂ => by
    rw [State.withRegions_gpr, c.callEntry_gpr h₁, af.gpr r h₂]
  obtain e0 := eg .a0 (by decide) (by decide)
  obtain e1 := eg .a1 (by decide) (by decide)
  obtain e2 := eg .a2 (by decide) (by decide)
  obtain e3 := eg .a3 (by decide) (by decide)
  obtain e4 := eg .a4 (by decide) (by decide)
  obtain esp : (entry σ c).sp = σ.sp - 16 := af.sp
  obtain hW : cW (entry σ c) = cW σ := by simp only [cW, e0, e1]
  obtain hR : cR (entry σ c) = cR σ := by simp only [cR, e2, e3]
  obtain hU : cU (entry σ c) = cU σ := by simp only [cU, e4]
  obtain hS : Region.Sub (cS (entry σ c)) (wS σ) := by simp only [cS, esp]; exact stk_sub σ hlo
  obtain sl := slot_sub σ hlo
  obtain hf : Frame [⟨σ.sp - 16, 16⟩] σ.mem c.mem := push_frame hlo af
  obtain hrs : ∀ r ∈ [(⟨σ.sp - 16, 16⟩ : Region)], Region.Sub r (wS σ) := fun r hr => by
    rw [List.mem_singleton] at hr; subst hr; exact sl
  obtain ⟨hc, ht⟩ := cand_tape w.hb h hf hrs
  obtain hspv : (σ.sp - 16).toNat = σ.sp.toNat - 16 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; show 16 ≤ σ.sp.toNat; omega)]; rfl
  obtain tb := tab_of w.hk
  obtain esy : (entry σ c).syms = σ.syms := af.syms
  obtain hreg : constRegs K σ = [⟨σ.syms TrialTable32.symbol, 8192⟩] := by
    simp only [constRegs, consts_eq, packed_regions]
  obtain hT : Region.Disjoint ⟨σ.syms TrialTable32.symbol, 8 * 1024⟩ (wS σ) :=
    (w.hk.2.2.1 _ (by rw [hreg]; exact List.mem_singleton_self _)).2.2 _ (List.mem_singleton_self _)
  have hfit := tb.fit
  refine ⟨w.hb, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨by rw [esy]; exact tb.fit, by rw [esy]; exact tb.al, by rw [esy]; exact tb.rd, fun i hi => ?_,
      fun r hr => by rw [esy]; exact tb.wr r (by rw [h.wr]; exact hr)⟩,
    e0.trans w.a0, e1.trans w.a1, e2.trans w.a2, e3.trans w.a3, e4.trans w.a4,
    by rw [esp, w.sp]; rfl, by rw [esy]; exact w.T, ?_, ?_⟩
  · rw [esp, hspv]; omega
  · rw [esp, hspv]; omega
  · rw [hR]; exact h.rd
  · rw [hW, hU]; rfl
  · rw [hW, hR]; exact h.wR
  · rw [hW, hU]; exact h.wU
  · rw [hR, hU]; exact h.rU
  · rw [hW]; exact h.sW.sub_left hS
  · rw [hR]; exact h.sR.sub_left hS
  · rw [hU]; exact h.sU.sub_left hS
  · rw [e0, e1]; exact h.fw
  · rw [e2, e3]; exact h.fr
  · rw [e4]; exact h.fu
  · rw [e1]; exact h.size
  · show Proof.Dsa.ProbablePrime.candidateAt (layout bits) c.mem ((entry σ c).gpr .a0) % 2 = 1
    rw [e0, hc]; exact h.odd
  · show Spec.Dsa.bitLength (Proof.Dsa.ProbablePrime.candidateAt (layout bits) c.mem ((entry σ c).gpr .a0)) = bits
    rw [e0, hc]; exact h.bl
  · rw [e0]; exact h.alW
  · rw [e4]; exact h.alU
  · rw [State.withRegions_gpr, c.callEntry_gpr (by decide), af.a5]
  · rw [State.withRegions_gpr, c.callEntry_gpr (by decide), af.a6]
  · rw [State.withRegions_gpr, c.callEntry_gpr (by decide), af.a7]
  · show c.mem.readW _ 64 = _
    rw [esy, hf.readW (r := ⟨σ.syms TrialTable32.symbol, 8 * 1024⟩) (Offset.contains_base _ (by omega) (by omega))
      (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact hT.sub_right sl) (by decide)]
    exact tb.held i hi
  · show cand bits (entry σ c) = d.c
    rw [cand, e0]; exact hc.trans w.c
  · show Spec.Rsa.bytesAt (entry σ c).mem ((entry σ c).gpr .a2) ((entry σ c).gpr .a3).toNat = d.tape
    rw [e2, e3]; exact ht.trans w.tape

theorem wordsAt1 (m : Mem) (p : Addr) : Spec.Rsa.wordsAt m p 1 = [m.readW p 64] := by
  simp only [Spec.Rsa.wordsAt, List.range_one, List.map_cons, List.map_nil, Nat.mul_zero, BitVec.add_zero]

/-- The public data of a state. -/
def pdOf (bits : Nat) (σ : State) : PD :=
  ⟨σ.gpr .a0, σ.gpr .a1, σ.gpr .a2, σ.gpr .a3, σ.gpr .a4, σ.sp, σ.syms TrialTable32.symbol, cand bits σ, tape σ⟩

/-- A per-width function: the parameters, then the test. -/
theorem code_wp (Ri : RoundImpl) (pname : String) {bits : Nat} {d : PD} {σ : State} (w : W0 bits d σ) :
    WP isa (code bits pname Ri.name Ri.code) σ (COut bits σ) := by
  obtain h := w.win
  have hlo := h.spLo
  unfold code
  refine WP.frame (by omega) ?_
  refine WP.seq (WP.mono (args_ok w.hb σ) fun c af => ?_)
  obtain p := entry_p0 w af
  obtain sl := slot_sub σ hlo
  obtain e0 : (entry σ c).gpr .a0 = σ.gpr .a0 := by
    rw [State.withRegions_gpr, c.callEntry_gpr (by decide), af.gpr _ (by decide)]
  obtain e1 : (entry σ c).gpr .a1 = σ.gpr .a1 := by
    rw [State.withRegions_gpr, c.callEntry_gpr (by decide), af.gpr _ (by decide)]
  obtain e3 : (entry σ c).gpr .a3 = σ.gpr .a3 := by
    rw [State.withRegions_gpr, c.callEntry_gpr (by decide), af.gpr _ (by decide)]
  obtain e4 : (entry σ c).gpr .a4 = σ.gpr .a4 := by
    rw [State.withRegions_gpr, c.callEntry_gpr (by decide), af.gpr _ (by decide)]
  obtain hres : res bits (entry σ c) = res bits σ := by
    show Spec.Dsa.probablePrime (cand bits (entry σ c)) (tape (entry σ c)) = _
    rw [p.c, p.tape]
    show Spec.Dsa.probablePrime d.c d.tape = _
    rw [← w.c, ← w.tape]
  obtain hd : sdepth (shared Ri.name Ri.code) ≤ 96 := Nat.le_trans (shared_stack _ _) Ri.stack
  refine WP.callAny (k := sk) (sk_ok Ri) ⟨bits, p.hb, p.cin, p.hk⟩
    (covers_mem fun r hr => by
      rw [af.rd, af.wr, h.wr]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with hr | hr | hr
      · exact .inl hr
      · exact .inr (.inr (.inl hr))
      · exact .inr (.inr (.inr hr)))
    (covers_mem fun r hr => by
      rw [af.wr, h.wr]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      exact .inr hr)
    (fun s' rd' wr' sp' fr' pres' post' => ?_) (by omega)
  intro m u fl
  obtain co := post' bits p.hb p.cin
  obtain hf := push_frame hlo af
  obtain hs8' : Region.Sub ⟨σ.sp - 16 + 8, 8⟩ ⟨σ.sp - 16, 16⟩ := fun x hx => by
    simp only [Region.Contains] at hx ⊢
    rw [show x - (σ.sp - 16) = (x - (σ.sp - 16 + 8)) + 8#64 by bv_omega, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat] at *
    omega
  obtain hra : s'.mem.read (s'.sp + 8) 8 = σ.gpr .ra := by
    rw [sp', af.sp]
    rw [fr'.read (r := ⟨σ.sp - 16 + 8, 8⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide), af.mem]
    · exact read_write_self _ _ _
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with (rfl | rfl) | rfl
      · exact h.sW.sub_left fun x hx => sl x (hs8' x hx)
      · exact h.sU.sub_left fun x hx => sl x (hs8' x hx)
      · rw [af.sp]; exact (frame_not_below σ.sp (by omega)).sub_left hs8'
  obtain fl' : ∀ x, (cW σ).Contains x 1 ∨ (cR σ).Contains x 1 ∨ (cU σ).Contains x 1 → m x = s'.mem x :=
    fun x hx => byte_eq h fl (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact sl) hx
  obtain hrs : ∀ r ∈ [(⟨σ.sp - 16, 16⟩ : Region)], Region.Sub r (wS σ) := fun r hr => by
    rw [List.mem_singleton] at hr; subst hr; exact sl
  have ck := co.keeps
  rw [e0, e1] at ck
  refine ⟨⟨fun r hr _ => ?_, ?_, ?_⟩, ?_, fun i hi hout => ?_, fun b rest hr => ?_⟩
  · show (s'.write .ra (s'.mem.read (s'.sp + 8) 8)).gpr r = σ.gpr r
    rw [RegUpd.gpr_write_of_ne _ _ (show r ≠ .ra by revert r; decide), pres' r hr,
      af.gpr r (by revert r hr; decide)]
  · show s'.sp + 16 = σ.sp
    rw [sp', af.sp]; bv_omega
  · show (s'.write .ra (s'.mem.read (s'.sp + 8) 8)).gpr .ra = σ.gpr .ra
    rw [RegUpd.gpr_write_self, hra]
  · show (s'.write .ra (s'.mem.read (s'.sp + 8) 8)).gpr .a0 = _
    rw [RegUpd.gpr_write_of_ne _ _ (by decide), ← hres]
    exact co.a0
  · have hsz := h.size
    have hfw := h.fw
    obtain hx : (cW σ).Contains (σ.gpr .a0 + BitVec.ofNat 64 i) 1 := Offset.contains_base _ (by omega) (by omega)
    exact (fl' _ (.inl hx)).trans ((ck i hi hout).trans (byte_eq h hf hrs (.inl hx)))
  · have hu := co.used b rest (hres ▸ hr)
    rw [e4, e3] at hu
    rw [← hu, wordsAt1, wordsAt1]
    exact congrArg (fun v => [v]) <| fl.readW (r := cU σ) (Region.contains_self _ _)
      (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact (h.sU.sub_left sl).symm) (by decide)
/-- A per-width function leaves `s0` alone, as the test does. -/
theorem code_noFp (Ri : RoundImpl) (pname : String) (bits : Nat) :
    noFp (code bits pname Ri.name Ri.code) = true := by
  have h := shared_noFp Ri
  simp only [noFp] at h
  simp only [noFp, code, Code.all, args, List.all_cons, List.all_nil, h, Bool.and_true]
  rfl

theorem correct (Ri : RoundImpl) (pname : String) {bits : Nat} (hb : Bits bits) (s : State)
    (hs : (contract bits).pre s) :
    ∃ t s', Exec isa (code bits pname Ri.name Ri.code) s t s' ∧ abiPreserved s s' ∧ (contract bits).post s s' := by
  obtain ⟨h, hk⟩ := pre_of hs
  obtain ⟨t, s', he, hc⟩ := code_wp Ri pname (d := pdOf bits s)
    ⟨hb, h, hk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨t, s', he, hc.abi.of_fp (Exec.fp (code_noFp Ri pname bits) he), ?_⟩
  unfold contract Proof.Dsa.ProbablePrime.contract
  rw [consts_eq]
  refine post_consts.mpr ?_
  sig_post [Proof.Dsa.ProbablePrime.sig, abi, argRegs]
  refine ⟨?_, hc.keeps, hc.used⟩
  rw [hc.a0, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have := status_le (res bits s)
  simp only [res, cand, tape] at this ⊢
  omega

/-- The parameters: no secret is involved. -/
theorem args_taint {bits : Nat} (hb : Bits bits) :
    ∃ hc, (VG.Taint.check taint (VG.RISCV64.Taint.ofRegs []) (.block (args bits)) hc).isSome = true := by
  rcases hb with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

/-- Two runs of a per-width function with the same public data leak the
same trace: the frame, the parameters, and the test, by its contract. -/

theorem code_ct' (Ri : RoundImpl) (pname : String) {bits : Nat} (hb : Bits bits) :
    RelCT isa (Two (W0 bits)) (code bits pname Ri.name Ri.code) fun _ _ => True := by
  obtain ⟨_, hA⟩ := args_taint hb
  unfold code
  refine (RelCT.frame (P := Two (W0 bits)) (R := fun _ _ => True)
    (fun a b ⟨d, ha, hb⟩ => ha.sp.trans hb.sp.symm) ?_).mono (fun _ _ h => h) fun _ _ _ => trivial
  refine (?_ : RelCT isa (Two fun d a => ∃ σ, W0 bits d σ ∧ a = pushed .ra σ) _ _).mono
    (fun a b ⟨s₁, s₂, ⟨d, h₁, h₂⟩, ha, hb⟩ => ⟨d, ⟨s₁, h₁, ha⟩, ⟨s₂, h₂, hb⟩⟩) fun _ _ h => h
  refine RelCT.seq (two_post (Ψ := fun d c => ∃ σ, W0 bits d σ ∧ AF bits σ c)
    (two_taint [] (fun d a b ⟨σ₁, w₁, ha⟩ ⟨σ₂, w₂, hb⟩ => ⟨by
      rw [ha, hb]; show σ₁.sp - 16 = σ₂.sp - 16; rw [w₁.sp, w₂.sp], fun _ h => absurd h List.not_mem_nil⟩)
      hA)
    fun d a ⟨σ, w, ha⟩ => ha ▸ WP.mono (args_ok w.hb σ) fun c af => ⟨σ, w, af⟩) ?_
  refine RelCT.callEx (sk_ok Ri) (sk_ct Ri) fun c₁ c₂ ⟨d, ⟨σ₁, w₁, af₁⟩, ⟨σ₂, w₂, af₂⟩⟩ => ?_
  obtain p₁ := entry_p0 w₁ af₁
  obtain p₂ := entry_p0 w₂ af₂
  refine ⟨σ₁.rd, [cW σ₁, cU σ₁], σ₂.rd, [cW σ₂, cU σ₂], ⟨bits, p₁.hb, p₁.cin, p₁.hk⟩,
    ⟨bits, p₂.hb, p₂.cin, p₂.hk⟩, ⟨bits, dE d, p₁, p₂⟩, ?_, ?_, ?_, ?_⟩ <;>
  first
    | (refine covers_mem fun r hr => ?_
       first
         | (rw [af₁.rd, af₁.wr, w₁.win.wr]
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
            rcases hr with hr | hr | hr
            · exact .inl hr
            · exact .inr (.inr (.inl hr))
            · exact .inr (.inr (.inr hr)))
         | (rw [af₂.rd, af₂.wr, w₂.win.wr]
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
            rcases hr with hr | hr | hr
            · exact .inl hr
            · exact .inr (.inr (.inl hr))
            · exact .inr (.inr (.inr hr)))
         | (rw [af₁.wr, w₁.win.wr]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
            exact .inr hr)
         | (rw [af₂.wr, w₂.win.wr]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
            exact .inr hr))

theorem constantTime (Ri : RoundImpl) (pname : String) {bits : Nat} (hb : Bits bits) :
    ConstantTime isa (contract bits).pre (contract bits).pub (code bits pname Ri.name Ri.code) := by
  refine RelCT.constantTime ((code_ct' Ri pname hb).mono (fun s₁ s₂ ⟨h₁, h₂, hp⟩ => ?_) fun _ _ h => h)
  obtain ⟨c₁, k₁⟩ := pre_of h₁
  obtain ⟨c₂, k₂⟩ := pre_of h₂
  unfold contract Proof.Dsa.ProbablePrime.contract at hp
  rw [consts_eq] at hp
  obtain ⟨hp, hsy⟩ := pub_consts.mp hp
  sig_pub [Proof.Dsa.ProbablePrime.sig, abi, argRegs] at hp
  obtain ⟨hsp, hl, h0, h1, h2, h3, h4⟩ := hp
  obtain ⟨hc, ht⟩ := List.cons.inj hl
  have ht' : tape s₁ = tape s₂ :=
    (List.map_inj_right fun _ _ e => BitVec.eq_of_toNat_eq e).mp ht
  refine ⟨pdOf bits s₁, ⟨hb, c₁, k₁, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨hb, c₂, k₂, h0.symm, h1.symm, h2.symm, h3.symm, h4.symm, hsp.symm, (hsy _ List.mem_cons_self).symm,
      hc.symm, ht'.symm⟩⟩

/-! ## A state that meets the precondition -/

/-- The witness's memory: an all-ones candidate at `0x10000`, the table at
`0x30000`. -/
def satMemory (bits : Nat) : Mem := fun a =>
  if (a - 0x10000#64).toNat < bits / 8 then 0xFF#8
  else constMem 0x30000#64 VG.Impl.RsaKeyGen.TrialTable32.packed a

/-- The witness: `ws` of 2000 words at `0x10000`, an empty tape at
`0x5000`, `used` at `0x2000`, the stack below `0x20000`. -/
def satState (bits : Nat) : State where
  gpr r := if r = .a0 then 0x10000 else if r = .a1 then 2000 else if r = .a2 then 0x5000 else
    if r = .a4 then 0x2000 else 0
  sp := 0x20000
  mem := satMemory bits
  rd := [⟨0x5000, 0⟩, ⟨0x30000, 8192⟩]
  wr := [⟨0x10000, 16000⟩, ⟨0x2000, 8⟩]
  unknowns _ := 0
  syms _ := 0x30000

theorem os2ip_ones : ∀ (n acc : Nat),
    (List.replicate n (0xFF#8)).foldl (fun x b => 256 * x + b.toNat) acc = acc * 256 ^ n + (256 ^ n - 1)
  | 0, acc => by simp
  | n + 1, acc => by
    rw [List.replicate_succ, List.foldl_cons, os2ip_ones n, Nat.pow_succ]
    have ff : (0xFF#8).toNat = 255 := rfl
    rw [ff]
    have pos : 0 < 256 ^ n := Nat.pow_pos (by decide)
    generalize 256 ^ n = p at *
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    grind

theorem sat_candidate {bits : Nat} (hb : Bits bits) :
    Proof.Dsa.ProbablePrime.candidateAt (layout bits) (satMemory bits) 0x10000#64 = 2 ^ bits - 1 := by
  have hs := shape_of hb
  have h384 : bits / 8 ≤ 384 := by rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
  have bytes : Spec.Rsa.bytesAt (satMemory bits) (0x10000#64 + BitVec.ofNat 64 (layout bits).candidate)
      ((layout bits).bits / 8) = List.replicate (bits / 8) 0xFF#8 := by
    change Spec.Rsa.bytesAt (satMemory bits) (0x10000#64 + BitVec.ofNat 64 0) (bits / 8) = _
    unfold Spec.Rsa.bytesAt
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    simp only [List.length_map, List.length_range] at hi
    unfold satMemory
    rw [ite_eq_left (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
  unfold Proof.Dsa.ProbablePrime.candidateAt
  rw [bytes, VG.Proof.Dsa.decodeBE_os2ip]
  unfold Spec.Rsa.os2ip
  rw [os2ip_ones, Nat.zero_mul, Nat.zero_add]
  rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul, show 8 * (bits / 8) = bits by rw [← hs.hlen]; exact hs.hlen8]

theorem sat_odd {bits : Nat} (hb : Bits bits) :
    Proof.Dsa.ProbablePrime.candidateAt (layout bits) (satMemory bits) 0x10000#64 % 2 = 1 := by
  rw [sat_candidate hb]
  have : 2 ^ bits % 2 = 0 := by
    rw [show bits = (bits - 1) + 1 by rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide, Nat.pow_succ]; omega
  have := Nat.two_pow_pos bits
  omega

theorem sat_length {bits : Nat} (hb : Bits bits) :
    Spec.Dsa.bitLength (Proof.Dsa.ProbablePrime.candidateAt (layout bits) (satMemory bits) 0x10000#64) = bits := by
  rw [sat_candidate hb]
  have low : 1 ≤ bits := by rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
  have half : 2 ^ bits = 2 ^ (bits - 1) * 2 := by
    rw [← Nat.pow_succ]; congr 1; omega
  have pos := Nat.two_pow_pos (bits - 1)
  exact (VG.Proof.Dsa.bitLength_iff_bounds (by omega)).mpr ⟨by omega, by omega⟩

theorem sat_table {bits : Nat} (hb : Bits bits) :
    Abi.constsHeld (satMemory bits) (fun _ => 0x30000#64) VG.Impl.RsaKeyGen.TrialTable32.consts := by
  intro c mem
  obtain rfl := List.mem_singleton.mp mem
  intro i index
  dsimp only at index ⊢
  have fit : 8 * VG.Impl.RsaKeyGen.TrialTable32.packed.length ≤ 2 ^ 64 := by
    rw [VG.Proof.RsaKeyGen.TrialTable32.packed_length]; decide
  have small : i < 1024 := by rw [VG.Proof.RsaKeyGen.TrialTable32.packed_length] at index; exact index
  have h384 : bits / 8 ≤ 384 := by rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
  refine Eq.trans (Mem.readW_congr (m := satMemory bits)
    (m' := constMem 0x30000 VG.Impl.RsaKeyGen.TrialTable32.packed) ?_)
    (constMem_held 0x30000 VG.Impl.RsaKeyGen.TrialTable32.packed fit i index)
  intro j hj
  change (if _ then _ else _) = _
  rw [ite_eq_right (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
  rfl

theorem satisfiable {bits : Nat} (hb : Bits bits) : ∃ s, (contract bits).pre s := by
  have hs := shape_of hb
  have hkw : keyOff + 8 * keyWords bits ≤ 16000 := by rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨satState bits, ?_⟩
  unfold contract Proof.Dsa.ProbablePrime.contract
  rw [consts_eq]
  refine pre_consts.mpr ⟨?_, ?_⟩
  · sig_pre [Proof.Dsa.ProbablePrime.sig, abi, argRegs, stripConsts]
    sig_and_intros
    all_goals first
      | exact sat_odd hb
      | exact sat_length hb
      | (show _ ≤ 8 * 2000; omega)
      | decide
      | exact Region.disjoint_of_sep (by decide)
  · refine ⟨?_, consts_eq ▸ sat_table hb, ?_, ?_⟩
    · simp only [constRegs, packed_regions]; rfl
    · simp only [constRegs, packed_regions]
      simp only [List.forall_mem_singleton, satState, abi, List.forall_mem_cons, stackBelow]
      exact ⟨by decide, ⟨Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide)⟩,
        Region.disjoint_of_sep (by decide)⟩
    · simp only [constRegs, packed_regions, List.forall_mem_singleton, satState]
      decide

/-- `vg_dsa_probable_prime_{bits}`, calling the round `Ri`, is verified. -/
theorem verified (Ri : RoundImpl) (pname : String) (bits : Nat) (hb : Bits bits := by decide) :
    Verified target (code bits pname Ri.name Ri.code) (contract bits) :=
  ⟨correct Ri pname hb, constantTime Ri pname hb, satisfiable hb⟩

/-- A per-width function uses its frame and the stack of the round. -/
theorem prime_stack (bits : Nat) (pname name : String) (rc : Prog isa) :
    sdepth (code bits pname name rc) ≤ 16 + sdepth rc := by
  simp only [code, sdepth, Instr.frameBytes]
  have := shared_stack name rc
  omega

/-- The test uses at most the contract's 512 bytes of stack. -/
theorem stack_le (Ri : RoundImpl) (pname : String) (bits : Nat) : sdepth (code bits pname Ri.name Ri.code) ≤ 512 :=
  Nat.le_trans (prime_stack bits pname Ri.name Ri.code) (by have := Ri.stack; omega)

end VG.Proof.Dsa.RISCV64.Prime
