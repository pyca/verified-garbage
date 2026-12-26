module

public import VerifiedGarbage.Impl.Dsa.PPC64LE.Params
public import VerifiedGarbage.Proof.Dsa.Contract
public import VerifiedGarbage.Proof.Dsa.PPC64LE.Gen.PPart
public import VerifiedGarbage.Proof.Dsa.PPC64LE.Gen.Verified
public import VerifiedGarbage.Proof.Dsa.PPC64LE.Prime.CT
public import VerifiedGarbage.Proof.Dsa.ParameterPublic
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.MillerRabin.PPC64LE.Backend
public import VerifiedGarbage.Proof.Sha1.PPC64LE.Stream.Md
public import VerifiedGarbage.Proof.Sha256.Md
public import VerifiedGarbage.Proof.Sha256.PPC64LE.Compress
public import VerifiedGarbage.Spec.Dsa.Derive
public import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.Proof.Dsa.Arithmetic
import VerifiedGarbage.Proof.Dsa.BitLengthBounds
import VerifiedGarbage.Proof.Dsa.PPC64LE.Params.CT
import VerifiedGarbage.Proof.Dsa.PPC64LE.Params.Fn
import VerifiedGarbage.Proof.Dsa.PPC64LE.Params.Implies
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.RsaKeyGen.TrialTable32
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.TaintRel
meta import VerifiedGarbage.Proof.Dsa.PPC64LE.Gen.Verified
meta import VerifiedGarbage.Impl.Dsa.PPC64LE.ProbablePrime

/-!
# `vg_dsa_check_parameters` on PPC64LE: verified against the shared contract

`pcContract` states the shared contract on the registers
(`checkParameters_implies`, `Params/Implies.lean`); with correctness
(`checkParameters_correct`) and constant time (`checkParameters_ct`),
`Params.checkParameters` is verified (`checkParameters_verified`).
-/

@[expose] public section

namespace VG.Proof.Dsa.PPC64LE

open VG VG.PPC64LE VG.Impl.Dsa.PPC64LE

/-- `vg_dsa_check_parameters`. -/
theorem checkParameters_verified :
    Verified target Params.checkParameters (Proof.Dsa.checkParametersContract abi) :=
  Verified.of_correct checkParameters_correct checkParameters_ct checkParameters_implies

end VG.Proof.Dsa.PPC64LE

end

/-! ### `Dsa.PPC64LE.Gen.HashInst`, which only this module used -/

section

/-! # DSA parameter generation on PPC64LE: SHA-1 and SHA-256

The two hash functions of parameter generation (`Impl.Dsa.PPC64LE.Generation.sha1`,
`sha256`) as `HashOk`: the parameters of the streaming code (SHA-1's own;
for SHA-256, whose streaming code is its own, `sha256Params`), their
compression functions' proofs, and the hash of a message of fewer than 56
bytes as the compression of its one padded block (`hash_blk`).
-/

@[expose] public section

namespace VG.Proof.Dsa.PPC64LE.Gen
open VG VG.PPC64LE
open VG.Impl.Dsa.PPC64LE.Generation

/-- A message of fewer than 56 bytes pads to one block, `blk`. -/
theorem hash_blk {N : Nat} (md : MdStream.Md 64 N 8) (iv : md.HV) {msg : List Byte} (h : msg.length < 56) :
    md.hash iv msg = md.digest (md.compress iv (md.parse fun t => (blk md msg).getD t 0)) := by
  have hp : md.pad msg = blk md msg := by
    simp only [MdStream.Md.pad, blk, Nat.mod_eq_of_lt (show msg.length < 64 by omega_using [h])]
    rw [show (2 * 64 - 8 - 1 - msg.length) % 64 = 55 - msg.length by omega_using [h]]
  have hl : (blk md msg).length = 64 := by
    simp only [blk, List.length_append, List.length_cons, List.length_nil, List.length_replicate,
      md.lenBytes_length]
    omega_using [h]
  rw [MdStream.Md.hash, hp, hl, Nat.div_self (by decide), MdStream.Md.compressList_one]

/-- SHA-256's compression function as the streaming code's callee. -/
def sha256Params : VG.Impl.MdStream.PPC64LE.Params where
  N := 32
  B := 64
  L := 8
  so := 112
  len := VG.Impl.MdStream.PPC64LE.len64 88 true
  out := VG.Impl.MdStream.PPC64LE.out32 8 true

theorem sha256_callee : VG.Proof.MdStream.PPC64LE.CalleeOk (P := sha256Params) Proof.Sha256.md
    Impl.Sha256.PPC64LE.compress :=
  ⟨Proof.Sha256.PPC64LE.compress_verified.1, by decide +kernel⟩

def sha1Ok : HashOk sha1 where
  P := Impl.Sha1.PPC64LE.Stream.params
  md := Proof.Sha1.md
  hB := rfl
  hL := rfl
  hN := rfl
  hso := by decide
  hso0 := by decide
  hk := by decide
  hk0 := by decide
  ivLen := rfl
  callee := Proof.Sha1.PPC64LE.Stream.callee
  ct := Proof.Sha1.PPC64LE.compress_verified.2.1
  H0 := Spec.Sha1.H0
  iv m p h := by
    apply Vector.ext
    intro j hj
    simp only [Proof.Sha1.md, Spec.Sha1.stateAt, Vector.getElem_ofFn]
    rw [h j (by simpa [sha1] using hj)]
    simp [sha1]
  digest := Proof.Sha1.digest_eq
  H := Spec.Sha1.hash
  hash msg h := (Proof.Sha1.hash_eq msg).trans (hash_blk _ _ h)
  cert1 := ⟨VG.Taint.hintOfSize VG.PPC64LE.taint 64 (Taint.ofRegs [.r28])
    (.block (ivStore sha1.iv ++ [scr .r26 sState, ld .r27 fWB, scr .r4 sMsg])), by kernel_rfl⟩
  cert3 dst := ⟨VG.Taint.hintOfSize VG.PPC64LE.taint 64 (Taint.ofRegs [.r28, .r26])
    (.block ([.addi .r28 .r28 dst] ++ VG.Impl.MdStream.PPC64LE.out32 5 true ++ [.subi .r28 .r28 dst])), by kernel_rfl⟩
  cert3r := ⟨VG.Taint.hintOfSize VG.PPC64LE.taint 64 (Taint.ofRegs [.r28, .r26, .r24])
    (.block ([.add .r28 .r28 .r24] ++ VG.Impl.MdStream.PPC64LE.out32 5 true ++ [.sub .r28 .r28 .r24])), by kernel_rfl⟩

def sha256Ok : HashOk sha256 where
  P := sha256Params
  md := Proof.Sha256.md
  hB := rfl
  hL := rfl
  hN := rfl
  hso := by decide
  hso0 := by decide
  hk := by decide
  hk0 := by decide
  ivLen := rfl
  callee := sha256_callee
  ct := Proof.Sha256.PPC64LE.compress_verified.2.1
  H0 := Spec.Sha256.H0
  iv m p h := by
    apply Vector.ext
    intro j hj
    simp only [Proof.Sha256.md, Spec.Sha256.stateAt, Vector.getElem_ofFn]
    rw [h j (by simpa [sha256] using hj)]
    simp [sha256]
  digest := Proof.Sha256.digest_eq
  H := Spec.Sha256.hash
  hash msg h := (Proof.Sha256.hash_eq msg).trans (hash_blk _ _ h)
  cert1 := ⟨VG.Taint.hintOfSize VG.PPC64LE.taint 64 (Taint.ofRegs [.r28])
    (.block (ivStore sha256.iv ++ [scr .r26 sState, ld .r27 fWB, scr .r4 sMsg])), by kernel_rfl⟩
  cert3 dst := ⟨VG.Taint.hintOfSize VG.PPC64LE.taint 64 (Taint.ofRegs [.r28, .r26])
    (.block ([.addi .r28 .r28 dst] ++ VG.Impl.MdStream.PPC64LE.out32 8 true ++ [.subi .r28 .r28 dst])), by kernel_rfl⟩
  cert3r := ⟨VG.Taint.hintOfSize VG.PPC64LE.taint 64 (Taint.ofRegs [.r28, .r26, .r24])
    (.block ([.add .r28 .r28 .r24] ++ VG.Impl.MdStream.PPC64LE.out32 8 true ++ [.sub .r28 .r28 .r24])), by kernel_rfl⟩

theorem sha1_length (bs : List Byte) : (Spec.Sha1.hash bs).length = 20 := by
  rw [Proof.Sha1.hash_eq]; exact Proof.Sha1.md.digest_length _

theorem sha256_length (bs : List Byte) : (Spec.Sha256.hash bs).length = 32 := by
  rw [Proof.Sha256.hash_eq]; exact Proof.Sha256.md.digest_length _

end VG.Proof.Dsa.PPC64LE.Gen

end

end

/-! ### `Dsa.PPC64LE.Prime.Satisfiable`, which only this module used -/

section

/-! ### `Dsa.PPC64LE.Prime.Verified`, which only this module used -/

section

/-!
# DSA's probable-prime test on PPC64LE: verified

As on RISC-V (`Proof/Dsa/RISCV64/Prime/Verified.lean`): the test every
width calls, `vg_dsa_probable_prime`, meets `sk`: from `CIn` of one of DSA's
widths (its parameters in `r8`–`r10`) and the table (`TabS`), `COut`
(`sk_ok`, from `code_ok`), in constant time (`sk_ct`, from `code_ct`). A
per-width function, `vg_dsa_probable_prime_{bits}`, keeps its return
address in `ws` at `lrOff bits`, past the bytes the test changes, and sets
the parameters (`args_ok`); it calls the test by `sk` (`call_wp`), which
starts in a state that meets `CIn` (`entry_p0`) and leaves `ws` in `r9`,
from which it reloads its return address (`code_wp`). It pushes no frame,
so that it uses the stack of the round alone. `correct`: the contract's
postcondition (with the table, `abi.withConsts`). `constantTime`: the
contract's public data (the arguments, the stack pointer, the candidate,
the tape's octets and the table's address) giving the same `PD` in both
runs (`code_ct'`). `satisfiable`: an all-ones candidate and an empty tape.
`verified`.
-/

@[expose] public section

namespace VG.Proof.Dsa.PPC64LE.Prime
open VG VG.PPC64LE
open VG.Impl.Dsa.PPC64LE.ProbablePrime
open VG.Proof.MillerRabin.PPC64LE (RoundImpl)
open VG.Proof.RsaPkcs1Sig.PPC64LE (Two two_post two_taint)
open VG.Impl.RsaKeyGen (TrialTable32.symbol)

/-- The contract, with the table. -/
abbrev contract (bits : Nat) : Contract isa :=
  Proof.Dsa.ProbablePrime.contract (layout bits) (abi.withConsts K) 176

/-! ## The test every width calls -/

/-- The contract of `vg_dsa_probable_prime`, which only the per-width
functions call: `CIn` of one of DSA's widths, with the table. -/
def sk : Contract isa where
  pre s := ∃ bits, Bits bits ∧ CIn bits s ∧ TabS s
  post s s' := ∀ bits, Bits bits → CIn bits s → COut bits s s'
  pub s₁ s₂ := ∃ bits d, P0 bits d s₁ ∧ P0 bits d s₂

/-- The parameters in `r9` tell the widths apart. -/
theorem bits_unique {b₁ b₂ : Nat} {s : State} (h₁ : Bits b₁) (h₂ : Bits b₂) (c₁ : CIn b₁ s) (c₂ : CIn b₂ s) :
    b₁ = b₂ := by
  have e := c₁.r9.symm.trans c₂.r9
  rcases h₁ with rfl | rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | exact absurd e (by decide)

theorem sk_ok (Ri : RoundImpl) :
    ∀ s, sk.pre s → ∃ t s', Exec isa (shared Ri.name Ri.code) s t s' ∧ abiPreserved s s' ∧ sk.post s s' := by
  rintro s ⟨bits, hb, h, hk⟩
  obtain ⟨t, s', he, hc⟩ := code_ok Ri hb h hk
  exact ⟨t, s', he, hc.abi, fun b' hb' h' => bits_unique hb hb' h h' ▸ hc⟩

theorem sk_ct (Ri : RoundImpl) : ConstantTime isa sk.pre sk.pub (shared Ri.name Ri.code) :=
  RelCT.constantTime (Q := fun _ _ => True) fun s₁ s₂ t₁ t₂ s₁' s₂' ⟨_, _, bits, d, p₁, p₂⟩ e₁ e₂ =>
    code_ct Ri (bits := bits) s₁ s₂ t₁ t₂ s₁' s₂' ⟨d, p₁, p₂⟩ e₁ e₂

/-- The test uses the stack of the round it calls. -/
theorem shared_stack (name : String) (rc : Prog isa) : sdepth (shared name rc) ≤ sdepth rc := by
  have z : ∀ c, sdepth c = 0 → sdepth c ≤ sdepth rc := fun _ h => h ▸ Nat.zero_le _
  simp only [shared, body, loadC, exit, sdepth, VG.Impl.MillerRabin.PPC64LE.Blinded.millerRabin,
    VG.Impl.MillerRabin.PPC64LE.Blinded.draw, VG.Impl.MillerRabin.PPC64LE.Blinded.round,
    VG.Impl.RsaKeyGen.PPC64LE.Trial.trial, VG.Impl.MillerRabin.PPC64LE.Search.roundCall, Nat.max_le,
    Nat.zero_le, and_true, true_and]
  exact ⟨z _ (by decide), z _ (by decide), z _ (by decide), z _ (by decide), z _ (by decide), z _ (by decide),
    Nat.le_refl _⟩

/-! ## The per-width functions -/

/-- The precondition of the per-width functions' contract. -/
structure WIn (bits : Nat) (s : State) : Prop where
  spLo : 176 ≤ s.sp.toNat
  rd : cR s ∈ s.rd
  wr : s.wr = [cW s, cU s]
  wR : (cW s).Disjoint (cR s)
  wU : (cW s).Disjoint (cU s)
  rU : (cR s).Disjoint (cU s)
  sW : (cS s).Disjoint (cW s)
  sR : (cS s).Disjoint (cR s)
  sU : (cS s).Disjoint (cU s)
  lW : (⟨s.sp + 16, 8⟩ : Region).Disjoint (cW s)
  lR : (⟨s.sp + 16, 8⟩ : Region).Disjoint (cR s)
  lU : (⟨s.sp + 16, 8⟩ : Region).Disjoint (cU s)
  fw : (s.gpr .r3).toNat + (s.gpr .r4).toNat * 8 ≤ 2 ^ 64
  fr : (s.gpr .r5).toNat + (s.gpr .r6).toNat ≤ 2 ^ 64
  fu : (s.gpr .r7).toNat + 8 ≤ 2 ^ 64
  size : lrOff bits + 8 ≤ 8 * (s.gpr .r4).toNat
  odd : Proof.Dsa.ProbablePrime.candidateAt (layout bits) s.mem (s.gpr .r3) % 2 = 1
  bl : Spec.Dsa.bitLength (Proof.Dsa.ProbablePrime.candidateAt (layout bits) s.mem (s.gpr .r3)) = bits

theorem win_of_pre (bits : Nat) (s : State) (h : (Proof.Dsa.ProbablePrime.contract (layout bits) abi 176).pre s) :
    WIn bits s := by
  sig_pre [Proof.Dsa.ProbablePrime.contract, Proof.Dsa.ProbablePrime.sig, abi, argRegs] at h
  obtain ⟨spLo, rd, wr, wR, wU, rU, sW, sR, sU, lW, lR, lU, fw, fr, fu, size, odd, bl⟩ := h
  exact ⟨spLo, by rw [rd]; exact List.mem_singleton_self _, wr, wR, wU, rU, sW, sR, sU, lW, lR, lU, fw, fr, fu, size,
    odd, bl⟩

/-- `WIn` of the state without the table's region gives it of the state. -/
theorem WIn.ofStrip {bits : Nat} {σ : State} (h : WIn bits (stripConsts K σ)) : WIn bits σ :=
  ⟨h.spLo, List.mem_of_mem_take h.rd, h.wr, h.wR, h.wU, h.rU, h.sW, h.sR, h.sU, h.lW, h.lR, h.lU, h.fw, h.fr, h.fu, h.size, h.odd,
    h.bl⟩

theorem pre_of {bits : Nat} {s : State} (hs : (contract bits).pre s) : WIn bits s ∧ ConstsOk K 176 s := by
  unfold contract Proof.Dsa.ProbablePrime.contract at hs
  obtain ⟨hp, hk⟩ := pre_consts.mp hs
  exact ⟨WIn.ofStrip (win_of_pre bits _ hp), hk⟩

/-- A per-width function's start, with public data `d`. -/
structure W0 (bits : Nat) (d : PD) (σ : State) : Prop where
  hb : Bits bits
  win : WIn bits σ
  hk : ConstsOk K 176 σ
  r3 : σ.gpr .r3 = d.r3
  r4 : σ.gpr .r4 = d.r4
  r5 : σ.gpr .r5 = d.r5
  r6 : σ.gpr .r6 = d.r6
  r7 : σ.gpr .r7 = d.r7
  sp : σ.sp = d.sp
  T : σ.syms TrialTable32.symbol = d.T
  c : cand bits σ = d.c
  tape : tape σ = d.tape

/-- The first block: the return address into `ws` at `lrOff bits`, and the
parameters. -/
abbrev first (bits : Nat) : List Instr := [.mflr .r0, .store .d .r0 .r3 (lrOff bits)] ++ args bits

/-- The return address's slot. -/
abbrev slotR (bits : Nat) (σ : State) : Region := ⟨σ.gpr .r3 + BitVec.ofNat 64 (lrOff bits), 8⟩

/-- After the first block, from the state `σ` the function started in. -/
structure AF (bits : Nat) (σ c : State) : Prop where
  r8 : c.gpr .r8 = BitVec.ofNat 64 (words bits)
  r9 : c.gpr .r9 = BitVec.ofNat 64 (len bits)
  r10 : c.gpr .r10 = BitVec.ofNat 64 (count bits + checks bits)
  gpr : ∀ r, r ∉ [.r0, .r8, .r9, .r10] → c.gpr r = σ.gpr r
  mem : c.mem = σ.mem.writeW (σ.gpr .r3 + BitVec.ofNat 64 (lrOff bits)) σ.lr
  sp : c.sp = σ.sp
  rd : c.rd = σ.rd
  wr : c.wr = σ.wr
  syms : c.syms = σ.syms

/-- The immediates of a width fit. -/
theorem imms {bits : Nat} (hb : Bits bits) :
    (lrOff bits < 2 ^ 15 ∧ lrOff bits % 4 = 0) ∧ words bits < 2 ^ 15 ∧ len bits < 2 ^ 15 ∧
      count bits + checks bits < 2 ^ 15 := by
  rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide

/-- The return address's slot lies in `ws`. -/
theorem slot_sub {bits : Nat} {σ : State} (h : WIn bits σ) : Region.Sub (slotR bits σ) (cW σ) :=
  Offset.sub_base _ (by have := h.size; omega_using [this])

theorem args_ok {bits : Nat} (hb : Bits bits) {σ : State} (h : WIn bits σ) :
    WP isa (.block (first bits)) σ (AF bits σ) := by
  obtain ⟨hlo, hw, hl, hc⟩ := imms hb
  have hsz := h.size
  obtain hin : InRegions σ.wr (σ.gpr .r3 + BitVec.ofNat 64 (lrOff bits)) 8 :=
    ⟨cW σ, by rw [h.wr]; exact List.mem_cons_self, Offset.contains_base _ (by omega_using [hsz]) (by omega_using [hlo])⟩
  simp only [first, args, List.cons_append, List.nil_append]
  refine WP.cons exec_mflr (WP.cons (exec_store_d (by decide) hlo hin) (WP.cons (exec_li hw)
    (WP.cons (exec_li hl) (WP.cons (exec_li hc) (WP.block_nil ⟨?_, ?_, ?_, fun r hr => ?_, ?_, rfl, rfl, rfl, rfl⟩)))))
  · simp only [State.write, ↓reduceIte, reduceCtorEq]
  · simp only [State.write, ↓reduceIte, reduceCtorEq]
  · simp only [State.write, ↓reduceIte]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h0, h8, h9, h10⟩ := hr
    simp only [State.write, h0, h8, h9, h10, ↓reduceIte]
  · simp only [State.write, ↓reduceIte, reduceCtorEq]

/-- The state the test starts in. -/
abbrev entry (c : State) : State := c.callEntry.withRegions c.rd c.wr

theorem entry_gpr {c : State} {r : Reg} (h : r ∉ linkRegs) : (entry c).gpr r = c.gpr r := by
  rw [State.withRegions_gpr, c.callEntry_gpr h]

theorem covers_mem {rs rs' : List Region} (h : ∀ r ∈ rs, r ∈ rs') : Covers rs rs' :=
  fun _ _ ⟨r, hr, hc⟩ => ⟨r, h r hr, hc⟩

/-- Memory that differs from `σ`'s only in the return address's slot. -/
abbrev SlotOnly (bits : Nat) (σ : State) (m : Mem) : Prop := Frame [slotR bits σ] σ.mem m

theorem slotOnly_of {bits : Nat} {σ c : State} (af : AF bits σ c) : SlotOnly bits σ c.mem := by
  rw [af.mem]
  exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)

/-- The candidate and the tape do not change. -/
theorem cand_tape {bits : Nat} {σ : State} (hb : Bits bits) (h : WIn bits σ) {m : Mem} (hf : SlotOnly bits σ m) :
    Proof.Dsa.ProbablePrime.candidateAt (layout bits) m (σ.gpr .r3) = cand bits σ ∧
      Spec.Rsa.bytesAt m (σ.gpr .r5) (σ.gpr .r6).toNat = tape σ := by
  obtain hs := shape_of hb
  obtain ⟨hlo, -⟩ := imms hb
  have hfr := h.fr
  refine ⟨?_, ?_⟩
  · simp only [cand, Proof.Dsa.ProbablePrime.candidateAt, Spec.Rsa.bytesAt, layout, BitVec.add_zero]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    have hi' : i < 384 := by
      have h384 : bits / 8 ≤ 384 := by rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
      omega_using [hi, h384]
    refine hf _ fun r hr => ?_
    rw [List.mem_singleton] at hr; subst hr
    exact not_in _ (e := lrOff bits) (.inl (by simp only [lrOff, keyOff]; omega_using [hi'])) (by omega_using [hi'])
      (by omega_using [hlo.1])
  · simp only [tape, Spec.Rsa.bytesAt]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    exact hf.bytes (R := cR σ) (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; exact (h.wR.sub_left (slot_sub h)).symm)
      (Nat.le_of_lt (σ.gpr .r6).isLt) hi

/-- The test's start meets its precondition, with the public data of the
per-width function's. -/
theorem entry_p0 {bits : Nat} {d : PD} {σ c : State} (w : W0 bits d σ) (af : AF bits σ c) :
    P0 bits d (entry c) := by
  obtain h := w.win
  have hsz := h.size
  obtain eg : ∀ r, r ∉ linkRegs → r ∉ [.r0, .r8, .r9, .r10] → (entry c).gpr r = σ.gpr r := fun r h₁ h₂ => by
    rw [entry_gpr h₁, af.gpr r h₂]
  obtain e3 := eg .r3 (by decide) (by decide)
  obtain e4 := eg .r4 (by decide) (by decide)
  obtain e5 := eg .r5 (by decide) (by decide)
  obtain e6 := eg .r6 (by decide) (by decide)
  obtain e7 := eg .r7 (by decide) (by decide)
  obtain esp : (entry c).sp = σ.sp := af.sp
  obtain erd : (entry c).rd = σ.rd := af.rd
  obtain ewr : (entry c).wr = σ.wr := af.wr
  obtain esy : (entry c).syms = σ.syms := af.syms
  obtain hW : cW (entry c) = cW σ := by simp only [cW, e3, e4]
  obtain hR : cR (entry c) = cR σ := by simp only [cR, e5, e6]
  obtain hU : cU (entry c) = cU σ := by simp only [cU, e7]
  obtain hS : cS (entry c) = cS σ := by simp only [cS, esp]
  obtain hf := slotOnly_of af
  obtain ⟨hc, ht⟩ := cand_tape w.hb h hf
  obtain tW : ∀ r ∈ σ.wr, Region.Disjoint ⟨σ.syms TrialTable32.symbol, 8192⟩ r := table_wr w.hk
  obtain tS : Region.Disjoint ⟨σ.syms TrialTable32.symbol, 8192⟩ (slotR bits σ) :=
    (tW _ (by rw [h.wr]; exact List.mem_cons_self)).sub_right (slot_sub h)
  refine ⟨w.hb, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨by rw [esy, erd]; exact table_rd w.hk, fun i hi => ?_, fun r hr => by rw [esy]; exact tW r (ewr ▸ hr)⟩,
    e3.trans w.r3, e4.trans w.r4, e5.trans w.r5, e6.trans w.r6, e7.trans w.r7, esp.trans w.sp,
    by rw [esy]; exact w.T, ?_, ?_⟩
  · rw [esp]; exact h.spLo
  · rw [hR, erd]; exact h.rd
  · rw [hW, hU, ewr]; exact h.wr
  · rw [hW, hR]; exact h.wR
  · rw [hW, hU]; exact h.wU
  · rw [hR, hU]; exact h.rU
  · rw [hS, hW]; exact h.sW
  · rw [hS, hR]; exact h.sR
  · rw [hS, hU]; exact h.sU
  · rw [esp, hW]; exact h.lW
  · rw [esp, hR]; exact h.lR
  · rw [esp, hU]; exact h.lU
  · rw [e3, e4]; exact h.fw
  · rw [e5, e6]; exact h.fr
  · rw [e7]; exact h.fu
  · rw [e4]; simp only [lrOff] at hsz; omega_using [hsz]
  · show Proof.Dsa.ProbablePrime.candidateAt (layout bits) c.mem ((entry c).gpr .r3) % 2 = 1
    rw [e3, hc]; exact h.odd
  · show Spec.Dsa.bitLength (Proof.Dsa.ProbablePrime.candidateAt (layout bits) c.mem ((entry c).gpr .r3)) = bits
    rw [e3, hc]; exact h.bl
  · rw [entry_gpr (by decide)]; exact af.r8
  · rw [entry_gpr (by decide)]; exact af.r9
  · rw [entry_gpr (by decide)]; exact af.r10
  · show c.mem.readW _ 64 = _
    rw [esy, hf.readW (r := ⟨σ.syms TrialTable32.symbol, 8192⟩) (Offset.contains_base _ (by omega_using [hi])
      (by omega_using [hi])) (fun r hr => by rw [List.mem_singleton] at hr; subst hr; exact tS) (by decide)]
    exact table_held w.hk hi
  · show cand bits (entry c) = d.c
    show Proof.Dsa.ProbablePrime.candidateAt (layout bits) c.mem ((entry c).gpr .r3) = d.c
    rw [e3, hc]; exact w.c
  · show Spec.Rsa.bytesAt c.mem ((entry c).gpr .r5) ((entry c).gpr .r6).toNat = d.tape
    rw [e5, e6, ht]; exact w.tape

/-- After the test, from the state `σ` the per-width function started in:
the callee-saved registers, the status in `r3`, `ws` in `r9`, the bytes
of `ws` the contract keeps, the return address in its slot, and the
octets read in `used`. -/
structure CP (bits : Nat) (σ s : State) : Prop where
  pres : ∀ r ∈ preserved, s.gpr r = σ.gpr r
  sp : s.sp = σ.sp
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  r3 : s.gpr .r3 = BitVec.ofNat 64 (Proof.Dsa.ProbablePrime.status (res bits σ))
  r9 : s.gpr .r9 = σ.gpr .r3
  keeps : Proof.Dsa.ModPow.Keeps (σ.gpr .r3) (σ.gpr .r4).toNat (layout bits).scratch σ.mem s.mem
  lr : s.mem.readW (σ.gpr .r3 + BitVec.ofNat 64 (lrOff bits)) 64 = σ.lr
  used : ∀ b rest, res bits σ = some (b, rest) →
    Spec.Rsa.wordsAt s.mem (σ.gpr .r7) 1 = [BitVec.ofNat 64 ((σ.gpr .r6).toNat - rest.length)]

theorem wordsAt1 (m : Mem) (p : Addr) : Spec.Rsa.wordsAt m p 1 = [m.readW p 64] := by
  simp only [Spec.Rsa.wordsAt, List.range_one, List.map_cons, List.map_nil, Nat.mul_zero, BitVec.add_zero]

/-- The call of the test, by `sk`. -/
theorem call_wp (Ri : RoundImpl) (pname : String) {bits : Nat} {d : PD} {σ c : State} (w : W0 bits d σ)
    (af : AF bits σ c) : WP isa (.call pname (shared Ri.name Ri.code)) c (CP bits σ) := by
  obtain h := w.win
  have hsz := h.size
  have hfw := h.fw
  obtain p := entry_p0 w af
  obtain hf := slotOnly_of af
  obtain eg : ∀ r, r ∉ linkRegs → r ∉ [.r0, .r8, .r9, .r10] → (entry c).gpr r = σ.gpr r := fun r h₁ h₂ => by
    rw [entry_gpr h₁, af.gpr r h₂]
  obtain e3 := eg .r3 (by decide) (by decide)
  obtain e4 := eg .r4 (by decide) (by decide)
  obtain e6 := eg .r6 (by decide) (by decide)
  obtain e7 := eg .r7 (by decide) (by decide)
  obtain hres : res bits (entry c) = res bits σ := by
    show Spec.Dsa.probablePrime (cand bits (entry c)) (tape (entry c)) = _
    rw [p.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2, ← w.c, ← w.tape]
  obtain hd : sdepth (shared Ri.name Ri.code) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (shared_stack _ _) Ri.stack) (by decide)
  refine WP.callAny (k := sk) (sk_ok Ri) ⟨bits, p.1, p.2.1, p.2.2.1⟩ (covers_mem fun _ h => h)
    (covers_mem fun _ h => h) (fun s' rd' wr' sp' _ pres' post' => ?_) hd
  obtain co := post' bits p.1 p.2.1
  have ck := co.keeps
  rw [e3, e4] at ck
  -- A byte of `ws` past the bytes the test changes is the first block's.
  obtain kb : ∀ i, i < 8 * (σ.gpr .r4).toNat → (i < saveOff ∨ lrOff bits ≤ i) →
      s'.mem (σ.gpr .r3 + BitVec.ofNat 64 i) = c.mem (σ.gpr .r3 + BitVec.ofNat 64 i) := fun i hi ho =>
    ck i hi (by
      simp only [List.mem_singleton, forall_eq]
      rcases ho with ho | ho
      · exact .inl ho
      · right; simp only [lrOff, saveOff, keyOff] at ho ⊢; omega_using [ho])
  refine ⟨fun r hr => (pres' r hr).trans (af.gpr r (by revert r hr; decide)), sp'.trans af.sp,
    rd'.trans af.rd, wr'.trans af.wr, ?_, ?_, fun i hi hout => ?_, ?_, fun b rest hr => ?_⟩
  · rw [← hres]; exact co.r3
  · exact co.r9.trans e3
  · simp only [layout, List.mem_singleton, forall_eq] at hout
    refine (kb i hi (by simp only [lrOff, saveOff, keyOff] at hout ⊢; omega_using [hout])).trans (hf _ ?_)
    intro r hr
    rw [List.mem_singleton] at hr; subst hr
    exact not_in _ (e := lrOff bits) (by simp only [lrOff, saveOff, keyOff] at hout ⊢; omega_using [hout])
      (by omega_using [hfw, hi]) (by omega_using [hfw, hsz])
  · rw [Mem.readW_congr (m' := c.mem) fun j hj => by
      rw [Offset.add_add]; exact kb _ (by omega_using [hsz, hj]) (.inr (by omega_using []))]
    rw [af.mem]; exact Mem.readW_writeW_self64 _ _ _
  · have hu := co.used b rest (hres ▸ hr)
    rw [e7, e6] at hu
    exact hu

/-- What a per-width function leaves. -/
structure WOut (bits : Nat) (σ f : State) : Prop where
  abi : abiPreserved σ f
  r3 : f.gpr .r3 = BitVec.ofNat 64 (Proof.Dsa.ProbablePrime.status (res bits σ))
  keeps : Proof.Dsa.ModPow.Keeps (σ.gpr .r3) (σ.gpr .r4).toNat (layout bits).scratch σ.mem f.mem
  used : ∀ b rest, res bits σ = some (b, rest) →
    Spec.Rsa.wordsAt f.mem (σ.gpr .r7) 1 = [BitVec.ofNat 64 ((σ.gpr .r6).toNat - rest.length)]

/-- The last block: the return address back, from `ws` in `r9`. -/
abbrev last (bits : Nat) : List Instr := [.load .d .r0 .r9 (lrOff bits), .mtlr .r0]

theorem last_ok {bits : Nat} {σ s : State} (hb : Bits bits) (h : WIn bits σ) (cp : CP bits σ s) :
    WP isa (.block (last bits)) s (WOut bits σ) := by
  obtain ⟨hlo, -⟩ := imms hb
  have hsz := h.size
  obtain hin : InRegions (s.rd ++ s.wr) (s.gpr .r9 + BitVec.ofNat 64 (lrOff bits)) 8 :=
    ⟨cW σ, by rw [cp.wr, h.wr]; exact List.mem_append_right _ List.mem_cons_self, by
      rw [cp.r9]; exact Offset.contains_base _ (by omega_using [hsz]) (by omega_using [hlo])⟩
  refine WP.cons (exec_load_d (by decide) hlo hin) (WP.cons exec_mtlr (WP.block_nil ⟨⟨fun r hr => ?_, cp.sp, ?_⟩,
    ?_, cp.keeps, cp.used⟩))
  · have h0 : r ≠ .r0 := fun e => by subst e; revert hr; decide
    show (s.write .r0 (s.mem.readW (s.gpr .r9 + BitVec.ofNat 64 (lrOff bits)) 64)).gpr r = _
    simp only [State.write, h0, ↓reduceIte]
    exact cp.pres r hr
  · show (s.write .r0 (s.mem.readW (s.gpr .r9 + BitVec.ofNat 64 (lrOff bits)) 64)).gpr .r0 = _
    simp only [State.write, ↓reduceIte]
    rw [cp.r9]; exact cp.lr
  · show (s.write .r0 (s.mem.readW (s.gpr .r9 + BitVec.ofNat 64 (lrOff bits)) 64)).gpr .r3 = _
    simp only [State.write, reduceCtorEq, ↓reduceIte]
    exact cp.r3

/-- The public data of a state. -/
def pdOf (bits : Nat) (σ : State) : PD :=
  ⟨σ.gpr .r3, σ.gpr .r4, σ.gpr .r5, σ.gpr .r6, σ.gpr .r7, σ.sp, σ.syms TrialTable32.symbol, cand bits σ, tape σ⟩

/-- A per-width function: the first block, the test, and the last block. -/
theorem code_wp (Ri : RoundImpl) (pname : String) {bits : Nat} {d : PD} {σ : State} (w : W0 bits d σ) :
    WP isa (code bits pname Ri.name Ri.code) σ (WOut bits σ) := by
  unfold code
  refine WP.seq (WP.mono (args_ok w.hb w.win) fun c af => ?_)
  exact WP.seq (WP.mono (call_wp Ri pname w af) fun s cp => last_ok w.hb w.win cp)

theorem correct (Ri : RoundImpl) (pname : String) {bits : Nat} (hb : Bits bits) (s : State)
    (hs : (contract bits).pre s) :
    ∃ t s', Exec isa (code bits pname Ri.name Ri.code) s t s' ∧ abiPreserved s s' ∧ (contract bits).post s s' := by
  obtain ⟨h, hk⟩ := pre_of hs
  obtain ⟨t, s', he, hc⟩ := code_wp Ri pname (d := pdOf bits s)
    ⟨hb, h, hk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨t, s', he, hc.abi, ?_⟩
  unfold contract Proof.Dsa.ProbablePrime.contract
  refine post_consts.mpr ?_
  sig_post [Proof.Dsa.ProbablePrime.sig, abi, argRegs]
  refine ⟨?_, hc.keeps, hc.used⟩
  rw [hc.r3, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have := status_le (res bits s)
  simp only [res, cand, tape] at this ⊢
  omega_using [this]

/-- The first and last blocks: no secret is involved. -/
theorem first_taint {bits : Nat} (hb : Bits bits) :
    ∃ hc, (VG.Taint.check taint (VG.PPC64LE.Taint.ofRegs [.r3]) (.block (first bits)) hc).isSome = true := by
  rcases hb with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem last_taint {bits : Nat} (hb : Bits bits) :
    ∃ hc, (VG.Taint.check taint (VG.PPC64LE.Taint.ofRegs [.r9]) (.block (last bits)) hc).isSome = true := by
  rcases hb with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩

/-- Two runs of a per-width function with the same public data leak the
same trace: the first block, the test, by its contract, and the last
block, whose address is `ws`. -/
theorem code_ct' (Ri : RoundImpl) (pname : String) {bits : Nat} (hb : Bits bits) :
    RelCT isa (Two (W0 bits)) (code bits pname Ri.name Ri.code) fun _ _ => True := by
  obtain ⟨_, hA⟩ := first_taint hb
  obtain ⟨_, hB⟩ := last_taint hb
  unfold code
  refine RelCT.seq (two_post (Ψ := fun d c => ∃ σ, W0 bits d σ ∧ AF bits σ c)
    (two_taint [.r3] (fun d a b w₁ w₂ => ⟨w₁.sp.trans w₂.sp.symm, fun r hr => by
      rw [List.mem_singleton] at hr; subst hr; rw [w₁.r3, w₂.r3]⟩) hA)
    fun d σ w => WP.mono (args_ok w.hb w.win) fun c af => ⟨σ, w, af⟩) ?_
  refine RelCT.seq (two_post (Ψ := fun d s => ∃ σ, W0 bits d σ ∧ CP bits σ s)
    (RelCT.callEx (sk_ok Ri) (sk_ct Ri) fun c₁ c₂ ⟨d, ⟨σ₁, w₁, af₁⟩, ⟨σ₂, w₂, af₂⟩⟩ => ?_)
    fun d c ⟨σ, w, af⟩ => WP.mono (call_wp Ri pname w af) fun s cp => ⟨σ, w, cp⟩) ?_
  · obtain p₁ := entry_p0 w₁ af₁
    obtain p₂ := entry_p0 w₂ af₂
    exact ⟨c₁.rd, c₁.wr, c₂.rd, c₂.wr, ⟨bits, p₁.1, p₁.2.1, p₁.2.2.1⟩, ⟨bits, p₂.1, p₂.2.1, p₂.2.2.1⟩,
      ⟨bits, d, p₁, p₂⟩, covers_mem fun _ h => h, covers_mem fun _ h => h, covers_mem fun _ h => h,
      covers_mem fun _ h => h⟩
  · exact two_taint [.r9] (fun d a b ⟨σ₁, w₁, c₁⟩ ⟨σ₂, w₂, c₂⟩ => ⟨c₁.sp.trans (w₁.sp.trans (c₂.sp.trans w₂.sp).symm),
      fun r hr => by rw [List.mem_singleton] at hr; subst hr; rw [c₁.r9, c₂.r9, w₁.r3, w₂.r3]⟩) hB

theorem constantTime (Ri : RoundImpl) (pname : String) {bits : Nat} (hb : Bits bits) :
    ConstantTime isa (contract bits).pre (contract bits).pub (code bits pname Ri.name Ri.code) := by
  refine RelCT.constantTime ((code_ct' Ri pname hb).mono (fun s₁ s₂ ⟨h₁, h₂, hp⟩ => ?_) fun _ _ h => h)
  obtain ⟨c₁, k₁⟩ := pre_of h₁
  obtain ⟨c₂, k₂⟩ := pre_of h₂
  unfold contract Proof.Dsa.ProbablePrime.contract at hp
  obtain ⟨hp, hsy⟩ := pub_consts.mp hp
  sig_pub [Proof.Dsa.ProbablePrime.sig, abi, argRegs] at hp
  obtain ⟨hsp, hl, h3, h4, h5, h6, h7⟩ := hp
  obtain ⟨hc, ht⟩ := List.cons.inj hl
  have ht' : tape s₁ = tape s₂ :=
    (List.map_inj_right fun _ _ e => BitVec.eq_of_toNat_eq e).mp ht
  refine ⟨pdOf bits s₁, ⟨hb, c₁, k₁, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨hb, c₂, k₂, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, hsp.symm, (hsy _ List.mem_cons_self).symm, hc.symm,
      ht'.symm⟩⟩

end VG.Proof.Dsa.PPC64LE.Prime

end

end

/-!
# DSA's probable-prime test on PPC64LE: a state meets the precondition

An all-ones candidate of `bits` bits at the start of a working space of
2000 words, an empty tape, and the table at `0x30000`. `verified`: with
`correct` and `constantTime`, the test is verified.
-/

@[expose] public section

namespace VG.Proof.Dsa.PPC64LE.Prime
open VG VG.PPC64LE
open VG.Impl.Dsa.PPC64LE.ProbablePrime
open VG.Proof.MillerRabin.PPC64LE (RoundImpl)

/-- The witness's memory. -/
def satMemory (bits : Nat) : Mem := fun a =>
  if (a - 0x10000#64).toNat < bits / 8 then 0xFF#8
  else constMem 0x30000#64 VG.Impl.RsaKeyGen.TrialTable32.packed a

/-- The witness. -/
def satState (bits : Nat) : State where
  gpr r := if r = .r3 then 0x10000 else if r = .r4 then 2000 else if r = .r5 then 0x5000 else
    if r = .r7 then 0x2000 else 0
  lr := 0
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
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega_using [pos]⟩
    grind

theorem sat_candidate {bits : Nat} (hb : Bits bits) :
    Proof.Dsa.ProbablePrime.candidateAt (layout bits) (satMemory bits) 0x10000#64 = 2 ^ bits - 1 := by
  have hs := shape_of hb
  have hl := hs.hlen8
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
    rw [ite_eq_left (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [hi])]
  unfold Proof.Dsa.ProbablePrime.candidateAt
  rw [bytes, VG.Proof.Dsa.decodeBE_os2ip]
  unfold Spec.Rsa.os2ip
  rw [os2ip_ones, Nat.zero_mul, Nat.zero_add]
  rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul, show 8 * (bits / 8) = bits by rw [← hs.hlen]; omega_using [hl]]

theorem sat_odd {bits : Nat} (hb : Bits bits) :
    Proof.Dsa.ProbablePrime.candidateAt (layout bits) (satMemory bits) 0x10000#64 % 2 = 1 := by
  rw [sat_candidate hb]
  have : 2 ^ bits % 2 = 0 := by
    rw [show bits = (bits - 1) + 1 by rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide, Nat.pow_succ]; omega_using []
  have := Nat.two_pow_pos bits
  omega_arith

theorem sat_length {bits : Nat} (hb : Bits bits) :
    Spec.Dsa.bitLength (Proof.Dsa.ProbablePrime.candidateAt (layout bits) (satMemory bits) 0x10000#64) = bits := by
  rw [sat_candidate hb]
  have low : 1 ≤ bits := by rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
  have half : 2 ^ bits = 2 ^ (bits - 1) * 2 := by
    rw [← Nat.pow_succ]; congr 1; omega_using [low]
  have pos := Nat.two_pow_pos (bits - 1)
  exact (VG.Proof.Dsa.bitLength_iff_bounds (by omega_using [low])).mpr ⟨by omega_using [half], by omega_using [half, pos]⟩

theorem single_held {m : Mem} {f : String → Addr} {name : String} {words : List (BitVec 64)}
    (H : ∀ i < words.length, m.readW (f name + BitVec.ofNat 64 (8 * i)) 64 = words.getD i 0) :
    Abi.constsHeld m f [(name, words)] := by
  intro c mem
  obtain rfl := List.mem_singleton.mp mem
  exact H

theorem sat_table {bits : Nat} (hb : Bits bits) :
    Abi.constsHeld (satMemory bits) (fun _ => 0x30000#64) VG.Impl.RsaKeyGen.TrialTable32.consts := by
  apply single_held
  intro i index
  have fit : 8 * VG.Impl.RsaKeyGen.TrialTable32.packed.length ≤ 2 ^ 64 := by
    rw [VG.Proof.RsaKeyGen.TrialTable32.packed_length]; decide
  have small : i < 1024 := by rw [VG.Proof.RsaKeyGen.TrialTable32.packed_length] at index; exact index
  have h384 : bits / 8 ≤ 384 := by rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
  refine Eq.trans (Mem.readW_congr (m := satMemory bits)
    (m' := constMem 0x30000 VG.Impl.RsaKeyGen.TrialTable32.packed) ?_)
    (constMem_held 0x30000 VG.Impl.RsaKeyGen.TrialTable32.packed fit i index)
  intro j hj
  change (if _ then _ else _) = _
  rw [ite_eq_right (by simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [small, h384, hj])]
  rfl

theorem packed_regions (f : String → Addr) :
    Abi.constRegions f [(VG.Impl.RsaKeyGen.TrialTable32.symbol, VG.Impl.RsaKeyGen.TrialTable32.packed)] =
      [⟨f VG.Impl.RsaKeyGen.TrialTable32.symbol, 8192⟩] := by
  rw [Abi.constRegions_cons, Abi.constRegions_nil,
    VG.Proof.RsaKeyGen.TrialTable32.packed_length]

theorem satisfiable {bits : Nat} (hb : Bits bits) : ∃ s, (contract bits).pre s := by
  have hs := shape_of hb
  have hkw : keyOff + 8 * keyWords bits + 8 ≤ 16000 := by rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨satState bits, ?_⟩
  unfold contract Proof.Dsa.ProbablePrime.contract
  refine pre_consts.mpr ⟨?_, ?_⟩
  · sig_pre [Proof.Dsa.ProbablePrime.sig, abi, argRegs, stripConsts]
    sig_and_intros
    all_goals first
      | exact sat_odd hb
      | exact sat_length hb
      | (show _ ≤ 8 * 2000; omega_using [hkw])
      | decide
      | exact Region.disjoint_of_sep (by decide +kernel)
  · refine ⟨?_, sat_table hb, ?_, ?_⟩
    · simp only [constRegs, packed_regions]; rfl
    · simp only [constRegs, packed_regions]
      simp only [List.forall_mem_singleton, satState, abi, List.forall_mem_cons, List.forall_mem_append, stackBelow]
      refine ⟨by decide, ?_, ?_⟩ <;> repeat' constructor
      all_goals exact Region.disjoint_of_sep (by decide +kernel)
    · simp only [constRegs, packed_regions, List.forall_mem_singleton, satState]
      decide

/-- `vg_dsa_probable_prime_{bits}`, calling the round `Ri`, is verified. -/
theorem verified (Ri : RoundImpl) (pname : String) (bits : Nat) (hb : Bits bits := by decide) :
    Verified target (code bits pname Ri.name Ri.code) (contract bits) :=
  ⟨correct Ri pname hb, constantTime Ri pname hb, satisfiable hb⟩

end VG.Proof.Dsa.PPC64LE.Prime

end

end

/-! # DSA parameter generation on PPC64LE: the two geometries

`geo qLen G v ck pCall`: the geometry of a `qLen`-octet subgroup, hashing
with `G`, testing q with the probable-prime function over the Miller–Rabin
round `v`, p by `pCall`, and checking the domain with `ck`; `geo1` serves
(1024, 160), `geo2` (2048, 256) and (3072, 256), testing p by the function
of its width. `geoOk1`, `geoOk2`: their proofs, for every call they serve;
`params_verified`: the two meet the contract of `vg_dsa_parameter_search`,
and `search_params` with `vg_dsa_check_parameters` as the check.
-/

@[expose] public section

namespace VG.Proof.Dsa.PPC64LE.Gen
open VG VG.PPC64LE
open VG.Impl.Dsa.PPC64LE.Generation
open VG.Proof.MillerRabin.PPC64LE (RoundImpl)

/-- The probable-prime test of `pL`-octet numbers over the round `v`: its name. -/
def pName (pL : Nat) (v : RoundImpl) : String :=
  s!"vg_dsa_probable_prime_{(Impl.Dsa.PPC64LE.ProbablePrime.layout (8 * pL)).bits}" ++ v.suffix

/-- Its code. -/
def pCode (pL : Nat) (v : RoundImpl) : Prog isa :=
  Impl.Dsa.PPC64LE.ProbablePrime.code (8 * pL) ("vg_dsa_probable_prime" ++ v.suffix) v.name v.code

/-- The geometry of a `qLen`-octet subgroup, hashing with `G`, testing q
with the round `v`, p by `pCall`, checking with `ck`. -/
def geo (qLen : Nat) (G : Hash) (v : RoundImpl) (ck pCall : Prog isa) : Geo where
  qLen := qLen
  G := G
  qName := pName qLen v
  qCode := pCode qLen v
  pCall := pCall
  checkName := "vg_dsa_check_parameters"
  checkCode := ck

/-- A per-width test uses the stack of the round the test it calls calls. -/
theorem prime_stack (bits : Nat) (pname name : String) (rc : Prog isa) :
    sdepth (Impl.Dsa.PPC64LE.ProbablePrime.code bits pname name rc) ≤ sdepth rc := by
  simp only [Impl.Dsa.PPC64LE.ProbablePrime.code, sdepth, Nat.max_le, Nat.zero_le, and_true, true_and]
  exact VG.Proof.Dsa.PPC64LE.Prime.shared_stack name rc

theorem primeOk (v : RoundImpl) (pname : String) (bits : Nat)
    (hb : VG.Proof.Dsa.PPC64LE.Prime.Bits bits := by decide) :
    PrimeOk (Impl.Dsa.PPC64LE.ProbablePrime.layout bits)
      (Impl.Dsa.PPC64LE.ProbablePrime.code bits pname v.name v.code) :=
  ⟨VG.Proof.Dsa.PPC64LE.Prime.verified v pname bits hb, Nat.le_trans (prime_stack bits pname v.name v.code) v.stack⟩

/-- A test's layout in the working space of the tests of a `pLen`-byte search. -/
theorem lay_ok (pL bits : Nat) (h : Impl.Dsa.PPC64LE.ProbablePrime.keyOff +
      8 * Impl.Dsa.PPC64LE.ProbablePrime.keyWords bits + 8 ≤ 8 * wWords pL)
    (hc : bits / 8 ≤ 8 * wWords pL) :
    (Impl.Dsa.PPC64LE.ProbablePrime.layout bits).size ≤ 8 * wWords pL ∧
      (∀ r ∈ (Impl.Dsa.PPC64LE.ProbablePrime.layout bits).scratch, r.1 + r.2 ≤ 8 * wWords pL) ∧
      (Impl.Dsa.PPC64LE.ProbablePrime.layout bits).candidate = 0 ∧
      (Impl.Dsa.PPC64LE.ProbablePrime.layout bits).bits / 8 ≤ 8 * wWords pL := by
  refine ⟨?_, ?_, rfl, hc⟩ <;>
    simp only [Impl.Dsa.PPC64LE.ProbablePrime.layout, List.mem_singleton, forall_eq,
      Impl.Dsa.PPC64LE.ProbablePrime.saveOff, Impl.Dsa.PPC64LE.ProbablePrime.keyOff] at h ⊢ <;>
    omega_using [h]

/-- The call of the probable-prime test of `pL`-octet numbers, for a search of that width. -/
theorem callOk (v : RoundImpl) {G : GP} {pL : Nat} (hp : G.pLen = pL)
    (hb : VG.Proof.Dsa.PPC64LE.Prime.Bits (8 * pL))
    (lp : Impl.Dsa.PPC64LE.ProbablePrime.keyOff + 8 * Impl.Dsa.PPC64LE.ProbablePrime.keyWords (8 * pL) + 8 ≤
      8 * wWords pL) (hc : 8 * pL / 8 ≤ 8 * wWords pL) :
    PrimeCallOk G (Impl.Dsa.PPC64LE.ProbablePrime.layout (8 * pL)) (.call (pName pL v) (pCode pL v)) := by
  obtain ⟨hs, hr, -, -⟩ := lay_ok pL (8 * pL) lp hc
  exact primeCall_vp (primeOk v _ (8 * pL) hb) (by rw [hp]; exact hs) (by rw [hp]; exact hr)

/-- A geometry's proofs, from its facts that do not depend on the call. -/
theorem genOk {g : Geo} {HO : HashOk g.G} {pL qL : Nat} {G : GP} (hex : ∃ σ, CIn 176 σ ∧ mkG σ = G)
    (hp : G.pLen = pL) (hq : G.qLen = qL) (gq : g.qLen = qL)
    (okq : PrimeOk (Impl.Dsa.PPC64LE.ProbablePrime.layout (8 * qL)) g.qCode)
    (okp : PrimeCallOk G (Impl.Dsa.PPC64LE.ProbablePrime.layout (8 * pL)) g.pCall)
    (lq : Impl.Dsa.PPC64LE.ProbablePrime.keyOff + 8 * Impl.Dsa.PPC64LE.ProbablePrime.keyWords (8 * qL) + 8 ≤
      8 * wWords pL)
    (hcq : 8 * qL / 8 ≤ 8 * wWords pL) (hcp : 8 * pL / 8 ≤ 8 * wWords pL)
    (gcert : CertC qL) (hck : CheckOk g.checkCode) (hk4 : 4 * g.G.k = qL)
    (hH : ∀ m, HO.H m = Spec.Dsa.seedHash (8 * qL) m)
    (hlen : ∀ bs, 8 * (Spec.Dsa.seedHash (8 * qL) bs).length = 8 * qL) :
    GenOk G g HO (Impl.Dsa.PPC64LE.ProbablePrime.layout (8 * qL))
      (Impl.Dsa.PPC64LE.ProbablePrime.layout (8 * pL)) := by
  obtain ⟨σ, pre, rfl⟩ := hex
  subst hp hq
  obtain ⟨qs, qr, qc, qf⟩ := lay_ok _ _ lq hcq
  exact {
    okq, okp, gcert, hck, hk4, hH, hlen
    qlay := ⟨rfl, qc, qs, qr, qf⟩
    lay := ⟨rfl, rfl, hcp⟩
    hlq := pre.lens
    hq := gq
    hwl := by simp [mkG, Spec.Rsa.bytesAt]
    h64 := BitVec.isLt _
    hqL := rfl
    k0 := pre.seeds }

/-- The test of p for (1024, 160) parameters. -/
def pCall1 (v : RoundImpl) : Prog isa := .call (pName 128 v) (pCode 128 v)

/-- The test of p for (2048, 256) and (3072, 256) parameters: that of its width. -/
def pCall23 (v : RoundImpl) : Prog isa := pCall2 256 (pName 256 v) (pCode 256 v) (pName 384 v) (pCode 384 v)

def geo1 (v : RoundImpl) (ck : Prog isa) : Geo := geo 20 sha1 v ck (pCall1 v)
def geo2 (v : RoundImpl) (ck : Prog isa) : Geo := geo 32 sha256 v ck (pCall23 v)

theorem cert1 : CertC 20 := ⟨_, by taint_decide_rel, by rfl⟩
theorem cert2 : CertC 32 := ⟨_, by taint_decide_rel, by rfl⟩

def geoOk1 (v : RoundImpl) {ck : Prog isa} (hck : CheckOk ck) : GeoOk (geo1 v ck) (· = 128) 20 where
  HO := sha1Ok
  Lq := Impl.Dsa.PPC64LE.ProbablePrime.layout 160
  Lp p := Impl.Dsa.PPC64LE.ProbablePrime.layout (8 * p)
  ok G hex hp hq := by
    obtain hp : G.pLen = 128 := hp
    rw [hp]
    exact genOk hex hp hq rfl (primeOk v _ 160) (callOk v hp (by decide) (by decide) (by decide)) (by decide)
      (by decide) (by decide) cert1 hck rfl (fun _ => rfl) (fun bs => by
        show 8 * (Spec.Sha1.hash bs).length = _; rw [sha1_length])
  hlb := by exact (by decide : Proof.Sha1.md.lenBytes 20 =
    [0, 0, 0, 0, 0, 0, BitVec.ofNat 8 (8 * 20 / 256), BitVec.ofNat 8 (8 * 20 % 256)])

def geoOk2 (v : RoundImpl) {ck : Prog isa} (hck : CheckOk ck) :
    GeoOk (geo2 v ck) (fun p => p = 256 ∨ p = 384) 32 where
  HO := sha256Ok
  Lq := Impl.Dsa.PPC64LE.ProbablePrime.layout 256
  Lp p := Impl.Dsa.PPC64LE.ProbablePrime.layout (8 * p)
  ok G hex hp hq := by
    rcases hp with hp | hp
    · rw [hp]
      exact genOk hex hp hq rfl (primeOk v _ 256)
        (primeCall2_vp (by decide) (.inl ⟨hp, callOk v hp (by decide) (by decide) (by decide)⟩)) (by decide)
        (by decide) (by decide) cert2 hck rfl (fun _ => rfl) (fun bs => by
          show 8 * (Spec.Sha256.hash bs).length = _; rw [sha256_length])
    · rw [hp]
      exact genOk hex hp hq rfl (primeOk v _ 256)
        (primeCall2_vp (by decide) (.inr ⟨by rw [hp]; decide, callOk v hp (by decide) (by decide) (by decide)⟩))
        (by decide) (by decide) (by decide) cert2 hck rfl (fun _ => rfl) (fun bs => by
          show 8 * (Spec.Sha256.hash bs).length = _; rw [sha256_length])
  hlb := by exact (by decide : Proof.Sha256.md.lenBytes 32 =
    [0, 0, 0, 0, 0, 0, BitVec.ofNat 8 (8 * 32 / 256), BitVec.ofNat 8 (8 * 32 % 256)])

/-- `vg_dsa_parameter_search` over the round `v` and the check `ck` meets
its contract. -/
theorem params_verified (v : RoundImpl) {ck : Prog isa} (hck : CheckOk ck) :
    Verified target (code (geo1 v ck) (geo2 v ck))
      (Proof.Dsa.parameterSearchAskedContract (abi.withConsts Impl.RsaKeyGen.TrialTable32.consts) 176) :=
  search_verified (geoOk1 v hck) (geoOk2 v hck)

/-- `vg_dsa_check_parameters`, which uses no stack. -/
theorem checkOk : CheckOk Impl.Dsa.PPC64LE.Params.checkParameters :=
  ⟨Proof.Dsa.PPC64LE.checkParameters_verified, by decide⟩

/-- The geometries with `vg_dsa_check_parameters` as the check. -/
def gen1 (v : RoundImpl) : Geo := geo1 v Impl.Dsa.PPC64LE.Params.checkParameters
def gen2 (v : RoundImpl) : Geo := geo2 v Impl.Dsa.PPC64LE.Params.checkParameters

/-- `vg_dsa_parameter_search` over the round `v` meets its contract. -/
theorem search_params (v : RoundImpl) :
    Verified target (code (gen1 v) (gen2 v))
      (Proof.Dsa.parameterSearchAskedContract (abi.withConsts Impl.RsaKeyGen.TrialTable32.consts) 176) :=
  params_verified v checkOk

end VG.Proof.Dsa.PPC64LE.Gen
