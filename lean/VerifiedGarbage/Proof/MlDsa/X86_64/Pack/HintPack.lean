module

import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
public import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Hint
public import VerifiedGarbage.Proof.MlDsa.Pack.Hint
public import VerifiedGarbage.Proof.MlDsa.Pack.Mem
public import VerifiedGarbage.Proof.MlKem.X86_64.Contracts
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.MlKem.X86_64.Rel
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.Framework.X86_64.Words
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.SimpleBitPack
import VerifiedGarbage.Proof.MlKem.X86_64.CompressEncode
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Hint
meta import VerifiedGarbage.Proof.MlDsa.Pack.Hint
meta import VerifiedGarbage.Proof.MlDsa.Pack.Mem
meta import VerifiedGarbage.Proof.MlKem.X86_64.Contracts
meta import VerifiedGarbage.Proof.MlKem.X86_64.Wp
meta import VerifiedGarbage.Proof.MlKem.X86_64.Rel
meta import VerifiedGarbage.Proof.Framework.WriteBytes
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.SimpleBitPack
meta import VerifiedGarbage.Proof.MlKem.X86_64.CompressEncode
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
public import VerifiedGarbage.Proof.Framework.X86_64.Taint
public import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Proof.Framework.Mem

/-! ### `MlDsa.X86_64.Pack.MemTaint`, which this module and modules that import it used -/

section

/-!
# Taint tracking over memory both runs agree on (x86-64)

The x86-64 counterpart of ML-KEM's AArch64 `memTaint`
(`Proof/MlKem/AArch64/MemTaint.lean`).

The taint analysis (`Proof/Framework/X86_64/Taint.lean`) treats memory as
secret. `memTaint` is one for code that runs from states whose permitted
memory both runs agree on (`MemEq`): every byte load (`movzx8`) and 32-bit
load (`mov32` from memory) it makes is then public, and a byte or 32-bit
store keeps the agreement if it stores a public value at a public address.
It proves constant time for code whose branches and addresses depend on the
contents of such memory: `vg_mldsa_hint_bit_pack` and
`vg_mldsa_hint_bit_unpack`, which may leak their input (the only memory
they read) once they have zeroed their output (the only memory they
write).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Pack

open VG VG.X86_64
open VG.X86_64.Taint (T pub xpub dstOf exec_nonstore memPub)

/-- `m₁` and `m₂` agree on every byte of the regions `rs`. -/
def MemEq (rs : List Region) (m₁ m₂ : Mem) : Prop := ∀ x, InRegions rs x 1 → m₁ x = m₂ x

/-- The registers `τ` agree, and the permissions and the memory they permit. -/
def MAgree (τ : T) (s₁ s₂ : State) : Prop :=
  X86_64.Taint.Agree τ s₁ s₂ ∧ s₁.rd = s₂.rd ∧ s₁.wr = s₂.wr ∧ MemEq (s₁.rd ++ s₁.wr) s₁.mem s₂.mem

/-- The loads whose value the analysis makes public, and the register they
write. -/
def loadDst : Instr → Option Reg
  | .movzx8 d _ => some d
  | .mov32 d (.mem _) => some d
  | _ => none

/-- Loads are public; byte and 32-bit stores must store public values; other
instructions that write memory are not analysed. A vector register is public
once it is loaded, and stays so while the operations on it are on public
registers alone. -/
def mstep (τ : T) (i : Instr) : Option T :=
  match loadDst i with
  | some d => (X86_64.Taint.step τ i).map fun τ' => { τ' with regs := τ'.regs.insert d }
  | none => match i with
    | .store8 _ r | .store32 _ r => if pub τ r then X86_64.Taint.step τ i else none
    | .movdquLoad d m => if memPub τ m then some { τ with xregs := τ.xregs.insert d } else none
    | .xop (.movq d r) => if pub τ r then some { τ with xregs := τ.xregs.insert d } else none
    | .xop (.bin _ d r) => if xpub τ d && xpub τ r then some τ else none
    | .xop (.shift _ d _) => if xpub τ d then some τ else none
    | _ => if (dstOf i).isSome then X86_64.Taint.step τ i else none

theorem MemEq.read {rs : List Region} {m₁ m₂ : Mem} (h : MemEq rs m₁ m₂) {a : Addr} {n : Nat}
    (hi : InRegions rs a n) (hn : n < 2 ^ 64) : m₁.read a n = m₂.read a n := by
  obtain ⟨r, hr, hc⟩ := hi
  exact Mem.read_congr fun i hi' =>
    h _ ⟨r, hr, hc.byte (by rw [Mem.sub_ofNat_toNat a (by omega_using [hn, hi'])]; exact hi')⟩

theorem MemEq.writeW {rs : List Region} {m₁ m₂ : Mem} (h : MemEq rs m₁ m₂) (a : Addr) {w : Nat}
    (v : BitVec w) : MemEq rs (m₁.writeW a v) (m₂.writeW a v) := fun x hx => by
  simp only [Mem.writeW, Mem.write]
  split
  · rfl
  · exact h x hx

/-- A register made public, whose values agree. -/
theorem agree_insert {τ : T} {s₁ s₂ : State} (ha : X86_64.Taint.Agree τ s₁ s₂) {d : Reg}
    (hd : s₁.gpr d = s₂.gpr d) : X86_64.Taint.Agree { τ with regs := τ.regs.insert d } s₁ s₂ :=
  ⟨⟨fun r hr => by
      rcases RegSet.mem_insert.mp hr with rfl | hr
      · exact hd
      · exact ha.rf.1 r hr, ha.rf.2⟩, ha.wr, ha.wf₁, ha.wf₂, ha.ok, ha.slots, ha.lo, ha.xr⟩

/-- A vector register written, with the same value in both runs, and made public (if it was not). -/
theorem agree_setXmm {τ τ' : T} {s₁ s₂ : State} (ha : MAgree τ s₁ s₂) {d : XReg} {v₁ v₂ : BitVec 128} (hv : v₁ = v₂)
    (h : τ' = { τ with xregs := τ'.xregs }) (hx : ∀ r ∈ τ'.xregs, r = d ∨ r ∈ τ.xregs) :
    MAgree τ' (s₁.setXmm d v₁) (s₂.setXmm d v₂) := by
  subst hv
  rw [h]
  refine ⟨⟨ha.1.rf, ha.1.wr, ha.1.wf₁, ha.1.wf₂, ha.1.ok, ha.1.slots, ha.1.lo, fun r hr => ?_⟩, ha.2⟩
  simp only [State.setXmm]
  split
  · rfl
  · rename_i h; exact ha.1.xr r ((hx r hr).resolve_left h)

theorem memPub_of_step {τ τ' : T} {i : Instr} {d : Reg} {m : MemOp}
    (hi : i = .movzx8 d m ∨ i = .mov32 d (.mem m)) (hs : X86_64.Taint.step τ i = some τ') :
    memPub τ m = true := by
  cases hmp : memPub τ m
  · rcases hi with rfl | rfl <;> simp [X86_64.Taint.step, X86_64.Taint.srcOk, hmp] at hs
  · rfl

theorem mstep_sound {τ τ' : T} {i : Instr} {s₁ s₂ s₁' s₂' : State} (ha : MAgree τ s₁ s₂)
    (hs : mstep τ i = some τ') (e₁ : exec i s₁ = some s₁') (e₂ : exec i s₂ = some s₂') :
    addrs i s₁ = addrs i s₂ ∧ MAgree τ' s₁' s₂' := by
  unfold mstep at hs
  split at hs
  · -- A load.
    rename_i d hd
    obtain ⟨τ₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨hadd, ht⟩ := X86_64.Taint.step_sound ha.1 h₀ e₁ e₂
    have hdst : dstOf i = some d := by
      cases i <;> simp only [loadDst, reduceCtorEq] at hd
      · rename_i src; cases src <;> simp only [reduceCtorEq, Option.some.injEq] at hd; subst hd; rfl
      · simp only [Option.some.injEq] at hd; subst hd; rfl
    obtain ⟨r₁, w₁, m₁, -⟩ := exec_nonstore hdst e₁
    obtain ⟨r₂, w₂, m₂, -⟩ := exec_nonstore hdst e₂
    refine ⟨hadd, agree_insert ht ?_, by rw [r₁, r₂, ha.2.1], by rw [w₁, w₂, ha.2.2.1], by
      rw [m₁, m₂, r₁, w₁]; exact ha.2.2.2⟩
    cases i <;> simp only [loadDst, reduceCtorEq] at hd
    · rename_i d' src
      cases src <;> simp only [reduceCtorEq, Option.some.injEq] at hd
      subst hd
      rename_i m
      have hm := memPub_of_step (.inr rfl) h₀
      have ea := ha.1.ea hm
      simp only [exec, readSrc32, State.load32, Option.map_eq_some_iff] at e₁ e₂
      obtain ⟨v₁, l₁, rfl⟩ := e₁; obtain ⟨v₂, l₂, rfl⟩ := e₂
      split at l₁ <;> [rename_i hi; cases l₁]
      split at l₂ <;> [skip; cases l₂]
      cases l₁; cases l₂
      simp only [State.setReg32, State.setReg, ite_true, Mem.readW, ← ea, ha.2.2.2.read hi (by decide)]
    · rename_i m
      simp only [Option.some.injEq] at hd; subst hd
      have hm := memPub_of_step (.inl rfl) h₀
      have ea := ha.1.ea hm
      simp only [exec, State.load8, Option.map_eq_some_iff] at e₁ e₂
      obtain ⟨v₁, l₁, rfl⟩ := e₁; obtain ⟨v₂, l₂, rfl⟩ := e₂
      split at l₁ <;> [rename_i hi; cases l₁]
      split at l₂ <;> [skip; cases l₂]
      cases l₁; cases l₂
      simp only [State.setReg, ite_true, ← ea, ha.2.2.2 _ hi]
  · split at hs
    · -- A store.
      rename_i m r _
      split at hs <;> [rename_i hr; cases hs]
      obtain ⟨hadd, ht⟩ := X86_64.Taint.step_sound ha.1 hs e₁ e₂
      have hm : memPub τ m = true := by
        cases hmp : memPub τ m
        · simp [X86_64.Taint.step, X86_64.Taint.storeStep, hmp] at hs
        · rfl
      have ea := ha.1.ea hm
      simp only [exec, State.store8] at e₁ e₂
      split at e₁ <;> [skip; cases e₁]
      split at e₂ <;> [skip; cases e₂]
      cases e₁; cases e₂
      refine ⟨hadd, ht, ha.2.1, ha.2.2.1, ?_⟩
      rw [ea, ha.1.reg hr]
      exact ha.2.2.2.writeW _ _
    · rename_i m r _
      split at hs <;> [rename_i hr; cases hs]
      obtain ⟨hadd, ht⟩ := X86_64.Taint.step_sound ha.1 hs e₁ e₂
      have hm : memPub τ m = true := by
        cases hmp : memPub τ m
        · simp [X86_64.Taint.step, X86_64.Taint.storeStep, hmp] at hs
        · rfl
      have ea := ha.1.ea hm
      simp only [exec, State.store32] at e₁ e₂
      split at e₁ <;> [skip; cases e₁]
      split at e₂ <;> [skip; cases e₂]
      cases e₁; cases e₂
      refine ⟨hadd, ht, ha.2.1, ha.2.2.1, ?_⟩
      rw [ea, ha.1.reg hr]
      exact ha.2.2.2.writeW _ _
    · -- A vector register loaded.
      rename_i d m _
      split at hs <;> [rename_i hm; cases hs]
      cases hs
      have ea := ha.1.ea hm
      simp only [exec, State.load128, Option.map_eq_some_iff] at e₁ e₂
      obtain ⟨v₁, l₁, rfl⟩ := e₁; obtain ⟨v₂, l₂, rfl⟩ := e₂
      split at l₁ <;> [rename_i hi; cases l₁]
      split at l₂ <;> [skip; cases l₂]
      cases l₁; cases l₂
      refine ⟨by simp only [addrs, ea], agree_setXmm ha ?_ rfl fun r hr => RegSet.mem_insert.mp hr⟩
      simp only [Mem.readW, ← ea, ha.2.2.2.read hi (by decide)]
    · rename_i d r _
      split at hs <;> [rename_i hr; cases hs]
      cases hs; cases e₁; cases e₂
      exact ⟨rfl, agree_setXmm ha (by rw [ha.1.reg hr]) rfl fun r hr => RegSet.mem_insert.mp hr⟩
    · rename_i d r _
      split at hs <;> [rename_i hr; cases hs]
      cases hs; cases e₁; cases e₂
      rw [Bool.and_eq_true] at hr
      exact ⟨rfl, agree_setXmm ha (by rw [ha.1.xr _ hr.1, ha.1.xr _ hr.2]) rfl fun _ hr => .inr hr⟩
    · rename_i d n _
      split at hs <;> [rename_i hr; cases hs]
      cases hs; cases e₁; cases e₂
      exact ⟨rfl, agree_setXmm ha (by rw [ha.1.xr _ hr]) rfl fun _ hr => .inr hr⟩
    · -- An instruction that writes one register.
      split at hs <;> [rename_i hd; cases hs]
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hd
      obtain ⟨hadd, ht⟩ := X86_64.Taint.step_sound ha.1 hs e₁ e₂
      obtain ⟨r₁, w₁, m₁, -⟩ := exec_nonstore hd e₁
      obtain ⟨r₂, w₂, m₂, -⟩ := exec_nonstore hd e₂
      exact ⟨hadd, ht, by rw [r₁, r₂, ha.2.1], by rw [w₁, w₂, ha.2.2.1], by
        rw [m₁, m₂, r₁, w₁]; exact ha.2.2.2⟩

/-- Taint tracking over memory both runs agree on, for x86-64. -/
def memTaint : VG.Taint isa where
  T := T
  Agree := MAgree
  step := mstep
  step_sound := mstep_sound
  condPub τ _ := τ.flags
  cond_sound ha hc := X86_64.Taint.cond_sound ha.1 hc
  meet := X86_64.Taint.meet
  meet_left h := ⟨X86_64.Taint.meet_left h.1, h.2⟩
  meet_right h := ⟨X86_64.Taint.meet_right h.1, h.2⟩
  le := X86_64.Taint.leK
  le_sound hle h := ⟨X86_64.Taint.le_sound (X86_64.Taint.leK_eq ▸ hle) h.1, h.2⟩
  call _ := none
  call_sound _ hs _ _ := by cases hs
  ret _ := none
  ret_sound _ hs _ _ := by cases hs
  push _ _ := none
  push_sound _ hs _ _ := by cases hs
  pop _ _ := none
  pop_sound _ hs _ _ := by cases hs

end VG.Proof.MlDsa.X86_64.Pack

end

end

/-!
# ML-DSA on x86-64: `vg_mldsa_hint_bit_pack`

The code follows the fold form of `HintBitPack` (`Pack/Hint.lean`) step by
step: the bytes of `y` are the array of the spec, and `rax` its index, which
stays below `ω` because it counts the 1s before the current coefficient
(`hpIdx_lt`).

Constant time but for the hint: once `y` is zeroed, the two runs agree on
all the memory the function may access (the hint, which the contract lets it
leak, and `y`), and `memTaint` proves the rest.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Pack

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Pack
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem.X86_64 (Keep Keep.refl Keep.trans Keep.mono Keep.gpr WP.keep retR pR dArg regsLo agree_regsLo
  gprPreserved_of ofNat64_pred ofNat64_beq_zero wp_countdown ifp ifn b8_eq64)
open VG.Proof.MlKem (bytesAt_writeW8 bytesAt_length bytesAt_getD bytesAt_eq)
open VG.Proof.MlDsa.Pack

/-- `vg_mldsa_hint_bit_pack(h = rdi, hlen = rsi, omega = edx, y = rcx, len = r8)`. -/
def hintBitPackK : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rdi, (s.gpr .rsi).toNat * 4⟩] ∧ s.wr = [⟨s.gpr .rcx, (s.gpr .r8).toNat⟩] ∧
    Region.Disjoint ⟨s.gpr .rdi, (s.gpr .rsi).toNat * 4⟩ ⟨s.gpr .rcx, (s.gpr .r8).toNat⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rdi, (s.gpr .rsi).toNat * 4⟩ ∧ (retR s).Disjoint ⟨s.gpr .rcx, (s.gpr .r8).toNat⟩ ∧
    (dArg s .rdx, (s.gpr .r8).toNat - dArg s .rdx) ∈ hintParams ∧ dArg s .rdx ≤ (s.gpr .r8).toNat ∧
    (s.gpr .rsi).toNat = 256 * ((s.gpr .r8).toNat - dArg s .rdx) ∧
    hintOnes (hintAt s.mem (s.gpr .rdi) ((s.gpr .r8).toNat - dArg s .rdx)) ≤ dArg s .rdx
  post s s' := bytesAt s'.mem (s.gpr .rcx) (s.gpr .r8).toNat =
    hintBitPack (dArg s .rdx) ((s.gpr .r8).toNat - dArg s .rdx)
      (hintAt s.mem (s.gpr .rdi) ((s.gpr .r8).toNat - dArg s .rdx))
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧
    s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .rsp = s₂.gpr .rsp ∧ (s₁.gpr .rdx).setWidth 32 = (s₂.gpr .rdx).setWidth 32 ∧
    (List.range (s₁.gpr .rsi).toNat).map (fun i => (coeffAt s₁.mem (s₁.gpr .rdi) i).toNat) =
      (List.range (s₂.gpr .rsi).toNat).map (fun i => (coeffAt s₂.mem (s₂.gpr .rdi) i).toNat)

theorem ea_idx (s : State) (b i : Reg) : s.ea (atIdx b i) = s.gpr b + s.gpr i := by
  simp [State.ea, atIdx]

theorem mem_hintParams {ω k : Nat} (h : (ω, k) ∈ hintParams) : 4 ≤ k ∧ k ≤ 8 ∧ ω ≤ 80 := by
  simp only [hintParams, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  omega_using [h]

/-- Coefficient `j` of polynomial `i` of the hint at `p`. -/
theorem hintAt_get {m : Mem} {p : Addr} {k i j : Nat} (hi : i < k) (hj : j < n) :
    ((hintAt m p k).getD i noHint)[j]! = decide (coeffAt m p (256 * i + j) ≠ 0) := by
  rw [hintAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some, getElem!_pos _ j hj, Vector.getElem_ofFn]

theorem hintAt_length (m : Mem) (p : Addr) (k : Nat) : (hintAt m p k).length = k := by simp [hintAt]

section
variable {s₀ : State} (hp : hintBitPackK.pre s₀)

/-- The arguments. -/
abbrev hω (s₀ : State) : Nat := dArg s₀ .rdx
abbrev hk (s₀ : State) : Nat := (s₀.gpr .r8).toNat - dArg s₀ .rdx
abbrev hLen (s₀ : State) : Nat := (s₀.gpr .r8).toNat
abbrev hH (s₀ : State) : List (Vector Bool n) := hintAt s₀.mem (s₀.gpr .rdi) (hk s₀)

include hp in
theorem hp_facts : 4 ≤ hk s₀ ∧ hk s₀ ≤ 8 ∧ hω s₀ ≤ 80 ∧ hω s₀ + hk s₀ = hLen s₀ ∧
    (s₀.gpr .rsi).toNat * 4 = 1024 * hk s₀ := by
  have := mem_hintParams hp.2.2.2.2.2.1
  have := hp.2.2.2.2.2.2.1
  have := hp.2.2.2.2.2.2.2.1
  simp only [hk, hω, hLen] at *
  omega_arith

/-- A byte or word that is all 1s where `b` is. -/
theorem satW (b : Bool) : satSignedWord (bif b then 0xFFFFFFFF else 0) = bif b then 0xFFFF else 0 := by
  cases b <;> decide
theorem satB (b : Bool) : satSignedByte (bif b then 0xFFFF else 0) = bif b then 0xFF else 0 := by
  cases b <;> decide

theorem dword_eqz (a : BitVec 128) {i : Nat} (hi : i < 4) :
    dword (XBinOp.eval .pcmpeqd a 0) i = bif decide (dword a i = 0) then 0xFFFFFFFF else 0 := by
  have e0 : ∀ i, dword (0 : BitVec 128) i = 0 := fun i => by simp [dword]
  simp only [XBinOp.eval, e0]
  rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    simp

theorem word_bytes (f : Nat → BitVec 8) {w : Nat} (hw : w < 8) : word (ofBytes f) w = f (2 * w + 1) ++ f (2 * w) := by
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  rw [getLsbD_word, decide_eq_true hr, Bool.true_and, BitVec.getLsbD_append]
  by_cases h : r < 8
  · rw [ite_eq_left h, show 16 * w + r = 8 * (2 * w) + r by omega_arith, getLsbD_ofBytes f (by omega_arith) h]
  · rw [ite_eq_right h, show 16 * w + r = 8 * (2 * w + 1) + (r - 8) by omega_arith, getLsbD_ofBytes f (by omega_arith) (by omega_arith)]

private theorem packsswb_def (a b : BitVec 128) : XBinOp.eval .packsswb a b =
    ofBytes fun i => if i < 8 then satSignedByte (word a i) else satSignedByte (word b (i - 8)) := rfl

private theorem word_pandn (a b : BitVec 128) {i : Nat} (hi : i < 8) :
    word (XBinOp.eval .pandn a b) i = ~~~word a i &&& word b i := by
  show word (~~~a &&& b) i = _
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  rw [getLsbD_word, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_not, getLsbD_word,
    getLsbD_word, decide_eq_true hr, decide_eq_true (show 16 * i + r < 128 by omega_arith), Bool.true_and, Bool.true_and,
    Bool.true_and, Bool.true_and, Bool.true_and]

private theorem word_por' (a b : BitVec 128) {i : Nat} : word (XBinOp.eval .por a b) i = word a i ||| word b i :=
  BitVec.extractLsb'_or ..

private theorem word_psrlw8 (a : BitVec 128) {i : Nat} (hi : i < 8) : word (XShiftOp.eval .psrlw a 8) i = word a i >>> 8 := by
  have e : (8 : BitVec 8).toNat = 8 := rfl
  simp only [XShiftOp.eval, e, Nat.reduceLT, ↓reduceIte, word_ofWords _ hi]

/-- The words `x`. -/
abbrev sameW (x : BitVec 16) : BitVec 128 := ofWords fun _ => x

/-- The mask of 16 coefficients, as `hbpMask` computes it. -/
def maskV (V : Nat → BitVec 128) : BitVec 64 :=
  let Q := XBinOp.eval .packsswb
    (XBinOp.eval .packssdw (XBinOp.eval .pcmpeqd (V 0) 0) (XBinOp.eval .pcmpeqd (V 1) 0))
    (XBinOp.eval .packssdw (XBinOp.eval .pcmpeqd (V 2) 0) (XBinOp.eval .pcmpeqd (V 3) 0))
  let N := XBinOp.eval .pandn Q (sameW 0x1001)
  let R := XBinOp.eval .pand (XBinOp.eval .por N (XShiftOp.eval .psrlw N 8)) (sameW 0x00FF)
  (XBinOp.eval .packsswb R R).extractLsb' 0 64

theorem pair_bits : ∀ a b : Bool, ∀ r < 8,
    (satSignedByte ((~~~((bif b then (0xFF : BitVec 8) else 0) ++ (bif a then (0xFF : BitVec 8) else 0)) &&& (0x1001 : BitVec 16) |||
      (~~~((bif b then (0xFF : BitVec 8) else 0) ++ (bif a then (0xFF : BitVec 8) else 0)) &&& (0x1001 : BitVec 16)) >>> 8) &&& 0x00FF)).getLsbD r =
      (decide (r % 4 = 0) && !(bif decide (r < 4) then a else b)) := by decide

theorem maskV_bit {V : Nat → BitVec 128} {r : Nat} (hr : r < 64) :
    (maskV V).getLsbD r = (decide (r % 4 = 0) && decide (dword (V (r / 16)) (r / 4 % 4) ≠ 0)) := by
  -- The bytes of the comparisons.
  obtain ⟨z, hz⟩ : ∃ z : Nat → Bool, ∀ c < 16, z c = decide (dword (V (c / 4)) (c % 4) = 0) := ⟨_, fun _ _ => rfl⟩
  have hP : ∀ u < 2, ∀ i < 8, word (XBinOp.eval .packssdw (XBinOp.eval .pcmpeqd (V (2 * u)) 0)
      (XBinOp.eval .pcmpeqd (V (2 * u + 1)) 0)) i = bif z (8 * u + i) then 0xFFFF else 0 := fun u hu i hi => by
    rw [word_packssdw _ _ hi]
    split
    · rw [dword_eqz _ (by omega_arith), satW, hz _ (by omega_arith), show (8 * u + i) / 4 = 2 * u by omega_arith,
        show (8 * u + i) % 4 = i by omega_arith]
    · rw [dword_eqz _ (by omega_arith), satW, hz _ (by omega_arith), show (8 * u + i) / 4 = 2 * u + 1 by omega_arith,
        show (8 * u + i) % 4 = i - 4 by omega_arith]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = XBinOp.eval .packsswb
    (XBinOp.eval .packssdw (XBinOp.eval .pcmpeqd (V 0) 0) (XBinOp.eval .pcmpeqd (V 1) 0))
    (XBinOp.eval .packssdw (XBinOp.eval .pcmpeqd (V 2) 0) (XBinOp.eval .pcmpeqd (V 3) 0)) := ⟨_, rfl⟩
  have hB : ∀ i < 16, (if i < 8 then satSignedByte (word (XBinOp.eval .packssdw (XBinOp.eval .pcmpeqd (V 0) 0) (XBinOp.eval .pcmpeqd (V 1) 0)) i)
      else satSignedByte (word (XBinOp.eval .packssdw (XBinOp.eval .pcmpeqd (V 2) 0) (XBinOp.eval .pcmpeqd (V 3) 0)) (i - 8))) =
      bif z i then 0xFF else 0 := fun i hi => by
    split
    · rw [hP 0 (by decide) i (by omega_arith), satB, show 8 * 0 + i = i by omega_arith]
    · rw [hP 1 (by decide) (i - 8) (by omega_arith), satB, show 8 * 1 + (i - 8) = i by omega_arith]
  have hW : ∀ w < 8, word Q w = (bif z (2 * w + 1) then (0xFF : BitVec 8) else 0) ++ (bif z (2 * w) then (0xFF : BitVec 8) else 0) :=
    fun w hw => by
      rw [hQ, packsswb_def, word_bytes _ hw, hB _ (by omega_arith), hB _ (by omega_arith)]
  have hR : ∀ w < 8, word (XBinOp.eval .pand (XBinOp.eval .por (XBinOp.eval .pandn Q (sameW 0x1001))
      (XShiftOp.eval .psrlw (XBinOp.eval .pandn Q (sameW 0x1001)) 8)) (sameW 0x00FF)) w =
      (~~~word Q w &&& (0x1001 : BitVec 16) ||| (~~~word Q w &&& (0x1001 : BitVec 16)) >>> 8) &&& 0x00FF := fun w hw => by
    rw [word_pand, word_ofWords _ hw, word_por', word_psrlw8 _ hw, word_pandn _ _ hw, word_ofWords _ hw]
  simp only [maskV]
  rw [← hQ]
  generalize XBinOp.eval .pand _ _ = R at hR ⊢
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and, Nat.zero_add]
  rw [packsswb_def, show r = 8 * (r / 8) + r % 8 by omega_arith, getLsbD_ofBytes _ (by omega_arith) (by omega_arith), ite_eq_left (by omega_arith), hR _ (by omega_arith),
    hW _ (by omega_arith), pair_bits _ _ _ (by omega_arith)]
  rw [← show r = 8 * (r / 8) + r % 8 by omega_arith, show r % 8 % 4 = r % 4 by omega_arith]
  congr 1
  by_cases h : r % 8 < 4
  · rw [decide_eq_true h, Bool.cond_true, hz _ (by omega_arith), show 2 * (r / 8) / 4 = r / 16 by omega_arith,
      show 2 * (r / 8) % 4 = r / 4 % 4 by omega_arith]; simp
  · rw [decide_eq_false h, Bool.cond_false, hz _ (by omega_arith), show (2 * (r / 8) + 1) / 4 = r / 16 by omega_arith,
      show (2 * (r / 8) + 1) % 4 = r / 4 % 4 by omega_arith]; simp

/-- The lowest bit of `x`, and the others. -/
theorem lowBit {x : BitVec 64} {l : Nat} (hl : l < 64) (h1 : x.getLsbD l = true) (h0 : ∀ i < l, x.getLsbD i = false) :
    (∀ i < 64, (x - 1 &&& x).getLsbD i = (x.getLsbD i && decide (i ≠ l))) ∧ x ^^^ (x - 1 &&& x) = BitVec.twoPow 64 l := by
  have hx0 : 2 ^ l ∣ x.toNat := by
    refine Nat.dvd_of_mod_eq_zero (Nat.eq_of_testBit_eq fun i => ?_)
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases h : i < l
    · rw [← BitVec.getLsbD, h0 i h, Bool.and_false]
    · rw [decide_eq_false h, Bool.false_and]
  obtain ⟨u, hu⟩ := hx0
  have hodd : u % 2 = 1 := by
    have : x.toNat.testBit l = true := h1
    rw [hu, Nat.testBit_two_pow_mul, decide_eq_true (Nat.le_refl l), Bool.true_and, Nat.sub_self, Nat.testBit_zero] at this
    simpa using this
  have hp := Nat.two_pow_pos l
  have hm : (x - 1).toNat = 2 ^ l * (u - 1) + (2 ^ l - 1) := by
    have : 2 ^ l * u = 2 ^ l * (u - 1) + 2 ^ l := by
      rw [← Nat.mul_succ]; congr 1; omega_arith
    rw [BitVec.toNat_sub]
    have := x.isLt
    rw [show (1 : BitVec 64).toNat = 1 from rfl]
    omega_arith
  have hb : ∀ i, (x - 1 &&& x).getLsbD i = (x.getLsbD i && decide (i ≠ l)) := fun i => by
    rw [BitVec.getLsbD_and, BitVec.getLsbD, hm, Nat.testBit_two_pow_mul_add _ (Nat.sub_lt hp Nat.one_pos)]
    by_cases h : i < l
    · rw [h0 i h, Bool.and_false, Bool.false_and]
    · rw [ite_eq_right h, Bool.and_comm]
      by_cases e : i = l
      · subst e; rw [Nat.sub_self, Nat.testBit_zero]; simp; omega_arith
      · rw [decide_eq_true e, Bool.and_true, BitVec.getLsbD, hu, Nat.testBit_two_pow_mul, decide_eq_true (by omega_arith), Bool.true_and]
        have e1 : i - l = (i - l - 1) + 1 := by omega_arith
        rw [e1, Nat.testBit_succ, Nat.testBit_succ, show (u - 1) / 2 = u / 2 by omega_arith, Bool.and_self]
  refine ⟨fun i _ => hb i, BitVec.eq_of_getLsbD_eq fun i hi => ?_⟩
  rw [BitVec.getLsbD_xor, hb, BitVec.getLsbD_twoPow, decide_eq_true hl, Bool.true_and]
  by_cases e : i = l
  · subst e; rw [h1]; simp
  · simp [e, Ne.symm e]
theorem nib_index : ∀ c < 16, ((0x0123456789ABCDEF : BitVec 64) * BitVec.twoPow 64 (4 * c)) >>> 60 = BitVec.ofNat 64 c := by
  decide
include hp in
theorem hp_len : 48 ≤ hLen s₀ ∧ hLen s₀ ≤ 88 := by
  have h := hp.2.2.2.2.2.1
  have h2 := (hp_facts hp).2.2.2.1
  simp only [hintParams, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  simp only [hk, hω, hLen] at *
  omega_using [h, h2]

/-! ## Zeroing `y` -/

/-- 16 bytes of zeros at `y + d`. -/
theorem zero16 {m : Mem} {y : Addr} {N d : Nat} {p : Nat → Prop} (hN : N < 2 ^ 64) (hd : d + 16 ≤ N)
    (h : ∀ u < N, p u → m (y + BitVec.ofNat 64 u) = 0) :
    ∀ u < N, (p u ∨ d ≤ u ∧ u < d + 16) →
      (m.writeW (y + BitVec.ofNat 64 d) (0 : BitVec 128)) (y + BitVec.ofNat 64 u) = 0 := fun u hu hp => by
  by_cases hr : d ≤ u ∧ u < d + 16
  · rw [show y + BitVec.ofNat 64 u = y + BitVec.ofNat 64 d + BitVec.ofNat 64 (u - d) by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega_using [hr]]
    rw [writeW_byte _ _ _ (by omega_using [hr]) (by decide)]
    exact BitVec.extractLsb'_zero ..
  · rw [writeW_byte_off _ _ _ _ (by
      rw [show y + BitVec.ofNat 64 u - (y + BitVec.ofNat 64 d) = BitVec.ofNat 64 u - BitVec.ofNat 64 d by bv_omega]
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega_using [hr, hu, hN, hd])]
    exact h u hu (hp.resolve_right hr)

/-- The registers `hbpZero` sets before it stores. -/
theorem hbpZeroPro_ok (s : State) :
    WP isa (.block [.mov .rdx (.reg .rcx), .alu .add .rdx (.reg .r8), .alu .sub .rdx (.imm 48), .mov32 .rax (.imm 0),
      .xop (.movq .xmm0 .rax)]) s fun s' => (s'.gpr .rdx = s.gpr .rcx + s.gpr .r8 - 48 ∧ s'.gpr .rax = 0 ∧
        s'.xmm .xmm0 = 0 ∧ s'.mem = s.mem) ∧ Keep [.rdx, .rax] s s' := by
  refine WP.keep _ ?_ (Proof.MlKem.X86_64.writesOnly_of (by decide))
  xrun [XOp.exec, State.setXmm]
  exact congrArg _ (by decide)

/-- The six stores of `hbpZero`. -/
theorem hbpZeroStores_ok (s : State) {a b : Addr} (ha : s.gpr .rcx = a) (hb : s.gpr .rdx = b) (hx : s.xmm .xmm0 = 0)
    (hA : ∀ d, d ≤ 32 → InRegions s.wr (a + BitVec.ofNat 64 d) 16)
    (hB : ∀ d, d ≤ 32 → InRegions s.wr (b + BitVec.ofNat 64 d) 16) :
    WP isa (.block [.movdquStore (at_ .rcx 0) .xmm0, .movdquStore (at_ .rcx 16) .xmm0, .movdquStore (at_ .rcx 32) .xmm0,
      .movdquStore (at_ .rdx 0) .xmm0, .movdquStore (at_ .rdx 16) .xmm0, .movdquStore (at_ .rdx 32) .xmm0]) s
      fun s' => s'.mem = (((((s.mem.writeW (a + BitVec.ofNat 64 0) (0 : BitVec 128)).writeW (a + BitVec.ofNat 64 16)
        (0 : BitVec 128)).writeW (a + BitVec.ofNat 64 32) (0 : BitVec 128)).writeW (b + BitVec.ofNat 64 0)
        (0 : BitVec 128)).writeW (b + BitVec.ofNat 64 16) (0 : BitVec 128)).writeW (b + BitVec.ofNat 64 32)
        (0 : BitVec 128) ∧ Keep [] s s' := by
  refine WP.keep _ ?_ (Proof.MlKem.X86_64.writesOnly_of (by decide))
  have h0 : InRegions s.wr a 16 := by simpa using hA 0 (by decide)
  have h1 := hA 16 (by decide); have h2 := hA 32 (by decide)
  have g0 : InRegions s.wr b 16 := by simpa using hB 0 (by decide)
  have g1 := hB 16 (by decide); have g2 := hB 32 (by decide)
  xrun [ea_at', State.store128, State.setXmm, ha, hb, hx, h0, h1, h2, g0, g1, g2]

include hp in
theorem hbpZero_ok :
    WP isa hbpZero s₀ fun s =>
      (∀ u < hLen s₀, s.mem (s₀.gpr .rcx + BitVec.ofNat 64 u) = 0) ∧
        Frame [⟨s₀.gpr .rcx, hLen s₀⟩] s₀.mem s.mem ∧ s.gpr .rax = 0 ∧
        s.gpr .rdx = s₀.gpr .rcx + BitVec.ofNat 64 (hLen s₀ - 48) ∧ Keep [.rdx, .rax] s₀ s := by
  obtain ⟨hk4, hk8, hω80, hsum, -⟩ := hp_facts hp
  obtain ⟨hL1, hL2⟩ := hp_len hp
  have hwr := hp.2.1
  have e1 : hLen s₀ = (s₀.gpr .r8).toNat := rfl
  unfold hbpZero
  refine (WP.block_append_iff (M := isa) (l₁ := [.mov .rdx (.reg .rcx), .alu .add .rdx (.reg .r8),
    .alu .sub .rdx (.imm 48), .mov32 .rax (.imm 0), .xop (.movq .xmm0 .rax)]) (l₂ := _)).mpr
    (WP.mono (hbpZeroPro_ok s₀) fun s₁ ⟨⟨dx, ax, x0, m₁⟩, k₁⟩ => ?_)
  have hdx : s₁.gpr .rdx = s₀.gpr .rcx + BitVec.ofNat 64 (hLen s₀ - 48) := by
    rw [dx, show s₀.gpr .r8 = BitVec.ofNat 64 (hLen s₀ - 48) + 48 by
      rw [show (48 : BitVec 64) = BitVec.ofNat 64 48 from rfl, BitVec.ofNat_add_ofNat, Nat.sub_add_cancel hL1]; simp,
      ← BitVec.add_assoc, BitVec.add_sub_cancel]
  have hd : ∀ d, d ≤ 32 → s₀.gpr .rcx + BitVec.ofNat 64 (hLen s₀ - 48) + BitVec.ofNat 64 d =
      s₀.gpr .rcx + BitVec.ofNat 64 (hLen s₀ - 48 + d) := fun d _ => by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have hin : ∀ d, d + 16 ≤ hLen s₀ → (⟨s₀.gpr .rcx, hLen s₀⟩ : Region).Contains (s₀.gpr .rcx + BitVec.ofNat 64 d) 16 :=
    fun d hd => Offset.contains_base _ (by omega_using [hd]) (by omega_using [hd, hL2])
  refine WP.mono (hbpZeroStores_ok s₁ (k₁.gpr (by decide)) hdx x0
    (fun d h => by rw [k₁.2.2, hwr]; exact ⟨_, List.mem_singleton_self _, hin d (by omega_using [h, hL1])⟩)
    (fun d h => by
      rw [k₁.2.2, hwr, hd d h]; exact ⟨_, List.mem_singleton_self _, hin _ (by omega_using [h, hL1])⟩))
    fun s₂ ⟨m₂, k₂⟩ => ?_
  rw [hd 0 (by decide), hd 16 (by decide), hd 32 (by decide), m₁] at m₂
  refine ⟨?_, ?_, by rw [k₂.gpr (by decide), ax], by rw [k₂.gpr (by decide), hdx], (k₁.trans k₂).mono (by decide)⟩
  · have z := zero16 (m := s₀.mem) (y := s₀.gpr .rcx) (N := hLen s₀) (d := 0) (p := fun _ => False) (by omega_using [hL2])
      (by omega_using [hL1]) (fun _ _ h => h.elim)
    have z := zero16 (d := 16) (by omega_using [hL2]) (by omega_using [hL1]) z
    have z := zero16 (d := 32) (by omega_using [hL2]) (by omega_using [hL1]) z
    have z := zero16 (d := hLen s₀ - 48 + 0) (by omega_using [hL2]) (by omega_using [hL1]) z
    have z := zero16 (d := hLen s₀ - 48 + 16) (by omega_using [hL2]) (by omega_using [hL1]) z
    have z := zero16 (d := hLen s₀ - 48 + 32) (by omega_using [hL2]) (by omega_using [hL1]) z
    intro u hu
    rw [m₂]
    exact z u hu (by omega_using [hu, hL1, hL2])
  · rw [m₂]
    have w : ∀ {m : Mem}, Frame [⟨s₀.gpr .rcx, hLen s₀⟩] s₀.mem m → ∀ d, d + 16 ≤ hLen s₀ →
        Frame [⟨s₀.gpr .rcx, hLen s₀⟩] s₀.mem (m.writeW (s₀.gpr .rcx + BitVec.ofNat 64 d) (0 : BitVec 128)) :=
      fun hf d h => hf.writeW (List.mem_singleton_self _) _ (hin d h)
    exact w (w (w (w (w (w (Frame.refl _ _) _ (by omega_using [hL1])) _ (by omega_using [hL1])) _ (by omega_using [hL1]))
      _ (by omega_using [hL1])) _ (by omega_using [hL1])) _ (by omega_using [hL1])

/-! ## The polynomials -/

/-- The spec's state after `i` polynomials. -/
abbrev hpS (s₀ : State) (i : Nat) : Array Byte × Nat :=
  (List.range i).foldl (hpPoly (hω s₀) (hH s₀)) (Array.replicate (hω s₀ + hk s₀) 0, 0)

/-- ... and `j` coefficients of polynomial `i`. -/
abbrev hpT (s₀ : State) (i j : Nat) : Array Byte × Nat :=
  (List.range j).foldl (hpStep ((hH s₀).getD i noHint)) (hpS s₀ i)

theorem hpT_zero (s₀ : State) (i : Nat) : hpT s₀ i 0 = hpS s₀ i := by
  simp only [hpT, List.range_zero, List.foldl_nil]


theorem hpS_idx (s₀ : State) (i : Nat) : (hpS s₀ i).2 = onesBefore (hH s₀) i 0 := by
  rw [hpS, hpPolys_idx]; exact Nat.zero_add _

theorem hpT_idx (s₀ : State) (i j : Nat) : (hpT s₀ i j).2 = onesBefore (hH s₀) i j := by
  rw [hpT, hpSteps_idx, hpS_idx]; unfold onesBefore; rfl

theorem hpT_succ (s₀ : State) (i j : Nat) :
    hpT s₀ i (j + 1) = hpStep ((hH s₀).getD i noHint) (hpT s₀ i j) j := by
  rw [hpT, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem hpS_succ (s₀ : State) (i : Nat) :
    hpS s₀ (i + 1) = ((hpT s₀ i n).1.set! (hω s₀ + i) (BitVec.ofNat 8 (hpT s₀ i n).2), (hpT s₀ i n).2) := by
  rw [hpS, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- Byte `u` of an array of bytes. -/
abbrev bat (a : Array Byte) (u : Nat) : Byte := a[u]?.getD 0

theorem bat_set (a : Array Byte) (v : Byte) {t : Nat} (ht : t < a.size) (u : Nat) :
    bat (a.set! t v) u = if u = t then v else bat a u := by
  simp only [bat, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, ht, ↓reduceIte]
  by_cases h : t = u
  · rw [ifp h, ifp h.symm, Option.getD_some]
  · rw [ifn h, ifn (Ne.symm h)]

/-- What the spec's array holds after `i` polynomials and some coefficients: zeros from the index up to `ω`, and the
counts of the `i` polynomials. -/
structure Arr (s₀ : State) (i : Nat) (a : Array Byte × Nat) : Prop where
  size : a.1.size = hLen s₀
  zero : ∀ u, a.2 ≤ u → u < hω s₀ → bat a.1 u = 0
  cnt : ∀ t < i, bat a.1 (hω s₀ + t) = BitVec.ofNat 8 (hpS s₀ (t + 1)).2

/-- A coefficient of the hint. -/
abbrev hbit (s₀ : State) (i j : Nat) : Bool := decide (coeffAt s₀.mem (s₀.gpr .rdi) (256 * i + j) ≠ 0)

theorem hpT_step {i j : Nat} (hi : i < hk s₀) (hj : j < 256) :
    hpT s₀ i (j + 1) = if hbit s₀ i j then ((hpT s₀ i j).1.set! (hpT s₀ i j).2 (BitVec.ofNat 8 j), (hpT s₀ i j).2 + 1)
      else hpT s₀ i j := by
  rw [hpT_succ, hpStep, hintAt_get hi hj]

/-- Coefficients that are 0 change nothing. -/
theorem hpT_skip {i a : Nat} (hi : i < hk s₀) : ∀ d, a + d ≤ 256 → (∀ j, a ≤ j → j < a + d → hbit s₀ i j = false) →
    hpT s₀ i (a + d) = hpT s₀ i a
  | 0, _, _ => rfl
  | d + 1, hd, h => by
    rw [← Nat.add_assoc, hpT_step hi (by omega_using [hd]), ifn (by rw [h _ (by omega_using []) (by omega_using [])]; decide)]
    exact hpT_skip hi d (by omega_using [hd]) fun j h1 h2 => h j h1 (by omega_using [h2])

include hp in
theorem idx_lt {i j : Nat} (hi : i < hk s₀) (hj : j < 256) (h1 : hbit s₀ i j = true) : (hpT s₀ i j).2 < hω s₀ := by
  have h : onesBefore (hH s₀) i j < hintOnes (hH s₀) :=
    hpIdx_lt (hintAt_length s₀.mem (s₀.gpr .rdi) _) hi hj (by rw [hintAt_get hi hj]; exact h1)
  have hones : hintOnes (hH s₀) ≤ hω s₀ := hp.2.2.2.2.2.2.2.2
  rw [hpT_idx]; omega_using [h, hones]

include hp in
theorem idx_le {i j : Nat} (hi : i < hk s₀) (hj : j ≤ 256) : (hpT s₀ i j).2 ≤ hω s₀ := by
  have h : onesBefore (hH s₀) i n ≤ hintOnes (hH s₀) := onesBefore_n_le (hintAt_length _ _ _) hi
  have h' : onesBefore (hH s₀) i j ≤ onesBefore (hH s₀) i n := Nat.add_le_add_left (count_mono _ hj) _
  have hones : hintOnes (hH s₀) ≤ hω s₀ := hp.2.2.2.2.2.2.2.2
  rw [hpT_idx]; omega_using [h, h', hones]

include hp in
theorem idxS_le : ∀ {i : Nat}, i ≤ hk s₀ → (hpS s₀ i).2 ≤ hω s₀
  | 0, _ => Nat.zero_le _
  | i + 1, h => by rw [hpS_succ]; exact idx_le hp h (Nat.le_refl _)

include hp in
theorem arrT {i : Nat} (hi : i < hk s₀) (h0 : Arr s₀ i (hpS s₀ i)) : ∀ j ≤ 256, Arr s₀ i (hpT s₀ i j)
  | 0, _ => by rw [hpT_zero]; exact h0
  | j + 1, hj => by
    have ih := arrT hi h0 j (by omega_using [hj])
    have hsum := (hp_facts hp).2.2.2.1
    rw [hpT_step hi hj]
    by_cases h1 : hbit s₀ i j = true
    · have hlt := idx_lt hp hi hj h1
      have hs : (hpT s₀ i j).2 < (hpT s₀ i j).1.size := by rw [ih.size]; omega_using [hlt, hsum]
      rw [ifp h1]
      refine ⟨by simpa using ih.size, fun u h h' => ?_, fun t ht => ?_⟩
      · dsimp only at h ⊢
        rw [bat_set _ _ hs, ifn (by omega_using [h])]; exact ih.zero u (by omega_using [h]) h'
      · dsimp only
        rw [bat_set _ _ hs, ifn (by omega_using [hlt])]; exact ih.cnt t ht
    · rw [ifn h1]; exact ih

include hp in
theorem arrS : ∀ i ≤ hk s₀, Arr s₀ i (hpS s₀ i)
  | 0, _ => by
    have hsum := (hp_facts hp).2.2.2.1
    refine ⟨?_, fun u _ h => ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    · show (Array.replicate _ _).size = _; rw [Array.size_replicate, hsum]
    · show ((Array.replicate (hω s₀ + hk s₀) (0 : Byte))[u]?).getD 0 = 0
      rw [Array.getElem?_replicate]; split <;> rfl
  | i + 1, hi => by
    have ih := arrT hp hi (arrS i (by omega_using [hi])) 256 (Nat.le_refl _)
    have hle := idx_le hp hi (Nat.le_refl 256)
    have hsum := (hp_facts hp).2.2.2.1
    have hs : hω s₀ + i < (hpT s₀ i n).1.size := by
      have : (hpT s₀ i n).1.size = _ := ih.size
      rw [this]; omega_using [hi, hsum]
    have e := hpS_succ s₀ i
    refine ⟨by rw [e]; simpa using ih.size, fun u h h' => ?_, fun t ht => ?_⟩
    · rw [e] at h ⊢; dsimp only at h ⊢
      rw [bat_set _ _ hs, ifn (by omega_using [h'])]; exact ih.zero u h h'
    · by_cases ht' : t = i
      · subst ht'; rw [e]; dsimp only; rw [bat_set _ _ hs, ifp rfl]
      · conv => lhs; rw [e]
        dsimp only
        rw [bat_set _ _ hs, ifn (by omega_using [ht'])]; exact ih.cnt t (by omega_using [ht, ht'])

theorem ofNat_succ64 (x : Nat) : BitVec.ofNat 64 x + 1 = BitVec.ofNat 64 (x + 1) := by
  rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]

/-! ## The positions of a group -/

/-- `y` and the index, at coefficient `j` of polynomial `i`: the byte at the index may hold anything, and the counts are
not written yet. -/
structure YInv (s₀ : State) (i j : Nat) (s : State) : Prop where
  rax : s.gpr .rax = BitVec.ofNat 64 (hpT s₀ i j).2
  lo : ∀ u < (hpT s₀ i j).2, s.mem (s₀.gpr .rcx + BitVec.ofNat 64 u) = bat (hpT s₀ i j).1 u
  hi : ∀ u, (hpT s₀ i j).2 < u → u < hLen s₀ → s.mem (s₀.gpr .rcx + BitVec.ofNat 64 u) = 0
  frame : Frame [⟨s₀.gpr .rcx, hLen s₀⟩] s₀.mem s.mem

/-- `x` has bit `4 c` for each coefficient `c` from `m` of the 16 from `j₀` that is not 0. -/
def Rem (s₀ : State) (i j₀ m : Nat) (x : BitVec 64) : Prop :=
  ∀ r < 64, x.getLsbD r = (decide (r % 4 = 0) && (decide (m ≤ r / 4) && hbit s₀ i (j₀ + r / 4)))

theorem mulK (x : BitVec 64) : BitVec.ofInt 64 ((0x0123456789ABCDEF : BitVec 64).toInt * x.toInt) = 0x0123456789ABCDEF * x := by
  rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]

/-- `x`, or `x + 1` if the carry `b` is clear. -/
theorem sbb_m1 (x : BitVec 64) (b : Bool) :
    x - BitVec.signExtend 64 (-1#32) - BitVec.setWidth 64 (BitVec.ofBool b) = if b then x else x + 1 := by
  rw [show BitVec.signExtend 64 (-1#32) = 0xFFFFFFFFFFFFFFFF#64 from by decide]
  cases b
  · rw [show BitVec.setWidth 64 (BitVec.ofBool false) = 0#64 from by decide, ifn (by decide)]; bv_omega
  · rw [show BitVec.setWidth 64 (BitVec.ofBool true) = 1#64 from by decide, ifp rfl]; bv_omega

theorem hbpPos_ok (s : State) {x t : BitVec 64} (hx : s.gpr .r10 - 1 &&& s.gpr .r10 = x) (ht : s.gpr .r10 ^^^ x = t)
    (hout : InRegions s.wr (s.gpr .rcx + s.gpr .rax) 1) :
    WP isa (.block hbpPos) s fun s' => (s'.gpr .r10 = x ∧ s'.zf = some (x == 0) ∧
      s'.gpr .rax = (if decide (t.toNat < 1) then s.gpr .rax else s.gpr .rax + 1) ∧
      s'.mem = s.mem.writeW (s.gpr .rcx + s.gpr .rax)
        (BitVec.setWidth 8 ((0x0123456789ABCDEF * t) >>> 60 - s.gpr .rsi)) ∧ s'.xmm = s.xmm) ∧
      Keep [.rax, .r8, .r10, .r11] s s' := by
  refine WP.keep _ ?_ (Proof.MlKem.X86_64.writesOnly_of (by decide))
  have hz : ∀ y : BitVec 64, y - BitVec.signExtend 64 0 = y := fun y => by
    rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from by decide, BitVec.sub_zero]
  unfold hbpPos
  xrun [execImul, ea_idx, hout, hx, ht, mulK, hz]
  exact ⟨sbb_m1 _ _, rfl⟩

/-- The first coefficient from `m` with a property. -/
theorem first_of (p : Nat → Bool) (m : Nat) : ∀ d, (∀ c, m ≤ c → c < m + d → p c = false) ∨
    ∃ c, m ≤ c ∧ c < m + d ∧ p c = true ∧ ∀ c', m ≤ c' → c' < c → p c' = false
  | 0 => .inl fun c h h' => absurd h' (Nat.not_lt.mpr h)
  | d + 1 => by
    rcases first_of p m d with h | ⟨c, h1, h2, h3, h4⟩
    · cases hp : p (m + d)
      · refine .inl fun c h1 h2 => ?_
        by_cases e : c = m + d
        · rw [e, hp]
        · exact h c h1 (by omega_using [h2, e])
      · exact .inr ⟨m + d, by omega_using [], by omega_using [], hp, h⟩
    · exact .inr ⟨c, h1, by omega_using [h2], h3, h4⟩

/-- A byte stored at the index. -/
theorem mem_idx {m : Mem} {y : Addr} {t u N : Nat} (v : Byte) (ht : t < N) (hu : u < N) (hN : N < 2 ^ 64) :
    (m.writeW (y + BitVec.ofNat 64 t) v) (y + BitVec.ofNat 64 u) = if u = t then v else m (y + BitVec.ofNat 64 u) := by
  rw [VG.WriteBytes.writeW8_apply]
  by_cases h : u = t
  · rw [ifp (by rw [h]), ifp h]
  · rw [ifn (fun e => h ?_), ifn h]
    have := congrArg BitVec.toNat (show BitVec.ofNat 64 u = BitVec.ofNat 64 t by bv_omega)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hu, hN]),
      Nat.mod_eq_of_lt (by omega_using [ht, hN])] at this

include hp in
/-- One round of the position loop, from coefficient `m` of the group: there is nothing left, or some later coefficient. -/
theorem pos_ok {i j₀ m : Nat} (hi : i < hk s₀) (hj : j₀ + 16 ≤ 256) (hm : m < 16) {s : State}
    (hI : YInv s₀ i (j₀ + m) s) (hR : Rem s₀ i j₀ m (s.gpr .r10)) (hcx : s.gpr .rcx = s₀.gpr .rcx) (hwr : s.wr = s₀.wr)
    (hsi : ∀ c < 16, BitVec.setWidth 8 (BitVec.ofNat 64 c - s.gpr .rsi) = BitVec.ofNat 8 (j₀ + c)) :
    WP isa (.block hbpPos) s fun s' => Keep [.rax, .r8, .r10, .r11] s s' ∧ s'.xmm = s.xmm ∧
      ((s'.zf = some true ∧ YInv s₀ i (j₀ + 16) s') ∨
        (s'.zf = some false ∧ ∃ m', m < m' ∧ m' < 16 ∧ YInv s₀ i (j₀ + m') s' ∧ Rem s₀ i j₀ m' (s'.gpr .r10))) := by
  have hsum := (hp_facts hp).2.2.2.1
  obtain ⟨-, hL2⟩ := hp_len hp
  have hk0 := (hp_facts hp).1
  have hle : (hpT s₀ i (j₀ + m)).2 < hLen s₀ := by
    have := idx_le hp hi (show j₀ + m ≤ 256 by omega_using [hj, hm]); omega_using [this, hsum, hk0]
  have hin : (⟨s₀.gpr .rcx, hLen s₀⟩ : Region).Contains (s₀.gpr .rcx + BitVec.ofNat 64 (hpT s₀ i (j₀ + m)).2) 1 :=
    Offset.contains_base _ (by omega_using [hle]) (by omega_using [hle, hL2])
  have hout : InRegions s.wr (s.gpr .rcx + s.gpr .rax) 1 := by
    rw [hwr, hp.2.1, hcx, hI.rax]; exact ⟨_, List.mem_singleton_self _, hin⟩
  refine WP.mono (hbpPos_ok s rfl rfl hout) fun s' ⟨⟨r10, zf, rax, mem, xmm⟩, k⟩ => ⟨k, xmm, ?_⟩
  rw [hcx, hI.rax] at mem
  have hmem : ∀ u < hLen s₀, s'.mem (s₀.gpr .rcx + BitVec.ofNat 64 u) = if u = (hpT s₀ i (j₀ + m)).2 then
      BitVec.setWidth 8 ((0x0123456789ABCDEF * (s.gpr .r10 ^^^ (s.gpr .r10 - 1 &&& s.gpr .r10))) >>> 60 - s.gpr .rsi)
      else s.mem (s₀.gpr .rcx + BitVec.ofNat 64 u) := fun u hu => by
    rw [mem]; exact mem_idx _ hle hu (by omega_using [hL2])
  have hfr : Frame [⟨s₀.gpr .rcx, hLen s₀⟩] s₀.mem s'.mem := by
    rw [mem]; exact hI.frame.writeW (List.mem_singleton_self _) _ hin
  rcases first_of (fun c => hbit s₀ i (j₀ + c)) m (16 - m) with h0 | ⟨c, h1, h2, h3, h4⟩
  · -- Nothing is left.
    have hx : s.gpr .r10 = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro r hr
      rw [hR r hr, BitVec.getLsbD_zero]
      by_cases h : m ≤ r / 4
      · rw [h0 (r / 4) h (by omega_using [hr, hm]), Bool.and_false, Bool.and_false]
      · rw [decide_eq_false h, Bool.false_and, Bool.and_false]
    have e : s.gpr .r10 - 1 &&& s.gpr .r10 = 0#64 := by rw [hx, BitVec.and_zero]
    have eT : hpT s₀ i (j₀ + 16) = hpT s₀ i (j₀ + m) := by
      have := hpT_skip (s₀ := s₀) (a := j₀ + m) hi (16 - m) (by omega_using [hj, hm]) fun j h h' => by
        have := h0 (j - j₀) (by omega_using [h]) (by omega_using [h, h'])
        rwa [show j₀ + (j - j₀) = j by omega_using [h]] at this
      rwa [show j₀ + m + (16 - m) = j₀ + 16 by omega_using [hm]] at this
    refine .inl ⟨by rw [zf, e]; rfl, ⟨?_, ?_, ?_, hfr⟩⟩
    · rw [rax, e, hx, eT, hI.rax]; rfl
    · rw [eT]; intro u hu
      rw [hmem u (by omega_using [hu, hle]), ifn (by omega_using [hu])]; exact hI.lo u hu
    · rw [eT]; intro u hu hu'
      rw [hmem u hu', ifn (by omega_using [hu])]; exact hI.hi u hu hu'
  · -- Coefficient `c` is the lowest.
    have hc : c < 16 := by omega_using [h2, hm]
    have b1 : (s.gpr .r10).getLsbD (4 * c) = true := by
      rw [hR _ (by omega_using [hc]), show 4 * c / 4 = c by omega_using [], h3, decide_eq_true h1,
        decide_eq_true (show 4 * c % 4 = 0 by omega_using [])]; rfl
    have b0 : ∀ r < 4 * c, (s.gpr .r10).getLsbD r = false := fun r hr => by
      rw [hR r (by omega_using [hr, hc])]
      by_cases h : m ≤ r / 4
      · rw [h4 (r / 4) h (by omega_using [hr]), Bool.and_false, Bool.and_false]
      · rw [decide_eq_false h, Bool.false_and, Bool.and_false]
    obtain ⟨ha, hb⟩ := lowBit (show 4 * c < 64 by omega_using [hc]) b1 b0
    have eT : hpT s₀ i (j₀ + c) = hpT s₀ i (j₀ + m) := by
      have := hpT_skip (s₀ := s₀) (a := j₀ + m) hi (c - m) (by omega_using [hj, hc, h1]) fun j h h' => by
        have := h4 (j - j₀) (by omega_using [h]) (by omega_using [h, h'])
        rwa [show j₀ + (j - j₀) = j by omega_using [h]] at this
      rwa [show j₀ + m + (c - m) = j₀ + c by omega_using [h1]] at this
    have eS := hpT_step (s₀ := s₀) (i := i) (j := j₀ + c) hi (by omega_using [hj, hc])
    rw [ifp h3, eT] at eS
    have hlt : (hpT s₀ i (j₀ + m)).2 < hω s₀ := by rw [← eT]; exact idx_lt hp hi (by omega_using [hj, hc]) h3
    have hsz : (hpT s₀ i (j₀ + m)).2 < (hpT s₀ i (j₀ + m)).1.size := by
      rw [(arrT hp hi (arrS hp i (by omega_using [hi])) (j₀ + m) (by omega_using [hj, hm])).size]; exact hle
    rw [hb] at rax hmem
    have hY : YInv s₀ i (j₀ + (c + 1)) s' := by
      refine ⟨?_, ?_, ?_, hfr⟩
      · rw [rax, ← Nat.add_assoc, eS, hI.rax, ifn (by
          rw [BitVec.toNat_twoPow, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega_using [hc]))]
          simp), ofNat_succ64]
      · rw [← Nat.add_assoc, eS]; intro u hu
        dsimp only at hu ⊢
        rw [hmem u (by omega_using [hu, hle]), bat_set _ _ hsz]
        by_cases e : u = (hpT s₀ i (j₀ + m)).2
        · rw [ifp e, ifp e, nib_index c hc]; exact hsi c hc
        · rw [ifn e, ifn e]; exact hI.lo u (by omega_using [hu, e])
      · rw [← Nat.add_assoc, eS]; intro u hu hu'
        dsimp only at hu
        rw [hmem u hu', ifn (by omega_using [hu])]; exact hI.hi u (by omega_using [hu]) hu'
    have hR' : Rem s₀ i j₀ (c + 1) (s'.gpr .r10) := fun r hr => by
      rw [r10, ha r hr, hR r hr]
      by_cases h : r % 4 = 0
      · rw [decide_eq_true h, Bool.true_and, Bool.true_and]
        by_cases h' : r / 4 < c
        · rw [decide_eq_false (show ¬ c + 1 ≤ r / 4 by omega_using [h']), Bool.false_and]
          by_cases h'' : m ≤ r / 4
          · rw [h4 _ h'' h', Bool.and_false, Bool.false_and]
          · rw [decide_eq_false h'', Bool.false_and, Bool.false_and]
        · rw [decide_eq_true (show m ≤ r / 4 by omega_using [h', h1]), Bool.true_and, Bool.and_comm]
          congr 1
          rw [decide_eq_decide]; omega_using [h, h']
      · rw [decide_eq_false h, Bool.false_and, Bool.false_and, Bool.false_and]
    by_cases hz : s.gpr .r10 - 1 &&& s.gpr .r10 = 0#64
    · refine .inl ⟨by rw [zf, hz]; rfl, ?_⟩
      have eT' : hpT s₀ i (j₀ + 16) = hpT s₀ i (j₀ + (c + 1)) := by
        have := hpT_skip (s₀ := s₀) (a := j₀ + (c + 1)) hi (16 - (c + 1)) (by omega_using [hj, hc]) fun j h h' => by
          have := hR' (4 * (j - j₀)) (by omega_using [h, h', hc])
          rw [r10, hz, BitVec.getLsbD_zero, decide_eq_true (show 4 * (j - j₀) % 4 = 0 by omega_using []),
            show 4 * (j - j₀) / 4 = j - j₀ by omega_using [], decide_eq_true (show c + 1 ≤ j - j₀ by omega_using [h]),
            Bool.true_and, Bool.true_and, show j₀ + (j - j₀) = j by omega_using [h]] at this
          exact this.symm
        rwa [show j₀ + (c + 1) + (16 - (c + 1)) = j₀ + 16 by omega_using [hc]] at this
      exact ⟨by rw [eT']; exact hY.rax, by rw [eT']; exact hY.lo, by rw [eT']; exact hY.hi, hfr⟩
    · refine .inr ⟨zf.trans (congrArg some (beq_eq_false_iff_ne.mpr hz)), c + 1, by omega_using [h1], ?_, hY, hR'⟩
      by_contra h16
      refine hz (BitVec.eq_of_getLsbD_eq fun r hr => ?_)
      rw [← r10, hR' r hr, decide_eq_false (show ¬ c + 1 ≤ r / 4 by omega_using [h16, hr]), Bool.false_and, Bool.and_false,
        BitVec.getLsbD_zero]

include hp in
theorem posLoop_ok {i j₀ : Nat} (hi : i < hk s₀) (hj : j₀ + 16 ≤ 256) {s : State}
    (hI : YInv s₀ i j₀ s) (hR : Rem s₀ i j₀ 0 (s.gpr .r10)) (hcx : s.gpr .rcx = s₀.gpr .rcx) (hwr : s.wr = s₀.wr)
    (hsi : ∀ c < 16, BitVec.setWidth 8 (BitVec.ofNat 64 c - s.gpr .rsi) = BitVec.ofNat 8 (j₀ + c)) :
    WP isa (.loop (.block hbpPos) .ne) s fun s' => Keep [.rax, .r8, .r10, .r11] s s' ∧ s'.xmm = s.xmm ∧
      YInv s₀ i (j₀ + 16) s' := by
  refine WP.loop (M := isa) (fun t s' => ∃ m, m < 16 ∧ t = 16 - m ∧ Keep [.rax, .r8, .r10, .r11] s s' ∧ s'.xmm = s.xmm ∧
    YInv s₀ i (j₀ + m) s' ∧ Rem s₀ i j₀ m (s'.gpr .r10)) (fun t s' ⟨m, hm, ht, hk', hx', hI', hR'⟩ => ?_) 16 s
    ⟨0, by decide, rfl, Keep.refl _ _, rfl, hI, hR⟩
  refine WP.mono (pos_ok hp hi hj hm hI' hR' (by rw [hk'.gpr (by decide), hcx]) (by rw [hk'.2.2, hwr])
    fun c hc => by rw [hk'.gpr (by decide)]; exact hsi c hc) fun s'' ⟨k'', x'', h⟩ => ?_
  rcases h with ⟨z, hY⟩ | ⟨z, m', h1, h2, hY, hR''⟩
  · exact .inl ⟨by show Option.map _ s''.zf = _; rw [z]; rfl, (hk'.trans k'').mono (by decide), by rw [x'', hx'], hY⟩
  · exact .inr ⟨by show Option.map _ s''.zf = _; rw [z]; rfl, 16 - m', by omega_using [h1, h2, ht], m', h2, rfl,
      (hk'.trans k'').mono (by decide), by rw [x'', hx'], hY, hR''⟩

/-! ## A group -/

/-- The constants of `hbpMask`. -/
def Cst (s : State) : Prop := s.xmm .xmm0 = 0 ∧ s.xmm .xmm4 = sameW 0x1001 ∧ s.xmm .xmm5 = sameW 0x00FF

theorem hbpMask_ok (s : State) {a : Addr} (ha : s.gpr .rdi = a) (hC : Cst s)
    (hin : ∀ t < 4, InRegions (s.rd ++ s.wr) (a + BitVec.ofNat 64 (16 * t)) 16) :
    WP isa (.block hbpMask) s fun s' => (s'.gpr .r10 = maskV (fun t => s.mem.readW (a + BitVec.ofNat 64 (16 * t)) 128) ∧
      s'.mem = s.mem ∧ Cst s') ∧ Keep [.r10] s s' := by
  refine WP.keep _ ?_ (Proof.MlKem.X86_64.writesOnly_of (by decide))
  obtain ⟨x0, x4, x5⟩ := hC
  have h0 : InRegions (s.rd ++ s.wr) a 16 := by simpa using hin 0 (by decide)
  have h1 := hin 1 (by decide); have h2 := hin 2 (by decide); have h3 := hin 3 (by decide)
  simp only [Nat.mul_one, Nat.reduceMul] at h1 h2 h3
  unfold hbpMask
  have mv : ∀ x y, XBinOp.eval .movdqa x y = y := fun _ _ => rfl
  xrun [ea_at', State.load128, RegUpd.gpr_setXmm, RegUpd.mem_setXmm, RegUpd.rd_setXmm,
    RegUpd.wr_setXmm, RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne, RegUpd.xmm_setReg, XOp.exec, Cst, ha, x0, x4, x5, h0, h1, h2, h3, mv]
  simp only [maskV, Nat.reduceMul, BitVec.add_zero]

theorem hbpGroupEnd_ok (s : State) :
    WP isa (.block [.alu .add .rdi (.imm 64), .alu .sub .rsi (.imm 16), .mov32 .r8 (.reg .rsi), .alu32 .and .r8 (.imm 255)])
      s fun s' => (s'.gpr .rdi = s.gpr .rdi + 64 ∧ s'.gpr .rsi = s.gpr .rsi - 16 ∧
        s'.zf = some ((s.gpr .rsi - 16).setWidth 32 &&& 255 == 0) ∧ s'.mem = s.mem ∧ s'.xmm = s.xmm) ∧
        Keep [.rdi, .rsi, .r8] s s' := by
  refine WP.keep _ ?_ (Proof.MlKem.X86_64.writesOnly_of (by decide))
  have e1 : BitVec.signExtend 64 (64 : BitVec 32) = 64 := by decide
  have e2 : BitVec.signExtend 64 (16 : BitVec 32) = 16 := by decide
  xrun [e1, e2]
  rfl

/-- `rsi` after `g` groups of a polynomial, with `z` polynomials left. -/
abbrev siV (z g : Nat) : BitVec 64 := BitVec.ofNat 64 (256 * z - 16 * g)

theorem si_byte {z g c : Nat} (hz : 1 ≤ z) (hz8 : z ≤ 8) (hg : g < 16) (hc : c < 16) :
    BitVec.setWidth 8 (BitVec.ofNat 64 c - siV z g) = BitVec.ofNat 8 (16 * g + c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [siV, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega_using [hz, hz8, hg, hc]

theorem si_end : ∀ z ≤ 8, 1 ≤ z → ∀ g < 16, (siV z g - 16 = siV z (g + 1)) ∧
    ((siV z (g + 1)).setWidth 32 &&& 255 == 0) = decide (g + 1 = 16) := by decide

include hp in
theorem group_ok {i g : Nat} (hi : i < hk s₀) (hg : g < 16) {s : State} (hI : YInv s₀ i (16 * g) s) (hC : Cst s)
    (hdi : s.gpr .rdi = s₀.gpr .rdi + BitVec.ofNat 64 (4 * (256 * i + 16 * g))) (hsi : s.gpr .rsi = siV (hk s₀ - i) g)
    (hcx : s.gpr .rcx = s₀.gpr .rcx) (hrd : s.rd = s₀.rd) (hwr : s.wr = s₀.wr) :
    WP isa hbpGroup s fun s' => YInv s₀ i (16 * (g + 1)) s' ∧ Cst s' ∧
      s'.gpr .rdi = s₀.gpr .rdi + BitVec.ofNat 64 (4 * (256 * i + 16 * (g + 1))) ∧ s'.gpr .rsi = siV (hk s₀ - i) (g + 1) ∧
      s'.zf = some (decide (g + 1 = 16)) ∧ Keep [.rax, .r8, .r10, .r11, .rdi, .rsi] s s' := by
  obtain ⟨hk4, hk8, hω80, hsum, hrsi⟩ := hp_facts hp
  have hp0 := hp
  obtain ⟨hprd, hpwr, hsep, -⟩ := hp
  have ha : ∀ t, s₀.gpr .rdi + BitVec.ofNat 64 (4 * (256 * i + 16 * g)) + BitVec.ofNat 64 t =
      s₀.gpr .rdi + BitVec.ofNat 64 (4 * (256 * i + 16 * g) + t) := fun t => by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  unfold hbpGroup
  refine WP.seq (WP.mono (hbpMask_ok s hdi hC fun t ht => by
    rw [hrd, hwr, hprd, ha]
    exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _),
      Offset.contains_base _ (by omega_using [hrsi, hi, hg, ht]) (by omega_using [hk8, hi, hg, ht])⟩)
    fun s₁ ⟨⟨r10, m₁, c₁⟩, k₁⟩ => ?_)
  have hR : Rem s₀ i (16 * g) 0 (s₁.gpr .r10) := fun r hr => by
    rw [r10, maskV_bit hr, decide_eq_true (Nat.zero_le _), Bool.true_and, dword_readW _ _ (Nat.mod_lt _ (by decide)), ha,
      BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 4 * (256 * i + 16 * g) + 16 * (r / 16) + 4 * (r / 4 % 4) =
        4 * (256 * i + (16 * g + r / 4)) by omega_using []]
    have hw : s.mem.readW (s₀.gpr .rdi + BitVec.ofNat 64 (4 * (256 * i + (16 * g + r / 4)))) 32 =
        coeffAt s₀.mem (s₀.gpr .rdi) (256 * i + (16 * g + r / 4)) :=
      hI.frame.readW (r := ⟨s₀.gpr .rdi, (s₀.gpr .rsi).toNat * 4⟩)
        (Offset.contains_base _ (by omega_using [hrsi, hi, hg, hr]) (by omega_using [hk8, hi, hg, hr]))
        (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hsep) (by decide)
    rw [hw]
  refine WP.seq (WP.mono (posLoop_ok hp0 hi (j₀ := 16 * g) (by omega_using [hg])
    ⟨by rw [k₁.gpr (by decide)]; exact hI.rax, by rw [m₁]; exact hI.lo, by rw [m₁]; exact hI.hi, by rw [m₁]; exact hI.frame⟩
    hR (by rw [k₁.gpr (by decide), hcx]) (by rw [k₁.2.2, hwr]) fun c hc => by
      rw [k₁.gpr (by decide), hsi]; exact si_byte (by omega_using [hi]) (by omega_using [hk8]) hg hc)
    fun s₂ ⟨k₂, x₂, hY⟩ => ?_)
  obtain ⟨e1, e2⟩ := si_end (hk s₀ - i) (by omega_using [hk8]) (by omega_using [hi]) g hg
  refine WP.mono (hbpGroupEnd_ok s₂) fun s₃ ⟨⟨di, si, z, m₃, x₃⟩, k₃⟩ => ⟨?_, ?_, ?_, ?_, ?_, ((k₁.trans k₂).trans k₃).mono (by decide)⟩
  · rw [show 16 * (g + 1) = 16 * g + 16 by omega_using []]
    exact ⟨by rw [k₃.gpr (by decide)]; exact hY.rax, by rw [m₃]; exact hY.lo, by rw [m₃]; exact hY.hi,
      by rw [m₃]; exact hY.frame⟩
  · rw [Cst, x₃, x₂]; exact c₁
  · rw [di, k₂.gpr (by decide), k₁.gpr (by decide), hdi, show (64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ha]
    rw [show 4 * (256 * i + 16 * g) + 64 = 4 * (256 * i + 16 * (g + 1)) by omega_using []]
  · rw [si, k₂.gpr (by decide), k₁.gpr (by decide), hsi, e1]
  · rw [z, k₂.gpr (by decide), k₁.gpr (by decide), hsi, e1, e2]

/-! ## A polynomial -/

/-- The counts of the first `i` polynomials are the last `i` bytes of `v`, and its others are 0. -/
def CN (s₀ : State) (i : Nat) (v : BitVec 64) : Prop :=
  ∀ b < 8, v.extractLsb' (8 * b) 8 = if b + i < 8 then 0#8 else BitVec.ofNat 8 (hpS s₀ (b + i - 8 + 1)).2

theorem rot_byte {v x : BitVec 64} (hx : x.toNat < 256) {b : Nat} (hb : b < 8) :
    ((v ||| x).rotateRight 8).extractLsb' (8 * b) 8 =
      if b < 7 then v.extractLsb' (8 * (b + 1)) 8 else v.extractLsb' 0 8 ||| BitVec.ofNat 8 x.toNat := by
  have hx' : ∀ r, 8 ≤ r → x.getLsbD r = false := fun r hr =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hr : 2 ^ 8 ≤ 2 ^ r))
  apply BitVec.eq_of_getLsbD_eq; intro r hr
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and, BitVec.getLsbD_rotateRight]
  by_cases h : b < 7
  · rw [ifp h, ifp (show 8 * b + r < 64 - 8 % 64 by omega_using [h, hr]), BitVec.getLsbD_or,
      hx' _ (by omega_using []), Bool.or_false, BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and,
      show 8 % 64 + (8 * b + r) = 8 * (b + 1) + r by omega_using []]
  · have hb7 : b = 7 := by omega_using [hb, h]
    subst hb7
    rw [ifn h, ifn (show ¬ 8 * 7 + r < 64 - 8 % 64 by omega_using []),
      show 8 * 7 + r - (64 - 8 % 64) = r by omega_using [], BitVec.getLsbD_or, BitVec.getLsbD_or,
      BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and, Nat.zero_add, decide_eq_true (show 8 * 7 + r < 64 by omega_using [hr]),
      Bool.true_and, BitVec.getLsbD_ofNat, decide_eq_true hr, Bool.true_and]
    rfl

theorem cn_step {i : Nat} (hi : i < 8) {v x : BitVec 64} (h : CN s₀ i v) (hx : x.toNat = (hpS s₀ (i + 1)).2)
    (hx' : x.toNat < 256) : CN s₀ (i + 1) ((v ||| x).rotateRight 8) := fun b hb => by
  rw [rot_byte hx' hb]
  by_cases h7 : b < 7
  · rw [ifp h7, h (b + 1) (by omega_using [h7]), show b + 1 + i = b + (i + 1) by omega_using []]
  · have hb7 : b = 7 := by omega_using [hb, h7]
    subst hb7
    have h0 := h 0 (by decide)
    rw [ifp (by omega_using [hi]), Nat.mul_zero] at h0
    rw [ifn h7, ifn (by omega_using []), h0, BitVec.zero_or, hx, show 7 + (i + 1) - 8 + 1 = i + 1 by omega_using []]

theorem hbpPolyEnd_ok (s : State) :
    WP isa (.block [.alu .or .r9 (.reg .rax), .shift .ror .r9 8, .alu .cmp .rsi (.imm 0)]) s fun s' =>
      (s'.gpr .r9 = (s.gpr .r9 ||| s.gpr .rax).rotateRight 8 ∧ s'.gpr .rsi = s.gpr .rsi ∧
        s'.zf = some (s.gpr .rsi == 0) ∧ s'.mem = s.mem ∧ s'.xmm = s.xmm) ∧ Keep [.r9, .rsi] s s' := by
  refine WP.keep _ ?_ (Proof.MlKem.X86_64.writesOnly_of (by decide))
  have hz : ∀ y : BitVec 64, y - BitVec.signExtend 64 0 = y := fun y => by
    rw [show BitVec.signExtend 64 (0 : BitVec 32) = 0#64 from by decide, BitVec.sub_zero]
  xrun [hz]
  rfl

/-- Before polynomial `i`. -/
structure HPInv (s₀ : State) (i : Nat) (s : State) : Prop where
  rdi : s.gpr .rdi = s₀.gpr .rdi + BitVec.ofNat 64 (4 * (256 * i))
  rsi : s.gpr .rsi = siV (hk s₀ - i) 0
  r9 : CN s₀ i (s.gpr .r9)
  rcx : s.gpr .rcx = s₀.gpr .rcx
  rdx : s.gpr .rdx = s₀.gpr .rcx + BitVec.ofNat 64 (hLen s₀ - 48)
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  cst : Cst s
  y : YInv s₀ i 0 s

include hp in
theorem groups16_ok {i : Nat} (hi : i < hk s₀) {s : State} (hP : HPInv s₀ i s) :
    WP isa (.loop hbpGroup .ne) s fun s' => YInv s₀ i 256 s' ∧ Cst s' ∧
      s'.gpr .rdi = s₀.gpr .rdi + BitVec.ofNat 64 (4 * (256 * (i + 1))) ∧ s'.gpr .rsi = siV (hk s₀ - i) 16 ∧
      Keep [.rax, .r8, .r10, .r11, .rdi, .rsi] s s' := by
  refine WP.loop (M := isa) (fun t s' => ∃ g, g < 16 ∧ t = 16 - g ∧ YInv s₀ i (16 * g) s' ∧ Cst s' ∧
    s'.gpr .rdi = s₀.gpr .rdi + BitVec.ofNat 64 (4 * (256 * i + 16 * g)) ∧ s'.gpr .rsi = siV (hk s₀ - i) g ∧
    Keep [.rax, .r8, .r10, .r11, .rdi, .rsi] s s') (fun t s' ⟨g, hg, ht, hY, hC, hdi, hsi, hk'⟩ => ?_) 16 s
    ⟨0, by decide, rfl, hP.y, hP.cst, by rw [hP.rdi]; rfl, hP.rsi, Keep.refl _ _⟩
  refine WP.mono (group_ok hp hi hg hY hC hdi hsi (by rw [hk'.gpr (by decide), hP.rcx]) (by rw [hk'.2.1, hP.rd])
    (by rw [hk'.2.2, hP.wr])) fun s'' ⟨hY', hC', hdi', hsi', hz, k''⟩ => ?_
  have hc : isa.eval .ne s'' = some (!decide (g + 1 = 16)) := by
    show Option.map _ s''.zf = _; rw [hz]; rfl
  by_cases e : g + 1 = 16
  · rw [e] at hY' hdi' hsi'
    exact .inl ⟨by rw [hc, e]; rfl, hY', hC', by rw [hdi', show 256 * i + 16 * 16 = 256 * (i + 1) by omega_using []], hsi',
      (hk'.trans k'').mono (by decide)⟩
  · exact .inr ⟨by rw [hc, decide_eq_false e]; rfl, 16 - (g + 1), by omega_using [hg, ht], g + 1, by omega_using [hg, e], rfl,
      hY', hC', hdi', hsi', (hk'.trans k'').mono (by decide)⟩

theorem siV_zero : ∀ z ≤ 8, (siV z 0 == 0) = decide (z = 0) := by decide

include hp in
theorem poly_ok {i : Nat} (hi : i < hk s₀) {s : State} (hP : HPInv s₀ i s) :
    WP isa hbpPoly s fun s' => HPInv s₀ (i + 1) s' ∧ s'.zf = some (decide (i + 1 = hk s₀)) := by
  obtain ⟨hk4, hk8, hω80, hsum, hrsi⟩ := hp_facts hp
  unfold hbpPoly
  refine WP.seq (WP.mono (groups16_ok hp hi hP) fun s₁ ⟨hY, hC, hdi, hsi, k₁⟩ => ?_)
  have e1 : siV (hk s₀ - i) 16 = siV (hk s₀ - (i + 1)) 0 := by
    exact congrArg (BitVec.ofNat 64) (by omega_using [hi])
  have hle := idx_le hp hi (Nat.le_refl 256)
  have eS : (hpS s₀ (i + 1)).2 = (hpT s₀ i 256).2 := by rw [hpS_succ]
  have hax : (s₁.gpr .rax).toNat = (hpS s₀ (i + 1)).2 := by
    rw [hY.rax, BitVec.toNat_ofNat, eS, Nat.mod_eq_of_lt (by omega_using [hle, hω80])]
  have hsz : hω s₀ + i < (hpT s₀ i 256).1.size := by
    rw [(arrT hp hi (arrS hp i (by omega_using [hi])) 256 (Nat.le_refl _)).size]; omega_using [hi, hsum]
  refine WP.mono (hbpPolyEnd_ok s₁) fun s₂ ⟨⟨r9, si₂, z, m₂, x₂⟩, k₂⟩ => ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [k₂.gpr (by decide), hdi]
  · rw [si₂, hsi, e1]
  · rw [r9, k₁.gpr (by decide)]
    exact cn_step (by omega_using [hi, hk8]) hP.r9 hax (by rw [hax, eS]; omega_using [hle, hω80])
  · rw [k₂.gpr (by decide), k₁.gpr (by decide), hP.rcx]
  · rw [k₂.gpr (by decide), k₁.gpr (by decide), hP.rdx]
  · rw [k₂.2.1, k₁.2.1, hP.rd]
  · rw [k₂.2.2, k₁.2.2, hP.wr]
  · rw [Cst, x₂]; exact hC
  · refine ⟨?_, ?_, ?_, by rw [m₂]; exact hY.frame⟩
    · rw [k₂.gpr (by decide), hpT_zero, eS, hY.rax]
    · rw [hpT_zero, eS]; intro u hu
      rw [m₂, hpS_succ]
      have hb := bat_set (hpT s₀ i 256).1 (BitVec.ofNat 8 (hpT s₀ i 256).2) hsz u
      rw [ifn (by omega_using [hu, hle])] at hb
      exact (hY.lo u hu).trans hb.symm
    · rw [hpT_zero, eS, m₂]; exact hY.hi
  · rw [z, hsi, e1, siV_zero _ (by omega_using [hk8])]
    congr 1; rw [decide_eq_decide]; omega_using [hi]

/-! ## The end -/

theorem hbpEnd_ok (s : State) {a b : Addr} (ha : s.gpr .rcx + s.gpr .rax = a) (hb : s.gpr .rdx + BitVec.ofNat 64 40 = b)
    (h1 : InRegions s.wr a 1) (h2 : InRegions s.wr b 8) (h3 : InRegions (s.rd ++ s.wr) b 8) :
    WP isa (.block hbpEnd) s fun s' =>
      s'.mem = (s.mem.writeW a (0 : Byte)).writeW b (s.gpr .r9 ||| (s.mem.writeW a (0 : Byte)).readW b 64) := by
  unfold hbpEnd
  xrun [ea_idx, ea_at', ha, hb, h1, h2, h3]
  rfl

include hp in
theorem end_ok {s : State} (hP : HPInv s₀ (hk s₀) s) :
    WP isa (.block hbpEnd) s fun s' =>
      hintBitPackK.post s₀ s' ∧ Frame [⟨s₀.gpr .rcx, (s₀.gpr .r8).toNat⟩] s₀.mem s'.mem := by
  obtain ⟨hk4, hk8, hω80, hsum, hrsi⟩ := hp_facts hp
  obtain ⟨hL1, hL2⟩ := hp_len hp
  have e1 : hLen s₀ = (s₀.gpr .r8).toNat := rfl
  have hA := arrS hp (hk s₀) (Nat.le_refl _)
  have hle := idxS_le hp (Nat.le_refl (hk s₀))
  have hY := hP.y
  have eT := hpT_zero s₀ (hk s₀)
  have hlt : (hpS s₀ (hk s₀)).2 < hLen s₀ := by omega_using [hle, hsum, hk4]
  have c1 : (⟨s₀.gpr .rcx, hLen s₀⟩ : Region).Contains (s₀.gpr .rcx + BitVec.ofNat 64 (hpS s₀ (hk s₀)).2) 1 :=
    Offset.contains_base _ (by omega_using [hlt]) (by omega_using [hlt, hL2])
  have c2 : (⟨s₀.gpr .rcx, hLen s₀⟩ : Region).Contains (s₀.gpr .rcx + BitVec.ofNat 64 (hLen s₀ - 8)) 8 :=
    Offset.contains_base _ (by omega_using [hL1]) (by omega_using [hL2])
  refine WP.mono (hbpEnd_ok s (a := s₀.gpr .rcx + BitVec.ofNat 64 (hpS s₀ (hk s₀)).2)
    (b := s₀.gpr .rcx + BitVec.ofNat 64 (hLen s₀ - 8)) (by rw [hP.rcx, hY.rax, eT]) (by
      rw [hP.rdx, BitVec.add_assoc, BitVec.ofNat_add_ofNat, show hLen s₀ - 48 + 40 = hLen s₀ - 8 by omega_using [hL1]])
    (by rw [hP.wr, hp.2.1]; exact ⟨_, List.mem_singleton_self _, c1⟩)
    (by rw [hP.wr, hp.2.1]; exact ⟨_, List.mem_singleton_self _, c2⟩)
    (by rw [hP.wr, hP.rd, hp.2.1]; exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), c2⟩)) fun s' hm => ⟨?_, ?_⟩
  · refine (bytesAt_eq (L := (hpS s₀ (hk s₀)).1.toList) (by rw [Array.length_toList, hA.size]) fun u hu => ?_).trans
      (hintBitPack_eq _ _ _).symm
    have eb : (hpS s₀ (hk s₀)).1.toList[u]'(by rw [Array.length_toList, hA.size]; exact hu) = bat (hpS s₀ (hk s₀)).1 u := by
      rw [bat, Array.getElem?_eq_getElem (by rw [hA.size]; exact hu), Option.getD_some, Array.getElem_toList]
    rw [eb]
    -- The positions, with the byte at the index cleared.
    have h1 : (s.mem.writeW (s₀.gpr .rcx + BitVec.ofNat 64 (hpS s₀ (hk s₀)).2) (0 : Byte)) (s₀.gpr .rcx + BitVec.ofNat 64 u) =
        if u < (hpS s₀ (hk s₀)).2 then bat (hpS s₀ (hk s₀)).1 u else 0#8 := by
      rw [mem_idx _ hlt hu (by omega_using [hL2])]
      rcases Nat.lt_trichotomy u (hpS s₀ (hk s₀)).2 with h | h | h
      · rw [ifn (by omega_using [h]), ifp h]; have := hY.lo u (by rw [eT]; exact h); rwa [eT] at this
      · rw [ifp h, ifn (by omega_using [h])]; rfl
      · rw [ifn (by omega_using [h]), ifn (by omega_using [h])]; exact hY.hi u (by rw [eT]; exact h) hu
    rw [hm]
    by_cases h8 : u < hLen s₀ - 8
    · rw [writeW_byte_off _ _ _ _ (by
        rw [show s₀.gpr .rcx + BitVec.ofNat 64 u - (s₀.gpr .rcx + BitVec.ofNat 64 (hLen s₀ - 8)) =
          BitVec.ofNat 64 u - BitVec.ofNat 64 (hLen s₀ - 8) by bv_omega]
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega_using [h8, hL2]), h1]
      split
      · rfl
      · rename_i h; exact (hA.zero u (by omega_using [h]) (by omega_using [h8, hsum, hk8])).symm
    · have hb : u - (hLen s₀ - 8) < 8 := by omega_using [hu, h8, e1]
      have ea : s₀.gpr .rcx + BitVec.ofNat 64 u =
          s₀.gpr .rcx + BitVec.ofNat 64 (hLen s₀ - 8) + BitVec.ofNat 64 (u - (hLen s₀ - 8)) := by
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show hLen s₀ - 8 + (u - (hLen s₀ - 8)) = u by omega_using [h8]]
      rw [ea, writeW_byte _ _ _ (by omega_using [hb]) (by decide), BitVec.extractLsb'_or, hP.r9 _ hb,
        show ∀ m : Mem, (m.readW (s₀.gpr .rcx + BitVec.ofNat 64 (hLen s₀ - 8)) 64).extractLsb' (8 * (u - (hLen s₀ - 8))) 8 =
          m (s₀.gpr .rcx + BitVec.ofNat 64 (hLen s₀ - 8) + BitVec.ofNat 64 (u - (hLen s₀ - 8))) from
          fun m => Mem.extractLsb'_read m _ (n := 8) hb, ← ea, h1]
      by_cases h : u < hω s₀
      · rw [ifp (by omega_using [h, hsum, h8, hL1]), BitVec.zero_or]
        split
        · rfl
        · rename_i h'; exact (hA.zero u (by omega_using [h']) h).symm
      · rw [ifn (by omega_using [h, hsum, h8, hL1]), ifn (by omega_using [h, hle]), BitVec.or_zero]
        have := hA.cnt (u - hω s₀) (by omega_using [hu, hsum, h, e1])
        rw [show hω s₀ + (u - hω s₀) = u by omega_using [h]] at this
        rw [this, show u - (hLen s₀ - 8) + hk s₀ - 8 + 1 = u - hω s₀ + 1 by omega_using [h, hsum, h8, hL1]]
  · rw [hm]
    exact (hY.frame.writeW (List.mem_singleton_self _) _ c1).writeW (List.mem_singleton_self _) _ c2

theorem hbpConsts_ok (s : State) (hax : s.gpr .rax = 0) :
    WP isa (.block hbpConsts) s fun s' => (Cst s' ∧ s'.gpr .r9 = 0 ∧ s'.mem = s.mem) ∧ Keep [.r8, .r9] s s' := by
  refine WP.keep _ ?_ (Proof.MlKem.X86_64.writesOnly_of (by decide))
  unfold hbpConsts
  xrun [XOp.exec, RegUpd.gpr_setXmm, RegUpd.mem_setXmm, RegUpd.rd_setXmm,
    RegUpd.wr_setXmm, RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne, RegUpd.xmm_setReg, Cst, hax]

include hp in
theorem hbp_wp :
    WP isa Impl.MlDsa.X86_64.Pack.hintBitPack s₀ fun s' =>
      hintBitPackK.post s₀ s' ∧ Frame [⟨s₀.gpr .rcx, (s₀.gpr .r8).toNat⟩] s₀.mem s'.mem := by
  obtain ⟨hk4, hk8, hω80, hsum, hrsi⟩ := hp_facts hp
  unfold Impl.MlDsa.X86_64.Pack.hintBitPack
  refine WP.seq (WP.mono (hbpZero_ok hp) fun s₁ ⟨hy₁, hf₁, ax₁, dx₁, k₁⟩ => ?_)
  refine WP.seq (WP.seq (WP.mono (hbpConsts_ok s₁ ax₁) fun s₂ ⟨⟨hC, r9₂, m₂⟩, k₂⟩ => ?_))
  refine WP.loop (M := isa) (fun t s => ∃ i, i < hk s₀ ∧ t = hk s₀ - i ∧ HPInv s₀ i s)
    (fun t s ⟨i, hi, ht, hP⟩ => WP.mono (poly_ok hp hi hP) fun s' ⟨hP', hz⟩ => ?_) (hk s₀) s₂
    ⟨0, by omega_using [hk4], rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hC, ⟨?_, ?_, ?_, ?_⟩⟩⟩
  · have hc : isa.eval .ne s' = some (!decide (i + 1 = hk s₀)) := by
      show Option.map _ s'.zf = _; rw [hz]; rfl
    by_cases e : i + 1 = hk s₀
    · rw [e] at hP'
      exact .inl ⟨by rw [hc, decide_eq_true e]; rfl, end_ok hp hP'⟩
    · exact .inr ⟨by rw [hc, decide_eq_false e]; rfl, hk s₀ - (i + 1), by omega_using [hi, ht], i + 1, by omega_using [hi, e], rfl, hP'⟩
  · rw [k₂.gpr (by decide), k₁.gpr (by decide)]; simp
  · rw [k₂.gpr (by decide), k₁.gpr (by decide), siV]
    apply BitVec.eq_of_toNat_eq
    have := (s₀.gpr .rsi).isLt
    rw [BitVec.toNat_ofNat]; omega_using [hrsi, hk8]
  · rw [r9₂]; intro b hb; rw [ifp (by omega_using [hb])]; exact BitVec.extractLsb'_zero ..
  · rw [k₂.gpr (by decide), k₁.gpr (by decide)]
  · rw [k₂.gpr (by decide), dx₁]
  · rw [k₂.2.1, k₁.2.1]
  · rw [k₂.2.2, k₁.2.2]
  · rw [k₂.gpr (by decide), ax₁]; rfl
  · exact fun _ h => absurd h (Nat.not_lt_zero _)
  · rw [m₂]; exact fun u _ hu => hy₁ u hu
  · rw [m₂]; exact hf₁

end

theorem hintBitPack_correct (s : State) (hs : hintBitPackK.pre s) :
    ∃ t s', Exec isa Impl.MlDsa.X86_64.Pack.hintBitPack s t s' ∧ abiPreserved s s' ∧ hintBitPackK.post s s' := by
  obtain ⟨t, s', he, ⟨hb, hf⟩, hk⟩ := WP.keep (c := Impl.MlDsa.X86_64.Pack.hintBitPack)
    [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] (hbp_wp hs) (by decide)
  exact ⟨t, s', he, abiPreserved_of_exec (by decide) he (gprPreserved_of hk (by decide) hf
    (by simpa using hs.2.2.2.2.1)), hb⟩

/-! ## Constant time -/

/-- The bytes of words that agree. -/
theorem bytes_of_words {m₁ m₂ : Mem} {p : Addr} {N : Nat}
    (h : (List.range N).map (fun i => (coeffAt m₁ p i).toNat) = (List.range N).map (fun i => (coeffAt m₂ p i).toNat))
    {a : Addr} (ha : (⟨p, N * 4⟩ : Region).Contains a 1) : m₁ a = m₂ a := by
  simp only [Region.Contains] at ha
  have hw : ∀ i < N, coeffAt m₁ p i = coeffAt m₂ p i := fun i hi =>
    BitVec.eq_of_toNat_eq (List.map_inj_left.mp h i (List.mem_range.mpr hi))
  have hi : (a - p).toNat / 4 < N := by omega_using [ha]
  have ht : (a - p).toNat % 4 < 4 := Nat.mod_lt _ (by decide)
  have ea : a = coeffAddr p ((a - p).toNat / 4) + BitVec.ofNat 64 ((a - p).toNat % 4) := by
    rw [coeffAddr, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.div_add_mod, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [ea, Mem.readW_byte m₁ (coeffAddr p _) ht, Mem.readW_byte m₂ (coeffAddr p _) ht, ← coeffAt_eq, ← coeffAt_eq,
    hw _ hi]

/-- The taint of the loops: the pointers, the length of the hint and the index. -/
abbrev hbpTaint : X86_64.Taint.T := X86_64.Taint.ofRegs [.rdi, .rsi, .rcx, .rdx, .rax]

/-- `RelCT.taint` with `memTaint`, and registers it leaves public. -/
private theorem memRegs {τ : X86_64.Taint.T} {c : Prog isa} (rs : List Reg) {hc : VG.Taint.Hint X86_64.Taint.T}
    (h : ((memTaint.check τ c hc).map fun τ' => (RegSet.ofList rs).subset τ'.regs) = some true) :
    RelCT isa (MAgree τ) c fun s₁ s₂ => ∀ r ∈ rs, s₁.gpr r = s₂.gpr r := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hP e₁ e₂
  obtain ⟨τ', hc', hs⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨ht, ha⟩ := VG.Taint.check_sound hc' hP e₁ e₂
  exact ⟨ht, fun r hr => ha.1.rf.1 r (RegSet.mem_of_subset hs (RegSet.mem_ofList.mpr hr))⟩

theorem hintBitPack_ct :
    ConstantTime isa hintBitPackK.pre hintBitPackK.pub Impl.MlDsa.X86_64.Pack.hintBitPack := by
  refine RelCT.constantTime (Q := fun _ _ => True) ?_
  refine RelCT.seq (R := MAgree hbpTaint) ?_ (RelCT.seq (memRegs [.rcx, .rdx, .rax] (by taint_decide))
    (RelCT.taint (A := taint) (X86_64.Taint.ofRegs [.rcx, .rdx, .rax])
      (fun _ _ h => X86_64.Taint.agree_ofRegs h) (by taint_decide)))
  refine Proof.MlKem.X86_64.RelCT.postDep
    (RelCT.taint (A := taint) (regsLo [.rdi, .rsi, .rcx, .r8, .rsp] [.rdx])
      (fun _ _ ⟨_, _, hp⟩ => agree_regsLo (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        exacts [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1])
        fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact hp.2.2.2.2.2.1)
      (by taint_decide))
    (fun x y ⟨hx, hy, _⟩ => ⟨hbpZero_ok hx, hbpZero_ok hy⟩) fun x y x' y' ⟨hx, hy, hp⟩ fx fy => ?_
  obtain ⟨hy₁, hf₁, ax₁, dx₁, k₁⟩ := fx
  obtain ⟨hy₂, hf₂, ax₂, dx₂, k₂⟩ := fy
  obtain ⟨di, si, ci, r8, -, -, hleak⟩ := hp
  have hrd : x'.rd = y'.rd := by rw [k₁.2.1, k₂.2.1, hx.1, hy.1, di, si]
  have hwr : x'.wr = y'.wr := by rw [k₁.2.2, k₂.2.2, hx.2.1, hy.2.1, ci, r8]
  obtain ⟨hk4, hk8, hω80, hsum, hrsi⟩ := hp_facts hx
  refine ⟨X86_64.Taint.agree_ofRegs fun r hr => ?_, hrd, hwr, fun a ha => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · rw [k₁.gpr (by decide), k₂.gpr (by decide), di]
    · rw [k₁.gpr (by decide), k₂.gpr (by decide), si]
    · rw [k₁.gpr (by decide), k₂.gpr (by decide), ci]
    · rw [dx₁, dx₂, ci]; simp only [hLen, r8]
    · rw [ax₁, ax₂]
  · rw [k₁.2.1, k₁.2.2, hx.1, hx.2.1] at ha
    obtain ⟨r, hr, hc⟩ := ha
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · -- The hint: as on entry, where the runs agree.
      have hdis : ∀ r ∈ [(⟨x.gpr .rcx, (x.gpr .r8).toNat⟩ : Region)], ¬ r.Contains a 1 := by
        intro r hr hc'; simp only [List.mem_singleton] at hr; subst hr; exact hx.2.2.1 a hc hc'
      rw [hf₁ a hdis, hf₂ a (fun r hr hc' => by
        simp only [List.mem_singleton] at hr; subst hr
        simp only [hLen, ← ci, ← r8] at hc'
        exact hx.2.2.1 a hc hc')]
      exact bytes_of_words (by rw [← di, ← si] at hleak; exact hleak) hc
    · -- `y`: zeros.
      have hlt : (a - x.gpr .rcx).toNat < (x.gpr .r8).toNat := by simp only [Region.Contains] at hc; omega_using [hc]
      have eL : hLen x = (x.gpr .r8).toNat := rfl
      have eLy : hLen y = (x.gpr .r8).toNat := by show (y.gpr .r8).toNat = _; rw [r8]
      have ea : a = x.gpr .rcx + BitVec.ofNat 64 (a - x.gpr .rcx).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have h₁ := hy₁ _ (by rw [eL]; exact hlt)
      have h₂ := hy₂ _ (by rw [eLy]; exact hlt)
      rw [← ea] at h₁
      rw [← ci, ← ea] at h₂
      rw [h₁, h₂]

/-- A state satisfying the precondition. -/
def hintBitPackSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 1024 | .rdx => 80 | .rcx => 0x3000 | .r8 => 84 | .rsp => 0x8000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 4096⟩]
  wr := [⟨0x3000, 84⟩]

theorem coeffAt_zero' (p : Addr) (i : Nat) : coeffAt (fun _ => 0#8) p i = 0#32 := coeffAt_zero p i

theorem filter_false : ((Vector.ofFn fun _ : Fin n => false).toList.filter id) = [] := by
  rw [List.filter_eq_nil_iff]; intro a ha; simp at ha; simp [ha]

theorem sum_zero : ∀ l : List Nat, (l.map fun _ => 0).sum = 0
  | [] => rfl
  | _ :: l => by rw [List.map_cons, List.sum_cons, sum_zero l]

theorem hintOnes_zero (p : Addr) (k : Nat) : hintOnes (hintAt (fun _ => 0) p k) = 0 := by
  simp [hintOnes, hintAt, coeffAt_zero', Function.comp_def, filter_false, sum_zero]

theorem hintBitPack_verified :
    Verified X86_64.target Impl.MlDsa.X86_64.Pack.hintBitPack (hintBitPackContract X86_64.abi) :=
  Verified.of_correct hintBitPack_correct hintBitPack_ct
    { pre := by sig_implies_pre [hintBitPackContract, hintBitPackSig, hintBitPackK, X86_64.abi, X86_64.argRegs]
      post := by sig_implies_post [hintBitPackContract, hintBitPackSig, hintBitPackK, X86_64.abi, X86_64.argRegs]
      pub := by sig_implies_pub [hintBitPackContract, hintBitPackSig, hintBitPackK, X86_64.abi, X86_64.argRegs]
      sat := by
        refine ⟨hintBitPackSat, ?_⟩
        sig_pre [hintBitPackContract, hintBitPackSig, X86_64.abi, X86_64.argRegs]
        and_intros
        all_goals first
          | (rw [hintOnes_zero]; exact Nat.zero_le _)
          | rfl
          | exact Region.disjoint_of_sep (by decide)
          | decide }

end VG.Proof.MlDsa.X86_64.Pack
