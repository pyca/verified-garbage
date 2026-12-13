module

public import VerifiedGarbage.Impl.Bignum.X86.PrecomputeFn
public import VerifiedGarbage.Proof.Bignum.Words
public import VerifiedGarbage.Proof.Bignum.X86.PrecomputeInputs
public import VerifiedGarbage.Proof.Bignum.X86.PrecomputeRt.In
public import VerifiedGarbage.Proof.Bignum.X86.PublicRt.Callee
public import VerifiedGarbage.Proof.Bignum.X86.PublicRt.MulEnv
public import VerifiedGarbage.Proof.Bignum.X86.R2Words.Main
public import VerifiedGarbage.Proof.Bignum.X86.RtCall
public import VerifiedGarbage.Proof.Mont.X86.Inverse
public import VerifiedGarbage.Spec.Rsa.Contract
import Mathlib.Tactic.Set
import VerifiedGarbage.Proof.Bignum.ByteWords
import VerifiedGarbage.Proof.Bignum.ExportEncoding
import VerifiedGarbage.Proof.Bignum.Math
import VerifiedGarbage.Proof.Bignum.MemoryFrame
import VerifiedGarbage.Proof.Bignum.Octets
import VerifiedGarbage.Proof.Bignum.X86.PrecomputeRt.Copy
import VerifiedGarbage.Proof.Bignum.X86.PublicRt.Power
import VerifiedGarbage.Proof.Dsa.Arithmetic
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Mont.Read
import VerifiedGarbage.Proof.Mont.X86.ExponentShift


/-! # The two squares of the precomputation at a run-time width

`mul 4 4 4 5` (`PublicRt.mul`, `ws_len` from argument 5) squares number 4
by a call of `vg_rsa_mont_mul_at` (`sq_ok`, from `RtCall.call_ok`); two of
them take `x R` for `x = 2^(16 W)` to `x^4 R = R²` modulo `M` (`squares_ok`).
-/

@[expose] public section

namespace VG.Proof.Bignum.X86.PrecomputeRt

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Bignum.X86 VG.Impl.Bignum.X86.PublicRt VG.Proof.Mont
open VG.Proof.Mont.X86 VG.Proof.Mont.X86.Rt VG.Proof.Bignum.X86 VG.Proof.Bignum.X86.RtCall
open VG.Proof.Bignum.X86.PublicRt (argAt_alloc mulBody_noSp mulArgs_ok mulArg mulFrame_val32 mulFrame_hdr numAt
  wb nw wb_eq wb_le countLoop count1_zf)
open VG.Proof.Rsa.MontMul (scratchBytes)

section
variable {s t : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}

/-- `PcIn` across changes to the working space and the stack below `esp`. -/
theorem PcIn.keepF (h : PcIn base bytes len args s) {regs : List Reg} (K : Keeps regs s t) (di : .edi ∉ regs)
    (sp : .esp ∉ regs) (R : CallRoom (s.gpr .esp) base bytes) (top : (s.gpr .esp).toNat + 28 ≤ 2 ^ 32)
    (F : Frame [⟨base, bytes⟩, below (s.gpr .esp) 96] s.mem t.mem) : PcIn base bytes len args t := by
  have esp : t.gpr .esp = s.gpr .esp := K.1 _ sp
  refine ⟨h.scratch.of_keeps K di sp, h.lower, h.upper, h.space, fun i hi => ?_, h.wLen, h.nLen,
    h.hbase, h.hbytes, h.outFit, h.nFit, by rw [K.2.2]; exact h.outWrite, by rw [K.2.1, K.2.2]; exact h.nRead,
    h.outApart, h.nApart, by simp only [argAddr, esp]; exact h.outArgs⟩
  have A := h.stack i hi
  refine ⟨A.stack.keep K sp, ?_⟩
  rw [← A.value]
  unfold VG.Proof.Dsa.X86.stackValue
  rw [show VG.Proof.Dsa.X86.stackAddress t i = VG.Proof.Dsa.X86.stackAddress s i by
    simp only [VG.Proof.Dsa.X86.stackAddress, esp]]
  refine F.readW (r := ⟨VG.Proof.Dsa.X86.stackAddress s i, 4⟩) (Region.contains_self _ _) (fun r hr => ?_)
    (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact A.stack.apart
  · have low := R.low
    have ea : (VG.Proof.Dsa.X86.stackAddress s i).toNat = (s.gpr .esp).toNat + (4 + 4 * i) := by
      simp only [VG.Proof.Dsa.X86.stackAddress, addr, PublicRt.setWidth_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega_using [top, hi]
    have eb : ((s.gpr .esp - BitVec.ofNat 32 96).setWidth 64).toNat = (s.gpr .esp).toNat - 96 := by
      rw [PublicRt.setWidth_toNat, sub_toNat (by omega_using [low])]
    exact (Region.disjoint_of_le (r₁ := below (s.gpr .esp) 96) (.inl (by dsimp only; rw [eb, ea]; omega_using [low]))
      (by dsimp only; rw [eb]; omega_using []) (by dsimp only; rw [ea]; omega_using [hi])).symm

/-- The callee's offsets for the square of number 4. -/
theorem PcIn.offs (h : PcIn base bytes len args s) :
    Offs bytes (Spec.Rsa.modulusWords len) numOff invOff (numAt len 5) (numAt len 4) (numAt len 4)
      (numAt len 4) := by
  have f5 := (h.fits (j := 5) (by decide)).2
  have := h.dimensions
  refine ⟨this.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [numAt, numOff, wb, invOff, scratchBytes, VG.Proof.Rsa.MontMul.Apart] at * <;> omega_arith

end

theorem mulArg_eq (len : Nat) (edi wl : BitVec 32) (i : Nat) :
    mulArg len 4 4 4 edi wl i = callArg edi wl (Spec.Rsa.modulusWords len) numOff invOff (numAt len 5)
      (numAt len 4) (numAt len 4) (numAt len 4) i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> rfl

theorem sq_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (h : PcIn base bytes len args s) (R : CallRoom (s.gpr .esp) base bytes)
    (hinv : (val32 s.mem base numOff (nw len) * w32 s.mem base invOff + 1) % 2 ^ 32 = 0)
    (hB : val32 s.mem base (numAt len 4) (nw len) < val32 s.mem base numOff (nw len)) :
    WP isa (PublicRt.mul 4 4 4 5) s fun t =>
      (∀ r ∈ calleeSaved, t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      Frame [⟨off base (numAt len 4), wb len⟩, ⟨off base (numAt len 5), 3 * wb len + 56⟩, below (s.gpr .esp) 96]
        s.mem t.mem ∧
      val32 t.mem base (numAt len 4) (nw len) < val32 s.mem base numOff (nw len) ∧
      val32 t.mem base (numAt len 4) (nw len) * 2 ^ (32 * nw len) % val32 s.mem base numOff (nw len) =
        val32 s.mem base (numAt len 4) (nw len) * val32 s.mem base (numAt len 4) (nw len) %
          val32 s.mem base numOff (nw len) := by
  have low := R.low
  have fEsp : (allocFrame 36 s).gpr .esp = s.gpr .esp - BitVec.ofNat 32 36 := allocFrame_esp _ _
  have C := call_ok (is := mulArgs 4 4 4 5) h.scratch h.hbytes R h.offs hinv hB (mulBody_noSp 4 4 4 5) (by
    refine WP.mono (mulArgs_ok (f := allocFrame 36 s) (len := len) (o := 4) (a := 4) (b := 4) (wl := 5)
      (argAt_alloc h.width) (argAt_alloc (h.stack 5 (by decide)).readSrc) h.upper (by omega_using []) (by omega_using [])
      (by omega_using []) (by rw [fEsp, VG.X86.sub_toNat (by omega_using [low])]; omega_using [])
      (by rw [allocFrame_wr, fEsp]; exact List.mem_cons_self ..)) fun g ⟨K, F, Rg⟩ => ⟨K, F, fun i hi => ?_⟩
    rw [Rg i hi, mulArg_eq, allocFrame_gpr _ _ (by decide)])
  refine WP.mono C fun t ⟨cs, rd, wr, F, L, V⟩ => ⟨cs, rd, wr, ?_, L, ?_⟩
  · rwa [show scratchBytes (Spec.Rsa.modulusWords len) = 3 * wb len + 56 by simp only [scratchBytes, wb]; omega_using []] at F
  · rwa [show 64 * Spec.Rsa.modulusWords len = 32 * nw len by simp only [nw]; omega_using []] at V

/-- What the squares keep: the inputs, the room below `esp`, the modulus `M` and its inverse, number 4 below
`M` in Montgomery form `x R`, and `esi` counting down. -/
structure SqInv (s : State) (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (M x n : Nat) (t : State) :
    Prop where
  pi : PcIn base bytes len args t
  keep : Keeps [.eax, .ecx, .edx, .esi] s t
  frame : Frame [⟨off base (numAt len 4), wb len⟩, ⟨off base (numAt len 5), 3 * wb len + 56⟩,
    below (s.gpr .esp) 96] s.mem t.mem
  mod : val32 t.mem base numOff (nw len) = M
  inv : (M * w32 t.mem base invOff + 1) % 2 ^ 32 = 0
  lt : val32 t.mem base (numAt len 4) (nw len) < M
  val : val32 t.mem base (numAt len 4) (nw len) % M = x * 2 ^ (32 * nw len) % M
  esi : (t.gpr .esi).toNat = n

theorem squares_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (h : PcIn base bytes len args s) (R : CallRoom (s.gpr .esp) base bytes) (top : (s.gpr .esp).toNat + 28 ≤ 2 ^ 32)
    {M : Nat} (hM : val32 s.mem base numOff (nw len) = M) (hinv : (M * w32 s.mem base invOff + 1) % 2 ^ 32 = 0)
    (hB : val32 s.mem base (numAt len 4) (nw len) < M)
    (hX : val32 s.mem base (numAt len 4) (nw len) % M = 2 ^ (16 * Spec.Rsa.modulusWords len) * 2 ^ (32 * nw len) % M) :
    WP isa PrecomputeFn.squares s fun t =>
      val32 t.mem base (numAt len 4) (nw len) = 2 ^ (128 * Spec.Rsa.modulusWords len) % M ∧
      Frame [⟨off base (numAt len 4), wb len⟩, ⟨off base (numAt len 5), 3 * wb len + 56⟩, below (s.gpr .esp) 96]
        s.mem t.mem ∧ Keeps [.eax, .ecx, .edx, .esi] s t := by
  have nw' := h.scratch.nowrap
  have f5 := (h.fits (j := 5) (by decide)).2
  have f4 := (h.fits (j := 4) (by decide)).1
  have f0 := (h.fits (j := 0) (by decide)).1
  have wbe := wb_eq len
  have cop : ∀ k, Nat.Coprime (2 ^ k) M := fun k => by
    have hmod : (M * w32 s.mem base invOff + 1) % 2 = 0 := by omega_using [hinv]
    refine VG.Proof.Bignum.coprime_pow2 ?_ k
    rcases Nat.mod_two_eq_zero_or_one M with hm | hm
    · rw [Nat.add_mod, Nat.mul_mod, hm] at hmod; simp at hmod
    · exact hm
  unfold PrecomputeFn.squares
  refine WP.seq (wp_movS rfl fun s₀ u₀ _ => WP.block_nil ?_)
  have K₀ : Keeps [.esi] s s₀ := u₀.keeps
  let x : Nat → Nat := fun j => 2 ^ (16 * Spec.Rsa.modulusWords len * 2 ^ j)
  have I₀ : SqInv s base bytes len args M (x 0) 2 s₀ := by
    refine ⟨h.keep K₀ (by decide) (by decide) (by rw [u₀.mem]; exact Outside.refl _ _ _ _), K₀.mono (by decide),
      by rw [u₀.mem]; exact Frame.refl _ _, by rw [u₀.mem]; exact hM, by rw [u₀.mem]; exact hinv,
      by rw [u₀.mem]; exact hB, by rw [u₀.mem, hX]; simp only [x, Nat.pow_zero, Nat.mul_one], by rw [u₀.gpr]; rfl⟩
  have fin : ∀ t, SqInv s base bytes len args M (x 2) (2 - 2) t →
      val32 t.mem base (numAt len 4) (nw len) = 2 ^ (128 * Spec.Rsa.modulusWords len) % M := fun t I => by
    have V := I.val
    rw [Nat.mod_eq_of_lt I.lt] at V
    rw [V]
    congr 1
    simp only [x, nw, ← Nat.pow_add]
    congr 1
    omega_using []
  refine WP.mono (countLoop (N := 2) (by decide) (fun j t => SqInv s base bytes len args M (x j) (2 - j) t) ?_ I₀)
    fun t I => ⟨fin t I, I.frame, I.keep⟩
  rintro j t hj I
  have sp : t.gpr .esp = s.gpr .esp := I.keep.1 _ (by decide)
  have Rt : CallRoom (t.gpr .esp) base bytes := by rw [sp]; exact R
  refine WP.seq (WP.mono (sq_ok I.pi Rt (by rw [I.mod]; exact I.inv) (by rw [I.mod]; exact I.lt))
    fun u ⟨cs, rd, wr, F, L, V⟩ => ?_)
  have Ku : Keeps [.eax, .ecx, .edx] t u :=
    ⟨fun r hr => cs r (by revert hr; cases r <;> simp [calleeSaved]), rd, wr⟩
  rw [sp] at F
  have Mu : val32 u.mem base numOff (nw len) = M := by
    rw [← I.mod, show numOff = numAt len 0 by simp [numAt]]
    exact mulFrame_val32 R nw' F (.inl (by simp only [numAt]; omega_using [wbe])) (by simp only [numAt]; omega_using [wbe])
      (by simp only [numAt] at f0 ⊢; omega_using [f0, wbe]) f4 f5
  have Iu : w32 u.mem base invOff = w32 t.mem base invOff := by
    unfold w32
    simp only [Mem.readW]
    rw [mulFrame_hdr R nw' F (d := invOff) (k := 4) (by decide) (by simp only [numAt, numOff, invOff] at f0 ⊢; omega_using [f0])
      f4 f5]
  rw [I.mod] at L V
  refine wp_subZ rfl fun v e z => WP.block_nil ?_
  have Fs : Frame [⟨base, bytes⟩, below (s.gpr .esp) 96] t.mem u.mem := F.sub fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self .., Offset.sub_base base (by omega_using [f4])⟩
    · exact ⟨_, List.mem_cons_self .., Offset.sub_base base (by omega_using [f5])⟩
    · exact ⟨_, by simp, fun _ h => h⟩
  have piu := I.pi.keepF Ku (by decide) (by decide) Rt (by rw [sp]; exact top) (by rw [sp]; exact Fs)
  obtain ⟨c₁, c₂⟩ := count1_zf (N := 2) (x := t.gpr .esi) (by rw [I.esi]) hj
  have esiu : u.gpr .esi = t.gpr .esi := Ku.1 _ (by decide)
  refine ⟨⟨piu.keep e.keeps (by decide) (by decide) (by rw [e.mem]; exact Outside.refl _ _ _ _),
    ((I.keep.trans (Ku.mono (by decide))).trans (e.keeps.mono (by decide))), ?_, by rw [e.mem, Mu],
    by rw [e.mem, Iu]; exact I.inv, by rw [e.mem]; exact L, ?_, ?_⟩, ?_⟩
  · rw [e.mem]; exact I.frame.trans F
  · rw [e.mem]
    have P := VG.Proof.Dsa.mont_product (cop _) I.val I.val V
    rw [P]
    congr 2
    simp only [x]
    rw [← Nat.pow_add, Nat.pow_succ 2 j, ← Nat.mul_assoc, Nat.mul_two]
  · rw [e.gpr, esiu]; exact c₁
  · rw [z, esiu, c₂]

end VG.Proof.Bignum.X86.PrecomputeRt

end

/-! # The inverse of the precomputation at a run-time width

`-M⁻¹ mod 2³²` at 152 (`inverse_ok`).
-/

@[expose] public section

namespace VG.Proof.Bignum.X86.PrecomputeRt

open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Bignum.X86 VG.Impl.Bignum.X86.PublicRt VG.Proof.Mont
open VG.Proof.Mont.X86 VG.Proof.Mont.X86.Rt VG.Proof.Bignum.X86 VG.Proof.Bignum.X86.PublicRt
open VG.Impl.Bignum.X86.PrecomputeFn

theorem inverse_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (h : PcIn base bytes len args s) (hodd : val32 s.mem base numOff (nw len) % 2 = 1) :
    WP isa (.block (VG.Impl.Mont.X86.Dynamic.setupInverse numOff invOff)) s fun t =>
      (val32 s.mem base numOff (nw len) * w32 t.mem base invOff + 1) % 2 ^ 32 = 0 ∧
      Outside base invOff 4 s.mem t.mem ∧ Keeps clob s t := by
  have f0 := (h.fits (j := 0) (by decide)).1
  have dims := h.dimensions
  have n0 : numAt len 0 = 256 := by simp [numAt, numOff]
  rw [n0] at f0
  have b264 : 264 ≤ bytes := by have := dims.1; simp only [wb] at f0; omega_using [f0, dims]
  obtain ⟨k, hk⟩ : ∃ k, nw len = k + 1 := ⟨nw len - 1, by simp only [nw]; omega_using [dims]⟩
  have hodd' : w32 s.mem base numOff % 2 = 1 := by
    rw [hk, VG.Proof.Mont.X86.Dynamic.val32_parity] at hodd; exact hodd
  refine WP.mono (VG.Proof.Mont.X86.Dynamic.setupInverse_ok h.scratch (mo := numOff) (inv := invOff)
    (by simp only [numOff]; omega_using [b264]) (by simp only [invOff]; omega_using [f0]) hodd') fun t ⟨I, O, K⟩ => ⟨?_, O, K⟩
  rw [hk, val32, Nat.add_mul, Nat.mul_assoc, Nat.add_right_comm, Nat.add_mul_mod_self_left]
  exact I

end VG.Proof.Bignum.X86.PrecomputeRt

end

/-! # The precomputation of a valid modulus at a run-time width

`valid` (`Impl/Bignum/X86/PrecomputeFn.lean`) writes `M` and `R² mod M` to
`pre` and returns 1 (`precomputeValid_ok`), changing memory only in the
working space past its header, `pre`, the 96 bytes below `esp` that the
calls use and the argument it overwrites (`PrecomputePost`).
-/

@[expose] public section
namespace VG.Proof.Bignum.X86.PublicContext
open VG VG.X86 VG.X86.Wp VG.Impl.Mont.X86 VG.Impl.Bignum.X86 VG.Impl.Bignum.X86.PublicRt VG.Proof.Mont
open VG.Proof.Mont.X86 VG.Proof.Mont.X86.Rt VG.Proof.Bignum.X86 VG.Proof.Bignum.X86.PublicRt
open VG.Proof.Bignum.X86.PrecomputeRt
open VG.Proof.Dsa.X86 (stackAddress stackValue)

/-- The result, and the regions of memory a run changes. -/
def PrecomputePost (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (sp : BitVec 32) (mem : Mem)
    (t : State) : Prop :=
  (match Spec.Rsa.publicPrecompute (Spec.Rsa.bytesAt mem (byteAddr (args 2)) len) with
  | some ws => t.gpr .eax = 1 ∧ Spec.Rsa.wordsAt t.mem (byteAddr (args 0)) (2 * Spec.Rsa.modulusWords len) = ws
  | none => t.gpr .eax = 0 ∧ Spec.Rsa.wordsAt t.mem (byteAddr (args 0)) (2 * Spec.Rsa.modulusWords len) =
      List.replicate (2 * Spec.Rsa.modulusWords len) 0) ∧
  Frame [⟨off base 16, bytes - 16⟩, ⟨byteAddr (args 0), 16 * Spec.Rsa.modulusWords len⟩, below sp 96,
    ⟨addr sp 8, 4⟩] mem t.mem

/-- The arguments once `pre_len` is `n_len`. -/
def pcArgs (len : Nat) (args : Nat → BitVec 32) (i : Nat) : BitVec 32 :=
  if i = 1 then BitVec.ofNat 32 len else args i

/-- The bytes of a region apart from the regions a frame changes. -/
theorem pcBytesAt_frame {rs : List Region} {m m' : Mem} (F : Frame rs m m') {p : Addr} {n : Nat}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨p, n⟩ r) (hn : n ≤ 2 ^ 64) :
    Spec.Rsa.bytesAt m' p n = Spec.Rsa.bytesAt m p n := by
  unfold Spec.Rsa.bytesAt
  apply List.map_congr_left
  intro i hi
  obtain hl := List.mem_range.mp hi
  exact F _ fun r hr => hd r hr _ (Offset.contains_base p (by omega_using [hl]) (by omega_using [hn, hl]))

section
variable {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}

theorem pcStackAddress_eq (h : PrecomputeInputs base bytes len args s) {i : Nat} (hi : i < 6) :
    stackAddress s i = (s.gpr .esp).setWidth 64 + BitVec.ofNat 64 (4 + 4 * i) :=
  addr_eq (by have := h.top; omega_using [hi, this])

theorem pcSetWidth_ok (h : PrecomputeInputs base bytes len args s) :
    WP isa (.block PrecomputeFn.setWidth) s fun u =>
      PcIn base bytes len (pcArgs len args) u ∧ Frame [⟨addr (s.gpr .esp) 8, 4⟩] s.mem u.mem ∧
      Keeps [.eax] s u := by
  have top := h.top
  unfold PrecomputeFn.setWidth
  refine wp_movS (h.stack 3 (by decide)).readSrc fun u₁ e₁ _ => ?_
  obtain sp₁ : u₁.gpr .esp = s.gpr .esp := e₁.other _ (by decide)
  obtain ea : u₁.ea (argAt 0 1) = stackAddress s 1 := by
    simp only [stackAddress, ← sp₁]; rfl
  refine wp_storeS ea (by rw [e₁.wr]; exact h.argWrite) fun u m => WP.block_nil ?_
  obtain K : Keeps [.eax] s u := e₁.keeps.trans (m.keeps _)
  obtain esp : u.gpr .esp = s.gpr .esp := K.1 _ (by decide)
  obtain eax : u₁.gpr .eax = BitVec.ofNat 32 len := by rw [e₁.gpr, h.nLen]
  obtain mu : u.mem = s.mem.writeW (stackAddress s 1) (BitVec.ofNat 32 len) := by rw [m.mem, e₁.mem, eax]
  obtain sa : ∀ i, stackAddress u i = stackAddress s i := fun i => by simp only [stackAddress, esp]
  obtain W : 16 * Spec.Rsa.modulusWords len = 2 * wb len := by simp only [wb]; omega_using []
  refine ⟨⟨h.scratch.of_keeps K (by decide) (by decide), h.lower, h.upper, h.space, fun i hi => ?_,
    by simp [pcArgs], by simp only [pcArgs]; exact h.nLen, by simp only [pcArgs]; exact h.hbase,
    by simp only [pcArgs]; exact h.hbytes, by simp only [pcArgs, ← W]; exact h.outFit,
    by simp only [pcArgs]; exact h.nFit, by simp only [pcArgs, ← W]; rw [K.2.2]; exact h.outWrite,
    by simp only [pcArgs]; rw [K.2.1, K.2.2]; exact h.nRead, by simp only [pcArgs, ← W]; exact h.outApart.symm,
    by simp only [pcArgs]; exact h.nApart, by simp only [pcArgs, ← W, argAddr, esp]; exact h.outArgs⟩, ?_, K⟩
  · refine ⟨(h.stack i hi).stack.keep K (by decide), ?_⟩
    unfold stackValue
    rw [sa, mu]
    by_cases hi1 : i = 1
    · subst hi1
      rw [Mem.readW_writeW_self32]; simp [pcArgs]
    · rw [Mem.readW_writeW_sep, show pcArgs len args i = args i by simp [pcArgs, hi1]]
      · exact (h.stack i hi).value
      · rw [pcStackAddress_eq h hi, pcStackAddress_eq h (by decide)]
        exact Offset.sep _ (by omega_using [hi1]) (by omega_using [hi]) (by omega_using [])
      · decide
  · rw [mu]
    refine (Frame.refl _ _).writeW (List.mem_singleton_self _) _ ?_
    exact Region.contains_self _ _

end

/-- What `start` leaves for the squares. -/
structure PcStarted (s : State) (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (M : Nat) (t : State) :
    Prop where
  pi : PcIn base bytes len args t
  keep : Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s t
  frame : Frame [⟨off base 16, bytes - 16⟩] s.mem t.mem
  mod : val32 t.mem base numOff (nw len) = M
  inv : (M * w32 t.mem base invOff + 1) % 2 ^ 32 = 0
  lt : val32 t.mem base (numAt len 4) (nw len) < M
  val : val32 t.mem base (numAt len 4) (nw len) % M = 2 ^ (16 * Spec.Rsa.modulusWords len) * 2 ^ (32 * nw len) % M

/-- What `load` and the inverse leave for `run`. -/
structure PcLoaded (s : State) (base : Addr) (bytes len : Nat) (args : Nat → BitVec 32) (M : Nat) (t : State) :
    Prop where
  pi : PcIn base bytes len args t
  keep : Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s t
  frame : Frame [⟨off base 16, bytes - 16⟩] s.mem t.mem
  mod : R2Words.ModIn t base len M
  inv : (M * w32 t.mem base invOff + 1) % 2 ^ 32 = 0

theorem frame16 {base : Addr} {bytes : Nat} (nw' : base.toNat + bytes ≤ 2 ^ 32) {m m' : Mem} {d n : Nat}
    (O : Outside base d n m m') (h1 : 16 ≤ d) (h2 : d + n ≤ bytes) : Frame [⟨off base 16, bytes - 16⟩] m m' :=
  (outside_frame O (by omega_using [nw', h2])).sub fun r hr => by
    rw [List.mem_singleton.mp hr]; exact ⟨_, List.mem_cons_self .., sub_off h1 (by omega_using [h2])⟩

theorem pcLoad_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (h : PcIn base bytes len args s)
    (valid : Spec.Rsa.modulusValid (Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 2)) len)) len = true) :
    WP isa (.seq (load 0 2 3) (.block (VG.Impl.Mont.X86.Dynamic.setupInverse numOff invOff))) s
      (PcLoaded s base bytes len args (Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 2)) len))) := by
  have dims := h.dimensions
  obtain facts := valid_facts valid h.lower
  have nw' := h.scratch.nowrap
  obtain hfit : ∀ j ≤ 7, numAt len j + wb len ≤ bytes := fun j hj => (h.fits hj).1
  obtain e0 : numAt len 0 = 256 := by simp [numAt, numOff]
  obtain f0 := hfit 0 (by decide)
  obtain wbe := wb_eq len
  obtain n0 : numOff = numAt len 0 := by simp [numAt]
  set M := Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 2)) len) with hMdef
  obtain hlo : 2 ^ (8 * (len - 1)) ≤ M := by
    have hv := valid
    rw [Spec.Rsa.modulusValid, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hv
    rw [← pow256_eq]; exact of_decide_eq_true hv.2
  obtain hhi : M < 2 ^ (8 * len) := by
    have := os2ip_lt (Spec.Rsa.bytesAt s.mem (byteAddr (args 2)) len)
    rwa [bytesAt_length, pow256_eq] at this
  refine WP.seq (WP.mono (load_ok h (j := 0) (by decide)) fun u₁ ⟨V₁, O₁, K₁⟩ => ?_)
  obtain P₁ := h.keep K₁ (by decide) (by decide) (O₁.mono (Nat.zero_le _) (by have := hfit 0 (by decide); omega_using [f0]))
  refine WP.mono (inverse_ok P₁ (by rw [n0, V₁]; exact facts.1)) fun u₂ ⟨I₂, O₂, K₂⟩ => ?_
  rw [n0, V₁] at I₂
  obtain P₂ := P₁.keep K₂ (by decide) (by decide) (O₂.mono (Nat.zero_le _) (by simp only [invOff]; omega_using [e0, f0]))
  refine ⟨P₂, (K₁.mono (by decide)).trans (K₂.mono (by decide)),
    (frame16 nw' O₁ (by rw [e0]; omega_using []) (hfit 0 (by decide))).trans
      (frame16 nw' O₂ (by simp only [invOff]; omega_using []) (by simp only [invOff]; omega_using [e0, f0])),
    ⟨by rw [VG.Proof.Mont.Outside.val32 O₂ (.inr (by simp [invOff, numAt, numOff])) (by omega_using [nw', f0, wbe]), V₁], hlo, hhi, facts.1⟩, I₂⟩

theorem pcStart_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (h : PcIn base bytes len args s)
    (valid : Spec.Rsa.modulusValid (Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 2)) len)) len = true) :
    WP isa PrecomputeFn.start s
      (PcStarted s base bytes len args (Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 2)) len))) := by
  have dims := h.dimensions
  have nw' := h.scratch.nowrap
  obtain n0 : numOff = numAt len 0 := by simp [numAt]
  obtain f0 := (h.fits (j := 0) (by decide)).1
  obtain e0 : numAt len 0 = 256 := by simp [numAt, numOff]
  unfold PrecomputeFn.start
  refine WP.seq (WP.mono (pcLoad_ok h valid) fun u L => ?_)
  refine WP.mono (VG.Proof.Bignum.X86.R2Words.run_ok L.pi L.mod) fun t ⟨V, Mt, O, K⟩ => ?_
  refine ⟨L.pi.keep K (by decide) (by decide) (O.mono (Nat.zero_le _) (by simp only [R2Words.oP]; omega_using [f0, e0])),
    L.keep.trans K, L.frame.trans (frame16 nw' O (by simp only [R2Words.oP]; omega_using []) (by simp only [R2Words.oP]; omega_using [f0, e0])),
    by rw [n0]; exact Mt, ?_, ?_, ?_⟩
  · rw [O.w32 (.inl (by simp only [invOff, R2Words.oP]; omega_using [])) (by decide)]; exact L.inv
  · rw [V]; exact Nat.mod_lt _ (by have := L.mod.odd; omega_using [this])
  · rw [V, Nat.mod_mod, ← Nat.pow_add]
    congr 2
    simp only [nw]
    omega_using []

theorem pcFinish_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (h : PcIn base bytes len args s) (top : (s.gpr .esp).toNat + 28 ≤ 2 ^ 32) :
    WP isa PrecomputeFn.finish s fun t => t.gpr .eax = 1 ∧
      val32 t.mem (byteAddr (args 0)) 0 (nw len) = val32 s.mem base (numAt len 0) (nw len) ∧
      val32 t.mem (byteAddr (args 0)) (wb len) (nw len) = val32 s.mem base (numAt len 4) (nw len) ∧
      Frame [⟨byteAddr (args 0), 2 * wb len⟩] s.mem t.mem ∧ Keeps [.eax, .ecx, .ebp, .esi] s t := by
  have nw' := h.scratch.nowrap
  obtain wbe := wb_eq len
  obtain wbl := wb_le h.upper
  obtain hfit : ∀ j ≤ 7, numAt len j + wb len ≤ bytes := fun j hj => (h.fits hj).1
  unfold PrecomputeFn.finish
  refine WP.seq (WP.mono (copyOut_ok h (j := 0) (by decide) false) fun u₇ ⟨V₇, O₇, K₇⟩ => ?_)
  simp only [Bool.false_eq_true, ite_false] at V₇ O₇
  obtain ⟨P₇, F₇⟩ := h.keepOut K₇ (by decide) (by decide) top O₇ (by omega_using [])
  obtain pA : Region.Disjoint ⟨off (byteAddr (args 0)) 0, wb len⟩ ⟨base, bytes⟩ :=
    h.outApart.sub_left (by
      have := sub_off (base := byteAddr (args 0)) (d := 0) (n := wb len) (e := 0) (k := 2 * wb len) (Nat.le_refl _)
        (by omega_using [])
      simpa only [off, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using this)
  obtain V₄₇ : val32 u₇.mem base (numAt len 4) (nw len) = val32 s.mem base (numAt len 4) (nw len) := by
    rw [← read_eq_val32, ← read_eq_val32]
    refine congrArg BitVec.toNat (F₇.read (r := ⟨off base (numAt len 4), 4 * nw len⟩) (Region.contains_self _ _)
      (fun r hr => ?_) (by omega))
    rw [List.mem_singleton.mp hr]
    exact (pA.sub_right (Offset.sub base (d := numAt len 4) (n := 4 * nw len) (e := 0) (k := bytes)
      (Nat.zero_le _) (by have := hfit 4 (by decide); omega_using [wbe, this]) |> fun h => by
        simpa only [off, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h)).symm
  refine WP.seq (WP.mono (copyOut_ok P₇ (j := 4) (by decide) true) fun u₈ ⟨V₈, O₈, K₈⟩ => ?_)
  simp only [ite_true, V₄₇] at V₈ O₈
  obtain sp₇ : u₇.gpr .esp = s.gpr .esp := K₇.1 _ (by decide)
  obtain ⟨-, F₈⟩ := P₇.keepOut K₈ (by decide) (by decide) (by rw [sp₇]; exact top) O₈ (by omega_using [])
  obtain pre : ∀ {o n : Nat}, o + n ≤ 2 * wb len →
      Region.Sub ⟨off (byteAddr (args 0)) o, n⟩ ⟨byteAddr (args 0), 2 * wb len⟩ := fun {o n} hon => by
    have := sub_off (base := byteAddr (args 0)) (d := o) (n := n) (e := 0) (k := 2 * wb len) (Nat.zero_le _)
      (by omega_using [hon])
    simpa only [off, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using this
  refine wp_movS rfl fun t et _ => WP.block_nil ⟨by rw [et.gpr], ?_, ?_, ?_, ?_⟩
  · rw [et.mem, O₈.val32 (.inl (by omega_using [wbe])) (by omega), V₇]
  · rw [et.mem]; exact V₈
  · rw [et.mem]
    exact (F₇.sub fun r hr => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr]; exact pre (by omega_using [])⟩).trans
      (F₈.sub fun r hr => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr]; exact pre (by omega_using [])⟩)
  · exact ((K₇.trans K₈).trans (et.keeps.mono (by decide)))

/-- `compute` runs to its end from a valid modulus. -/
theorem pcCompute_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (h : PcIn base bytes len args s) (R : CallRoom (s.gpr .esp) base bytes) (top : (s.gpr .esp).toNat + 28 ≤ 2 ^ 32)
    (valid : Spec.Rsa.modulusValid (Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 2)) len)) len = true) :
    WP isa PrecomputeFn.compute s fun _ => True := by
  obtain f5 : numAt len 5 + (3 * wb len + 56) ≤ bytes := (h.fits (j := 0) (by decide)).2
  obtain f4 := (h.fits (j := 4) (by decide)).1
  unfold PrecomputeFn.compute
  refine WP.seq (WP.mono (pcStart_ok h valid) fun u₅ S => ?_)
  obtain sp₅ : u₅.gpr .esp = s.gpr .esp := S.keep.1 _ (by decide)
  refine WP.seq (WP.mono (squares_ok S.pi (by rw [sp₅]; exact R) (by rw [sp₅]; exact top) S.mod S.inv S.lt S.val)
    fun u₆ ⟨_, F₆, K₆⟩ => ?_)
  rw [sp₅] at F₆
  obtain F₆s : Frame [⟨base, bytes⟩, below (s.gpr .esp) 96] u₅.mem u₆.mem := F₆.sub fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self .., Offset.sub_base base (by omega_using [f4])⟩
    · exact ⟨_, List.mem_cons_self .., Offset.sub_base base (by omega_using [f5])⟩
    · exact ⟨_, by simp, fun _ h => h⟩
  obtain P₆ := S.pi.keepF K₆ (by decide) (by decide) (by rw [sp₅]; exact R) (by rw [sp₅]; exact top)
    (by rw [sp₅]; exact F₆s)
  exact WP.mono (pcFinish_ok P₆ (by rw [(K₆.1 _ (by decide)).trans sp₅]; exact top)) fun _ _ => trivial

theorem precomputeValid_ok {s : State} {base : Addr} {bytes len : Nat} {args : Nat → BitVec 32}
    (h : PrecomputeInputs base bytes len args s)
    (valid : Spec.Rsa.modulusValid (Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 2)) len)) len = true) :
    WP isa PrecomputeFn.valid s fun t => PrecomputePost base bytes len args (s.gpr .esp) s.mem t ∧
      Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s t := by
  have dims := h.dimensions
  have nw' := h.scratch.nowrap
  obtain wbe := wb_eq len
  have R := h.room
  have top := h.top
  set M := Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (args 2)) len) with hMdef
  set W := Spec.Rsa.modulusWords len with hW
  obtain e0 : numAt len 0 = 256 := by simp [numAt, numOff]
  obtain n0 : numOff = numAt len 0 := by simp [numAt]
  obtain e4 : numAt len 4 = 256 + 4 * wb len := by simp only [numAt, numOff] <;> omega
  let Regs : List Region := [⟨off base 16, bytes - 16⟩, ⟨byteAddr (args 0), 16 * W⟩, below (s.gpr .esp) 96,
    ⟨addr (s.gpr .esp) 8, 4⟩]
  unfold PrecomputeFn.valid
  -- `n_len` into argument 1.
  refine WP.seq (WP.mono (pcSetWidth_ok h) fun u₀ ⟨P₀, F₀, K₀⟩ => ?_)
  obtain sp₀ : u₀.gpr .esp = s.gpr .esp := K₀.1 _ (by decide)
  obtain hfit : ∀ j ≤ 7, numAt len j + wb len ≤ bytes := fun j hj => (P₀.fits hj).1
  obtain f5 : numAt len 5 + (3 * wb len + 56) ≤ bytes := (P₀.fits (j := 0) (by decide)).2
  obtain G₀ : Frame Regs s.mem u₀.mem := F₀.mono fun r hr => by
    rw [List.mem_singleton.mp hr]; simp [Regs]
  obtain N₀ : Spec.Rsa.bytesAt u₀.mem (byteAddr (args 2)) len = Spec.Rsa.bytesAt s.mem (byteAddr (args 2)) len := by
    refine pcBytesAt_frame F₀ (fun r hr => ?_) (by omega_using [dims])
    rw [List.mem_singleton.mp hr]
    have := h.nArg
    simpa only [stackAddress] using this
  obtain a2 : pcArgs len args 2 = args 2 := by simp [pcArgs]
  obtain a0 : pcArgs len args 0 = args 0 := by simp [pcArgs]
  -- `2^(65 W) mod M`, the squares and the copies.
  unfold PrecomputeFn.compute
  refine WP.seq (WP.mono (pcStart_ok P₀ (by rw [a2, N₀]; exact valid)) fun u₅ S => ?_)
  rw [a2, N₀] at S
  obtain sp₅ : u₅.gpr .esp = s.gpr .esp := (S.keep.1 _ (by decide)).trans sp₀
  refine WP.seq (WP.mono (squares_ok S.pi (by rw [sp₅]; exact R) (by rw [sp₅]; exact top) S.mod S.inv S.lt S.val)
    fun u₆ ⟨V₆, F₆, K₆⟩ => ?_)
  rw [sp₅] at F₆
  obtain F₆s : Frame [⟨base, bytes⟩, below (s.gpr .esp) 96] u₅.mem u₆.mem := F₆.sub fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self .., Offset.sub_base base (by have := hfit 4 (by decide); omega_using [this])⟩
    · exact ⟨_, List.mem_cons_self .., Offset.sub_base base (by omega_using [f5])⟩
    · exact ⟨_, by simp, fun _ h => h⟩
  obtain P₆ := S.pi.keepF K₆ (by decide) (by decide) (by rw [sp₅]; exact R) (by rw [sp₅]; exact top)
    (by rw [sp₅]; exact F₆s)
  obtain M₆ : val32 u₆.mem base (numAt len 0) (nw len) = M := by
    rw [mulFrame_val32 R nw' F₆ (.inl (by rw [e0, e4]; omega_using [wbe])) (by simp only [numAt, numOff]; omega_using [wbe])
      (by have := hfit 0 (by decide); omega_using [wbe, this]) (hfit 4 (by decide)) f5, ← n0, S.mod]
  obtain sp₆ : u₆.gpr .esp = s.gpr .esp := (K₆.1 _ (by decide)).trans sp₅
  refine WP.mono (pcFinish_ok P₆ (by rw [sp₆]; exact top)) fun t ⟨eax, V₀, V₄, F₈, K₈⟩ => ⟨⟨?_, ?_⟩, ?_⟩
  · rw [VG.Proof.Bignum.publicPrecompute_some (bytesAt_length _ _ _) valid]
    refine ⟨eax, ?_⟩
    rw [a0] at V₀ V₄
    refine VG.Proof.Bignum.wordsAt_two_reads ?_ ?_
    · rw [show 8 * Spec.Rsa.modulusWords len = 4 * nw len by simp only [nw]; omega_using [],
        show byteAddr (args 0) = off (byteAddr (args 0)) 0 by simp [off], read_eq_val32, V₀, M₆]
    · rw [show 8 * Spec.Rsa.modulusWords len = 4 * nw len by simp only [nw]; omega_using [], read_eq_val32]
      rw [wbe] at V₄
      rw [V₄, V₆]
      rfl
  · have H₆ : Frame Regs u₅.mem u₆.mem := F₆.sub fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨_, List.mem_cons_self .., sub_off (by rw [e4]; omega_using []) (by have := hfit 4 (by decide); omega_using [this])⟩
      · exact ⟨_, List.mem_cons_self .., sub_off (by simp only [numAt, numOff]; omega_using []) (by omega_using [f5])⟩
      · exact ⟨_, by simp [Regs], fun _ h => h⟩
    obtain H₈ : Frame Regs u₆.mem t.mem := F₈.sub fun r hr => by
      rw [List.mem_singleton.mp hr, a0]
      exact ⟨⟨byteAddr (args 0), 16 * W⟩, by simp [Regs], by
        rw [show 2 * wb len = 16 * W by simp only [wb]; omega_using []]; exact fun _ h => h⟩
    exact ((G₀.trans (S.frame.mono fun r hr => by rw [List.mem_singleton.mp hr]; simp [Regs])).trans H₆).trans H₈
  · exact (((K₀.mono (by decide)).trans S.keep).trans (K₆.mono (by decide))).trans (K₈.mono (by decide))

end VG.Proof.Bignum.X86.PublicContext
