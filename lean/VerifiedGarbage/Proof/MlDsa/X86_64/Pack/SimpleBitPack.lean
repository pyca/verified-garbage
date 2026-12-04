module

import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
public import VerifiedGarbage.Proof.MlDsa.Pack.Bits
public import VerifiedGarbage.Proof.MlDsa.Pack.Mem
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.MlKem.Bits
import VerifiedGarbage.Proof.MlKem.Encode
public import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Stream
public import VerifiedGarbage.Proof.MlKem.X86_64.Bytes
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.MlKem.X86_64.DecodeDecompress
import VerifiedGarbage.Proof.MlDsa.Pack.Stream
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.MlKem.X86_64.CompressEncode
import VerifiedGarbage.Proof.Mont.Read
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLanes
import VerifiedGarbage.Proof.MlKem.X86_64.VLay
import VerifiedGarbage.Proof.Framework.X86_64.StraightY
meta import VerifiedGarbage.Proof.MlDsa.Pack.Bits
meta import VerifiedGarbage.Proof.MlDsa.Pack.Mem
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.MlKem.Bits
meta import VerifiedGarbage.Proof.MlKem.Encode
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Stream
meta import VerifiedGarbage.Proof.MlKem.X86_64.Bytes
meta import VerifiedGarbage.Proof.MlKem.X86_64.Wp
meta import VerifiedGarbage.Proof.MlKem.X86_64.DecodeDecompress
meta import VerifiedGarbage.Proof.MlDsa.Pack.Stream
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.MlKem.X86_64.CompressEncode
meta import VerifiedGarbage.Proof.Mont.Read
public import VerifiedGarbage.Proof.MlDsa.Contract
public import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Encode
public import VerifiedGarbage.Proof.MlKem.X86_64.Contracts
meta import VerifiedGarbage.Proof.MlDsa.Contract
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Pack.Encode
meta import VerifiedGarbage.Proof.MlKem.X86_64.Contracts

/-! ### `MlDsa.X86_64.Pack.Contracts`, which this module and modules that import it used -/

section

/-!
# ML-DSA on x86-64: the contracts of the encodings, for the proofs

For each function of this group, a contract with the facts of its shared
contract (`Proof/MlDsa/Contract.lean`) spelled out for x86-64: the arguments in
their registers, the permitted regions, their disjointness, and the
postcondition. The proofs are written against these, and `Verified.of_correct`
moves them to the shared contracts, which imply them. Also: `sel_ok`, the
branch of `sel` on a 32-bit argument.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Pack

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Pack
open VG.Spec.MlDsa
open VG.Proof.MlKem.X86_64 (retR pR dArg sub_beq_zero32)

/-- `vg_mldsa_simple_bit_pack(f = rdi, b = esi, out = rdx, len = rcx)`. -/
def simpleBitPackK : Contract isa where
  pre s :=
    s.rd = [pR (s.gpr .rdi)] ∧ s.wr = [⟨s.gpr .rdx, (s.gpr .rcx).toNat⟩] ∧
    (pR (s.gpr .rdi)).Disjoint ⟨s.gpr .rdx, (s.gpr .rcx).toNat⟩ ∧ (retR s).Disjoint (pR (s.gpr .rdi)) ∧
    (retR s).Disjoint ⟨s.gpr .rdx, (s.gpr .rcx).toNat⟩ ∧ dArg s .rsi ∈ simpleBitPackBounds ∧
    (s.gpr .rcx).toNat = 32 * bitlen (dArg s .rsi) ∧ ∀ i < n, (coeffAt s.mem (s.gpr .rdi) i).toNat ≤ dArg s .rsi
  post s s' := Spec.Sha3.bytesAt s'.mem (s.gpr .rdx) (s.gpr .rcx).toNat =
    simpleBitPack (natPolyAt s.mem (s.gpr .rdi)) (dArg s .rsi)
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧
    s₁.gpr .rsp = s₂.gpr .rsp ∧ (s₁.gpr .rsi).setWidth 32 = (s₂.gpr .rsi).setWidth 32

/-- `vg_mldsa_bit_pack(f = rdi, a = esi, b = edx, out = rcx, len = r8)`. -/
def bitPackK : Contract isa where
  pre s :=
    s.rd = [pR (s.gpr .rdi)] ∧ s.wr = [⟨s.gpr .rcx, (s.gpr .r8).toNat⟩] ∧
    (pR (s.gpr .rdi)).Disjoint ⟨s.gpr .rcx, (s.gpr .r8).toNat⟩ ∧ (retR s).Disjoint (pR (s.gpr .rdi)) ∧
    (retR s).Disjoint ⟨s.gpr .rcx, (s.gpr .r8).toNat⟩ ∧ (dArg s .rsi, dArg s .rdx) ∈ bitPackParams ∧
    (s.gpr .r8).toNat = 32 * bitlen (dArg s .rsi + dArg s .rdx) ∧ Reduced s.mem (s.gpr .rdi) ∧
    ∀ i < n, -(dArg s .rsi : Int) ≤ modPm (coeffAt s.mem (s.gpr .rdi) i).toNat q ∧
      modPm (coeffAt s.mem (s.gpr .rdi) i).toNat q ≤ dArg s .rdx
  post s s' := Spec.Sha3.bytesAt s'.mem (s.gpr .rcx) (s.gpr .r8).toNat =
    bitPack ((polyAt s.mem (s.gpr .rdi)).map fun c => modPm c.val q) (dArg s .rsi) (dArg s .rdx)
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧
    s₁.gpr .rsp = s₂.gpr .rsp ∧ (s₁.gpr .rsi).setWidth 32 = (s₂.gpr .rsi).setWidth 32 ∧
    (s₁.gpr .rdx).setWidth 32 = (s₂.gpr .rdx).setWidth 32

/-- `vg_mldsa_bit_unpack(v = rdi, len = rsi, a = edx, b = ecx, f = r8)`. -/
def bitUnpackK : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rdi, (s.gpr .rsi).toNat⟩] ∧ s.wr = [pR (s.gpr .r8)] ∧
    Region.Disjoint ⟨s.gpr .rdi, (s.gpr .rsi).toNat⟩ (pR (s.gpr .r8)) ∧
    (retR s).Disjoint ⟨s.gpr .rdi, (s.gpr .rsi).toNat⟩ ∧ (retR s).Disjoint (pR (s.gpr .r8)) ∧
    (dArg s .rdx, dArg s .rcx) ∈ bitPackParams ∧ (s.gpr .rsi).toNat = 32 * bitlen (dArg s .rdx + dArg s .rcx)
  post s s' := PolyIs s'.mem (s.gpr .r8)
    (toRq (bitUnpack (Spec.Sha3.bytesAt s.mem (s.gpr .rdi) (s.gpr .rsi).toNat) (dArg s .rdx) (dArg s .rcx)))
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧
    s₁.gpr .rsp = s₂.gpr .rsp ∧ (s₁.gpr .rdx).setWidth 32 = (s₂.gpr .rdx).setWidth 32 ∧
    (s₁.gpr .rcx).setWidth 32 = (s₂.gpr .rcx).setWidth 32

/-- `vg_mldsa_unpack_t1(v = rdi, f = rsi)`. -/
def unpackT1K : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rdi, 320⟩] ∧ s.wr = [pR (s.gpr .rsi)] ∧
    Region.Disjoint ⟨s.gpr .rdi, 320⟩ (pR (s.gpr .rsi)) ∧ (retR s).Disjoint ⟨s.gpr .rdi, 320⟩ ∧
    (retR s).Disjoint (pR (s.gpr .rsi))
  post s s' := PolyIs s'.mem (s.gpr .rsi)
    ((simpleBitUnpack (Spec.Sha3.bytesAt s.mem (s.gpr .rdi) 320) t1Max).map fun c => ofInt (c * 2 ^ d : Nat))
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rsp = s₂.gpr .rsp

/-! ## Branching on a width -/

theorem cmp_ok (r : Reg) (k : BitVec 32) (s : State) :
    WP isa (.block [.alu32 .cmp r (.imm k)]) s fun s' =>
      s'.zf = some (BitVec.setWidth 32 (s.gpr r) - k == 0) ∧ s'.gpr = s.gpr ∧ s'.mem = s.mem ∧
        s'.rd = s.rd ∧ s'.wr = s.wr := by
  xrun

/-- The same registers, memory and permissions. -/
def Same (s s' : State) : Prop := s'.gpr = s.gpr ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr

theorem sel_ok (r : Reg) (v : Nat) (p e : Prog isa) (s : State) {Q : State → Prop}
    (hp : ∀ s', Same s s' → (s.gpr r).setWidth 32 = BitVec.ofNat 32 v → WP isa p s' Q)
    (he : ∀ s', Same s s' → (s.gpr r).setWidth 32 ≠ BitVec.ofNat 32 v → WP isa e s' Q) :
    WP isa (sel r v p e) s Q := by
  unfold sel
  refine WP.seq (WP.mono (cmp_ok r _ s) fun s' ⟨z, hg, hm, hrd, hwr⟩ => ?_)
  refine WP.ite (M := isa) _ (show isa.eval .e s' = _ from z) (fun h => ?_) (fun h => ?_)
  · rw [sub_beq_zero32, decide_eq_true_eq] at h
    exact hp s' ⟨hg, hm, hrd, hwr⟩ h
  · rw [sub_beq_zero32, decide_eq_false_iff_not] at h
    exact he s' ⟨hg, hm, hrd, hwr⟩ h

theorem lo_ne {s : State} {r : Reg} {v : Nat} (h : (s.gpr r).setWidth 32 ≠ BitVec.ofNat 32 v) :
    dArg s r ≠ v := fun e => h (by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, ← e]; exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm)

theorem lo_of_eq {s : State} {r : Reg} {v : Nat} (h : (s.gpr r).setWidth 32 = BitVec.ofNat 32 v) :
    dArg s r = v % 2 ^ 32 := by
  unfold dArg; rw [h, BitVec.toNat_ofNat]

end VG.Proof.MlDsa.X86_64.Pack

end

end

/-! ### `MlDsa.X86_64.Pack.Loop`, which this module and modules that import it used -/

section

/-! ### `MlDsa.X86_64.Pack.Stream`, which this module and modules that import it used -/

section

/-!
# ML-DSA on x86-64: streaming fields through `r10`

The group bodies of `Impl/MlDsa/X86_64/Pack/Stream.lean`, for any width `d`,
group of `c` fields and `nb` bytes, and any code `ld` that loads a field's
value (`LdOk`) or `fin` that stores a coefficient from it (`FinOk`):

* `packBody_ok`: the `nb` bytes stored are those of the number `G` whose
  base-`2ᵈ` digits are the values of the group's coefficients;
* `unpackBody_ok`: the word stored for field `j` is `fin`'s of digit `j` of
  the number whose bytes are the group's.

In packing, the accumulator is a slice of the number throughout
(`Pack/Stream.lean`); in unpacking, the load of a field is the slice of the
number at its bytes (`read_slice`), which holds the field (`ldOff_fit`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Pack

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Pack
open VG.Proof.MlKem.X86_64 (Keep Keep.refl Keep.trans Keep.mono Keep.gpr WP.keep Written Written.nil
  Written.snoc Written.congr Written.frame rotr_toNat shr_toNat b8_eq64 ifp ifn sx_ofNat r10zero_ok)
open VG.Proof.MlKem (digits ofNat8_eq)
open VG.Proof.MlDsa.Pack

theorem ea_at' (s : State) (b : Reg) (d : Nat) : s.ea (at_ b d) = s.gpr b + BitVec.ofNat 64 d := by
  simp only [State.ea, at_]
  congr 1

/-- `r10 ← r10 + rax · 2^sh`. -/
theorem shiftAdd_ok {sh : Nat} (hsh : sh < 64) (s : State) (hx : (s.gpr .rax).toNat < 2 ^ (64 - sh))
    (hs : (s.gpr .r10).toNat + (s.gpr .rax).toNat * 2 ^ sh < 2 ^ 64) :
    WP isa (.block (shiftAdd sh)) s fun s' =>
      ((s'.gpr .r10).toNat = (s.gpr .r10).toNat + (s.gpr .rax).toNat * 2 ^ sh ∧ s'.mem = s.mem) ∧
        Keep [.rax, .r10] s s' := by
  by_cases h : sh = 0
  · subst h
    refine WP.keep _ ?_ (Proof.MlKem.X86_64.writesOnly_of (by decide))
    simp only [shiftAdd, ite_true, List.nil_append]
    xrun
    rw [BitVec.toNat_add]
    simp only [Nat.pow_zero, Nat.mul_one] at hs ⊢
    exact Nat.mod_eq_of_lt hs
  · refine WP.keep _ ?_ (by simp only [shiftAdd, h, ite_false]; rfl)
    simp only [shiftAdd, h, ite_false, List.singleton_append]
    xrun [show 1 ≤ 64 - sh by omega_arith, show 64 - sh ≤ 63 by omega_arith]
    rw [BitVec.toNat_add, rotr_toNat _ (by omega_arith) hx, show 64 - (64 - sh) = sh by omega_arith, Nat.mod_eq_of_lt hs]

/-! ## Packing -/

theorem packByte_ok (t : Nat) (s : State) (hout : InRegions s.wr (s.gpr .r8 + BitVec.ofNat 64 t) 1) :
    WP isa (.block (packByte t)) s fun s' =>
      (s'.mem = s.mem.writeW (s.gpr .r8 + BitVec.ofNat 64 t) (BitVec.setWidth 8 (s.gpr .r10)) ∧
        s'.gpr .r10 = s.gpr .r10 >>> 8) ∧ Keep [.r10] s s' := by
  refine WP.keep _ ?_ (by rfl)
  unfold packByte
  xrun [ea_at', hout]

/-- The bytes `k, …, k + nf - 1` of the output from the accumulator `X`,
whose byte `u` is byte `k + u` of the output. -/
theorem flush_ok {k nf : Nat} {m₀ : Mem} {o : Addr} {V8 : Nat → Byte} (X : Nat)
    (hX : ∀ u < nf, BitVec.ofNat 8 (X / 2 ^ (8 * u)) = V8 (k + u)) (hk : k + nf < 2 ^ 64) (s : State)
    (h8 : s.gpr .r8 = o) (hout : ∀ u < nf, InRegions s.wr (o + BitVec.ofNat 64 (k + u)) 1)
    (hw : Written m₀ s.mem o k V8) (hr : (s.gpr .r10).toNat = X) :
    WP isa (.block ((List.range nf).flatMap fun u => packByte (k + u))) s fun s' =>
      Written m₀ s'.mem o (k + nf) V8 ∧ (s'.gpr .r10).toNat = X / 2 ^ (8 * nf) ∧ Keep [.r10] s s' := by
  refine WP.mono (wp_range_flatMap (M := isa) (fun u s' => Keep [.r10] s s' ∧
    (s'.gpr .r10).toNat = X / 2 ^ (8 * u) ∧ Written m₀ s'.mem o (k + u) V8)
    (fun u s' hu ⟨hkp, hr', hw'⟩ => ?_) nf (Nat.le_refl _) s ⟨Keep.refl _ _, by simp [hr], hw⟩)
    fun s' ⟨hkp, hr', hw'⟩ => ⟨hw', hr', hkp⟩
  have h8' : s'.gpr .r8 = o := (hkp.gpr (by decide)).trans h8
  refine WP.mono (packByte_ok (k + u) s' (by rw [hkp.2.2, h8']; exact hout u hu))
    fun s'' ⟨⟨hm, h10⟩, hk'⟩ => ⟨(hkp.trans hk').mono (by decide), ?_, ?_⟩
  · rw [h10, shr_toNat, hr', Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_succ]
  · rw [hm, h8']
    refine (hw'.snoc (by omega_arith) _).congr fun t ht => ?_
    by_cases e : t = k + u
    · subst e; rw [ifp rfl, b8_eq64, hr', hX u hu]
    · rw [ifn e]

/-- `ld j` loads into `rax` the value `F` of the word at `rdi + 4j`, and
writes only `rax` and `r11`. -/
def LdOk (ld : Nat → List Instr) (F : BitVec 32 → Nat) : Prop :=
  ∀ j s, InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 (4 * j)) 4 →
    WP isa (.block (ld j)) s fun s' =>
      ((s'.gpr .rax).toNat = F (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (4 * j)) 32) ∧ s'.mem = s.mem) ∧
        Keep [.rax, .r11] s s'

/-- The bytes of `G`. -/
abbrev bytesOf (G : Nat) (t : Nat) : Byte := BitVec.ofNat 8 (G / 2 ^ (8 * t))

/-- Field `j`: its value, digit `j` of `G`, into `r10`, then the bytes it
completes. -/
theorem packCoef_ok {ld : Nat → List Instr} {F : BitVec 32 → Nat} (hld : LdOk ld F) {d j G : Nat}
    (hd : d ≤ 20) {m₀ : Mem} (s : State)
    (hin : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 (4 * j)) 4)
    (hv : F (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (4 * j)) 32) = G / 2 ^ (d * j) % 2 ^ d)
    (hout : ∀ t < d * (j + 1) / 8, InRegions s.wr (s.gpr .r8 + BitVec.ofNat 64 t) 1)
    (hw : Written m₀ s.mem (s.gpr .r8) (d * j / 8) (bytesOf G))
    (hr : (s.gpr .r10).toNat = G % 2 ^ (d * j) / 2 ^ (8 * (d * j / 8))) (hj : d * (j + 1) < 2 ^ 32) :
    WP isa (.block (packCoef ld d j)) s fun s' =>
      Written m₀ s'.mem (s.gpr .r8) (d * (j + 1) / 8) (bytesOf G) ∧
        (s'.gpr .r10).toNat = G % 2 ^ (d * (j + 1)) / 2 ^ (8 * (d * (j + 1) / 8)) ∧
        Keep [.rax, .r10, .r11] s s' := by
  unfold packCoef
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (hld j s hin) fun s₁ ⟨⟨ax₁, m₁⟩, k₁⟩ => ?_
  have hx : (s₁.gpr .rax).toNat < 2 ^ d := by rw [ax₁, hv]; exact Nat.mod_lt _ (Nat.two_pow_pos d)
  have hr₁ : (s₁.gpr .r10).toNat = G % 2 ^ (d * j) / 2 ^ (8 * (d * j / 8)) := by rw [k₁.gpr (by decide), hr]
  have hacc := pack_acc_lt G d j
  have hpd : 2 ^ d ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) hd
  have hp8 : 2 ^ (d * j % 8) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega_arith)
  refine WP.mono (shiftAdd_ok (sh := d * j % 8) (by omega_arith) s₁
    (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega_arith))) (by
      rw [hr₁]
      have := Nat.mul_lt_mul_of_lt_of_le hx (Nat.le_refl (2 ^ (d * j % 8))) (Nat.two_pow_pos _)
      have : 2 ^ d * 2 ^ (d * j % 8) ≤ 2 ^ 20 * 2 ^ 7 := Nat.mul_le_mul hpd hp8
      omega_arith))
    fun s₂ ⟨⟨r₂, m₂⟩, k₂⟩ => ?_
  have hjs : d * (j + 1) = d * j + d := Nat.mul_succ d j
  have hX : (s₂.gpr .r10).toNat = G % 2 ^ (d * (j + 1)) / 2 ^ (8 * (d * j / 8)) := by
    rw [r₂, hr₁, ax₁, hv, pack_add]
  have h8 : s₂.gpr .r8 = s.gpr .r8 := by rw [k₂.gpr (by decide), k₁.gpr (by decide)]
  refine WP.mono (flush_ok (k := d * j / 8) (nf := d * (j + 1) / 8 - d * j / 8) (m₀ := m₀) (o := s.gpr .r8)
    (V8 := bytesOf G) _ (fun u hu => ?_) (by omega_arith) s₂ h8 (fun u hu => ?_) (by rw [m₂, m₁]; exact hw) hX)
    fun s₃ ⟨hw₃, hr₃, k₃⟩ => ⟨?_, ?_, ((k₁.trans k₂).trans k₃).mono (by decide)⟩
  · refine ofNat8_eq ?_
    rw [show (256 : Nat) = 2 ^ 8 from rfl, pack_byte G _ _ _ (by
      have : d * j / 8 + u < d * (j + 1) / 8 := by omega_arith
      omega_arith)]
  · rw [k₂.2.2, k₁.2.2]; exact hout _ (by omega_arith)
  · rwa [show d * j / 8 + (d * (j + 1) / 8 - d * j / 8) = d * (j + 1) / 8 by
      have : d * j / 8 ≤ d * (j + 1) / 8 := Nat.div_le_div_right (by rw [Nat.mul_succ]; omega_arith)
      omega_arith] at hw₃
  · rw [hr₃, pack_shift, show d * j / 8 + (d * (j + 1) / 8 - d * j / 8) = d * (j + 1) / 8 by
      have : d * j / 8 ≤ d * (j + 1) / 8 := Nat.div_le_div_right (by rw [Nat.mul_succ]; omega_arith)
      omega_arith]

/-- A group: the `nb` bytes of the number whose base-`2ᵈ` digits are the
values of its `c` coefficients, stored at `r8`. -/
theorem packBody_ok {ld : Nat → List Instr} {F : BitVec 32 → Nat} (hld : LdOk ld F) {d c nb : Nat}
    (hd : d ≤ 20) (hdc : d * c = 8 * nb) (hc : c ≤ 8) (s : State)
    (hin : ∀ j < c, InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 (4 * j)) 4)
    (hout : ∀ t < nb, InRegions s.wr (s.gpr .r8 + BitVec.ofNat 64 t) 1)
    (hsep : ∀ j < c, Region.Disjoint ⟨s.gpr .rdi + BitVec.ofNat 64 (4 * j), 4⟩ ⟨s.gpr .r8, nb⟩)
    (hF : ∀ j < c, F (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (4 * j)) 32) < 2 ^ d) :
    WP isa (.block (packBody ld d c nb)) s fun s' =>
      Written s.mem s'.mem (s.gpr .r8) nb (bytesOf (digits d ((List.range c).map fun j =>
          F (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (4 * j)) 32)))) ∧
        s'.gpr .rdi = s.gpr .rdi + BitVec.ofNat 64 (4 * c) ∧ s'.gpr .r8 = s.gpr .r8 + BitVec.ofNat 64 nb ∧
        s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) ∧
        Keep [.rax, .rcx, .rdi, .r8, .r10, .r11] s s' := by
  generalize hG : digits d ((List.range c).map fun j => F (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (4 * j)) 32)) = G
  have hdig : ∀ j < c, G / 2 ^ (d * j) % 2 ^ d = F (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (4 * j)) 32) :=
    fun j hj => by rw [← hG]; exact digits_range_get hF hj
  unfold packBody
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (r10zero_ok s) fun s₁ ⟨⟨z₁, m₁⟩, k₁⟩ => ?_
  have di₁ : s₁.gpr .rdi = s.gpr .rdi := k₁.gpr (by decide)
  have r8₁ : s₁.gpr .r8 = s.gpr .r8 := k₁.gpr (by decide)
  refine WP.mono (wp_range_flatMap (M := isa) (fun j s' => Keep [.rax, .r10, .r11] s₁ s' ∧
      Written s.mem s'.mem (s.gpr .r8) (d * j / 8) (bytesOf G) ∧
      (s'.gpr .r10).toNat = G % 2 ^ (d * j) / 2 ^ (8 * (d * j / 8)))
    (fun j s' hj ⟨hk, hw, hr⟩ => ?_) c (Nat.le_refl _) s₁
    ⟨Keep.refl _ _, by rw [m₁, Nat.mul_zero, Nat.zero_div]; exact Written.nil _ _ _,
      by rw [z₁, Nat.mul_zero, Nat.pow_zero, Nat.mod_one]; rfl⟩) fun s₂ ⟨k₂, hw₂, _⟩ => ?_
  · have di : s'.gpr .rdi = s.gpr .rdi := (hk.gpr (by decide)).trans di₁
    have r8 : s'.gpr .r8 = s.gpr .r8 := (hk.gpr (by decide)).trans r8₁
    have hj8 : d * (j + 1) / 8 ≤ nb := by
      have := Nat.mul_le_mul_left d (show j + 1 ≤ c by omega_arith); omega_arith
    have hj32 := Nat.mul_le_mul hd (show j + 1 ≤ 8 by omega_arith)
    refine WP.mono (packCoef_ok hld (G := G) (m₀ := s.mem) hd s' (by rw [hk.2.1, hk.2.2, k₁.2.1, k₁.2.2, di]; exact hin j hj)
      ?_ (fun t ht => by rw [hk.2.2, k₁.2.2, r8]; exact hout t (by omega_arith)) (by rw [r8]; exact hw) hr (by omega_arith))
      fun s'' ⟨hw', hr', hk'⟩ => ⟨(hk.trans hk').mono (by decide), by rw [← r8]; exact hw', hr'⟩
    -- The word is the one on entry: the bytes written are elsewhere.
    rw [di, hdig j hj]
    congr 1
    refine (hw.frame (R := ⟨s.gpr .r8, nb⟩) ?_).readW (Region.contains_self _ _) ?_ (by decide)
    · have := Nat.mul_le_mul_left d (Nat.le_of_lt hj)
      simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]; omega_arith
    · intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact hsep j hj
  · have hc8 : d * c / 8 = nb := by omega_arith
    have := Nat.mul_le_mul hd hc
    rw [hc8] at hw₂
    refine WP.mono (Proof.MlKem.X86_64.CE.tail_ok c nb (by omega_arith) (by omega_arith) s₂)
      fun s₃ ⟨⟨di₃, r8₃, cx₃, z₃, m₃⟩, k₃⟩ => ⟨by rw [m₃]; exact hw₂, ?_, ?_, ?_, ?_, ?_⟩
    · rw [di₃, k₂.gpr (by decide), di₁]
    · rw [r8₃, k₂.gpr (by decide), r8₁]
    · rw [cx₃, k₂.gpr (by decide), k₁.gpr (by decide)]
    · rw [z₃, k₂.gpr (by decide), k₁.gpr (by decide)]
    · exact ((k₁.trans k₂).trans k₃).mono (by decide)

/-! ## Unpacking -/

/-- `n` bytes at `a + o` that are bytes `o, …, o + n - 1` of `H`. -/
theorem read_slice (m : Mem) (a : Addr) (H : Nat) : ∀ (n o : Nat),
    (∀ u < n, (m (a + BitVec.ofNat 64 (o + u))).toNat = H / 2 ^ (8 * (o + u)) % 2 ^ 8) →
    (m.read (a + BitVec.ofNat 64 o) n).toNat = H / 2 ^ (8 * o) % 2 ^ (8 * n)
  | 0, o, _ => by simp only [Mem.read, Nat.mul_zero, Nat.pow_zero, Nat.mod_one]; rfl
  | n + 1, o, h => by
    have h0 : (m (a + BitVec.ofNat 64 o)).toNat = H / 2 ^ (8 * o) % 2 ^ 8 := by simpa using h 0 (by omega_using [])
    rw [Proof.Mont.read_toNat_succ, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
      read_slice m a H n (o + 1) (fun u hu => by rw [show o + 1 + u = o + (u + 1) by omega_using []]; exact h (u + 1) (by omega_using [hu])),
      show 8 * (n + 1) = 8 + 8 * n by omega_using [], mod_two_pow_add, Nat.div_div_eq_div_mul, ← Nat.pow_add,
      show 8 * o + 8 = 8 * (o + 1) by omega_using [], h0]

/-- `fin j` stores the coefficient `W x` of the field `x < 2ᵈ` in `rax` to
`rsi + 4j`, and writes only `rax` and `r11`. -/
def FinOk (fin : Nat → List Instr) (d : Nat) (W : Nat → BitVec 32) : Prop :=
  ∀ j s, InRegions s.wr (s.gpr .rsi + BitVec.ofNat 64 (4 * j)) 4 → (s.gpr .rax).toNat < 2 ^ d →
    WP isa (.block (fin j)) s fun s' =>
      s'.mem = s.mem.writeW (s.gpr .rsi + BitVec.ofNat 64 (4 * j)) (W (s.gpr .rax).toNat) ∧ Keep [.rax, .r11] s s'

/-- The load of a field: the `ldW nb` bytes at `rdi + o`, as a number. -/
theorem ldLoad_ok {d nb j : Nat} (s : State)
    (hin : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 (ldOff d nb j)) (ldW nb)) :
    WP isa (.block (if 4 ≤ nb then [.mov32 .rax (.mem (at_ .rdi (ldOff d nb j)))]
      else [.movzx16 .rax (at_ .rdi (ldOff d nb j))])) s fun s' =>
      ((s'.gpr .rax).toNat = (s.mem.read (s.gpr .rdi + BitVec.ofNat 64 (ldOff d nb j)) (ldW nb)).toNat ∧
        s'.mem = s.mem) ∧ Keep [.rax] s s' := by
  by_cases h : 4 ≤ nb
  · have hw : ldW nb = 4 := ifp h 4 2
    rw [hw] at hin ⊢
    simp only [h, ite_true]
    refine WP.keep _ ?_ (by rfl)
    xrun [ea_at', hin]
    have := (s.mem.read (s.gpr .rdi + BitVec.ofNat 64 (ldOff d nb j)) 4).isLt
    simp only [Mem.readW, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega_using [])]
  · have hw : ldW nb = 2 := ifn h 4 2
    rw [hw] at hin ⊢
    simp only [h, ite_false]
    refine WP.keep _ ?_ (by rfl)
    xrun [ea_at', hin, State.load16]
    have := (s.mem.read (s.gpr .rdi + BitVec.ofNat 64 (ldOff d nb j)) 2).isLt
    simp only [Mem.readW, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega_using [])]

/-- The field from the loaded bytes: shifted right by `sh` and masked to `d`
bits. -/
theorem ldMask_ok (d sh : Nat) (hd : d ≤ 20) (hsh : sh < 32) (s : State)
    (hx : (s.gpr .rax).toNat < 2 ^ 32) :
    WP isa (.block ((if sh = 0 then [] else [.shift32 .shr .rax sh]) ++
      ([.alu32 .and .rax (.imm (BitVec.ofNat 32 (2 ^ d - 1)))] : List Instr))) s fun s' =>
      ((s'.gpr .rax).toNat = (s.gpr .rax).toNat / 2 ^ sh % 2 ^ d ∧ s'.mem = s.mem) ∧ Keep [.rax] s s' := by
  have hp : 2 ^ d ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) hd
  by_cases h : sh = 0
  · subst h
    simp only [ite_true, List.nil_append]
    refine WP.keep _ ?_ (by rfl)
    xrun
    rw [Proof.MlKem.X86_64.toNat_setWidth64, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith),
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx, Nat.pow_zero, Nat.div_one]
  · simp only [h, ite_false, List.singleton_append]
    refine WP.keep _ ?_ (by rfl)
    xrun [show 1 ≤ sh by omega_arith, show sh ≤ 31 by omega_arith]
    rw [Proof.MlKem.X86_64.toNat_setWidth64, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith),
      Nat.and_two_pow_sub_one_eq_mod]
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx, Nat.shiftRight_eq_div_pow]

/-- The shift and width of the load of field `j` fit it: it starts at or
after the load, and ends within it. -/
theorem ldOff_fit {d nb j : Nat} (hd : d ≤ 20) (hnb : 2 ≤ nb) (hsm : nb < 4 → d ≤ 9) (hj : d * j + d ≤ 8 * nb) :
    8 * ldOff d nb j ≤ d * j ∧ d * j - 8 * ldOff d nb j + d ≤ 8 * ldW nb ∧ ldOff d nb j + ldW nb ≤ nb := by
  unfold ldOff ldW
  split <;> omega_arith

/-- Field `j`: its value, digit `j` of `H`, stored by `fin`. -/
theorem unpackCoef_ok {fin : Nat → List Instr} {d : Nat} {W : Nat → BitVec 32} (hfin : FinOk fin d W)
    (hd1 : 1 ≤ d) (hd : d ≤ 20) {nb H j : Nat} (hnb : 2 ≤ nb) (hsm : nb < 4 → d ≤ 9) (hj : d * j + d ≤ 8 * nb)
    (s : State) (hin : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 (ldOff d nb j)) (ldW nb))
    (hb : ∀ t < nb, (s.mem (s.gpr .rdi + BitVec.ofNat 64 t)).toNat = H / 2 ^ (8 * t) % 2 ^ 8)
    (hout : InRegions s.wr (s.gpr .rsi + BitVec.ofNat 64 (4 * j)) 4) :
    WP isa (.block (unpackCoef fin d nb j)) s fun s' =>
      s'.mem = s.mem.writeW (s.gpr .rsi + BitVec.ofNat 64 (4 * j)) (W (H / 2 ^ (d * j) % 2 ^ d)) ∧
        Keep [.rax, .r11] s s' := by
  obtain ⟨ho, hsh, hon⟩ := ldOff_fit hd hnb hsm hj
  have hw4 : ldW nb ≤ 4 := by unfold ldW; split <;> omega_using []
  unfold unpackCoef ldField
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (ldLoad_ok s hin) fun s₁ ⟨⟨ax₁, m₁⟩, k₁⟩ => ?_
  have hv : (s₁.gpr .rax).toNat = H / 2 ^ (8 * ldOff d nb j) % 2 ^ (8 * ldW nb) := by
    rw [ax₁, read_slice _ _ H _ _ fun u hu => hb _ (by omega_arith)]
  have hx : (s₁.gpr .rax).toNat < 2 ^ 32 := by
    rw [hv]
    exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega_arith))
  refine WP.mono (ldMask_ok d _ hd (by omega_arith) s₁ hx) fun s₂ ⟨⟨ax₂, m₂⟩, k₂⟩ => ?_
  have hf : (s₂.gpr .rax).toNat = H / 2 ^ (d * j) % 2 ^ d := by
    rw [ax₂, hv, VG.Proof.MlKem.mod_pow_div_mod _ hsh, Nat.div_div_eq_div_mul, ← Nat.pow_add,
      show 8 * ldOff d nb j + (d * j - 8 * ldOff d nb j) = d * j by omega_arith]
  have si : s₂.gpr .rsi = s.gpr .rsi := by rw [k₂.gpr (by decide), k₁.gpr (by decide)]
  refine WP.mono (hfin j s₂ (by rw [k₂.2.2, k₁.2.2, si]; exact hout) (by rw [hf]; exact Nat.mod_lt _ (Nat.two_pow_pos d)))
    fun s₃ ⟨m₃, k₃⟩ => ⟨by rw [m₃, si, hf, m₂, m₁], ((k₁.trans k₂).trans k₃).mono (by decide)⟩

/-- A group: the word stored for field `j` is `W` of digit `j` of the
number whose bytes are the group's `nb` bytes at `rdi`. -/
theorem unpackBody_ok {fin : Nat → List Instr} {d : Nat} {W : Nat → BitVec 32} (hfin : FinOk fin d W)
    {c nb : Nat} (hd1 : 1 ≤ d) (hd : d ≤ 20) (hdc : d * c = 8 * nb) (hc : c ≤ 8) (hnb : 2 ≤ nb)
    (hsm : nb < 4 → d ≤ 9) (s : State)
    (hin : ∀ t n, t + n ≤ nb → InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 t) n)
    (hout : ∀ j < c, InRegions s.wr (s.gpr .rsi + BitVec.ofNat 64 (4 * j)) 4)
    (hsep : ∀ t < nb, Region.Disjoint ⟨s.gpr .rdi + BitVec.ofNat 64 t, 1⟩ ⟨s.gpr .rsi, 4 * c⟩) :
    WP isa (.block (unpackBody fin d c nb)) s fun s' =>
      (∀ j < c, s'.mem.readW (s.gpr .rsi + BitVec.ofNat 64 (4 * j)) 32 =
        W (digits 8 ((List.range nb).map fun t => (s.mem (s.gpr .rdi + BitVec.ofNat 64 t)).toNat) /
          2 ^ (d * j) % 2 ^ d)) ∧
        Frame [⟨s.gpr .rsi, 4 * c⟩] s.mem s'.mem ∧
        s'.gpr .rdi = s.gpr .rdi + BitVec.ofNat 64 nb ∧ s'.gpr .rsi = s.gpr .rsi + BitVec.ofNat 64 (4 * c) ∧
        s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) ∧
        Keep [.rax, .rcx, .rsi, .rdi, .r10, .r11] s s' := by
  generalize hH : digits 8 ((List.range nb).map fun t => (s.mem (s.gpr .rdi + BitVec.ofNat 64 t)).toNat) = H
  have hbyte : ∀ t < nb, H / 2 ^ (8 * t) % 2 ^ 8 = (s.mem (s.gpr .rdi + BitVec.ofNat 64 t)).toNat :=
    fun t ht => by rw [← hH]; exact digits_range_get (fun t _ => BitVec.isLt _) ht
  have := Nat.mul_le_mul hd hc
  unfold unpackBody
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (fun j s' => Keep [.rax, .r11] s s' ∧
      Frame [⟨s.gpr .rsi, 4 * c⟩] s.mem s'.mem ∧
      (∀ j' < j, s'.mem.readW (s.gpr .rsi + BitVec.ofNat 64 (4 * j')) 32 = W (H / 2 ^ (d * j') % 2 ^ d)))
    (fun j s' hj ⟨hk, hf, hw⟩ => ?_) c (Nat.le_refl _) s
    ⟨Keep.refl _ _, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun s₂ ⟨k₂, hf₂, hw₂⟩ => ?_
  · have di : s'.gpr .rdi = s.gpr .rdi := hk.gpr (by decide)
    have si : s'.gpr .rsi = s.gpr .rsi := hk.gpr (by decide)
    have hj' : d * j + d ≤ 8 * nb := by
      have := Nat.mul_le_mul_left d (show j + 1 ≤ c by omega_arith); rw [Nat.mul_succ] at this; omega_arith
    obtain ⟨-, -, hon⟩ := ldOff_fit hd hnb hsm hj'
    refine WP.mono (unpackCoef_ok hfin hd1 hd (H := H) hnb hsm hj' s'
      (by rw [hk.2.1, hk.2.2, di]; exact hin _ _ hon)
      (fun t ht => by
        rw [di, hbyte t ht]
        refine congrArg BitVec.toNat (hf _ fun r hr => ?_)
        simp only [List.mem_singleton] at hr; subst hr
        exact hsep t ht _ (Region.contains_self _ _))
      (by rw [hk.2.2, si]; exact hout j hj))
      fun s'' ⟨m'', hk'⟩ => ⟨(hk.trans hk').mono (by decide), ?_, fun j' hj' => ?_⟩
    · rw [m'', si]
      exact hf.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_arith) (by omega_arith))
    · rw [m'', si]
      by_cases e : j' = j
      · subst e; rw [Mem.readW_writeW_self32]
      · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega_arith) (by omega_arith) (by omega_arith)) (by decide), hw j' (by omega_arith)]
  · refine WP.mono (Proof.MlKem.X86_64.DD.tail_ok c nb (by omega_arith) (by omega_arith) s₂)
      fun s₃ ⟨⟨di₃, si₃, cx₃, z₃, m₃⟩, k₃⟩ => ⟨fun j hj => ?_, by rw [m₃]; exact hf₂, ?_, ?_, ?_, ?_, ?_⟩
    · rw [m₃, hw₂ j hj, ← hH]
    · rw [di₃, k₂.gpr (by decide)]
    · rw [si₃, k₂.gpr (by decide)]
    · rw [cx₃, k₂.gpr (by decide)]
    · rw [z₃, k₂.gpr (by decide)]
    · exact (k₂.trans k₃).mono (by decide)

end VG.Proof.MlDsa.X86_64.Pack

end

end

/-!
# ML-DSA on x86-64: packing four values at a time

`packVec_ok`: a group of `packVec` is the number whose base-`2ᵈ` digits are
the eight values (`GroupOk`, which `packBody` meets too), for any `vld`
that loads four values (`VldOk`).
-/

section

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Pack

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Pack
open VG.Impl.MlKem.X86_64 (xb xmov)
open VG.Proof.MlKem.X86_64 (Keep WP.keep Written shr_toNat xmm_setXmm Written.append toNat_setWidth64
  add_ofNat_zero sx_ofNat)
open VG.Proof.MlKem (digits digits_cons digits_nil ofNat8_eq mod_pow_div_mod)

/-- `w = 8n` bits stored at `o`. -/
theorem written_writeW (m : Mem) (o : Addr) {w n : Nat} (hw : w = 8 * n) (X : BitVec w) :
    Written m (m.writeW o X) o n fun j => BitVec.ofNat 8 (X.toNat / 2 ^ (8 * j)) := by
  subst hw
  intro x
  simp only [Mem.writeW, Mem.write, Nat.mul_div_cancel_left n (show 0 < 8 by decide)]
  split
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (a := X.toNat) (by rw [Nat.mul_div_cancel_left n (by decide)]; exact X.isLt)]
  · rfl

/-- Only `xmm0` and `xmm1` changed of the SSE registers. -/
def Keep01 (s s' : State) : Prop := ∀ r, r ≠ .xmm0 → r ≠ .xmm1 → s'.xmm r = s.xmm r

theorem Keep01.refl (s : State) : Keep01 s s := fun _ _ _ => rfl
theorem Keep01.trans {s₁ s₂ s₃ : State} (h : Keep01 s₁ s₂) (h' : Keep01 s₂ s₃) : Keep01 s₁ s₃ :=
  fun r h0 h1 => (h' r h0 h1).trans (h r h0 h1)

/-- The low half of `x | x >> (32 - d)`, for a quadword of two values. -/
theorem pair_toNat {d : Nat} (hd : d ≤ 16) {x : BitVec 64} (h0 : x.toNat % 2 ^ 32 < 2 ^ d) (h1 : x.toNat / 2 ^ 32 < 2 ^ d) :
    (BitVec.setWidth 32 (x ||| x >>> (32 - d))).toNat = x.toNat % 2 ^ 32 + 2 ^ d * (x.toNat / 2 ^ 32) := by
  have e : 2 ^ 32 = 2 ^ (32 - d) * 2 ^ d := by rw [← Nat.pow_add]; congr 1; omega_arith
  have hp : 2 ^ d ≤ 2 ^ (32 - d) := Nat.pow_le_pow_right (by decide) (by omega_arith)
  have hs : x.toNat / 2 ^ (32 - d) = 2 ^ d * (x.toNat / 2 ^ 32) := by
    conv => lhs; rw [← Nat.mod_add_div x.toNat (2 ^ 32), show 2 ^ 32 * (x.toNat / 2 ^ 32) = 2 ^ (32 - d) * (2 ^ d * (x.toNat / 2 ^ 32)) by rw [← Nat.mul_assoc, ← e]]
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (by omega_arith), Nat.zero_add]
  have hl : 2 ^ d * (x.toNat / 2 ^ 32) < 2 ^ 32 := by
    refine Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h1 (Nat.two_pow_pos _)) ?_
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega_arith)
  rw [BitVec.toNat_setWidth, BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hs, Nat.or_mod_two_pow,
    Nat.mod_eq_of_lt hl, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt h0, Nat.add_comm]

theorem qword_pair {x : BitVec 128} {i : Nat} :
    (qword x i).toNat % 2 ^ 32 = (dword x (2 * i)).toNat ∧ (qword x i).toNat / 2 ^ 32 = (dword x (2 * i + 1)).toNat := by
  rw [Arith.dword_lo, Arith.dword_hi]
  constructor
  · rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  · rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, 
      Nat.mod_eq_of_lt (a := (qword x i).toNat / 2 ^ 32) (Nat.div_lt_of_lt_mul (by exact (qword x i).isLt))]

/-- The four doublewords of `xmm0` as one number. -/
def quad (d : Nat) (x : BitVec 128) : Nat :=
  (dword x 0).toNat + 2 ^ d * (dword x 1).toNat + 2 ^ (2 * d) * ((dword x 2).toNat + 2 ^ d * (dword x 3).toNat)

theorem add_mul_lt {A B m k : Nat} (hA : A < 2 ^ m) (hB : B < 2 ^ m) (hk : 2 * m ≤ k) : A + 2 ^ m * B < 2 ^ k := by
  have h := Nat.mul_le_mul_left (2 ^ m) (Nat.succ_le_of_lt hB)
  rw [Nat.mul_succ, ← Nat.pow_add, ← Nat.two_mul] at h
  exact Nat.lt_of_lt_of_le (by omega_arith) (Nat.le_trans h (Nat.pow_le_pow_right (by decide) hk))

theorem add_shl_mod {A B m : Nat} (hA : A < 2 ^ m) (hB : B < 2 ^ m) (hm : 2 * m ≤ 64) :
    (A + 2 ^ m * B % 2 ^ 64) % 2 ^ 64 = A + 2 ^ m * B := by
  have := add_mul_lt hA hB hm
  rw [Nat.add_mod_mod, Nat.mod_eq_of_lt this]

theorem qword_punpckhqdq0 (a b : BitVec 128) : qword (XBinOp.eval .punpckhqdq a b) 0 = qword a 1 := by
  simp only [XBinOp.eval]
  exact Arith.qword_app0 _ _

theorem packQuad_ok {d : Nat} (hd1 : 1 ≤ d) (hd : d ≤ 13) {r : Reg} (hr : r = .r10 ∨ r = .rax) (s : State)
    (h : ∀ j < 4, (dword (s.xmm .xmm0) j).toNat < 2 ^ d) :
    WP isa (.block (packQuad d r)) s fun s' =>
      ((s'.gpr r).toNat = quad d (s.xmm .xmm0) ∧ s'.mem = s.mem ∧ Keep01 s s') ∧ Keep [r, .r11] s s' := by
  refine WP.keep _ ?_ (by rcases hr with rfl | rfl <;> rfl)
  have hr11 : r ≠ .r11 := by rcases hr with rfl | rfl <;> decide
  unfold packQuad
  vrunm [eval_movdqa, hr11, hr11.symm, execShift, show 1 ≤ 2 * d by omega_arith, show 2 * d ≤ 63 by omega_arith]
  refine ⟨?_, fun r' h0 h1 => by
    simp only [xmm_setXmm, RegUpd.xmm_setReg, RegUpd.xmm_setFlags, h0, h1, ite_false]⟩
  have hp : ∀ i < 2, (BitVec.setWidth 64 (BitVec.setWidth 32 (qword (XBinOp.eval .por (s.xmm .xmm0)
      (XShiftOp.eval .psrlq (s.xmm .xmm0) (BitVec.ofNat 8 (32 - d)))) i))).toNat =
      (dword (s.xmm .xmm0) (2 * i)).toNat + 2 ^ d * (dword (s.xmm .xmm0) (2 * i + 1)).toNat := fun i hi => by
    have hn : (BitVec.ofNat 8 (32 - d)).toNat = 32 - d := by rw [BitVec.toNat_ofNat]; omega_arith
    obtain ⟨e0, e1⟩ := @qword_pair (s.xmm .xmm0) i
    rw [XBinOp.eval, StraightY.qword_or, StraightY.qword_psrlq _ (by rw [hn]; omega_arith) hi, hn, toNat_setWidth64,
      pair_toNat (by omega_arith) (by rw [e0]; exact h _ (by omega_arith)) (by rw [e1]; exact h _ (by omega_arith)), e0, e1]
  have hl : ∀ i < 2, (dword (s.xmm .xmm0) (2 * i)).toNat + 2 ^ d * (dword (s.xmm .xmm0) (2 * i + 1)).toNat < 2 ^ (2 * d) :=
    fun i hi => add_mul_lt (h _ (by omega_arith)) (h _ (by omega_arith)) (Nat.le_refl _)
  have h0 := hl 0 (by decide)
  have h1 := hl 1 (by decide)
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  change ((BitVec.setWidth 64 (BitVec.setWidth 32 (qword _ 0))).toNat +
    (BitVec.setWidth 64 (BitVec.setWidth 32 (qword _ 0))).toNat * _ % _) % _ = _
  rw [hp 0 (by decide), qword_punpckhqdq0, hp 1 (by decide), quad, Nat.mul_comm _ (2 ^ (2 * d))]
  generalize (dword (s.xmm .xmm0) (2 * 0)).toNat + _ = A at h0 ⊢
  generalize (dword (s.xmm .xmm0) (2 * 1)).toNat + _ = B at h1 ⊢
  exact add_shl_mod h0 h1 (by omega_arith)

theorem written_low (m : Mem) (o : Addr) (X : BitVec 64) {w n : Nat} (hw : w = 8 * n) :
    Written m (m.writeW o (BitVec.setWidth w X)) o n (bytesOf X.toNat) :=
  (written_writeW m o hw _).congr fun j hj => ofNat8_eq (by
    subst hw
    rw [BitVec.toNat_setWidth]
    exact mod_pow_div_mod (c := 8) _ (by omega_arith))

theorem written_two (m : Mem) (o : Addr) (X : BitVec 64) {w a v b : Nat} (hw : w = 8 * a) (hv : v = 8 * b) (hab : a + b ≤ 8) :
    Written m ((m.writeW o (BitVec.setWidth w X)).writeW (o + BitVec.ofNat 64 a) (BitVec.setWidth v (X >>> w))) o (a + b)
      (bytesOf X.toNat) :=
  ((written_low m o X hw).append (written_low _ _ (X >>> w) hv) (by omega_arith)).congr fun j hj => by
    split
    · rfl
    · refine congrArg (BitVec.ofNat 8) ?_
      rw [shr_toNat, Nat.div_div_eq_div_mul, ← Nat.pow_add, hw]
      congr 2; omega_arith

/-- The low `n` bytes of `r`. -/
theorem packStore_ok {r : Reg} (hr : r = .r10 ∨ r = .rax) {n : Nat} (hn : 2 ≤ n ∧ n ≤ 6) (t : Nat) (s : State)
    (hout : ∀ u k, t ≤ u → u + k ≤ t + n → InRegions s.wr (s.gpr .r8 + BitVec.ofNat 64 u) k) :
    WP isa (.block (packStore r t n)) s fun s' =>
      (Written s.mem s'.mem (s.gpr .r8 + BitVec.ofNat 64 t) n (bytesOf (s.gpr r).toNat) ∧ s'.xmm = s.xmm ∧ s'.ymmHi = s.ymmHi) ∧ Keep [r] s s' := by
  have e1 : ∀ k, s.gpr .r8 + BitVec.ofNat 64 (t + k) = s.gpr .r8 + BitVec.ofNat 64 t + BitVec.ofNat 64 k := fun k => by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  have r8 : Reg.r8 ≠ r := by rcases hr with rfl | rfl <;> decide
  obtain h | h | h | h | h : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega_arith
  all_goals
    subst h
    refine WP.keep _ ?_ (by rcases hr with rfl | rfl <;> rfl)
    unfold packStore
  · vrunm [ea_at', RegUpd.ymmHi_setReg, RegUpd.ymmHi_setFlags, execShift, State.store16, State.store8, r8, hout t 2 (by omega_arith) (by omega_arith)]
    exact written_low _ _ _ rfl
  · vrunm [ea_at', RegUpd.ymmHi_setReg, RegUpd.ymmHi_setFlags, execShift, State.store16, State.store8, r8, hout t 2 (by omega_arith) (by omega_arith), hout (t + 2) 1 (by omega_arith) (by omega_arith)]
    rw [e1]
    exact written_two _ _ _ (a := 2) (b := 1) rfl rfl (by decide)
  · vrunm [ea_at', RegUpd.ymmHi_setReg, RegUpd.ymmHi_setFlags, execShift, State.store16, State.store8, r8, hout t 4 (by omega_arith) (by omega_arith)]
    exact written_low _ _ _ rfl
  · vrunm [ea_at', RegUpd.ymmHi_setReg, RegUpd.ymmHi_setFlags, execShift, State.store16, State.store8, r8, hout t 4 (by omega_arith) (by omega_arith), hout (t + 4) 1 (by omega_arith) (by omega_arith)]
    rw [e1]
    exact written_two _ _ _ (a := 4) (b := 1) rfl rfl (by decide)
  · vrunm [ea_at', RegUpd.ymmHi_setReg, RegUpd.ymmHi_setFlags, execShift, State.store16, State.store8, r8, hout t 4 (by omega_arith) (by omega_arith), hout (t + 4) 2 (by omega_arith) (by omega_arith)]
    rw [e1]
    exact written_two _ _ _ (a := 4) (b := 2) rfl rfl (by decide)

theorem packJoin_ok {d : Nat} (hd : 2 ≤ d ∧ d ≤ 6 ∨ 10 ≤ d ∧ d ≤ 13) (s : State)
    (hx : (s.gpr .r10).toNat < 2 ^ (4 * d)) (hy : (s.gpr .rax).toNat < 2 ^ (4 * d))
    (hout : ∀ u k, u + k ≤ d → InRegions s.wr (s.gpr .r8 + BitVec.ofNat 64 u) k) :
    WP isa (.block (packJoin d)) s fun s' =>
      (Written s.mem s'.mem (s.gpr .r8) d (bytesOf ((s.gpr .r10).toNat + 2 ^ (4 * d) * (s.gpr .rax).toNat)) ∧
        s'.xmm = s.xmm ∧ s'.ymmHi = s.ymmHi) ∧ Keep [.rax, .r10, .r11] s s' := by
  have hp : 2 ^ (4 * d) * 2 ^ (64 - 4 * d) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega_arith
  generalize hX : (s.gpr .r10).toNat = X at hx ⊢
  generalize hY : (s.gpr .rax).toNat = Y at hy ⊢
  unfold packJoin
  rcases hd with hd | hd
  · rw [ite_eq_left (by omega_arith), WP.block_append_iff]
    refine WP.mono (Q := fun s' : State => ((s'.gpr .r10).toNat = X + 2 ^ (4 * d) * Y ∧ s'.mem = s.mem ∧ s'.xmm = s.xmm ∧ s'.ymmHi = s.ymmHi) ∧
      Keep [.rax, .r10] s s') (WP.keep _ ?_ (by rfl)) fun s₁ ⟨⟨h₁, m₁, x₁, y₁⟩, k₁⟩ => ?_
    · vrunm [RegUpd.ymmHi_setReg, RegUpd.ymmHi_setFlags, execShift, show 1 ≤ 4 * d by omega_arith, show 4 * d ≤ 63 by omega_arith]
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hX, hY, Nat.mul_comm, add_shl_mod hx hy (by omega_arith)]
    · have r8 : s₁.gpr .r8 = s.gpr .r8 := k₁.gpr (by decide)
      refine WP.mono (packStore_ok (.inl rfl) hd 0 s₁ fun u k _ h => by rw [k₁.2.2, r8]; exact hout u k (by omega_arith))
        fun s₂ ⟨⟨w₂, x₂, y₂⟩, k₂⟩ => ⟨⟨?_, x₂.trans x₁, y₂.trans y₁⟩, (k₁.trans k₂).mono (by decide)⟩
      rw [m₁, r8, h₁, add_ofNat_zero] at w₂
      exact w₂
  · have h08 : InRegions s.wr (s.gpr .r8) 8 := by
      have := hout 0 8 (by omega_arith)
      rwa [add_ofNat_zero] at this
    rw [ite_eq_right (by omega_arith), WP.block_append_iff]
    refine WP.mono (Q := fun s' : State => ((s'.gpr .rax).toNat = (X + 2 ^ (4 * d) * Y) / 2 ^ 64 ∧
      Written s.mem s'.mem (s.gpr .r8) 8 (bytesOf (X + 2 ^ (4 * d) * Y)) ∧ s'.xmm = s.xmm ∧ s'.ymmHi = s.ymmHi) ∧
      Keep [.rax, .r10, .r11] s s') (WP.keep _ ?_ (by rfl)) fun s₁ ⟨⟨h₁, m₁, x₁, y₁⟩, k₁⟩ => ?_
    · vrunm [ea_at', RegUpd.ymmHi_setReg, RegUpd.ymmHi_setFlags, execShift, show 1 ≤ 4 * d by omega_arith, show 4 * d ≤ 63 by omega_arith, h08,
        show 1 ≤ 64 - 4 * d by omega_arith, show 64 - 4 * d ≤ 63 by omega_arith]
      refine ⟨?_, (written_writeW _ _ (w := 64) (n := 8) rfl _).congr fun j hj => ofNat8_eq ?_⟩
      · rw [shr_toNat, hY, ← hp, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt hx, Nat.zero_add]
      · rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hX, hY, Nat.mul_comm, Nat.add_mod_mod]
        exact mod_pow_div_mod (c := 8) _ (by omega_arith)
    · have r8 : s₁.gpr .r8 = s.gpr .r8 := k₁.gpr (by decide)
      refine WP.mono (packStore_ok (.inr rfl) (n := d - 8) (by omega_arith) 8 s₁ fun u k _ h => by rw [k₁.2.2, r8]; exact hout u k (by omega_arith))
        fun s₂ ⟨⟨w₂, x₂, y₂⟩, k₂⟩ => ⟨⟨?_, x₂.trans x₁, y₂.trans y₁⟩, (k₁.trans k₂).mono (by decide)⟩
      rw [r8, h₁] at w₂
      have := m₁.append w₂ (by omega_using [hd])
      rw [show 8 + (d - 8) = d by omega_arith] at this
      refine this.congr fun j hj => ?_
      split
      · rfl
      · refine congrArg (BitVec.ofNat 8) ?_
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
        congr 2; omega_arith

theorem quad_lt {d : Nat} {x : BitVec 128} (h : ∀ j < 4, (dword x j).toNat < 2 ^ d) : quad d x < 2 ^ (4 * d) :=
  add_mul_lt (add_mul_lt (h 0 (by decide)) (h 1 (by decide)) (Nat.le_refl _))
    (add_mul_lt (h 2 (by decide)) (h 3 (by decide)) (Nat.le_refl _)) (by omega_arith)

theorem vtail_ok (nb : Nat) (hb : nb < 2 ^ 31) (s : State) :
    WP isa (.block [.alu .add .rdi (.imm 32), .alu .add .r8 (.imm (BitVec.ofNat 32 nb)), .alu .sub .rcx (.imm 1)]) s fun s' =>
      (s'.gpr .rdi = s.gpr .rdi + BitVec.ofNat 64 (4 * 8) ∧ s'.gpr .r8 = s.gpr .r8 + BitVec.ofNat 64 nb ∧
        s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) ∧ s'.mem = s.mem ∧ s'.xmm = s.xmm) ∧
      Keep [.rdi, .r8, .rcx] s s' := by
  refine WP.keep _ ?_ (by rfl)
  vrunm [show BitVec.signExtend 64 (32 : BitVec 32) = 32 by decide, sx_ofNat hb]
  rfl

/-- `vld k` loads into `xmm0` the values `F` of the four words at `rdi + 16k`. -/
def VldOk (vld : Nat → List Instr) (F : BitVec 32 → Nat) (I : State → Prop) : Prop :=
  ∀ k s, I s → InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 (16 * k)) 16 →
    WP isa (.block (vld k)) s fun s' =>
      ((∀ j < 4, (dword (s'.xmm .xmm0) j).toNat = F (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (4 * (4 * k + j))) 32)) ∧
        s'.mem = s.mem ∧ Keep01 s s') ∧ Keep [] s s'

/-- What the loop needs of the code of a group. -/
def GroupOk (body : List Instr) (F : BitVec 32 → Nat) (d c nb : Nat) (I : State → Prop) : Prop :=
  ∀ s, I s → (∀ u k, u + k ≤ 4 * c → InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 u) k) →
    (∀ u k, u + k ≤ nb → InRegions s.wr (s.gpr .r8 + BitVec.ofNat 64 u) k) →
    (∀ j < c, Region.Disjoint ⟨s.gpr .rdi + BitVec.ofNat 64 (4 * j), 4⟩ ⟨s.gpr .r8, nb⟩) →
    (∀ j < c, F (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (4 * j)) 32) < 2 ^ d) →
    WP isa (.block body) s fun s' =>
      (Written s.mem s'.mem (s.gpr .r8) nb (bytesOf (digits d ((List.range c).map fun j =>
          F (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (4 * j)) 32)))) ∧
        s'.gpr .rdi = s.gpr .rdi + BitVec.ofNat 64 (4 * c) ∧ s'.gpr .r8 = s.gpr .r8 + BitVec.ofNat 64 nb ∧
        s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) ∧ I s') ∧
        Keep [.rax, .rcx, .rdi, .r8, .r10, .r11] s s'

theorem digits8 (d : Nat) (V : Nat → Nat) : digits d ((List.range 8).map V) =
    V 0 + 2 ^ d * V 1 + 2 ^ (2 * d) * (V 2 + 2 ^ d * V 3) +
      2 ^ (4 * d) * (V 4 + 2 ^ d * V 5 + 2 ^ (2 * d) * (V 6 + 2 ^ d * V 7)) := by
  show digits d [V 0, V 1, V 2, V 3, V 4, V 5, V 6, V 7] = _
  simp only [digits_cons, digits_nil]
  have e2 : 2 ^ (2 * d) = 2 ^ d * 2 ^ d := by rw [Nat.two_mul, Nat.pow_add]
  have e4 : 2 ^ (4 * d) = 2 ^ d * 2 ^ d * (2 ^ d * 2 ^ d) := by rw [← e2, ← Nat.pow_add]; congr 1; omega_arith
  rw [e4, e2]
  clear e2 e4
  generalize 2 ^ d = p
  grind

theorem packBody_group {ld : Nat → List Instr} {F : BitVec 32 → Nat} (hld : LdOk ld F) {d c nb : Nat}
    (hd : d ≤ 20) (hdc : d * c = 8 * nb) (hc : c ≤ 8) : GroupOk (packBody ld d c nb) F d c nb fun _ => True :=
  fun s _ hin hout hsep hF => WP.mono (packBody_ok hld hd hdc hc s (fun j hj => hin _ 4 (by omega_arith))
    (fun t ht => hout t 1 (by omega_arith)) hsep hF) fun _ ⟨w, di, r8, cx, z, k⟩ => ⟨⟨w, di, r8, cx, z, trivial⟩, k⟩

theorem packVec_ok {vld : Nat → List Instr} {F : BitVec 32 → Nat} {I : State → Prop} (hv : VldOk vld F I)
    (hI : ∀ s s', Keep01 s s' → I s → I s') {d : Nat} (hd : 2 ≤ d ∧ d ≤ 6 ∨ 10 ≤ d ∧ d ≤ 13) :
    GroupOk (packVec vld d) F d 8 d I := by
  intro s hs hin hout _ hF
  unfold packVec
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (hv 0 s hs (hin 0 16 (by decide))) fun s₁ ⟨⟨v₁, m₁, x₁⟩, k₁⟩ => ?_
  have q₁ : ∀ j < 4, (dword (s₁.xmm .xmm0) j).toNat < 2 ^ d := fun j hj => by rw [v₁ j hj]; exact hF _ (by omega_arith)
  refine WP.mono (packQuad_ok (by omega_arith) (by omega_arith) (.inl rfl) s₁ q₁) fun s₂ ⟨⟨v₂, m₂, x₂⟩, k₂⟩ => ?_
  have di₂ : s₂.gpr .rdi = s.gpr .rdi := by rw [k₂.gpr (by decide), k₁.gpr (by decide)]
  refine WP.mono (hv 1 s₂ (hI _ _ (x₁.trans x₂) hs) (by
    rw [k₂.2.1, k₂.2.2, k₁.2.1, k₁.2.2, di₂]; exact hin 16 16 (by decide))) fun s₃ ⟨⟨v₃, m₃, x₃⟩, k₃⟩ => ?_
  rw [m₂, m₁, di₂] at v₃
  have q₃ : ∀ j < 4, (dword (s₃.xmm .xmm0) j).toNat < 2 ^ d := fun j hj => by rw [v₃ j hj]; exact hF _ (by omega_arith)
  refine WP.mono (packQuad_ok (by omega_arith) (by omega_arith) (.inr rfl) s₃ q₃) fun s₄ ⟨⟨v₄, m₄, x₄⟩, k₄⟩ => ?_
  have h10 : (s₄.gpr .r10).toNat = quad d (s₁.xmm .xmm0) := by rw [k₄.gpr (by decide), k₃.gpr (by decide), v₂]
  have k₁₄ := ((k₁.trans k₂).trans k₃).trans k₄
  have r8 : s₄.gpr .r8 = s.gpr .r8 := k₁₄.gpr (by decide)
  refine WP.mono (packJoin_ok hd s₄ (by rw [h10]; exact quad_lt q₁) (by rw [v₄]; exact quad_lt q₃)
    fun u k h => by rw [k₁₄.2.2, r8]; exact hout u k h) fun s₅ ⟨⟨w₅, x₅, _⟩, k₅⟩ => ?_
  refine WP.mono (vtail_ok d (by omega_arith) s₅) fun s₆ ⟨⟨di₆, r8₆, cx₆, z₆, m₆, x₆⟩, k₆⟩ => ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [m₄, m₃, m₂, m₁, r8, h10, v₄] at w₅
    rw [m₆]
    refine w₅.congr fun j _ => congrArg (fun G => bytesOf G j) ?_
    simp only [quad, v₁ 0 (by decide), v₁ 1 (by decide), v₁ 2 (by decide), v₁ 3 (by decide), v₃ 0 (by decide),
      v₃ 1 (by decide), v₃ 2 (by decide), v₃ 3 (by decide), Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceAdd, Nat.reduceMul]
    exact (digits8 d fun j => F (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (4 * j)) 32)).symm
  · rw [di₆, k₅.gpr (by decide), k₁₄.gpr (by decide)]
  · rw [r8₆, k₅.gpr (by decide), r8]
  · rw [cx₆, k₅.gpr (by decide), k₁₄.gpr (by decide)]
  · rw [z₆, k₅.gpr (by decide), k₁₄.gpr (by decide)]
  · refine hI s s₆ ?_ hs
    intro r h0 h1
    rw [x₆, x₅]
    exact ((x₁.trans x₂).trans (x₃.trans x₄)) r h0 h1
  · exact ((k₁₄.trans k₅).trans k₆).mono (by decide)

end VG.Proof.MlDsa.X86_64.Pack

end

/-!
# ML-DSA on x86-64: the loops over the groups

`groups_ok`: the loop of a body that is `GroupOk` writes the packing of the values of the
256 coefficients at `f`; `unpackLoop_ok`: the loop of `unpackBody` writes, for
each field of the bytes at `v`, `fin`'s coefficient of it. Both for any width
and any `ld` or `fin`, from the group lemmas of `Stream.lean`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Pack

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Pack
open VG.Spec.MlDsa (bitsToBytes)
open VG.Proof.MlDsa (coeffAt)
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem.X86_64 (Keep Keep.refl Keep.trans Keep.mono Keep.gpr Written Written.step ptr_step
  wp_counted wp_countdown WP.keep)
open VG.Proof.MlKem (digits take_drop_eq bytesAt_getD bytesAt_eq! bytesAt_length bytes_map_take_drop)
open VG.Proof.MlDsa.Pack

/-- The value of each coefficient is less than `2ᵈ`, and the groups tile the
polynomial and the output. -/
structure Shape (d c nb : Nat) : Prop where
  d1 : 1 ≤ d
  d20 : d ≤ 20
  dc : d * c = 8 * nb
  c0 : 0 < c
  c8 : c ≤ 8
  cN : c * (256 / c) = 256
  bN : nb * (256 / c) = 32 * d

theorem Shape.nb20 {d c nb : Nat} (h : Shape d c nb) : nb ≤ 20 := by
  have := Nat.mul_le_mul h.d20 h.c8; have := h.dc; omega_arith

theorem Shape.group {d c nb : Nat} (h : Shape d c nb) {i : Nat} (hi : i < 256 / c) :
    c * i + c ≤ 256 ∧ nb * i + nb ≤ 32 * d := by
  have h1 := Nat.mul_le_mul_left c (show i + 1 ≤ 256 / c by omega_arith)
  have h2 := Nat.mul_le_mul_left nb (show i + 1 ≤ 256 / c by omega_arith)
  rw [Nat.mul_succ] at h1 h2
  have := h.cN; have := h.bN
  omega_arith

theorem off_add (p : Addr) (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem inRegions_of {rs : List Region} {r : Region} (hr : r ∈ rs) {a : Addr} {n : Nat} (h : r.Contains a n) :
    InRegions rs a n := ⟨r, hr, h⟩

theorem getD_map_toNat (B : List Byte) (k : Nat) : (B.map (·.toNat)).getD k 0 = (B.getD k 0).toNat := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]; cases B[k]? <;> rfl

/-- The registers a loop writes. -/
abbrev packRegs : List Reg := [.rax, .rcx, .rdi, .r8, .r10, .r11]
abbrev unpackRegs : List Reg := [.rax, .rcx, .rsi, .rdi, .r10, .r11]

/-! ## Packing -/

section
variable {body : List Instr} {F : BitVec 32 → Nat} {I : State → Prop} {d c nb : Nat} (hG : GroupOk body F d c nb I)
  (hs : Shape d c nb)
  {f o : Addr} {s₀ sE : State} (hin : polyRegion f ∈ s₀.rd ++ s₀.wr) (hout : (⟨o, 32 * d⟩ : Region) ∈ s₀.wr)
  (hsep : Region.Disjoint (polyRegion f) ⟨o, 32 * d⟩) (hF : ∀ i < 256, F (coeffAt s₀.mem f i) < 2 ^ d)
include hG hs hin hout hsep hF

/-- The values of the coefficients. -/
abbrev vals (F : BitVec 32 → Nat) (m : Mem) (f : Addr) : List Nat := (List.range 256).map fun i => F (coeffAt m f i)

omit hG hs hin hout hsep hF in
theorem vals_lt {d : Nat} {m : Mem} {f : Addr} (hF : ∀ i < 256, F (coeffAt m f i) < 2 ^ d) :
    ∀ a ∈ vals F m f, a < 2 ^ d := fun a ha => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha; exact hF i (List.mem_range.mp hi)

/-- After `i` groups. -/
structure PInv (i : Nat) (s : State) : Prop where
  rdi : s.gpr .rdi = f + BitVec.ofNat 64 (4 * c * i)
  r8 : s.gpr .r8 = o + BitVec.ofNat 64 (nb * i)
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  frame : Frame [⟨o, 32 * d⟩] s₀.mem s.mem
  done : ∀ k < nb * i, s.mem (o + BitVec.ofNat 64 k) = (bitsToBytes (fieldBits d (vals F s₀.mem f)))[k]!
  keep : Keep packRegs sE s
  inv : I s

theorem packStep {i : Nat} (hi : i < 256 / c) {s : State} (hI : PInv (f := f) (o := o) (s₀ := s₀) (sE := sE) (F := F) (I := I) (d := d) (c := c) (nb := nb) i s) :
    WP isa (.block body) s fun s' =>
      PInv (f := f) (o := o) (s₀ := s₀) (sE := sE) (F := F) (I := I) (d := d) (c := c) (nb := nb) (i + 1) s' ∧
        s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) := by
  obtain ⟨hci, hbi⟩ := hs.group hi
  have hnb := hs.nb20
  have hd20 := hs.d20
  have ha : ∀ j < c, s.gpr .rdi + BitVec.ofNat 64 (4 * j) = coeffAddr f (c * i + j) := fun j _ => by
    rw [hI.rdi, off_add]; congr 2; rw [Nat.mul_add, Nat.mul_assoc]
  have hb : ∀ t, s.gpr .r8 + BitVec.ofNat 64 t = o + BitVec.ofNat 64 (nb * i + t) := fun t => by
    rw [hI.r8, off_add]
  -- The words of the group are those on entry.
  have hw : ∀ j < c, s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (4 * j)) 32 = coeffAt s₀.mem f (c * i + j) :=
    fun j hj => by
      rw [ha j hj]
      exact coeffAt_frame hI.frame (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hsep)
        (by omega_arith)
  refine WP.mono (hG s hI.inv
    (fun u k hu => by
      rw [hI.rdi, off_add, hI.rd, hI.wr, Nat.mul_assoc]
      exact inRegions_of hin (Offset.contains_base f (by omega_arith) (by omega_arith)))
    (fun t k ht => by rw [hb, hI.wr]; exact inRegions_of hout (Offset.contains_base o (by omega_arith) (by omega_arith)))
    (fun j hj => by
      rw [ha j hj, hI.r8]
      exact (hsep.sub_left (Offset.sub_base f (by omega_arith))).sub_right (Offset.sub_base o (by omega_arith)))
    (fun j hj => by rw [hw j hj]; exact hF _ (by omega_arith)))
    fun s' ⟨⟨hW, di', r8', cx', z', i'⟩, k'⟩ => ⟨?_, cx', z'⟩
  have hW' : Written s.mem s'.mem (o + BitVec.ofNat 64 (nb * i)) nb
      fun t => (bitsToBytes (fieldBits d (vals F s₀.mem f)))[nb * i + t]! := by
    rw [← hI.r8]
    refine hW.congr fun t ht => ?_
    rw [pack_group (c := c) (by have := hs.d1; omega_arith) hs.dc (by simp) (vals_lt hF) ht (by omega_arith),
      take_drop_eq _ 0 (by simp; omega_arith)]
    refine congrArg (fun L => BitVec.ofNat 8 (digits d L / 2 ^ (8 * t))) (List.map_congr_left fun j hj => ?_)
    have hj := List.mem_range.mp hj
    rw [hw j hj, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega_arith)]
    rfl
  obtain ⟨hf', hd'⟩ := Written.step hI.frame hI.done hW' hbi (by omega_arith)
  refine ⟨?_, ?_, ?_, ?_, hf', fun k hk => hd' k (by rw [Nat.mul_succ] at hk; omega_arith),
    (hI.keep.trans k').mono (by decide), i'⟩
  · rw [di', hI.rdi]; exact ptr_step _ i (4 * c)
  · rw [r8', hI.r8]; exact ptr_step _ i nb
  · rw [k'.2.1, hI.rd]
  · rw [k'.2.2, hI.wr]

/-- The loop over the groups, after `pre`, which sets its counter and `I`. -/
theorem groups_ok {pre : List Instr} {s : State}
    (hpre : WP isa (.block pre) s fun s' =>
      (s'.gpr .rcx = BitVec.ofNat 64 (256 / c) ∧ s'.mem = s.mem ∧ I s') ∧ Keep [.rax, .rcx] s s')
    (hdi : s.gpr .rdi = f) (h8 : s.gpr .r8 = o) (hrd : s.rd = s₀.rd)
    (hwr : s.wr = s₀.wr) (hm : s.mem = s₀.mem) :
    WP isa (.seq (.block pre) (.loop (.block body) .ne)) s fun s' =>
      bytesAt s'.mem o (32 * d) = bitsToBytes (fieldBits d (vals F s₀.mem f)) ∧
        Frame [⟨o, 32 * d⟩] s₀.mem s'.mem ∧ Keep packRegs s s' := by
  have h0 := hs.c0
  have hN : 256 / c ≤ 256 := Nat.div_le_self _ _
  have hN0 : 0 < 256 / c := Nat.div_pos (by have := hs.c8; omega_arith) h0
  refine WP.seq (WP.mono hpre fun s₂ ⟨⟨cx₂, m₂, i₂⟩, k₂⟩ => ?_)
  refine wp_countdown (N := 256 / c) (by omega_arith) hN0
    (PInv (f := f) (o := o) (s₀ := s₀) (sE := s) (F := F) (I := I) (d := d) (c := c) (nb := nb))
    (fun i hi s hI _ => packStep hG hs hin hout hsep hF hi hI)
    (fun s' hI => ⟨bytesAt_eq! (pack_length d _ (by simp)) fun k hk => hI.done k (by rw [hs.bN]; exact hk),
      hI.frame, hI.keep⟩)
    ⟨?_, ?_, ?_, ?_, ?_, fun k hk => absurd hk (by omega_arith), k₂.mono (by decide), i₂⟩ cx₂
  · rw [k₂.gpr (by decide), hdi]; simp
  · rw [k₂.gpr (by decide), h8]; simp
  · rw [k₂.2.1, hrd]
  · rw [k₂.2.2, hwr]
  · rw [m₂, hm]; exact Frame.refl _ _

end

/-- The start of `packLoop`. -/
theorem packPre_ok (c : Nat) (s : State) :
    WP isa (.block [.mov32 .rcx (.imm (BitVec.ofNat 32 (256 / c)))]) s fun s' =>
      (s'.gpr .rcx = BitVec.ofNat 64 (256 / c) ∧ s'.mem = s.mem ∧ True) ∧ Keep [.rax, .rcx] s s' := by
  have hN : 256 / c ≤ 256 := Nat.div_le_self _ _
  refine WP.keep _ ?_ (by rfl)
  xrun
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega_arith

/-! ## Unpacking -/

/-- `body` unpacks a group: the word it stores for field `j` is `W` of digit `j` of the number
whose bytes are the `nb` bytes at `rdi`. -/
def UGroupOk (body : List Instr) (W : Nat → BitVec 32) (d c nb : Nat) (I : State → Prop) : Prop :=
  ∀ s, I s → (∀ t n, t + n ≤ nb → InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 t) n) →
    (∀ j n, 4 * j + n ≤ 4 * c → InRegions s.wr (s.gpr .rsi + BitVec.ofNat 64 (4 * j)) n) →
    (∀ t < nb, Region.Disjoint ⟨s.gpr .rdi + BitVec.ofNat 64 t, 1⟩ ⟨s.gpr .rsi, 4 * c⟩) →
    WP isa (.block body) s fun s' =>
      ((∀ j < c, s'.mem.readW (s.gpr .rsi + BitVec.ofNat 64 (4 * j)) 32 =
        W (digits 8 ((List.range nb).map fun t => (s.mem (s.gpr .rdi + BitVec.ofNat 64 t)).toNat) /
          2 ^ (d * j) % 2 ^ d)) ∧
        Frame [⟨s.gpr .rsi, 4 * c⟩] s.mem s'.mem ∧
        s'.gpr .rdi = s.gpr .rdi + BitVec.ofNat 64 nb ∧ s'.gpr .rsi = s.gpr .rsi + BitVec.ofNat 64 (4 * c) ∧
        s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) ∧
        Keep [.rax, .rcx, .rsi, .rdi, .r10, .r11] s s') ∧ I s'

theorem unpackBody_group {fin : Nat → List Instr} {W : Nat → BitVec 32} {d c nb : Nat} (hfin : FinOk fin d W)
    (hs : Shape d c nb) (hu : 2 ≤ nb ∧ (nb < 4 → d ≤ 9)) : UGroupOk (unpackBody fin d c nb) W d c nb fun _ => True :=
  fun s _ hin hout hsep => WP.mono (unpackBody_ok hfin hs.d1 hs.d20 hs.dc hs.c8 hu.1 hu.2 s hin
    (fun j hj => hout j 4 (by omega_arith)) hsep) fun _ h => ⟨h, trivial⟩

section
variable {body : List Instr} {W : Nat → BitVec 32} {I : State → Prop} {d c nb : Nat} (hG : UGroupOk body W d c nb I)
  (hs : Shape d c nb) {v p : Addr} {s₀ sE : State}
  (hin : (⟨v, 32 * d⟩ : Region) ∈ s₀.rd ++ s₀.wr)
  (hout : polyRegion p ∈ s₀.wr) (hsep : Region.Disjoint ⟨v, 32 * d⟩ (polyRegion p))
include hG hs hin hout hsep

/-- The number whose bytes are the input. -/
abbrev inNum (m : Mem) (v : Addr) (d : Nat) : Nat := digits 8 ((bytesAt m v (32 * d)).map (·.toNat))

/-- After `i` groups. -/
structure UInv (i : Nat) (s : State) : Prop where
  rdi : s.gpr .rdi = v + BitVec.ofNat 64 (nb * i)
  rsi : s.gpr .rsi = p + BitVec.ofNat 64 (4 * c * i)
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  frame : Frame [polyRegion p] s₀.mem s.mem
  done : ∀ k < c * i, coeffAt s.mem p k = W (inNum s₀.mem v d / 2 ^ (d * k) % 2 ^ d)
  keep : Keep unpackRegs sE s
  inv : I s

theorem unpackStep {i : Nat} (hi : i < 256 / c) {s : State}
    (hI : UInv (v := v) (p := p) (s₀ := s₀) (sE := sE) (W := W) (I := I) (d := d) (c := c) (nb := nb) i s) :
    WP isa (.block body) s fun s' =>
      UInv (v := v) (p := p) (s₀ := s₀) (sE := sE) (W := W) (I := I) (d := d) (c := c) (nb := nb) (i + 1) s' ∧
        s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) := by
  obtain ⟨hci, hbi⟩ := hs.group hi
  have hnb := hs.nb20
  have hd20 := hs.d20
  have ha : ∀ j, s.gpr .rsi + BitVec.ofNat 64 (4 * j) = coeffAddr p (c * i + j) := fun j => by
    rw [hI.rsi, off_add]; congr 2; rw [Nat.mul_add, Nat.mul_assoc]
  have hb : ∀ t, s.gpr .rdi + BitVec.ofNat 64 t = v + BitVec.ofNat 64 (nb * i + t) := fun t => by
    rw [hI.rdi, off_add]
  have hsub : Region.Sub ⟨s.gpr .rsi, 4 * c⟩ (polyRegion p) := by
    rw [hI.rsi]; exact Offset.sub_base p (by rw [Nat.mul_assoc]; omega_arith)
  refine WP.mono (hG s hI.inv
    (fun t n ht => by rw [hb, hI.rd, hI.wr]; exact inRegions_of hin (Offset.contains_base v (by omega_arith) (by omega_arith)))
    (fun j n hj => by rw [ha, hI.wr]; exact inRegions_of hout (Offset.contains_base p (by omega_arith) (by omega_arith)))
    (fun t ht => by
      rw [hb]
      exact (hsep.sub_left (Offset.sub_base v (by omega_arith))).sub_right hsub))
    fun s' ⟨⟨hw, hf, di', si', cx', z', k'⟩, i'⟩ => ⟨?_, cx', z'⟩
  -- The bytes of the group, on entry.
  have hB : (List.range nb).map (fun t => (s.mem (s.gpr .rdi + BitVec.ofNat 64 t)).toNat) =
      (((bytesAt s₀.mem v (32 * d)).map (·.toNat)).drop (nb * i)).take nb := by
    rw [take_drop_eq _ 0 (by rw [List.length_map, bytesAt_length]; omega_arith)]
    refine List.map_congr_left fun t ht => ?_
    have ht := List.mem_range.mp ht
    rw [getD_map_toNat, bytesAt_getD _ _ (by omega_arith), hb]
    refine congrArg BitVec.toNat (hI.frame _ fun r hr => ?_)
    simp only [List.mem_singleton] at hr; subst hr
    exact hsep _ (Offset.contains_base v (by omega_arith) (by omega_arith))
  have hlt : ∀ a ∈ (bytesAt s₀.mem v (32 * d)).map (·.toNat), a < 2 ^ 8 := fun a ha => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha; exact x.isLt
  refine ⟨?_, ?_, ?_, ?_, hI.frame.trans (hf.sub fun r hr => ?_), fun k hk => ?_,
    (hI.keep.trans k').mono (by decide), i'⟩
  · rw [di', hI.rdi]; exact ptr_step _ i nb
  · rw [si', hI.rsi]; exact ptr_step _ i (4 * c)
  · rw [k'.2.1, hI.rd]
  · rw [k'.2.2, hI.wr]
  · simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, List.mem_singleton_self _, hsub⟩
  by_cases hk' : k < c * i
  · -- Written before.
    rw [← hI.done k hk', coeffAt_eq, coeffAt_eq]
    refine hf.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    simp only [List.mem_singleton] at hr; subst hr
    rw [hI.rsi]
    exact Offset.disjoint p (by rw [Nat.mul_assoc]; omega_arith) (by omega_arith) (by rw [Nat.mul_assoc]; omega_arith)
  · -- Written by this group.
    have hj : k - c * i < c := by rw [Nat.mul_succ] at hk; omega_arith
    have := hw (k - c * i) hj
    rw [ha, show c * i + (k - c * i) = k by omega_arith, hB, digits_group hs.dc hlt hj,
      show c * i + (k - c * i) = k by omega_arith] at this
    rw [coeffAt_eq, this]

/-- The loop over the groups, after `pre`, which sets its counter and `I`. -/
theorem ugroups_ok {pre : List Instr} {s : State}
    (hpre : WP isa (.block pre) s fun s' =>
      (s'.gpr .rcx = BitVec.ofNat 64 (256 / c) ∧ s'.mem = s.mem ∧ I s') ∧ Keep [.rax, .rcx] s s')
    (hdi : s.gpr .rdi = v) (hsi : s.gpr .rsi = p) (hrd : s.rd = s₀.rd)
    (hwr : s.wr = s₀.wr) (hm : s.mem = s₀.mem) :
    WP isa (.seq (.block pre) (.loop (.block body) .ne)) s fun s' =>
      (∀ k < 256, coeffAt s'.mem p k = W (inNum s₀.mem v d / 2 ^ (d * k) % 2 ^ d)) ∧
        Frame [polyRegion p] s₀.mem s'.mem ∧ Keep unpackRegs s s' := by
  have h0 := hs.c0
  have hN : 256 / c ≤ 256 := Nat.div_le_self _ _
  have hN0 : 0 < 256 / c := Nat.div_pos (by have := hs.c8; omega_arith) h0
  refine WP.seq (WP.mono hpre fun s₂ ⟨⟨cx₂, m₂, i₂⟩, k₂⟩ => ?_)
  refine wp_countdown (N := 256 / c) (by omega_arith) hN0
    (UInv (v := v) (p := p) (s₀ := s₀) (sE := s) (W := W) (I := I) (d := d) (c := c) (nb := nb))
    (fun i hi s hI _ => unpackStep hG hs hin hout hsep hi hI)
    (fun s' hI => ⟨fun k hk' => hI.done k (by rw [hs.cN]; exact hk'), hI.frame, hI.keep⟩)
    ⟨?_, ?_, ?_, ?_, ?_, fun k hk => absurd hk (by omega_arith), k₂.mono (by decide), i₂⟩ cx₂
  · rw [k₂.gpr (by decide), hdi]; simp
  · rw [k₂.gpr (by decide), hsi]; simp
  · rw [k₂.2.1, hrd]
  · rw [k₂.2.2, hwr]
  · rw [m₂, hm]; exact Frame.refl _ _

end

end VG.Proof.MlDsa.X86_64.Pack

end

end

/-!
# ML-DSA on x86-64: `vg_mldsa_simple_bit_pack`

The loop is proven once for every width (`groups_ok`), and the function by
its three cases.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Pack

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Pack
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem.X86_64 (Keep Keep.refl Keep.trans Keep.mono Keep.gpr WP.keep retR pR dArg regsLo agree_regsLo
  gprPreserved_of read_zero xmm_setXmm)
open VG.Proof.MlDsa.Pack

theorem sbpVld_ok : VldOk sbpVld BitVec.toNat fun _ => True := fun k s _ hin => by
  refine WP.keep _ ?_ (by rfl)
  unfold sbpVld
  vrunm [ea_at', hin]
  refine ⟨fun j hj => ?_, fun r h0 _ => by simp only [xmm_setXmm, h0, ite_false]⟩
  rw [dword_readW _ _ hj, off_add]
  congr 4; omega_arith

/-- A value at most `b` is less than `2 ^ bitlen b`. -/
theorem lt_bitlen {x b : Nat} (h : x ≤ b) : x < 2 ^ bitlen b := Nat.lt_of_le_of_lt h Nat.lt_log2_self

theorem sbpPro_ok (s : State) :
    WP isa (.block [.mov32 .rsi (.reg .rsi), .mov .r8 (.reg .rdx)]) s fun s' =>
      (dArg s' .rsi = dArg s .rsi ∧ s'.gpr .r8 = s.gpr .rdx ∧ s'.mem = s.mem) ∧ Keep [.rsi, .r8] s s' := by
  refine WP.keep _ ?_ (Proof.MlKem.X86_64.writesOnly_of (by decide))
  xrun [dArg]

/-- The loop of one width. -/
theorem sbp_loop {s₀ : State} (hp : simpleBitPackK.pre s₀) {d : Nat} {pre body : List Instr} {I : State → Prop}
    (hG : GroupOk body BitVec.toNat d 8 d I) (hpre : ∀ s, WP isa (.block pre) s fun s' =>
      (s'.gpr .rcx = BitVec.ofNat 64 (256 / 8) ∧ s'.mem = s.mem ∧ I s') ∧ Keep [.rax, .rcx] s s')
    (hs : Shape d 8 d) (hd : bitlen (dArg s₀ .rsi) = d) (s : State)
    (h1 : s.gpr .rdi = s₀.gpr .rdi) (h2 : s.gpr .r8 = s₀.gpr .rdx) (h3 : s.rd = s₀.rd) (h4 : s.wr = s₀.wr) (h5 : s.mem = s₀.mem) :
    WP isa (.seq (.block pre) (.loop (.block body) .ne)) s fun s' =>
      simpleBitPackK.post s₀ s' ∧ Frame [⟨s₀.gpr .rdx, (s₀.gpr .rcx).toNat⟩] s₀.mem s'.mem := by
  obtain ⟨hrd, hwr, hsep, -, -, hb, hlen, hle⟩ := hp
  rw [hd] at hlen
  refine WP.mono (groups_ok hG hs (f := s₀.gpr .rdi) (o := s₀.gpr .rdx) (s₀ := s₀)
    (by rw [hrd]; exact List.mem_append_left _ (List.mem_singleton_self _))
    (by rw [hwr, hlen]; exact List.mem_singleton_self _) (by rw [← hlen]; exact hsep)
    (fun i hi => by rw [← hd]; exact lt_bitlen (hle i hi)) (hpre s) h1 h2 h3 h4 h5)
    fun s' ⟨hB, hf, _⟩ => ⟨?_, by rw [hlen]; exact hf⟩
  show bytesAt s'.mem (s₀.gpr .rdx) (s₀.gpr .rcx).toNat = simpleBitPack _ _
  rw [hlen, hB, simpleBitPack_eq, natPolyAt_toList, hd]

theorem sbp_wp {s₀ : State} (hp : simpleBitPackK.pre s₀) :
    WP isa Impl.MlDsa.X86_64.Pack.simpleBitPack s₀ fun s' =>
      simpleBitPackK.post s₀ s' ∧ Frame [⟨s₀.gpr .rdx, (s₀.gpr .rcx).toNat⟩] s₀.mem s'.mem := by
  have hb := hp.2.2.2.2.2.1
  have go : ∀ {d : Nat}, Shape d 8 d → (2 ≤ d ∧ d ≤ 6 ∨ 10 ≤ d ∧ d ≤ 13) → bitlen (dArg s₀ .rsi) = d → ∀ s : State,
      s.gpr .rdi = s₀.gpr .rdi → s.gpr .r8 = s₀.gpr .rdx → s.rd = s₀.rd → s.wr = s₀.wr → s.mem = s₀.mem →
      WP isa (packVecLoop [] sbpVld d) s fun s' =>
        simpleBitPackK.post s₀ s' ∧ Frame [⟨s₀.gpr .rdx, (s₀.gpr .rcx).toNat⟩] s₀.mem s'.mem :=
    fun hs hw hd => sbp_loop hp (packVec_ok sbpVld_ok (fun _ _ _ h => h) hw) (fun _ => WP.keep _ (by xrun [List.nil_append]) (by rfl)) hs hd
  unfold Impl.MlDsa.X86_64.Pack.simpleBitPack
  refine WP.seq (WP.mono (sbpPro_ok s₀) fun s₁ ⟨⟨si₁, r8₁, m₁⟩, k₁⟩ => ?_)
  have di₁ : s₁.gpr .rdi = s₀.gpr .rdi := k₁.gpr (by decide)
  refine sel_ok .rsi 15 _ _ s₁ (fun s₂ ⟨g₂, m₂, rd₂, wr₂⟩ h => ?_) (fun s₂ ⟨g₂, m₂, rd₂, wr₂⟩ h => ?_)
  · have e : dArg s₀ .rsi = 15 := by rw [← si₁, lo_of_eq h]
    exact go (d := 4) ⟨by decide, by decide, rfl, by decide, by decide, rfl, rfl⟩ (by decide)
      (by rw [e]; decide) s₂
      (by rw [g₂, di₁]) (by rw [g₂, r8₁]) (by rw [rd₂, k₁.2.1]) (by rw [wr₂, k₁.2.2]) (by rw [m₂, m₁])
  have n15 : dArg s₀ .rsi ≠ 15 := by rw [← si₁]; exact lo_ne h
  have ds₂ : dArg s₂ .rsi = dArg s₀ .rsi := by unfold dArg; rw [g₂]; exact si₁
  refine sel_ok .rsi 43 _ _ s₂ (fun s₃ ⟨g₃, m₃, rd₃, wr₃⟩ h => ?_) (fun s₃ ⟨g₃, m₃, rd₃, wr₃⟩ h => ?_)
  · have e : dArg s₀ .rsi = 43 := by rw [← ds₂, lo_of_eq h]
    exact go (d := 6) ⟨by decide, by decide, rfl, by decide, by decide, rfl, rfl⟩ (by decide)
      (by rw [e]; decide) s₃
      (by rw [g₃, g₂, di₁]) (by rw [g₃, g₂, r8₁]) (by rw [rd₃, rd₂, k₁.2.1]) (by rw [wr₃, wr₂, k₁.2.2])
      (by rw [m₃, m₂, m₁])
  · have n43 : dArg s₀ .rsi ≠ 43 := by rw [← ds₂]; exact lo_ne h
    have e : dArg s₀ .rsi = 1023 := by
      simp only [simpleBitPackBounds, t1Max, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with e | e | e
      · exact e
      · exact absurd e n43
      · exact absurd e n15
    exact go (d := 10) ⟨by decide, by decide, rfl, by decide, by decide, rfl, rfl⟩ (by decide)
      (by rw [e]; decide) s₃
      (by rw [g₃, g₂, di₁]) (by rw [g₃, g₂, r8₁]) (by rw [rd₃, rd₂, k₁.2.1]) (by rw [wr₃, wr₂, k₁.2.2])
      (by rw [m₃, m₂, m₁])

theorem simpleBitPack_correct (s : State) (hs : simpleBitPackK.pre s) :
    ∃ t s', Exec isa Impl.MlDsa.X86_64.Pack.simpleBitPack s t s' ∧ abiPreserved s s' ∧
      simpleBitPackK.post s s' := by
  obtain ⟨t, s', he, ⟨hb, hf⟩, hk⟩ := WP.keep (c := Impl.MlDsa.X86_64.Pack.simpleBitPack)
    [.rax, .rcx, .rsi, .rdi, .r8, .r10, .r11] (sbp_wp hs) (by decide)
  exact ⟨t, s', he, abiPreserved_of_exec (by decide) he (gprPreserved_of hk (by decide) hf
    (by simpa using hs.2.2.2.2.1)), hb⟩

theorem simpleBitPack_ct :
    ConstantTime isa simpleBitPackK.pre simpleBitPackK.pub Impl.MlDsa.X86_64.Pack.simpleBitPack :=
  VG.Taint.constantTime (A := taint) (regsLo [.rdi, .rdx, .rcx, .rsp] [.rsi])
    (fun _ _ _ _ hp => agree_regsLo (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      exacts [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1])
      fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact hp.2.2.2.2)
    (by taint_decide)

/-- In memory of zeros, every coefficient is 0. -/
theorem coeffAt_zero (p : Addr) (i : Nat) : coeffAt (fun _ => 0) p i = 0 := by
  simp only [coeffAt, Mem.readW, read_zero]
  rfl

/-- A state satisfying the precondition. -/
def simpleBitPackSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 15 | .rdx => 0x2000 | .rcx => 128 | .rsp => 0x4000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 1024⟩]
  wr := [⟨0x2000, 128⟩]

theorem simpleBitPack_implies : simpleBitPackK.Implies (simpleBitPackContract X86_64.abi) where
  pre := by sig_implies_pre [simpleBitPackContract, simpleBitPackSig, simpleBitPackK, X86_64.abi, X86_64.argRegs]
  post := by sig_implies_post [simpleBitPackContract, simpleBitPackSig, simpleBitPackK, X86_64.abi, X86_64.argRegs]
  pub := by sig_implies_pub [simpleBitPackContract, simpleBitPackSig, simpleBitPackK, X86_64.abi, X86_64.argRegs]
  sat := by
    refine ⟨simpleBitPackSat, ?_⟩
    sig_pre [simpleBitPackContract, simpleBitPackSig, X86_64.abi, X86_64.argRegs]
    and_intros
    all_goals first
      | rfl
      | exact Region.disjoint_of_sep (by decide)
      | exact fun i _ => by rw [coeffAt_zero]; exact Nat.zero_le _
      | (simp only [simpleBitPackBounds, t1Max_eq]; decide)
      | decide

theorem simpleBitPack_verified :
    Verified X86_64.target Impl.MlDsa.X86_64.Pack.simpleBitPack (simpleBitPackContract X86_64.abi) :=
  Verified.of_correct simpleBitPack_correct simpleBitPack_ct simpleBitPack_implies

end VG.Proof.MlDsa.X86_64.Pack
