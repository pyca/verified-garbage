module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.AddSub
public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Backend
public import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.Ntt
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.Streams4
public import VerifiedGarbage.Proof.Framework.X86_64.Call
public import VerifiedGarbage.Proof.Framework.X86_64.CalleeSide
public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Proof.Framework.X86_64.LaneSse
public import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
public import VerifiedGarbage.Proof.MlDsa.Arith.Mem
public import VerifiedGarbage.Proof.MlDsa.Arith.Representation
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.AddWindows
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Basic
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.DotCore
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Mul
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Ntt
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.NttInv
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLanes
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLay
public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.Unpack
public import VerifiedGarbage.Proof.MlDsa.X86_64.Round.Bits
public import VerifiedGarbage.Proof.MlDsa.X86_64.Round.NormLt
public import VerifiedGarbage.Proof.MlDsa.X86_64.Round.RowPack
public import VerifiedGarbage.Proof.MlDsa.X86_64.Round.W1
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.M4Verified
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Mask8
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.MasksLanes
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Rej8
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejBoundedShortCT
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttShort
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Started
public import VerifiedGarbage.Proof.MlKem.X86_64.ArithOk
public import VerifiedGarbage.Proof.MlKem.X86_64.S4CT
public import VerifiedGarbage.Proof.Sha3.Seed66
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Mxcsr
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VMem
import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttShortCT
import VerifiedGarbage.Proof.MlKem.X86_64.FragCall
import VerifiedGarbage.Proof.MlKem.X86_64.S4Top
import VerifiedGarbage.Proof.MlKem.X86_64.VLay
import VerifiedGarbage.Proof.MlKem.X86_64.VMxcsr
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.Sha3.Arith
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Arith.AddSub
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.Streams4
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Proof.Framework.X86_64.Mxcsr
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.MlDsa.Arith.Mem
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Basic
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.DotCore
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Mul
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Ntt
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.NttInv
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLanes
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLay
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VMem
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.M4Verified
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttShort
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttShortCT
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Started
meta import VerifiedGarbage.Proof.MlKem.X86_64.ArithOk
meta import VerifiedGarbage.Proof.MlKem.X86_64.FragCall
meta import VerifiedGarbage.Proof.MlKem.X86_64.S4CT
meta import VerifiedGarbage.Proof.MlKem.X86_64.S4Top
meta import VerifiedGarbage.Proof.MlKem.X86_64.VLay
meta import VerifiedGarbage.Proof.MlKem.X86_64.VMxcsr
meta import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
meta import VerifiedGarbage.Proof.Sha3.Seed66

/-!
# ML-DSA on x86-64: `vg_mldsa_bounded_streams4`

`setup_ok`: the states hold the padded seeds, and the table the round constants
(`SI`, with the rows of 32 bytes written so far). Each iteration of `squeeze2`
permutes the states (`permute4_ok`) and copies a block of each to its place
(`copy_ok`, `SQ`), and the last `copy` stores the states.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Streams4

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sample.Streams4
open VG.Impl.MlKem.X86_64 (at_)
open VG.Impl.Sha3.X86_64.X4 (st permute4 rcTable)
open VG.Proof.MlKem.X86_64
open VG.Proof.Sha3.Seed66 (A0 padded_A0 byteOf_A0 sByte sByte_A0)
open VG.Proof.MlDsa.X86_64.Mask4 (H_getD)
open VG.Proof.MlDsa.X86_64.Sample (Started seedR streams4Contract streams4Sig)
open VG.Spec.Sha3 (bytesAt stateAt RC keccakF)
open VG.Proof.Sha3 (iterF iterF_succ byteOf byteOf_eq getElem!_eq)
open VG.Proof.Sha3.X86_64 (wp_movm wp_movi64 wp_store wp_nil)
open VG.Proof.Sha3.X86_64.X4 (q4 VUpd la Lanes4 Pre4 permute4_ok wp_vmovq wp_vbcast wp_vst wp_vxor readW_write256 q4_ymm lane_ext)

/-- `r`, the `u32` argument in `esi`. -/
abbrev rOf (s : State) : Nat := ((s.gpr .rsi).setWidth 32).toNat

/-- `vg_mldsa_bounded_streams4(seed = rdi, r = esi, out = rdx) -> eax`. -/
def s4K (v : Bool) : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rdi, 64⟩] ∧ s.wr = [⟨s.gpr .rdx, 10560⟩] ∧
    Region.Disjoint ⟨s.gpr .rdi, 64⟩ ⟨s.gpr .rdx, 10560⟩ ∧ (retR s).Disjoint ⟨s.gpr .rdx, 10560⟩ ∧
    (s.gpr .rdx).toNat + 10560 ≤ 2 ^ 64 ∧ rOf s + 4 ≤ 256
  post s s' := (s'.gpr .rax).setWidth 32 = (if v then 1 else 0) ∧ (v = true → ∀ k < 4,
    Started s'.mem (s.gpr .rdx + BitVec.ofNat 64 (2048 * k)) (seedR (bytesAt s.mem (s.gpr .rdi) 64) (rOf s + k)))
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ (s₁.gpr .rsi).setWidth 32 = (s₂.gpr .rsi).setWidth 32 ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rsp = s₂.gpr .rsp

section
variable (σ : State)
/-- `out + off`. -/
abbrev at' (off : Nat) : Addr := σ.gpr .rdx + BitVec.ofNat 64 off
abbrev outR : Region := ⟨σ.gpr .rdx, 10560⟩
/-- The seed of entry `r + k`. -/
abbrev B (k : Nat) : List Byte := seedR (bytesAt σ.mem (σ.gpr .rdi) 64) (rOf σ + k)
/-- Quadword `k` of row `i` of the working space: the states and the round constants. -/
def V (i k : Nat) : BitVec 64 := if i < 25 then (A0 (B σ k))[i]! else RC (i - 50)
end

/-- The registers it may change. -/
abbrev vol : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

/-- What holds from the prologue on. -/
structure E (σ s : State) : Prop where
  keep : Keep vol σ s
  frame : Frame [outR σ] σ.mem s.mem
  r10 : s.gpr .r10 = at' σ 8192
  r11 : s.gpr .r11 = σ.gpr .rdx

variable {σ : State} {v : Bool}

theorem B_length (k : Nat) : (B σ k).length = 66 := by
  rw [B, seedR, List.length_append, VG.Proof.Sha3.bytesAt_length]; rfl

theorem la_W (i k : Nat) : la (at' σ 8192) i k = at' σ (8192 + (32 * i + 8 * k)) := by
  rw [la, at', at', Offset.add_add]

theorem in_out (hp : (s4K v).pre σ) {s : State} (hw : s.wr = σ.wr) {a n : Nat} (h : a + n ≤ 10560) :
    InRegions s.wr (at' σ a) n :=
  ⟨outR σ, by rw [hw, hp.2.1]; simp, Offset.contains_base _ h (by omega_using [h])⟩

theorem in_out' (hp : (s4K v).pre σ) {s : State} (hw : s.wr = σ.wr) {a n : Nat} (h : a + n ≤ 10560) :
    InRegions (s.rd ++ s.wr) (at' σ a) n := (in_out hp hw h).imp fun _ h => ⟨List.mem_append_right _ h.1, h.2⟩

theorem E.step {s s' : State} (h : E σ s) {rs : List Reg} (hk : Keep rs s s') (hrs : ∀ r ∈ rs, r ∈ vol)
    (h10 : Reg.r10 ∉ rs) (h11 : Reg.r11 ∉ rs) {ws : List Region} (hf : Frame ws s.mem s'.mem)
    (hws : ∀ r ∈ ws, Region.Sub r (outR σ)) : E σ s' :=
  ⟨(h.keep.trans hk).mono fun r hr => (List.mem_append.mp hr).elim id (hrs r),
    h.frame.trans (hf.sub fun r hr => ⟨outR σ, List.mem_singleton_self _, hws r hr⟩),
    (hk.gpr h10).trans h.r10, (hk.gpr h11).trans h.r11⟩

theorem E.keep' {s s' : State} (h : E σ s) {rs : List Reg} (hk : Keep rs s s') (hrs : ∀ r ∈ rs, r ∈ vol)
    (h10 : Reg.r10 ∉ rs) (h11 : Reg.r11 ∉ rs) (hm : s'.mem = s.mem) : E σ s' :=
  h.step hk hrs h10 h11 (ws := []) (by rw [hm]; exact Frame.refl _ _) (by simp)

/-! ## The states and the round constants -/

/-- After the prologue, with the quadwords `D` of the rows written. -/
structure SI (σ : State) (D : Nat → Nat → Prop) (s : State) : Prop where
  e : E σ s
  rdi : s.gpr .rdi = σ.gpr .rdi
  rsi : s.gpr .rsi = σ.gpr .rsi
  row : ∀ i < 74, ∀ k < 4, D i k → s.mem.readW (la (at' σ 8192) i k) 64 = V σ i k

theorem SI.mono {D D' : Nat → Nat → Prop} {s : State} (h : SI σ D s) (hd : ∀ i < 74, ∀ k < 4, D' i k → D i k) : SI σ D' s :=
  ⟨h.e, h.rdi, h.rsi, fun i hi k hk h' => h.row i hi k hk (hd i hi k hk h')⟩

/-- After a write of some registers, and of `n` bytes at `8192 + e`. -/
theorem SI.write {D : Nat → Nat → Prop} {s s' : State} (h : SI σ D s) {e n : Nat} (hn : e + n ≤ 2368) {w : BitVec (8 * n)}
    (hm : s'.mem = s.mem.writeW (at' σ (8192 + e)) w) (hk : Keep [.rax] s s') :
    E σ s' ∧ s'.gpr .rdi = σ.gpr .rdi ∧ s'.gpr .rsi = σ.gpr .rsi ∧ ∀ i < 74, ∀ k < 4, D i k →
      (32 * i + 8 * k + 8 ≤ e ∨ e + n ≤ 32 * i + 8 * k) → s'.mem.readW (la (at' σ 8192) i k) 64 = V σ i k := by
  have hf : Frame [⟨at' σ (8192 + e), n⟩] s.mem s'.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (by
      rw [show 8 * n / 8 = n by omega_using []]; exact Region.contains_self _ _)
  refine ⟨h.e.step hk (by decide) (by decide) (by decide) hf (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (by omega_using [hn])),
    (hk.gpr (by decide)).trans h.rdi, (hk.gpr (by decide)).trans h.rsi, fun i hi k hk' hd ho => ?_⟩
  rw [la_W, hf.readW (Region.contains_self _ _) (fun r hr => by
    rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (by omega_using [ho]) (by omega_using [hi, hk']) (by omega_using [hn]))
    (by decide), ← la_W]
  exact h.row i hi k hk' hd

/-- A row stored from `ymm0`. -/
theorem st_ok (hp : (s4K v).pre σ) {D : Nat → Nat → Prop} {i : Nat} (hi : i < 74) {s : State} (h : SI σ D s)
    (hv : ∀ k < 4, q4 s .xmm0 k = V σ i k) {is : List Instr} {Q : State → Prop}
    (kont : ∀ s', SI σ (fun j k => D j k ∨ j = i) s' → (∀ k, q4 s' .xmm0 k = q4 s .xmm0 k) → WP isa (.block is) s' Q) :
    WP isa (.block (st .r10 i .xmm0 :: is)) s Q := by
  refine wp_vst (a := at' σ (8192 + 32 * i)) (by rw [VG.Proof.Sha3.X86_64.ea_at, h.e.r10, at', at', Offset.add_add])
    (in_out hp h.e.keep.2.2 (by omega_using [hi])) fun s' g q m r w => kont s' ?_ fun k => q _ _
  obtain ⟨he, h1, h2, hr⟩ := h.write (e := 32 * i) (n := 32) (by omega_using [hi]) m ⟨fun _ _ => by rw [g], r, w⟩
  refine ⟨he, h1, h2, fun j hj k hk hd => ?_⟩
  by_cases e : j = i
  · subst e
    rw [la_W, ← Nat.add_assoc, at', ← Offset.add_add, m, readW_write256 _ _ _ hk, q4_ymm _ _ hk, hv k hk]
  · exact hr j hj k hk (hd.resolve_right e) (by omega_using [hk, e])

/-- A row of copies of `rax`. -/
theorem bc_ok (hp : (s4K v).pre σ) {D : Nat → Nat → Prop} {i : Nat} (hi : i < 74) {s : State} (h : SI σ D s)
    (hv : ∀ k < 4, V σ i k = s.gpr .rax) : WP isa (.block (bc i)) s (SI σ fun j k => D j k ∨ j = i) := by
  refine wp_vmovq fun s₁ u₁ => wp_vbcast fun s₂ u₂ => st_ok (D := D) hp hi ?_ ?_ fun _ h _ => wp_nil h
  · have hm : s₂.mem = s.mem := u₂.mem.trans u₁.mem
    have hk : Keep [] s s₂ := ⟨fun _ _ => by rw [u₂.gpr, u₁.gpr], u₂.rd.trans u₁.rd, u₂.wr.trans u₁.wr⟩
    exact ⟨h.e.keep' hk (by simp) (by simp) (by simp) hm, (hk.gpr (by simp)).trans h.rdi, (hk.gpr (by simp)).trans h.rsi,
      fun j hj k hk => by rw [hm]; exact h.row j hj k hk⟩
  · intro k hk
    rw [u₂.val k hk, u₁.val 0 (by decide), ite_eq_left rfl, hv k hk]

theorem SI.rax {D : Nat → Nat → Prop} {s s' : State} (h : SI σ D s) (hm : s'.mem = s.mem) (hk : Keep [.rax] s s') : SI σ D s' :=
  ⟨h.e.keep' hk (by decide) (by decide) (by decide) hm, (hk.gpr (by decide)).trans h.rdi, (hk.gpr (by decide)).trans h.rsi,
    fun i hi k hk => by rw [hm]; exact h.row i hi k hk⟩

theorem rc_ok (hp : (s4K v).pre σ) {s : State} (h : SI σ (fun _ _ => False) s) :
    WP isa (.block (rcTable .r10 50)) s (SI σ fun i _ => 50 ≤ i) := by
  refine WP.mono (wp_range_flatMap (M := isa) (fun r s => SI σ (fun i _ => 50 ≤ i ∧ i < 50 + r) s) (fun r s hr h => ?_)
    24 (Nat.le_refl _) s (h.mono fun _ _ _ _ h => by omega_using [h])) fun _ h => h.mono fun _ h1 _ _ h2 => ⟨h2, h1⟩
  refine wp_movi64 fun s₁ u₁ => WP.mono (bc_ok hp (i := 50 + r) (by omega_using [hr]) (h.rax u₁.mem
    ⟨fun g hg => u₁.other g (by simpa using hg), u₁.rd, u₁.wr⟩) fun k _ => ?_) fun _ h => h.mono fun _ _ _ _ h => by omega_using [h]
  rw [u₁.gpr, V, ifn (by omega_using []), Nat.add_sub_cancel_left]

/-- Lane `i` of a padded seed, by its bytes. -/
theorem lane_A0 {i k : Nat} (hi : i < 25) {w : BitVec 64} (h : ∀ j < 8, w.extractLsb' (8 * j) 8 =
    if 8 * i + j < 66 then (B σ k).getD (8 * i + j) 0 else if 8 * i + j = 66 then 0x1f else if 8 * i + j = 135 then 0x80 else 0) :
    V σ i k = w := by
  rw [V, ifp hi]
  refine lane_ext fun j hj => ?_
  rw [h j hj, ← byteOf_A0 (B_length k) (by omega_using [hi, hj]), byteOf_eq _ hi hj, getElem!_eq _ hi]

theorem B_lo {k q : Nat} (hq : q < 64) : (B σ k).getD q 0 = σ.mem (σ.gpr .rdi + BitVec.ofNat 64 q) := by
  rw [B, seedR, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [VG.Proof.Sha3.bytesAt_length]; exact hq)]
  simp [bytesAt, List.getElem?_range hq]

theorem B_hi {k : Nat} : (B σ k).getD 64 0 = BitVec.ofNat 8 (rOf σ + k) ∧ (B σ k).getD 65 0 = 0 := by
  rw [B, seedR, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [VG.Proof.Sha3.bytesAt_length]),
    List.getElem?_append_right (by rw [VG.Proof.Sha3.bytesAt_length]; decide), VG.Proof.Sha3.bytesAt_length]
  exact ⟨rfl, rfl⟩

/-- `ρ′`. -/
theorem seed_ok (hp : (s4K v).pre σ) {s : State} (h : SI σ (fun i _ => 50 ≤ i) s) :
    WP isa (.block ((List.range 8).flatMap fun i => .mov .rax (.mem (at_ .rdi (8 * i))) :: bc i)) s
      (SI σ fun i _ => 50 ≤ i ∨ i < 8) := by
  refine WP.mono (wp_range_flatMap (M := isa) (fun r s => SI σ (fun i _ => 50 ≤ i ∨ i < r) s) (fun r s hr h => ?_)
    8 (Nat.le_refl _) s (h.mono fun _ _ _ _ h => h.resolve_right (Nat.not_lt_zero _))) fun _ h => h
  have hin : (⟨σ.gpr .rdi, 64⟩ : Region).Contains (σ.gpr .rdi + BitVec.ofNat 64 (8 * r)) 8 :=
    Offset.contains_base _ (by omega_using [hr]) (by omega_using [hr])
  refine wp_movm (a := σ.gpr .rdi + BitVec.ofNat 64 (8 * r)) (by rw [VG.Proof.MlKem.X86_64.ea_at, h.rdi])
    ⟨⟨σ.gpr .rdi, 64⟩, by rw [h.e.keep.2.1, hp.1]; simp, hin⟩ fun s₁ u₁ => WP.mono (bc_ok hp (i := r) (by omega_using [hr])
      (h.rax u₁.mem ⟨fun g hg => u₁.other g (by simpa using hg), u₁.rd, u₁.wr⟩) fun k _ => ?_)
      fun _ h => h.mono fun _ _ _ _ h => by omega_using [h]
  rw [u₁.gpr, h.e.frame.readW hin (by simpa using hp.2.2.1) (by decide)]
  refine lane_A0 (by omega_using [hr]) fun j hj => ?_
  rw [ifp (by omega_using [hr, hj]), B_lo (by omega_using [hr, hj]), byte_readW _ _ (by omega_using [hj]), Offset.add_add]

/-- `r + k`, a zero byte and the suffix. -/
theorem lane8_val {r k : Nat} (h : r + k < 256) : ∀ j < 8, (BitVec.ofNat 64 (r + (0x1f0000 + k))).extractLsb' (8 * j) 8 =
    if j = 0 then BitVec.ofNat 8 (r + k) else if j = 2 then 0x1f else 0 := by
  rw [show r + (0x1f0000 + k) = 0x1f0000 + (r + k) by omega_using []]
  generalize r + k = x at h
  revert x; decide +kernel

theorem rax8 {r k : Nat} {w : BitVec 64} (hw : (w.setWidth 32).toNat = r) (h : r + k < 256) :
    BitVec.setWidth 64 (BitVec.setWidth 32 w + BitVec.ofNat 32 (0x1f0000 + k)) =
      BitVec.ofNat 64 (r + (0x1f0000 + k)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, hw, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega_using [h]

theorem mid_ok (hp : (s4K v).pre σ) {s : State} (h : SI σ (fun i _ => 50 ≤ i ∨ i < 8) s) :
    WP isa (.block ((List.range 4).flatMap lane8)) s (SI σ fun i _ => 50 ≤ i ∨ i < 9) := by
  refine WP.mono (wp_range_flatMap (M := isa) (fun K s => SI σ (fun i k => 50 ≤ i ∨ i < 8 ∨ i = 8 ∧ k < K) s) (fun K s hK h => ?_)
    4 (Nat.le_refl _) s (h.mono fun _ _ _ _ h => by omega_using [h])) fun _ h => h.mono fun _ _ _ hk h => by omega_using [h, hk]
  have hr : rOf σ + K < 256 := by have := hp.2.2.2.2.2; omega_using [this, hK]
  refine WP.mono (WP.keep [.rax] (Q := fun s' => s'.mem = s.mem.writeW (at' σ (8192 + (256 + 8 * K))) (BitVec.ofNat 64 (rOf σ + (0x1f0000 + K))))
    (by
      have hin := in_out hp h.e.keep.2.2 (a := 8192 + (256 + 8 * K)) (n := 8) (by omega_using [hK])
      have ha : σ.gpr .rdx + BitVec.ofNat 64 8192 + BitVec.ofNat 64 (256 + 8 * K) = at' σ (8192 + (256 + 8 * K)) := Offset.add_add _ _ _
      unfold lane8
      xrun [h.e.r10, h.rsi, ha, hin, rax8 (w := σ.gpr .rsi) rfl hr]) (writesOnly_of (by rfl))) fun s' ⟨hm, hk⟩ => ?_
  obtain ⟨he, h1, h2, hd⟩ := h.write (e := 256 + 8 * K) (n := 8) (by omega_using [hK]) hm hk
  refine ⟨he, h1, h2, fun i hi k hk' h' => ?_⟩
  by_cases e : i = 8 ∧ k = K
  · obtain ⟨rfl, rfl⟩ := e
    rw [la_W, hm, show 32 * 8 + 8 * k = 256 + 8 * k from rfl, Mem.readW_writeW_self64]
    refine (lane_A0 (by decide) fun j hj => ?_).symm
    rw [lane8_val hr j hj]
    rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | h2
    · exact (B_hi (σ := σ) (k := k)).1.symm
    · exact (B_hi (σ := σ) (k := k)).2.symm
    · rw [ifn (show ¬ 8 * 8 + j < 66 by omega_using [h2]), ifn (show ¬ 8 * 8 + j = 135 by omega_using [hj]),
        ifn (show ¬ j = 0 by omega_using [h2])]
      by_cases e2 : j = 2
      · rw [ifp e2, ifp (by omega_using [e2])]
      · rw [ifn e2, ifn (by omega_using [e2])]
  · exact hd i hi k hk' (by omega_using [h', e]) (by omega_using [hk', hK, e])

theorem zero_val {i k : Nat} (h9 : 9 ≤ i) (hi : i < 25) (h : i ≠ 16) : V σ i k = 0 :=
  lane_A0 hi fun j hj => by
    rw [ifn (by omega_using [h9]), ifn (by omega_using [h9]), ifn (by omega_using [h, hj])]
    exact BitVec.extractLsb'_zero

theorem zeros_ok (hp : (s4K v).pre σ) {s : State} (h : SI σ (fun i _ => 50 ≤ i ∨ i < 9) s) (is : List Instr) {Q : State → Prop}
    (kont : ∀ s', SI σ (fun i _ => 50 ≤ i ∨ i < 25 ∧ i ≠ 16) s' → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.Sha3.X86_64.X4.vb .vpxor .xmm0 .xmm0 .xmm0 ::
      ((List.range 15).flatMap (fun j => [st .r10 (zLane j) .xmm0]) ++ is))) s Q := by
  refine wp_vxor fun s₁ u₁ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (fun r s => SI σ (fun i _ => 50 ≤ i ∨ i < 9 ∨ ∃ j < r, i = zLane j) s ∧
      ∀ k < 4, q4 s .xmm0 k = 0) (fun r s hr h => ?_) 15 (Nat.le_refl _) s₁
    ⟨(h.rax u₁.mem ⟨fun _ _ => by rw [u₁.gpr], u₁.rd, u₁.wr⟩).mono fun _ _ _ _ h => by
      rcases h with h | h | ⟨_, h, _⟩
      exacts [.inl h, .inr h, absurd h (Nat.not_lt_zero _)], fun k hk => by rw [u₁.val k hk, BitVec.xor_self]; rfl⟩)
    fun s' h' => kont s' (h'.1.mono fun i _ _ _ h => by
      rcases h with h | ⟨h, h16⟩
      · exact .inl h
      · by_cases h9 : i < 9
        · exact .inr (.inl h9)
        · refine .inr (.inr ?_)
          by_cases h7 : i < 16
          · exact ⟨i - 9, by omega_using [h7], by rw [zLane, ifp (by omega_using [h7])]; omega_using [h9]⟩
          · exact ⟨i - 10, by omega_using [h], by rw [zLane, ifn (by omega_using [h7, h16])]; omega_using [h7]⟩)
  have hz : 9 ≤ zLane r ∧ zLane r < 25 ∧ zLane r ≠ 16 := by
    unfold zLane; split <;> rename_i h7 <;> omega_using [hr, h7]
  refine st_ok hp (i := zLane r) (by omega_using [hz]) h.1 (fun k hk => by rw [h.2 k hk, zero_val hz.1 hz.2.1 hz.2.2]) fun s' h' hq =>
    wp_nil ⟨h'.mono fun i _ k _ hd => ?_, fun k hk => by rw [hq, h.2 k hk]⟩
  rcases hd with hd | hd | ⟨j, hj, e⟩
  · exact .inl (.inl hd)
  · exact .inl (.inr (.inl hd))
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact .inl (.inr (.inr ⟨j, hj, e⟩))
    · exact .inr e

theorem last_val : ∀ j < 8, (0x8000000000000000 : BitVec 64).extractLsb' (8 * j) 8 =
    if 8 * 16 + j < 66 then (0 : Byte) else if 8 * 16 + j = 66 then 0x1f else if 8 * 16 + j = 135 then 0x80 else 0 := by decide

/-- The padded seeds and the round constants. -/
theorem setup_ok (hp : (s4K v).pre σ) : WP isa (.block (pro ++ rcTable .r10 50 ++ setup)) σ (SI σ fun i _ => 50 ≤ i ∨ i < 25) := by
  rw [List.append_assoc, WP.block_append_iff]
  refine WP.mono (WP.keep [.r10, .r11] (Q := fun s => s.mem = σ.mem ∧ s.gpr .r10 = at' σ 8192 ∧ s.gpr .r11 = σ.gpr .rdx)
    (by unfold pro oW; xrun [(by decide : BitVec.signExtend 64 (BitVec.ofNat 32 8192) = BitVec.ofNat 64 8192)]) (by rfl))
    fun s ⟨⟨hm, h10, h11⟩, hk⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (rc_ok hp ⟨⟨hk.mono (by decide), by rw [hm]; exact Frame.refl _ _, h10, h11⟩, hk.gpr (by decide), hk.gpr (by decide),
    fun _ _ _ _ h => h.elim⟩) fun s₁ h₁ => ?_
  unfold setup
  rw [List.append_assoc, List.append_assoc, WP.block_append_iff]
  refine WP.mono (seed_ok hp h₁) fun s₂ h₂ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (mid_ok hp h₂) fun s₃ h₃ => ?_
  rw [List.cons_append]
  refine zeros_ok hp h₃ _ fun s₄ h₄ => wp_movi64 fun s₅ u₅ => WP.mono (bc_ok hp (i := 16) (by decide)
    (h₄.rax u₅.mem ⟨fun g hg => u₅.other g (by simpa using hg), u₅.rd, u₅.wr⟩) fun k _ => ?_)
      fun _ h => h.mono fun _ _ _ _ h => by omega_using [h]
  rw [u₅.gpr]
  refine lane_A0 (by decide) fun j hj => ?_
  rw [last_val j hj, ifn (show ¬ 8 * 16 + j < 66 by omega_using []), ifn (show ¬ 8 * 16 + j < 66 by omega_using [])]

/-! ## Copying lanes of the states -/

theorem at'_add (a b : Nat) : at' σ a + BitVec.ofNat 64 b = at' σ (a + b) := Offset.add_add _ _ _

/-- Where `copy` writes. -/
def cR (σ : State) (e n : Nat) : List Region := (List.range 4).map fun k => ⟨at' σ (e + 2048 * k), 8 * n⟩

theorem cR_disj {e n a l : Nat} (h : ∀ k < 4, a + l ≤ e + 2048 * k ∨ e + 2048 * k + 8 * n ≤ a) (ha : a + l ≤ 10560)
    (hn : e + 8 * n ≤ 2048) : ∀ r ∈ cR σ e n, Region.Disjoint ⟨at' σ a, l⟩ r := by
  intro r hr
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
  rw [List.mem_range] at hk
  exact Offset.disjoint _ (h k hk) (by omega_using [ha]) (by omega_using [hn, hk])

theorem cR_sub {e n : Nat} (hn : e + 8 * n ≤ 2048) : ∀ r ∈ cR σ e n, Region.Sub r (outR σ) := by
  intro r hr
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
  rw [List.mem_range] at hk
  exact Offset.sub_base _ (by omega_using [hn, hk])

/-- Lane `i` of state `k`, and where it goes. -/
abbrev src (σ : State) (i k : Nat) : Addr := at' σ (8192 + (32 * i + 8 * k))
abbrev dstA (σ : State) (e i k : Nat) : Addr := at' σ (e + 2048 * k + 8 * i)

/-- In `copy`'s loop, with the lanes `D` copied. -/
structure CI (σ s₀ : State) (e n : Nat) (D : Nat → Nat → Prop) (s : State) : Prop where
  keep : Keep [.rax, .rcx, .rsi, .rdi] s₀ s
  frame : Frame (cR σ e n) s₀.mem s.mem
  done : ∀ i < n, ∀ k < 4, D i k → s.mem.readW (dstA σ e i k) 64 = s₀.mem.readW (src σ i k) 64

theorem copy1_ok (hp : (s4K v).pre σ) {s₀ : State} (hw : s₀.wr = σ.wr) {e n : Nat} (hn : e + 8 * n ≤ 2048) {i : Nat} (hi : i < n)
    (hn' : n ≤ 25) {s : State} (h : CI σ s₀ e n (fun j _ => j < i) s) (hdi : s.gpr .rdi = at' σ (8192 + 32 * i)) (hsi : s.gpr .rsi = at' σ (e + 8 * i)) :
    WP isa (.block ((List.range 4).flatMap fun k => [.mov .rax (.mem (at_ .rdi (8 * k))), .store (at_ .rsi (2048 * k)) .rax])) s fun s' =>
      CI σ s₀ e n (fun j _ => j < i + 1) s' ∧ s'.gpr .rdi = s.gpr .rdi ∧ s'.gpr .rsi = s.gpr .rsi ∧ s'.gpr .rcx = s.gpr .rcx := by
  refine WP.mono (wp_range_flatMap (M := isa) (fun K t => CI σ s₀ e n (fun j k => j < i ∨ j = i ∧ k < K) t ∧ t.gpr .rdi = s.gpr .rdi ∧
      t.gpr .rsi = s.gpr .rsi ∧ t.gpr .rcx = s.gpr .rcx) (fun K t hK ⟨h, h1, h2, h3⟩ => ?_) 4 (Nat.le_refl _) s
    ⟨⟨h.keep, h.frame, fun j hj k hk hd => h.done j hj k hk (hd.resolve_right fun h => Nat.not_lt_zero _ h.2)⟩, rfl, rfl, rfl⟩)
    fun t ⟨h, h'⟩ => ⟨⟨h.keep, h.frame, fun j hj k hk hd => h.done j hj k hk (by omega_using [hd, hk])⟩, h'⟩
  have hwt : t.wr = σ.wr := h.keep.2.2.trans hw
  refine wp_movm (a := src σ i K) (by rw [VG.Proof.MlKem.X86_64.ea_at, h1, hdi, at'_add, Nat.add_assoc])
    (in_out' hp hwt (by omega_using [hi, hn', hK])) fun t₁ u₁ => wp_store (a := dstA σ e i K)
      (by rw [VG.Proof.MlKem.X86_64.ea_at, u₁.other _ (by decide), h2, hsi, at'_add, Nat.add_right_comm])
      (by rw [u₁.wr]; exact in_out hp hwt (by omega_using [hi, hn, hK])) fun t₂ g m r w => wp_nil ?_
  have hsrc : t.mem.readW (src σ i K) 64 = s₀.mem.readW (src σ i K) 64 :=
    h.frame.readW (Region.contains_self _ _) (cR_disj (fun k hk => .inr (by omega_using [hn, hk])) (by omega_using [hi, hn', hK]) hn) (by decide)
  rw [u₁.gpr, hsrc, u₁.mem] at m
  have hk2 : Keep [.rax] t t₂ := ⟨fun x hx => by rw [g, u₁.other x (by simpa using hx)], r.trans u₁.rd, w.trans u₁.wr⟩
  refine ⟨⟨(h.keep.trans hk2).mono (by simp), ?_, fun j hj k hk hd => ?_⟩, ?_, ?_, ?_⟩
  · rw [m]
    exact h.frame.writeW (List.mem_map_of_mem (List.mem_range.mpr hK)) _ (Offset.contains _ (by omega_using []) (by omega_using [hi]) (by omega_using [hn, hK]))
  · by_cases e' : j = i ∧ k = K
    · rw [m, e'.1, e'.2, Mem.readW_writeW_self64]
    · rw [m, Mem.readW_writeW_sep (Offset.sep _ (by omega_using [e', hn, hj, hi, hk, hK]) (by omega_using [hn, hj, hk]) (by omega_using [hn, hi, hK])) (by decide)]
      exact h.done j hj k hk (by omega_using [hd, e'])
  all_goals rw [g, u₁.other _ (by decide)]; assumption

theorem copy_ok (hp : (s4K v).pre σ) {dst : Reg} (hd : dst ≠ .rdi) {e n : Nat} (hn : e + 8 * n ≤ 2048) (h0 : 0 < n) (hn' : n ≤ 25)
    {s : State} (h : E σ s) (hdst : s.gpr dst = at' σ e) : WP isa (copy dst n) s (CI σ s e n fun _ _ => True) := by
  have hcx0 : BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega_using [hn']
  refine WP.seq (WP.mono (WP.keep [.rdi, .rsi, .rcx] (Q := fun t => t.mem = s.mem ∧ t.gpr .rdi = at' σ 8192 ∧ t.gpr .rsi = at' σ e ∧
    t.gpr .rcx = BitVec.ofNat 64 n) (by
      xrun [h.r10, hdst, hd]
      exact hcx0) (by rfl)) fun t ⟨⟨hm, hdi, hsi, hcx⟩, hk⟩ => ?_)
  refine wp_countdown (N := n) (cnt := .rcx) (by omega_using [hn']) h0 (fun i u => CI σ s e n (fun j _ => j < i) u ∧
    u.gpr .rdi = at' σ (8192 + 32 * i) ∧ u.gpr .rsi = at' σ (e + 8 * i)) (fun i hi u ⟨hc, h1, h2⟩ hcnt => ?_)
    (fun u ⟨hc, _⟩ => ⟨hc.keep, hc.frame, fun j hj k hk _ => hc.done j hj k hk hj⟩)
    ⟨⟨hk.mono (by decide), by rw [hm]; exact Frame.refl _ _, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩, hdi, hsi⟩ hcx
  rw [WP.block_append_iff]
  refine WP.mono (copy1_ok hp h.keep.2.2 hn hi hn' hc h1 h2) fun u₁ ⟨hc₁, e1, e2, e3⟩ => ?_
  refine WP.mono (WP.keep [.rdi, .rsi, .rcx] (Q := fun t => t.mem = u₁.mem ∧ t.gpr .rdi = at' σ (8192 + 32 * (i + 1)) ∧ t.gpr .rsi = at' σ (e + 8 * (i + 1)) ∧
    t.gpr .rcx = u₁.gpr .rcx - 1 ∧ t.zf = some (u₁.gpr .rcx - 1 == 0)) (by
      xrun [e1, e2, h1, h2, Nat.mul_add, Nat.add_assoc]
      exact ⟨at'_add _ 32, at'_add _ 8⟩) (by rfl)) fun t' ⟨⟨hm', a1, a2, a3, a4⟩, hk'⟩ => ?_
  exact ⟨⟨⟨(hc₁.keep.trans hk').mono (by simp), by rw [hm']; exact hc₁.frame, by rw [hm']; exact hc₁.done⟩, a1, a2⟩, by rw [a3, e3], by rw [a4, e3]⟩

/-! ## The two blocks of output -/

/-- After `n` permutations, each with its block of output. -/
structure SQ (σ : State) (n : Nat) (s : State) : Prop where
  e : E σ s
  r8 : s.gpr .r8 = at' σ (840 + 136 * n)
  rc : ∀ r < 24, ∀ k < 4, s.mem.readW (la (at' σ 9792) r k) 64 = RC r
  lanes : Lanes4 s.mem (at' σ 8192) fun k => iterF n (A0 (B σ k))
  out : ∀ j < n, ∀ i < 17, ∀ k < 4, s.mem.readW (dstA σ (840 + 136 * j) i k) 64 = (iterF (j + 1) (A0 (B σ k)))[i]!

theorem la_at' (a i k : Nat) : la (at' σ a) i k = at' σ (a + (32 * i + 8 * k)) := at'_add _ _

theorem pre4 (hp : (s4K v).pre σ) {s : State} (hw : s.wr = σ.wr)
    (hrc : ∀ r < 24, ∀ k < 4, s.mem.readW (la (at' σ 9792) r k) 64 = RC r) : Pre4 s (at' σ 8192) (at' σ 8992) (at' σ 9792) :=
  ⟨fun i _ => by rw [at'_add]; exact in_out hp hw (by omega_arith),
    fun i _ => by rw [at'_add]; exact in_out hp hw (by omega_arith),
    fun r _ => by rw [at'_add]; exact in_out' hp hw (by omega_arith),
    Offset.disjoint _ (by decide) (by decide) (by decide), Offset.disjoint _ (by decide) (by decide) (by decide),
    Offset.disjoint _ (by decide) (by decide) (by decide), hrc⟩

theorem iter_ok {fast : Bool} (hp : (s4K v).pre σ) {n : Nat} (hn : n < 2) {s : State} (h : SQ σ n s) :
    WP isa (.seq (.block permArgs) (.seq (permute4 fast) (.seq (copy .r8 17)
      (.block [.alu .add .r8 (.imm 136), .alu .sub .r9 (.imm 1)])))) s fun s' => SQ σ (n + 1) s' ∧ s'.gpr .r9 = s.gpr .r9 - 1 ∧
        s'.zf = some (s.gpr .r9 - 1 == 0) := by
  refine WP.seq (WP.mono (WP.keep [.rdi, .rsi, .rdx, .rcx] (Q := fun t => t.mem = s.mem ∧ t.gpr .rdi = at' σ 8192 ∧ t.gpr .rsi = at' σ 8992 ∧
    t.gpr .rdx = at' σ 9792 ∧ t.gpr .rcx = at' σ 10560) (by
      unfold permArgs
      xrun [h.e.r10]
      exact ⟨at'_add _ 800, at'_add _ 1600, at'_add _ 2368⟩) (by rfl)) fun s₁ ⟨⟨hm, hdi, hsi, hdx, hcx⟩, k₁⟩ => ?_)
  refine WP.seq (WP.mono (permute4_ok (fast := fast) (A := fun k => iterF n (A0 (B σ k))) (pre4 hp (k₁.2.2.trans h.e.keep.2.2) (by rw [hm]; exact h.rc))
    hdi hsi hdx (by rw [hcx, at'_add]) (by rw [hm]; exact h.lanes)) fun s₂ ⟨hl, hf, hrd₂, hwr₂, _, hg⟩ => ?_)
  rw [hm] at hf
  have k₂ : Keep [.rax, .rcx, .rdx, .rsi, .rdi] s s₂ := ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [hg r hr.1 hr.2.2.1, k₁.gpr (by simp [hr])], hrd₂.trans k₁.2.1, hwr₂.trans k₁.2.2⟩
  have he₂ : E σ s₂ := h.e.step k₂ (by decide) (by decide) (by decide) hf (by
    simpa using ⟨Offset.sub_base _ (by decide), Offset.sub_base _ (by decide)⟩)
  have hfr : ∀ {a : Nat}, a + 8 ≤ 8192 ∨ 9792 ≤ a → a + 8 ≤ 10560 → s₂.mem.readW (at' σ a) 64 = s.mem.readW (at' σ a) 64 := fun h1 h2 =>
    hf.readW (Region.contains_self _ _) (by simpa using ⟨Offset.disjoint (σ.gpr .rdx) (by omega_using [h1]) (by omega_using [h2]) (by decide),
      Offset.disjoint (σ.gpr .rdx) (by omega_using [h1]) (by omega_using [h2]) (by decide)⟩) (by decide)
  have h8 : s₂.gpr .r8 = at' σ (840 + 136 * n) := (k₂.gpr (by decide)).trans h.r8
  refine WP.seq (WP.mono (copy_ok hp (by decide) (n := 17) (by omega_using [hn]) (by decide) (by decide) he₂ h8) fun s₃ hc => ?_)
  have hfc : ∀ {a : Nat}, 8192 ≤ a ∨ (∃ k < 4, 2048 * k ≤ a ∧ a + 8 ≤ 2048 * k + 840 + 136 * n) → a + 8 ≤ 10560 →
      s₃.mem.readW (at' σ a) 64 = s₂.mem.readW (at' σ a) 64 := fun h1 h2 =>
    hc.frame.readW (Region.contains_self _ _) (cR_disj (fun k hk => by omega_using [h1, hk, hn]) (by omega_using [h2]) (by omega_using [hn])) (by decide)
  refine WP.mono (WP.keep [.r8, .r9] (Q := fun t => t.mem = s₃.mem ∧ t.gpr .r8 = at' σ (840 + 136 * (n + 1)) ∧ t.gpr .r9 = s₃.gpr .r9 - 1 ∧
    t.zf = some (s₃.gpr .r9 - 1 == 0)) (by
      xrun [hc.keep.gpr (show Reg.r8 ∉ _ by decide), h8]
      exact at'_add _ 136) (by rfl)) fun s₄ ⟨⟨hm₄, a1, a2, a3⟩, k₄⟩ => ?_
  have h9 : s₃.gpr .r9 = s.gpr .r9 := (hc.keep.gpr (by decide)).trans (k₂.gpr (by decide))
  refine ⟨⟨(he₂.step hc.keep (by decide) (by decide) (by decide) hc.frame (cR_sub (by omega_using [hn]))).keep' k₄ (by decide) (by decide) (by decide) hm₄,
    a1, fun r hr k hk => ?_, fun i hi k hk => ?_, fun j hj i hi k hk => ?_⟩, by rw [a2, h9], by rw [a3, h9]⟩
  · rw [hm₄, la_at', hfc (.inl (by omega_using [])) (by omega_using [hr, hk]), hfr (.inr (by omega_using [])) (by omega_using [hr, hk]), ← la_at']
    exact h.rc r hr k hk
  · rw [hm₄, la_at', hfc (.inl (by omega_using [])) (by omega_using [hi, hk]), ← la_at', hl i hi k hk]
    exact (congrArg (·[i]!) (iterF_succ n _)).symm
  · rw [hm₄]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [hfc (.inr ⟨k, hk, by omega_using [], by omega_using [hj, hi]⟩) (by omega_using [hj, hi, hk, hn]),
        hfr (.inl (by omega_using [hj, hi, hk, hn])) (by omega_using [hj, hi, hk, hn])]
      exact h.out j hj i hi k hk
    · rw [hc.done i hi k hk trivial, src, ← la_at', hl i (by omega_using [hi]) k hk, iterF_succ]

theorem start_ok (hp : (s4K v).pre σ) {s : State} (h : SI σ (fun i _ => 50 ≤ i ∨ i < 25) s) {fast : Bool} : WP isa (squeeze2 (permute4 fast)) s (SQ σ 2) := by
  refine WP.seq (WP.mono (WP.keep [.r8, .r9] (Q := fun t => t.mem = s.mem ∧ t.gpr .r8 = at' σ 840 ∧ t.gpr .r9 = BitVec.ofNat 64 2)
    (by xrun [h.e.r11]; rfl) (by rfl)) fun s₁ ⟨⟨hm, h8, h9⟩, hk⟩ => ?_)
  refine wp_countdown (N := 2) (cnt := .r9) (by decide) (by decide) (SQ σ) (fun n hn t ht _ => iter_ok hp hn ht) (fun _ h => h)
    ⟨h.e.keep' hk (by decide) (by decide) (by decide) hm, h8, fun r hr k hk => ?_, fun i hi k hk => ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩ h9
  · rw [hm, la_at', show 9792 + (32 * r + 8 * k) = 8192 + (32 * (50 + r) + 8 * k) by omega_using [], ← la_at',
      h.row (50 + r) (by omega_using [hr]) k hk (.inl (by omega_using [])), V, ifn (by omega_using []), Nat.add_sub_cancel_left]
  · rw [hm, h.row i (by omega_using [hi]) k hk (.inr hi), V, ifp hi]; rfl

/-! ## The function -/

theorem bytes_of_lanes {m : Mem} {a : Addr} {A : Spec.Sha3.State} {n : Nat} (hn : n ≤ 25)
    (h : ∀ i < n, m.readW (a + BitVec.ofNat 64 (8 * i)) 64 = A[i]!) {q : Nat} (hq : q < 8 * n) : m (a + BitVec.ofNat 64 q) = byteOf A q := by
  have e : q = 8 * (q / 8) + q % 8 := by omega_using []
  rw [e, byteOf_eq _ (by omega_using [hq, hn]) (by omega_using []), ← getElem!_eq _ (by omega_using [hq, hn]), ← h _ (by omega_using [hq]),
    byte_readW _ _ (by omega_using []), Offset.add_add]

theorem started {s s' : State} (h : SQ σ 2 s) (hc : CI σ s 0 25 (fun _ _ => True) s') {k : Nat} (hk : k < 4) :
    Started s'.mem (σ.gpr .rdx + BitVec.ofNat 64 (2048 * k)) (B σ k) := by
  refine ⟨?_, ?_⟩
  · refine List.ext_getElem (by rw [VG.Proof.Sha3.bytesAt_length, VG.Proof.MlDsa.Sample.H_length]) fun p hp1 hp2 => ?_
    rw [VG.Proof.Sha3.bytesAt_length] at hp1
    have e2 := H_getD (B σ k) hp1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp2, Option.getD_some] at e2
    rw [e2]
    have e : p = 136 * (p / 136) + p % 136 := by omega_using []
    have hq : p % 136 < 136 := by omega_using []
    have hn : p / 136 < 2 := by omega_using [hp1]
    have hb := bytes_of_lanes (m := s'.mem) (a := at' σ (840 + 136 * (p / 136) + 2048 * k)) (n := 17) (A := iterF (p / 136 + 1) (A0 (B σ k))) (by decide)
      (fun i hi => by
        rw [at'_add, hc.frame.readW (Region.contains_self _ _) (cR_disj (fun k' hk' => by omega_using [hk, hk', hi, hn]) (by omega_using [hi, hk, hn]) (by decide)) (by decide)]
        exact h.out _ hn i hi k hk) (q := p % 136) (by omega_using [])
    simp only [bytesAt, List.getElem_map, List.getElem_range, Offset.add_add]
    refine Eq.trans ?_ (hb.trans ((sByte_A0 (B_length k) hq).symm.trans (congrArg (sByte (B σ k)) e.symm)))
    rw [at'_add]
    exact congrArg (fun q => s'.mem (σ.gpr .rdx + BitVec.ofNat 64 q)) (by omega_using [])
  · refine VG.Proof.Sha3.ext_bytes fun q hq => ?_
    rw [VG.Proof.Sha3.byteOf_stateAt _ _ hq]
    refine (bytes_of_lanes (n := 25) (A := iterF 2 (A0 (B σ k))) (by decide) (fun i hi => ?_) hq).trans (congrArg (byteOf · q) (congrArg (iterF 1) (padded_A0 (B_length k)).symm))
    rw [Offset.add_add]
    refine (show _ = s'.mem.readW (dstA σ 0 i k) 64 by rw [dstA, Nat.zero_add]).trans ((hc.done i hi k hk trivial).trans ?_)
    rw [src, ← la_at']
    exact h.lanes i hi k hk

theorem end_ok {s : State} : WP isa (.block [.vop .vzeroupper, .mov32 .rax (.imm 1)]) s fun t => (t.mem = s.mem ∧ t.gpr .rax = 1) ∧ Keep [.rax] s t :=
  WP.keep _ (by xrun; rfl) (by rfl)

theorem correctI {fast : Bool} (σ : State) (hp : (s4K true).pre σ) :
    ∃ t s', Exec isa (streams4I fast) σ t s' ∧ abiPreserved σ s' ∧ (s4K true).post σ s' := by
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (setup_ok hp) fun s₁ h₁ => WP.seq (WP.mono (start_ok (fast := fast) hp h₁) fun s₂ h₂ =>
    WP.seq (WP.mono (copy_ok hp (by decide) (e := 0) (n := 25) (by decide) (by decide) (by decide) h₂.e (by rw [h₂.e.r11, at', BitVec.add_zero]))
      fun s₃ h₃ => WP.mono end_ok
        fun s₄ ⟨⟨hm, ha⟩, k₄⟩ => (⟨⟨by rw [ha]; rfl, fun _ k hk => by rw [hm]; exact started h₂ h₃ hk⟩,
          gprPreserved_of ((h₂.e.keep.trans h₃.keep).trans k₄) (by decide)
            ((h₂.e.frame.trans (h₃.frame.sub fun r hr => ⟨outR σ, List.mem_singleton_self _, cR_sub (by decide) r hr⟩)).trans
              (by rw [hm]; exact Frame.refl _ _)) (by simpa using hp.2.2.2.1)⟩ : (s4K true).post σ s₄ ∧ gprPreserved σ s₄))))
  exact ⟨t, s', he, abiPreserved_of_exec (by cases fast <;> decide +kernel) he hF.2, hF.1⟩

theorem correct_base (σ : State) : ∃ t s', Exec isa streams4 σ t s' ∧ abiPreserved σ s' ∧ (s4K false).post σ s' := by
  obtain ⟨t, s', he, hF⟩ := WP.keep [.rax] (Q := fun t => t.mem = σ.mem ∧ t.gpr .rax = 0) (show WP isa streams4 σ _ by unfold streams4; xrun) (by rfl)
  exact ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he (gprPreserved_of hF.2 (by decide) (ws := [])
    (by rw [hF.1.1]; exact Frame.refl _ _) (by simp)), by rw [hF.1.2]; rfl, fun h => nomatch h⟩

theorem agree {v : Bool} (s₁ s₂ : State) (_ : (s4K v).pre s₁) (_ : (s4K v).pre s₂) (hq : (s4K v).pub s₁ s₂) :
    X86_64.Taint.Agree (X86_64.Taint.ofRegs [.rdi, .rdx]) s₁ s₂ :=
  X86_64.Taint.agree_ofRegs fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [hq.1, hq.2.2.1]

theorem ctI {fast v : Bool} : ConstantTime isa (s4K v).pre (s4K v).pub (streams4I fast) := by
  cases fast <;> exact VG.Taint.constantTime (A := X86_64.taint) _ agree (by taint_decide)

theorem ct_base {v : Bool} : ConstantTime isa (s4K v).pre (s4K v).pub streams4 :=
  VG.Taint.constantTime (A := X86_64.taint) _ agree (by taint_decide)

theorem inline_eq (fast : Bool) : (streams4Avx2 fast).inline = streams4I fast := rfl

theorem inlineOk (fast : Bool) : (streams4Avx2 fast).InlineOk = true := by cases fast <;> decide +kernel

theorem correct {fast : Bool} : ∀ σ, (s4K true).clear.pre σ → ∃ t s', Exec isa (streams4Avx2 fast) σ t s' ∧ abiPreserved σ s' ∧ (s4K true).post σ s' :=
  ok_of_inline (inlineOk fast) (by rw [inline_eq]; exact correctI) fun σ b hv u hp hc h => ⟨h.1, fun ht k hk => (h.2 ht k hk).congr fun q hq => by
    rw [at'_add]
    exact State.patch_mem fun hx => hc (outR σ) (by rw [hp.2.1]; simp) _
      (Offset.contains_base _ (by omega_using [hk, hq]) (by omega_using [hk, hq])) hx⟩

theorem ct {fast : Bool} : ConstantTime isa (s4K true).clear.pre (s4K true).pub (streams4Avx2 fast) :=
  ct_of_inline (inlineOk fast) (fun s hs => by
    rw [inline_eq]
    obtain ⟨t, s', he, _⟩ := correctI (fast := fast) s hs
    exact ⟨t, s', he⟩) (fun _ _ h => h.2.2.2) (by rw [inline_eq]; exact ctI)

/-- A state satisfying the precondition. -/
def sat4 : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rdx => 0x4000 | .rsp => 0x2000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 64⟩]
  wr := [⟨0x4000, 10560⟩]

theorem verified_of {v : Bool} {c : Prog isa} (hc : ∀ σ, (s4K v).clear.pre σ → ∃ t s', Exec isa c σ t s' ∧ abiPreserved σ s' ∧ (s4K v).post σ s')
    (ht : ConstantTime isa (s4K v).clear.pre (s4K v).pub c) : Verified X86_64.target c (streams4Contract v X86_64.abi 8) :=
  Verified.of_correct (k := (s4K v).clear) hc ht
    { pre := by
        intro s h
        refine ⟨?_, Sig.clear_of_pre h⟩
        sig_pre [streams4Contract, streams4Sig, s4K, X86_64.abi, X86_64.argRegs] at h
        sig_split h
        rename_i h1 h2 h3 _ h5 _ _ _ h7
        exact ⟨h1, h2, h3, h5, h7, Nat.add_le_add_right h 4⟩
      post := by
        intro s s' _ h
        sig_post [streams4Contract, streams4Sig, s4K, X86_64.abi, X86_64.argRegs]
        exact h
      pub := by
        intro s₁ s₂ _ _ h
        sig_pub [streams4Contract, streams4Sig, s4K, X86_64.abi, X86_64.argRegs] at h
        obtain ⟨hsp, hdi, hsi, hdx⟩ := h
        exact ⟨hdi, hsi, hdx, hsp⟩
      sat := by sig_implies_sat [streams4Contract, streams4Sig, s4K, X86_64.abi, X86_64.argRegs] [sat4] using sat4 }

theorem streams4Avx2_verified {fast : Bool} : Verified X86_64.target (streams4Avx2 fast) (streams4Contract true X86_64.abi 8) :=
  verified_of correct ct

theorem streams4_verified : Verified X86_64.target streams4 (streams4Contract false X86_64.abi 8) :=
  verified_of (fun σ _ => correct_base σ) (fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ => ct_base s₁ s₂ t₁ t₂ s₁' s₂' h₁.1 h₂.1)

end VG.Proof.MlDsa.X86_64.Streams4

end

/-! ### `MlDsa.X86_64.Arith.AddSub`, which this module and modules that import it used -/

section

/-!
# ML-DSA on x86-64: `vg_mldsa_add` and `vg_mldsa_sub`

Each iteration of the loop stores four coefficients to `f` (`addBody_ok`,
`subBody_ok`), each `csubL` of the sum (`caddL` of the difference), whose
value is `addD_toNat` (`subD_toNat`); the loop leaves `f` with all 256
(`AddSub.fn_ok`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Arith

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith
open VG.Proof.MlDsa.Arith
open VG.Proof.MlKem.X86_64 (writesIn writesOnly_of Keep WP.keep writesOnly gprPreserved_of ifp ifn ptr_step GOnly wp_rcxLoop xmm_setXmm
  add_ofNat_zero)
open VG.Impl.MlKem.X86_64 (xb xmov)
open VG.Spec.MlDsa (q n Poly Zq)
open VG.Proof.MlDsa (coeffAt polyAt Reduced PolyIs)

/-! ## Four coefficients -/

/-- What an iteration of `add` stores. -/
def addV (x y : BitVec 128) : BitVec 128 := csubV (XBinOp.eval .paddd x y)

/-- What an iteration of `sub` stores. -/
def subV (x y : BitVec 128) : BitVec 128 := caddV (XBinOp.eval .psubd x y)

theorem dword_addV (x y : BitVec 128) {i : Nat} (hi : i < 4) :
    dword (addV x y) i = csubL (dword x i + dword y i) := by
  rw [addV, dword_csubV _ hi, dword_paddd _ _ hi]

theorem dword_subV (x y : BitVec 128) {i : Nat} (hi : i < 4) :
    dword (subV x y) i = caddL (dword x i - dword y i) := by
  rw [subV, dword_caddV _ hi, dword_psubd _ _ hi]

/-- The body of `add` or `sub`: the store of `F x y` of the vectors at `rdi`
and `rsi`, and the counts. -/
theorem accBody_ok {op : XBinOp} {fix : List Instr} {F : BitVec 128 → BitVec 128 → BitVec 128}
    (hF : ∀ (s : State), s.xmm .xmm15 = qV →
      WP isa (.block (xb op .xmm0 .xmm1 :: fix)) s fun s' =>
        s'.xmm .xmm0 = F (s.xmm .xmm0) (s.xmm .xmm1) ∧ s'.gpr = s.gpr ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧
          s'.wr = s.wr ∧ s'.xmm .xmm15 = qV)
    (s : State) (hq : s.xmm .xmm15 = qV) (h1 : InRegions (s.rd ++ s.wr) (s.gpr .rdi) 16)
    (h2 : InRegions (s.rd ++ s.wr) (s.gpr .rsi) 16) (h3 : InRegions s.wr (s.gpr .rdi) 16) :
    WP isa (.block (([.movdquLoad .xmm0 (at_ .rdi 0), .movdquLoad .xmm1 (at_ .rsi 0)] : List Instr) ++
        ((xb op .xmm0 .xmm1 :: fix) ++ (accTail ++ ([.alu .sub .rcx (.imm 1)] : List Instr))))) s fun s' =>
      s'.mem = s.mem.writeW (s.gpr .rdi) (F (s.mem.readW (s.gpr .rdi) 128) (s.mem.readW (s.gpr .rsi) 128)) ∧
        s'.gpr .rdi = s.gpr .rdi + 16 ∧ s'.gpr .rsi = s.gpr .rsi + 16 ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧
        s'.zf = some (s.gpr .rcx - 1 == 0) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.xmm .xmm15 = qV ∧
        Keep [.rdi, .rsi, .rcx] s s' := by
  rw [WP.block_append_iff]
  vrund [h1, h2]
  rw [show Instr.xop (.bin op .xmm0 .xmm1) :: (fix ++ (accTail ++ [.alu .sub .rcx (.imm 1)])) =
    (xb op .xmm0 .xmm1 :: fix) ++ (accTail ++ ([.alu .sub .rcx (.imm 1)] : List Instr)) from rfl,
    WP.block_append_iff]
  refine WP.mono (hF _ (by simp only [xmm_setXmm, reduceCtorEq, ite_false]; exact hq))
    fun s2 ⟨h0, g2, m2, r2, w2, q2⟩ => ?_
  simp only [accTail]
  vrund [g2, m2, r2, w2, h3, h0, q2]
  refine ⟨fun r hr => ?_, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr.1, hr.2.1, hr.2.2, ite_false]

theorem addFix_ok (s : State) (hq : s.xmm .xmm15 = qV) :
    WP isa (.block (xb .paddd .xmm0 .xmm1 :: vcsub .xmm0 .xmm2)) s fun s' =>
      s'.xmm .xmm0 = addV (s.xmm .xmm0) (s.xmm .xmm1) ∧ s'.gpr = s.gpr ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧
        s'.wr = s.wr ∧ s'.xmm .xmm15 = qV := by
  simp only [vcsub, vcadd, xmov, xb]
  vrun [eval_movdqa]
  rw [hq]
  exact ⟨rfl, trivial, trivial, trivial, trivial, rfl⟩

theorem subFix_ok (s : State) (hq : s.xmm .xmm15 = qV) :
    WP isa (.block (xb .psubd .xmm0 .xmm1 :: vcadd .xmm0 .xmm2)) s fun s' =>
      s'.xmm .xmm0 = subV (s.xmm .xmm0) (s.xmm .xmm1) ∧ s'.gpr = s.gpr ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧
        s'.wr = s.wr ∧ s'.xmm .xmm15 = qV := by
  simp only [vcadd, xmov, xb]
  vrun [eval_movdqa]
  rw [hq]
  exact ⟨rfl, trivial, trivial, trivial, trivial, rfl⟩

/-! ## The loop -/

namespace AddSub

/-- After `i` vectors, each coefficient before `4i` is `v k`. -/
structure Inv (s₀ : State) (v : Nat → BitVec 32) (i : Nat) (s : State) : Prop where
  rdi : s.gpr .rdi = s₀.gpr .rdi + BitVec.ofNat 64 (16 * i)
  rsi : s.gpr .rsi = s₀.gpr .rsi + BitVec.ofNat 64 (16 * i)
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  q : s.xmm .xmm15 = qV
  frame : Frame [pR (s₀.gpr .rdi)] s₀.mem s.mem
  coeff : ∀ k < 256, coeffAt s.mem (s₀.gpr .rdi) k = if k < 4 * i then v k else coeffAt s₀.mem (s₀.gpr .rdi) k

section
variable {t : Poly → Poly → Poly} {s₀ : State} (hp : (accK t).pre s₀)
include hp

/-- An iteration, which stores `F` of the vectors of `f` and `g`, whose
doublewords are `L` of theirs. -/
theorem step {op : XBinOp} {fix : List Instr} {F : BitVec 128 → BitVec 128 → BitVec 128}
    {L : BitVec 32 → BitVec 32 → BitVec 32}
    (hF : ∀ (s : State), s.xmm .xmm15 = qV →
      WP isa (.block (xb op .xmm0 .xmm1 :: fix)) s fun s' =>
        s'.xmm .xmm0 = F (s.xmm .xmm0) (s.xmm .xmm1) ∧ s'.gpr = s.gpr ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧
          s'.wr = s.wr ∧ s'.xmm .xmm15 = qV)
    (hL : ∀ x y : BitVec 128, ∀ e < 4, dword (F x y) e = L (dword x e) (dword y e))
    {i : Nat} (hi : i < 64) {s : State}
    (hI : Inv s₀ (fun k => L (coeffAt s₀.mem (s₀.gpr .rdi) k) (coeffAt s₀.mem (s₀.gpr .rsi) k)) i s) :
    WP isa (.block (([.movdquLoad .xmm0 (at_ .rdi 0), .movdquLoad .xmm1 (at_ .rsi 0)] : List Instr) ++
        ((xb op .xmm0 .xmm1 :: fix) ++ (accTail ++ ([.alu .sub .rcx (.imm 1)] : List Instr))))) s fun s' =>
      Inv s₀ (fun k => L (coeffAt s₀.mem (s₀.gpr .rdi) k) (coeffAt s₀.mem (s₀.gpr .rsi) k)) (i + 1) s' ∧
        s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) := by
  have j0 : 4 * i + 4 ≤ 256 := by omega_using [hi]
  have hw : pR (s₀.gpr .rdi) ∈ s.wr := by rw [hI.wr, hp.2.1]; simp
  have hr : pR (s₀.gpr .rsi) ∈ s.rd ++ s.wr := by rw [hI.rd, hI.wr, hp.1]; simp
  have e1 : s.gpr .rdi = coeffAddr (s₀.gpr .rdi) (4 * i) := by rw [hI.rdi]; congr 2; omega_using []
  have e2 : s.gpr .rsi = coeffAddr (s₀.gpr .rsi) (4 * i) := by rw [hI.rsi]; congr 2; omega_using []
  refine WP.mono (accBody_ok hF s hI.q (by rw [e1]; exact f_in (List.mem_append_right _ hw) j0)
    (by rw [e2]; exact ⟨_, hr, pR_contains _ j0⟩) (by rw [e1]; exact f_in hw j0))
    fun s' ⟨hm, hdi, hsi, hcx, hz, hrd, hwr, hq, _⟩ => ⟨?_, hcx, hz⟩
  refine ⟨by rw [hdi, hI.rdi]; exact ptr_step _ i 16, by rw [hsi, hI.rsi]; exact ptr_step _ i 16,
    hrd.trans hI.rd, hwr.trans hI.wr, hq, ?_, fun k hk => ?_⟩
  · rw [hm, e1]; exact hI.frame.writeW (List.mem_singleton_self _) _ (pR_contains _ j0)
  · rw [hm, e1, coeffAt_write128 _ _ j0 _ hk]
    split
    · rename_i h
      rw [ifp (show k < 4 * (i + 1) by omega_using [h]), hL _ _ _ (by omega_using [h]), e2, dword_readW _ _ (by omega_using [h]),
        dword_readW _ _ (by omega_using [h]), coeffAddr_add, coeffAddr_add, ← coeffAt_eq, ← coeffAt_eq,
        show 4 * i + (k - 4 * i) = k by omega_using [h], hI.coeff k hk, ifn (by omega_using [h]),
        coeffAt_frame hI.frame (by simpa using hp.2.2.1.symm) (by rw [n_eq]; exact hk)]
    · rename_i h
      rw [hI.coeff k hk]
      by_cases h' : k < 4 * i
      · rw [ifp h', ifp (by omega_using [h'])]
      · rw [ifn h', ifn (by omega_using [h, h'])]

/-- The whole function, from its precondition. -/
theorem fn_ok {op : XBinOp} {fix : List Instr} {F : BitVec 128 → BitVec 128 → BitVec 128}
    {L : BitVec 32 → BitVec 32 → BitVec 32}
    (hF : ∀ (s : State), s.xmm .xmm15 = qV →
      WP isa (.block (xb op .xmm0 .xmm1 :: fix)) s fun s' =>
        s'.xmm .xmm0 = F (s.xmm .xmm0) (s.xmm .xmm1) ∧ s'.gpr = s.gpr ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧
          s'.wr = s.wr ∧ s'.xmm .xmm15 = qV)
    (hL : ∀ x y : BitVec 128, ∀ e < 4, dword (F x y) e = L (dword x e) (dword y e))
    (hv : ∀ k < 256, (L (coeffAt s₀.mem (s₀.gpr .rdi) k) (coeffAt s₀.mem (s₀.gpr .rsi) k)).toNat =
      ((t (polyAt s₀.mem (s₀.gpr .rdi)) (polyAt s₀.mem (s₀.gpr .rsi)))[k]!).val)
    (hc : Code.allInstrs (writesIn [.rax, .rdi, .rsi, .rcx]) (.seq (.block qPro) (VG.Impl.MlKem.X86_64.rcxLoop 64
      (([.movdquLoad .xmm0 (at_ .rdi 0), .movdquLoad .xmm1 (at_ .rsi 0)] : List Instr) ++ (xb op .xmm0 .xmm1 :: fix) ++
        accTail))) = true)
    (hm : Code.allInstrs (fun i => !loadsMxcsr i) (.seq (.block qPro) (VG.Impl.MlKem.X86_64.rcxLoop 64
      (([.movdquLoad .xmm0 (at_ .rdi 0), .movdquLoad .xmm1 (at_ .rsi 0)] : List Instr) ++ (xb op .xmm0 .xmm1 :: fix) ++
        accTail)) : Prog isa) = true) :
    ∃ tr s', Exec isa (.seq (.block qPro) (VG.Impl.MlKem.X86_64.rcxLoop 64
        (([.movdquLoad .xmm0 (at_ .rdi 0), .movdquLoad .xmm1 (at_ .rsi 0)] : List Instr) ++ (xb op .xmm0 .xmm1 :: fix) ++
          accTail))) s₀ tr s' ∧ abiPreserved s₀ s' ∧ (accK t).post s₀ s' := by
  have hw : pR (s₀.gpr .rdi) ∈ s₀.wr := by rw [hp.2.1]; simp
  have hW : WP isa (.seq (.block qPro) (VG.Impl.MlKem.X86_64.rcxLoop 64
      (([.movdquLoad .xmm0 (at_ .rdi 0), .movdquLoad .xmm1 (at_ .rsi 0)] : List Instr) ++ (xb op .xmm0 .xmm1 :: fix) ++
        accTail))) s₀
      (Inv s₀ (fun k => L (coeffAt s₀.mem (s₀.gpr .rdi) k) (coeffAt s₀.mem (s₀.gpr .rsi) k)) 64) := by
    refine WP.seq (WP.mono (Q := fun (w : State) => w.xmm .xmm15 = qV ∧ Keep [.rax] s₀ w ∧ w.mem = s₀.mem)
      (by
        simp only [qPro]
        vrund
        refine ⟨fun r hr => ?_, rfl, rfl⟩
        simp only [List.mem_singleton] at hr
        simp only [RegUpd.gpr_setReg, RegUpd.gpr_setXmm, hr, ite_false]) fun w ⟨hq, k1, m1⟩ => ?_)
    refine wp_rcxLoop (N := 64) (by decide) (by decide) _ (fun u o _ => ⟨?_, ?_, by rw [o.keep.2.1, k1.2.1],
      by rw [o.keep.2.2, k1.2.2], by rw [o.xmm]; exact hq, by rw [o.mem, m1]; exact Frame.refl _ _,
      fun k _ => by rw [o.mem, m1, ifn (by omega_using [])]⟩) fun i hi u hI => ?_
    · rw [o.keep.gpr (by decide), k1.gpr (by decide), Nat.mul_zero, add_ofNat_zero]
    · rw [o.keep.gpr (by decide), k1.gpr (by decide), Nat.mul_zero, add_ofNat_zero]
    · rw [show [Instr.movdquLoad .xmm0 (at_ .rdi 0), .movdquLoad .xmm1 (at_ .rsi 0)] ++
          (xb op .xmm0 .xmm1 :: fix) ++ accTail ++ [.alu .sub .rcx (.imm 1)] =
          [.movdquLoad .xmm0 (at_ .rdi 0), .movdquLoad .xmm1 (at_ .rsi 0)] ++
          ((xb op .xmm0 .xmm1 :: fix) ++ (accTail ++ ([.alu .sub .rcx (.imm 1)] : List Instr))) by
        simp only [List.append_assoc]]
      exact step hp hF hL hi hI
  obtain ⟨tr, s', he, hI, hk⟩ := WP.keep _ hW (writesOnly_of hc)
  refine ⟨tr, s', he, abiPreserved_of_exec hm he (gprPreserved_of hk (by decide) hI.frame ?_),
    polyIs_of_toNat fun k hk => ?_⟩
  · simpa using hp.2.2.2.1
  · rw [n_eq] at hk
    rw [hI.coeff k hk, ifp (by omega_using [hk])]
    exact hv k hk

end

end AddSub

/-! ## The functions -/

theorem add_correct (s : State) (hs : (accK Spec.MlDsa.add).pre s) :
    ∃ t s', Exec isa Impl.MlDsa.X86_64.Arith.add s t s' ∧ abiPreserved s s' ∧ (accK Spec.MlDsa.add).post s s' :=
  AddSub.fn_ok hs (op := .paddd) (fix := vcsub .xmm0 .xmm2) (L := fun a b => csubL (a + b)) addFix_ok
    (fun x y e he => dword_addV x y he)
    (fun k hk => by
      have hk' : k < n := by rw [n_eq]; exact hk
      rw [add_get _ _ hk', addD_toNat (by rw [← polyAt_val hs.2.2.2.2.2.1 hk']; exact val_lt _)
          (by rw [← polyAt_val hs.2.2.2.2.2.2 hk']; exact val_lt _),
        ← polyAt_val hs.2.2.2.2.2.1 hk', ← polyAt_val hs.2.2.2.2.2.2 hk', val_add])
    (by decide +kernel) (by decide +kernel)

theorem sub_correct (s : State) (hs : (accK Spec.MlDsa.sub).pre s) :
    ∃ t s', Exec isa Impl.MlDsa.X86_64.Arith.sub s t s' ∧ abiPreserved s s' ∧ (accK Spec.MlDsa.sub).post s s' :=
  AddSub.fn_ok hs (op := .psubd) (fix := vcadd .xmm0 .xmm2) (L := fun a b => caddL (a - b)) subFix_ok
    (fun x y e he => dword_subV x y he)
    (fun k hk => by
      have hk' : k < n := by rw [n_eq]; exact hk
      rw [sub_get _ _ hk', subD_toNat (by rw [← polyAt_val hs.2.2.2.2.2.1 hk']; exact val_lt _)
          (by rw [← polyAt_val hs.2.2.2.2.2.2 hk']; exact val_lt _),
        ← polyAt_val hs.2.2.2.2.2.1 hk', ← polyAt_val hs.2.2.2.2.2.2 hk', val_sub])
    (by decide +kernel) (by decide +kernel)

/-- The pointers and `rsp` are public. -/
def accτ : X86_64.Taint.T := X86_64.Taint.ofRegs [.rdi, .rsi, .rsp]

theorem acc_agree {t : Poly → Poly → Poly} (s₁ s₂ : State) (_ : (accK t).pre s₁) (_ : (accK t).pre s₂)
    (hp : (accK t).pub s₁ s₂) : X86_64.Taint.Agree accτ s₁ s₂ :=
  X86_64.Taint.agree_ofRegs fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    exacts [hp.1, hp.2.1, hp.2.2]

theorem add_ct :
    ConstantTime isa (accK Spec.MlDsa.add).pre (accK Spec.MlDsa.add).pub Impl.MlDsa.X86_64.Arith.add :=
  VG.Taint.constantTime (A := taint) accτ acc_agree (by taint_decide)

theorem sub_ct :
    ConstantTime isa (accK Spec.MlDsa.sub).pre (accK Spec.MlDsa.sub).pub Impl.MlDsa.X86_64.Arith.sub :=
  VG.Taint.constantTime (A := taint) accτ acc_agree (by taint_decide)

/-- A state satisfying the precondition. -/
def accSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rsp => 0x4000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x2000, 1024⟩]
  wr := [⟨0x1000, 1024⟩]

theorem add_verified :
    Verified X86_64.target Impl.MlDsa.X86_64.Arith.add (Proof.MlDsa.addContract X86_64.abi) :=
  Verified.of_correct add_correct add_ct (by
    mldsa_implies [Proof.MlDsa.addContract, Proof.MlDsa.accSig, accK, X86_64.abi, X86_64.argRegs]
      [accSat] using accSat)

theorem sub_verified :
    Verified X86_64.target Impl.MlDsa.X86_64.Arith.sub (Proof.MlDsa.subContract X86_64.abi) :=
  Verified.of_correct sub_correct sub_ct (by
    mldsa_implies [Proof.MlDsa.subContract, Proof.MlDsa.accSig, accK, X86_64.abi, X86_64.argRegs]
      [accSat] using accSat)

end VG.Proof.MlDsa.X86_64.Arith

end

end

/-! ### `MlDsa.X86_64.Arith.Dot`, which only this module used -/

section

/-!
# ML-DSA on x86-64: `vg_mldsa_dot{c}`

As `vg_mldsa_dot{c}_avx2` (`YDot.lean`) on four coefficients at a
time in SSE2 registers: each of the 64 iterations sums the `c` products in
quadwords (`macs_ok`) and reduces them (`dot_lane`) to the sum times `2⁻³²`,
which `dotPlain` multiplies by `2³²` (`plain_dw`), storing the sums modulo `q`
(`step`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Arith.DotS

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith
open VG.Proof.MlDsa.Arith
open VG.Proof.MlDsa.X86_64.Arith
open VG.Proof.MlKem.X86_64 (writesIn writesOnly_of Keep XOnly WP.keep writesOnly gprPreserved_of ifp ifn GOnly
  wp_rcxLoop add_ofNat_zero mxR xmm_setXmm)
open VG.Impl.MlKem.X86_64 (xb xmov rcxLoop)
open VG.Spec.MlDsa (q n Poly Zq)
open VG.Proof.MlDsa (coeffAt polyAt Reduced PolyIs montgomeryRInv)

/-- A 128-bit load. -/
theorem xld_ok {s : State} {p : Reg} {off : Nat} {d : XReg}
    (h : InRegions (s.rd ++ s.wr) (s.gpr p + BitVec.ofNat 64 off) 16) :
    WP isa (.block [.movdquLoad d (at_ p off)]) s fun s' =>
      s'.xmm d = s.mem.readW (s.gpr p + BitVec.ofNat 64 off) 128 ∧ XOnly [d] s s' := by
  vrund [h]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun r hr => ?_⟩
  rw [xmm_setXmm, ifn (by simpa using hr)]

/-- The sums of the first `n` products of the four coefficients `Av j t`,
`Bv j t` (`t < 4`) in the quadwords of `xmm5` (even `t`) and `xmm6` (odd), or
for `n = 0` anything. -/
def AccS (s : State) (Av Bv : Nat → Nat → Nat) (n : Nat) : Prop :=
  ∀ k < 2,
    (qword (acc n (s.xmm .xmm5)) k).toNat = dsum (fun j => Av j (2 * k)) (fun j => Bv j (2 * k)) n ∧
    (qword (acc n (s.xmm .xmm6)) k).toNat = dsum (fun j => Av j (2 * k + 1)) (fun j => Bv j (2 * k + 1)) n

/-- The first `n` products. -/
theorem macs_ok {c : Nat} (hc : c ≤ 8) {Av Bv : Nat → Nat → Nat} (hA : ∀ j < c, ∀ t < 4, Av j t < 3 * q)
    (hB : ∀ j < c, ∀ t < 4, Bv j t < 3 * q) {s : State}
    (hr : ∀ j < c, InRegions (s.rd ++ s.wr) (s.gpr .r10 + BitVec.ofNat 64 (1024 * j)) 16)
    (hr' : ∀ j < c, InRegions (s.rd ++ s.wr) (s.gpr .rdx + BitVec.ofNat 64 (1024 * j)) 16)
    (ha : ∀ j < c, ∀ e < 4,
      (dword (s.mem.readW (s.gpr .r10 + BitVec.ofNat 64 (1024 * j)) 128) e).toNat = Av j e)
    (hb : ∀ j < c, ∀ e < 4,
      (dword (s.mem.readW (s.gpr .rdx + BitVec.ofNat 64 (1024 * j)) 128) e).toNat = Bv j e) :
    ∀ n ≤ c, WP isa (.block ((List.range n).flatMap fun j => dotLoadsS j ++ dotOp j)) s fun s' =>
      AccS s' Av Bv n ∧ XOnly [.xmm0, .xmm1, .xmm2, .xmm3, .xmm5, .xmm6] s s'
  | 0, _ => by
    simp only [List.range_zero, List.flatMap_nil]
    vrund
    exact ⟨fun _ _ => ⟨by simp [acc, qword, dsum], by simp [acc, qword, dsum]⟩, XOnly.refl _ s⟩
  | n + 1, hn => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      WP.block_append_iff]
    refine WP.mono (macs_ok hc hA hB hr hr' ha hb n (by omega_using [hn])) fun s1 ⟨A1, o1⟩ => ?_
    rw [dotLoadsS, show ∀ (x y : Instr) (l : List Instr), [x, y] ++ l = [x] ++ ([y] ++ l) from fun _ _ _ => rfl,
      WP.block_append_iff]
    refine WP.mono (xld_ok (by rw [o1.rd, o1.wr, o1.gpr]; exact hr n (by omega_using [hn]))) fun s2 ⟨L2, o2⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (xld_ok (by rw [o2.rd, o2.wr, o2.gpr, o1.rd, o1.wr, o1.gpr]; exact hr' n (by omega_using [hn])))
      fun s3 ⟨L3, o3⟩ => ?_
    refine WP.mono (dotOp_ok s3 n) fun s4 ⟨M5, M6, o4⟩ => ⟨fun k hk => ?_, (((o1.trans o2).trans o3).trans o4).mono (by simp)⟩
    have x0 : s3.xmm .xmm0 = s.mem.readW (s.gpr .r10 + BitVec.ofNat 64 (1024 * n)) 128 := by
      rw [o3.xmm _ (by decide), L2, o1.mem, o1.gpr]
    have x1 : s3.xmm .xmm1 = s.mem.readW (s.gpr .rdx + BitVec.ofNat 64 (1024 * n)) 128 := by
      rw [L3, o2.mem, o2.gpr, o1.mem, o1.gpr]
    have x5 : s3.xmm .xmm5 = s1.xmm .xmm5 := by rw [o3.xmm _ (by decide), o2.xmm _ (by decide)]
    have x6 : s3.xmm .xmm6 = s1.xmm .xmm6 := by rw [o3.xmm _ (by decide), o2.xmm _ (by decide)]
    have a0 := ha n (by omega_using [hn]) (2 * k) (by omega_using [hk])
    have a1 := ha n (by omega_using [hn]) (2 * k + 1) (by omega_using [hk])
    have b0 := hb n (by omega_using [hn]) (2 * k) (by omega_using [hk])
    have b1 := hb n (by omega_using [hn]) (2 * k + 1) (by omega_using [hk])
    rw [← x0] at a0 a1
    rw [← x1] at b0 b1
    refine ⟨?_, ?_⟩
    · rw [M5, acc_succ, qword_macE hk (by rw [x5, (A1 k hk).1, a0, b0]; exact prod_bound hc hA hB (by omega_using [hn]) (by omega_using [hk])), x5,
        (A1 k hk).1, a0, b0]
      rfl
    · rw [M6, acc_succ, qword_macO hk (by rw [x6, (A1 k hk).2, a1, b1]; exact prod_bound hc hA hB (by omega_using [hn]) (by omega_using [hk])), x6,
        (A1 k hk).2, a1, b1]
      rfl

theorem dotPlain_ok {s : State} (hc : VConsts s) :
    WP isa (.block dotPlain) s fun s' => s'.xmm .xmm5 = csubV (montV (s.xmm .xmm5) (s.xmm .xmm11) (s.xmm .xmm11)) ∧
      XOnly [.xmm2, .xmm4, .xmm5] s s' := by
  simp only [dotPlain, vmont, vredc, vcsub, vcadd, xmov, xb, List.cons_append, List.nil_append]
  vrun [eval_movdqa]
  rw [hc.q, hc.qinv]
  exact ⟨rfl, by xonly⟩

/-- The sum times `2⁻³²`, times `2⁶⁴` times `2⁻³²`: the sum modulo `q`. -/
theorem plain_dw {x : BitVec 128} {P : Nat} {e : Nat} (he : e < 4)
    (hx : (dword x e).toNat % q = (Fin.ofNat q P * montgomeryRInv).val) :
    (dword (csubV (montV x r2V r2V)) e).toNat = (Fin.ofNat q P : Zq).val := by
  have hzo : ∀ j < 2, dword r2V (2 * j) = dword r2V (2 * j + 1) := fun j hj => by
    rw [dword_r2V (by omega_using [hj]), dword_r2V (by omega_using [hj])]
  have hb : ∀ i < 4, (dword x i).toNat * (dword r2V i).toNat < q * 2 ^ 32 := fun i hi => by
    rw [dword_r2V hi]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le (dword x i).isLt (Nat.le_refl _) (by decide)) (by decide)
  have hm := dword_montV hzo hb he
  rw [dword_csubV _ he, csubL_toNat (by rw [hm]; exact mont_lt (hb e he)), hm, condSub_mont (hb e he), mont_inverse,
    dword_r2V he, Nat.mul_assoc, ← Nat.mod_mul_mod, hx, ← Nat.mul_assoc]
  have h3 : ∀ (z : Zq) (a b : Nat), a < q → b < q → (z.val * a * b) % q = (z * Fin.ofNat q a * Fin.ofNat q b).val :=
    fun z a b ha hb => by
      rw [Fin.val_mul, Fin.val_mul, Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
        Nat.mod_mul_mod]
  rw [show (2365951#32).toNat = 2365951 from rfl, h3 _ _ _ (by decide) (by decide), Fin.mul_assoc, Fin.mul_assoc,
    show montgomeryRInv * (Fin.ofNat q 2365951 * Fin.ofNat q 8265825) = 1 by decide, Fin.mul_one]

/-- Coefficient `k` of the sum of the products. -/
def dotP (m : VG.Mem) (a b : Addr) (c k : Nat) : Zq :=
  Fin.ofNat q (dsum (fun j => famV m a j k) (fun j => famV m b j k) c)

/-- After `i` iterations of the loop, from `s₀`. -/
structure DI (o a b : Addr) (c : Nat) (s₀ : State) (i : Nat) (s : State) : Prop where
  r8 : s.gpr .r8 = coeffAddr o (4 * i)
  r10 : s.gpr .r10 = coeffAddr a (4 * i)
  rdx : s.gpr .rdx = coeffAddr b (4 * i)
  keep : Keep [.r8, .r10, .rdx, .rcx, .rax] s₀ s
  vc : VConsts s
  x11 : s.xmm .xmm11 = r2V
  frame : Frame [pR o] s₀.mem s.mem
  done : ∀ k < 4 * i, (coeffAt s.mem o k).toNat = (dotP s₀.mem a b c k).val

section
variable {o a b : Addr} {c : Nat} {s₀ : State} (hc0 : 0 < c) (hc8 : c ≤ 8) (hwo : pR o ∈ s₀.wr)
  (hra : ∀ j < c, ∀ k, k + 4 ≤ 256 → InRegions (s₀.rd ++ s₀.wr) (coeffAddr (a + BitVec.ofNat 64 (1024 * j)) k) 16)
  (hrb : ∀ j < c, ∀ k, k + 4 ≤ 256 → InRegions (s₀.rd ++ s₀.wr) (coeffAddr (b + BitVec.ofNat 64 (1024 * j)) k) 16)
  (hda : ∀ j < c, (pR (a + BitVec.ofNat 64 (1024 * j))).Disjoint (pR o))
  (hdb : ∀ j < c, (pR (b + BitVec.ofNat 64 (1024 * j))).Disjoint (pR o))
  (hA : ∀ j < c, ∀ k < 256, famV s₀.mem a j k < 3 * q) (hB : ∀ j < c, ∀ k < 256, famV s₀.mem b j k < 3 * q)
include hc0 hc8 hwo hra hrb hda hdb hA hB

theorem step {i : Nat} (hi : i < 64) {s : State} (hI : DI o a b c s₀ i s) :
    WP isa (.block (dotBodyS c ++ ([.alu .sub .rcx (.imm 1)] : List Instr))) s fun s' =>
      DI o a b c s₀ (i + 1) s' ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) := by
  have j0 : 4 * i + 4 ≤ 256 := by omega_using [hi]
  have hv : ∀ (p : Addr), (∀ j < c, (pR (p + BitVec.ofNat 64 (1024 * j))).Disjoint (pR o)) → ∀ j < c,
      ∀ e < 4, (dword (s.mem.readW (coeffAddr p (4 * i) + BitVec.ofNat 64 (1024 * j)) 128) e).toNat =
        famV s₀.mem p j (4 * i + e) := fun p hd j hj e he => by
    rw [addr_fam, dword_readW _ _ he, coeffAddr_add, ← coeffAt_eq, famV,
      coeffAt_frame hI.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd j hj) (by rw [n_eq]; omega_using [hi, he])]
  simp only [dotBodyS, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (macs_ok hc8 (Av := fun j t => famV s₀.mem a j (4 * i + t)) (Bv := fun j t => famV s₀.mem b j (4 * i + t))
    (fun j hj t ht => hA j hj _ (by omega_using [hi, ht])) (fun j hj t ht => hB j hj _ (by omega_using [hi, ht]))
    (fun j hj => by
      rw [hI.r10, hI.keep.2.1, hI.keep.2.2, addr_fam]; exact hra j hj _ j0)
    (fun j hj => by
      rw [hI.rdx, hI.keep.2.1, hI.keep.2.2, addr_fam]; exact hrb j hj _ j0)
    (fun j hj e he => by rw [hI.r10]; exact hv a hda j hj e he)
    (fun j hj e he => by rw [hI.rdx]; exact hv b hdb j hj e he)
    c (Nat.le_refl _)) fun s2 ⟨A2, o12⟩ => ?_
  simp only [AccS, acc_pos hc0] at A2
  rw [WP.block_append_iff]
  refine WP.mono (dotRed_ok (xonly_vconsts o12 hI.vc (by decide) (by decide))) fun s3 ⟨R3, o3⟩ => ?_
  have o13 := o12.trans o3
  rw [WP.block_append_iff]
  refine WP.mono (dotPlain_ok (xonly_vconsts o13 hI.vc (by decide) (by decide))) fun s4 ⟨P4, o4⟩ => ?_
  have o14 := o13.trans o4
  have x11 : s3.xmm .xmm11 = r2V := by rw [o13.xmm _ (by decide), hI.x11]
  have hres : ∀ e < 4, (dword (s4.xmm .xmm5) e).toNat = (dotP s₀.mem a b c (4 * i + e)).val := by
    intro e he
    rw [P4, x11]
    refine plain_dw he ?_
    rw [R3, (dot_lane (A := fun j t => famV s₀.mem a j (4 * i + t)) (B := fun j t => famV s₀.mem b j (4 * i + t)) hc8
      (fun j hj t ht => hA j hj _ (by omega_using [hi, ht])) (fun j hj t ht => hB j hj _ (by omega_using [hi, ht]))
      (fun k hk => (A2 k hk).1) (fun k hk => (A2 k hk).2) he).2]
  have g4 : s4.gpr .r8 = coeffAddr o (4 * i) := by rw [o14.gpr, hI.r8]
  have w0 : InRegions s4.wr (coeffAddr o (4 * i)) 16 := by rw [o14.wr, hI.keep.2.2]; exact f_in hwo j0
  vrund [g4, w0]
  rw [o14.mem]
  have p16 : ∀ p : Addr, coeffAddr p (4 * i) + 16 = coeffAddr p (4 * (i + 1)) := fun p => by
    rw [show (16 : BitVec 64) = BitVec.ofNat 64 (4 * 4) from rfl, coeffAddr_add, show 4 * i + 4 = 4 * (i + 1) by omega_using []]
  refine ⟨⟨?_, ?_, ?_, ⟨fun r hr => ?_, ?_, ?_⟩, ?_, ?_, ?_, fun k hk => ?_⟩, by rw [o14.gpr], by rw [o14.gpr]⟩
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
    exact p16 o
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
    rw [o14.gpr, hI.r10]; exact p16 a
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
    rw [o14.gpr, hI.rdx]; exact p16 b
  · have hr0 := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, ite_false]
    rw [o14.gpr, hI.keep.1 r hr0]
  · simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags]; rw [o14.rd, hI.keep.2.1]
  · simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags]; rw [o14.wr, hI.keep.2.2]
  · exact ⟨by simp only [RegUpd.xmm_setReg, RegUpd.xmm_setFlags]; rw [o14.xmm _ (by decide)]; exact hI.vc.q,
      by simp only [RegUpd.xmm_setReg, RegUpd.xmm_setFlags]; rw [o14.xmm _ (by decide)]; exact hI.vc.qinv⟩
  · simp only [RegUpd.xmm_setReg, RegUpd.xmm_setFlags]; rw [o14.xmm _ (by decide), hI.x11]
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
    exact hI.frame.writeW (List.mem_singleton_self _) _ (pR_contains o j0)
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
    rw [coeffAt_write128 _ _ j0 _ (by omega_using [hi, hk])]
    split
    · rw [hres _ (by omega_using [hk]), show 4 * i + (k - 4 * i) = k by omega_arith]
    · exact hI.done k (by omega_arith)

/-- The loop, from the constants and the pointers, in `s₀`. -/
theorem pass_ok (h8 : s₀.gpr .r8 = o) (h10 : s₀.gpr .r10 = a) (hdx : s₀.gpr .rdx = b) (hc : VConsts s₀)
    (h11 : s₀.xmm .xmm11 = r2V) :
    WP isa (rcxLoop 64 (dotBodyS c)) s₀ fun s' => PolyIs s'.mem o (Vector.ofFn fun k => dotP s₀.mem a b c k.val) ∧
      Keep [.r8, .r10, .rdx, .rcx, .rax] s₀ s' ∧ Frame [pR o] s₀.mem s'.mem := by
  refine WP.mono (wp_rcxLoop (N := 64) (by decide) (by decide) (DI o a b c s₀)
    (fun u og _ => ⟨by rw [og.keep.gpr (by decide), h8, Nat.mul_zero, coeffAddr, Nat.mul_zero, add_ofNat_zero],
      by rw [og.keep.gpr (by decide), h10, Nat.mul_zero, coeffAddr, Nat.mul_zero, add_ofNat_zero],
      by rw [og.keep.gpr (by decide), hdx, Nat.mul_zero, coeffAddr, Nat.mul_zero, add_ofNat_zero],
      og.keep.mono (by simp), ⟨by rw [og.xmm]; exact hc.q, by rw [og.xmm]; exact hc.qinv⟩,
      by rw [og.xmm]; exact h11, by rw [og.mem]; exact Frame.refl _ _, fun k hk => absurd hk (by omega_using [])⟩)
    (fun i hi u hI => step hc0 hc8 hwo hra hrb hda hdb hA hB hi hI)) fun u hI => ⟨⟨fun k hk => ?_, ?_⟩, hI.keep, hI.frame⟩
  · rw [n_eq] at hk
    rw [hI.done k (by omega_using [hk])]; exact (dotP s₀.mem a b c k).isLt
  · apply Vector.ext; intro k hk
    rw [polyAt, Vector.getElem_ofFn, Vector.getElem_ofFn]
    apply Fin.ext
    rw [Fin.val_ofNat, hI.done k (by rw [n_eq] at hk; omega_using [hk]), Nat.mod_eq_of_lt (dotP s₀.mem a b c k).isLt]

end

/-! ## The function -/

/-- The result: the sums. -/
theorem dotP_eq {m m' : VG.Mem} {a b : Addr} {c : Nat}
    (ha : ∀ j < c, ∀ k < 256, coeffAt m' (a + BitVec.ofNat 64 (1024 * j)) k = coeffAt m (a + BitVec.ofNat 64 (1024 * j)) k)
    (hb : ∀ j < c, ∀ k < 256, coeffAt m' (b + BitVec.ofNat 64 (1024 * j)) k = coeffAt m (b + BitVec.ofNat 64 (1024 * j)) k) :
    (Vector.ofFn fun k => dotP m' a b c k.val) = Proof.MlDsa.dotNTT
      (fun j => polyAt m (a + BitVec.ofNat 64 (1024 * j))) (fun j => polyAt m (b + BitVec.ofNat 64 (1024 * j))) c := by
  apply Vector.ext; intro k hk
  rw [Vector.getElem_ofFn, ← getElem!_pos (Proof.MlDsa.dotNTT _ _ c) k hk,
    dotNTT_get (A := fun j => famV m' a j k) (B := fun j => famV m' b j k) hk
    (fun j hj => by rw [polyAt_get _ _ hk, famV, ha j hj k hk]) (fun j hj => by rw [polyAt_get _ _ hk, famV, hb j hj k hk])]
  rfl

theorem sum_correct {c : Nat} (hc0 : 0 < c) (hc8 : c ≤ 8)
    (hk : Code.allInstrs (writesIn [.rax, .rcx, .rdx, .r8, .r10]) (dotSse2 c) = true)
    (hctl : ctlOk (dotSse2 c) = true) (s : State) (hs : (sumK false c).pre s) :
    ∃ t s', Exec isa (dotSse2 c) s t s' ∧ abiPreserved s s' ∧ (sumK false c).post s s' := by
  obtain ⟨hrd, hwr, d1, d2, r1, pa, pb⟩ := hs
  have hW : WP isa (dotSse2 c) s fun s' => PolyIs s'.mem (s.gpr .rdi) (Representation.encode false (Proof.MlDsa.dotNTT
      (fun j => polyAt s.mem (s.gpr .rsi + BitVec.ofNat 64 (1024 * j)))
      (fun j => polyAt s.mem (s.gpr .rdx + BitVec.ofNat 64 (1024 * j))) c)) ∧
      Frame [pR (s.gpr .rdi)] s.mem s'.mem := by
    refine WP.seq ?_
    rw [WP.block_append_iff]
    refine WP.mono (mulPro_ok s) fun s2 ⟨c2, x2, _, k2, m2⟩ => ?_
    refine WP.mono (Q := fun (s3 : State) => s3.gpr .r8 = s.gpr .rdi ∧ s3.gpr .r10 = s.gpr .rsi ∧ GOnly [.r8, .r10] s2 s3)
      (by vrund [k2.gpr (r := .rdi) (by decide), k2.gpr (r := .rsi) (by decide)]; gonlyd) fun s3 ⟨h8, h10, og⟩ => ?_
    have c3 : VConsts s3 := ⟨by rw [og.xmm]; exact c2.q, by rw [og.xmm]; exact c2.qinv⟩
    have x3 : s3.xmm .xmm11 = r2V := by rw [og.xmm]; exact x2
    have k3 : Keep [.rax, .r8, .r10] s s3 := (k2.trans og.keep).mono (by simp)
    have m3 : s3.mem = s.mem := by rw [og.mem, m2]
    have hr : ∀ p : Addr, famR p c ∈ s.rd → ∀ j < c, ∀ k, k + 4 ≤ 256 →
        InRegions (s3.rd ++ s3.wr) (coeffAddr (p + BitVec.ofNat 64 (1024 * j)) k) 16 := fun p hp j hj k hk =>
      ⟨famR p c, by rw [k3.2.1]; exact List.mem_append_left _ hp, by
        rw [coeffAddr, VG.Offset.add_add]; exact VG.Offset.contains_base _ (by omega_using [hj, hk]) (by omega_using [hc8, hj, hk])⟩
    refine WP.mono (pass_ok (s₀ := s3) hc0 hc8 (by rw [k3.2.2, hwr]; exact List.mem_singleton_self _)
      (hr _ (by rw [hrd]; simp)) (hr _ (by rw [hrd]; simp))
      (fun j hj => (d1.sub_right (fam_sub _ hj)).symm) (fun j hj => (d2.sub_right (fam_sub _ hj)).symm)
      (fun j hj k hk => by rw [famV, m3]; exact pa j hj k (by rw [n_eq]; exact hk))
      (fun j hj k hk => by rw [famV, m3]; exact pb j hj k (by rw [n_eq]; exact hk))
      h8 h10 (k3.gpr (by decide)) c3 x3) fun u ⟨hP, _, fu⟩ => ⟨?_, by rw [← m3]; exact fu⟩
    rw [dotP_eq (m := s.mem) (fun _ _ _ _ => by rw [m3]) (fun _ _ _ _ => by rw [m3])] at hP
    exact hP
  obtain ⟨tr, s', he, ⟨hP, hf⟩, hk2⟩ := WP.keep [.rax, .rcx, .rdx, .r8, .r10] hW (writesOnly_of hk)
  exact ⟨tr, s', he, abiPreserved_of_ctl hctl he (gprPreserved_of hk2 (by decide) hf (by simpa using r1)), hP⟩

theorem sum_verified4 : Verified X86_64.target (dotSse2 4) (Representation.dotContract 4 false X86_64.abi) :=
  Verified.of_correct (sum_correct (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (VG.Taint.constantTime (A := taint) sumτ (sum_agree false 4) (by taint_decide)) (by sum_implies 4)

theorem sum_verified5 : Verified X86_64.target (dotSse2 5) (Representation.dotContract 5 false X86_64.abi) :=
  Verified.of_correct (sum_correct (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (VG.Taint.constantTime (A := taint) sumτ (sum_agree false 5) (by taint_decide)) (by sum_implies 5)

theorem sum_verified6 : Verified X86_64.target (dotSse2 6) (Representation.dotContract 6 false X86_64.abi) :=
  Verified.of_correct (sum_correct (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (VG.Taint.constantTime (A := taint) sumτ (sum_agree false 6) (by taint_decide)) (by sum_implies 6)

theorem sum_verified7 : Verified X86_64.target (dotSse2 7) (Representation.dotContract 7 false X86_64.abi) :=
  Verified.of_correct (sum_correct (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (VG.Taint.constantTime (A := taint) sumτ (sum_agree false 7) (by taint_decide)) (by sum_implies 7)

theorem sum_verified8 : Verified X86_64.target (dotSse2 8) (Representation.dotContract 8 false X86_64.abi) :=
  Verified.of_correct (sum_correct (by decide) (by decide) (by decide +kernel) (by decide +kernel))
    (VG.Taint.constantTime (A := taint) sumτ (sum_agree false 8) (by taint_decide)) (by sum_implies 8)

end VG.Proof.MlDsa.X86_64.Arith.DotS

end

end

/-!
# ML-DSA on x86-64: what the callers of the polynomial arithmetic need of it

An `ArithImpl` is an implementation of the polynomial arithmetic
(`Impl.MlDsa.X86_64.Arith.Backend`) with what key generation, signing and
verification need of each of its functions (`FnOk`): it meets its contract
without using the stack, never writes `rsp`, calls no deeper than twice, and
loads MXCSR only to restore it. Each is a variant of the interface `MlDsaArith`
on x86-64 (`Variants/MlDsaArith/X86_64/`), and the functions that call it are
proven once for all of them (`Generic/MlDsaArith/X86_64/`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith

/-- What a caller needs of a function with the contract `k` (given the
stack its calls use) and the code `c`. -/
structure FnOk (k : Nat → Contract isa) (c : Prog isa) : Prop where
  ver : Verified X86_64.target c (k 0)
  nosp : NoSp c
  mx : c.allInstrs (fun i => !touchesMxcsr i) = true
  depth : c.depth ≤ 2
  ctl : ctlOk c = true
  sp : c.all (fun i => !isa.writesSp i) = true

/-- What a caller needs of `vg_mldsa_rej_ntt_poly8`, which calls three deep
and takes 24 bytes of stack. -/
structure Rej8Ok (c : Prog isa) : Prop where
  ver : Verified X86_64.target c (Proof.MlDsa.rejNTT8Contract X86_64.abi 24)
  nosp : NoSp c
  mx : c.allInstrs (fun i => !touchesMxcsr i) = true
  depth : c.depth ≤ 3
  ctl : ctlOk c = true
  sp : c.all (fun i => !isa.writesSp i) = true
  /-- Its result is whether each seed has 256 coefficients in its first 1008 bytes of output, as
  every implementation's, which its callers branch on. -/
  ret : ∀ s t s', (Proof.MlDsa.rejNTT8Contract X86_64.abi 24).pre s → Exec isa c s t s' →
    (s'.gpr .rax).setWidth 32 = Rej8.rej8Res s.mem (s.gpr .rdi)

/-- The result depends only on the seeds, which are public. -/
theorem Rej8Ok.retPub {c : Prog isa} (h : Rej8Ok c) : RetPub (Proof.MlDsa.rejNTT8Contract X86_64.abi 24) c := by
  exact (fun s₁ s₂ t₁ t₂ s₁' s₂' ⟨h₁, h₂, hp⟩ e₁ e₂ =>
    ⟨h.ver.2.1 s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂,
      show _ = _ by rw [h.ret _ _ _ h₁ e₁, h.ret _ _ _ h₂ e₂]; exact Rej8.rej8Res_congr (Rej8.r8_pub s₁ s₂ hp)⟩)

/-- What a caller needs of `vg_mldsa_rej_ntt_poly7_absorb` or `_poly3_absorb`, for each number `m` of blocks to absorb. -/
structure RejhOk (N : Impl.MlDsa.X86_64.Sample.Rej8.Count) (c : Prog isa) : Prop where
  ok : ∀ m, m ≠ 0 → ∀ s, (Rej8.gK m N).pre s →
    ∃ t s', Exec isa c s t s' ∧ X86_64.abiPreserved s s' ∧ (Rej8.gK m N).post s s'
  ct : ∀ m, m ≠ 0 → ConstantTime isa (Rej8.gK m N).pre (Rej8.gK m N).pub c
  nosp : NoSp c
  mx : c.allInstrs (fun i => !touchesMxcsr i) = true
  depth : c.depth ≤ 3
  ctl : ctlOk c = true
  sp : c.all (fun i => !isa.writesSp i) = true

/-- What a caller needs of `vg_mldsa_expand_mask_poly4`, which calls three
deep and takes 24 bytes of stack. -/
structure Mask4Ok (c : Prog isa) : Prop where
  ver : Verified X86_64.target c (Proof.MlDsa.expandMask4Contract X86_64.abi 24)
  nosp : NoSp c
  mx : c.allInstrs (fun i => !touchesMxcsr i) = true
  depth : c.depth ≤ 3
  ctl : ctlOk c = true
  sp : c.all (fun i => !isa.writesSp i) = true

/-- What a caller needs of `vg_mldsa_expand_mask_poly8`, which calls three
deep and takes 24 bytes of stack. -/
structure Mask8Ok (c : Prog isa) : Prop where
  ver : Verified X86_64.target c (Proof.MlDsa.expandMask8Contract X86_64.abi 24)
  nosp : NoSp c
  mx : c.allInstrs (fun i => !touchesMxcsr i) = true
  depth : c.depth ≤ 3
  ctl : ctlOk c = true
  sp : c.all (fun i => !isa.writesSp i) = true

/-- What a caller needs of `vg_mldsa_rej_bounded_poly`, which takes 16 bytes of stack. -/
structure BoundedOk (c : Prog isa) : Prop where
  ver : Verified X86_64.target c (Sample.rejBoundedContract X86_64.abi 16)
  nosp : NoSp c
  mx : c.allInstrs (fun i => !touchesMxcsr i) = true
  depth : c.depth ≤ 2
  ctl : ctlOk c = true
  sp : c.all (fun i => !isa.writesSp i) = true

/-- Each function of the backend `B` meets its contract, and is safe to call. -/
structure BackendOk (B : Backend) : Prop where
  ntt : FnOk (fun S => Proof.MlDsa.nttContract X86_64.abi S) B.ntt
  invNtt : FnOk (fun S => Proof.MlDsa.Arith.Representation.inverseContract B.montgomery X86_64.abi S) B.invNtt
  mul : FnOk (fun S => Proof.MlDsa.Arith.Representation.productContract B.montgomery X86_64.abi S) B.mul
  add : FnOk (fun S => Proof.MlDsa.addContract X86_64.abi S) B.add
  sub : FnOk (fun S => Proof.MlDsa.subContract X86_64.abi S) B.sub
  highPack : FnOk (fun S => Proof.MlDsa.w1HighContract X86_64.abi S) B.highPack
  lowBits : FnOk (fun S => Proof.MlDsa.lowBitsContract X86_64.abi S) B.lowBits
  normLt : FnOk (fun S => Proof.MlDsa.normLtContract X86_64.abi S) B.normLt
  makeHint : FnOk (fun S => Proof.MlDsa.makeHintContract X86_64.abi S) B.makeHint
  useHintPack : FnOk (fun S => Proof.MlDsa.w1HintContract X86_64.abi S) B.useHintPack
  rej8 : Rej8Ok B.rej8
  expandMask4 : Mask4Ok B.expandMask4
  streams4 : ∃ v, FnOk (fun _ => Proof.MlDsa.X86_64.Sample.streams4Contract v X86_64.abi 8) B.streams4
  dot : ∀ c, c = 4 ∨ c = 5 ∨ c = 7 →
    FnOk (fun S => Proof.MlDsa.Arith.Representation.dotContract c B.montgomery X86_64.abi S) (B.dot c)
  dotV : ∀ c, c = 5 ∨ c = 6 ∨ c = 8 →
    FnOk (fun S => Proof.MlDsa.Arith.Representation.dotContract c B.montgomery X86_64.abi S) (B.dotV c)
  addWin : FnOk (fun S => Proof.MlDsa.addWindowsContract X86_64.abi S) B.addWin
  bitUnpack : FnOk (fun S => Proof.MlDsa.bitUnpackContract X86_64.abi S) B.bitUnpack
  unpackT1 : FnOk (fun S => Proof.MlDsa.unpackT1Contract X86_64.abi S) B.unpackT1
  rowPack : FnOk (fun S => Proof.MlDsa.rowPackContract X86_64.abi S) B.rowPack
  bitPack : FnOk (fun S => Proof.MlDsa.bitPackContract X86_64.abi S) B.bitPack
  rejBounded : BoundedOk B.rejBounded
  expandMask8 : Mask8Ok B.expandMask8
  ahead : ∀ ℓ c, B.ahead ℓ = some c → FnOk (fun _ => Sample.Lanes.aheadKOf ℓ) c
  rej7 : RejhOk .eight B.rej7
  rej3 : RejhOk .four B.rej3

/-- What the cleanup of a function that calls the functions of the backend
`B` needs of each, at the level `k`: at most 24 bytes of stack, vector
instructions of at most that level, no load of MXCSR and no indirect call
(`X86_64.Scrub.calleeSide`). -/
structure ArithSides (B : Impl.MlDsa.X86_64.Arith.Backend) (k : Nat) : Prop where
  ntt : X86_64.Scrub.calleeSide B.ntt k 24 = true
  invNtt : X86_64.Scrub.calleeSide B.invNtt k 24 = true
  mul : X86_64.Scrub.calleeSide B.mul k 24 = true
  add : X86_64.Scrub.calleeSide B.add k 24 = true
  sub : X86_64.Scrub.calleeSide B.sub k 24 = true
  highPack : X86_64.Scrub.calleeSide B.highPack k 24 = true
  lowBits : X86_64.Scrub.calleeSide B.lowBits k 24 = true
  normLt : X86_64.Scrub.calleeSide B.normLt k 24 = true
  makeHint : X86_64.Scrub.calleeSide B.makeHint k 24 = true
  useHintPack : X86_64.Scrub.calleeSide B.useHintPack k 24 = true
  rej8 : X86_64.Scrub.calleeSide B.rej8 k 24 = true
  expandMask4 : X86_64.Scrub.calleeSide B.expandMask4 k 24 = true
  streams4 : X86_64.Scrub.calleeSide B.streams4 k 24 = true
  dot4 : X86_64.Scrub.calleeSide B.dot4 k 24 = true
  dot5 : X86_64.Scrub.calleeSide B.dot5 k 24 = true
  dot6 : X86_64.Scrub.calleeSide B.dot6 k 24 = true
  dot7 : X86_64.Scrub.calleeSide B.dot7 k 24 = true
  dot8 : X86_64.Scrub.calleeSide B.dot8 k 24 = true
  addWin : X86_64.Scrub.calleeSide B.addWin k 24 = true
  bitUnpack : X86_64.Scrub.calleeSide B.bitUnpack k 24 = true
  unpackT1 : X86_64.Scrub.calleeSide B.unpackT1 k 24 = true
  rowPack : X86_64.Scrub.calleeSide B.rowPack k 24 = true
  bitPack : X86_64.Scrub.calleeSide B.bitPack k 24 = true
  rejBounded : X86_64.Scrub.calleeSide B.rejBounded k 24 = true
  expandMask8 : X86_64.Scrub.calleeSide B.expandMask8 k 24 = true
  ahead : ∀ ℓ c, B.ahead ℓ = some c → X86_64.Scrub.calleeSide c k 24 = true
  rej7 : X86_64.Scrub.calleeSide B.rej7 k 24 = true
  rej3 : X86_64.Scrub.calleeSide B.rej3 k 24 = true

/-- An implementation of the polynomial arithmetic on x86-64. -/
structure ArithImpl where
  code : Backend
  ok : BackendOk code
  /-- The CPU features its code requires, which its callers require too. -/
  features : List String
  /-- The level of the vector instructions of its functions. -/
  level : Impl.Scrub.X86_64.VecLevel
  /-- What the cleanup of their callers needs of them, evaluated here, once. -/
  sides : ArithSides code level.level

/-- `RejhOk` of `rejh`, from its tests. -/
theorem RejhOk.of {w : Option Bool} {N : Impl.MlDsa.X86_64.Sample.Rej8.Count}
    (hn : NoSp (Impl.MlDsa.X86_64.Sample.Rej8.rejh w N) ∧
      (Impl.MlDsa.X86_64.Sample.Rej8.rejh w N).allInstrs (fun i => !touchesMxcsr i) = true)
    (hd : (Impl.MlDsa.X86_64.Sample.Rej8.rejh w N).depth ≤ 3) (hc : ctlOk (Impl.MlDsa.X86_64.Sample.Rej8.rejh w N) = true)
    (hs : (Impl.MlDsa.X86_64.Sample.Rej8.rejh w N).all (fun i => !isa.writesSp i) = true) :
    RejhOk N (Impl.MlDsa.X86_64.Sample.Rej8.rejh w N) := by
  have e : ∀ m, m ≠ 0 → Impl.MlDsa.X86_64.Sample.Rej8.rejh w N = Impl.MlDsa.X86_64.Sample.Rej8.rejs w (m != 0) N := fun m h => by
    rw [show (m != 0) = true by simpa using h]; rfl
  exact ⟨fun m h s hp => by rw [e m h]; exact Rej8.gcorrect s hp, fun m h => by rw [e m h]; exact Rej8.gct, hn.1, hn.2, hd, hc, hs⟩

/-- `FnOk` of code verified without stack, from evaluating it. -/
theorem FnOk.of {k : Nat → Contract isa} {c : Prog isa} (h : Verified X86_64.target c (k 0))
    (hn : c.allInstrs (fun i => !Taint.clobbers i .rsp && !touchesMxcsr i) = true) (hd : c.depth ≤ 2)
    (hc : ctlOk c = true) (hs : c.allInstrs (fun i => !isa.writesSp i) = true) : FnOk k c :=
  ⟨h, (Proof.MlKem.X86_64.nospMx_of hn).1, (Proof.MlKem.X86_64.nospMx_of hn).2, hd, hc, Code.all_of_allInstrs hs⟩

/-- The tests of code that calls no deeper than `d`, for the kernel: one walk
of the code for the two tests of `rsp` and that of MXCSR, with one match for each instruction
(`Proof/Framework/X86_64/InstrBits.lean`). -/
noncomputable def fnOkB (d : Nat) (c : Prog isa) : Bool :=
  c.allInstrs (hasBits (bMx + bSp + bNs)) && Nat.ble c.depth d && ctlOk c

theorem fnOkB_spec {d : Nat} {c : Prog isa} (h : fnOkB d c = true) :
    NoSp c ∧ c.allInstrs (fun i => !touchesMxcsr i) = true ∧ c.depth ≤ d ∧ ctlOk c = true ∧
      c.all (fun i => !isa.writesSp i) = true := by
  simp only [fnOkB, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨Proof.MlKem.X86_64.nosp_of (Code.noRsp_of_bits (m := bMx + bSp + bNs) rfl h.1.1),
    Code.noTouchMx_of_bits (m := bMx + bSp + bNs) rfl h.1.1, h.1.2, h.2,
    Code.spSafe_of_bits (m := bMx + bSp + bNs) rfl h.1.1⟩

/-- `FnOk` of code verified without stack, from `fnOkB`. -/
theorem FnOk.of_bits {k : Nat → Contract isa} {c : Prog isa} (h : Verified X86_64.target c (k 0))
    (hb : fnOkB 2 c = true) : FnOk k c :=
  have h' := fnOkB_spec hb
  ⟨h, h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2⟩

/-- `BoundedOk` of verified code, from `fnOkB`. -/
theorem BoundedOk.of_bits {c : Prog isa} (h : Verified X86_64.target c (Sample.rejBoundedContract X86_64.abi 16))
    (hb : fnOkB 2 c = true) : BoundedOk c :=
  have h' := fnOkB_spec hb
  ⟨h, h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2⟩

/-- The tests of the SSE2 code's functions, in one declaration: twenty-three
functions, of four tests each. -/
theorem sse2_checks :
    fnOkB 2 Backend.sse2.ntt = true ∧ fnOkB 2 Backend.sse2.invNtt = true ∧ fnOkB 2 Backend.sse2.mul = true ∧
    fnOkB 2 Backend.sse2.add = true ∧ fnOkB 2 Backend.sse2.sub = true ∧
    fnOkB 2 Backend.sse2.highPack = true ∧ fnOkB 2 Backend.sse2.lowBits = true ∧
    fnOkB 2 Backend.sse2.normLt = true ∧ fnOkB 2 Backend.sse2.makeHint = true ∧
    fnOkB 2 Backend.sse2.useHintPack = true ∧ fnOkB 3 Backend.sse2.rej8 = true ∧
    fnOkB 3 Backend.sse2.expandMask4 = true ∧ fnOkB 2 Backend.sse2.streams4 = true ∧ fnOkB 2 (Backend.sse2.dot 4) = true ∧
    fnOkB 2 (Backend.sse2.dot 5) = true ∧ fnOkB 2 (Backend.sse2.dot 7) = true ∧
    fnOkB 2 Backend.sse2.addWin = true ∧ fnOkB 2 Backend.sse2.bitUnpack = true ∧ fnOkB 2 Backend.sse2.unpackT1 = true ∧
    fnOkB 2 Backend.sse2.rowPack = true ∧ fnOkB 2 Backend.sse2.bitPack = true ∧
    fnOkB 2 (Backend.sse2.dotV 6) = true ∧
    fnOkB 2 (Backend.sse2.dotV 8) = true := by
  decide +kernel

/-- The SSE2 code. -/
theorem sse2_sides : ArithSides .sse2 Impl.Scrub.X86_64.VecLevel.sse.level :=
  ⟨by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by decide +kernel, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by lit_decide, by decide +kernel, by lit_decide, (fun _ _ h => nomatch h), by decide +kernel, by decide +kernel⟩

def ArithImpl.sse2 : ArithImpl where
  code := .sse2
  ok :=
    { ntt := FnOk.of_bits Arith.ntt_verified sse2_checks.1
      invNtt := FnOk.of_bits Arith.nttInv_verified sse2_checks.2.1
      mul := FnOk.of_bits Arith.mul_verified sse2_checks.2.2.1
      add := FnOk.of_bits Arith.add_verified sse2_checks.2.2.2.1
      sub := FnOk.of_bits Arith.sub_verified sse2_checks.2.2.2.2.1
      highPack := FnOk.of_bits (Round.W1.high_verified false) sse2_checks.2.2.2.2.2.1
      lowBits := FnOk.of_bits Round.lowBits_verified sse2_checks.2.2.2.2.2.2.1
      normLt := FnOk.of_bits Round.normLt_verified sse2_checks.2.2.2.2.2.2.2.1
      makeHint := FnOk.of_bits Round.makeHint_verified sse2_checks.2.2.2.2.2.2.2.2.1
      useHintPack := FnOk.of_bits (Round.W1.hint_verified false) sse2_checks.2.2.2.2.2.2.2.2.2.1
      rej8 :=
        have h := fnOkB_spec sse2_checks.2.2.2.2.2.2.2.2.2.2.1
        ⟨Rej8.rej8_verified, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, fun _ _ _ => Rej8.rej8_ret⟩
      expandMask4 :=
        have h := fnOkB_spec sse2_checks.2.2.2.2.2.2.2.2.2.2.2.1
        ⟨Mask4.expandMask4_verified, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
      streams4 := ⟨false, FnOk.of_bits Streams4.streams4_verified sse2_checks.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      dot := fun c hc => by
        rcases hc with rfl | rfl | rfl
        · exact FnOk.of_bits Arith.DotS.sum_verified4 sse2_checks.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        · exact FnOk.of_bits Arith.DotS.sum_verified5 sse2_checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        · exact FnOk.of_bits Arith.DotS.sum_verified7 sse2_checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      dotV := fun c hc => by
        rcases hc with rfl | rfl | rfl
        · exact FnOk.of_bits Arith.DotS.sum_verified5 sse2_checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        · exact FnOk.of_bits Arith.DotS.sum_verified6 sse2_checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        · exact FnOk.of_bits Arith.DotS.sum_verified8 sse2_checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      addWin := FnOk.of_bits (Arith.AddWindows.verified false) sse2_checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      bitUnpack := FnOk.of_bits Pack.bitUnpack_verified sse2_checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      unpackT1 := FnOk.of_bits Pack.unpackT1_verified sse2_checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rowPack := FnOk.of_bits (Round.RowPack.row_verified false) sse2_checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      bitPack := FnOk.of_bits Pack.bitPack_verified sse2_checks.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rejBounded := .of_bits Sample.RejBoundedShort.verified (by decide +kernel)
      expandMask8 :=
        have h := Proof.MlKem.X86_64.nospMx_of (c := Backend.sse2.expandMask8) (by lit_decide)
        ⟨Mask8.expandMask8_verified Pack.UnpackY.unpackerOk (by lit_decide), h.1, h.2, by lit_decide, by lit_decide, Code.all_of_spTest (by lit_decide)⟩
      ahead := fun _ _ h => nomatch h
      rej7 :=
        have h := fnOkB_spec (d := 3) (c := Backend.sse2.rej7) (by decide +kernel)
        .of ⟨h.1, h.2.1⟩ h.2.2.1 h.2.2.2.1 h.2.2.2.2
      rej3 :=
        have h := fnOkB_spec (d := 3) (c := Backend.sse2.rej3) (by decide +kernel)
        .of ⟨h.1, h.2.1⟩ h.2.2.1 h.2.2.2.1 h.2.2.2.2 }
  features := []
  level := .sse
  sides := sse2_sides

end VG.Proof.MlDsa.X86_64
