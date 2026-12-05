module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.Streams4
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Started
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.M4Verified
public import VerifiedGarbage.Proof.Sha3.Seed66
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Sha3.Arith
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.Streams4
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Started
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.M4Verified
meta import VerifiedGarbage.Proof.Sha3.Seed66
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT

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

theorem start_ok (hp : (s4K v).pre σ) {s : State} (h : SI σ (fun i _ => 50 ≤ i ∨ i < 25) s) {fast : Bool} : WP isa (squeeze2 fast) s (SQ σ 2) := by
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

theorem correct {fast : Bool} (σ : State) (hp : (s4K true).pre σ) :
    ∃ t s', Exec isa (streams4Avx2 fast) σ t s' ∧ abiPreserved σ s' ∧ (s4K true).post σ s' := by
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

theorem ct {fast v : Bool} : ConstantTime isa (s4K v).pre (s4K v).pub (streams4Avx2 fast) := by
  cases fast <;> exact VG.Taint.constantTime (A := X86_64.taint) _ agree (by taint_decide)

theorem ct_base {v : Bool} : ConstantTime isa (s4K v).pre (s4K v).pub streams4 :=
  VG.Taint.constantTime (A := X86_64.taint) _ agree (by taint_decide)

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

theorem verified_of {v : Bool} {c : Prog isa} (hc : ∀ σ, (s4K v).pre σ → ∃ t s', Exec isa c σ t s' ∧ abiPreserved σ s' ∧ (s4K v).post σ s')
    (ht : ConstantTime isa (s4K v).pre (s4K v).pub c) : Verified X86_64.target c (streams4Contract v X86_64.abi) :=
  Verified.of_correct hc ht
    { pre := by
        intro s h
        sig_pre [streams4Contract, streams4Sig, s4K, X86_64.abi, X86_64.argRegs] at h
        sig_split h
        rename_i h1 h2 h3 _ h5 _ h7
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

theorem streams4Avx2_verified {fast : Bool} : Verified X86_64.target (streams4Avx2 fast) (streams4Contract true X86_64.abi) :=
  verified_of correct ct

theorem streams4_verified : Verified X86_64.target streams4 (streams4Contract false X86_64.abi) :=
  verified_of (fun σ _ => correct_base σ) ct_base

end VG.Proof.MlDsa.X86_64.Streams4
