module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.MasksAhead
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
public import VerifiedGarbage.Proof.Sha3.X86_64.X4.Shake66
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Sha3.Arith
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.MasksAhead
meta import VerifiedGarbage.Proof.Sha3.X86_64.X4.Shake66
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Sha3.Arith
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Proof.Framework.X86_64.Reduce
meta import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly

/-!
# ML-DSA on x86-64: `vg_mldsa_masks_ahead`, proven

The proof of `Proof/Sha3/X86_64/X4/Shake66.lean`, but that the eight states start
from values of their own (`X`): state 0 is the sponge that absorbs `msg`, a block
before each permutation (`xor_ok`), and state `k` the output of the seed of `k`
(`B`). `setup_ok`: the states hold the zero state and the padded seeds, and the
table the round constants. Each iteration of the loop takes `X n` to `X (n + 1)`
and writes a block of each output (`block_ok`); `result_ok` copies state 0.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sample.Ahead

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sample.Ahead
open VG.Impl.Sha3.X86_64.Shake34 (sOff zero)
open VG.Impl.Sha3.X86_64 (at_)
open VG.Impl.Sha3.X86_64.X4 (rcTable)
open VG.Proof.MlKem.X86_64 hiding ea_at sx_ofNat
open VG.Proof.Sha3.Seed66 (A0 byteOf_A0 sByte sByte_A0)
open VG.Spec.Sha3 (bytesAt RC keccakF stateAt absorb xorBytes laneOfBytes)
open VG.Proof.Sha3 (iterF iterF_succ byteOf byteOf_eq getElem!_eq absorbN absorbN_succ absorb_eq)
open VG.Proof.Sha3.X86_64 (ea_at wp_mov wp_movm wp_movi64 wp_store wp_nil wp_addi wp_subi wp_mov32i)
open VG.Proof.Sha3.X86_64.X4 (q4 la Lanes4 Pre4 wp_vmovq wp_vbcast wp_vst wp_vxor wp_vxorLd VUpd readW_write256 q4_ymm lane_ext UnzPre unzipR unzip4_ok)
open VG.Proof.Sha3.X86_64.Shake66 (vz_ok last_val)

/-- The seeds of the masks from the counter `κ`: `ρ″`, then the counter of the mask, little-endian. -/
def seedK (rho : List Byte) (κ k : Nat) : List Byte := rho ++ [BitVec.ofNat 8 (κ + k), BitVec.ofNat 8 ((κ + k) / 256)]

/-- `κ`, the 8 bytes after `ρ″`. -/
abbrev kapOf (s : State) : Nat := (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 64) 64).toNat

/-- The contract of a function that absorbs the `n` bytes at `msg` into the state it writes to `st`, and writes
the first 680 bytes of the output of the seed of mask `k < m` to `out + off k`:
`(rho = rdi, msg = rsi, out = rdx, st = rcx, scratch = r8)`. -/
def aheadC (n m : Nat) (off : Nat → Nat) : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rdi, 72⟩, ⟨s.gpr .rsi, n⟩] ∧ s.wr = [⟨s.gpr .rdx, 5440⟩, ⟨s.gpr .rcx, 200⟩, ⟨s.gpr .r8, 2368⟩] ∧
    kapOf s + 7 ≤ 2 ^ 16 ∧
    (∀ r ∈ [(⟨s.gpr .rdx, 5440⟩ : Region), ⟨s.gpr .rcx, 200⟩, ⟨s.gpr .r8, 2368⟩],
      Region.Disjoint ⟨s.gpr .rdi, 72⟩ r ∧ Region.Disjoint ⟨s.gpr .rsi, n⟩ r ∧ (retR s).Disjoint r) ∧
    Region.Disjoint ⟨s.gpr .rdx, 5440⟩ ⟨s.gpr .r8, 2368⟩ ∧ Region.Disjoint ⟨s.gpr .rdx, 5440⟩ ⟨s.gpr .rcx, 200⟩ ∧
    Region.Disjoint ⟨s.gpr .rcx, 200⟩ ⟨s.gpr .r8, 2368⟩
  post s s' :=
    (∀ k < m, ∀ p < 680, s'.mem (s.gpr .rdx + BitVec.ofNat 64 (off k + p)) =
      sByte (seedK (bytesAt s.mem (s.gpr .rdi) 64) (kapOf s) k) p) ∧
    stateAt s'.mem (s.gpr .rcx) = absorb 136 (bytesAt s.mem (s.gpr .rsi) n)
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .rsp = s₂.gpr .rsp

/-- `vg_mldsa_masks_ahead(rho = rdi, msg = rsi, out = rdx, st = rcx, scratch = r8)`. -/
abbrev aheadK : Contract isa := aheadC 680 7 fun k => 680 * (k + 1)

section
variable (σ : State)
/-- `scratch + off`. -/
abbrev at' (off : Nat) : Addr := σ.gpr .r8 + BitVec.ofNat 64 off
abbrev scrR : Region := ⟨σ.gpr .r8, 2368⟩
abbrev outR : Region := ⟨σ.gpr .rdx, 5440⟩
abbrev stR : Region := ⟨σ.gpr .rcx, 200⟩
abbrev msg : List Byte := bytesAt σ.mem (σ.gpr .rsi) 680
/-- The seed of state `k`, for `k ≠ 0`. -/
abbrev B (k : Nat) : List Byte := seedK (bytesAt σ.mem (σ.gpr .rdi) 64) (kapOf σ) (k - 1)
/-- State `k` after `n` blocks. -/
def X (n k : Nat) : Spec.Sha3.State := if k = 0 then absorbN 136 (msg σ) n else iterF n (A0 (B σ k))
/-- Quadword `k` of row `i` of the working space: the states and the round constants. -/
def V (i k : Nat) : BitVec 64 := if i < 50 then (X σ 0 (4 * (i / 25) + k))[i % 25]! else RC (i - 50)
end

/-- The registers it may change. -/
abbrev vol : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

/-- What holds from `args` on. -/
structure E (σ s : State) : Prop where
  keep : Keep vol σ s
  frame : Frame [outR σ, scrR σ] σ.mem s.mem
  rdi : s.gpr .rdi = σ.gpr .r8
  rsi : s.gpr .rsi = at' σ 800
  rcx : s.gpr .rcx = at' σ 2368
  r9 : s.gpr .r9 = σ.gpr .rcx

variable {σ : State}

theorem B_length (k : Nat) : (B σ k).length = 66 := by
  rw [B, seedK, List.length_append, VG.Proof.Sha3.bytesAt_length]; rfl

theorem at'_add (a b : Nat) : at' σ a + BitVec.ofNat 64 b = at' σ (a + b) := Offset.add_add _ _ _

theorem la_at' (a i k : Nat) : la (at' σ a) i k = at' σ (a + (32 * i + 8 * k)) := at'_add _ _

theorem in_scr {N K : Nat} {off : Nat → Nat} (hp : (aheadC N K off).pre σ) {s : State} (hw : s.wr = σ.wr) {a n : Nat} (h : a + n ≤ 2368) :
    InRegions s.wr (at' σ a) n :=
  ⟨scrR σ, by rw [hw, hp.2.1]; simp, Offset.contains_base _ h (by omega_using [h])⟩

theorem in_scr' {N K : Nat} {off : Nat → Nat} (hp : (aheadC N K off).pre σ) {s : State} (hw : s.wr = σ.wr) {a n : Nat} (h : a + n ≤ 2368) :
    InRegions (s.rd ++ s.wr) (at' σ a) n := (in_scr hp hw h).imp fun _ h => ⟨List.mem_append_right _ h.1, h.2⟩

theorem E.step {s s' : State} (h : E σ s) {rs : List Reg} (hk : Keep rs s s') (hrs : ∀ r ∈ rs, r ∈ vol)
    (h1 : Reg.rdi ∉ rs) (h2 : Reg.rsi ∉ rs) (h3 : Reg.rcx ∉ rs) (h4 : Reg.r9 ∉ rs) {ws : List Region} (hf : Frame ws s.mem s'.mem)
    (hws : ∀ r ∈ ws, Region.Sub r (outR σ) ∨ Region.Sub r (scrR σ)) : E σ s' :=
  ⟨(h.keep.trans hk).mono fun r hr => (List.mem_append.mp hr).elim id (hrs r),
    h.frame.trans (hf.sub fun r hr => (hws r hr).elim (fun h => ⟨outR σ, by simp, h⟩) fun h => ⟨scrR σ, by simp, h⟩),
    (hk.gpr h1).trans h.rdi, (hk.gpr h2).trans h.rsi, (hk.gpr h3).trans h.rcx, (hk.gpr h4).trans h.r9⟩

theorem E.keep' {s s' : State} (h : E σ s) {rs : List Reg} (hk : Keep rs s s') (hrs : ∀ r ∈ rs, r ∈ vol)
    (h1 : Reg.rdi ∉ rs) (h2 : Reg.rsi ∉ rs) (h3 : Reg.rcx ∉ rs) (h4 : Reg.r9 ∉ rs) (hm : s'.mem = s.mem) : E σ s' :=
  h.step hk hrs h1 h2 h3 h4 (ws := []) (by rw [hm]; exact Frame.refl _ _) (by simp)

/-! ## The states and the round constants -/

/-- After `args`, with the quadwords `D` of the rows written. -/
structure SI (σ : State) (D : Nat → Nat → Prop) (s : State) : Prop where
  e : E σ s
  r10 : s.gpr .r10 = σ.gpr .rdi
  r11 : s.gpr .r11 = σ.gpr .rsi
  r8 : s.gpr .r8 = σ.gpr .rdx
  row : ∀ i < 74, ∀ k < 4, D i k → s.mem.readW (at' σ (32 * i + 8 * k)) 64 = V σ i k

theorem SI.mono {D D' : Nat → Nat → Prop} {s : State} (h : SI σ D s) (hd : ∀ i < 74, ∀ k < 4, D' i k → D i k) :
    SI σ D' s :=
  ⟨h.e, h.r10, h.r11, h.r8, fun i hi k hk h' => h.row i hi k hk (hd i hi k hk h')⟩

theorem SI.regs {D : Nat → Nat → Prop} {s s' : State} (h : SI σ D s) (hm : s'.mem = s.mem) (hk : Keep [.rax, .rdx] s s') :
    SI σ D s' :=
  ⟨h.e.keep' hk (by decide) (by decide) (by decide) (by decide) (by decide) hm, (hk.gpr (by decide)).trans h.r10,
    (hk.gpr (by decide)).trans h.r11, (hk.gpr (by decide)).trans h.r8, fun i hi k hk => by rw [hm]; exact h.row i hi k hk⟩

/-- After a write of `n` bytes at `e` of the working space: what it wrote has to be shown, and the rest holds. -/
theorem SI.write {D D' : Nat → Nat → Prop} {s s' : State} (h : SI σ D s) {e n : Nat} (hn : e + n ≤ 2368) {v : BitVec (8 * n)}
    (hm : s'.mem = s.mem.writeW (at' σ e) v) (hk : Keep [.rax, .rdx] s s')
    (hd : ∀ i < 74, ∀ k < 4, D' i k → (D i k ∧ (32 * i + 8 * k + 8 ≤ e ∨ e + n ≤ 32 * i + 8 * k)) ∨
      s'.mem.readW (at' σ (32 * i + 8 * k)) 64 = V σ i k) : SI σ D' s' := by
  have hf : Frame [⟨at' σ e, n⟩] s.mem s'.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (by
      rw [show 8 * n / 8 = n by omega_using []]; exact Region.contains_self _ _)
  refine ⟨h.e.step hk (by decide) (by decide) (by decide) (by decide) (by decide) hf (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact .inr (Offset.sub_base _ (by omega_using [hn]))),
    (hk.gpr (by decide)).trans h.r10, (hk.gpr (by decide)).trans h.r11, (hk.gpr (by decide)).trans h.r8, fun i hi k hk' h' => ?_⟩
  rcases hd i hi k hk' h' with ⟨h1, ho⟩ | h1
  · rw [hf.readW (Region.contains_self _ _) (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (by omega_using [ho]) (by omega_using [hi, hk']) (by omega_using [hn]))
      (by decide)]
    exact h.row i hi k hk' h1
  · exact h1

/-- A row stored from `x`. -/
theorem st_ok {N K : Nat} {off : Nat → Nat} (hp : (aheadC N K off).pre σ) {D : Nat → Nat → Prop} {i : Nat} (hi : i < 74) {x : XReg} {s : State} (h : SI σ D s)
    {Z : Nat → Prop} (hv : ∀ k < 4, Z k → q4 s x k = V σ i k) {is : List Instr} {Q : State → Prop}
    (kont : ∀ s', SI σ (fun j k => j ≠ i ∧ D j k ∨ j = i ∧ Z k) s' → s'.gpr = s.gpr → (∀ y k, q4 s' y k = q4 s y k) →
      WP isa (.block is) s' Q) :
    WP isa (.block (Impl.Sha3.X86_64.X4.st .rdi i x :: is)) s Q := by
  refine wp_vst (a := at' σ (32 * i)) (by rw [ea_at, h.e.rdi])
    (in_scr hp h.e.keep.2.2 (by omega_using [hi])) fun s' g q m r w' => kont s' ?_ g q
  refine h.write (e := 32 * i) (n := 32) (by omega_using [hi]) m ⟨fun _ _ => by rw [g], r, w'⟩ fun j hj k hk hd => ?_
  rcases hd with ⟨hne, hd⟩ | ⟨rfl, hz⟩
  · exact .inl ⟨hd, by omega_using [hk, hne]⟩
  · right
    rw [at', ← Offset.add_add, m, readW_write256 _ _ _ hk, q4_ymm _ _ hk, hv k hk hz]

theorem rc_ok {N K : Nat} {off : Nat → Nat} (hp : (aheadC N K off).pre σ) {s : State} (h : SI σ (fun _ _ => False) s) :
    WP isa (.block (rcTable .rdi 50)) s (SI σ fun i _ => 50 ≤ i) := by
  refine WP.mono (wp_range_flatMap (M := isa) (fun r s => SI σ (fun i _ => 50 ≤ i ∧ i < 50 + r) s) (fun r s hr h => ?_)
    24 (Nat.le_refl _) s (h.mono fun _ _ _ _ h => by omega_using [h])) fun _ h => h.mono fun _ h1 _ _ h2 => ⟨h2, h1⟩
  refine wp_movi64 fun s₁ u₁ => wp_vmovq fun s₂ u₂ => wp_vbcast fun s₃ u₃ =>
    st_ok (i := 50 + r) (Z := fun _ => True) hp (by omega_using [hr])
      (h.regs (u₃.mem.trans (u₂.mem.trans u₁.mem)) ⟨fun g hg => by
        rw [u₃.gpr, u₂.gpr, u₁.other g fun e => hg (by simp [e])], u₃.rd.trans (u₂.rd.trans u₁.rd), u₃.wr.trans (u₂.wr.trans u₁.wr)⟩)
      (fun k hk _ => ?_) fun _ h _ _ => wp_nil (h.mono fun _ _ _ _ h => by omega_using [h])
  rw [u₃.val k hk, u₂.val 0 (by decide), ite_eq_left rfl, u₁.gpr, V, ifn (by omega_using []), Nat.add_sub_cancel_left]

/-! ## The seeds -/

theorem X_zero : X σ 0 0 = Spec.Sha3.zero := rfl

theorem X_seed {n k : Nat} (h : k ≠ 0) : X σ n k = iterF n (A0 (B σ k)) := ifn h _ _

theorem zero_get {i : Nat} (hi : i < 25) : (Spec.Sha3.zero)[i]! = 0 := by
  rw [getElem!_eq _ hi]; exact Vector.getElem_replicate hi

theorem V_eq {i k : Nat} (h : i < 50) : V σ i k = (X σ 0 (4 * (i / 25) + k))[i % 25]! := ifp h _ _

theorem V_zero {i k : Nat} (h : i < 25) (hk : k = 0) : V σ i k = 0 := by
  subst hk
  rw [V_eq (by omega_using [h]), show 4 * (i / 25) + 0 = 0 by omega_using [h], X_zero, zero_get (by omega_using [])]

/-- Lane `i` of a padded seed, by its bytes. -/
theorem lane_A0 {i k : Nat} (hi : i < 25) {v : BitVec 64} (h : ∀ j < 8, v.extractLsb' (8 * j) 8 =
    if 8 * i + j < 66 then (B σ k).getD (8 * i + j) 0 else if 8 * i + j = 66 then 0x1f else if 8 * i + j = 135 then 0x80 else 0) :
    (A0 (B σ k))[i]! = v := by
  refine lane_ext fun j hj => ?_
  rw [h j hj, ← byteOf_A0 (B_length k) (by omega_using [hi, hj]), byteOf_eq _ hi hj, getElem!_eq _ hi]

/-- `V` in the state of a seed. -/
theorem V_seed {i k : Nat} (h : i < 50) (hk : 4 * (i / 25) + k ≠ 0) {v : BitVec 64} (hv : ∀ j < 8, v.extractLsb' (8 * j) 8 =
    if 8 * (i % 25) + j < 66 then (B σ (4 * (i / 25) + k)).getD (8 * (i % 25) + j) 0 else if 8 * (i % 25) + j = 66 then 0x1f
      else if 8 * (i % 25) + j = 135 then 0x80 else 0) : V σ i k = v := by
  rw [V_eq h, X_seed hk]
  exact lane_A0 (by omega_using []) hv

theorem zero_val {i k : Nat} (hi : i < 50) (h9 : 9 ≤ i % 25) (h : i % 25 ≠ 16) : V σ i k = 0 := by
  by_cases h0 : 4 * (i / 25) + k = 0
  · exact V_zero (by omega_using [h0]) (by omega_using [h0])
  · exact V_seed hi h0 fun j hj => by
      rw [ifn (by omega_using [h9]), ifn (by omega_using [h9]), ifn (by omega_using [h, hj])]
      exact BitVec.extractLsb'_zero

/-- The rows of the zeros stored: those before `N`, but not the seeds' lanes. -/
def ZD (N i k : Nat) : Prop := 50 ≤ i ∨ i < N ∧ (9 ≤ i % 25 ∧ i % 25 ≠ 16 ∨ i < 25 ∧ k = 0)

theorem zero_ok (hp : aheadK.pre σ) {g : Nat} (hg : g < 2) {s : State}
    (h : SI σ (ZD (25 * g)) s) (h0 : ∀ k < 4, q4 s .xmm0 k = 0) :
    WP isa (.block (zero g)) s fun s' => SI σ (ZD (25 * (g + 1))) s' ∧ ∀ k < 4, q4 s' .xmm0 k = 0 := by
  rw [show zero g = (List.range 25).flatMap fun i => [Impl.Sha3.X86_64.X4.st .rdi (25 * g + i) .xmm0] from rfl]
  refine WP.mono (wp_range_flatMap (M := isa) (fun n s => SI σ (ZD (25 * g + n)) s ∧
      ∀ k < 4, q4 s .xmm0 k = 0) (fun n s hn h => ?_) 25 (Nat.le_refl _) s ⟨h, h0⟩) fun _ h => h
  refine st_ok (i := 25 * g + n) (Z := fun k => 9 ≤ n ∧ n ≠ 16 ∨ g = 0 ∧ k = 0) hp (by omega_using [hg, hn]) h.1 (fun k hk hz => ?_)
    fun s' h' _ hq => wp_nil ⟨h'.mono fun i hi k hk hd => ?_, fun k hk => by rw [hq, h.2 k hk]⟩
  · rw [h.2 k hk]
    rcases hz with hz | hz
    · rw [zero_val (by omega_using [hg, hn]) (by omega_using [hz, hn]) (by omega_using [hz, hn])]
    · rw [V_zero (by omega_using [hz, hn]) hz.2]
  · unfold ZD at hd ⊢; omega_using [hd, hg, hn]

/-- A quadword of a state stored. -/
theorem sq_ok (hp : aheadK.pre σ) {D D' : Nat → Nat → Prop} {K i : Nat} (hK : K < 8) (hi : i < 25) {s : State} (h : SI σ D s) {r : Reg}
    (hv : V σ (25 * (K / 4) + i) (K % 4) = s.gpr r) (hd : ∀ j < 74, ∀ k < 4, D' j k → D j k ∨ j < 50 ∧ 4 * (j / 25) + k = K ∧ j % 25 = i)
    {is : List Instr} {Q : State → Prop} (kont : ∀ s', SI σ D' s' → s'.gpr = s.gpr → WP isa (.block is) s' Q) :
    WP isa (.block (.store (at_ .rdi (sOff K i)) r :: is)) s Q := by
  refine wp_store (a := at' σ (sOff K i)) (by rw [ea_at, h.e.rdi])
    (in_scr hp h.e.keep.2.2 (by unfold sOff; omega_using [hi, hK])) fun s' g m r' w' => kont s' ?_ g
  refine h.write (e := sOff K i) (n := 8) (by unfold sOff; omega_using [hi, hK]) m ⟨fun _ _ => by rw [g], r', w'⟩ fun j hj k hk h' => ?_
  by_cases e : j < 50 ∧ 4 * (j / 25) + k = K ∧ j % 25 = i
  · right
    obtain ⟨e1, e2, e3⟩ := e
    rw [show 32 * j + 8 * k = sOff K i by unfold sOff; omega_using [e1, e2, e3, hk], m, Mem.readW_writeW_self64, ← hv,
      show 25 * (K / 4) + i = j by omega_using [e2, e3, hk], show K % 4 = k by omega_using [e2, hk]]
  · exact .inl ⟨(hd j hj k hk h').resolve_right e, by unfold sOff; omega_using [e, hk, hj, hi, hK]⟩

/-- `lane7`, of the value `v` of lane `i` of every seed. -/
theorem lane7_ok (hp : aheadK.pre σ) {D D' : Nat → Nat → Prop} {i : Nat} (hi : i < 25) {s : State} (h : SI σ D s) (hdx : s.gpr .rdx = 0)
    (hv : ∀ j < 50, ∀ k < 4, j % 25 = i → 4 * (j / 25) + k ≠ 0 → V σ j k = s.gpr .rax)
    (hd : ∀ j < 74, ∀ k < 4, D' j k → D j k ∨ j < 50 ∧ j % 25 = i) :
    WP isa (.block (lane7 i)) s fun s' => SI σ D' s' ∧ s'.gpr .rdx = 0 := by
  refine wp_vmovq fun s₁ u₁ => wp_vbcast fun s₂ u₂ => ?_
  have q : ∀ k < 4, q4 s₂ .xmm1 k = s.gpr .rax := fun k hk => by rw [u₂.val k hk, u₁.val 0 (by decide), ite_eq_left rfl]
  refine st_ok (i := i) (Z := fun k => k ≠ 0) hp (by omega_using [hi])
    (h.regs (u₂.mem.trans u₁.mem) ⟨fun g _ => by rw [u₂.gpr, u₁.gpr], u₂.rd.trans u₁.rd, u₂.wr.trans u₁.wr⟩)
    (fun k hk hz => by rw [q k hk, hv i (by omega_using [hi]) k hk (Nat.mod_eq_of_lt hi) (by omega_using [hz])]) fun s₃ h₃ g₃ q₃ => ?_
  refine st_ok (i := 25 + i) (Z := fun _ => True) hp (by omega_using [hi]) h₃
    (fun k hk _ => by rw [q₃, q k hk, hv (25 + i) (by omega_using [hi]) k hk (by omega_using [hi]) (by omega_using [])]) fun s₄ h₄ g₄ _ => ?_
  have dx : s₄.gpr .rdx = 0 := by rw [g₄, g₃, u₂.gpr, u₁.gpr, hdx]
  refine sq_ok (K := 0) (i := i) (D' := D') hp (by decide) hi h₄ ?_ (fun j hj k hk h' => ?_) fun s₅ h₅ g₅ => wp_nil ⟨h₅, by rw [g₅, dx]⟩
  · rw [dx]; exact V_zero (by omega_using [hi]) rfl
  · have := hd j hj k hk h'
    by_cases e1 : j = i
    · by_cases e2 : k = 0
      · exact .inr ⟨by omega_using [e1, hi], by omega_using [e1, e2, hi], by omega_using [e1, hi]⟩
      · exact .inl (.inl ⟨by omega_using [e1], .inr ⟨e1, e2⟩⟩)
    · by_cases e2 : j = 25 + i
      · exact .inl (.inr ⟨e2, trivial⟩)
      · exact .inl (.inl ⟨e2, .inl ⟨e1, this.resolve_right (by omega_using [e1, e2, hi])⟩⟩)

theorem in_rho {a n : Nat} (h : a + n ≤ 72) :
    (⟨σ.gpr .rdi, 72⟩ : Region).Contains (σ.gpr .rdi + BitVec.ofNat 64 a) n :=
  Offset.contains_base _ h (by omega_using [h])

/-- What the seeds are from is unchanged. -/
theorem rho_readW {N K : Nat} {off : Nat → Nat} (hp : (aheadC N K off).pre σ) {s : State} (h : E σ s) {a : Nat} (ha : a + 8 ≤ 72) :
    s.mem.readW (σ.gpr .rdi + BitVec.ofNat 64 a) 64 = σ.mem.readW (σ.gpr .rdi + BitVec.ofNat 64 a) 64 :=
  h.frame.readW (in_rho ha) (by simpa using ⟨(hp.2.2.2.1 (outR σ) (by simp)).1, (hp.2.2.2.1 (scrR σ) (by simp)).1⟩) (by decide)

theorem rho_in {N K : Nat} {off : Nat → Nat} (hp : (aheadC N K off).pre σ) {s : State} (h : E σ s) {a : Nat} (ha : a + 8 ≤ 72) :
    InRegions (s.rd ++ s.wr) (σ.gpr .rdi + BitVec.ofNat 64 a) 8 :=
  ⟨⟨σ.gpr .rdi, 72⟩, by rw [h.keep.2.1, hp.1]; simp, in_rho ha⟩

theorem B_lo {k q : Nat} (hq : q < 64) : (B σ k).getD q 0 = σ.mem (σ.gpr .rdi + BitVec.ofNat 64 q) := by
  rw [B, seedK, List.getD, List.getElem?_append_left (by rw [VG.Proof.Sha3.bytesAt_length]; exact hq), ← List.getD, VG.Proof.MlKem.bytesAt_getD _ _ hq]

theorem B_hi {k q : Nat} : (B σ k).getD (64 + q) 0 = [BitVec.ofNat 8 (kapOf σ + (k - 1)), BitVec.ofNat 8 ((kapOf σ + (k - 1)) / 256)].getD q (0 : Byte) := by
  rw [B, seedK, List.getD, List.getElem?_append_right (by rw [VG.Proof.Sha3.bytesAt_length]; omega_using []), VG.Proof.Sha3.bytesAt_length, Nat.add_sub_cancel_left, ← List.getD]

/-- The bytes of lane 8: the counter and the suffix. -/
theorem ctr_byte {x : Nat} (hx : x < 2 ^ 16) : ∀ j < 8, (BitVec.ofNat 64 (x + 0x1f0000)).extractLsb' (8 * j) 8 =
    if j < 2 then [BitVec.ofNat 8 x, BitVec.ofNat 8 (x / 256)].getD j (0 : Byte) else if j = 2 then 0x1f else 0 := by
  intro j hj
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp <;> omega

/-- With the lanes before `I`, and lane 16 if `L`. -/
def LD (I : Nat) (L : Prop) (i k : Nat) : Prop := ZD 50 i k ∨ i % 25 < I ∨ L ∧ i % 25 = 16

theorem lo_ok (hp : aheadK.pre σ) {I : Nat} (hI : I < 8) {s : State} (h : SI σ (LD I False) s ∧ s.gpr .rdx = 0) :
    WP isa (.block (.mov .rax (.mem (at_ .r10 (8 * I))) :: lane7 I)) s fun s' => SI σ (LD (I + 1) False) s' ∧ s'.gpr .rdx = 0 := by
  refine wp_movm (a := σ.gpr .rdi + BitVec.ofNat 64 (8 * I)) (by rw [ea_at, h.1.r10]) (rho_in hp h.1.e (by omega_using [hI])) fun s₁ u₁ => ?_
  refine lane7_ok (D' := LD (I + 1) False) hp (by omega_using [hI])
    (h.1.regs u₁.mem ⟨fun g hg => u₁.other g fun e => hg (by simp [e]), u₁.rd, u₁.wr⟩) (by rw [u₁.other _ (by decide), h.2])
    (fun j hj k hk e h0 => ?_) fun j hj k hk hd => ?_
  · rw [u₁.gpr, rho_readW hp h.1.e (by omega_using [hI])]
    refine V_seed hj h0 fun q hq => ?_
    rw [e, ifp (by omega_using [hI, hq]), B_lo (by omega_using [hI, hq]), byte_readW _ _ (by omega_using [hq]), Offset.add_add]
  · unfold LD ZD at hd ⊢; omega_using [hd, hj, hk]

theorem ctr_ok (hp : aheadK.pre σ) {K : Nat} (hK : K < 7) {s : State}
    (h : SI σ (fun i k => LD 8 True i k ∨ 4 * (i / 25) + k ≤ K) s ∧ s.gpr .rax = BitVec.ofNat 64 (kapOf σ + K + 0x1f0000)) :
    WP isa (.block [.store (at_ .rdi (sOff (K + 1) 8)) .rax, .alu .add .rax (.imm 1)]) s fun s' =>
      SI σ (fun i k => LD 8 True i k ∨ 4 * (i / 25) + k ≤ K + 1) s' ∧ s'.gpr .rax = BitVec.ofNat 64 (kapOf σ + (K + 1) + 0x1f0000) := by
  have hk := hp.2.2.1
  refine sq_ok (K := K + 1) (i := 8) (D' := fun i k => LD 8 True i k ∨ 4 * (i / 25) + k ≤ K + 1) hp (by omega_using [hK]) (by decide) h.1 ?_ (fun j hj k hk hd => ?_)
    fun s₁ h₁ g₁ => wp_addi fun s₂ u₂ => wp_nil ⟨h₁.regs u₂.mem ⟨fun g hg => u₂.other g fun e => hg (by simp [e]), u₂.rd, u₂.wr⟩, ?_⟩
  · rw [h.2]
    refine V_seed (by omega_using [hK]) (by omega_using [hK]) fun q hq => ?_
    rw [show 4 * ((25 * ((K + 1) / 4) + 8) / 25) + (K + 1) % 4 = K + 1 by omega_using [], show (25 * ((K + 1) / 4) + 8) % 25 = 8 by omega_using [],
      ctr_byte (by omega_using [hk, hK]) q hq]
    by_cases h2 : q < 2
    · rw [ifp h2, ifp (by omega_using [h2]), show 8 * 8 + q = 64 + q from rfl, B_hi, Nat.add_sub_cancel]
    · rw [ifn h2, ifn (show ¬ 8 * 8 + q < 66 by omega_using [h2]), ifn (show ¬ 8 * 8 + q = 135 by omega_using [hq])]
      by_cases e : q = 2
      · rw [ifp e, ifp (by omega_using [e])]
      · rw [ifn e, ifn (by omega_using [e])]
  · unfold LD ZD at hd ⊢; omega_using [hd, hj, hk]
  · rw [u₂.gpr, g₁, h.2, show (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    exact congrArg _ (by omega_using [])

theorem absorb_ok (hp : aheadK.pre σ) {s : State} (h : SI σ (fun i _ => 50 ≤ i) s) :
    WP isa (.block VG.Impl.MlDsa.X86_64.Sample.Ahead.absorb) s (SI σ fun _ _ => True) := by
  unfold VG.Impl.MlDsa.X86_64.Sample.Ahead.absorb
  refine wp_vxor fun s₁ u₁ => ?_
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (zero_ok hp (g := 0) (by decide) ((h.regs u₁.mem ⟨fun _ _ => by rw [u₁.gpr], u₁.rd, u₁.wr⟩).mono
    fun _ _ _ _ h => by unfold ZD at h; omega_using [h]) fun k hk => by rw [u₁.val k hk, BitVec.xor_self]; rfl) fun s₂ ⟨h₂, z₂⟩ => ?_
  refine WP.mono (zero_ok hp (g := 1) (by decide) h₂ z₂) fun s₃ ⟨h₃, _⟩ => wp_mov32i fun s₄ u₄ => wp_nil ?_
  refine WP.mono (wp_range_flatMap (M := isa) (fun I s => SI σ (LD I False) s ∧ s.gpr .rdx = 0) (fun I s hI h => lo_ok hp hI h)
    8 (Nat.le_refl _) s₄ ⟨(h₃.regs u₄.mem ⟨fun g hg => u₄.other g fun e => hg (by simp [e]), u₄.rd, u₄.wr⟩).mono fun i _ k _ hd => by
      unfold LD at hd; exact hd.resolve_right (by omega_using []), u₄.gpr⟩) fun s₅ ⟨h₅, dx₅⟩ => wp_movi64 fun s₆ u₆ => ?_
  refine WP.mono (lane7_ok (D' := LD 8 True) hp (by decide) (h₅.regs u₆.mem ⟨fun g hg => u₆.other g fun e => hg (by simp [e]), u₆.rd, u₆.wr⟩)
    (by rw [u₆.other _ (by decide), dx₅]) (fun j hj k hk e h0 => ?_) fun j hj k hk hd => ?_) fun s₇ ⟨h₇, _⟩ => ?_
  · rw [u₆.gpr]
    refine V_seed hj h0 fun q hq => ?_
    rw [e, last_val q hq, ifn (show ¬ 8 * 16 + q < 66 by omega_using []), ifn (show ¬ 8 * 16 + q < 66 by omega_using [])]
  · unfold LD ZD at hd ⊢; omega_using [hd, hj, hk]
  refine wp_movm (a := σ.gpr .rdi + BitVec.ofNat 64 64) (by rw [ea_at, h₇.r10]) (rho_in hp h₇.e (by decide)) fun s₈ u₈ => wp_addi fun s₉ u₉ => wp_nil ?_
  have hax : s₉.gpr .rax = BitVec.ofNat 64 (kapOf σ + 0 + 0x1f0000) := by
    rw [u₉.gpr, u₈.gpr, rho_readW hp h₇.e (by decide), show (0x1f0000 : BitVec 32).signExtend 64 = BitVec.ofNat 64 0x1f0000 from rfl, BitVec.ofNat_add,
      Nat.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine WP.mono (wp_range_flatMap (M := isa) (fun K s => SI σ (fun i k => LD 8 True i k ∨ 4 * (i / 25) + k ≤ K) s ∧
      s.gpr .rax = BitVec.ofNat 64 (kapOf σ + K + 0x1f0000)) (fun K s hK h => ctr_ok hp hK h) 7 (Nat.le_refl _) s₉
    ⟨(h₇.regs (u₉.mem.trans u₈.mem) ⟨fun g hg => by
        have hg : g ≠ .rax := fun e => hg (by simp [e])
        rw [u₉.other g hg, u₈.other g hg], u₉.rd.trans u₈.rd, u₉.wr.trans u₈.wr⟩).mono fun i hi k hk hd => ?_, hax⟩) fun _ h => h.1.mono fun i hi k hk _ => ?_
  · unfold LD ZD at hd ⊢; omega_using [hd, hi, hk]
  · unfold LD ZD; omega_using [hi, hk]

/-- The states before the first block, and the round constants. -/
theorem setup_ok (hp : aheadK.pre σ) : WP isa (.block (args ++ rcTable .rdi 50 ++ VG.Impl.MlDsa.X86_64.Sample.Ahead.absorb ++ ([.mov32 .r10 (.imm 5)] : List Instr))) σ
    fun s => (E σ s ∧ s.gpr .r11 = σ.gpr .rsi ∧ s.gpr .r8 = σ.gpr .rdx ∧ ∀ i < 74, ∀ k < 4, s.mem.readW (at' σ (32 * i + 8 * k)) 64 = V σ i k) ∧
      s.gpr .r10 = BitVec.ofNat 64 5 := by
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (WP.keep [.r10, .r11, .r9, .r8, .rdi, .rsi, .rcx] (Q := fun s => s.mem = σ.mem ∧ s.gpr .r10 = σ.gpr .rdi ∧ s.gpr .r11 = σ.gpr .rsi ∧
      s.gpr .r8 = σ.gpr .rdx ∧ s.gpr .rdi = σ.gpr .r8 ∧ s.gpr .rsi = at' σ 800 ∧ s.gpr .rcx = at' σ 2368 ∧ s.gpr .r9 = σ.gpr .rcx)
    (by unfold args; xrun; exact ⟨rfl, rfl⟩) (writesOnly_of (by rfl)))
    fun s ⟨⟨hm, h10, h11, h8, hdi, hsi, hcx, h9⟩, hk⟩ => ?_
  refine WP.mono (rc_ok hp ⟨⟨hk.mono (by decide), by rw [hm]; exact Frame.refl _ _, hdi, hsi, hcx, h9⟩, h10, h11, h8, fun _ _ _ _ h => h.elim⟩) fun s₁ h₁ => ?_
  refine WP.mono (absorb_ok hp h₁) fun s₂ h₂ => wp_mov32i fun s₃ u₃ => wp_nil ⟨?_, u₃.gpr⟩
  have hk₃ : Keep [.r10] s₂ s₃ := ⟨fun g hg => u₃.other g (by simpa using hg), u₃.rd, u₃.wr⟩
  exact ⟨h₂.e.keep' hk₃ (by decide) (by decide) (by decide) (by decide) (by decide) u₃.mem, (hk₃.gpr (by decide)).trans h₂.r11,
    (hk₃.gpr (by decide)).trans h₂.r8, fun i hi k hk => by rw [u₃.mem]; exact h₂.row i hi k hk trivial⟩

/-! ## A block of the message -/

/-- With the lanes `F` of the states and the bytes `D` of the outputs of the seeds written. -/
structure SQ (σ : State) (F : Nat → Nat → BitVec 64) (D : Nat → Nat → Prop) (s : State) : Prop where
  e : E σ s
  rc : ∀ r < 24, ∀ k < 4, s.mem.readW (at' σ (1600 + (32 * r + 8 * k))) 64 = RC r
  lanes : ∀ k < 8, ∀ i < 25, s.mem.readW (at' σ (sOff k i)) 64 = F k i
  out : ∀ k < 8, k ≠ 0 → ∀ p < 680, D k p → s.mem (σ.gpr .rdx + BitVec.ofNat 64 (680 * k + p)) = sByte (B σ k) p

/-- The lanes of the states `S`. -/
abbrev lns (S : Nat → Spec.Sha3.State) (k i : Nat) : BitVec 64 := (S k)[i]!

theorem SQ.mono {F F' : Nat → Nat → BitVec 64} {D D' : Nat → Nat → Prop} {s : State} (h : SQ σ F D s) (hF : ∀ k < 8, ∀ i < 25, F k i = F' k i)
    (hd : ∀ k < 8, ∀ p < 680, D' k p → D k p) : SQ σ F' D' s :=
  ⟨h.e, h.rc, fun k hk i hi => (h.lanes k hk i hi).trans (hF k hk i hi), fun k hk h0 p hp h' => h.out k hk h0 p hp (hd k hk p hp h')⟩

theorem SQ.regs {F : Nat → Nat → BitVec 64} {D : Nat → Nat → Prop} {s s' : State} (h : SQ σ F D s) (hm : s'.mem = s.mem) {rs : List Reg}
    (hk : Keep rs s s') (hrs : ∀ r ∈ rs, r ∈ [Reg.rax, .rdx, .r8, .r10, .r11]) : SQ σ F D s' :=
  ⟨h.e.keep' hk (fun r hr => (by decide : ∀ r ∈ [Reg.rax, .rdx, .r8, .r10, .r11], r ∈ vol) r (hrs r hr)) (fun h => absurd (hrs _ h) (by decide))
    (fun h => absurd (hrs _ h) (by decide)) (fun h => absurd (hrs _ h) (by decide)) (fun h => absurd (hrs _ h) (by decide)) hm,
    by rw [hm]; exact h.rc, by rw [hm]; exact h.lanes, by rw [hm]; exact h.out⟩

theorem out_scr {N K : Nat} {off : Nat → Nat} (hp : (aheadC N K off).pre σ) {a n b m : Nat} (h : a + n ≤ 5440) (h' : b + m ≤ 2368) :
    Region.Disjoint ⟨σ.gpr .rdx + BitVec.ofNat 64 a, n⟩ ⟨at' σ b, m⟩ :=
  (hp.2.2.2.2.1.sub_left (Offset.sub_base _ h)).sub_right (Offset.sub_base _ h')

/-- A byte of the output after writes to the working space. -/
theorem out_frame {N K : Nat} {off : Nat → Nat} (hp : (aheadC N K off).pre σ) {s s' : State} {ws : List (Nat × Nat)} (hf : Frame (ws.map fun w => ⟨at' σ w.1, w.2⟩) s.mem s'.mem)
    (hw : ∀ w ∈ ws, w.1 + w.2 ≤ 2368) {a : Nat} (ha : a < 5440) :
    s'.mem (σ.gpr .rdx + BitVec.ofNat 64 a) = s.mem (σ.gpr .rdx + BitVec.ofNat 64 a) := by
  have := hf.bytes (R := ⟨σ.gpr .rdx + BitVec.ofNat 64 a, 1⟩) (fun r hr => by
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hr
    exact out_scr hp (by omega_using [ha]) (hw w hw')) (show 1 ≤ 2 ^ 64 by decide) (i := 0) (show 0 < 1 by decide)
  rwa [BitVec.add_zero] at this

theorem wp_vmovqLd {s : State} {is : List Instr} {Q : State → Prop} {d : XReg} {m : MemOp} {a : Addr} (ha : s.ea m = a)
    (hin : InRegions (s.rd ++ s.wr) a 8)
    (k : ∀ s', VUpd s s' d (fun i => if i = 0 then s.mem.readW a 64 else 0) → WP isa (.block is) s' Q) :
    WP isa (.block (.vmovqLoad d m :: is)) s Q := by
  refine VG.Proof.Sha3.X86_64.WP.cons (s' := s.setV .l128 d ((0 : BitVec 64) ++ s.mem.readW a 64) 0)
    (by simp only [reduceExec, ha, State.load64, hin, ite_true, Option.map_some])
    (k _ ⟨fun i hi => ?_, fun r hr i _ => ?_, by simp, by simp, by simp, by simp⟩)
  · simp only [q4, State.lane_setV128, ite_true]
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp only [VG.Proof.Sha3.X86_64.X4.qword_app0, VG.Proof.Sha3.X86_64.X4.qword_app1, Nat.reduceDiv, Nat.reduceMod, ite_true, ite_false,
        show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 0 by decide] <;> simp [qword]
  · simp only [q4, State.lane_setV128, ite_eq_right hr]

/-- Lane `i` of block `n` of the message. -/
abbrev mL (σ : State) (n i : Nat) : BitVec 64 := σ.mem.readW (σ.gpr .rsi + BitVec.ofNat 64 (136 * n + 8 * i)) 64

/-- The states with the first `I` lanes of block `n` absorbed. -/
def XF (σ : State) (n I k i : Nat) : BitVec 64 := if k = 0 ∧ i < I then lns (X σ n) k i ^^^ mL σ n i else lns (X σ n) k i

theorem in_msg {a n : Nat} (h : a + n ≤ 680) :
    (⟨σ.gpr .rsi, 680⟩ : Region).Contains (σ.gpr .rsi + BitVec.ofNat 64 a) n :=
  Offset.contains_base _ h (by omega_using [h])

theorem rd_msg (hp : aheadK.pre σ) {s : State} (h : E σ s) {a : Nat} (ha : a + 8 ≤ 680) :
    s.mem.readW (σ.gpr .rsi + BitVec.ofNat 64 a) 64 = σ.mem.readW (σ.gpr .rsi + BitVec.ofNat 64 a) 64 :=
  h.frame.readW (in_msg ha) (by simpa using ⟨(hp.2.2.2.1 (outR σ) (by simp)).2.1, (hp.2.2.2.1 (scrR σ) (by simp)).2.1⟩) (by decide)

theorem xor_step (hp : aheadK.pre σ) {n I : Nat} (hn : n < 5) (hI : I < 17) {D : Nat → Nat → Prop} {c d : BitVec 64} {s : State}
    (h : SQ σ (XF σ n I) D s ∧ s.gpr .r11 = σ.gpr .rsi + BitVec.ofNat 64 (136 * n) ∧ s.gpr .r8 = c ∧ s.gpr .r10 = d) :
    WP isa (.block [.vmovqLoad .xmm1 (at_ .r11 (8 * I)), Impl.Sha3.X86_64.X4.vbl .vpxor .xmm1 .xmm1 .rdi I, Impl.Sha3.X86_64.X4.st .rdi I .xmm1]) s
      fun s' => SQ σ (XF σ n (I + 1)) D s' ∧ s'.gpr .r11 = σ.gpr .rsi + BitVec.ofNat 64 (136 * n) ∧ s'.gpr .r8 = c ∧ s'.gpr .r10 = d := by
  obtain ⟨h, h11, h8, h10⟩ := h
  have hw := h.e.keep.2.2
  refine wp_vmovqLd (a := σ.gpr .rsi + BitVec.ofNat 64 (136 * n + 8 * I)) (by rw [ea_at, h11, Offset.add_add])
    ⟨⟨σ.gpr .rsi, 680⟩, by rw [h.e.keep.2.1, hp.1]; simp, in_msg (by omega_using [hn, hI])⟩ fun s₁ u₁ => ?_
  refine wp_vxorLd (p := at' σ (32 * I)) (by rw [ea_at, u₁.gpr, h.e.rdi]) (by rw [u₁.rd, u₁.wr]; exact in_scr' hp hw (by omega_using [hI])) fun s₂ u₂ => ?_
  refine wp_vst (a := at' σ (32 * I)) (by rw [ea_at, u₂.gpr, u₁.gpr, h.e.rdi])
    (by rw [u₂.wr, u₁.wr]; exact in_scr hp hw (by omega_using [hI])) fun s₃ g₃ _ m₃ r₃ w₃ => wp_nil ?_
  have g : s₃.gpr = s.gpr := by rw [g₃, u₂.gpr, u₁.gpr]
  have hm : s₃.mem = s.mem.writeW (at' σ (32 * I)) (s₂.ymm .xmm1) := by rw [m₃, u₂.mem, u₁.mem]
  have hk : Keep [] s s₃ := ⟨fun _ _ => by rw [g], by rw [r₃, u₂.rd, u₁.rd], by rw [w₃, u₂.wr, u₁.wr]⟩
  have hf : Frame (([(32 * I, 32)] : List (Nat × Nat)).map fun w => ⟨at' σ w.1, w.2⟩) s.mem s₃.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have far : ∀ {a}, a + 8 ≤ 2368 → (a + 8 ≤ 32 * I ∨ 32 * I + 32 ≤ a) → s₃.mem.readW (at' σ a) 64 = s.mem.readW (at' σ a) 64 := fun ha ho =>
    hf.readW (Region.contains_self _ _) (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (by omega_using [ho]) (by omega_using [ha]) (by omega_using [hI])) (by decide)
  refine ⟨⟨h.e.step hk (by simp) (by simp) (by simp) (by simp) (by simp) hf (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact .inr (Offset.sub_base _ (by omega_using [hI]))), fun r hr k hk => ?_, fun k hk i hi => ?_, fun k hk h0 p hp' hd => ?_⟩,
    by rw [g, h11], by rw [g, h8], by rw [g, h10]⟩
  · rw [far (by omega_using [hr, hk]) (by omega_using [hI])]; exact h.rc r hr k hk
  · by_cases e : k < 4 ∧ i = I
    · obtain ⟨e1, rfl⟩ := e
      have old := h.lanes k hk i hi
      rw [show sOff k i = 32 * i + 8 * k by unfold sOff; omega_using [e1]] at old ⊢
      rw [at', ← Offset.add_add, hm, readW_write256 _ _ _ e1, q4_ymm _ _ e1, u₂.val k e1, u₁.val k e1, u₁.mem, at'_add, old]
      unfold XF
      by_cases h0 : k = 0
      · rw [ifp h0, ifn (show ¬ (k = 0 ∧ i < i) by omega_using []), ifp (show k = 0 ∧ i < i + 1 from ⟨h0, Nat.lt_succ_self _⟩), BitVec.xor_comm,
          rd_msg hp h.e (by omega_using [hn, hI])]
      · rw [ifn h0, ifn (show ¬ (k = 0 ∧ i < i) by omega_using []), ifn (show ¬ (k = 0 ∧ i < i + 1) by omega_using [h0])]; exact BitVec.zero_xor
    · rw [far (by unfold sOff; omega_using [hk, hi]) (by unfold sOff; omega_using [hk, hi, hI, e]), h.lanes k hk i hi]
      unfold XF
      by_cases h0 : k = 0
      · by_cases h1 : i < I
        · rw [ifp ⟨h0, h1⟩, ifp ⟨h0, Nat.lt_succ_of_lt h1⟩]
        · rw [ifn (fun h => h1 h.2), ifn (show ¬ (k = 0 ∧ i < I + 1) by omega_using [h1, e, h0])]
      · rw [ifn (fun h => h0 h.1), ifn (fun h => h0 h.1)]
  · rw [out_frame hp hf (by simp; omega_using [hI]) (by omega_using [hk, hp'])]
    exact h.out k hk h0 p hp' hd

/-- The states before their permutation: state 0 with block `n` absorbed. -/
def Y (σ : State) (n k : Nat) : Spec.Sha3.State := if k = 0 then xorBytes (absorbN 136 (msg σ) n) (Spec.Sha3.block 136 (msg σ) n) else X σ n k

theorem Y_perm (σ : State) (n k : Nat) : keccakF (Y σ n k) = X σ (n + 1) k := by
  unfold Y
  by_cases h : k = 0
  · rw [ifp h, h, ← absorbN_succ]; rfl
  · rw [ifn h, X_seed h, X_seed h, iterF_succ]

/-- Lane `i` of a state with block `n` of the `N` bytes at `a` absorbed. -/
theorem xorB_lane (A : Spec.Sha3.State) (m : Mem) (a : Addr) {N n i : Nat} (hn : 136 * n + 136 ≤ N) (hi : i < 25) :
    (xorBytes A (Spec.Sha3.block 136 (bytesAt m a N) n))[i]! =
      if i < 17 then A[i]! ^^^ m.readW (a + BitVec.ofNat 64 (136 * n + 8 * i)) 64 else A[i]! := by
  refine lane_ext fun j hj => ?_
  have e : ∀ A : Spec.Sha3.State, A[i]!.extractLsb' (8 * j) 8 = byteOf A (8 * i + j) := fun A => by
    rw [byteOf_eq _ hi hj, getElem!_eq _ hi]
  rw [e, VG.Proof.Sha3.byteOf_xorBytes _ _ (by omega_using [hi, hj])]
  have hb : ∀ q, (Spec.Sha3.block 136 (bytesAt m a N) n).getD q 0 = if q < 136 then m (a + BitVec.ofNat 64 (136 * n + q)) else 0 := fun q => by
    rw [Spec.Sha3.block, List.getD, List.getElem?_take]
    by_cases hq : q < 136
    · rw [ifp hq, ifp hq, List.getElem?_drop, ← List.getD, VG.Proof.MlKem.bytesAt_getD _ _ (by omega_using [hn, hq])]
    · rw [ifn hq, ifn hq]; rfl
  rw [hb]
  by_cases h17 : i < 17
  · rw [ifp h17, ifp (by omega_using [h17, hj]), BitVec.extractLsb'_xor, byte_readW _ _ (by omega_using [hj]), Offset.add_add, Nat.add_assoc]
    exact congrArg (· ^^^ _) (e _).symm
  · rw [ifn h17, ifn (by omega_using [h17]), e]
    exact BitVec.xor_zero

theorem XF_last {n k i : Nat} (hn : n < 5) (hi : i < 25) : XF σ n 17 k i = lns (Y σ n) k i := by
  unfold XF Y
  by_cases h : k = 0
  · subst h
    rw [lns, lns, ifp rfl, xorB_lane _ _ _ (by omega_using [hn]) hi, X, ifp rfl]
    by_cases h17 : i < 17
    · rw [ifp ⟨rfl, h17⟩, ifp h17]
    · rw [ifn (fun h => h17 h.2), ifn h17]
  · rw [ifn (fun h' => h h'.1), lns, lns, ifn h]

theorem xor_ok (hp : aheadK.pre σ) {n : Nat} (hn : n < 5) {D : Nat → Nat → Prop} {c d : BitVec 64} {s : State}
    (h : SQ σ (lns (X σ n)) D s) (h11 : s.gpr .r11 = σ.gpr .rsi + BitVec.ofNat 64 (136 * n)) (h8 : s.gpr .r8 = c) (h10 : s.gpr .r10 = d) :
    WP isa (.block xorBlock) s fun s' => SQ σ (lns (Y σ n)) D s' ∧ s'.gpr .r11 = σ.gpr .rsi + BitVec.ofNat 64 (136 * n) ∧ s'.gpr .r8 = c ∧ s'.gpr .r10 = d :=
  WP.mono (wp_range_flatMap (M := isa) (fun I s => SQ σ (XF σ n I) D s ∧ s.gpr .r11 = σ.gpr .rsi + BitVec.ofNat 64 (136 * n) ∧ s.gpr .r8 = c ∧ s.gpr .r10 = d)
    (fun _ _ hI h => xor_step hp hn hI h) 17 (Nat.le_refl _) s
    ⟨h.mono (fun _ _ _ _ => (ifn (fun h => Nat.not_lt_zero _ h.2) _ _).symm) fun _ _ _ _ h => h, h11, h8, h10⟩) fun _ h =>
      ⟨h.1.mono (fun _ _ _ hi => XF_last hn hi) fun _ _ _ _ h => h, h.2⟩

/-! ## The permutation and the outputs -/

theorem la_lo {i k : Nat} (hk : k < 4) : la (σ.gpr .r8) i k = at' σ (sOff k i) := by
  rw [show sOff k i = 32 * i + 8 * k by unfold sOff; omega_using [hk]]

theorem la_hi {i k : Nat} (hk : k < 4) : la (at' σ 800) i k = at' σ (sOff (k + 4) i) := by
  rw [la_at', show sOff (k + 4) i = 800 + (32 * i + 8 * k) by unfold sOff; omega_using [hk]]

theorem perm_ok (hp : aheadK.pre σ) {S : Nat → Spec.Sha3.State} {D : Nat → Nat → Prop} {s : State} (h : SQ σ (lns S) D s) (hdx : s.gpr .rdx = at' σ 1600) :
    WP isa Impl.Sha3.X86_64.X4R.permute8R s fun s' => SQ σ (lns fun k => keccakF (S k)) D s' ∧ Keep [.rax, .rdx] s s' := by
  have hw := h.e.keep.2.2
  have hpre : Pre4 s (σ.gpr .r8) (at' σ 800) (at' σ 1600) :=
    ⟨fun i _ => in_scr hp hw (by omega_arith), fun i _ => by rw [at'_add]; exact in_scr hp hw (by omega_arith),
      fun r _ => by rw [at'_add]; exact in_scr' hp hw (by omega_arith),
      Offset.base_disjoint _ (by decide) (by decide), Offset.base_disjoint _ (by decide) (by decide),
      Offset.disjoint _ (by decide) (by decide) (by decide), fun r hr k hk => by rw [la_at']; exact h.rc r hr k hk⟩
  have hl0 : Lanes4 s.mem (σ.gpr .r8) fun k => S k := fun i hi k hk => by
    rw [la_lo hk]; exact h.lanes k (by omega_using [hk]) i hi
  have hl1 : Lanes4 s.mem (at' σ 800) fun k => S (k + 4) := fun i hi k hk => by
    rw [la_hi hk]; exact h.lanes (k + 4) (by omega_using [hk]) i hi
  refine WP.mono (Sha3.X86_64.X4R.permute8R_ok hpre h.e.rdi h.e.rsi hdx (by rw [h.e.rcx, at'_add]) hl0 hl1) fun s' ⟨hl, hl', hf, hrd, hwr, _, hg⟩ => ?_
  have hk : Keep [.rax, .rdx] s s' := ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact hg r hr.1 hr.2, hrd, hwr⟩
  refine ⟨⟨h.e.step hk (by decide) (by decide) (by decide) (by decide) (by decide) hf (by
      simpa using ⟨.inr (Region.sub_prefix (by decide)), .inr (Offset.sub_base _ (by decide))⟩), fun r hr k hk => ?_, fun k hk i hi => ?_, fun k hk h0 p hp' hd => ?_⟩, hk⟩
  · rw [hf.readW (Region.contains_self _ _) (by
      simpa using ⟨Offset.disjoint_base (σ.gpr .r8) (k := 800) (d := 1600 + (32 * r + 8 * k)) (n := 8) (by omega_arith) (by omega_arith),
        Offset.disjoint (σ.gpr .r8) (d := 1600 + (32 * r + 8 * k)) (n := 8) (e := 800) (k := 800) (by omega_arith) (by omega_arith) (by omega_arith)⟩) (by decide)]
    exact h.rc r hr k hk
  · by_cases h4 : k < 4
    · rw [← la_lo h4]
      exact hl i hi k h4
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega_using [h4]⟩
      rw [← la_hi (by omega_using [hk])]
      exact hl' i hi j (by omega_using [hk])
  · rw [out_frame hp (ws := [(0, 800), (800, 800)]) (by simpa [at'] using hf) (by decide) (by omega_using [hk, hp'])]
    exact h.out k hk h0 p hp' hd

/-- The bytes written with the blocks before `n`, and of block `n` those of the states of the groups before `G`. -/
def OD (n G k p : Nat) : Prop := p < 136 * n ∨ p < 136 * n + 136 ∧ k < 4 * G

theorem ext_step (hp : aheadK.pre σ) {c d : BitVec 64} {n G : Nat} (hn : n < 5) (hG : G < 2) {s : State}
    (h : SQ σ (lns (X σ (n + 1))) (OD n G) s) (h8 : s.gpr .r8 = σ.gpr .rdx + BitVec.ofNat 64 (136 * n) ∧ s.gpr .r10 = c ∧ s.gpr .r11 = d) :
    WP isa (.block (Impl.Sha3.X86_64.X4.unzip4 .rdi .r8 (800 * G) (2720 * G) 680 4)) s fun s' =>
      SQ σ (lns (X σ (n + 1))) (OD n (G + 1)) s' ∧ s'.gpr .r8 = σ.gpr .rdx + BitVec.ofNat 64 (136 * n) ∧ s'.gpr .r10 = c ∧ s'.gpr .r11 = d := by
  have hw := h.e.keep.2.2
  have hR : ∀ r ∈ unzipR (σ.gpr .rdx) (2720 * G + 136 * n) 680 (4 * 4 + 1), ∃ k < 4, r = ⟨σ.gpr .rdx + BitVec.ofNat 64 (2720 * G + 136 * n + 680 * k), 136⟩ :=
    fun r hr => by
      simp only [unzipR, List.mem_map, List.mem_range] at hr
      obtain ⟨k, hk, rfl⟩ := hr
      exact ⟨k, hk, rfl⟩
  have pre : UnzPre s (σ.gpr .r8) (σ.gpr .rdx) (800 * G) (2720 * G + 136 * n) 680 (4 * 4 + 1) fun k i => (X σ (n + 1) (4 * G + k))[i]! := by
    refine ⟨fun i hi k hk => ?_, fun i hi => in_scr' hp hw (by omega_using [hi, hG]), fun k hk a m hm => ?_, fun r hr => ?_,
      by decide, by omega_using [hn, hG], by omega_using [hG]⟩
    · rw [show 800 * G + (32 * i + 8 * k) = sOff (4 * G + k) i by unfold sOff; omega_using [hk]]
      exact h.lanes _ (by omega_using [hk, hG]) i (by omega_using [hi])
    · exact ⟨outR σ, by rw [hw, hp.2.1]; simp, Offset.contains_base _ (by omega_using [hm, hk, hn, hG]) (by omega_using [hm, hk, hn, hG])⟩
    · obtain ⟨k, hk, rfl⟩ := hR r hr
      exact (out_scr hp (by omega_using [hk, hn, hG]) (by omega_using [hG])).symm
  refine WP.mono (unzip4_ok pre (by decide) (by decide) (fun x => by rw [h.e.rdi]) fun x => by
    rw [h8.1, Offset.add_add, show 136 * n + (2720 * G + x) = 2720 * G + 136 * n + x by omega_using []]) fun s' u => ?_
  have hk : Keep [.rax] s s' := ⟨fun r hr => u.gpr r (by simpa using hr), u.rd, u.wr⟩
  have hs : ∀ {a}, a + 8 ≤ 2368 → s'.mem.readW (at' σ a) 64 = s.mem.readW (at' σ a) 64 := fun ha =>
    u.fr.readW (Region.contains_self _ _) (fun r hr => by
      obtain ⟨k, hk, rfl⟩ := hR r hr
      exact (out_scr hp (by omega_using [hk, hn, hG]) ha).symm) (by decide)
  refine ⟨⟨h.e.step hk (by decide) (by decide) (by decide) (by decide) (by decide) u.fr (fun r hr => by
      obtain ⟨k, hk, rfl⟩ := hR r hr
      exact .inl (Offset.sub_base _ (by omega_using [hk, hn, hG]))),
    fun r hr k hk => by rw [hs (by omega_using [hr, hk])]; exact h.rc r hr k hk,
    fun k hk i hi => by rw [hs (by unfold sOff; omega_using [hk, hi])]; exact h.lanes k hk i hi, fun k hk h0 p hp' hc => ?_⟩,
    by rw [hk.gpr (by decide), h8.1], by rw [hk.gpr (by decide), h8.2.1], by rw [hk.gpr (by decide), h8.2.2]⟩
  by_cases e : (4 * G ≤ k ∧ k < 4 * G + 4) ∧ 136 * n ≤ p ∧ p < 136 * n + 136
  · obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := e
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h₁
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h₃
    rw [show 680 * (4 * G + j) + (136 * n + q) = 2720 * G + 136 * n + (680 * j + q) by omega_using [],
      u.byte (by omega_using [h₂]) (by omega_using [h₄]) trivial, sByte_A0 (B_length _) (by omega_using [h₄]), X_seed h0]
    rfl
  · rw [u.old (by decide) (by omega_using [hn, hG]) (by omega_using [hk, hp']) fun j hj => by omega_using [e, hj, hp', hn]]
    exact h.out k hk h0 p hp' (by unfold OD at hc ⊢; omega_using [hc, e])

theorem ext_ok (hp : aheadK.pre σ) {c d : BitVec 64} {n : Nat} (hn : n < 5) {s : State}
    (h : SQ σ (lns (X σ (n + 1))) (fun _ p => p < 136 * n) s) (h8 : s.gpr .r8 = σ.gpr .rdx + BitVec.ofNat 64 (136 * n) ∧ s.gpr .r10 = c ∧ s.gpr .r11 = d) :
    WP isa (.block extract) s fun s' =>
      SQ σ (lns (X σ (n + 1))) (fun _ p => p < 136 * (n + 1)) s' ∧ s'.gpr .r8 = σ.gpr .rdx + BitVec.ofNat 64 (136 * n) ∧ s'.gpr .r10 = c ∧ s'.gpr .r11 = d :=
  WP.mono (wp_range_flatMap (M := isa) (fun G s => SQ σ (lns (X σ (n + 1))) (OD n G) s ∧ s.gpr .r8 = σ.gpr .rdx + BitVec.ofNat 64 (136 * n) ∧ s.gpr .r10 = c ∧ s.gpr .r11 = d)
    (fun _ _ hG h => ext_step hp hn hG h.1 h.2) 2 (Nat.le_refl _) s ⟨h.mono (fun _ _ _ _ => rfl) fun _ _ _ _ h => by unfold OD at h; omega_using [h], h8⟩) fun _ h =>
      ⟨h.1.mono (fun _ _ _ _ => rfl) fun _ hk _ _ h => by unfold OD; omega_using [h, hk], h.2⟩

/-- What the loop keeps. -/
def IB (σ : State) (n : Nat) (s : State) : Prop :=
  SQ σ (lns (X σ n)) (fun _ p => p < 136 * n) s ∧ s.gpr .r8 = σ.gpr .rdx + BitVec.ofNat 64 (136 * n) ∧ s.gpr .r11 = σ.gpr .rsi + BitVec.ofNat 64 (136 * n)

theorem block_ok (hp : aheadK.pre σ) {n : Nat} (hn : n < 5) {s : State} (h : IB σ n s) :
    WP isa (VG.Impl.MlDsa.X86_64.Sample.Ahead.block Impl.Sha3.X86_64.X4R.permute8R) s fun s' => IB σ (n + 1) s' ∧
      s'.gpr .r10 = s.gpr .r10 - 1 ∧ s'.zf = some (s.gpr .r10 - 1 == 0) := by
  obtain ⟨h, h8, h11⟩ := h
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (xor_ok hp hn h h11 h8 rfl) fun s₀ ⟨h₀, e11, e8, e10⟩ => wp_mov fun s₁ u₁ => wp_addi fun s₂ u₂ => wp_nil ?_
  have k₂ : Keep [.rdx] s₀ s₂ := ⟨fun r hr => by
    have hr : r ≠ .rdx := by simpa using hr
    rw [u₂.other r hr, u₁.other r hr], u₂.rd.trans u₁.rd, u₂.wr.trans u₁.wr⟩
  refine WP.seq (WP.mono (perm_ok hp (h₀.regs (u₂.mem.trans u₁.mem) k₂ (by decide)) (by rw [u₂.gpr, u₁.gpr, h₀.e.rdi]; rfl)) fun s₃ ⟨h₃, k₃⟩ => ?_)
  rw [WP.block_append_iff]
  refine WP.mono (ext_ok (c := s.gpr .r10) (d := s.gpr .r11) hp hn (h₃.mono (fun k _ i _ => by rw [lns, Y_perm]) fun _ _ _ _ h => h)
    ⟨by rw [k₃.gpr (by decide), k₂.gpr (by decide), e8], by rw [k₃.gpr (by decide), k₂.gpr (by decide), e10], by rw [k₃.gpr (by decide), k₂.gpr (by decide), e11, ← h11]⟩)
    fun s₄ ⟨h₄, h8₄, k₄, k₅⟩ => wp_addi fun s₅ u₅ => wp_addi fun s₆ u₆ => wp_subi fun s₇ u₇ z₇ => wp_nil ?_
  have e : s₆.gpr .r10 = s.gpr .r10 := by rw [u₆.other _ (by decide), u₅.other _ (by decide), k₄]
  refine ⟨⟨h₄.regs (u₇.mem.trans (u₆.mem.trans u₅.mem)) (rs := [.r8, .r11, .r10]) ⟨fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [u₇.other r hr.2.2, u₆.other r hr.2.1, u₅.other r hr.1], u₇.rd.trans (u₆.rd.trans u₅.rd), u₇.wr.trans (u₆.wr.trans u₅.wr)⟩ (by decide), ?_, ?_⟩,
    by rw [u₇.gpr, e]; rfl, by rw [z₇, e]; rfl⟩
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, h8₄]
    exact Offset.add_add _ _ _
  · rw [u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), k₅, h11]
    exact Offset.add_add _ _ _

/-! ## The result -/

theorem st_wr {N K : Nat} {off : Nat → Nat} (hp : (aheadC N K off).pre σ) {s : State} (hw : s.wr = σ.wr) {a n : Nat} (h : a + n ≤ 200) :
    InRegions s.wr (σ.gpr .rcx + BitVec.ofNat 64 a) n :=
  ⟨stR σ, by rw [hw, hp.2.1]; simp, Offset.contains_base _ h (by omega_using [h])⟩

/-- `st` with the lanes before `I`. -/
structure RS (σ s₀ : State) (S : Spec.Sha3.State) (I : Nat) (s : State) : Prop where
  keep : Keep [.rax] s₀ s
  frame : Frame [stR σ] s₀.mem s.mem
  lanes : ∀ i < I, s.mem.readW (σ.gpr .rcx + BitVec.ofNat 64 (8 * i)) 64 = S[i]!

theorem result_ok (hp : aheadK.pre σ) {F : Nat → Nat → BitVec 64} {D : Nat → Nat → Prop} {S : Spec.Sha3.State} {s : State} (h : SQ σ F D s)
    (hF : ∀ i < 25, F 0 i = S[i]!) : WP isa (.block result) s (RS σ s S 25) := by
  refine wp_range_flatMap (M := isa) (fun I t => RS σ s S I t) (fun I t hI ht => ?_) 25 (Nat.le_refl _) s
    ⟨Keep.refl _ _, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hw := h.e.keep.2.2
  refine wp_movm (a := at' σ (sOff 0 I)) (by rw [ea_at, ht.keep.gpr (by decide), h.e.rdi])
    (in_scr' hp (ht.keep.2.2.trans hw) (by unfold sOff; omega_using [hI])) fun s₁ u₁ => ?_
  refine wp_store (a := σ.gpr .rcx + BitVec.ofNat 64 (8 * I)) (by rw [ea_at, u₁.other _ (by decide), ht.keep.gpr (by decide), h.e.r9])
    (by rw [u₁.wr]; exact st_wr hp (ht.keep.2.2.trans hw) (by omega_using [hI])) fun s₂ g₂ m₂ r₂ w₂ => wp_nil ?_
  have hv : s₁.gpr .rax = S[I]! := by
    rw [u₁.gpr, ht.frame.readW (Region.contains_self _ _) (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact (hp.2.2.2.2.2.2.sub_right (Offset.sub_base _ (by unfold sOff; omega_using [hI]))).symm) (by decide),
      h.lanes 0 (by decide) I hI, hF I hI]
  have hm : s₂.mem = t.mem.writeW (σ.gpr .rcx + BitVec.ofNat 64 (8 * I)) (S[I]! : BitVec 64) := by rw [m₂, u₁.mem, hv]
  have hf : Frame [⟨σ.gpr .rcx + BitVec.ofNat 64 (8 * I), 8⟩] t.mem s₂.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  refine ⟨(ht.keep.trans (rs' := [.rax]) ⟨fun g hg => by rw [g₂, u₁.other g fun e => hg (by simp [e])], r₂.trans u₁.rd, w₂.trans u₁.wr⟩).mono (by simp),
    ht.frame.trans (hf.sub fun r hr => ⟨stR σ, by simp, by rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (by omega_using [hI])⟩), fun i hi => ?_⟩
  by_cases e : i = I
  · rw [e, hm, Mem.readW_writeW_self64]
  · rw [hf.readW (Region.contains_self _ _) (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (by omega_using [e]) (by omega_using [hi, hI]) (by omega_using [hI])) (by decide)]
    exact ht.lanes i (by omega_using [hi, e])

theorem masksAhead_ok (hp : aheadK.pre σ) : WP isa masksAheadI σ fun s' =>
    aheadK.post σ s' ∧ Keep vol σ s' ∧ Frame [outR σ, stR σ, scrR σ] σ.mem s'.mem := by
  refine WP.seq (WP.mono (setup_ok hp) fun s₀ ⟨⟨h₀, h11, h8, hr⟩, h10⟩ => ?_)
  refine WP.seq (wp_countdown (N := 5) (cnt := .r10) (by decide) (by decide) (IB σ) (fun n hn s h _ => block_ok hp hn h) (fun s h => ?_)
    (s := s₀) ⟨⟨h₀, ?_, ?_, ?_⟩, ?_, ?_⟩ h10)
  · rw [WP.block_append_iff]
    refine WP.mono (result_ok hp h.1 (S := X σ 5 0) fun i _ => rfl) fun s₁ h₁ => WP.mono (vz_ok s₁) fun s' ⟨hm, hk⟩ =>
      ⟨⟨fun k hk' p hp' => ?_, ?_⟩, ((h.1.e.keep.trans h₁.keep).trans hk).mono (by simp), ?_⟩
    · rw [hm]
      have := h₁.frame.bytes (R := ⟨σ.gpr .rdx + BitVec.ofNat 64 (680 * (k + 1) + p), 1⟩) (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact hp.2.2.2.2.2.1.sub_left (Offset.sub_base _ (by omega_using [hk', hp']))) (show 1 ≤ 2 ^ 64 by decide) (i := 0) (show 0 < 1 by decide)
      rw [BitVec.add_zero] at this
      rw [this, h.1.out (k + 1) (by omega_using [hk']) (Nat.succ_ne_zero _) p hp' hp', B, Nat.add_sub_cancel]
    · rw [hm, absorb_eq, VG.Proof.Sha3.bytesAt_length]
      refine Vector.ext fun i hi => ?_
      rw [stateAt, Vector.getElem_ofFn, h₁.lanes i hi, getElem!_eq _ hi]
      rfl
    · rw [hm]
      exact (h.1.e.frame.sub fun r hr => ⟨r, by simp at hr ⊢; exact hr.elim .inl fun h => .inr (.inr h), fun _ h => h⟩).trans
        (h₁.frame.sub fun r hr => ⟨r, by simp at hr ⊢; exact .inr (.inl hr), fun _ h => h⟩)
  · intro r hr' k hk
    rw [show 1600 + (32 * r + 8 * k) = 32 * (50 + r) + 8 * k by omega_using [], hr (50 + r) (by omega_using [hr']) k hk,
      V, ifn (by omega_using []), Nat.add_sub_cancel_left]
  · intro k hk i hi
    have e := hr (25 * (k / 4) + i) (by omega_using [hk, hi]) (k % 4) (by omega_using [])
    rw [show 32 * (25 * (k / 4) + i) + 8 * (k % 4) = sOff k i by unfold sOff; omega_using [], V_eq (by omega_using [hk, hi]),
      show 4 * ((25 * (k / 4) + i) / 25) + k % 4 = k by omega_using [hi], show (25 * (k / 4) + i) % 25 = i by omega_using [hi]] at e
    exact e
  · exact fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  · rw [h8, Nat.mul_zero, BitVec.add_zero]
  · rw [h11, Nat.mul_zero, BitVec.add_zero]

theorem correctI (σ : State) (hp : aheadK.pre σ) :
    ∃ t s', Exec isa masksAheadI σ t s' ∧ abiPreserved σ s' ∧ aheadK.post σ s' := by
  obtain ⟨t, s', he, h, hk, hf⟩ := masksAhead_ok hp
  exact ⟨t, s', he, abiPreserved_of_exec (by lit_decide) he
    (gprPreserved_of hk (by decide) hf fun r hr => (hp.2.2.2.1 r (by simpa using hr)).2.2), h⟩

theorem ctI : ConstantTime isa aheadK.pre aheadK.pub masksAheadI := by
  have ha : ∀ s₁ s₂, aheadK.pre s₁ → aheadK.pre s₂ → aheadK.pub s₁ s₂ → X86_64.Taint.Agree (X86_64.Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8]) s₁ s₂ :=
    fun s₁ s₂ _ _ hq => X86_64.Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      exacts [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1]
  exact VG.Taint.constantTime (A := X86_64.taint) _ ha (by taint_decide)

/-- A state satisfying the precondition. -/
def aheadSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x4000 | .rcx => 0x8000 | .r8 => 0x9000 | .rsp => 0x20000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 72⟩, ⟨0x2000, 680⟩]
  wr := [⟨0x4000, 5440⟩, ⟨0x8000, 200⟩, ⟨0x9000, 2368⟩]

/-! ## With the permutation called -/

theorem inline_eq : masksAhead.inline = masksAheadI := rfl

theorem inlineOk : masksAhead.InlineOk = true := by lit_decide

/-- What `aheadK` says of the output and the state does not read the 8 bytes below the stack pointer. -/
theorem post_patch (σ b : State) (hv : Mem) (u : Nat → BitVec 64) (hp : aheadK.pre σ) (hc : Clear (_root_.VG.X86_64.hole (σ.gpr .rsp)) σ)
    (h : aheadK.post σ b) :
    aheadK.post σ (b.patch (_root_.VG.X86_64.hole (σ.gpr .rsp)) hv u) := by
  refine ⟨fun k hk p hp' => ?_, ?_⟩
  · rw [State.patch_mem fun hx => ?_]
    · exact h.1 k hk p hp'
    · exact hc (outR σ) (by rw [hp.2.1]; simp) _ (Offset.contains_base _ (show 680 * (k + 1) + p + 1 ≤ 5440 by omega_using [hk, hp'])
        (show 680 * (k + 1) + p + 1 ≤ 2 ^ 64 by omega_using [hk, hp'])) hx
  · rw [← h.2]
    refine Vector.ext fun i hi => ?_
    rw [stateAt, stateAt, Vector.getElem_ofFn, Vector.getElem_ofFn]
    refine Mem.readW_congr fun j hj => State.patch_mem fun hx => ?_
    have hj : j < 8 := hj
    rw [Offset.add_add] at hx
    exact hc (stR σ) (by rw [hp.2.1]; simp) _ (Offset.contains_base _ (by omega_using [hi, hj]) (by omega_using [hi, hj])) hx

theorem correct (σ : State) (hp : aheadK.clear.pre σ) :
    ∃ t s', Exec isa masksAhead σ t s' ∧ abiPreserved σ s' ∧ aheadK.post σ s' :=
  ok_of_inline inlineOk (by rw [inline_eq]; exact correctI) post_patch σ hp

theorem ct : ConstantTime isa aheadK.clear.pre aheadK.pub masksAhead :=
  ct_of_inline inlineOk (fun s hs => by
    rw [inline_eq]
    obtain ⟨t, s', he, _⟩ := correctI s hs
    exact ⟨t, s', he⟩) (fun _ _ h => h.2.2.2.2.2) (by rw [inline_eq]; exact ctI)

theorem verified : Verified X86_64.target masksAhead aheadK.clear := by
  refine ⟨correct, ct, aheadSat, ⟨rfl, rfl, by decide, fun r hr => ?_, ?_, ?_, ?_⟩, fun r hr => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals exact ⟨Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide)⟩
  iterate 3 exact Region.disjoint_of_sep (by decide)
  simp only [aheadSat, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact Region.disjoint_of_sep (by decide)

end VG.Proof.MlDsa.X86_64.Sample.Ahead
