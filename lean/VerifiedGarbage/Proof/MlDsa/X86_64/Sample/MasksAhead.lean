module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.MasksAhead
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
public import VerifiedGarbage.Proof.Sha3.X86_64.X4.Shake34
public import VerifiedGarbage.Proof.Sha3.X86_64.X4.Shake66
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Sha3.Arith
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.MasksAhead
meta import VerifiedGarbage.Proof.Sha3.X86_64.X4.Shake66
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Sha3.Arith
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly

/-!
# ML-DSA on x86-64: `vg_mldsa_masks_ahead`, proven

The proof of `Proof/Sha3/X86_64/X4/Shake66.lean`, but that the eight states start
from values of their own (`X`): state 0 is the sponge that absorbs `msg`, a block
before each permutation (`xor_ok`), and state `k` the output of the seed of `k`
(`B`). `setup_ok`: the states hold the zero state and the padded seeds. They are
then loaded into registers (`load_ok`), where each iteration of the loop takes
`X n` to `X (n + 1)` and writes a block of each output (`block_ok`), and state 0
is copied last. The lemmas of the registers are those of `Shake34.shake34K`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sample.Ahead

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sample.Ahead
open VG.Impl.Sha3.X86_64.Shake34 (sOff zero xorBlockK)
open VG.Impl.Sha3.X86_64.X4R (lreg)
open VG.Proof.Sha3.X86_64.X4R (qz Same)
open VG.Impl.Sha3.X86_64 (at_)
open VG.Proof.MlKem.X86_64 hiding ea_at sx_ofNat
open VG.Proof.Sha3.Seed66 (A0 byteOf_A0 sByte sByte_A0)
open VG.Spec.Sha3 (bytesAt keccakF stateAt absorb xorBytes laneOfBytes)
open VG.Proof.Sha3 (iterF iterF_succ byteOf byteOf_eq getElem!_eq absorbN absorbN_succ absorb_eq)
open VG.Proof.Sha3.X86_64 (ea_at wp_mov wp_movm wp_movi64 wp_store wp_nil wp_addi wp_subi wp_mov32i)
open VG.Proof.Sha3.X86_64.X4 (q4 la Lanes4 wp_vmovq wp_vbcast wp_vst wp_vxor VUpd readW_write256 q4_ymm lane_ext)
open VG.Proof.Sha3.X86_64.Shake66 (vz_ok last_val)
open VG.Proof.Sha3.X86_64.Shake34 (wp_scal XK_block xorK_regs blkR OutOk XI rowsK_ok saveK_regs)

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

/-- What `vg_mldsa_masks_ahead` needs of the memory. -/
abbrev aheadP : Contract isa := aheadC 680 7 fun k => 680 * (k + 1)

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
/-- Quadword `k` of row `i` of the working space: the states. -/
def V (i k : Nat) : BitVec 64 := (X σ 0 (4 * (i / 25) + k))[i % 25]!
/-- The number of blocks. -/
abbrev cnt : Nat := (σ.gpr .r9).toNat
end

/-- `vg_mldsa_masks_ahead(rho = rdi, msg = rsi, out = rdx, st = rcx, scratch = r8, n = r9)`, which leaves the states in
`scratch`. -/
def aheadK : Contract isa where
  pre s := aheadP.pre s ∧ 1 ≤ cnt s ∧ cnt s ≤ 5
  post s s' :=
    (∀ k < 7, ∀ p < 136 * cnt s, s'.mem (s.gpr .rdx + BitVec.ofNat 64 (680 * (k + 1) + p)) =
      sByte (seedK (bytesAt s.mem (s.gpr .rdi) 64) (kapOf s) k) p) ∧
    stateAt s'.mem (s.gpr .rcx) = absorbN 136 (msg s) (cnt s) ∧
    ∀ k < 8, ∀ i < 25, s'.mem.readW (at' s (800 * (k / 4) + (32 * i + 8 * (k % 4)))) 64 = (X s (cnt s) k)[i]!
  pub s₁ s₂ := aheadP.pub s₁ s₂ ∧ s₁.gpr .r9 = s₂.gpr .r9

/-- The registers it may change. -/
abbrev vol : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

/-- What holds from `args` on. -/
structure E (σ s : State) : Prop where
  keep : Keep vol σ s
  frame : Frame [outR σ, scrR σ] σ.mem s.mem
  rdi : s.gpr .rdi = σ.gpr .r8
  rsi : s.gpr .rsi = at' σ 800
  st : ∀ r ∈ [Reg.rcx, .r9], s.gpr r = σ.gpr r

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
    (h1 : Reg.rdi ∉ rs) (h2 : Reg.rsi ∉ rs) (h3 : ∀ r ∈ [Reg.rcx, .r9], r ∉ rs) {ws : List Region} (hf : Frame ws s.mem s'.mem)
    (hws : ∀ r ∈ ws, Region.Sub r (outR σ) ∨ Region.Sub r (scrR σ)) : E σ s' :=
  ⟨(h.keep.trans hk).mono fun r hr => (List.mem_append.mp hr).elim id (hrs r),
    h.frame.trans (hf.sub fun r hr => (hws r hr).elim (fun h => ⟨outR σ, by simp, h⟩) fun h => ⟨scrR σ, by simp, h⟩),
    (hk.gpr h1).trans h.rdi, (hk.gpr h2).trans h.rsi, fun r hr => (hk.gpr (h3 r hr)).trans (h.st r hr)⟩

theorem E.keep' {s s' : State} (h : E σ s) {rs : List Reg} (hk : Keep rs s s') (hrs : ∀ r ∈ rs, r ∈ vol)
    (h1 : Reg.rdi ∉ rs) (h2 : Reg.rsi ∉ rs) (h3 : ∀ r ∈ [Reg.rcx, .r9], r ∉ rs) (hm : s'.mem = s.mem) : E σ s' :=
  h.step hk hrs h1 h2 h3 (ws := []) (by rw [hm]; exact Frame.refl _ _) (by simp)

/-! ## The states -/

/-- After `args`, with the quadwords `D` of the rows written. -/
structure SI (σ : State) (D : Nat → Nat → Prop) (s : State) : Prop where
  e : E σ s
  r10 : s.gpr .r10 = σ.gpr .rdi
  r11 : s.gpr .r11 = σ.gpr .rsi
  r8 : s.gpr .r8 = σ.gpr .rdx
  row : ∀ i < 50, ∀ k < 4, D i k → s.mem.readW (at' σ (32 * i + 8 * k)) 64 = V σ i k

theorem SI.mono {D D' : Nat → Nat → Prop} {s : State} (h : SI σ D s) (hd : ∀ i < 50, ∀ k < 4, D' i k → D i k) :
    SI σ D' s :=
  ⟨h.e, h.r10, h.r11, h.r8, fun i hi k hk h' => h.row i hi k hk (hd i hi k hk h')⟩

theorem SI.regs {D : Nat → Nat → Prop} {s s' : State} (h : SI σ D s) (hm : s'.mem = s.mem) (hk : Keep [.rax, .rdx] s s') :
    SI σ D s' :=
  ⟨h.e.keep' hk (by decide) (by decide) (by decide) (by decide) hm, (hk.gpr (by decide)).trans h.r10,
    (hk.gpr (by decide)).trans h.r11, (hk.gpr (by decide)).trans h.r8, fun i hi k hk => by rw [hm]; exact h.row i hi k hk⟩

/-- After a write of `n` bytes at `e` of the working space: what it wrote has to be shown, and the rest holds. -/
theorem SI.write {D D' : Nat → Nat → Prop} {s s' : State} (h : SI σ D s) {e n : Nat} (hn : e + n ≤ 2368) {v : BitVec (8 * n)}
    (hm : s'.mem = s.mem.writeW (at' σ e) v) (hk : Keep [.rax, .rdx] s s')
    (hd : ∀ i < 50, ∀ k < 4, D' i k → (D i k ∧ (32 * i + 8 * k + 8 ≤ e ∨ e + n ≤ 32 * i + 8 * k)) ∨
      s'.mem.readW (at' σ (32 * i + 8 * k)) 64 = V σ i k) : SI σ D' s' := by
  have hf : Frame [⟨at' σ e, n⟩] s.mem s'.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (by
      rw [show 8 * n / 8 = n by omega_using []]; exact Region.contains_self _ _)
  refine ⟨h.e.step hk (by decide) (by decide) (by decide) (by decide) hf (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact .inr (Offset.sub_base _ (by omega_using [hn]))),
    (hk.gpr (by decide)).trans h.r10, (hk.gpr (by decide)).trans h.r11, (hk.gpr (by decide)).trans h.r8, fun i hi k hk' h' => ?_⟩
  rcases hd i hi k hk' h' with ⟨h1, ho⟩ | h1
  · rw [hf.readW (Region.contains_self _ _) (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (by omega_using [ho]) (by omega_using [hi, hk']) (by omega_using [hn]))
      (by decide)]
    exact h.row i hi k hk' h1
  · exact h1

/-- A row stored from `x`. -/
theorem st_ok {N K : Nat} {off : Nat → Nat} (hp : (aheadC N K off).pre σ) {D : Nat → Nat → Prop} {i : Nat} (hi : i < 50) {x : XReg} {s : State} (h : SI σ D s)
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

/-! ## The seeds -/

theorem X_zero : X σ 0 0 = Spec.Sha3.zero := rfl

theorem X_seed {n k : Nat} (h : k ≠ 0) : X σ n k = iterF n (A0 (B σ k)) := ifn h _ _

theorem zero_get {i : Nat} (hi : i < 25) : (Spec.Sha3.zero)[i]! = 0 := by
  rw [getElem!_eq _ hi]; exact Vector.getElem_replicate hi

theorem V_zero {i k : Nat} (h : i < 25) (hk : k = 0) : V σ i k = 0 := by
  subst hk
  rw [V, show 4 * (i / 25) + 0 = 0 by omega_using [h], X_zero, zero_get (by omega_using [])]

/-- Lane `i` of a padded seed, by its bytes. -/
theorem lane_A0 {i k : Nat} (hi : i < 25) {v : BitVec 64} (h : ∀ j < 8, v.extractLsb' (8 * j) 8 =
    if 8 * i + j < 66 then (B σ k).getD (8 * i + j) 0 else if 8 * i + j = 66 then 0x1f else if 8 * i + j = 135 then 0x80 else 0) :
    (A0 (B σ k))[i]! = v := by
  refine lane_ext fun j hj => ?_
  rw [h j hj, ← byteOf_A0 (B_length k) (by omega_using [hi, hj]), byteOf_eq _ hi hj, getElem!_eq _ hi]

/-- `V` in the state of a seed. -/
theorem V_seed {i k : Nat} (hk : 4 * (i / 25) + k ≠ 0) {v : BitVec 64} (hv : ∀ j < 8, v.extractLsb' (8 * j) 8 =
    if 8 * (i % 25) + j < 66 then (B σ (4 * (i / 25) + k)).getD (8 * (i % 25) + j) 0 else if 8 * (i % 25) + j = 66 then 0x1f
      else if 8 * (i % 25) + j = 135 then 0x80 else 0) : V σ i k = v := by
  rw [V, X_seed hk]
  exact lane_A0 (by omega_using []) hv

theorem zero_val {i k : Nat} (h9 : 9 ≤ i % 25) (h : i % 25 ≠ 16) : V σ i k = 0 := by
  by_cases h0 : 4 * (i / 25) + k = 0
  · exact V_zero (by omega_using [h0]) (by omega_using [h0])
  · exact V_seed h0 fun j hj => by
      rw [ifn (by omega_using [h9]), ifn (by omega_using [h9]), ifn (by omega_using [h, hj])]
      exact BitVec.extractLsb'_zero

/-- The rows of the zeros stored: those before `N`, but not the seeds' lanes. -/
def ZD (N i k : Nat) : Prop := i < N ∧ (9 ≤ i % 25 ∧ i % 25 ≠ 16 ∨ i < 25 ∧ k = 0)

theorem zero_ok (hp : aheadP.pre σ) {g : Nat} (hg : g < 2) {s : State}
    (h : SI σ (ZD (25 * g)) s) (h0 : ∀ k < 4, q4 s .xmm0 k = 0) :
    WP isa (.block (zero g)) s fun s' => SI σ (ZD (25 * (g + 1))) s' ∧ ∀ k < 4, q4 s' .xmm0 k = 0 := by
  rw [show zero g = (List.range 25).flatMap fun i => [Impl.Sha3.X86_64.X4.st .rdi (25 * g + i) .xmm0] from rfl]
  refine WP.mono (wp_range_flatMap (M := isa) (fun n s => SI σ (ZD (25 * g + n)) s ∧
      ∀ k < 4, q4 s .xmm0 k = 0) (fun n s hn h => ?_) 25 (Nat.le_refl _) s ⟨h, h0⟩) fun _ h => h
  refine st_ok (i := 25 * g + n) (Z := fun k => 9 ≤ n ∧ n ≠ 16 ∨ g = 0 ∧ k = 0) hp (by omega_using [hg, hn]) h.1 (fun k hk hz => ?_)
    fun s' h' _ hq => wp_nil ⟨h'.mono fun i hi k hk hd => ?_, fun k hk => by rw [hq, h.2 k hk]⟩
  · rw [h.2 k hk]
    rcases hz with hz | hz
    · rw [zero_val (by omega_using [hz, hn]) (by omega_using [hz, hn])]
    · rw [V_zero (by omega_using [hz, hn]) hz.2]
  · unfold ZD at hd ⊢; omega_using [hd, hg, hn]

/-- A quadword of a state stored. -/
theorem sq_ok (hp : aheadP.pre σ) {D D' : Nat → Nat → Prop} {K i : Nat} (hK : K < 8) (hi : i < 25) {s : State} (h : SI σ D s) {r : Reg}
    (hv : V σ (25 * (K / 4) + i) (K % 4) = s.gpr r) (hd : ∀ j < 50, ∀ k < 4, D' j k → D j k ∨ j < 50 ∧ 4 * (j / 25) + k = K ∧ j % 25 = i)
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
theorem lane7_ok (hp : aheadP.pre σ) {D D' : Nat → Nat → Prop} {i : Nat} (hi : i < 25) {s : State} (h : SI σ D s) (hdx : s.gpr .rdx = 0)
    (hv : ∀ j < 50, ∀ k < 4, j % 25 = i → 4 * (j / 25) + k ≠ 0 → V σ j k = s.gpr .rax)
    (hd : ∀ j < 50, ∀ k < 4, D' j k → D j k ∨ j < 50 ∧ j % 25 = i) :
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

theorem lo_ok (hp : aheadP.pre σ) {I : Nat} (hI : I < 8) {s : State} (h : SI σ (LD I False) s ∧ s.gpr .rdx = 0) :
    WP isa (.block (.mov .rax (.mem (at_ .r10 (8 * I))) :: lane7 I)) s fun s' => SI σ (LD (I + 1) False) s' ∧ s'.gpr .rdx = 0 := by
  refine wp_movm (a := σ.gpr .rdi + BitVec.ofNat 64 (8 * I)) (by rw [ea_at, h.1.r10]) (rho_in hp h.1.e (by omega_using [hI])) fun s₁ u₁ => ?_
  refine lane7_ok (D' := LD (I + 1) False) hp (by omega_using [hI])
    (h.1.regs u₁.mem ⟨fun g hg => u₁.other g fun e => hg (by simp [e]), u₁.rd, u₁.wr⟩) (by rw [u₁.other _ (by decide), h.2])
    (fun j hj k hk e h0 => ?_) fun j hj k hk hd => ?_
  · rw [u₁.gpr, rho_readW hp h.1.e (by omega_using [hI])]
    refine V_seed h0 fun q hq => ?_
    rw [e, ifp (by omega_using [hI, hq]), B_lo (by omega_using [hI, hq]), byte_readW _ _ (by omega_using [hq]), Offset.add_add]
  · unfold LD ZD at hd ⊢; omega_using [hd, hj, hk]

theorem ctr_ok (hp : aheadP.pre σ) {K : Nat} (hK : K < 7) {s : State}
    (h : SI σ (fun i k => LD 8 True i k ∨ 4 * (i / 25) + k ≤ K) s ∧ s.gpr .rax = BitVec.ofNat 64 (kapOf σ + K + 0x1f0000)) :
    WP isa (.block [.store (at_ .rdi (sOff (K + 1) 8)) .rax, .alu .add .rax (.imm 1)]) s fun s' =>
      SI σ (fun i k => LD 8 True i k ∨ 4 * (i / 25) + k ≤ K + 1) s' ∧ s'.gpr .rax = BitVec.ofNat 64 (kapOf σ + (K + 1) + 0x1f0000) := by
  have hk := hp.2.2.1
  refine sq_ok (K := K + 1) (i := 8) (D' := fun i k => LD 8 True i k ∨ 4 * (i / 25) + k ≤ K + 1) hp (by omega_using [hK]) (by decide) h.1 ?_ (fun j hj k hk hd => ?_)
    fun s₁ h₁ g₁ => wp_addi fun s₂ u₂ => wp_nil ⟨h₁.regs u₂.mem ⟨fun g hg => u₂.other g fun e => hg (by simp [e]), u₂.rd, u₂.wr⟩, ?_⟩
  · rw [h.2]
    refine V_seed (by omega_using [hK]) fun q hq => ?_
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

theorem absorb_ok (hp : aheadP.pre σ) {s : State} (h : SI σ (fun _ _ => False) s) :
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
    refine V_seed h0 fun q hq => ?_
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

/-- The states before the first block. -/
theorem setup_ok (hp : aheadP.pre σ) :
    WP isa (.block (args ++ VG.Impl.MlDsa.X86_64.Sample.Ahead.absorb ++ ([.mov .r10 (.reg .r9)] : List Instr))) σ
    fun s => (E σ s ∧ s.gpr .r11 = σ.gpr .rsi ∧ s.gpr .r8 = σ.gpr .rdx ∧ ∀ i < 50, ∀ k < 4, s.mem.readW (at' σ (32 * i + 8 * k)) 64 = V σ i k) ∧
      s.gpr .r10 = BitVec.ofNat 64 (cnt σ) := by
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (WP.keep [.r10, .r11, .r8, .rdi, .rsi] (Q := fun s => s.mem = σ.mem ∧ s.gpr .r10 = σ.gpr .rdi ∧ s.gpr .r11 = σ.gpr .rsi ∧
      s.gpr .r8 = σ.gpr .rdx ∧ s.gpr .rdi = σ.gpr .r8 ∧ s.gpr .rsi = at' σ 800)
    (by unfold args; xrun; rfl) (writesOnly_of (by rfl)))
    fun s ⟨⟨hm, h10, h11, h8, hdi, hsi⟩, hk⟩ => ?_
  refine WP.mono (absorb_ok hp ⟨⟨hk.mono (by decide), by rw [hm]; exact Frame.refl _ _, hdi, hsi, fun r hr => hk.gpr (by revert r; decide)⟩, h10, h11, h8, fun _ _ _ _ h => h.elim⟩) fun s₂ h₂ => wp_mov fun s₃ u₃ => wp_nil ⟨?_, by
    rw [u₃.gpr, h₂.e.st .r9 (by simp), BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
  have hk₃ : Keep [.r10] s₂ s₃ := ⟨fun g hg => u₃.other g (by simpa using hg), u₃.rd, u₃.wr⟩
  exact ⟨h₂.e.keep' hk₃ (by decide) (by decide) (by decide) (by decide) u₃.mem, (hk₃.gpr (by decide)).trans h₂.r11,
    (hk₃.gpr (by decide)).trans h₂.r8, fun i hi k hk => by rw [u₃.mem]; exact h₂.row i hi k hk trivial⟩

/-! ## A block of the message -/

/-- With the lanes `F` of the states in the registers and the bytes `D` of the outputs of the seeds written. -/
structure SQ (σ : State) (F : Nat → Nat → BitVec 64) (D : Nat → Nat → Prop) (s : State) : Prop where
  e : E σ s
  regs : ∀ i < 25, ∀ k < 8, qz s (lreg i) k = F k i
  out : ∀ k < 8, k ≠ 0 → ∀ p < 680, D k p → s.mem (σ.gpr .rdx + BitVec.ofNat 64 (680 * k + p)) = sByte (B σ k) p

/-- The lanes of the states `S`. -/
abbrev lns (S : Nat → Spec.Sha3.State) (k i : Nat) : BitVec 64 := (S k)[i]!

/-- After a change of registers alone. -/
theorem SQ.upd {F F' : Nat → Nat → BitVec 64} {D : Nat → Nat → Prop} {s s' : State} (h : SQ σ F D s) (hm : s'.mem = s.mem) {rs : List Reg}
    (hk : Keep rs s s') (hrs : ∀ r ∈ rs, r ∈ [Reg.rax, .rdx, .r8, .r10, .r11]) (hF : ∀ i < 25, ∀ k < 8, qz s' (lreg i) k = F' k i) : SQ σ F' D s' :=
  ⟨h.e.keep' hk (fun r hr => (by decide : ∀ r ∈ [Reg.rax, .rdx, .r8, .r10, .r11], r ∈ vol) r (hrs r hr)) (fun h => absurd (hrs _ h) (by decide))
    (fun h => absurd (hrs _ h) (by decide)) (fun r hr h => (by decide : ∀ r ∈ [Reg.rcx, .r9], r ∉ [Reg.rax, .rdx, .r8, .r10, .r11]) r hr (hrs r h)) hm, hF, by rw [hm]; exact h.out⟩

/-! ## The states in registers -/

theorem la_lo {i k : Nat} (hk : k < 4) : la (σ.gpr .r8) i k = at' σ (sOff k i) := by
  rw [show sOff k i = 32 * i + 8 * k by unfold sOff; omega_using [hk]]

theorem la_hi {i k : Nat} (hk : k < 4) : la (at' σ 800) i k = at' σ (sOff (k + 4) i) := by
  rw [la_at', show sOff (k + 4) i = 800 + (32 * i + 8 * k) by unfold sOff; omega_using [hk]]

/-- The states loaded. -/
theorem load_ok (hp : aheadP.pre σ) {S : Nat → Spec.Sha3.State} {s : State} (h : E σ s) (hl : ∀ k < 8, ∀ i < 25,
      s.mem.readW (at' σ (sOff k i)) 64 = (S k)[i]!) :
    WP isa (.block (Impl.Sha3.X86_64.X4R.load ++ Impl.Sha3.X86_64.X4R.loadH)) s fun s' =>
      s'.mem = s.mem ∧ Keep [] s s' ∧ ∀ i < 25, ∀ k < 8, qz s' (lreg i) k = (S k)[i]! := by
  have hw := h.keep.2.2
  have hl0 : Lanes4 s.mem (σ.gpr .r8) fun k => S k := fun i hi k hk => by
    rw [la_lo hk]; exact hl k (by omega_using [hk]) i hi
  have hl1 : Lanes4 s.mem (at' σ 800) fun k => S (k + 4) := fun i hi k hk => by
    rw [la_hi hk]; exact hl (k + 4) (by omega_using [hk]) i hi
  rw [WP.block_append_iff]
  refine WP.mono (Sha3.X86_64.X4R.load_ok s (σ.gpr .r8) S h.rdi (fun i _ => in_scr hp hw (by omega_arith)) hl0) fun s₂ ⟨k₂, r₂⟩ => ?_
  refine WP.mono (Sha3.X86_64.X4R.loadH_ok s₂ (at' σ 800) S (by rw [k₂.gpr, h.rsi])
    (fun i _ => by rw [at'_add, k₂.wr]; exact in_scr hp hw (by omega_arith)) r₂ (by rw [k₂.mem]; exact hl1)) fun s₃ ⟨k₃, r₃⟩ => ?_
  have k13 := k₂.trans k₃
  exact ⟨k13.mem, ⟨fun g _ => by rw [k13.gpr], k13.rd, k13.wr⟩, r₃⟩

theorem in_msg {a n : Nat} (h : a + n ≤ 680) :
    (⟨σ.gpr .rsi, 680⟩ : Region).Contains (σ.gpr .rsi + BitVec.ofNat 64 a) n :=
  Offset.contains_base _ h (by omega_using [h])

theorem rd_msg (hp : aheadP.pre σ) {s : State} (h : E σ s) {a : Nat} (ha : a + 8 ≤ 680) :
    s.mem.readW (σ.gpr .rsi + BitVec.ofNat 64 a) 64 = σ.mem.readW (σ.gpr .rsi + BitVec.ofNat 64 a) 64 :=
  h.frame.readW (in_msg ha) (by simpa using ⟨(hp.2.2.2.1 (outR σ) (by simp)).2.1, (hp.2.2.2.1 (scrR σ) (by simp)).2.1⟩) (by decide)

/-- The states before their permutation: state 0 with block `n` absorbed. -/
def Y (σ : State) (n k : Nat) : Spec.Sha3.State := if k = 0 then xorBytes (absorbN 136 (msg σ) n) (Spec.Sha3.block 136 (msg σ) n) else X σ n k

theorem Y_perm (σ : State) (n k : Nat) : keccakF (Y σ n k) = X σ (n + 1) k := by
  unfold Y
  by_cases h : k = 0
  · rw [ifp h, h, ← absorbN_succ]; rfl
  · rw [ifn h, X_seed h, X_seed h, iterF_succ]

theorem xor_ok (hp : aheadP.pre σ) {n : Nat} (hn : n < 5) {D : Nat → Nat → Prop} {s : State}
    (h : SQ σ (lns (X σ n)) D s) (h11 : s.gpr .r11 = σ.gpr .rsi + BitVec.ofNat 64 (136 * n)) :
    WP isa (.block xorBlockK) s fun s' => SQ σ (lns (Y σ n)) D s' ∧ Keep [] s s' := by
  refine WP.mono (xorK_regs h.regs h11 fun i hi => ⟨⟨σ.gpr .rsi, 680⟩, by rw [h.e.keep.2.1, hp.1]; simp, by
    rw [Offset.add_add]; exact in_msg (by omega_using [hn, hi])⟩) fun s' ⟨r, hm, hk⟩ => ⟨h.upd hm hk (by simp) fun i hi k hk => ?_, hk⟩
  rw [r i hi k hk, XK_block (A := absorbN 136 (msg σ) n) (M := σ.mem) (N := 680) (by omega_using [hn]) hi (fun e => by rw [lns, X, ifp e])
    fun i hi => rd_msg hp h.e (by omega_using [hn, hi]), lns, lns, Y]
  by_cases e : k = 0
  · rw [ifp e, ifp e]
  · rw [ifn e, ifn e]

/-! ## The permutation and the outputs -/

theorem rounds_ok {S : Nat → Spec.Sha3.State} {D : Nat → Nat → Prop} {s : State} (h : SQ σ (lns S) D s) :
    WP isa (.block Impl.Sha3.X86_64.X4R.rcInit) s fun s₁ => WP isa (.loop (.block (Impl.Sha3.X86_64.X4R.body true)) .ne) s₁ fun s' =>
      SQ σ (lns fun k => keccakF (S k)) D s' ∧ Keep [.rax, .rdx] s s' :=
  WP.mono (Sha3.X86_64.X4R.init_ok (w := true) (A := S) (Same.refl s) h.regs) fun _ ⟨st, r⟩ => WP.mono (Sha3.X86_64.X4R.rounds_ok st r) fun s' h' => by
    have hk : Keep [.rax, .rdx] s s' := ⟨fun g hg => h'.st.rest g (fun e => hg (by simp [e])) (fun e => hg (by simp [e])), h'.st.rd, h'.st.wr⟩
    exact ⟨h.upd h'.st.mem hk (by decide) fun i hi k hk => (h'.regs i hi k hk).trans rfl, hk⟩

theorem ext_ok (hp : aheadP.pre σ) {n : Nat} (hn : n < 5) {s : State}
    (h : SQ σ (lns (X σ (n + 1))) (fun _ p => p < 136 * n) s) (h8 : s.gpr .r8 = σ.gpr .rdx + BitVec.ofNat 64 (136 * n)) :
    WP isa (.block extract) s fun s' => SQ σ (lns (X σ (n + 1))) (fun _ p => p < 136 * (n + 1)) s' ∧ Keep [] s s' := by
  have hO : OutOk (σ.gpr .rdx + BitVec.ofNat 64 (136 * n)) 680 17 s := ⟨h8, fun a ha => by
    rw [h.e.keep.2.2, hp.2.1, Offset.add_add]
    exact ⟨outR σ, by simp, Offset.contains_base _ (by omega_using [ha, hn]) (by omega_using [ha, hn])⟩, by decide, by decide⟩
  have hx : WP isa (.block extract) s (XI (σ.gpr .rdx + BitVec.ofNat 64 (136 * n)) 680 17 (lns (X σ (n + 1))) s fun _ _ => True) := by
    unfold extract
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rw [WP.block_append_iff]
    refine WP.mono (rowsK_ok (G := fun _ _ => False) hO ⟨Keep.refl _ _, h.regs, Frame.refl _ _, fun _ _ _ _ h => h.elim⟩ (by decide) (by decide)) fun s₁ h₁ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (rowsK_ok hO h₁ (by decide) (by decide)) fun s₂ h₂ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (rowsK_ok hO h₂ (by decide) (by decide)) fun s₃ h₃ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (rowsK_ok hO h₃ (by decide) (by decide)) fun s₄ h₄ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (rowsK_ok hO h₄ (by decide) (by decide)) fun s₅ h₅ => ?_
    refine WP.mono (rowsK_ok hO h₅ (by decide) (by decide)) fun s₆ h₆ => ⟨h₆.keep, h₆.regs, h₆.fr, fun k hk i hi _ => h₆.row k hk i hi ?_⟩
    simp only [Bool.toNat_false, Bool.toNat_true]
    omega_using [hi]
  refine WP.mono hx fun s' u => ?_
  have hR : ∀ r ∈ blkR (σ.gpr .rdx + BitVec.ofNat 64 (136 * n)) 680 17, ∃ k < 8, r = ⟨σ.gpr .rdx + BitVec.ofNat 64 (680 * k + 136 * n), 136⟩ := fun r hr => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    exact ⟨k, List.mem_range.mp hk, by rw [Offset.add_add, Nat.add_comm (136 * n)]⟩
  refine ⟨⟨h.e.step u.keep (by simp) (by decide) (by decide) (by decide) u.fr (fun r hr => by
      obtain ⟨k, hk, rfl⟩ := hR r hr
      exact .inl (Offset.sub_base _ (by omega_using [hk, hn]))), u.regs, fun k hk h0 p hp' hc => ?_⟩, u.keep⟩
  by_cases e : 136 * n ≤ p
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le e
    have hq : q < 136 := by omega_using [hc]
    have hj : q % 8 < 8 := Nat.mod_lt _ (by decide)
    have hr := u.row k hk (q / 8) (by omega_using [hq]) trivial
    have hb := congrArg (fun x => x.extractLsb' (8 * (q % 8)) 8) hr
    rw [byte_readW _ _ (by omega_using [hj]), Offset.add_add, Offset.add_add, lns, X_seed h0, getElem!_eq _ (show q / 8 < 25 by omega_using [hq]),
      ← byteOf_eq _ (show q / 8 < 25 by omega_using [hq]) hj, Nat.div_add_mod] at hb
    rw [show 680 * k + (136 * n + q) = 136 * n + (680 * k + 8 * (q / 8) + q % 8) by omega_using [], hb, sByte_A0 (B_length _) hq]
  · have := u.fr.bytes (R := ⟨σ.gpr .rdx + BitVec.ofNat 64 (680 * k + p), 1⟩) (fun r hr => by
      obtain ⟨k', hk', rfl⟩ := hR r hr
      exact Offset.disjoint _ (by omega_using [e, hk, hk', hp', hn]) (by omega_using [hk, hp']) (by omega_using [hk', hn])) (show 1 ≤ 2 ^ 64 by decide) (i := 0) (show 0 < 1 by decide)
    rw [BitVec.add_zero] at this
    rw [this]
    exact h.out k hk h0 p hp' (Nat.lt_of_not_le e)

/-- What the loop keeps. -/
def IB (σ : State) (n : Nat) (s : State) : Prop :=
  SQ σ (lns (X σ n)) (fun _ p => p < 136 * n) s ∧ s.gpr .r8 = σ.gpr .rdx + BitVec.ofNat 64 (136 * n) ∧ s.gpr .r11 = σ.gpr .rsi + BitVec.ofNat 64 (136 * n)

theorem block_ok (hp : aheadP.pre σ) {n : Nat} (hn : n < 5) {s : State} (h : IB σ n s) :
    WP isa VG.Impl.MlDsa.X86_64.Sample.Ahead.block s fun s' => IB σ (n + 1) s' ∧
      s'.gpr .r10 = s.gpr .r10 - 1 ∧ s'.zf = some (s.gpr .r10 - 1 == 0) := by
  obtain ⟨h, h8, h11⟩ := h
  refine WP.seq (WP.mono (xor_ok hp hn h h11) fun s₁ ⟨h₁, k₁⟩ => ?_)
  refine WP.seq (WP.mono (rounds_ok h₁) fun s₂ hr => WP.seq (WP.mono hr fun s₃ ⟨h₃, k₃⟩ => ?_))
  have k13 := k₁.trans k₃
  rw [WP.block_append_iff]
  refine WP.mono (ext_ok hp hn ⟨h₃.e, fun i hi k hk => by rw [h₃.regs i hi k hk, lns, Y_perm], h₃.out⟩ (by rw [k13.gpr (by decide), h8]))
    fun s₄ ⟨h₄, k₄⟩ => ?_
  have k14 := k13.trans k₄
  refine WP.mono (wp_scal (by rfl) (by rfl) (Q := fun t => (t.mem = s₄.mem ∧ Keep [.r8, .r11, .r10] s₄ t) ∧
      t.gpr .r8 = s₄.gpr .r8 + BitVec.ofNat 64 136 ∧ t.gpr .r11 = s₄.gpr .r11 + BitVec.ofNat 64 136 ∧ t.gpr .r10 = s₄.gpr .r10 - 1 ∧
      t.zf = some (s₄.gpr .r10 - 1 == 0)) (wp_addi fun s₅ u₅ => wp_addi fun s₆ u₆ => wp_subi fun s₇ u₇ z₇ => wp_nil ?_))
    fun s₇ ⟨⟨⟨m₇, k₇⟩, e8, e11, e10, z⟩, q⟩ => ?_
  · have e : s₆.gpr .r10 = s₄.gpr .r10 := by rw [u₆.other _ (by decide), u₅.other _ (by decide)]
    refine ⟨⟨u₇.mem.trans (u₆.mem.trans u₅.mem), fun r hr => ?_, u₇.rd.trans (u₆.rd.trans u₅.rd), u₇.wr.trans (u₆.wr.trans u₅.wr)⟩,
      by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr]; rfl, by rw [u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide)]; rfl,
      by rw [u₇.gpr, e]; rfl, by rw [z₇, e]; rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [u₇.other r hr.2.2, u₆.other r hr.2.1, u₅.other r hr.1]
  · have e : s₄.gpr .r10 = s.gpr .r10 := k14.gpr (by decide)
    refine ⟨⟨h₄.upd m₇ k₇ (by decide) fun i hi k hk => (q _ _).trans (h₄.regs i hi k hk), ?_, ?_⟩, by rw [e10, e], by rw [z, e]⟩
    · rw [e8, k14.gpr (by decide), h8]; exact Offset.add_add _ _ _
    · rw [e11, k14.gpr (by decide), h11]; exact Offset.add_add _ _ _

theorem st_wr {N K : Nat} {off : Nat → Nat} (hp : (aheadC N K off).pre σ) {s : State} (hw : s.wr = σ.wr) {a n : Nat} (h : a + n ≤ 200) :
    InRegions s.wr (σ.gpr .rcx + BitVec.ofNat 64 a) n :=
  ⟨stR σ, by rw [hw, hp.2.1]; simp, Offset.contains_base _ h (by omega_using [h])⟩

/-- The first `c` blocks. -/
theorem masksAhead_ok (hp : aheadK.pre σ) : WP isa masksAhead σ fun s' =>
    aheadK.post σ s' ∧ Keep vol σ s' ∧ Frame [outR σ, stR σ, scrR σ] σ.mem s'.mem := by
  obtain ⟨hp, h1, h5⟩ := hp
  refine WP.seq (WP.mono (setup_ok hp) fun s₀ ⟨⟨h₀, h11, h8, hr⟩, h10⟩ => ?_)
  refine WP.seq (WP.mono (load_ok hp h₀ (S := X σ 0) fun k hk i hi => ?_) fun s₁ ⟨m₁, k₁, r₁⟩ => ?_)
  · have e := hr (25 * (k / 4) + i) (by omega_using [hk, hi]) (k % 4) (by omega_using [])
    rw [show 32 * (25 * (k / 4) + i) + 8 * (k % 4) = sOff k i by unfold sOff; omega_using [], V,
      show 4 * ((25 * (k / 4) + i) / 25) + k % 4 = k by omega_using [hi], show (25 * (k / 4) + i) % 25 = i by omega_using [hi]] at e
    exact e
  refine WP.seq (WP.mono (wp_countdown (N := cnt σ) (cnt := .r10) (by omega_using [h5]) h1 (IB σ) (fun n hn s h _ => block_ok hp (by omega_using [hn, h5]) h) (fun s h => h)
    (s := s₁) ⟨⟨h₀.keep' k₁ (by simp) (by decide) (by decide) (by decide) m₁, r₁, fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩, ?_, ?_⟩
    ((k₁.gpr (by decide)).trans h10)) fun s h => ?_)
  · rw [k₁.gpr (by decide), h8, Nat.mul_zero, BitVec.add_zero]
  · rw [k₁.gpr (by decide), h11, Nat.mul_zero, BitVec.add_zero]
  generalize hn : cnt σ = n at h h1 h5
  have h := h.1
  rw [WP.block_append_iff]
  refine WP.mono (saveK_regs h.regs (h.e.st .rcx (by simp)) fun i hi => st_wr hp h.e.keep.2.2 (by omega_using [hi])) fun s₂ h₂ => ?_
  have k₂ := h.e.keep.trans h₂.keep
  rw [WP.block_append_iff]
  refine WP.mono (Proof.Sha3.X86_64.X4R.store_ok s₂ (at' σ 0) (by rw [h₂.keep.gpr (by simp), h.e.rdi, at', BitVec.add_zero]) fun i hi => by
    rw [at'_add]; exact in_scr hp k₂.2.2 (by omega_using [hi])) fun s₃ ⟨g₃, rd₃, w₃, q₃, f₃, l₃⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (Proof.Sha3.X86_64.X4R.storeH_ok s₃ (at' σ 800) (by rw [g₃, h₂.keep.gpr (by simp), h.e.rsi]) fun i hi => by
    rw [at'_add]; exact in_scr hp (w₃.trans k₂.2.2) (by omega_using [hi])) fun s₄ ⟨g₄, rd₄, w₄, f₄, l₄⟩ => WP.mono (vz_ok s₄) fun s' ⟨hm, hk⟩ => ?_
  have k₄ : Keep [] s₂ s' := ⟨fun r hr => by rw [hk.gpr hr, g₄, g₃], hk.2.1.trans (rd₄.trans rd₃), hk.2.2.trans (w₄.trans w₃)⟩
  have hs : ∀ a, a + 800 ≤ 2368 → Region.Sub ⟨at' σ a, 800⟩ (scrR σ) := fun a ha => Offset.sub_base _ ha
  have f₂ : Frame [scrR σ] s₂.mem s'.mem := by
    rw [hm]
    exact (f₃.sub fun r hr => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr]; exact hs 0 (by decide)⟩).trans
      (f₄.sub fun r hr => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr]; exact hs 800 (by decide)⟩)
  refine ⟨⟨fun k hk' p hp' => ?_, ?_, fun k hk' i hi => ?_⟩, (k₂.trans k₄).mono (by simp), ?_⟩
  · rw [hn] at hp'
    have ho : Region.Sub ⟨σ.gpr .rdx + BitVec.ofNat 64 (680 * (k + 1) + p), 1⟩ (outR σ) := Offset.sub_base _ (by omega_using [hk', hp', h5])
    have := ((h₂.fr.sub (rs' := [stR σ, scrR σ]) fun r hr => ⟨r, List.mem_cons.mpr (.inl (List.mem_singleton.mp hr)), fun _ h => h⟩).trans
      (f₂.sub fun r hr => ⟨r, List.mem_cons_of_mem _ hr, fun _ h => h⟩)).bytes (R := ⟨σ.gpr .rdx + BitVec.ofNat 64 (680 * (k + 1) + p), 1⟩) (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        exacts [hp.2.2.2.2.2.1.sub_left ho, hp.2.2.2.2.1.sub_left ho]) (show 1 ≤ 2 ^ 64 by decide) (i := 0) (show 0 < 1 by decide)
    rw [BitVec.add_zero] at this
    rw [this, h.out (k + 1) (by omega_using [hk']) (Nat.succ_ne_zero _) p (by omega_using [hp', h5]) hp', B, Nat.add_sub_cancel]
  · rw [hn]
    refine Vector.ext fun i hi => ?_
    rw [stateAt, Vector.getElem_ofFn, f₂.readW (r := stR σ) (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])) (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact hp.2.2.2.2.2.2) (by decide), h₂.row i hi, lns, getElem!_eq _ hi]
    rfl
  · rw [hn, hm]
    by_cases h4 : k < 4
    · rw [show 800 * (k / 4) + (32 * i + 8 * (k % 4)) = 0 + (32 * i + 8 * k) by omega_using [h4], ← la_at', f₄.readW (r := ⟨at' σ 0, 800⟩)
        (Offset.contains_base (at' σ 0) (by omega_using [hi, h4]) (by omega_using [hi, h4])) (fun r hr => by
          rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (.inl (by decide)) (by decide) (by decide)) (by decide), l₃ i hi k h4, h₂.regs i hi k hk']
    · rw [show 800 * (k / 4) + (32 * i + 8 * (k % 4)) = 800 + (32 * i + 8 * (k - 4)) by omega_using [h4, hk'], ← la_at', l₄ i hi (k - 4) (by omega_using [hk']), q₃,
        h₂.regs i hi _ (by omega_using [hk']), show k - 4 + 4 = k by omega_using [h4]]
  · exact (h.e.frame.sub fun r hr => ⟨r, by simp at hr ⊢; exact hr.elim .inl fun h => .inr (.inr h), fun _ h => h⟩).trans
      ((h₂.fr.sub fun r hr => ⟨r, by simp at hr ⊢; exact .inr (.inl hr), fun _ h => h⟩).trans
        (f₂.sub fun r hr => ⟨r, by simp at hr ⊢; exact .inr (.inr hr), fun _ h => h⟩))

theorem correct (σ : State) (hp : aheadK.pre σ) :
    ∃ t s', Exec isa masksAhead σ t s' ∧ abiPreserved σ s' ∧ aheadK.post σ s' := by
  obtain ⟨t, s', he, h, hk, hf⟩ := masksAhead_ok hp
  exact ⟨t, s', he, abiPreserved_of_exec (by lit_decide) he
    (gprPreserved_of hk (by decide) hf fun r hr => (hp.1.2.2.2.1 r (by simpa using hr)).2.2), h⟩

theorem ct : ConstantTime isa aheadK.pre aheadK.pub masksAhead := by
  have ha : ∀ s₁ s₂, aheadK.pre s₁ → aheadK.pre s₂ → aheadK.pub s₁ s₂ → X86_64.Taint.Agree (X86_64.Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .r9]) s₁ s₂ :=
    fun s₁ s₂ _ _ hq => X86_64.Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hq.1.1, hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2.1, hq.1.2.2.2.2.1, hq.2]
  exact VG.Taint.constantTime (A := X86_64.taint) _ ha (by taint_decide)

/-- A state satisfying the precondition. -/
def aheadSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x4000 | .rcx => 0x8000 | .r8 => 0x9000 | .r9 => 5 | .rsp => 0x20000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 72⟩, ⟨0x2000, 680⟩]
  wr := [⟨0x4000, 5440⟩, ⟨0x8000, 200⟩, ⟨0x9000, 2368⟩]

theorem verified : Verified X86_64.target masksAhead aheadK := by
  refine ⟨correct, ct, aheadSat, ⟨rfl, rfl, by decide, fun r hr => ?_, ?_, ?_, ?_⟩, by decide, by decide⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals exact ⟨Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide)⟩
  iterate 3 exact Region.disjoint_of_sep (by decide)

end VG.Proof.MlDsa.X86_64.Sample.Ahead
