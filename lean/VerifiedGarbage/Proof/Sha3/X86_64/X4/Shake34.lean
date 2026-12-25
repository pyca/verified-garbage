module

public import VerifiedGarbage.Impl.Sha3.X86_64.Shake34
public import VerifiedGarbage.Impl.X86_64Scal
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
public import VerifiedGarbage.Proof.Framework.X86_64.HighKeep
public import VerifiedGarbage.Proof.MlKem.X86_64.S4Squeeze
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Sha3.Arith
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.ZVecKeep
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
meta import VerifiedGarbage.Impl.Sha3.X86_64.Shake34
meta import VerifiedGarbage.Proof.MlKem.X86_64.S4Squeeze
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Sha3.Arith
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Proof.Framework.X86_64.Reduce
meta import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly

/-!
# SHAKE128 of four or eight seeds at once: x86-64 with AVX2 or AVX-512

`setup_ok`: the states hold the padded seeds, and the table the round
constants (`SI`, with the quadwords of the rows of 32 bytes written so far).
Each iteration of the loop permutes the states, copies a block of each to
its output and, while it has blocks, absorbs one in the first state (`SQ`, `IB`).
Eight states are loaded into registers before the loop and stay there (`SK`, `IK`).
-/

@[expose] public section

namespace VG.Proof.Sha3.X86_64.Shake34

open VG VG.X86_64 VG.Impl.Sha3.X86_64.Shake34
open VG.Impl.Sha3.X86_64 (at_)
open VG.Impl.Sha3.X86_64.X4R (lreg rcInit body)
open VG.Proof.Sha3.X86_64.X4R (qz YUpd Same)
open VG.Impl.Sha3.X86_64.X4 (permuteN)
open VG.Proof.MlKem.X86_64 hiding ea_at sx_ofNat
open VG.Proof.MlKem (xofByte)
open VG.Proof.Sha3.Seed34 (A0 byteOf_A0 xofByte_A0)
open VG.Spec.Sha3 (bytesAt keccakF stateAt xorBytes)
open VG.Proof.Sha3 (iterF iterF_succ byteOf byteOf_eq getElem!_eq)
open VG.Proof.Sha3.X86_64 (ea_at wp_mov wp_movm wp_movi64 wp_store wp_nil wp_addi wp_subi wp_mov32i)
open VG.Proof.Sha3.X86_64.X4 (q4 la Lanes4 Pre4 permute4_ok wp_vmovq wp_vbcast wp_vst wp_vxor wp_vxorLd VUpd readW_write256 q4_ymm lane_ext UnzPre unzipR unzip4_ok)
open VG.Proof.MlKem.X86_64.S4 (sx_ofNat wb_in wb_out)

/-- The blocks that the first state absorbs, if any. -/
def ahR (m : Nat) (s : State) : List Region := if m = 0 then [] else [⟨s.gpr .r8, 136 * m⟩]

/-- The state of the sponge, if it absorbs any. -/
def ahW (m : Nat) (s : State) : List Region := if m = 0 then [] else [⟨s.gpr .rcx, 200⟩]

/-- The sponge's state after the `m` blocks. -/
def absK (m : Nat) (s : State) : Spec.Sha3.State :=
  (List.range m).foldl (fun S i => keccakF (xorBytes S (Spec.Sha3.block 136 (bytesAt s.mem (s.gpr .r8) (136 * m)) i)))
    (stateAt s.mem (s.gpr .rcx))

/-- `shake34I w(seeds = rdi, out = rsi, scratch = rdx, st = rcx, data = r8, idle = r9)`, with `m`
blocks for the first state. -/
def shK (w : Bool) (m : Nat) : Contract isa where
  pre s :=
    s.rd = ⟨s.gpr .rdi, 34 * nS w⟩ :: ahR m s ∧ s.wr = ⟨s.gpr .rsi, 840 * nS w⟩ :: ⟨s.gpr .rdx, 2368⟩ :: ahW m s ∧
    Region.Disjoint ⟨s.gpr .rdi, 34 * nS w⟩ ⟨s.gpr .rsi, 840 * nS w⟩ ∧ Region.Disjoint ⟨s.gpr .rdi, 34 * nS w⟩ ⟨s.gpr .rdx, 2368⟩ ∧
    Region.Disjoint ⟨s.gpr .rsi, 840 * nS w⟩ ⟨s.gpr .rdx, 2368⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rsi, 840 * nS w⟩ ∧ (retR s).Disjoint ⟨s.gpr .rdx, 2368⟩ ∧
    s.gpr .r9 = BitVec.ofNat 64 (5 - m) ∧ m ≤ 5 ∧
    (m ≠ 0 → (∀ r ∈ [(⟨s.gpr .rdi, 34 * nS w⟩ : Region), ⟨s.gpr .rsi, 840 * nS w⟩, ⟨s.gpr .rdx, 2368⟩, ⟨s.gpr .r8, 136 * m⟩, retR s],
        r.Disjoint ⟨s.gpr .rcx, 200⟩) ∧
      Region.Disjoint ⟨s.gpr .r8, 136 * m⟩ ⟨s.gpr .rsi, 840 * nS w⟩ ∧ Region.Disjoint ⟨s.gpr .r8, 136 * m⟩ ⟨s.gpr .rdx, 2368⟩)
  post s s' := (∀ k < nS w, k ≠ 0 ∨ m = 0 → ∀ p < 840, s'.mem (s.gpr .rsi + BitVec.ofNat 64 (840 * k + p)) =
      xofByte (bytesAt s.mem (s.gpr .rdi + BitVec.ofNat 64 (34 * k)) 34) p) ∧
    (m ≠ 0 → stateAt s'.mem (s.gpr .rcx) = absK m s)
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .rsp = s₂.gpr .rsp

section
variable (σ : State)
/-- `scratch + off`. -/
abbrev at' (off : Nat) : Addr := σ.gpr .rdx + BitVec.ofNat 64 off
abbrev scrR : Region := ⟨σ.gpr .rdx, 2368⟩
abbrev outR (w : Bool) : Region := ⟨σ.gpr .rsi, 840 * nS w⟩
abbrev stR : Region := ⟨σ.gpr .rcx, 200⟩
/-- Seed `k`. -/
abbrev B (k : Nat) : List Byte := bytesAt σ.mem (σ.gpr .rdi + BitVec.ofNat 64 (34 * k)) 34
/-- Quadword `k` of row `i` of the working space: the states. -/
def V (i k : Nat) : BitVec 64 := (A0 (B σ (4 * (i / 25) + k)))[i % 25]!
end

/-- The registers it may change. -/
abbrev vol : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

/-- What it writes. -/
abbrev wrs (w : Bool) (m : Nat) (σ : State) : List Region := outR σ w :: scrR σ :: ahW m σ

/-- What holds from `args` on. -/
structure E (w : Bool) (m : Nat) (σ s : State) : Prop where
  keep : Keep vol σ s
  frame : Frame (wrs w m σ) σ.mem s.mem
  rdi : s.gpr .rdi = σ.gpr .rdx
  r9 : s.gpr .r9 = σ.gpr .r9

variable {σ : State} {w fast : Bool} {m : Nat}

theorem nS_le (w : Bool) : nS w ≤ 8 := by cases w <;> decide

theorem B_length (k : Nat) : (B σ k).length = 34 := VG.Proof.Sha3.bytesAt_length _ _ _

theorem at'_add (a b : Nat) : at' σ a + BitVec.ofNat 64 b = at' σ (a + b) := Offset.add_add _ _ _

theorem la_at' (a i k : Nat) : la (at' σ a) i k = at' σ (a + (32 * i + 8 * k)) := at'_add _ _

theorem in_scr (hp : (shK w m).pre σ) {s : State} (hw : s.wr = σ.wr) {a n : Nat} (h : a + n ≤ 2368) :
    InRegions s.wr (at' σ a) n :=
  ⟨scrR σ, by rw [hw, hp.2.1]; simp, Offset.contains_base _ h (by omega_using [h])⟩

theorem in_scr' (hp : (shK w m).pre σ) {s : State} (hw : s.wr = σ.wr) {a n : Nat} (h : a + n ≤ 2368) :
    InRegions (s.rd ++ s.wr) (at' σ a) n := (in_scr hp hw h).imp fun _ h => ⟨List.mem_append_right _ h.1, h.2⟩

theorem mem_ahW {m : Nat} (h : m ≠ 0) : ahW m σ = [stR σ] := ifn h _ _

theorem mem_ahR {m : Nat} (h : m ≠ 0) : ahR m σ = [⟨σ.gpr .r8, 136 * m⟩] := ifn h _ _

/-- What holds of the outputs, the working space and the sponge's state. -/
theorem wrs_all {P : Region → Prop} (h1 : P (outR σ w)) (h2 : P (scrR σ)) (h3 : m ≠ 0 → P (stR σ)) : ∀ r ∈ wrs w m σ, P r := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact h1
  rcases List.mem_cons.mp hr with rfl | hr
  · exact h2
  by_cases h : m = 0
  · rw [ahW, ifp h] at hr; exact absurd hr List.not_mem_nil
  · rw [mem_ahW h] at hr; rw [List.mem_singleton.mp hr]; exact h3 h

theorem E.stepW {s s' : State} (h : E w m σ s) {rs : List Reg} (hk : Keep rs s s') (hrs : ∀ r ∈ rs, r ∈ vol)
    (h1 : Reg.rdi ∉ rs) (h2 : Reg.r9 ∉ rs) {ws : List Region} (hf : Frame ws s.mem s'.mem)
    (hws : ∀ r ∈ ws, ∃ r' ∈ wrs w m σ, Region.Sub r r') : E w m σ s' :=
  ⟨(h.keep.trans hk).mono fun r hr => (List.mem_append.mp hr).elim id (hrs r),
    h.frame.trans (hf.sub hws), (hk.gpr h1).trans h.rdi, (hk.gpr h2).trans h.r9⟩

theorem E.step {s s' : State} (h : E w m σ s) {rs : List Reg} (hk : Keep rs s s') (hrs : ∀ r ∈ rs, r ∈ vol)
    (h1 : Reg.rdi ∉ rs) (h2 : Reg.r9 ∉ rs) {ws : List Region} (hf : Frame ws s.mem s'.mem)
    (hws : ∀ r ∈ ws, Region.Sub r (outR σ w) ∨ Region.Sub r (scrR σ)) : E w m σ s' :=
  h.stepW hk hrs h1 h2 hf fun r hr => (hws r hr).elim (fun h => ⟨outR σ w, by simp, h⟩) fun h => ⟨scrR σ, by simp, h⟩

theorem E.keep' {s s' : State} (h : E w m σ s) {rs : List Reg} (hk : Keep rs s s') (hrs : ∀ r ∈ rs, r ∈ vol)
    (h1 : Reg.rdi ∉ rs) (h2 : Reg.r9 ∉ rs) (hm : s'.mem = s.mem) : E w m σ s' :=
  h.step hk hrs h1 h2 (ws := []) (by rw [hm]; exact Frame.refl _ _) (by simp)

/-! ## The states -/

/-- After `args`, with the quadwords `D` of the rows written. -/
structure SI (w : Bool) (m : Nat) (σ : State) (D : Nat → Nat → Prop) (s : State) : Prop where
  e : E w m σ s
  fr : Frame [scrR σ] σ.mem s.mem
  r11 : s.gpr .r11 = σ.gpr .rdi
  r8 : s.gpr .r8 = σ.gpr .rsi
  r10 : s.gpr .r10 = σ.gpr .r8
  rsi : s.gpr .rsi = σ.gpr .rcx
  row : ∀ i < 50, ∀ k < 4, D i k → s.mem.readW (at' σ (32 * i + 8 * k)) 64 = V σ i k

theorem SI.mono {D D' : Nat → Nat → Prop} {s : State} (h : SI w m σ D s) (hd : ∀ i < 50, ∀ k < 4, D' i k → D i k) :
    SI w m σ D' s :=
  ⟨h.e, h.fr, h.r11, h.r8, h.r10, h.rsi, fun i hi k hk h' => h.row i hi k hk (hd i hi k hk h')⟩

theorem SI.regs {D : Nat → Nat → Prop} {s s' : State} (h : SI w m σ D s) (hm : s'.mem = s.mem) (hk : Keep [.rax, .rdx] s s') :
    SI w m σ D s' :=
  ⟨h.e.keep' hk (by decide) (by decide) (by decide) hm, by rw [hm]; exact h.fr, (hk.gpr (by decide)).trans h.r11,
    (hk.gpr (by decide)).trans h.r8, (hk.gpr (by decide)).trans h.r10, (hk.gpr (by decide)).trans h.rsi, fun i hi k hk => by rw [hm]; exact h.row i hi k hk⟩

/-- After a write of `n` bytes at `e` of the working space: what it wrote has to be shown, and the rest holds. -/
theorem SI.write {D D' : Nat → Nat → Prop} {s s' : State} (h : SI w m σ D s) {e n : Nat} (hn : e + n ≤ 2368) {v : BitVec (8 * n)}
    (hm : s'.mem = s.mem.writeW (at' σ e) v) (hk : Keep [.rax, .rdx] s s')
    (hd : ∀ i < 50, ∀ k < 4, D' i k → (D i k ∧ (32 * i + 8 * k + 8 ≤ e ∨ e + n ≤ 32 * i + 8 * k)) ∨
      s'.mem.readW (at' σ (32 * i + 8 * k)) 64 = V σ i k) : SI w m σ D' s' := by
  have hf : Frame [⟨at' σ e, n⟩] s.mem s'.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (by
      rw [show 8 * n / 8 = n by omega_using []]; exact Region.contains_self _ _)
  refine ⟨h.e.step hk (by decide) (by decide) (by decide) hf (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact .inr (Offset.sub_base _ (by omega_using [hn]))),
    h.fr.trans (hf.sub fun r hr => ⟨scrR σ, by simp, by rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (by omega_using [hn])⟩),
    (hk.gpr (by decide)).trans h.r11, (hk.gpr (by decide)).trans h.r8, (hk.gpr (by decide)).trans h.r10,
    (hk.gpr (by decide)).trans h.rsi, fun i hi k hk' h' => ?_⟩
  rcases hd i hi k hk' h' with ⟨h1, ho⟩ | h1
  · rw [hf.readW (Region.contains_self _ _) (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (by omega_using [ho]) (by omega_using [hi, hk']) (by omega_using [hn]))
      (by decide)]
    exact h.row i hi k hk' h1
  · exact h1

/-- A row stored from `ymm0`. -/
theorem st_ok (hp : (shK w m).pre σ) {D : Nat → Nat → Prop} {i : Nat} (hi : i < 50) {s : State} (h : SI w m σ D s)
    {Z : Nat → Prop} (hv : ∀ k < 4, Z k → q4 s .xmm0 k = V σ i k) {is : List Instr} {Q : State → Prop}
    (kont : ∀ s', SI w m σ (fun j k => j ≠ i ∧ D j k ∨ j = i ∧ Z k) s' → (∀ k, q4 s' .xmm0 k = q4 s .xmm0 k) → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.Sha3.X86_64.X4.st .rdi i .xmm0 :: is)) s Q := by
  refine wp_vst (a := at' σ (32 * i)) (by rw [ea_at, h.e.rdi])
    (in_scr hp h.e.keep.2.2 (by omega_using [hi])) fun s' g q m r w' => kont s' ?_ fun k => q _ _
  refine h.write (e := 32 * i) (n := 32) (by omega_using [hi]) m ⟨fun _ _ => by rw [g], r, w'⟩ fun j hj k hk hd => ?_
  rcases hd with ⟨hne, hd⟩ | ⟨rfl, hz⟩
  · exact .inl ⟨hd, by omega_using [hk, hne]⟩
  · right
    rw [at', ← Offset.add_add, m, readW_write256 _ _ _ hk, q4_ymm _ _ hk, hv k hk hz]

/-! ## The seeds -/

/-- Lane `i` of a padded seed, by its bytes. -/
theorem lane_A0 {i k : Nat} (hi : i < 25) {v : BitVec 64} (h : ∀ j < 8, v.extractLsb' (8 * j) 8 =
    if 8 * i + j < 34 then (B σ k).getD (8 * i + j) 0 else if 8 * i + j = 34 then 0x1f else if 8 * i + j = 167 then 0x80 else 0) :
    (A0 (B σ k))[i]! = v := by
  refine lane_ext fun j hj => ?_
  rw [h j hj, ← byteOf_A0 (B_length k) (by omega_using [hi, hj]), byteOf_eq _ hi hj, getElem!_eq _ hi]

theorem zero_val {i k : Nat} (hi : i < 25) (h5 : 5 ≤ i) (h : i ≠ 20) : (A0 (B σ k))[i]! = 0 :=
  lane_A0 hi fun j hj => by
    rw [ifn (by omega_using [h5]), ifn (by omega_using [h5]), ifn (by omega_using [h, hj])]
    exact BitVec.extractLsb'_zero

/-- The quadwords written after `zero`, the seeds before `K` and, of seed `K`, the lanes before `I`. -/
def AD (w : Bool) (K I : Nat) (i k : Nat) : Prop :=
  4 * (i / 25) + k < nS w ∧ (5 ≤ i % 25 ∧ i % 25 ≠ 20 ∨ 4 * (i / 25) + k < K ∨ 4 * (i / 25) + k = K ∧ i % 25 < I)

theorem zero_ok (hp : (shK w m).pre σ) {g : Nat} (hg : g < 2) {s : State}
    (h : SI w m σ (fun i _ => i < 25 * g ∧ 5 ≤ i % 25 ∧ i % 25 ≠ 20) s) (h0 : ∀ k < 4, q4 s .xmm0 k = 0) :
    WP isa (.block (zero g)) s fun s' =>
      SI w m σ (fun i _ => i < 25 * (g + 1) ∧ 5 ≤ i % 25 ∧ i % 25 ≠ 20) s' ∧ ∀ k < 4, q4 s' .xmm0 k = 0 := by
  rw [show zero g = (List.range 25).flatMap fun i => [Impl.Sha3.X86_64.X4.st .rdi (25 * g + i) .xmm0] from rfl]
  refine WP.mono (wp_range_flatMap (M := isa) (fun n s => SI w m σ (fun i _ => i < 25 * g + n ∧ 5 ≤ i % 25 ∧ i % 25 ≠ 20) s ∧
      ∀ k < 4, q4 s .xmm0 k = 0) (fun n s hn h => ?_) 25 (Nat.le_refl _) s ⟨h, h0⟩) fun _ h => h
  refine st_ok (i := 25 * g + n) (Z := fun _ => 5 ≤ n ∧ n ≠ 20) hp (by omega_using [hg, hn]) h.1 (fun k hk hz => ?_)
    fun s' h' hq => wp_nil ⟨h'.mono fun i hi k hk hd => ?_, fun k hk => by rw [hq, h.2 k hk]⟩
  · rw [h.2 k hk, V, zero_val (by omega_using []) (by omega_using [hz, hn]) (by omega_using [hz, hn])]
  · omega_using [hd, hg, hn]

/-- A lane of a state stored. -/
theorem sq_ok (hp : (shK w m).pre σ) {D D' : Nat → Nat → Prop} {K i : Nat} (hK : K < nS w) (hi : i < 25) {s : State} (h : SI w m σ D s) {r : Reg}
    (hv : (A0 (B σ K))[i]! = s.gpr r) (hd : ∀ j < 50, ∀ k < 4, D' j k → D j k ∨ j < 50 ∧ 4 * (j / 25) + k = K ∧ j % 25 = i)
    {is : List Instr} {Q : State → Prop} (kont : ∀ s', SI w m σ D' s' → s'.gpr = s.gpr → WP isa (.block is) s' Q) :
    WP isa (.block (.store (at_ .rdi (sOff K i)) r :: is)) s Q := by
  have h8 := nS_le w
  refine wp_store (a := at' σ (sOff K i)) (by rw [ea_at, h.e.rdi])
    (in_scr hp h.e.keep.2.2 (by unfold sOff; omega_using [hi, hK, h8])) fun s' g m r' w' => kont s' ?_ g
  refine h.write (e := sOff K i) (n := 8) (by unfold sOff; omega_using [hi, hK, h8]) m ⟨fun _ _ => by rw [g], r', w'⟩ fun j hj k hk h' => ?_
  by_cases e : j < 50 ∧ 4 * (j / 25) + k = K ∧ j % 25 = i
  · right
    obtain ⟨e1, e2, e3⟩ := e
    rw [show 32 * j + 8 * k = sOff K i by unfold sOff; omega_using [e1, e2, e3, hk], m, Mem.readW_writeW_self64, V, e2, e3, hv]
  · exact .inl ⟨(hd j hj k hk h').resolve_right e, by unfold sOff; omega_using [e, hk, hj, hi, hK, h8]⟩

theorem in_sd {K a n : Nat} (hK : K < nS w) (h : a + n ≤ 34) :
    (⟨σ.gpr .rdi, 34 * nS w⟩ : Region).Contains (σ.gpr .rdi + BitVec.ofNat 64 (34 * K + a)) n :=
  Offset.contains_base _ (by omega_using [hK, h]) (by have := nS_le w; omega_using [this, hK, h])

/-- Bytes of seed `K`, from memory. -/
theorem seed_readW (hp : (shK w m).pre σ) {s : State} (h : E w m σ s) {K a n : Nat} (hK : K < nS w) (hn : a + n ≤ 34) (hn' : n < 2 ^ 60)
    {j : Nat} (hj : j < n) : (s.mem.readW (σ.gpr .rdi + BitVec.ofNat 64 (34 * K + a)) (8 * n)).extractLsb' (8 * j) 8 = (B σ K).getD (a + j) 0 := by
  rw [h.frame.readW (w := 8 * n) (by rw [show 8 * n / 8 = n by omega_using []]; exact in_sd hK hn)
    (wrs_all hp.2.2.1 hp.2.2.2.1 fun h0 => (hp.2.2.2.2.2.2.2.2.2 h0).1 _ (by simp)) (by omega_using [hn']),
    byte_readW _ _ (by omega_using [hj]), B, VG.Proof.MlKem.bytesAt_getD _ _ (by omega_using [hj, hn]), Offset.add_add, Offset.add_add, Nat.add_assoc]

theorem or_byte (x : BitVec 16) : ∀ j < 8, (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 x) ||| 0x1f0000#32)).extractLsb' (8 * j) 8 =
    if j < 2 then x.extractLsb' (8 * j) 8 else if j = 2 then 0x1f else 0 := by
  intro j hj
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have hc : ∀ j < 8, ∀ b < 8, (0x1f0000#32).getLsbD (8 * j + b) = (decide (j = 2) && (0x1f : Byte).getLsbD b) := by decide
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_or, hc j hj b hb, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_setWidth, decide_eq_true hb, decide_eq_true (show 8 * j + b < 64 by omega_using [hj, hb]), Bool.true_and, Bool.true_and, Bool.true_and]
  by_cases h2 : j < 2
  · rw [ifp h2, BitVec.getLsbD_extractLsb', decide_eq_true hb, decide_eq_true (show 8 * j + b < 32 by omega_using [h2, hb]),
      decide_eq_false (show ¬ j = 2 by omega_using [h2]), Bool.false_and, Bool.or_false]
  · rw [ifn h2, BitVec.getLsbD_of_ge x _ (by omega_using [h2]), Bool.and_false, Bool.false_or]
    by_cases e : j = 2
    · rw [ifp e, decide_eq_true e, Bool.true_and]
    · rw [ifn e, decide_eq_false e, Bool.false_and]; exact BitVec.getLsbD_zero.symm

theorem last_val : ∀ j < 8, (0x8000000000000000 : BitVec 64).extractLsb' (8 * j) 8 =
    if 8 * 20 + j < 34 then (0 : Byte) else if 8 * 20 + j = 34 then 0x1f else if 8 * 20 + j = 167 then 0x80 else 0 := by decide

theorem seed_ok (hp : (shK w m).pre σ) {K : Nat} (hK : K < nS w) {s : State} (h : SI w m σ (AD w K 0) s)
    (hdx : s.gpr .rdx = 0x8000000000000000) :
    WP isa (.block (seed K)) s fun s' => SI w m σ (AD w (K + 1) 0) s' ∧ s'.gpr .rdx = 0x8000000000000000 := by
  unfold seed
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (fun I s => SI w m σ (AD w K I) s ∧ s.gpr .rdx = 0x8000000000000000) (fun I s hI ⟨h, hdx⟩ => ?_)
    4 (Nat.le_refl _) s ⟨h, hdx⟩) fun s₁ ⟨h₁, hdx₁⟩ => ?_
  · refine wp_movm (a := σ.gpr .rdi + BitVec.ofNat 64 (34 * K + 8 * I)) (by rw [ea_at, h.r11])
      ⟨⟨σ.gpr .rdi, 34 * nS w⟩, by rw [h.e.keep.2.1, hp.1]; simp, in_sd hK (by omega_using [hI])⟩ fun s₁ u₁ => ?_
    refine sq_ok (K := K) (i := I) (D' := AD w K (I + 1)) hp hK (by omega_using [hI])
      (h.regs u₁.mem ⟨fun g hg => u₁.other g fun e => hg (by simp [e]), u₁.rd, u₁.wr⟩) ?_ (fun j hj k hk hd => ?_)
      fun s' h' g => wp_nil ⟨h', by rw [g, u₁.other _ (by decide), hdx]⟩
    · rw [u₁.gpr]
      refine lane_A0 (by omega_using [hI]) fun j hj => ?_
      rw [ifp (by omega_using [hI, hj])]
      exact seed_readW hp h.e hK (n := 8) (by omega_using [hI]) (by decide) hj
    · unfold AD at hd ⊢
      omega_using [hd, hj, hI, hk, hK]
  · have hin : InRegions (s₁.rd ++ s₁.wr) (s₁.gpr .r11 + BitVec.ofNat 64 (34 * K + 32)) 2 := by
      rw [h₁.r11]
      exact ⟨⟨σ.gpr .rdi, 34 * nS w⟩, by rw [h₁.e.keep.2.1, hp.1]; simp, in_sd hK (by decide)⟩
    rw [show ([.movzx16 .rax (at_ .r11 (34 * K + 32)), .alu32 .or .rax (.imm 0x1f0000), .store (at_ .rdi (sOff K 4)) .rax,
      .store (at_ .rdi (sOff K 20)) .rdx] : List Instr) = [.movzx16 .rax (at_ .r11 (34 * K + 32)), .alu32 .or .rax (.imm 0x1f0000)] ++
      [.store (at_ .rdi (sOff K 4)) .rax, .store (at_ .rdi (sOff K 20)) .rdx] from rfl, WP.block_append_iff]
    refine WP.mono (WP.keep [.rax] (Q := fun t => t.mem = s₁.mem ∧ t.gpr .rax = BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
      (s₁.mem.readW (s₁.gpr .r11 + BitVec.ofNat 64 (34 * K + 32)) 16)) ||| 0x1f0000#32))
      (by xrun [State.load16, ea_at, hin]; rfl) (writesOnly_of (by rfl))) fun s₂ ⟨⟨hm, hax⟩, hk₂⟩ => ?_
    refine sq_ok (K := K) (i := 4) (D' := AD w K 5) hp hK (by decide)
      (h₁.regs hm (hk₂.mono (by decide))) ?_ (fun j hj k hk hd => ?_) fun s₃ h₃ g₃ =>
        sq_ok (K := K) (i := 20) (D' := AD w (K + 1) 0) hp hK (by decide) h₃ ?_ (fun j hj k hk hd => ?_)
          fun s₄ h₄ g₄ => wp_nil ⟨h₄, by rw [g₄, g₃, hk₂.gpr (by decide), hdx₁]⟩
    · rw [hax, h₁.r11]
      refine lane_A0 (by decide) fun j hj => ?_
      rw [or_byte _ j hj]
      by_cases h2 : j < 2
      · rw [ifp h2, ifp (by omega_using [h2])]
        exact seed_readW hp h₁.e hK (n := 2) (by decide) (by decide) h2
      · rw [ifn h2, ifn (show ¬ 8 * 4 + j < 34 by omega_using [h2]), ifn (show ¬ 8 * 4 + j = 167 by omega_using [hj])]
        by_cases e : j = 2
        · rw [ifp e, ifp (by omega_using [e])]
        · rw [ifn e, ifn (by omega_using [e])]
    · unfold AD at hd ⊢
      omega_using [hd, hj, hk, hK]
    · rw [g₃, hk₂.gpr (by decide), hdx₁]
      refine lane_A0 (by decide) fun j hj => ?_
      rw [last_val j hj, ifn (show ¬ 8 * 20 + j < 34 by omega_using []), ifn (show ¬ 8 * 20 + j < 34 by omega_using [])]
    · unfold AD at hd ⊢
      omega_using [hd, hj, hk, hK]

theorem absorb_ok (hp : (shK w m).pre σ) {s : State} (h : SI w m σ (fun _ _ => False) s) :
    WP isa (.block (absorb w)) s (SI w m σ fun i k => 4 * (i / 25) + k < nS w) := by
  unfold absorb
  refine wp_vxor fun s₁ u₁ => ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (zero_ok hp (g := 0) (by decide) ((h.regs u₁.mem ⟨fun _ _ => by rw [u₁.gpr], u₁.rd, u₁.wr⟩).mono
    fun _ _ _ _ h => by omega_using [h]) fun k hk => by rw [u₁.val k hk, BitVec.xor_self]; rfl) fun s₂ ⟨h₂, z₂⟩ => ?_
  have hz : WP isa (.block (bif w then zero 1 else [])) s₂ (SI w m σ (AD w 0 0)) := by
    cases w
    · exact WP.block_nil (h₂.mono fun i hi k hk hd => by unfold AD nS at hd; simp only [Bool.cond_false] at hd; omega_using [hd, hk, hi])
    · exact WP.mono (zero_ok hp (g := 1) (by decide) (h₂.mono fun i hi k hk hd => hd) z₂) fun _ h => h.1.mono fun i hi k hk hd => by
        unfold AD nS at hd; simp only [Bool.cond_true] at hd; omega_using [hd, hk, hi]
  refine WP.mono hz fun s₃ h₃ => wp_movi64 fun s₄ u₄ => ?_
  refine WP.mono (wp_range_flatMap (M := isa) (fun K s => SI w m σ (AD w K 0) s ∧ s.gpr .rdx = 0x8000000000000000)
    (fun K s hK h => seed_ok hp hK h.1 h.2) (nS w) (Nat.le_refl _) s₄
    ⟨h₃.regs u₄.mem ⟨fun g hg => u₄.other g fun e => hg (by simp [e]), u₄.rd, u₄.wr⟩, u₄.gpr⟩) fun _ h => h.1.mono fun i hi k hk hd => ?_
  unfold AD
  omega_using [hd, hi, hk]

/-- The padded seeds, with the flags of the comparison of `idle` with 5. -/
theorem seeds_ok (hp : (shK w m).pre σ) : WP isa (.block (args ++ absorb w ++
      ([.mov .r11 (.reg .r10), .alu .cmp .r9 (.imm 5)] : List Instr))) σ
    fun s => ((E w m σ s ∧ ∀ i < 50, ∀ k < 4, (4 * (i / 25) + k < nS w) → s.mem.readW (at' σ (32 * i + 8 * k)) 64 = V σ i k) ∧
      s.gpr .r11 = σ.gpr .r8 ∧ s.gpr .r8 = σ.gpr .rsi ∧ s.gpr .rsi = σ.gpr .rcx ∧ Frame [scrR σ] σ.mem s.mem) ∧ s.zf = some (decide (m = 0)) := by
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (WP.keep [.r11, .r10, .r8, .rdi, .rsi] (Q := fun s => s.mem = σ.mem ∧ s.gpr .r11 = σ.gpr .rdi ∧ s.gpr .r10 = σ.gpr .r8 ∧
      s.gpr .r8 = σ.gpr .rsi ∧ s.gpr .rdi = σ.gpr .rdx ∧ s.gpr .rsi = σ.gpr .rcx)
    (by unfold args; xrun) (writesOnly_of (by rfl)))
    fun s ⟨⟨hm, h11, h10, h8, hdi, hsi⟩, hk⟩ => ?_
  refine WP.mono (absorb_ok hp ⟨⟨hk.mono (by decide), by rw [hm]; exact Frame.refl _ _, hdi, hk.gpr (by decide)⟩,
    by rw [hm]; exact Frame.refl _ _, h11, h8, h10, hsi, fun _ _ _ _ h => h.elim⟩) fun s₂ h₂ => wp_mov fun s₃ u₃ => WP.cons rfl (wp_nil ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩)
  · exact h₂.e.keep' (rs := [.r11]) ⟨fun g hg => u₃.other g (by simpa using hg), u₃.rd, u₃.wr⟩ (by decide) (by decide) (by decide) u₃.mem
  · intro i hi k hk' h'
    rw [show Mem.readW (arithFlags s₃ _ _ _).mem _ 64 = s₃.mem.readW (at' σ (32 * i + 8 * k)) 64 from rfl, u₃.mem]
    exact h₂.row i hi k hk' h'
  · exact u₃.gpr.trans h₂.r10
  · exact (u₃.other _ (by decide)).trans h₂.r8
  · exact (u₃.other _ (by decide)).trans h₂.rsi
  · rw [show (arithFlags s₃ _ _ _).mem = s₃.mem from rfl, u₃.mem]; exact h₂.fr
  · have hz : ∀ m ≤ 5, (BitVec.ofNat 64 (5 - m) - (5 : BitVec 32).signExtend 64 == 0) = decide (m = 0) := by decide
    rw [← hz m hp.2.2.2.2.2.2.2.2.1, ← hp.2.2.2.2.2.2.2.1, ← h₂.e.r9, ← u₃.other .r9 (by decide)]
    rfl

/-! ## The states -/

/-- The first state after `n` permutations. -/
def Z (σ : State) (m : Nat) : Nat → Spec.Sha3.State
  | 0 => if m = 0 then A0 (B σ 0) else stateAt σ.mem (σ.gpr .rcx)
  | n + 1 => keccakF (if n < m then xorBytes (Z σ m n) (Spec.Sha3.block 136 (bytesAt σ.mem (σ.gpr .r8) (136 * m)) n) else Z σ m n)

/-- State `k` after `n` permutations. -/
def S (σ : State) (m n k : Nat) : Spec.Sha3.State := if k = 0 then Z σ m n else iterF n (A0 (B σ k))

/-- State `k` before the next permutation. -/
def Y (σ : State) (m n k : Nat) : Spec.Sha3.State :=
  if k = 0 ∧ n < m then xorBytes (Z σ m n) (Spec.Sha3.block 136 (bytesAt σ.mem (σ.gpr .r8) (136 * m)) n) else S σ m n k

theorem Y_perm (σ : State) (m n k : Nat) : keccakF (Y σ m n k) = S σ m (n + 1) k := by
  unfold Y S
  by_cases h : k = 0
  · rw [ifp h, Z]
    by_cases h' : n < m
    · rw [ifp ⟨h, h'⟩, ifp h', ifp h]
    · rw [ifn (fun x => h' x.2), ifp h, ifn h']
  · rw [ifn (fun x => h x.1), ifn h, ifn h, iterF_succ]

theorem Z_zero (n : Nat) : Z σ 0 n = iterF n (A0 (B σ 0)) := by
  induction n with
  | zero => exact ifp rfl _ _
  | succ n ih => rw [Z, ifn (Nat.not_lt_zero _), ih, iterF_succ]

/-- The states whose output is written. -/
theorem S_seed {n k : Nat} (h : k ≠ 0 ∨ m = 0) : S σ m n k = iterF n (A0 (B σ k)) := by
  unfold S
  by_cases h0 : k = 0
  · rw [ifp h0, h.resolve_left (not_not_intro h0), Z_zero, h0]
  · rw [ifn h0]

theorem Z_abs (h0 : m ≠ 0) : Z σ m m = absK m σ := by
  have : ∀ n ≤ m, Z σ m n = (List.range n).foldl (fun S i => keccakF (xorBytes S (Spec.Sha3.block 136 (bytesAt σ.mem (σ.gpr .r8) (136 * m)) i)))
      (stateAt σ.mem (σ.gpr .rcx)) := by
    intro n
    induction n with
    | zero => intro _; rw [Z, ifn h0, List.range_zero, List.foldl_nil]
    | succ n ih =>
      intro hn
      rw [Z, ifp (by omega_using [hn]), ih (by omega_using [hn]), List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [this m (Nat.le_refl _), absK]

/-- The lanes of the states `S`. -/
abbrev lns (S : Nat → Spec.Sha3.State) (k i : Nat) : BitVec 64 := (S k)[i]!

/-- Byte `p` of the output of seed `k`. -/
abbrev oB (σ : State) (k p : Nat) : Addr := σ.gpr .rsi + BitVec.ofNat 64 (840 * k + p)

/-- With the lanes `F` of the states, the bytes `D` of the outputs and the lanes `L` of the sponge's state written. -/
structure SQ (w : Bool) (m : Nat) (σ : State) (F : Nat → Nat → BitVec 64) (D : Nat → Nat → Prop) (L : Nat → Prop) (s : State) : Prop where
  e : E w m σ s
  lanes : ∀ k < nS w, ∀ i < 25, s.mem.readW (at' σ (sOff k i)) 64 = F k i
  out : ∀ k < nS w, k ≠ 0 ∨ m = 0 → ∀ p < 840, D k p → s.mem (oB σ k p) = xofByte (B σ k) p
  st : m ≠ 0 → ∀ i < 25, L i → s.mem.readW (σ.gpr .rcx + BitVec.ofNat 64 (8 * i)) 64 = (Z σ m m)[i]!

variable {F F' : Nat → Nat → BitVec 64} {D D' : Nat → Nat → Prop} {L L' : Nat → Prop}

theorem SQ.mono {s : State} (h : SQ w m σ F D L s) (hF : ∀ k < nS w, ∀ i < 25, F k i = F' k i)
    (hd : ∀ k < nS w, ∀ p < 840, D' k p → D k p) (hL : ∀ i < 25, L' i → L i) : SQ w m σ F' D' L' s :=
  ⟨h.e, fun k hk i hi => (h.lanes k hk i hi).trans (hF k hk i hi), fun k hk h0 p hp h' => h.out k hk h0 p hp (hd k hk p hp h'),
    fun h0 i hi h' => h.st h0 i hi (hL i hi h')⟩

theorem SQ.regs {s s' : State} (h : SQ w m σ F D L s) (hm : s'.mem = s.mem) {rs : List Reg} (hk : Keep rs s s')
    (hrs : ∀ r ∈ rs, r ∈ [Reg.rax, .rcx, .rdx, .rsi, .r8, .r10, .r11]) : SQ w m σ F D L s' :=
  ⟨h.e.keep' (hk.mono hrs) (by decide) (by decide) (by decide) hm, by rw [hm]; exact h.lanes,
    by rw [hm]; exact h.out, by rw [hm]; exact h.st⟩

theorem out_scr (hp : (shK w m).pre σ) {a n b k : Nat} (h : a + n ≤ 840 * nS w) (h' : b + k ≤ 2368) :
    Region.Disjoint ⟨σ.gpr .rsi + BitVec.ofNat 64 a, n⟩ ⟨at' σ b, k⟩ :=
  (hp.2.2.2.2.1.sub_left (Offset.sub_base _ h)).sub_right (Offset.sub_base _ h')

theorem scr_st (hp : (shK w m).pre σ) (h0 : m ≠ 0) {b k i : Nat} (h' : b + k ≤ 2368) (hi : i < 25) :
    Region.Disjoint ⟨at' σ b, k⟩ ⟨σ.gpr .rcx + BitVec.ofNat 64 (8 * i), 8⟩ :=
  (((hp.2.2.2.2.2.2.2.2.2 h0).1 (scrR σ) (by simp)).sub_left (Offset.sub_base _ h')).sub_right (Offset.sub_base _ (by omega_using [hi]))

/-- After writes to the states. -/
theorem SQ.scr (hp : (shK w m).pre σ) {s s' : State} (h : SQ w m σ F D L s) {rs : List Reg} (hk : Keep rs s s')
    (hrs : ∀ r ∈ rs, r ∈ [Reg.rax, .rcx, .rdx, .rsi, .r8, .r10, .r11]) {ws : List (Nat × Nat)}
    (hf : Frame (ws.map fun x => ⟨at' σ x.1, x.2⟩) s.mem s'.mem) (hws : ∀ x ∈ ws, x.1 + x.2 ≤ 1600)
    (hl : ∀ k < nS w, ∀ i < 25, s'.mem.readW (at' σ (sOff k i)) 64 = F' k i) : SQ w m σ F' D L s' := by
  refine ⟨h.e.step (hk.mono hrs) (by decide) (by decide) (by decide) hf fun r hr => ?_, hl,
    fun k hk' h0 p hp' hd => ?_, fun h0 i hi hL => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    have := hws x hx
    exact .inr (Offset.sub_base _ (by omega_using [this]))
  · have := hf.bytes (R := ⟨oB σ k p, 1⟩) (fun r hr => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      have := hws x hx
      exact out_scr hp (by omega_using [hk', hp']) (by omega_using [this])) (show 1 ≤ 2 ^ 64 by decide) (i := 0) (show 0 < 1 by decide)
    rw [BitVec.add_zero] at this
    rw [this]
    exact h.out k hk' h0 p hp' hd
  · rw [hf.readW (Region.contains_self _ _) (fun r hr => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      have := hws x hx
      exact (scr_st hp h0 (by omega_using [this]) hi).symm) (by decide)]
    exact h.st h0 i hi hL

/-! ## The sponge's state and blocks -/

theorem st_rd (hp : (shK w m).pre σ) (h0 : m ≠ 0) {s : State} (hw : s.wr = σ.wr) {I : Nat} (hI : I < 25) :
    InRegions s.wr (σ.gpr .rcx + BitVec.ofNat 64 (8 * I)) 8 :=
  ⟨stR σ, by rw [hw, hp.2.1, mem_ahW h0]; simp, Offset.contains_base _ (by omega_using [hI]) (by omega_using [hI])⟩

/-- The states with the first `I` lanes of state 0 those of `A`. -/
def LF (F : Nat → Nat → BitVec 64) (A : Spec.Sha3.State) (I k i : Nat) : BitVec 64 := if k = 0 ∧ i < I then A[i]! else F k i

theorem load_step (hp : (shK w m).pre σ) (h0 : m ≠ 0) {I : Nat} (hI : I < 25) {s₀ s : State} (h₀ : ∀ i < 25,
      s₀.mem.readW (σ.gpr .rcx + BitVec.ofNat 64 (8 * i)) 64 = (stateAt σ.mem (σ.gpr .rcx))[i]!)
    (h : (SQ w m σ (LF F (stateAt σ.mem (σ.gpr .rcx)) I) D L s ∧ Frame [scrR σ] s₀.mem s.mem) ∧ s.gpr .rsi = σ.gpr .rcx ∧ Keep [.rax] s₀ s) :
    WP isa (.block [.mov .rax (.mem (at_ .rsi (8 * I))), .store (at_ .rdi (sOff 0 I)) .rax]) s
      fun s' => (SQ w m σ (LF F (stateAt σ.mem (σ.gpr .rcx)) (I + 1)) D L s' ∧ Frame [scrR σ] s₀.mem s'.mem) ∧ s'.gpr .rsi = σ.gpr .rcx ∧ Keep [.rax] s₀ s' := by
  obtain ⟨⟨h, hfr⟩, hsi, hk₀⟩ := h
  have h8 := nS_le w
  have hw := h.e.keep.2.2
  refine wp_movm (a := σ.gpr .rcx + BitVec.ofNat 64 (8 * I)) (by rw [ea_at, hsi])
    ((st_rd hp h0 hw hI).imp fun _ h => ⟨List.mem_append_right _ h.1, h.2⟩) fun s₁ u₁ => ?_
  refine wp_store (a := at' σ (sOff 0 I)) (by rw [ea_at, u₁.other _ (by decide), h.e.rdi])
    (by rw [u₁.wr]; exact in_scr hp hw (by unfold sOff; omega_using [hI])) fun s₂ g₂ m₂ r₂ w₂ => wp_nil ?_
  have hk : Keep [.rax] s s₂ := ⟨fun g hg => by rw [g₂, u₁.other g fun e => hg (by simp [e])], r₂.trans u₁.rd, w₂.trans u₁.wr⟩
  have hv : s₁.gpr .rax = (stateAt σ.mem (σ.gpr .rcx))[I]! := by
    rw [u₁.gpr, hfr.readW (Region.contains_self _ _) (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact (((hp.2.2.2.2.2.2.2.2.2 h0).1 (scrR σ) (by simp)).sub_right (Offset.sub_base _ (by omega_using [hI]))).symm) (by decide), h₀ I hI]
  have hm : s₂.mem = s.mem.writeW (at' σ (sOff 0 I)) ((stateAt σ.mem (σ.gpr .rcx))[I]! : BitVec 64) := by rw [m₂, u₁.mem, hv]
  have hf : Frame (([(sOff 0 I, 8)] : List (Nat × Nat)).map fun x => ⟨at' σ x.1, x.2⟩) s.mem s₂.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  refine ⟨⟨h.scr hp hk (by decide) hf (by simp [sOff]; omega_using [hI]) fun k hk' i hi => ?_, hfr.trans (hf.sub fun r hr => ⟨scrR σ, by simp, by
    rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (by unfold sOff; omega_using [hI])⟩)⟩, (hk.gpr (by decide)).trans hsi, (hk₀.trans hk).mono (by simp)⟩
  unfold LF
  by_cases e : k = 0 ∧ i = I
  · obtain ⟨rfl, rfl⟩ := e
    rw [hm, Mem.readW_writeW_self64, ifp ⟨rfl, Nat.lt_succ_self _⟩]
  · rw [hf.readW (Region.contains_self _ _) (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact Offset.disjoint _ (by unfold sOff; omega_using [e, hI, hi, hk', h8]) (by unfold sOff; omega_using [hi, hk', h8]) (by unfold sOff; omega_using [hI])) (by decide),
      h.lanes k hk' i hi, LF]
    by_cases e1 : k = 0 ∧ i < I
    · rw [ifp e1, ifp ⟨e1.1, Nat.lt_succ_of_lt e1.2⟩]
    · rw [ifn e1, ifn (show ¬ (k = 0 ∧ i < I + 1) by omega_using [e, e1])]

theorem stateAt_lane (M : Mem) (p : Addr) {i : Nat} (hi : i < 25) : (stateAt M p)[i]! = M.readW (p + BitVec.ofNat 64 (8 * i)) 64 := by
  rw [getElem!_eq _ hi, stateAt, Vector.getElem_ofFn]

/-- The sponge's state before `load`. -/
theorem st_old (hp : (shK w m).pre σ) (h0 : m ≠ 0) {s : State} (hf : Frame [scrR σ] σ.mem s.mem) {i : Nat} (hi : i < 25) :
    s.mem.readW (σ.gpr .rcx + BitVec.ofNat 64 (8 * i)) 64 = (stateAt σ.mem (σ.gpr .rcx))[i]! := by
  rw [stateAt_lane _ _ hi, hf.readW (Region.contains_self _ _) (fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact (((hp.2.2.2.2.2.2.2.2.2 h0).1 (scrR σ) (by simp)).sub_right (Offset.sub_base _ (by omega_using [hi]))).symm) (by decide)]

theorem load_ok (hp : (shK w m).pre σ) (h0 : m ≠ 0) {s : State} (h : SQ w m σ F D L s) (hs : ∀ i < 25,
      s.mem.readW (σ.gpr .rcx + BitVec.ofNat 64 (8 * i)) 64 = (stateAt σ.mem (σ.gpr .rcx))[i]!) (hsi : s.gpr .rsi = σ.gpr .rcx) :
    WP isa (.block load) s fun s' => SQ w m σ (LF F (stateAt σ.mem (σ.gpr .rcx)) 25) D L s' ∧ Keep [.rax] s s' :=
  WP.mono (wp_range_flatMap (M := isa) (fun I s' => (SQ w m σ (LF F (stateAt σ.mem (σ.gpr .rcx)) I) D L s' ∧ Frame [scrR σ] s.mem s'.mem) ∧
      s'.gpr .rsi = σ.gpr .rcx ∧ Keep [.rax] s s') (fun _ _ hI h => load_step hp h0 hI hs h) 25 (Nat.le_refl _) s
    ⟨⟨h.mono (fun _ _ _ _ => (ifn (fun h => Nat.not_lt_zero _ h.2) _ _).symm) (fun _ _ _ _ h => h) fun _ _ h => h, Frame.refl _ _⟩, hsi, Keep.refl _ _⟩)
    fun _ h => ⟨h.1.1, h.2.2⟩

theorem save_step (hp : (shK w m).pre σ) (h0 : m ≠ 0) (hF : ∀ i < 25, F 0 i = (Z σ m m)[i]!) {I : Nat} (hI : I < 25) {s₀ s : State}
    (h : SQ w m σ F D (· < I) s ∧ s.gpr .rsi = σ.gpr .rcx ∧ Keep [.rax] s₀ s) :
    WP isa (.block [.mov .rax (.mem (at_ .rdi (sOff 0 I))), .store (at_ .rsi (8 * I)) .rax]) s
      fun s' => SQ w m σ F D (· < I + 1) s' ∧ s'.gpr .rsi = σ.gpr .rcx ∧ Keep [.rax] s₀ s' := by
  obtain ⟨h, hsi, hk₀⟩ := h
  have h8 := nS_le w
  have hw := h.e.keep.2.2
  have hn : 0 < nS w := by cases w <;> decide
  have hst := (hp.2.2.2.2.2.2.2.2.2 h0).1
  refine wp_movm (a := at' σ (sOff 0 I)) (by rw [ea_at, h.e.rdi]) (in_scr' hp hw (by unfold sOff; omega_using [hI])) fun s₁ u₁ => ?_
  refine wp_store (a := σ.gpr .rcx + BitVec.ofNat 64 (8 * I)) (by rw [ea_at, u₁.other _ (by decide), hsi])
    (by rw [u₁.wr]; exact st_rd hp h0 hw hI) fun s₂ g₂ m₂ r₂ w₂ => wp_nil ?_
  have hk : Keep [.rax] s s₂ := ⟨fun g hg => by rw [g₂, u₁.other g fun e => hg (by simp [e])], r₂.trans u₁.rd, w₂.trans u₁.wr⟩
  have hm : s₂.mem = s.mem.writeW (σ.gpr .rcx + BitVec.ofNat 64 (8 * I)) ((Z σ m m)[I]! : BitVec 64) := by
    rw [m₂, u₁.mem, u₁.gpr, h.lanes 0 hn I hI, hF I hI]
  have hf : Frame [⟨σ.gpr .rcx + BitVec.ofNat 64 (8 * I), 8⟩] s.mem s₂.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have far : ∀ {a}, a + 8 ≤ 2368 → s₂.mem.readW (at' σ a) 64 = s.mem.readW (at' σ a) 64 := fun ha =>
    hf.readW (Region.contains_self _ _) (fun r hr => by rw [List.mem_singleton.mp hr]; exact scr_st hp h0 ha hI) (by decide)
  refine ⟨⟨h.e.stepW hk (by decide) (by decide) (by decide) hf (fun r hr => ⟨stR σ, by rw [wrs, mem_ahW h0]; simp, by
      rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (by omega_using [hI])⟩), fun k hk' i hi => ?_,
    fun k hk' h1 p hp' hd => ?_, fun _ i hi hL => ?_⟩, (hk.gpr (by decide)).trans hsi, (hk₀.trans hk).mono (by simp)⟩
  · rw [far (by unfold sOff; omega_using [hk', hi, h8])]; exact h.lanes k hk' i hi
  · have := hf.bytes (R := ⟨oB σ k p, 1⟩) (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact ((hst (outR σ w) (by simp)).sub_left (Offset.sub_base _ (by omega_using [hk', hp']))).sub_right (Offset.sub_base _ (by omega_using [hI])))
      (show 1 ≤ 2 ^ 64 by decide) (i := 0) (show 0 < 1 by decide)
    rw [BitVec.add_zero] at this
    rw [this]
    exact h.out k hk' h1 p hp' hd
  · by_cases e : i = I
    · rw [e, hm, Mem.readW_writeW_self64]
    · rw [hf.readW (Region.contains_self _ _) (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (by omega_using [e]) (by omega_using [hi, hI]) (by omega_using [hI])) (by decide)]
      exact h.st h0 i hi (by omega_using [hL, e])

theorem save_ok (hp : (shK w m).pre σ) (h0 : m ≠ 0) (hF : ∀ i < 25, F 0 i = (Z σ m m)[i]!) {s : State} (h : SQ w m σ F D L s)
    (hsi : s.gpr .rsi = σ.gpr .rcx) : WP isa (.block save) s fun s' => SQ w m σ F D (fun _ => True) s' ∧ Keep [.rax] s s' :=
  WP.mono (wp_range_flatMap (M := isa) (fun I s' => SQ w m σ F D (· < I) s' ∧ s'.gpr .rsi = σ.gpr .rcx ∧ Keep [.rax] s s')
    (fun _ _ hI h => save_step hp h0 hF hI h) 25 (Nat.le_refl _) s
    ⟨h.mono (fun _ _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ h => absurd h (Nat.not_lt_zero _)), hsi, Keep.refl _ _⟩)
    fun _ h => ⟨h.1.mono (fun _ _ _ _ => rfl) (fun _ _ _ _ h => h) fun _ hi _ => hi, h.2.2⟩

theorem wp_vmovqLd {s : State} {is : List Instr} {Q : State → Prop} {d : XReg} {m : MemOp} {a : Addr} (ha : s.ea m = a)
    (hin : InRegions (s.rd ++ s.wr) a 8)
    (k : ∀ s', VUpd s s' d (fun i => if i = 0 then s.mem.readW a 64 else 0) → WP isa (.block is) s' Q) :
    WP isa (.block (.vmovqLoad d m :: is)) s Q := by
  refine VG.Proof.Sha3.X86_64.WP.cons (s' := s.setV .l128 d ((0 : BitVec 64) ++ s.mem.readW a 64) 0)
    (by simp only [reduceExec, ha, State.load64, hin, ite_true, Option.map_some])
    (k _ ⟨fun i hi => ?_, fun r hr i _ => ?_, by simp, by simp, by simp, by simp, rfl⟩)
  · simp only [q4, State.lane_setV128, ite_true]
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp only [VG.Proof.Sha3.X86_64.X4.qword_app0, VG.Proof.Sha3.X86_64.X4.qword_app1, Nat.reduceDiv, Nat.reduceMod, ite_true, ite_false,
        show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 0 by decide] <;> simp [qword]
  · simp only [q4, State.lane_setV128, ite_eq_right hr]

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

theorem in_data (hm : m ≤ 5) {a n : Nat} (h : a + n ≤ 136 * m) :
    (⟨σ.gpr .r8, 136 * m⟩ : Region).Contains (σ.gpr .r8 + BitVec.ofNat 64 a) n :=
  Offset.contains_base _ h (by omega_using [h, hm])

theorem xor_step (hp : (shK w m).pre σ) {A : Spec.Sha3.State} {n I : Nat} (hn : n < m) (hI : I < 17) {s₀ s : State}
    (hA : ∀ i < 25, F 0 i = A[i]!) (h11 : s₀.gpr .r11 = σ.gpr .r8 + BitVec.ofNat 64 (136 * n))
    (h : SQ w m σ (LF F (xorBytes A (Spec.Sha3.block 136 (bytesAt σ.mem (σ.gpr .r8) (136 * m)) n)) I) D L s ∧ Keep [] s₀ s) :
    WP isa (.block [.vmovqLoad .xmm1 (at_ .r11 (8 * I)), Impl.Sha3.X86_64.X4.vbl .vpxor .xmm1 .xmm1 .rdi I, Impl.Sha3.X86_64.X4.st .rdi I .xmm1]) s
      fun s' => SQ w m σ (LF F (xorBytes A (Spec.Sha3.block 136 (bytesAt σ.mem (σ.gpr .r8) (136 * m)) n)) (I + 1)) D L s' ∧ Keep [] s₀ s' := by
  obtain ⟨h, hk₀⟩ := h
  have h0 : m ≠ 0 := by omega_using [hn]
  have hm5 := hp.2.2.2.2.2.2.2.2.1
  have h8 := nS_le w
  have hS : 4 ≤ nS w := by cases w <;> decide
  have hw := h.e.keep.2.2
  have hdt := hp.2.2.2.2.2.2.2.2.2 h0
  have hin := in_data (σ := σ) hm5 (show 136 * n + 8 * I + 8 ≤ 136 * m by omega_using [hn, hI])
  refine wp_vmovqLd (a := σ.gpr .r8 + BitVec.ofNat 64 (136 * n + 8 * I)) (by rw [ea_at, hk₀.gpr (by decide), h11, Offset.add_add])
    ⟨⟨σ.gpr .r8, 136 * m⟩, by rw [h.e.keep.2.1, hp.1, mem_ahR h0]; simp, hin⟩ fun s₁ u₁ => ?_
  refine wp_vxorLd (p := at' σ (32 * I)) (by rw [ea_at, u₁.gpr, h.e.rdi]) (by rw [u₁.rd, u₁.wr]; exact in_scr' hp hw (by omega_using [hI])) fun s₂ u₂ => ?_
  refine wp_vst (a := at' σ (32 * I)) (by rw [ea_at, u₂.gpr, u₁.gpr, h.e.rdi])
    (by rw [u₂.wr, u₁.wr]; exact in_scr hp hw (by omega_using [hI])) fun s₃ g₃ _ m₃ r₃ w₃ => wp_nil ?_
  have g : s₃.gpr = s.gpr := by rw [g₃, u₂.gpr, u₁.gpr]
  have hm : s₃.mem = s.mem.writeW (at' σ (32 * I)) (s₂.ymm .xmm1) := by rw [m₃, u₂.mem, u₁.mem]
  have hk : Keep [] s s₃ := ⟨fun _ _ => by rw [g], by rw [r₃, u₂.rd, u₁.rd], by rw [w₃, u₂.wr, u₁.wr]⟩
  have hf : Frame (([(32 * I, 32)] : List (Nat × Nat)).map fun x => ⟨at' σ x.1, x.2⟩) s.mem s₃.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  refine ⟨h.scr hp hk (by decide) hf (by simp; omega_using [hI]) fun k hk' i hi => ?_, (hk₀.trans hk).mono (by simp)⟩
  by_cases e : k < 4 ∧ i = I
  · obtain ⟨e1, rfl⟩ := e
    have old := h.lanes k hk' i hi
    rw [show sOff k i = 32 * i + 8 * k by unfold sOff; omega_using [e1]] at old ⊢
    rw [at', ← Offset.add_add, hm, readW_write256 _ _ _ e1, q4_ymm _ _ e1, u₂.val k e1, u₁.val k e1, u₁.mem, at'_add, old]
    unfold LF
    by_cases h1 : k = 0
    · rw [ifp h1, ifn (show ¬ (k = 0 ∧ i < i) by omega_using []), ifp (show k = 0 ∧ i < i + 1 from ⟨h1, Nat.lt_succ_self _⟩),
        xorB_lane _ _ _ (by omega_using [hn]) hi, ifp hI, h1, hA i hi, BitVec.xor_comm,
        h.e.frame.readW hin (wrs_all hdt.2.1 hdt.2.2 fun _ => hdt.1 _ (by simp)) (by decide)]
    · rw [ifn h1, ifn (show ¬ (k = 0 ∧ i < i) by omega_using []), ifn (show ¬ (k = 0 ∧ i < i + 1) by omega_using [h1])]; exact BitVec.zero_xor
  · rw [hf.readW (Region.contains_self _ _) (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact Offset.disjoint _ (by unfold sOff; omega_using [hk', hi, hI, e, h8]) (by unfold sOff; omega_using [hk', hi, h8]) (by omega_using [hI])) (by decide),
      h.lanes k hk' i hi]
    unfold LF
    by_cases e1 : k = 0 ∧ i < I
    · rw [ifp e1, ifp ⟨e1.1, Nat.lt_succ_of_lt e1.2⟩]
    · rw [ifn e1, ifn (show ¬ (k = 0 ∧ i < I + 1) by omega_using [e, e1])]

theorem xor_ok (hp : (shK w m).pre σ) {n : Nat} (hn : n < m) {s : State} (h : SQ w m σ (lns (S σ m n)) D L s)
    (h11 : s.gpr .r11 = σ.gpr .r8 + BitVec.ofNat 64 (136 * n)) :
    WP isa (.block xorBlock) s fun s' => SQ w m σ (lns (Y σ m n)) D L s' ∧ Keep [] s s' := by
  refine WP.mono (wp_range_flatMap (M := isa) (fun I s' => SQ w m σ (LF (lns (S σ m n)) (xorBytes (Z σ m n)
      (Spec.Sha3.block 136 (bytesAt σ.mem (σ.gpr .r8) (136 * m)) n)) I) D L s' ∧ Keep [] s s')
    (fun _ _ hI h => xor_step hp hn hI (fun i _ => by rw [lns, S, ifp rfl]) h11 h) 17 (Nat.le_refl _) s
    ⟨h.mono (fun _ _ _ _ => (ifn (fun h => Nat.not_lt_zero _ h.2) _ _).symm) (fun _ _ _ _ h => h) fun _ _ h => h, Keep.refl _ _⟩) fun _ h =>
      ⟨h.1.mono (fun k _ i hi => ?_) (fun _ _ _ _ h => h) fun _ _ h => h, h.2⟩
  unfold LF
  rw [lns, lns, Y]
  by_cases e : k = 0
  · rw [ifp (show k = 0 ∧ n < m from ⟨e, hn⟩)]
    by_cases h17 : i < 17
    · rw [ifp ⟨e, h17⟩]
    · rw [ifn (fun h => h17 h.2), xorB_lane _ _ _ (by omega_using [hn]) hi, ifn h17, S, ifp e]
  · rw [ifn (fun h => e h.1), ifn (fun h => e h.1)]

/-! ## The permutation and the outputs -/

theorem la_lo {i k : Nat} (hk : k < 4) : la (σ.gpr .rdx) i k = at' σ (sOff k i) := by
  rw [show sOff k i = 32 * i + 8 * k by unfold sOff; omega_using [hk]]

theorem la_hi {i k : Nat} (hk : k < 4) : la (at' σ 800) i k = at' σ (sOff (k + 4) i) := by
  rw [la_at', show sOff (k + 4) i = 800 + (32 * i + 8 * k) by unfold sOff; omega_using [hk]]

theorem perm_ok (hp : (shK false m).pre σ) {S : Nat → Spec.Sha3.State} {s : State} (h : SQ false m σ (lns S) D L s) (hsi : s.gpr .rsi = at' σ 800) :
    WP isa (permuteN false fast) s fun s' => SQ false m σ (lns fun k => keccakF (S k)) D L s' ∧ Keep [.rax, .rdx] s s' := by
  have hw := h.e.keep.2.2
  have hpre : Pre4 s (σ.gpr .rdx) (at' σ 800) :=
    ⟨fun i _ => in_scr hp hw (by omega_arith), fun i _ => by rw [at'_add]; exact in_scr hp hw (by omega_arith),
      Offset.base_disjoint _ (by decide) (by decide)⟩
  have hl0 : Lanes4 s.mem (σ.gpr .rdx) fun k => S k := fun i hi k hk => by rw [la_lo hk]; exact h.lanes k hk i hi
  refine WP.mono (WP.keep [.rax, .rdx] (permute4_ok hpre h.e.rdi hsi hl0 fast) (writesOnly_of (by cases fast <;> lit_decide)))
    fun s' ⟨⟨hl, hf, _⟩, hk⟩ => ⟨h.scr hp hk (by decide) (ws := [(0, 800), (800, 800)]) (by simpa [at'] using hf) (by decide)
      fun k hk i hi => ?_, hk⟩
  have hk : k < 4 := hk
  rw [← la_lo hk]
  exact hl i hi k hk

theorem perms_ok (hp : (shK false m).pre σ) {S : Nat → Spec.Sha3.State} {s : State} (h : SQ false m σ (lns S) D L s) :
    WP isa (perms (permuteN false fast)) s fun s' => SQ false m σ (lns fun k => keccakF (S k)) D L s' ∧ Keep [.rax, .rcx, .rdx] s s' := by
  refine WP.seq (WP.mono (WP.keep [.rcx, .rsi] (Q := fun t => t.mem = s.mem ∧ t.gpr .rcx = s.gpr .rsi ∧ t.gpr .rsi = s.gpr .rdi + BitVec.ofNat 64 800)
    (by xrun; rfl) (writesOnly_of (by rfl))) fun s₁ ⟨⟨hm, hcx, hsi⟩, hk⟩ => ?_)
  refine WP.seq (WP.mono (perm_ok hp (h.regs hm hk (by decide)) (by rw [hsi, h.e.rdi])) fun s₂ ⟨h₂, k₂⟩ => ?_)
  refine wp_mov fun s₃ u₃ => wp_nil ⟨h₂.regs u₃.mem (rs := [.rsi]) ⟨fun g hg => u₃.other g (by simpa using hg), u₃.rd, u₃.wr⟩ (by decide),
    fun g hg => ?_, u₃.rd.trans (k₂.2.1.trans hk.2.1), u₃.wr.trans (k₂.2.2.trans hk.2.2)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
  by_cases e : g = .rsi
  · rw [e, u₃.gpr, k₂.gpr (by decide), hcx]
  · rw [u₃.other g e, k₂.gpr (by simp [hg]), hk.gpr (by simp [hg, e])]

/-- The outputs' block `n`. -/
theorem ext_ok (hp : (shK false m).pre σ) {n : Nat} (hn : n < 5) {s : State}
    (h : SQ false m σ (lns (S σ m (n + 1))) (fun _ p => p < 168 * n) L s) (h8 : s.gpr .r8 = σ.gpr .rsi + BitVec.ofNat 64 (168 * n)) :
    WP isa (.block extract) s fun s' => SQ false m σ (lns (S σ m (n + 1))) (fun _ p => p < 168 * (n + 1)) L s' ∧ Keep [.rax] s s' := by
  have hw := h.e.keep.2.2
  have hS : nS false = 4 := rfl
  have hR : ∀ r ∈ unzipR (σ.gpr .rsi) (168 * n) 840 (4 * 5 + 1), ∃ k < 4, r = ⟨σ.gpr .rsi + BitVec.ofNat 64 (168 * n + 840 * k), 168⟩ :=
    fun r hr => by
      simp only [unzipR, List.mem_map, List.mem_range] at hr
      obtain ⟨k, hk, rfl⟩ := hr
      exact ⟨k, hk, rfl⟩
  have pre : UnzPre s (σ.gpr .rdx) (σ.gpr .rsi) 0 (168 * n) 840 (4 * 5 + 1) fun k i => (S σ m (n + 1) k)[i]! := by
    refine ⟨fun i hi k hk => ?_, fun i hi => in_scr' hp hw (by omega_using [hi]), fun k hk a m hm => ?_, fun r hr => ?_,
      by decide, by omega_using [hn], by omega_using []⟩
    · rw [show 0 + (32 * i + 8 * k) = sOff k i by unfold sOff; omega_using [hk]]
      exact h.lanes _ hk i (by omega_using [hi])
    · exact ⟨outR σ false, by rw [hw, hp.2.1]; simp, Offset.contains_base _ (by omega_using [hm, hk, hn, hS]) (by omega_using [hm, hk, hn])⟩
    · obtain ⟨k, hk, rfl⟩ := hR r hr
      exact (out_scr hp (by omega_using [hk, hn, hS]) (by decide)).symm
  refine WP.mono (unzip4_ok pre (by decide) (by decide) (fun x => by rw [h.e.rdi]) fun x => by
    rw [h8, Offset.add_add, Nat.zero_add]) fun s' u => ?_
  have hk : Keep [.rax] s s' := ⟨fun r hr => u.gpr r (by simpa using hr), u.rd, u.wr⟩
  have hs : ∀ {a}, a + 8 ≤ 2368 → s'.mem.readW (at' σ a) 64 = s.mem.readW (at' σ a) 64 := fun ha =>
    u.fr.readW (Region.contains_self _ _) (fun r hr => by
      obtain ⟨k, hk, rfl⟩ := hR r hr
      exact (out_scr hp (by omega_using [hk, hn, hS]) ha).symm) (by decide)
  refine ⟨⟨h.e.step hk (by decide) (by decide) (by decide) u.fr (fun r hr => by
      obtain ⟨k, hk, rfl⟩ := hR r hr
      exact .inl (Offset.sub_base _ (by omega_using [hk, hn, hS]))),
    fun k hk i hi => by rw [hs (by unfold sOff; omega_using [hk, hi, hS])]; exact h.lanes k hk i hi, fun k hk h0 p hp' hc => ?_, fun h0 i hi hL => ?_⟩, hk⟩
  · by_cases e : 168 * n ≤ p
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le e
      rw [oB, show 840 * k + (168 * n + q) = 168 * n + (840 * k + q) by omega_using [],
        u.byte hk (by omega_using [hc]) trivial, xofByte_A0 (B_length _) (by omega_using [hc]), S_seed h0]
      rfl
    · rw [oB, u.old (by decide) (by omega_using [hn]) (by omega_using [hk, hp', hS]) fun j hj => by omega_using [e, hj, hp', hn]]
      exact h.out k hk h0 p hp' (Nat.lt_of_not_le e)
  · rw [u.fr.readW (Region.contains_self _ _) (fun r hr => by
      obtain ⟨k, hk, rfl⟩ := hR r hr
      exact ((((hp.2.2.2.2.2.2.2.2.2 h0).1 (outR σ false) (by simp)).sub_left (Offset.sub_base _ (by omega_using [hk, hn, hS]))).sub_right
        (Offset.sub_base _ (by omega_using [hi]))).symm) (by decide)]
    exact h.st h0 i hi hL

/-! ## The loop -/

/-- What the loop keeps. -/
structure IB (w : Bool) (m : Nat) (σ : State) (n : Nat) (s : State) : Prop where
  sq : SQ w m σ (lns (S σ m n)) (fun _ p => p < 168 * n) (fun _ => m ≤ n) s
  rsi : s.gpr .rsi = σ.gpr .rcx
  r8 : s.gpr .r8 = σ.gpr .rsi + BitVec.ofNat 64 (168 * n)
  r11 : s.gpr .r11 = σ.gpr .r8 + BitVec.ofNat 64 (136 * min n m)

theorem cmp_z : ∀ a < 6, ∀ b < 6, (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0) = decide (a = b) := by decide

/-- `cmp r10, r9`, with `a` blocks to go. -/
theorem cmp_ok {is : List Instr} {Q : State → Prop} (hp : (shK w m).pre σ) {a : Nat} (ha : a < 6) {s : State} (h9 : s.gpr .r9 = σ.gpr .r9)
    (h10 : s.gpr .r10 = BitVec.ofNat 64 a)
    (k : ∀ s', s'.gpr = s.gpr → s'.mem = s.mem → s'.rd = s.rd → s'.wr = s.wr → isa.eval .a s' = some (decide (5 - m < a)) →
      isa.eval .e s' = some (decide (a = 5 - m)) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .cmp .r10 (.reg .r9) :: is)) s Q := by
  refine wp_cmp fun s' g hm r w' c z => k s' g hm r w' ?_ ?_
  · rw [h9, h10, hp.2.2.2.2.2.2.2.1] at c z
    rw [cmp_z a ha _ (by omega_using [])] at z
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [ha]), Nat.mod_eq_of_lt (by omega_using [])] at c
    rw [show isa.eval .a s' = s'.cf.bind fun c => s'.zf.map fun z => !c && !z from rfl, c, z]
    refine congrArg some ?_
    dsimp only
    rw [← decide_not, ← decide_not, ← Bool.decide_and]
    exact decide_eq_decide.mpr (by omega_using [])
  · rw [h9, h10, hp.2.2.2.2.2.2.2.1, cmp_z a ha _ (by omega_using [])] at z
    exact z

theorem block_ok (hp : (shK false m).pre σ) {n : Nat} (hn : n < 5) {s : State} (h : IB false m σ n s) (h10 : s.gpr .r10 = BitVec.ofNat 64 (5 - n)) :
    WP isa (block (permuteN false fast)) s fun s' => IB false m σ (n + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 - 1 ∧ s'.zf = some (s.gpr .r10 - 1 == 0) := by
  have hm5 := hp.2.2.2.2.2.2.2.2.1
  refine WP.seq (cmp_ok hp (a := 5 - n) (by omega_using []) h.sq.e.r9 h10 fun s₁ g₁ m₁ r₁ w₁ ea _ => wp_nil ?_)
  have k₁ : Keep [] s s₁ := ⟨fun _ _ => by rw [g₁], r₁, w₁⟩
  have h₁ := h.sq.regs m₁ k₁ (by decide)
  -- The block absorbed.
  have hx : WP isa (.ite .a (.block (xorBlock ++ ([.alu .add .r11 (.imm 136)] : List Instr))) (.block [])) s₁ fun t =>
      SQ false m σ (lns (Y σ m n)) (fun _ p => p < 168 * n) (fun _ => m ≤ n) t ∧ Keep [.r11] s₁ t ∧
        t.gpr .r11 = σ.gpr .r8 + BitVec.ofNat 64 (136 * min (n + 1) m) := by
    refine WP.ite _ ea (fun ht => ?_) fun hf => wp_nil ?_
    · have hnm : n < m := by have := of_decide_eq_true ht; omega_using [this]
      have h11 : s₁.gpr .r11 = σ.gpr .r8 + BitVec.ofNat 64 (136 * n) := by rw [g₁, h.r11, Nat.min_eq_left (Nat.le_of_lt hnm)]
      rw [WP.block_append_iff]
      refine WP.mono (xor_ok hp hnm h₁ h11) fun s₂ ⟨h₂, k₂⟩ => wp_addi fun s₃ u₃ => wp_nil ?_
      have k₃ : Keep [.r11] s₂ s₃ := ⟨fun g hg => u₃.other g (by simpa using hg), u₃.rd, u₃.wr⟩
      refine ⟨h₂.regs u₃.mem k₃ (by decide), (k₂.trans k₃).mono (by simp), ?_⟩
      rw [u₃.gpr, k₂.gpr (by decide), h11, Nat.min_eq_left hnm]
      exact Offset.add_add _ _ _
    · have hnm : m ≤ n := by have := of_decide_eq_false hf; omega_using [this, hn]
      refine ⟨h₁.mono (fun k _ i _ => ?_) (fun _ _ _ _ h => h) fun _ _ h => h, Keep.refl _ _, ?_⟩
      · rw [lns, lns, Y, ifn (fun h => absurd h.2 (Nat.not_lt.mpr hnm))]
      · rw [g₁, h.r11, Nat.min_eq_right hnm, Nat.min_eq_right (Nat.le_succ_of_le hnm)]
  refine WP.seq (WP.mono hx fun s₂ ⟨h₂, k₂, e₂⟩ => ?_)
  refine WP.seq (WP.mono (perms_ok hp h₂) fun s₃ ⟨h₃, k₃⟩ => WP.seq ?_)
  have k13 := (k₁.trans k₂).trans k₃
  rw [WP.block_append_iff]
  refine WP.mono (ext_ok hp hn (h₃.mono (fun k _ i _ => by rw [lns, Y_perm]) (fun _ _ _ _ h => h) fun _ _ h => h)
    (by rw [k13.gpr (by decide), h.r8])) fun s₄ ⟨h₄, k₄⟩ => wp_addi fun s₅ u₅ => wp_subi fun s₆ u₆ _ => ?_
  have k6 : Keep [.r8, .r10] s₄ s₆ := ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [u₆.other r hr.2, u₅.other r hr.1], u₆.rd.trans u₅.rd, u₆.wr.trans u₅.wr⟩
  have h₆ := h₄.regs (u₆.mem.trans u₅.mem) k6 (by decide)
  have k14 := k13.trans k₄
  have t10 : s₆.gpr .r10 = BitVec.ofNat 64 (5 - (n + 1)) := by
    rw [u₆.gpr, u₅.other _ (by decide), k14.gpr (by decide), h10]
    exact (by decide : ∀ n < 5, BitVec.ofNat 64 (5 - n) - (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 (5 - (n + 1))) n hn
  refine cmp_ok hp (a := 5 - (n + 1)) (by omega_using []) h₆.e.r9 t10 fun s₇ g₇ m₇ r₇ w₇ _ ee => wp_nil ?_
  have k7 : Keep [] s₆ s₇ := ⟨fun _ _ => by rw [g₇], r₇, w₇⟩
  have h₇ := h₆.regs m₇ k7 (by decide)
  have k17 := (k14.trans k6).trans k7
  have hsi : s₇.gpr .rsi = σ.gpr .rcx := by rw [k17.gpr (by decide), h.rsi]
  -- The sponge's state, after its last block.
  have hs : WP isa (.ite .e (.block save) (.block [])) s₇ fun t =>
      SQ false m σ (lns (S σ m (n + 1))) (fun _ p => p < 168 * (n + 1)) (fun _ => m ≤ n + 1) t ∧ Keep [.rax] s₇ t := by
    refine WP.ite _ ee (fun ht => ?_) fun hf => wp_nil ⟨h₇.mono (fun _ _ _ _ => rfl) (fun _ _ _ _ h => h) fun _ _ h => ?_, Keep.refl _ _⟩
    · have hnm : n + 1 = m := by have := of_decide_eq_true ht; omega_using [this, hn, hm5]
      refine WP.mono (save_ok hp (by omega_using [hnm]) (fun i _ => by rw [lns, S, ifp rfl, hnm]) h₇ hsi) fun _ h =>
        ⟨h.1.mono (fun _ _ _ _ => rfl) (fun _ _ _ _ h => h) fun _ _ _ => trivial, h.2⟩
    · have := of_decide_eq_false hf
      omega_using [this, h]
  refine WP.seq (WP.mono hs fun s₈ ⟨h₈, k₈⟩ => wp_test fun s₉ g₉ m₉ r₉ w₉ z₉ => wp_nil ?_)
  have k19 := k17.trans k₈
  have k9 : Keep [] s₈ s₉ := ⟨fun _ _ => by rw [g₉], r₉, w₉⟩
  have e10 : s₈.gpr .r10 = s.gpr .r10 - 1 := by
    rw [k₈.gpr (by decide), g₇, t10, h10]
    exact (by decide : ∀ n < 5, BitVec.ofNat 64 (5 - (n + 1)) = BitVec.ofNat 64 (5 - n) - 1) n hn
  refine ⟨⟨h₈.regs m₉ k9 (by decide), by rw [g₉, k₈.gpr (by decide), hsi], ?_, ?_⟩, by rw [g₉, e10], by rw [z₉, e10, BitVec.and_self]⟩
  · rw [g₉, k₈.gpr (by decide), g₇, u₆.other _ (by decide), u₅.gpr, k14.gpr (by decide), h.r8]
    exact Offset.add_add _ _ _
  · rw [g₉, k₈.gpr (by decide), g₇, u₆.other _ (by decide), u₅.other _ (by decide), k₄.gpr (by decide), k₃.gpr (by decide), e₂]

theorem vz_ok (s : State) : WP isa (.block [.vop .vzeroupper]) s fun s' => s'.mem = s.mem ∧ Keep [] s s' :=
  WP.cons rfl (wp_nil ⟨rfl, fun _ _ => rfl, rfl, rfl⟩)

/-- The states before the first permutation. -/
theorem setup_ok (hp : (shK w m).pre σ) : WP isa (setup w) σ fun s => IB w m σ 0 s ∧ s.gpr .r10 = BitVec.ofNat 64 5 := by
  have h8 := nS_le w
  refine WP.seq (WP.mono (seeds_ok hp) fun s ⟨⟨⟨he, hr⟩, h11, hr8, hsi, hfr⟩, hz⟩ => ?_)
  have h₀ : SQ w m σ (lns fun k => A0 (B σ k)) (fun _ _ => False) (fun _ => m ≤ 0) s := by
    refine ⟨he, fun k hk i hi => ?_, fun _ _ _ _ _ h => h.elim, fun h0 _ _ h => absurd (Nat.le_zero.mp h) h0⟩
    · have e := hr (25 * (k / 4) + i) (by omega_using [hk, hi, h8]) (k % 4) (by omega_using []) (by omega_using [hk, hi])
      rw [show 32 * (25 * (k / 4) + i) + 8 * (k % 4) = sOff k i by unfold sOff; omega_using [], V,
        show 4 * ((25 * (k / 4) + i) / 25) + k % 4 = k by omega_using [hi], show (25 * (k / 4) + i) % 25 = i by omega_using [hi]] at e
      exact e
  have hl : WP isa (.ite .ne (.block load) (.block [])) s fun t => SQ w m σ (lns (S σ m 0)) (fun _ _ => False) (fun _ => m ≤ 0) t ∧ Keep [.rax] s t := by
    refine WP.ite (!decide (m = 0)) (by rw [show isa.eval .ne s = s.zf.map (!·) from rfl, hz]; rfl) (fun ht => ?_) fun hf => wp_nil ⟨?_, Keep.refl _ _⟩
    · have h0 : m ≠ 0 := by simpa using ht
      refine WP.mono (load_ok hp h0 h₀ (fun i hi => st_old hp h0 hfr hi) hsi) fun _ h => ⟨h.1.mono (fun k _ i hi => ?_) (fun _ _ _ _ h => h) fun _ _ h => h, h.2⟩
      unfold LF
      by_cases e : k = 0
      · rw [ifp ⟨e, hi⟩, lns, S, ifp e, Z, ifn h0]
      · rw [ifn (fun h => e h.1), lns, lns, S, ifn e]; rfl
    · have h0 : m = 0 := by simpa using hf
      exact h₀.mono (fun k _ i _ => by rw [lns, lns, S_seed (.inr h0)]; rfl) (fun _ _ _ _ h => h) fun _ _ h => h
  refine WP.seq (WP.mono hl fun s₁ ⟨h₁, k₁⟩ => wp_mov32i fun s₂ u₂ => wp_nil ⟨⟨?_, ?_, ?_, ?_⟩, u₂.gpr⟩)
  · exact (h₁.regs u₂.mem (rs := [.r10]) ⟨fun g hg => u₂.other g (by simpa using hg), u₂.rd, u₂.wr⟩ (by decide)).mono (fun _ _ _ _ => rfl)
      (fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)) fun _ _ h => h
  · rw [u₂.other _ (by decide), k₁.gpr (by decide), hsi]
  · rw [u₂.other _ (by decide), k₁.gpr (by decide), hr8, Nat.mul_zero, BitVec.add_zero]
  · rw [u₂.other _ (by decide), k₁.gpr (by decide), h11, Nat.zero_min, Nat.mul_zero, BitVec.add_zero]

/-- `shake34` of four seeds: the first 840 bytes of each output and the sponge's state, and it writes only `vol` and its regions. -/
theorem shake34_4 (hp : (shK false m).pre σ) : WP isa (shake34I false fast) σ fun s' =>
    (shK false m).post σ s' ∧ Keep vol σ s' ∧ Frame (wrs false m σ) σ.mem s'.mem := by
  refine WP.seq (WP.mono (setup_ok hp) fun s₀ ⟨h₀, h10⟩ => ?_)
  refine WP.seq (wp_countdown (N := 5) (cnt := .r10) (by decide) (by decide) (IB false m σ) (fun n hn s h hc => block_ok hp hn h hc) (fun s h => ?_)
    (s := s₀) h₀ h10)
  refine WP.mono (vz_ok s) fun s' ⟨hm, hk⟩ => ⟨⟨fun k hk' h0 p hp' => ?_, fun h0 => ?_⟩, (h.sq.e.keep.trans hk).mono (by simp), by rw [hm]; exact h.sq.e.frame⟩
  · rw [hm]; exact h.sq.out k hk' h0 p hp' hp'
  · rw [hm, ← Z_abs h0]
    refine Vector.ext fun i hi => ?_
    rw [← getElem!_eq _ hi, ← getElem!_eq _ hi, stateAt_lane _ _ hi]
    exact h.sq.st h0 i hi hp.2.2.2.2.2.2.2.2.1

/-! ## Eight states, kept in registers -/

theorem lreg_tmp : ∀ i < 25, ∀ r ∈ [XReg.xmm10, .xmm11, .xmm12, .xmm13, .xmm14, .xmm15], lreg i ≠ .lo r := by decide

/-- Scalar code keeps the `zmm` registers. -/
theorem wp_scal {is : List Instr} (h₁ : scalCode (.block is) = true) (h₂ : is.all Instr.keepsH = true) {s : State} {Q : State → Prop}
    (h : WP isa (.block is) s Q) : WP isa (.block is) s fun t => Q t ∧ ∀ r k, qz t r k = qz s r k :=
  WP.mono (WP.hkeep h₂ (WP.zvecKeep h₁ h)) fun t ⟨⟨hq, x, y, z⟩, hh⟩ => ⟨hq, fun r k => congrArg (qword · _) (by
    cases r <;> simp only [State.vz, State.zlane, State.lane, State.zlaneH, x, y, z, hh.ymm, hh.hi])⟩

/-- With the lanes `F` of the states in the registers, the bytes `D` of the outputs and the lanes `L` of the sponge's state written. -/
structure SK (m : Nat) (σ : State) (F : Nat → Nat → BitVec 64) (D : Nat → Nat → Prop) (L : Nat → Prop) (s : State) : Prop where
  e : E true m σ s
  regs : ∀ i < 25, ∀ k < 8, qz s (lreg i) k = F k i
  out : ∀ k < 8, k ≠ 0 ∨ m = 0 → ∀ p < 840, D k p → s.mem (oB σ k p) = xofByte (B σ k) p
  st : m ≠ 0 → ∀ i < 25, L i → s.mem.readW (σ.gpr .rcx + BitVec.ofNat 64 (8 * i)) 64 = (Z σ m m)[i]!

theorem SK.mono {s : State} (h : SK m σ F D L s) (hF : ∀ k < 8, ∀ i < 25, F k i = F' k i)
    (hd : ∀ k < 8, ∀ p < 840, D' k p → D k p) (hL : ∀ i < 25, L' i → L i) : SK m σ F' D' L' s :=
  ⟨h.e, fun i hi k hk => (h.regs i hi k hk).trans (hF k hk i hi), fun k hk h0 p hp h' => h.out k hk h0 p hp (hd k hk p hp h'),
    fun h0 i hi h' => h.st h0 i hi (hL i hi h')⟩

/-- After a change of registers alone. -/
theorem SK.upd {s s' : State} (h : SK m σ F D L s) (hm : s'.mem = s.mem) {rs : List Reg} (hk : Keep rs s s')
    (hrs : ∀ r ∈ rs, r ∈ [Reg.rax, .rcx, .rdx, .rsi, .r8, .r10, .r11]) (hF : ∀ i < 25, ∀ k < 8, qz s' (lreg i) k = F' k i) :
    SK m σ F' D L s' :=
  ⟨h.e.keep' (hk.mono hrs) (by decide) (by decide) (by decide) hm, hF, by rw [hm]; exact h.out, by rw [hm]; exact h.st⟩

theorem SK.scal {s s' : State} (h : SK m σ F D L s) (hm : s'.mem = s.mem) {rs : List Reg} (hk : Keep rs s s')
    (hrs : ∀ r ∈ rs, r ∈ [Reg.rax, .rcx, .rdx, .rsi, .r8, .r10, .r11]) (hz : ∀ r k, qz s' r k = qz s r k) : SK m σ F D L s' :=
  h.upd hm hk hrs fun i hi k hk => (hz _ _).trans (h.regs i hi k hk)

theorem keep_upd {w : Bool} {s s' : State} {d : VReg} {v : Nat → BitVec 64} (u : YUpd w s s' d v) : Keep [] s s' :=
  ⟨fun _ _ => by rw [u.gpr], u.rd, u.wr⟩

/-- The states loaded. -/
theorem loadK_ok (hp : (shK true m).pre σ) {S : Nat → Spec.Sha3.State} {s : State} (h : SQ true m σ (lns S) D L s) :
    WP isa (.block loadK) s fun s' => SK m σ (lns S) D L s' ∧ Keep [.rcx] s s' := by
  have hw := h.e.keep.2.2
  unfold loadK
  rw [WP.block_append_iff]
  refine WP.mono (WP.keep [.rcx, .rsi] (Q := fun t => t.mem = s.mem ∧ t.gpr .rcx = s.gpr .rsi ∧ t.gpr .rsi = s.gpr .rdi + BitVec.ofNat 64 800)
    (by xrun; rfl) (writesOnly_of (by rfl))) fun s₁ ⟨⟨hm, hcx, hsi⟩, hk⟩ => ?_
  have h₁ := h.regs hm hk (by decide)
  have hw₁ := h₁.e.keep.2.2
  have hl0 : Lanes4 s₁.mem (σ.gpr .rdx) fun k => S k := fun i hi k hk => by
    rw [la_lo hk]; exact h₁.lanes k (Nat.lt_trans hk (by decide)) i hi
  have hl1 : Lanes4 s₁.mem (at' σ 800) fun k => S (k + 4) := fun i hi k hk => by
    rw [la_hi hk]; exact h₁.lanes (k + 4) (Nat.add_lt_add_right hk 4) i hi
  rw [WP.block_append_iff]
  refine WP.mono (X4R.load_ok s₁ (σ.gpr .rdx) S h₁.e.rdi (fun i _ => in_scr hp hw₁ (by omega_arith)) hl0) fun s₂ ⟨k₂, r₂⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (X4R.loadH_ok s₂ (at' σ 800) S (by rw [k₂.gpr, hsi, h.e.rdi])
    (fun i _ => by rw [at'_add, k₂.wr]; exact in_scr hp hw₁ (by omega_arith)) r₂ (by rw [k₂.mem]; exact hl1)) fun s₃ ⟨k₃, r₃⟩ => ?_
  have k13 := k₂.trans k₃
  refine WP.mono (wp_scal (by rfl) (by rfl) (WP.keep [.rsi] (Q := fun t => t.mem = s₃.mem ∧ t.gpr .rsi = s₃.gpr .rcx)
    (by xrun) (writesOnly_of (by rfl)))) fun s₄ ⟨⟨⟨hm₄, hs₄⟩, k₄⟩, hz⟩ => ?_
  have hk' : Keep [.rcx] s s₄ := ⟨fun g hg => by
    by_cases e : g = .rsi
    · rw [e, hs₄, k13.gpr, hcx]
    · rw [k₄.gpr (by simp [e]), k13.gpr, hk.gpr (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hg ⊢; exact not_or.mpr ⟨hg, e⟩)],
    k₄.2.1.trans (k13.rd.trans hk.2.1), k₄.2.2.trans (k13.wr.trans hk.2.2)⟩
  have hm' : s₄.mem = s.mem := by rw [hm₄, k13.mem, hm]
  exact ⟨⟨h.e.keep' hk' (by decide) (by decide) (by decide) hm', fun i hi k hk => (hz _ _).trans (r₃ i hi k hk),
    by rw [hm']; exact h.out, by rw [hm']; exact h.st⟩, hk'⟩

/-- `vmovq` of the quadword at `a`. -/
theorem wp_ldK {is : List Instr} {s : State} {Q : State → Prop} {d : XReg} {m : MemOp} {a : Addr} (ha : s.ea m = a)
    (hin : InRegions (s.rd ++ s.wr) a 8)
    (k : ∀ s', YUpd true s s' (.lo d) (fun i => if i = 0 then s.mem.readW a 64 else 0) → WP isa (.block is) s' Q) :
    WP isa (.block (.vmovqLoad d m :: is)) s Q := by
  have e : s.setV .l128 d ((0 : BitVec 64) ++ s.mem.readW a 64) 0 = s.setVz (.lo d) ((0 : BitVec 64) ++ s.mem.readW a 64) 0 0 0 := by
    simp only [State.setV, State.setVz, State.setZ, show (0 : BitVec 128) ++ (0 : BitVec 128) = (0 : BitVec 256) by decide]
  refine WP.cons (s' := s.setV .l128 d ((0 : BitVec 64) ++ s.mem.readW a 64) 0)
    (by simp only [reduceExec, ha, State.load64, hin, ite_true, Option.map_some]) (k _ ?_)
  rw [e]
  refine YUpd.setVz s (.lo d) (fun i => if i = 0 then (0 : BitVec 64) ++ s.mem.readW a 64 else 0) fun i hi => ?_
  by_cases h0 : i / 2 = 0
  · rw [ifp h0]
    rcases (by omega_using [h0] : i = 0 ∨ i = 1) with rfl | rfl
    · exact VG.Proof.Sha3.X86_64.X4.qword_app0 _ _
    · exact VG.Proof.Sha3.X86_64.X4.qword_app1 _ _
  · rw [ifn h0, ifn (show ¬ i = 0 by omega_using [h0])]
    simp [qword]

/-- The lanes `F` with the first `I` quadwords at `a` in state 0. -/
def XK (F : Nat → Nat → BitVec 64) (M : Mem) (a : Addr) (I k i : Nat) : BitVec 64 :=
  if k = 0 ∧ i < I then F k i ^^^ M.readW (a + BitVec.ofNat 64 (8 * i)) 64 else F k i

theorem xorK_step {F : Nat → Nat → BitVec 64} {a : Addr} {I : Nat} (hI : I < 17) {s₀ s : State} (h11 : s₀.gpr .r11 = a)
    (hin : ∀ i < 17, InRegions (s₀.rd ++ s₀.wr) (a + BitVec.ofNat 64 (8 * i)) 8)
    (h : (∀ i < 25, ∀ k < 8, qz s (lreg i) k = XK F s₀.mem a I k i) ∧ s.mem = s₀.mem ∧ Keep [] s₀ s) :
    WP isa (.block [.vmovqLoad .xmm10 (at_ .r11 (8 * I)), .e5op (.bin .vpxorq (lreg I) (lreg I) (.lo .xmm10))]) s
      fun s' => (∀ i < 25, ∀ k < 8, qz s' (lreg i) k = XK F s₀.mem a (I + 1) k i) ∧ s'.mem = s₀.mem ∧ Keep [] s₀ s' := by
  obtain ⟨h, hm, hk₀⟩ := h
  have hI' : I < 25 := by omega_using [hI]
  refine wp_ldK (a := a + BitVec.ofNat 64 (8 * I)) (by rw [ea_at, hk₀.gpr (by decide), h11])
    (by rw [hk₀.2.1, hk₀.2.2]; exact hin I hI) fun s₁ u₁ => ?_
  refine X4R.wp_exor (w := true) (d := lreg I) (a := lreg I) (b := .lo .xmm10) fun s₂ u₂ => wp_nil ?_
  refine ⟨fun i hi k hk => ?_, u₂.mem.trans (u₁.mem.trans hm), (hk₀.trans ((keep_upd u₁).trans (keep_upd u₂))).mono (by simp)⟩
  by_cases e : i = I
  · subst e
    rw [u₂.val k hk, u₁.val k hk, u₁.other _ (lreg_tmp i hi _ (by decide)) k hk, h i hi k hk, hm]
    unfold XK
    by_cases h1 : k = 0
    · rw [ifp h1, ifn (show ¬ (k = 0 ∧ i < i) by omega_using []), ifp (show k = 0 ∧ i < i + 1 from ⟨h1, Nat.lt_succ_self _⟩)]
    · rw [ifn h1, ifn (show ¬ (k = 0 ∧ i < i) by omega_using []), ifn (show ¬ (k = 0 ∧ i < i + 1) by omega_using [h1])]
      exact BitVec.xor_zero
  · rw [u₂.other _ (X4R.lreg_ne hi hI' e) k hk, u₁.other _ (lreg_tmp i hi _ (by decide)) k hk, h i hi k hk]
    unfold XK
    by_cases e1 : k = 0 ∧ i < I
    · rw [ifp e1, ifp ⟨e1.1, Nat.lt_succ_of_lt e1.2⟩]
    · rw [ifn e1, ifn (show ¬ (k = 0 ∧ i < I + 1) by omega_using [e, e1])]

/-- A block at `a` to state 0. -/
theorem xorK_regs {F : Nat → Nat → BitVec 64} {a : Addr} {s : State} (h : ∀ i < 25, ∀ k < 8, qz s (lreg i) k = F k i) (h11 : s.gpr .r11 = a)
    (hin : ∀ i < 17, InRegions (s.rd ++ s.wr) (a + BitVec.ofNat 64 (8 * i)) 8) :
    WP isa (.block xorBlockK) s fun s' => (∀ i < 25, ∀ k < 8, qz s' (lreg i) k = XK F s.mem a 17 k i) ∧ s'.mem = s.mem ∧ Keep [] s s' :=
  wp_range_flatMap (M := isa) (fun I s' => (∀ i < 25, ∀ k < 8, qz s' (lreg i) k = XK F s.mem a I k i) ∧ s'.mem = s.mem ∧ Keep [] s s')
    (fun _ _ hI h => xorK_step hI h11 hin h) 17 (Nat.le_refl _) s
    ⟨fun i hi k hk => (h i hi k hk).trans (ifn (fun h => Nat.not_lt_zero _ h.2) _ _).symm, rfl, Keep.refl _ _⟩

/-- State 0 with a block absorbed, and any other as it was. -/
theorem XK_block {F : Nat → Nat → BitVec 64} {A : Spec.Sha3.State} {M M' : Mem} {b : Addr} {N n k i : Nat} (hn : 136 * n + 136 ≤ N) (hi : i < 25)
    (hA : k = 0 → F k i = A[i]!)
    (hM : ∀ i < 17, M'.readW (b + BitVec.ofNat 64 (136 * n + 8 * i)) 64 = M.readW (b + BitVec.ofNat 64 (136 * n + 8 * i)) 64) :
    XK F M' (b + BitVec.ofNat 64 (136 * n)) 17 k i =
      if k = 0 then (xorBytes A (Spec.Sha3.block 136 (bytesAt M b N) n))[i]! else F k i := by
  unfold XK
  by_cases e : k = 0
  · rw [ifp e, xorB_lane _ _ _ hn hi, hA e]
    by_cases h17 : i < 17
    · rw [ifp ⟨e, h17⟩, ifp h17, Offset.add_add, hM i h17]
    · rw [ifn (fun h => h17 h.2), ifn h17]
  · rw [ifn (fun h => e h.1), ifn e]

theorem xorK_ok (hp : (shK true m).pre σ) {n : Nat} (hn : n < m) {s : State} (h : SK m σ (lns (S σ m n)) D L s)
    (h11 : s.gpr .r11 = σ.gpr .r8 + BitVec.ofNat 64 (136 * n)) :
    WP isa (.block xorBlockK) s fun s' => SK m σ (lns (Y σ m n)) D L s' ∧ Keep [] s s' := by
  have h0 : m ≠ 0 := by omega_using [hn]
  have hdt := hp.2.2.2.2.2.2.2.2.2 h0
  have hin : ∀ i < 17, (⟨σ.gpr .r8, 136 * m⟩ : Region).Contains (σ.gpr .r8 + BitVec.ofNat 64 (136 * n + 8 * i)) 8 := fun i hi =>
    in_data hp.2.2.2.2.2.2.2.2.1 (by omega_using [hn, hi])
  refine WP.mono (xorK_regs h.regs h11 fun i hi => ⟨⟨σ.gpr .r8, 136 * m⟩, by rw [h.e.keep.2.1, hp.1, mem_ahR h0]; simp, by
    rw [Offset.add_add]; exact hin i hi⟩) fun s' ⟨r, hm, hk⟩ => ⟨h.upd hm hk (by simp) fun i hi k hk => ?_, hk⟩
  rw [r i hi k hk, XK_block (A := Z σ m n) (M := σ.mem) (N := 136 * m) (by omega_using [hn]) hi (fun e => by rw [lns, S, ifp e])
    fun i hi => h.e.frame.readW (hin i hi) (wrs_all hdt.2.1 hdt.2.2 fun _ => hdt.1 _ (by simp)) (by decide), lns, lns, Y]
  by_cases e : k = 0
  · rw [ifp e, ifp (show k = 0 ∧ n < m from ⟨e, hn⟩)]
  · rw [ifn e, ifn (fun h => e h.1)]

/-- The 24 rounds. -/
theorem roundsK_ok {S : Nat → Spec.Sha3.State} {s : State} (h : SK m σ (lns S) D L s) :
    WP isa (.block rcInit) s fun s₁ => WP isa (.loop (.block (body true)) .ne) s₁ fun s' =>
      SK m σ (lns fun k => keccakF (S k)) D L s' ∧ Keep [.rax, .rdx] s s' :=
  WP.mono (X4R.init_ok (w := true) (A := S) (Same.refl s) h.regs) fun _ ⟨st, r⟩ => WP.mono (X4R.rounds_ok st r) fun s' h' => by
    have hk : Keep [.rax, .rdx] s s' := ⟨fun g hg => h'.st.rest g (fun e => hg (by simp [e])) (fun e => hg (by simp [e])), h'.st.rd, h'.st.wr⟩
    exact ⟨h.upd h'.st.mem hk (by decide) fun i hi k hk => (h'.regs i hi k hk).trans rfl, hk⟩

/-! ### The outputs of a block -/

/-- The regions at `o` of `c` lanes of each output, `u` bytes apart. -/
abbrev blkR (o : Addr) (u c : Nat) : List Region := (List.range 8).map fun k => ⟨o + BitVec.ofNat 64 (u * k), 8 * c⟩

/-- `o` is where `s` writes `c` lanes of each output, `u` bytes apart. -/
structure OutOk (o : Addr) (u c : Nat) (s : State) : Prop where
  r8 : s.gpr .r8 = o
  wr : ∀ a, a + 64 ≤ u * 7 + 8 * c → InRegions s.wr (o + BitVec.ofNat 64 a) 64
  le : 8 * c ≤ u
  u : u ≤ 840

/-- While the lanes `G` of the states `F` in the registers are written. -/
structure XI (o : Addr) (u c : Nat) (F : Nat → Nat → BitVec 64) (s₀ : State) (G : Nat → Nat → Prop) (s : State) : Prop where
  keep : Keep [] s₀ s
  regs : ∀ i < 25, ∀ k < 8, qz s (lreg i) k = F k i
  fr : Frame (blkR o u c) s₀.mem s.mem
  row : ∀ k < 8, ∀ i < c, G k i → s.mem.readW (o + BitVec.ofNat 64 (u * k + 8 * i)) 64 = F k i

/-- The outputs are apart. -/
theorem mul_apart {u c k k' : Nat} (hc : 8 * c ≤ u) (e : k ≠ k') : u * k + 8 * c ≤ u * k' ∨ u * k' + 8 * c ≤ u * k := by
  rcases Nat.lt_or_gt_of_ne e with h | h
  · exact .inl (Nat.le_trans (Nat.add_le_add_left hc _) (Nat.mul_le_mul_left u h))
  · exact .inr (Nat.le_trans (Nat.add_le_add_left hc _) (Nat.mul_le_mul_left u h))

theorem mul_le7 {u k : Nat} (hk : k < 8) : u * k ≤ u * 7 := Nat.mul_le_mul_left u (Nat.le_of_lt_succ hk)

/-- The registers that hold no lane. -/
abbrev tmps : List XReg := [.xmm10, .xmm11, .xmm12, .xmm13, .xmm14, .xmm15]

section
variable {o : Addr} {n u c : Nat} {s₀ s : State} {G : Nat → Nat → Prop} {is : List Instr} {Q : State → Prop}

theorem XI.vec {s' : State} (h : XI o u c F s₀ G s) {t : XReg} (ht : t ∈ tmps) {v : Nat → BitVec 64}
    (hu : YUpd true s s' (.lo t) v) : XI o u c F s₀ G s' :=
  ⟨(h.keep.trans (keep_upd hu)).mono (by simp), fun i hi k hk => (hu.other _ (lreg_tmp i hi t ht) k hk).trans (h.regs i hi k hk),
    by rw [hu.mem]; exact h.fr, by rw [hu.mem]; exact h.row⟩

/-- Quadword `j` of 64 bytes stored, by the lanes of 128 bits. -/
theorem quad_wr (M : Mem) (a : Addr) (L : Nat → BitVec 128) {j : Nat} (hj : j < 8) :
    (M.writeW a (L 3 ++ L 2 ++ L 1 ++ L 0)).readW (a + BitVec.ofNat 64 (8 * j)) 64 = qword (L (j / 2)) (j % 2) := by
  rw [← readW_extract (M.writeW a (L 3 ++ L 2 ++ L 1 ++ L 0)) a (k := 8 * j) (n := 8) (w := 512) (by omega_using [hj]),
    show (M.writeW a (L 3 ++ L 2 ++ L 1 ++ L 0)).readW a 512 = _ from Mem.readW_writeW_self M a 64 (L 3 ++ L 2 ++ L 1 ++ L 0) (by decide)]
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  simp only [qword, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
  rcases (by omega_using [hj] : j / 2 = 0 ∨ j / 2 = 1 ∨ j / 2 = 2 ∨ j / 2 = 3) with e | e | e | e <;> rw [e] <;>
    simp only [show 8 * (8 * j) + i < 128 ↔ j / 2 = 0 by omega_using [hi], show 8 * (8 * j) + i - 128 < 128 ↔ j / 2 ≤ 1 by omega_using [hi],
      show 8 * (8 * j) + i - 128 - 128 < 128 ↔ j / 2 ≤ 2 by omega_using [hi], e] <;>
    simp <;> exact congrArg _ (by omega_using [e])

theorem wp_e5st {m : MemOp} {r : XReg} {a : Addr} (ha : s.ea m = a) (hout : InRegions s.wr a 64)
    (k : ∀ s', s'.gpr = s.gpr → s'.mem = s.mem.writeW a (s.vz (.lo r) 3 ++ s.vz (.lo r) 2 ++ s.vz (.lo r) 1 ++ s.vz (.lo r) 0) →
      s'.rd = s.rd → s'.wr = s.wr → (∀ r j, qz s' r j = qz s r j) → WP isa (.block is) s' Q) :
    WP isa (.block (.e5Store m (.lo r) :: is)) s Q :=
  WP.cons (s' := s.setMem (s.mem.writeW a (s.vz (.lo r) 3 ++ s.vz (.lo r) 2 ++ s.vz (.lo r) 1 ++ s.vz (.lo r) 0)))
    (by simp only [reduceExec, ha, State.store512_eq, hout, ite_true]) (k _ rfl rfl rfl rfl fun _ _ => rfl)

theorem wp_outK (ho : OutOk o u c s₀) (h : XI o u c F s₀ G s) {b k : Nat} (hk : k < 8) (hb : b + 8 ≤ c) {r : XReg}
    (hv : ∀ j < 8, qz s (.lo r) j = F k (b + j))
    (kont : ∀ s', XI o u c F s₀ (fun k' i => G k' i ∨ k' = k ∧ b ≤ i ∧ i < b + 8) s' → (∀ r j, qz s' r j = qz s r j) → WP isa (.block is) s' Q) :
    WP isa (.block (outK u b k r :: is)) s Q := by
  have h7 := mul_le7 (u := u) hk
  have hc := ho.le
  have hu := ho.u
  have ha : s.ea (at_ .r8 (u * k + 8 * b)) = o + BitVec.ofNat 64 (u * k + 8 * b) := by rw [ea_at, h.keep.gpr (by decide), ho.r8]
  have hin : InRegions s.wr (o + BitVec.ofNat 64 (u * k + 8 * b)) 64 := by
    rw [h.keep.2.2]; exact ho.wr _ (by omega_using [h7, hb])
  refine wp_e5st ha hin fun s' g hm r' w' hq => kont s' ⟨(h.keep.trans (rs' := []) ⟨fun _ _ => by rw [g], r', w'⟩).mono (by simp),
    fun i hi k hk => (hq _ _).trans (h.regs i hi k hk), ?_, ?_⟩ hq
  · rw [hm]
    refine h.fr.writeW (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩) _ ?_
    exact Offset.contains _ (by omega_using []) (by omega_using [hb]) (by omega_using [hc, hu, hb, h7])
  · intro k' hk' i hi hG
    have h7' := mul_le7 (u := u) hk'
    by_cases e : k' = k ∧ b ≤ i ∧ i < b + 8
    · obtain ⟨rfl, h1, h2⟩ := e
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      have hj : j < 8 := by omega_using [h2]
      rw [hm, ← hv j hj, show u * k' + 8 * (b + j) = u * k' + 8 * b + 8 * j by omega_using [], ← Offset.add_add _ (u * k' + 8 * b) (8 * j)]
      exact quad_wr _ _ (s.vz (.lo r)) hj
    · have hs : u * k' + 8 * i + 8 ≤ u * k + 8 * b ∨ u * k + 8 * b + 64 ≤ u * k' + 8 * i := by
        by_cases e' : k' = k
        · subst e'; omega_using [e]
        · have := mul_apart hc e'
          omega_using [this, hi, hb]
      rw [hm, Mem.readW_writeW_sep (Offset.sep _ (n := 8) (k := 64) hs (by omega_using [h7', hi, hc, hu]) (by omega_using [h7, hb, hc, hu])) (by decide)]
      exact h.row k' hk' i hi (hG.resolve_right e)

/-- After writes to the temporaries `ts` alone. -/
structure TU (ts : List XReg) (s s' : State) : Prop where
  same : Same s s'
  other : ∀ r, (∀ t ∈ ts, r ≠ .lo t) → ∀ k < 8, qz s' r k = qz s r k

theorem TU.of {s' : State} {t : XReg} {v : Nat → BitVec 64} (u : YUpd true s s' (.lo t) v) : TU [t] s s' :=
  ⟨u.same, fun r hr => u.other r (hr t (List.mem_singleton_self _))⟩

theorem TU.trans {ts us : List XReg} {s s₁ s₂ : State} (h : TU ts s s₁) (h' : TU us s₁ s₂) : TU (ts ++ us) s s₂ :=
  ⟨h.same.trans h'.same, fun r hr k hk => (h'.other r (fun t ht => hr t (List.mem_append_right _ ht)) k hk).trans
    (h.other r (fun t ht => hr t (List.mem_append_left _ ht)) k hk)⟩

theorem TU.mono {ts us : List XReg} {s s' : State} (h : TU ts s s') (hs : ∀ t ∈ ts, t ∈ us) : TU us s s' :=
  ⟨h.same, fun r hr => h.other r fun t ht => hr t (hs t ht)⟩

theorem XI.tu {s' : State} (h : XI o u c F s₀ G s) {ts : List XReg} (hts : ∀ t ∈ ts, t ∈ tmps) (hu : TU ts s s') : XI o u c F s₀ G s' :=
  ⟨(h.keep.trans (rs' := []) ⟨fun _ _ => by rw [hu.same.gpr], hu.same.rd, hu.same.wr⟩).mono (by simp),
    fun i hi k hk => (hu.other _ (fun t ht => lreg_tmp i hi t (hts t ht)) k hk).trans (h.regs i hi k hk),
    by rw [hu.same.mem]; exact h.fr, by rw [hu.same.mem]; exact h.row⟩

/-- A lane to a register that every instruction can name. -/
theorem wp_cpK {t : XReg} {i : Nat} (k : ∀ s', TU [t] s s' → (∀ j < 8, qz s' (.lo (srcK t i)) j = qz s (lreg i) j) → WP isa (.block is) s' Q) :
    WP isa (.block (cpK t i ++ is)) s Q := by
  unfold cpK
  unfold srcK at k
  generalize lreg i = r at k
  cases r with
  | lo r => exact k s ⟨Same.refl s, fun _ _ _ _ => rfl⟩ fun _ _ => rfl
  | hi r => exact X4R.wp_ecopy (w := true) (d := .lo t) (a := .hi r) fun s' u => k s' (.of u) u.val

theorem srcK_ne : ∀ i < 25, srcK .xmm14 i ≠ .xmm15 := by decide

/-- The quadwords of `vpunpcklqdq` or `vpunpckhqdq`. -/
theorem wp_unpK {odd : Bool} {d a b : XReg}
    (k : ∀ s', YUpd true s s' (.lo d) (fun j => qz s (.lo (if j % 2 = 0 then a else b)) (2 * (j / 2) + odd.toNat)) → WP isa (.block is) s' Q) :
    WP isa (.block (.zop (.zbin (bif odd then .vpunpckhqdq else .vpunpcklqdq) d a b) :: is)) s Q := by
  have e : ∀ x y : BitVec 128, ∀ c < 2, qword ((bif odd then ZBinOp.vpunpckhqdq else .vpunpcklqdq).sse.eval x y) c =
      qword (if c = 0 then x else y) odd.toNat := fun x y c hc => by
    rcases (by omega_using [hc] : c = 0 ∨ c = 1) with rfl | rfl <;> cases odd
    · exact VG.Proof.Sha3.X86_64.X4.qword_app0 _ _
    · exact VG.Proof.Sha3.X86_64.X4.qword_app0 _ _
    · exact VG.Proof.Sha3.X86_64.X4.qword_app1 _ _
    · exact VG.Proof.Sha3.X86_64.X4.qword_app1 _ _
  refine WP.cons rfl (k _ (YUpd.setVz s (.lo d) (fun i => (bif odd then ZBinOp.vpunpckhqdq else .vpunpcklqdq).sse.eval (s.zlane a i) (s.zlane b i)) fun j hj => ?_))
  have ho : odd.toNat < 2 := by cases odd <;> decide
  rw [e _ _ _ (Nat.mod_lt _ (by decide)), qz, show (2 * (j / 2) + odd.toNat) / 2 = j / 2 by omega_using [ho], show (2 * (j / 2) + odd.toNat) % 2 = odd.toNat by omega_using [ho]]
  by_cases h : j % 2 = 0
  · rw [ifp h, ifp h]; rfl
  · rw [ifn h, ifn h]; rfl

/-- The quadwords of `shufK`. -/
theorem wp_shufK {odd : Bool} {d a b : XReg}
    (k : ∀ s', YUpd true s s' (.lo d) (fun j => qz s (.lo (if j < 4 then a else b)) (4 * (j / 2 % 2) + 2 * odd.toNat + j % 2)) → WP isa (.block is) s' Q) :
    WP isa (.block (shufK odd d a b :: is)) s Q := by
  have e : ∀ odd : Bool, ∀ c < 4, ((bif odd then 0xdd else 0x88 : BitVec 8).extractLsb' (2 * c) 2).toNat = 2 * (c % 2) + odd.toNat := by decide
  refine WP.cons rfl (k _ (YUpd.setVz s (.lo d) (shuf4Lanes (s.zlane a) (s.zlane b) (bif odd then 0xdd else 0x88)) fun j hj => ?_))
  rw [shuf4Lanes, e odd _ (by omega_using [hj]), qz, show (4 * (j / 2 % 2) + 2 * odd.toNat + j % 2) / 2 = 2 * (j / 2 % 2) + odd.toNat by omega_using [],
    show (4 * (j / 2 % 2) + 2 * odd.toNat + j % 2) % 2 = j % 2 by omega_using []]
  by_cases h : j < 4
  · rw [ifp (show j / 2 < 2 by omega_using [h]), ifp h]; rfl
  · rw [ifn (show ¬ j / 2 < 2 by omega_using [h]), ifn h]; rfl

/-- Lanes `i` and `i + 1` of four of the states. -/
theorem wp_pairK {odd : Bool} {d : XReg} {i : Nat} (hi : i + 1 < 25) (hF : ∀ i < 25, ∀ k < 8, qz s (lreg i) k = F k i)
    (k : ∀ s', TU [.xmm14, .xmm15, d] s s' → (∀ j < 8, qz s' (.lo d) j = F (2 * (j / 2) + odd.toNat) (i + j % 2)) → WP isa (.block is) s' Q) :
    WP isa (.block (pairK odd d i ++ is)) s Q := by
  unfold pairK
  rw [List.append_assoc, List.append_assoc]
  refine wp_cpK fun s₁ u₁ v₁ => wp_cpK fun s₂ u₂ v₂ => wp_unpK fun s₃ u₃ => k s₃ ((u₁.trans u₂).trans (.of u₃)) fun j hj => ?_
  have ho : odd.toNat < 2 := by cases odd <;> decide
  have hq : 2 * (j / 2) + odd.toNat < 8 := by omega_using [ho, hj]
  rw [u₃.val j hj]
  by_cases h : j % 2 = 0
  · rw [ifp h, u₂.other _ (fun t ht => by
      rw [List.mem_singleton.mp ht]; exact fun e => srcK_ne i (by omega_using [hi]) (VReg.lo.inj e)) _ hq, v₁ _ hq, hF i (by omega_using [hi]) _ hq, h]; rfl
  · rw [ifn h, v₂ _ hq, u₁.other _ (fun t ht => by rw [List.mem_singleton.mp ht]; exact lreg_tmp _ hi _ (by decide)) _ hq, hF _ hi _ hq,
      show j % 2 = 1 by omega_using [h]]

theorem F_congr {a a' b b' : Nat} (h : a = a') (h' : b = b') : F a b = F a' b' := by rw [h, h']

/-- Eight lanes of four of the states to their outputs. -/
theorem rowsK_ok (hO : OutOk o u c s₀) (h : XI o u c F s₀ G s) {b : Nat} (hb : b + 8 ≤ c) (hc : c ≤ 25) {odd : Bool} :
    WP isa (.block (rowsK u b odd)) s (XI o u c F s₀ fun k i => G k i ∨ k % 2 = odd.toNat ∧ b ≤ i ∧ i < b + 8) := by
  have ho : odd.toNat < 2 := by cases odd <;> decide
  unfold rowsK
  refine wp_pairK (by omega_using [hb, hc]) h.regs fun s₁ u₁ v₁ => ?_
  have h₁ := h.tu (by decide) u₁
  refine wp_pairK (by omega_using [hb, hc]) h₁.regs fun s₂ u₂ v₂ => ?_
  have h₂ := h₁.tu (by decide) u₂
  refine wp_pairK (by omega_using [hb, hc]) h₂.regs fun s₃ u₃ v₃ => ?_
  have h₃ := h₂.tu (by decide) u₃
  refine wp_pairK (by omega_using [hb, hc]) h₃.regs fun s₄ u₄ v₄ => ?_
  have h₄ := h₃.tu (by decide) u₄
  replace v₁ : ∀ j < 8, qz s₄ (.lo .xmm10) j = F (2 * (j / 2) + odd.toNat) (b + j % 2) := fun j hj => by
    rw [u₄.other _ (by decide) j hj, u₃.other _ (by decide) j hj, u₂.other _ (by decide) j hj, v₁ j hj]
  replace v₂ : ∀ j < 8, qz s₄ (.lo .xmm11) j = F (2 * (j / 2) + odd.toNat) (b + 2 + j % 2) := fun j hj => by
    rw [u₄.other _ (by decide) j hj, u₃.other _ (by decide) j hj, v₂ j hj]
  replace v₃ : ∀ j < 8, qz s₄ (.lo .xmm12) j = F (2 * (j / 2) + odd.toNat) (b + 4 + j % 2) := fun j hj => by
    rw [u₄.other _ (by decide) j hj, v₃ j hj]
  clear u₁ u₂ u₃ u₄ h₁ h₂ h₃
  -- Two of the four lanes of 128 bits of two pairs.
  have shuf : ∀ {t : State} {a a' : XReg} {c : Nat} (o : Bool), (∀ j < 8, qz t (.lo a) j = F (2 * (j / 2) + odd.toNat) (c + j % 2)) →
      (∀ j < 8, qz t (.lo a') j = F (2 * (j / 2) + odd.toNat) (c + 2 + j % 2)) → ∀ j < 8,
      qz t (.lo (if j < 4 then a else a')) (4 * (j / 2 % 2) + 2 * o.toNat + j % 2) = F (4 * (j / 2 % 2) + 2 * o.toNat + odd.toNat) (c + 2 * (j / 4) + j % 2) := by
    intro t a a' c o x y j hj
    have ho' : o.toNat < 2 := by cases o <;> decide
    have hq : 4 * (j / 2 % 2) + 2 * o.toNat + j % 2 < 8 := by omega_using [ho']
    by_cases e : j < 4
    · rw [ifp e, x _ hq]; exact F_congr (by omega_using []) (by omega_using [e])
    · rw [ifn e, y _ hq]; exact F_congr (by omega_using []) (by omega_using [e, hj])
  have shuf' : ∀ {t : State} {a a' : XReg} {c : Nat} (o : Bool), (∀ j < 8, qz t (.lo a) j = F (4 * (j / 2 % 2) + 2 * c + odd.toNat) (b + 2 * (j / 4) + j % 2)) →
      (∀ j < 8, qz t (.lo a') j = F (4 * (j / 2 % 2) + 2 * c + odd.toNat) (b + 4 + 2 * (j / 4) + j % 2)) → ∀ j < 8,
      qz t (.lo (if j < 4 then a else a')) (4 * (j / 2 % 2) + 2 * o.toNat + j % 2) = F (4 * o.toNat + 2 * c + odd.toNat) (b + j) := by
    intro t a a' c o x y j hj
    have ho' : o.toNat < 2 := by cases o <;> decide
    have hq : 4 * (j / 2 % 2) + 2 * o.toNat + j % 2 < 8 := by omega_using [ho']
    by_cases e : j < 4
    · rw [ifp e, x _ hq]; exact F_congr (by omega_using [ho']) (by omega_using [e, ho'])
    · rw [ifn e, y _ hq]; exact F_congr (by omega_using [ho']) (by omega_using [e, hj, ho'])
  refine wp_shufK fun s₅ u₅ => wp_shufK fun s₆ u₆ => wp_shufK fun s₇ u₇ => wp_shufK fun s₈ u₈ => ?_
  have w₅ : ∀ j < 8, qz s₅ (.lo .xmm14) j = _ := fun j hj => (u₅.val j hj).trans (shuf false v₁ v₂ j hj)
  have w₆ : ∀ j < 8, qz s₆ (.lo .xmm10) j = _ := fun j hj => (u₆.val j hj).trans (shuf true
    (fun j hj => (u₅.other _ (by decide) j hj).trans (v₁ j hj)) (fun j hj => (u₅.other _ (by decide) j hj).trans (v₂ j hj)) j hj)
  have t6 := (TU.of u₅).trans (.of u₆)
  have w₇ : ∀ j < 8, qz s₇ (.lo .xmm15) j = _ := fun j hj => (u₇.val j hj).trans (shuf false
    (fun j hj => (t6.other _ (by decide) j hj).trans (v₃ j hj)) (fun j hj => (t6.other _ (by decide) j hj).trans (v₄ j hj)) j hj)
  have t7 := t6.trans (.of u₇)
  have w₈ : ∀ j < 8, qz s₈ (.lo .xmm11) j = _ := fun j hj => (u₈.val j hj).trans (shuf true
    (fun j hj => (t7.other _ (by decide) j hj).trans (v₃ j hj)) (fun j hj => (t7.other _ (by decide) j hj).trans (v₄ j hj)) j hj)
  have h₈ := h₄.tu (by decide) (t7.trans (.of u₈))
  have t8 := ((TU.of u₆).trans (.of u₇)).trans (.of u₈)
  have x₁ := fun j hj => (t8.other (.lo .xmm14) (by decide) j hj).trans (w₅ j hj)
  have x₂ := fun j hj => ((TU.of u₈).other (.lo .xmm15) (by decide) j hj).trans (w₇ j hj)
  have x₃ := fun j hj => (((TU.of u₇).trans (.of u₈)).other (.lo .xmm10) (by decide) j hj).trans (w₆ j hj)
  clear u₅ u₆ u₇ u₈ t6 t7 t8 w₅ w₆ w₇ v₁ v₂ v₃ v₄ h₄
  -- The four outputs.
  refine wp_shufK fun t₁ a₁ => wp_outK hO (h₈.vec (by decide) a₁) (by omega_using [ho]) hb
    (fun j hj => (a₁.val j hj).trans ((shuf' (c := 0) false x₁ x₂ j hj).trans (F_congr (by simp) rfl))) fun t₂ h₂ q₂ => ?_
  have y : ∀ r, r ≠ .xmm12 → ∀ j < 8, qz t₂ (.lo r) j = qz s₈ (.lo r) j := fun r hr j hj =>
    (q₂ _ _).trans (a₁.other _ (fun e => hr (VReg.lo.inj e)) j hj)
  refine wp_shufK fun t₃ a₃ => wp_outK hO (h₂.vec (by decide) a₃) (by omega_using [ho]) hb
    (fun j hj => (a₃.val j hj).trans ((shuf' (c := 0) true (fun j hj => (y _ (by decide) j hj).trans (x₁ j hj))
      (fun j hj => (y _ (by decide) j hj).trans (x₂ j hj)) j hj).trans (F_congr (by simp) rfl))) fun t₄ h₄ q₄ => ?_
  replace y : ∀ r, r ≠ .xmm12 → ∀ j < 8, qz t₄ (.lo r) j = qz s₈ (.lo r) j := fun r hr j hj =>
    (q₄ _ _).trans ((a₃.other _ (fun e => hr (VReg.lo.inj e)) j hj).trans (y r hr j hj))
  refine wp_shufK fun t₅ a₅ => wp_outK hO (h₄.vec (by decide) a₅) (by omega_using [ho]) hb
    (fun j hj => (a₅.val j hj).trans ((shuf' (c := 1) false (fun j hj => (y _ (by decide) j hj).trans (x₃ j hj))
      (fun j hj => (y _ (by decide) j hj).trans (w₈ j hj)) j hj).trans (F_congr (by simp) rfl))) fun t₆ h₆ q₆ => ?_
  replace y : ∀ r, r ≠ .xmm12 → ∀ j < 8, qz t₆ (.lo r) j = qz s₈ (.lo r) j := fun r hr j hj =>
    (q₆ _ _).trans ((a₅.other _ (fun e => hr (VReg.lo.inj e)) j hj).trans (y r hr j hj))
  refine wp_shufK fun t₇ a₇ => wp_outK hO (h₆.vec (by decide) a₇) (by omega_using [ho]) hb
    (fun j hj => (a₇.val j hj).trans ((shuf' (c := 1) true (fun j hj => (y _ (by decide) j hj).trans (x₃ j hj))
      (fun j hj => (y _ (by decide) j hj).trans (w₈ j hj)) j hj).trans (F_congr (by simp) rfl))) fun t₈ h₈ _ => wp_nil ?_
  refine ⟨h₈.keep, h₈.regs, h₈.fr, fun k hk i hi hG => h₈.row k hk i hi ?_⟩
  rcases hG with hG | hG
  · exact .inl (.inl (.inl (.inl hG)))
  · rcases (by omega_using [hG, hk] : k = odd.toNat ∨ k = 4 + odd.toNat ∨ k = 2 + odd.toNat ∨ k = 6 + odd.toNat) with e | e | e | e
    · exact .inl (.inl (.inl (.inr ⟨e, hG.2⟩)))
    · exact .inl (.inl (.inr ⟨e, hG.2⟩))
    · exact .inl (.inr ⟨e, hG.2⟩)
    · exact .inr ⟨e, hG.2⟩

/-- The outputs' block `n`. -/
theorem extK_ok (hp : (shK true m).pre σ) (hn : n < 5)
    (h : SK m σ (lns (S σ m (n + 1))) (fun _ p => p < 168 * n) L s) (h8 : s.gpr .r8 = σ.gpr .rsi + BitVec.ofNat 64 (168 * n)) :
    WP isa (.block extractK) s fun s' => SK m σ (lns (S σ m (n + 1))) (fun _ p => p < 168 * (n + 1)) L s' ∧ Keep [] s s' := by
  have hO : OutOk (σ.gpr .rsi + BitVec.ofNat 64 (168 * n)) 840 21 s := ⟨h8, fun a ha => by
    rw [h.e.keep.2.2, hp.2.1, Offset.add_add]
    exact ⟨outR σ true, by simp, Offset.contains_base _ (show 168 * n + a + 64 ≤ 840 * 8 by omega_using [ha, hn]) (by omega_using [ha, hn])⟩, by decide, by decide⟩
  have hx : WP isa (.block extractK) s (XI (σ.gpr .rsi + BitVec.ofNat 64 (168 * n)) 840 21 (lns (S σ m (n + 1))) s fun _ _ => True) := by
    unfold extractK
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
  have hR : ∀ r ∈ blkR (σ.gpr .rsi + BitVec.ofNat 64 (168 * n)) 840 21, ∃ k < 8, r = ⟨σ.gpr .rsi + BitVec.ofNat 64 (840 * k + 168 * n), 168⟩ := fun r hr => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    exact ⟨k, List.mem_range.mp hk, by rw [Offset.add_add, Nat.add_comm (168 * n)]⟩
  refine ⟨⟨h.e.step u.keep (by decide) (by decide) (by decide) u.fr (fun r hr => by
      obtain ⟨k, hk, rfl⟩ := hR r hr
      exact .inl (Offset.sub_base _ (show 840 * k + 168 * n + 168 ≤ 840 * 8 by omega_using [hk, hn]))), u.regs, fun k hk h0 p hp' hc => ?_, fun h0 i hi hL => ?_⟩, u.keep⟩
  · by_cases e : 168 * n ≤ p
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le e
      have hq : q < 168 := by omega_using [hc]
      have hj : q % 8 < 8 := Nat.mod_lt _ (by decide)
      have hr := u.row k hk (q / 8) (by omega_using [hq]) trivial
      have hb := congrArg (fun x => x.extractLsb' (8 * (q % 8)) 8) hr
      rw [byte_readW _ _ (by omega_using [hj]), Offset.add_add, Offset.add_add, lns, S_seed h0, getElem!_eq _ (show q / 8 < 25 by omega_using [hq]),
        ← byteOf_eq _ (show q / 8 < 25 by omega_using [hq]) hj, Nat.div_add_mod] at hb
      rw [oB, show 840 * k + (168 * n + q) = 168 * n + (840 * k + 8 * (q / 8) + q % 8) by omega_using [], hb, xofByte_A0 (B_length _) hq]
    · have := u.fr.bytes (R := ⟨oB σ k p, 1⟩) (fun r hr => by
        obtain ⟨k', hk', rfl⟩ := hR r hr
        exact Offset.disjoint _ (by omega_using [e, hk, hk', hp', hn]) (by omega_using [hk, hp']) (by omega_using [hk', hn])) (show 1 ≤ 2 ^ 64 by decide) (i := 0) (show 0 < 1 by decide)
      rw [BitVec.add_zero] at this
      rw [this]
      exact h.out k hk h0 p hp' (Nat.lt_of_not_le e)
  · rw [u.fr.readW (Region.contains_self _ _) (fun r hr => by
      obtain ⟨k, hk, rfl⟩ := hR r hr
      exact ((((hp.2.2.2.2.2.2.2.2.2 h0).1 (outR σ true) (by simp)).sub_left (Offset.sub_base _
        (show 840 * k + 168 * n + 168 ≤ 840 * 8 by omega_using [hk, hn]))).sub_right (Offset.sub_base _ (by omega_using [hi]))).symm) (by decide)]
    exact h.st h0 i hi hL
end

/-! ### The sponge's state -/

/-- The first `I` lanes of state 0 at `a`. -/
structure SvK (a : Addr) (F : Nat → Nat → BitVec 64) (s₀ : State) (I : Nat) (s : State) : Prop where
  keep : Keep [] s₀ s
  regs : ∀ i < 25, ∀ k < 8, qz s (lreg i) k = F k i
  fr : Frame [⟨a, 200⟩] s₀.mem s.mem
  row : ∀ i < I, s.mem.readW (a + BitVec.ofNat 64 (8 * i)) 64 = F 0 i

/-- State 0 to the 200 bytes at `a`. -/
theorem saveK_regs {r : Reg} {a : Addr} {F : Nat → Nat → BitVec 64} {s : State} (h : ∀ i < 25, ∀ k < 8, qz s (lreg i) k = F k i) (hr : s.gpr r = a)
    (hin : ∀ i < 25, InRegions s.wr (a + BitVec.ofNat 64 (8 * i)) 8) : WP isa (.block (saveK r)) s (SvK a F s 25) := by
  refine wp_range_flatMap (M := isa) (fun I s' => SvK a F s I s') (fun I t hI ht => ?_) 25 (Nat.le_refl _) s
    ⟨Keep.refl _ _, h, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  refine X4R.wp_ecopy (w := true) (d := .lo .xmm10) (a := lreg I) fun s₁ u₁ => ?_
  have ha : s₁.ea (at_ r (8 * I)) = a + BitVec.ofNat 64 (8 * I) := by rw [ea_at, u₁.gpr, ht.keep.gpr (by simp), hr]
  have hw : InRegions s₁.wr (a + BitVec.ofNat 64 (8 * I)) 8 := by rw [u₁.wr, ht.keep.2.2]; exact hin I hI
  have hv : qword (s₁.xmm .xmm10) 0 = F 0 I := (u₁.val 0 (by decide)).trans (ht.regs I hI 0 (by decide))
  refine WP.cons (s' := s₁.setMem (s₁.mem.writeW (a + BitVec.ofNat 64 (8 * I)) (F 0 I)))
    (by simp only [reduceExec, ha, State.store64, hw, ite_true, hv]; rfl) (wp_nil ?_)
  have hf : Frame [⟨a + BitVec.ofNat 64 (8 * I), 8⟩] t.mem (s₁.mem.writeW (a + BitVec.ofNat 64 (8 * I)) (F 0 I)) := by
    rw [u₁.mem]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  refine ⟨(ht.keep.trans (rs' := []) ⟨fun _ _ => congrFun u₁.gpr _, u₁.rd, u₁.wr⟩).mono (by simp),
    fun i hi k hk => (u₁.other _ (lreg_tmp i hi _ (by decide)) k hk).trans (ht.regs i hi k hk),
    ht.fr.trans (hf.sub fun r hr => ⟨⟨a, 200⟩, by simp, by rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (by omega_using [hI])⟩), fun i hi => ?_⟩
  by_cases e : i = I
  · rw [e]; exact Mem.readW_writeW_self64 ..
  · refine (hf.readW (Region.contains_self _ _) (fun r hr => ?_) (by decide)).trans (ht.row i (by omega_using [hi, e]))
    rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (by omega_using [e]) (by omega_using [hi, hI]) (by omega_using [hI])

theorem saveK_ok (hp : (shK true m).pre σ) (h0 : m ≠ 0) (hF : ∀ i < 25, F 0 i = (Z σ m m)[i]!) {s : State} (h : SK m σ F D L s)
    (hsi : s.gpr .rsi = σ.gpr .rcx) : WP isa (.block (saveK .rsi)) s fun s' => SK m σ F D (fun _ => True) s' ∧ Keep [] s s' := by
  refine WP.mono (saveK_regs h.regs hsi fun i hi => st_rd hp h0 h.e.keep.2.2 hi) fun s' u =>
    ⟨⟨h.e.stepW u.keep (by decide) (by decide) (by decide) u.fr (fun r hr => ⟨stR σ, by rw [wrs, mem_ahW h0]; simp, by
      rw [List.mem_singleton.mp hr]; exact fun _ h => h⟩), u.regs, fun k hk h1 p hp' hd => ?_, fun _ i hi _ => (u.row i hi).trans (hF i hi)⟩, u.keep⟩
  have := u.fr.bytes (R := ⟨oB σ k p, 1⟩) (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact ((hp.2.2.2.2.2.2.2.2.2 h0).1 (outR σ true) (by simp)).sub_left (Offset.sub_base _ (show 840 * k + p + 1 ≤ 840 * 8 by omega_using [hk, hp'])))
    (show 1 ≤ 2 ^ 64 by decide) (i := 0) (show 0 < 1 by decide)
  rw [BitVec.add_zero] at this
  rw [this]
  exact h.out k hk h1 p hp' hd

/-! ### The loop -/

/-- What the loop keeps. -/
structure IK (m : Nat) (σ : State) (n : Nat) (s : State) : Prop where
  sk : SK m σ (lns (S σ m n)) (fun _ p => p < 168 * n) (fun _ => m ≤ n) s
  rsi : s.gpr .rsi = σ.gpr .rcx
  r8 : s.gpr .r8 = σ.gpr .rsi + BitVec.ofNat 64 (168 * n)
  r11 : s.gpr .r11 = σ.gpr .r8 + BitVec.ofNat 64 (136 * min n m)

theorem blockK_ok (hp : (shK true m).pre σ) {n : Nat} (hn : n < 5) {s : State} (h : IK m σ n s) (h10 : s.gpr .r10 = BitVec.ofNat 64 (5 - n)) :
    WP isa blockK s fun s' => IK m σ (n + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 - 1 ∧ s'.zf = some (s.gpr .r10 - 1 == 0) := by
  have hm5 := hp.2.2.2.2.2.2.2.2.1
  refine WP.seq (WP.mono (wp_scal (by rfl) (by rfl) (cmp_ok (Q := fun s₁ => (s₁.gpr = s.gpr ∧ s₁.mem = s.mem ∧ s₁.rd = s.rd ∧ s₁.wr = s.wr) ∧
      isa.eval .a s₁ = some (decide (5 - m < 5 - n))) hp (a := 5 - n) (by omega_using []) h.sk.e.r9 h10
    fun _ g m r w ea _ => wp_nil ⟨⟨g, m, r, w⟩, ea⟩)) fun s₁ ⟨⟨⟨g₁, m₁, r₁, w₁⟩, ea⟩, z₁⟩ => ?_)
  have k₁ : Keep [] s s₁ := ⟨fun _ _ => by rw [g₁], r₁, w₁⟩
  have h₁ := h.sk.scal m₁ k₁ (by decide) z₁
  -- The block absorbed.
  have hx : WP isa (.ite .a (.block (xorBlockK ++ ([.alu .add .r11 (.imm 136)] : List Instr))) (.block [])) s₁ fun t =>
      SK m σ (lns (Y σ m n)) (fun _ p => p < 168 * n) (fun _ => m ≤ n) t ∧ Keep [.r11] s₁ t ∧
        t.gpr .r11 = σ.gpr .r8 + BitVec.ofNat 64 (136 * min (n + 1) m) := by
    refine WP.ite _ ea (fun ht => ?_) fun hf => wp_nil ?_
    · have hnm : n < m := by have := of_decide_eq_true ht; omega_using [this]
      have h11 : s₁.gpr .r11 = σ.gpr .r8 + BitVec.ofNat 64 (136 * n) := by rw [g₁, h.r11, Nat.min_eq_left (Nat.le_of_lt hnm)]
      rw [WP.block_append_iff]
      refine WP.mono (xorK_ok hp hnm h₁ h11) fun s₂ ⟨h₂, k₂⟩ => ?_
      refine WP.mono (wp_scal (by rfl) (by rfl) (wp_addi (Q := fun t => Proof.Sha3.X86_64.Upd s₂ t .r11 (s₂.gpr .r11 + (136 : BitVec 32).signExtend 64))
        fun _ u => wp_nil u)) fun s₃ ⟨u₃, z₃⟩ => ?_
      have k₃ : Keep [.r11] s₂ s₃ := ⟨fun g hg => u₃.other g (by simpa using hg), u₃.rd, u₃.wr⟩
      refine ⟨h₂.scal u₃.mem k₃ (by decide) z₃, (k₂.trans k₃).mono (by simp), ?_⟩
      rw [u₃.gpr, k₂.gpr (by decide), h11, Nat.min_eq_left hnm]
      exact Offset.add_add _ _ _
    · have hnm : m ≤ n := by have := of_decide_eq_false hf; omega_using [this, hn]
      refine ⟨h₁.mono (fun k _ i _ => ?_) (fun _ _ _ _ h => h) fun _ _ h => h, Keep.refl _ _, ?_⟩
      · rw [lns, lns, Y, ifn (fun h => absurd h.2 (Nat.not_lt.mpr hnm))]
      · rw [g₁, h.r11, Nat.min_eq_right hnm, Nat.min_eq_right (Nat.le_succ_of_le hnm)]
  refine WP.seq (WP.mono hx fun s₂ ⟨h₂, k₂, e₂⟩ => ?_)
  refine WP.seq (WP.mono (roundsK_ok h₂) fun s₂' hr => WP.seq (WP.mono hr fun s₃ ⟨h₃, k₃⟩ => WP.seq ?_))
  have k13 := (k₁.trans k₂).trans k₃
  rw [WP.block_append_iff]
  refine WP.mono (extK_ok hp hn (h₃.mono (fun k _ i _ => by rw [lns, Y_perm]) (fun _ _ _ _ h => h) fun _ _ h => h)
    (by rw [k13.gpr (by decide), h.r8])) fun s₄ ⟨h₄, k₄⟩ => ?_
  have k14 := k13.trans k₄
  have e10 : ∀ n < 5, BitVec.ofNat 64 (5 - n) - (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 (5 - (n + 1)) := by decide
  refine WP.mono (wp_scal (by rfl) (by rfl) (Q := fun t => (t.mem = s₄.mem ∧ Keep [.r8, .r10] s₄ t) ∧
      t.gpr .r8 = s₄.gpr .r8 + BitVec.ofNat 64 168 ∧ t.gpr .r10 = BitVec.ofNat 64 (5 - (n + 1)) ∧
      isa.eval .e t = some (decide (5 - (n + 1) = 5 - m))) (wp_addi fun s₅ u₅ => wp_subi fun s₆ u₆ _ => ?_))
    fun s₇ ⟨⟨⟨m₇, k₇⟩, t8, t10, ee⟩, z₇⟩ => ?_
  · have t10 : s₆.gpr .r10 = BitVec.ofNat 64 (5 - (n + 1)) := by
      rw [u₆.gpr, u₅.other _ (by decide), k14.gpr (by decide), h10]; exact e10 n hn
    have t9 : s₆.gpr .r9 = σ.gpr .r9 := by rw [u₆.other _ (by decide), u₅.other _ (by decide), h₄.e.r9]
    refine cmp_ok hp (a := 5 - (n + 1)) (by omega_using []) t9 t10 fun s₇ g₇ m₇ r₇ w₇ _ ee => wp_nil ⟨⟨m₇.trans (u₆.mem.trans u₅.mem),
      fun r hr => ?_, r₇.trans (u₆.rd.trans u₅.rd), w₇.trans (u₆.wr.trans u₅.wr)⟩, ?_, by rw [g₇, t10], ee⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [g₇, u₆.other r hr.2, u₅.other r hr.1]
    · rw [g₇, u₆.other _ (by decide), u₅.gpr]; rfl
  have h₇ := h₄.scal m₇ k₇ (by decide) z₇
  have k17 := k14.trans k₇
  have hsi : s₇.gpr .rsi = σ.gpr .rcx := by rw [k17.gpr (by decide), h.rsi]
  -- The sponge's state, after its last block.
  have hs : WP isa (.ite .e (.block (saveK .rsi)) (.block [])) s₇ fun t =>
      SK m σ (lns (S σ m (n + 1))) (fun _ p => p < 168 * (n + 1)) (fun _ => m ≤ n + 1) t ∧ Keep [] s₇ t := by
    refine WP.ite _ ee (fun ht => ?_) fun hf => wp_nil ⟨h₇.mono (fun _ _ _ _ => rfl) (fun _ _ _ _ h => h) fun _ _ h => ?_, Keep.refl _ _⟩
    · have hnm : n + 1 = m := by have := of_decide_eq_true ht; omega_using [this, hn, hm5]
      refine WP.mono (saveK_ok hp (by omega_using [hnm]) (fun i _ => by rw [lns, S, ifp rfl, hnm]) h₇ hsi) fun _ h =>
        ⟨h.1.mono (fun _ _ _ _ => rfl) (fun _ _ _ _ h => h) fun _ _ _ => trivial, h.2⟩
    · have := of_decide_eq_false hf
      omega_using [this, h]
  refine WP.seq (WP.mono hs fun s₈ ⟨h₈, k₈⟩ => WP.mono (wp_scal (by rfl) (by rfl)
    (Q := fun t => (t.gpr = s₈.gpr ∧ t.mem = s₈.mem ∧ t.rd = s₈.rd ∧ t.wr = s₈.wr) ∧ t.zf = some (s₈.gpr .r10 &&& s₈.gpr .r10 == 0))
    (wp_test fun _ g m r w z => wp_nil ⟨⟨g, m, r, w⟩, z⟩)) fun s₉ ⟨⟨⟨g₉, m₉, r₉, w₉⟩, z₉⟩, q₉⟩ => ?_)
  have t10' : s₈.gpr .r10 = s.gpr .r10 - 1 := by
    rw [k₈.gpr (by decide), t10, h10]; exact (e10 n hn).symm
  refine ⟨⟨h₈.scal m₉ (rs := []) ⟨fun _ _ => by rw [g₉], r₉, w₉⟩ (by decide) q₉, by rw [g₉, k₈.gpr (by decide), hsi], ?_, ?_⟩,
    by rw [g₉, t10'], by rw [z₉, t10', BitVec.and_self]⟩
  · rw [g₉, k₈.gpr (by decide), t8, k14.gpr (by decide), h.r8]
    exact Offset.add_add _ _ _
  · rw [g₉, k₈.gpr (by decide), k₇.gpr (by decide), k₄.gpr (by decide), k₃.gpr (by decide), e₂]

/-- `shake34` of eight seeds: the first 840 bytes of each output and the sponge's state, and it writes only `vol` and its regions. -/
theorem shake34_8 (hp : (shK true m).pre σ) : WP isa shake34K σ fun s' =>
    (shK true m).post σ s' ∧ Keep vol σ s' ∧ Frame (wrs true m σ) σ.mem s'.mem := by
  refine WP.seq (WP.mono (setup_ok hp) fun s₀ ⟨h₀, h10⟩ => ?_)
  refine WP.seq (WP.mono (loadK_ok hp h₀.sq) fun s₁ ⟨h₁, k₁⟩ => ?_)
  refine WP.seq (wp_countdown (N := 5) (cnt := .r10) (by decide) (by decide) (IK m σ) (fun n hn s h hc => blockK_ok hp hn h hc) (fun s h => ?_)
    (s := s₁) ⟨h₁, by rw [k₁.gpr (by decide), h₀.rsi], by rw [k₁.gpr (by decide), h₀.r8], by rw [k₁.gpr (by decide), h₀.r11]⟩
    ((k₁.gpr (by decide)).trans h10))
  refine WP.mono (vz_ok s) fun s' ⟨hm, hk⟩ => ⟨⟨fun k hk' h0 p hp' => ?_, fun h0 => ?_⟩, (h.sk.e.keep.trans hk).mono (by simp), by rw [hm]; exact h.sk.e.frame⟩
  · rw [hm]; exact h.sk.out k hk' h0 p hp' hp'
  · rw [hm, ← Z_abs h0]
    refine Vector.ext fun i hi => ?_
    rw [← getElem!_eq _ hi, ← getElem!_eq _ hi, stateAt_lane _ _ hi]
    exact h.sk.st h0 i hi hp.2.2.2.2.2.2.2.2.1

/-- The registers of eight seeds' states are `zmm`, whatever `fast` is. -/
theorem shake34_true (fast : Bool) : shake34I true fast = shake34K := rfl

/-- `shake34`: the first 840 bytes of each output and the sponge's state, and it writes only `vol` and its regions. -/
theorem shake34_ok (hp : (shK w m).pre σ) : WP isa (shake34I w fast) σ fun s' =>
    (shK w m).post σ s' ∧ Keep vol σ s' ∧ Frame (wrs w m σ) σ.mem s'.mem := by
  cases w
  · exact shake34_4 hp
  · exact shake34_8 hp

theorem correctI (σ : State) (hp : (shK w m).pre σ) :
    ∃ t s', Exec isa (shake34I w fast) σ t s' ∧ abiPreserved σ s' ∧ (shK w m).post σ s' := by
  obtain ⟨t, s', he, h, hk, hf⟩ := shake34_ok hp
  exact ⟨t, s', he, abiPreserved_of_exec (by cases w with | false => cases fast <;> lit_decide | true => rw [shake34_true]; lit_decide) he (gprPreserved_of hk (by decide) hf
    (wrs_all hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 fun h0 => (hp.2.2.2.2.2.2.2.2.2 h0).1 _ (by simp))), h⟩

theorem ctI : ConstantTime isa (shK w m).pre (shK w m).pub (shake34I w fast) := by
  have ha : ∀ s₁ s₂, (shK w m).pre s₁ → (shK w m).pre s₂ → (shK w m).pub s₁ s₂ →
      X86_64.Taint.Agree (X86_64.Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .r9]) s₁ s₂ :=
    fun s₁ s₂ h₁ h₂ hq => X86_64.Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, h₁.2.2.2.2.2.2.2.1.trans h₂.2.2.2.2.2.2.2.1.symm]
  cases w
  · cases fast <;> exact VG.Taint.constantTime (A := X86_64.taint) _ ha (by taint_decide)
  · rw [shake34_true]; exact VG.Taint.constantTime (A := X86_64.taint) _ ha (by taint_decide)

/-! ## With the permutation called -/

theorem inline_eq : (shake34 w fast).inline = shake34I w fast := by cases w <;> cases fast <;> rfl

theorem inlineOk : (shake34 w fast).InlineOk = true := by cases w <;> cases fast <;> decide +kernel

/-- What it writes is apart from the 8 bytes below the stack pointer. -/
theorem post_patch (σ b : State) (hv : Mem) (u : Nat → BitVec 64) (hp : (shK w m).pre σ) (hc : Clear (_root_.VG.X86_64.hole (σ.gpr .rsp)) σ)
    (h : (shK w m).post σ b) : (shK w m).post σ (b.patch (_root_.VG.X86_64.hole (σ.gpr .rsp)) hv u) := by
  refine ⟨fun k hk h0 p hp' => ?_, fun h0 => ?_⟩
  · rw [State.patch_mem fun hx => ?_]
    · exact h.1 k hk h0 p hp'
    · exact hc (outR σ w) (by rw [hp.2.1]; simp) _ (Offset.contains_base _ (by omega_using [hk, hp']) (by
        have := nS_le w; omega_using [this, hk, hp'])) hx
  · rw [← h.2 h0]
    refine Vector.ext fun i hi => ?_
    rw [← getElem!_eq _ hi, ← getElem!_eq _ hi, stateAt_lane _ _ hi, stateAt_lane _ _ hi]
    refine Mem.readW_congr fun j hj => State.patch_mem fun hx => ?_
    have hj : j < 8 := hj
    rw [Offset.add_add] at hx
    exact hc (stR σ) (by rw [hp.2.1, mem_ahW h0]; simp) _ (Offset.contains_base _ (by omega_using [hi, hj]) (by omega_using [hi, hj])) hx

theorem correct (σ : State) (hp : (shK w m).clear.pre σ) :
    ∃ t s', Exec isa (shake34 w fast) σ t s' ∧ abiPreserved σ s' ∧ (shK w m).post σ s' :=
  ok_of_inline inlineOk (by rw [inline_eq]; exact correctI) (fun σ b hv u => post_patch σ b hv u) σ hp

theorem ct : ConstantTime isa (shK w m).clear.pre (shK w m).pub (shake34 w fast) :=
  ct_of_inline inlineOk (fun s hs => by
    rw [inline_eq]
    obtain ⟨t, s', he, _⟩ := correctI (w := w) (fast := fast) (m := m) s hs
    exact ⟨t, s', he⟩) (fun _ _ h => h.2.2.2.2.2) (by rw [inline_eq]; exact ctI)

end VG.Proof.Sha3.X86_64.Shake34
