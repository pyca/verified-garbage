module

public import VerifiedGarbage.Impl.Sha3.X86_64.Shake34
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
public import VerifiedGarbage.Proof.MlKem.X86_64.S4Squeeze
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Sha3.Arith
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Avx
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
-/

@[expose] public section

namespace VG.Proof.Sha3.X86_64.Shake34

open VG VG.X86_64 VG.Impl.Sha3.X86_64.Shake34
open VG.Impl.Sha3.X86_64 (at_)
open VG.Impl.Sha3.X86_64.X4 (rcTable permuteN)
open VG.Proof.MlKem.X86_64 hiding ea_at sx_ofNat
open VG.Proof.MlKem (xofByte)
open VG.Proof.Sha3.Seed34 (A0 byteOf_A0 xofByte_A0)
open VG.Spec.Sha3 (bytesAt RC keccakF stateAt xorBytes)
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
/-- Quadword `k` of row `i` of the working space: the states and the round constants. -/
def V (i k : Nat) : BitVec 64 := if i < 50 then (A0 (B σ (4 * (i / 25) + k)))[i % 25]! else RC (i - 50)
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
  rcx : s.gpr .rcx = at' σ 2368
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
    (h1 : Reg.rdi ∉ rs) (h2 : Reg.r9 ∉ rs) (h3 : Reg.rcx ∉ rs) {ws : List Region} (hf : Frame ws s.mem s'.mem)
    (hws : ∀ r ∈ ws, ∃ r' ∈ wrs w m σ, Region.Sub r r') : E w m σ s' :=
  ⟨(h.keep.trans hk).mono fun r hr => (List.mem_append.mp hr).elim id (hrs r),
    h.frame.trans (hf.sub hws), (hk.gpr h1).trans h.rdi, (hk.gpr h3).trans h.rcx, (hk.gpr h2).trans h.r9⟩

theorem E.step {s s' : State} (h : E w m σ s) {rs : List Reg} (hk : Keep rs s s') (hrs : ∀ r ∈ rs, r ∈ vol)
    (h1 : Reg.rdi ∉ rs) (h2 : Reg.r9 ∉ rs) (h3 : Reg.rcx ∉ rs) {ws : List Region} (hf : Frame ws s.mem s'.mem)
    (hws : ∀ r ∈ ws, Region.Sub r (outR σ w) ∨ Region.Sub r (scrR σ)) : E w m σ s' :=
  h.stepW hk hrs h1 h2 h3 hf fun r hr => (hws r hr).elim (fun h => ⟨outR σ w, by simp, h⟩) fun h => ⟨scrR σ, by simp, h⟩

theorem E.keep' {s s' : State} (h : E w m σ s) {rs : List Reg} (hk : Keep rs s s') (hrs : ∀ r ∈ rs, r ∈ vol)
    (h1 : Reg.rdi ∉ rs) (h2 : Reg.r9 ∉ rs) (h3 : Reg.rcx ∉ rs) (hm : s'.mem = s.mem) : E w m σ s' :=
  h.step hk hrs h1 h2 h3 (ws := []) (by rw [hm]; exact Frame.refl _ _) (by simp)

/-! ## The states and the round constants -/

/-- After `args`, with the quadwords `D` of the rows written. -/
structure SI (w : Bool) (m : Nat) (σ : State) (D : Nat → Nat → Prop) (s : State) : Prop where
  e : E w m σ s
  fr : Frame [scrR σ] σ.mem s.mem
  r11 : s.gpr .r11 = σ.gpr .rdi
  r8 : s.gpr .r8 = σ.gpr .rsi
  r10 : s.gpr .r10 = σ.gpr .r8
  rsi : s.gpr .rsi = σ.gpr .rcx
  row : ∀ i < 74, ∀ k < 4, D i k → s.mem.readW (at' σ (32 * i + 8 * k)) 64 = V σ i k

theorem SI.mono {D D' : Nat → Nat → Prop} {s : State} (h : SI w m σ D s) (hd : ∀ i < 74, ∀ k < 4, D' i k → D i k) :
    SI w m σ D' s :=
  ⟨h.e, h.fr, h.r11, h.r8, h.r10, h.rsi, fun i hi k hk h' => h.row i hi k hk (hd i hi k hk h')⟩

theorem SI.regs {D : Nat → Nat → Prop} {s s' : State} (h : SI w m σ D s) (hm : s'.mem = s.mem) (hk : Keep [.rax, .rdx] s s') :
    SI w m σ D s' :=
  ⟨h.e.keep' hk (by decide) (by decide) (by decide) (by decide) hm, by rw [hm]; exact h.fr, (hk.gpr (by decide)).trans h.r11,
    (hk.gpr (by decide)).trans h.r8, (hk.gpr (by decide)).trans h.r10, (hk.gpr (by decide)).trans h.rsi, fun i hi k hk => by rw [hm]; exact h.row i hi k hk⟩

/-- After a write of `n` bytes at `e` of the working space: what it wrote has to be shown, and the rest holds. -/
theorem SI.write {D D' : Nat → Nat → Prop} {s s' : State} (h : SI w m σ D s) {e n : Nat} (hn : e + n ≤ 2368) {v : BitVec (8 * n)}
    (hm : s'.mem = s.mem.writeW (at' σ e) v) (hk : Keep [.rax, .rdx] s s')
    (hd : ∀ i < 74, ∀ k < 4, D' i k → (D i k ∧ (32 * i + 8 * k + 8 ≤ e ∨ e + n ≤ 32 * i + 8 * k)) ∨
      s'.mem.readW (at' σ (32 * i + 8 * k)) 64 = V σ i k) : SI w m σ D' s' := by
  have hf : Frame [⟨at' σ e, n⟩] s.mem s'.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (by
      rw [show 8 * n / 8 = n by omega_using []]; exact Region.contains_self _ _)
  refine ⟨h.e.step hk (by decide) (by decide) (by decide) (by decide) hf (fun r hr => by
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
theorem st_ok (hp : (shK w m).pre σ) {D : Nat → Nat → Prop} {i : Nat} (hi : i < 74) {s : State} (h : SI w m σ D s)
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

theorem rc_ok (hp : (shK w m).pre σ) {s : State} (h : SI w m σ (fun _ _ => False) s) :
    WP isa (.block (rcTable .rdi 50)) s (SI w m σ fun i _ => 50 ≤ i) := by
  refine WP.mono (wp_range_flatMap (M := isa) (fun r s => SI w m σ (fun i _ => 50 ≤ i ∧ i < 50 + r) s) (fun r s hr h => ?_)
    24 (Nat.le_refl _) s (h.mono fun _ _ _ _ h => by omega_using [h])) fun _ h => h.mono fun _ h1 _ _ h2 => ⟨h2, h1⟩
  refine wp_movi64 fun s₁ u₁ => wp_vmovq fun s₂ u₂ => wp_vbcast fun s₃ u₃ =>
    st_ok (i := 50 + r) (Z := fun _ => True) hp (by omega_using [hr])
      (h.regs (u₃.mem.trans (u₂.mem.trans u₁.mem)) ⟨fun g hg => by
        rw [u₃.gpr, u₂.gpr, u₁.other g fun e => hg (by simp [e])], u₃.rd.trans (u₂.rd.trans u₁.rd), u₃.wr.trans (u₂.wr.trans u₁.wr)⟩)
      (fun k hk _ => ?_) fun _ h _ => wp_nil (h.mono fun _ _ _ _ h => by omega_using [h])
  rw [u₃.val k hk, u₂.val 0 (by decide), ite_eq_left rfl, u₁.gpr, V, ifn (by omega_using []), Nat.add_sub_cancel_left]

/-! ## The seeds -/

/-- Lane `i` of a padded seed, by its bytes. -/
theorem lane_A0 {i k : Nat} (hi : i < 25) {v : BitVec 64} (h : ∀ j < 8, v.extractLsb' (8 * j) 8 =
    if 8 * i + j < 34 then (B σ k).getD (8 * i + j) 0 else if 8 * i + j = 34 then 0x1f else if 8 * i + j = 167 then 0x80 else 0) :
    (A0 (B σ k))[i]! = v := by
  refine lane_ext fun j hj => ?_
  rw [h j hj, ← byteOf_A0 (B_length k) (by omega_using [hi, hj]), byteOf_eq _ hi hj, getElem!_eq _ hi]

theorem V_eq {i k : Nat} (h : i < 50) : V σ i k = (A0 (B σ (4 * (i / 25) + k)))[i % 25]! := ifp h _ _

theorem zero_val {i k : Nat} (hi : i < 25) (h5 : 5 ≤ i) (h : i ≠ 20) : (A0 (B σ k))[i]! = 0 :=
  lane_A0 hi fun j hj => by
    rw [ifn (by omega_using [h5]), ifn (by omega_using [h5]), ifn (by omega_using [h, hj])]
    exact BitVec.extractLsb'_zero

/-- The quadwords written after `zero`, the seeds before `K` and, of seed `K`, the lanes before `I`. -/
def AD (w : Bool) (K I : Nat) (i k : Nat) : Prop :=
  50 ≤ i ∨ 4 * (i / 25) + k < nS w ∧ (5 ≤ i % 25 ∧ i % 25 ≠ 20 ∨ 4 * (i / 25) + k < K ∨ 4 * (i / 25) + k = K ∧ i % 25 < I)

theorem zero_ok (hp : (shK w m).pre σ) {g : Nat} (hg : g < 2) {s : State}
    (h : SI w m σ (fun i _ => 50 ≤ i ∨ i < 25 * g ∧ 5 ≤ i % 25 ∧ i % 25 ≠ 20) s) (h0 : ∀ k < 4, q4 s .xmm0 k = 0) :
    WP isa (.block (zero g)) s fun s' =>
      SI w m σ (fun i _ => 50 ≤ i ∨ i < 25 * (g + 1) ∧ 5 ≤ i % 25 ∧ i % 25 ≠ 20) s' ∧ ∀ k < 4, q4 s' .xmm0 k = 0 := by
  rw [show zero g = (List.range 25).flatMap fun i => [Impl.Sha3.X86_64.X4.st .rdi (25 * g + i) .xmm0] from rfl]
  refine WP.mono (wp_range_flatMap (M := isa) (fun n s => SI w m σ (fun i _ => 50 ≤ i ∨ i < 25 * g + n ∧ 5 ≤ i % 25 ∧ i % 25 ≠ 20) s ∧
      ∀ k < 4, q4 s .xmm0 k = 0) (fun n s hn h => ?_) 25 (Nat.le_refl _) s ⟨h, h0⟩) fun _ h => h
  refine st_ok (i := 25 * g + n) (Z := fun _ => 5 ≤ n ∧ n ≠ 20) hp (by omega_using [hg, hn]) h.1 (fun k hk hz => ?_)
    fun s' h' hq => wp_nil ⟨h'.mono fun i hi k hk hd => ?_, fun k hk => by rw [hq, h.2 k hk]⟩
  · rw [h.2 k hk, V_eq (by omega_using [hg, hn]), zero_val (by omega_using []) (by omega_using [hz, hn]) (by omega_using [hz, hn])]
  · omega_using [hd, hg, hn]

/-- A lane of a state stored. -/
theorem sq_ok (hp : (shK w m).pre σ) {D D' : Nat → Nat → Prop} {K i : Nat} (hK : K < nS w) (hi : i < 25) {s : State} (h : SI w m σ D s) {r : Reg}
    (hv : (A0 (B σ K))[i]! = s.gpr r) (hd : ∀ j < 74, ∀ k < 4, D' j k → D j k ∨ j < 50 ∧ 4 * (j / 25) + k = K ∧ j % 25 = i)
    {is : List Instr} {Q : State → Prop} (kont : ∀ s', SI w m σ D' s' → s'.gpr = s.gpr → WP isa (.block is) s' Q) :
    WP isa (.block (.store (at_ .rdi (sOff K i)) r :: is)) s Q := by
  have h8 := nS_le w
  refine wp_store (a := at' σ (sOff K i)) (by rw [ea_at, h.e.rdi])
    (in_scr hp h.e.keep.2.2 (by unfold sOff; omega_using [hi, hK, h8])) fun s' g m r' w' => kont s' ?_ g
  refine h.write (e := sOff K i) (n := 8) (by unfold sOff; omega_using [hi, hK, h8]) m ⟨fun _ _ => by rw [g], r', w'⟩ fun j hj k hk h' => ?_
  by_cases e : j < 50 ∧ 4 * (j / 25) + k = K ∧ j % 25 = i
  · right
    obtain ⟨e1, e2, e3⟩ := e
    rw [show 32 * j + 8 * k = sOff K i by unfold sOff; omega_using [e1, e2, e3, hk], m, Mem.readW_writeW_self64, V_eq e1, e2, e3, hv]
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

theorem absorb_ok (hp : (shK w m).pre σ) {s : State} (h : SI w m σ (fun i _ => 50 ≤ i) s) :
    WP isa (.block (absorb w)) s (SI w m σ fun i k => 50 ≤ i ∨ 4 * (i / 25) + k < nS w) := by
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

/-- The padded seeds and the round constants, with the flags of the comparison of `idle` with 5. -/
theorem seeds_ok (hp : (shK w m).pre σ) : WP isa (.block (args ++ rcTable .rdi 50 ++ absorb w ++
      ([.mov .r11 (.reg .r10), .alu .cmp .r9 (.imm 5)] : List Instr))) σ
    fun s => ((E w m σ s ∧ ∀ i < 74, ∀ k < 4, (50 ≤ i ∨ 4 * (i / 25) + k < nS w) → s.mem.readW (at' σ (32 * i + 8 * k)) 64 = V σ i k) ∧
      s.gpr .r11 = σ.gpr .r8 ∧ s.gpr .r8 = σ.gpr .rsi ∧ s.gpr .rsi = σ.gpr .rcx ∧ Frame [scrR σ] σ.mem s.mem) ∧ s.zf = some (decide (m = 0)) := by
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (WP.keep [.r11, .r10, .r8, .rdi, .rsi, .rcx] (Q := fun s => s.mem = σ.mem ∧ s.gpr .r11 = σ.gpr .rdi ∧ s.gpr .r10 = σ.gpr .r8 ∧
      s.gpr .r8 = σ.gpr .rsi ∧ s.gpr .rdi = σ.gpr .rdx ∧ s.gpr .rsi = σ.gpr .rcx ∧ s.gpr .rcx = at' σ 2368)
    (by unfold args; xrun; rfl) (writesOnly_of (by rfl)))
    fun s ⟨⟨hm, h11, h10, h8, hdi, hsi, hcx⟩, hk⟩ => ?_
  refine WP.mono (rc_ok hp ⟨⟨hk.mono (by decide), by rw [hm]; exact Frame.refl _ _, hdi, hcx, hk.gpr (by decide)⟩,
    by rw [hm]; exact Frame.refl _ _, h11, h8, h10, hsi,
    fun _ _ _ _ h => h.elim⟩) fun s₁ h₁ => ?_
  refine WP.mono (absorb_ok hp h₁) fun s₂ h₂ => wp_mov fun s₃ u₃ => WP.cons rfl (wp_nil ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩)
  · exact h₂.e.keep' (rs := [.r11]) ⟨fun g hg => u₃.other g (by simpa using hg), u₃.rd, u₃.wr⟩ (by decide) (by decide) (by decide) (by decide) u₃.mem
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
  rc : ∀ r < 24, ∀ k < 4, s.mem.readW (at' σ (1600 + (32 * r + 8 * k))) 64 = RC r
  lanes : ∀ k < nS w, ∀ i < 25, s.mem.readW (at' σ (sOff k i)) 64 = F k i
  out : ∀ k < nS w, k ≠ 0 ∨ m = 0 → ∀ p < 840, D k p → s.mem (oB σ k p) = xofByte (B σ k) p
  st : m ≠ 0 → ∀ i < 25, L i → s.mem.readW (σ.gpr .rcx + BitVec.ofNat 64 (8 * i)) 64 = (Z σ m m)[i]!

variable {F F' : Nat → Nat → BitVec 64} {D D' : Nat → Nat → Prop} {L L' : Nat → Prop}

theorem SQ.mono {s : State} (h : SQ w m σ F D L s) (hF : ∀ k < nS w, ∀ i < 25, F k i = F' k i)
    (hd : ∀ k < nS w, ∀ p < 840, D' k p → D k p) (hL : ∀ i < 25, L' i → L i) : SQ w m σ F' D' L' s :=
  ⟨h.e, h.rc, fun k hk i hi => (h.lanes k hk i hi).trans (hF k hk i hi), fun k hk h0 p hp h' => h.out k hk h0 p hp (hd k hk p hp h'),
    fun h0 i hi h' => h.st h0 i hi (hL i hi h')⟩

theorem SQ.regs {s s' : State} (h : SQ w m σ F D L s) (hm : s'.mem = s.mem) {rs : List Reg} (hk : Keep rs s s')
    (hrs : ∀ r ∈ rs, r ∈ [Reg.rax, .rdx, .rsi, .r8, .r10, .r11]) : SQ w m σ F D L s' :=
  ⟨h.e.keep' (hk.mono hrs) (by decide) (by decide) (by decide) (by decide) hm, by rw [hm]; exact h.rc, by rw [hm]; exact h.lanes,
    by rw [hm]; exact h.out, by rw [hm]; exact h.st⟩

theorem out_scr (hp : (shK w m).pre σ) {a n b k : Nat} (h : a + n ≤ 840 * nS w) (h' : b + k ≤ 2368) :
    Region.Disjoint ⟨σ.gpr .rsi + BitVec.ofNat 64 a, n⟩ ⟨at' σ b, k⟩ :=
  (hp.2.2.2.2.1.sub_left (Offset.sub_base _ h)).sub_right (Offset.sub_base _ h')

theorem scr_st (hp : (shK w m).pre σ) (h0 : m ≠ 0) {b k i : Nat} (h' : b + k ≤ 2368) (hi : i < 25) :
    Region.Disjoint ⟨at' σ b, k⟩ ⟨σ.gpr .rcx + BitVec.ofNat 64 (8 * i), 8⟩ :=
  (((hp.2.2.2.2.2.2.2.2.2 h0).1 (scrR σ) (by simp)).sub_left (Offset.sub_base _ h')).sub_right (Offset.sub_base _ (by omega_using [hi]))

/-- After writes to the working space that leave the round constants. -/
theorem SQ.scr (hp : (shK w m).pre σ) {s s' : State} (h : SQ w m σ F D L s) {rs : List Reg} (hk : Keep rs s s')
    (hrs : ∀ r ∈ rs, r ∈ [Reg.rax, .rdx, .rsi, .r8, .r10, .r11]) {ws : List (Nat × Nat)}
    (hf : Frame (ws.map fun x => ⟨at' σ x.1, x.2⟩) s.mem s'.mem) (hws : ∀ x ∈ ws, x.1 + x.2 ≤ 1600)
    (hl : ∀ k < nS w, ∀ i < 25, s'.mem.readW (at' σ (sOff k i)) 64 = F' k i) : SQ w m σ F' D L s' := by
  refine ⟨h.e.step (hk.mono hrs) (by decide) (by decide) (by decide) (by decide) hf fun r hr => ?_, fun r hr k hk' => ?_, hl,
    fun k hk' h0 p hp' hd => ?_, fun h0 i hi hL => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    have := hws x hx
    exact .inr (Offset.sub_base _ (by omega_using [this]))
  · rw [hf.readW (Region.contains_self _ _) (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have := hws x hx
      exact Offset.disjoint _ (by omega_using [this]) (by omega_using [hr, hk']) (by omega_using [this])) (by decide)]
    exact h.rc r hr k hk'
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
  refine ⟨⟨h.e.stepW hk (by decide) (by decide) (by decide) (by decide) hf (fun r hr => ⟨stR σ, by rw [wrs, mem_ahW h0]; simp, by
      rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (by omega_using [hI])⟩), fun r hr k hk' => ?_, fun k hk' i hi => ?_,
    fun k hk' h1 p hp' hd => ?_, fun _ i hi hL => ?_⟩, (hk.gpr (by decide)).trans hsi, (hk₀.trans hk).mono (by simp)⟩
  · rw [far (by omega_using [hr, hk'])]; exact h.rc r hr k hk'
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
    (k _ ⟨fun i hi => ?_, fun r hr i _ => ?_, by simp, by simp, by simp, by simp⟩)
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

/-- `permute4 fast`, or `permute8R`. -/
theorem perm_ok (hp : (shK w m).pre σ) {S : Nat → Spec.Sha3.State} {s : State} (h : SQ w m σ (lns S) D L s) (hsi : s.gpr .rsi = at' σ 800)
    (hdx : s.gpr .rdx = at' σ 1600) :
    WP isa (permuteN w fast) s fun s' => SQ w m σ (lns fun k => keccakF (S k)) D L s' ∧ Keep [.rdx] s s' := by
  have hw := h.e.keep.2.2
  have hpre : Pre4 s (σ.gpr .rdx) (at' σ 800) (at' σ 1600) :=
    ⟨fun i _ => in_scr hp hw (by omega_arith), fun i _ => by rw [at'_add]; exact in_scr hp hw (by omega_arith),
      fun r _ => by rw [at'_add]; exact in_scr' hp hw (by omega_arith),
      Offset.base_disjoint _ (by decide) (by decide), Offset.base_disjoint _ (by decide) (by decide),
      Offset.disjoint _ (by decide) (by decide) (by decide), fun r hr k hk => by rw [la_at']; exact h.rc r hr k hk⟩
  have hl0 : Lanes4 s.mem (σ.gpr .rdx) fun k => S k := fun i hi k hk => by
    rw [la_lo hk]; exact h.lanes k (by cases w <;> simp only [nS, Bool.cond_true, Bool.cond_false] <;> omega_using [hk]) i hi
  have fin : ∀ s', Frame [⟨σ.gpr .rdx, 800⟩, ⟨at' σ 800, 800⟩] s.mem s'.mem → Keep [.rdx] s s' →
      (∀ k < nS w, ∀ i < 25, s'.mem.readW (at' σ (sOff k i)) 64 = (keccakF (S k))[i]!) → SQ w m σ (lns fun k => keccakF (S k)) D L s' :=
    fun s' hf hk hl => h.scr hp hk (by decide) (ws := [(0, 800), (800, 800)]) (by simpa [at'] using hf) (by decide) hl
  cases w
  · refine WP.mono (WP.keep [.rdx] (permute4_ok hpre h.e.rdi hsi hdx (by rw [h.e.rcx, at'_add]) hl0 fast) (writesOnly_of (by cases fast <;> lit_decide)))
      fun s' ⟨⟨hl, hf, _⟩, hk⟩ => ⟨fin s' hf hk fun k hk i hi => ?_, hk⟩
    have hk : k < 4 := hk
    rw [← la_lo hk]
    exact hl i hi k hk
  · have hl1 : Lanes4 s.mem (at' σ 800) fun k => S (k + 4) := fun i hi k hk => by
      rw [la_hi hk]; exact h.lanes (k + 4) (show k + 4 < 8 by omega_using [hk]) i hi
    refine WP.mono (WP.keep [.rdx] (X4R.permute8R_ok hpre h.e.rdi hsi hdx (by rw [h.e.rcx, at'_add]) hl0 hl1) (writesOnly_of (by change (permuteN true).allInstrs (writesIn [.rdx]) = true; lit_decide)))
      fun s' ⟨⟨hl, hl', hf, _⟩, hk⟩ => ⟨fin s' hf hk fun k hk i hi => ?_, hk⟩
    have hk : k < 8 := hk
    by_cases h4 : k < 4
    · rw [← la_lo h4]
      exact hl i hi k h4
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega_using [h4]⟩
      rw [← la_hi (by omega_using [hk])]
      exact hl' i hi j (by omega_using [hk])

theorem perms_ok (hp : (shK w m).pre σ) {S : Nat → Spec.Sha3.State} {s : State} (h : SQ w m σ (lns S) D L s) :
    WP isa (perms (permuteN w fast)) s fun s' => SQ w m σ (lns fun k => keccakF (S k)) D L s' ∧ Keep [.rax, .rdx] s s' := by
  refine WP.seq (WP.mono (WP.keep [.rax, .rsi, .rdx] (Q := fun t => t.mem = s.mem ∧ t.gpr .rax = s.gpr .rsi ∧ t.gpr .rsi = s.gpr .rdi + BitVec.ofNat 64 800 ∧
      t.gpr .rdx = s.gpr .rdi + BitVec.ofNat 64 1600) (by xrun; exact ⟨rfl, rfl⟩) (writesOnly_of (by rfl))) fun s₁ ⟨⟨hm, hax, hsi, hdx⟩, hk⟩ => ?_)
  refine WP.seq (WP.mono (perm_ok hp (h.regs hm hk (by decide)) (by rw [hsi, h.e.rdi]) (by rw [hdx, h.e.rdi])) fun s₂ ⟨h₂, k₂⟩ => ?_)
  refine wp_mov fun s₃ u₃ => wp_nil ⟨h₂.regs u₃.mem (rs := [.rsi]) ⟨fun g hg => u₃.other g (by simpa using hg), u₃.rd, u₃.wr⟩ (by decide),
    fun g hg => ?_, u₃.rd.trans (k₂.2.1.trans hk.2.1), u₃.wr.trans (k₂.2.2.trans hk.2.2)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
  by_cases e : g = .rsi
  · rw [e, u₃.gpr, k₂.gpr (by decide), hax]
  · rw [u₃.other g e, k₂.gpr (by simpa using hg.2), hk.gpr (by simp [hg, e])]

/-- The bytes written with the blocks before `n`, and of block `n` those of the states of the groups before `G`. -/
def OD (n G k p : Nat) : Prop := p < 168 * n ∨ p < 168 * n + 168 ∧ k < 4 * G

theorem nS_nG (w : Bool) : nS w = 4 * nG w := by cases w <;> rfl

theorem ext_step (hp : (shK w m).pre σ) {n G : Nat} (hn : n < 5) (hG : G < nG w) {s₀ s : State}
    (h8 : s₀.gpr .r8 = σ.gpr .rsi + BitVec.ofNat 64 (168 * n)) (h : SQ w m σ (lns (S σ m (n + 1))) (OD n G) L s ∧ Keep [.rax] s₀ s) :
    WP isa (.block (Impl.Sha3.X86_64.X4.unzip4 .rdi .r8 (800 * G) (3360 * G) 840 5)) s fun s' =>
      SQ w m σ (lns (S σ m (n + 1))) (OD n (G + 1)) L s' ∧ Keep [.rax] s₀ s' := by
  obtain ⟨h, hk₀⟩ := h
  have hw := h.e.keep.2.2
  have h8' := nS_le w
  have hS := nS_nG w
  have hR : ∀ r ∈ unzipR (σ.gpr .rsi) (3360 * G + 168 * n) 840 (4 * 5 + 1), ∃ k < 4, r = ⟨σ.gpr .rsi + BitVec.ofNat 64 (3360 * G + 168 * n + 840 * k), 168⟩ :=
    fun r hr => by
      simp only [unzipR, List.mem_map, List.mem_range] at hr
      obtain ⟨k, hk, rfl⟩ := hr
      exact ⟨k, hk, rfl⟩
  have pre : UnzPre s (σ.gpr .rdx) (σ.gpr .rsi) (800 * G) (3360 * G + 168 * n) 840 (4 * 5 + 1) fun k i => (S σ m (n + 1) (4 * G + k))[i]! := by
    refine ⟨fun i hi k hk => ?_, fun i hi => in_scr' hp hw (by omega_using [hi, hG, hS, h8']), fun k hk a m hm => ?_, fun r hr => ?_,
      by decide, by omega_using [hn, hG, hS, h8'], by omega_using [hG, hS, h8']⟩
    · rw [show 800 * G + (32 * i + 8 * k) = sOff (4 * G + k) i by unfold sOff; omega_using [hk]]
      exact h.lanes _ (by omega_using [hk, hG, hS]) i (by omega_using [hi])
    · exact ⟨outR σ w, by rw [hw, hp.2.1]; simp, Offset.contains_base _ (by omega_using [hm, hk, hn, hG, hS]) (by omega_using [hm, hk, hn, hG, hS, h8'])⟩
    · obtain ⟨k, hk, rfl⟩ := hR r hr
      exact (out_scr hp (by omega_using [hk, hn, hG, hS]) (by omega_using [hG, hS, h8'])).symm
  refine WP.mono (unzip4_ok pre (by decide) (by decide) (fun x => by rw [h.e.rdi]) fun x => by
    rw [hk₀.gpr (by decide), h8, Offset.add_add, show 168 * n + (3360 * G + x) = 3360 * G + 168 * n + x by omega_using []]) fun s' u => ?_
  have hk : Keep [.rax] s s' := ⟨fun r hr => u.gpr r (by simpa using hr), u.rd, u.wr⟩
  have hs : ∀ {a}, a + 8 ≤ 2368 → s'.mem.readW (at' σ a) 64 = s.mem.readW (at' σ a) 64 := fun ha =>
    u.fr.readW (Region.contains_self _ _) (fun r hr => by
      obtain ⟨k, hk, rfl⟩ := hR r hr
      exact (out_scr hp (by omega_using [hk, hn, hG, hS]) ha).symm) (by decide)
  refine ⟨⟨h.e.step hk (by decide) (by decide) (by decide) (by decide) u.fr (fun r hr => by
      obtain ⟨k, hk, rfl⟩ := hR r hr
      exact .inl (Offset.sub_base _ (by omega_using [hk, hn, hG, hS]))),
    fun r hr k hk => by rw [hs (by omega_using [hr, hk])]; exact h.rc r hr k hk,
    fun k hk i hi => by rw [hs (by unfold sOff; omega_using [hk, hi, h8'])]; exact h.lanes k hk i hi, fun k hk h0 p hp' hc => ?_, fun h0 i hi hL => ?_⟩,
    (hk₀.trans hk).mono (by simp)⟩
  · by_cases e : (4 * G ≤ k ∧ k < 4 * G + 4) ∧ 168 * n ≤ p ∧ p < 168 * n + 168
    · obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := e
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h₁
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h₃
      rw [oB, show 840 * (4 * G + j) + (168 * n + q) = 3360 * G + 168 * n + (840 * j + q) by omega_using [],
        u.byte (by omega_using [h₂]) (by omega_using [h₄]) trivial, xofByte_A0 (B_length _) (by omega_using [h₄]), S_seed h0]
      rfl
    · rw [oB, u.old (by decide) (by omega_using [hn, hG, hS, h8']) (by omega_using [hk, hp', h8']) fun j hj => by omega_using [e, hj, hp', hn]]
      exact h.out k hk h0 p hp' (by unfold OD at hc ⊢; omega_using [hc, e])
  · rw [u.fr.readW (Region.contains_self _ _) (fun r hr => by
      obtain ⟨k, hk, rfl⟩ := hR r hr
      exact ((((hp.2.2.2.2.2.2.2.2.2 h0).1 (outR σ w) (by simp)).sub_left (Offset.sub_base _ (by omega_using [hk, hn, hG, hS]))).sub_right
        (Offset.sub_base _ (by omega_using [hi]))).symm) (by decide)]
    exact h.st h0 i hi hL

theorem ext_ok (hp : (shK w m).pre σ) {n : Nat} (hn : n < 5) {s : State}
    (h : SQ w m σ (lns (S σ m (n + 1))) (fun _ p => p < 168 * n) L s) (h8 : s.gpr .r8 = σ.gpr .rsi + BitVec.ofNat 64 (168 * n)) :
    WP isa (.block (extract w)) s fun s' => SQ w m σ (lns (S σ m (n + 1))) (fun _ p => p < 168 * (n + 1)) L s' ∧ Keep [.rax] s s' :=
  WP.mono (wp_range_flatMap (M := isa) (fun G s' => SQ w m σ (lns (S σ m (n + 1))) (OD n G) L s' ∧ Keep [.rax] s s')
    (fun _ _ hG h => ext_step hp hn hG h8 h) (nG w) (Nat.le_refl _) s ⟨h.mono (fun _ _ _ _ => rfl) (fun _ _ _ _ h => by
      unfold OD at h; omega_using [h]) fun _ _ h => h, Keep.refl _ _⟩) fun _ h =>
      ⟨h.1.mono (fun _ _ _ _ => rfl) (fun _ hk _ _ h => by unfold OD; rw [nS_nG] at hk; omega_using [h, hk]) fun _ _ h => h, h.2⟩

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

theorem block_ok (hp : (shK w m).pre σ) {n : Nat} (hn : n < 5) {s : State} (h : IB w m σ n s) (h10 : s.gpr .r10 = BitVec.ofNat 64 (5 - n)) :
    WP isa (block w (permuteN w fast)) s fun s' => IB w m σ (n + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 - 1 ∧ s'.zf = some (s.gpr .r10 - 1 == 0) := by
  have hm5 := hp.2.2.2.2.2.2.2.2.1
  refine WP.seq (cmp_ok hp (a := 5 - n) (by omega_using []) h.sq.e.r9 h10 fun s₁ g₁ m₁ r₁ w₁ ea _ => wp_nil ?_)
  have k₁ : Keep [] s s₁ := ⟨fun _ _ => by rw [g₁], r₁, w₁⟩
  have h₁ := h.sq.regs m₁ k₁ (by decide)
  -- The block absorbed.
  have hx : WP isa (.ite .a (.block (xorBlock ++ ([.alu .add .r11 (.imm 136)] : List Instr))) (.block [])) s₁ fun t =>
      SQ w m σ (lns (Y σ m n)) (fun _ p => p < 168 * n) (fun _ => m ≤ n) t ∧ Keep [.r11] s₁ t ∧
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
      SQ w m σ (lns (S σ m (n + 1))) (fun _ p => p < 168 * (n + 1)) (fun _ => m ≤ n + 1) t ∧ Keep [.rax] s₇ t := by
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
    refine ⟨he, fun r hr' k hk => ?_, fun k hk i hi => ?_, fun _ _ _ _ _ h => h.elim, fun h0 _ _ h => absurd (Nat.le_zero.mp h) h0⟩
    · rw [show 1600 + (32 * r + 8 * k) = 32 * (50 + r) + 8 * k by omega_using [], hr (50 + r) (by omega_using [hr']) k hk (.inl (by omega_using [])),
        V, ifn (by omega_using []), Nat.add_sub_cancel_left]
    · have e := hr (25 * (k / 4) + i) (by omega_using [hk, hi, h8]) (k % 4) (by omega_using []) (.inr (by omega_using [hk, hi]))
      rw [show 32 * (25 * (k / 4) + i) + 8 * (k % 4) = sOff k i by unfold sOff; omega_using [], V_eq (by omega_using [hk, hi, h8]),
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

/-- `shake34`: the first 840 bytes of each output and the sponge's state, and it writes only `vol` and its regions. -/
theorem shake34_ok (hp : (shK w m).pre σ) : WP isa (shake34I w fast) σ fun s' =>
    (shK w m).post σ s' ∧ Keep vol σ s' ∧ Frame (wrs w m σ) σ.mem s'.mem := by
  refine WP.seq (WP.mono (setup_ok hp) fun s₀ ⟨h₀, h10⟩ => ?_)
  refine WP.seq (wp_countdown (N := 5) (cnt := .r10) (by decide) (by decide) (IB w m σ) (fun n hn s h hc => block_ok hp hn h hc) (fun s h => ?_)
    (s := s₀) h₀ h10)
  refine WP.mono (vz_ok s) fun s' ⟨hm, hk⟩ => ⟨⟨fun k hk' h0 p hp' => ?_, fun h0 => ?_⟩, (h.sq.e.keep.trans hk).mono (by simp), by rw [hm]; exact h.sq.e.frame⟩
  · rw [hm]; exact h.sq.out k hk' h0 p hp' hp'
  · rw [hm, ← Z_abs h0]
    refine Vector.ext fun i hi => ?_
    rw [← getElem!_eq _ hi, ← getElem!_eq _ hi, stateAt_lane _ _ hi]
    exact h.sq.st h0 i hi hp.2.2.2.2.2.2.2.2.1

/-- Eight seeds are permuted with `permute8R`, whatever `fast` is. -/
theorem shake34_true (fast : Bool) : shake34I true fast = shake34I true := rfl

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
