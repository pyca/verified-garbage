module

public import VerifiedGarbage.Impl.Sha3.X86_64.Shake66
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
public import VerifiedGarbage.Proof.MlKem.X86_64.S4Squeeze
public import VerifiedGarbage.Proof.Sha3.Seed66
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Sha3.Arith
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
meta import VerifiedGarbage.Impl.Sha3.X86_64.Shake66
meta import VerifiedGarbage.Proof.MlKem.X86_64.S4Squeeze
meta import VerifiedGarbage.Proof.Sha3.Seed66
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Sha3.Arith
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly

/-!
# SHAKE256 of four or eight seeds of 66 bytes at once: x86-64 with AVX2 or AVX-512

The proof of `Shake34.lean`, with the seeds, the rate and the output of
SHAKE256 (`Seed66.lean`). `setup_ok`: the states hold the padded seeds, and the table the round
constants (`SI`, with the quadwords of the rows of 32 bytes written so far).
Each iteration of the loop permutes the states and copies a block of each to
its output (`SQ`).
-/

@[expose] public section

namespace VG.Proof.Sha3.X86_64.Shake66

open VG VG.X86_64 VG.Impl.Sha3.X86_64.Shake66
open VG.Impl.Sha3.X86_64.Shake34 (nS nG sOff args zero)
open VG.Impl.Sha3.X86_64 (at_)
open VG.Impl.Sha3.X86_64.X4 (rcTable permuteN)
open VG.Proof.MlKem.X86_64 hiding ea_at sx_ofNat
open VG.Proof.Sha3.Seed66 (A0 byteOf_A0 sByte sByte_A0)
open VG.Spec.Sha3 (bytesAt RC keccakF)
open VG.Proof.Sha3 (iterF iterF_succ byteOf byteOf_eq getElem!_eq)
open VG.Proof.Sha3.X86_64 (ea_at wp_mov wp_movm wp_movi64 wp_store wp_nil wp_addi wp_subi wp_mov32i)
open VG.Proof.Sha3.X86_64.X4 (q4 la Lanes4 Pre4 permute4_ok wp_vmovq wp_vbcast wp_vst wp_vxor readW_write256 q4_ymm lane_ext UnzPre unzipR unzip4_ok)
open VG.Proof.MlKem.X86_64.S4 (sx_ofNat wb_in wb_out)

/-- `shake66I w(seeds = rdi, out = rsi, scratch = rdx)`. -/
def shK (w : Bool) : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rdi, 66 * nS w⟩] ∧ s.wr = [⟨s.gpr .rsi, 680 * nS w⟩, ⟨s.gpr .rdx, 2368⟩] ∧
    Region.Disjoint ⟨s.gpr .rdi, 66 * nS w⟩ ⟨s.gpr .rsi, 680 * nS w⟩ ∧ Region.Disjoint ⟨s.gpr .rdi, 66 * nS w⟩ ⟨s.gpr .rdx, 2368⟩ ∧
    Region.Disjoint ⟨s.gpr .rsi, 680 * nS w⟩ ⟨s.gpr .rdx, 2368⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rsi, 680 * nS w⟩ ∧ (retR s).Disjoint ⟨s.gpr .rdx, 2368⟩
  post s s' := ∀ k < nS w, ∀ p < 680, s'.mem (s.gpr .rsi + BitVec.ofNat 64 (680 * k + p)) =
    sByte (bytesAt s.mem (s.gpr .rdi + BitVec.ofNat 64 (66 * k)) 66) p
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rsp = s₂.gpr .rsp

section
variable (σ : State)
/-- `scratch + off`. -/
abbrev at' (off : Nat) : Addr := σ.gpr .rdx + BitVec.ofNat 64 off
abbrev scrR : Region := ⟨σ.gpr .rdx, 2368⟩
abbrev outR (w : Bool) : Region := ⟨σ.gpr .rsi, 680 * nS w⟩
/-- Seed `k`. -/
abbrev B (k : Nat) : List Byte := bytesAt σ.mem (σ.gpr .rdi + BitVec.ofNat 64 (66 * k)) 66
/-- Quadword `k` of row `i` of the working space: the states and the round constants. -/
def V (i k : Nat) : BitVec 64 := if i < 50 then (A0 (B σ (4 * (i / 25) + k)))[i % 25]! else RC (i - 50)
end

/-- The registers it may change. -/
abbrev vol : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

/-- What holds from `args` on. -/
structure E (w : Bool) (σ s : State) : Prop where
  keep : Keep vol σ s
  frame : Frame [outR σ w, scrR σ] σ.mem s.mem
  rdi : s.gpr .rdi = σ.gpr .rdx
  rsi : s.gpr .rsi = at' σ 800
  rcx : s.gpr .rcx = at' σ 2368

variable {σ : State} {w fast : Bool}

theorem nS_le (w : Bool) : nS w ≤ 8 := by cases w <;> decide

theorem B_length (k : Nat) : (B σ k).length = 66 := VG.Proof.Sha3.bytesAt_length _ _ _

theorem at'_add (a b : Nat) : at' σ a + BitVec.ofNat 64 b = at' σ (a + b) := Offset.add_add _ _ _

theorem la_at' (a i k : Nat) : la (at' σ a) i k = at' σ (a + (32 * i + 8 * k)) := at'_add _ _

theorem in_scr (hp : (shK w).pre σ) {s : State} (hw : s.wr = σ.wr) {a n : Nat} (h : a + n ≤ 2368) :
    InRegions s.wr (at' σ a) n :=
  ⟨scrR σ, by rw [hw, hp.2.1]; simp, Offset.contains_base _ h (by omega_using [h])⟩

theorem in_scr' (hp : (shK w).pre σ) {s : State} (hw : s.wr = σ.wr) {a n : Nat} (h : a + n ≤ 2368) :
    InRegions (s.rd ++ s.wr) (at' σ a) n := (in_scr hp hw h).imp fun _ h => ⟨List.mem_append_right _ h.1, h.2⟩

theorem E.step {s s' : State} (h : E w σ s) {rs : List Reg} (hk : Keep rs s s') (hrs : ∀ r ∈ rs, r ∈ vol)
    (h1 : Reg.rdi ∉ rs) (h2 : Reg.rsi ∉ rs) (h3 : Reg.rcx ∉ rs) {ws : List Region} (hf : Frame ws s.mem s'.mem)
    (hws : ∀ r ∈ ws, Region.Sub r (outR σ w) ∨ Region.Sub r (scrR σ)) : E w σ s' :=
  ⟨(h.keep.trans hk).mono fun r hr => (List.mem_append.mp hr).elim id (hrs r),
    h.frame.trans (hf.sub fun r hr => (hws r hr).elim (fun h => ⟨outR σ w, by simp, h⟩) fun h => ⟨scrR σ, by simp, h⟩),
    (hk.gpr h1).trans h.rdi, (hk.gpr h2).trans h.rsi, (hk.gpr h3).trans h.rcx⟩

theorem E.keep' {s s' : State} (h : E w σ s) {rs : List Reg} (hk : Keep rs s s') (hrs : ∀ r ∈ rs, r ∈ vol)
    (h1 : Reg.rdi ∉ rs) (h2 : Reg.rsi ∉ rs) (h3 : Reg.rcx ∉ rs) (hm : s'.mem = s.mem) : E w σ s' :=
  h.step hk hrs h1 h2 h3 (ws := []) (by rw [hm]; exact Frame.refl _ _) (by simp)

/-! ## The states and the round constants -/

/-- After `args`, with the quadwords `D` of the rows written. -/
structure SI (w : Bool) (σ : State) (D : Nat → Nat → Prop) (s : State) : Prop where
  e : E w σ s
  r11 : s.gpr .r11 = σ.gpr .rdi
  r8 : s.gpr .r8 = σ.gpr .rsi
  row : ∀ i < 74, ∀ k < 4, D i k → s.mem.readW (at' σ (32 * i + 8 * k)) 64 = V σ i k

theorem SI.mono {D D' : Nat → Nat → Prop} {s : State} (h : SI w σ D s) (hd : ∀ i < 74, ∀ k < 4, D' i k → D i k) :
    SI w σ D' s :=
  ⟨h.e, h.r11, h.r8, fun i hi k hk h' => h.row i hi k hk (hd i hi k hk h')⟩

theorem SI.regs {D : Nat → Nat → Prop} {s s' : State} (h : SI w σ D s) (hm : s'.mem = s.mem) (hk : Keep [.rax, .rdx] s s') :
    SI w σ D s' :=
  ⟨h.e.keep' hk (by decide) (by decide) (by decide) (by decide) hm, (hk.gpr (by decide)).trans h.r11,
    (hk.gpr (by decide)).trans h.r8, fun i hi k hk => by rw [hm]; exact h.row i hi k hk⟩

/-- After a write of `n` bytes at `e` of the working space: what it wrote has to be shown, and the rest holds. -/
theorem SI.write {D D' : Nat → Nat → Prop} {s s' : State} (h : SI w σ D s) {e n : Nat} (hn : e + n ≤ 2368) {v : BitVec (8 * n)}
    (hm : s'.mem = s.mem.writeW (at' σ e) v) (hk : Keep [.rax, .rdx] s s')
    (hd : ∀ i < 74, ∀ k < 4, D' i k → (D i k ∧ (32 * i + 8 * k + 8 ≤ e ∨ e + n ≤ 32 * i + 8 * k)) ∨
      s'.mem.readW (at' σ (32 * i + 8 * k)) 64 = V σ i k) : SI w σ D' s' := by
  have hf : Frame [⟨at' σ e, n⟩] s.mem s'.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (by
      rw [show 8 * n / 8 = n by omega_using []]; exact Region.contains_self _ _)
  refine ⟨h.e.step hk (by decide) (by decide) (by decide) (by decide) hf (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact .inr (Offset.sub_base _ (by omega_using [hn]))),
    (hk.gpr (by decide)).trans h.r11, (hk.gpr (by decide)).trans h.r8, fun i hi k hk' h' => ?_⟩
  rcases hd i hi k hk' h' with ⟨h1, ho⟩ | h1
  · rw [hf.readW (Region.contains_self _ _) (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact Offset.disjoint _ (by omega_using [ho]) (by omega_using [hi, hk']) (by omega_using [hn]))
      (by decide)]
    exact h.row i hi k hk' h1
  · exact h1

/-- A row stored from `ymm0`. -/
theorem st_ok (hp : (shK w).pre σ) {D : Nat → Nat → Prop} {i : Nat} (hi : i < 74) {s : State} (h : SI w σ D s)
    {Z : Nat → Prop} (hv : ∀ k < 4, Z k → q4 s .xmm0 k = V σ i k) {is : List Instr} {Q : State → Prop}
    (kont : ∀ s', SI w σ (fun j k => j ≠ i ∧ D j k ∨ j = i ∧ Z k) s' → (∀ k, q4 s' .xmm0 k = q4 s .xmm0 k) → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.Sha3.X86_64.X4.st .rdi i .xmm0 :: is)) s Q := by
  refine wp_vst (a := at' σ (32 * i)) (by rw [ea_at, h.e.rdi])
    (in_scr hp h.e.keep.2.2 (by omega_using [hi])) fun s' g q m r w' => kont s' ?_ fun k => q _ _
  refine h.write (e := 32 * i) (n := 32) (by omega_using [hi]) m ⟨fun _ _ => by rw [g], r, w'⟩ fun j hj k hk hd => ?_
  rcases hd with ⟨hne, hd⟩ | ⟨rfl, hz⟩
  · exact .inl ⟨hd, by omega_using [hk, hne]⟩
  · right
    rw [at', ← Offset.add_add, m, readW_write256 _ _ _ hk, q4_ymm _ _ hk, hv k hk hz]

theorem rc_ok (hp : (shK w).pre σ) {s : State} (h : SI w σ (fun _ _ => False) s) :
    WP isa (.block (rcTable .rdi 50)) s (SI w σ fun i _ => 50 ≤ i) := by
  refine WP.mono (wp_range_flatMap (M := isa) (fun r s => SI w σ (fun i _ => 50 ≤ i ∧ i < 50 + r) s) (fun r s hr h => ?_)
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
    if 8 * i + j < 66 then (B σ k).getD (8 * i + j) 0 else if 8 * i + j = 66 then 0x1f else if 8 * i + j = 135 then 0x80 else 0) :
    (A0 (B σ k))[i]! = v := by
  refine lane_ext fun j hj => ?_
  rw [h j hj, ← byteOf_A0 (B_length k) (by omega_using [hi, hj]), byteOf_eq _ hi hj, getElem!_eq _ hi]

theorem V_eq {i k : Nat} (h : i < 50) : V σ i k = (A0 (B σ (4 * (i / 25) + k)))[i % 25]! := ifp h _ _

theorem zero_val {i k : Nat} (hi : i < 25) (h5 : 9 ≤ i) (h : i ≠ 16) : (A0 (B σ k))[i]! = 0 :=
  lane_A0 hi fun j hj => by
    rw [ifn (by omega_using [h5]), ifn (by omega_using [h5]), ifn (by omega_using [h, hj])]
    exact BitVec.extractLsb'_zero

/-- The quadwords written after `zero`, the seeds before `K` and, of seed `K`, the lanes before `I`. -/
def AD (w : Bool) (K I : Nat) (i k : Nat) : Prop :=
  50 ≤ i ∨ 4 * (i / 25) + k < nS w ∧ (9 ≤ i % 25 ∧ i % 25 ≠ 16 ∨ 4 * (i / 25) + k < K ∨ 4 * (i / 25) + k = K ∧ i % 25 < I)

theorem zero_ok (hp : (shK w).pre σ) {g : Nat} (hg : g < 2) {s : State}
    (h : SI w σ (fun i _ => 50 ≤ i ∨ i < 25 * g ∧ 9 ≤ i % 25 ∧ i % 25 ≠ 16) s) (h0 : ∀ k < 4, q4 s .xmm0 k = 0) :
    WP isa (.block (zero g)) s fun s' =>
      SI w σ (fun i _ => 50 ≤ i ∨ i < 25 * (g + 1) ∧ 9 ≤ i % 25 ∧ i % 25 ≠ 16) s' ∧ ∀ k < 4, q4 s' .xmm0 k = 0 := by
  rw [show zero g = (List.range 25).flatMap fun i => [Impl.Sha3.X86_64.X4.st .rdi (25 * g + i) .xmm0] from rfl]
  refine WP.mono (wp_range_flatMap (M := isa) (fun n s => SI w σ (fun i _ => 50 ≤ i ∨ i < 25 * g + n ∧ 9 ≤ i % 25 ∧ i % 25 ≠ 16) s ∧
      ∀ k < 4, q4 s .xmm0 k = 0) (fun n s hn h => ?_) 25 (Nat.le_refl _) s ⟨h, h0⟩) fun _ h => h
  refine st_ok (i := 25 * g + n) (Z := fun _ => 9 ≤ n ∧ n ≠ 16) hp (by omega_using [hg, hn]) h.1 (fun k hk hz => ?_)
    fun s' h' hq => wp_nil ⟨h'.mono fun i hi k hk hd => ?_, fun k hk => by rw [hq, h.2 k hk]⟩
  · rw [h.2 k hk, V_eq (by omega_using [hg, hn]), zero_val (by omega_using []) (by omega_using [hz, hn]) (by omega_using [hz, hn])]
  · omega_using [hd, hg, hn]

/-- A lane of a state stored. -/
theorem sq_ok (hp : (shK w).pre σ) {D D' : Nat → Nat → Prop} {K i : Nat} (hK : K < nS w) (hi : i < 25) {s : State} (h : SI w σ D s) {r : Reg}
    (hv : (A0 (B σ K))[i]! = s.gpr r) (hd : ∀ j < 74, ∀ k < 4, D' j k → D j k ∨ j < 50 ∧ 4 * (j / 25) + k = K ∧ j % 25 = i)
    {is : List Instr} {Q : State → Prop} (kont : ∀ s', SI w σ D' s' → s'.gpr = s.gpr → WP isa (.block is) s' Q) :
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

theorem in_sd {K a n : Nat} (hK : K < nS w) (h : a + n ≤ 66) :
    (⟨σ.gpr .rdi, 66 * nS w⟩ : Region).Contains (σ.gpr .rdi + BitVec.ofNat 64 (66 * K + a)) n :=
  Offset.contains_base _ (by omega_using [hK, h]) (by have := nS_le w; omega_using [this, hK, h])

/-- Bytes of seed `K`, from memory. -/
theorem seed_readW (hp : (shK w).pre σ) {s : State} (h : E w σ s) {K a n : Nat} (hK : K < nS w) (hn : a + n ≤ 66) (hn' : n < 2 ^ 60)
    {j : Nat} (hj : j < n) : (s.mem.readW (σ.gpr .rdi + BitVec.ofNat 64 (66 * K + a)) (8 * n)).extractLsb' (8 * j) 8 = (B σ K).getD (a + j) 0 := by
  rw [h.frame.readW (w := 8 * n) (by rw [show 8 * n / 8 = n by omega_using []]; exact in_sd hK hn)
    (by simpa using ⟨hp.2.2.1, hp.2.2.2.1⟩) (by omega_using [hn']),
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
    if 8 * 16 + j < 66 then (0 : Byte) else if 8 * 16 + j = 66 then 0x1f else if 8 * 16 + j = 135 then 0x80 else 0 := by decide

theorem seed_ok (hp : (shK w).pre σ) {K : Nat} (hK : K < nS w) {s : State} (h : SI w σ (AD w K 0) s)
    (hdx : s.gpr .rdx = 0x8000000000000000) :
    WP isa (.block (seed K)) s fun s' => SI w σ (AD w (K + 1) 0) s' ∧ s'.gpr .rdx = 0x8000000000000000 := by
  unfold seed
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (fun I s => SI w σ (AD w K I) s ∧ s.gpr .rdx = 0x8000000000000000) (fun I s hI ⟨h, hdx⟩ => ?_)
    8 (Nat.le_refl _) s ⟨h, hdx⟩) fun s₁ ⟨h₁, hdx₁⟩ => ?_
  · refine wp_movm (a := σ.gpr .rdi + BitVec.ofNat 64 (66 * K + 8 * I)) (by rw [ea_at, h.r11])
      ⟨⟨σ.gpr .rdi, 66 * nS w⟩, by rw [h.e.keep.2.1, hp.1]; simp, in_sd hK (by omega_using [hI])⟩ fun s₁ u₁ => ?_
    refine sq_ok (K := K) (i := I) (D' := AD w K (I + 1)) hp hK (by omega_using [hI])
      (h.regs u₁.mem ⟨fun g hg => u₁.other g fun e => hg (by simp [e]), u₁.rd, u₁.wr⟩) ?_ (fun j hj k hk hd => ?_)
      fun s' h' g => wp_nil ⟨h', by rw [g, u₁.other _ (by decide), hdx]⟩
    · rw [u₁.gpr]
      refine lane_A0 (by omega_using [hI]) fun j hj => ?_
      rw [ifp (by omega_using [hI, hj])]
      exact seed_readW hp h.e hK (n := 8) (by omega_using [hI]) (by decide) hj
    · unfold AD at hd ⊢
      omega_using [hd, hj, hI, hk, hK]
  · have hin : InRegions (s₁.rd ++ s₁.wr) (s₁.gpr .r11 + BitVec.ofNat 64 (66 * K + 64)) 2 := by
      rw [h₁.r11]
      exact ⟨⟨σ.gpr .rdi, 66 * nS w⟩, by rw [h₁.e.keep.2.1, hp.1]; simp, in_sd hK (by decide)⟩
    rw [show ([.movzx16 .rax (at_ .r11 (66 * K + 64)), .alu32 .or .rax (.imm 0x1f0000), .store (at_ .rdi (sOff K 8)) .rax,
      .store (at_ .rdi (sOff K 16)) .rdx] : List Instr) = [.movzx16 .rax (at_ .r11 (66 * K + 64)), .alu32 .or .rax (.imm 0x1f0000)] ++
      [.store (at_ .rdi (sOff K 8)) .rax, .store (at_ .rdi (sOff K 16)) .rdx] from rfl, WP.block_append_iff]
    refine WP.mono (WP.keep [.rax] (Q := fun t => t.mem = s₁.mem ∧ t.gpr .rax = BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
      (s₁.mem.readW (s₁.gpr .r11 + BitVec.ofNat 64 (66 * K + 64)) 16)) ||| 0x1f0000#32))
      (by xrun [State.load16, ea_at, hin]; rfl) (writesOnly_of (by rfl))) fun s₂ ⟨⟨hm, hax⟩, hk₂⟩ => ?_
    refine sq_ok (K := K) (i := 8) (D' := AD w K 9) hp hK (by decide)
      (h₁.regs hm (hk₂.mono (by decide))) ?_ (fun j hj k hk hd => ?_) fun s₃ h₃ g₃ =>
        sq_ok (K := K) (i := 16) (D' := AD w (K + 1) 0) hp hK (by decide) h₃ ?_ (fun j hj k hk hd => ?_)
          fun s₄ h₄ g₄ => wp_nil ⟨h₄, by rw [g₄, g₃, hk₂.gpr (by decide), hdx₁]⟩
    · rw [hax, h₁.r11]
      refine lane_A0 (by decide) fun j hj => ?_
      rw [or_byte _ j hj]
      by_cases h2 : j < 2
      · rw [ifp h2, ifp (by omega_using [h2])]
        exact seed_readW hp h₁.e hK (n := 2) (by decide) (by decide) h2
      · rw [ifn h2, ifn (show ¬ 8 * 8 + j < 66 by omega_using [h2]), ifn (show ¬ 8 * 8 + j = 135 by omega_using [hj])]
        by_cases e : j = 2
        · rw [ifp e, ifp (by omega_using [e])]
        · rw [ifn e, ifn (by omega_using [e])]
    · unfold AD at hd ⊢
      omega_using [hd, hj, hk, hK]
    · rw [g₃, hk₂.gpr (by decide), hdx₁]
      refine lane_A0 (by decide) fun j hj => ?_
      rw [last_val j hj, ifn (show ¬ 8 * 16 + j < 66 by omega_using []), ifn (show ¬ 8 * 16 + j < 66 by omega_using [])]
    · unfold AD at hd ⊢
      omega_using [hd, hj, hk, hK]

theorem absorb_ok (hp : (shK w).pre σ) {s : State} (h : SI w σ (fun i _ => 50 ≤ i) s) :
    WP isa (.block (absorb w)) s (SI w σ fun i k => 50 ≤ i ∨ 4 * (i / 25) + k < nS w) := by
  unfold absorb
  refine wp_vxor fun s₁ u₁ => ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (zero_ok hp (g := 0) (by decide) ((h.regs u₁.mem ⟨fun _ _ => by rw [u₁.gpr], u₁.rd, u₁.wr⟩).mono
    fun _ _ _ _ h => by omega_using [h]) fun k hk => by rw [u₁.val k hk, BitVec.xor_self]; rfl) fun s₂ ⟨h₂, z₂⟩ => ?_
  have hz : WP isa (.block (bif w then zero 1 else [])) s₂ (SI w σ (AD w 0 0)) := by
    cases w
    · exact WP.block_nil (h₂.mono fun i hi k hk hd => by unfold AD nS at hd; simp only [Bool.cond_false] at hd; omega_using [hd, hk, hi])
    · exact WP.mono (zero_ok hp (g := 1) (by decide) (h₂.mono fun i hi k hk hd => hd) z₂) fun _ h => h.1.mono fun i hi k hk hd => by
        unfold AD nS at hd; simp only [Bool.cond_true] at hd; omega_using [hd, hk, hi]
  refine WP.mono hz fun s₃ h₃ => wp_movi64 fun s₄ u₄ => ?_
  refine WP.mono (wp_range_flatMap (M := isa) (fun K s => SI w σ (AD w K 0) s ∧ s.gpr .rdx = 0x8000000000000000)
    (fun K s hK h => seed_ok hp hK h.1 h.2) (nS w) (Nat.le_refl _) s₄
    ⟨h₃.regs u₄.mem ⟨fun g hg => u₄.other g fun e => hg (by simp [e]), u₄.rd, u₄.wr⟩, u₄.gpr⟩) fun _ h => h.1.mono fun i hi k hk hd => ?_
  unfold AD
  omega_using [hd, hi, hk]

/-- The padded seeds and the round constants. -/
theorem setup_ok (hp : (shK w).pre σ) : WP isa (.block (args ++ rcTable .rdi 50 ++ absorb w ++ ([.mov32 .r10 (.imm 5)] : List Instr))) σ
    fun s => SI w σ (fun i k => 50 ≤ i ∨ 4 * (i / 25) + k < nS w) s ∧ s.gpr .r10 = BitVec.ofNat 64 5 := by
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (WP.keep [.r11, .r8, .rdi, .rsi, .rcx] (Q := fun s => s.mem = σ.mem ∧ s.gpr .r11 = σ.gpr .rdi ∧ s.gpr .r8 = σ.gpr .rsi ∧
      s.gpr .rdi = σ.gpr .rdx ∧ s.gpr .rsi = at' σ 800 ∧ s.gpr .rcx = at' σ 2368)
    (by unfold args; xrun; exact ⟨rfl, rfl⟩) (writesOnly_of (by rfl)))
    fun s ⟨⟨hm, h11, h8, hdi, hsi, hcx⟩, hk⟩ => ?_
  refine WP.mono (rc_ok hp ⟨⟨hk.mono (by decide), by rw [hm]; exact Frame.refl _ _, hdi, hsi, hcx⟩, h11, h8, fun _ _ _ _ h => h.elim⟩) fun s₁ h₁ => ?_
  refine WP.mono (absorb_ok hp h₁) fun s₂ h₂ => wp_mov32i fun s₃ u₃ => wp_nil ⟨?_, u₃.gpr⟩
  have hk₃ : Keep [.r10] s₂ s₃ := ⟨fun g hg => u₃.other g (by simpa using hg), u₃.rd, u₃.wr⟩
  exact ⟨h₂.e.keep' hk₃ (by decide) (by decide) (by decide) (by decide) u₃.mem, (hk₃.gpr (by decide)).trans h₂.r11,
    (hk₃.gpr (by decide)).trans h₂.r8, by rw [u₃.mem]; exact h₂.row⟩

/-! ## The blocks of output -/

/-- Byte `p` of the output of seed `k`. -/
abbrev oB (σ : State) (k p : Nat) : Addr := σ.gpr .rsi + BitVec.ofNat 64 (680 * k + p)

/-- With the states permuted `m` times and the bytes `D` of the output written. -/
structure SQ (w : Bool) (σ : State) (m : Nat) (D : Nat → Nat → Prop) (s : State) : Prop where
  e : E w σ s
  rc : ∀ r < 24, ∀ k < 4, s.mem.readW (at' σ (1600 + (32 * r + 8 * k))) 64 = RC r
  lanes : ∀ k < nS w, ∀ i < 25, s.mem.readW (at' σ (sOff k i)) 64 = (iterF m (A0 (B σ k)))[i]!
  out : ∀ k < nS w, ∀ p < 680, D k p → s.mem (oB σ k p) = sByte (B σ k) p

theorem SQ.mono {m : Nat} {D D' : Nat → Nat → Prop} {s : State} (h : SQ w σ m D s) (hd : ∀ k < nS w, ∀ p < 680, D' k p → D k p) :
    SQ w σ m D' s := ⟨h.e, h.rc, h.lanes, fun k hk p hp h' => h.out k hk p hp (hd k hk p hp h')⟩

theorem SQ.regs {m : Nat} {D : Nat → Nat → Prop} {s s' : State} (h : SQ w σ m D s) (hm : s'.mem = s.mem) {rs : List Reg} (hk : Keep rs s s')
    (hrs : ∀ r ∈ rs, r ∈ [Reg.rax, .rdx, .r8, .r10]) : SQ w σ m D s' :=
  ⟨h.e.keep' (hk.mono hrs) (by decide) (by decide) (by decide) (by decide) hm, by rw [hm]; exact h.rc, by rw [hm]; exact h.lanes, by rw [hm]; exact h.out⟩

theorem out_scr (hp : (shK w).pre σ) {a n b m : Nat} (h : a + n ≤ 680 * nS w) (h' : b + m ≤ 2368) :
    Region.Disjoint ⟨σ.gpr .rsi + BitVec.ofNat 64 a, n⟩ ⟨at' σ b, m⟩ :=
  (hp.2.2.2.2.1.sub_left (Offset.sub_base _ h)).sub_right (Offset.sub_base _ h')

theorem la_lo {i k : Nat} (hk : k < 4) : la (σ.gpr .rdx) i k = at' σ (sOff k i) := by
  rw [show sOff k i = 32 * i + 8 * k by unfold sOff; omega_using [hk]]

theorem la_hi {i k : Nat} (hk : k < 4) : la (at' σ 800) i k = at' σ (sOff (k + 4) i) := by
  rw [la_at', show sOff (k + 4) i = 800 + (32 * i + 8 * k) by unfold sOff; omega_using [hk]]

/-- `permute4 fast`, or `permute8R`. -/
theorem perm_ok (hp : (shK w).pre σ) {m : Nat} {D : Nat → Nat → Prop} {s : State} (h : SQ w σ m D s) (hdx : s.gpr .rdx = at' σ 1600) :
    WP isa (permuteN w fast) s fun s' => SQ w σ (m + 1) D s' ∧ Keep [.rax, .rdx] s s' := by
  have hw := h.e.keep.2.2
  have hpre : Pre4 s (σ.gpr .rdx) (at' σ 800) (at' σ 1600) :=
    ⟨fun i _ => in_scr hp hw (by omega_arith), fun i _ => by rw [at'_add]; exact in_scr hp hw (by omega_arith),
      fun r _ => by rw [at'_add]; exact in_scr' hp hw (by omega_arith),
      Offset.base_disjoint _ (by decide) (by decide), Offset.base_disjoint _ (by decide) (by decide),
      Offset.disjoint _ (by decide) (by decide) (by decide), fun r hr k hk => by rw [la_at']; exact h.rc r hr k hk⟩
  have hl0 : Lanes4 s.mem (σ.gpr .rdx) fun k => iterF m (A0 (B σ k)) := fun i hi k hk => by
    rw [← h.lanes k (by cases w <;> simp only [nS, Bool.cond_true, Bool.cond_false] <;> omega_using [hk]) i hi, la_lo hk]
  have fin : ∀ s', Frame [⟨σ.gpr .rdx, 800⟩, ⟨at' σ 800, 800⟩] s.mem s'.mem → Keep [.rax, .rdx] s s' →
      (∀ k < nS w, ∀ i < 25, s'.mem.readW (at' σ (sOff k i)) 64 = (iterF (m + 1) (A0 (B σ k)))[i]!) → SQ w σ (m + 1) D s' := by
    intro s' hf hk hl
    refine ⟨h.e.step hk (by decide) (by decide) (by decide) (by decide) hf (by
        simpa using ⟨.inr (Region.sub_prefix (by decide)), .inr (Offset.sub_base _ (by decide))⟩), fun r hr k hk => ?_, hl, fun k hk p hp' hd => ?_⟩
    · rw [hf.readW (Region.contains_self _ _) (by
        simpa using ⟨Offset.disjoint_base (σ.gpr .rdx) (k := 800) (d := 1600 + (32 * r + 8 * k)) (n := 8) (by omega_arith) (by omega_arith),
          Offset.disjoint (σ.gpr .rdx) (d := 1600 + (32 * r + 8 * k)) (n := 8) (e := 800) (k := 800) (by omega_arith) (by omega_arith) (by omega_arith)⟩) (by decide)]
      exact h.rc r hr k hk
    · have hb : 680 * k + p + 1 ≤ 680 * nS w := by omega_using [hk, hp']
      have := hf.bytes (R := ⟨oB σ k p, 1⟩) (by
        have h0 := out_scr hp hb (b := 0) (m := 800) (by decide)
        rw [at', BitVec.add_zero] at h0
        simpa using ⟨h0, out_scr hp hb (b := 800) (m := 800) (by decide)⟩) (show 1 ≤ 2 ^ 64 by decide) (i := 0) (show 0 < 1 by decide)
      rw [BitVec.add_zero] at this
      rw [this]
      exact h.out k hk p hp' hd
  cases w
  · refine WP.mono (permute4_ok hpre h.e.rdi h.e.rsi hdx (by rw [h.e.rcx, at'_add]) hl0 fast) fun s' ⟨hl, hf, hrd, hwr, _, hg⟩ => ?_
    have hk : Keep [.rax, .rdx] s s' := ⟨fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact hg r hr.1 hr.2, hrd, hwr⟩
    refine ⟨fin s' hf hk fun k hk i hi => ?_, hk⟩
    have hk : k < 4 := hk
    rw [← la_lo hk]
    exact hl i hi k hk
  · have hl1 : Lanes4 s.mem (at' σ 800) fun k => iterF m (A0 (B σ (k + 4))) := fun i hi k hk => by
      rw [← h.lanes (k + 4) (show k + 4 < 8 by omega_using [hk]) i hi, la_hi hk]
    refine WP.mono (X4R.permute8R_ok hpre h.e.rdi h.e.rsi hdx (by rw [h.e.rcx, at'_add]) hl0 hl1) fun s' ⟨hl, hl', hf, hrd, hwr, _, hg⟩ => ?_
    have hk : Keep [.rax, .rdx] s s' := ⟨fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact hg r hr.1 hr.2, hrd, hwr⟩
    refine ⟨fin s' hf hk fun k hk i hi => ?_, hk⟩
    have hk : k < 8 := hk
    by_cases h4 : k < 4
    · rw [← la_lo h4]
      exact hl i hi k h4
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega_using [h4]⟩
      rw [← la_hi (by omega_using [hk])]
      exact hl' i hi j (by omega_using [hk])

/-- The bytes written with the blocks before `n`, and of block `n` those of the states of the groups before `G`. -/
def OD (n G k p : Nat) : Prop := p < 136 * n ∨ p < 136 * n + 136 ∧ k < 4 * G

theorem nS_nG (w : Bool) : nS w = 4 * nG w := by cases w <;> rfl

theorem ext_step (hp : (shK w).pre σ) {c : BitVec 64} {n G : Nat} (hn : n < 5) (hG : G < nG w) {s : State}
    (h : SQ w σ (n + 1) (OD n G) s) (h8 : s.gpr .r8 = σ.gpr .rsi + BitVec.ofNat 64 (136 * n) ∧ s.gpr .r10 = c) :
    WP isa (.block (Impl.Sha3.X86_64.X4.unzip4 .rdi .r8 (800 * G) (2720 * G) 680 4)) s fun s' =>
      SQ w σ (n + 1) (OD n (G + 1)) s' ∧ s'.gpr .r8 = σ.gpr .rsi + BitVec.ofNat 64 (136 * n) ∧ s'.gpr .r10 = c := by
  have hw := h.e.keep.2.2
  have h8' := nS_le w
  have hS := nS_nG w
  have hR : ∀ r ∈ unzipR (σ.gpr .rsi) (2720 * G + 136 * n) 680 (4 * 4 + 1), ∃ k < 4, r = ⟨σ.gpr .rsi + BitVec.ofNat 64 (2720 * G + 136 * n + 680 * k), 136⟩ :=
    fun r hr => by
      simp only [unzipR, List.mem_map, List.mem_range] at hr
      obtain ⟨k, hk, rfl⟩ := hr
      exact ⟨k, hk, rfl⟩
  have pre : UnzPre s (σ.gpr .rdx) (σ.gpr .rsi) (800 * G) (2720 * G + 136 * n) 680 (4 * 4 + 1) fun k i => (iterF (n + 1) (A0 (B σ (4 * G + k))))[i]! := by
    refine ⟨fun i hi k hk => ?_, fun i hi => in_scr' hp hw (by omega_using [hi, hG, hS, h8']), fun k hk a m hm => ?_, fun r hr => ?_,
      by decide, by omega_using [hn, hG, hS, h8'], by omega_using [hG, hS, h8']⟩
    · rw [show 800 * G + (32 * i + 8 * k) = sOff (4 * G + k) i by unfold sOff; omega_using [hk]]
      exact h.lanes _ (by omega_using [hk, hG, hS]) i (by omega_using [hi])
    · exact ⟨outR σ w, by rw [hw, hp.2.1]; simp, Offset.contains_base _ (by omega_using [hm, hk, hn, hG, hS]) (by omega_using [hm, hk, hn, hG, hS, h8'])⟩
    · obtain ⟨k, hk, rfl⟩ := hR r hr
      exact (out_scr hp (by omega_using [hk, hn, hG, hS]) (by omega_using [hG, hS, h8'])).symm
  refine WP.mono (unzip4_ok pre (by decide) (by decide) (fun x => by rw [h.e.rdi]) fun x => by
    rw [h8.1, Offset.add_add, show 136 * n + (2720 * G + x) = 2720 * G + 136 * n + x by omega_using []]) fun s' u => ?_
  have hk : Keep [.rax] s s' := ⟨fun r hr => u.gpr r (by simpa using hr), u.rd, u.wr⟩
  have hs : ∀ {a}, a + 8 ≤ 2368 → s'.mem.readW (at' σ a) 64 = s.mem.readW (at' σ a) 64 := fun ha =>
    u.fr.readW (Region.contains_self _ _) (fun r hr => by
      obtain ⟨k, hk, rfl⟩ := hR r hr
      exact (out_scr hp (by omega_using [hk, hn, hG, hS]) ha).symm) (by decide)
  refine ⟨⟨h.e.step hk (by decide) (by decide) (by decide) (by decide) u.fr (fun r hr => by
      obtain ⟨k, hk, rfl⟩ := hR r hr
      exact .inl (Offset.sub_base _ (by omega_using [hk, hn, hG, hS]))),
    fun r hr k hk => by rw [hs (by omega_using [hr, hk])]; exact h.rc r hr k hk,
    fun k hk i hi => by rw [hs (by unfold sOff; omega_using [hk, hi, h8'])]; exact h.lanes k hk i hi, fun k hk p hp' hc => ?_⟩,
    by rw [hk.gpr (by decide), h8.1], by rw [hk.gpr (by decide), h8.2]⟩
  by_cases e : (4 * G ≤ k ∧ k < 4 * G + 4) ∧ 136 * n ≤ p ∧ p < 136 * n + 136
  · obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := e
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h₁
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h₃
    rw [oB, show 680 * (4 * G + j) + (136 * n + q) = 2720 * G + 136 * n + (680 * j + q) by omega_using [],
      u.byte (by omega_using [h₂]) (by omega_using [h₄]) trivial, sByte_A0 (B_length _) (by omega_using [h₄])]
    rfl
  · rw [oB, u.old (by decide) (by omega_using [hn, hG, hS, h8']) (by omega_using [hk, hp', h8']) fun j hj => by omega_using [e, hj, hp', hn]]
    exact h.out k hk p hp' (by unfold OD at hc ⊢; omega_using [hc, e])

theorem ext_ok (hp : (shK w).pre σ) {c : BitVec 64} {n : Nat} (hn : n < 5) {s : State}
    (h : SQ w σ (n + 1) (fun _ p => p < 136 * n) s) (h8 : s.gpr .r8 = σ.gpr .rsi + BitVec.ofNat 64 (136 * n) ∧ s.gpr .r10 = c) :
    WP isa (.block (extract w)) s fun s' =>
      SQ w σ (n + 1) (fun _ p => p < 136 * (n + 1)) s' ∧ s'.gpr .r8 = σ.gpr .rsi + BitVec.ofNat 64 (136 * n) ∧ s'.gpr .r10 = c :=
  WP.mono (wp_range_flatMap (M := isa) (fun G s => SQ w σ (n + 1) (OD n G) s ∧ s.gpr .r8 = σ.gpr .rsi + BitVec.ofNat 64 (136 * n) ∧ s.gpr .r10 = c)
    (fun _ _ hG h => ext_step hp hn hG h.1 h.2) (nG w) (Nat.le_refl _) s ⟨h.mono fun _ _ _ _ h => by unfold OD at h; omega_using [h], h8⟩) fun _ h =>
      ⟨h.1.mono fun _ hk _ _ h => by unfold OD; rw [nS_nG] at hk; omega_using [h, hk], h.2⟩

theorem block_ok (hp : (shK w).pre σ) {n : Nat} (hn : n < 5) {s : State}
    (h : SQ w σ n (fun _ p => p < 136 * n) s) (h8 : s.gpr .r8 = σ.gpr .rsi + BitVec.ofNat 64 (136 * n)) :
    WP isa (block w (permuteN w fast)) s fun s' => (SQ w σ (n + 1) (fun _ p => p < 136 * (n + 1)) s' ∧ s'.gpr .r8 = σ.gpr .rsi + BitVec.ofNat 64 (136 * (n + 1))) ∧
      s'.gpr .r10 = s.gpr .r10 - 1 ∧ s'.zf = some (s.gpr .r10 - 1 == 0) := by
  refine WP.seq (wp_mov fun s₁ u₁ => wp_addi fun s₂ u₂ => wp_nil ?_)
  have k₂ : Keep [.rdx] s s₂ := ⟨fun r hr => by
    have hr : r ≠ .rdx := by simpa using hr
    rw [u₂.other r hr, u₁.other r hr], u₂.rd.trans u₁.rd, u₂.wr.trans u₁.wr⟩
  refine WP.seq (WP.mono (perm_ok hp (h.regs (u₂.mem.trans u₁.mem) k₂ (by decide)) (by rw [u₂.gpr, u₁.gpr, h.e.rdi]; rfl)) fun s₃ ⟨h₃, k₃⟩ => ?_)
  rw [WP.block_append_iff]
  refine WP.mono (ext_ok (c := s.gpr .r10) hp hn h₃ ⟨by rw [k₃.gpr (by decide), k₂.gpr (by decide), h8], by rw [k₃.gpr (by decide), k₂.gpr (by decide)]⟩)
    fun s₄ ⟨h₄, h8₄, k₄⟩ => wp_addi fun s₅ u₅ => wp_subi fun s₆ u₆ z₆ => wp_nil ?_
  have e10 : s₅.gpr .r10 = s.gpr .r10 := by
    rw [u₅.other _ (by decide), k₄]
  refine ⟨⟨h₄.regs (u₆.mem.trans u₅.mem) (rs := [.r8, .r10]) ⟨fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [u₆.other r hr.2, u₅.other r hr.1], u₆.rd.trans u₅.rd, u₆.wr.trans u₅.wr⟩ (by decide), ?_⟩, by rw [u₆.gpr, e10]; rfl, by rw [z₆, e10]; rfl⟩
  rw [u₆.other _ (by decide), u₅.gpr, h8₄]
  exact Offset.add_add _ _ _

theorem vz_ok (s : State) : WP isa (.block [.vop .vzeroupper]) s fun s' => s'.mem = s.mem ∧ Keep [] s s' :=
  WP.cons rfl (wp_nil ⟨rfl, fun _ _ => rfl, rfl, rfl⟩)

/-- `shake66`: the first 680 bytes of each output, and it writes only `vol` and the two regions. -/
theorem shake66_ok (hp : (shK w).pre σ) : WP isa (shake66I w fast) σ fun s' =>
    (shK w).post σ s' ∧ Keep vol σ s' ∧ Frame [outR σ w, scrR σ] σ.mem s'.mem := by
  have h8 := nS_le w
  refine WP.seq (WP.mono (setup_ok hp) fun s₀ ⟨h₀, h10⟩ => ?_)
  refine WP.seq (wp_countdown (N := 5) (cnt := .r10) (by decide) (by decide) (fun n s => SQ w σ n (fun _ p => p < 136 * n) s ∧
      s.gpr .r8 = σ.gpr .rsi + BitVec.ofNat 64 (136 * n)) (fun n hn s h _ => block_ok hp hn h.1 h.2) (fun s h => ?_) (s := s₀) ⟨⟨h₀.e, ?_, ?_, ?_⟩, ?_⟩ h10)
  · refine WP.mono (vz_ok s) fun s' ⟨hm, hk⟩ => ⟨fun k hk' p hp' => ?_, (h.1.e.keep.trans hk).mono (by simp), by rw [hm]; exact h.1.e.frame⟩
    rw [hm]; exact h.1.out k hk' p hp' hp'
  · intro r hr k hk
    rw [show 1600 + (32 * r + 8 * k) = 32 * (50 + r) + 8 * k by omega_using [], h₀.row (50 + r) (by omega_using [hr]) k hk (.inl (by omega_using [])),
      V, ifn (by omega_using []), Nat.add_sub_cancel_left]
  · intro k hk i hi
    have e := h₀.row (25 * (k / 4) + i) (by omega_using [hk, hi, h8]) (k % 4) (by omega_using []) (.inr (by omega_using [hk, hi]))
    rw [show 32 * (25 * (k / 4) + i) + 8 * (k % 4) = sOff k i by unfold sOff; omega_using [], V_eq (by omega_using [hk, hi, h8]),
      show 4 * ((25 * (k / 4) + i) / 25) + k % 4 = k by omega_using [hi], show (25 * (k / 4) + i) % 25 = i by omega_using [hi]] at e
    exact e
  · exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  · rw [h₀.r8, Nat.mul_zero, BitVec.add_zero]

/-- Eight seeds are permuted with `permute8R`, whatever `fast` is. -/
theorem shake66_true (fast : Bool) : shake66I true fast = shake66I true := rfl

theorem correctI (σ : State) (hp : (shK w).pre σ) :
    ∃ t s', Exec isa (shake66I w fast) σ t s' ∧ abiPreserved σ s' ∧ (shK w).post σ s' := by
  obtain ⟨t, s', he, h, hk, hf⟩ := shake66_ok hp
  exact ⟨t, s', he, abiPreserved_of_exec (by cases w with | false => cases fast <;> lit_decide | true => rw [shake66_true]; lit_decide) he (gprPreserved_of hk (by decide) hf (by simpa using hp.2.2.2.2.2)), h⟩

theorem ctI : ConstantTime isa (shK w).pre (shK w).pub (shake66I w fast) := by
  have ha : ∀ s₁ s₂, (shK w).pre s₁ → (shK w).pre s₂ → (shK w).pub s₁ s₂ → X86_64.Taint.Agree (X86_64.Taint.ofRegs [.rdi, .rsi, .rdx]) s₁ s₂ :=
    fun s₁ s₂ _ _ hq => X86_64.Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [hq.1, hq.2.1, hq.2.2.1]
  cases w
  · cases fast <;> exact VG.Taint.constantTime (A := X86_64.taint) _ ha (by taint_decide)
  · rw [shake66_true]; exact VG.Taint.constantTime (A := X86_64.taint) _ ha (by taint_decide)

/-! ## With the permutation called -/

theorem inline_eq : (shake66 w fast).inline = shake66I w fast := by cases w <;> cases fast <;> rfl

theorem inlineOk : (shake66 w fast).InlineOk = true := by cases w <;> cases fast <;> decide +kernel

/-- The outputs are apart from the 8 bytes below the stack pointer. -/
theorem post_patch (σ b : State) (hv : Mem) (u : Nat → BitVec 64) (hp : (shK w).pre σ) (hc : Clear (_root_.VG.X86_64.hole (σ.gpr .rsp)) σ)
    (h : (shK w).post σ b) : (shK w).post σ (b.patch (_root_.VG.X86_64.hole (σ.gpr .rsp)) hv u) := fun k hk p hp' => by
  rw [State.patch_mem fun hx => ?_]
  · exact h k hk p hp'
  · exact hc (outR σ w) (by rw [hp.1, hp.2.1]; simp) _ (Offset.contains_base _ (by omega_using [hk, hp']) (by
      have := nS_le w; omega_using [this, hk, hp'])) hx

theorem correct (σ : State) (hp : (shK w).clear.pre σ) :
    ∃ t s', Exec isa (shake66 w fast) σ t s' ∧ abiPreserved σ s' ∧ (shK w).post σ s' :=
  ok_of_inline inlineOk (by rw [inline_eq]; exact correctI) (fun σ b hv u => post_patch σ b hv u) σ hp

theorem ct : ConstantTime isa (shK w).clear.pre (shK w).pub (shake66 w fast) :=
  ct_of_inline inlineOk (fun s hs => by
    rw [inline_eq]
    obtain ⟨t, s', he, _⟩ := correctI (w := w) s hs
    exact ⟨t, s', he⟩) (fun _ _ h => h.2.2.2) (by rw [inline_eq]; exact ctI)

end VG.Proof.Sha3.X86_64.Shake66
