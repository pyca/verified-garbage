module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.MasksLanes
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.MasksAhead
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Sha3.Arith
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.CallBody
import VerifiedGarbage.Proof.Framework.X86_64.CallInlineIn
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.Sha3.X86_64.X4.Shake34
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.MasksLanes
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.MasksAhead
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Sha3.Arith
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Proof.Framework.X86_64.CallBody
meta import VerifiedGarbage.Proof.Framework.X86_64.CallInlineIn
meta import VerifiedGarbage.Proof.Framework.X86_64.Reduce
meta import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly

/-!
# ML-DSA on x86-64: the commitment hash beside the next attempt's masks, in four lanes, proven

`who js n p` says, for the plan `js`, whose state place `p` (a lane below 4, and otherwise a
slot) holds before permutation `n`, and how many permutations it has had: 0 is the message, and `r + 1`
the seed of mask `r`. `W n p` is that state. `Good` is what a plan must satisfy for the message to be absorbed in
lane 0, in order, and is decided for each plan. `M` says what memory holds: the
quadwords `F` of the eight states, and the bytes of the output written so far, each of which is
the byte `O` of a state after a permutation. `xor_ok` takes `W n` to `X n`, `swap_ok` to `Y n`,
whose permutations are `W (n + 1)`. After `core`, `joins_ok` moves the blocks of the output, whose places
`Moved` follows.

`first_ok` is for no message: `lastSeed_ok` says what the message is then, and `own_ok` that its state is
that of the seed (`Own`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sample.Lanes

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sample.Lanes
open VG.Impl.Sha3.X86_64 (at_)
open VG.Impl.Sha3.X86_64.X4 (vb vbl st permute4 tr4)
open VG.Proof.MlKem.X86_64 hiding ea_at sx_ofNat
open VG.Proof.Sha3.Seed66 (A0 byteOf_A0 sByte sByte_A0)
open VG.Spec.Sha3 (bytesAt keccakF stateAt absorb xorBytes)
open VG.Proof.Sha3 (iterF iterF_succ byteOf byteOf_eq getElem!_eq absorbN absorbN_succ absorb_eq)
open VG.Proof.Sha3.X86_64 (Upd ea_at wp_mov wp_movm wp_movi64 wp_store wp_nil wp_addi wp_subi wp_mov32i)
open VG.Proof.Sha3.X86_64.X4 (q4 la Lanes4 Pre4 wp_vmovq wp_vbcast wp_vst wp_vld wp_vxor wp_vxorLd VUpd readW_write256 q4_ymm lane_ext
  Unz UnzPre unzipR tr4_ok permute4_ok)
open VG.Proof.Sha3.X86_64.Shake66 (vz_ok last_val)
open VG.Proof.MlDsa.X86_64.Sample.Ahead (kapOf seedK at' B vol at'_add la_at' lns lane_A0 B_length B_lo B_hi
  ctr_byte zero_get in_rho)
open VG.Proof.Sha3.X86_64.Shake34 (wp_vmovqLd xorB_lane)

/-! ## Plans -/

/-- `f` after a step of a plan. -/
def act {α : Type} (j : Swap) (f : Nat → α) (p : Nat) : α :=
  match j with
  | none => f p
  | some (l, s) => if p = l then f (4 + s) else if p = 4 + s then f l else f p

/-- Whether a block of the message is absorbed before the step: whether lane 0 stays. -/
def absorbs : Swap → Bool
  | some (0, _) => false
  | _ => true

/-- Step `n`. -/
abbrev stepAt (js : List Swap) (n : Nat) : Swap := js.getD n none

/-- Whose state place `p` holds before permutation `n`, and how many it has had. -/
def who (js : List Swap) : Nat → Nat → Nat × Nat
  | 0, p => (if p = 0 then 0 else if p < 4 then 4 - p else p, 0)
  | n + 1, p => let x := act (stepAt js n) (who js n) p; if p < 4 then (x.1, x.2 + 1) else x

/-- Only lanes and slots change places. -/
def swapOk : Swap → Bool
  | none => true
  | some (l, s) => decide (l < 4) && decide (s < 4)

/-- What a plan has to satisfy for a message of `H` blocks. -/
structure Good (js : List Swap) (H : Nat) : Prop where
  len : js.length ≤ 11
  word : planWord js < 2 ^ 64
  ok : ∀ n < js.length, swapOk (stepAt js n) = true
  abs : ∀ n < js.length, absorbs (stepAt js n) = true → n < H ∧ who js n 0 = (0, n)
  oth : ∀ n < js.length, ∀ p < 4, (act (stepAt js n) (who js n) p).1 = 0 → p = 0 ∧ absorbs (stepAt js n) = true
  nxt : ∀ n < js.length, absorbs (stepAt js (n + 1)) = true → n + 1 < js.length → absorbs (stepAt js n) = true

theorem act_some {α : Type} (l s : Nat) (f : Nat → α) (p : Nat) :
    act (some (l, s)) f p = if p = l then f (4 + s) else if p = 4 + s then f l else f p := rfl

theorem act_src {α : Type} (j : Swap) (f : Nat → α) (p : Nat) : act j f p = f (act j id p) := by
  rcases j with _ | ⟨l, s⟩
  · rfl
  · rw [act_some, act_some]
    by_cases h : p = l
    · rw [ifp h, ifp h]; rfl
    · rw [ifn h, ifn h]
      by_cases h' : p = 4 + s
      · rw [ifp h', ifp h']; rfl
      · rw [ifn h', ifn h']; rfl

/-- Where the state of place `p` comes from, unless it is lane 0's. -/
theorem src_ne {j : Swap} (hj : absorbs j = true) {p : Nat} (hp : p ≠ 0) : act j id p ≠ 0 := by
  rcases j with _ | ⟨_ | l, s⟩
  · exact hp
  · cases hj
  · rw [act_some]
    by_cases h : p = l + 1
    · rw [ifp h]; exact fun h => by simp only [id] at h; omega_using [h]
    · rw [ifn h]
      by_cases h' : p = 4 + s
      · rw [ifp h']; exact Nat.succ_ne_zero l
      · rw [ifn h']; exact hp

theorem src_zero {j : Swap} (hj : absorbs j = true) : act j id 0 = 0 := by
  rcases j with _ | ⟨_ | l, s⟩
  · rfl
  · cases hj
  · rw [act_some, ifn (show ¬ 0 = l + 1 by omega_using []), ifn (by omega_using [])]; rfl

/-! ## The states -/

section
variable (σ : State) (H : Nat) (js : List Swap)
abbrev msg : List Byte := bytesAt σ.mem (σ.gpr .rsi) (136 * H)
/-- The state of `x.1` after `x.2` permutations. -/
def val (x : Nat × Nat) : Spec.Sha3.State := if x.1 = 0 then absorbN 136 (msg σ H) x.2 else iterF x.2 (A0 (B σ x.1))
/-- The state at place `p` before permutation `n`. -/
def W (n p : Nat) : Spec.Sha3.State := val σ H (who js n p)
/-- After `xorBlock`. -/
def X (n p : Nat) : Spec.Sha3.State :=
  if p = 0 ∧ absorbs (stepAt js n) = true then xorBytes (absorbN 136 (msg σ H) n) (Spec.Sha3.block 136 (msg σ H) n) else W σ H js n p
/-- After `swap`. -/
def Y (n p : Nat) : Spec.Sha3.State := act (stepAt js n) (X σ H js n) p
/-- Byte `a` of the output. -/
def O (a : Nat) : Byte := byteOf (W σ H js (a % 1496 / 136 + 1) (a / 1496)) (a % 1496 % 136)
end

variable {σ : State} {H : Nat} {js : List Swap}

theorem Y_next (hg : Good js H) {n : Nat} (hn : n < js.length) (p : Nat) :
    (if p < 4 then keccakF (Y σ H js n p) else Y σ H js n p) = W σ H js (n + 1) p := by
  have e : who js (n + 1) p = if p < 4 then ((who js n (act (stepAt js n) id p)).1, (who js n (act (stepAt js n) id p)).2 + 1)
      else who js n (act (stepAt js n) id p) := by rw [who, act_src]
  rw [Y, act_src, W, e]
  by_cases h4 : p < 4
  · rw [ifp h4, ifp h4]
    have ho := hg.oth n hn p h4
    rw [act_src] at ho
    generalize hq : act (stepAt js n) id p = q at ho ⊢
    by_cases hx : q = 0 ∧ absorbs (stepAt js n) = true
    · rw [X, ifp hx, hx.1, (hg.abs n hn hx.2).2, val, ifp rfl, absorbN_succ]
    · rw [X, ifn hx, W, val, val]
      have h0 : (who js n q).1 ≠ 0 := fun h => hx ⟨by rw [← hq, (ho h).1, src_zero (ho h).2], (ho h).2⟩
      rw [ifn h0, ifn h0, iterF_succ]
  · rw [ifn h4, ifn h4, X, ifn (fun h => src_ne h.2 (by omega_using [h4]) h.1), W]

/-- The output of a seed in that of lane `p` after permutation `t`. -/
theorem O_seed {t p c i q a : Nat} (ht : t < 11) (hq : q < 136) (ha : a = 1496 * p + 136 * t + q) (h0 : c ≠ 0)
    (h : who js (t + 1) p = (c, i + 1)) : O σ H js a = sByte (B σ c) (136 * i + q) := by
  have e1 : a / 1496 = p := by omega_using [ha, ht, hq]
  have e2 : a % 1496 / 136 = t := by omega_using [ha, ht, hq]
  have e3 : a % 1496 % 136 = q := by omega_using [ha, ht, hq]
  rw [O, e1, e2, e3, W, h, val, ifn h0, sByte_A0 (B_length _) hq]

/-! ## Memory and registers -/

section
variable (σ)
abbrev scrR : Region := ⟨σ.gpr .r8, 3968⟩
abbrev outR : Region := ⟨σ.gpr .rdx, 5984⟩
/-- `out + a`. -/
abbrev oB (a : Nat) : Addr := σ.gpr .rdx + BitVec.ofNat 64 a
end

/-- What `core` needs of the memory. -/
structure CPre (σ : State) (H : Nat) : Prop where
  rho : ∀ a n, a + n ≤ 72 → InRegions (σ.rd ++ σ.wr) (σ.gpr .rdi + BitVec.ofNat 64 a) n
  msg : ∀ a n, a + n ≤ 136 * H → InRegions (σ.rd ++ σ.wr) (σ.gpr .rsi + BitVec.ofNat 64 a) n
  out : ∀ a n, a + n ≤ 5984 → InRegions σ.wr (oB σ a) n
  scr : ∀ a n, a + n ≤ 3968 → InRegions σ.wr (at' σ a) n
  kap : kapOf σ + 7 ≤ 2 ^ 16
  drho : ∀ r ∈ [outR σ, scrR σ], Region.Disjoint ⟨σ.gpr .rdi, 72⟩ r
  dmsg : ∀ r ∈ [outR σ, scrR σ], Region.Disjoint ⟨σ.gpr .rsi, 136 * H⟩ r
  os : (outR σ).Disjoint (scrR σ)
  hH : H ≤ 16

/-- The registers that hold the pointers, and `rsi`. -/
structure E (σ : State) (v : BitVec 64) (s : State) : Prop where
  keep : Keep vol σ s
  rdi : s.gpr .rdi = σ.gpr .r8
  rsi : s.gpr .rsi = v
  rcx : s.gpr .rcx = at' σ 2368
  r9 : s.gpr .r9 = σ.gpr .rcx

/-- Where quadword `i` of the state at place `p` is. -/
def adr (p i : Nat) : Nat := if p < 4 then 32 * i + 8 * p else 2304 + 64 * i + 16 * p

theorem adr_lt {p : Nat} (h : p < 4) (i : Nat) : adr p i = 32 * i + 8 * p := ifp h _ _
theorem adr_ge {p : Nat} (h : ¬ p < 4) (i : Nat) : adr p i = 2304 + 64 * i + 16 * p := ifn h _ _

structure M (σ : State) (O : Nat → Byte) (F : Nat → Nat → BitVec 64) (D : Nat → Prop) (m : Mem) : Prop where
  frame : Frame [outR σ, scrR σ] σ.mem m
  lanes : ∀ p < 8, ∀ i < 25, m.readW (at' σ (adr p i)) 64 = F p i
  out : ∀ a < 5984, D a → m (oB σ a) = O a

structure SQ (σ : State) (O : Nat → Byte) (v : BitVec 64) (F : Nat → Nat → BitVec 64) (D : Nat → Prop) (s : State) : Prop where
  e : E σ v s
  m : M σ O F D s.mem

variable {O' : Nat → Byte} {v : BitVec 64} {F F' : Nat → Nat → BitVec 64} {D D' : Nat → Prop}

theorem E.regs {s s' : State} (h : E σ v s) {rs : List Reg} (hk : Keep rs s s') (hrs : ∀ r ∈ rs, r ∈ [Reg.rax, .rdx, .r8, .r10, .r11]) : E σ v s' := by
  have n : ∀ r, r ∉ [Reg.rax, .rdx, .r8, .r10, .r11] → r ∉ rs := fun r h h' => h (hrs r h')
  exact ⟨(h.keep.trans hk).mono fun r hr => (List.mem_append.mp hr).elim id fun hr =>
      (by decide : ∀ r ∈ [Reg.rax, .rdx, .r8, .r10, .r11], r ∈ vol) r (hrs r hr),
    (hk.gpr (n _ (by decide))).trans h.rdi, (hk.gpr (n _ (by decide))).trans h.rsi, (hk.gpr (n _ (by decide))).trans h.rcx,
    (hk.gpr (n _ (by decide))).trans h.r9⟩

theorem M.mono {m : Mem} (h : M σ O' F D m) (hF : ∀ p < 8, ∀ i < 25, F p i = F' p i) (hd : ∀ a < 5984, D' a → D a) :
    M σ O' F' D' m :=
  ⟨h.frame, fun k hk i hi => (h.lanes k hk i hi).trans (hF k hk i hi), fun a ha h' => h.out a ha (hd a ha h')⟩

theorem SQ.mono {s : State} (h : SQ σ O' v F D s) (hF : ∀ p < 8, ∀ i < 25, F p i = F' p i)
    (hd : ∀ a < 5984, D' a → D a) : SQ σ O' v F' D' s := ⟨h.e, h.m.mono hF hd⟩

theorem SQ.regs {s s' : State} (h : SQ σ O' v F D s) (hm : s'.mem = s.mem) {rs : List Reg}
    (hk : Keep rs s s') (hrs : ∀ r ∈ rs, r ∈ [Reg.rax, .rdx, .r8, .r10, .r11]) : SQ σ O' v F D s' :=
  ⟨h.e.regs hk hrs, by rw [hm]; exact h.m⟩

/-- A byte apart from a write. -/
theorem byte_frame {m m' : Mem} {R : Region} (hf : Frame [R] m m') {a : Addr} (hd : Region.Disjoint ⟨a, 1⟩ R) : m' a = m a := by
  have := hf.bytes (R := ⟨a, 1⟩) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd) (show 1 ≤ 2 ^ 64 by decide) (i := 0)
    (show 0 < 1 by decide)
  rwa [BitVec.add_zero] at this

theorem word_frame {m m' : Mem} {R : Region} (hf : Frame [R] m m') {a : Addr} (hd : Region.Disjoint ⟨a, 8⟩ R) :
    m'.readW a 64 = m.readW a 64 :=
  hf.readW (Region.contains_self _ _) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd) (by decide)

theorem adr_bound {p i : Nat} (hp : p < 8) (hi : i < 25) : adr p i + 8 ≤ 3968 ∧ (adr p i + 8 ≤ 800 ∨ 2368 ≤ adr p i) := by
  by_cases h : p < 4
  · rw [adr_lt h]; omega_using [h, hi]
  · rw [adr_ge h]; omega_using [h, hi, hp]

theorem adr_sep {p i q j : Nat} (hp : p < 8) (hi : i < 25) (hq : q < 8) (hj : j < 25) (h : ¬ (p = q ∧ i = j)) :
    adr p i + 8 ≤ adr q j ∨ adr q j + 8 ≤ adr p i := by
  by_cases h4 : p < 4 <;> by_cases h4' : q < 4
  · rw [adr_lt h4, adr_lt h4']; omega_using [h, h4, h4']
  · rw [adr_lt h4, adr_ge h4']; omega_using [h4, h4', hi]
  · rw [adr_ge h4, adr_lt h4']; omega_using [h4, h4', hj]
  · rw [adr_ge h4, adr_ge h4']; omega_using [h, hp, hq, h4, h4']

section
variable (hp : CPre σ H)
include hp

theorem in_scr {s : State} (hw : s.wr = σ.wr) {a n : Nat} (h : a + n ≤ 3968) : InRegions s.wr (at' σ a) n := by
  rw [hw]; exact hp.scr a n h

theorem in_scr' {s : State} (hw : s.wr = σ.wr) {a n : Nat} (h : a + n ≤ 3968) : InRegions (s.rd ++ s.wr) (at' σ a) n :=
  (in_scr hp hw h).imp fun _ h => ⟨List.mem_append_right _ h.1, h.2⟩

theorem out_scr {a n b m : Nat} (h : a + n ≤ 5984) (h' : b + m ≤ 3968) : Region.Disjoint ⟨oB σ a, n⟩ ⟨at' σ b, m⟩ :=
  (hp.os.sub_left (Offset.sub_base _ h)).sub_right (Offset.sub_base _ h')

/-- After a write to the states, or to the second buffer. -/
theorem M.scr {m m' : Mem} (h : M σ O' F D m) {e n : Nat} (hn : e + n ≤ 1600 ∨ 2368 ≤ e ∧ e + n ≤ 3968) (hf : Frame [⟨at' σ e, n⟩] m m')
    (hl : ∀ p < 8, ∀ i < 25, (adr p i + 8 ≤ e ∨ e + n ≤ adr p i) ∧ F' p i = F p i ∨
      m'.readW (at' σ (adr p i)) 64 = F' p i) : M σ O' F' D m' := by
  refine ⟨h.frame.trans (hf.sub fun r hr => ⟨scrR σ, by simp, by rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (by omega_using [hn])⟩),
    fun p hp' i hi => ?_, fun a ha hd => ?_⟩
  · have b := adr_bound hp' hi
    rcases hl p hp' i hi with ⟨ho, e'⟩ | h'
    · rw [word_frame hf (Offset.disjoint _ (by omega_using [ho]) (by omega_using [b]) (by omega_using [hn])), e']
      exact h.lanes p hp' i hi
    · exact h'
  · rw [byte_frame hf (out_scr hp (by omega_using [ha]) (by omega_using [hn]))]; exact h.out a ha hd

/-- Row `I` of the lanes stored from `x`. -/
theorem row_ok {s : State} (h : SQ σ O' v F D s) {I j : Nat} (hI : I < 25) {b : Reg} (hb : s.gpr b + BitVec.ofNat 64 (32 * j) = at' σ (32 * I))
    {x : XReg} (hF : ∀ p < 8, ∀ i < 25, F' p i = if p < 4 ∧ i = I then q4 s x p else F p i) {is : List Instr} {Q : State → Prop}
    (kont : ∀ s', SQ σ O' v F' D s' → s'.gpr = s.gpr → (∀ y k, q4 s' y k = q4 s y k) → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.Sha3.X86_64.X4.st b j x :: is)) s Q := by
  refine wp_vst (a := at' σ (32 * I)) (by rw [ea_at, hb]) (in_scr hp h.e.keep.2.2 (by omega_using [hI])) fun s' g q m r w' => kont s' ?_ g q
  refine ⟨h.e.regs (rs := []) ⟨fun _ _ => by rw [g], r, w'⟩ (by simp), h.m.scr hp (e := 32 * I) (n := 32) (.inl (by omega_using [hI]))
    (by rw [m]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)) fun p hp' i hi => ?_⟩
  by_cases h4 : p < 4
  · rw [adr_lt h4]
    by_cases e : i = I
    · right
      rw [hF p hp' i hi, ifp ⟨h4, e⟩, e, at', ← Offset.add_add, m, readW_write256 _ _ _ h4, q4_ymm _ _ h4]
    · exact .inl ⟨by omega_using [e, h4], by rw [hF p hp' i hi, ifn (fun h => e h.2)]⟩
  · rw [adr_ge h4]
    exact .inl ⟨by omega_using [hI], by rw [hF p hp' i hi, ifn (fun h => h4 h.1)]⟩

/-- Row `J` of the slots stored from `x`, which has the same quadword twice. -/
theorem park_ok {s : State} (h : SQ σ O' v F D s) {J j : Nat} (hJ : J < 50) {b : Reg} (hb : s.gpr b + BitVec.ofNat 64 (32 * j) = at' σ (2368 + 32 * J))
    {x : XReg} {w : BitVec 64} (hx : ∀ k < 4, q4 s x k = w) (hF : ∀ p < 8, ∀ i < 25, F' p i = if 4 ≤ p ∧ 2 * i + (p - 4) / 2 = J then w else F p i)
    {is : List Instr} {Q : State → Prop}
    (kont : ∀ s', SQ σ O' v F' D s' → s'.gpr = s.gpr → (∀ y k, q4 s' y k = q4 s y k) → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.Sha3.X86_64.X4.st b j x :: is)) s Q := by
  refine wp_vst (a := at' σ (2368 + 32 * J)) (by rw [ea_at, hb]) (in_scr hp h.e.keep.2.2 (by omega_using [hJ])) fun s' g q m r w' => kont s' ?_ g q
  refine ⟨h.e.regs (rs := []) ⟨fun _ _ => by rw [g], r, w'⟩ (by simp), h.m.scr hp (e := 2368 + 32 * J) (n := 32) (.inr (by omega_using [hJ]))
    (by rw [m]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)) fun p hp' i hi => ?_⟩
  by_cases h4 : p < 4
  · rw [adr_lt h4]
    exact .inl ⟨by omega_using [h4, hi], by rw [hF p hp' i hi, ifn (by omega_using [h4])]⟩
  · rw [adr_ge h4]
    by_cases e : 2 * i + (p - 4) / 2 = J
    · right
      have hk : 2 * ((p - 4) % 2) < 4 := by omega_using []
      rw [hF p hp' i hi, ifp ⟨by omega_using [h4], e⟩, show 2304 + 64 * i + 16 * p = 2368 + 32 * J + 8 * (2 * ((p - 4) % 2)) by omega_using [e, h4],
        at', ← Offset.add_add, m, readW_write256 _ _ _ hk, q4_ymm _ _ hk, hx _ hk]
    · exact .inl ⟨by omega_using [e, h4], by rw [hF p hp' i hi, ifn (fun h => e h.2)]⟩

/-- Quadword `I` of the state at place `K` stored. -/
theorem sq_ok {s : State} (h : SQ σ O' v F D s) {K I o : Nat} (hK : K < 8) (hI : I < 25) {b r : Reg}
    (hb : s.gpr b + BitVec.ofNat 64 o = at' σ (adr K I))
    (hF : ∀ p < 8, ∀ i < 25, F' p i = if p = K ∧ i = I then s.gpr r else F p i) {is : List Instr} {Q : State → Prop}
    (kont : ∀ s', SQ σ O' v F' D s' → s'.gpr = s.gpr → WP isa (.block is) s' Q) : WP isa (.block (.store (at_ b o) r :: is)) s Q := by
  have bd := adr_bound hK hI
  refine wp_store (a := at' σ (adr K I)) (by rw [ea_at, hb]) (in_scr hp h.e.keep.2.2 bd.1) fun s' g m r' w' => kont s' ?_ g
  refine ⟨h.e.regs (rs := []) ⟨fun _ _ => by rw [g], r', w'⟩ (by simp), h.m.scr hp (e := adr K I) (n := 8) (by omega_using [bd])
    (by rw [m]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)) fun p hp' i hi => ?_⟩
  by_cases e : p = K ∧ i = I
  · right
    rw [hF p hp' i hi, ifp e, e.1, e.2, m, Mem.readW_writeW_self64]
  · refine .inl ⟨adr_sep hp' hi hK hI e, by rw [hF p hp' i hi, ifn e]⟩

end
/-! ## Loops -/

theorem sx_lt {v : Nat} (h : v < 2 ^ 31) : (BitVec.ofNat 32 v).signExtend 64 = BitVec.ofNat 64 v := VG.Proof.MlKem.X86_64.S4.sx_ofNat h

section
variable {s : State} {is : List Instr} {Q : State → Prop}

theorem wpx_mov {d r : Reg} (k : ∀ s', Upd s s' d (s.gpr r) → (∀ y k, q4 s' y k = q4 s y k) → WP isa (.block is) s' Q) :
    WP isa (.block (.mov d (.reg r) :: is)) s Q := VG.Proof.Sha3.X86_64.WP.cons rfl (k _ (Upd.setReg _ _ _) fun _ _ => rfl)

theorem wpx_mov32i {d : Reg} {v : BitVec 32} (k : ∀ s', Upd s s' d (v.setWidth 64) → (∀ y k, q4 s' y k = q4 s y k) → WP isa (.block is) s' Q) :
    WP isa (.block (.mov32 d (.imm v) :: is)) s Q := VG.Proof.Sha3.X86_64.WP.cons rfl (k _ (Upd.setReg _ _ _) fun _ _ => rfl)

theorem wpx_addi {d : Reg} {v : BitVec 32} (k : ∀ s', Upd s s' d (s.gpr d + v.signExtend 64) → (∀ y k, q4 s' y k = q4 s y k) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .add d (.imm v) :: is)) s Q := VG.Proof.Sha3.X86_64.WP.cons rfl (k _ (Upd.flags _ _ _ _ _ _) fun _ _ => rfl)

theorem wpx_subi {d : Reg} {v : BitVec 32} (k : ∀ s', Upd s s' d (s.gpr d - v.signExtend 64) → s'.zf = some (s.gpr d - v.signExtend 64 == 0) →
    (∀ y k, q4 s' y k = q4 s y k) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .sub d (.imm v) :: is)) s Q := VG.Proof.Sha3.X86_64.WP.cons rfl (k _ (Upd.flags _ _ _ _ _ _) rfl fun _ _ => rfl)

end

/-- `loopN`, with an invariant that `rax` and `rdx` are not part of. -/
theorem loopN_ok {n s : Nat} {r : Reg} {c : List Instr} (hn : 0 < n) (hn' : n < 2 ^ 31) (hs : s < 2 ^ 31) (I : Nat → State → Prop)
    (hI : ∀ i t t', I i t → t'.mem = t.mem → Keep [.rax, .rdx] t t' → (∀ y k, q4 t' y k = q4 t y k) → I i t') {s₀ : State} (h0 : I 0 s₀)
    (hc : ∀ i < n, ∀ t, I i t → t.gpr .rdx = s₀.gpr r + BitVec.ofNat 64 (s * i) →
      WP isa (.block c) t fun t' => I (i + 1) t' ∧ t'.gpr .rax = t.gpr .rax ∧ t'.gpr .rdx = t.gpr .rdx) :
    WP isa (loopN n s r c) s₀ (I n) := by
  unfold loopN
  refine WP.seq (wpx_mov fun s₁ u₁ q₁ => wpx_mov32i fun s₂ u₂ q₂ => wp_nil ?_)
  refine wp_countdown (N := n) (cnt := .rax) (by omega_using [hn']) hn (fun i t => I i t ∧ t.gpr .rdx = s₀.gpr r + BitVec.ofNat 64 (s * i))
    (fun i hi t ht hax => ?_) (fun _ h => h.1) ⟨hI _ _ _ h0 (u₂.mem.trans u₁.mem) ⟨fun g hg => ?_, u₂.rd.trans u₁.rd, u₂.wr.trans u₁.wr⟩ fun y k => (q₂ y k).trans (q₁ y k), ?_⟩ ?_
  · rw [WP.block_append_iff]
    refine WP.mono (hc i hi t ht.1 ht.2) fun t₁ ⟨h₁, a₁, d₁⟩ => wpx_addi fun t₂ v₂ p₂ => wpx_subi fun t₃ v₃ z₃ p₃ => wp_nil ?_
    refine ⟨⟨hI _ _ _ h₁ (v₃.mem.trans v₂.mem) ⟨fun g hg => ?_, v₃.rd.trans v₂.rd, v₃.wr.trans v₂.wr⟩ fun y k => (p₃ y k).trans (p₂ y k), ?_⟩, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      rw [v₃.other g hg.1, v₂.other g hg.2]
    · rw [v₃.other _ (by decide), v₂.gpr, d₁, ht.2, sx_lt hs, Offset.add_add, Nat.mul_succ]
    · rw [v₃.gpr, v₂.other _ (by decide), a₁]; rfl
    · rw [z₃, v₂.other _ (by decide), a₁]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    rw [u₂.other g hg.1, u₁.other g hg.2]
  · rw [u₂.other _ (by decide), u₁.gpr, Nat.mul_zero, BitVec.add_zero]
  · rw [u₂.gpr]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega_using [hn']

/-! ## The seeds -/

/-- Lane `i` of the state of seed `k`, and 0 of state 0. -/
def T (σ : State) (k i : Nat) : BitVec 64 := if k = 0 then 0 else (A0 (B σ k))[i]!

/-- Lane `i` of the state of seed `k ≠ 0`, by its bytes. -/
theorem T_eq {k i : Nat} (hi : i < 25) (h0 : k ≠ 0) {v : BitVec 64} (h : ∀ j < 8, v.extractLsb' (8 * j) 8 =
    if 8 * i + j < 66 then (B σ k).getD (8 * i + j) 0 else if 8 * i + j = 66 then 0x1f else if 8 * i + j = 135 then 0x80 else 0) :
    T σ k i = v := by rw [T, ifn h0]; exact lane_A0 hi h

theorem T_zero {k i : Nat} (hi : i < 25) (h9 : 9 ≤ i) (h : i ≠ 16) : T σ k i = 0 := by
  by_cases h0 : k = 0
  · exact ifp h0 _ _
  · exact T_eq hi h0 fun j hj => by
      rw [ifn (by omega_using [h9]), ifn (by omega_using [h9]), ifn (by omega_using [h, hj])]
      exact BitVec.extractLsb'_zero

theorem T_last {k : Nat} (h0 : k ≠ 0) : T σ k 16 = 0x8000000000000000 :=
  T_eq (by decide) h0 fun q hq => by
    rw [last_val q hq, ifn (show ¬ 8 * 16 + q < 66 by omega_using []), ifn (show ¬ 8 * 16 + q < 66 by omega_using [])]


theorem T_rho {k i : Nat} (hi : i < 8) (h0 : k ≠ 0) : T σ k i = σ.mem.readW (σ.gpr .rdi + BitVec.ofNat 64 (8 * i)) 64 :=
  T_eq (by omega_using [hi]) h0 fun q hq => by
    rw [ifp (by omega_using [hi, hq]), B_lo (by omega_using [hi, hq]), byte_readW _ _ (by omega_using [hq]), Offset.add_add]

theorem T_ctr {k : Nat} (hκ : kapOf σ + 7 ≤ 2 ^ 16) (hk : k < 7) : T σ (k + 1) 8 = BitVec.ofNat 64 (kapOf σ + k + 0x1f0000) :=
  T_eq (by decide) (Nat.succ_ne_zero _) fun q hq => by
    rw [ctr_byte (by omega_using [hk, hκ]) q hq]
    by_cases h2 : q < 2
    · rw [ifp h2, ifp (by omega_using [h2]), show 8 * 8 + q = 64 + q from rfl, B_hi, Nat.succ_sub_one]
    · rw [ifn h2, ifn (show ¬ 8 * 8 + q < 66 by omega_using [h2]), ifn (show ¬ 8 * 8 + q = 135 by omega_using [hq])]
      by_cases e : q = 2
      · rw [ifp e, ifp (by omega_using [e])]
      · rw [ifn e, ifn (by omega_using [e])]

/-- Whose state place `p` holds first. -/
def sid (p : Nat) : Nat := if p = 0 then 0 else if p < 4 then 4 - p else p

theorem sid_zero {p : Nat} : sid p = 0 ↔ p = 0 := by
  unfold sid
  by_cases h : p = 0
  · rw [ifp h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ifn h]
    by_cases h4 : p < 4
    · rw [ifp h4]; omega_using [h, h4]
    · rw [ifn h4]

theorem sid_inj : ∀ p < 8, ∀ q < 8, sid p = sid q → p = q := by decide

/-- The quadwords with lane 16, those before `J`, and lane 8 of the seeds up to `K` if `J = 8`. -/
def Z (σ : State) (J K p i : Nat) : BitVec 64 := if i < J ∨ i = 16 ∨ J = 8 ∧ i = 8 ∧ sid p ≤ K then T σ (sid p) i else 0

/-- What `seeds` keeps in the registers. -/
abbrev Sd (σ : State) (O : Nat → Byte) (v : BitVec 64) (F : Nat → Nat → BitVec 64) (s : State) : Prop :=
  SQ σ O v F (fun _ => False) s ∧ s.gpr .r10 = σ.gpr .rdi ∧ s.gpr .r11 = σ.gpr .rsi ∧ s.gpr .r8 = σ.gpr .rdx

theorem Sd.regs {s s' : State} (h : Sd σ O' v F s) (hm : s'.mem = s.mem) (hk : Keep [.rax, .rdx] s s') : Sd σ O' v F s' :=
  ⟨h.1.regs hm hk (by decide), (hk.gpr (by decide)).trans h.2.1, (hk.gpr (by decide)).trans h.2.2.1, (hk.gpr (by decide)).trans h.2.2.2⟩

theorem Sd.gpr {s s' : State} (h : Sd σ O' v F s) (h' : SQ σ O' v F' (fun _ => False) s') (g : s'.gpr = s.gpr) : Sd σ O' v F' s' :=
  ⟨h', by rw [g]; exact h.2.1, by rw [g]; exact h.2.2.1, by rw [g]; exact h.2.2.2⟩

/-- `lane8`, of the value of lane `I` of every seed. -/
theorem lane8_ok (hp : CPre σ H) {I : Nat} (hI : I < 25) {s : State} (h : Sd σ O' v F s) (hdx : s.gpr .rdx = 0)
    (hv : ∀ k ≠ 0, T σ k I = s.gpr .rax) (hF : ∀ p < 8, ∀ i < 25, F' p i = if i = I then T σ (sid p) i else F p i) :
    WP isa (.block (lane8 I)) s fun s' => Sd σ O' v F' s' ∧ s'.gpr .rdx = 0 := by
  refine wp_vmovq fun s₁ u₁ => wp_vbcast fun s₂ u₂ => ?_
  have q : ∀ k < 4, q4 s₂ .xmm1 k = s.gpr .rax := fun k hk => by rw [u₂.val k hk, u₁.val 0 (by decide), ite_eq_left rfl]
  have g₂ : s₂.gpr = s.gpr := by rw [u₂.gpr, u₁.gpr]
  have h₂ := h.regs (u₂.mem.trans u₁.mem) ⟨fun g _ => by rw [g₂], u₂.rd.trans u₁.rd, u₂.wr.trans u₁.wr⟩
  refine row_ok (F' := fun p i => if p < 4 ∧ i = I then s.gpr .rax else F p i) hp h₂.1 (I := I) hI (by rw [h₂.1.e.rdi])
    (fun p _ i _ => by
      by_cases e : p < 4 ∧ i = I
      · rw [ifp e, ifp e, q p e.1]
      · rw [ifn e, ifn e]) fun s₃ h₃ g₃ q₃ => ?_
  refine park_ok (F' := fun p i => if 4 ≤ p ∧ 2 * i + (p - 4) / 2 = 2 * I then s.gpr .rax else if p < 4 ∧ i = I then s.gpr .rax else F p i) hp h₃
    (J := 2 * I) (by omega_using [hI]) (by rw [g₃, h₂.1.e.rcx, at'_add]) (fun k hk => by rw [q₃, q k hk]) (fun _ _ _ _ => rfl) fun s₄ h₄ g₄ q₄ => ?_
  refine park_ok (F' := fun p i => if 4 ≤ p ∧ 2 * i + (p - 4) / 2 = 2 * I + 1 then s.gpr .rax else
      if 4 ≤ p ∧ 2 * i + (p - 4) / 2 = 2 * I then s.gpr .rax else if p < 4 ∧ i = I then s.gpr .rax else F p i) hp h₄
    (J := 2 * I + 1) (by omega_using [hI]) (by rw [g₄, g₃, h₂.1.e.rcx, at'_add]) (fun k hk => by rw [q₄, q₃, q k hk]) (fun _ _ _ _ => rfl) fun s₅ h₅ g₅ _ => ?_
  refine sq_ok (F' := F') hp h₅ (K := 0) (I := I) (by decide) hI (by rw [g₅, g₄, g₃, h₂.1.e.rdi]; exact congrArg (at' σ) (adr_lt (p := 0) (by decide) _).symm)
    (fun p hp' i hi => ?_) fun s₆ h₆ g₆ => wp_nil ⟨h.gpr h₆ (by rw [g₆, g₅, g₄, g₃, g₂]), by rw [g₆, g₅, g₄, g₃, g₂, hdx]⟩
  rw [hF p hp' i hi, g₅, g₄, g₃, g₂, hdx]
  by_cases e : i = I
  · rw [ifp e]
    by_cases h0 : p = 0
    · rw [ifp ⟨h0, e⟩, h0]; rfl
    · rw [ifn (fun h => h0 h.1), e, hv _ (fun h => h0 (sid_zero.mp h))]
      by_cases h4 : p < 4
      · rw [ifn (by omega_using [h4]), ifn (by omega_using [h4]), ifp ⟨h4, rfl⟩]
      · by_cases h5 : 2 * I + (p - 4) / 2 = 2 * I + 1
        · rw [ifp ⟨Nat.le_of_not_lt h4, h5⟩]
        · rw [ifn (fun h => h5 h.2), ifp (by omega_using [h5, h4, hp'])]
  · rw [ifn e, ifn (fun h => e h.2), ifn (by omega_using [e, hp']), ifn (by omega_using [e, hp']), ifn (fun h => e h.2)]

theorem rho_val (hp : CPre σ H) {s : State} (h : SQ σ O' v F D s) {a : Nat} (ha : a + 8 ≤ 72) :
    s.mem.readW (σ.gpr .rdi + BitVec.ofNat 64 a) 64 = σ.mem.readW (σ.gpr .rdi + BitVec.ofNat 64 a) 64 :=
  h.m.frame.readW (in_rho ha) hp.drho (by decide)

theorem rho_ok (hp : CPre σ H) {J : Nat} (hJ : J < 8) {s : State} (h : Sd σ O' v (Z σ J 0) s ∧ s.gpr .rdx = 0) :
    WP isa (.block (.mov .rax (.mem (at_ .r10 (8 * J))) :: lane8 J)) s fun s' => Sd σ O' v (Z σ (J + 1) 0) s' ∧ s'.gpr .rdx = 0 := by
  refine wp_movm (a := σ.gpr .rdi + BitVec.ofNat 64 (8 * J)) (by rw [ea_at, h.1.2.1])
    (by rw [h.1.1.e.keep.2.1, h.1.1.e.keep.2.2]; exact hp.rho _ _ (by omega_using [hJ])) fun s₁ u₁ => ?_
  refine lane8_ok hp (by omega_using [hJ]) (h.1.regs u₁.mem ⟨fun g hg => u₁.other g fun e => hg (by simp [e]), u₁.rd, u₁.wr⟩)
    (by rw [u₁.other _ (by decide), h.2]) (fun k h0 => by rw [T_rho hJ h0, u₁.gpr, rho_val hp h.1.1 (by omega_using [hJ])]) fun k _ i _ => ?_
  unfold Z
  by_cases e : i = J
  · rw [ifp e, ifp (.inl (by omega_using [e]))]
  · rw [ifn e]
    by_cases h' : i < J ∨ i = 16
    · rw [ifp (by omega_using [h']), ifp (by omega_using [h'])]
    · by_cases h8 : J + 1 = 8 ∧ i = 8 ∧ sid k ≤ 0
      · rw [ifp (.inr (.inr h8)), ifn (by omega_using [h', hJ]), h8.2.1, Nat.le_zero.mp h8.2.2]; rfl
      · rw [ifn (by omega_using [h', h8, e]), ifn (by omega_using [h', hJ])]

/-- The counter of seed `K + 1`, whose place is `p`. -/
theorem ctr_ok (hp : CPre σ H) {K p o : Nat} {b : Reg} (hp' : p < 8) (hs : sid p = K + 1) (hK : K < 7) {s : State} (ho : s.gpr b + BitVec.ofNat 64 o = at' σ (adr p 8))
    (h : Sd σ O' v (Z σ 8 K) s ∧ s.gpr .rax = BitVec.ofNat 64 (kapOf σ + K + 0x1f0000)) :
    WP isa (.block [.store (at_ b o) .rax, .alu .add .rax (.imm 1)]) s fun s' =>
      Sd σ O' v (Z σ 8 (K + 1)) s' ∧ s'.gpr .rax = BitVec.ofNat 64 (kapOf σ + (K + 1) + 0x1f0000) := by
  refine sq_ok (F' := Z σ 8 (K + 1)) hp h.1.1 (K := p) (I := 8) hp' (by decide) ho (fun k hk i hi => ?_)
    fun s₁ h₁ g₁ => wp_addi fun s₂ u₂ => wp_nil ⟨(h.1.gpr h₁ g₁).regs u₂.mem ⟨fun g hg => u₂.other g fun e => hg (by simp [e]), u₂.rd, u₂.wr⟩, ?_⟩
  · rw [h.2, ← T_ctr hp.kap hK]
    unfold Z
    by_cases e : k = p ∧ i = 8
    · rw [ifp e, e.1, e.2, hs, ifp (.inr (.inr ⟨rfl, rfl, Nat.le_refl _⟩))]
    · rw [ifn e]
      have ne : i = 8 → sid k ≠ K + 1 := fun h8 h => e ⟨sid_inj k hk p hp' (h.trans hs.symm), h8⟩
      by_cases h' : i < 8 ∨ i = 16 ∨ 8 = 8 ∧ i = 8 ∧ sid k ≤ K
      · rw [ifp h', ifp (by omega_using [h'])]
      · rw [ifn h', ifn (by omega_using [h', ne])]
  · rw [u₂.gpr, g₁, h.2, show (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    exact congrArg _ (by omega_using [])

/-- The states from zeros. -/
theorem seeds_ok (hp : CPre σ H) {s : State} (h : Sd σ O' v (fun _ _ => 0) s) :
    WP isa (.block seeds) s (Sd σ O' v (fun p => T σ (sid p))) := by
  unfold seeds
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine wp_mov32i fun s₂ u₂ => wp_movi64 fun s₄ u₄ => wp_nil ?_
  have h₄ := (h.regs u₂.mem ⟨fun g hg => u₂.other g fun e => hg (by simp [e]), u₂.rd, u₂.wr⟩).regs u₄.mem
    ⟨fun g hg => u₄.other g fun e => hg (by simp [e]), u₄.rd, u₄.wr⟩
  refine WP.mono (lane8_ok (F' := Z σ 0 0) hp (by decide) h₄ (by rw [u₄.other _ (by decide), u₂.gpr]; rfl)
    (fun k h0 => by rw [T_last h0, u₄.gpr]) fun k _ i _ => ?_) fun s₅ h₅ => ?_
  · unfold Z
    by_cases e : i = 16
    · rw [ifp e, ifp (.inr (.inl e))]
    · rw [ifn e, ifn (by omega_using [e])]
  refine WP.mono (wp_range_flatMap (M := isa) (fun J s => Sd σ O' v (Z σ J 0) s ∧ s.gpr .rdx = 0) (fun J s hJ h => rho_ok hp hJ h)
    8 (Nat.le_refl _) s₅ h₅) fun s₆ ⟨h₆, _⟩ => ?_
  refine wp_movm (a := σ.gpr .rdi + BitVec.ofNat 64 64) (by rw [ea_at, h₆.2.1])
    (by rw [h₆.1.e.keep.2.1, h₆.1.e.keep.2.2]; exact hp.rho _ _ (by decide)) fun s₇ u₇ => wp_addi fun s₈ u₈ => wp_nil ?_
  have hax : s₈.gpr .rax = BitVec.ofNat 64 (kapOf σ + 0 + 0x1f0000) := by
    rw [u₈.gpr, u₇.gpr, rho_val hp h₆.1 (by decide),
      show (0x1f0000 : BitVec 32).signExtend 64 = BitVec.ofNat 64 0x1f0000 from rfl, BitVec.ofNat_add, Nat.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine WP.mono (wp_range_flatMap (M := isa) (fun K s => Sd σ O' v (Z σ 8 K) s ∧ s.gpr .rax = BitVec.ofNat 64 (kapOf σ + K + 0x1f0000))
    (fun K s hK h => ctr_ok hp (p := 3 - K) (by omega_using []) ((by decide : ∀ K < 3, sid (3 - K) = K + 1) K hK) (by omega_using [hK])
      (by rw [h.1.1.e.rdi, adr_lt (by omega_using [])]) h) 3 (Nat.le_refl _) s₈ ⟨h₆.regs (u₈.mem.trans u₇.mem) ⟨fun g hg => by
      have hg : g ≠ .rax := fun e => hg (by simp [e])
      rw [u₈.other g hg, u₇.other g hg], u₈.rd.trans u₇.rd, u₈.wr.trans u₇.wr⟩, hax⟩) fun s₉ h₉ => ?_
  refine WP.mono (wp_range_flatMap (M := isa) (fun K s => Sd σ O' v (Z σ 8 (3 + K)) s ∧ s.gpr .rax = BitVec.ofNat 64 (kapOf σ + (3 + K) + 0x1f0000))
    (fun K s hK h => ctr_ok hp (p := 4 + K) (by omega_using [hK]) ((by decide : ∀ K < 4, sid (4 + K) = 3 + K + 1) K hK) (by omega_using [hK])
      (by rw [h.1.1.e.rcx, at'_add, adr_ge (by omega_using [])]; exact congrArg (at' σ) (by omega_using [])) h) 4 (Nat.le_refl _) s₉ h₉) fun s₁₀ ⟨h₁₀, _⟩ =>
    h₁₀.gpr (h₁₀.1.mono (fun k hk i hi => ?_) fun _ _ h => h) rfl
  have hk7 : sid k ≤ 7 := (by decide : ∀ k < 8, sid k ≤ 7) k hk
  rw [Z]
  by_cases h' : i < 9 ∨ i = 16
  · rw [ifp (by omega_using [h', hk7])]
  · rw [ifn (by omega_using [h']), T_zero hi (by omega_using [h']) (by omega_using [h'])]

/-! ## Setup -/

theorem setup_ok (O : Nat → Byte) : WP isa (.block (args ++ ([Impl.Sha3.X86_64.X4.vb .vpxor .xmm0 .xmm0 .xmm0] : List Instr))) σ
    fun s => Sd σ O (σ.gpr .r9) (fun p i => s.mem.readW (at' σ (adr p i)) 64) s ∧ ∀ k < 4, q4 s .xmm0 k = 0 := by
  rw [WP.block_append_iff]
  refine WP.mono (WP.keep [.r10, .r11, .r9, .r8, .rdi, .rsi, .rcx] (Q := fun s => s.mem = σ.mem ∧ s.gpr .r10 = σ.gpr .rdi ∧ s.gpr .r11 = σ.gpr .rsi ∧
      s.gpr .r8 = σ.gpr .rdx ∧ s.gpr .rdi = σ.gpr .r8 ∧ s.gpr .rsi = σ.gpr .r9 ∧ s.gpr .rcx = at' σ 2368 ∧ s.gpr .r9 = σ.gpr .rcx)
    (by unfold args; xrun; exact rfl) (writesOnly_of (by rfl)))
    fun s ⟨⟨hm, h10, h11, h8, hdi, hsi, hcx, h9⟩, hk⟩ => ?_
  exact wp_vxor fun s₂ u₂ => wp_nil ⟨⟨⟨E.regs (rs := []) ⟨hk.mono (by decide), hdi, hsi, hcx, h9⟩ ⟨fun _ _ => by rw [u₂.gpr], u₂.rd, u₂.wr⟩ (by simp),
      ⟨by rw [u₂.mem, hm]; exact Frame.refl _ _, fun _ _ _ _ => rfl, fun _ _ h => h.elim⟩⟩, by rw [u₂.gpr]; exact ⟨h10, h11, h8⟩⟩,
    fun k hk => by rw [u₂.val k hk]; exact BitVec.xor_self⟩

/-- The rows of zeros. -/
theorem zero_ok (hp : CPre σ H) {s : State} (h : Sd σ O' v F s) (h0 : ∀ k < 4, q4 s .xmm0 k = 0) :
    WP isa (loopN 25 32 .rdi [Impl.Sha3.X86_64.X4.st .rdx 0 .xmm0]) s fun s' => Sd σ O' v (fun p i => if p < 4 then 0 else F p i) s' ∧ ∀ k < 4, q4 s' .xmm0 k = 0 := by
  refine WP.mono (loopN_ok (by decide) (by decide) (by decide) (fun I t => Sd σ O' v (fun p i => if p < 4 ∧ i < I then 0 else F p i) t ∧ ∀ k < 4, q4 t .xmm0 k = 0)
    (fun _ t t' h hm hk q => ⟨h.1.regs hm hk, fun k hk => by rw [q, h.2 k hk]⟩)
    ⟨h.gpr (h.1.mono (fun _ _ _ _ => (ifn (fun h => Nat.not_lt_zero _ h.2) _ _).symm) fun _ _ h => h) rfl, h0⟩ fun I hI t ht hdx => ?_)
    fun _ h => ⟨h.1.gpr (h.1.1.mono (fun p _ i hi => ite_congr (propext ⟨fun h => h.1, fun h => ⟨h, hi⟩⟩) (fun _ => rfl) fun _ => rfl) fun _ _ h => h) rfl, h.2⟩
  refine row_ok (F' := fun p i => if p < 4 ∧ i < I + 1 then 0 else F p i) hp ht.1.1 hI (by rw [hdx, h.1.e.rdi]; exact BitVec.add_zero _) (fun p _ i _ => ?_)
    fun s' h' g q => wp_nil ⟨⟨ht.1.gpr h' g, fun k hk => by rw [q, ht.2 k hk]⟩, by rw [g], by rw [g]⟩
  by_cases e : p < 4 ∧ i = I
  · rw [ifp e, ifp (by omega_using [e]), ht.2 p e.1]
  · rw [ifn e]
    by_cases e' : p < 4 ∧ i < I
    · rw [ifp e', ifp (by omega_using [e'])]
    · rw [ifn e', ifn (by omega_using [e', e])]

theorem zero8_ok (hp : CPre σ H) {s : State} (h : Sd σ O' v (fun p i => if p < 4 then 0 else F p i) s) (h0 : ∀ k < 4, q4 s .xmm0 k = 0) :
    WP isa (loopN 50 32 .rcx [Impl.Sha3.X86_64.X4.st .rdx 0 .xmm0]) s (Sd σ O' v fun _ _ => 0) := by
  refine WP.mono (loopN_ok (by decide) (by decide) (by decide)
    (fun I t => Sd σ O' v (fun p i => if p < 4 ∨ 2 * i + (p - 4) / 2 < I then 0 else F p i) t ∧ ∀ k < 4, q4 t .xmm0 k = 0)
    (fun _ t t' h hm hk q => ⟨h.1.regs hm hk, fun k hk => by rw [q, h.2 k hk]⟩)
    ⟨h.gpr (h.1.mono (fun _ _ _ _ => ite_congr (propext ⟨.inl, fun h => h.elim id fun h => absurd h (Nat.not_lt_zero _)⟩) (fun _ => rfl) fun _ => rfl) fun _ _ h => h) rfl, h0⟩
    fun I hI t ht hdx => ?_)
    fun _ h => h.1.gpr (h.1.1.mono (fun p hp' i hi => ifp (by omega_using [hp', hi]) _ _) fun _ _ h => h) rfl
  refine park_ok (F' := fun p i => if p < 4 ∨ 2 * i + (p - 4) / 2 < I + 1 then 0 else F p i) hp ht.1.1 hI
    (by rw [hdx, h.1.e.rcx, at'_add, at'_add]; rfl) ht.2 (fun p _ i _ => ?_)
    fun s' h' g q => wp_nil ⟨⟨ht.1.gpr h' g, fun k hk => by rw [q, ht.2 k hk]⟩, by rw [g], by rw [g]⟩
  by_cases e : 4 ≤ p ∧ 2 * i + (p - 4) / 2 = I
  · rw [ifp e, ifp (by omega_using [e])]
  · rw [ifn e]
    by_cases e' : p < 4 ∨ 2 * i + (p - 4) / 2 < I
    · rw [ifp e', ifp (by omega_using [e'])]
    · rw [ifn e', ifn (by omega_using [e', e])]

/-! ## `swap` -/

/-- A store of two quadwords, the first of which is of a register. -/
theorem wp_vst128 {s : State} {is : List Instr} {Q : State → Prop} {m : MemOp} {r : XReg} {a : Addr} (ha : s.ea m = a) (hout : InRegions s.wr a 16)
    (k : ∀ s', s'.gpr = s.gpr → s'.mem.readW a 64 = q4 s r 0 → Frame [⟨a, 16⟩] s.mem s'.mem → s'.rd = s.rd → s'.wr = s.wr → WP isa (.block is) s' Q) :
    WP isa (.block (.vmovdquStore .l128 m r :: is)) s Q := by
  refine VG.Proof.Sha3.X86_64.WP.cons (s' := { s with mem := s.mem.writeW a (s.xmm r) }) ?_
    (k _ rfl ?_ ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)) rfl rfl)
  · simp only [reduceExec, State.store128, ha, hout, ite_true]
  · have := readW_writeW_inside s.mem a (s.xmm r) (k := 0) (n := 8) (by decide) (by decide)
    rw [BitVec.add_zero] at this
    exact this

theorem wpx_movm {s : State} {is : List Instr} {Q : State → Prop} {d : Reg} {m : MemOp} {a : Addr} (ha : s.ea m = a) (hin : InRegions (s.rd ++ s.wr) a 8)
    (k : ∀ s', Upd s s' d (s.mem.readW a 64) → (∀ y k, q4 s' y k = q4 s y k) → WP isa (.block is) s' Q) :
    WP isa (.block (.mov d (.mem m) :: is)) s Q := by
  refine VG.Proof.Sha3.X86_64.WP.cons (s' := s.setReg d (s.mem.readW a 64)) ?_ (k _ (Upd.setReg _ _ _) fun _ _ => rfl)
  simp only [reduceExec, readSrc, State.load64, ha, hin, ite_true, Option.map_some]

theorem wpx_store {s : State} {is : List Instr} {Q : State → Prop} {r : Reg} {m : MemOp} {a : Addr} (ha : s.ea m = a) (hout : InRegions s.wr a 8)
    (k : ∀ s', s'.gpr = s.gpr → s'.mem = s.mem.writeW a (s.gpr r) → s'.rd = s.rd → s'.wr = s.wr → (∀ y k, q4 s' y k = q4 s y k) → WP isa (.block is) s' Q) :
    WP isa (.block (.store m r :: is)) s Q := by
  refine VG.Proof.Sha3.X86_64.WP.cons (s' := { s with mem := s.mem.writeW a (s.gpr r) }) ?_ (k _ rfl rfl rfl rfl fun _ _ => rfl)
  simp only [reduceExec, State.store64, ha, hout, ite_true]

/-- After quadwords before `I` of lane `l` and slot `j` changed places. -/
structure SW (σ s₀ : State) (O : Nat → Byte) (F : Nat → Nat → BitVec 64) (D : Nat → Prop) (l j I : Nat) (s : State) : Prop where
  m : M σ O (fun p i => if i < I then act (some (l, j)) (fun p => F p i) p else F p i) D s.mem
  rax : s.gpr .rax = at' σ (adr l I)
  rcx : s.gpr .rcx = at' σ (adr (4 + j) I)
  keep : Keep [.rax, .rdx, .rcx, .rsi] s₀ s

theorem swap_step (hp : CPre σ H) {s₀ : State} (hw : s₀.wr = σ.wr) {l j I : Nat} (hl : l < 4) (hj : j < 4) (hI : I < 25) {s : State} (h : SW σ s₀ O' F D l j I s) :
    WP isa (.block [.vmovqLoad .xmm1 (at_ .rax 0), .mov .rdx (.mem (at_ .rcx 0)), .store (at_ .rax 0) .rdx,
      .vmovdquStore .l128 (at_ .rcx 0) .xmm1, .alu .add .rax (.imm 32), .alu .add .rcx (.imm 64), .alu .sub .rsi (.imm 1)]) s fun s' =>
      SW σ s₀ O' F D l j (I + 1) s' ∧ s'.gpr .rsi = s.gpr .rsi - 1 ∧ s'.zf = some (s.gpr .rsi - 1 == 0) := by
  have hw' := h.keep.2.2.trans hw
  have z : ∀ a : Addr, a + BitVec.ofNat 64 0 = a := fun a => BitVec.add_zero a
  have bl := adr_bound (p := l) (Nat.lt_of_lt_of_le hl (by decide)) hI
  have bj := adr_bound (p := 4 + j) (by omega_using [hj]) hI
  have el : adr l I = 32 * I + 8 * l := adr_lt hl I
  have ej : adr (4 + j) I = 2304 + 64 * I + 16 * (4 + j) := adr_ge (by omega_using []) I
  refine wp_vmovqLd (a := at' σ (adr l I)) (by rw [ea_at, h.rax, z]) (in_scr' hp hw' bl.1) fun s₁ u₁ => ?_
  refine wpx_movm (a := at' σ (adr (4 + j) I)) (by rw [ea_at, u₁.gpr, h.rcx, z]) (in_scr' hp (u₁.wr.trans hw') bj.1) fun s₂ u₂ q₂ => ?_
  refine wpx_store (a := at' σ (adr l I)) (by rw [ea_at, u₂.other _ (by decide), u₁.gpr, h.rax, z])
    (in_scr hp (u₂.wr.trans (u₁.wr.trans hw')) bl.1) fun s₃ g₃ m₃ r₃ w₃ q₃ => ?_
  refine wp_vst128 (a := at' σ (adr (4 + j) I)) (by rw [ea_at, g₃, u₂.other _ (by decide), u₁.gpr, h.rcx, z])
    (in_scr hp (w₃.trans (u₂.wr.trans (u₁.wr.trans hw'))) (by omega_using [ej, hI, hj])) fun s₄ g₄ m₄ f₄ r₄ w₄ =>
      wp_addi fun s₅ u₅ => wp_addi fun s₆ u₆ => wp_subi fun s₇ u₇ z₇ => wp_nil ?_
  have x₁ : q4 s₃ .xmm1 0 = F l I := by
    rw [q₃, q₂, u₁.val 0 (by decide), ifp rfl, h.m.lanes l (Nat.lt_of_lt_of_le hl (by decide)) I hI, ifn (Nat.lt_irrefl _)]
  have v₂ : s₂.gpr .rdx = F (4 + j) I := by
    rw [u₂.gpr, u₁.mem, h.m.lanes _ (by omega_using [hj]) I hI, ifn (Nat.lt_irrefl _)]
  have a₃ : M σ O' (fun p i => if p = l ∧ i = I then F (4 + j) I else if i < I then act (some (l, j)) (fun p => F p i) p else F p i) D s₃.mem := by
    have h₂ := h.m
    rw [← u₁.mem, ← u₂.mem] at h₂
    refine h₂.scr hp (e := adr l I) (n := 8) (by omega_using [bl])
      (by rw [m₃]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)) fun p hp' i hi => ?_
    by_cases e : p = l ∧ i = I
    · right
      rw [ifp e, e.1, e.2, m₃, Mem.readW_writeW_self64, v₂]
    · exact .inl ⟨adr_sep hp' hi (Nat.lt_of_lt_of_le hl (by decide)) hI e, ifn e _ _⟩
  have a₄ : M σ O' (fun p i => if i < I + 1 then act (some (l, j)) (fun p => F p i) p else F p i) D s₄.mem := by
    refine a₃.scr hp (e := adr (4 + j) I) (n := 16) (.inr (by omega_using [ej, hI, hj])) f₄ fun p hp' i hi => ?_
    by_cases e : p = 4 + j ∧ i = I
    · right
      rw [ifp (by omega_using [e]), e.1, e.2, m₄, x₁, act_some, ifn (by omega_using [hl]), ifp rfl]
    · refine .inl ⟨?_, ?_⟩
      · rw [ej]
        by_cases h4 : p < 4
        · rw [adr_lt h4]; omega_using [h4, hi]
        · rw [adr_ge h4]; omega_using [h4, hi, hp', e, hj]
      · by_cases e' : p = l ∧ i = I
        · rw [ifp (by omega_using [e']), ifp e', e'.1, e'.2, act_some, ifp rfl]
        · rw [ifn e']
          by_cases e'' : i < I
          · rw [ifp e'', ifp (by omega_using [e''])]
          · rw [ifn e'']
            by_cases e3 : i < I + 1
            · rw [ifp e3, act_some, ifn (by omega_using [e', e'', e3]), ifn (by omega_using [e, e'', e3])]
            · rw [ifn e3]
  have g : ∀ r, r ≠ .rdx → s₄.gpr r = s.gpr r := fun r hr => by rw [g₄, g₃, u₂.other r hr, u₁.gpr]
  have si : s₆.gpr .rsi = s.gpr .rsi := by rw [u₆.other _ (by decide), u₅.other _ (by decide), g _ (by decide)]
  refine ⟨⟨by rw [u₇.mem, u₆.mem, u₅.mem]; exact a₄, ?_, ?_, ?_⟩, by rw [u₇.gpr, si]; rfl, by rw [z₇, si]; rfl⟩
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, g _ (by decide), h.rax, el, adr_lt hl]
    exact (at'_add _ 32).trans (congrArg (at' σ) (by omega_using []))
  · rw [u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), g _ (by decide), h.rcx, ej, adr_ge (by omega_using [])]
    exact (at'_add _ 64).trans (congrArg (at' σ) (by omega_using []))
  · refine ⟨fun g' hg => ?_, u₇.rd.trans (u₆.rd.trans (u₅.rd.trans (r₄.trans (r₃.trans (u₂.rd.trans (u₁.rd.trans h.keep.2.1)))))),
      u₇.wr.trans (u₆.wr.trans (u₅.wr.trans (w₄.trans (w₃.trans (u₂.wr.trans (u₁.wr.trans h.keep.2.2))))))⟩
    have h' := h.keep.gpr hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    rw [u₇.other g' hg.2.2.2, u₆.other g' hg.2.2.1, u₅.other g' hg.1, g g' hg.2.1, h']

/-! ## Bits of the plan -/

theorem planWord_pos : ∀ js, 0 < planWord js
  | [] => Nat.one_pos
  | _ :: js => Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) (planWord_pos js)) (Nat.le_add_left _ _)

theorem swapBits_lt {j : Swap} (h : swapOk j = true) : swapBits j < 32 := by
  rcases j with _ | ⟨l, s⟩
  · decide
  · have h := (Bool.and_eq_true _ _).mp h
    have h1 := of_decide_eq_true h.1
    have h2 := of_decide_eq_true h.2
    show 1 + 2 * l + 8 * s < 32
    omega_using [h1, h2]

/-- The bits of a word that only its first five hold. -/
theorem and_low {e w c : Nat} (he : e < 32) (hc : c &&& 31 = c) : BitVec.ofNat 64 (e + 32 * w) &&& BitVec.ofNat 64 c = BitVec.ofNat 64 (e &&& c) := by
  have h : ∀ x, x &&& c = x % 32 &&& c := fun x => by
    rw [show x % 32 = x &&& 31 from (Nat.and_two_pow_sub_one_eq_mod x 5).symm, Nat.and_assoc, Nat.and_comm 31, hc]
  rw [← BitVec.ofNat_and, h, show (e + 32 * w) % 32 = e by omega_using [he]]

theorem swap_ok (hp : CPre σ H) {s : State} (h : SQ σ O' (at' σ 800) F D s) {l j w : Nat} (hl : l < 4) (hj : j < 4)
    (h10 : s.gpr .r10 = BitVec.ofNat 64 (swapBits (some (l, j)) + 32 * w)) :
    WP isa swap s fun s' => SQ σ O' (at' σ 800) (fun p i => act (some (l, j)) (fun p => F p i) p) D s' ∧ Keep [.rax, .rdx, .rcx, .rsi] s s' := by
  have hb := swapBits_lt (j := some (l, j)) (by simp [swapOk, hl, hj])
  refine WP.seq (WP.mono (WP.keep [.rax, .rdx, .rcx, .rsi] (Q := fun t => t.mem = s.mem ∧
      t.gpr .rax = (s.gpr .r10 &&& BitVec.ofNat 64 6) + (s.gpr .r10 &&& BitVec.ofNat 64 6) + ((s.gpr .r10 &&& BitVec.ofNat 64 6) + (s.gpr .r10 &&& BitVec.ofNat 64 6)) + s.gpr .rdi ∧
      t.gpr .rcx = s.gpr .rcx + ((s.gpr .r10 &&& BitVec.ofNat 64 24) + (s.gpr .r10 &&& BitVec.ofNat 64 24)) ∧ t.gpr .rsi = BitVec.ofNat 64 25)
    (by xrun; exact ⟨rfl, rfl⟩) (writesOnly_of (by rfl))) fun s₁ ⟨⟨m₁, a₁, c₁, i₁⟩, k₁⟩ => ?_)
  rw [h10, and_low hb (by decide)] at a₁ c₁
  have e6 : swapBits (some (l, j)) &&& 6 = 2 * l := (by decide : ∀ l < 4, ∀ j < 4, swapBits (some (l, j)) &&& 6 = 2 * l) l hl j hj
  have e24 : swapBits (some (l, j)) &&& 24 = 8 * j := (by decide : ∀ l < 4, ∀ j < 4, swapBits (some (l, j)) &&& 24 = 8 * j) l hl j hj
  rw [e6] at a₁
  rw [e24] at c₁
  refine WP.seq (wp_countdown (N := 25) (cnt := .rsi) (by decide) (by decide) (SW σ s O' F D l j)
    (fun I hI t ht _ => swap_step hp h.e.keep.2.2 hl hj hI ht) (fun t ht => ?_) ⟨?_, ?_, ?_, k₁⟩ i₁)
  · refine WP.mono (WP.keep [.rsi, .rcx] (Q := fun t' => t'.mem = t.mem ∧
        t'.gpr .rsi = t.gpr .rdi + BitVec.ofNat 64 800 ∧ t'.gpr .rcx = t.gpr .rdi + BitVec.ofNat 64 2368)
      (by xrun; exact ⟨rfl, rfl⟩) (writesOnly_of (by rfl))) fun s₂ ⟨⟨m₂, hsi, hcx⟩, k₂⟩ => ?_
    have k : Keep [.rax, .rdx, .rcx, .rsi] s s₂ := (ht.keep.trans k₂).mono (by decide)
    have hdi : t.gpr .rdi = σ.gpr .r8 := (ht.keep.gpr (by decide)).trans h.e.rdi
    refine ⟨⟨⟨(h.e.keep.trans k).mono (by decide), (k.gpr (by decide)).trans h.e.rdi, by rw [hsi, hdi], by rw [hcx, hdi],
      (k.gpr (by decide)).trans h.e.r9⟩, ?_⟩, k⟩
    rw [m₂]
    exact ht.m.mono (fun k _ i hi => ifp hi _ _) fun _ _ h => h
  · rw [m₁]
    exact h.m.mono (fun k _ i _ => (ifn (Nat.not_lt_zero _) _ _).symm) fun _ _ h => h
  · rw [a₁, h.e.rdi, BitVec.add_comm _ (σ.gpr .r8), ← BitVec.ofNat_add, ← BitVec.ofNat_add, adr_lt hl]
    exact congrArg (at' σ) (by omega_using [])
  · rw [c₁, h.e.rcx, ← BitVec.ofNat_add, at'_add, adr_ge (by omega_using [])]
    exact congrArg (at' σ) (by omega_using [])

/-! ## A block of the message -/

/-- The states with the first `I` lanes of block `n` absorbed. -/
def XF (σ : State) (n : Nat) (S : Nat → Spec.Sha3.State) (I p i : Nat) : BitVec 64 :=
  if p = 0 ∧ i < I then lns S p i ^^^ σ.mem.readW (σ.gpr .rsi + BitVec.ofNat 64 (136 * n + 8 * i)) 64 else lns S p i

theorem XF_last (hg : Good js H) {n p i : Nat} (hn : n < js.length) (ha : absorbs (stepAt js n) = true) (hi : i < 25) :
    XF σ n (W σ H js n) 17 p i = lns (X σ H js n) p i := by
  have hH := hg.abs n hn ha
  unfold XF
  by_cases h : p = 0
  · subst h
    have e : X σ H js n 0 = _ := ifp ⟨rfl, ha⟩ _ _
    rw [lns, lns, e, xorB_lane _ _ _ (by omega_using [hH.1]) hi, W, hH.2, val, ifp rfl]
    by_cases h17 : i < 17
    · rw [ifp ⟨rfl, h17⟩, ifp h17]
    · rw [ifn (fun h => h17 h.2), ifn h17]
  · rw [ifn (fun h' => h h'.1), lns, lns, X, ifn (fun h' => h h'.1)]

theorem xor_ok (hp : CPre σ H) (hg : Good js H) {n : Nat} (hn : n < js.length) (ha : absorbs (stepAt js n) = true) {s : State} (h : SQ σ O' v (lns (W σ H js n)) D s)
    (h11 : s.gpr .r11 = σ.gpr .rsi + BitVec.ofNat 64 (136 * n)) :
    WP isa xorBlock s fun s' => SQ σ O' v (lns (X σ H js n)) D s' ∧ s'.gpr .r11 = σ.gpr .rsi + BitVec.ofNat 64 (136 * (n + 1)) ∧ Keep [.rax, .rdx, .r11] s s' := by
  have hH := (hg.abs n hn ha).1
  refine WP.mono (loopN_ok (by decide) (by decide) (by decide) (fun I t => SQ σ O' v (XF σ n (W σ H js n) I) D t ∧
      t.gpr .r11 = σ.gpr .rsi + BitVec.ofNat 64 (136 * n + 8 * I) ∧ Keep [.rax, .rdx, .r11] s t)
    (fun I t t' h hm hk _ => ⟨h.1.regs hm hk (by decide), (hk.gpr (by decide)).trans h.2.1, (h.2.2.trans hk).mono (by decide)⟩)
    ⟨h.mono (fun _ _ _ _ => (ifn (fun h => Nat.not_lt_zero _ h.2) _ _).symm) fun _ _ h => h, h11, Keep.refl _ _⟩ fun I hI t ⟨ht, t11, tk⟩ hdx => ?_)
    fun _ h => ⟨h.1.mono (fun _ _ _ hi => XF_last hg hn ha hi) fun _ _ h => h, by rw [h.2.1]; exact congrArg (_ + BitVec.ofNat 64 ·) (by omega_using []), h.2.2⟩
  have hx : t.gpr .rdx = at' σ (32 * I) := by rw [hdx, h.e.rdi]
  have hb : 136 * n + 8 * I + 8 ≤ 136 * H := by omega_using [hH, hI]
  refine wp_vmovqLd (a := σ.gpr .rsi + BitVec.ofNat 64 (136 * n + 8 * I)) (by rw [ea_at, t11, BitVec.add_zero])
    (by rw [ht.e.keep.2.1, ht.e.keep.2.2]; exact hp.msg _ _ hb) fun s₁ u₁ => ?_
  refine wp_vxorLd (p := at' σ (32 * I)) (by rw [ea_at, u₁.gpr, hx]; exact BitVec.add_zero _)
    (by rw [u₁.rd, u₁.wr]; exact in_scr' hp ht.e.keep.2.2 (by omega_using [hI])) fun s₂ u₂ => ?_
  have h₂ := ht.regs (u₂.mem.trans u₁.mem) (rs := []) ⟨fun _ _ => by rw [u₂.gpr, u₁.gpr], u₂.rd.trans u₁.rd, u₂.wr.trans u₁.wr⟩ (by simp)
  refine row_ok (F' := XF σ n (W σ H js n) (I + 1)) hp h₂ (I := I) (by omega_using [hI]) (by rw [u₂.gpr, u₁.gpr, hx]; exact BitVec.add_zero _) (fun p hp' i hi => ?_)
    fun s₃ h₃ g₃ _ => wp_addi fun s₄ u₄ => wp_nil ?_
  · by_cases e : p < 4 ∧ i = I
    · obtain ⟨h4, e⟩ := e
      subst e
      have hl := ht.m.lanes p hp' i hi
      rw [adr_lt h4] at hl
      rw [ifp ⟨h4, rfl⟩, u₂.val p h4, u₁.val p h4, u₁.mem, at'_add, hl]
      unfold XF
      by_cases h0 : p = 0
      · rw [ifp h0, ifn (show ¬ (p = 0 ∧ i < i) by omega_using []), ifp (show p = 0 ∧ i < i + 1 from ⟨h0, Nat.lt_succ_self _⟩), BitVec.xor_comm,
          ht.m.frame.readW (Offset.contains_base _ hb (by omega_using [hb, hp.hH])) hp.dmsg (by decide)]
      · rw [ifn h0, ifn (show ¬ (p = 0 ∧ i < i) by omega_using []), ifn (show ¬ (p = 0 ∧ i < i + 1) by omega_using [h0])]; exact BitVec.zero_xor.symm
    · rw [ifn e]
      unfold XF
      by_cases h1 : p = 0 ∧ i < I
      · rw [ifp h1, ifp (by omega_using [h1])]
      · rw [ifn h1, ifn (by omega_using [h1, e])]
  · have g : ∀ r, r ≠ .r11 → s₄.gpr r = t.gpr r := fun r hr => by rw [u₄.other r hr, g₃, u₂.gpr, u₁.gpr]
    refine ⟨⟨h₃.regs u₄.mem (rs := [.r11]) ⟨fun r hr => u₄.other r (by simpa using hr), u₄.rd, u₄.wr⟩ (by decide), ?_, ?_⟩, g _ (by decide), g _ (by decide)⟩
    · rw [u₄.gpr, g₃, u₂.gpr, u₁.gpr, t11]
      exact Offset.add_add _ _ 8
    · exact (tk.trans (rs' := [.r11]) ⟨fun r hr => g r (by simpa using hr), u₄.rd.trans (h₃.e.keep.2.1.trans ht.e.keep.2.1.symm),
        u₄.wr.trans (h₃.e.keep.2.2.trans ht.e.keep.2.2.symm)⟩).mono (by decide)

/-! ## The permutation and the outputs -/

theorem perm_ok {fast : Bool} (hp : CPre σ H) {S : Nat → Spec.Sha3.State} {s : State} (h : SQ σ O' (at' σ 800) (lns S) D s) :
    WP isa (permute4 fast) s fun s' => SQ σ O' (at' σ 800) (lns fun p => if p < 4 then keccakF (S p) else S p) D s' ∧ Keep [.rax, .rdx] s s' := by
  have hw := h.e.keep.2.2
  have hpre : Pre4 s (σ.gpr .r8) (at' σ 800) :=
    ⟨fun i _ => in_scr hp hw (by omega_arith), fun i _ => by rw [at'_add]; exact in_scr hp hw (by omega_arith),
      Offset.base_disjoint _ (by decide) (by decide)⟩
  refine WP.mono (permute4_ok hpre h.e.rdi h.e.rsi (A := S) (fun i hi k hk => by
    have := h.m.lanes k (Nat.lt_of_lt_of_le hk (by decide)) i hi
    rwa [adr_lt hk] at this) fast)
    fun s' ⟨hl, hf, hrd, hwr, hg⟩ => ?_
  have hk : Keep [.rax, .rdx] s s' := ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact hg r hr.1 hr.2, hrd, hwr⟩
  refine ⟨⟨h.e.regs hk (by decide), h.m.scr hp (e := 0) (n := 1600) (by decide) (hf.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩) fun p hp' i hi => ?_⟩, hk⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [at', BitVec.add_zero]; exact Region.sub_prefix (by decide)
    · exact Offset.sub _ (by decide) (by decide)
  · by_cases h4 : p < 4
    · right
      rw [lns, ifp h4, adr_lt h4]; exact hl i hi p h4
    · rw [lns, ifn h4, adr_ge h4]; exact .inl ⟨by omega_using [h4], rfl⟩

/-- After writes to the output. -/
theorem M.outs (hp : CPre σ H) {m m' : Mem} (h : M σ O' F D m) (hf : Frame [outR σ] m m') (ho : ∀ a < 5984, D' a → m' (oB σ a) = O' a) :
    M σ O' F D' m' := by
  have e : outR σ = ⟨oB σ 0, 5984⟩ := by rw [oB, BitVec.add_zero]
  refine ⟨h.frame.trans (hf.sub fun r hr => ⟨outR σ, by simp, by rw [List.mem_singleton.mp hr]; exact fun _ h => h⟩),
    fun p hp' i hi => ?_, ho⟩
  · rw [word_frame hf (by rw [e]; exact (out_scr hp (by decide) (adr_bound hp' hi).1).symm)]; exact h.lanes p hp' i hi

/-- Byte `q` of a lane of the output. -/
theorem O_lane {n k i q : Nat} (hn : n < 11) (hi : i < 17) (hq : q < 8) :
    O σ H js (1496 * k + 136 * n + 8 * i + q) = (lns (W σ H js (n + 1)) k i).extractLsb' (8 * q) 8 := by
  rw [O, show (1496 * k + 136 * n + 8 * i + q) % 1496 / 136 = n by omega_using [hn, hi, hq], show (1496 * k + 136 * n + 8 * i + q) / 1496 = k by omega_using [hn, hi, hq],
    show (1496 * k + 136 * n + 8 * i + q) % 1496 % 136 = 8 * i + q by omega_using [hn, hi, hq], byteOf_eq _ (by omega_using [hi]) hq, lns, getElem!_eq _ (by omega_using [hi])]

/-- The bytes of the blocks before `n`, and `x` bytes of block `n`. -/
abbrev Dn (n x a : Nat) : Prop := a % 1496 < 136 * n + x

theorem ext_step (hp : CPre σ H) {n J : Nat} (hn : n < 11) (hJ : J < 4) {s : State} (h : SQ σ (O σ H js) v (lns (W σ H js (n + 1))) (Dn n (32 * J)) s)
    (h8 : s.gpr .r8 = oB σ (136 * n + 32 * J)) (hdx : s.gpr .rdx = at' σ (128 * J)) :
    WP isa (.block (tr4 .rdx .r8 0 0 1496 0 ++ ([.alu .add .r8 (.imm 32)] : List Instr))) s fun s' =>
      SQ σ (O σ H js) v (lns (W σ H js (n + 1))) (Dn n (32 * (J + 1))) s' ∧ s'.gpr .r8 = oB σ (136 * n + 32 * (J + 1)) ∧ Keep [.r8] s s' := by
  have hw := h.e.keep.2.2
  have hR : ∀ r ∈ unzipR (σ.gpr .rdx) (136 * n + 32 * J) 1496 4, ∃ k < 4, r = ⟨oB σ (136 * n + 32 * J + 1496 * k), 32⟩ := fun r hr => by
    simp only [unzipR, List.mem_map, List.mem_range] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    exact ⟨k, hk, rfl⟩
  have pre : UnzPre s (σ.gpr .r8) (σ.gpr .rdx) (128 * J) (136 * n + 32 * J) 1496 4 fun k i => lns (W σ H js (n + 1)) k (4 * J + i) := by
    refine ⟨fun i hi k hk => ?_, fun i hi => in_scr' hp hw (by omega_using [hi, hJ]), fun k hk a m hm => ?_, fun r hr => ?_,
      by decide, by omega_using [hn, hJ], by omega_using [hJ]⟩
    · rw [show 128 * J + (32 * i + 8 * k) = 32 * (4 * J + i) + 8 * k by omega_using [], ← adr_lt hk]
      exact h.m.lanes k (Nat.lt_of_lt_of_le hk (by decide)) _ (by omega_using [hi, hJ])
    · rw [hw]; exact hp.out _ _ (by omega_using [hm, hk, hn, hJ])
    · obtain ⟨k, hk, rfl⟩ := hR r hr
      exact (out_scr hp (by omega_using [hk, hn, hJ]) (by omega_using [hJ])).symm
  rw [WP.block_append_iff]
  refine WP.mono (WP.keep [] (tr4_ok pre (by decide) (by decide) (fun x => by rw [hdx, at'_add, Nat.zero_add])
    (fun x => by rw [h8, Offset.add_add, Nat.zero_add]) (i := 0) (by decide)
    ⟨fun _ _ => rfl, rfl, rfl, Frame.refl _ _, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩) (writesOnly_of (by rfl)))
    fun s₁ ⟨u, k₁⟩ => wp_addi fun s₂ u₂ => wp_nil ?_
  have hk : Keep [.r8] s s₂ := ⟨fun r hr => by rw [u₂.other r (by simpa using hr), k₁.gpr (by simp)], u₂.rd.trans k₁.2.1, u₂.wr.trans k₁.2.2⟩
  refine ⟨⟨h.e.regs hk (by decide), ?_⟩, by rw [u₂.gpr, k₁.gpr (by simp), h8]; exact (Offset.add_add _ _ 32), hk⟩
  rw [u₂.mem]
  refine h.m.outs hp (u.fr.sub fun r hr => ⟨outR σ, List.mem_singleton_self _, by
    obtain ⟨k, hk, rfl⟩ := hR r hr
    exact Offset.sub_base _ (by omega_using [hk, hn, hJ])⟩) fun a ha hd => ?_
  by_cases e : 136 * n + 32 * J ≤ a % 1496
  · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le e
    have hq' : q < 32 := by unfold Dn at hd; omega_using [hd, hq]
    have ha' : a = 136 * n + 32 * J + (1496 * (a / 1496) + q) := by omega_using [hq]
    rw [ha', u.byte (by omega_using [ha]) hq' (by omega_using [hq']),
      show 136 * n + 32 * J + (1496 * (a / 1496) + q) = 1496 * (a / 1496) + 136 * n + 8 * (4 * J + q / 8) + q % 8 by omega_using [],
      O_lane hn (by omega_using [hJ, hq']) (by omega_using [])]
  · rw [u.old (by decide) (by omega_using [hn, hJ]) (by omega_using [ha]) fun j hj => by omega_using [e, hj, ha, hn, hJ]]
    exact h.m.out a ha (Nat.lt_of_not_le e)

theorem lane_step (hp : CPre σ H) {n K : Nat} (hn : n < 11) (hK : K < 4) {s : State}
    (h : SQ σ (O σ H js) v (lns (W σ H js (n + 1))) (fun a => Dn n 128 a ∨ Dn n 136 a ∧ a < 1496 * K) s) (h8 : s.gpr .r8 = oB σ (136 * n + 128)) :
    WP isa (.block [.mov .rax (.mem (at_ .rdi (512 + 8 * K))), .store (at_ .r8 (1496 * K)) .rax]) s fun s' =>
      SQ σ (O σ H js) v (lns (W σ H js (n + 1))) (fun a => Dn n 128 a ∨ Dn n 136 a ∧ a < 1496 * (K + 1)) s' ∧ Keep [.rax] s s' := by
  have hw := h.e.keep.2.2
  refine wp_movm (a := at' σ (32 * 16 + 8 * K)) (by rw [ea_at, h.e.rdi]) (in_scr' hp hw (by omega_using [hK])) fun s₁ u₁ => ?_
  refine wp_store (a := oB σ (1496 * K + 136 * n + 8 * 16)) (by
      rw [ea_at, u₁.other _ (by decide), h8, Offset.add_add]; exact congrArg (oB σ) (by omega_using []))
    (by rw [u₁.wr, hw]; exact hp.out _ _ (by omega_using [hn, hK])) fun s₂ g₂ m₂ r₂ w₂ => wp_nil ?_
  have hk : Keep [.rax] s s₂ := ⟨fun r hr => by rw [g₂, u₁.other r (by simpa using hr)], r₂.trans u₁.rd, w₂.trans u₁.wr⟩
  have hf : Frame [⟨oB σ (1496 * K + 136 * n + 8 * 16), 8⟩] s.mem s₂.mem := by
    rw [m₂, u₁.mem]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  refine ⟨⟨h.e.regs hk (by decide), h.m.outs hp (hf.sub fun r hr => ⟨outR σ, List.mem_singleton_self _, by
    rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (by omega_using [hK, hn])⟩) fun a ha hd => ?_⟩, hk⟩
  by_cases e : 1496 * K + 136 * n + 8 * 16 ≤ a ∧ a < 1496 * K + 136 * n + 8 * 16 + 8
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le e.1
    have hq : q < 8 := by omega_using [e]
    rw [O_lane hn (by decide) hq, ← h.m.lanes K (Nat.lt_of_lt_of_le hK (by decide)) 16 (by decide), adr_lt hK, ← u₁.gpr, oB, ← Offset.add_add,
      ← byte_readW s₂.mem (σ.gpr .rdx + BitVec.ofNat 64 (1496 * K + 136 * n + 8 * 16)) (show 8 * (q + 1) ≤ 64 by omega_using [hq]), m₂, Mem.readW_writeW_self64]
  · rw [byte_frame hf (Offset.disjoint _ (by omega_using [e]) (by omega_using [ha]) (by omega_using [hK, hn]))]
    exact h.m.out a ha (by unfold Dn at hd ⊢; omega_using [hd, e, hn, hK])

theorem ext_ok (hp : CPre σ H) {n : Nat} (hn : n < 11) {s : State} (h : SQ σ (O σ H js) v (lns (W σ H js (n + 1))) (Dn n 0) s) (h8 : s.gpr .r8 = oB σ (136 * n)) :
    WP isa extract s fun s' => SQ σ (O σ H js) v (lns (W σ H js (n + 1))) (Dn n 136) s' ∧ s'.gpr .r8 = oB σ (136 * n + 128) ∧ Keep [.rax, .rdx, .r8] s s' := by
  refine WP.seq (WP.mono (loopN_ok (by decide) (by decide) (by decide) (fun J t => SQ σ (O σ H js) v (lns (W σ H js (n + 1))) (Dn n (32 * J)) t ∧
      t.gpr .r8 = oB σ (136 * n + 32 * J) ∧ Keep [.rax, .rdx, .r8] s t)
    (fun J t t' h hm hk _ => ⟨h.1.regs hm hk (by decide), (hk.gpr (by decide)).trans h.2.1, (h.2.2.trans hk).mono (by decide)⟩)
    ⟨h, h8, Keep.refl _ _⟩ fun J hJ t ⟨ht, t8, tk⟩ hdx => WP.mono (ext_step hp hn hJ ht t8 (by rw [hdx, h.e.rdi]))
      fun t' ⟨h', e', k'⟩ => ⟨⟨h', e', (tk.trans k').mono (by decide)⟩, k'.gpr (by decide), k'.gpr (by decide)⟩) fun s₁ ⟨h₁, e₁, k₁⟩ => ?_)
  refine WP.mono (wp_range_flatMap (M := isa) (fun K t => SQ σ (O σ H js) v (lns (W σ H js (n + 1))) (fun a => Dn n 128 a ∨ Dn n 136 a ∧ a < 1496 * K) t ∧
      Keep [.rax, .rdx, .r8] s t ∧ t.gpr .r8 = oB σ (136 * n + 128)) (fun K t hK ht => WP.mono (lane_step hp hn hK ht.1 ht.2.2) fun t' ⟨h', k'⟩ =>
        ⟨h', (ht.2.1.trans k').mono (by decide), (k'.gpr (by decide)).trans ht.2.2⟩) 4 (Nat.le_refl _) s₁
    ⟨h₁.mono (fun _ _ _ _ => rfl) fun _ _ h => h.elim id fun h => absurd h.2 (Nat.not_lt_zero _), k₁, e₁⟩) fun _ h =>
      ⟨h.1.mono (fun _ _ _ _ => rfl) fun _ ha h => .inr ⟨h, ha⟩, h.2.2, h.2.1⟩

/-! ## The loop -/

theorem act_map {α β : Type} (j : Swap) (f : Nat → α) (g : α → β) (p : Nat) : act j (fun p => g (f p)) p = g (act j f p) := by
  rw [act_src, act_src j f]

/-- The word of the steps from `n`. -/
abbrev rest (js : List Swap) (n : Nat) : Nat := planWord (js.drop n)

theorem rest_succ {n : Nat} (hn : n < js.length) : rest js n = swapBits (stepAt js n) + 32 * rest js (n + 1) := by
  rw [rest, List.drop_eq_getElem_cons hn, planWord, stepAt, List.getD, List.getElem?_eq_getElem hn, Option.getD_some]

theorem rest_le (n : Nat) (hn : n ≤ js.length) : rest js n ≤ planWord js := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have := ih (Nat.le_of_succ_le hn)
    rw [rest_succ hn] at this
    omega_using [this]

theorem rest_one {n : Nat} (hn : n ≤ js.length) : rest js n = 1 ↔ n = js.length := by
  by_cases h : n = js.length
  · rw [h, rest, List.drop_length]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  · have h' : n < js.length := Nat.lt_of_le_of_ne hn h
    have : 0 < rest js (n + 1) := planWord_pos _
    rw [rest_succ h']
    omega_using [h, this]

theorem shr_word {e w : Nat} (he : e < 32) (h : e + 32 * w < 2 ^ 64) : BitVec.ofNat 64 (e + 32 * w) >>> 5 = BitVec.ofNat 64 w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega_using [h])]
  omega_using [he]

theorem one_word {w : Nat} (h : w < 2 ^ 64) : (BitVec.ofNat 64 w - 1#64 == 0#64) = decide (w = 1) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  have := congrArg BitVec.toNat e
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this

/-- What it keeps. -/
structure IB (σ : State) (H : Nat) (js : List Swap) (n : Nat) (s : State) : Prop where
  sq : SQ σ (O σ H js) (at' σ 800) (lns (W σ H js n)) (Dn n 0) s
  r8 : s.gpr .r8 = oB σ (136 * n)
  r10 : s.gpr .r10 = BitVec.ofNat 64 (rest js n)
  r11 : n < js.length → absorbs (stepAt js n) = true → s.gpr .r11 = σ.gpr .rsi + BitVec.ofNat 64 (136 * n)

theorem isX {j : Swap} (h : swapOk j = true) : (BitVec.ofNat 64 (swapBits j &&& 7) - 1#64 == 0#64) = !absorbs j := by
  rcases j with _ | ⟨l, s⟩
  · decide
  · have h := (Bool.and_eq_true _ _).mp h
    exact (by decide : ∀ l < 4, ∀ s < 4, (BitVec.ofNat 64 (swapBits (some (l, s)) &&& 7) - 1#64 == 0#64) = !absorbs (some (l, s))) l
      (of_decide_eq_true h.1) s (of_decide_eq_true h.2)

theorem isS {j : Swap} (h : swapOk j = true) : ((BitVec.ofNat 64 (swapBits j &&& 1)).setWidth 32 == 0#32) = j.isNone := by
  rcases j with _ | ⟨l, s⟩
  · decide
  · have h := (Bool.and_eq_true _ _).mp h
    exact (by decide : ∀ l < 4, ∀ s < 4, ((BitVec.ofNat 64 (swapBits (some (l, s)) &&& 1)).setWidth 32 == 0#32) = false) l
      (of_decide_eq_true h.1) s (of_decide_eq_true h.2)

theorem maybe_xor (hp : CPre σ H) (hg : Good js H) {n : Nat} (hn : n < js.length) {s : State} (h : IB σ H js n s) {rst : Prog isa} {Q : State → Prop}
    (k : ∀ s', SQ σ (O σ H js) (at' σ 800) (lns (X σ H js n)) (Dn n 0) s' → (absorbs (stepAt js n) = true → s'.gpr .r11 = σ.gpr .rsi + BitVec.ofNat 64 (136 * (n + 1))) →
      Keep [.rax, .rdx, .r11] s s' → WP isa rst s' Q) :
    WP isa (.seq (.block [.mov .rax (.reg .r10), .alu .and .rax (.imm 7), .alu .cmp .rax (.imm 1)]) (.seq (.ite .ne xorBlock (.block [])) rst)) s Q := by
  have hok := hg.ok n hn
  refine WP.seq (WP.mono (WP.keep [.rax] (Q := fun t => t.mem = s.mem ∧ t.zf = some ((s.gpr .r10 &&& BitVec.ofNat 64 7) - 1#64 == 0#64))
    (by xrun; exact rfl) (writesOnly_of (by rfl))) fun s₁ ⟨⟨m₁, z₁⟩, k₁⟩ => ?_)
  rw [h.r10, rest_succ hn, and_low (swapBits_lt hok) (by decide), isX hok] at z₁
  have h₁ := h.sq.regs m₁ k₁ (by decide)
  refine WP.seq (WP.mono (WP.ite (M := isa) (Q := fun s' => SQ σ (O σ H js) (at' σ 800) (lns (X σ H js n)) (Dn n 0) s' ∧
    (absorbs (stepAt js n) = true → s'.gpr .r11 = σ.gpr .rsi + BitVec.ofNat 64 (136 * (n + 1))) ∧ Keep [.rax, .rdx, .r11] s s') (absorbs (stepAt js n))
    (show s₁.zf.map (!·) = _ by rw [z₁, Option.map_some, Bool.not_not]) (fun hb => ?_) fun hb => ?_) fun s' h => k s' h.1 h.2.1 h.2.2)
  · exact WP.mono (xor_ok hp hg hn hb h₁ ((k₁.gpr (by decide)).trans (h.r11 hn hb))) fun s₂ ⟨h₂, e₂, k₂⟩ => ⟨h₂, fun _ => e₂, (k₁.trans k₂).mono (by decide)⟩
  · exact wp_nil ⟨h₁.mono (fun p _ i _ => by rw [lns, lns, X, ifn (fun h => by rw [hb] at h; cases h.2)]) fun _ _ h => h, (fun h => by rw [hb] at h; cases h), k₁.mono (by decide)⟩

theorem maybe_swap (hp : CPre σ H) (hg : Good js H) {n : Nat} (hn : n < js.length) {s : State} (h : SQ σ O' (at' σ 800) (lns (X σ H js n)) D s)
    (h10 : s.gpr .r10 = BitVec.ofNat 64 (rest js n)) {rst : Prog isa} {Q : State → Prop}
    (k : ∀ s', SQ σ O' (at' σ 800) (lns (Y σ H js n)) D s' → Keep [.rax, .rdx, .rcx, .rsi] s s' → WP isa rst s' Q) :
    WP isa (.seq (.block [.alu32 .test .r10 (.imm 1)]) (.seq (.ite .ne swap (.block [])) rst)) s Q := by
  have hok := hg.ok n hn
  refine WP.seq (WP.mono (WP.keep [.r10] (Q := fun t => t.mem = s.mem ∧ t.gpr .r10 = s.gpr .r10 ∧ t.zf = some ((s.gpr .r10).setWidth 32 &&& 1#32 == 0#32))
    (by xrun; exact rfl) (writesOnly_of (by rfl))) fun s₁ ⟨⟨m₁, e10, z₁⟩, k₁⟩ => ?_)
  replace k₁ : Keep [] s s₁ := ⟨fun r _ => by
    by_cases e : r = .r10
    · rw [e, e10]
    · exact k₁.gpr (by simpa using e), k₁.2⟩
  have h₁ := h.regs m₁ k₁ (by simp)
  rw [show (1#32 : BitVec 32) = (BitVec.ofNat 64 1).setWidth 32 from rfl, ← BitVec.setWidth_and, h10, rest_succ hn, and_low (swapBits_lt hok) (by decide), isS hok] at z₁
  have k₁' : Keep [.rax, .rdx, .rcx, .rsi] s s₁ := k₁.mono (by simp)
  refine WP.seq (WP.mono (WP.ite (M := isa) (Q := fun s' => SQ σ O' (at' σ 800) (lns (Y σ H js n)) D s' ∧ Keep [.rax, .rdx, .rcx, .rsi] s s') (!(stepAt js n).isNone)
    (show s₁.zf.map (!·) = _ by rw [z₁]; rfl) (fun hb => ?_) fun hb => ?_) fun s' h => k s' h.1 h.2)
  · obtain ⟨⟨l, j⟩, e⟩ : ∃ x, stepAt js n = some x := by
      cases e : stepAt js n with
      | none => rw [e] at hb; cases hb
      | some x => exact ⟨x, rfl⟩
    rw [e] at hok
    have hok := (Bool.and_eq_true _ _).mp hok
    refine WP.mono (swap_ok hp h₁ (of_decide_eq_true hok.1) (of_decide_eq_true hok.2) (w := rest js (n + 1)) (by rw [k₁.gpr (by simp), h10, rest_succ hn, e]))
      fun s₂ ⟨h₂, k₂⟩ => ⟨h₂.mono (fun p _ i _ => ?_) fun _ _ h => h, (k₁'.trans k₂).mono (by decide)⟩
    rw [lns, Y, e]
    exact act_map _ (X σ H js n) (·[i]!) p
  · refine wp_nil ⟨h₁.mono (fun p _ i _ => ?_) fun _ _ h => h, k₁'⟩
    cases e : stepAt js n with
    | none => rw [lns, lns, Y, e]; rfl
    | some x => rw [e] at hb; cases hb

theorem step_ok {fast : Bool} (hp : CPre σ H) (hg : Good js H) {n : Nat} (hn : n < js.length) {s : State} (h : IB σ H js n s) :
    WP isa (step (Impl.Sha3.X86_64.X4.permute4 fast)) s fun s' => IB σ H js (n + 1) s' ∧ s'.zf = some (decide (n + 1 = js.length)) := by
  have hn' : n < 11 := Nat.lt_of_lt_of_le hn hg.len
  have hw := Nat.lt_of_le_of_lt (rest_le n (Nat.le_of_lt hn)) hg.word
  rw [rest_succ hn] at hw
  have he := swapBits_lt (hg.ok n hn)
  unfold step
  refine maybe_xor hp hg hn h fun s₁ h₁ e₁ k₁ => maybe_swap hp hg hn h₁ ((k₁.gpr (by decide)).trans h.r10) fun s₂ h₂ k₂ => ?_
  refine WP.seq (WP.mono (perm_ok hp h₂) fun s₅ ⟨h₅, k₅⟩ => ?_)
  have k₂₅ : Keep [.rax, .rdx, .rcx, .rsi] s₁ s₅ := (k₂.trans k₅).mono (by decide)
  refine WP.seq (WP.mono (ext_ok (js := js) hp hn' (h₅.mono (fun p _ i _ => congrArg (·[i]!) (Y_next hg hn p)) fun _ _ h => h)
    (by rw [k₂₅.gpr (by decide), k₁.gpr (by decide), h.r8])) fun s₆ ⟨h₆, o₆, k₆⟩ => ?_)
  have k₁₆ : Keep [.rax, .rdx, .rcx, .rsi, .r8] s₁ s₆ := (k₂₅.trans k₆).mono (by decide)
  have t₆ : s₆.gpr .r10 = BitVec.ofNat 64 (rest js n) := by rw [k₁₆.gpr (by decide), k₁.gpr (by decide), h.r10]
  refine WP.mono (WP.keep [.r8, .r10] (Q := fun t => t.mem = s₆.mem ∧ t.gpr .r8 = s₆.gpr .r8 + BitVec.ofNat 64 8 ∧ t.gpr .r10 = s₆.gpr .r10 >>> 5 ∧
      t.zf = some (s₆.gpr .r10 >>> 5 - 1#64 == 0#64))
    (by xrun; exact ⟨rfl, rfl⟩) (writesOnly_of (by rfl))) fun s₇ ⟨⟨m₇, o₇, t₇, z₇⟩, k₇⟩ => ?_
  rw [t₆, rest_succ hn, shr_word he hw] at t₇ z₇
  rw [one_word (by omega_using [hw])] at z₇
  refine ⟨⟨(h₆.regs m₇ k₇ (by decide)).mono (fun _ _ _ _ => rfl) fun _ _ h => by unfold Dn at h ⊢; omega_using [h], ?_, t₇, fun hl ha => ?_⟩, ?_⟩
  · rw [o₇, o₆]; exact Offset.add_add _ _ 8
  · rw [k₇.gpr (by decide), k₁₆.gpr (by decide), e₁ (hg.nxt n hn ha hl)]
  · rw [z₇]; exact congrArg _ (decide_eq_decide.mpr (rest_one hn))

theorem steps_ok {fast : Bool} (hp : CPre σ H) (hg : Good js H) (h0 : 0 < js.length) {s : State} (h : IB σ H js 0 s) :
    WP isa (.loop (step (Impl.Sha3.X86_64.X4.permute4 fast)) .ne) s (IB σ H js js.length) := by
  refine WP.loop (M := isa) (fun m s => ∃ n, m = js.length - n ∧ n < js.length ∧ IB σ H js n s) ?_ js.length s ⟨0, rfl, h0, h⟩
  rintro m s ⟨n, rfl, hn, h⟩
  refine WP.mono (step_ok hp hg hn h) fun s' ⟨h', z'⟩ => ?_
  have z : isa.eval .ne s' = some !decide (n + 1 = js.length) := by show s'.zf.map (!·) = _; rw [z']; rfl
  by_cases e : n + 1 = js.length
  · rw [e] at h'
    exact .inl ⟨by rw [z, e, decide_eq_true rfl]; rfl, h'⟩
  · exact .inr ⟨by rw [z, decide_eq_false e]; rfl, js.length - (n + 1), by omega_using [hn], n + 1, rfl, Nat.lt_of_le_of_ne hn e, h'⟩

/-- The core, whose states and output are those of the plan. -/
theorem core_ok (fast : Bool) (hp : CPre σ H) (hg : Good js H) (h0 : 0 < js.length) (h9 : σ.gpr .r9 = BitVec.ofNat 64 (planWord js)) :
    WP isa (coreI fast) σ (IB σ H js js.length) := by
  refine WP.seq (WP.mono (setup_ok (O σ H js)) fun s₀ ⟨h₀, z₀⟩ => WP.seq (WP.mono (zero_ok hp h₀ z₀) fun s₁ ⟨h₁, z₁⟩ =>
    WP.seq (WP.mono (zero8_ok hp h₁ z₁) fun s₂ h₂ => WP.seq ?_)))
  rw [WP.block_append_iff]
  refine WP.mono (seeds_ok hp h₂) fun s₃ h₃ => WP.mono (WP.keep [.r10, .rsi] (Q := fun t => t.mem = s₃.mem ∧ t.gpr .r10 = s₃.gpr .rsi ∧
    t.gpr .rsi = s₃.gpr .rdi + BitVec.ofNat 64 800) (by xrun; exact rfl) (writesOnly_of (by rfl))) fun s₄ ⟨⟨m₄, e10, esi⟩, k₄⟩ =>
      steps_ok hp hg h0 ⟨⟨⟨(h₃.1.e.keep.trans k₄).mono (by decide), (k₄.gpr (by decide)).trans h₃.1.e.rdi, by rw [esi, h₃.1.e.rdi],
        (k₄.gpr (by decide)).trans h₃.1.e.rcx, (k₄.gpr (by decide)).trans h₃.1.e.r9⟩, ?_⟩, ?_, by rw [e10, h₃.1.e.rsi, h9]; rfl, fun _ _ => ?_⟩
  · rw [m₄]
    refine h₃.1.m.mono (fun p _ i hi => ?_) fun a _ h => absurd h (Nat.not_lt_zero _)
    rw [lns, W, val]
    show T σ (sid p) i = (if sid p = 0 then _ else _)[i]!
    by_cases h0 : sid p = 0
    · rw [T, ifp h0, ifp h0]; exact (zero_get hi).symm
    · rw [T, ifn h0, ifn h0]; rfl
  · rw [k₄.gpr (by decide), h₃.2.2.2]; exact (BitVec.add_zero _).symm
  · rw [k₄.gpr (by decide), h₃.2.2.1]; exact (BitVec.add_zero _).symm

theorem core_inlineOk (fast : Bool) : (core fast).InlineOk = true := by cases fast <;> lit_decide

/-- `core`, whose final state is that of `coreI` but for the 8 bytes below the stack pointer, where
its calls store their return address. -/
theorem core_call (fast : Bool) (hp : CPre σ H) (hg : Good js H) (h0 : 0 < js.length) (h9 : σ.gpr .r9 = BitVec.ofNat 64 (planWord js))
    (hc : Clear (_root_.VG.X86_64.hole (σ.gpr .rsp)) σ) :
    WP isa (core fast) σ fun t => ∃ b, IB σ H js js.length b ∧ t.gpr = b.gpr ∧ t.rd = b.rd ∧ t.wr = b.wr ∧
      Frame [_root_.VG.X86_64.hole (σ.gpr .rsp)] b.mem t.mem :=
  WP.mono (WP.of_inline (core_inlineOk fast) hc (Q := IB σ H js js.length)
      (by rw [show (core fast).inline = coreI fast from rfl]; exact core_ok fast hp hg h0 h9))
    fun _ ⟨b, hv, u, e, _, hb⟩ => ⟨b, hb, by rw [e]; rfl, by rw [e]; rfl, by rw [e]; rfl, fun x hx => by
      rw [e]; exact State.patch_mem (u := u) (hx _ (List.mem_singleton_self _))⟩

/-! ## The contract -/

/-- The contract of a function that absorbs the `H` blocks at `msg` into the state it writes to `st`, and writes
the first 680 bytes of the seeds of the next `m` masks to `out + 680 (r + 1)`. It may write 16 bytes below `rsp`. -/
def aheadW (w H m : Nat) : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rdi, 72⟩, ⟨s.gpr .rsi, 136 * H⟩] ∧ s.wr = [⟨s.gpr .rdx, 6528⟩, ⟨s.gpr .rcx, 200⟩, ⟨s.gpr .r8, w⟩] ∧
    kapOf s + 7 ≤ 2 ^ 16 ∧
    (∀ r ∈ [(⟨s.gpr .rdx, 6528⟩ : Region), ⟨s.gpr .rcx, 200⟩, ⟨s.gpr .r8, w⟩],
      Region.Disjoint ⟨s.gpr .rdi, 72⟩ r ∧ Region.Disjoint ⟨s.gpr .rsi, 136 * H⟩ r ∧ (retR s).Disjoint r ∧ (below (s.gpr .rsp) 16).Disjoint r) ∧
    Region.Disjoint ⟨s.gpr .rdi, 72⟩ (below (s.gpr .rsp) 16) ∧ Region.Disjoint ⟨s.gpr .rsi, 136 * H⟩ (below (s.gpr .rsp) 16) ∧
    Region.Disjoint ⟨s.gpr .rdx, 6528⟩ ⟨s.gpr .r8, w⟩ ∧ Region.Disjoint ⟨s.gpr .rdx, 6528⟩ ⟨s.gpr .rcx, 200⟩ ∧
    Region.Disjoint ⟨s.gpr .rcx, 200⟩ ⟨s.gpr .r8, w⟩
  post s s' :=
    (∀ k < m, ∀ p < 680, s'.mem (s.gpr .rdx + BitVec.ofNat 64 (680 * (k + 1) + p)) =
      sByte (seedK (bytesAt s.mem (s.gpr .rdi) 64) (kapOf s) k) p) ∧
    (s.gpr .r9 ≠ 0 → stateAt s'.mem (s.gpr .rcx) = absorb 136 (bytesAt s.mem (s.gpr .rsi) (136 * H)))
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .rsp = s₂.gpr .rsp ∧ s₁.gpr .r9 = s₂.gpr .r9

/-- That of the functions signing calls. -/
abbrev aheadL (H m : Nat) : Contract isa := aheadW 4648 H m

/-! ## Around the core -/

/-- Everything the output may take. -/
abbrev outL (σ : State) : Region := ⟨σ.gpr .rdx, 6528⟩
abbrev stL (σ : State) : Region := ⟨σ.gpr .rcx, 200⟩
abbrev stkL (σ : State) : Region := below (σ.gpr .rsp) 16

/-- The state in which the core starts, whose output is `f` blocks further. -/
structure Ent (σ σc : State) (f : Nat) : Prop where
  rd : σc.rd = σ.rd
  wr : σc.wr = σ.wr
  gpr : ∀ r ∈ [Reg.rdi, .rsi, .rcx, .r8], σc.gpr r = σ.gpr r
  rdx : σc.gpr .rdx = σ.gpr .rdx + BitVec.ofNat 64 (136 * f)
  frame : Frame [stkL σ] σ.mem σc.mem

section
variable {σc : State} {f m : Nat} (hp : (aheadW 3968 H m).pre σ) (h : Ent σ σc f)
include hp h

theorem Ent.kap : kapOf σc = kapOf σ := by
  rw [kapOf, h.gpr .rdi (by decide), h.frame.readW (in_rho (by decide)) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.2.2.2.2.1) (by decide)]

theorem Ent.B (k : Nat) : B σc k = B σ k := by
  have hd := hp.2.2.2.2.1.sub_left (Region.sub_prefix (base := σ.gpr .rdi) (show 64 ≤ 72 by decide))
  show seedK _ _ _ = seedK _ _ _
  rw [h.kap hp, h.gpr .rdi (by decide), VG.Proof.MlKem.bytesAt_frame h.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd) (by decide)]

theorem Ent.msg (hH : H ≤ 16) : msg σc H = msg σ H := by
  show bytesAt _ _ _ = bytesAt _ _ _
  rw [h.gpr .rsi (by decide), VG.Proof.MlKem.bytesAt_frame h.frame (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.2.2.2.2.2.1)
    (by omega_using [hH])]

omit hp in
theorem Ent.oB (a : Nat) : oB σc a = oB σ (136 * f + a) := by
  show _ + _ = _ + _
  rw [h.rdx, Offset.add_add]

theorem Ent.cpre (hf : f ≤ 4) (hH : H ≤ 16) : CPre σc H := by
  have hpre := hp
  obtain ⟨hrd, hwr, hκ, hd, _, _, hos, _, _⟩ := hpre
  have so : Region.Sub (outR σc) (outL σ) := by rw [outR, h.rdx]; exact Offset.sub_base _ (by omega_using [hf])
  have es : scrR σc = ⟨σ.gpr .r8, 3968⟩ := by rw [scrR, h.gpr .r8 (by decide)]
  refine ⟨fun a n ha => ?_, fun a n ha => ?_, fun a n ha => ?_, fun a n ha => ?_, by rw [h.kap hp]; exact hκ, fun r hr => ?_, fun r hr => ?_, ?_, hH⟩
  · rw [h.rd, h.wr, hrd, h.gpr .rdi (by decide)]; exact ⟨_, List.mem_cons_self, in_rho ha⟩
  · rw [h.rd, h.wr, hrd, h.gpr .rsi (by decide)]
    exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, Offset.contains_base _ ha (by omega_using [ha, hH])⟩
  · rw [h.wr, hwr, h.oB]; exact ⟨_, List.mem_cons_self, Offset.contains_base _ (by omega_using [ha, hf]) (by omega_using [ha, hf])⟩
  · rw [h.wr, hwr, at', h.gpr .r8 (by decide)]
    exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), Offset.contains_base _ ha (by omega_using [ha])⟩
  · rw [h.gpr .rdi (by decide)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (hd _ List.mem_cons_self).1.sub_right so
    · rw [es]; exact (hd _ (by simp)).1
  · rw [h.gpr .rsi (by decide)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (hd _ List.mem_cons_self).2.1.sub_right so
    · rw [es]; exact (hd _ (by simp)).2.1
  · rw [es]; exact hos.sub_left so

end

/-! ## The state of the message -/

theorem result_ok {o s : Nat} (hs : s < 2 ^ 31) {S : Spec.Sha3.State} {st : Addr} {s₀ : State} (h9 : s₀.gpr .r9 = st)
    (hin : ∀ i < 25, InRegions (s₀.rd ++ s₀.wr) (s₀.gpr .rdi + BitVec.ofNat 64 (o + s * i)) 8) (hout : ∀ i < 25, InRegions s₀.wr (st + BitVec.ofNat 64 (8 * i)) 8)
    (hd : ∀ i < 25, Region.Disjoint ⟨s₀.gpr .rdi + BitVec.ofNat 64 (o + s * i), 8⟩ ⟨st, 200⟩)
    (hS : ∀ i < 25, s₀.mem.readW (s₀.gpr .rdi + BitVec.ofNat 64 (o + s * i)) 64 = S[i]!) :
    WP isa (result o s) s₀ fun s' => Keep [.rax, .rdx, .r9, .r11] s₀ s' ∧ Frame [⟨st, 200⟩] s₀.mem s'.mem ∧ stateAt s'.mem st = S := by
  refine WP.mono (loopN_ok (by decide) (by decide) hs (fun I t => Keep [.rax, .rdx, .r9, .r11] s₀ t ∧ Frame [⟨st, 200⟩] s₀.mem t.mem ∧
      t.gpr .r9 = st + BitVec.ofNat 64 (8 * I) ∧ ∀ i < I, t.mem.readW (st + BitVec.ofNat 64 (8 * i)) 64 = S[i]!)
    (fun I t t' h hm hk _ => ⟨(h.1.trans hk).mono (by decide), by rw [hm]; exact h.2.1, (hk.gpr (by decide)).trans h.2.2.1, by rw [hm]; exact h.2.2.2⟩)
    ⟨Keep.refl _ _, Frame.refl _ _, by rw [h9]; exact (BitVec.add_zero _).symm, fun _ h => absurd h (Nat.not_lt_zero _)⟩ fun I hI t ⟨tk, tf, t9, tl⟩ hdx => ?_)
    fun s' ⟨k', f', _, l'⟩ => ⟨k', f', Vector.ext fun i hi => by rw [stateAt, Vector.getElem_ofFn, l' i hi, getElem!_eq _ hi]⟩
  have ea : t.gpr .rdx + BitVec.ofNat 64 o = s₀.gpr .rdi + BitVec.ofNat 64 (o + s * I) := by rw [hdx, Offset.add_add, Nat.add_comm]
  refine wp_movm (a := s₀.gpr .rdi + BitVec.ofNat 64 (o + s * I)) (by rw [ea_at, ea]) (by rw [tk.2.1, tk.2.2]; exact hin I hI) fun s₁ u₁ => ?_
  refine wp_store (a := st + BitVec.ofNat 64 (8 * I)) (by rw [ea_at, u₁.other _ (by decide), t9]; exact BitVec.add_zero _)
    (by rw [u₁.wr, tk.2.2]; exact hout I hI) fun s₂ g₂ m₂ r₂ w₂ => wp_addi fun s₃ u₃ => wp_nil ?_
  have hv : s₁.gpr .r11 = S[I]! := by
    rw [u₁.gpr, ← hS I hI]; exact tf.readW (Region.contains_self _ _) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd I hI) (by decide)
  have hf : Frame [⟨st + BitVec.ofNat 64 (8 * I), 8⟩] t.mem s₃.mem := by
    rw [u₃.mem, m₂, u₁.mem]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have g : ∀ r, r ≠ .r9 → r ≠ .r11 → s₃.gpr r = t.gpr r := fun r h1 h2 => by rw [u₃.other r h1, g₂, u₁.other r h2]
  refine ⟨⟨(tk.trans (rs' := [.r9, .r11]) ⟨fun r hr => ?_, u₃.rd.trans (r₂.trans u₁.rd), u₃.wr.trans (w₂.trans u₁.wr)⟩).mono (by decide),
    tf.trans (hf.sub fun r hr => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (by omega_using [hI])⟩), ?_, fun i hi => ?_⟩,
    g _ (by decide) (by decide), g _ (by decide) (by decide)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact g r hr.1 hr.2
  · rw [u₃.gpr, g₂, u₁.other _ (by decide), t9]
    exact Offset.add_add _ _ 8
  · by_cases e : i = I
    · rw [e, u₃.mem, m₂, Mem.readW_writeW_self64, hv]
    · rw [word_frame hf (Offset.disjoint _ (by omega_using [e]) (by omega_using [hi, hI]) (by omega_using [hI]))]
      exact tl i (by omega_using [e, hi])

/-! ## The blocks of the output move -/

/-- 32 bytes from `P + a` to `P + d`. -/
theorem move_ok {P : Addr} {s : State} {ms md : MemOp} {a d : Nat} (hs : s.ea ms = P + BitVec.ofNat 64 a) (hd : s.ea md = P + BitVec.ofNat 64 d)
    (hin : InRegions (s.rd ++ s.wr) (P + BitVec.ofNat 64 a) 32) (hout : InRegions s.wr (P + BitVec.ofNat 64 d) 32) :
    WP isa (.block [.vmovdquLoad .l256 .xmm0 ms, .vmovdquStore .l256 md .xmm0]) s fun s' => Keep [] s s' ∧
      Frame [⟨P + BitVec.ofNat 64 d, 32⟩] s.mem s'.mem ∧ ∀ q < 32, s'.mem (P + BitVec.ofNat 64 (d + q)) = s.mem (P + BitVec.ofNat 64 (a + q)) := by
  refine wp_vld hs hin fun s₁ u₁ => ?_
  refine wp_vst (a := P + BitVec.ofNat 64 d) (by rw [← hd, State.ea, State.ea, u₁.gpr]) (by rw [u₁.wr]; exact hout) fun s₂ g₂ _ m₂ r₂ w₂ => wp_nil ?_
  refine ⟨⟨fun r _ => by rw [g₂, u₁.gpr], r₂.trans u₁.rd, w₂.trans u₁.wr⟩,
    by rw [m₂, u₁.mem]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _), fun q hq => ?_⟩
  have b : ∀ (m : Mem) (y : Nat), m (P + BitVec.ofNat 64 (y + q)) = (m.readW (P + BitVec.ofNat 64 y + BitVec.ofNat 64 (8 * (q / 8))) 64).extractLsb' (8 * (q % 8)) 8 := fun m y => by
    rw [byte_readW _ _ (by omega_using []), Offset.add_add, Offset.add_add, show y + (8 * (q / 8) + q % 8) = y + q by omega_using []]
  rw [b s₂.mem, m₂, readW_write256 _ _ _ (by omega_using [hq]), q4_ymm _ _ (by omega_using [hq]), u₁.val _ (by omega_using [hq]), ← b s.mem]

/-- Its blocks are in the output, and apart. -/
def joinOk (j : Join) : Bool := decide (0 < j.2.2) && (decide (j.1 + j.2.2 ≤ 48) && (decide (j.2.1 + j.2.2 ≤ 48) &&
  (decide (j.2.1 + j.2.2 ≤ j.1) || decide (j.1 + j.2.2 ≤ j.2.1))))

/-- After a join. -/
structure JP (P : Addr) (j : Join) (s₀ s : State) : Prop where
  keep : Keep [.rax, .rdx] s₀ s
  frame : Frame [⟨P + BitVec.ofNat 64 (136 * j.2.1), 136 * j.2.2⟩] s₀.mem s.mem
  new : ∀ x < 136 * j.2.2, s.mem (P + BitVec.ofNat 64 (136 * j.2.1 + x)) = s₀.mem (P + BitVec.ofNat 64 (136 * j.1 + x))

theorem join_ok {P : Addr} {j : Join} (hj : joinOk j = true) {s : State} (h8 : s.gpr .r8 = P) (hin : ∀ a n, a + n ≤ 6528 → InRegions s.wr (P + BitVec.ofNat 64 a) n) :
    WP isa (join j) s (JP P j s) := by
  obtain ⟨a, d, n⟩ := j
  unfold joinOk at hj
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hj
  obtain ⟨h0, ha, hd, hdis⟩ := hj
  have hr : 136 * n % 32 + 32 * (136 * n / 32) = 136 * n := by omega_using []
  have hin' : ∀ {t : State}, Keep [.rax, .rdx] s t → ∀ a, a + 32 ≤ 6528 → InRegions (t.rd ++ t.wr) (P + BitVec.ofNat 64 a) 32 := fun k a ha =>
    (hin a 32 ha).imp fun _ h => ⟨List.mem_append_right _ (by rw [k.2.2]; exact h.1), h.2⟩
  have fr : ∀ {m m' : Mem} {y : Nat}, Frame [⟨P + BitVec.ofNat 64 (136 * d + y), 32⟩] m m' → y + 32 ≤ 136 * n → Frame [⟨P + BitVec.ofNat 64 (136 * d), 136 * n⟩] m m' :=
    fun h hy => h.sub fun r hr => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr]; exact Offset.sub _ (by omega_using []) (by omega_using [hy])⟩
  refine WP.seq (WP.mono (move_ok (P := P) (a := 136 * a) (d := 136 * d) (by rw [ea_at, h8]) (by rw [ea_at, h8]) (hin' (Keep.refl [.rax, .rdx] s) (136 * a) (by omega_using [ha, h0]))
    (hin (136 * d) 32 (by omega_using [hd, h0]))) fun s₁ ⟨k₁, f₁, n₁⟩ => ?_)
  refine WP.mono (loopN_ok (n := 136 * n / 32) (by omega_using [h0]) (by omega_using [hd]) (by decide)
    (fun I t => Keep [.rax, .rdx] s t ∧ Frame [⟨P + BitVec.ofNat 64 (136 * d), 136 * n⟩] s.mem t.mem ∧
      ∀ x < 136 * n % 32 + 32 * I, t.mem (P + BitVec.ofNat 64 (136 * d + x)) = s.mem (P + BitVec.ofNat 64 (136 * a + x)))
    (fun I t t' h hm hk _ => ⟨(h.1.trans hk).mono (by decide), by rw [hm]; exact h.2⟩)
    ⟨k₁.mono (by simp), fr (y := 0) f₁ (by omega_using [h0]), fun x hx => n₁ x (by omega_using [hx])⟩
    fun I hI t ⟨tk, tf, tn⟩ hdx => ?_) fun _ h => ⟨h.1, h.2.1, fun x hx => h.2.2 x (by rw [hr]; exact hx)⟩
  have hd' : ∀ x, t.gpr .rdx + BitVec.ofNat 64 x = P + BitVec.ofNat 64 (x + 32 * I) := fun x => by
    rw [hdx, k₁.gpr (by simp), h8, Offset.add_add, Nat.add_comm]
  refine WP.mono (move_ok (P := P) (a := 136 * a + 136 * n % 32 + 32 * I) (d := 136 * d + 136 * n % 32 + 32 * I) (by rw [ea_at, hd']) (by rw [ea_at, hd'])
      (hin' tk _ (by omega_using [ha, hI])) (by rw [tk.2.2]; exact hin _ _ (by omega_using [hd, hI])))
    fun s₂ ⟨k₂, f₂, n₂⟩ => ⟨⟨(tk.trans k₂).mono (by decide), tf.trans (fr (y := 136 * n % 32 + 32 * I) (by rwa [← Nat.add_assoc]) (by omega_using [hI])),
      fun x hx => ?_⟩, k₂.gpr (by simp), k₂.gpr (by simp)⟩
  by_cases e : x < 136 * n % 32 + 32 * I
  · rw [byte_frame f₂ (Offset.disjoint _ (by omega_using [e]) (by omega_using [hd, hI, e]) (by omega_using [hd, hI]))]
    exact tn x e
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
    have hq : q < 32 := by omega_using [hx]
    rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, n₂ q hq]
    exact byte_frame tf (Offset.disjoint _ (by omega_using [hdis, hI, hq]) (by omega_using [ha, hI, hq]) (by omega_using [hd]))

/-- What a block of the output is after `j`, where `f` says what each was. -/
def moved (f : Nat → Nat × Nat) (j : Join) (b : Nat) : Nat × Nat := if j.2.1 ≤ b ∧ b < j.2.1 + j.2.2 then f (j.1 + (b - j.2.1)) else f b

/-- Each block `b` of the output is block `(f b).2` of the seed `(f b).1`, unless that is 0. -/
def Bl (σ : State) (P : Addr) (f : Nat → Nat × Nat) (m : Mem) : Prop :=
  ∀ b < 48, (f b).1 ≠ 0 → ∀ q < 136, m (P + BitVec.ofNat 64 (136 * b + q)) = sByte (B σ (f b).1) (136 * (f b).2 + q)

theorem joins_ok {P : Addr} : ∀ (l : List Join) (f : Nat → Nat × Nat) (s : State), l.all joinOk = true → s.gpr .r8 = P →
    (∀ a n, a + n ≤ 6528 → InRegions s.wr (P + BitVec.ofNat 64 a) n) → Bl σ P f s.mem →
    WP isa (joinAll l) s fun s' => Keep [.rax, .rdx] s s' ∧ Frame [⟨P, 6528⟩] s.mem s'.mem ∧ Bl σ P (l.foldl moved f) s'.mem
  | [], f, s, _, _, _, h => WP.mono (vz_ok s) fun s' ⟨hm, hk⟩ => ⟨hk.mono (by simp), by rw [hm]; exact Frame.refl _ _, by rw [hm]; exact h⟩
  | j :: l, f, s, hl, h8, hin, h => by
    rw [List.all_cons, Bool.and_eq_true] at hl
    refine WP.seq (WP.mono (join_ok hl.1 h8 hin) fun s₁ j₁ => ?_)
    have hj := hl.1
    unfold joinOk at hj
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hj
    refine WP.mono (joins_ok l (moved f j) s₁ hl.2 ((j₁.keep.gpr (by decide)).trans h8) (by rw [j₁.keep.2.2]; exact hin) fun b hb h0 q hq => ?_)
      fun s' ⟨k', f', b'⟩ => ⟨(j₁.keep.trans k').mono (by decide), (j₁.frame.sub fun r hr => ⟨_, List.mem_singleton_self _, by
        rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (by omega_using [hj])⟩).trans f', b'⟩
    unfold moved at h0 ⊢
    by_cases e : j.2.1 ≤ b ∧ b < j.2.1 + j.2.2
    · rw [ifp e] at h0 ⊢
      have := j₁.new (136 * (b - j.2.1) + q) (by omega_using [e, hq])
      rw [show 136 * j.2.1 + (136 * (b - j.2.1) + q) = 136 * b + q by omega_using [e],
        show 136 * j.1 + (136 * (b - j.2.1) + q) = 136 * (j.1 + (b - j.2.1)) + q by omega_using []] at this
      rw [this]
      exact h _ (by omega_using [e, hj]) h0 q hq
    · rw [ifn e] at h0 ⊢
      rw [byte_frame j₁.frame (Offset.disjoint _ (by omega_using [e, hq]) (by omega_using [hb, hq]) (by omega_using [hj]))]
      exact h b hb h0 q hq

/-! ## The function -/

/-- What the core leaves in block `b` of the output, which it writes from block `c.first` on. -/
def left (c : Sched) (b : Nat) : Nat × Nat :=
  let t := (b - c.first) % 11
  if c.first ≤ b ∧ b < c.first + 44 ∧ t < c.plan.length then
    let x := who c.plan (t + 1) ((b - c.first) / 11)
    (if x.1 = 0 then c.own else x.1, x.2 - 1)
  else (0, 0)

/-- If the message is a padded seed and zeros, its state is that seed's. -/
def Own (σ : State) (c : Sched) : Prop :=
  c.own ≠ 0 → ∀ i < c.blocks, absorbN 136 (msg σ c.blocks) (i + 1) = iterF (i + 1) (A0 (B σ c.own))

/-- What a schedule has to satisfy, whose message is at place `ph` in the end. -/
structure Ok (c : Sched) (ph : Nat) : Prop where
  good : Good c.plan c.blocks
  pos : 0 < c.plan.length
  blocks : c.blocks ≤ 16
  first : c.first ≤ 4
  step : c.hashStep < 2 ^ 31
  place : ph < 8
  hash : who c.plan c.plan.length ph = (0, c.blocks)
  addr : ∀ i < 25, c.hashAt + c.hashStep * i = adr ph i
  joins : c.joins.all joinOk = true
  masks : c.masks ≤ 7
  count : ∀ n < c.plan.length, ∀ p < 4, (who c.plan (n + 1) p).1 = 0 → (who c.plan (n + 1) p).2 ≤ c.blocks
  final : ∀ r < c.masks, ∀ i < 5, c.joins.foldl moved (left c) (5 * (r + 1) + i) = (r + 1, i)

theorem ok4 : Ok sched4 0 := by constructor <;> first | decide | exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem ok4First : Ok sched4First 0 := by constructor <;> first | decide | exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem ok5 : Ok sched5 4 := by constructor <;> first | decide | exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem ok7 : Ok sched7 5 := by constructor <;> first | decide | exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem who_pos (js : List Swap) (n : Nat) {p : Nat} (hp : p < 4) : (who js (n + 1) p).2 ≠ 0 := by
  rw [who]; exact fun h => by rw [ifp hp] at h; cases h

/-- The output of the core, as blocks. -/
theorem left_ok {σc : State} {c : Sched} {ph : Nat} (hc : Ok c ph) (hp : (aheadW 3968 c.blocks c.masks).pre σ) (hs : Own σ c) (h : Ent σ σc c.first) {m : Mem}
    (ho : ∀ a < 5984, a % 1496 < 136 * c.plan.length → m (oB σc a) = O σc c.blocks c.plan a) : Bl σ (σ.gpr .rdx) (left c) m := by
  intro b hb h0 q hq
  unfold left at h0 ⊢
  by_cases e : c.first ≤ b ∧ b < c.first + 44 ∧ (b - c.first) % 11 < c.plan.length
  · have hl := hc.good.len
    simp only [ifp e] at h0 ⊢
    have ha : 136 * (b - c.first) + q < 5984 := by omega_using [e, hq]
    have := ho (136 * (b - c.first) + q) ha (by omega_using [e, hq])
    rw [h.oB, show 136 * c.first + (136 * (b - c.first) + q) = 136 * b + q by omega_using [e]] at this
    rw [oB] at this
    rw [this, ← h.B hp]
    have w := who_pos c.plan ((b - c.first) % 11) (p := (b - c.first) / 11) (by omega_using [e])
    by_cases hw : (who c.plan ((b - c.first) % 11 + 1) ((b - c.first) / 11)).1 = 0
    · rw [ifp hw] at h0 ⊢
      have hn := hc.count ((b - c.first) % 11) e.2.2 ((b - c.first) / 11) (by omega_using [e]) hw
      have e1 : (136 * (b - c.first) + q) / 1496 = (b - c.first) / 11 := by omega_using [hq]
      have e2 : (136 * (b - c.first) + q) % 1496 / 136 = (b - c.first) % 11 := by omega_using [hq]
      have e3 : (136 * (b - c.first) + q) % 1496 % 136 = q := by omega_using [hq]
      rw [h.B hp, O, e1, e2, e3, W, val, ifp hw]
      generalize (who c.plan ((b - c.first) % 11 + 1) ((b - c.first) / 11)).2 = n at w hn ⊢
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero w
      rw [h.msg hp hc.blocks, hs h0 n hn, Nat.succ_sub_one, sByte_A0 (B_length _) hq]
    rw [ifn hw] at h0 ⊢
    exact O_seed (t := (b - c.first) % 11) (p := (b - c.first) / 11) (by omega_using []) hq (by omega_using []) h0
      (Prod.ext rfl (Nat.sub_add_cancel (Nat.pos_of_ne_zero w)).symm)
  · simp only [ifn e] at h0
    exact absurd rfl h0

theorem masksLanes_ok (fast : Bool) (sfx : String) {c : Sched} {ph : Nat} (hc : Ok c ph) (hp : (aheadW 3968 c.blocks c.masks).pre σ) (hs : Own σ c) :
    WP isa (masksLanes fast sfx c) σ fun s' => (aheadW 3968 c.blocks c.masks).post σ s' ∧ Keep vol σ s' ∧
      Frame [outL σ, stL σ, ⟨σ.gpr .r8, 3968⟩, stkL σ] σ.mem s'.mem := by
  have hpre := hp
  obtain ⟨hrd, hwr, hκ, hd, _, _, hos, hot, hts⟩ := hpre
  have hlen := hc.good.len
  have hfst := hc.first
  refine WP.seq (wp_addi fun s₀ u₀ => wp_movi64 fun s₁ u₁ => wp_nil ?_)
  have g₁ : ∀ r, r ≠ .rdx → r ≠ .r9 → s₁.gpr r = σ.gpr r := fun r h1 h2 => by rw [u₁.other r h2, u₀.other r h1]
  have m₁ : s₁.mem = σ.mem := u₁.mem.trans u₀.mem
  have ec : Ent σ s₁.callEntry c.first := by
    refine ⟨u₁.rd.trans u₀.rd, u₁.wr.trans u₀.wr, fun r hr => ?_, ?_, ?_⟩
    · have : r ≠ .rsp ∧ r ≠ .rdx ∧ r ≠ .r9 := (by decide : ∀ r ∈ [Reg.rdi, .rsi, .rcx, .r8], r ≠ .rsp ∧ r ≠ .rdx ∧ r ≠ .r9) r hr
      rw [State.callEntry_gpr _ this.1, g₁ r this.2.1 this.2.2]
    · rw [State.callEntry_gpr _ (by decide), u₁.other _ (by decide), u₀.gpr, sx_lt (by omega_using [hfst])]
    · rw [State.callEntry_mem, m₁, g₁ _ (by decide) (by decide)]
      exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (below_call _ (by decide) (by decide))
  have rspe : s₁.callEntry.gpr .rsp = σ.gpr .rsp - 8 := by rw [State.callEntry_rsp, g₁ _ (by decide) (by decide)]
  have ret : s₁.callEntry.mem.readW (σ.gpr .rsp - 8) 64 = s₁.unknowns 0 := by
    rw [State.callEntry_mem, g₁ _ (by decide) (by decide), Mem.readW_writeW_self64]
  have holeS : Region.Sub (_root_.VG.X86_64.hole (s₁.callEntry.gpr .rsp)) (stkL σ) := by rw [rspe]; exact fun x hx => hole_callee hx
  refine WP.seq (WP.callBody (WP.mono (core_call fast (ec.cpre hp hc.first hc.blocks) hc.good hc.pos
    (by rw [State.callEntry_gpr _ (by decide), u₁.gpr]) fun r hr => ?_) fun u ⟨v, hu, gu, rdu, wru, fu⟩ => ?_))
  · rw [ec.rd, ec.wr, hrd, hwr] at hr
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hp.2.2.2.2.1.sub_right holeS
    · exact hp.2.2.2.2.2.1.sub_right holeS
    · exact ((hd _ (by simp)).2.2.2.sub_left holeS).symm
    · exact ((hd _ (by simp)).2.2.2.sub_left holeS).symm
    · exact ((hd _ (by simp)).2.2.2.sub_left holeS).symm
  have s₁g := g₁ .rsp (by decide) (by decide)
  have vg : ∀ r ∉ vol, r ≠ .rsp → s₁.callEntry.gpr r = σ.gpr r := fun r hr h => by
    rw [State.callEntry_gpr _ h, g₁ r (fun e => hr (by rw [e]; decide)) (fun e => hr (by rw [e]; decide))]
  rw [s₁g]
  generalize s₁.callEntry = σc at ec rspe ret hu vg holeS fu
  have so : Region.Sub (outR σc) (outL σ) := by rw [outR, ec.rdx]; exact Offset.sub_base _ (by omega_using [hfst])
  have es : scrR σc = ⟨σ.gpr .r8, 3968⟩ := by rw [scrR, ec.gpr .r8 (by decide)]
  have stk : ∀ r ∈ [outR σc, scrR σc], (stkL σ).Disjoint r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (hd _ List.mem_cons_self).2.2.2.sub_right so
    · rw [es]; exact (hd _ (by simp)).2.2.2
  have huO : ∀ a < 5984, Dn c.plan.length 0 a → u.mem (oB σc a) = O σc c.blocks c.plan a := fun a ha h => by
    rw [byte_frame fu (((stk _ List.mem_cons_self).sub_left holeS).symm.sub_left (Offset.sub_base _ (by omega_using [ha])))]
    exact hu.sq.m.out a ha h
  have huL : ∀ i < 25, u.mem.readW (at' σc (adr ph i)) 64 = lns (W σc c.blocks c.plan c.plan.length) ph i := fun i hi => by
    rw [word_frame fu (((stk (scrR σc) (by simp)).sub_left holeS).symm.sub_left (Offset.sub_base _ (adr_bound hc.place hi).1))]
    exact hu.sq.m.lanes ph hc.place i hi
  have fv : Frame [outR σc, scrR σc, _root_.VG.X86_64.hole (σc.gpr .rsp)] σc.mem u.mem :=
    (hu.sq.m.frame.sub fun r hr => ⟨r, by simp at hr ⊢; exact hr.elim .inl fun h => .inr (.inl h), fun _ h => h⟩).trans
      (fu.sub fun r hr => ⟨r, by simp at hr ⊢; exact .inr (.inr hr), fun _ h => h⟩)
  refine ⟨by rw [gu, hu.sq.e.keep.gpr (by decide), rspe], ?_, ?_⟩
  · have e : u.mem.readW (σ.gpr .rsp - 8) 64 = v.mem.readW (σ.gpr .rsp - 8) 64 :=
      fu.readW (Region.contains_self (σ.gpr .rsp - 8) (64 / 8)) (fun r hr => by
        rw [List.mem_singleton.mp hr, rspe]
        exact fun x h h' => by simp only [Region.Contains, _root_.VG.X86_64.hole] at h h'; bv_omega_using [h, h']) (by decide)
    rw [← ret, e]
    exact hu.sq.m.frame.readW (below_call _ (by decide) (by decide)) stk (by decide)
  have hbl := left_ok hc hp hs ec huO
  have hr8 := (congrFun gu .r8).trans hu.r8
  rw [ec.oB] at hr8
  have hrdi : u.gpr .rdi = σ.gpr .r8 := by rw [gu]; exact hu.sq.e.rdi.trans (ec.gpr .r8 (by decide))
  have hr9 : u.gpr .r9 = σ.gpr .rcx := by rw [gu]; exact hu.sq.e.r9.trans (ec.gpr .rcx (by decide))
  have hla : ∀ i < 25, u.mem.readW (σ.gpr .r8 + BitVec.ofNat 64 (c.hashAt + c.hashStep * i)) 64 =
      (absorb 136 (bytesAt σ.mem (σ.gpr .rsi) (136 * c.blocks)))[i]! := fun i hi => by
    have := huL i hi
    rw [at', ec.gpr .r8 (by decide)] at this
    rw [hc.addr i hi, this, lns, W, hc.hash, val, ifp rfl, ec.msg hp hc.blocks, absorb_eq, VG.Proof.Sha3.bytesAt_length, Nat.mul_div_cancel_left _ (by decide)]
  have kt : Keep vol σ (u.setReg .rsp (σ.gpr .rsp)) := ⟨fun r hr => by
    by_cases e : r = .rsp
    · rw [e]; exact (Upd.setReg u .rsp (σ.gpr .rsp)).gpr
    · rw [(Upd.setReg u .rsp (σ.gpr .rsp)).other r e, gu, hu.sq.e.keep.gpr hr, vg r hr e], (rdu.trans hu.sq.e.keep.2.1).trans ec.rd, (wru.trans hu.sq.e.keep.2.2).trans ec.wr⟩
  have ft : Frame [outL σ, stL σ, ⟨σ.gpr .r8, 3968⟩, stkL σ] σ.mem u.mem :=
    (ec.frame.sub fun r hr => ⟨r, by rw [List.mem_singleton.mp hr]; simp, fun _ h => h⟩).trans (fv.sub fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ⟨outL σ, by simp, so⟩
      · exact ⟨⟨σ.gpr .r8, 3968⟩, by simp, by rw [es]; exact fun _ h => h⟩
      · exact ⟨stkL σ, by simp, holeS⟩)
  have g₂ : ∀ r, r ≠ .rsp → (u.setReg .rsp (σ.gpr .rsp)).gpr r = u.gpr r := (Upd.setReg u .rsp (σ.gpr .rsp)).other
  generalize ht : u.setReg .rsp (σ.gpr .rsp) = t at kt g₂
  have mt : t.mem = u.mem := by rw [← ht]; rfl
  rw [← mt] at hla ft hbl
  have ad : ∀ i < 25, c.hashAt + c.hashStep * i + 8 ≤ 3968 := fun i hi => by rw [hc.addr i hi]; exact (adr_bound hc.place hi).1
  have tdi : t.gpr .rdi = σ.gpr .r8 := (g₂ _ (by decide)).trans hrdi
  have win : ∀ r ∈ σ.wr, ∀ {a n}, r.Contains a n → InRegions t.wr a n := fun r hr a n h => ⟨r, by rw [kt.2.2]; exact hr, h⟩
  refine WP.seq (WP.mono (result_ok hc.step (st := σ.gpr .rcx) ((g₂ _ (by decide)).trans hr9) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
    (S := absorb 136 (bytesAt σ.mem (σ.gpr .rsi) (136 * c.blocks))) (fun i hi => by rw [tdi]; exact hla i hi)) fun s₃ ⟨k₃, f₃, r₃⟩ => WP.seq (wp_subi fun s₄ u₄ _ => wp_nil ?_))
  · rw [tdi]
    exact (win ⟨σ.gpr .r8, 3968⟩ (by rw [hwr]; simp) (Offset.contains_base _ (ad i hi) (by have := ad i hi; omega_using [this]))).imp
      fun _ h => ⟨List.mem_append_right _ h.1, h.2⟩
  · exact win (stL σ) (by rw [hwr]; simp) (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi]))
  · rw [tdi]; exact hts.symm.sub_left (Offset.sub_base _ (ad i hi))
  have k₄ : Keep vol σ s₄ := ((kt.trans k₃).trans (rs' := [.r8]) ⟨fun r hr => u₄.other r (by simpa using hr), u₄.rd, u₄.wr⟩).mono (by decide)
  have h8 : s₄.gpr .r8 = σ.gpr .rdx := by
    rw [u₄.gpr, k₃.gpr (by decide), g₂ _ (by decide), hr8, sx_lt (by omega_using [hfst, hlen]), ← Nat.mul_add]; exact BitVec.add_sub_cancel _ _
  refine WP.mono (joins_ok (σ := σ) c.joins (left c) s₄ hc.joins h8 (fun a n h => ?_) fun b hb h0 q hq => ?_) fun s₅ ⟨k₅, f₅, b₅⟩ => ⟨⟨fun r hr p hp' => ?_, ?_⟩, ?_, ?_⟩
  · rw [k₄.2.2, hwr]; exact ⟨_, List.mem_cons_self, Offset.contains_base _ h (by omega_using [h])⟩
  · rw [u₄.mem, byte_frame f₃ (hot.sub_left (Offset.sub_base _ (by omega_using [hb, hq])))]
    exact hbl b hb h0 q hq
  · have e := hc.final r hr (p / 136) (by omega_using [hp'])
    have := b₅ (5 * (r + 1) + p / 136) (by have := hc.masks; omega_using [hr, hp', this])
    rw [e] at this
    have := this (Nat.succ_ne_zero _) (p % 136) (Nat.mod_lt _ (by decide))
    rw [show 136 * (5 * (r + 1) + p / 136) + p % 136 = 680 * (r + 1) + p by omega_using [], Nat.div_add_mod] at this
    exact this
  · intro _
    rw [← r₃, ← u₄.mem]
    refine Vector.ext fun i hi => ?_
    rw [stateAt, stateAt, Vector.getElem_ofFn, Vector.getElem_ofFn]
    exact word_frame f₅ (hot.symm.sub_left (Offset.sub_base _ (by omega_using [hi])))
  · exact (k₄.trans k₅).mono (by decide)
  · refine ft.trans ((f₃.sub fun r hr => ⟨stL σ, by simp, by rw [List.mem_singleton.mp hr]; exact fun _ h => h⟩).trans ?_)
    rw [← u₄.mem]
    exact f₅.sub fun r hr => ⟨outL σ, by simp, by rw [List.mem_singleton.mp hr]; exact fun _ h => h⟩

/-! ## Without a message -/

/-- The 680 bytes after the working space, whose quadwords are `f`. -/
structure LS (σ : State) (f : Nat → BitVec 64) (s : State) : Prop where
  keep : Keep [.rax, .rdx, .rsi, .r10, .r11] σ s
  r10 : s.gpr .r10 = σ.gpr .rdx
  rsi : s.gpr .rsi = at' σ 3968
  frame : Frame [⟨at' σ 3968, 680⟩] σ.mem s.mem
  val : ∀ j < 85, s.mem.readW (at' σ (3968 + 8 * j)) 64 = f j

/-- What `lastSeed` needs. -/
structure LPre (σ : State) : Prop where
  rho : ∀ a, a + 8 ≤ 72 → InRegions (σ.rd ++ σ.wr) (σ.gpr .rdi + BitVec.ofNat 64 a) 8
  buf : ∀ a, a + 8 ≤ 4648 → InRegions σ.wr (at' σ a) 8
  kap : kapOf σ + 7 ≤ 2 ^ 16
  dis : Region.Disjoint ⟨σ.gpr .rdi, 72⟩ ⟨at' σ 3968, 680⟩

theorem LS.regs {f : Nat → BitVec 64} {s s' : State} (h : LS σ f s) (hm : s'.mem = s.mem) (hk : Keep [.rax, .rdx] s s') : LS σ f s' :=
  ⟨(h.keep.trans hk).mono (by decide), (hk.gpr (by decide)).trans h.r10, (hk.gpr (by decide)).trans h.rsi, by rw [hm]; exact h.frame,
    by rw [hm]; exact h.val⟩

theorem LS.congr {f g : Nat → BitVec 64} {s : State} (h : LS σ f s) (hf : ∀ j < 85, f j = g j) : LS σ g s :=
  ⟨h.keep, h.r10, h.rsi, h.frame, fun j hj => (h.val j hj).trans (hf j hj)⟩

theorem LS.store {f : Nat → BitVec 64} {s s' : State} (h : LS σ f s) {k : Nat} (hk : k < 85) {v : BitVec 64} (hg : s'.gpr = s.gpr)
    (hm : s'.mem = s.mem.writeW (at' σ (3968 + 8 * k)) v) (hr : s'.rd = s.rd) (hw : s'.wr = s.wr) :
    LS σ (fun j => if j = k then v else f j) s' := by
  refine ⟨(h.keep.trans (rs' := []) ⟨fun r _ => congrFun hg r, hr, hw⟩).mono (by decide), by rw [hg]; exact h.r10, by rw [hg]; exact h.rsi, ?_, fun j hj => ?_⟩
  · rw [hm]
    exact h.frame.writeW (List.mem_singleton_self _) _ (Offset.contains _ (by omega_using []) (by omega_using [hk]) (by omega_using [hk]))
  · rw [hm]
    by_cases e : j = k
    · rw [ifp e, e, Mem.readW_writeW_self64]
    · rw [ifn e, ← h.val j hj]
      exact Mem.readW_writeW_sep (Offset.sep _ (by omega_using [e]) (by omega_using [hj]) (by omega_using [hk])) (by decide)

theorem LS.rho {f : Nat → BitVec 64} {s : State} (hp : LPre σ) (h : LS σ f s) {a : Nat} (ha : a + 8 ≤ 72) :
    s.mem.readW (σ.gpr .rdi + BitVec.ofNat 64 a) 64 = σ.mem.readW (σ.gpr .rdi + BitVec.ofNat 64 a) 64 :=
  h.frame.readW (in_rho ha) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.dis) (by decide)

theorem lastSeed_ok (hp : LPre σ) {k : Nat} (hk : k < 7) :
    WP isa (lastSeed (k + 1)) σ fun s => LS σ (fun j => if j < 25 then T σ (k + 1) j else 0) s ∧ s.gpr .rdx = σ.gpr .rdx := by
  refine WP.seq (wp_mov fun s₁ u₁ => wp_mov fun s₂ u₂ => wp_addi fun s₃ u₃ => wp_mov32i fun s₄ u₄ => wp_nil ?_)
  have g : ∀ r ∉ [Reg.rax, .rdx, .rsi, .r10, .r11], s₄.gpr r = σ.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [u₄.other r hr.2.2.2.2, u₃.other r hr.2.2.1, u₂.other r hr.2.2.1, u₁.other r hr.2.2.2.1]
  have m₄ : s₄.mem = σ.mem := u₄.mem.trans (u₃.mem.trans (u₂.mem.trans u₁.mem))
  have k₄ : Keep [.rax, .rdx, .rsi, .r10, .r11] σ s₄ := ⟨g, u₄.rd.trans (u₃.rd.trans (u₂.rd.trans u₁.rd)), u₄.wr.trans (u₃.wr.trans (u₂.wr.trans u₁.wr))⟩
  have si₄ : s₄.gpr .rsi = at' σ 3968 := by
    rw [u₄.other _ (by decide), u₃.gpr, u₂.gpr, u₁.other _ (by decide)]; rfl
  refine WP.seq (WP.mono (loopN_ok (by decide) (by decide) (by decide)
    (fun I t => LS σ (fun j => if j < I then 0 else σ.mem.readW (at' σ (3968 + 8 * j)) 64) t ∧ t.gpr .r11 = 0)
    (fun _ t t' h hm hk _ => ⟨h.1.regs hm hk, (hk.gpr (by decide)).trans h.2⟩)
    ⟨⟨k₄, by rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr], si₄, by rw [m₄]; exact Frame.refl _ _,
      fun j _ => by rw [m₄, ifn (Nat.not_lt_zero _)]⟩, by rw [u₄.gpr]; rfl⟩ fun I hI t ht hdx => ?_) fun s₅ ⟨h₅, _⟩ => ?_)
  · refine wpx_store (a := at' σ (3968 + 8 * I)) (by rw [ea_at, hdx, si₄, BitVec.add_zero, at'_add])
      (by rw [ht.1.keep.2.2]; exact hp.buf _ (by omega_using [hI])) fun s' g' m' r' w' _ =>
        wp_nil ⟨⟨(ht.1.store hI g' m' r' w').congr fun j _ => ?_, by rw [g']; exact ht.2⟩, by rw [g'], by rw [g']⟩
    rw [ht.2]
    by_cases e : j = I
    · rw [ifp e, ifp (by omega_using [e])]
    · rw [ifn e]
      by_cases e' : j < I
      · rw [ifp e', ifp (by omega_using [e'])]
      · rw [ifn e', ifn (by omega_using [e, e'])]
  have h₅ := h₅.congr (g := fun _ => 0) fun j hj => ifp hj _ _
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (fun J s => LS σ (fun j => if j < J then T σ (k + 1) j else 0) s) (fun J s hJ h => ?_)
    8 (Nat.le_refl _) s₅ (h₅.congr fun j _ => (ifn (Nat.not_lt_zero _) _ _).symm)) fun s₆ h₆ => ?_
  · refine wp_movm (a := σ.gpr .rdi + BitVec.ofNat 64 (8 * J)) (by rw [ea_at, h.keep.gpr (by decide)])
      (by rw [h.keep.2.1, h.keep.2.2]; exact hp.rho _ (by omega_using [hJ])) fun s₁ u₁ => ?_
    have h₁ := h.regs u₁.mem ⟨fun g hg => u₁.other g fun e => hg (by simp [e]), u₁.rd, u₁.wr⟩
    refine wpx_store (a := at' σ (3968 + 8 * J)) (by rw [ea_at, h₁.rsi, at'_add])
      (by rw [h₁.keep.2.2]; exact hp.buf _ (by omega_using [hJ])) fun s' g' m' r' w' _ =>
        wp_nil ((h₁.store (by omega_using [hJ]) g' m' r' w').congr fun j _ => ?_)
    rw [u₁.gpr, h.rho hp (by omega_using [hJ]), ← T_rho hJ (Nat.succ_ne_zero k)]
    by_cases e : j = J
    · rw [ifp e, ifp (by omega_using [e]), e]
    · rw [ifn e]
      by_cases e' : j < J
      · rw [ifp e', ifp (by omega_using [e'])]
      · rw [ifn e', ifn (by omega_using [e, e'])]
  refine wp_movm (a := σ.gpr .rdi + BitVec.ofNat 64 64) (by rw [ea_at, h₆.keep.gpr (by decide)])
    (by rw [h₆.keep.2.1, h₆.keep.2.2]; exact hp.rho _ (by decide)) fun s₇ u₇ => wp_addi fun s₈ u₈ => ?_
  have hax : s₈.gpr .rax = T σ (k + 1) 8 := by
    rw [u₈.gpr, u₇.gpr, h₆.rho hp (by decide), Nat.add_sub_cancel, sx_lt (by omega_using [hk]), T_ctr hp.kap hk, kapOf,
      Nat.add_assoc, BitVec.ofNat_add _ (k + 0x1f0000), BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.add_comm k]
  have h₈ := h₆.regs (u₈.mem.trans u₇.mem) ⟨fun g hg => by
      have hg : g ≠ .rax := fun e => hg (by simp [e])
      rw [u₈.other g hg, u₇.other g hg], u₈.rd.trans u₇.rd, u₈.wr.trans u₇.wr⟩
  refine wpx_store (a := at' σ (3968 + 8 * 8)) (by rw [ea_at, h₈.rsi, at'_add])
    (by rw [h₈.keep.2.2]; exact hp.buf _ (by decide)) fun s₉ g₉ m₉ r₉ w₉ _ => wp_movi64 fun s₁₀ u₁₀ => ?_
  have h₁₀ := (h₈.store (by decide) g₉ m₉ r₉ w₉).regs u₁₀.mem ⟨fun g hg => u₁₀.other g fun e => hg (by simp [e]), u₁₀.rd, u₁₀.wr⟩
  refine wpx_store (a := at' σ (3968 + 8 * 16)) (by rw [ea_at, h₁₀.rsi, at'_add])
    (by rw [h₁₀.keep.2.2]; exact hp.buf _ (by decide)) fun s₁₁ g₁₁ m₁₁ r₁₁ w₁₁ _ => ?_
  have h₁₁ := h₁₀.store (by decide) g₁₁ m₁₁ r₁₁ w₁₁
  refine wp_mov fun s₁₂ u₁₂ => wp_nil ⟨(h₁₁.regs u₁₂.mem ⟨fun g hg => u₁₂.other g fun e => hg (by simp [e]), u₁₂.rd, u₁₂.wr⟩).congr fun j _ => ?_,
    by rw [u₁₂.gpr]; exact h₁₁.r10⟩
  rw [u₁₀.gpr, hax]
  by_cases e16 : j = 16
  · rw [ifp e16, ifp (by omega_using [e16]), e16, T_last (Nat.succ_ne_zero k)]
  rw [ifn e16]
  by_cases e8 : j = 8
  · rw [ifp e8, ifp (by omega_using [e8]), e8]
  rw [ifn e8]
  by_cases e : j < 8
  · rw [ifp e, ifp (by omega_using [e])]
  rw [ifn e]
  by_cases e' : j < 25
  · rw [ifp e', T_zero e' (by omega_using [e, e8]) e16]
  · rw [ifn e']

/-- The state of the message is the seed's. -/
theorem absorb_seed {m : Mem} {a : Addr} {k N : Nat} (h0 : k ≠ 0)
    (h : ∀ j < 17 * N, m.readW (a + BitVec.ofNat 64 (8 * j)) 64 = if j < 25 then T σ k j else 0) :
    ∀ i < N, absorbN 136 (bytesAt m a (136 * N)) (i + 1) = iterF (i + 1) (A0 (B σ k)) := by
  intro i hi
  have hT : ∀ j, T σ k j = (A0 (B σ k))[j]! := fun j => ifn h0 _ _
  induction i with
  | zero =>
    rw [absorbN_succ, iterF_succ]
    refine congrArg keccakF (Vector.ext fun j hj => ?_)
    rw [← getElem!_eq _ hj, ← getElem!_eq _ hj, xorB_lane _ _ _ (by omega_using [hi]) hj, show (iterF 0 (A0 (B σ k)))[j]! = _ from (hT j).symm]
    rw [show (absorbN 136 (bytesAt m a (136 * N)) 0)[j]! = 0 from zero_get hj]
    by_cases h17 : j < 17
    · rw [ifp h17, show 136 * 0 + 8 * j = 8 * j by omega_using [], h j (by omega_using [hi, h17]), ifp hj]; exact BitVec.zero_xor
    · rw [ifn h17, T_zero hj (by omega_using [h17]) (by omega_using [h17])]
  | succ i ih =>
    rw [absorbN_succ, ih (Nat.lt_of_succ_lt hi), iterF_succ (i + 1)]
    refine congrArg keccakF (Vector.ext fun j hj => ?_)
    rw [← getElem!_eq _ hj, ← getElem!_eq _ hj, xorB_lane _ _ _ (by omega_using [hi]) hj]
    by_cases h17 : j < 17
    · rw [ifp h17, show 136 * (i + 1) + 8 * j = 8 * (17 * (i + 1) + j) by omega_using [], h _ (by omega_using [hi, h17])]
      have hz : (if 17 * (i + 1) + j < 25 then T σ k (17 * (i + 1) + j) else 0) = 0 := by
        by_cases e : 17 * (i + 1) + j < 25
        · rw [ifp e]; exact T_zero e (by omega_using []) (by omega_using [])
        · exact ifn e _ _
      rw [hz]; exact BitVec.xor_zero
    · rw [ifn h17]

/-- A run in regions that those of the state cover. -/
theorem wp_wide {c : Prog isa} {s : State} {r w : List Region} {P Q : State → Prop} (h : WP isa c (s.withRegions r w) P)
    (hc : Covers (r ++ w) (s.rd ++ s.wr)) (hw : Covers w s.wr) (hQ : ∀ s₁, P s₁ → Q (s₁.withRegions s.rd s.wr)) : WP isa c s Q := by
  obtain ⟨t, s₁, he, hp⟩ := h
  exact ⟨t, _, (regionModel.inline he hc hw).1, hQ _ hp⟩

/-- What a function that meets the contract leaves. -/
structure Res (H m : Nat) (σ s' : State) : Prop where
  post : (aheadL H m).post σ s'
  keep : Keep vol σ s'
  frame : Frame [outL σ, stL σ, ⟨σ.gpr .r8, 4648⟩, stkL σ] σ.mem s'.mem

/-- The regions of `masksLanes`, whose working space is shorter. -/
abbrev wrL (σ : State) : List Region := [⟨σ.gpr .rdx, 6528⟩, ⟨σ.gpr .rcx, 200⟩, ⟨σ.gpr .r8, 3968⟩]

theorem wrL_sub {r : Region} (hr : r ∈ wrL σ) : ∃ r' ∈ [(⟨σ.gpr .rdx, 6528⟩ : Region), ⟨σ.gpr .rcx, 200⟩, ⟨σ.gpr .r8, 4648⟩], r.Sub r' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨_, List.mem_cons_self, fun _ h => h⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun _ h => h⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), Region.sub_prefix (by decide)⟩

theorem wrL_covers : Covers (wrL σ) [⟨σ.gpr .rdx, 6528⟩, ⟨σ.gpr .rcx, 200⟩, ⟨σ.gpr .r8, 4648⟩] :=
  Covers.of_sub fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self, 0, by simp, by simp⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, 0, by simp, by simp⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), 0, by simp, by simp⟩

/-- `masksLanes` where its working space is longer. -/
theorem lanes_wide (fast : Bool) (sfx : String) {c : Sched} {ph : Nat} (hc : Ok c ph) (h0 : c.own = 0) (hp : (aheadL c.blocks c.masks).pre σ) :
    WP isa (masksLanes fast sfx c) σ (Res c.blocks c.masks σ) := by
  obtain ⟨hrd, hwr, hκ, hd, h1, h2, h3, h4, h5⟩ := hp
  have hpre : (aheadW 3968 c.blocks c.masks).pre (σ.withRegions σ.rd (wrL σ)) := by
    refine ⟨hrd, rfl, hκ, fun r hr => ?_, h1, h2, h3.sub_right (Region.sub_prefix (by decide)), h4, h5.sub_right (Region.sub_prefix (by decide))⟩
    obtain ⟨r', hr', hs⟩ := wrL_sub (σ := σ) hr
    obtain ⟨d1, d2, d3, d4⟩ := hd r' hr'
    exact ⟨d1.sub_right hs, d2.sub_right hs, d3.sub_right hs, d4.sub_right hs⟩
  have hcv : Covers (wrL σ) σ.wr := by rw [hwr]; exact wrL_covers
  refine wp_wide (masksLanes_ok fast sfx hc hpre fun h => absurd h0 h) (Covers.append_left (Covers.left (Covers.refl _)) (Covers.right hcv)) hcv
    fun s₁ ⟨h, k, f⟩ => ⟨h, ⟨k.1, rfl, rfl⟩, f.sub fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨outL σ, by simp, fun _ h => h⟩
  · exact ⟨stL σ, by simp, fun _ h => h⟩
  · exact ⟨⟨σ.gpr .r8, 4648⟩, by simp, Region.sub_prefix (by decide)⟩
  · exact ⟨stkL σ, by simp, fun _ h => h⟩

theorem first_ok (fast : Bool) (sfx : String) {H : Nat} (hp : (aheadL H 4).pre σ) (h9 : σ.gpr .r9 = 0) :
    WP isa (.seq (lastSeed 4) (masksLanes fast sfx sched4First)) σ (Res H 4 σ) := by
  obtain ⟨hrd, hwr, hκ, hd, h1, h2, h3, h4, h5⟩ := hp
  have d8 := hd ⟨σ.gpr .r8, 4648⟩ (by simp)
  have sb : Region.Sub ⟨at' σ 3968, 680⟩ ⟨σ.gpr .r8, 4648⟩ := Offset.sub_base _ (by decide)
  refine WP.seq (WP.mono (lastSeed_ok (k := 3) ⟨fun a ha => ?_, fun a ha => ?_, hκ, d8.1.sub_right sb⟩ (by decide)) fun s ⟨h, hdx⟩ => ?_)
  · rw [hrd]; exact ⟨_, List.mem_cons_self, in_rho ha⟩
  · rw [hwr]; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), Offset.contains_base _ ha (by omega_using [ha])⟩
  have hr : ∀ r ∈ [Reg.rdi, .rcx, .r8, .rsp], s.gpr r = σ.gpr r := fun r hr => h.keep.gpr (by revert r; decide)
  have edi := hr .rdi (by simp)
  have ecx := hr .rcx (by simp)
  have e8 := hr .r8 (by simp)
  have esp := hr .rsp (by simp)
  have hrho : ∀ r ∈ [(⟨at' σ 3968, 680⟩ : Region)], Region.Disjoint ⟨σ.gpr .rdi, 72⟩ r := fun r hr => by
    rw [List.mem_singleton.mp hr]; exact d8.1.sub_right sb
  have ek : ∀ rd wr, kapOf (s.withRegions rd wr) = kapOf σ := fun _ _ => by
    simp only [kapOf, State.withRegions_gpr, State.withRegions_mem, edi]
    rw [h.frame.readW (in_rho (by decide)) hrho (by decide)]
  have eb : bytesAt s.mem (σ.gpr .rdi) 64 = bytesAt σ.mem (σ.gpr .rdi) 64 :=
    VG.Proof.MlKem.bytesAt_frame h.frame (fun r hr => (hrho r hr).sub_left (Region.sub_prefix (by decide))) (by decide)
  have ewr : wrL s = wrL σ := by simp only [wrL, hdx, ecx, e8]
  have bw : ∀ r ∈ wrL σ, Region.Disjoint ⟨at' σ 3968, 680⟩ r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (h3.sub_right sb).symm
    · exact (h5.sub_right sb).symm
    · exact (Offset.base_disjoint _ (by decide) (by decide)).symm
  have hpre : (aheadW 3968 5 4).pre (s.withRegions [⟨s.gpr .rdi, 72⟩, ⟨s.gpr .rsi, 136 * 5⟩] (wrL s)) := by
    refine ⟨rfl, rfl, by rw [ek]; exact hκ, fun r hr => ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [State.withRegions_gpr, edi, hdx, ecx, e8, esp, h.rsi, retR]
    · have hr : r ∈ wrL σ := by simpa only [State.withRegions_gpr, hdx, ecx, e8] using hr
      obtain ⟨r', hr', hs⟩ := wrL_sub hr
      obtain ⟨d1, _, d3, d4⟩ := hd r' hr'
      exact ⟨d1.sub_right hs, bw r hr, d3.sub_right hs, d4.sub_right hs⟩
    · exact h1
    · exact (d8.2.2.2.sub_right sb).symm
    · exact h3.sub_right (Region.sub_prefix (by decide))
    · exact h4
    · exact h5.sub_right (Region.sub_prefix (by decide))
  have hB : ∀ rd wr, B (s.withRegions rd wr) 4 = B σ 4 := fun rd wr => by
    show seedK _ _ _ = seedK _ _ _
    rw [ek, State.withRegions_mem, State.withRegions_gpr, edi, eb]
  have hown : Own (s.withRegions [⟨s.gpr .rdi, 72⟩, ⟨s.gpr .rsi, 136 * 5⟩] (wrL s)) sched4First := fun _ i hi => by
    show _ = iterF (i + 1) (A0 (B _ 4))
    rw [hB]
    refine absorb_seed (by decide) (fun j hj => ?_) i hi
    rw [State.withRegions_mem, State.withRegions_gpr, h.rsi, at'_add]
    exact h.val j hj
  have hcw : Covers (wrL s) s.wr := by rw [ewr, h.keep.2.2, hwr]; exact wrL_covers
  refine wp_wide (masksLanes_ok fast sfx ok4First hpre hown) (Covers.append_left (Covers.of_sub fun r hr => ?_) (Covers.right hcw)) hcw
    fun s₁ ⟨⟨q, _⟩, k, f⟩ => ⟨⟨fun k hk p hp' => ?_, fun h => absurd h9 h⟩, ⟨fun r hr => ?_, h.keep.2.1, h.keep.2.2⟩, ?_⟩
  · rw [h.keep.2.1, h.keep.2.2, hrd, hwr]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨⟨σ.gpr .rdi, 72⟩, by simp, 0, by simp [edi], by simp⟩
    · exact ⟨⟨σ.gpr .r8, 4648⟩, by simp, 3968, by simp only [h.rsi, at'], by simp⟩
  · have := q k hk p hp'
    rw [ek] at this
    simp only [State.withRegions_gpr, State.withRegions_mem, hdx, edi, eb] at this
    exact this
  · have : r ∉ [Reg.rax, .rdx, .rsi, .r10, .r11] := fun h => hr ((by decide : ∀ r ∈ [Reg.rax, .rdx, .rsi, .r10, .r11], r ∈ vol) r h)
    exact (k.1 r hr).trans (h.keep.1 r this)
  · refine (h.frame.sub fun r hr => ⟨⟨σ.gpr .r8, 4648⟩, by simp, by rw [List.mem_singleton.mp hr]; exact sb⟩).trans (f.sub fun r hr => ?_)
    simp only [outL, stL, stkL, State.withRegions_gpr, hdx, ecx, e8, esp, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨outL σ, by simp, fun _ h => h⟩
    · exact ⟨stL σ, by simp, fun _ h => h⟩
    · exact ⟨⟨σ.gpr .r8, 4648⟩, by simp, Region.sub_prefix (by decide)⟩
    · exact ⟨stkL σ, by simp, fun _ h => h⟩

theorem masksFirst4_ok (fast : Bool) (sfx : String) (hp : (aheadL 7 4).pre σ) : WP isa (masksFirst4 fast sfx) σ (Res 7 4 σ) := by
  refine WP.seq (WP.mono (Q := fun s : State => s.mem = σ.mem ∧ s.zf = some (σ.gpr .r9 == 0) ∧ s.gpr = σ.gpr ∧ s.rd = σ.rd ∧ s.wr = σ.wr)
    (by xrun [BitVec.and_self]) fun s ⟨hm, hz, hg, hr, hw⟩ => ?_)
  have hp' : (aheadL 7 4).pre s := by
    simp only [aheadW, kapOf, retR, hm, hg, hr, hw] at hp ⊢; exact hp
  have hR : ∀ s', Res 7 4 s s' → Res 7 4 σ s' := fun s' h => by
    refine ⟨?_, ⟨fun r hr => by rw [h.keep.1 r hr, hg], h.keep.2.1.trans hr, h.keep.2.2.trans hw⟩, ?_⟩
    · have := h.post
      simp only [aheadW, kapOf, hm, hg] at this ⊢; exact this
    · have := h.frame
      simp only [outL, stL, stkL, hm, hg] at this ⊢; exact this
  refine WP.ite _ (show s.zf.map (!·) = _ by rw [hz]; rfl) (fun _ => WP.mono (lanes_wide fast sfx ok4 rfl hp') hR)
    fun hb => WP.mono (first_ok fast sfx hp' ?_) hR
  rw [hg]; exact eq_of_beq (by simpa only [Bool.not_eq_false'] using hb)


/-! ## As a function -/

/-- The contract of the function that signing with `ℓ` masks calls. -/
def aheadKOf (ℓ : Nat) : Contract isa := aheadL (schedOf ℓ).blocks (schedOf ℓ).masks

theorem okOf (ℓ : Nat) : ∃ ph, Ok (schedOf ℓ) ph := by
  unfold schedOf
  by_cases h4 : ℓ = 4
  · rw [ifp h4]; exact ⟨_, ok4⟩
  · rw [ifn h4]
    by_cases h5 : ℓ = 5
    · rw [ifp h5]; exact ⟨_, ok5⟩
    · rw [ifn h5]; exact ⟨_, ok7⟩

/-- A state satisfying the precondition. -/
def aheadSat (H : Nat) : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x4000 | .rcx => 0x8000 | .r8 => 0x9000 | .rsp => 0x20000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 72⟩, ⟨0x2000, 136 * H⟩]
  wr := [⟨0x4000, 6528⟩, ⟨0x8000, 200⟩, ⟨0x9000, 4648⟩]

theorem sat {H : Nat} (hH : H = 7 ∨ H = 9) (m : Nat) : ∃ s, (aheadL H m).pre s := by
  rcases hH with rfl | rfl
  all_goals
    refine ⟨aheadSat _, rfl, rfl, by decide, fun r hr => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      all_goals exact ⟨Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide)⟩
    all_goals exact Region.disjoint_of_sep (by decide)

theorem agree {H m : Nat} : ∀ s₁ s₂, (aheadL H m).pre s₁ → (aheadL H m).pre s₂ → (aheadL H m).pub s₁ s₂ →
    X86_64.Taint.Agree (X86_64.Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .rsp, .r9]) s₁ s₂ :=
  fun s₁ s₂ _ _ hq => X86_64.Taint.agree_ofRegs fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2]

theorem correct {c : Prog isa} {H m : Nat} (hm : c.allInstrs (fun i => !loadsMxcsr i) = true)
    (h : ∀ σ, (aheadL H m).pre σ → WP isa c σ (Res H m σ)) (σ : State) (hp : (aheadL H m).pre σ) :
    ∃ t s', Exec isa c σ t s' ∧ abiPreserved σ s' ∧ (aheadL H m).post σ s' := by
  obtain ⟨t, s', he, h, hk, hf⟩ := h σ hp
  exact ⟨t, s', he, abiPreserved_of_exec hm he
    (gprPreserved_of hk (by decide) hf fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact (hp.2.2.2.1 _ (by simp)).2.2.1
      · exact (hp.2.2.2.1 _ (by simp)).2.2.1
      · exact (hp.2.2.2.1 _ (by simp)).2.2.1
      · exact Offset.base_disjoint_below _ (by decide)), h⟩

theorem verified4 : Verified X86_64.target (masksFirst4 false "_avx2") (aheadL 7 4) :=
  ⟨correct (by lit_decide) fun _ => masksFirst4_ok _ _, VG.Taint.constantTime (A := X86_64.taint) _ agree (by taint_decide), sat (.inl rfl) _⟩

theorem verified4F : Verified X86_64.target (masksFirst4 true "_avx512") (aheadL 7 4) :=
  ⟨correct (by lit_decide) fun _ => masksFirst4_ok _ _, VG.Taint.constantTime (A := X86_64.taint) _ agree (by taint_decide), sat (.inl rfl) _⟩

theorem verified5 : Verified X86_64.target (masksLanes false "_avx2" sched5) (aheadL 7 5) :=
  ⟨correct (by lit_decide) fun _ => lanes_wide _ _ ok5 rfl, VG.Taint.constantTime (A := X86_64.taint) _ agree (by taint_decide), sat (.inl rfl) _⟩

theorem verified7 : Verified X86_64.target (masksLanes false "_avx2" sched7) (aheadL 9 7) :=
  ⟨correct (by lit_decide) fun _ => lanes_wide _ _ ok7 rfl, VG.Taint.constantTime (A := X86_64.taint) _ agree (by taint_decide), sat (.inr rfl) _⟩

theorem verified5F : Verified X86_64.target (masksLanes true "_avx512" sched5) (aheadL 7 5) :=
  ⟨correct (by lit_decide) fun _ => lanes_wide _ _ ok5 rfl, VG.Taint.constantTime (A := X86_64.taint) _ agree (by taint_decide), sat (.inl rfl) _⟩

theorem verified7F : Verified X86_64.target (masksLanes true "_avx512" sched7) (aheadL 9 7) :=
  ⟨correct (by lit_decide) fun _ => lanes_wide _ _ ok7 rfl, VG.Taint.constantTime (A := X86_64.taint) _ agree (by taint_decide), sat (.inr rfl) _⟩

end VG.Proof.MlDsa.X86_64.Sample.Lanes
