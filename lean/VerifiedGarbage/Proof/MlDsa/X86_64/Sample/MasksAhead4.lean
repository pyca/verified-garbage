module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.MasksAhead4
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.MasksAhead
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Sha3.Arith
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.MasksAhead4
meta import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.MasksAhead
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Sha3.Arith
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Proof.Framework.X86_64.Reduce
meta import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly

/-!
# ML-DSA on x86-64: `vg_mldsa_masks_ahead4`, proven

`M` says what memory holds: the lanes `F` of the four states, the lanes `P` of
the parked one, and the bytes of the output written so far, each of which is
the byte `O` of a state after a permutation. `W n k` is state `k` before
permutation `n` (and `W n 4` the parked one), by the seed `ch n k` it is of and the
permutations `cn n k` it has had: `swap_ok` takes `W n` to `U n`, `xor_ok` to
`Y n`, whose permutations are `W (n + 1)`. `O_seed` finds the output of a seed in `O`,
and `join_ok` moves it where the contract has it.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sample.Ahead4

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sample.Ahead4
open VG.Impl.Sha3.X86_64 (at_)
open VG.Impl.Sha3.X86_64.X4 (rcTable vb vbl st ld permute4 tr4)
open VG.Proof.MlKem.X86_64 hiding ea_at sx_ofNat
open VG.Proof.Sha3.Seed66 (A0 byteOf_A0 sByte sByte_A0)
open VG.Spec.Sha3 (bytesAt RC keccakF stateAt absorb xorBytes)
open VG.Proof.Sha3 (iterF iterF_succ byteOf byteOf_eq getElem!_eq absorbN absorbN_succ absorb_eq)
open VG.Proof.Sha3.X86_64 (ea_at wp_mov wp_movm wp_movi64 wp_store wp_nil wp_addi wp_subi wp_mov32i)
open VG.Proof.Sha3.X86_64.X4 (q4 la Lanes4 Pre4 wp_vmovq wp_vbcast wp_vst wp_vld wp_vxor wp_vxorLd VUpd readW_write256 q4_ymm lane_ext
  Unz UnzPre unzipR tr4_ok permute4_ok)
open VG.Proof.Sha3.X86_64.Shake66 (vz_ok last_val)
open VG.Proof.MlDsa.X86_64.Sample.Ahead (aheadC kapOf seedK at' scrR outR stR B vol at'_add la_at' in_scr in_scr' lns lane_A0 B_length B_lo B_hi
  ctr_byte rho_readW rho_in out_scr st_wr wp_vmovqLd xorB_lane zero_get)

/-- The contract of `vg_mldsa_masks_ahead4`. -/
abbrev ahead4K : Contract isa := aheadC 952 4 off

/-- How many masks the function called for `ℓ` of them samples. -/
def cntOf (ℓ : Nat) : Nat := if ℓ = 4 then 4 else 7

/-- The contract of the function that signing calls for `ℓ` masks. -/
abbrev aheadKOf (ℓ : Nat) : Contract isa := aheadC (lenOf ℓ) (cntOf ℓ) (offOf ℓ)

theorem aheadKOf_four : aheadKOf 4 = ahead4K := rfl

theorem aheadKOf_ne {ℓ : Nat} (h : ℓ ≠ 4) : aheadKOf ℓ = VG.Proof.MlDsa.X86_64.Sample.Ahead.aheadK := by
  have e : offOf ℓ = fun k => 680 * (k + 1) := funext fun _ => ite_eq_right h
  rw [aheadKOf, e, lenOf, cntOf, ite_eq_right h, ite_eq_right h]

/-! ## The states -/

/-- The seed of state `k` before permutation `n`, from 1; state 4 is the parked one. -/
def ch (n k : Nat) : Nat :=
  if k = 1 then (if n ≤ 5 then 1 else 2) else if k = 2 then (if n ≤ 3 then 2 else 3) else if k = 3 then (if n ≤ 1 then 3 else 4)
  else if n ≤ 1 then 4 else if n ≤ 3 then 3 else if n ≤ 5 then 2 else 1

/-- The permutations it has had. -/
def cn (n k : Nat) : Nat :=
  if k = 1 then (if n ≤ 5 then n else n - 2) else if k = 2 then (if n ≤ 3 then n else n - 2) else if k = 3 then (if n ≤ 1 then n else n - 1)
  else if n ≤ 1 then 0 else if n ≤ 3 then 1 else if n ≤ 5 then 3 else 5

section
variable (σ : State)
abbrev msg : List Byte := bytesAt σ.mem (σ.gpr .rsi) 952
/-- State `k` before permutation `n`. -/
def W (n k : Nat) : Spec.Sha3.State := if k = 0 then absorbN 136 (msg σ) n else iterF (cn n k) (A0 (B σ (ch n k)))
/-- After `swap`. -/
def U (n k : Nat) : Spec.Sha3.State := if k = 0 then absorbN 136 (msg σ) n else iterF (cn (n + 1) k - 1) (A0 (B σ (ch (n + 1) k)))
/-- After `xorBlock`. -/
def Y (n k : Nat) : Spec.Sha3.State := if k = 0 then xorBytes (absorbN 136 (msg σ) n) (Spec.Sha3.block 136 (msg σ) n) else U σ n k
/-- Byte `a` of the output, before `join`. -/
def O (a : Nat) : Byte := byteOf (W σ (a % 952 / 136 + 1) (a / 952)) (a % 952 % 136)
end

variable {σ : State}

theorem cn_pos : ∀ n < 7, ∀ k < 4, k ≠ 0 → cn (n + 1) k - 1 + 1 = cn (n + 1) k := by decide

theorem Y_perm {n k : Nat} (hn : n < 7) (hk : k < 4) : keccakF (Y σ n k) = W σ (n + 1) k := by
  unfold Y W
  by_cases h : k = 0
  · rw [ifp h, ifp h, ← absorbN_succ]
  · rw [ifn h, ifn h, U, ifn h, ← iterF_succ, cn_pos n hn k hk h]

/-- What `swap` does before permutation `n`: the parked state becomes state `(7 - n) / 2`, -/
theorem swap_in : ∀ n < 7, (7 - n) % 2 = 0 → ch (n + 1) ((7 - n) / 2) = ch n 4 ∧ cn (n + 1) ((7 - n) / 2) - 1 = cn n 4 := by decide

/-- which becomes the parked one, -/
theorem swap_out : ∀ n < 7, (7 - n) % 2 = 0 → ch (n + 1) 4 = ch n ((7 - n) / 2) ∧ cn (n + 1) 4 = cn n ((7 - n) / 2) := by decide

/-- and the others stay. -/
theorem swap_ch : ∀ n < 7, ∀ k < 4, (7 - n) % 2 = 0 ∧ k ≠ 0 ∧ k ≠ (7 - n) / 2 → ch (n + 1) k = ch n k ∧ cn (n + 1) k - 1 = cn n k := by decide

/-- Where it does nothing. -/
theorem stay_ch : ∀ n < 7, (7 - n) % 2 = 1 → ∀ k < 5, k ≠ 0 → ch (n + 1) k = ch n k ∧ (if k = 4 then cn (n + 1) k else cn (n + 1) k - 1) = cn n k := by
  decide

theorem W_eq {n k n' k' : Nat} (h : k ≠ 0) (h' : k' ≠ 0) (e : ch n k = ch n' k' ∧ cn n k = cn n' k') : W σ n k = W σ n' k' := by
  rw [W, W, ifn h, ifn h', e.1, e.2]

theorem U_eq {n k n' k' : Nat} (h : k ≠ 0) (h' : k' ≠ 0) (e : ch (n + 1) k = ch n' k' ∧ cn (n + 1) k - 1 = cn n' k') : U σ n k = W σ n' k' := by
  rw [U, W, ifn h, ifn h', e.1, e.2]

theorem U_zero (n : Nat) : U σ n 0 = W σ n 0 := by rw [U, W, ifp rfl, ifp rfl]

/-- The output of seed `c` in that of state `k` after permutation `t`. -/
theorem O_seed {t k c i q a : Nat} (ht : t < 7) (h0 : k ≠ 0) (hq : q < 136) (ha : a = 952 * k + 136 * t + q)
    (h : ch (t + 1) k = c ∧ cn (t + 1) k = i + 1) : O σ a = sByte (B σ c) (136 * i + q) := by
  have e1 : a / 952 = k := by omega_using [ha, ht, hq]
  have e2 : a % 952 / 136 = t := by omega_using [ha, ht, hq]
  have e3 : a % 952 % 136 = q := by omega_using [ha, ht, hq]
  rw [O, e1, e2, e3, W, ifn h0, h.1, h.2, sByte_A0 (B_length _) hq]

/-! ## Memory and registers -/

/-- The registers that hold the pointers. -/
structure E (σ s : State) : Prop where
  keep : Keep vol σ s
  rdi : s.gpr .rdi = σ.gpr .r8
  rsi : s.gpr .rsi = at' σ 800
  rcx : s.gpr .rcx = at' σ 2368
  r9 : s.gpr .r9 = σ.gpr .rcx

/-- `out + a`. -/
abbrev oB (σ : State) (a : Nat) : Addr := σ.gpr .rdx + BitVec.ofNat 64 a
/-- `st + a`. -/
abbrev sB (σ : State) (a : Nat) : Addr := σ.gpr .rcx + BitVec.ofNat 64 a

structure M (σ : State) (F : Nat → Nat → BitVec 64) (P : Nat → BitVec 64) (D : Nat → Prop) (m : Mem) : Prop where
  frame : Frame [outR σ, stR σ, scrR σ] σ.mem m
  rc : ∀ r < 24, ∀ k < 4, m.readW (at' σ (1600 + (32 * r + 8 * k))) 64 = RC r
  lanes : ∀ k < 4, ∀ i < 25, m.readW (at' σ (32 * i + 8 * k)) 64 = F k i
  park : ∀ i < 25, m.readW (sB σ (8 * i)) 64 = P i
  out : ∀ a < 3808, D a → m (oB σ a) = O σ a

structure SQ (σ : State) (F : Nat → Nat → BitVec 64) (P : Nat → BitVec 64) (D : Nat → Prop) (s : State) : Prop where
  e : E σ s
  m : M σ F P D s.mem

variable {F F' : Nat → Nat → BitVec 64} {P P' : Nat → BitVec 64} {D D' : Nat → Prop}

theorem E.regs {s s' : State} (h : E σ s) {rs : List Reg} (hk : Keep rs s s') (hrs : ∀ r ∈ rs, r ∈ [Reg.rax, .rdx, .r8, .r10, .r11]) : E σ s' := by
  have n : ∀ r, r ∉ [Reg.rax, .rdx, .r8, .r10, .r11] → r ∉ rs := fun r h h' => h (hrs r h')
  exact ⟨(h.keep.trans hk).mono fun r hr => (List.mem_append.mp hr).elim id fun hr =>
      (by decide : ∀ r ∈ [Reg.rax, .rdx, .r8, .r10, .r11], r ∈ vol) r (hrs r hr),
    (hk.gpr (n _ (by decide))).trans h.rdi, (hk.gpr (n _ (by decide))).trans h.rsi, (hk.gpr (n _ (by decide))).trans h.rcx,
    (hk.gpr (n _ (by decide))).trans h.r9⟩

theorem M.mono {m : Mem} (h : M σ F P D m) (hF : ∀ k < 4, ∀ i < 25, F k i = F' k i) (hP : ∀ i < 25, P i = P' i) (hd : ∀ a < 3808, D' a → D a) :
    M σ F' P' D' m :=
  ⟨h.frame, h.rc, fun k hk i hi => (h.lanes k hk i hi).trans (hF k hk i hi), fun i hi => (h.park i hi).trans (hP i hi),
    fun a ha h' => h.out a ha (hd a ha h')⟩

theorem SQ.mono {s : State} (h : SQ σ F P D s) (hF : ∀ k < 4, ∀ i < 25, F k i = F' k i) (hP : ∀ i < 25, P i = P' i)
    (hd : ∀ a < 3808, D' a → D a) : SQ σ F' P' D' s := ⟨h.e, h.m.mono hF hP hd⟩

theorem SQ.regs {s s' : State} (h : SQ σ F P D s) (hm : s'.mem = s.mem) {rs : List Reg}
    (hk : Keep rs s s') (hrs : ∀ r ∈ rs, r ∈ [Reg.rax, .rdx, .r8, .r10, .r11]) : SQ σ F P D s' :=
  ⟨h.e.regs hk hrs, by rw [hm]; exact h.m⟩

section
variable (hp : ahead4K.pre σ)
include hp

theorem st_scr {a n b m : Nat} (h : a + n ≤ 200) (h' : b + m ≤ 2368) : Region.Disjoint ⟨sB σ a, n⟩ ⟨at' σ b, m⟩ :=
  (hp.2.2.2.2.2.2.sub_left (Offset.sub_base _ h)).sub_right (Offset.sub_base _ h')

theorem out_st {a n b m : Nat} (h : a + n ≤ 5440) (h' : b + m ≤ 200) : Region.Disjoint ⟨oB σ a, n⟩ ⟨sB σ b, m⟩ :=
  (hp.2.2.2.2.2.1.sub_left (Offset.sub_base _ h)).sub_right (Offset.sub_base _ h')

omit hp in
/-- A byte apart from a write. -/
theorem byte_frame {m m' : Mem} {R : Region} (hf : Frame [R] m m') {a : Addr} (hd : Region.Disjoint ⟨a, 1⟩ R) : m' a = m a := by
  have := hf.bytes (R := ⟨a, 1⟩) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd) (show 1 ≤ 2 ^ 64 by decide) (i := 0)
    (show 0 < 1 by decide)
  rwa [BitVec.add_zero] at this

omit hp in
theorem word_frame {m m' : Mem} {R : Region} (hf : Frame [R] m m') {a : Addr} (hd : Region.Disjoint ⟨a, 8⟩ R) :
    m'.readW a 64 = m.readW a 64 :=
  hf.readW (Region.contains_self _ _) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd) (by decide)

/-- After a write to the states. -/
theorem M.scr {m m' : Mem} (h : M σ F P D m) {e n : Nat} (hn : e + n ≤ 1600) (hf : Frame [⟨at' σ e, n⟩] m m')
    (hl : ∀ k < 4, ∀ i < 25, (32 * i + 8 * k + 8 ≤ e ∨ e + n ≤ 32 * i + 8 * k) ∧ F' k i = F k i ∨
      m'.readW (at' σ (32 * i + 8 * k)) 64 = F' k i) : M σ F' P D m' := by
  refine ⟨h.frame.trans (hf.sub fun r hr => ⟨scrR σ, by simp, by rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (by omega_using [hn])⟩),
    fun r hr k hk => ?_, fun k hk i hi => ?_, fun i hi => ?_, fun a ha hd => ?_⟩
  · rw [word_frame hf (Offset.disjoint _ (by omega_using [hn]) (by omega_using [hr, hk]) (by omega_using [hn]))]
    exact h.rc r hr k hk
  · rcases hl k hk i hi with ⟨ho, e'⟩ | h'
    · rw [word_frame hf (Offset.disjoint _ (by omega_using [ho]) (by omega_using [hi, hk]) (by omega_using [hn])), e']
      exact h.lanes k hk i hi
    · exact h'
  · rw [word_frame hf (st_scr hp (by omega_using [hi]) (by omega_using [hn]))]; exact h.park i hi
  · rw [byte_frame hf (out_scr hp (by omega_using [ha]) (by omega_using [hn]))]; exact h.out a ha hd

/-- After a write to `st`. -/
theorem M.st {m m' : Mem} (h : M σ F P D m) {e n : Nat} (hn : e + n ≤ 200) (hf : Frame [⟨sB σ e, n⟩] m m')
    (hl : ∀ i < 25, (8 * i + 8 ≤ e ∨ e + n ≤ 8 * i) ∧ P' i = P i ∨ m'.readW (sB σ (8 * i)) 64 = P' i) : M σ F P' D m' := by
  refine ⟨h.frame.trans (hf.sub fun r hr => ⟨stR σ, by simp, by rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ hn⟩),
    fun r hr k hk => ?_, fun k hk i hi => ?_, fun i hi => ?_, fun a ha hd => ?_⟩
  · rw [word_frame hf (st_scr hp hn (by omega_using [hr, hk])).symm]; exact h.rc r hr k hk
  · rw [word_frame hf (st_scr hp hn (by omega_using [hi, hk])).symm]; exact h.lanes k hk i hi
  · rcases hl i hi with ⟨ho, e'⟩ | h'
    · rw [word_frame hf (Offset.disjoint _ (by omega_using [ho]) (by omega_using [hi]) (by omega_using [hn])), e']
      exact h.park i hi
    · exact h'
  · rw [byte_frame hf (out_st hp (by omega_using [ha]) hn)]; exact h.out a ha hd

/-- Row `I` of the states stored from `x`. -/
theorem row_ok {s : State} (h : SQ σ F P D s) {I j : Nat} (hI : I < 25) {b : Reg} (hb : s.gpr b + BitVec.ofNat 64 (32 * j) = at' σ (32 * I))
    {x : XReg} (hF : ∀ k < 4, ∀ i < 25, F' k i = if i = I then q4 s x k else F k i) {is : List Instr} {Q : State → Prop}
    (kont : ∀ s', SQ σ F' P D s' → s'.gpr = s.gpr → (∀ y k, q4 s' y k = q4 s y k) → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.Sha3.X86_64.X4.st b j x :: is)) s Q := by
  refine wp_vst (a := at' σ (32 * I)) (by rw [ea_at, hb]) (in_scr hp h.e.keep.2.2 (by omega_using [hI])) fun s' g q m r w' => kont s' ?_ g q
  refine ⟨h.e.regs (rs := []) ⟨fun _ _ => by rw [g], r, w'⟩ (by simp), h.m.scr hp (e := 32 * I) (n := 32) (by omega_using [hI])
    (by rw [m]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)) fun k hk i hi => ?_⟩
  by_cases e : i = I
  · right
    rw [hF k hk i hi, ifp e, e, at', ← Offset.add_add, m, readW_write256 _ _ _ hk, q4_ymm _ _ hk]
  · exact .inl ⟨by omega_using [e, hk], by rw [hF k hk i hi, ifn e]⟩

/-- Lane `I` of state `K` stored. -/
theorem sq_ok {s : State} (h : SQ σ F P D s) {K I o : Nat} (hK : K < 4) (hI : I < 25) {b r : Reg}
    (hb : s.gpr b + BitVec.ofNat 64 o = at' σ (32 * I + 8 * K))
    (hF : ∀ k < 4, ∀ i < 25, F' k i = if k = K ∧ i = I then s.gpr r else F k i) {is : List Instr} {Q : State → Prop}
    (kont : ∀ s', SQ σ F' P D s' → s'.gpr = s.gpr → WP isa (.block is) s' Q) : WP isa (.block (.store (at_ b o) r :: is)) s Q := by
  refine wp_store (a := at' σ (32 * I + 8 * K)) (by rw [ea_at, hb]) (in_scr hp h.e.keep.2.2 (by omega_using [hI, hK])) fun s' g m r' w' => kont s' ?_ g
  refine ⟨h.e.regs (rs := []) ⟨fun _ _ => by rw [g], r', w'⟩ (by simp), h.m.scr hp (e := 32 * I + 8 * K) (n := 8) (by omega_using [hI, hK])
    (by rw [m]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)) fun k hk i hi => ?_⟩
  by_cases e : k = K ∧ i = I
  · right
    rw [hF k hk i hi, ifp e, e.1, e.2, m, Mem.readW_writeW_self64]
  · exact .inl ⟨by omega_using [e, hk, hK], by rw [hF k hk i hi, ifn e]⟩

/-- Lane `I` of the parked state stored. -/
theorem pk_ok {s : State} (h : SQ σ F P D s) {I o : Nat} (hI : I < 25) {b r : Reg} (hb : s.gpr b + BitVec.ofNat 64 o = sB σ (8 * I))
    (hP : ∀ i < 25, P' i = if i = I then s.gpr r else P i) {is : List Instr} {Q : State → Prop}
    (kont : ∀ s', SQ σ F P' D s' → s'.gpr = s.gpr → WP isa (.block is) s' Q) : WP isa (.block (.store (at_ b o) r :: is)) s Q := by
  refine wp_store (a := sB σ (8 * I)) (by rw [ea_at, hb]) (st_wr hp h.e.keep.2.2 (by omega_using [hI])) fun s' g m r' w' => kont s' ?_ g
  refine ⟨h.e.regs (rs := []) ⟨fun _ _ => by rw [g], r', w'⟩ (by simp), h.m.st hp (e := 8 * I) (n := 8) (by omega_using [hI])
    (by rw [m]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)) fun i hi => ?_⟩
  by_cases e : i = I
  · right
    rw [hP i hi, ifp e, e, m, Mem.readW_writeW_self64]
  · exact .inl ⟨by omega_using [e], by rw [hP i hi, ifn e]⟩

end

/-! ## Loops -/

theorem sx_lt {v : Nat} (h : v < 2 ^ 31) : (BitVec.ofNat 32 v).signExtend 64 = BitVec.ofNat 64 v := VG.Proof.MlKem.X86_64.S4.sx_ofNat h

section
open VG.Proof.Sha3.X86_64 (Upd)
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

theorem T_ctr {k : Nat} (hκ : kapOf σ + 7 ≤ 2 ^ 16) (hk : k < 4) : T σ (k + 1) 8 = BitVec.ofNat 64 (kapOf σ + k + 0x1f0000) :=
  T_eq (by decide) (Nat.succ_ne_zero _) fun q hq => by
    rw [ctr_byte (by omega_using [hk, hκ]) q hq]
    by_cases h2 : q < 2
    · rw [ifp h2, ifp (by omega_using [h2]), show 8 * 8 + q = 64 + q from rfl, B_hi, Nat.succ_sub_one]
    · rw [ifn h2, ifn (show ¬ 8 * 8 + q < 66 by omega_using [h2]), ifn (show ¬ 8 * 8 + q = 135 by omega_using [hq])]
      by_cases e : q = 2
      · rw [ifp e, ifp (by omega_using [e])]
      · rw [ifn e, ifn (by omega_using [e])]

/-- The lanes with lane 16, those before `J`, and lane 8 of the states up to `K` if `J = 8`. -/
def Z (σ : State) (J K k i : Nat) : BitVec 64 := if i < J ∨ i = 16 ∨ J = 8 ∧ i = 8 ∧ k ≤ K then T σ k i else 0

/-- What `seeds` keeps in the registers. -/
abbrev Sd (σ : State) (F : Nat → Nat → BitVec 64) (P : Nat → BitVec 64) (s : State) : Prop :=
  SQ σ F P (fun _ => False) s ∧ s.gpr .r10 = σ.gpr .rdi ∧ s.gpr .r11 = σ.gpr .rsi ∧ s.gpr .r8 = σ.gpr .rdx

theorem Sd.regs {s s' : State} (h : Sd σ F P s) (hm : s'.mem = s.mem) (hk : Keep [.rax, .rdx] s s') : Sd σ F P s' :=
  ⟨h.1.regs hm hk (by decide), (hk.gpr (by decide)).trans h.2.1, (hk.gpr (by decide)).trans h.2.2.1, (hk.gpr (by decide)).trans h.2.2.2⟩

theorem Sd.gpr {s s' : State} (h : Sd σ F P s) (h' : SQ σ F' P' (fun _ => False) s') (g : s'.gpr = s.gpr) : Sd σ F' P' s' :=
  ⟨h', by rw [g]; exact h.2.1, by rw [g]; exact h.2.2.1, by rw [g]; exact h.2.2.2⟩

/-- `lane4`, of the value of lane `I` of every seed. -/
theorem lane4_ok (hp : ahead4K.pre σ) {I : Nat} (hI : I < 25) {s : State} (h : Sd σ F P s) (hdx : s.gpr .rdx = 0)
    (hv : ∀ k ≠ 0, T σ k I = s.gpr .rax) (hF : ∀ k < 4, ∀ i < 25, F' k i = if i = I then T σ k i else F k i)
    (hP : ∀ i < 25, P' i = if i = I then T σ 4 i else P i) :
    WP isa (.block (lane4 I)) s fun s' => Sd σ F' P' s' ∧ s'.gpr .rdx = 0 := by
  refine wp_vmovq fun s₁ u₁ => wp_vbcast fun s₂ u₂ => ?_
  have q : ∀ k < 4, q4 s₂ .xmm1 k = s.gpr .rax := fun k hk => by rw [u₂.val k hk, u₁.val 0 (by decide), ite_eq_left rfl]
  have g₂ : s₂.gpr = s.gpr := by rw [u₂.gpr, u₁.gpr]
  have h₂ := h.regs (u₂.mem.trans u₁.mem) ⟨fun g _ => by rw [g₂], u₂.rd.trans u₁.rd, u₂.wr.trans u₁.wr⟩
  refine row_ok (F' := fun k i => if i = I then s.gpr .rax else F k i) hp h₂.1 (I := I) hI (by rw [h₂.1.e.rdi])
    (fun k hk i _ => by rw [q k hk]) fun s₃ h₃ g₃ _ => ?_
  refine sq_ok (F' := F') hp h₃ (K := 0) (I := I) (by decide) hI (by rw [g₃, h₂.1.e.rdi]; rfl) (fun k hk i hi => ?_) fun s₄ h₄ g₄ => ?_
  · rw [hF k hk i hi, g₃, g₂, hdx]
    by_cases e : i = I
    · rw [ifp e, ifp e]
      by_cases h0 : k = 0
      · rw [ifp ⟨h0, e⟩, h0]; rfl
      · rw [ifn (fun h => h0 h.1), e, hv k h0]
    · rw [ifn e, ifn e, ifn (fun h => e h.2)]
  · refine pk_ok (P' := P') hp h₄ (I := I) hI (by rw [g₄, g₃, h₂.1.e.r9]) (fun i hi => ?_) fun s₅ h₅ g₅ => wp_nil
      ⟨h.gpr h₅ (by rw [g₅, g₄, g₃, g₂]), by rw [g₅, g₄, g₃, g₂, hdx]⟩
    rw [hP i hi, g₄, g₃, g₂]
    by_cases e : i = I
    · rw [ifp e, ifp e, e, hv 4 (by decide)]
    · rw [ifn e, ifn e]

theorem rho_ok (hp : ahead4K.pre σ) {J : Nat} (hJ : J < 8) {s : State} (h : Sd σ (Z σ J 0) (Z σ J 0 4) s ∧ s.gpr .rdx = 0) :
    WP isa (.block (.mov .rax (.mem (at_ .r10 (8 * J))) :: lane4 J)) s fun s' => Sd σ (Z σ (J + 1) 0) (Z σ (J + 1) 0 4) s' ∧ s'.gpr .rdx = 0 := by
  have hr : InRegions (s.rd ++ s.wr) (σ.gpr .rdi + BitVec.ofNat 64 (8 * J)) 8 :=
    ⟨⟨σ.gpr .rdi, 72⟩, by rw [h.1.1.e.keep.2.1, hp.1]; simp, VG.Proof.MlDsa.X86_64.Sample.Ahead.in_rho (by omega_using [hJ])⟩
  have hv : s.mem.readW (σ.gpr .rdi + BitVec.ofNat 64 (8 * J)) 64 = σ.mem.readW (σ.gpr .rdi + BitVec.ofNat 64 (8 * J)) 64 :=
    h.1.1.m.frame.readW (VG.Proof.MlDsa.X86_64.Sample.Ahead.in_rho (by omega_using [hJ])) (fun r hr => (hp.2.2.2.1 r (by simpa using hr)).1) (by decide)
  have z : ∀ k i, Z σ (J + 1) 0 k i = if i = J then T σ k i else Z σ J 0 k i := fun k i => by
    unfold Z
    by_cases e : i = J
    · rw [ifp e, ifp (.inl (by omega_using [e]))]
    · rw [ifn e]
      by_cases h' : i < J ∨ i = 16
      · rw [ifp (by omega_using [h']), ifp (by omega_using [h'])]
      · by_cases h8 : J + 1 = 8 ∧ i = 8 ∧ k ≤ 0
        · rw [ifp (.inr (.inr h8)), ifn (by omega_using [h', hJ]), h8.2.1, Nat.le_zero.mp h8.2.2]; rfl
        · rw [ifn (by omega_using [h', h8, e]), ifn (by omega_using [h', hJ])]
  refine wp_movm (a := σ.gpr .rdi + BitVec.ofNat 64 (8 * J)) (by rw [ea_at, h.1.2.1]) hr fun s₁ u₁ => ?_
  exact lane4_ok hp (by omega_using [hJ]) (h.1.regs u₁.mem ⟨fun g hg => u₁.other g fun e => hg (by simp [e]), u₁.rd, u₁.wr⟩)
    (by rw [u₁.other _ (by decide), h.2]) (fun k h0 => by rw [T_rho hJ h0, u₁.gpr, hv]) (fun k _ i _ => z k i) fun i _ => z 4 i

theorem ctr_ok (hp : ahead4K.pre σ) {K : Nat} (hK : K < 3) {s : State}
    (h : Sd σ (Z σ 8 K) (Z σ 8 0 4) s ∧ s.gpr .rax = BitVec.ofNat 64 (kapOf σ + K + 0x1f0000)) :
    WP isa (.block [.store (at_ .rdi (256 + 8 * (K + 1))) .rax, .alu .add .rax (.imm 1)]) s fun s' =>
      Sd σ (Z σ 8 (K + 1)) (Z σ 8 0 4) s' ∧ s'.gpr .rax = BitVec.ofNat 64 (kapOf σ + (K + 1) + 0x1f0000) := by
  refine sq_ok (F' := Z σ 8 (K + 1)) hp h.1.1 (K := K + 1) (I := 8) (by omega_using [hK]) (by decide) (by rw [h.1.1.e.rdi]) (fun k hk i hi => ?_)
    fun s₁ h₁ g₁ => wp_addi fun s₂ u₂ => wp_nil ⟨(h.1.gpr h₁ g₁).regs u₂.mem ⟨fun g hg => u₂.other g fun e => hg (by simp [e]), u₂.rd, u₂.wr⟩, ?_⟩
  · rw [h.2, ← T_ctr hp.2.2.1 (by omega_using [hK])]
    unfold Z
    by_cases e : k = K + 1 ∧ i = 8
    · rw [ifp e, ifp (by omega_using [e]), e.1, e.2]
    · rw [ifn e]
      by_cases h' : i < 8 ∨ i = 16 ∨ 8 = 8 ∧ i = 8 ∧ k ≤ K
      · rw [ifp h', ifp (by omega_using [h'])]
      · rw [ifn h', ifn (by omega_using [h', e])]
  · rw [u₂.gpr, g₁, h.2, show (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    exact congrArg _ (by omega_using [])

/-- The states from zeros. -/
theorem seeds_ok (hp : ahead4K.pre σ) {s : State} (h : Sd σ (fun _ _ => 0) P s) (h0 : ∀ k < 4, q4 s .xmm0 k = 0) :
    WP isa (.block seeds) s (Sd σ (T σ) (T σ 4)) := by
  unfold seeds
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (fun n s => Sd σ (fun _ _ => 0) (fun i => if i < 4 * n then 0 else P i) s ∧ ∀ k < 4, q4 s .xmm0 k = 0)
    (fun n s hn h => ?_) 6 (Nat.le_refl _) s ⟨⟨h.1.mono (fun _ _ _ _ => rfl) (fun i _ => (ifn (by omega_using []) _ _).symm) fun _ _ h => h, h.2⟩, h0⟩)
    fun s₁ ⟨h₁, _⟩ => ?_
  · refine wp_vst (a := sB σ (32 * n)) (by rw [ea_at, h.1.1.e.r9]) (st_wr hp h.1.1.e.keep.2.2 (by omega_using [hn])) fun s' g q m r w' =>
      wp_nil ⟨h.1.gpr ⟨h.1.1.e.regs (rs := []) ⟨fun _ _ => by rw [g], r, w'⟩ (by simp), h.1.1.m.st hp (e := 32 * n) (n := 32) (by omega_using [hn])
        (by rw [m]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)) fun i hi => ?_⟩ g, fun k hk => by rw [q, h.2 k hk]⟩
    by_cases e : i < 4 * n
    · exact .inl ⟨by omega_using [e], by rw [ifp e, ifp (by omega_using [e])]⟩
    · by_cases e' : i < 4 * (n + 1)
      · right
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
        have hj : j < 4 := by omega_using [e']
        rw [ifp e', show 8 * (4 * n + j) = 32 * n + 8 * j by omega_using [], sB, ← Offset.add_add, m, readW_write256 _ _ _ hj, q4_ymm _ _ hj, h.2 j hj]
      · exact .inl ⟨by omega_using [e'], by rw [ifn e, ifn e']⟩
  refine wp_mov32i fun s₂ u₂ => ?_
  have h₂ := h₁.regs u₂.mem ⟨fun g hg => u₂.other g fun e => hg (by simp [e]), u₂.rd, u₂.wr⟩
  refine pk_ok (P' := fun _ => 0) hp h₂.1 (I := 24) (by decide) (by rw [h₂.1.e.r9]) (fun i hi => ?_) fun s₃ h₃ g₃ => wp_movi64 fun s₄ u₄ => ?_
  · by_cases e : i = 24
    · rw [ifp e, u₂.gpr]; rfl
    · rw [ifn e, ifp (by omega_using [e, hi])]
  have h₄ := (h₂.gpr h₃ g₃).regs u₄.mem ⟨fun g hg => u₄.other g fun e => hg (by simp [e]), u₄.rd, u₄.wr⟩
  have z : ∀ k i, Z σ 0 0 k i = if i = 16 then T σ k i else 0 := fun k i => by
    unfold Z
    by_cases e : i = 16
    · rw [ifp e, ifp (.inr (.inl e))]
    · rw [ifn e, ifn (by omega_using [e])]
  refine WP.mono (lane4_ok (F' := Z σ 0 0) (P' := Z σ 0 0 4) hp (by decide) h₄ (by rw [u₄.other _ (by decide), g₃, u₂.gpr]; rfl)
    (fun k h0 => by rw [T_last h0, u₄.gpr]) (fun k _ i _ => z k i) fun i _ => z 4 i) fun s₅ h₅ => ?_
  refine WP.mono (wp_range_flatMap (M := isa) (fun J s => Sd σ (Z σ J 0) (Z σ J 0 4) s ∧ s.gpr .rdx = 0) (fun J s hJ h => rho_ok hp hJ h)
    8 (Nat.le_refl _) s₅ h₅) fun s₆ ⟨h₆, _⟩ => ?_
  refine wp_movm (a := σ.gpr .rdi + BitVec.ofNat 64 64) (by rw [ea_at, h₆.2.1])
    ⟨⟨σ.gpr .rdi, 72⟩, by rw [h₆.1.e.keep.2.1, hp.1]; simp, VG.Proof.MlDsa.X86_64.Sample.Ahead.in_rho (by decide)⟩ fun s₇ u₇ => wp_addi fun s₈ u₈ => wp_nil ?_
  have hax : s₈.gpr .rax = BitVec.ofNat 64 (kapOf σ + 0 + 0x1f0000) := by
    rw [u₈.gpr, u₇.gpr, h₆.1.m.frame.readW (VG.Proof.MlDsa.X86_64.Sample.Ahead.in_rho (by decide)) (fun r hr => (hp.2.2.2.1 r (by simpa using hr)).1) (by decide),
      show (0x1f0000 : BitVec 32).signExtend 64 = BitVec.ofNat 64 0x1f0000 from rfl, BitVec.ofNat_add, Nat.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine WP.mono (wp_range_flatMap (M := isa) (fun K s => Sd σ (Z σ 8 K) (Z σ 8 0 4) s ∧ s.gpr .rax = BitVec.ofNat 64 (kapOf σ + K + 0x1f0000))
    (fun K s hK h => ctr_ok hp hK h) 3 (Nat.le_refl _) s₈ ⟨h₆.regs (u₈.mem.trans u₇.mem) ⟨fun g hg => by
      have hg : g ≠ .rax := fun e => hg (by simp [e])
      rw [u₈.other g hg, u₇.other g hg], u₈.rd.trans u₇.rd, u₈.wr.trans u₇.wr⟩, hax⟩) fun s₉ ⟨h₉, a₉⟩ => ?_
  refine pk_ok (P' := T σ 4) hp h₉.1 (I := 8) (by decide) (by rw [h₉.1.e.r9]) (fun i hi => ?_) fun s₁₀ h₁₀ g₁₀ =>
    wp_nil (h₉.gpr (h₁₀.mono (fun k hk i hi => ?_) (fun _ _ => rfl) fun _ _ h => h) g₁₀)
  · by_cases e : i = 8
    · rw [ifp e, e, a₉, ← T_ctr hp.2.2.1 (by decide)]
    · rw [ifn e, Z]
      by_cases h' : i < 8 ∨ i = 16
      · rw [ifp (by omega_using [h'])]
      · rw [ifn (by omega_using [h', e]), T_zero hi (by omega_using [h', e]) (by omega_using [h'])]
  · rw [Z]
    by_cases h' : i < 9 ∨ i = 16
    · rw [ifp (by omega_using [h', hk])]
    · rw [ifn (by omega_using [h']), T_zero hi (by omega_using [h']) (by omega_using [h'])]

/-! ## `swap` -/

/-- After lanes before `I` of state `j` and the parked one changed places. -/
structure SW (σ s₀ : State) (F : Nat → Nat → BitVec 64) (P : Nat → BitVec 64) (D : Nat → Prop) (j I : Nat) (s : State) : Prop where
  m : M σ (fun k i => if k = j ∧ i < I then P i else F k i) (fun i => if i < I then F j i else P i) D s.mem
  rax : s.gpr .rax = at' σ (32 * I + 8 * j)
  r9 : s.gpr .r9 = sB σ (8 * I)
  keep : Keep [.rax, .rdx, .rcx, .r9, .rsi] s₀ s

theorem swap_step (hp : ahead4K.pre σ) {s₀ : State} (hw : s₀.wr = σ.wr) {j I : Nat} (hj : j < 4) (hI : I < 25) {s : State} (h : SW σ s₀ F P D j I s) :
    WP isa (.block [.mov .rdx (.mem (at_ .rax 0)), .mov .rcx (.mem (at_ .r9 0)), .store (at_ .rax 0) .rcx,
      .store (at_ .r9 0) .rdx, .alu .add .rax (.imm 32), .alu .add .r9 (.imm 8), .alu .sub .rsi (.imm 1)]) s fun s' =>
      SW σ s₀ F P D j (I + 1) s' ∧ s'.gpr .rsi = s.gpr .rsi - 1 ∧ s'.zf = some (s.gpr .rsi - 1 == 0) := by
  have hw' := h.keep.2.2.trans hw
  have z : ∀ a : Addr, a + BitVec.ofNat 64 0 = a := fun a => BitVec.add_zero a
  refine wp_movm (a := at' σ (32 * I + 8 * j)) (by rw [ea_at, h.rax, z]) (in_scr' hp hw' (by omega_using [hI, hj])) fun s₁ u₁ => ?_
  refine wp_movm (a := sB σ (8 * I)) (by rw [ea_at, u₁.other _ (by decide), h.r9, z])
    ((st_wr hp (u₁.wr.trans hw') (by omega_using [hI])).imp fun _ h => ⟨List.mem_append_right _ h.1, h.2⟩) fun s₂ u₂ => ?_
  refine wp_store (a := at' σ (32 * I + 8 * j)) (by rw [ea_at, u₂.other _ (by decide), u₁.other _ (by decide), h.rax, z])
    (in_scr hp (u₂.wr.trans (u₁.wr.trans hw')) (by omega_using [hI, hj])) fun s₃ g₃ m₃ r₃ w₃ => ?_
  refine wp_store (a := sB σ (8 * I)) (by rw [ea_at, g₃, u₂.other _ (by decide), u₁.other _ (by decide), h.r9, z])
    (st_wr hp (w₃.trans (u₂.wr.trans (u₁.wr.trans hw'))) (by omega_using [hI])) fun s₄ g₄ m₄ r₄ w₄ =>
      wp_addi fun s₅ u₅ => wp_addi fun s₆ u₆ => wp_subi fun s₇ u₇ z₇ => wp_nil ?_
  have v₁ : s₁.gpr .rdx = F j I := by
    rw [u₁.gpr, h.m.lanes j hj I hI, ifn (fun h => Nat.lt_irrefl _ h.2)]
  have v₂ : s₂.gpr .rcx = P I := by
    rw [u₂.gpr, u₁.mem, h.m.park I hI, ifn (Nat.lt_irrefl _)]
  have a₃ : M σ (fun k i => if k = j ∧ i < I + 1 then P i else F k i) (fun i => if i < I then F j i else P i) D s₃.mem := by
    have h₂ : M σ (fun k i => if k = j ∧ i < I then P i else F k i) (fun i => if i < I then F j i else P i) D s₂.mem := by
      rw [u₂.mem, u₁.mem]; exact h.m
    refine h₂.scr hp (e := 32 * I + 8 * j) (n := 8) (by omega_using [hI, hj])
      (by rw [m₃]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)) fun k hk i hi => ?_
    by_cases e : k = j ∧ i = I
    · right
      rw [ifp (by omega_using [e]), e.1, e.2, m₃, Mem.readW_writeW_self64, v₂]
    · refine .inl ⟨by omega_using [e, hk, hj], ?_⟩
      by_cases e' : k = j ∧ i < I
      · rw [ifp e', ifp (by omega_using [e'])]
      · rw [ifn e', ifn (by omega_using [e', e])]
  have a₄ : M σ (fun k i => if k = j ∧ i < I + 1 then P i else F k i) (fun i => if i < I + 1 then F j i else P i) D s₄.mem := by
    refine a₃.st hp (e := 8 * I) (n := 8) (by omega_using [hI])
      (by rw [m₄]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)) fun i hi => ?_
    by_cases e : i = I
    · right
      rw [ifp (by omega_using [e]), e, m₄, Mem.readW_writeW_self64, g₃, u₂.other _ (by decide), v₁]
    · refine .inl ⟨by omega_using [e], ?_⟩
      by_cases e' : i < I
      · rw [ifp e', ifp (by omega_using [e'])]
      · rw [ifn e', ifn (by omega_using [e', e])]
  have si : s₆.gpr .rsi = s.gpr .rsi := by
    rw [u₆.other _ (by decide), u₅.other _ (by decide), g₄, g₃, u₂.other _ (by decide), u₁.other _ (by decide)]
  refine ⟨⟨by rw [u₇.mem, u₆.mem, u₅.mem]; exact a₄, ?_, ?_, ?_⟩, by rw [u₇.gpr, si]; rfl, by rw [z₇, si]; rfl⟩
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, g₄, g₃, u₂.other _ (by decide), u₁.other _ (by decide), h.rax]
    exact (at'_add _ 32).trans (congrArg (at' σ) (by omega_using []))
  · rw [u₇.other _ (by decide), u₆.gpr, u₅.other _ (by decide), g₄, g₃, u₂.other _ (by decide), u₁.other _ (by decide), h.r9]
    exact (Offset.add_add _ _ 8)
  · refine ⟨fun g hg => ?_, u₇.rd.trans (u₆.rd.trans (u₅.rd.trans (r₄.trans (r₃.trans (u₂.rd.trans (u₁.rd.trans h.keep.2.1)))))),
      u₇.wr.trans (u₆.wr.trans (u₅.wr.trans (w₄.trans (w₃.trans (u₂.wr.trans (u₁.wr.trans h.keep.2.2))))))⟩
    have h' := h.keep.gpr hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    rw [u₇.other g hg.2.2.2.2, u₆.other g hg.2.2.2.1, u₅.other g hg.1, g₄, g₃, u₂.other g hg.2.2.1, u₁.other g hg.2.1, h']

/-- State `j` changes places with the parked one. -/
theorem swap_ok (hp : ahead4K.pre σ) {s : State} (h : SQ σ F P D s) {j : Nat} (hj : j < 4) (h10 : s.gpr .r10 = BitVec.ofNat 64 (2 * j)) :
    WP isa swap s fun s' => SQ σ (fun k i => if k = j then P i else F k i) (F j) D s' ∧ Keep [.rax, .rdx, .rcx, .r9, .rsi] s s' := by
  refine WP.seq (WP.mono (WP.keep [.rax, .rsi] (Q := fun t => t.mem = s.mem ∧
      t.gpr .rax = s.gpr .r10 + s.gpr .r10 + (s.gpr .r10 + s.gpr .r10) + s.gpr .rdi ∧ t.gpr .rsi = BitVec.ofNat 64 25)
    (by xrun) (writesOnly_of (by rfl))) fun s₁ ⟨⟨m₁, a₁, c₁⟩, k₁⟩ => ?_)
  refine WP.seq (wp_countdown (N := 25) (cnt := .rsi) (by decide) (by decide) (SW σ s F P D j)
    (fun I hI t ht _ => swap_step hp h.e.keep.2.2 hj hI ht) (fun t ht => ?_) ⟨?_, ?_, ?_, k₁.mono (by decide)⟩ c₁)
  · refine WP.mono (WP.keep [.r9, .rsi, .rcx] (Q := fun t' => t'.mem = t.mem ∧ t'.gpr .r9 = t.gpr .r9 - BitVec.ofNat 64 200 ∧
        t'.gpr .rsi = t.gpr .rdi + BitVec.ofNat 64 800 ∧ t'.gpr .rcx = t.gpr .rdi + BitVec.ofNat 64 2368)
      (by xrun; exact ⟨rfl, rfl, rfl⟩) (writesOnly_of (by rfl))) fun s₂ ⟨⟨m₂, h9, hsi, hcx⟩, k₂⟩ => ?_
    have k : Keep [.rax, .rdx, .rcx, .r9, .rsi] s s₂ := (ht.keep.trans k₂).mono (by decide)
    have hdi : t.gpr .rdi = σ.gpr .r8 := (ht.keep.gpr (by decide)).trans h.e.rdi
    refine ⟨⟨⟨(h.e.keep.trans k).mono (by decide), (k.gpr (by decide)).trans h.e.rdi, by rw [hsi, hdi], by rw [hcx, hdi],
      by rw [h9, ht.r9]; exact BitVec.add_sub_cancel _ _⟩, ?_⟩, k⟩
    rw [m₂]
    refine ht.m.mono (fun k _ i hi => ?_) (fun i hi => ifp hi _ _) fun _ _ h => h
    by_cases e : k = j
    · rw [ifp ⟨e, hi⟩, ifp e]
    · rw [ifn (fun h => e h.1), ifn e]
  · rw [m₁]
    exact h.m.mono (fun k _ i _ => (ifn (fun h => Nat.not_lt_zero _ h.2) _ _).symm) (fun i _ => (ifn (Nat.not_lt_zero _) _ _).symm) fun _ _ h => h
  · rw [a₁, h10, h.e.rdi, BitVec.add_comm _ (σ.gpr .r8), ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact congrArg (at' σ) (by omega_using [])
  · rw [k₁.gpr (by decide), h.e.r9]; exact (BitVec.add_zero _).symm

/-- Before permutation `n`: the lanes of the states `W n`. -/
theorem maybe_ok (hp : ahead4K.pre σ) {n : Nat} (hn : n < 7) {s : State} (h : SQ σ (lns (W σ n)) (lns (W σ n) 4) D s)
    (h10 : s.gpr .r10 = BitVec.ofNat 64 (7 - n)) :
    WP isa (.seq (.block [.alu32 .test .r10 (.imm 1)]) (.ite .ne (.block []) swap)) s fun s' =>
      SQ σ (lns (U σ n)) (lns (W σ (n + 1)) 4) D s' ∧ Keep [.rax, .rdx, .rcx, .r9, .rsi] s s' := by
  refine WP.seq (WP.mono (WP.keep [.r10] (Q := fun t => t.mem = s.mem ∧ t.gpr .r10 = s.gpr .r10 ∧ t.zf = some ((s.gpr .r10).setWidth 32 &&& 1#32 == 0))
    (by xrun; exact rfl) (writesOnly_of (by rfl))) fun s₁ ⟨⟨m₁, e10, z₁⟩, k₁⟩ => ?_)
  replace k₁ : Keep [] s s₁ := ⟨fun r _ => by
    by_cases e : r = .r10
    · rw [e, e10]
    · exact k₁.gpr (by simpa using e), k₁.2⟩
  have h₁ := h.regs m₁ k₁ (by simp)
  have hz : ∀ n < 7, ((BitVec.ofNat 64 (7 - n)).setWidth 32 &&& 1#32 == 0) = decide ((7 - n) % 2 = 0) := by decide
  rw [h10, hz n hn] at z₁
  have k₁' : Keep [.rax, .rdx, .rcx, .r9, .rsi] s s₁ := k₁.mono (by simp)
  refine WP.ite (M := isa) (!decide ((7 - n) % 2 = 0)) (show s₁.zf.map (!·) = _ by rw [z₁]; rfl) (fun hb => ?_) fun hb => ?_
  · have e : (7 - n) % 2 = 1 := by have := of_decide_eq_false (Bool.not_eq_true' _ ▸ hb); omega_using [this]
    have st := stay_ch n hn e
    refine wp_nil ⟨h₁.mono (fun k hk i _ => ?_) (fun i _ => ?_) fun _ _ h => h, k₁'⟩
    · by_cases h0 : k = 0
      · rw [h0]; exact (congrArg (·[i]!) (U_zero n)).symm
      · have := st k (Nat.lt_succ_of_lt hk) h0
        rw [ifn (show k ≠ 4 by omega_using [hk])] at this
        exact (congrArg (·[i]!) (U_eq h0 h0 this)).symm
    · exact (congrArg (·[i]!) (W_eq (by decide) (by decide) (st 4 (by decide) (by decide)))).symm
  · have e : (7 - n) % 2 = 0 := of_decide_eq_true (Bool.not_eq_false' _ ▸ hb)
    have j0 : (7 - n) / 2 ≠ 0 := by omega_using [e, hn]
    refine WP.mono (swap_ok hp h₁ (j := (7 - n) / 2) (by omega_using []) (by
      rw [k₁.gpr (by simp), h10]; exact congrArg _ (by omega_using [e]))) fun s₂ ⟨h₂, k₂⟩ => ⟨h₂.mono (fun k hk i _ => ?_) (fun i _ => ?_) fun _ _ h => h,
        (k₁'.trans k₂).mono (by decide)⟩
    · by_cases ej : k = (7 - n) / 2
      · rw [ifp ej, ej]
        exact (congrArg (·[i]!) (U_eq j0 (by decide) (swap_in n hn e))).symm
      · rw [ifn ej]
        by_cases h0 : k = 0
        · rw [h0]; exact (congrArg (·[i]!) (U_zero n)).symm
        · exact (congrArg (·[i]!) (U_eq h0 h0 (swap_ch n hn k hk ⟨e, h0, ej⟩))).symm
    · exact (congrArg (·[i]!) (W_eq (by decide) j0 (swap_out n hn e))).symm

/-! ## A block of the message -/

/-- The states with the first `I` lanes of block `n` absorbed. -/
def XF (σ : State) (n I k i : Nat) : BitVec 64 :=
  if k = 0 ∧ i < I then lns (U σ n) k i ^^^ σ.mem.readW (σ.gpr .rsi + BitVec.ofNat 64 (136 * n + 8 * i)) 64 else lns (U σ n) k i

theorem XF_last {n k i : Nat} (hn : n < 7) (hi : i < 25) : XF σ n 17 k i = lns (Y σ n) k i := by
  unfold XF Y
  by_cases h : k = 0
  · subst h
    rw [lns, lns, ifp rfl, xorB_lane _ _ _ (by omega_using [hn]) hi, U_zero, W, ifp rfl]
    by_cases h17 : i < 17
    · rw [ifp ⟨rfl, h17⟩, ifp h17]
    · rw [ifn (fun h => h17 h.2), ifn h17]
  · rw [ifn (fun h' => h h'.1), lns, lns, ifn h]

theorem in_msg {a n : Nat} (h : a + n ≤ 952) : (⟨σ.gpr .rsi, 952⟩ : Region).Contains (σ.gpr .rsi + BitVec.ofNat 64 a) n :=
  Offset.contains_base _ h (by omega_using [h])

theorem xor_ok (hp : ahead4K.pre σ) {n : Nat} (hn : n < 7) {c d : BitVec 64} {s : State} (h : SQ σ (lns (U σ n)) P D s)
    (h11 : s.gpr .r11 = σ.gpr .rsi + BitVec.ofNat 64 (136 * n)) (h8 : s.gpr .r8 = c) (h10 : s.gpr .r10 = d) :
    WP isa xorBlock s fun s' => SQ σ (lns (Y σ n)) P D s' ∧ s'.gpr .r11 = σ.gpr .rsi + BitVec.ofNat 64 (136 * (n + 1)) ∧ s'.gpr .r8 = c ∧ s'.gpr .r10 = d := by
  refine WP.mono (loopN_ok (by decide) (by decide) (by decide) (fun I t => SQ σ (XF σ n I) P D t ∧
      t.gpr .r11 = σ.gpr .rsi + BitVec.ofNat 64 (136 * n + 8 * I) ∧ t.gpr .r8 = c ∧ t.gpr .r10 = d)
    (fun I t t' h hm hk _ => ⟨h.1.regs hm hk (by decide), (hk.gpr (by decide)).trans h.2.1, (hk.gpr (by decide)).trans h.2.2.1, (hk.gpr (by decide)).trans h.2.2.2⟩)
    ⟨h.mono (fun _ _ _ _ => (ifn (fun h => Nat.not_lt_zero _ h.2) _ _).symm) (fun _ _ => rfl) fun _ _ h => h, h11, h8, h10⟩ fun I hI t ⟨ht, t11, t8, t10⟩ hdx => ?_)
    fun _ h => ⟨h.1.mono (fun _ _ _ hi => XF_last hn hi) (fun _ _ => rfl) fun _ _ h => h, by rw [h.2.1]; exact congrArg (_ + BitVec.ofNat 64 ·) (by omega_using []), h.2.2⟩
  have hx : t.gpr .rdx = at' σ (32 * I) := by rw [hdx, h.e.rdi]
  refine wp_vmovqLd (a := σ.gpr .rsi + BitVec.ofNat 64 (136 * n + 8 * I)) (by rw [ea_at, t11, BitVec.add_zero])
    ⟨⟨σ.gpr .rsi, 952⟩, by rw [ht.e.keep.2.1, hp.1]; simp, in_msg (by omega_using [hn, hI])⟩ fun s₁ u₁ => ?_
  refine wp_vxorLd (p := at' σ (32 * I)) (by rw [ea_at, u₁.gpr, hx]; exact BitVec.add_zero _)
    (by rw [u₁.rd, u₁.wr]; exact in_scr' hp ht.e.keep.2.2 (by omega_using [hI])) fun s₂ u₂ => ?_
  have h₂ := ht.regs (u₂.mem.trans u₁.mem) (rs := []) ⟨fun _ _ => by rw [u₂.gpr, u₁.gpr], u₂.rd.trans u₁.rd, u₂.wr.trans u₁.wr⟩ (by simp)
  refine row_ok (F' := XF σ n (I + 1)) hp h₂ (I := I) (by omega_using [hI]) (by rw [u₂.gpr, u₁.gpr, hx]; exact BitVec.add_zero _) (fun k hk i hi => ?_)
    fun s₃ h₃ g₃ _ => wp_addi fun s₄ u₄ => wp_nil ?_
  · by_cases e : i = I
    · subst e
      rw [ifp rfl, u₂.val k hk, u₁.val k hk, u₁.mem, at'_add, ht.m.lanes k hk i hi]
      unfold XF
      by_cases h0 : k = 0
      · rw [ifp h0, ifn (show ¬ (k = 0 ∧ i < i) by omega_using []), ifp (show k = 0 ∧ i < i + 1 from ⟨h0, Nat.lt_succ_self _⟩), BitVec.xor_comm,
          ht.m.frame.readW (in_msg (by omega_using [hn, hI])) (fun r hr => (hp.2.2.2.1 r (by simpa using hr)).2.1) (by decide)]
      · rw [ifn h0, ifn (show ¬ (k = 0 ∧ i < i) by omega_using []), ifn (show ¬ (k = 0 ∧ i < i + 1) by omega_using [h0])]; exact BitVec.zero_xor.symm
    · rw [ifn e]
      unfold XF
      by_cases h1 : k = 0 ∧ i < I
      · rw [ifp h1, ifp (by omega_using [h1])]
      · rw [ifn h1, ifn (by omega_using [h1, e])]
  · have g : ∀ r, r ≠ .r11 → s₄.gpr r = t.gpr r := fun r hr => by rw [u₄.other r hr, g₃, u₂.gpr, u₁.gpr]
    refine ⟨⟨h₃.regs u₄.mem (rs := [.r11]) ⟨fun r hr => u₄.other r (by simpa using hr), u₄.rd, u₄.wr⟩ (by decide), ?_, by rw [g _ (by decide), t8], by rw [g _ (by decide), t10]⟩,
      g _ (by decide), g _ (by decide)⟩
    rw [u₄.gpr, g₃, u₂.gpr, u₁.gpr, t11]
    exact Offset.add_add _ _ 8

/-! ## The permutation and the outputs -/

theorem perm_ok {fast : Bool} (hp : ahead4K.pre σ) {S : Nat → Spec.Sha3.State} {s : State} (h : SQ σ (lns S) P D s) (hdx : s.gpr .rdx = at' σ 1600) :
    WP isa (permute4 fast) s fun s' => SQ σ (lns fun k => keccakF (S k)) P D s' ∧ Keep [.rax, .rdx] s s' := by
  have hw := h.e.keep.2.2
  have hpre : Pre4 s (σ.gpr .r8) (at' σ 800) (at' σ 1600) :=
    ⟨fun i _ => in_scr hp hw (by omega_arith), fun i _ => by rw [at'_add]; exact in_scr hp hw (by omega_arith),
      fun r _ => by rw [at'_add]; exact in_scr' hp hw (by omega_arith),
      Offset.base_disjoint _ (by decide) (by decide), Offset.base_disjoint _ (by decide) (by decide),
      Offset.disjoint _ (by decide) (by decide) (by decide), fun r hr k hk => by rw [la_at']; exact h.m.rc r hr k hk⟩
  refine WP.mono (permute4_ok hpre h.e.rdi h.e.rsi hdx (by rw [h.e.rcx, at'_add]) (A := S) (fun i hi k hk => h.m.lanes k hk i hi) fast)
    fun s' ⟨hl, hf, hrd, hwr, _, hg⟩ => ?_
  have hk : Keep [.rax, .rdx] s s' := ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; exact hg r hr.1 hr.2, hrd, hwr⟩
  refine ⟨⟨h.e.regs hk (by decide), h.m.scr hp (e := 0) (n := 1600) (by decide) (hf.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩) fun k hk i hi => .inr (hl i hi k hk)⟩, hk⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [at', BitVec.add_zero]; exact Region.sub_prefix (by decide)
  · exact Offset.sub _ (by decide) (by decide)

/-- After writes to the output. -/
theorem M.outs (hp : ahead4K.pre σ) {m m' : Mem} (h : M σ F P D m) (hf : Frame [outR σ] m m') (ho : ∀ a < 3808, D' a → m' (oB σ a) = O σ a) :
    M σ F P D' m' := by
  have e : outR σ = ⟨oB σ 0, 5440⟩ := by rw [oB, BitVec.add_zero]
  refine ⟨h.frame.trans (hf.sub fun r hr => ⟨outR σ, by simp, by rw [List.mem_singleton.mp hr]; exact fun _ h => h⟩),
    fun r hr k hk => ?_, fun k hk i hi => ?_, fun i hi => ?_, ho⟩
  · rw [word_frame hf (by rw [e]; exact (out_scr hp (by decide) (by omega_using [hr, hk])).symm)]; exact h.rc r hr k hk
  · rw [word_frame hf (by rw [e]; exact (out_scr hp (by decide) (by omega_using [hi, hk])).symm)]; exact h.lanes k hk i hi
  · rw [word_frame hf (by rw [e]; exact (out_st hp (by decide) (by omega_using [hi])).symm)]; exact h.park i hi

/-- Byte `q` of a lane of the output. -/
theorem O_lane {n k i q : Nat} (hn : n < 7) (hi : i < 17) (hq : q < 8) : O σ (952 * k + 136 * n + 8 * i + q) = (lns (W σ (n + 1)) k i).extractLsb' (8 * q) 8 := by
  rw [O, show (952 * k + 136 * n + 8 * i + q) % 952 / 136 = n by omega_using [hn, hi, hq], show (952 * k + 136 * n + 8 * i + q) / 952 = k by omega_using [hn, hi, hq],
    show (952 * k + 136 * n + 8 * i + q) % 952 % 136 = 8 * i + q by omega_using [hn, hi, hq], byteOf_eq _ (by omega_using [hi]) hq, lns, getElem!_eq _ (by omega_using [hi])]

/-- The bytes of the blocks before `n`, and `x` bytes of block `n`. -/
abbrev Dn (n x a : Nat) : Prop := a % 952 < 136 * n + x

theorem ext_step (hp : ahead4K.pre σ) {n J : Nat} (hn : n < 7) (hJ : J < 4) {s : State} (h : SQ σ (lns (W σ (n + 1))) P (Dn n (32 * J)) s)
    (h8 : s.gpr .r8 = oB σ (136 * n + 32 * J)) (hdx : s.gpr .rdx = at' σ (128 * J)) :
    WP isa (.block (tr4 .rdx .r8 0 0 952 0 ++ ([.alu .add .r8 (.imm 32)] : List Instr))) s fun s' =>
      SQ σ (lns (W σ (n + 1))) P (Dn n (32 * (J + 1))) s' ∧ s'.gpr .r8 = oB σ (136 * n + 32 * (J + 1)) ∧ Keep [.r8] s s' := by
  have hw := h.e.keep.2.2
  have hR : ∀ r ∈ unzipR (σ.gpr .rdx) (136 * n + 32 * J) 952 4, ∃ k < 4, r = ⟨oB σ (136 * n + 32 * J + 952 * k), 32⟩ := fun r hr => by
    simp only [unzipR, List.mem_map, List.mem_range] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    exact ⟨k, hk, rfl⟩
  have pre : UnzPre s (σ.gpr .r8) (σ.gpr .rdx) (128 * J) (136 * n + 32 * J) 952 4 fun k i => lns (W σ (n + 1)) k (4 * J + i) := by
    refine ⟨fun i hi k hk => ?_, fun i hi => in_scr' hp hw (by omega_using [hi, hJ]), fun k hk a m hm => ?_, fun r hr => ?_,
      by decide, by omega_using [hn, hJ], by omega_using [hJ]⟩
    · rw [show 128 * J + (32 * i + 8 * k) = 32 * (4 * J + i) + 8 * k by omega_using []]
      exact h.m.lanes k hk _ (by omega_using [hi, hJ])
    · exact ⟨outR σ, by rw [hw, hp.2.1]; simp, Offset.contains_base _ (by omega_using [hm, hk, hn, hJ]) (by omega_using [hm, hk, hn, hJ])⟩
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
  by_cases e : 136 * n + 32 * J ≤ a % 952
  · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le e
    have hq' : q < 32 := by unfold Dn at hd; omega_using [hd, hq]
    have ha' : a = 136 * n + 32 * J + (952 * (a / 952) + q) := by omega_using [hq]
    rw [ha', u.byte (by omega_using [ha]) hq' (by omega_using [hq']),
      show 136 * n + 32 * J + (952 * (a / 952) + q) = 952 * (a / 952) + 136 * n + 8 * (4 * J + q / 8) + q % 8 by omega_using [],
      O_lane hn (by omega_using [hJ, hq']) (by omega_using [])]
  · rw [u.old (by decide) (by omega_using [hn, hJ]) (by omega_using [ha]) fun j hj => by omega_using [e, hj, ha, hn, hJ]]
    exact h.m.out a ha (Nat.lt_of_not_le e)

theorem lane_step (hp : ahead4K.pre σ) {n K : Nat} (hn : n < 7) (hK : K < 4) {s : State}
    (h : SQ σ (lns (W σ (n + 1))) P (fun a => Dn n 128 a ∨ Dn n 136 a ∧ a < 952 * K) s) (h8 : s.gpr .r8 = oB σ (136 * n + 128)) :
    WP isa (.block [.mov .rax (.mem (at_ .rdi (512 + 8 * K))), .store (at_ .r8 (952 * K)) .rax]) s fun s' =>
      SQ σ (lns (W σ (n + 1))) P (fun a => Dn n 128 a ∨ Dn n 136 a ∧ a < 952 * (K + 1)) s' ∧ Keep [.rax] s s' := by
  have hw := h.e.keep.2.2
  refine wp_movm (a := at' σ (32 * 16 + 8 * K)) (by rw [ea_at, h.e.rdi]) (in_scr' hp hw (by omega_using [hK])) fun s₁ u₁ => ?_
  refine wp_store (a := oB σ (952 * K + 136 * n + 8 * 16)) (by
      rw [ea_at, u₁.other _ (by decide), h8, Offset.add_add]; exact congrArg (oB σ) (by omega_using []))
    ⟨outR σ, by rw [u₁.wr, hw, hp.2.1]; simp, Offset.contains_base _ (by omega_using [hn, hK]) (by omega_using [hn, hK])⟩ fun s₂ g₂ m₂ r₂ w₂ => wp_nil ?_
  have hk : Keep [.rax] s s₂ := ⟨fun r hr => by rw [g₂, u₁.other r (by simpa using hr)], r₂.trans u₁.rd, w₂.trans u₁.wr⟩
  have hf : Frame [⟨oB σ (952 * K + 136 * n + 8 * 16), 8⟩] s.mem s₂.mem := by
    rw [m₂, u₁.mem]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  refine ⟨⟨h.e.regs hk (by decide), h.m.outs hp (hf.sub fun r hr => ⟨outR σ, List.mem_singleton_self _, by
    rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (by omega_using [hK, hn])⟩) fun a ha hd => ?_⟩, hk⟩
  by_cases e : 952 * K + 136 * n + 8 * 16 ≤ a ∧ a < 952 * K + 136 * n + 8 * 16 + 8
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le e.1
    have hq : q < 8 := by omega_using [e]
    rw [O_lane hn (by decide) hq, ← h.m.lanes K hK 16 (by decide), ← u₁.gpr, oB, ← Offset.add_add, ← byte_readW s₂.mem (σ.gpr .rdx + BitVec.ofNat 64 (952 * K + 136 * n + 8 * 16)) (show 8 * (q + 1) ≤ 64 by omega_using [hq]), m₂, Mem.readW_writeW_self64]
  · rw [byte_frame hf (Offset.disjoint _ (by omega_using [e]) (by omega_using [ha]) (by omega_using [hK, hn]))]
    exact h.m.out a ha (by unfold Dn at hd ⊢; omega_using [hd, e, hn, hK])

theorem ext_ok (hp : ahead4K.pre σ) {n : Nat} (hn : n < 7) {s : State} (h : SQ σ (lns (W σ (n + 1))) P (Dn n 0) s) (h8 : s.gpr .r8 = oB σ (136 * n)) :
    WP isa extract s fun s' => SQ σ (lns (W σ (n + 1))) P (Dn n 136) s' ∧ s'.gpr .r8 = oB σ (136 * n + 128) ∧ Keep [.rax, .rdx, .r8] s s' := by
  refine WP.seq (WP.mono (loopN_ok (by decide) (by decide) (by decide) (fun J t => SQ σ (lns (W σ (n + 1))) P (Dn n (32 * J)) t ∧
      t.gpr .r8 = oB σ (136 * n + 32 * J) ∧ Keep [.rax, .rdx, .r8] s t)
    (fun J t t' h hm hk _ => ⟨h.1.regs hm hk (by decide), (hk.gpr (by decide)).trans h.2.1, (h.2.2.trans hk).mono (by decide)⟩)
    ⟨h, h8, Keep.refl _ _⟩ fun J hJ t ⟨ht, t8, tk⟩ hdx => WP.mono (ext_step hp hn hJ ht t8 (by rw [hdx, h.e.rdi]))
      fun t' ⟨h', e', k'⟩ => ⟨⟨h', e', (tk.trans k').mono (by decide)⟩, k'.gpr (by decide), k'.gpr (by decide)⟩) fun s₁ ⟨h₁, e₁, k₁⟩ => ?_)
  refine WP.mono (wp_range_flatMap (M := isa) (fun K t => SQ σ (lns (W σ (n + 1))) P (fun a => Dn n 128 a ∨ Dn n 136 a ∧ a < 952 * K) t ∧ Keep [.rax, .rdx, .r8] s t ∧
      t.gpr .r8 = oB σ (136 * n + 128)) (fun K t hK ht => WP.mono (lane_step hp hn hK ht.1 ht.2.2) fun t' ⟨h', k'⟩ =>
        ⟨h', (ht.2.1.trans k').mono (by decide), (k'.gpr (by decide)).trans ht.2.2⟩) 4 (Nat.le_refl _) s₁
    ⟨h₁.mono (fun _ _ _ _ => rfl) (fun _ _ => rfl) fun _ _ h => h.elim id fun h => absurd h.2 (Nat.not_lt_zero _), k₁, e₁⟩) fun _ h =>
      ⟨h.1.mono (fun _ _ _ _ => rfl) (fun _ _ => rfl) fun _ ha h => .inr ⟨h, ha⟩, h.2.2, h.2.1⟩

/-! ## The loop -/

/-- What it keeps. -/
def IB (σ : State) (n : Nat) (s : State) : Prop :=
  SQ σ (lns (W σ n)) (lns (W σ n) 4) (Dn n 0) s ∧ s.gpr .r8 = oB σ (136 * n) ∧ s.gpr .r11 = σ.gpr .rsi + BitVec.ofNat 64 (136 * n)

theorem block_ok {fast : Bool} (hp : ahead4K.pre σ) {n : Nat} (hn : n < 7) {s : State} (h : IB σ n s) (h10 : s.gpr .r10 = BitVec.ofNat 64 (7 - n)) :
    WP isa (Impl.MlDsa.X86_64.Sample.Ahead4.block fast) s fun s' => IB σ (n + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 - 1 ∧ s'.zf = some (s.gpr .r10 - 1 == 0) := by
  obtain ⟨h, h8, h11⟩ := h
  unfold Impl.MlDsa.X86_64.Sample.Ahead4.block
  refine WP.assoc (WP.seq (WP.mono (maybe_ok hp hn h h10) fun s₁ ⟨h₁, k₁⟩ => ?_))
  refine WP.seq (WP.mono (xor_ok hp hn h₁ ((k₁.gpr (by decide)).trans h11) ((k₁.gpr (by decide)).trans h8) (k₁.gpr (by decide)))
    fun s₂ ⟨h₂, e11, e8, e10⟩ => WP.seq (wp_mov fun s₃ u₃ => wp_addi fun s₄ u₄ => wp_nil ?_))
  have k₄ : Keep [.rdx] s₂ s₄ := ⟨fun r hr => by
    have hr : r ≠ .rdx := by simpa using hr
    rw [u₄.other r hr, u₃.other r hr], u₄.rd.trans u₃.rd, u₄.wr.trans u₃.wr⟩
  refine WP.seq (WP.mono (perm_ok hp (h₂.regs (u₄.mem.trans u₃.mem) k₄ (by decide)) (by rw [u₄.gpr, u₃.gpr, h₂.e.rdi]; rfl)) fun s₅ ⟨h₅, k₅⟩ => ?_)
  refine WP.seq (WP.mono (ext_ok hp hn (h₅.mono (fun k hk i _ => congrArg (·[i]!) (Y_perm hn hk)) (fun _ _ => rfl) fun _ _ h => h)
    (by rw [k₅.gpr (by decide), k₄.gpr (by decide), e8])) fun s₆ ⟨h₆, o₆, k₆⟩ => wp_addi fun s₇ u₇ => wp_subi fun s₈ u₈ z₈ => wp_nil ?_)
  have e : s₇.gpr .r10 = s.gpr .r10 := by rw [u₇.other _ (by decide), k₆.gpr (by decide), k₅.gpr (by decide), k₄.gpr (by decide), e10]
  refine ⟨⟨(h₆.regs (u₈.mem.trans u₇.mem) (rs := [.r8, .r10]) ⟨fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [u₈.other r hr.2, u₇.other r hr.1], u₈.rd.trans u₇.rd, u₈.wr.trans u₇.wr⟩ (by decide)).mono (fun _ _ _ _ => rfl) (fun _ _ => rfl)
        fun _ _ h => by unfold Dn at h ⊢; omega_using [h], ?_, ?_⟩, by rw [u₈.gpr, e]; rfl, by rw [z₈, e]; rfl⟩
  · rw [u₈.other _ (by decide), u₇.gpr, o₆]
    exact (Offset.add_add _ _ 8)
  · rw [u₈.other _ (by decide), u₇.other _ (by decide), k₆.gpr (by decide), k₅.gpr (by decide), k₄.gpr (by decide), e11]

/-! ## The state, and the outputs in one piece -/

/-- With the lanes before `I` of `S` at `st`. -/
structure RS (σ s₀ : State) (F : Nat → Nat → BitVec 64) (P : Nat → BitVec 64) (D : Nat → Prop) (S : Spec.Sha3.State) (I : Nat) (s : State) : Prop where
  m : M σ F (fun i => if i < I then S[i]! else P i) D s.mem
  r9 : s.gpr .r9 = sB σ (8 * I)
  keep : Keep [.rax, .rdx, .r9, .r11] s₀ s

theorem result_ok (hp : ahead4K.pre σ) {S : Spec.Sha3.State} {s : State} (h : SQ σ F P D s) (hF : ∀ i < 25, F 0 i = S[i]!) :
    WP isa result s (RS σ s F P D S 25) := by
  refine loopN_ok (by decide) (by decide) (by decide) (RS σ s F P D S)
    (fun I t t' h hm hk _ => ⟨by rw [hm]; exact h.m, (hk.gpr (by decide)).trans h.r9, (h.keep.trans hk).mono (by decide)⟩)
    ⟨h.m.mono (fun _ _ _ _ => rfl) (fun _ _ => (ifn (Nat.not_lt_zero _) _ _).symm) fun _ _ h => h, by rw [h.e.r9]; exact (BitVec.add_zero _).symm, Keep.refl _ _⟩
    fun I hI t ht hdx => ?_
  have hw := ht.keep.2.2.trans h.e.keep.2.2
  refine wp_movm (a := at' σ (32 * I)) (by rw [ea_at, hdx, h.e.rdi]; exact BitVec.add_zero _) (in_scr' hp hw (by omega_using [hI])) fun s₁ u₁ => ?_
  refine wp_store (a := sB σ (8 * I)) (by rw [ea_at, u₁.other _ (by decide), ht.r9]; exact BitVec.add_zero _)
    (st_wr hp (u₁.wr.trans hw) (by omega_using [hI])) fun s₂ g₂ m₂ r₂ w₂ => wp_addi fun s₃ u₃ => wp_nil ?_
  have hv : s₁.gpr .r11 = S[I]! := by
    have := ht.m.lanes 0 (by decide) I hI
    rw [u₁.gpr, ← hF I hI, ← this]; rfl
  have g : ∀ r, r ≠ .r9 → r ≠ .r11 → s₃.gpr r = t.gpr r := fun r h1 h2 => by rw [u₃.other r h1, g₂, u₁.other r h2]
  refine ⟨⟨?_, ?_, (ht.keep.trans (rs' := [.r9, .r11]) ⟨fun r hr => ?_, u₃.rd.trans (r₂.trans u₁.rd), u₃.wr.trans (w₂.trans u₁.wr)⟩).mono (by decide)⟩,
    g _ (by decide) (by decide), g _ (by decide) (by decide)⟩
  · rw [u₃.mem]
    refine ht.m.st hp (e := 8 * I) (n := 8) (by omega_using [hI])
      (by rw [m₂, u₁.mem]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)) fun i hi => ?_
    by_cases e : i = I
    · right
      rw [ifp (by omega_using [e]), e, m₂, Mem.readW_writeW_self64, hv]
    · refine .inl ⟨by omega_using [e], ?_⟩
      by_cases e' : i < I
      · rw [ifp e', ifp (by omega_using [e'])]
      · rw [ifn e', ifn (by omega_using [e', e])]
  · rw [u₃.gpr, g₂, u₁.other _ (by decide), ht.r9]
    exact (Offset.add_add _ _ 8)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact g r hr.1 hr.2

/-- `n` bytes from `out + s` at `out + d`, and what it leaves. -/
structure CP (σ s₀ : State) (d a n : Nat) (s : State) : Prop where
  keep : Keep [.rax, .rdx] s₀ s
  frame : Frame [⟨oB σ d, n⟩] s₀.mem s.mem
  new : ∀ x < n, s.mem (oB σ (d + x)) = s₀.mem (oB σ (a + x))

theorem CP.old {s₀ s : State} {d a n x : Nat} (h : CP σ s₀ d a n s) (hx : x < 5440) (hd : d + n ≤ 5440) (h' : x < d ∨ d + n ≤ x) :
    s.mem (oB σ x) = s₀.mem (oB σ x) :=
  byte_frame h.frame (Offset.disjoint _ (by omega_using [h']) (by omega_using [hx]) (by omega_using [hd]))

theorem copy_ok (hp : ahead4K.pre σ) {d a n : Nat} (h0 : 0 < n) (hd : d + 32 * n ≤ 5440) (ha : a + 32 * n ≤ 5440) (h' : d + 32 * n ≤ a ∨ a + 32 * n ≤ d)
    {s : State} (hr : s.rd = σ.rd) (hw : s.wr = σ.wr) (h8 : s.gpr .r8 = σ.gpr .rdx) :
    WP isa (copy d a n) s (CP σ s d a (32 * n)) := by
  refine WP.mono (loopN_ok h0 (by omega_using [hd]) (by decide)
    (fun I t => Keep [.rax, .rdx] s t ∧ Frame [⟨oB σ d, 32 * n⟩] s.mem t.mem ∧ ∀ x < 32 * I, t.mem (oB σ (d + x)) = s.mem (oB σ (a + x)))
    (fun I t t' h hm hk _ => ⟨(h.1.trans hk).mono (by decide), by rw [hm]; exact h.2⟩) ⟨Keep.refl _ _, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    fun I hI t ⟨tk, tf, tn⟩ hdx => ?_) fun _ h => ⟨h.1, h.2.1, h.2.2⟩
  have hd' : ∀ x, t.gpr .rdx + BitVec.ofNat 64 x = oB σ (x + 32 * I) := fun x => by
    rw [hdx, h8, Offset.add_add, Nat.add_comm]
  have hin : ∀ x, x + 32 ≤ 5440 → InRegions σ.wr (oB σ x) 32 := fun x hx =>
    ⟨outR σ, by rw [hp.2.1]; simp, Offset.contains_base _ hx (by omega_using [hx])⟩
  refine wp_vld (a := oB σ (a + 32 * I)) (by rw [ea_at, hd'])
    (by rw [tk.2.1, tk.2.2, hr, hw]; exact (hin _ (by omega_using [ha, hI])).imp fun _ h => ⟨List.mem_append_right _ h.1, h.2⟩) fun s₁ u₁ => ?_
  refine wp_vst (a := oB σ (d + 32 * I)) (by rw [ea_at, u₁.gpr, hd']) (by rw [u₁.wr, tk.2.2, hw]; exact hin _ (by omega_using [hd, hI]))
    fun s₂ g₂ _ m₂ r₂ w₂ => wp_nil ?_
  have g : s₂.gpr = t.gpr := by rw [g₂, u₁.gpr]
  have f₂ : Frame [⟨oB σ (d + 32 * I), 32⟩] t.mem s₂.mem := by
    rw [m₂, u₁.mem]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  refine ⟨⟨⟨fun r hr => by rw [g, tk.gpr hr], r₂.trans (u₁.rd.trans tk.2.1), w₂.trans (u₁.wr.trans tk.2.2)⟩,
    tf.trans (f₂.sub fun r hr => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr]; exact Offset.sub _ (by omega_using []) (by omega_using [hI])⟩),
    fun x hx => ?_⟩, by rw [g], by rw [g]⟩
  by_cases e : x < 32 * I
  · rw [byte_frame f₂ (Offset.disjoint _ (by omega_using [e]) (by omega_using [hd, hI, e]) (by omega_using [hd, hI]))]
    exact tn x e
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
    have hq : q < 32 := by omega_using [hx]
    have b : ∀ (m : Mem) (y : Nat), m (oB σ (y + (32 * I + q))) = (m.readW (oB σ (y + 32 * I) + BitVec.ofNat 64 (8 * (q / 8))) 64).extractLsb' (8 * (q % 8)) 8 := fun m y => by
      rw [byte_readW _ _ (by omega_using []), Offset.add_add, Offset.add_add, show y + 32 * I + (8 * (q / 8) + q % 8) = y + (32 * I + q) by omega_using []]
    rw [b s₂.mem, m₂, readW_write256 _ _ _ (by omega_using [hq]), q4_ymm _ _ (by omega_using [hq]), u₁.val _ (by omega_using [hq]), ← b t.mem]
    exact byte_frame tf (Offset.disjoint _ (by omega_using [h', hx, hI, hq]) (by omega_using [ha, hI, hq]) (by omega_using [hd]))

/-- Where the outputs are before `join`: the byte `q` of block `i` of seed `r` in the state `k`, after permutation `t`. -/
theorem at_seed : (∀ i < 5, ch (i + 1) 1 = 1 ∧ cn (i + 1) 1 = i + 1) ∧ (∀ i < 3, ch (i + 1) 2 = 2 ∧ cn (i + 1) 2 = i + 1) ∧
    (∀ i < 2, ch (5 + i + 1) 1 = 2 ∧ cn (5 + i + 1) 1 = 3 + i + 1) ∧ (ch 1 3 = 3 ∧ cn 1 3 = 1) ∧
    (∀ i < 4, ch (3 + i + 1) 2 = 3 ∧ cn (3 + i + 1) 2 = 1 + i + 1) ∧ ∀ i < 5, ch (1 + i + 1) 3 = 4 ∧ cn (1 + i + 1) 3 = i + 1 := by decide

theorem join_ok (hp : ahead4K.pre σ) {s : State} (hr : s.rd = σ.rd) (hw : s.wr = σ.wr) (h8 : s.gpr .r8 = σ.gpr .rdx) (h : ∀ a < 3808, s.mem (oB σ a) = O σ a) :
    WP isa join s fun s' => (∀ r < 4, ∀ p < 680, s'.mem (oB σ (off r + p)) = sByte (B σ (r + 1)) p) ∧ Keep [.rax, .rdx] s s' ∧ Frame [outR σ] s.mem s'.mem := by
  refine WP.seq (WP.mono (copy_ok hp (by decide) (by decide) (by decide) (by decide) hr hw h8) fun s₁ c₁ => ?_)
  refine WP.seq (WP.mono (copy_ok hp (by decide) (by decide) (by decide) (by decide) (c₁.keep.2.1.trans hr) (c₁.keep.2.2.trans hw)
    ((c₁.keep.gpr (by decide)).trans h8)) fun s₂ c₂ => ?_)
  have k₂ := c₁.keep.trans c₂.keep
  refine WP.mono (copy_ok hp (by decide) (by decide) (by decide) (by decide) (k₂.2.1.trans hr) (k₂.2.2.trans hw)
    ((k₂.gpr (by decide)).trans h8)) fun s₃ c₃ => ⟨fun r hr p hp' => ?_, (k₂.trans c₃.keep).mono (by decide), ?_⟩
  · obtain ⟨e0, e1, e1', e2, e2', e3⟩ := at_seed
    have hq : p % 136 < 136 := Nat.mod_lt _ (by decide)
    rcases (by omega_using [hr] : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
    · rw [show off 0 + p = 952 + p from rfl, c₃.old (by omega_using [hp']) (by decide) (by omega_using [hp']), c₂.old (by omega_using [hp']) (by decide) (by omega_using [hp']),
        c₁.old (by omega_using [hp']) (by decide) (by omega_using [hp']), h _ (by omega_using [hp']),
        O_seed (t := p / 136) (by omega_using [hp']) (by decide) hq (by omega_using []) (e0 _ (by omega_using [hp'])), Nat.div_add_mod]
    · rw [show off 1 + p = p from Nat.zero_add _, c₃.old (by omega_using [hp']) (by decide) (by omega_using [hp'])]
      by_cases e : p < 408
      · have := c₁.new p (by omega_using [e])
        rw [Nat.zero_add] at this
        rw [c₂.old (by omega_using [hp']) (by decide) (by omega_using [e]), this, h _ (by omega_using [e]),
          O_seed (t := p / 136) (by omega_using [e]) (by decide) hq (by omega_using []) (e1 _ (by omega_using [e])), Nat.div_add_mod]
      · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
        rw [c₂.new x (by omega_using [hp']), c₁.old (by omega_using [hp']) (by decide) (by omega_using []), h _ (by omega_using [hp']),
          O_seed (t := 5 + x / 136) (q := x % 136) (by omega_using [hp']) (by decide) (Nat.mod_lt _ (by decide)) (by omega_using []) (e1' _ (by omega_using [hp']))]
        exact congrArg _ (by omega_using [])
    · by_cases e : p < 136
      · rw [show off 2 + p = 2152 + (24 + p) by rw [← Nat.add_assoc]; rfl, c₃.new _ (by omega_using [e]), c₂.old (by omega_using [e]) (by decide) (by omega_using []),
          c₁.old (by omega_using [e]) (by decide) (by omega_using []), h _ (by omega_using [e]),
          O_seed (t := 0) (q := p) (by decide) (by decide) e (by omega_using []) e2, Nat.mul_zero, Nat.zero_add]
      · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
        rw [show off 2 + (136 + x) = 2312 + x by rw [← Nat.add_assoc]; rfl, c₃.old (by omega_using [hp']) (by decide) (by omega_using []),
          c₂.old (by omega_using [hp']) (by decide) (by omega_using []), c₁.old (by omega_using [hp']) (by decide) (by omega_using []), h _ (by omega_using [hp']),
          O_seed (t := 3 + x / 136) (q := x % 136) (by omega_using [hp']) (by decide) (Nat.mod_lt _ (by decide)) (by omega_using []) (e2' _ (by omega_using [hp']))]
        exact congrArg _ (by omega_using [])
    · rw [show off 3 + p = 2992 + p from rfl, c₃.old (by omega_using [hp']) (by decide) (by omega_using []), c₂.old (by omega_using [hp']) (by decide) (by omega_using []),
        c₁.old (by omega_using [hp']) (by decide) (by omega_using []), h _ (by omega_using [hp']),
        O_seed (t := 1 + p / 136) (by omega_using [hp']) (by decide) hq (by omega_using []) (e3 _ (by omega_using [hp'])), Nat.div_add_mod]
  · refine (c₁.frame.sub ?_).trans ((c₂.frame.sub ?_).trans (c₃.frame.sub ?_)) <;>
      exact fun r hr => ⟨outR σ, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (by decide)⟩

/-! ## The function -/

theorem setup_ok (hp : ahead4K.pre σ) : WP isa (.block (args ++ rcTable .rdi 50 ++ ([Impl.Sha3.X86_64.X4.vb .vpxor .xmm0 .xmm0 .xmm0] : List Instr))) σ
    fun s => Sd σ (fun k i => s.mem.readW (at' σ (32 * i + 8 * k)) 64) (fun i => s.mem.readW (sB σ (8 * i)) 64) s ∧ ∀ k < 4, q4 s .xmm0 k = 0 := by
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (WP.keep [.r10, .r11, .r9, .r8, .rdi, .rsi, .rcx] (Q := fun s => s.mem = σ.mem ∧ s.gpr .r10 = σ.gpr .rdi ∧ s.gpr .r11 = σ.gpr .rsi ∧
      s.gpr .r8 = σ.gpr .rdx ∧ s.gpr .rdi = σ.gpr .r8 ∧ s.gpr .rsi = at' σ 800 ∧ s.gpr .rcx = at' σ 2368 ∧ s.gpr .r9 = σ.gpr .rcx)
    (by unfold args; xrun; exact ⟨rfl, rfl⟩) (writesOnly_of (by rfl)))
    fun s ⟨⟨hm, h10, h11, h8, hdi, hsi, hcx, h9⟩, hk⟩ => ?_
  refine WP.mono (Ahead.rc_ok hp ⟨⟨hk.mono (by decide), by rw [hm]; exact Frame.refl _ _, hdi, hsi, hcx, h9⟩, h10, h11, h8, fun _ _ _ _ h => h.elim⟩)
    fun s₁ h₁ => wp_vxor fun s₂ u₂ => wp_nil ⟨⟨⟨⟨?_, by rw [u₂.gpr, h₁.e.rdi], by rw [u₂.gpr, h₁.e.rsi], by rw [u₂.gpr, h₁.e.rcx], by rw [u₂.gpr, h₁.e.r9]⟩,
      ⟨?_, fun r hr k hk => ?_, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ h => h.elim⟩⟩, by rw [u₂.gpr, h₁.r10], by rw [u₂.gpr, h₁.r11], by rw [u₂.gpr, h₁.r8]⟩,
      fun k hk => by rw [u₂.val k hk]; exact BitVec.xor_self⟩
  · exact (h₁.e.keep.trans (rs' := []) ⟨fun _ _ => by rw [u₂.gpr], u₂.rd, u₂.wr⟩).mono (by simp)
  · rw [u₂.mem]
    exact h₁.e.frame.sub fun r hr => ⟨r, by simp at hr ⊢; exact hr.elim .inl fun h => .inr (.inr h), fun _ h => h⟩
  · rw [u₂.mem, show 1600 + (32 * r + 8 * k) = 32 * (50 + r) + 8 * k by omega_using [], h₁.row (50 + r) (by omega_using [hr]) k hk (Nat.le_add_right _ _),
      Ahead.V, ifn (by omega_using []), Nat.add_sub_cancel_left]

/-- The rows of zeros. -/
theorem zero_ok (hp : ahead4K.pre σ) {s : State} (h : Sd σ F P s) (h0 : ∀ k < 4, q4 s .xmm0 k = 0) :
    WP isa (loopN 25 32 .rdi [Impl.Sha3.X86_64.X4.st .rdx 0 .xmm0]) s fun s' => Sd σ (fun _ _ => 0) P s' ∧ ∀ k < 4, q4 s' .xmm0 k = 0 := by
  refine WP.mono (loopN_ok (by decide) (by decide) (by decide) (fun I t => Sd σ (fun k i => if i < I then 0 else F k i) P t ∧ ∀ k < 4, q4 t .xmm0 k = 0)
    (fun _ t t' h hm hk q => ⟨h.1.regs hm hk, fun k hk => by rw [q, h.2 k hk]⟩) ⟨h.gpr (h.1.mono (fun _ _ _ _ => (ifn (Nat.not_lt_zero _) _ _).symm) (fun _ _ => rfl) fun _ _ h => h) rfl, h0⟩ fun I hI t ht hdx => ?_)
    fun _ h => ⟨h.1.gpr (h.1.1.mono (fun _ _ _ hi => ifp hi _ _) (fun _ _ => rfl) fun _ _ h => h) rfl, h.2⟩
  refine row_ok (F' := fun k i => if i < I + 1 then 0 else F k i) hp ht.1.1 hI (by rw [hdx, h.1.e.rdi]; exact BitVec.add_zero _) (fun k hk i _ => ?_)
    fun s' h' g q => wp_nil ⟨⟨ht.1.gpr h' g, fun k hk => by rw [q, ht.2 k hk]⟩, by rw [g], by rw [g]⟩
  by_cases e : i = I
  · rw [ifp e, ifp (by omega_using [e]), ht.2 k hk]
  · rw [ifn e]
    by_cases e' : i < I
    · rw [ifp e', ifp (by omega_using [e'])]
    · rw [ifn e', ifn (by omega_using [e', e])]

theorem masksAhead4_ok (fast : Bool) (hp : ahead4K.pre σ) : WP isa (masksAhead4 fast) σ fun s' =>
    ahead4K.post σ s' ∧ Keep vol σ s' ∧ Frame [outR σ, stR σ, scrR σ] σ.mem s'.mem := by
  refine WP.seq (WP.mono (setup_ok hp) fun s₀ ⟨h₀, z₀⟩ => WP.seq (WP.mono (zero_ok hp h₀ z₀) fun s₁ ⟨h₁, z₁⟩ => WP.seq ?_))
  rw [WP.block_append_iff]
  refine WP.mono (seeds_ok hp h₁ z₁) fun s₂ h₂ => wp_mov32i fun s₃ u₃ => wp_nil ?_
  have h₃ := h₂.1.regs u₃.mem (rs := [.r10]) ⟨fun g hg => u₃.other g (by simpa using hg), u₃.rd, u₃.wr⟩ (by decide)
  refine WP.seq (wp_countdown (N := 7) (cnt := .r10) (by decide) (by decide) (IB σ) (fun n hn s h h10 => block_ok hp hn h h10) (fun s h => ?_)
    (s := s₃) ⟨h₃.mono (fun k hk i hi => ?_) (fun i _ => rfl) fun a _ h => absurd h (Nat.not_lt_zero _), ?_, ?_⟩ u₃.gpr)
  · refine WP.seq (WP.mono (result_ok hp h.1 (S := W σ 7 0) fun i _ => rfl) fun s₄ h₄ => WP.seq (wp_subi fun s₅ u₅ _ => wp_nil ?_))
    have k₅ : Keep vol σ s₅ := ((h.1.e.keep.trans h₄.keep).trans (rs' := [.r8]) ⟨fun g hg => u₅.other g (by simpa using hg), u₅.rd, u₅.wr⟩).mono (by decide)
    refine WP.seq (WP.mono (join_ok hp k₅.2.1 k₅.2.2 ?_ fun a ha => ?_) fun s₆ ⟨j₆, k₆, f₆⟩ => WP.mono (vz_ok s₆) fun s' ⟨hm, hk⟩ =>
      ⟨⟨fun k hk' p hp' => ?_, ?_⟩, ((k₅.trans k₆).trans hk).mono (by decide), ?_⟩)
    · rw [u₅.gpr, h₄.keep.gpr (by decide), h.2.1]; exact BitVec.add_sub_cancel _ _
    · rw [u₅.mem]; exact h₄.m.out a ha (Nat.mod_lt _ (by decide))
    · rw [hm]; exact j₆ k hk' p hp'
    · rw [hm, absorb_eq, VG.Proof.Sha3.bytesAt_length]
      refine Vector.ext fun i hi => ?_
      rw [stateAt, Vector.getElem_ofFn, word_frame f₆ (by
        have := (out_st hp (a := 0) (n := 5440) (b := 8 * i) (m := 8) (by decide) (by omega_using [hi])).symm
        rwa [oB, BitVec.add_zero] at this), u₅.mem, h₄.m.park i hi, ifp hi, getElem!_eq _ hi]
      rfl
    · rw [hm]
      refine h₄.m.frame.trans ?_
      rw [← u₅.mem]
      exact f₆.sub fun r hr => ⟨r, by simp at hr ⊢; exact .inl hr, fun _ h => h⟩
  · by_cases h0 : k = 0
    · rw [T, ifp h0, lns, h0, W, ifp rfl]; exact (zero_get hi).symm
    · rw [T, ifn h0, lns, W, ifn h0]
      rcases (by omega_using [hk, h0] : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;> rfl
  · rw [u₃.other _ (by decide), h₂.2.2.2]; exact (BitVec.add_zero _).symm
  · rw [u₃.other _ (by decide), h₂.2.2.1]; exact (BitVec.add_zero _).symm

theorem correct (fast : Bool) (σ : State) (hp : ahead4K.pre σ) :
    ∃ t s', Exec isa (masksAhead4 fast) σ t s' ∧ abiPreserved σ s' ∧ ahead4K.post σ s' := by
  obtain ⟨t, s', he, h, hk, hf⟩ := masksAhead4_ok fast hp
  exact ⟨t, s', he, abiPreserved_of_exec (by cases fast <;> lit_decide) he
    (gprPreserved_of hk (by decide) hf fun r hr => (hp.2.2.2.1 r (by simpa using hr)).2.2), h⟩

theorem ct (fast : Bool) : ConstantTime isa ahead4K.pre ahead4K.pub (masksAhead4 fast) := by
  have ha : ∀ s₁ s₂, ahead4K.pre s₁ → ahead4K.pre s₂ → ahead4K.pub s₁ s₂ → X86_64.Taint.Agree (X86_64.Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8]) s₁ s₂ :=
    fun s₁ s₂ _ _ hq => X86_64.Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      exacts [hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1]
  cases fast
  · exact VG.Taint.constantTime (A := X86_64.taint) _ ha (by taint_decide)
  · exact VG.Taint.constantTime (A := X86_64.taint) _ ha (by taint_decide)

/-- A state satisfying the precondition. -/
def ahead4Sat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x4000 | .rcx => 0x8000 | .r8 => 0x9000 | .rsp => 0x20000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 72⟩, ⟨0x2000, 952⟩]
  wr := [⟨0x4000, 5440⟩, ⟨0x8000, 200⟩, ⟨0x9000, 2368⟩]

theorem verified (fast : Bool) : Verified X86_64.target (masksAhead4 fast) ahead4K := by
  refine ⟨correct fast, ct fast, ahead4Sat, rfl, rfl, by decide, fun r hr => ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals exact ⟨Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide)⟩
  all_goals exact Region.disjoint_of_sep (by decide)

end VG.Proof.MlDsa.X86_64.Sample.Ahead4
