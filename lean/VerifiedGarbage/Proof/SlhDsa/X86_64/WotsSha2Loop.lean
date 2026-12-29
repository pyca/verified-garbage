module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2Words
public import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsMain
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem

-- separate module: the steps of a group of chains, which are most of the proof of a group.

/-!
# SLH-DSA (SHA2) on x86-64: the 16 steps of a group of chains

`SInv` is what holds after `t` steps: lane `j` holds the value that chain
`i + j / 4` of key pair `kp + j mod 4` has after `t - 1` applications of `F`,
and, once the steps have passed the chain's digit, the value at the digit.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsSha2

open VG VG.X86_64 VG.X86_64.Steps
open VG.Spec.SlhDsa (WOTS_PRF WOTS_HASH sha2_128s)
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Impl.SlhDsa.X86_64.WotsSha2
open VG.Impl.Sha3.X86_64 (at_)
open VG.Spec.Sha256 (Word)
open VG.Proof.SlhDsa.X86_64.Wots4 (Entry Base Sz cv zf_eq sext_ofNat wch eval_ne pk_length a16_length chainAt_zero chainAt_succ)

variable {V : Vec} {stk : Nat} {σ : State} {S sig : Addr} {kp idx : Nat} {pkSeed a16 skSeed : List Byte}

/-! ## Rows, and the scalar code that writes them -/

theorem at_lt (H : Ok V) {r j : Nat} (hr : r < 24) (hj : j < 4 * V.G) : V.at r j + 4 ≤ V.sz := by
  have hb := rowsLen H
  have := Nat.mul_le_mul_left V.rb (show r ≤ 23 from Nat.le_of_lt_succ hr)
  unfold Vec.at; omega_using [this, hb, hj]

theorem rows_le (H : Ok V) : V.sz ≤ 1536 := by have := rowsLen H; omega_using [this]

theorem at_sep (H : Ok V) {r j r' j' : Nat} (hj : j < 4 * V.G) (hj' : j' < 4 * V.G) (h : ¬ (r' = r ∧ j' = j)) :
    V.at r j + 4 ≤ V.at r' j' ∨ V.at r' j' + 4 ≤ V.at r j := by
  have hb := rowsLen H
  unfold Vec.at
  rcases Nat.lt_trichotomy r r' with c | c | c
  · have := Nat.mul_le_mul_left V.rb (show r + 1 ≤ r' from c)
    rw [Nat.mul_add] at this; omega_using [this, hb, hj]
  · subst c; omega_using [h]
  · have := Nat.mul_le_mul_left V.rb (show r' + 1 ≤ r from c)
    rw [Nat.mul_add] at this; omega_using [this, hb, hj']

/-- `s'` is `s` with lane `j` of row `r` set to `v`. -/
structure RowSet (V : Vec) (s s' : State) (r j : Nat) (v : Word) : Prop extends Same V s s' where
  rows : ∀ r' < 24, ∀ j' < 4 * V.G, rowW V (s.gpr .r8) s'.mem r' j' =
    if r' = r ∧ j' = j then v else rowW V (s.gpr .r8) s.mem r' j'

/-- `mov dword [m], q`, for `m` the address of a word of a row. -/
theorem wp_rowSetAt (H : Ok V) {δ : Nat} {s : State} (h : Rdy V δ s) {r j : Nat} (hr : r < 24) (hj : j < 4 * V.G) {q : Reg}
    {o : MemOp} (ho : s.ea o = s.gpr .r8 + BitVec.ofNat 64 (V.at r j)) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', RowSet V s s' r j ((s.gpr q).setWidth 32) → WP isa (.block is) s' Q) :
    WP isa (.block (.store32 o q :: is)) s Q := by
  have hl := at_lt H hr hj
  have hm := rows_le H
  refine wp_store32 ho (h.row H (by unfold Vec.at at hl; exact hl)) fun s' u => k s' ⟨⟨u.gpr, u.rd, u.wr, u.syms, ?_⟩, ?_⟩
  · rw [u.mem]
    exact (frame_store (n := 4) _ rfl).sub fun q hq => by
      rw [List.mem_singleton.mp hq]; exact ⟨_, List.mem_singleton_self _, Offset.sub_base _ hl⟩
  · intro r' hr' j' hj'
    have hl' := at_lt H hr' hj'
    unfold rowW
    rw [u.mem]
    by_cases c : r' = r ∧ j' = j
    · rw [ite_eq_left c, c.1, c.2]; exact Mem.readW_writeW_self32 _ _ _
    · rw [ite_eq_right c]
      exact Mem.readW_writeW_sep (Offset.sep _ (Or.symm (at_sep H hj hj' c)) (by omega_using [hl', hm]) (by omega_using [hl, hm])) (by decide)

/-- `mov dword [r8 + at r j], q`. -/
theorem wp_rowSet (H : Ok V) {δ : Nat} {s : State} (h : Rdy V δ s) {r j : Nat} (hr : r < 24) (hj : j < 4 * V.G) {q : Reg}
    {is : List Instr} {Q : State → Prop}
    (k : ∀ s', RowSet V s s' r j ((s.gpr q).setWidth 32) → WP isa (.block is) s' Q) :
    WP isa (.block (.store32 (at_ .r8 (V.at r j)) q :: is)) s Q := wp_rowSetAt H h hr hj (at_off ..) k

/-! ## `Base` through changes of the rows -/

variable {hE : Entry sha2_128s stk σ S sig kp idx pkSeed a16 skSeed}

/-- The rows are in `thash4`'s working space. -/
theorem rows_scr (H : Ok V) {δ : Nat} {s : State} (h : Rdy V δ s) (hb : s.gpr .rbx = S) {m : Mem}
    (e : Frame [⟨s.gpr .r8, V.sz⟩] s.mem m) : Frame [⟨S, 1600⟩] s.mem m := by
  have hm := rows_le H
  refine e.sub fun q hq => ⟨_, List.mem_singleton_self _, ?_⟩
  rw [List.mem_singleton.mp hq, h.r8, hb]
  exact Offset.sub_base _ (by have := h.hδ; omega_using [this, hm])

theorem base_scr {s s' : State} (hb : Base hE s) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr)
    (hg : ∀ r, r ∈ [Reg.rsp, .rbp, .rbx, .r12, .r15] → s'.gpr r = s.gpr r) (hf : Frame [⟨S, 1600⟩] s.mem s'.mem) : Base hE s' :=
  hb.ofFrame hrd hwr hg hf (fun r hr => ⟨⟨S, 1600⟩, by simp [wch], by rw [List.mem_singleton.mp hr]; exact fun _ h => h⟩) fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact (Offset.disjoint_base S (d := 2400) (n := 56) (k := 1600) (by decide) (by decide))

theorem base_tmp {r : Reg} (h : r ∈ [Reg.rsp, .rbp, .rbx, .r12, .r15]) : r ∉ tmp := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem SameX.base (H : Ok V) {δ : Nat} {s s' : State} (h : Rdy V δ s) (hb : Base hE s) (e : SameX V s s') : Base hE s' :=
  base_scr hb e.rd e.wr (fun r hr => e.gpr r (base_tmp hr)) (rows_scr H h hb.rbx e.frame)

theorem Same.base (H : Ok V) {δ : Nat} {s s' : State} (h : Rdy V δ s) (hb : Base hE s) (e : Same V s s') : Base hE s' :=
  base_scr hb e.rd e.wr (fun r _ => by rw [e.gpr]) (rows_scr H h hb.rbx e.frame)

/-! ## The steps -/

/-- Lane `j`'s doublewords of the rows. -/
abbrev col (V : Vec) (b : Addr) (m : Mem) (j : Nat) : Nat → Word := fun r => rowW V b m r j

/-- The shared words, and the hash value after `PK.seed`'s block. -/
def envOf (V : Vec) (u : State) : Env :=
  ⟨fun k => rowW V (u.gpr .r8) u.mem 23 k, fun k => u.mem.readW (u.gpr .rbx + BitVec.ofNat 64 (1600 + 4 * k)) 32⟩

/-- After `t` steps of the chains `i` to `i + G − 1`, from the memory `m₀`. -/
structure SInv (V : Vec) (hE : Entry sha2_128s stk σ S sig kp idx pkSeed a16 skSeed) (δ i : Nat) (m₀ : Mem) (t : Nat) (u : State) :
    Prop where
  base : Base hE u
  rdy : Rdy V δ u
  r13 : u.gpr .r13 = BitVec.ofNat 64 i
  r14 : u.gpr .r14 = BitVec.ofNat 64 t
  sh : Shared (envOf V u) a16 (if t = 0 then WOTS_PRF else WOTS_HASH) (t - 1)
  ust : (envOf V u).sh uStep = BitVec.ofNat 32 t
  uon : (envOf V u).sh uOnes = 0xffffffff
  kps : ∀ j < 4 * V.G, rowW V (u.gpr .r8) u.mem 20 j = BitVec.ofNat 32 (kp + j % 4) <<< 16
  chs : ∀ j < 4 * V.G, rowW V (u.gpr .r8) u.mem 21 j = BitVec.ofNat 32 (i + j / 4) <<< 16
  digs : ∀ j < 4 * V.G, i + j / 4 < 35 → rowW V (u.gpr .r8) u.mem 22 j = BitVec.ofNat 32 (digitAt σ.mem S (i + j / 4))
  vals : ∀ j < 4 * V.G, vb (col V (u.gpr .r8) u.mem j) 0 =
    if t = 0 then skSeed else cv sha2_128s skSeed pkSeed a16 kp (j % 4) (i + j / 4) (t - 1)
  caps : ∀ j < 4 * V.G, i + j / 4 < 35 → digitAt σ.mem S (i + j / 4) < t →
    vb (col V (u.gpr .r8) u.mem j) 16 = cv sha2_128s skSeed pkSeed a16 kp (j % 4) (i + j / 4) (digitAt σ.mem S (i + j / 4))
  frame : Frame [⟨S, 1600⟩] m₀ u.mem

theorem sz : Sz sha2_128s := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have e : famOf sha2_128s = sha2Fam := famOf_sha2 rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [e]
  · exact Proof.SlhDsa.sha2Th_ok rfl rfl (by decide)
  all_goals exact ⟨by decide, by decide⟩

/-- The value after `t` steps, from the one after `t − 1`. -/
theorem cv_step (hE : Entry sha2_128s stk σ S sig kp idx pkSeed a16 skSeed) {k c t : Nat} (hk : k < 4) :
    cv sha2_128s skSeed pkSeed a16 kp k c t =
      sha2Th pkSeed (pkSeed ++ fld a16 (if t = 0 then WOTS_PRF else WOTS_HASH) (kp + k) c (t - 1) ++
        (if t = 0 then skSeed else cv sha2_128s skSeed pkSeed a16 kp k c (t - 1))) 16 := by
  have h16 := a16_length hE.env
  have hpk := pk_length hE.env
  have hkp := hE.kp_lt sz
  cases t with
  | zero => exact chainAt_zero sz h16 hpk (by omega_using [hkp, hk]) c
  | succ t => exact chainAt_succ sz h16 hpk (kp + k) c t

theorem mask_tab : ∀ d < 16, ∀ t < 16, (((BitVec.ofNat 32 d ^^^ BitVec.ofNat 32 t) + 0xffffffff).sshiftRight 31 : Word) =
    if d = t then 0xffffffff else 0 := by decide

theorem sel_ones (c v : Word) : c ^^^ ((v ^^^ c) &&& 0xffffffff) = v := by
  rw [show (0xffffffff : Word) = BitVec.allOnes 32 from rfl, BitVec.and_allOnes, BitVec.xor_comm v c, ← BitVec.xor_assoc,
    BitVec.xor_self, BitVec.zero_xor]

theorem sel_zero (c v : Word) : c ^^^ ((v ^^^ c) &&& 0) = c := by
  rw [show (v ^^^ c) &&& 0 = 0 from BitVec.and_zero]; exact BitVec.xor_zero

theorem andTop (a b : Byte) : ((a ++ b ++ (0 : Byte) ++ (0 : Byte) : Word) &&& 0xff000000) = a ++ (0 : Byte) ++ (0 : Byte) ++ (0 : Byte) := by
  have h0 : ∀ i, (0 : Byte).getLsbD i = false := fun i => BitVec.getLsbD_zero
  have ht : ∀ i < 32, (0xff000000 : Word).getLsbD i = decide (24 ≤ i) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, ht i hi]
  simp only [BitVec.getLsbD_append, h0]
  by_cases h1 : 24 ≤ i
  · simp [h1, show ¬ i < 8 by omega_using [h1], show ¬ i - 8 < 8 by omega_using [h1], show ¬ i - 8 - 8 < 8 by omega_using [h1]]
  · by_cases h2 : i - 8 - 8 < 8
    · simp [h1, h2]
    · omega_using [h1, h2]

theorem vb_congr {m m' : Nat → Word} {r r' : Nat} (h : ∀ k < 4, m (r + k) = m' (r' + k)) : vb m r = vb m' r' := by
  unfold vb
  rw [List.flatMap_def, List.flatMap_def]
  exact congrArg _ (List.map_congr_left fun k hk => by rw [h k (List.mem_range.mp hk)])

/-- The state as the vector code sees it. -/
theorem st_of {δ : Nat} {u : State} (h : Rdy V δ u) :
    St V (envOf V u) δ u fun j => ⟨fun r => u.zdword r j, fun r => rowW V (u.gpr .r8) u.mem r j⟩ :=
  ⟨h, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The scalar end of a step. -/
theorem next_ok (H : Ok V) {δ t : Nat} {u : State} (h : Rdy V δ u) (hr : u.gpr .r14 = BitVec.ofNat 64 t) (ht : t < 16) :
    WP isa (.block V.next) u fun u' => (∀ g, g ≠ .rax → g ≠ .r14 → u'.gpr g = u.gpr g) ∧ u'.gpr .r14 = BitVec.ofNat 64 (t + 1) ∧
      u'.rd = u.rd ∧ u'.wr = u.wr ∧ u'.syms = u.syms ∧ Frame [⟨u.gpr .r8, V.sz⟩] u.mem u'.mem ∧
      (∀ r < 24, ∀ j < 4 * V.G, rowW V (u.gpr .r8) u'.mem r j =
        if r = 23 ∧ j = uStep then BitVec.ofNat 32 (t + 1) else if r = 23 ∧ j = uHash then BitVec.ofNat 32 t <<< 16 else
          if r = 23 ∧ j = uW2 then rowW V (u.gpr .r8) u.mem 23 uW2 &&& 0xff000000 else rowW V (u.gpr .r8) u.mem r j) ∧
      u'.zf = some (decide (t + 1 = 16)) := by
  have hG : 8 ≤ 4 * V.G := by have := rowsLen H; omega_using [this]
  have hw : ∀ k < 8, k < 4 * V.G := fun k hk => Nat.lt_of_lt_of_le hk hG
  unfold Vec.next
  refine WP.cons (s' := u.setReg .rax ((rowW V (u.gpr .r8) u.mem 23 uW2).setWidth 64)) ?_ ?_
  · have hin : InRegions (u.rd ++ u.wr) (u.ea (V.shared uW2)) 4 := by
      rw [show u.ea (V.shared uW2) = u.gpr .r8 + BitVec.ofNat 64 (V.at 23 uW2) from at_off ..]
      exact inRegions_rw (h.row H (at_lt H (by decide) (hw _ (by decide))))
    simp only [exec, readSrc32, State.load32]
    rw [ite_eq_left hin, show u.ea (V.shared uW2) = u.gpr .r8 + BitVec.ofNat 64 (V.at 23 uW2) from at_off ..]; rfl
  have w₁ := Upd.setReg u .rax ((rowW V (u.gpr .r8) u.mem 23 uW2).setWidth 64)
  generalize u.setReg .rax ((rowW V (u.gpr .r8) u.mem 23 uW2).setWidth 64) = u₁ at w₁ ⊢
  refine WP.cons rfl ?_
  have w₂ := Upd.flags u₁ .rax ((u₁.gpr .rax).setWidth 32 &&& 0xff000000#32) false false (((u₁.gpr .rax).setWidth 32 &&& 0xff000000#32).setWidth 64)
  generalize hu₂ : (arithFlags u₁ ((u₁.gpr .rax).setWidth 32 &&& 0xff000000#32) false false).setReg .rax
    (((u₁.gpr .rax).setWidth 32 &&& 0xff000000#32).setWidth 64) = u₂ at w₂
  refine (show WP isa _ u₂ _ → _ from fun x => by rw [← hu₂] at x; exact x) ?_
  have g₂ : ∀ g, g ≠ .rax → u₂.gpr g = u.gpr g := fun g hg => by rw [w₂.other g hg, w₁.other g hg]
  have r₂ : Rdy V δ u₂ := ⟨h.hδ, by rw [g₂ _ (by decide), g₂ _ (by decide)]; exact h.r8,
    by rw [g₂ _ (by decide), w₂.syms, w₁.syms]; exact h.r9, by rw [g₂ _ (by decide), w₂.wr, w₁.wr]; exact h.scr⟩
  refine wp_rowSet H r₂ (r := 23) (j := uW2) (by decide) (hw _ (by decide)) fun u₃ e₃ => ?_
  refine wp_mov fun u₄ w₄ => wp_shl (by decide) (by decide) fun u₅ w₅ => ?_
  have g₅ : ∀ g, g ≠ .rax → u₅.gpr g = u.gpr g := fun g hg => by rw [w₅.other g hg, w₄.other g hg, e₃.gpr, g₂ g hg]
  have r₅ : Rdy V δ u₅ := ⟨h.hδ, by rw [g₅ _ (by decide), g₅ _ (by decide)]; exact h.r8,
    by rw [g₅ _ (by decide), w₅.syms, w₄.syms, e₃.syms, w₂.syms, w₁.syms]; exact h.r9,
    by rw [g₅ _ (by decide), w₅.wr, w₄.wr, e₃.wr, w₂.wr, w₁.wr]; exact h.scr⟩
  refine wp_rowSet H r₅ (r := 23) (j := uHash) (by decide) (hw _ (by decide)) fun u₆ e₆ => ?_
  refine wp_addi fun u₇ w₇ => ?_
  have g₇ : ∀ g, g ≠ .rax → g ≠ .r14 → u₇.gpr g = u.gpr g := fun g hg hg' => by rw [w₇.other g hg', e₆.gpr, g₅ g hg]
  have r₇ : Rdy V δ u₇ := ⟨h.hδ, by rw [g₇ _ (by decide) (by decide), g₇ _ (by decide) (by decide)]; exact h.r8,
    by rw [g₇ _ (by decide) (by decide), w₇.syms, e₆.syms, w₅.syms, w₄.syms, e₃.syms, w₂.syms, w₁.syms]; exact h.r9,
    by rw [g₇ _ (by decide) (by decide), w₇.wr, e₆.wr, w₅.wr, w₄.wr, e₃.wr, w₂.wr, w₁.wr]; exact h.scr⟩
  have h14 : u₇.gpr .r14 = BitVec.ofNat 64 (t + 1) := by
    rw [w₇.gpr, e₆.gpr, g₅ _ (by decide), hr, show BitVec.signExtend 64 (1 : BitVec 32) = BitVec.ofNat 64 1 from by decide,
      ← BitVec.ofNat_add]
  refine wp_rowSet H r₇ (r := 23) (j := uStep) (by decide) (hw _ (by decide)) fun u₈ e₈ => ?_
  refine wp_cmpi fun u₉ g₉ m₉ rd₉ wr₉ sy₉ zf₉ => WP.block_nil ?_
  have b₂ : u₂.gpr .r8 = u.gpr .r8 := g₂ _ (by decide)
  have b₅ : u₅.gpr .r8 = u.gpr .r8 := g₅ _ (by decide)
  have b₇ : u₇.gpr .r8 = u.gpr .r8 := g₇ _ (by decide) (by decide)
  have f₃ := e₃.frame; have f₆ := e₆.frame; have f₈ := e₈.frame
  rw [b₂] at f₃; rw [b₅] at f₆; rw [b₇] at f₈
  rw [w₂.mem, w₁.mem] at f₃; rw [w₅.mem, w₄.mem] at f₆; rw [w₇.mem] at f₈
  refine ⟨fun g hg hg' => by rw [g₉, e₈.gpr, g₇ g hg hg'], by rw [g₉, e₈.gpr, h14],
    by rw [rd₉, e₈.rd, w₇.rd, e₆.rd, w₅.rd, w₄.rd, e₃.rd, w₂.rd, w₁.rd], by rw [wr₉, e₈.wr, w₇.wr, e₆.wr, w₅.wr, w₄.wr, e₃.wr, w₂.wr, w₁.wr],
    by rw [sy₉, e₈.syms, w₇.syms, e₆.syms, w₅.syms, w₄.syms, e₃.syms, w₂.syms, w₁.syms],
    by rw [m₉]; exact (f₃.trans f₆).trans f₈, fun r hrr j hj => ?_, ?_⟩
  · have x₈ := e₈.rows r hrr j hj
    have x₆ := e₆.rows r hrr j hj
    have x₃ := e₃.rows r hrr j hj
    rw [b₇, w₇.mem, h14] at x₈
    rw [b₅, w₅.mem, w₄.mem, w₅.gpr, w₄.gpr, e₃.gpr, g₂ _ (by decide), hr] at x₆
    rw [b₂, w₂.mem, w₁.mem, w₂.gpr, w₁.gpr] at x₃
    have a₁ : (BitVec.ofNat 64 (t + 1)).setWidth 32 = BitVec.ofNat 32 (t + 1) := BitVec.setWidth_ofNat_of_le (by decide) _
    have a₂ : (BitVec.ofNat 64 t <<< 16).setWidth 32 = BitVec.ofNat 32 t <<< 16 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega_using [ht]
    have a₃ : (((((rowW V (u.gpr .r8) u.mem 23 uW2).setWidth 64).setWidth 32 &&& 0xff000000#32).setWidth 64).setWidth 32 : Word) =
        rowW V (u.gpr .r8) u.mem 23 uW2 &&& 0xff000000 := by
      rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq, BitVec.setWidth_setWidth_of_le _ (by decide),
        BitVec.setWidth_eq]
      rfl
    rw [m₉, x₈, x₆, x₃, a₁, a₂, a₃]
  · rw [zf₉, e₈.gpr, h14, show BitVec.signExtend 64 (16 : BitVec 32) = BitVec.ofNat 64 16 from by decide,
      zf_eq (by omega_using [ht]) (by decide)]

/-- Step `t` of the chains: `PRF` if `t` is 0, and else `F`. -/
theorem step_ok (H : Ok V) {δ i t : Nat} {m₀ : Mem} (hi : i < 35) (ht : t < 16) {u : State} (h : SInv V hE δ i m₀ t u) :
    WP isa V.step u fun u' => SInv V hE δ i m₀ (t + 1) u' ∧ u'.zf = some (decide (t + 1 = 16)) := by
  have hb := rowsLen H
  have hkp := hE.kp_lt sz
  have hG : 8 ≤ 4 * V.G := by omega_using [hb]
  -- The hash value after `PK.seed`'s block.
  have hmid : Spec.Sha256.stateAt u.mem (S + BitVec.ofNat 64 1600) =
      Proof.Sha256.md.compressList Spec.Sha256.H0 (pkSeed ++ Spec.SlhDsa.toByte 0 (64 - pkSeed.length)) 1 := (h.base.env sz).rc
  generalize hHV : Spec.Sha256.stateAt u.mem (S + BitVec.ofNat 64 1600) = HV at hmid
  have hm : ∀ k, (hk : k < 8) → (envOf V u).mid k = HV[k] := fun k hk => by
    subst hHV
    simp only [envOf, Spec.Sha256.stateAt, Vector.getElem_ofFn]
    rw [h.base.rbx, Offset.add_add]
  unfold Vec.step
  refine step_vec H (st_of h.rdy) hm fun u₁ E' L' e₁ a s₁ S' => ?_
  have b₁ := e₁.gpr
  have hr₁ : u₁.gpr .r14 = BitVec.ofNat 64 t := by rw [b₁ _ (by decide)]; exact h.r14
  refine WP.mono (next_ok H s₁.toRdy hr₁ ht) fun u₂ ⟨g₂, r14₂, rd₂, wr₂, sy₂, f₂, rows₂, zf₂⟩ => ⟨?_, zf₂⟩
  have hr8 : u₂.gpr .r8 = u₁.gpr .r8 := g₂ _ (by decide) (by decide)
  have hbx : u₁.gpr .rbx = S := by rw [b₁ _ (by decide)]; exact h.base.rbx
  -- The rows below the shared words.
  have low : ∀ r < 23, ∀ j < 4 * V.G, rowW V (u₂.gpr .r8) u₂.mem r j =
      (L' j).m r := fun r hr j hj => by
    rw [hr8, rows₂ r (by omega_using [hr]) j hj, ite_eq_right (fun c => absurd c.1 (Nat.ne_of_lt hr)),
      ite_eq_right (fun c => absurd c.1 (Nat.ne_of_lt hr)), ite_eq_right (fun c => absurd c.1 (Nat.ne_of_lt hr))]
    exact s₁.m r hr j hj
  have shr : ∀ k < 8, (envOf V u₂).sh k = if k = uStep then BitVec.ofNat 32 (t + 1) else if k = uHash then BitVec.ofNat 32 t <<< 16
      else if k = uW2 then (envOf V u).sh uW2 &&& 0xff000000 else (envOf V u).sh k := fun k hk => by
    show rowW V (u₂.gpr .r8) u₂.mem 23 k = _
    rw [hr8, rows₂ 23 (by decide) k (Nat.lt_of_lt_of_le hk hG), s₁.sh _ (by decide), s₁.sh k (by omega_using [hk]), a.sh _ (by decide), a.sh k hk]
    simp only [true_and]
  -- A lane's new value.
  have new : ∀ j < 4 * V.G, i + j / 4 < 65536 ∧ ∀ (m' : Nat → Word) (r : Nat), (∀ k, (hk : k < 4) → m' (r + k) =
      (Spec.Sha256.compress HV (msg (envOf V u) (col V (u.gpr .r8) u.mem j)))[k]) →
      vb m' r = cv sha2_128s skSeed pkSeed a16 kp (j % 4) (i + j / 4) t := fun j hj => by
    have hc : i + j / 4 < 65536 := by omega_using [hi, hj, hb]
    refine ⟨hc, fun m' r hk => ?_⟩
    rw [cv_step hE (Nat.mod_lt _ (by decide)), ← h.vals j hj]
    exact msg_hash (pk_length hE.env) (a16_length hE.env) h.sh (by omega_using [hkp]) hc (by omega_using [ht]) (h.kps j hj) (h.chs j hj)
      hmid hk
  refine ⟨?_, ⟨h.rdy.hδ, ?_, ?_, ?_⟩, ?_, r14₂, ?_, ?_, ?_, fun j hj => ?_, fun j hj => ?_, fun j hj hc => ?_, fun j hj => ?_,
    fun j hj hc hd => ?_, ?_⟩
  · refine base_scr (e₁.base H h.rdy h.base) rd₂ wr₂ (fun g hg => g₂ g ?_ ?_) ?_
    · rintro rfl; revert hg; decide
    · rintro rfl; revert hg; decide
    · exact rows_scr H s₁.toRdy hbx f₂
  · rw [hr8, g₂ _ (by decide) (by decide)]; exact s₁.r8
  · rw [g₂ _ (by decide) (by decide), sy₂]; exact s₁.r9
  · rw [g₂ _ (by decide) (by decide), wr₂]; exact s₁.scr
  · rw [g₂ _ (by decide) (by decide), b₁ _ (by decide)]; exact h.r13
  · have o := h.sh
    refine ⟨(shr _ (by decide)).trans o.w0, (shr _ (by decide)).trans o.w1, ?_, (shr _ (by decide)).trans rfl,
      (shr _ (by decide)).trans o.pad, (shr _ (by decide)).trans o.len⟩
    refine (shr uW2 (by decide)).trans ?_
    show (envOf V u).sh uW2 &&& 0xff000000 = _
    rw [o.w2]; exact andTop _ _
  · exact shr uStep (by decide)
  · exact (shr uOnes (by decide)).trans h.uon
  · rw [low 20 (by decide) j hj, (S' j).keep 20 (by decide)]; exact h.kps j hj
  · rw [low 21 (by decide) j hj, (S' j).keep 21 (by decide)]; exact h.chs j hj
  · rw [low 22 (by decide) j hj, (S' j).keep 22 (by decide)]; exact h.digs j hj hc
  · refine (new j hj).2 _ 0 fun k hk => ?_
    exact (low (0 + k) (by omega_using [hk]) j hj).trans (by rw [Nat.zero_add]; exact (S' j).val k hk)
  · have hdl := hE.dig (i + j / 4) hc
    have hmk : mask (envOf V u) (col V (u.gpr .r8) u.mem j) = if digitAt σ.mem S (i + j / 4) = t then 0xffffffff else 0 := by
      have e : (envOf V u).sh uStep = BitVec.ofNat 32 t := h.ust
      rw [mask, h.uon, e, show col V (u.gpr .r8) u.mem j 22 = _ from h.digs j hj hc]
      exact mask_tab _ hdl t ht
    have cap : ∀ k, (hk : k < 4) → rowW V (u₂.gpr .r8) u₂.mem (16 + k) j = _ := fun k hk =>
      (low (16 + k) (by omega_using [hk]) j hj).trans ((S' j).cap k hk)
    by_cases c : digitAt σ.mem S (i + j / 4) = t
    · rw [ite_eq_left c] at hmk
      rw [c]
      refine (new j hj).2 _ 16 fun k hk => (cap k hk).trans ?_
      show _ ^^^ (_ &&& mask (envOf V u) (col V (u.gpr .r8) u.mem j)) = _
      rw [hmk]; exact sel_ones _ _
    · rw [ite_eq_right c] at hmk
      rw [← h.caps j hj hc (by omega_using [hd, c])]
      refine vb_congr fun k hk => (cap k hk).trans ?_
      show _ ^^^ (_ &&& mask (envOf V u) (col V (u.gpr .r8) u.mem j)) = _
      rw [hmk]; exact sel_zero _ _
  · exact (h.frame.trans (rows_scr H h.rdy h.base.rbx e₁.frame)).trans (rows_scr H s₁.toRdy hbx f₂)

/-- The 16 steps. -/
theorem steps_ok (H : Ok V) {δ i : Nat} {m₀ : Mem} (hi : i < 35) {u : State} (h : SInv V hE δ i m₀ 0 u) :
    WP isa (.loop V.step .ne) u (SInv V hE δ i m₀ 16) := by
  refine WP.loop (M := isa) (Inv := fun (n : Nat) (u : State) => 1 ≤ n ∧ n ≤ 16 ∧ SInv V hE δ i m₀ (16 - n) u)
    (fun n u hu => ?_) 16 u ⟨by decide, Nat.le_refl _, h⟩
  obtain ⟨h₁, h₂, hu⟩ := hu
  refine WP.mono (step_ok H hi (by omega_using [h₁, h₂]) hu) fun u' ⟨hu', hzf⟩ => ?_
  by_cases e : 16 - n + 1 = 16
  · rw [e] at hu'
    exact Or.inl ⟨by rw [eval_ne hzf, decide_eq_true e]; rfl, hu'⟩
  · refine Or.inr ⟨by rw [eval_ne hzf, decide_eq_false e]; rfl, n - 1, by omega_using [h₁],
      ⟨by omega_using [e, h₁, h₂], by omega_using [h₂], ?_⟩⟩
    rw [show 16 - (n - 1) = 16 - n + 1 by omega_using [h₁, h₂, e]]; exact hu'

end VG.Proof.SlhDsa.X86_64.WotsSha2
