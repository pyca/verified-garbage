module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.ForsSha2Group
import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyChainsSha2Vec
import VerifiedGarbage.Proof.SlhDsa.X86_64.WotsSha2Out
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem

-- separate module: the captured value, apart from the groups' proof.

/-!
# SLH-DSA (SHA2) on x86-64: the private key value of a FORS tree

After the groups, `Vec.fsigLane` XORs what each lane has captured into the
signature's value (`fsigLane_ok`), and `fleaves_ok` is all of `Vec.fleaves`,
with its calls inlined.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.WotsSha2.Lvs

open VG VG.X86_64 VG.X86_64.Steps
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Impl.SlhDsa.X86_64.WotsSha2
open VG.Impl.Sha3.X86_64 (at_)
open VG.Spec.Sha256 (Word wordBytes)
open VG.Proof.SlhDsa.X86_64.Wots4 (zf_eq sext_ofNat wp_range_flatMap)
open Ver (count_wp dl)

variable {V : Vec} {C : Ctx} {δ : Nat} {u : State}

/-- `xor d, r`. -/
theorem wp_xorr {d r : Reg} {is : List Instr} {s : State} {Q : State → Prop}
    (k : ∀ s', Upd s s' d (s.gpr d ^^^ s.gpr r) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .xor d (.reg r) :: is)) s Q := WP.cons rfl (k _ (Upd.flags _ _ _ _ _ _))

/-- The signature's value. -/
abbrev aR (AU : Addr) : Region := ⟨AU, 16⟩

/-- Byte `i` of the signature's value once the lanes below `n` are XORed into it. -/
def sigb (V : Vec) (C : Ctx) (n i : Nat) : Byte :=
  if C.U2 ≤ C.idx ∧ C.idx < C.U2 + 512 ∧ (C.idx - C.U2) % (4 * V.G) < n then
    (C.pv (C.V4 + C.idx)).getD i 0 ^^^ C.t₀.mem (C.AU + BitVec.ofNat 64 i) else C.t₀.mem (C.AU + BitVec.ofNat 64 i)

theorem sigb_succ {n i : Nat} (hi : i < 16) : (capv V C 512 n).getD i 0 ^^^ sigb V C n i = sigb V C (n + 1) i := by
  unfold capv sigb
  by_cases c : C.U2 ≤ C.idx ∧ C.idx < C.U2 + 512 ∧ (C.idx - C.U2) % (4 * V.G) = n
  · rw [ite_eq_left c, ite_eq_right (by omega_using [c]), ite_eq_left ⟨c.1, c.2.1, by omega_using [c]⟩]
  · have z : (List.replicate 16 (0 : Byte)).getD i 0 = 0 := by revert i; decide
    rw [ite_eq_right c, z, show ∀ x : Byte, 0 ^^^ x = x from fun _ => BitVec.zero_xor]
    by_cases d : C.U2 ≤ C.idx ∧ C.idx < C.U2 + 512 ∧ (C.idx - C.U2) % (4 * V.G) < n
    · rw [ite_eq_left d, ite_eq_left ⟨d.1, d.2.1, Nat.lt_succ_of_lt d.2.2⟩]
    · rw [ite_eq_right d, ite_eq_right (by omega_using [c, d])]

/-- After the lanes below `n`. -/
structure SL (V : Vec) (C : Ctx) (δ n : Nat) (u : State) : Prop where
  gpr : ∀ r ∈ calleeSaved, u.gpr r = C.t₀.gpr r
  rd : u.rd = C.t₀.rd
  wr : u.wr = C.t₀.wr
  rdy : Rdy V δ u
  rdi : u.gpr .rdi = C.AU
  r10 : u.gpr .r10 = BitVec.ofNat 64 n
  cap : ∀ j < 4 * V.G, vb (col V (u.gpr .r8) u.mem j) 16 = capv V C 512 j
  nd : Nodes C 512 u.mem
  sig : ∀ i < 16, u.mem (C.AU + BitVec.ofNat 64 i) = sigb V C n i
  frame : Frame (LF C.S ++ [aR C.AU]) C.t₀.mem u.mem

/-- The signature's value is not in the part of `scratch` that the code uses. -/
theorem From.aS (F : From C) {o l : Nat} (h : o + l ≤ 20832) : Region.Disjoint (aR C.AU) ⟨at' C.S o, l⟩ :=
  F.d.sub_right (Offset.sub_base C.S (Nat.le_trans h (by decide)))

/-- After the groups. -/
theorem fsig0_ok (H : Ok V) (F : From C) (h : Gs V C δ (ng V) u) : WP isa (.block [.mov32 .r10 (.imm 0)]) u (SL V C δ 0) := by
  unfold Gs at h
  rw [(ng_mul H).1] at h
  refine wp_mov32i fun u₁ w₁ => WP.block_nil ?_
  have g := h.upd H F (Nat.le_refl _) w₁ (by decide)
  refine ⟨g.k.gpr, g.k.rd, g.k.wr, g.k.rdy, g.k.rdi, w₁.gpr, g.cap, g.nd, fun i hi => ?_, g.k.frame.mono fun _ h => List.mem_append_left _ h⟩
  refine Eq.trans ?_ (ite_eq_right (by omega_using [])).symm
  refine g.k.frame.bytes (R := aR C.AU) (fun r hr => ?_) (show 16 ≤ 2 ^ 64 by decide) hi
  simp only [LF, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · have := F.aS (o := 0) (l := 1600) (by decide)
    rwa [show at' C.S 0 = C.S from BitVec.add_zero _] at this
  · exact F.aS (by decide)

theorem vb_byte (m : Nat → Word) (r : Nat) {w k : Nat} (hw : w < 4) (hk : k < 4) :
    (vb m r).getD (4 * w + k) 0 = (m (r + w)).extractLsb' (8 * (3 - k)) 8 := by
  match w, hw, k, hk with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _ | 2, _, 0, _ | 2, _, 1, _
  | 2, _, 2, _ | 2, _, 3, _ | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ => rfl

/-- A lane. -/
theorem fsigLane_ok (H : Ok V) (F : From C) {n : Nat} (hn : n < 4 * V.G) (h : SL V C δ n u) :
    WP isa (.block V.fsigLane) u fun u' => SL V C δ (n + 1) u' ∧ u'.zf = some (decide (n + 1 = 4 * V.G)) := by
  have hG : 4 * V.G ≤ 16 := by have := rowsLen H; omega_using [this]
  have hm := rows_le H
  have hδ := h.rdy.hδ
  have hb : u.gpr .rbx = C.S := (h.gpr _ (by decide)).trans F.bx
  -- The rows while the signature's value changes.
  have rows : ∀ {v : State}, v.gpr .r8 = u.gpr .r8 → Frame [aR C.AU] u.mem v.mem → ∀ r < 24, ∀ l < 4 * V.G, rw' V v r l = rw' V u r l :=
    fun e f r hr l hl => by
      have := at_lt H hr hl
      unfold rw' rowW
      rw [e, h.rdy.r8, hb, Offset.add_add]
      refine f.readW (r := ⟨at' C.S (δ + V.at r l), 4⟩) (by simp [Region.Contains]) (fun q hq => ?_) (by decide)
      rw [List.mem_singleton.mp hq]
      exact (F.aS (by omega_using [this, hm, hδ])).symm
  have inA : ∀ {v : State}, v.wr = u.wr → ∀ w < 4, InRegions v.wr (C.AU + BitVec.ofNat 64 (4 * w)) 4 := fun e w hw => by
    have := inRegions_sub (o := 4 * (w % 2)) (k := 4) (F.out (w / 2) (by omega_using [hw])) (by omega_using []) (by decide)
    rw [Offset.add_add, show 8 * (w / 2) + 4 * (w % 2) = 4 * w by omega_using []] at this
    rw [e, h.wr]; exact this
  unfold Vec.fsigLane
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (P := fun K v => (∀ g, g ≠ .rax → g ≠ .rcx → v.gpr g = u.gpr g) ∧ v.rd = u.rd ∧ v.wr = u.wr ∧
    Frame [aR C.AU] u.mem v.mem ∧ ∀ i < 16, v.mem (C.AU + BitVec.ofNat 64 i) =
      if i < 4 * K then (capv V C 512 n).getD i 0 ^^^ u.mem (C.AU + BitVec.ofNat 64 i) else u.mem (C.AU + BitVec.ofNat 64 i)) 4
    ⟨fun _ _ _ => rfl, rfl, rfl, Frame.refl _ _, fun _ _ => (ite_eq_right (by omega_using [])).symm⟩
    fun w hw v ⟨g, rd, wr, f, B⟩ => ?_) fun u₃ ⟨g₃, rd₃, wr₃, f₃, B₃⟩ => ?_
  · have ry : Rdy V δ v := ⟨hδ, by rw [g _ (by decide) (by decide), g _ (by decide) (by decide)]; exact h.rdy.r8,
      by rw [g _ (by decide) (by decide), wr]; exact h.rdy.scr⟩
    refine wp_mov32m (ea_lane v (16 + w) ((g _ (by decide) (by decide)).trans h.r10))
      (inRegions_rw (ry.row H (at_lt H (by omega_using [hw]) hn))) fun v₁ w₁ => wp_bswap32 fun v₂ w₂ => ?_
    have m₂ : v₂.mem = v.mem := by rw [w₂.mem, w₁.mem]
    have r₂ : v₂.wr = v.wr := w₂.wr.trans w₁.wr
    have g₂ : ∀ g, g ≠ .rax → v₂.gpr g = v.gpr g := fun q hq => by rw [w₂.other q hq, w₁.other q hq]
    have di : v.gpr .rdi = C.AU := (g _ (by decide) (by decide)).trans h.rdi
    refine wp_mov32m (a := C.AU + BitVec.ofNat 64 (4 * w)) (by rw [at_off, g₂ _ (by decide), di]) (inRegions_rw (inA (r₂.trans wr) w hw))
      fun v₃ w₃ => wp_xorr fun v₄ w₄ => ?_
    have m₄ : v₄.mem = v.mem := by rw [w₄.mem, w₃.mem, m₂]
    have r₄ : v₄.wr = u.wr := by rw [w₄.wr, w₃.wr, r₂, wr]
    have g₄ : ∀ g, g ≠ .rax → g ≠ .rcx → v₄.gpr g = v.gpr g := fun q a b => by rw [w₄.other q a, w₃.other q b, g₂ q a]
    have x₄ : (v₄.gpr .rax).setWidth 32 = bswap32 (rw' V u (16 + w) n) ^^^ v.mem.readW (C.AU + BitVec.ofNat 64 (4 * w)) 32 := by
      rw [w₄.gpr, w₃.gpr, w₃.other _ (by decide), w₂.gpr, w₁.gpr, m₂, BitVec.setWidth_xor, trunc_id, trunc_id, trunc_id]
      exact congrArg (fun y => bswap32 y ^^^ _) (rows (g _ (by decide) (by decide)) f (16 + w) (by omega_using [hw]) n hn)
    refine wp_store32 (a := C.AU + BitVec.ofNat 64 (4 * w)) (by rw [at_off, g₄ _ (by decide) (by decide), di]) (inA r₄ w hw)
      fun v₅ w₅ => WP.block_nil ?_
    have fr : Frame [⟨C.AU + BitVec.ofNat 64 (4 * w), 4⟩] v.mem v₅.mem := by rw [w₅.mem, m₄]; exact frame_store (n := 4) _ rfl
    refine ⟨fun q a b => by rw [w₅.gpr, g₄ q a b, g q a b], by rw [w₅.rd, w₄.rd, w₃.rd, w₂.rd, w₁.rd, rd], by rw [w₅.wr, r₄],
      f.trans (fr.sub fun q hq => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hq]; exact Offset.sub_base _ (by omega_using [hw])⟩),
      fun i hi => ?_⟩
    by_cases c : 4 * w ≤ i ∧ i < 4 * w + 4
    · obtain ⟨k, hk, rfl⟩ : ∃ k < 4, i = 4 * w + k := ⟨i - 4 * w, by omega_using [c], by omega_using [c]⟩
      have o := B (4 * w + k) hi
      rw [ite_eq_right (by omega_using [])] at o
      rw [ite_eq_left (by omega_using [hk]), ← o, ← Offset.add_add, Mem.readW_byte v₅.mem (C.AU + BitVec.ofNat 64 (4 * w)) hk,
        Mem.readW_byte v.mem (C.AU + BitVec.ofNat 64 (4 * w)) hk, w₅.mem, m₄,
        Mem.readW_writeW_self32, x₄, BitVec.extractLsb'_xor, bswap32_byte _ _ hk, ← h.cap n hn, vb_byte _ _ hw hk]
    · refine (VG.Proof.SlhDsa.X86_64.frame_at fr fun r hr => ?_).trans ((B i hi).trans ?_)
      · rw [List.mem_singleton.mp hr]; exact Offset.disjoint C.AU (by omega_using [c]) (by omega_using [hi]) (by omega_using [hw])
      · by_cases d : i < 4 * w
        · rw [ite_eq_left d, ite_eq_left (by omega_using [d])]
        · rw [ite_eq_right d, ite_eq_right (by omega_using [d, c])]
  refine wp_addi fun u₄ w₄ => wp_cmpi fun u₅ g₅ m₅ rd₅ wr₅ z₅ => WP.block_nil ?_
  have t₄ : u₄.gpr .r10 = BitVec.ofNat 64 (n + 1) := by
    rw [w₄.gpr, g₃ _ (by decide) (by decide), h.r10, one64, ← BitVec.ofNat_add]
  have g : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .r10 → u₅.gpr g = u.gpr g := fun q a b c => by rw [g₅, w₄.other q c, g₃ q a b]
  have m : u₅.mem = u₃.mem := m₅.trans w₄.mem
  have wr : u₅.wr = u.wr := by rw [wr₅, w₄.wr, wr₃]
  have f : Frame [aR C.AU] u.mem u₅.mem := by rw [m]; exact f₃
  refine ⟨⟨fun r hr => (g r ?_ ?_ ?_).trans (h.gpr r hr), by rw [rd₅, w₄.rd, rd₃, h.rd], wr.trans h.wr,
    ⟨hδ, by rw [g _ (by decide) (by decide) (by decide), g _ (by decide) (by decide) (by decide)]; exact h.rdy.r8,
      by rw [g _ (by decide) (by decide) (by decide), wr]; exact h.rdy.scr⟩, (g _ (by decide) (by decide) (by decide)).trans h.rdi, by rw [g₅, t₄],
    fun j hj => (vb_congr fun k hk => rows (g _ (by decide) (by decide) (by decide)) f (16 + k) (by omega_using [hk]) j hj).trans (h.cap j hj),
    fun i hi => (bytesAt_frame f (fun q hq => ?_) (by decide)).trans (h.nd i hi), fun i hi => ?_,
    h.frame.trans (f.mono fun r hr => List.mem_append_right _ hr)⟩, ?_⟩
  · rintro rfl; revert hr; decide
  · rintro rfl; revert hr; decide
  · rintro rfl; revert hr; decide
  · rw [List.mem_singleton.mp hq]; exact (F.aS (by omega_using [hi])).symm
  · rw [m, B₃ i hi, ite_eq_left (by omega_using [hi]), h.sig i hi]; exact sigb_succ hi
  · rw [z₅, t₄, sext_ofNat (by omega_using [hG]), zf_eq (by omega_using [hn, hG]) (by omega_using [hG])]

/-- What the code has done at its end. -/
structure Fin (C : Ctx) (u : State) : Prop where
  gpr : ∀ r ∈ calleeSaved, u.gpr r = C.t₀.gpr r
  rd : u.rd = C.t₀.rd
  wr : u.wr = C.t₀.wr
  nd : Nodes C 512 u.mem
  sig : ∀ i < 16, u.mem (C.AU + BitVec.ofNat 64 i) = if C.U2 ≤ C.idx ∧ C.idx < C.U2 + 512 then
    (C.pv (C.V4 + C.idx)).getD i 0 ^^^ C.t₀.mem (C.AU + BitVec.ofNat 64 i) else C.t₀.mem (C.AU + BitVec.ofNat 64 i)
  frame : Frame (LF C.S ++ [aR C.AU]) C.t₀.mem u.mem

/-- The code after the prologue, from the first group. -/
theorem frest_ok (H : Ok V) (F : From C) (h : Gs V C δ 0 u) : WP isa (.seq (.loop V.fgroup.inline .ne)
    (.seq (.block [.mov32 .r10 (.imm 0)]) (.seq (.loop (.block V.fsigLane) .ne) (.block [.vop .vzeroupper])))) u (Fin C) := by
  have h0 : 0 < 4 * V.G := by have := rowsLen H; omega_using [this]
  refine WP.seq <| WP.mono (fgroups_ok H F h) fun _ h₁ => WP.seq <| WP.mono (fsig0_ok H F h₁) fun _ h₂ =>
    WP.seq <| WP.mono (count_wp (I := SL V C δ) (fun n hn s hs => fsigLane_ok H F hn hs) h0 h₂) fun _ h₃ =>
      Ver.wp_vzeroupper fun w hg hm hr hw => WP.block_nil ⟨fun r hr => by rw [hg]; exact h₃.gpr r hr, hr.trans h₃.rd, hw.trans h₃.wr,
        by rw [hm]; exact h₃.nd, fun i hi => ?_, by rw [hm]; exact h₃.frame⟩
  rw [hm, h₃.sig i hi, sigb]
  simp only [Nat.mod_lt _ h0, and_true]

theorem fleaves_ok (H : Ok V) (F : From C) : WP isa V.fleaves.inline C.t₀ (Fin C) :=
  WP.seq <| WP.mono (fpro_ok H F) fun _ h => frest_ok H F h

end VG.Proof.SlhDsa.X86_64.WotsSha2.Lvs
