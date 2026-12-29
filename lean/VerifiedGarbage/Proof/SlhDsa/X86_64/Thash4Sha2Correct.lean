module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Sha2Build
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on x86-64: SHA2's `thash4`, correctness

What the proof of the lanes (`Thash4Sha2Seq.lean`) is made of: the outputs
written and the lanes still to do (`Done`, `LanesFrom`) through the code's
writes, a lane's output from its blocks (`lane_out`), and the prologue, which
saves the registers the code uses (`pro_ok`), and the epilogue, which
restores them (`epi_ok`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Thash4Sha2

open VG VG.X86_64 VG.X86_64.Steps
open VG.Impl.SlhDsa.X86_64.Thash4Sha2
open VG.Proof.SlhDsa.Thash4Sha2
open VG.Impl.Sha3.X86_64 (at_)
open VG.Proof.Sha256 (md)
open VG.Proof.SlhDsa.X86_64 (sha2Fam Thash4Pre thash4Changes msg outAt workLen MidTable)

variable {stk : Nat} {σ : State}

/-! ## Hash values in memory -/

theorem stateAt_reloc {m m' : Mem} {p q : Addr} (h : ∀ i < 32, m' (q + BitVec.ofNat 64 i) = m (p + BitVec.ofNat 64 i)) :
    Spec.Sha256.stateAt m' q = Spec.Sha256.stateAt m p := by
  apply Vector.ext; intro j hj
  simp only [Spec.Sha256.stateAt, Vector.getElem_ofFn, Mem.readW]
  congr 1
  refine Mem.read_eq_of_bytes fun i hi => ?_
  rw [Mem.extractLsb'_read _ _ hi, add_ofNat, add_ofNat, h _ (by omega)]

/-! ## Facts through the code -/

/-- The lanes from `d` on are as on entry. -/
def LanesFrom (σ : State) (d : Nat) (s : State) : Prop :=
  ∀ k, d ≤ k → k < 4 → ∀ j < len σ, s.mem (laneP σ k + BitVec.ofNat 64 j) = σ.mem (laneP σ k + BitVec.ofNat 64 j)

/-- The outputs before `d` are written. -/
def Done (σ : State) (d : Nat) (s : State) : Prop :=
  ∀ pk, MidTable pk σ.mem (W σ) → ∀ k < d, Spec.Sha3.bytesAt s.mem (outAt σ k) 16 = sha2Th pk (msg σ k) 16

theorem Base.of_keeps (hp : Thash4Pre sha2Fam 16 stk σ) {s t : State} (hb : Base σ stk s) {st buf : Nat}
    (hsl : Slots st buf) (hk : Keeps σ st buf s t) : Base σ stk t := by
  have o : oSave = 1344 := rfl
  have hW := (dims hp).work_fit
  have hsl' := hsl.le
  refine ⟨by rw [hk.rd, hb.rd], by rw [hk.wr, hb.wr], by rw [hk.gpr _ (by decide) (by decide) (by decide), hb.r8],
    by rw [hk.gpr _ (by decide) (by decide) (by decide), hb.r13], by rw [hk.gpr _ (by decide) (by decide) (by decide), hb.r14],
    by rw [hk.gpr _ (by decide) (by decide) (by decide), hb.r15], by rw [hk.gpr _ (by decide) (by decide) (by decide), hb.rsp],
    by rw [hk.gpr _ (by decide) (by decide) (by decide), hb.rbp], fun i hi => ?_, ?_⟩
  · rw [← hb.saved i hi]
    refine Mem.readW_congr fun j hj => hk.frame _ fun r hr hc => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [add_ofNat] at hc
    rcases hr with rfl | rfl <;>
      exact not_contains_off _ (by omega) (by omega) (by omega)
        (by omega) hc
  · refine hb.frame.trans (Frame.sub hk.frame fun r hr => ⟨⟨W σ, 1600⟩, by simp [thash4Changes], ?_⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact Offset.sub_base _ (by omega)

/-- The regions `rs` are away from lane `k`: within `work`, the stack below
the stack pointer, or the output of another lane. -/
def AwayFrom (σ : State) (stk k : Nat) (rs : List Region) : Prop :=
  ∀ r ∈ rs, Region.Sub r ⟨W σ, workLen⟩ ∨ r = below (σ.gpr .rsp) stk ∨
    ∃ k' < 4, k' ≠ k ∧ r = ⟨laneP σ k' + BitVec.ofNat 64 48, 16⟩

/-- A byte of lane `k` through a frame away from it. -/
theorem lane_frame (hp : Thash4Pre sha2Fam 16 stk σ) {rs : List Region} {m m' : Mem} (h : Frame rs m m')
    {k : Nat} (ha : AwayFrom σ stk k rs) (hk4 : k < 4) {j : Nat} (hj : j < str σ) :
    m' (laneP σ k + BitVec.ofNat 64 j) = m (laneP σ k + BitVec.ofNat 64 j) := by
  have hd := dims hp
  have hl := hd.lanes_fit
  have hs := hd.str_lo
  have h2 := kstr_le (σ := σ) hk4
  have hin : (lanesR σ).Contains (laneP σ k + BitVec.ofNat 64 j) 1 := by
    rw [laneP_off]; exact Offset.contains_base _ (by omega) (by omega)
  refine h _ fun r hr hc => ?_
  rcases ha r hr with hs' | rfl | ⟨k', hk', hne, rfl⟩
  · exact hp.lanes_work _ hin (hs' _ hc)
  · exact hp.stk_lanes _ hc hin
  · have h3 := kstr_le (σ := σ) hk'
    rw [laneP_off, laneP_off] at hc
    refine not_contains_off (σ.gpr .rdi) ?_ (by omega) (by omega) (by omega) hc
    rcases Nat.lt_or_gt_of_ne hne with c | c
    · have : (k' + 1) * str σ ≤ k * str σ := Nat.mul_le_mul_right _ c
      rw [Nat.succ_mul] at this; omega
    · have : (k + 1) * str σ ≤ k' * str σ := Nat.mul_le_mul_right _ c
      rw [Nat.succ_mul] at this; omega

theorem away_append {σ : State} {stk k : Nat} {rs rs' : List Region} (h : AwayFrom σ stk k rs)
    (h' : AwayFrom σ stk k rs') : AwayFrom σ stk k (rs ++ rs') := fun r hr =>
  (List.mem_append.mp hr).elim (h r) (h' r)

theorem away_work {σ : State} {stk k : Nat} {a n : Nat} (h : a + n ≤ workLen) :
    AwayFrom σ stk k [⟨W σ + BitVec.ofNat 64 a, n⟩] := fun r hr => by
  simp only [List.mem_singleton] at hr; subst hr; exact .inl (Offset.sub_base _ h)

theorem away_keeps {σ : State} {stk k st buf : Nat} (hsl : Slots st buf) :
    AwayFrom σ stk k [⟨W σ + BitVec.ofNat 64 st, 32⟩, ⟨W σ + BitVec.ofNat 64 buf, 640⟩] := by
  have hsl' := hsl.le
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> exact .inl (Offset.sub_base _ (by simp only [workLen]; omega))

theorem away_out {σ : State} {stk k k' : Nat} (hk' : k' < 4) (hne : k' ≠ k) :
    AwayFrom σ stk k [⟨laneP σ k' + BitVec.ofNat 64 48, 16⟩] := fun r hr => by
  simp only [List.mem_singleton] at hr; subst hr; exact .inr (.inr ⟨k', hk', hne, rfl⟩)

/-- An output, through a frame away from its lane. -/
theorem out_frame (hp : Thash4Pre sha2Fam 16 stk σ) {rs : List Region} {m m' : Mem} (h : Frame rs m m')
    {k : Nat} (ha : AwayFrom σ stk k rs) (hk4 : k < 4) :
    Spec.Sha3.bytesAt m' (outAt σ k) 16 = Spec.Sha3.bytesAt m (outAt σ k) 16 := by
  have hs := (dims hp).str_lo
  simp only [Spec.Sha3.bytesAt, outAt_eq hp]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  rw [add_ofNat (laneP σ k) 48 i]
  exact lane_frame hp h ha hk4 (by omega)

/-- A lane's output from its hash value after the key's block and its blocks in `work`. -/
theorem lane_out (hp : Thash4Pre sha2Fam 16 stk σ) {m : Mem} {st buf k : Nat}
    (hc : Cont m (W σ + BitVec.ofNat 64 st) (fmid σ) 32) (hb : Cont m (W σ + BitVec.ofNat 64 buf) (tb (msg σ k)) (64 * nb σ))
    {pk : List Byte} (hm : MidTable pk σ.mem (W σ)) :
    (md.digest (md.compressBlocks (md.stateAt m (W σ + BitVec.ofNat 64 st)) m (W σ + BitVec.ofNat 64 buf) (nb σ))).take 16 =
      sha2Th pk (msg σ k) 16 := by
  have hd := dims hp
  have hX := length_msg (σ := σ) k
  have hlen := hd.len_lo
  have e₁ : md.stateAt m (W σ + BitVec.ofNat 64 st) = md.compressList Spec.Sha256.H0 (pk ++ Spec.SlhDsa.toByte 0 (64 - pk.length)) 1 := by
    rw [← hm]
    exact stateAt_reloc fun i hi => by rw [hc i hi, fmid, add_ofNat]
  have e₂ : md.compressBlocks (md.compressList Spec.Sha256.H0 (pk ++ Spec.SlhDsa.toByte 0 (64 - pk.length)) 1) m
      (W σ + BitVec.ofNat 64 buf) (nb σ) =
      md.compressList (md.compressList Spec.Sha256.H0 (pk ++ Spec.SlhDsa.toByte 0 (64 - pk.length)) 1) (tail (msg σ k)) (nb σ) :=
    md.compressBlocks_eq fun j hj => by rw [hb j hj, tail_getD (by omega) (by rw [hX]; exact hj)]
  rw [e₁, e₂, sha2Th_blocks pk (msg σ k) (by omega), hX]

/-- An output from the bytes the code stored. -/
theorem bytes_of_cont (hp : Thash4Pre sha2Fam 16 stk σ) {m : Mem} {k : Nat} {f : Nat → Byte}
    (h : Cont m (laneP σ k + BitVec.ofNat 64 48) f 16) :
    Spec.Sha3.bytesAt m (outAt σ k) 16 = (List.range 16).map f := by
  simp only [Spec.Sha3.bytesAt, outAt_eq hp]
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

/-- A byte of `work` through a write of an output. -/
theorem work_frame_out (hp : Thash4Pre sha2Fam 16 stk σ) {m m' : Mem} {k : Nat} (hk4 : k < 4)
    (h : Frame [⟨laneP σ k + BitVec.ofNat 64 48, 16⟩] m m') {a : Nat} (ha : a < workLen) :
    m' (W σ + BitVec.ofNat 64 a) = m (W σ + BitVec.ofNat 64 a) := by
  have hd := dims hp
  have hW := hd.work_fit
  have hs := hd.str_lo
  have h2 := kstr_le (σ := σ) hk4
  refine h _ fun r hr hc => ?_
  simp only [List.mem_singleton] at hr; subst hr
  rw [laneP_off] at hc
  exact hp.lanes_work _ ((Offset.sub_base (σ.gpr .rdi) (d := k * str σ + 48) (n := 16) (k := 4 * str σ)
    (by omega)) _ hc) (Offset.contains_base _ (by omega) (by omega))

theorem stateAt_frame_out (hp : Thash4Pre sha2Fam 16 stk σ) {m m' : Mem} {k : Nat} (hk4 : k < 4)
    (h : Frame [⟨laneP σ k + BitVec.ofNat 64 48, 16⟩] m m') {a : Nat} (ha : a + 32 ≤ workLen) :
    md.stateAt m' (W σ + BitVec.ofNat 64 a) = md.stateAt m (W σ + BitVec.ofNat 64 a) :=
  stateAt_reloc fun i hi => by rw [add_ofNat, work_frame_out hp hk4 h (by omega)]

theorem laneP_succ (k : Nat) : laneP σ (k + 1) = laneP σ k + σ.gpr .rsi := by
  simp only [laneP, str]
  rw [Nat.succ_mul, ← add_ofNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem frame_thash4 {m m' : Mem} {rs : List Region} (h : Frame rs m m')
    (hs : ∀ r ∈ rs, Region.Sub r ⟨W σ, 1600⟩ ∨ r = below (σ.gpr .rsp) stk ∨ ∃ k < 4, r = ⟨outAt σ k, 16⟩) :
    Frame (thash4Changes 16 stk σ) m m' :=
  Frame.sub h fun r hr => by
    rcases hs r hr with h | rfl | ⟨k, hk, rfl⟩
    · exact ⟨_, by simp [thash4Changes], h⟩
    · exact ⟨_, by simp [thash4Changes], fun _ h => h⟩
    · exact ⟨_, by simp only [thash4Changes, List.mem_append, List.mem_map, List.mem_range]; exact .inl ⟨k, hk, rfl⟩,
        fun _ h => h⟩

/-! ## The prologue and the epilogue -/

theorem saves_ok (hp : Thash4Pre sha2Fam 16 stk σ) : ∀ i ≤ 5,
    WP isa (.block ((List.range i).map fun i => .store (at_ .r8 (oSave + 8 * i)) (saved.getD i .rbx))) σ
      (fun t => t.gpr = σ.gpr ∧ t.rd = σ.rd ∧ t.wr = σ.wr ∧
        (∀ i' < i, t.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i')) 64 = σ.gpr (saved.getD i' .rbx)) ∧
        Frame [⟨W σ + BitVec.ofNat 64 oSave, 40⟩] σ.mem t.mem) := by
  have hW := (dims hp).work_fit
  have o : oSave = 1344 := rfl
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨rfl, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _), Frame.refl _ _⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.map_append, List.map_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun t ⟨g, r, w, b, f⟩ => ?_)
    refine Steps.wp_store (a := W σ + BitVec.ofNat 64 (oSave + 8 * i)) (by rw [ea_at, g])
      (by rw [w]; exact wr_work hp rfl (by simp only [workLen]; omega)) fun t₁ u₁ => WP.block_nil ?_
    refine ⟨by rw [u₁.gpr, g], by rw [u₁.rd, r], by rw [u₁.wr, w], fun i' hi' => ?_, ?_⟩
    · rw [u₁.mem, g]
      by_cases c : i' < i
      · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega) (by omega) (by omega)) (by decide), b i' c]
      · obtain rfl : i' = i := by omega
        rw [Mem.readW_writeW_self64]
    · rw [u₁.mem]
      exact f.writeW (List.mem_singleton_self _) _ (Offset.contains _ (by omega) (by omega) (by omega))

theorem pro_ok (hp : Thash4Pre sha2Fam 16 stk σ) :
    WP isa (.block pro) σ (fun t => Base σ stk t ∧ t.gpr .r12 = laneP σ 0 ∧ t.gpr .rbx = 0 ∧ LanesFrom σ 0 t ∧ Done σ 0 t) := by
  have hd := dims hp
  have hW := hd.work_fit
  have hl := hd.len_hi
  refine WP.block_append (WP.mono (saves_ok hp 5 (Nat.le_refl _)) fun t ⟨g, r, w, b, f⟩ => ?_)
  refine Steps.wp_mov32i fun t₁ u₁ => Steps.wp_mov fun t₂ u₂ => Steps.wp_mov fun t₃ u₃ => Steps.wp_mov fun t₄ u₄ =>
    Steps.wp_mov fun t₅ u₅ => Steps.wp_addi fun t₆ u₆ => wp_shr (by omega) (by omega) fun t₇ u₇ => WP.block_nil ?_
  have hm : t₇.mem = t.mem := by rw [u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have hf : Frame (thash4Changes 16 stk σ) σ.mem t₇.mem := by
    rw [hm]; exact frame_thash4 f fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact .inl (Offset.sub_base _ (by decide))
  refine ⟨⟨by rw [u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd, r],
    by rw [u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, w],
    by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), g],
    by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), g],
    by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr,
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), g],
    ?_,
    by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), g],
    by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), g],
    by rw [hm]; exact fun i hi => b i hi, hf⟩, ?_,
    by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]; rfl, fun k _ _ j hj => ?_, fun _ _ k hk => absurd hk (Nat.not_lt_zero _)⟩
  · rw [u₇.gpr, u₆.gpr, u₅.gpr, u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), g, show BitVec.signExtend 64 (46 : BitVec 32) = BitVec.ofNat 64 46 by decide]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    simp only [nb, nbOf, len] at hl ⊢; omega
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), g]
    simp [laneP]
  · have := hd.len_str
    rw [hm]
    exact lane_frame hp f (away_work (by simp only [oSave, workLen]; omega)) (by omega) (by omega)

/-- The first `i` registers, restored. -/
theorem restores_ok (hp : Thash4Pre sha2Fam 16 stk σ) {t : State} (hb : Base σ stk t) : ∀ i ≤ 5,
    WP isa (.block ((List.range i).map fun i => .mov (saved.getD i .rbx) (.mem (at_ .r8 (oSave + 8 * i))))) t
      (fun u => u.mem = t.mem ∧ u.rd = t.rd ∧ u.wr = t.wr ∧ (∀ j < i, u.gpr (saved.getD j .rbx) = σ.gpr (saved.getD j .rbx)) ∧
        ∀ r, r ∉ saved → u.gpr r = t.gpr r) := by
  intro i
  induction i with
  | zero => intro _; exact WP.block_nil ⟨rfl, rfl, rfl, fun j h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | succ i ih =>
    intro hi
    rw [List.range_succ, List.map_append, List.map_singleton]
    refine WP.block_append (WP.mono (ih (by omega)) fun u ⟨m, r, w, g, k⟩ => ?_)
    refine Steps.wp_movm (by rw [ea_at, k _ (by decide), hb.r8])
      (by rw [r, w, hb.rd, hb.wr]; exact rw_work hp rfl (by simp only [oSave, workLen]; omega)) fun v e => WP.block_nil ?_
    have ne : ∀ a < 5, ∀ b < 5, a ≠ b → saved.getD a .rbx ≠ saved.getD b .rbx := by decide
    have mem : ∀ a < 5, saved.getD a .rbx ∈ saved := by decide
    refine ⟨by rw [e.mem, m], by rw [e.rd, r], by rw [e.wr, w], fun j h => ?_, fun r' hr => ?_⟩
    · by_cases c : j = i
      · subst c; rw [e.gpr, m, hb.saved _ (by omega)]
      · rw [e.other _ (ne _ (by omega) _ (by omega) c), g j (by omega)]
    · rw [e.other r' fun h => hr (by rw [h]; exact mem _ (by omega)), k r' hr]

theorem epi_ok (hp : Thash4Pre sha2Fam 16 stk σ) {t : State} (hb : Base σ stk t) :
    WP isa (.block epi) t (fun u => u.mem = t.mem ∧ ∀ r ∈ calleeSaved, u.gpr r = σ.gpr r) :=
  WP.mono (restores_ok hp hb 5 (Nat.le_refl _)) fun u ⟨m, _, _, g, k⟩ => ⟨m, fun r hr => by
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact g 0 (by decide)
    · rw [k _ (by decide), hb.rbp]
    · rw [k _ (by decide), hb.rsp]
    · exact g 1 (by decide)
    · exact g 2 (by decide)
    · exact g 3 (by decide)
    · exact g 4 (by decide)⟩

end VG.Proof.SlhDsa.X86_64.Thash4Sha2
