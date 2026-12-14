module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.Thash4Sha2Build
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset

/-!
# SLH-DSA on x86-64: SHA2's `thash4`, correctness

`Thash4Sha2.thash4 step` from a state satisfying `Thash4Pre sha2Fam 16 stk`
ends with each output `sha2Th` of its message, for every key whose hash
value after its block `work` holds (`correct`), for any `step` that
updates the two hash values in `work` with their blocks (`StepOk`): the
prologue saves the registers it uses (`pro_ok`), each pair of lanes is
built (`Thash4Sha2.build_ok`), compressed and output (`pair_ok`), and the
epilogue restores the registers (`epi_ok`).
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

/-! ## The step -/

variable (σ) in
/-- What `thash4` needs of its compression step, from any state whose regions
and stack pointer are the entry's, with `work` in `rbx` and `nb` in `r15`: it
updates each hash value in `work` with its `nb` blocks, changes memory only
in the hash values, the scratch space and the `stk` bytes below the stack
pointer, and keeps the regions and the callee-saved registers. -/
def StepOk (step : Prog isa) (stk : Nat) : Prop :=
  ∀ u : State, u.rd = σ.rd → u.wr = σ.wr → u.gpr .rsp = σ.gpr .rsp → u.gpr .rbx = W σ →
    u.gpr .r15 = BitVec.ofNat 64 (nb σ) →
    WP isa step u fun v =>
      md.stateAt v.mem (W σ + BitVec.ofNat 64 oSt0) =
        md.compressBlocks (md.stateAt u.mem (W σ + BitVec.ofNat 64 oSt0)) u.mem (W σ + BitVec.ofNat 64 oBuf0) (nb σ) ∧
      md.stateAt v.mem (W σ + BitVec.ofNat 64 oSt1) =
        md.compressBlocks (md.stateAt u.mem (W σ + BitVec.ofNat 64 oSt1)) u.mem (W σ + BitVec.ofNat 64 oBuf1) (nb σ) ∧
      Frame [⟨W σ + BitVec.ofNat 64 oSt0, 64⟩, ⟨W σ + BitVec.ofNat 64 oScr, 208⟩, below (σ.gpr .rsp) stk] u.mem v.mem ∧
      v.rd = u.rd ∧ v.wr = u.wr ∧ ∀ g ∈ calleeSaved, v.gpr g = u.gpr g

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
  refine ⟨by rw [hk.rd, hb.rd], by rw [hk.wr, hb.wr], by rw [hk.gpr _ (by decide) (by decide) (by decide), hb.rbx],
    by rw [hk.gpr _ (by decide) (by decide) (by decide), hb.r13], by rw [hk.gpr _ (by decide) (by decide) (by decide), hb.r14],
    by rw [hk.gpr _ (by decide) (by decide) (by decide), hb.r15], by rw [hk.gpr _ (by decide) (by decide) (by decide), hb.rsp],
    fun i hi => ?_, ?_⟩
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

theorem away_step {σ : State} {stk k : Nat} :
    AwayFrom σ stk k [⟨W σ + BitVec.ofNat 64 oSt0, 64⟩, ⟨W σ + BitVec.ofNat 64 oScr, 208⟩, below (σ.gpr .rsp) stk] := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact .inl (Offset.sub_base _ (by decide))
  · exact .inl (Offset.sub_base _ (by decide))
  · exact .inr (.inl rfl)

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

/-- A pair of lanes, `2q` and `2q + 1`. -/
theorem pair_ok (hp : Thash4Pre sha2Fam 16 stk σ) {step : Prog isa} (hst : StepOk σ step stk) {q : Nat}
    (hq : q < 2) {s : State} (hb : Base σ stk s) (h12 : s.gpr .r12 = laneP σ (2 * q))
    (hlf : LanesFrom σ (2 * q) s) (hdn : Done σ (2 * q) s) :
    WP isa (pair step) s (fun s' => Base σ stk s' ∧ s'.gpr .r12 = s.gpr .r12 ∧ LanesFrom σ (2 * q + 2) s' ∧
      Done σ (2 * q + 2) s') := by
  have hd := dims hp
  have hW := hd.work_fit
  have hs := hd.str_lo
  have hstr := hd.len_str
  have o₁ : oSt0 = 1280 := rfl
  have o₂ : oSt1 = 1312 := rfl
  have o₃ : oBuf0 = 0 := rfl
  have o₄ : oBuf1 = 640 := rfl
  have sl₀ : Slots oSt0 oBuf0 := .inl ⟨rfl, rfl⟩
  have sl₁ : Slots oSt1 oBuf1 := .inr ⟨rfl, rfl⟩
  simp only [pair]
  -- lane `2q`'s blocks
  refine WP.seq (WP.mono (build_ok hp hb sl₀ (L := .r12) (by decide) (k := 2 * q) (by omega) h12
    (hlf _ (Nat.le_refl _) (by omega))) fun t₁ ⟨k₁, c₁, b₁⟩ => ?_)
  have hb₁ := Base.of_keeps hp hb sl₀ k₁
  -- lane `2q + 1`'s address
  refine WP.seq (Steps.wp_mov fun t₂ u₂ => Steps.wp_add fun t₃ u₃ => WP.block_nil ?_)
  have hrsi : t₃.gpr .rsi = laneP σ (2 * q + 1) := by
    rw [u₃.gpr, u₂.gpr, u₂.other _ (by decide), k₁.gpr _ (by decide) (by decide) (by decide), h12, hb₁.r13,
      laneP_succ]
  have hm₃ : t₃.mem = t₁.mem := by rw [u₃.mem, u₂.mem]
  have g₃ : ∀ r, r ≠ .rsi → t₃.gpr r = t₁.gpr r := fun r h => by rw [u₃.other r h, u₂.other r h]
  have hb₃ : Base σ stk t₃ := ⟨by rw [u₃.rd, u₂.rd, hb₁.rd], by rw [u₃.wr, u₂.wr, hb₁.wr],
    by rw [g₃ _ (by decide), hb₁.rbx], by rw [g₃ _ (by decide), hb₁.r13], by rw [g₃ _ (by decide), hb₁.r14],
    by rw [g₃ _ (by decide), hb₁.r15], by rw [g₃ _ (by decide), hb₁.rsp], by rw [hm₃]; exact hb₁.saved,
    by rw [hm₃]; exact hb₁.frame⟩
  have hl₃ : ∀ j < len σ, t₃.mem (laneP σ (2 * q + 1) + BitVec.ofNat 64 j) =
      σ.mem (laneP σ (2 * q + 1) + BitVec.ofNat 64 j) := fun j hj => by
    rw [hm₃, lane_frame hp k₁.frame (away_keeps sl₀) (by omega) (by omega), hlf _ (by omega) (by omega) j hj]
  -- lane `2q + 1`'s blocks
  refine WP.seq (WP.mono (build_ok hp hb₃ sl₁ (L := .rsi) (by decide) (k := 2 * q + 1) (by omega) hrsi hl₃)
    fun t₄ ⟨k₄, c₄, b₄⟩ => ?_)
  have hb₄ := Base.of_keeps hp hb₃ sl₁ k₄
  have hf₄ : Frame [⟨W σ + BitVec.ofNat 64 oSt1, 32⟩, ⟨W σ + BitVec.ofNat 64 oBuf1, 640⟩] t₁.mem t₄.mem := by
    rw [← hm₃]; exact k₄.frame
  have c₁' : Cont t₄.mem (W σ + BitVec.ofNat 64 oSt0) (fmid σ) 32 := fun j hj => by
    rw [← c₁ j hj]
    refine hf₄ _ fun r hr hc => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [add_ofNat] at hc
    rcases hr with rfl | rfl <;> refine not_contains_off (W σ) ?_ ?_ ?_ ?_ hc <;> omega
  have b₁' : Cont t₄.mem (W σ + BitVec.ofNat 64 oBuf0) (tb (msg σ (2 * q))) (64 * nb σ) := fun j hj => by
    have := hd.nb_hi
    rw [← b₁ j hj]
    refine hf₄ _ fun r hr hc => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [add_ofNat] at hc
    rcases hr with rfl | rfl <;> refine not_contains_off (W σ) ?_ ?_ ?_ ?_ hc <;> omega
  -- the compression
  refine WP.seq (WP.mono (hst t₄ hb₄.rd hb₄.wr hb₄.rsp hb₄.rbx hb₄.r15) fun t₅ ⟨e₀, e₁, f₅, r₅, w₅, g₅⟩ => ?_)
  have g₄ : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → t₄.gpr r = s.gpr r := fun r a b c d => by
    rw [k₄.gpr r a b c, g₃ r d, k₁.gpr r a b c]
  have h12₅ : t₅.gpr .r12 = laneP σ (2 * q) := by
    rw [g₅ _ (by decide), g₄ _ (by decide) (by decide) (by decide) (by decide), h12]
  have hrbx₅ : t₅.gpr .rbx = W σ := by rw [g₅ _ (by decide), hb₄.rbx]
  have hw₅ : t₅.wr = σ.wr := by rw [w₅, hb₄.wr]
  have hr₅ : t₅.rd = σ.rd := by rw [r₅, hb₄.rd]
  -- the outputs
  refine WP.block_append (WP.block_append (WP.mono (out_ok hp (L := .r12) (by decide) (k := 2 * q) (by omega)
    (st := oSt0) (by decide) h12₅ hrbx₅ hw₅ hr₅ 4 (Nat.le_refl _)) fun t₆ ⟨g₆, r₆, w₆, c₆, f₆⟩ =>
      Steps.wp_mov fun t₇ u₇ => Steps.wp_add fun t₈ u₈ => WP.block_nil ?_))
  have hm₈ : t₈.mem = t₆.mem := by rw [u₈.mem, u₇.mem]
  have g₈ : ∀ r, r ≠ .rax → r ≠ .rsi → t₈.gpr r = t₅.gpr r := fun r a b => by
    rw [u₈.other r b, u₇.other r b, g₆ r a]
  have hrsi₈ : t₈.gpr .rsi = laneP σ (2 * q + 1) := by
    rw [u₈.gpr, u₇.gpr, u₇.other _ (by decide), g₆ _ (by decide), g₆ _ (by decide), h12₅, g₅ _ (by decide),
      hb₄.r13, laneP_succ]
  refine WP.mono (out_ok hp (L := .rsi) (by decide) (k := 2 * q + 1) (by omega) (st := oSt1) (by decide) hrsi₈
    (by rw [g₈ _ (by decide) (by decide), hrbx₅]) (by rw [u₈.wr, u₇.wr, w₆, hw₅]) (by rw [u₈.rd, u₇.rd, r₆, hr₅])
    4 (Nat.le_refl _)) fun t₉ ⟨g₉, r₉, w₉, c₉, f₉⟩ => ?_
  have f₈ : Frame [⟨laneP σ (2 * q) + BitVec.ofNat 64 48, 16⟩] t₅.mem t₈.mem := by rw [hm₈]; exact f₆
  have g₉' : ∀ r, r ≠ .rax → r ≠ .rsi → t₉.gpr r = t₅.gpr r := fun r a b => by rw [g₉ r a, g₈ r a b]
  -- the frames from `s`
  have fr₁ : ∀ k, k < 4 → 2 * q + 2 ≤ k → ∀ j < str σ, t₉.mem (laneP σ k + BitVec.ofNat 64 j) =
      s.mem (laneP σ k + BitVec.ofNat 64 j) := fun k hk hk' j hj => by
    rw [lane_frame hp f₉ (away_out (by omega) (by omega)) hk hj, lane_frame hp f₈ (away_out (by omega) (by omega)) hk hj,
      lane_frame hp f₅ away_step hk hj, lane_frame hp k₄.frame (away_keeps sl₁) hk hj, hm₃,
      lane_frame hp k₁.frame (away_keeps sl₀) hk hj]
  refine ⟨⟨by rw [r₉, u₈.rd, u₇.rd, r₆, hr₅], by rw [w₉, u₈.wr, u₇.wr, w₆, hw₅],
    by rw [g₉' _ (by decide) (by decide), hrbx₅], by rw [g₉' _ (by decide) (by decide), g₅ _ (by decide), hb₄.r13],
    by rw [g₉' _ (by decide) (by decide), g₅ _ (by decide), hb₄.r14],
    by rw [g₉' _ (by decide) (by decide), g₅ _ (by decide), hb₄.r15],
    by rw [g₉' _ (by decide) (by decide), g₅ _ (by decide), hb₄.rsp], fun i hi => ?_, ?_⟩,
    by rw [g₉' _ (by decide) (by decide), h12₅, h12], fun k hk hk4 j hj => ?_, fun pk hm k hk => ?_⟩
  · rw [← hb₄.saved i hi]
    refine Mem.readW_congr fun j hj => ?_
    rw [add_ofNat, work_frame_out hp (by omega) f₉ (by simp only [oSave, workLen]; omega),
      hm₈, work_frame_out hp (by omega) f₆ (by simp only [oSave, workLen]; omega)]
    refine f₅ _ fun r hr hc => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact not_contains_off (W σ) (by simp only [oSave, oSt0] at hj ⊢; omega)
        (by simp only [oSt0]; omega) (by simp only [oSave]; omega) (by simp only [oSt0]; omega) hc
    · exact not_contains_off (W σ) (by simp only [oSave, oScr] at hj ⊢; omega)
        (by simp only [oScr]; omega) (by simp only [oSave]; omega) (by simp only [oScr]; omega) hc
    · exact hp.stk_work _ hc (Offset.contains_base _ (by simp only [oSave, workLen]; omega)
        (by simp only [oSave]; omega))
  · have F : Frame ([⟨W σ + BitVec.ofNat 64 oSt0, 64⟩, ⟨W σ + BitVec.ofNat 64 oScr, 208⟩, below (σ.gpr .rsp) stk] ++
        [⟨laneP σ (2 * q) + BitVec.ofNat 64 48, 16⟩, ⟨laneP σ (2 * q + 1) + BitVec.ofNat 64 48, 16⟩]) t₄.mem t₉.mem :=
      ((f₅.mono fun r hr => List.mem_append_left _ hr).trans
        (f₈.mono fun r hr => List.mem_append_right _ (by simp at hr ⊢; exact .inl hr))).trans
        (f₉.mono fun r hr => List.mem_append_right _ (by simp at hr ⊢; exact .inr hr))
    refine hb₄.frame.trans (frame_thash4 F fun r hr => ?_)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl) | (rfl | rfl)
    · exact .inl (Offset.sub_base _ (by decide))
    · exact .inl (Offset.sub_base _ (by decide))
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨2 * q, by omega, by rw [outAt_eq hp]⟩)
    · exact .inr (.inr ⟨2 * q + 1, by omega, by rw [outAt_eq hp]⟩)
  · rw [fr₁ k hk4 hk j (by omega)]; exact hlf k (by omega) hk4 j hj
  · by_cases hk' : k < 2 * q
    · rw [out_frame hp f₉ (away_out (by omega) (by omega)) (by omega),
        out_frame hp f₈ (away_out (by omega) (by omega)) (by omega), out_frame hp f₅ away_step (by omega),
        out_frame hp k₄.frame (away_keeps sl₁) (by omega), hm₃, out_frame hp k₁.frame (away_keeps sl₀) (by omega)]
      exact hdn pk hm k hk'
    · rcases (by omega : k = 2 * q ∨ k = 2 * q + 1) with rfl | rfl
      · rw [out_frame hp f₉ (away_out (by omega) (by omega)) (by omega), hm₈, bytes_of_cont hp c₆, ← digest_take16,
          e₀]
        exact lane_out hp c₁' b₁' hm
      · rw [bytes_of_cont hp c₉, ← digest_take16, stateAt_frame_out hp (by omega) f₈ (by decide), e₁]
        exact lane_out hp c₄ b₄ hm

/-! ## The prologue and the epilogue -/

theorem saves_ok (hp : Thash4Pre sha2Fam 16 stk σ) : ∀ i ≤ 6,
    WP isa (.block ((List.range i).map fun i => .store (at_ .r8 (oSave + 8 * i)) (saved.getD i .rbx))) σ
      (fun t => t.gpr = σ.gpr ∧ t.rd = σ.rd ∧ t.wr = σ.wr ∧
        (∀ i' < i, t.mem.readW (W σ + BitVec.ofNat 64 (oSave + 8 * i')) 64 = σ.gpr (saved.getD i' .rbx)) ∧
        Frame [⟨W σ + BitVec.ofNat 64 oSave, 48⟩] σ.mem t.mem) := by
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
    WP isa (.block pro) σ (fun t => Base σ stk t ∧ t.gpr .r12 = laneP σ 0 ∧ LanesFrom σ 0 t ∧ Done σ 0 t) := by
  have hd := dims hp
  have hW := hd.work_fit
  have hl := hd.len_hi
  refine WP.block_append (WP.mono (saves_ok hp 6 (Nat.le_refl _)) fun t ⟨g, r, w, b, f⟩ => ?_)
  refine Steps.wp_mov fun t₁ u₁ => Steps.wp_mov fun t₂ u₂ => Steps.wp_mov fun t₃ u₃ => Steps.wp_mov fun t₄ u₄ =>
    Steps.wp_mov fun t₅ u₅ => Steps.wp_addi fun t₆ u₆ => wp_shr (by omega) (by omega) fun t₇ u₇ => WP.block_nil ?_
  have hm : t₇.mem = t.mem := by rw [u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  have hf : Frame (thash4Changes 16 stk σ) σ.mem t₇.mem := by
    rw [hm]; exact frame_thash4 f fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact .inl (Offset.sub_base _ (by decide))
  refine ⟨⟨by rw [u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd, r],
    by rw [u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, w],
    by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, g],
    by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), g],
    by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr,
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), g],
    ?_,
    by rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), g],
    by rw [hm]; exact fun i hi => b i hi, hf⟩, ?_, fun k _ _ j hj => ?_, fun _ _ k hk => absurd hk (Nat.not_lt_zero _)⟩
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

theorem epi_eq : epi = [.mov .r15 (.mem (at_ .rbx (oSave + 8 * 5))), .mov .r14 (.mem (at_ .rbx (oSave + 8 * 4))),
    .mov .r13 (.mem (at_ .rbx (oSave + 8 * 3))), .mov .r12 (.mem (at_ .rbx (oSave + 8 * 2))),
    .mov .rbp (.mem (at_ .rbx (oSave + 8 * 1))), .mov .rbx (.mem (at_ .rbx (oSave + 8 * 0)))] := rfl

theorem epi_ok (hp : Thash4Pre sha2Fam 16 stk σ) {t : State} (hb : Base σ stk t) :
    WP isa (.block epi) t (fun u => u.mem = t.mem ∧ ∀ r ∈ calleeSaved, u.gpr r = σ.gpr r) := by
  have hW := (dims hp).work_fit
  have o : oSave = 1344 := rfl
  have hin : ∀ i < 6, InRegions (t.rd ++ t.wr) (W σ + BitVec.ofNat 64 (oSave + 8 * i)) 8 := fun i hi => by
    rw [hb.rd, hb.wr]; exact rw_work hp rfl (by simp only [workLen]; omega)
  rw [epi_eq]
  refine Steps.wp_movm (by rw [ea_at, hb.rbx]) (hin 5 (by decide)) fun t₁ u₁ => ?_
  refine Steps.wp_movm (by rw [ea_at, u₁.other _ (by decide), hb.rbx])
    (by rw [u₁.rd, u₁.wr]; exact hin 4 (by decide)) fun t₂ u₂ => ?_
  refine Steps.wp_movm (by rw [ea_at, u₂.other _ (by decide), u₁.other _ (by decide), hb.rbx])
    (by rw [u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact hin 3 (by decide)) fun t₃ u₃ => ?_
  refine Steps.wp_movm (by rw [ea_at, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hb.rbx])
    (by rw [u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact hin 2 (by decide)) fun t₄ u₄ => ?_
  refine Steps.wp_movm (by rw [ea_at, u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), hb.rbx])
    (by rw [u₄.rd, u₄.wr, u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact hin 1 (by decide)) fun t₅ u₅ => ?_
  refine Steps.wp_movm (by rw [ea_at, u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), hb.rbx])
    (by rw [u₅.rd, u₅.wr, u₄.rd, u₄.wr, u₃.rd, u₃.wr, u₂.rd, u₂.wr, u₁.rd, u₁.wr]; exact hin 0 (by decide))
    fun t₆ u₆ => WP.block_nil ⟨by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem], fun r hr => ?_⟩
  have m₅ : t₅.mem = t.mem := by rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [u₆.gpr, m₅, hb.saved 0 (by decide)]; rfl
  · rw [u₆.other _ (by decide), u₅.gpr, u₄.mem, u₃.mem, u₂.mem, u₁.mem, hb.saved 1 (by decide)]; rfl
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), hb.rsp]
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, u₃.mem, u₂.mem, u₁.mem, hb.saved 2 (by decide)]; rfl
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, u₂.mem, u₁.mem,
      hb.saved 3 (by decide)]; rfl
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr,
      u₁.mem, hb.saved 4 (by decide)]; rfl
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.gpr, hb.saved 5 (by decide)]; rfl

/-! ## `thash4` -/

theorem correct (hp : Thash4Pre sha2Fam 16 stk σ) {step : Prog isa} (hst : StepOk σ step stk) :
    WP isa (thash4 step) σ (fun s' =>
      (∀ pk, MidTable pk σ.mem (σ.gpr .r8) → ∀ k < 4, Spec.Sha3.bytesAt s'.mem (outAt σ k) 16 = sha2Th pk (msg σ k) 16) ∧
      Frame (thash4Changes 16 stk σ) σ.mem s'.mem ∧ ∀ r ∈ calleeSaved, s'.gpr r = σ.gpr r) := by
  simp only [thash4]
  refine WP.seq (WP.mono (pro_ok hp) fun t₀ ⟨b₀, h₀, l₀, d₀⟩ => ?_)
  refine WP.seq (WP.mono (pair_ok hp hst (q := 0) (by decide) b₀ h₀ l₀ d₀) fun t₁ ⟨b₁, h₁, l₁, d₁⟩ => ?_)
  refine WP.seq (Steps.wp_add fun t₂ u₂ => Steps.wp_add fun t₃ u₃ => WP.block_nil ?_)
  have g₃ : ∀ r, r ≠ .r12 → t₃.gpr r = t₁.gpr r := fun r h => by rw [u₃.other r h, u₂.other r h]
  have hm₃ : t₃.mem = t₁.mem := by rw [u₃.mem, u₂.mem]
  have b₃ : Base σ stk t₃ := ⟨by rw [u₃.rd, u₂.rd, b₁.rd], by rw [u₃.wr, u₂.wr, b₁.wr],
    by rw [g₃ _ (by decide), b₁.rbx], by rw [g₃ _ (by decide), b₁.r13], by rw [g₃ _ (by decide), b₁.r14],
    by rw [g₃ _ (by decide), b₁.r15], by rw [g₃ _ (by decide), b₁.rsp], by rw [hm₃]; exact b₁.saved,
    by rw [hm₃]; exact b₁.frame⟩
  have h₃ : t₃.gpr .r12 = laneP σ (2 * 1) := by
    rw [u₃.gpr, u₂.gpr, u₂.other _ (by decide), h₁, h₀, b₁.r13, show 2 * 1 = 0 + 1 + 1 from rfl, laneP_succ,
      laneP_succ]
  refine WP.seq (WP.mono (pair_ok hp hst (q := 1) (by decide) b₃ h₃ (by rw [LanesFrom, hm₃]; exact l₁)
    (by rw [Done, hm₃]; exact d₁)) fun t₄ ⟨b₄, _, _, d₄⟩ => ?_)
  refine WP.mono (epi_ok hp b₄) fun t₅ ⟨m₅, c₅⟩ => ⟨fun pk hm k hk => ?_, by rw [m₅]; exact b₄.frame, c₅⟩
  rw [m₅]; exact d₄ pk hm k hk

end VG.Proof.SlhDsa.X86_64.Thash4Sha2
