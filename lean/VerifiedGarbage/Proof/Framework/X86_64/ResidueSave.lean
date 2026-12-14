module

public import VerifiedGarbage.Proof.Framework.X86_64.ResidueTaintSound
public import VerifiedGarbage.Proof.Framework.X86_64.TaintSave
import VerifiedGarbage.Proof.Framework.X86_64.Inline
import VerifiedGarbage.Proof.Framework.X86_64.Frame
import VerifiedGarbage.Proof.Framework.Offset

/-!
# Frames that save registers, in the residue analysis (x86-64)

Scratch module: `saveF` and `restoreF` and their soundness, to be merged
into `ResidueTaint.lean` and `ResidueTaintSound.lean`.
-/

@[expose] public section

namespace VG.X86_64.RTaint

open VG.X86_64 VG.X86_64.Taint

/-- The base taint after the push of a frame that saves registers: a region
of no bytes at the head of the writable regions. -/
def saveT (t : Taint.T) : Taint.T :=
  { t with
    lens := 0 :: t.lens
    bases := (kill t .rsp).map fun p => (p.1, p.2.1 + 1, p.2.2)
    slots := []
    lo := .empty }

/-- The push of a frame that saves `rs`: its `8 * rs.length` bytes, below
the stack pointer, are window bytes outside every writable region, which
`sec` lists unless every register of `rs` is public. -/
def saveF (τ : FT) (rs : List Reg) : Option FT :=
  if τ.ok && decide (8 * rs.length ≤ τ.room) then
    some ⟨true, saveT τ.t, τ.nfr + 1, τ.depth + 8 * rs.length, τ.room - 8 * rs.length,
      if rs.all (pub τ.t) then τ.sec else bset τ.sec (τ.room - 8 * rs.length) (8 * rs.length),
      τ.ras, τ.ub.filter (·.1 != .rsp), none, τ.mb.map fun e => (e.1 + 1, e.2.1, e.2.2.1 + 1, e.2.2.2),
      τ.room :: τ.fw, τ.an, τ.sa, τ.sp.map fun e => (e.1, e.2.1 + 1, e.2.2), 0 :: τ.pb⟩
  else none

/-- The pop of a frame that saves `rs`: the frame's bytes keep what `sec`
says of them. The frames under it must lie above its bytes. -/
def restoreF (τ : FT) (rs : List Reg) : Option FT :=
  if τ.ok && decide (1 ≤ τ.nfr) && τ.t.lens.head? == some 0 && τ.fw.head? == some (τ.room + 8 * rs.length) &&
      decide (8 * rs.length ≤ τ.depth) && decide (τ.nfr ≤ τ.fw.length) &&
      τ.fw.tail.all (fun a => decide (τ.room + 8 * rs.length ≤ a) && decide (a ≤ τ.room + τ.depth)) &&
      τ.ras.all (fun j => decide (τ.room + 8 * rs.length ≤ j)) then
    some ⟨true, restoreT τ.t rs, τ.nfr - 1, τ.depth - 8 * rs.length, τ.room + 8 * rs.length, τ.sec, τ.ras,
      τ.ub.filter (fun p => p.1 != .rsp && !rs.contains p.1), none,
      τ.mb.filterMap (fun e => if e.1 = 0 ∨ e.2.2.1 = 0 then none else some (e.1 - 1, e.2.1, e.2.2.1 - 1, e.2.2.2)),
      τ.fw.tail, τ.an, τ.sa, τ.sp.filterMap (fun e => if e.2.1 = 0 then none else some (e.1, e.2.1 - 1, e.2.2)),
      τ.pb.tail⟩
  else none

/-! ## What the pushes and pops of registers do -/

/-- `push r` for each of `rs` changes no byte outside the `8 * rs.length`
bytes below the stack pointer. -/
theorem pushRegs_out (rs : List Reg) : ∀ (s : State), 8 * rs.length ≤ (s.gpr .rsp).toNat → ∀ x,
    ¬ (x - (s.gpr .rsp - BitVec.ofNat 64 (8 * rs.length))).toNat < 8 * rs.length →
      (pushRegs s rs).mem x = s.mem x := by
  induction rs with
  | nil => intro s _ x _; rfl
  | cons r rs ih =>
    intro s hn x hx
    simp only [List.length_cons] at hn hx
    have hlt := (s.gpr .rsp).isLt
    let t : State := { s.setReg .rsp (s.gpr .rsp - 8) with mem := s.mem.writeW (s.gpr .rsp - 8) (s.gpr r) }
    have h8 : (8 : Addr) = BitVec.ofNat 64 8 := rfl
    have ht : t.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 8 := by simp [t, State.setReg]
    have hT : (t.gpr .rsp).toNat = (s.gpr .rsp).toNat - 8 := by rw [ht]; exact toNat_sub_ofNat _ (by omega_using [hn])
    have hB : t.gpr .rsp - BitVec.ofNat 64 (8 * rs.length) = s.gpr .rsp - BitVec.ofNat 64 (8 * (rs.length + 1)) := by
      rw [ht, BitVec.sub_sub, ← BitVec.ofNat_add, show 8 + 8 * rs.length = 8 * (rs.length + 1) by omega_using []]
    show (pushRegs t rs).mem x = s.mem x
    rw [ih t (by rw [hT]; omega_using [hn]) x (by rw [hB]; omega_using [hx])]
    show s.mem.writeW (s.gpr .rsp - 8) (s.gpr r) x = s.mem x
    simp only [Mem.writeW, Mem.write]
    split
    · rename_i h
      exfalso
      rw [h8, Offset.sub_ofNat_eq (s.gpr .rsp) (show 8 ≤ 8 * (rs.length + 1) by omega_using [])] at h
      rw [Offset.lt_iff x _ (by omega_using [hn, hlt])] at h
      omega_using [h, hx]
    · rfl

/-- Two pushes of the same registers, at the same stack pointer, leave memories
that agree wherever the memories did. -/
theorem pushRegs_congr (rs : List Reg) (hrs : .rsp ∉ rs) : ∀ (s₁ s₂ : State), s₁.gpr .rsp = s₂.gpr .rsp →
    (∀ r ∈ rs, s₁.gpr r = s₂.gpr r) → ∀ x, s₁.mem x = s₂.mem x →
      (pushRegs s₁ rs).mem x = (pushRegs s₂ rs).mem x := by
  induction rs with
  | nil => intro _ _ _ _ _ h; exact h
  | cons r rs ih =>
    intro s₁ s₂ hsp hr x hx
    simp only [List.mem_cons, not_or] at hrs
    let t₁ : State := { s₁.setReg .rsp (s₁.gpr .rsp - 8) with mem := s₁.mem.writeW (s₁.gpr .rsp - 8) (s₁.gpr r) }
    let t₂ : State := { s₂.setReg .rsp (s₂.gpr .rsp - 8) with mem := s₂.mem.writeW (s₂.gpr .rsp - 8) (s₂.gpr r) }
    show (pushRegs t₁ rs).mem x = (pushRegs t₂ rs).mem x
    refine ih hrs.2 t₁ t₂ (by simp [t₁, t₂, State.setReg, hsp]) (fun q hq => ?_) x ?_
    · have hq' : q ≠ .rsp := fun h => hrs.2 (h ▸ hq)
      simp only [t₁, t₂, State.setReg, hq', ↓reduceIte]
      exact hr q (List.mem_cons_of_mem _ hq)
    · show s₁.mem.writeW (s₁.gpr .rsp - 8) (s₁.gpr r) x = s₂.mem.writeW (s₂.gpr .rsp - 8) (s₂.gpr r) x
      rw [hsp, hr r List.mem_cons_self]
      exact writeW_same _ (.inr hx)

/-- What the push of a frame that saves `rs` does to the state. -/
structure SaveFx (rs : List Reg) (s s' : State) : Prop where
  sp : s'.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (8 * rs.length)
  gpr : ∀ r, r ≠ .rsp → s'.gpr r = s.gpr r
  flags : s'.cf = s.cf ∧ s'.zf = s.zf ∧ s'.sf = s.sf ∧ s'.of = s.of
  xmm : s'.xmm = s.xmm
  kreg : s'.kreg = s.kreg
  unk : s'.unknowns = s.unknowns
  wr : s'.wr = ⟨s.gpr .rsp, 0⟩ :: s.wr
  room : 8 * rs.length ≤ (s.gpr .rsp).toNat
  rsp : .rsp ∉ rs
  mem : s'.mem = (pushRegs s rs).mem
  out : ∀ x, ¬ (x - (s.gpr .rsp - BitVec.ofNat 64 (8 * rs.length))).toNat < 8 * rs.length → s'.mem x = s.mem x

theorem saveFx {rs : List Reg} {s s' : State} (h : isa.push (.save rs) s = some s') : SaveFx rs s s' := by
  simp only [isa, push] at h
  split at h <;> [rename_i hc; cases h]
  cases h
  obtain ⟨-, -, sp, g⟩ := pushRegs_eq s rs
  have sh := pushRegs_shape' s rs
  refine ⟨sp, g, ?_, ?_, ?_, ?_, rfl, hc.2.2.2, hc.2.2.1, rfl, pushRegs_out rs s hc.2.2.2⟩ <;> rw [sh] <;>
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- What the pop of a frame that saves `rs` does to the state. -/
structure RestoreFx (rs : List Reg) (s s' : State) : Prop where
  head : s.wr = ⟨s.gpr .rsp + BitVec.ofNat 64 (8 * rs.length), 0⟩ :: s'.wr
  sp : s'.gpr .rsp = s.gpr .rsp + BitVec.ofNat 64 (8 * rs.length)
  gpr : ∀ r, r ≠ .rsp → r ∉ rs → s'.gpr r = s.gpr r
  flags : s'.cf = s.cf ∧ s'.zf = s.zf ∧ s'.sf = s.sf ∧ s'.of = s.of
  xmm : s'.xmm = s.xmm
  kreg : s'.kreg = s.kreg
  unk : s'.unknowns = fun m => s.unknowns (m + 2 * rs.length)
  mem : s'.mem = lose s.mem (s.gpr .rsp) (8 * rs.length) s.unknowns
  top : (s.gpr .rsp).toNat + 8 * rs.length ≤ 2 ^ 64

theorem restoreFx {rs : List Reg} {a s s' : State} (h : isa.pop (.restore rs) a s = some s') :
    RestoreFx rs s s' := by
  simp only [isa, pop] at h
  split at h <;> [rename_i hc; cases h]
  cases h
  obtain ⟨-, -, htop, hsp, hwr, hhd⟩ := hc
  obtain ⟨-, -, sp, g⟩ := popRegs_eq s rs.reverse
  have sh := popRegs_shape' s rs.reverse
  refine ⟨?_, by rw [sp, List.length_reverse], fun r h1 h2 => g r h1 fun h => h2 (List.mem_reverse.mp h), ?_, ?_, ?_,
    rfl, rfl, by rw [hsp]; exact htop⟩
  · show s.wr = _ :: s.wr.tail
    rw [hwr]
    cases hw : a.wr with
    | nil => rw [hw] at hhd; cases hhd
    | cons r l => rw [hw] at hhd; cases hhd; rw [hsp]; rfl
  all_goals (rw [sh]; try exact ⟨rfl, rfl, rfl, rfl⟩)

/-- A region of a frame within `[p, p + d)` whose base is `e ≥ n` bytes above
`p` misses `[p, p + n)`. -/
theorem disjoint_above {r : Region} {p : Addr} {d e n : Nat} (hs : Region.Sub r ⟨p, d⟩)
    (hb : r.base = p + BitVec.ofNat 64 e) (hn : n ≤ e) (he : e < 2 ^ 64) (hd : p.toNat + d < 2 ^ 64) :
    Region.Disjoint r ⟨p, n⟩ := by
  intro a ha hc
  simp only [Region.Contains] at ha hc
  have hca := Offset.toNat_sub_add a p (d := e) he
  rw [← hb] at hca
  have hap := (a - p).isLt
  -- `a` is `2 ^ 64 - e + (a - p)` bytes into the region, so the region holds `p - 1`.
  rw [Nat.mod_eq_of_lt (by omega_using [hc, hn])] at hca
  have hy : r.Contains (p + BitVec.ofNat 64 (2 ^ 64 - 1)) 1 := by
    simp only [Region.Contains]
    rw [hb, Offset.sub_toNat p (by omega_using [hn, hc, he]) (by omega_using [])]
    omega_using [ha, hca, hc, hn]
  have := hs _ hy
  simp only [Region.Contains] at this
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at this
  omega_using [this, hd]

/-! ## Soundness of the push -/

theorem saveF_sound {τ τ' : FT} {rs : List Reg} {s₁ s₂ s₁' s₂' : State} (ha : Agree τ s₁ s₂)
    (hs : saveF τ rs = some τ') (e₁ : isa.push (.save rs) s₁ = some s₁')
    (e₂ : isa.push (.save rs) s₂ = some s₂') : Agree τ' s₁' s₂' := by
  simp only [saveF] at hs
  split at hs <;> [rename_i hc; cases hs]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hok, hbr⟩ := hc
  cases hs
  have inv := ha hok
  refine fun _ => ?_
  have c₁ := saveFx e₁
  have c₂ := saveFx e₂
  have hroom := inv.room
  have htop := inv.top
  have hsh₁ : s₁'.gpr .rsp - BitVec.ofNat 64 (τ.room - 8 * rs.length) = s₁.gpr .rsp - BitVec.ofNat 64 τ.room := by
    rw [c₁.sp]; exact addr_sub_sub _ hbr
  have hsh₂ : s₂'.gpr .rsp - BitVec.ofNat 64 (τ.room - 8 * rs.length) = s₂.gpr .rsp - BitVec.ofNat 64 τ.room := by
    rw [c₂.sp]; exact addr_sub_sub _ hbr
  have hrb : (s₁.gpr .rsp - BitVec.ofNat 64 (8 * rs.length)).toNat = (s₁.gpr .rsp).toNat - 8 * rs.length :=
    toNat_sub_ofNat _ (by omega_using [hbr, hroom])
  have hwab : ∀ k, wa s₁ τ (τ.room - 8 * rs.length + k) =
      s₁.gpr .rsp - BitVec.ofNat 64 (8 * rs.length) + BitVec.ofNat 64 k := fun k => by
    simp only [wa, wb]
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← Offset.sub_ofNat_eq _ hbr]
  have hwb : wa s₁ τ (τ.room - 8 * rs.length) = s₁.gpr .rsp - BitVec.ofNat 64 (8 * rs.length) := by
    have := hwab 0
    simp only [Nat.add_zero, BitVec.add_zero] at this
    exact this
  have hr0 : region s₁' 0 = ⟨s₁.gpr .rsp, 0⟩ := region_cons_zero c₁.wr
  have hrs : ∀ i, region s₁' (i + 1) = region s₁ i := fun i => region_cons_succ c₁.wr i
  have hrs₂ : ∀ i, region s₂' (i + 1) = region s₂ i := fun i => region_cons_succ c₂.wr i
  have hba : ∀ i k, byteAddr s₁' (i + 1) k = byteAddr s₁ i k := fun i k => by simp only [byteAddr, hrs]
  have hba₂ : ∀ i k, byteAddr s₂' (i + 1) k = byteAddr s₂ i k := fun i k => by simp only [byteAddr, hrs₂]
  have hwr₂ : s₂'.wr = s₁'.wr := by rw [c₁.wr, c₂.wr, inv.rsp, inv.wr]
  obtain ⟨hF, hP, hB⟩ := wr_facts inv
  -- A region of no bytes.
  have hnil : ∀ (b x : Addr), ¬ (⟨b, 0⟩ : Region).Contains x 1 := fun b x h => by
    simp only [Region.Contains] at h; omega_using [h]
  -- Each run's memory is as it was outside the bytes the push stores.
  have hR₁ : ∀ y, (∃ r ∈ s₁.wr, r.Contains y 1) → s₁'.mem y = s₁.mem y := by
    rintro y ⟨r, hr, hc⟩
    exact c₁.out y fun h => below_free' inv hbr y h r hr hc
  have hR₂ : ∀ y, (∃ r ∈ s₁.wr, r.Contains y 1) → s₂'.mem y = s₂.mem y := by
    rintro y ⟨r, hr, hc⟩
    exact c₂.out y fun h => below_free' inv hbr y (by rw [inv.rsp]; exact h) r hr hc
  have hA₁ : ∀ k < τ.an, s₁'.mem (aa s₁ τ k) = s₁.mem (aa s₁ τ k) := fun k hk => c₁.out _ (by
    rw [← hwb]
    exact aa_sep hroom (inv.aTop (by omega_using [hk])) hk (by omega_using [hbr]))
  have hA₂ : ∀ k < τ.an, s₂'.mem (aa s₁ τ k) = s₂.mem (aa s₁ τ k) := fun k hk => c₂.out _ (by
    rw [← inv.rsp, ← hwb]
    exact aa_sep hroom (inv.aTop (by omega_using [hk])) hk (by omega_using [hbr]))
  -- A byte of a region the base analysis knows.
  have hbyte : ∀ {i k : Nat}, k < τ.t.lens.getD i 0 → ∃ r ∈ s₁.wr, r.Contains (byteAddr s₁ i k) 1 := by
    intro i k hk
    obtain ⟨h1, h2⟩ := byte_in inv.base.wf₁ hk
    exact ⟨_, h1, h2⟩
  have hbase : Taint.Agree (saveT τ.t) s₁' s₂' := by
    have wf : ∀ {s s' : State}, SaveFx rs s s' → s.gpr .rsp = s₁.gpr .rsp → s.wr = s₁.wr → Wf τ.t s →
        Wf (saveT τ.t) s' := by
      intro s s' c hsp hwr hw
      refine ⟨fun _ => ?_, fun p hp => ?_⟩
      · rw [c.wr, hsp, hwr]
        exact ⟨.cons (Nat.zero_le _) hF, List.pairwise_cons.mpr ⟨fun r _ x hx => absurd hx (hnil _ x), hP⟩,
          fun r hr => by
            rcases List.mem_cons.mp hr with rfl | hr
            · show 0 ≤ 2 ^ 64; omega_using []
            · exact hB r hr⟩
      · simp only [saveT, List.mem_map] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        simp only [kill, List.mem_filter, bne_iff_ne, ne_eq] at hq
        simp only [region_cons_succ c.wr, c.gpr _ hq.2, hw.2 q hq.1]
        rfl
    refine ⟨⟨fun r hr => ?_, fun hf => ?_⟩, fun _ => hwr₂.symm, wf c₁ rfl rfl inv.base.wf₁,
      wf c₂ inv.rsp.symm inv.wr.symm inv.base.wf₂, (fun _ h => by cases h), (fun _ h => by cases h), noLo,
      fun r hr => by rw [c₁.xmm, c₂.xmm]; exact inv.base.xr r hr, fun k hk => by
        rw [c₁.kreg, c₂.kreg]; exact inv.base.kr k hk⟩
    · by_cases h : r = .rsp
      · subst h; rw [c₁.sp, c₂.sp, inv.rsp]
      · rw [c₁.gpr r h, c₂.gpr r h]; exact inv.base.rf.1 r hr
    · rw [c₁.flags.1, c₂.flags.1, c₁.flags.2.1, c₂.flags.2.1, c₁.flags.2.2.1, c₂.flags.2.2.1,
        c₁.flags.2.2.2, c₂.flags.2.2.2]
      exact inv.base.rf.2 hf
  have haa₁ : ∀ τ' : FT, τ'.room = τ.room - 8 * rs.length → τ'.depth = τ.depth + 8 * rs.length →
      aa s₁' τ' = aa s₁ τ :=
    fun τ' h1 h2 => aa_shift (by rw [h1]; exact hsh₁) (by rw [h1, h2]; omega_using [hbr])
  have haa₂ : ∀ τ' : FT, τ'.room = τ.room - 8 * rs.length → τ'.depth = τ.depth + 8 * rs.length →
      aa s₂' τ' = aa s₂ τ :=
    fun τ' h1 h2 => aa_shift (by rw [h1]; exact hsh₂) (by rw [h1, h2]; omega_using [hbr])
  refine ⟨hbase, by rw [c₁.sp, c₂.sp, inv.rsp], by rw [c₁.unk, c₂.unk, inv.unk], hwr₂.symm,
    fun h => by simp [saveT] at h, by rw [c₁.wr]; simp only [List.length_cons]; have := inv.nfr; omega_using [this],
    ?_, ?_, ?_, ?_, ?_, inv.rasSorted, ?_, ?_, ?_, ?_, ?_, ?_,
    fun h => by dsimp only at h ⊢; rw [c₁.sp, hrb]; have := inv.aTop h; omega_using [hbr, hroom, this],
    aFree_of (haa₁ _ rfl rfl) rfl ?_, inv.saFit,
    sa_keep inv hA₁ hA₂ (haa₁ _ rfl rfl) (haa₂ _ rfl rfl) rfl,
    fun e he => by
      simp only [List.mem_map] at he
      obtain ⟨e, he, rfl⟩ := he
      exact inv.spFit e he, ?_⟩
  rotate_right
  · -- The public bytes: none of the new region, and the others'.
    intro i k hk
    dsimp only at hk
    cases i with
    | zero => rw [pbGet_cons_zero, Nat.zero_testBit] at hk; cases hk
    | succ i =>
      rw [pbGet_cons_succ] at hk
      obtain ⟨h1, h2⟩ := inv.pb i k hk
      refine ⟨by simp only [saveT, List.getD_cons_succ]; exact h1, ?_⟩
      have hb2 : byteAddr s₂ i k = byteAddr s₁ i k := byteAddr_wr inv.wr.symm i k
      have hy := hbyte h1
      rw [hba, hba₂, hR₁ _ hy, hb2, hR₂ _ hy]
      rw [hb2] at h2
      exact h2
  · dsimp only; rw [c₁.sp]; omega_using [hroom, hrb]
  · dsimp only; rw [c₁.sp]; omega_using [hbr, hroom, htop, hrb]
  · intro i hi
    dsimp only at hi ⊢
    rw [c₁.sp]
    cases i with
    | zero => rw [hr0]; exact fun x hx => absurd hx (hnil _ x)
    | succ i => rw [hrs]; exact Region.sub_trans (inv.frames i (by omega_using [hi])) (sub_down _ _ τ.depth)
  · intro i h₁ h₂
    dsimp only at h₁
    rw [c₁.wr, List.length_cons] at h₂
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega_using [h₁]⟩
    have := inv.others i (by omega_using [h₁]) (by omega_using [h₂])
    simp only [wb] at this ⊢
    rw [hrs, hsh₁, show τ.room - 8 * rs.length + (τ.depth + 8 * rs.length) = τ.room + τ.depth by omega_using [hbr]]
    exact this
  · intro j hj
    dsimp only at hj ⊢
    have := inv.rasIn j hj; omega_using [this]
  · intro j hj i hi
    dsimp only at hj hi
    cases i with
    | zero => rw [hr0]; exact fun x hx => absurd hx (hnil _ x)
    | succ i =>
      simp only [raSlot, wa, wb]
      rw [hsh₁, hrs]; exact inv.rasFr j hj i (by omega_using [hi])
  · -- The bytes outside writable regions: the pushed ones are listed in `sec`
    -- unless the registers are public.
    intro j hj hn hw
    dsimp only at hj hn
    have hwa₁ : wa s₁' ⟨true, saveT τ.t, τ.nfr + 1, τ.depth + 8 * rs.length, τ.room - 8 * rs.length,
        if rs.all (pub τ.t) then τ.sec else bset τ.sec (τ.room - 8 * rs.length) (8 * rs.length),
        τ.ras, τ.ub.filter (·.1 != .rsp), none, τ.mb.map fun e => (e.1 + 1, e.2.1, e.2.2.1 + 1, e.2.2.2),
        τ.room :: τ.fw, τ.an, τ.sa, τ.sp.map fun e => (e.1, e.2.1 + 1, e.2.2), 0 :: τ.pb⟩ = wa s₁ τ :=
      wa_shift hsh₁
    have hwa₂ : wa s₂' ⟨true, saveT τ.t, τ.nfr + 1, τ.depth + 8 * rs.length, τ.room - 8 * rs.length,
        if rs.all (pub τ.t) then τ.sec else bset τ.sec (τ.room - 8 * rs.length) (8 * rs.length),
        τ.ras, τ.ub.filter (·.1 != .rsp), none, τ.mb.map fun e => (e.1 + 1, e.2.1, e.2.2.1 + 1, e.2.2.2),
        τ.room :: τ.fw, τ.an, τ.sa, τ.sp.map fun e => (e.1, e.2.1 + 1, e.2.2), 0 :: τ.pb⟩ = wa s₂ τ :=
      wa_shift hsh₂
    rw [hwa₁] at hw
    rw [hwa₁, hwa₂, ← wa_eq inv.rsp]
    have hw' : ∀ r ∈ s₁.wr, ¬ r.Contains (wa s₁ τ j) 1 := fun r hr => hw r (by rw [c₁.wr]; exact List.mem_cons_of_mem _ hr)
    have hns : ¬ InSec τ.sec j := by
      intro h; apply hn
      split
      · exact h
      · unfold InSec at h ⊢; rw [testBit_bset, h, Bool.true_or]
    have hj' : j < τ.room + τ.depth := by omega_using [hbr, hj]
    have hd := inv.dead j hj' hns hw'
    rw [← wa_eq inv.rsp] at hd
    by_cases hin : τ.room - 8 * rs.length ≤ j ∧ j < τ.room
    · -- A byte the push stores: the registers are public.
      have hp : rs.all (pub τ.t) = true := by
        by_contra hp
        apply hn
        simp only [hp, ↓reduceIte]
        unfold InSec
        rw [testBit_bset, decide_eq_true hin.1, decide_eq_true (show j < τ.room - 8 * rs.length + 8 * rs.length by
          omega_using [hin, hbr]), Bool.and_true, Bool.or_true]
      rw [c₁.mem, c₂.mem]
      exact pushRegs_congr rs c₁.rsp s₁ s₂ inv.rsp
        (fun r hr => inv.base.reg (List.all_eq_true.mp hp r hr)) _ hd
    · -- A byte the push leaves.
      have hout : ¬ (wa s₁ τ j - (s₁.gpr .rsp - BitVec.ofNat 64 (8 * rs.length))).toNat < 8 * rs.length := by
        rw [← hwb]
        simp only [wa]
        rw [Offset.sub_toNat' _ (by omega_using [hroom, htop]) (by omega_using [hj', hroom, htop])]
        split <;> rename_i hc <;> omega_using [hc, hin, hbr, hroom, htop, hj']
      rw [c₁.out _ hout, c₂.out _ (by rw [← inv.rsp]; exact hout)]
      exact hd
  · intro e he
    simp only [List.mem_map] at he
    obtain ⟨e, he, rfl⟩ := he
    simp only [saveT, List.getD_cons_succ]
    exact inv.mbFit e he
  · refine ⟨fun p hp => ?_, fun _ _ h => (by cases h), fun e he => ?_, sp_of (haa₁ _ rfl rfl) fun e he => ?_⟩
    · simp only [List.mem_filter, bne_iff_ne, ne_eq] at hp
      rw [c₁.gpr _ hp.2]; exact inv.one₁.ub p hp.1
    · simp only [List.mem_map] at he
      obtain ⟨e, he, rfl⟩ := he
      simp only [hba, hrs]
      rw [← inv.one₁.mb e he]
      apply Mem.readW_congr
      intro j hj
      simp only [Nat.reduceDiv] at hj
      rw [byteAddr_add]
      exact hR₁ _ (hbyte (by have := inv.mbFit e he; omega_using [hj, this]))
    · simp only [List.mem_map] at he
      obtain ⟨e, he, rfl⟩ := he
      rw [hrs, ← inv.one₁.sp e he]
      apply Mem.readW_congr
      intro j hj
      simp only [Nat.reduceDiv] at hj
      rw [aa_add]
      exact hA₁ _ (by have := inv.spFit e he; omega_using [hj, this])
  · refine ⟨fun p hp => ?_, fun _ _ h => (by cases h), fun e he => ?_, sp_of (haa₂ _ rfl rfl) fun e he => ?_⟩
    · simp only [List.mem_filter, bne_iff_ne, ne_eq] at hp
      rw [c₂.gpr _ hp.2]; exact inv.one₂.ub p hp.1
    · simp only [List.mem_map] at he
      obtain ⟨e, he, rfl⟩ := he
      simp only [hba₂, hrs₂]
      rw [← inv.one₂.mb e he]
      apply Mem.readW_congr
      intro j hj
      simp only [Nat.reduceDiv] at hj
      rw [byteAddr_add, ← byteAddr_wr inv.wr]
      exact hR₂ _ (hbyte (by have := inv.mbFit e he; omega_using [hj, this]))
    · simp only [List.mem_map] at he
      obtain ⟨e, he, rfl⟩ := he
      rw [hrs₂, ← inv.one₂.sp e he]
      apply Mem.readW_congr
      intro j hj
      simp only [Nat.reduceDiv] at hj
      rw [aa_add, ← aa_eq inv.rsp]
      exact hA₂ _ (by have := inv.spFit e he; omega_using [hj, this])
  · intro i hi
    simp only [wa, wb]
    rw [hsh₁]
    cases i with
    | zero =>
      rw [hr0, List.getElem_cons_zero]
      simp only [BitVec.sub_add_cancel]
    | succ i => rw [hrs, List.getElem_cons_succ]; exact inv.fw i (Nat.lt_of_succ_lt_succ hi)
  · intro k hk r hr
    rw [c₁.wr] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hnil _ _
    · exact inv.aFree k hk r hr

/-! ## Soundness of the pop -/

theorem restoreF_sound {τ τ' : FT} {rs : List Reg} {a₁ a₂ b₁ b₂ c₁ c₂ : State} (ha : Agree τ b₁ b₂)
    (hs : restoreF τ rs = some τ') (e₁ : isa.pop (.restore rs) a₁ b₁ = some c₁)
    (e₂ : isa.pop (.restore rs) a₂ b₂ = some c₂) : Agree τ' c₁ c₂ := by
  simp only [restoreF] at hs
  split at hs <;> [rename_i hc; cases hs]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hok, hn1⟩, hhd⟩, hfw0⟩, hbd⟩, hnfw⟩, hfwt⟩, hras⟩ := hc
  cases hs
  have inv := ha hok
  refine fun _ => ?_
  have c₁' := restoreFx e₁
  have c₂' := restoreFx e₂
  have hroom := inv.room
  have htop := inv.top
  obtain ⟨hF, hP, hB⟩ := wr_facts inv
  obtain ⟨lt, hlt⟩ : ∃ lt, τ.t.lens = 0 :: lt := by
    cases h : τ.t.lens with
    | nil => rw [h] at hhd; cases hhd
    | cons x lt => rw [h] at hhd; cases hhd; exact ⟨lt, rfl⟩
  have hw1 := c₁'.head
  have hsh₁ : c₁.gpr .rsp - BitVec.ofNat 64 (τ.room + 8 * rs.length) = b₁.gpr .rsp - BitVec.ofNat 64 τ.room := by
    rw [c₁'.sp]; exact addr_add_sub _ _ _
  have hsh₂ : c₂.gpr .rsp - BitVec.ofNat 64 (τ.room + 8 * rs.length) = b₂.gpr .rsp - BitVec.ofNat 64 τ.room := by
    rw [c₂'.sp]; exact addr_add_sub _ _ _
  have hwr₂ : c₂.wr = c₁.wr := by
    have h := c₂'.head
    rw [← inv.wr, hw1, ← inv.rsp] at h
    exact (List.cons.inj h).2.symm
  have hrb : (b₁.gpr .rsp + BitVec.ofNat 64 (8 * rs.length)).toNat = (b₁.gpr .rsp).toNat + 8 * rs.length :=
    toNat_add_ofNat _ (by omega_using [hbd, htop])
  have hrt : ∀ i, region c₁ i = region b₁ (i + 1) := region_tail hw1
  have hrt₂ : ∀ i, region c₂ i = region b₂ (i + 1) := region_tail c₂'.head
  have hba : ∀ i k, byteAddr c₁ i k = byteAddr b₁ (i + 1) k := fun i k => by simp only [byteAddr, hrt]
  have hba₂ : ∀ i k, byteAddr c₂ i k = byteAddr b₂ (i + 1) k := fun i k => by simp only [byteAddr, hrt₂]
  have hlen : b₁.wr.length = c₁.wr.length + 1 := by rw [hw1, List.length_cons]
  have hnil : ∀ (b x : Addr), ¬ (⟨b, 0⟩ : Region).Contains x 1 := fun b x h => by
    simp only [Region.Contains] at h; omega_using [h]
  have hrsp : b₁.gpr .rsp = wb b₁ τ + BitVec.ofNat 64 τ.room := by simp only [wb, BitVec.sub_add_cancel]
  -- The regions under the frame miss the bytes it frees.
  have hdis : ∀ i, Region.Disjoint (region b₁ (i + 1)) ⟨b₁.gpr .rsp, 8 * rs.length⟩ := by
    intro i
    by_cases hi : i + 1 < τ.nfr
    · have hf := inv.fw (i + 1) (by omega_using [hi, hnfw])
      have hmem : τ.fw[i + 1]'(by omega_using [hi, hnfw]) ∈ τ.fw.tail := by
        rw [← List.getElem_tail (by simp only [List.length_tail]; omega_using [hi, hnfw])]
        exact List.getElem_mem _
      obtain ⟨hf1, hf2⟩ := hfwt _ hmem
      refine disjoint_above (inv.frames (i + 1) hi) (e := τ.fw[i + 1]'(by omega_using [hi, hnfw]) - τ.room) ?_
        (by omega_using [hf1]) (by omega_using [hf2, hroom, htop]) htop
      rw [hf, wa, hrsp, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega_using [hf1])]
    · by_cases hl : i + 1 < b₁.wr.length
      · have hd := inv.others (i + 1) (by omega_using [hi]) hl
        refine hd.sub_right ?_
        rw [hrsp]
        exact Offset.sub_base _ (by omega_using [hbd])
      · intro x hx
        rw [region, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega_using [hl]), Option.getD_none] at hx
        exact absurd hx (hnil _ x)
  -- Outside the freed bytes, each run's memory is as it was; in them, the two
  -- runs' bytes are lost alike.
  have hout₁ : ∀ y, ¬ (⟨b₁.gpr .rsp, 8 * rs.length⟩ : Region).Contains y 1 → c₁.mem y = b₁.mem y := by
    intro y hy
    rw [c₁'.mem]
    exact lose_out (by simp only [Region.Contains] at hy; omega_using [hy])
  have hout₂ : ∀ y, ¬ (⟨b₁.gpr .rsp, 8 * rs.length⟩ : Region).Contains y 1 → c₂.mem y = b₂.mem y := by
    intro y hy
    rw [c₂'.mem, ← inv.rsp]
    exact lose_out (by simp only [Region.Contains] at hy; omega_using [hy])
  have hrelA : ∀ y y', y = y' → b₁.mem y = b₂.mem y' → c₁.mem y = c₂.mem y' := by
    intro y y' e h
    subst e
    rw [c₁'.mem, c₂'.mem, ← inv.rsp, ← inv.unk]
    exact lose_congr _ _ _ h
  have haout : ∀ k < τ.an, ¬ (⟨b₁.gpr .rsp, 8 * rs.length⟩ : Region).Contains (aa b₁ τ k) 1 := by
    intro k hk hc
    have := aa_sep hroom (inv.aTop (by omega_using [hk])) hk (i := τ.room) (n := 8 * rs.length) (by omega_using [hbd])
    simp only [wa, ← hrsp] at this
    simp only [Region.Contains] at hc
    omega_using [this, hc]
  have hmA₁ : ∀ k < τ.an, c₁.mem (aa b₁ τ k) = b₁.mem (aa b₁ τ k) := fun k hk => hout₁ _ (haout k hk)
  have hmA₂ : ∀ k < τ.an, c₂.mem (aa b₁ τ k) = b₂.mem (aa b₁ τ k) := fun k hk => hout₂ _ (haout k hk)
  have hsp₁ : ∀ e ∈ τ.sp, c₁.mem.readW (aa b₁ τ e.1) 64 = b₁.mem.readW (aa b₁ τ e.1) 64 := by
    intro e he
    apply Mem.readW_congr
    intro j hj
    simp only [Nat.reduceDiv] at hj
    rw [aa_add]
    exact hmA₁ _ (by have := inv.spFit e he; omega_using [hj, this])
  have hsp₂ : ∀ e ∈ τ.sp, c₂.mem.readW (aa b₂ τ e.1) 64 = b₂.mem.readW (aa b₂ τ e.1) 64 := by
    intro e he
    rw [← aa_eq inv.rsp]
    apply Mem.readW_congr
    intro j hj
    simp only [Nat.reduceDiv] at hj
    rw [aa_add]
    exact hmA₂ _ (by have := inv.spFit e he; omega_using [hj, this])
  have hmb₁ : ∀ e ∈ τ.mb, e.1 ≠ 0 →
      c₁.mem.readW (byteAddr b₁ e.1 e.2.1) 64 = b₁.mem.readW (byteAddr b₁ e.1 e.2.1) 64 := by
    intro e he h0
    apply Mem.readW_congr
    intro j hj
    simp only [Nat.reduceDiv] at hj
    rw [byteAddr_add]
    have := inv.mbFit e he
    obtain ⟨-, h2⟩ := byte_in inv.base.wf₁ (i := e.1) (k := e.2.1 + j) (by omega_using [hj, this])
    obtain ⟨i, hi⟩ : ∃ i, e.1 = i + 1 := ⟨e.1 - 1, by omega_using [h0]⟩
    rw [hi] at h2 ⊢
    exact hout₁ _ fun hc => hdis i _ h2 hc
  have hmb₂ : ∀ e ∈ τ.mb, e.1 ≠ 0 →
      c₂.mem.readW (byteAddr b₂ e.1 e.2.1) 64 = b₂.mem.readW (byteAddr b₂ e.1 e.2.1) 64 := by
    intro e he h0
    rw [← byteAddr_wr inv.wr]
    apply Mem.readW_congr
    intro j hj
    simp only [Nat.reduceDiv] at hj
    rw [byteAddr_add]
    have := inv.mbFit e he
    obtain ⟨-, h2⟩ := byte_in inv.base.wf₁ (i := e.1) (k := e.2.1 + j) (by omega_using [hj, this])
    obtain ⟨i, hi⟩ : ∃ i, e.1 = i + 1 := ⟨e.1 - 1, by omega_using [h0]⟩
    rw [hi] at h2 ⊢
    exact hout₂ _ fun hc => hdis i _ h2 hc
  have hbase : Taint.Agree (restoreT τ.t rs) c₁ c₂ := restoreT_agree inv.base inv.rsp e₁ e₂
  have haa₁ : ∀ τ' : FT, τ'.room = τ.room + 8 * rs.length → τ'.depth = τ.depth - 8 * rs.length →
      aa c₁ τ' = aa b₁ τ :=
    fun τ' h1 h2 => aa_shift (by rw [h1]; exact hsh₁) (by rw [h1, h2]; omega_using [hbd])
  have haa₂ : ∀ τ' : FT, τ'.room = τ.room + 8 * rs.length → τ'.depth = τ.depth - 8 * rs.length →
      aa c₂ τ' = aa b₂ τ :=
    fun τ' h1 h2 => aa_shift (by rw [h1]; exact hsh₂) (by rw [h1, h2]; omega_using [hbd])
  have hsp' : ∀ {e : Nat × Nat × Nat},
      e ∈ τ.sp.filterMap (fun e => if e.2.1 = 0 then none else some (e.1, e.2.1 - 1, e.2.2)) →
      ∃ q ∈ τ.sp, q.2.1 ≠ 0 ∧ e = (q.1, q.2.1 - 1, q.2.2) := by
    intro e he
    simp only [List.mem_filterMap] at he
    obtain ⟨q, hq, hq'⟩ := he
    split at hq' <;> [cases hq'; rename_i hq0]
    cases hq'
    exact ⟨q, hq, hq0, rfl⟩
  have hlens : (restoreT τ.t rs).lens = lt := by simp only [restoreT, hlt, List.tail_cons]
  refine ⟨hbase, by rw [c₁'.sp, c₂'.sp, inv.rsp], by rw [c₁'.unk, c₂'.unk, inv.unk], hwr₂.symm,
    ?_, by dsimp only; have := inv.nfr; omega_using [hlen, this], ?_, ?_, ?_, ?_, ?_, inv.rasSorted, ?_, ?_, ?_, ?_, ?_, ?_,
    fun h => by dsimp only at h ⊢; rw [c₁'.sp, hrb]; have := inv.aTop h; omega_using [hbd, this],
    aFree_of (haa₁ _ rfl rfl) rfl fun k hk r hr => inv.aFree k hk r (by rw [hw1]; exact List.mem_cons_of_mem _ hr),
    inv.saFit,
    sa_keep inv hmA₁ hmA₂ (haa₁ _ rfl rfl) (haa₂ _ rfl rfl) rfl,
    fun e he => by
      obtain ⟨q, hq, -, rfl⟩ := hsp' he
      exact inv.spFit q hq, ?_⟩
  rotate_right
  · intro i k hk
    dsimp only at hk
    rw [pbGet_tail] at hk
    obtain ⟨h1, h2⟩ := inv.pb (i + 1) k hk
    refine ⟨?_, ?_⟩
    · rw [hlens]
      rw [hlt, List.getD_cons_succ] at h1
      exact h1
    · rw [hba, hba₂]
      exact hrelA _ _ (byteAddr_wr inv.wr _ _) h2
  · intro h
    rw [hlens] at h
    have hF' := hF
    rw [hw1, hlt] at hF'
    have := forall₂_length (List.forall₂_cons.mp hF').2
    rw [h, List.length_nil] at this
    exact List.eq_nil_of_length_eq_zero this
  · dsimp only; rw [c₁'.sp]; omega_using [hroom, hrb]
  · dsimp only; rw [c₁'.sp]; omega_using [htop, hrb, hbd]
  · intro i hi
    dsimp only at hi ⊢
    rw [hrt, c₁'.sp]
    exact sub_shrink (inv.frames (i + 1) (by omega_using [hi])) (hdis i) hbd (by omega_using [htop])
  · intro i h₁ h₂
    dsimp only at h₁
    have := inv.others (i + 1) (by omega_using [h₁]) (by omega_using [hlen, h₂])
    simp only [wb] at this ⊢
    rw [hrt, hsh₁, show τ.room + 8 * rs.length + (τ.depth - 8 * rs.length) = τ.room + τ.depth by omega_using [hbd]]
    exact this
  · intro j hj
    dsimp only at hj ⊢
    have := inv.rasIn j hj
    have := hras j hj
    omega_arith
  · intro j hj i hi
    dsimp only at hj hi
    simp only [raSlot, wa, wb]
    rw [hsh₁, hrt]
    exact inv.rasFr j hj (i + 1) (by omega_using [hi])
  · intro j hj hn hw
    dsimp only at hj hn
    simp only [wa, wb] at hw ⊢
    rw [hsh₁] at hw
    rw [hsh₁, hsh₂]
    refine hrelA (wa b₁ τ j) (wa b₂ τ j) (wa_eq inv.rsp j) ?_
    change ∀ r ∈ c₁.wr, ¬ r.Contains (wa b₁ τ j) 1 at hw
    have hw' : ∀ r ∈ b₁.wr, ¬ r.Contains (wa b₁ τ j) 1 := by
      rw [hw1]
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hnil _ _
      · exact hw r hr
    exact inv.dead j (by omega_using [hbd, hj]) hn hw'
  · intro e he
    simp only [List.mem_filterMap] at he
    obtain ⟨q, hq, hq'⟩ := he
    split at hq' <;> [cases hq'; rename_i hq0]
    cases hq'
    have := inv.mbFit q hq
    rw [hlens]
    rw [hlt] at this
    obtain ⟨k, hk⟩ : ∃ k, q.1 = k + 1 := ⟨q.1 - 1, by omega_using [hq0]⟩
    rw [hk, List.getD_cons_succ] at this
    simp only [hk, Nat.add_sub_cancel]
    exact this
  · refine ⟨fun p hp => ?_, fun _ _ h => (by cases h), fun e he => ?_, sp_of (haa₁ _ rfl rfl) fun e he => ?_⟩
    rotate_left 2
    · obtain ⟨q, hq, hq0, rfl⟩ := hsp' he
      rw [hrt, hsp₁ q hq, Nat.sub_add_cancel (by omega_using [hq0])]
      exact inv.one₁.sp q hq
    · simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hp
      rw [c₁'.gpr _ hp.2.1 fun hm => Bool.false_ne_true (hp.2.2.symm.trans (List.contains_iff_mem.mpr hm))]; exact inv.one₁.ub p hp.1
    · simp only [List.mem_filterMap] at he
      obtain ⟨q, hq, hq'⟩ := he
      split at hq' <;> [cases hq'; rename_i hq0]
      cases hq'
      simp only
      rw [hba, hrt, Nat.sub_add_cancel (by omega_using [hq0]), hmb₁ q hq (fun h => hq0 (Or.inl h)),
        Nat.sub_add_cancel (by omega_using [hq0])]
      exact inv.one₁.mb q hq
  · refine ⟨fun p hp => ?_, fun _ _ h => (by cases h), fun e he => ?_, sp_of (haa₂ _ rfl rfl) fun e he => ?_⟩
    rotate_left 2
    · obtain ⟨q, hq, hq0, rfl⟩ := hsp' he
      rw [hrt₂, hsp₂ q hq, Nat.sub_add_cancel (by omega_using [hq0])]
      exact inv.one₂.sp q hq
    · simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hp
      rw [c₂'.gpr _ hp.2.1 fun hm => Bool.false_ne_true (hp.2.2.symm.trans (List.contains_iff_mem.mpr hm))]; exact inv.one₂.ub p hp.1
    · simp only [List.mem_filterMap] at he
      obtain ⟨q, hq, hq'⟩ := he
      split at hq' <;> [cases hq'; rename_i hq0]
      cases hq'
      simp only
      rw [hba₂, hrt₂, Nat.sub_add_cancel (by omega_using [hq0]), hmb₂ q hq (fun h => hq0 (Or.inl h)),
        Nat.sub_add_cancel (by omega_using [hq0])]
      exact inv.one₂.mb q hq
  · intro i hi
    simp only [hrt, wa, wb]
    rw [hsh₁, List.getElem_tail]
    exact inv.fw (i + 1) (by simp only [List.length_tail] at hi; omega_using [hi])

end VG.X86_64.RTaint
