module

public import VerifiedGarbage.Proof.SlhDsa.RISCV64.LevelsMain
public import VerifiedGarbage.Proof.Framework.RISCV64.RelCT
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.Omega
public meta import VerifiedGarbage.Proof.SlhDsa.RISCV64.LevelsMain
public meta import VerifiedGarbage.Proof.Framework.RISCV64.RelCT
public meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
public meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.RelCTAssoc
meta import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on RISC-V: `levels`, constant time

As on AArch64 (`Proof/SlhDsa/AArch64/LevelsCT.lean`): two runs of `levels`
from states of its precondition that agree on its public data (`scratch`,
`nodes`, `count`, `z₀`, `auth` and `sp`; not `idx` nor frame 3's parameters)
leak the same trace (`levels_ct`). Each run's state satisfies, at every
point of the code, the invariants its correctness proof uses, at the same
height `r` and group `j`, so two runs agree on the registers that address
memory and that the loops test; the code between the calls of `thash4` is
constant time by the taint analysis from those registers, for each of the
three sizes (the prologue and the alignment, the scan of a height, the
halving, the lanes, the arguments, the outputs, the next height, the
epilogue); the calls of `thash4` by its contract (`RelCT.call`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.RISCV64.Levels

open VG VG.RISCV64 VG.RISCV64.Steps VG.Proof.SlhDsa.RISCV64.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.RISCV64

/-- The layouts of the parameter sets the code is built for. -/
abbrev Lays (L : Layout) : Prop := L = ⟨16, 35⟩ ∨ L = ⟨24, 51⟩ ∨ L = ⟨32, 67⟩

theorem lays_of {p : Params} (hz : Sz p) : Lays ⟨p.n, p.len⟩ := by
  have hl := hz.len
  rcases hz.nv with e | e | e <;> rw [hl, e]
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

/-! ## The blocks, by the taint analysis -/

theorem ct_pa {P : State → State → Prop}
    (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.a0, .a1, .a2, .a3, .a4], x.gpr r = y.gpr r) :
    RelCT isa P (.seq (.block Tree.pro) Tree.align) fun _ _ => True :=
  taintR _ hr (by taint_decide)

theorem ct_halve {P : State → State → Prop} (hr : ∀ x y, P x y → x.sp = y.sp) :
    RelCT isa P (.block Tree.halve) fun _ _ => True :=
  taintR [] (fun x y h => ⟨hr x y h, fun _ h => absurd h List.not_mem_nil⟩) (by taint_decide)

theorem ct_restore {P : State → State → Prop} (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.s2], x.gpr r = y.gpr r) :
    RelCT isa P (.block (restoreRegs 3 Tree.saved)) fun _ _ => True :=
  taintR _ hr (by taint_decide)

section
variable {L : Layout} (hL : Lays L) {P : State → State → Prop}
include hL

theorem ct_scan (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.s3, .s4, .s6], x.gpr r = y.gpr r) :
    RelCT isa P (.seq (.block Tree.scanInit) (.loop (.block (Tree.scanBody L)) (.nonzero .t0))) fun _ _ => True := by
  rcases hL with rfl | rfl | rfl <;> exact taintR _ hr (by taint_decide)

theorem ct_lanes (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.s2, .s3, .s7], x.gpr r = y.gpr r) :
    RelCT isa P (.block (Tree.levelLanes L)) fun _ _ => True := by
  rcases hL with rfl | rfl | rfl <;> exact taintR _ hr (by taint_decide)

theorem ct_args (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.s2], x.gpr r = y.gpr r) :
    RelCT isa P (.block (thashArgs L Layout.oA Layout.strideA (3 * L.n + 32))) fun _ _ => True := by
  rcases hL with rfl | rfl | rfl <;> exact taintR _ hr (by taint_decide)

theorem ct_out (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ [Reg.s2, .s3, .s6, .s7], x.gpr r = y.gpr r) :
    RelCT isa P (.block (Tree.levelOut L)) fun _ _ => True := by
  rcases hL with rfl | rfl | rfl <;> exact taintR _ hr (by taint_decide)

theorem ct_next (hr : ∀ x y, P x y → x.sp = y.sp) :
    RelCT isa P (.block (Tree.nextHeight L)) fun _ _ => True := by
  rcases hL with rfl | rfl | rfl <;>
    exact taintR [] (fun x y h => ⟨hr x y h, fun _ h => absurd h List.not_mem_nil⟩) (by taint_decide)

end

/-- A relation proved for each pair of related states. -/
theorem relct_pt {P Q : State → State → Prop} {c : Prog isa}
    (h : ∀ a b, P a b → RelCT isa (fun x y => x = a ∧ y = b) c Q) : RelCT isa P c Q :=
  fun s₁ s₂ _ _ _ _ hp e₁ e₂ => h s₁ s₂ hp _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂

section
variable {p : Params} {σ₁ σ₂ : State} {S AU : Addr} {idx₁ idx₂ c h z₀ : Nat} {pk₁ a₁ pk₂ a₂ : List Byte}
  {t4 : Prog isa} (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n))
  (hd : sdepth t4 ≤ t4Stack) (name : String)

/-! ## The call of `thash4` in two runs -/

include hv in
/-- A call of `thash4` on the lanes `A`, in two runs each with `Base`. -/
theorem lcall_rel (hE₁ : Entry p σ₁ S AU idx₁ c h z₀ pk₁ a₁) (hE₂ : Entry p σ₂ S AU idx₂ c h z₀ pk₂ a₂)
    (hsp : σ₁.sp = σ₂.sp) (hz : Sz p)
    {P : State → State → Prop} (hP : ∀ a b, P a b → Base hE₁ a ∧ Base hE₂ b) :
    RelCT isa P (thashCall ⟨p.n, p.len⟩ name t4 Layout.oA Layout.strideA (3 * p.n + 32)) fun _ _ => True := by
  refine RelCT.seq (RelCT.mono (RelCT.wp (F₁ := LArgs hE₁) (F₂ := LArgs hE₂)
      (ct_args (lays_of hz) fun a b hab => ⟨by rw [(hP a b hab).1.sp, (hP a b hab).2.sp, hsp], fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; rw [(hP a b hab).1.s2, (hP a b hab).2.s2]⟩)
      fun a b hab => ⟨WP.mono (largs_ok hE₁ hz (hP a b hab).1) fun _ h => h.1,
        WP.mono (largs_ok hE₂ hz (hP a b hab).2) fun _ h => h.1⟩) (fun _ _ h => h)
      fun _ _ h => h.2) ?_
  refine RelCT.call hv.1 hv.2.1 [] (t4wr S) fun a b ⟨u₁, u₂⟩ => ?_
  obtain ⟨p₁, c₁, w₁⟩ := largs_pre hE₁ hz u₁
  obtain ⟨p₂, c₂, w₂⟩ := largs_pre hE₂ hz u₂
  refine ⟨p₁, p₂, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, c₁, w₁, c₂, w₂⟩
  · rw [ce_gpr _ _ (by decide), ce_gpr _ _ (by decide), u₁.a0, u₂.a0]
  · rw [ce_gpr _ _ (by decide), ce_gpr _ _ (by decide), u₁.a1, u₂.a1]
  · rw [ce_gpr _ _ (by decide), ce_gpr _ _ (by decide), u₁.a2, u₂.a2]
  · rw [ce_gpr _ _ (by decide), ce_gpr _ _ (by decide), u₁.a3, u₂.a3]
  · rw [ce_gpr _ _ (by decide), ce_gpr _ _ (by decide), u₁.a4, u₂.a4]
  · simp only [State.withRegions_sp, State.callEntry_sp]; rw [u₁.base.sp, u₂.base.sp, hsp]

/-! ## The groups in two runs -/

/-- `Base`, and the group's and the height's counters. -/
def GB (hE : Entry p σ₁ S AU idx₁ c h z₀ pk₁ a₁) (j P : Nat) (t : State) : Prop :=
  Base hE t ∧ t.gpr .s7 = BitVec.ofNat 64 j ∧ t.gpr .s6 = BitVec.ofNat 64 P

theorem gb_eq {hE₁ : Entry p σ₁ S AU idx₁ c h z₀ pk₁ a₁} {hE₂ : Entry p σ₂ S AU idx₂ c h z₀ pk₂ a₂}
    (hsp : σ₁.sp = σ₂.sp) {j P : Nat} {a b : State} (ha : GB hE₁ j P a) (hb : GB hE₂ j P b) :
    a.sp = b.sp ∧ ∀ r ∈ [Reg.s2, .s3, .s6, .s7], a.gpr r = b.gpr r := by
  refine ⟨by rw [ha.1.sp, hb.1.sp, hsp], fun r hr => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · rw [ha.1.s2, hb.1.s2]
  · rw [ha.1.s3, hb.1.s3]
  · rw [ha.2.2, hb.2.2]
  · rw [ha.2.1, hb.2.1]

/-- The lanes of a group, from `LvI`, to `GB`. -/
theorem lanes_gb (hE : Entry p σ₁ S AU idx₁ c h z₀ pk₁ a₁) (hz : Sz p) {z P : Nat} {L : List (List Byte)}
    {t₀ : State} (hs : LvStart hE t₀ L z P) {g : Nat} (hjP : 4 * g < P) {u : State}
    (hI : LvI hE t₀ L z P (4 * g) u) :
    WP isa (.block (Tree.levelLanes ⟨p.n, p.len⟩)) u (GB hE (4 * g) P) := by
  have hc13 := hE.c_le hz
  have hbase : baseA σ₁ S < 2 ^ 32 := hE.v1
  have hB : baseA σ₁ S / 2 ^ (z + 1) ≤ baseA σ₁ S / 2 := by
    rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]; exact Nat.div_le_self _ _
  have hPc := hs.Pc
  have hroom : Layout.oN + 2 * (4 * g) * p.n + 8 * p.n ≤ 65536 := by
    have := node_fit hE (i := 2 * (4 * g) + 7) (by omega_using [hjP, hPc])
    rw [show (2 * (4 * g) + 7) * p.n = 2 * (4 * g) * p.n + 7 * p.n by rw [Nat.add_mul]] at this; omega_using [this]
  refine WP.mono (lanes_ok hE hz (B := baseA σ₁ S / 2 ^ (z + 1)) hI.base (by rw [hI.keep _ (by decide), hs.s5]) hs.z14
    (by rw [hI.keep _ (by decide), hs.s10]) hI.s7 (by omega_using [hB, hbase, hjP, hc13, hPc]) hroom)
    fun t ⟨hb, hg, _, _⟩ => ⟨hb, by rw [hg.gpr _ (by decide), hI.s7], by rw [hg.gpr _ (by decide), hI.keep _ (by decide), hs.s6]⟩

include hv hd in
theorem group_rel (hE₁ : Entry p σ₁ S AU idx₁ c h z₀ pk₁ a₁) (hE₂ : Entry p σ₂ S AU idx₂ c h z₀ pk₂ a₂)
    (hsp : σ₁.sp = σ₂.sp) (hz : Sz p) {z P : Nat} {L₁ L₂ : List (List Byte)}
    {t₁ t₂ : State} (hs₁ : LvStart hE₁ t₁ L₁ z P) (hs₂ : LvStart hE₂ t₂ L₂ z P) {g : Nat} (hjP : 4 * g < P) :
    RelCT isa (fun a b => LvI hE₁ t₁ L₁ z P (4 * g) a ∧ LvI hE₂ t₂ L₂ z P (4 * g) b)
      (Tree.levelBody ⟨p.n, p.len⟩ name t4) fun _ _ => True :=
  relSeq (B₁ := GB hE₁ (4 * g) P) (B₂ := GB hE₂ (4 * g) P)
    (ct_lanes (lays_of hz) fun a b ⟨ha, hb⟩ => ⟨by rw [ha.base.sp, hb.base.sp, hsp], fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [ha.base.s2, hb.base.s2]
      · rw [ha.base.s3, hb.base.s3]
      · rw [ha.s7, hb.s7]⟩)
    (fun _ h => lanes_gb hE₁ hz hs₁ hjP h) (fun _ h => lanes_gb hE₂ hz hs₂ hjP h)
  (relSeq (B₁ := GB hE₁ (4 * g) P) (B₂ := GB hE₂ (4 * g) P) (lcall_rel hv name hE₁ hE₂ hsp hz fun a b h => ⟨h.1.1, h.2.1⟩)
    (fun _ h => lcall_ok hE₁ hz hv hd name h.1 fun t' hb hg _ _ => ⟨hb, by rw [hg _ (by decide), h.2.1],
      by rw [hg _ (by decide), h.2.2]⟩)
    (fun _ h => lcall_ok hE₂ hz hv hd name h.1 fun t' hb hg _ _ => ⟨hb, by rw [hg _ (by decide), h.2.1],
      by rw [hg _ (by decide), h.2.2]⟩)
    (ct_out (lays_of hz) fun a b ⟨ha, hb⟩ => gb_eq hsp ha hb))

include hv hd in
/-- The groups of a height, in two runs. -/
theorem level_rel (hE₁ : Entry p σ₁ S AU idx₁ c h z₀ pk₁ a₁) (hE₂ : Entry p σ₂ S AU idx₂ c h z₀ pk₂ a₂)
    (hsp : σ₁.sp = σ₂.sp) (hz : Sz p) {z P : Nat} {L₁ L₂ : List (List Byte)}
    {t₁ t₂ : State} (hs₁ : LvStart hE₁ t₁ L₁ z P) (hs₂ : LvStart hE₂ t₂ L₂ z P) :
    RelCT isa (fun a b => a = t₁ ∧ b = t₂) (.loop (Tree.levelBody ⟨p.n, p.len⟩ name t4) (.nonzero .t0))
      fun _ _ => True := by
  have hc13 := hE₁.c_le hz
  have hPc := hs₁.Pc
  let G := (P + 3) / 4
  refine RelCT.mono (RelCT.loop (fun n a b => ∃ g, n = G - g ∧ g < G ∧ LvI hE₁ t₁ L₁ z P (4 * g) a ∧
      LvI hE₂ t₂ L₂ z P (4 * g) b) (fun n => ?_) G)
    (fun a b ⟨e₁, e₂⟩ => ⟨0, by omega_using [], by have := hs₁.P1; omega_using [this], by rw [e₁]; exact hs₁.lvi0,
      by rw [e₂]; exact hs₂.lvi0⟩) fun _ _ h => h
  refine RelCT.exists_ fun g => ?_
  by_cases hg : g < G
  swap
  · exact RelCT.of_false fun _ _ h => hg h.2.1
  by_cases hn : n = G - g
  swap
  · exact RelCT.of_false fun _ _ h => hn h.1
  subst hn
  have hjP : 4 * g < P := by omega_using [hg]
  let X := fun (u : State) => u.gpr .t0 = (BitVec.ofNat 64 (4 * g + 4) - BitVec.ofNat 64 P) >>> 63
  refine RelCT.mono (RelCT.wp (F₁ := fun u => LvI hE₁ t₁ L₁ z P (4 * (g + 1)) u ∧ X u)
      (F₂ := fun u => LvI hE₂ t₂ L₂ z P (4 * (g + 1)) u ∧ X u)
      (group_rel hv hd name hE₁ hE₂ hsp hz hs₁ hs₂ hjP)
      fun a b ⟨ha, hb⟩ => ⟨levelStep_ok hv hd name hE₁ hz hs₁ hjP ha, levelStep_ok hv hd name hE₂ hz hs₂ hjP hb⟩)
    (fun a b ⟨e, _, ha, hb⟩ => ⟨ha, hb⟩) fun a b ⟨_, ⟨ha, za⟩, ⟨hb, zb⟩⟩ => ?_
  have ea := eval_lt za (by omega_using [hjP, hc13, hPc]) (by omega_using [hjP, hc13, hPc])
  have eb := eval_lt zb (by omega_using [hjP, hc13, hPc]) (by omega_using [hjP, hc13, hPc])
  refine ⟨by rw [ea, eb], fun _ => trivial, fun ht => ?_⟩
  by_cases hc' : 4 * g + 4 < P
  · exact ⟨G - (g + 1), by omega_using [hg, hc'], g + 1, rfl, by omega_using [hc'], ha, hb⟩
  · rw [ea, decide_eq_false hc'] at ht; cases ht

/-! ## The heights in two runs -/

include hv hd in
theorem height_rel (hE₁ : Entry p σ₁ S AU idx₁ c h z₀ pk₁ a₁) (hE₂ : Entry p σ₂ S AU idx₂ c h z₀ pk₂ a₂)
    (hsp : σ₁.sp = σ₂.sp) (hz : Sz p) {r : Nat} (hr : r < h) :
    RelCT isa (fun a b => HI hE₁ r a ∧ HI hE₂ r b) (Tree.heightBody ⟨p.n, p.len⟩ name t4) fun _ _ => True := by
  unfold Tree.heightBody
  refine RelCT.assoc (relSeq (B₁ := fun t => ∃ u, HI hE₁ r u ∧ ScanQ0 hE₁ r u t)
    (B₂ := fun t => ∃ u, HI hE₂ r u ∧ ScanQ0 hE₂ r u t)
    (ct_scan (lays_of hz) fun a b ⟨ha, hb⟩ => ⟨by rw [ha.base.sp, hb.base.sp, hsp], fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · rw [ha.base.s3, hb.base.s3]
      · rw [ha.s4, hb.s4]
      · rw [ha.s6, hb.s6]⟩)
    (fun a ha => WP.mono (scan_part hE₁ hz hr ha) fun t ht => ⟨a, ha, ht⟩)
    (fun b hb => WP.mono (scan_part hE₂ hz hr hb) fun t ht => ⟨b, hb, ht⟩) ?_)
  refine relSeq (B₁ := fun t => LvStart hE₁ t (up p σ₁ S c z₀ pk₁ a₁ r) (z₀ + r) (2 ^ (h - (r + 1))))
    (B₂ := fun t => LvStart hE₂ t (up p σ₂ S c z₀ pk₂ a₂ r) (z₀ + r) (2 ^ (h - (r + 1))))
    (ct_halve fun a b ⟨⟨_, _, ha⟩, ⟨_, _, hb⟩⟩ => by rw [ha.1.sp, hb.1.sp, hsp])
    (fun _ ⟨u, hu, hq⟩ => WP.mono (halve_ok hE₁ hz hr hu hq) fun _ h => h.1)
    (fun _ ⟨u, hu, hq⟩ => WP.mono (halve_ok hE₂ hz hr hu hq) fun _ h => h.1) ?_
  refine relSeq (B₁ := Base hE₁) (B₂ := Base hE₂)
    (relct_pt fun a b ⟨ha, hb⟩ => level_rel hv hd name hE₁ hE₂ hsp hz ha hb)
    (fun _ h => WP.mono (level_ok hv hd name hE₁ hz h) fun _ ⟨_, _, hl⟩ => hl.base)
    (fun _ h => WP.mono (level_ok hv hd name hE₂ hz h) fun _ ⟨_, _, hl⟩ => hl.base)
    (ct_next (lays_of hz) fun a b ⟨ha, hb⟩ => by rw [ha.sp, hb.sp, hsp])

include hv hd in
theorem heights_rel (hE₁ : Entry p σ₁ S AU idx₁ c h z₀ pk₁ a₁) (hE₂ : Entry p σ₂ S AU idx₂ c h z₀ pk₂ a₂)
    (hsp : σ₁.sp = σ₂.sp) (hz : Sz p) :
    RelCT isa (fun a b => HI hE₁ 0 a ∧ HI hE₂ 0 b) (.loop (Tree.heightBody ⟨p.n, p.len⟩ name t4) (.nonzero .t0))
      (fun a b => HI hE₁ h a ∧ HI hE₂ h b) := by
  have hh := hE₁.h_le
  have h1 := hE₁.h_pos
  refine RelCT.mono (RelCT.loop (fun n a b => ∃ r, n = h - r ∧ r < h ∧ HI hE₁ r a ∧ HI hE₂ r b) (fun n => ?_) h)
    (fun a b ⟨ha, hb⟩ => ⟨0, by omega_using [], by omega_using [h1], ha, hb⟩) fun _ _ h => h
  refine RelCT.exists_ fun r => ?_
  by_cases hr : r < h
  swap
  · exact RelCT.of_false fun _ _ h => hr h.2.1
  by_cases hn : n = h - r
  swap
  · exact RelCT.of_false fun _ _ h => hn h.1
  subst hn
  let X := fun (u : State) => u.gpr .t0 = BitVec.ofNat 64 (2 ^ (h - (r + 1))) - BitVec.ofNat 64 1
  refine RelCT.mono (RelCT.wp (F₁ := fun u => HI hE₁ (r + 1) u ∧ X u) (F₂ := fun u => HI hE₂ (r + 1) u ∧ X u)
      (height_rel hv hd name hE₁ hE₂ hsp hz hr)
      fun a b ⟨ha, hb⟩ => ⟨height_ok hv hd name hE₁ hz hr ha, height_ok hv hd name hE₂ hz hr hb⟩)
    (fun a b ⟨_, _, ha, hb⟩ => ⟨ha, hb⟩) fun a b ⟨_, ⟨ha, za⟩, ⟨hb, zb⟩⟩ => ?_
  have hp : 2 ^ (h - (r + 1)) < 2 ^ 64 := by
    have := pow_lt (h := h) (r := r + 1) (by omega_using [hh]); omega_using [this]
  have ea := eval_nz za hp (by decide)
  have eb := eval_nz zb hp (by decide)
  refine ⟨by rw [ea, eb], fun hf => ?_, fun ht => ?_⟩
  · by_cases e : r + 1 = h
    · rw [e] at ha hb; exact ⟨ha, hb⟩
    · rw [ea, decide_eq_false (fun h' => e (by have := pow_eq_one.mp h'; omega_using [this, hr]))] at hf; cases hf
  · by_cases e : r + 1 = h
    · rw [ea, decide_eq_true (pow_eq_one.mpr (by omega_using [e]))] at ht; cases ht
    · exact ⟨h - (r + 1), by omega_using [hr, e], r + 1, rfl, by omega_using [hr, e], ha, hb⟩

include hv hd in
theorem levels_rel (hE₁ : Entry p σ₁ S AU idx₁ c h z₀ pk₁ a₁) (hE₂ : Entry p σ₂ S AU idx₂ c h z₀ pk₂ a₂)
    (hsp : σ₁.sp = σ₂.sp) (hz : Sz p) :
    RelCT isa (fun a b => a = σ₁ ∧ b = σ₂) (Tree.levels ⟨p.n, p.len⟩ name t4) fun _ _ => True := by
  unfold Tree.levels
  refine RelCT.assoc (relSeq (B₁ := SH hE₁ z₀) (B₂ := SH hE₂ z₀)
    (ct_pa fun a b ⟨e₁, e₂⟩ => by
      rw [e₁, e₂]
      refine ⟨hsp, fun r hr => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · rw [hE₁.a0, hE₂.a0]
      · rw [hE₁.a1, hE₂.a1]
      · rw [hE₁.a2, hE₂.a2]
      · rw [hE₁.a3, hE₂.a3]
      · rw [hE₁.a4, hE₂.a4])
    (fun _ e => by rw [e]; exact WP.seq (WP.mono (pro_ok hE₁) fun _ h => align_ok hE₁ h))
    (fun _ e => by rw [e]; exact WP.seq (WP.mono (pro_ok hE₂) fun _ h => align_ok hE₂ h)) ?_)
  exact RelCT.seq (RelCT.mono (heights_rel hv hd name hE₁ hE₂ hsp hz)
      (fun a b ⟨ha, hb⟩ => ⟨hi0 hE₁ hz ha, hi0 hE₂ hz hb⟩) fun _ _ h => h)
    (ct_restore fun a b ⟨ha, hb⟩ => ⟨by rw [ha.base.sp, hb.base.sp, hsp], fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [ha.base.s2, hb.base.s2]⟩)

end

/-- `levels` is constant time, for any `thash4` meeting its contract
within `t4Stack` bytes of stack. -/
theorem levels_ct {p : Params} (hz : Sz p) {t4 : Prog isa}
    (hv : Verified RISCV64.target t4 (thash4Contract (famOf p) 4 p.n)) (hd : sdepth t4 ≤ t4Stack) (name : String) :
    ConstantTime isa (levelsContract p).pre (levelsContract p).pub (Tree.levels ⟨p.n, p.len⟩ name t4) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂
  obtain ⟨_, _, hE₁⟩ := entry_of h₁
  obtain ⟨_, _, hE₂⟩ := entry_of h₂
  obtain ⟨p0, p1, p2, p3, p4, psp⟩ := hp
  simp only [heightsOf] at hE₁ hE₂
  rw [← p0, ← p2, ← p3, ← p4] at hE₂
  exact (levels_rel hv hd name hE₁ hE₂ psp hz _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

end VG.Proof.SlhDsa.RISCV64.Levels
