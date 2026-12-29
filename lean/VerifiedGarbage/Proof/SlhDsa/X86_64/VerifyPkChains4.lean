module
-- separate module: the relational proof of the chains, which a change to `xmssPk`'s need not rebuild

public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyPkChains
public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyPkPerm
public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyPkXmssCTBase
public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyPkLanesCT
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.KernelRfl

/-!
# SLH-DSA on x86-64: the chains of a signature, four at a time with `thash4`

`wotsChains` (`Impl/SlhDsa/X86_64/Verify.lean`), the chains of a WOTS⁺
signature in groups of four, is what `xmssPk` needs of its chains
(`chains4_ok`). It is correct by `permTable_ok` and `groupLoop_ok`. Two runs
from the same digits leak the same trace: its parts between calls pass the
taint analysis (`VerifyPkXmssCTBase.lean`) from registers and variables that
each run holds, by its correctness, at the same values: the chain and the step
of the loop both runs are in, which their invariants index
(`Levels.relLoop`), and the digits. Each call of `thash4` has the same
arguments in both runs (`t4ctG`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.XmssCT

open VG VG.X86_64
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Proof.SlhDsa.X86_64.Levels (sx_ofNat add_add toNat_at relSeq relLoop wpLoop in_scr in_scr')

/-! ## A call of `thash4` -/

/-- `thashArgs` for the lanes at `o`, `st` bytes apart, messages of `len` bytes. -/
theorem argsG_ok {p : Params} (hn : p.n ≤ 32) {S : Addr} {o st len : Nat} (ho : o < 2 ^ 31) (hst : st < 2 ^ 31)
    (hlen : len ≤ st) {t : State} (hbx : t.gpr .rbx = S) {Q : State → Prop}
    (k : ∀ u, u.gpr .rdi = at' S o → (u.gpr .rsi).toNat = st → (u.gpr .rdx).toNat = len →
      u.gpr .rcx = at' S o + BitVec.ofNat 64 (p.n + 32) → u.gpr .r8 = S →
      (∀ g, g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → g ≠ .rcx → g ≠ .r8 → u.gpr g = t.gpr g) →
      u.mem = t.mem → u.rd = t.rd → u.wr = t.wr → Q u) :
    WP isa (.block (Impl.SlhDsa.X86_64.thashArgs ⟨p.n, p.len⟩ o st len)) t Q := by
  simp only [Impl.SlhDsa.X86_64.thashArgs, Impl.SlhDsa.X86_64.Layout.msgOff]
  refine Proof.Sha3.X86_64.wp_mov fun u₁ v₁ => Proof.Sha3.X86_64.wp_addi fun u₂ v₂ =>
    Proof.Sha3.X86_64.wp_mov32i fun u₃ v₃ => Proof.Sha3.X86_64.wp_mov32i fun u₄ v₄ =>
    Proof.Sha3.X86_64.wp_mov fun u₅ v₅ => Proof.Sha3.X86_64.wp_addi fun u₆ v₆ =>
    Proof.Sha3.X86_64.wp_mov fun u v => WP.block_nil ?_
  have hdi2 : u₂.gpr .rdi = at' S o := by rw [v₂.gpr, v₁.gpr, hbx, sx_ofNat ho]
  refine k u ?_ ?_ ?_ ?_ ?_ (fun g h1 h2 h3 h4 h5 => ?_) ?_ ?_ ?_
  · rw [v.other _ (by decide), v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide),
      v₃.other _ (by decide), hdi2]
  · rw [v.other _ (by decide), v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide), v₃.gpr]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega_using [hst]
  · rw [v.other _ (by decide), v₆.other _ (by decide), v₅.other _ (by decide), v₄.gpr]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega_using [hst, hlen]
  · rw [v.other _ (by decide), v₆.gpr, v₅.gpr, v₄.other _ (by decide), v₃.other _ (by decide), hdi2,
      sx_ofNat (by omega_using [hn])]
  · rw [v.gpr, v₆.other _ (by decide), v₅.other _ (by decide), v₄.other _ (by decide), v₃.other _ (by decide),
      v₂.other _ (by decide), v₁.other _ (by decide), hbx]
  · rw [v.other _ h5, v₆.other _ h4, v₅.other _ h4, v₄.other _ h3, v₃.other _ h2, v₂.other _ h1, v₁.other _ h1]
  · rw [v.mem, v₆.mem, v₅.mem, v₄.mem, v₃.mem, v₂.mem, v₁.mem]
  · rw [v.rd, v₆.rd, v₅.rd, v₄.rd, v₃.rd, v₂.rd, v₁.rd]
  · rw [v.wr, v₆.wr, v₅.wr, v₄.wr, v₃.wr, v₂.wr, v₁.wr]

/-- A call of `thash4` on the lanes `A` or `B` from states with `rbx` =
`scratch` and the same stack pointer, each with its table of constants:
both runs pass it the same arguments. -/
theorem t4ctG {p : Params} {K : Nat} (T : ThashImpl p.family p.n K) (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) (name : String)
    {stack : Nat} (hst : T.stack + 16 ≤ stack) (hs63 : stack < 2 ^ 63) {o st len : Nat}
    (hl : (o = Layout.oA ∧ st = Layout.strideA) ∨ (o = Layout.oB ∧ st = Layout.strideB))
    (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st) (hlk : (famOf p).LenOk p.n len)
    {S sp : Addr} (hS : S.toNat + 2 ^ 16 ≤ 2 ^ 64) (hstk : (below sp stack).Disjoint ⟨S, 2 ^ 16⟩)
    {A : State → Prop}
    (hA : ∀ a, A a → a.gpr .rbx = S ∧ (⟨S, 2 ^ 16⟩ : Region) ∈ a.wr ∧ a.gpr .rsp = sp ∧
      ∃ pk, (famOf p).Tab pk a.mem S)
    (hct : RelCT isa (fun a b => A a ∧ A b) (.block (Impl.SlhDsa.X86_64.thashArgs ⟨p.n, p.len⟩ o st len))
      fun _ _ => True) :
    RelCT isa (fun a b => A a ∧ A b) (Impl.SlhDsa.X86_64.thashCall ⟨p.n, p.len⟩ name T.code o st len)
      fun _ _ => True := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hoS : o + 4 * st ≤ 12640 ∧ o < 2 ^ 31 ∧ st < 2 ^ 31 ∧ 3296 ≤ o ∧ 2 * p.n + 32 ≤ st := by
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [Layout.oA, Layout.oB, Layout.strideA, Layout.strideB] <;>
      omega_using [hn32]
  obtain ⟨hoS, ho, hst', ho3, hout⟩ := hoS
  let F : State → Prop := fun u => ∃ t, A t ∧ u.gpr .rdi = at' S o ∧ (u.gpr .rsi).toNat = st ∧
    (u.gpr .rdx).toNat = len ∧ u.gpr .rcx = at' S o + BitVec.ofNat 64 (p.n + 32) ∧ u.gpr .r8 = S ∧
    (∀ g, g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → g ≠ .rcx → g ≠ .r8 → u.gpr g = t.gpr g) ∧
    u.mem = t.mem ∧ u.wr = t.wr
  have hw : ∀ a, A a → WP isa (.block (Impl.SlhDsa.X86_64.thashArgs ⟨p.n, p.len⟩ o st len)) a F := fun a ha =>
    argsG_ok hn32 ho hst' hll (hA a ha).1 fun u e1 e2 e3 e4 e5 eg em _ ew => ⟨a, ha, e1, e2, e3, e4, e5, eg, em, ew⟩
  unfold Impl.SlhDsa.X86_64.thashCall
  refine relSeq (B₁ := F) (B₂ := F) hct (fun a h => hw a h) (fun b h => hw b h) ?_
  have hLs : Region.Sub ⟨at' S o, 4 * st⟩ ⟨S, 2 ^ 16⟩ := Offset.sub_base S (by omega_using [hoS])
  have hWs : Region.Sub ⟨S, workLen⟩ ⟨S, 2 ^ 16⟩ := Region.sub_prefix (by simp [workLen])
  have hb8 : Region.Sub (below sp (T.stack + 8)) (below sp stack) :=
    below_sub (by omega_using [hst, T.stack_le]) (by omega_using [hs63])
  have entry : ∀ u, F u → (thash4Contract (famOf p) p.n T.stack).pre (u.callEntry.withRegions [] [⟨at' S o, 4 * st⟩, ⟨S, workLen⟩]) ∧
      Covers ([] ++ [⟨at' S o, 4 * st⟩, ⟨S, workLen⟩]) (u.rd ++ u.wr) ∧
      Covers [⟨at' S o, 4 * st⟩, ⟨S, workLen⟩] u.wr ∧ u.gpr .rsp = sp := by
    intro u ⟨t, ht, e1, e2, e3, e4, e5, eg, em, ew⟩
    obtain ⟨_, htw, hts, _, hrc⟩ := hA t ht
    have hsp : u.gpr .rsp = sp := by rw [eg _ (by decide) (by decide) (by decide) (by decide) (by decide), hts]
    have hw' : (⟨S, 2 ^ 16⟩ : Region) ∈ u.wr := by rw [ew]; exact htw
    have hcov : Covers [⟨at' S o, 4 * st⟩, ⟨S, workLen⟩] u.wr := Covers.of_sub fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨_, hw', o, rfl, by show o + 4 * st ≤ 2 ^ 16; omega_using [hoS]⟩
      · exact ⟨_, hw', 0, Levels.scr0 S, by simp [workLen]⟩
    refine ⟨thash4_entry T e1 e2 e3 e4 e5 hlp hlm hll (by omega_using [hout])
      (by rw [toNat_at (by omega_using [hS, hoS])]; omega_using [hS, hoS]) (by simp only [workLen]; omega_using [hS])
      (Offset.disjoint_base S (by simp only [workLen]; omega_using [ho3]) (by omega_using [hoS]))
      (by rw [hsp]; exact (hstk.sub_left hb8).sub_right hLs) (by rw [hsp]; exact (hstk.sub_left hb8).sub_right hWs)
      (by rw [em]; exact hrc) hlk, by rw [List.nil_append]; exact Covers.right hcov, hcov, hsp⟩
  refine RelCT.call T.verified.1 T.verified.2.1 [] [⟨at' S o, 4 * st⟩, ⟨S, workLen⟩] fun a b ⟨ha, hb⟩ => ?_
  obtain ⟨p₁, c₁, w₁, s₁⟩ := entry a ha
  obtain ⟨p₂, c₂, w₂, s₂⟩ := entry b hb
  obtain ⟨_, _, a1, a2, a3, a4, a5, -⟩ := ha
  obtain ⟨_, _, b1, b2, b3, b4, b5, -⟩ := hb
  refine ⟨p₁, p₂, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, c₁, w₁, c₂, w₂, by rw [s₁, s₂]⟩ <;>
    simp only [State.withRegions_gpr, State.callEntry_rsp]
  · rw [State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), a1, b1]
  · rw [State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide)]
    exact BitVec.eq_of_toNat_eq (by rw [a2, b2])
  · rw [State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide)]
    exact BitVec.eq_of_toNat_eq (by rw [a3, b3])
  · rw [State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), a4, b4]
  · rw [State.callEntry_gpr _ (by decide), State.callEntry_gpr _ (by decide), a5, b5]
  · rw [s₁, s₂]

/-! ## The restores of a step -/

/-- A lane's chain, then `rest`, in two runs at the same lane of the same
group, `rest` from the chain in `r10`. -/
theorem cat_rel {p : Params} (hlen1 : 1 ≤ p.len) (hlen : p.len ≤ 128) {S : Addr} {c₀ K c : Nat} {A : State → Prop}
    (hA : ∀ s, A s → LaneRegs p.len S c₀ K s ∧ permAt s.mem S (tOf p.len c₀ K) = c ∧ (⟨S, 2 ^ 16⟩ : Region) ∈ s.wr)
    {rest : Prog isa}
    (h : RelCT isa (fun a b => (∃ s, A s ∧ Proof.Sha3.X86_64.Upd s a .r10 (BitVec.ofNat 64 c)) ∧
      ∃ s, A s ∧ Proof.Sha3.X86_64.Upd s b .r10 (BitVec.ofNat 64 c)) rest fun _ _ => True) :
    RelCT isa (fun a b => A a ∧ A b) (.seq (.block Impl.SlhDsa.X86_64.Verify.chainAt) rest) fun _ _ => True := by
  have hw : ∀ s, A s → WP isa (.block Impl.SlhDsa.X86_64.Verify.chainAt) s
      fun u => ∃ s, A s ∧ Proof.Sha3.X86_64.Upd s u .r10 (BitVec.ofNat 64 c) := fun s hs =>
    chainAt_ok hlen1 hlen (hA s hs).1 (hA s hs).2.1 (hA s hs).2.2 fun u hu => ⟨s, hs, hu⟩
  refine relSeq (ct_cat fun a b ⟨ha, hb⟩ r hr => ?_) hw hw h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [(hA a ha).1.bx, (hA b hb).1.bx]
  · rw [(hA a ha).1.r8, (hA b hb).1.r8]

/-- A run in the step `j` of the group from `c₀`. -/
structure RP (p : Params) (S sig sp : Addr) (idx : Nat) (dg : Nat → Byte) (c₀ : Nat) (cg : Nat → Nat) (j : Nat)
    (t : State) : Prop where
  xs : XS p S sig sp idx dg t
  v0 : t.mem.readW (at' S (Layout.oVar 1 0)) 64 = BitVec.ofNat 64 c₀
  v1 : t.mem.readW (at' S (Layout.oVar 1 1)) 64 = BitVec.ofNat 64 j
  vc : VC p S c₀ cg t.mem

section
variable {p : Params} {S sig sp : Addr} {idx : Nat} {dg : Nat → Byte} {cg : Nat → Nat}
  (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) (hl : p.len = 2 * p.n + 3) {stack : Nat}
  (hstk : (below sp stack).Disjoint ⟨S, 2 ^ 16⟩) (hsfit : sig.toNat + p.xmssSigLen ≤ 2 ^ 64)
  (hss : Region.Disjoint ⟨sig, p.xmssSigLen⟩ ⟨S, 2 ^ 16⟩) (hsL : p.len * p.n ≤ p.xmssSigLen)

include hn hl hstk hsfit hss hsL in
/-- A lane's restore, in one run. -/
theorem rp_restore {k' c₀ j : Nat} (hk' : k' < 4) (hcg : ∀ k < 4, cg k < p.len) (hj : j < 2 ^ 32)
    {t : State} (ht : RP p S sig sp idx dg c₀ cg j t)
    (hr : LaneRegs p.len S c₀ k' t) :
    WP isa (Impl.SlhDsa.X86_64.Verify.restoreLane p) t fun t' => RP p S sig sp idx dg c₀ cg j t' ∧ LaneRegs p.len S c₀ k' t' := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hlen : p.len ≤ 128 := by omega_using [hn, hl]
  have eA : ∀ c, Layout.laneA c = 3296 + 128 * c := fun c => rfl
  refine restore_ok hn (by omega) hlen hk' (hcg k' hk') hj hr ht.xs.r13 (ht.vc k' hk') ht.v1 ht.xs.hw ht.xs.hsr
    hsfit hss hsL
    fun s' g' r' w' _ F' => ?_
  have hd : ∀ {o : Nat}, o + 8 ≤ 3296 →
      ∀ r ∈ [(⟨at' S (Layout.laneA k' + p.n + 32), p.n⟩ : Region)], Region.Disjoint ⟨at' S o, 8⟩ r := fun ho r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [eA]; exact Offset.disjoint S (by omega) (by omega) (by omega)
  have hg : ∀ g, g ≠ .rax → g ≠ .rsi → g ≠ .r10 → g ≠ .r11 → s'.gpr g = t.gpr g := g'
  refine ⟨⟨ht.xs.of_frame hn32 hlen hstk (fun r hr => ?_) r' w' (F'.sub fun r hr => ?_) F' (fun r hr => ?_), ?_, ?_,
    ht.vc.of_frame (by omega) hlen F' fun r hr => ?_⟩, hr.keep (hg _ (by decide) (by decide) (by decide) (by decide))
      (hg _ (by decide) (by decide) (by decide) (by decide)) (hg _ (by decide) (by decide) (by decide) (by decide))⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      exact hg _ (by decide) (by decide) (by decide) (by decide)
  · simp only [List.mem_singleton] at hr; subst hr
    exact sub_changes hn32 S _ (Or.inl ⟨k', hk', by omega, by rw [eA]; omega⟩)
  · simp only [List.mem_singleton] at hr; subst hr
    rw [eA]; exact Offset.disjoint S (by rw [oDigits_eq]; omega) (by rw [oDigits_eq]; omega) (by omega)
  · rw [var_keep F' (hd (by rw [oVar10]; omega)), ht.v0]
  · rw [var_keep F' (hd (by rw [oVar11]; omega)), ht.v1]
  · simp only [List.mem_singleton] at hr; subst hr
    rw [eA]; exact Offset.disjoint S (by omega) (by omega) (by omega)

include hn hl in
/-- Two runs of a lane's restore, in the same step of the same group. -/
theorem rl_ct {k' c₀ j : Nat} (hk' : k' < 4) (hcg : ∀ k < 4, cg k < p.len) (hj : j < 2 ^ 32) :
    RelCT isa (fun a b => (RP p S sig sp idx dg c₀ cg j a ∧ LaneRegs p.len S c₀ k' a) ∧
        (RP p S sig sp idx dg c₀ cg j b ∧ LaneRegs p.len S c₀ k' b))
      (Impl.SlhDsa.X86_64.Verify.restoreLane p) fun _ _ => True := by
  have hlen : p.len ≤ 128 := by omega_using [hn, hl]
  obtain ⟨c, hc⟩ : ∃ c, c = cg k' := ⟨_, rfl⟩
  have hcl : c < p.len := by rw [hc]; exact hcg k' hk'
  let H : State → Prop := fun u => u.gpr .rdi = S + BitVec.ofNat 64 (128 * k') ∧ u.gpr .r13 = sig ∧
    u.gpr .r10 = BitVec.ofNat 64 c ∧ u.cf = some (decide (j < (dg c).toNat))
  unfold Impl.SlhDsa.X86_64.Verify.restoreLane
  refine cat_rel (c := c) (by omega) hlen (fun s ⟨h, hr⟩ => ⟨hr, by rw [hc]; exact h.vc k' hk', h.xs.hw⟩) ?_
  have hH : ∀ a, (∃ s, (RP p S sig sp idx dg c₀ cg j s ∧ LaneRegs p.len S c₀ k' s) ∧
      Proof.Sha3.X86_64.Upd s a .r10 (BitVec.ofNat 64 c)) → WP isa (.block (Impl.SlhDsa.X86_64.Verify.digitOf ++
        [.mov .rax (.mem (Impl.SlhDsa.X86_64.Verify.xv 1)), .alu .cmp .rax (.reg .r11)])) a H := fun a ⟨s, ⟨h, hr⟩, u⟩ =>
    rcmp_ok (by omega) hj (by rw [u.other _ (by decide), hr.bx]) u.gpr (by rw [u.mem, h.v1]) (by rw [u.wr]; exact h.xs.hw)
      fun s' g _ _ _ hc' => ⟨by rw [g _ (by decide) (by decide), u.other _ (by decide), hr.di],
        by rw [g _ (by decide) (by decide), u.other _ (by decide), h.xs.r13],
        by rw [g _ (by decide) (by decide), u.gpr], by rw [hc', u.mem, h.xs.dig c hcl]⟩
  refine relSeq (B₁ := H) (B₂ := H) (ct_rcmp fun a b ⟨⟨s, ⟨_, hr⟩, u⟩, ⟨s', ⟨_, hr'⟩, u'⟩⟩ r h => ?_) hH hH ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · rw [u.other _ (by decide), u'.other _ (by decide), hr.bx, hr'.bx]
    · rw [u.gpr, u'.gpr]
  refine RelCT.ite (fun a b ⟨ha, hb⟩ => by show a.cf = b.cf; rw [ha.2.2.2, hb.2.2.2]) ?_
    (RelCT.block_nil fun _ _ _ => trivial)
  exact ct_rsig hn hl fun a b ⟨⟨ha, hb⟩, _⟩ r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [ha.1, hb.1]
    · rw [ha.2.2.1, hb.2.2.1]
    · rw [ha.2.1, hb.2.1]

end

theorem cs_sub : ∀ r ∈ [Reg.rbx, .r12, .r13, .r14, .rsp], r ∈ calleeSaved := by decide

theorem eV (i : Nat) : Layout.oVar 1 i = 2576 + 8 * i := rfl

/-- What a call of `thash4` changes, but the stack, is outside the
variables and the digits. -/
theorem lw_disj {p : Params} (hn : p.n ≤ 32) {S sp : Addr} {stack o st : Nat}
    (hl : (o = Layout.oA ∧ st = Layout.strideA) ∨ (o = Layout.oB ∧ st = Layout.strideB))
    (hstk : (below sp stack).Disjoint ⟨S, 2 ^ 16⟩) {d l : Nat}
    (hd : (2400 ≤ d ∧ d + l ≤ 3296) ∨ (12640 ≤ d ∧ d + l ≤ 2 ^ 16)) :
    ∀ r ∈ lanesOut p S o st ++ [⟨S, 1600⟩, ⟨at' S 2368, 32⟩, below sp stack], Region.Disjoint ⟨at' S d, l⟩ r := by
  have hb : d + l ≤ 2 ^ 16 := by omega
  intro r hr
  simp only [lanesOut, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ⟨j, hj, rfl⟩ | rfl | rfl | rfl
  · rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [Layout.oA, Layout.oB, Layout.strideA, Layout.strideB] <;>
      exact Offset.disjoint S (by omega) (by omega) (by omega)
  · exact Offset.disjoint_base S (by omega) (by omega)
  · exact Offset.disjoint S (by omega) (by omega) (by omega)
  · exact (hstk.sub_right (Offset.sub_base S hb)).symm

section
variable {p : Params} {S sig sp : Addr} {idx : Nat} {dg : Nat → Byte} {cg : Nat → Nat}
  (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) (hl : p.len = 2 * p.n + 3) {stack : Nat}
  (hS : S.toNat + 2 ^ 16 ≤ 2 ^ 64) (hstk : (below sp stack).Disjoint ⟨S, 2 ^ 16⟩)

include hn hl hstk hS in
/-- A call of `thash4` in one run: it keeps the run's registers, the
variables and the digits. -/
theorem xs_call {K : Nat} (T : ThashImpl p.family p.n K) (name : String) (hst : T.stack + 16 ≤ stack) (hs63 : stack < 2 ^ 63)
    {o st len : Nat} (hl' : (o = Layout.oA ∧ st = Layout.strideA) ∨ (o = Layout.oB ∧ st = Layout.strideB))
    (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st) (hlk : (famOf p).LenOk p.n len) {t : State}
    (h : XS p S sig sp idx dg t) :
    WP isa (Impl.SlhDsa.X86_64.thashCall ⟨p.n, p.len⟩ name T.code o st len) t (fun t' => XS p S sig sp idx dg t' ∧
      (∀ i < 8, t'.mem.readW (at' S (Layout.oVar 1 i)) 64 = t.mem.readW (at' S (Layout.oVar 1 i)) 64) ∧
      ∀ c₀ cg, VC p S c₀ cg t.mem → VC p S c₀ cg t'.mem) := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hlen : p.len ≤ 128 := by omega_using [hn, hl]
  obtain ⟨_, hrc⟩ := h.rc
  refine lanes_ok T name hn hst hs63 hl' hlp hlm hll h.bx h.hw hS (by rw [h.sp]; exact hstk) hrc hlk
    fun t' r' w' g' _ F1 F2 => ?_
  rw [h.sp] at F1 F2
  exact ⟨h.of_frame hn32 hlen hstk (fun r hr => g' r (cs_sub r hr)) r' w' F1 F2
      (lw_disj hn32 hl' hstk (Or.inr ⟨by rw [oDigits_eq]; omega, by rw [oDigits_eq]; omega⟩)),
    fun i hi => var_keep F2 (lw_disj hn32 hl' hstk (Or.inl ⟨by rw [eV]; omega, by rw [eV]; omega⟩)),
    fun _ _ hv => hv.of_frame (by omega) hlen F2 (lw_disj hn32 hl' hstk (Or.inl ⟨by omega, by omega⟩))⟩

end

section
variable {p : Params} {f : Impl.SlhDsa.X86_64.Shake.Fns} {S sig sp : Addr} {idx : Nat} {dg : Nat → Byte} {cg : Nat → Nat}
  (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) (hl : p.len = 2 * p.n + 3) {stack : Nat}
  (hS : S.toNat + 2 ^ 16 ≤ 2 ^ 64) (hstk : (below sp stack).Disjoint ⟨S, 2 ^ 16⟩)
  (hsfit : sig.toNat + p.xmssSigLen ≤ 2 ^ 64) (hss : Region.Disjoint ⟨sig, p.xmssSigLen⟩ ⟨S, 2 ^ 16⟩)
  (hsL : p.len * p.n ≤ p.xmssSigLen)

include hn hl hstk in
/-- The first block of a step, in one run. -/
theorem rp_h28 {c₀ j : Nat} (hj : j < 2 ^ 32) {t : State} (ht : RP p S sig sp idx dg c₀ cg j t) :
    WP isa (.block (.mov .r10 (.mem (Impl.SlhDsa.X86_64.Verify.xv 1)) :: (List.range 4).flatMap fun k' =>
      Impl.SlhDsa.X86_64.setFieldR .rbx (Layout.laneA k' + (Impl.SlhDsa.X86_64.Shake.layout p).adrsOff + 28) .r10))
      t (RP p S sig sp idx dg c₀ cg j) := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hlen : p.len ≤ 128 := by omega_using [hn, hl]
  have eA : ∀ c, Layout.laneA c = 3296 + 128 * c := fun c => rfl
  refine hash28_ok hn hj ht.xs.bx ht.v1 ht.xs.hw fun s' g' r' w' _ F' => ?_
  have hd : ∀ {o l : Nat}, (o + l ≤ 3296 ∨ (12640 ≤ o ∧ o + l ≤ 2 ^ 16)) →
      ∀ r ∈ (List.range 4).map (fun k' => (⟨at' S (Layout.laneA k' + p.n + 28), 4⟩ : Region)),
        Region.Disjoint ⟨at' S o, l⟩ r := fun ho r hr => by
    simp only [List.mem_map, List.mem_range] at hr
    obtain ⟨c, hc, rfl⟩ := hr
    rw [eA]; exact Offset.disjoint S (by omega) (by omega) (by omega)
  refine ⟨ht.xs.of_frame hn32 hlen hstk (fun r hr => ?_) r' w' (F'.sub fun r hr => ?_) F'
    (hd (Or.inr ⟨by rw [oDigits_eq]; omega, by rw [oDigits_eq]; omega⟩)), ?_, ?_,
    ht.vc.of_frame (by omega) hlen F' (hd (Or.inl (by omega)))⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact g' _ (by decide) (by decide)
  · simp only [List.mem_map, List.mem_range] at hr
    obtain ⟨c, hc, rfl⟩ := hr
    exact sub_changes hn32 S _ (Or.inl ⟨c, hc, by omega, by rw [eA]; omega⟩)
  · rw [var_keep F' (hd (Or.inl (by rw [oVar10]; omega))), ht.v0]
  · rw [var_keep F' (hd (Or.inl (by rw [oVar11]; omega))), ht.v1]

include hn hl hS hstk hsfit hss hsL in
/-- Two runs of a step, in the same step of the same group. -/
theorem sb_ct (T : Thash4Impl p.family p.n) (ht : f.t4 = T.code) (hst : T.stack + 16 ≤ stack) (hs63 : stack < 2 ^ 63)
    (hlk : (famOf p).LenOk p.n (2 * p.n + 32)) {c₀ j : Nat} (hc₀ : c₀ < p.len) (hcg : ∀ k < 4, cg k < p.len) (hj : j < 15) :
    RelCT isa (fun a b => RP p S sig sp idx dg c₀ cg j a ∧ RP p S sig sp idx dg c₀ cg j b)
      (Impl.SlhDsa.X86_64.Verify.stepBody p f) fun _ _ => True := by
  have hj' : j < 2 ^ 32 := by omega
  have hlen : p.len ≤ 128 := by omega_using [hn, hl]
  have hSt : Stable fun _ => RP p S sig sp idx dg c₀ cg j := fun _ _ _ g m r w h =>
    ⟨h.xs.of_frame (by omega_using [hn]) hlen hstk (fun r hr => g r (cs_sub r hr)) r w (by rw [m]; exact Frame.refl _ _)
      (by rw [m]; exact Frame.refl [] _) (fun _ h => absurd h List.not_mem_nil), by rw [m]; exact h.v0, by rw [m]; exact h.v1, by rw [m]; exact h.vc⟩
  have hR : ∀ K < 4, ∀ u, RP p S sig sp idx dg c₀ cg j u → LaneRegs p.len S c₀ K u →
      WP isa (Impl.SlhDsa.X86_64.Verify.restoreLane p) u fun u' => RP p S sig sp idx dg c₀ cg j u' ∧ LaneRegs p.len S c₀ K u' :=
    fun K hK u h hr => rp_restore hn hl hstk hsfit hss hsL hK hcg hj' h hr
  have hO : ∀ a, RP p S sig sp idx dg c₀ cg j a → WP isa (Impl.SlhDsa.X86_64.Verify.overLanes p.len
      (Impl.SlhDsa.X86_64.Verify.xv 0) (Impl.SlhDsa.X86_64.Verify.restoreLane p)) a (RP p S sig sp idx dg c₀ cg j) := fun a h =>
    overLanes_ok (by omega) hlen hc₀ (P := fun _ => RP p S sig sp idx dg c₀ cg j) hSt hR (by decide) h.xs.bx h.v0 h.xs.hw h
  have hrbx : ∀ a b, RP p S sig sp idx dg c₀ cg j a ∧ RP p S sig sp idx dg c₀ cg j b → ∀ r ∈ [Reg.rbx], a.gpr r = b.gpr r :=
    fun a b ⟨ha, hb⟩ r hr => by rw [List.mem_singleton] at hr; subst hr; rw [ha.xs.bx, hb.xs.bx]
  unfold Impl.SlhDsa.X86_64.Verify.stepBody
  refine relSeq (ct_h28 hn hl hrbx) (fun a h => rp_h28 hn hl hstk hj' h) (fun a h => rp_h28 hn hl hstk hj' h) ?_
  rw [ht]
  have hcall : ∀ a, RP p S sig sp idx dg c₀ cg j a → WP isa (Impl.SlhDsa.X86_64.thashCall ⟨p.n, p.len⟩ f.t4name T.code
      Layout.oA Layout.strideA (2 * p.n + 32)) a (RP p S sig sp idx dg c₀ cg j) := fun a ha =>
    WP.mono (xs_call hn hl hS hstk T f.t4name hst hs63 (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega_using [hn])
      (by simp only [Layout.strideA]; omega_using [hn]) hlk ha.xs) fun t' ⟨hx, hv, hvc⟩ =>
      ⟨hx, by rw [hv 0 (by decide), ha.v0], by rw [hv 1 (by decide), ha.v1], hvc _ _ ha.vc⟩
  refine relSeq (t4ctG T hn f.t4name hst hs63 (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega_using [hn])
      (by simp only [Layout.strideA]; omega_using [hn]) hlk hS hstk
      (fun a ha => ⟨ha.xs.bx, ha.xs.hw, ha.xs.sp, ha.xs.rc⟩) (ct_args hn hl (Or.inl ⟨rfl, rfl⟩) _ hrbx))
    hcall hcall ?_
  refine relSeq (overLanes_rel (by omega) hlen hc₀ (by decide) (I := fun _ => RP p S sig sp idx dg c₀ cg j) hSt
    (fun a h => ⟨h, h.xs.bx, h.v0, h.xs.hw⟩) ct_start (fun K hK => rl_ct hn hl hK hcg hj') hR) hO hO ?_
  exact ct_sfin hrbx

end

/-! ## The steps of a group -/

/-- The lanes' fields of a group whose lanes' chains are `cg`. -/
def Fld (p : Params) (S : Addr) (idx : Nat) (cg : Nat → Nat) (t : State) : Prop :=
  ∀ k < 4, bytesAt t.mem (at' S (Layout.laneA k + p.n + 16)) 12 =
    toByte 0 4 ++ toByte idx 4 ++ toByte (cg k) 4

/-- The invariant of a group's steps, at the measure `m = 15 - j`. -/
def SInv (p : Params) (S sig sp : Addr) (idx : Nat) (dg : Nat → Byte) (c₀ : Nat) (cg : Nat → Nat) (m : Nat)
    (t : State) : Prop :=
  ∃ j, m = 15 - j ∧ j < 15 ∧ RP p S sig sp idx dg c₀ cg j t ∧ Fld p S idx cg t

/-- A run of a group whose lanes' chains are `cg`, from `c₀`. -/
def GV (p : Params) (S sig sp : Addr) (idx : Nat) (dg : Nat → Byte) (c₀ : Nat) (cg : Nat → Nat) (t : State) : Prop :=
  XS p S sig sp idx dg t ∧ t.mem.readW (at' S (Layout.oVar 1 0)) 64 = BitVec.ofNat 64 c₀ ∧ VC p S c₀ cg t.mem

/-- Whether the steps go on after the one at the measure `m`. -/
def sCont (m : Nat) : Bool := !decide (15 - m + 1 = 15)

section
variable {p : Params} {f : Impl.SlhDsa.X86_64.Shake.Fns} {S sig sp : Addr} {idx : Nat} {dg : Nat → Byte} {cg : Nat → Nat}
  (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) (hl : p.len = 2 * p.n + 3) (hfam : FamOk p) {stack : Nat}
  (hS : S.toNat + 2 ^ 16 ≤ 2 ^ 64) (hstk : (below sp stack).Disjoint ⟨S, 2 ^ 16⟩)
  (hsfit : sig.toNat + p.xmssSigLen ≤ 2 ^ 64) (hss : Region.Disjoint ⟨sig, p.xmssSigLen⟩ ⟨S, 2 ^ 16⟩)
  (hsL : p.len * p.n ≤ p.xmssSigLen) (hsb : Region.Disjoint ⟨sig, p.xmssSigLen⟩ (below sp stack))

include hn hl hfam hS hstk hsfit hss hsL hsb in
/-- A step, in one run. -/
theorem s_step (T : Thash4Impl p.family p.n) (ht : f.t4 = T.code) (hst : T.stack + 16 ≤ stack) (hs63 : stack < 2 ^ 63)
    {c₀ : Nat} (hc₀ : c₀ < p.len) (hcg : ∀ k < 4, cg k < p.len) (m : Nat) (s : State) (hs : SInv p S sig sp idx dg c₀ cg m s) :
    WP isa (Impl.SlhDsa.X86_64.Verify.stepBody p f) s fun s' => isa.eval .ne s' = some (sCont m) ∧
      (sCont m = false → GV p S sig sp idx dg c₀ cg s') ∧
      (sCont m = true → m - 1 < m ∧ SInv p S sig sp idx dg c₀ cg (m - 1) s') := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hlen : p.len ≤ 128 := by omega_using [hn, hl]
  obtain ⟨j, rfl, hj, hr, hf⟩ := hs
  obtain ⟨pk, a, henv⟩ := hr.xs.env
  refine stepBody_ok T ht hn hfam (by omega) hlen hst hs63 (idx := idx) hc₀ hcg hj hr.xs.bx hr.xs.r13 hr.v0 hr.v1 hr.vc
    hr.xs.hw hS (by rw [hr.xs.sp]; exact hstk) henv hf hr.xs.hsr hsfit hss hsL (by rw [hr.xs.sp]; exact hsb)
    fun t' g' r' w' v0' v1' z' f' _ F' => ?_
  rw [hr.xs.sp] at F'
  have hx : XS p S sig sp idx dg t' := hr.xs.of_frame hn32 hlen hstk (fun r h => g' r (cs_sub r h)) r' w'
    (F'.sub (chFrame_sub p S sp stack)) F'
    (chFrame_disj hn32 hstk (by rw [oDigits_eq]; omega) (by rw [oDigits_eq]; omega))
  have hvc' : VC p S c₀ cg t'.mem := hr.vc.of_frame (by omega) hlen F' (chFrame_disjV hn32 hstk (by omega) (by omega))
  have e : sCont (15 - j) = !decide (j + 1 = 15) := by simp only [sCont, show 15 - (15 - j) = j by omega]
  refine ⟨by show t'.zf.map (!·) = _; rw [z', e]; rfl, fun hc => ⟨hx, v0', hvc'⟩, fun hc => ⟨by omega, j + 1, by omega,
    ?_, ⟨hx, v0', v1', hvc'⟩, fun k hk => by rw [f' k hk, hf k hk]⟩⟩
  rw [e] at hc
  have : ¬ j + 1 = 15 := fun h => by simp [h] at hc
  omega

include hn hl hfam hS hstk hsfit hss hsL hsb in
/-- Two runs of a group's steps, from the same step `t₀`. -/
theorem sl_ct (T : Thash4Impl p.family p.n) (ht : f.t4 = T.code) (hst : T.stack + 16 ≤ stack) (hs63 : stack < 2 ^ 63)
    {c₀ : Nat} (hc₀ : c₀ < p.len) (hcg : ∀ k < 4, cg k < p.len) (m : Nat) :
    RelCT isa (fun a b => SInv p S sig sp idx dg c₀ cg m a ∧ SInv p S sig sp idx dg c₀ cg m b)
      (.loop (Impl.SlhDsa.X86_64.Verify.stepBody p f) .ne) fun _ _ => True := by
  refine RelCT.mono (relLoop sCont (fun m => m - 1) (fun m => ?_)
    (s_step hn hl hfam hS hstk hsfit hss hsL hsb T ht hst hs63 hc₀ hcg)
    (s_step hn hl hfam hS hstk hsfit hss hsL hsb T ht hst hs63 hc₀ hcg) m) (fun _ _ h => h) fun _ _ _ => trivial
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨⟨j₁, e₁, hj₁, r₁, _⟩, ⟨j₂, e₂, _, r₂, _⟩⟩ x₁ x₂
  obtain rfl : j₂ = j₁ := by omega
  exact sb_ct hn hl hS hstk hsfit hss hsL T ht hst hs63 hfam.lenF hc₀ hcg hj₁ _ _ _ _ _ _ ⟨r₁, r₂⟩ x₁ x₂

end

/-! ## A group -/

/-- The block between a group's lanes and its steps: variable 1 the least
digit `v`, CF set if below 15. -/
theorem mid_ok {u : State} {S : Addr} {v : Nat} (hv : v ≤ 15) (hbx : u.gpr .rbx = S)
    (hv2 : u.mem.readW (at' S (Layout.oVar 1 2)) 64 = BitVec.ofNat 64 v) (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ u.wr)
    {Q : State → Prop}
    (k : ∀ s₃, (∀ g, g ≠ .rax → s₃.gpr g = u.gpr g) → s₃.rd = u.rd → s₃.wr = u.wr →
      s₃.mem = u.mem.writeW (at' S (Layout.oVar 1 1)) (BitVec.ofNat 64 v) → s₃.cf = some (decide (v < 15)) →
      Q s₃) :
    WP isa (.block [.mov .rax (.mem (Impl.SlhDsa.X86_64.Verify.xv 2)), .store (Impl.SlhDsa.X86_64.Verify.xv 1) .rax,
      .alu .cmp .rax (.imm 15)]) u Q := by
  refine Proof.Sha3.X86_64.wp_movm (a := at' S (Layout.oVar 1 2))
    (by rw [Impl.SlhDsa.X86_64.Verify.xv, Proof.Sha3.X86_64.ea_at, hbx])
    (by rw [oVar12]; exact in_scr' hw (by omega)) fun s₁ u₁ => ?_
  refine Proof.Sha3.X86_64.wp_store (a := at' S (Layout.oVar 1 1))
    (by rw [Impl.SlhDsa.X86_64.Verify.xv, Proof.Sha3.X86_64.ea_at, u₁.other _ (by decide), hbx])
    (by rw [u₁.wr, oVar11]; exact in_scr hw (by omega)) fun s₂ g₂ m₂ r₂ w₂ => ?_
  refine wp_cmpi_cf fun s₃ g₃ m₃ r₃ w₃ _ c₃ => WP.block_nil ?_
  have hrax : s₂.gpr .rax = BitVec.ofNat 64 v := by rw [g₂, u₁.gpr, hv2]
  rw [g₂, ← g₂, hrax, show BitVec.signExtend 64 (15 : BitVec 32) = BitVec.ofNat 64 15 by decide] at c₃
  simp only [BitVec.toNat_ofNat] at c₃
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at c₃
  exact k s₃ (fun g h => by rw [g₃, g₂, u₁.other _ h]) (by rw [r₃, r₂, u₁.rd]) (by rw [w₃, w₂, u₁.wr])
    (by rw [m₃, m₂, u₁.gpr, hv2, u₁.mem]) c₃

/-- The least of 15 and the digits of a group's first `K` lanes. -/
def dminG (dg : Nat → Byte) (cg : Nat → Nat) : Nat → Nat
  | 0 => 15
  | K + 1 => min (dminG dg cg K) (dg (cg K)).toNat

theorem dmin_eq {p : Params} {m : Mem} {S : Addr} {dg : Nat → Byte} {cg : Nat → Nat} (hcg : ∀ k < 4, cg k < p.len)
    (h : ∀ c < p.len, m (at' S (Layout.oDigits + c)) = dg c) :
    ∀ K, K ≤ 4 → dmin m S cg K = dminG dg cg K
  | 0, _ => rfl
  | K + 1, hK => by
    simp only [dmin, dminG]
    rw [dmin_eq hcg h K (by omega), h (cg K) (hcg K (by omega))]

theorem dminG_le (dg : Nat → Byte) (cg : Nat → Nat) : ∀ K, dminG dg cg K ≤ 15
  | 0 => Nat.le_refl _
  | K + 1 => Nat.le_trans (Nat.min_le_left _ _) (dminG_le dg cg K)

/-- Entry `i` of the table of the chains for the digits `dg`. -/
def pmOf (p : Params) (dg : Nat → Byte) (i : Nat) : Nat := (sortedBelow p.len (fun c => (dg c).toNat) 16).getD i 0

/-- The chains of the lanes of the group from `c₀`. -/
def cgOf (p : Params) (dg : Nat → Byte) (c₀ k : Nat) : Nat := pmOf p dg (min (c₀ + k) (p.len - 1))

theorem pmOf_lt {p : Params} {dg : Nat → Byte} (hD : ∀ c < p.len, (dg c).toNat ≤ 15) {i : Nat} (hi : i < p.len) :
    pmOf p dg i < p.len := by
  have hL := sorted_length (len := p.len) (dg := fun c => (dg c).toNat) hD
  rw [pmOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hL]; exact hi), Option.getD_some]
  exact sorted_lt 16 (List.getElem_mem _)

/-- A run at the group from `c₀`, with the table of the chains. -/
def GI (p : Params) (S sig sp : Addr) (idx : Nat) (dg : Nat → Byte) (c₀ : Nat) (t : State) : Prop :=
  XS p S sig sp idx dg t ∧ t.mem.readW (at' S (Layout.oVar 1 0)) 64 = BitVec.ofNat 64 c₀ ∧
    ∀ i < p.len, permAt t.mem S i = pmOf p dg i

section
variable {p : Params} {f : Impl.SlhDsa.X86_64.Shake.Fns} {S sig sp : Addr} {idx : Nat} {dg : Nat → Byte}
  (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) (hl : p.len = 2 * p.n + 3) (hfam : FamOk p) {stack : Nat}
  (hS : S.toNat + 2 ^ 16 ≤ 2 ^ 64) (hstk : (below sp stack).Disjoint ⟨S, 2 ^ 16⟩)
  (hsfit : sig.toNat + p.xmssSigLen ≤ 2 ^ 64) (hss : Region.Disjoint ⟨sig, p.xmssSigLen⟩ ⟨S, 2 ^ 16⟩)
  (hsL : p.len * p.n ≤ p.xmssSigLen) (hsb : Region.Disjoint ⟨sig, p.xmssSigLen⟩ (below sp stack))
  (hidx : idx < 2 ^ 32)

/-- A run after a lane's end. -/
def EP (p : Params) (S : Addr) (c₀ : Nat) (cg : Nat → Nat) (u : State) : Prop :=
  u.gpr .rbx = S ∧ u.wr = [⟨S, scratchLen⟩, ⟨S, 0⟩] ∧ u.mem.readW (at' S (Layout.oVar 1 0)) 64 = BitVec.ofNat 64 c₀ ∧
    VC p S c₀ cg u.mem

include hn hl in
theorem ep_end {k' c₀ : Nat} {cg : Nat → Nat} (hk' : k' < 4) (hcg : ∀ k < 4, cg k < p.len) {u : State}
    (hu : EP p S c₀ cg u) (hr : LaneRegs p.len S c₀ k' u) :
    WP isa (Impl.SlhDsa.X86_64.Verify.endLane p) u fun u' => EP p S c₀ cg u' ∧ LaneRegs p.len S c₀ k' u' := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hlen : p.len ≤ 128 := by omega_using [hn, hl]
  have hlB : p.n + 32 + p.len * p.n ≤ Layout.strideB := by
    rw [hl, show Layout.strideB = 2208 from rfl]; rcases hn with h | h | h <;> rw [h] <;> decide
  have hw : (⟨S, 2 ^ 16⟩ : Region) ∈ u.wr := by rw [hu.2.1]; exact List.mem_cons_self ..
  have hc := hcg k' hk'
  have hcn : cg k' * p.n + p.n ≤ 128 * 32 :=
    Nat.le_trans (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul hlen hn32)
  have hd : ∀ {o l : Nat}, o + l ≤ 3808 → ∀ r ∈ [(⟨at' S (Layout.laneB 0 + p.n + 32 + cg k' * p.n), p.n⟩ : Region)],
      Region.Disjoint ⟨at' S o, l⟩ r := fun ho r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    rw [show Layout.laneB 0 = 3808 from rfl]
    exact Offset.disjoint S (by omega) (by omega) (by omega)
  refine endLane_ok hn (by omega) hlen hlB hk' hc hr (hu.2.2.2 k' hk') hw fun s' g' r' w' _ F' => ?_
  have hb := g' .rbx (by decide) (by decide) (by decide)
  exact ⟨⟨hb.trans hu.1, by rw [w', hu.2.1], by rw [var_keep F' (hd (by rw [oVar10]; omega)), hu.2.2.1],
    hu.2.2.2.of_frame (by omega) hlen F' (hd (by omega))⟩,
    hr.keep hb (g' _ (by decide) (by decide) (by decide)) (g' _ (by decide) (by decide) (by decide))⟩

include hn hl hsfit hss hsL hidx in
/-- Two runs of a group's lanes, from the same place `c₀` of the table. -/
theorem lanes_rel {c₀ : Nat} {cg : Nat → Nat} (hc₀ : c₀ < p.len) (hcg : ∀ k < 4, cg k < p.len) :
    RelCT isa (fun a b => GV p S sig sp idx dg c₀ cg a ∧ GV p S sig sp idx dg c₀ cg b)
      (Impl.SlhDsa.X86_64.Verify.chainLanes p) fun _ _ => True := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hlen : p.len ≤ 128 := by omega_using [hn, hl]
  have eA : ∀ c, Layout.laneA c = 3296 + 128 * c := fun c => rfl
  let I : Nat → State → Prop := fun K u => ∃ t, GV p S sig sp idx dg c₀ cg t ∧ LInv p S sig idx cg t K u
  let A : State → Prop := fun u => I 0 u ∧ u.mem.readW (at' S (Layout.oVar 1 0)) 64 = BitVec.ofNat 64 c₀
  have h₀ : ∀ a, GV p S sig sp idx dg c₀ cg a →
      WP isa (.block [.mov32 .rax (.imm 15), .store (Impl.SlhDsa.X86_64.Verify.xv 2) .rax]) a A := fun a ha =>
    lanes0_ok (by omega) ha.1.bx ha.2.1 ha.1.hw fun u hu hv => ⟨⟨a, ha, hu⟩, hv⟩
  have hI : Stable I := fun _ _ _ g m r w ⟨t, ht, h⟩ => ⟨t, ht, h.same g m r w⟩
  have hc : ∀ K < 4, ∀ u, I K u → LaneRegs p.len S c₀ K u →
      WP isa (Impl.SlhDsa.X86_64.Verify.chainLane p) u fun u' => I (K + 1) u' ∧ LaneRegs p.len S c₀ K u' :=
    fun K hK u ⟨t, ht, h⟩ hr => WP.mono (lstep hn (by omega) hlen hK hcg hidx ht.1.hw ht.1.hsr hsfit hss hsL ht.1.r12 ht.1.r13
      ht.2.2 h hr) fun _ h' => ⟨⟨t, ht, h'.1⟩, h'.2⟩
  unfold Impl.SlhDsa.X86_64.Verify.chainLanes
  refine relSeq (ct_v2 fun a b ⟨ha, hb⟩ r hr => by
    rw [List.mem_singleton] at hr; subst hr; rw [ha.1.bx, hb.1.bx]) h₀ h₀ ?_
  refine overLanes_rel (by omega) hlen hc₀ (by decide) hI
    (fun a ⟨h, hv⟩ => ⟨h, by obtain ⟨t, ht, h⟩ := h; exact (h.gpr _ (by decide)).trans ht.1.bx, hv,
      by obtain ⟨t, ht, h⟩ := h; rw [h.wr]; exact ht.1.hw⟩) ct_start (fun K hK => ?_) hc
  unfold Impl.SlhDsa.X86_64.Verify.chainLane
  refine cat_rel (c := cg K) (by omega) hlen (fun s ⟨⟨t, ht, h⟩, hr⟩ => ⟨hr, ht.2.2.of_frame (by omega) hlen h.frame
    (initR_disj hn32 S (by omega) ⟨fun c _ => Or.inl (by rw [eA]; omega), Or.inr (by omega)⟩) K hK,
      by rw [h.wr]; exact ht.1.hw⟩)
    (ct_lane hn hl fun a b ⟨⟨s, ⟨⟨t, ht, h⟩, hr⟩, u⟩, ⟨s', ⟨⟨t', ht', h'⟩, hr'⟩, u'⟩⟩ r hg => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · rw [u.other _ (by decide), u'.other _ (by decide), hr.bx, hr'.bx]
  · rw [u.other _ (by decide), u'.other _ (by decide), hr.di, hr'.di]
  · rw [u.gpr, u'.gpr]
  · rw [u.other _ (by decide), u'.other _ (by decide), h.gpr _ (by decide), h'.gpr _ (by decide), ht.1.r13, ht'.1.r13]

include hn hl hfam hS hstk hsfit hss hsL hsb hidx in
/-- Two runs of a group, from the same place `c₀` of the table. -/
theorem gc_ct (T : Thash4Impl p.family p.n) (ht : f.t4 = T.code) (hst : T.stack + 16 ≤ stack) (hs63 : stack < 2 ^ 63)
    (hD : ∀ c < p.len, (dg c).toNat ≤ 15) {c₀ : Nat} (hc₀ : c₀ < p.len) :
    RelCT isa (fun a b => GI p S sig sp idx dg c₀ a ∧ GI p S sig sp idx dg c₀ b)
      (Impl.SlhDsa.X86_64.Verify.chainGroup p f) fun _ _ => True := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hlen : p.len ≤ 128 := by omega_using [hn, hl]
  have eA : ∀ c, Layout.laneA c = 3296 + 128 * c := fun c => rfl
  obtain ⟨cg, hcgd⟩ : ∃ cg, cg = cgOf p dg c₀ := ⟨_, rfl⟩
  have hcg : ∀ k < 4, cg k < p.len := fun k _ => by rw [hcgd]; exact pmOf_lt hD (by omega)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ = dminG dg cg 4 := ⟨_, rfl⟩
  have ht₀15 : t₀ ≤ 15 := by rw [ht₀]; exact dminG_le _ _ _
  let LB : State → Prop := fun u => ∃ t, GV p S sig sp idx dg c₀ cg t ∧ LInv p S sig idx cg t 4 u
  let MB : State → Prop := fun u => RP p S sig sp idx dg c₀ cg t₀ u ∧ Fld p S idx cg u ∧
    u.cf = some (decide (t₀ < 15))
  have hGI : ∀ a, GI p S sig sp idx dg c₀ a → GV p S sig sp idx dg c₀ cg a := fun a ha =>
    ⟨ha.1, ha.2.1, fun k hk => by rw [ha.2.2 _ (by simp only [tOf]; omega), hcgd, cgOf]⟩
  have hLB : ∀ a, GV p S sig sp idx dg c₀ cg a → WP isa (Impl.SlhDsa.X86_64.Verify.chainLanes p) a LB :=
    fun a ha => chainLanes_ok hn (by omega) hlen hc₀ hcg hidx ha.1.bx ha.1.r12 ha.1.r13 ha.2.1 ha.2.2 ha.1.hw ha.1.hsr
      hsfit hss hsL fun u hu => ⟨a, ha, hu⟩
  have hMB : ∀ a, LB a → WP isa (.block [.mov .rax (.mem (Impl.SlhDsa.X86_64.Verify.xv 2)),
      .store (Impl.SlhDsa.X86_64.Verify.xv 1) .rax, .alu .cmp .rax (.imm 15)]) a MB := by
    intro u ⟨t, ht, hu⟩
    have hv2 := hu.v2
    rw [dmin_eq hcg ht.1.dig 4 (Nat.le_refl _), ← ht₀] at hv2
    refine mid_ok ht₀15 ((hu.gpr _ (by decide)).trans ht.1.bx) hv2 (by rw [hu.wr]; exact ht.1.hw) fun s₃ g₃ r₃ w₃ m₃ c₃ => ?_
    have F₃ : Frame [⟨at' S (Layout.oVar 1 1), 8⟩] u.mem s₃.mem := by rw [m₃]; exact frame_writeW (w := 64) _ _ _
    have D₁ : ∀ {o l : Nat}, o + l ≤ 2 ^ 16 → (o + l ≤ 2584 ∨ 2592 ≤ o) →
        ∀ r ∈ [(⟨at' S (Layout.oVar 1 1), 8⟩ : Region)], Region.Disjoint ⟨at' S o, l⟩ r := fun h₁ h₂ r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      rw [oVar11]; exact Offset.disjoint S (by omega) (by omega) (by omega)
    have hg : ∀ r ∈ calleeSaved, s₃.gpr r = t.gpr r := fun r hr => by rw [g₃ _ (cs_ne hr).1, hu.gpr _ hr]
    let R : List Region := initR p S ++ [⟨at' S (Layout.oVar 1 1), 8⟩]
    have FR : Frame R t.mem s₃.mem :=
      (hu.frame.mono fun r hr => List.mem_append_left _ hr).trans (F₃.mono fun r hr => List.mem_append_right _ hr)
    have hRd : ∀ {o l : Nat}, o + l ≤ 2 ^ 16 →
        ((∀ c < 4, o + l ≤ Layout.laneA c + p.n + 16 ∨ Layout.laneA c + 2 * p.n + 32 ≤ o) ∧
          (o + l ≤ 2592 ∨ 2600 ≤ o)) → (o + l ≤ 2584 ∨ 2592 ≤ o) →
        ∀ r ∈ R, Region.Disjoint ⟨at' S o, l⟩ r := fun h₁ h₂ h₃ r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · exact initR_disj hn32 S h₁ h₂ r hr
      · exact D₁ h₁ h₃ r hr
    refine ⟨⟨ht.1.of_frame hn32 hlen hstk (fun r hr => hg r (cs_sub r hr)) (by rw [r₃, hu.rd]) (by rw [w₃, hu.wr])
      (FR.sub fun r hr => ?_) FR (hRd (by rw [oDigits_eq]; omega) ⟨fun c hc => by rw [oDigits_eq, eA]; omega,
        by rw [oDigits_eq]; omega⟩ (by rw [oDigits_eq]; omega)), ?_, ?_,
        ht.2.2.of_frame (by omega) hlen FR (hRd (by omega) ⟨fun c hc => by rw [eA]; omega, by omega⟩ (by omega))⟩, fun k hk => ?_, c₃⟩
    · rcases List.mem_append.mp hr with hr | hr
      · simp only [initR, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hr
        rcases hr with ⟨c, hc, rfl⟩ | rfl
        · exact sub_changes hn32 S _ (Or.inl ⟨c, hc, by omega, by rw [eA]; omega⟩)
        · exact sub_changes hn32 S _ (Or.inr (Or.inr (Or.inr ⟨by rw [oVar12]; omega, by rw [oVar12]; omega⟩)))
      · simp only [List.mem_singleton] at hr; subst hr
        exact sub_changes hn32 S _ (Or.inr (Or.inr (Or.inr ⟨by rw [oVar11]; omega, by rw [oVar11]; omega⟩)))
    · rw [var_keep FR (hRd (by rw [oVar10]; omega) ⟨fun c hc => by rw [oVar10, eA]; omega,
        by rw [oVar10]; omega⟩ (by rw [oVar10]; omega)), ht.2.1]
    · rw [m₃]; exact Mem.readW_writeW_self64 _ _ _
    · rw [bytesAt_frame F₃ (D₁ (by rw [eA]; omega) (by rw [eA]; omega)) (by omega)]
      exact (hu.done k hk).fields
  have hsl : ∀ a, MB a → t₀ < 15 → WP isa (.loop (Impl.SlhDsa.X86_64.Verify.stepBody p f) .ne) a
      (GV p S sig sp idx dg c₀ cg) := fun a ⟨hr, hf, _⟩ h15 =>
    wpLoop sCont (fun m => m - 1) (s_step hn hl hfam hS hstk hsfit hss hsL hsb T ht hst hs63 hc₀ hcg) (15 - t₀)
      ⟨t₀, rfl, h15, hr, hf⟩
  have hite : ∀ a, MB a → WP isa (.ite .b (.loop (Impl.SlhDsa.X86_64.Verify.stepBody p f) .ne) (.block [])) a
      (GV p S sig sp idx dg c₀ cg) := fun a ha =>
    WP.ite (decide (t₀ < 15)) ha.2.2 (fun h => hsl a ha (of_decide_eq_true h))
      (fun _ => WP.block_nil ⟨ha.1.xs, ha.1.v0, ha.1.vc⟩)
  have hrbx : ∀ a b, EP p S c₀ cg a ∧ EP p S c₀ cg b → ∀ r ∈ [Reg.rbx], a.gpr r = b.gpr r :=
    fun a b ⟨ha, hb⟩ r hr => by rw [List.mem_singleton] at hr; subst hr; rw [ha.1, hb.1]
  have hSE : Stable fun _ => EP p S c₀ cg := fun _ _ _ g m _ w h =>
    ⟨(g _ (by decide)).trans h.1, w.trans h.2.1, by rw [m]; exact h.2.2.1, by rw [m]; exact h.2.2.2⟩
  have hE : ∀ K < 4, ∀ u, EP p S c₀ cg u → LaneRegs p.len S c₀ K u →
      WP isa (Impl.SlhDsa.X86_64.Verify.endLane p) u fun u' => EP p S c₀ cg u' ∧ LaneRegs p.len S c₀ K u' :=
    fun K hK u h hr => ep_end hn hl hK hcg h hr
  have hOE : ∀ a, EP p S c₀ cg a → WP isa (Impl.SlhDsa.X86_64.Verify.overLanes p.len
      (Impl.SlhDsa.X86_64.Verify.xv 0) (Impl.SlhDsa.X86_64.Verify.endLane p)) a (EP p S c₀ cg) := fun a h =>
    overLanes_ok (by omega) hlen hc₀ (P := fun _ => EP p S c₀ cg) hSE hE (by decide) h.1 h.2.2.1
      (by rw [h.2.1]; exact List.mem_cons_self ..) h
  refine RelCT.mono (P := fun a b => GV p S sig sp idx dg c₀ cg a ∧ GV p S sig sp idx dg c₀ cg b) ?_
    (fun a b ⟨ha, hb⟩ => ⟨hGI a ha, hGI b hb⟩) fun _ _ h => h
  unfold Impl.SlhDsa.X86_64.Verify.chainGroup
  refine relSeq (B₁ := LB) (B₂ := LB) (lanes_rel hn hl hsfit hss hsL hidx hc₀ hcg) hLB hLB ?_
  refine relSeq (B₁ := MB) (B₂ := MB) (ct_mid fun a b ⟨⟨_, ga, ha⟩, ⟨_, gb, hb⟩⟩ r hr => by
    rw [List.mem_singleton] at hr; subst hr; rw [ha.gpr _ (by decide), hb.gpr _ (by decide), ga.1.bx, gb.1.bx]) hMB hMB ?_
  refine relSeq (B₁ := GV p S sig sp idx dg c₀ cg) (B₂ := GV p S sig sp idx dg c₀ cg) ?_ hite hite ?_
  · refine RelCT.ite (fun a b ⟨ha, hb⟩ => by show a.cf = b.cf; rw [ha.2.2, hb.2.2])
      (RelCT.mono (sl_ct (idx := idx) (dg := dg) (c₀ := c₀) hn hl hfam hS hstk hsfit hss hsL hsb T ht hst hs63 hc₀ hcg (15 - t₀))
        (fun a b ⟨⟨ha, hb⟩, he⟩ => ?_) fun _ _ _ => trivial) (RelCT.block_nil fun _ _ _ => trivial)
    have h15 : t₀ < 15 := by
      have e : a.cf = some true := he
      rw [ha.2.2, Option.some.injEq] at e
      exact of_decide_eq_true e
    exact ⟨⟨t₀, rfl, h15, ha.1, ha.2.1⟩, ⟨t₀, rfl, h15, hb.1, hb.2.1⟩⟩
  -- the ends, lane by lane
  have hGE : ∀ a, GV p S sig sp idx dg c₀ cg a → EP p S c₀ cg a := fun a ha => ⟨ha.1.bx, ha.1.wr, ha.2.1, ha.2.2⟩
  refine RelCT.mono (P := fun a b => EP p S c₀ cg a ∧ EP p S c₀ cg b) ?_ (fun a b ⟨ha, hb⟩ => ⟨hGE a ha, hGE b hb⟩)
    fun _ _ h => h
  refine relSeq (overLanes_rel (by omega) hlen hc₀ (by decide) (I := fun _ => EP p S c₀ cg) hSE
    (fun a h => ⟨h, h.1, h.2.2.1, by rw [h.2.1]; exact List.mem_cons_self ..⟩) ct_start (fun K hK => ?_) hE) hOE hOE
    (ct_endfin _ hrbx)
  unfold Impl.SlhDsa.X86_64.Verify.endLane
  refine cat_rel (c := cg K) (by omega) hlen (fun s ⟨h, hr⟩ => ⟨hr, h.2.2.2 K hK, by rw [h.2.1]; exact List.mem_cons_self ..⟩)
    (ct_end hn hl fun a b ⟨⟨s, ⟨_, hr⟩, u⟩, ⟨s', ⟨_, hr'⟩, u'⟩⟩ r h => ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · rw [u.other _ (by decide), u'.other _ (by decide), hr.bx, hr'.bx]
  · rw [u.other _ (by decide), u'.other _ (by decide), hr.di, hr'.di]
  · rw [u.gpr, u'.gpr]

end

/-! ## The groups -/

/-- The invariant of the groups, at the measure `m = len - c₀`. -/
def GInv (p : Params) (S sig sp : Addr) (idx : Nat) (dg : Nat → Byte) (m : Nat) (t : State) : Prop :=
  ∃ c₀, m = p.len - c₀ ∧ c₀ < p.len ∧ GI p S sig sp idx dg c₀ t

/-- Whether the groups go on after the one at the measure `m`. -/
def gCont (p : Params) (m : Nat) : Bool := decide (p.len - m + 4 < p.len)

section
variable {p : Params} {f : Impl.SlhDsa.X86_64.Shake.Fns} {S sig sp : Addr} {idx : Nat} {dg : Nat → Byte}
  (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) (hl : p.len = 2 * p.n + 3) (hfam : FamOk p) {stack : Nat}
  (hS : S.toNat + 2 ^ 16 ≤ 2 ^ 64) (hstk : (below sp stack).Disjoint ⟨S, 2 ^ 16⟩)
  (hsfit : sig.toNat + p.xmssSigLen ≤ 2 ^ 64) (hss : Region.Disjoint ⟨sig, p.xmssSigLen⟩ ⟨S, 2 ^ 16⟩)
  (hsL : p.len * p.n ≤ p.xmssSigLen) (hsb : Region.Disjoint ⟨sig, p.xmssSigLen⟩ (below sp stack))
  (hidx : idx < 2 ^ 32) (hD : ∀ c < p.len, (dg c).toNat ≤ 15)

include hn hl hfam hS hstk hsfit hss hsL hsb hidx hD in
/-- A group, in one run. -/
theorem g_step (T : Thash4Impl p.family p.n) (ht : f.t4 = T.code) (hst : T.stack + 16 ≤ stack) (hs63 : stack < 2 ^ 63)
    (m : Nat) (s : State) (hs : GInv p S sig sp idx dg m s) :
    WP isa (Impl.SlhDsa.X86_64.Verify.chainGroup p f) s fun s' => isa.eval .b s' = some (gCont p m) ∧
      (gCont p m = false → XS p S sig sp idx dg s') ∧
      (gCont p m = true → m - 4 < m ∧ GInv p S sig sp idx dg (m - 4) s') := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hlen : p.len ≤ 128 := by omega_using [hn, hl]
  have hlB : p.n + 32 + p.len * p.n ≤ Layout.strideB := by
    rw [hl, show Layout.strideB = 2208 from rfl]; rcases hn with h | h | h <;> rw [h] <;> decide
  have eB : Layout.laneB 0 = 3808 := rfl
  obtain ⟨c₀, rfl, hc₀, hx, hv0, hpm⟩ := hs
  obtain ⟨pk, a, henv⟩ := hx.env
  refine chainGroup_ok T ht hn hfam (by omega) hlen hlB hst hs63 (cg := cgOf p dg c₀) hc₀ (fun k _ => pmOf_lt hD (by omega)) hidx
    hx.bx hx.r12 hx.r13 hv0 (fun k _ => hpm _ (by simp only [tOf]; omega)) hx.hw hS
    (by rw [hx.sp]; exact hstk) henv hx.hsr hsfit hss hsL (by rw [hx.sp]; exact hsb)
    (fun c hc => by rw [hx.dig c hc]; exact hD c hc)
    fun t' g' r' w' v0' c' _ F' => ?_
  rw [hx.sp] at F'
  have hln : p.len * p.n ≤ 128 * 32 := Nat.mul_le_mul hlen hn32
  have hX : XS p S sig sp idx dg t' := hx.of_frame hn32 hlen hstk (fun r h => g' r (cs_sub r h)) r' w'
    (F'.sub fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · exact chFrame_sub p S _ stack r hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr
        exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by decide), List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩))),
          Offset.sub S (e := Layout.laneB 0 + p.n + 16) (k := Layout.strideB - p.n - 16) (by omega) (by omega)⟩)
    F' fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · exact chFrame_disj hn32 hstk (by rw [oDigits_eq]; omega) (by rw [oDigits_eq]; omega) r hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr
        rw [oDigits_eq, eB]; exact Offset.disjoint S (by omega) (by omega) (by omega)
  have hpm' : ∀ i < p.len, permAt t'.mem S i = pmOf p dg i := fun i hi => by
    rw [← hpm i hi]; simp only [permAt]
    rw [frame_at F' fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · exact chFrame_disjV hn32 hstk (l := 1) (by rw [oPerm_eq]; omega) (by rw [oPerm_eq]; omega) r hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        subst hr
        rw [oPerm_eq, eB]; exact Offset.disjoint S (by omega) (by omega) (by omega)]
  have e : gCont p (p.len - c₀) = decide (c₀ + 4 < p.len) := by
    simp only [gCont, show p.len - (p.len - c₀) = c₀ by omega]
  refine ⟨by show t'.cf = _; rw [c', e], fun _ => hX, fun hc => ⟨by omega, c₀ + 4, by omega, ?_, hX, v0', hpm'⟩⟩
  rw [e] at hc; exact of_decide_eq_true hc

include hn hl hfam hS hstk hsfit hss hsL hsb hidx hD in
/-- Two runs of the groups. -/
theorem gl_ct (T : Thash4Impl p.family p.n) (ht : f.t4 = T.code) (hst : T.stack + 16 ≤ stack) (hs63 : stack < 2 ^ 63)
    (m : Nat) :
    RelCT isa (fun a b => GInv p S sig sp idx dg m a ∧ GInv p S sig sp idx dg m b)
      (.loop (Impl.SlhDsa.X86_64.Verify.chainGroup p f) .b)
      fun a b => XS p S sig sp idx dg a ∧ XS p S sig sp idx dg b := by
  refine relLoop (gCont p) (fun m => m - 4) (fun m => ?_)
    (g_step hn hl hfam hS hstk hsfit hss hsL hsb hidx hD T ht hst hs63)
    (g_step hn hl hfam hS hstk hsfit hss hsL hsb hidx hD T ht hst hs63) m
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨⟨c₁, e₁, hc₁, r₁⟩, ⟨c₂, e₂, _, r₂⟩⟩ x₁ x₂
  obtain rfl : c₂ = c₁ := by omega
  exact gc_ct hn hl hfam hS hstk hsfit hss hsL hsb hidx T ht hst hs63 hD hc₁ _ _ _ _ _ _ ⟨r₁, r₂⟩ x₁ x₂

end

section
variable {p : Params} {S sig sp : Addr} {idx : Nat} {dg : Nat → Byte}
  (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) (hl : p.len = 2 * p.n + 3) {stack : Nat}
  (hstk : (below sp stack).Disjoint ⟨S, 2 ^ 16⟩) (hD : ∀ c < p.len, (dg c).toNat ≤ 15)

include hn hl hstk hD in
/-- The table, in one run: the run at group 0. -/
theorem xp_perm {t : State} (h : XP p S sig sp idx dg t) :
    WP isa (Impl.SlhDsa.X86_64.Verify.permTable p) t (GInv p S sig sp idx dg (p.len - 0)) := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hlen : p.len ≤ 67 := by omega_using [hn, hl]
  refine permTable_ok (dg := fun c => (dg c).toNat) (by omega) hlen h.1.bx h.1.hw
    (fun c hc => by rw [h.1.dig c hc]) hD fun u hb hP => ?_
  have hD' : ∀ {o l : Nat}, o + l ≤ 2 ^ 16 → (o + l ≤ 3040 ∨ 3168 ≤ o) →
      ∀ r ∈ [(⟨at' S 3040, 128⟩ : Region)], Region.Disjoint ⟨at' S o, l⟩ r := fun h₁ h₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact Offset.disjoint S (by omega) (by omega) (by omega)
  have hL := sorted_length (len := p.len) (dg := fun c => (dg c).toNat) hD
  refine ⟨0, rfl, by omega, h.1.of_frame hn32 (by omega) hstk (fun r hr => ?_) hb.rd hb.wr
      (hb.frame.sub fun r hr => ?_) hb.frame (hD' (by rw [oDigits_eq]; omega) (by rw [oDigits_eq]; omega)),
    by rw [var_keep hb.frame (hD' (by rw [oVar10]; omega) (by rw [oVar10]; omega)), h.2], fun i hi => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact hb.gpr _ (by decide) (by decide) (by decide) (by decide)
  · simp only [List.mem_singleton] at hr; subst hr
    exact sub_changes hn32 S _ (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
  · have hi' : i < (sortedBelow p.len (fun c => (dg c).toNat) 16).length := by rw [hL]; exact hi
    have hx := sorted_lt 16 (List.getElem_mem hi')
    rw [permAt, hP i hi', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), pmOf, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi', Option.getD_some]

include hn hl hD in
/-- Two runs of the table, from the same digits. -/
theorem pt_ct :
    RelCT isa (fun a b => XP p S sig sp idx dg a ∧ XP p S sig sp idx dg b)
      (Impl.SlhDsa.X86_64.Verify.permTable p) fun _ _ => True := by
  have hlen : p.len ≤ 67 := by omega_using [hn, hl]
  obtain ⟨dn, hdn⟩ : ∃ dn : Nat → Nat, dn = fun c => (dg c).toNat := ⟨_, rfl⟩
  have hDn : ∀ c < p.len, dn c ≤ 15 := fun c hc => by rw [hdn]; exact hD c hc
  let O : Nat → State → Prop := fun m t => ∃ s₀, OI p S dn s₀ m t
  let I : Nat → Nat → State → Prop := fun d m t => ∃ s₀, II p S dn s₀ d m t
  have hpro : ∀ a, XP p S sig sp idx dg a → WP isa (.block [.mov32 .rcx (.imm 0), .mov32 .rsi (.imm 0)]) a (O (16 - 0)) :=
    fun a ha => Proof.Sha3.X86_64.wp_mov32i fun s₁ u₁ => Proof.Sha3.X86_64.wp_mov32i fun s₂ u₂ => WP.block_nil
      ⟨s₂, 0, rfl, by omega, ⟨by rw [u₂.other _ (by decide), u₁.other _ (by decide), ha.1.bx], fun _ _ _ _ _ => rfl,
        rfl, rfl, Frame.refl _ _, fun c hc => by rw [u₂.mem, u₁.mem, ha.1.dig c hc, hdn],
        by rw [u₂.wr, u₁.wr]; exact ha.1.hw⟩, by rw [u₂.other _ (by decide), u₁.gpr]; rfl,
        by rw [u₂.gpr]; simp [sortedBelow], fun i hi => by simp [sortedBelow] at hi⟩
  have hO : ∀ m s, O m s → WP isa (Impl.SlhDsa.X86_64.Verify.permDigit p) s fun s' =>
      isa.eval .ne s' = some (ocont m) ∧ (ocont m = false → True) ∧ (ocont m = true → m - 1 < m ∧ O (m - 1) s') :=
    fun m s ⟨s₀, h⟩ => (ostep (by omega) hlen hDn m s h).mono fun s' ⟨e, _, hc⟩ =>
      ⟨e, fun _ => trivial, fun hct => ⟨(hc hct).1, s₀, (hc hct).2⟩⟩
  unfold Impl.SlhDsa.X86_64.Verify.permTable
  refine relSeq (ct_tpro fun a b ⟨ha, hb⟩ r hr => by
    rw [List.mem_singleton] at hr; subst hr; rw [ha.1.bx, hb.1.bx]) hpro hpro ?_
  refine RelCT.mono (relLoop ocont (fun m => m - 1) (fun m => ?_) hO hO (16 - 0)) (fun _ _ h => h)
    fun _ _ _ => trivial
  -- one digit
  by_cases hm : 1 ≤ m ∧ m ≤ 16
  swap
  · exact RelCT.of_false fun a _ ⟨⟨_, d, e, hd, _⟩, _⟩ => hm ⟨by omega, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, m = 16 - d := ⟨16 - m, by omega⟩
  have hd : d < 16 := by omega
  have hI : ∀ x, O (16 - d) x → WP isa (.block [.mov32 .rdx (.imm 0)]) x (I d (p.len - 0)) :=
    fun x ⟨s₀, hx⟩ => (ipre (by omega) hx hd).mono fun y hy => ⟨s₀, hy⟩
  have hIs : ∀ m t, I d m t → WP isa (.block (Impl.SlhDsa.X86_64.Verify.permStep p)) t fun t' =>
      isa.eval .ne t' = some (icont p m) ∧ (icont p m = false → ∃ s₀, IX p S dn s₀ d t') ∧
        (icont p m = true → m - 1 < m ∧ I d (m - 1) t') :=
    fun m t ⟨s₀, h⟩ => (istep hlen hd hDn m t h).mono fun t' ⟨e, hf, hc⟩ =>
      ⟨e, fun h' => ⟨s₀, hf h'⟩, fun h' => ⟨(hc h').1, s₀, (hc h').2⟩⟩
  unfold Impl.SlhDsa.X86_64.Verify.permDigit
  refine relSeq (ct_qpre fun a b ⟨⟨_, ha⟩, ⟨_, hb⟩⟩ r hr => by
    rw [List.mem_singleton] at hr; subst hr; obtain ⟨_, _, _, ha', _⟩ := ha; obtain ⟨_, _, _, hb', _⟩ := hb
    rw [ha'.bx, hb'.bx]) hI hI ?_
  refine relSeq (B₁ := fun t => ∃ s₀, IX p S dn s₀ d t) (B₂ := fun t => ∃ s₀, IX p S dn s₀ d t)
    (RelCT.mono (relLoop (icont p) (fun m => m - 1) (fun m => ?_) hIs hIs (p.len - 0)) (fun _ _ h => h)
    fun _ _ _ => trivial) (fun x h => ?_) (fun x h => ?_) ?_
  · refine ct_pstep hn hl fun x y ⟨⟨s₁, c₁, e₁, _, hb₁, hc₁, hd₁, hs₁, _⟩, ⟨s₂, c₂, e₂, _, hb₂, hc₂, hd₂, hs₂, _⟩⟩ r hr => ?_
    obtain rfl : c₂ = c₁ := by omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [hb₁.bx, hb₂.bx]
    · rw [hc₁, hc₂]
    · rw [hd₁, hd₂]
    · rw [hs₁, hs₂]
  · exact Levels.wpLoop (icont p) (fun m => m - 1) hIs _ h
  · exact Levels.wpLoop (icont p) (fun m => m - 1) hIs _ h
  · exact ct_tpost fun x y ⟨⟨_, _, hx, _⟩, ⟨_, _, hy, _⟩⟩ r hr => by
      rw [List.mem_singleton] at hr; subst hr; rw [hx, hy]

end

/-! ## The chains -/

/-- `wotsChains`' code depends on `p` only through `n` and `len`. -/
theorem c4code {p : Params} (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) (hl : p.len = 2 * p.n + 3)
    (g : Impl.SlhDsa.X86_64.Shake.Fns) :
    Impl.SlhDsa.X86_64.Verify.wotsChains p g = Impl.SlhDsa.X86_64.Verify.wotsChains (cp p.n p.hp) g := by
  simp only [Impl.SlhDsa.X86_64.Verify.wotsChains, Impl.SlhDsa.X86_64.Verify.chainGroup,
    Impl.SlhDsa.X86_64.Verify.permTable, Impl.SlhDsa.X86_64.Verify.permDigit,
    Impl.SlhDsa.X86_64.Verify.permStep, Impl.SlhDsa.X86_64.Verify.chainLane, Impl.SlhDsa.X86_64.Verify.endLane,
    Impl.SlhDsa.X86_64.Verify.stepBody, Impl.SlhDsa.X86_64.Verify.restoreLane, Impl.SlhDsa.X86_64.Verify.chainLanes,
    Impl.SlhDsa.X86_64.Verify.chainSig, Impl.SlhDsa.X86_64.Shake.layout, hl, cp_n, cp_len hn]

theorem wotsChains_depth {p : Params} {f : Impl.SlhDsa.X86_64.Shake.Fns} (h : f.t4.depth ≤ 1) :
    (Impl.SlhDsa.X86_64.Verify.wotsChains p f).depth ≤ 3 := by
  simp only [Impl.SlhDsa.X86_64.Verify.wotsChains, Impl.SlhDsa.X86_64.Verify.chainGroup,
    Impl.SlhDsa.X86_64.Verify.permTable, Impl.SlhDsa.X86_64.Verify.permDigit,
    Impl.SlhDsa.X86_64.Verify.stepBody, Impl.SlhDsa.X86_64.Verify.restoreLane, Impl.SlhDsa.X86_64.Verify.chainLanes, Impl.SlhDsa.X86_64.Verify.chainLane,
      Impl.SlhDsa.X86_64.Verify.endLane, Impl.SlhDsa.X86_64.Verify.overLanes, Impl.SlhDsa.X86_64.thashCall, Code.depth,
    Nat.max_le]
  omega_using [h]

/-- `wotsChains` is what `xmssPk` needs of its chains. -/
theorem chains4_ok {p : Params} {f : Impl.SlhDsa.X86_64.Shake.Fns} (T : Thash4Impl p.family p.n) (ht : f.t4 = T.code)
    (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) (hl : p.len = 2 * p.n + 3) (hfam : FamOk p)
    {stack : Nat} (hst : T.stack + 16 ≤ stack) (hs63 : stack < 2 ^ 63) :
    ChainsOk p stack (Impl.SlhDsa.X86_64.Verify.wotsChains p f) := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hlen : p.len ≤ 67 := by omega_using [hn, hl]
  have hxs : p.xmssSigLen = (p.len + p.hp) * p.n := rfl
  have hsL : p.len * p.n ≤ p.xmssSigLen := by rw [hxs, Nat.add_mul]; omega
  have hlB : p.n + 32 + p.len * p.n ≤ Layout.strideB := by
    rw [hl, show Layout.strideB = 2208 from rfl]; rcases hn with h | h | h <;> rw [h] <;> decide
  refine ⟨fun {S sig sp idx dg} E {t} h {pk a} henv => ?_, fun {S sig sp idx dg} E => ?_, ?_, ?_, ?_⟩
  · unfold Impl.SlhDsa.X86_64.Verify.wotsChains
    refine WP.seq (permTable_ok (dg := fun c => (dg c).toNat) (by omega) hlen h.1.bx h.1.hw
      (fun c hc => by rw [h.1.dig c hc]) E.hD fun u hb hP => ?_)
    have hg : ∀ r ∈ calleeSaved, u.gpr r = t.gpr r := fun r hr => by
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hb.gpr _ (by decide) (by decide) (by decide) (by decide)
    have hsp : u.gpr .rsp = sp := by rw [hg _ (by decide), h.1.sp]
    have hdj : ∀ {o l : Nat}, o + l ≤ 2 ^ 16 → (o + l ≤ 3040 ∨ 3168 ≤ o) →
        ∀ r ∈ [(⟨at' S 3040, 128⟩ : Region)], Region.Disjoint ⟨at' S o, l⟩ r := fun h₁ h₂ r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact Offset.disjoint S (by omega) (by omega) (by omega)
    have hdg : ∀ c < p.len, u.mem (at' S (Layout.oDigits + c)) = dg c := fun c hc => by
      rw [← h.1.dig c hc]
      exact frame_at hb.frame (hdj (l := 1) (by rw [oDigits_eq]; omega) (by rw [oDigits_eq]; omega))
    have henv' : Env p u.mem S pk a := Env.of_frame hn32 henv (hb.frame.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact sub_changes hn32 S _ (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))) E.hstk
    obtain ⟨hix, hsurj⟩ := permAt_facts (by omega) E.hD hP
    refine groupLoop_ok T ht hn hfam (by omega) (by omega) hlB hst hs63 E.hidx (by rw [hg _ (by decide), h.1.bx])
      (by rw [hg _ (by decide), h.1.r12]) (by rw [hg _ (by decide), h.1.r13])
      (by rw [var_keep hb.frame (hdj (by rw [oVar10]; omega) (by rw [oVar10]; omega)), h.2])
      (by rw [hb.wr]; exact h.1.hw) E.hS (by rw [hsp]; exact E.hstk) henv' (by rw [hb.rd]; exact h.1.hsr) E.hsfit E.hss hsL
      (by rw [hsp]; exact E.hsb) (fun c hc => by rw [hdg c hc]; exact E.hD c hc) hix hsurj fun s' g' r' w' e' F' => ?_
    rw [hsp] at F'
    refine ⟨fun r hr => by rw [g' r hr, hg r hr], by rw [r', hb.rd], by rw [w', hb.wr], fun c hc => ?_,
      (hb.frame.mono fun r hr => ?_).trans (F'.mono fun r hr => ?_)⟩
    · have hin : c * p.n + p.n ≤ p.xmssSigLen := by
        have : c * p.n + p.n ≤ p.len * p.n := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
        omega
      rw [e' c hc, hdg c hc, bytesAt_frame hb.frame (fun r hr => ?_) (by omega)]
      simp only [List.mem_singleton] at hr; subst hr
      exact (E.hss.sub_left (Offset.sub_base sig hin)).sub_right (Offset.sub_base S (by omega))
    · simp only [List.mem_singleton] at hr; subst hr; simp [chainsFrame]
    · simp only [chainsFrame, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with hr | rfl | rfl <;> simp_all
  · unfold Impl.SlhDsa.X86_64.Verify.wotsChains
    refine relSeq (pt_ct hn hl E.hD) (fun a ha => xp_perm hn hl E.hstk E.hD ha) (fun a ha => xp_perm hn hl E.hstk E.hD ha) ?_
    exact RelCT.mono (gl_ct hn hl hfam E.hS E.hstk E.hsfit E.hss hsL E.hsb E.hidx E.hD T ht hst hs63 _) (fun _ _ h => h)
      fun _ _ _ => trivial
  · have hB : ∀ i ∈ instrs (Impl.SlhDsa.X86_64.Verify.wotsChains p { f with t4 := .block [] }),
        (!Taint.clobbers i .rsp) = true := by
      rw [c4code hn hl]
      apply List.all_eq_true.mp
      rcases hn with h | h | h <;> rw [h] <;> kernel_rfl
    intro i hi
    by_cases h₀ : i ∈ instrs f.t4
    · exact T.nosp i (by rw [← ht]; exact h₀)
    · have := hB i (by
        simp only [Impl.SlhDsa.X86_64.Verify.wotsChains, Impl.SlhDsa.X86_64.Verify.chainGroup,
          Impl.SlhDsa.X86_64.Verify.stepBody, Impl.SlhDsa.X86_64.thashCall, instrs,
          List.mem_append, List.not_mem_nil, or_false, h₀] at hi ⊢
        exact hi)
      simpa using this
  · have hT := T.nomx
    rw [← ht] at hT
    rw [Code.allInstrs_eq] at hT ⊢
    simp only [Impl.SlhDsa.X86_64.Verify.wotsChains, Impl.SlhDsa.X86_64.Verify.chainGroup,
      Impl.SlhDsa.X86_64.Verify.permTable, Impl.SlhDsa.X86_64.Verify.permDigit,
      Impl.SlhDsa.X86_64.Verify.permStep,
      Impl.SlhDsa.X86_64.Verify.stepBody, Impl.SlhDsa.X86_64.Verify.restoreLane, Impl.SlhDsa.X86_64.Verify.chainLanes, Impl.SlhDsa.X86_64.Verify.chainLane,
      Impl.SlhDsa.X86_64.Verify.endLane, Impl.SlhDsa.X86_64.Verify.overLanes, Impl.SlhDsa.X86_64.thashCall,
      Impl.SlhDsa.X86_64.thashArgs, Impl.SlhDsa.X86_64.Verify.chainAt, Impl.SlhDsa.X86_64.Verify.digitOf,
      Impl.SlhDsa.X86_64.Verify.chainSig, Impl.SlhDsa.X86_64.setField, Impl.SlhDsa.X86_64.setFieldR, instrs, hT,
      List.all_append, Levels.copyWords_nm, Bool.and_true]
    simp [loadsMxcsr]
  · exact Nat.le_succ_of_le (wotsChains_depth (by rw [ht]; exact T.depth_le))

end VG.Proof.SlhDsa.X86_64.XmssCT
