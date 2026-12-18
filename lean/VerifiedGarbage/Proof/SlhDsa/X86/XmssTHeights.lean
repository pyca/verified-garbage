module

-- separate module: the heights and the call of `levels`, a stage of `xmssTree`'s proof rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.X86.XmssTLeaves
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Proof.SlhDsa.X86.XmssTLeaves
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint
meta import VerifiedGarbage.Proof.SlhDsa.X86.Copy
meta import VerifiedGarbage.Proof.Framework.X86.SseTaint

/-!
# SLH-DSA (SHAKE) on x86 (32-bit), `xmssTree`: the heights' block

After the leaves (`Lv`: the `2^h′` leaves at `oN` and the WOTS⁺ signature),
the block before the call of `levels`: `esi ← sig + len·n` (`hb1`), the
authentication path zeroed through it and `levels`'s variables and
arguments set (`hb2`, `HB`).

Then the call of `levels`: its precondition (`lpre`), and from its
postcondition the root of the tree at `oN` and the XMSS signature at `sig`
(`lpost`, `HP`): the leaves at `oN` are the tree's (`upNodes_xmss`), and the
nodes `levels` XORs into the zeroed path the siblings `xmss_sign` takes
(`pick_xmss`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.XmssT

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece P0 E0 frameR LeafEnd)
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.SlhDsa (wotsAdrs treeAdrs upNodes pick xorB)
open VG.Proof.SlhDsa.X86_64.XmssTree (leaf leaf_eq upNodes_xmss pick_xmss xorB_zero)

/-- After the leaves. -/
structure Lv (p : Params) (stack : Nat) (s₀ s : State) : Prop where
  ctx : Ctx p stack s₀ s
  nodes : ∀ k < 2 ^ p.hp, bytesAt s.mem (at' (scrA s₀) (Layout.oN + k * p.n)) p.n =
    leaf p (skOf p s₀) (pkOf p s₀) (aOf p s₀) k
  wsig : (arg s₀ 1).toNat < 2 ^ p.hp → bytesAt s.mem (sigA s₀) (p.len * p.n) =
    wotsSign p (msgOf p s₀) (skOf p s₀) (pkOf p s₀) (wotsAdrs (aOf p s₀) (arg s₀ 1).toNat)

theorem Lv.of {p : Params} {stack : Nat} {s₀ s : State} (hps : PS p)
    (h : LInv p stack (2 ^ p.hp / 4) (2 ^ p.hp / 4) s₀ s) : Lv p stack s₀ s := by
  have h4 := hps.pow4
  have e : 4 * (2 ^ p.hp / 4) = 2 ^ p.hp := by omega_arith
  exact ⟨h.ctx, by rw [← e]; exact h.nodes, by rw [← e]; exact h.wsig⟩

/-! ## `esi ← sig + len·n` -/

/-- The first part of the block. -/
abbrev hb1 (p : Params) : List Instr :=
  [.mov .esi (.mem Impl.SlhDsa.X86.Xmss.aSig), .alu .add .esi (.imm (BitVec.ofNat 32 (p.len * p.n))),
    .mov .eax (.imm 0)]

/-- The rest. -/
abbrev hb2 (p : Params) : List Instr :=
  (List.range (p.hp * p.n / 4)).map (fun w => .store (Impl.SlhDsa.X86.at_ .esi (4 * w)) .eax) ++
    Impl.SlhDsa.X86.Tree.setParams (.mem Impl.SlhDsa.X86.Xmss.aIdx) (.imm 0) (.imm 0) (.imm 2) (.imm 0) ++
    Impl.SlhDsa.X86.scr .eax Layout.oN ++
    ([.mov .ecx (.imm (BitVec.ofNat 32 (2 ^ p.hp))), .mov .edx (.imm 0)] : List Instr)

theorem hb_eq (p : Params) (t4name ln : String) (t4 : Prog isa) :
    Impl.SlhDsa.X86.Xmss.heights (Impl.SlhDsa.X86.Shake.layout p) p.hp t4name ln t4 =
      .seq (.block (hb1 p ++ hb2 p))
        (Impl.MlKem.X86.callWith [.esi, .edx, .ecx, .eax] ln
          (Impl.SlhDsa.X86.Tree.levels (Impl.SlhDsa.X86.Shake.layout p) t4name t4)) := by
  simp only [Impl.SlhDsa.X86.Xmss.heights, hb1, hb2, List.cons_append, List.nil_append, List.append_assoc]
  rfl

/-- After the first part. -/
def A3 (p : Params) (stack : Nat) (s₀ s : State) : Prop :=
  Lv p stack s₀ s ∧ s.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (p.len * p.n) ∧ s.gpr .eax = 0

theorem Lv.regs {p : Params} {stack : Nat} {s₀ s s' : State} (h : Lv p stack s₀ s)
    (hm : s'.mem = s.mem) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) (hb : s'.gpr .ebx = s.gpr .ebx)
    (hs : s'.gpr .esp = s.gpr .esp) : Lv p stack s₀ s' where
  ctx := ⟨by rw [hb, h.ctx.bx], by rw [hs, h.ctx.sp], by rw [hrd, h.ctx.rd], by rw [hwr, h.ctx.wr],
    by rw [hm]; exact h.ctx.fr⟩
  nodes := by rw [hm]; exact h.nodes
  wsig := by rw [hm]; exact h.wsig

theorem hb1_wp {p : Params} {stack : Nat} {s₀ s : State} (he : Ent p stack s₀) (h : Lv p stack s₀ s) :
    WP isa (.block (hb1 p)) s (A3 p stack s₀) := by
  simp only [hb1, Impl.SlhDsa.X86.Xmss.aSig, Impl.SlhDsa.X86.argAt, Impl.SlhDsa.X86.at_]
  refine wp_ldm' h.ctx.sp (addr_arg s₀ 0) (arg_in he h.ctx (by decide)) fun s₁ u₁ => ?_
  refine wp_addi fun s₂ u₂ => wp_movi fun s₃ u₃ => WP.block_nil ⟨?_, ?_, u₃.gpr⟩
  · exact h.regs (by rw [u₃.mem, u₂.mem, u₁.mem]) (by rw [u₃.rd, u₂.rd, u₁.rd]) (by rw [u₃.wr, u₂.wr, u₁.wr])
      (by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)])
      (by rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide)])
  · rw [u₃.other _ (by decide), u₂.gpr, u₁.gpr, h.ctx.arg he (by decide)]

theorem hb1_taint (p : Params) :
    (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (hb1 p)) (.block [] 1024)).isSome = true := by
  rfl

theorem hb2_taint {p : Params} (hps : PS p) :
    (VG.X86.sseTaint.check (τr [.esp, .ebx, .esi]) (.block (hb2 p)) (.block [] 1024)).isSome = true := by
  rcases hps.cases with ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩ <;> simp only [hb2, h1, h3] <;> taint_decide

/-! ## The authentication path zeroed -/

section Zeros
variable {A : Addr} {A32 : BitVec 32} {W : Nat} (hA : ∀ w < W, addr A32 (4 * w) = A + BitVec.ofNat 64 (4 * w))
  (hW4 : 4 * W < 2 ^ 64) {m₀ : Mem} {g : Reg → BitVec 32} {rd wr : List Region} (hesi : g .esi = A32)
  (heax : g .eax = 0) (hwr : ∀ w < W, InRegions wr (A + BitVec.ofNat 64 (4 * w)) 4)
include hA hW4 hesi heax hwr

/-- The stores of `eax = 0` at `esi + 4w`, `w < W`. -/
theorem zeros_wp : ∀ c b, b + c = W → ∀ {s : State} {is : List Instr} {Q : State → Prop},
    s.gpr = g → s.rd = rd → s.wr = wr → (∀ w < b, s.mem.readW (A + BitVec.ofNat 64 (4 * w)) 32 = 0) →
    Frame [⟨A, 4 * W⟩] m₀ s.mem →
    (∀ s', s'.gpr = g → s'.rd = rd → s'.wr = wr → (∀ w < W, s'.mem.readW (A + BitVec.ofNat 64 (4 * w)) 32 = 0) →
      Frame [⟨A, 4 * W⟩] m₀ s'.mem → WP isa (.block is) s' Q) →
    WP isa (.block ((List.range' b c).map (fun w => .store (Impl.SlhDsa.X86.at_ .esi (4 * w)) .eax) ++ is)) s Q
  | 0, b, hbc, s, is, Q, hg, hrd, hwr', hz, hf, k => by
    obtain rfl : b = W := by omega_arith
    exact k s hg hrd hwr' hz hf
  | c + 1, b, hbc, s, is, Q, hg, hrd, hwr', hz, hf, k => by
    rw [List.range'_succ, List.map_cons, List.cons_append]
    refine wp_stm (B := A32) (by rw [hg, hesi]) (by rw [hA b (by omega_arith), hwr']; exact hwr b (by omega_arith))
      fun s' u => ?_
    refine zeros_wp c (b + 1) (by omega_arith) (by rw [u.gpr, hg]) (by rw [u.rd, hrd]) (by rw [u.wr, hwr'])
      (fun w hw => ?_) ?_ k
    · rw [u.mem, hA b (by omega_arith), hg, heax]
      by_cases e : w = b
      · subst e; rw [Mem.readW_writeW_self32]
      · rw [Mem.readW_writeW_sep (Offset.sep A (by omega_arith) (by omega_arith) (by omega_arith)) (by decide)]
        exact hz w (by omega_arith)
    · rw [u.mem, hA b (by omega_arith)]
      exact hf.writeW (List.mem_singleton_self _) _ (Offset.contains_base A (by omega_arith) (by omega_arith))

end Zeros

/-- The bytes of zero words are zero. -/
theorem zero_bytes {m : Mem} {A : Addr} {W : Nat} (h : ∀ w < W, m.readW (A + BitVec.ofNat 64 (4 * w)) 32 = 0)
    {i : Nat} (hi : i < 4 * W) : m (A + BitVec.ofNat 64 i) = 0 := by
  have e := Mem.readW_byte m (A + BitVec.ofNat 64 (4 * (i / 4))) (i := i % 4) (Nat.mod_lt _ (by decide))
  rw [h (i / 4) (by omega_arith), BitVec.add_assoc, BitVec.ofNat_add_ofNat,
    show 4 * (i / 4) + i % 4 = i by omega_arith] at e
  rw [e]; apply BitVec.eq_of_toNat_eq; simp

/-! ## The rest of the block -/

/-- Before the call of `levels`. -/
structure HB (p : Params) (stack : Nat) (s₀ s : State) : Prop where
  lv : Lv p stack s₀ s
  esi : s.gpr .esi = arg s₀ 0 + BitVec.ofNat 32 (p.len * p.n)
  eax : s.gpr .eax = s₀.gpr .ebx + BitVec.ofNat 32 Layout.oN
  ecx : s.gpr .ecx = BitVec.ofNat 32 (2 ^ p.hp)
  edx : s.gpr .edx = 0
  zero : ∀ i < p.hp * p.n, s.mem (sigA s₀ + BitVec.ofNat 64 (p.len * p.n + i)) = 0
  v0 : s.mem.readW (at' (scrA s₀) (Layout.oVar 4 0)) 32 = arg s₀ 1
  v5 : s.mem.readW (at' (scrA s₀) (Layout.oVar 4 5)) 32 = 0
  v6 : s.mem.readW (at' (scrA s₀) (Layout.oVar 4 6)) 32 = 0
  v7 : s.mem.readW (at' (scrA s₀) (Layout.oVar 4 7)) 32 = 2
  v8 : s.mem.readW (at' (scrA s₀) (Layout.oVar 4 8)) 32 = 0

theorem hb2_wp {p : Params} {stack : Nat} {s₀ s : State} (he : Ent p stack s₀) (h : A3 p stack s₀ s) :
    WP isa (.block (hb2 p)) s (HB p stack s₀) := by
  obtain ⟨hl, hesi, heax⟩ := h
  have hc := hl.ctx
  have hps := he.ps
  have hn32 := hps.n32
  have hln := hps.lnLe
  have hsl := sigLen_eq p
  have hpn := hps.hpn
  have hsf := he.sigFit
  have h32 := (arg s₀ 0).isLt
  have hS := he.fit
  have hpn' : p.hp * p.n ≤ 288 := Nat.mul_le_mul hps.hp9 hn32
  have eW : 4 * (p.hp * p.n / 4) = p.hp * p.n := by omega_arith
  obtain ⟨A, eA⟩ : ∃ A, A = sigA s₀ + BitVec.ofNat 64 (p.len * p.n) := ⟨_, rfl⟩
  have hA : ∀ w < p.hp * p.n / 4, addr (arg s₀ 0 + BitVec.ofNat 32 (p.len * p.n)) (4 * w) =
      A + BitVec.ofNat 64 (4 * w) := fun w hw => by
    rw [Proof.MlKem.X86.addr_add (by omega_arith), eA, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  have hsigW : (⟨sigA s₀, p.xmssSigLen⟩ : Region) ∈ s.wr := by rw [hc.wr, he.R.wr_eq]; simp
  have hAs : Region.Sub ⟨A, p.hp * p.n⟩ ⟨sigA s₀, p.xmssSigLen⟩ := by rw [eA]; exact Offset.sub_base _ (by omega_arith)
  simp only [hb2, List.range_eq_range', List.append_assoc]
  refine zeros_wp (A := A) (W := p.hp * p.n / 4) hA (by omega_arith) (m₀ := s.mem) (g := s.gpr) (rd := s.rd)
    (wr := s.wr) hesi heax (fun w hw => ⟨_, hsigW, by
      rw [eA, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact Offset.contains_base _ (by omega_arith) (by omega_arith)⟩)
    (p.hp * p.n / 4) 0 (by omega_arith) rfl rfl rfl (fun _ h => absurd h (by omega_arith)) (Frame.refl _ _)
    fun s₁ g₁ r₁ w₁ z₁ f₁ => ?_
  rw [eW] at f₁
  -- the state after the zeros
  have hc₁ : Ctx p stack s₀ s₁ := hc.step (by rw [g₁]) (by rw [g₁]) r₁ w₁ f₁ fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, by simp [W], hAs⟩
  have b₁ : s₁.gpr .ebx = s₀.gpr .ebx := hc₁.bx
  have ad : ∀ i, i ≤ 8 → addr (s₀.gpr .ebx) (Layout.oVar 4 i) = at' (scrA s₀) (Layout.oVar 4 i) := fun i hi =>
    addr_scr hS (by rw [eVar]; omega_arith)
  have hwS : (⟨scrA s₀, 65536⟩ : Region) ∈ s.wr := by rw [hc.wr, he.R.wr_eq]; simp [scratchLen]
  have inV : ∀ (t : State), t.wr = s.wr → ∀ i, i ≤ 8 → InRegions t.wr (addr (s₀.gpr .ebx) (Layout.oVar 4 i)) 4 :=
    fun t ht i hi => by rw [ht, ad i hi]; exact in_scr hwS (by rw [eVar]; omega_arith)
  simp only [Impl.SlhDsa.X86.Tree.setParams, Impl.SlhDsa.X86.Tree.var, Impl.SlhDsa.X86.Xmss.aIdx,
    Impl.SlhDsa.X86.argAt, Impl.SlhDsa.X86.at_, Impl.SlhDsa.X86.scr, List.cons_append, List.nil_append]
  refine wp_ldm' hc₁.sp (addr_arg s₀ 1) (arg_in he hc₁ (by decide)) fun t₁ e₁ => ?_
  refine wp_stm (B := s₀.gpr .ebx) (by rw [e₁.other _ (by decide), b₁]) (inV _ (by rw [e₁.wr, w₁]) 0 (by decide))
    fun t₂ e₂ => wp_movi fun t₃ e₃ => ?_
  refine wp_stm (B := s₀.gpr .ebx) (by rw [e₃.other _ (by decide), e₂.gpr, e₁.other _ (by decide), b₁])
    (inV _ (by rw [e₃.wr, e₂.wr, e₁.wr, w₁]) 5 (by decide)) fun t₄ e₄ => wp_movi fun t₅ e₅ => ?_
  refine wp_stm (B := s₀.gpr .ebx) (by rw [e₅.other _ (by decide), e₄.gpr, e₃.other _ (by decide), e₂.gpr,
    e₁.other _ (by decide), b₁]) (inV _ (by rw [e₅.wr, e₄.wr, e₃.wr, e₂.wr, e₁.wr, w₁]) 6 (by decide))
    fun t₆ e₆ => wp_movi fun t₇ e₇ => ?_
  refine wp_stm (B := s₀.gpr .ebx) (by rw [e₇.other _ (by decide), e₆.gpr, e₅.other _ (by decide), e₄.gpr,
    e₃.other _ (by decide), e₂.gpr, e₁.other _ (by decide), b₁])
    (inV _ (by rw [e₇.wr, e₆.wr, e₅.wr, e₄.wr, e₃.wr, e₂.wr, e₁.wr, w₁]) 7 (by decide)) fun t₈ e₈ => wp_movi fun t₉ e₉ => ?_
  refine wp_stm (B := s₀.gpr .ebx) (by rw [e₉.other _ (by decide), e₈.gpr, e₇.other _ (by decide), e₆.gpr,
    e₅.other _ (by decide), e₄.gpr, e₃.other _ (by decide), e₂.gpr, e₁.other _ (by decide), b₁])
    (inV _ (by rw [e₉.wr, e₈.wr, e₇.wr, e₆.wr, e₅.wr, e₄.wr, e₃.wr, e₂.wr, e₁.wr, w₁]) 8 (by decide))
    fun t₁₀ e₁₀ => ?_
  refine wp_mov fun t₁₁ e₁₁ => wp_addi fun t₁₂ e₁₂ => wp_movi fun t₁₃ e₁₃ => wp_movi fun t₁₄ e₁₄ =>
    WP.block_nil ?_
  -- the memory
  have a1 : t₁.gpr .eax = arg s₀ 1 := by rw [e₁.gpr, hc₁.arg he (by decide)]
  have hm : t₁₄.mem = ((((s₁.mem.writeW (at' (scrA s₀) (Layout.oVar 4 0)) (arg s₀ 1)).writeW
      (at' (scrA s₀) (Layout.oVar 4 5)) (0 : BitVec 32)).writeW (at' (scrA s₀) (Layout.oVar 4 6)) (0 : BitVec 32)).writeW
      (at' (scrA s₀) (Layout.oVar 4 7)) (2 : BitVec 32)).writeW (at' (scrA s₀) (Layout.oVar 4 8)) (0 : BitVec 32) := by
    rw [e₁₄.mem, e₁₃.mem, e₁₂.mem, e₁₁.mem, e₁₀.mem, e₉.gpr, e₉.mem, e₈.mem, e₇.gpr, e₇.mem, e₆.mem, e₅.gpr,
      e₅.mem, e₄.mem, e₃.gpr, e₃.mem, e₂.mem, a1, e₁.mem, ad 0 (by decide), ad 5 (by decide),
      ad 6 (by decide), ad 7 (by decide), ad 8 (by decide)]
  have hV : ∀ i, i ≤ 8 → Region.Contains ⟨at' (scrA s₀) (Layout.oVar 4 0), 72⟩ (at' (scrA s₀) (Layout.oVar 4 i))
      (32 / 8) := fun i hi => Offset.contains _ (by rw [eVar, eVar]; omega_arith) (by rw [eVar, eVar]; omega_arith)
        (by rw [eVar]; omega_arith)
  have FV : Frame [⟨at' (scrA s₀) (Layout.oVar 4 0), 72⟩] s₁.mem t₁₄.mem := by
    rw [hm]
    exact (((((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (hV 0 (by decide))).writeW
      (List.mem_singleton_self _) _ (hV 5 (by decide))).writeW (List.mem_singleton_self _) _
      (hV 6 (by decide))).writeW (List.mem_singleton_self _) _ (hV 7 (by decide))).writeW
      (List.mem_singleton_self _) _ (hV 8 (by decide))
  have hsep : ∀ i j, i ≤ 8 → j ≤ 8 → i ≠ j →
      Mem.Sep (at' (scrA s₀) (Layout.oVar 4 i)) (32 / 8) (at' (scrA s₀) (Layout.oVar 4 j)) (32 / 8) :=
    fun i j hi hj hij => Offset.sep _ (by rw [eVar, eVar]; omega_arith) (by rw [eVar]; omega_arith)
      (by rw [eVar]; omega_arith)
  have F2 : Frame [⟨A, p.hp * p.n⟩, ⟨at' (scrA s₀) (Layout.oVar 4 0), 72⟩] s.mem t₁₄.mem :=
    (f₁.mono fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp).trans
      (FV.mono fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp)
  have hVs : Region.Sub ⟨at' (scrA s₀) (Layout.oVar 4 0), 72⟩ ⟨at' (scrA s₀) (Layout.oFrame 4), 256⟩ :=
    Offset.sub _ (by rw [eVar]; simp only [Layout.oFrame, Layout.oVars]; omega_arith)
      (by rw [eVar]; simp only [Layout.oFrame, Layout.oVars]; omega_arith)
  have hregs : ∀ r, r ≠ .eax → r ≠ .ecx → r ≠ .edx → t₁₄.gpr r = s.gpr r := fun r h₁ h₂ h₃ => by
    rw [e₁₄.other _ h₃, e₁₃.other _ h₂, e₁₂.other _ h₁, e₁₁.other _ h₁, e₁₀.gpr, e₉.other _ h₁, e₈.gpr,
      e₇.other _ h₁, e₆.gpr, e₅.other _ h₁, e₄.gpr, e₃.other _ h₁, e₂.gpr, e₁.other _ h₁, g₁]
  have hrd : t₁₄.rd = s.rd := by
    rw [e₁₄.rd, e₁₃.rd, e₁₂.rd, e₁₁.rd, e₁₀.rd, e₉.rd, e₈.rd, e₇.rd, e₆.rd, e₅.rd, e₄.rd, e₃.rd, e₂.rd, e₁.rd, r₁]
  have hwr : t₁₄.wr = s.wr := by
    rw [e₁₄.wr, e₁₃.wr, e₁₂.wr, e₁₁.wr, e₁₀.wr, e₉.wr, e₈.wr, e₇.wr, e₆.wr, e₅.wr, e₄.wr, e₃.wr, e₂.wr, e₁.wr, w₁]
  have hsigV : Region.Disjoint ⟨sigA s₀, p.xmssSigLen⟩ ⟨at' (scrA s₀) (Layout.oVar 4 0), 72⟩ :=
    (sig_scr he.R.out_scr (by rw [eVar, eT]; omega_arith)).symm
  refine ⟨⟨hc.step (hregs _ (by decide) (by decide) (by decide)) (hregs _ (by decide) (by decide) (by decide))
      hrd hwr F2 fun r hr => ?_, fun k hk => ?_, fun hi => ?_⟩, ?_, ?_, ?_, ?_, fun i hi => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, by simp [W], hAs⟩
    · exact ⟨_, by simp [W, changes], hVs⟩
  · have hk2 : (k + 1) * p.n ≤ 512 * p.n := Nat.mul_le_mul_right _ (by have := hps.pow; omega_arith)
    rw [Proof.MlKem.bytesAt_frame F2 (fun r hr => ?_) (by omega_arith)]
    · exact hl.nodes k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact (sig_scr he.R.out_scr (by rw [eN, eT]; rw [Nat.add_mul, Nat.one_mul] at hk2; omega_arith)).sub_right hAs
    · exact Offset.disjoint _ (.inr (by rw [eN, eVar]; omega_arith)) (by rw [eN]; rw [Nat.add_mul, Nat.one_mul] at hk2; omega_arith)
        (by rw [eVar]; omega_arith)
  · rw [Proof.MlKem.bytesAt_frame F2 (fun r hr => ?_) (by omega_arith)]
    · exact hl.wsig hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [eA]; exact Offset.base_disjoint _ (Nat.le_refl _) (by omega_arith)
    · exact hsigV.sub_left (Region.sub_prefix (by omega_arith))
  · rw [hregs _ (by decide) (by decide) (by decide), hesi]
  · rw [e₁₄.other _ (by decide), e₁₃.other _ (by decide), e₁₂.gpr, e₁₁.gpr, e₁₀.gpr, e₉.other _ (by decide), e₈.gpr,
      e₇.other _ (by decide), e₆.gpr, e₅.other _ (by decide), e₄.gpr, e₃.other _ (by decide), e₂.gpr,
      e₁.other _ (by decide), b₁]
  · rw [e₁₄.other _ (by decide), e₁₃.gpr]
  · rw [e₁₄.gpr]
  · rw [frame_byte FV fun r hr => ?_]
    · have := zero_bytes z₁ (i := i) (by omega_arith)
      rwa [eA, BitVec.add_assoc, BitVec.ofNat_add_ofNat] at this
    simp only [List.mem_singleton] at hr; subst hr
    exact hsigV.sub_left (Offset.sub_base _ (by omega_arith))
  · rw [hm, Mem.readW_writeW_sep (hsep 0 8 (by decide) (by decide) (by decide)) (by decide),
      Mem.readW_writeW_sep (hsep 0 7 (by decide) (by decide) (by decide)) (by decide),
      Mem.readW_writeW_sep (hsep 0 6 (by decide) (by decide) (by decide)) (by decide),
      Mem.readW_writeW_sep (hsep 0 5 (by decide) (by decide) (by decide)) (by decide), Mem.readW_writeW_self32]
  · rw [hm, Mem.readW_writeW_sep (hsep 5 8 (by decide) (by decide) (by decide)) (by decide),
      Mem.readW_writeW_sep (hsep 5 7 (by decide) (by decide) (by decide)) (by decide),
      Mem.readW_writeW_sep (hsep 5 6 (by decide) (by decide) (by decide)) (by decide), Mem.readW_writeW_self32]
  · rw [hm, Mem.readW_writeW_sep (hsep 6 8 (by decide) (by decide) (by decide)) (by decide),
      Mem.readW_writeW_sep (hsep 6 7 (by decide) (by decide) (by decide)) (by decide), Mem.readW_writeW_self32]
  · rw [hm, Mem.readW_writeW_sep (hsep 7 8 (by decide) (by decide) (by decide)) (by decide), Mem.readW_writeW_self32]
  · rw [hm, Mem.readW_writeW_self32]

/-- The code of `levels`. -/
abbrev levelsC (p : Params) (t4name : String) (t4 : Prog isa) : Prog isa :=
  Impl.SlhDsa.X86.Tree.levels (Impl.SlhDsa.X86.Shake.layout p) t4name t4

/-- `levels`'s entry state. -/
abbrev lEnt (s₀ v : State) (p : Params) : State :=
  (pushed [.esi, .edx, .ecx, .eax] v).callEntry.withRegions (rdC s₀ 4) (wrC s₀ (p.len * p.n) (p.hp * p.n))

/-- The arguments a callee of four arguments sees. -/
theorem args4 {p : Params} {stack : Nat} {s₀ v : State} (he : Ent p stack s₀) (hc : Ctx p stack s₀ v)
    (rd wr : List Region) :
    arg ((pushed [.esi, .edx, .ecx, .eax] v).callEntry.withRegions rd wr) 0 = v.gpr .eax ∧
      arg ((pushed [.esi, .edx, .ecx, .eax] v).callEntry.withRegions rd wr) 1 = v.gpr .ecx ∧
      arg ((pushed [.esi, .edx, .ecx, .eax] v).callEntry.withRegions rd wr) 2 = v.gpr .edx ∧
      arg ((pushed [.esi, .edx, .ecx, .eax] v).callEntry.withRegions rd wr) 3 = v.gpr .esi := by
  have hfit : 4 * [Reg.esi, .edx, .ecx, .eax].length + 4 ≤ (v.gpr .esp).toNat := by
    rw [hc.espNat he]; have := he.sp; have := he.st; simp only [List.length_cons, List.length_nil]; omega_arith
  simp only [arg_withRegions]
  exact ⟨callEntry_arg hfit (by decide) (i := 0) (by decide), callEntry_arg hfit (by decide) (i := 1) (by decide),
    callEntry_arg hfit (by decide) (i := 2) (by decide), callEntry_arg hfit (by decide) (i := 3) (by decide)⟩

/-- A word of `scratch` at a callee's entry. -/
theorem ent_readW {p : Params} {stack : Nat} {s₀ v : State} (he : Ent p stack s₀) (hc : Ctx p stack s₀ v)
    {rs : List Reg} (hrs : .esp ∉ rs) (hk : 20 + 4 * rs.length ≤ stack) {o : Nat} (ho : o + 4 ≤ 65536) :
    (pushed rs v).callEntry.mem.readW (at' (scrA s₀) o) 32 = v.mem.readW (at' (scrA s₀) o) 32 := by
  have hfit : 4 * rs.length + 4 ≤ (v.gpr .esp).toNat := by rw [hc.espNat he]; have := he.sp; omega_arith
  refine (callEntry_frame hfit hrs).readW (r := ⟨at' (scrA s₀) o, 4⟩) (Region.contains_self _ _) (fun r hr => ?_)
    (by decide)
  simp only [List.mem_singleton] at hr; subst hr
  exact ((he.stkS (vstk_sub he hc (by omega_arith))).sub_right (Offset.sub_base _ (by
    simp only [scratchLen]; omega_arith))).symm

section LCall
variable {p : Params} {stack stkL : Nat} {s₀ v : State} (he : Ent p stack s₀) (hL : 36 + stkL ≤ stack)
include he hL

omit hL in
theorem lfacts (h : HB p stack s₀ v) :
    heightsOf (lEnt s₀ v p) = p.hp ∧ (arg (lEnt s₀ v p) 1).toNat = 2 ^ p.hp ∧
      (arg (lEnt s₀ v p) 2).toNat = 0 ∧
      (arg (lEnt s₀ v p) 0).setWidth 64 = at' (scrA s₀) Layout.oN ∧
      (arg (lEnt s₀ v p) 3).setWidth 64 = sigA s₀ + BitVec.ofNat 64 (p.len * p.n) ∧
      scrA (lEnt s₀ v p) = scrA s₀ ∧
      (lEnt s₀ v p).gpr .esp = s₀.gpr .esp - BitVec.ofNat 32 (20 + 4 * 4) := by
  have hc := h.lv.ctx
  have hp512 := he.ps.pow
  have hln := he.ps.lnLe
  have hsl := sigLen_eq p
  have hsf := he.sigFit
  have hpn : 48 ≤ p.hp * p.n := Nat.mul_le_mul he.ps.hp3 he.ps.n16
  obtain ⟨a0, a1, a2, a3⟩ := args4 he hc (rdC s₀ 4) (wrC s₀ (p.len * p.n) (p.hp * p.n))
  have h2 : (arg (lEnt s₀ v p) 1).toNat = 2 ^ p.hp := by rw [a1, h.ecx, toNat_ofNat_lt (by omega_arith)]
  refine ⟨by simp only [heightsOf]; rw [h2, Nat.log2_two_pow], h2, by rw [a2, h.edx]; rfl, ?_, ?_, ?_, ?_⟩
  · rw [a0, h.eax]; exact addr_scr he.fit (by rw [eN]; omega_arith)
  · rw [a3, h.esi]; exact Proof.MlKem.X86.ea_off (by omega_arith)
  · rw [scrA, State.withRegions_gpr, callEntry_gpr' _ _ (by decide), hc.bx]
  · rw [State.withRegions_gpr, callee_esp hc]; rfl

theorem lpre (h : HB p stack s₀ v) :
    CallPre (levelsContract p stkL) [.esi, .edx, .ecx, .eax] (rdC s₀ 4) (wrC s₀ (p.len * p.n) (p.hp * p.n)) v := by
  have hc := h.lv.ctx
  have hps := he.ps
  have hn32 := hps.n32
  have hp512 := hps.pow
  have hp3 := hps.hp3
  have hp9 := hps.hp9
  have hsl := sigLen_eq p
  obtain ⟨hlog, h1, h2, e0, e3, hS, -⟩ := lfacts he h
  have h4 : [Reg.esi, .edx, .ecx, .eax].length = 4 := rfl
  have hd : p.len * p.n + p.hp * p.n ≤ p.xmssSigLen := by omega_arith
  have hR := callee_regions he hc (rs := [.esi, .edx, .ecx, .eax]) (stk := stkL) (by rw [h4]; omega_arith) hd
  obtain ⟨cov, covw⟩ := callee_cov he hc (rs := [.esi, .edx, .ecx, .eax]) hd
  have hv : ∀ i, i ≤ 8 → varAt (lEnt s₀ v p).mem (scrA (lEnt s₀ v p)) 4 i =
      (v.mem.readW (at' (scrA s₀) (Layout.oVar 4 i)) 32).toNat := fun i hi => by
    simp only [varAt]
    rw [hS, State.withRegions_mem, ent_readW he hc (by decide) (by rw [h4]; omega_arith) (by rw [eVar]; omega_arith)]
  refine ⟨⟨?_, ⟨pkOf p s₀, aOf p s₀, ?_⟩, .inl (by rw [e0, hS]), by rw [hlog]; omega_arith,
    by rw [hlog, h2]; omega_arith, by rw [hlog, h1], ?_, ?_, fun _ => ?_, fun e => ?_⟩, cov, covw⟩
  · rw [hlog, e3]; exact hR
  · rw [hS, State.withRegions_mem]; exact ent_env he hc (by decide) (by rw [h4]; omega_arith)
  · rw [hv 0 (by decide), h.v0]; have := he.idx; omega_arith
  · rw [hv 5 (by decide), h.v5, h1]; have : 2 ^ p.hp ≤ 2 ^ 31 := by omega_arith
    simpa using this
  · rw [h1, eSlots]; have := Nat.mul_le_mul (show 2 ^ p.hp + 8 ≤ 520 by omega_arith) hn32; omega_arith
  · rw [e0, hS] at e
    exact absurd e (Offset.add_ofNat_ne _ (by rw [eN]; decide) (by rw [eRoots]; decide) (by rw [eN, eRoots]; decide))

end LCall

/-! ## What `levels` changes -/

theorem lc_sub {p : Params} (hn : p.n ≤ 32) {S sig : Addr} {c X d l : Nat} {B : Region}
    (hc : (c + 8) * p.n ≤ 32 * Layout.nodeSlots) (hX : d + l ≤ X) :
    ∀ r ∈ levelsChanges p S (at' S Layout.oN) c ++ [⟨sig + BitVec.ofNat 64 d, l⟩, B],
      ∃ R ∈ changes p S ++ [⟨sig, X⟩, B], Region.Sub r R := by
  intro r hr
  simp only [levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with (⟨k, hk, rfl⟩ | (rfl | rfl | rfl | rfl | rfl)) | (rfl | rfl)
  · refine ⟨⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩, ?_, Region.sub_prefix (by
      simp only [Layout.strideA]; omega_arith)⟩
    simp only [changes, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons]
    exact .inl (.inl (.inr ⟨k, hk, .inl rfl⟩))
  · exact ⟨_, by simp [changes], fun _ h => h⟩
  · exact ⟨_, by simp [changes], fun _ h => h⟩
  · exact ⟨⟨at' S (Layout.oFrame 4), 256⟩, by simp [changes], Region.sub_prefix (by decide)⟩
  · exact ⟨⟨at' S Layout.oN, 32 * Layout.nodeSlots⟩, by simp [changes], Region.sub_prefix hc⟩
  · exact ⟨_, by simp [changes], fun _ h => h⟩
  · exact ⟨_, by simp, Offset.sub_base _ hX⟩
  · exact ⟨_, by simp, fun _ h => h⟩

theorem lc_low {p : Params} (hn : p.n ≤ 32) (S : Addr) {c : Nat} (hc : (c + 8) * p.n ≤ 32 * Layout.nodeSlots) :
    ∀ r ∈ levelsChanges p S (at' S Layout.oN) c, Region.Sub r ⟨S, Layout.oSigTmp⟩ := by
  rw [eSlots] at hc
  intro r hr
  simp only [levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ⟨k, hk, rfl⟩ | (rfl | rfl | rfl | rfl | rfl)
  · exact Offset.sub_base S (by rw [eLA, eT]; omega_arith)
  · exact Region.sub_prefix (by rw [eT]; omega_arith)
  · exact Offset.sub_base S (by rw [eT]; omega_arith)
  · exact Offset.sub_base S (by rw [eT]; simp only [Layout.oFrame, Layout.oVars]; omega_arith)
  · exact Offset.sub_base S (by rw [eT, eN]; omega_arith)
  · exact Offset.sub_base S (by rw [eT, eK])

/-! ## After the call -/

/-- After the call of `levels`. -/
structure HP (p : Params) (stack : Nat) (s₀ s : State) : Prop where
  ctx : Ctx p stack s₀ s
  root : bytesAt s.mem (at' (scrA s₀) Layout.oN) p.n =
    xmssNode p (skOf p s₀) 0 p.hp (pkOf p s₀) (treeAdrs (aOf p s₀))
  xsig : (arg s₀ 1).toNat < 2 ^ p.hp → bytesAt s.mem (sigA s₀) p.xmssSigLen =
    xmssSign p (msgOf p s₀) (skOf p s₀) (arg s₀ 1).toNat (pkOf p s₀) (treeAdrs (aOf p s₀))

section LPost
variable {p : Params} {stack stkL : Nat} {s₀ v : State} (he : Ent p stack s₀) (hL : 36 + stkL ≤ stack)
include he hL

theorem lpost (h : HB p stack s₀ v) {s' : State} (h₁ : s'.rd = v.rd) (h₂ : s'.wr = v.wr)
    (h₃ : ∀ r ∈ calleeSaved, s'.gpr r = v.gpr r)
    (h₅ : ∃ s₂ : State, Frame [below (v.gpr .esp) (4 * [Reg.esi, .edx, .ecx, .eax].length)] s₂.mem s'.mem ∧
      (levelsContract p stkL).post (lEnt s₀ v p) s₂) : HP p stack s₀ s' := by
  obtain ⟨s₂, f₂, post⟩ := h₅
  have hc := h.lv.ctx
  have hps := he.ps
  have hn32 := hps.n32
  have hp512 := hps.pow
  have hp9 := hps.hp9
  have hln := hps.lnLe
  have hsl := sigLen_eq p
  have hsp := he.sp
  have hst := he.st
  have h4 : [Reg.esi, .edx, .ecx, .eax].length = 4 := rfl
  have hpn' : p.hp * p.n ≤ 288 := Nat.mul_le_mul hp9 hn32
  have hcap : (2 ^ p.hp + 8) * p.n ≤ 32 * Layout.nodeSlots := by
    rw [eSlots]; have := Nat.mul_le_mul (show 2 ^ p.hp + 8 ≤ 520 by omega_arith) hn32; omega_arith
  obtain ⟨hlog, h1, h2, e0, e3, hS, cesp⟩ := lfacts he h
  have hfit : 4 * [Reg.esi, .edx, .ecx, .eax].length + 4 ≤ (v.gpr .esp).toNat := by
    rw [hc.espNat he, h4]; omega_arith
  have hcm : Frame [below (v.gpr .esp) (4 * [Reg.esi, .edx, .ecx, .eax].length + 4)] v.mem
      (pushed [.esi, .edx, .ecx, .eax] v).callEntry.mem := callEntry_frame hfit (by decide)
  have hvr : ∀ i, i ≤ 8 → varAt (lEnt s₀ v p).mem (scrA s₀) 4 i =
      (v.mem.readW (at' (scrA s₀) (Layout.oVar 4 i)) 32).toNat := fun i hi => by
    simp only [varAt]
    rw [State.withRegions_mem, ent_readW he hc (by decide) (by rw [h4]; omega_arith) (by rw [eVar]; omega_arith)]
  have v0 : varAt (lEnt s₀ v p).mem (scrA s₀) 4 0 = (arg s₀ 1).toNat := by rw [hvr 0 (by decide), h.v0]
  have v5 : varAt (lEnt s₀ v p).mem (scrA s₀) 4 5 = 0 := by rw [hvr 5 (by decide), h.v5]; rfl
  have v6 : varAt (lEnt s₀ v p).mem (scrA s₀) 4 6 = 0 := by rw [hvr 6 (by decide), h.v6]; rfl
  have v7 : varAt (lEnt s₀ v p).mem (scrA s₀) 4 7 = TREE := by rw [hvr 7 (by decide), h.v7]; rfl
  have v8 : varAt (lEnt s₀ v p).mem (scrA s₀) 4 8 = 0 := by rw [hvr 8 (by decide), h.v8]; rfl
  have envC : Env p (lEnt s₀ v p).mem (scrA s₀) (pkOf p s₀) (aOf p s₀) := by
    rw [State.withRegions_mem]; exact ent_env he hc (by decide) (by rw [h4]; omega_arith)
  simp only [levelsContract] at post
  rw [hS, e0, e3, h1, h2, hlog, cesp, v0, v5, v6, v7, v8] at post
  obtain ⟨-, root₂, auth₂, fr₂⟩ := post (pkOf p s₀) (aOf p s₀) envC 0 0 (arg s₀ 1).toNat (by simp) (by simp)
    (by simp)
  rw [State.withRegions_mem] at fr₂ root₂ auth₂
  -- the frame, from `v`
  have hB₁ : Region.Sub (below (v.gpr .esp) (4 * [Reg.esi, .edx, .ecx, .eax].length + 4))
      (below (s₀.gpr .esp - 16) (stack - 16)) := by
    rw [hc.sp, h4]; exact sub_body' (by omega_arith) hsp
  have hB₂ : Region.Sub (below (s₀.gpr .esp - BitVec.ofNat 32 (20 + 4 * 4)) stkL)
      (below (s₀.gpr .esp - 16) (stack - 16)) := sub_body (by omega_arith) (by omega_arith) hsp
  have hB₃ : Region.Sub (below (v.gpr .esp) (4 * [Reg.esi, .edx, .ecx, .eax].length))
      (below (s₀.gpr .esp - 16) (stack - 16)) := by
    rw [hc.sp, h4]; exact sub_body' (by omega_arith) hsp
  have FU : Frame (levelsChanges p (scrA s₀) (at' (scrA s₀) Layout.oN) (2 ^ p.hp) ++
      [⟨sigA s₀ + BitVec.ofNat 64 (p.len * p.n), p.hp * p.n⟩, below (s₀.gpr .esp - 16) (stack - 16)]) v.mem s'.mem := by
    refine (hcm.sub fun r hr => ?_).trans ((fr₂.sub fun r hr => ?_).trans (f₂.sub fun r hr => ?_))
    · simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, by simp, hB₁⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨_, by simp, fun _ h => h⟩
        · exact ⟨_, by simp, hB₂⟩
    · simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, by simp, hB₃⟩
  have hstkS : (below (s₀.gpr .esp - 16) (stack - 16)).Disjoint ⟨scrA s₀, scratchLen⟩ := he.stkS he.wstkSub
  have hB₃S : ∀ r ∈ [below (v.gpr .esp) (4 * [Reg.esi, .edx, .ecx, .eax].length)],
      Region.Disjoint ⟨scrA s₀, scratchLen⟩ r := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact (hstkS.sub_left hB₃).symm
  have hB₃O : ∀ r ∈ [below (v.gpr .esp) (4 * [Reg.esi, .edx, .ecx, .eax].length)],
      Region.Disjoint ⟨sigA s₀, p.xmssSigLen⟩ r := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact (he.stkO fun x h => he.wstkSub x (hB₃ x h)).symm
  -- the leaves, as `levels` reads them
  have ha : (aOf p s₀).length = 16 := Proof.MlKem.bytesAt_length _ _ _
  have hLv : nodesAt p (pushed [.esi, .edx, .ecx, .eax] v).callEntry.mem (at' (scrA s₀) Layout.oN) (2 ^ p.hp) =
      (List.range (2 ^ p.hp)).map fun j => xmssNode p (skOf p s₀) j 0 (pkOf p s₀) (treeAdrs (aOf p s₀)) := by
    simp only [nodesAt]
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.mp hi
    have hin : (i + 1) * p.n ≤ 512 * p.n := Nat.mul_le_mul_right _ (by omega_arith)
    rw [at', BitVec.add_assoc, BitVec.ofNat_add_ofNat, ← at', ent_bytes he hc (by decide) (by rw [h4]; omega_arith)
      (by rw [eN]; rw [Nat.add_mul, Nat.one_mul] at hin; omega_arith)]
    exact h.lv.nodes i hi'
  have hup : ∀ r ≤ p.hp, upNodes p (pkOf p s₀) (aOf p s₀) TREE 0 0 0
      (nodesAt p (pushed [.esi, .edx, .ecx, .eax] v).callEntry.mem (at' (scrA s₀) Layout.oN) (2 ^ p.hp)) r =
      (List.range (2 ^ (p.hp - r))).map fun j => xmssNode p (skOf p s₀) j (0 + r) (pkOf p s₀) (treeAdrs (aOf p s₀)) :=
    fun r hr => by
      rw [hLv, show (List.range (2 ^ p.hp)).map (fun j => xmssNode p (skOf p s₀) j 0 (pkOf p s₀) (treeAdrs (aOf p s₀))) =
        (List.range (2 ^ (p.hp - r + r))).map (fun j => xmssNode p (skOf p s₀) j 0 (pkOf p s₀) (treeAdrs (aOf p s₀))) by
          rw [Nat.sub_add_cancel hr], upNodes_xmss ha (skOf p s₀) (pkOf p s₀) r 0 (p.hp - r)]
  have hX : p.len * p.n + p.hp * p.n ≤ p.xmssSigLen := by omega_arith
  refine ⟨hc.step (by rw [h₃ _ (by simp [calleeSaved])]) (by rw [h₃ _ (by simp [calleeSaved])]) h₁ h₂ FU
    (lc_sub hn32 hcap hX), ?_, fun hi => ?_⟩
  · rw [Proof.MlKem.bytesAt_frame f₂ (fun r hr => (hB₃S r hr).sub_left (Offset.sub_base _ (by
      simp only [scratchLen]; rw [eN]; omega_arith))) (by omega_arith), root₂, hup p.hp (Nat.le_refl _), Nat.sub_self,
      Nat.pow_zero, List.range_one, List.map_cons, List.map_nil, List.getD_cons_zero, Nat.zero_add]
  · rw [hsl, Proof.MlKem.bytesAt_add, Proof.SlhDsa.xmssSign_eq]
    refine congr (congrArg HAppend.hAppend ?_) ?_
    · rw [Proof.MlKem.bytesAt_frame FU (fun r hr => ?_) (by omega_arith)]
      · exact h.lv.wsig hi
      rcases List.mem_append.mp hr with hr | hr
      · exact (he.R.out_scr.sub_left (Region.sub_prefix (by omega_arith))).sub_right (lc_low hn32 _ hcap r hr)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact Offset.base_disjoint _ (Nat.le_refl _) (by omega_arith)
        · exact (he.stkO he.wstkSub).symm.sub_left (Region.sub_prefix (by omega_arith))
    · rw [Proof.MlKem.bytesAt_frame f₂ (fun r hr => (hB₃O r hr).sub_left (Offset.sub_base _ hX)) (by omega_arith),
        bytesAt_chunks _ _ _ p.hp]
      refine Proof.SlhDsa.flatMap_range_congr fun r hr => ?_
      have hrn : (r + 1) * p.n ≤ p.hp * p.n := Nat.mul_le_mul_right _ (by omega_arith)
      have hz : bytesAt (pushed [.esi, .edx, .ecx, .eax] v).callEntry.mem
          (sigA s₀ + BitVec.ofNat 64 (p.len * p.n) + BitVec.ofNat 64 (r * p.n)) p.n = List.replicate p.n 0 :=
        Proof.MlKem.bytesAt_eq (by simp) fun i hi => by
          rw [List.getElem_replicate, frame_byte hcm fun r' hr' => ?_]
          · rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat,
              h.zero _ (by rw [Nat.add_mul, Nat.one_mul] at hrn; omega_arith)]
          simp only [List.mem_singleton] at hr'; subst hr'
          refine (he.stkO fun x h => he.wstkSub x (hB₁ x h)).symm.sub_left ?_
          rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
          exact Offset.sub_base _ (by rw [Nat.add_mul, Nat.one_mul] at hrn; omega_arith)
      rw [auth₂ r hr, hz, hup r (by omega_arith), pick_xmss hr hi,
        xorB_zero (Proof.SlhDsa.xmssNode_length hn32 _ _ _ _ _), Nat.zero_add]

end LPost

/-! ## The pieces -/

section LPiece
variable {p : Params} {stack stkL : Nat} {t4name ln : String} {t4 : Prog isa}
  (hv : Verified X86.target (levelsC p t4name t4) (levelsContract p stkL)) (hsp : NoSp (levelsC p t4name t4))
  (hsu : stackUse (levelsC p t4name t4) ≤ stkL) (hL : 36 + stkL ≤ stack)
include hv hsp hsu hL

/-- The call of `levels`. -/
theorem lcall_piece : Piece (Ent p stack) (xmssContract p stack).pub (HB p stack) (HP p stack)
    (Impl.MlKem.X86.callWith [.esi, .edx, .ecx, .eax] ln (levelsC p t4name t4)) := by
  refine Piece.callWith (k := levelsContract p stkL) hv.1 hv.2.1 hsp (by simp) (by decide)
    (fun s₀ => rdC s₀ 4) (fun s₀ => wrC s₀ (p.len * p.n) (p.hp * p.n)) (fun s₀ s he h => ?_)
    (fun s₀ s he h => lpre he hL h) (fun s₀ s₀' s s' he he' hp h h' => ?_)
    (fun s₀ s s' he h h₁ h₂ h₃ _ h₅ => lpost he hL h h₁ h₂ h₃ h₅)
  · rw [h.lv.ctx.espNat he]; have := he.sp; simp only [List.length_cons, List.length_nil]; omega_arith
  · obtain ⟨hb, hs, h0⟩ := hp
    refine ⟨by simp only [rdC, hs], by simp only [wrC, scrA, sigA, hb, h0], by rw [h.lv.ctx.sp, h'.lv.ctx.sp, hs], ?_⟩
    obtain ⟨a0, a1, a2, a3⟩ := args4 he h.lv.ctx (rdC s₀ 4) (wrC s₀ (p.len * p.n) (p.hp * p.n))
    obtain ⟨a0', a1', a2', a3'⟩ := args4 he' h'.lv.ctx (rdC s₀ 4) (wrC s₀ (p.len * p.n) (p.hp * p.n))
    refine ⟨?_, ?_, by rw [a0, a0', h.eax, h'.eax, hb], by rw [a1, a1', h.ecx, h'.ecx],
      by rw [a2, a2', h.edx, h'.edx], by rw [a3, a3', h.esi, h'.esi, h0]⟩
    · rw [State.withRegions_gpr, State.withRegions_gpr, callEntry_gpr' _ _ (by decide),
        callEntry_gpr' _ _ (by decide), h.lv.ctx.bx, h'.lv.ctx.bx, hb]
    · rw [State.withRegions_gpr, State.withRegions_gpr, callEntry_esp', callEntry_esp', h.lv.ctx.sp,
        h'.lv.ctx.sp, hs]

/-- The heights: the block and the call of `levels`. -/
theorem heights_piece (hps : PS p) :
    Piece (Ent p stack) (xmssContract p stack).pub (Lv p stack) (HP p stack)
      (Impl.SlhDsa.X86.Xmss.heights (Impl.SlhDsa.X86.Shake.layout p) p.hp t4name ln t4) := by
  rw [hb_eq]
  refine Piece.seq (Piece.block_append (Piece.seq (B := A3 p stack) ?_ ?_)) (lcall_piece hv hsp hsu hL)
  · exact pieceSse [.esp, .ebx] (fun _ _ he h => hb1_wp he h) (fun _ _ _ _ _ _ hp h h' r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [h.ctx.sp, h'.ctx.sp, hp.2.1]
      · rw [h.ctx.bx, h'.ctx.bx, hp.1]) (hb1_taint p)
  · exact pieceSse [.esp, .ebx, .esi] (fun _ _ he h => hb2_wp he h) (fun _ _ _ _ _ _ hp h h' r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [h.1.ctx.sp, h'.1.ctx.sp, hp.2.1]
      · rw [h.1.ctx.bx, h'.1.ctx.bx, hp.1]
      · rw [h.2.1, h'.2.1, hp.2.2]) (hb2_taint hps)

end LPiece

end VG.Proof.SlhDsa.X86.XmssT
