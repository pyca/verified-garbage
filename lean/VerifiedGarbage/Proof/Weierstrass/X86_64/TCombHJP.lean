module

-- separate module: the pipelined signed comb, which only the signed comb with a top comb's
-- callers (`CombTop`) run: kept apart from `TCombHJ`, which many other proofs import.

public import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombHJ
public import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombJP
public import VerifiedGarbage.Proof.Weierstrass.X86_64.FprogI
import VerifiedGarbage.Proof.Weierstrass.X86_64.Loop
import VerifiedGarbage.Proof.Weierstrass.WinJacMath
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelect
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelectY
import VerifiedGarbage.Proof.Framework.X86_64.VecKeep
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd

/-!
# The pipelined signed comb with XYZZ additions on x86-64

`TCombCfg.combHJTP` (`Impl/Weierstrass/X86_64/TCombHJ.lean`): `combHJT`, but the full
combs of each round (`fullsHJP`) select comb `j - 1`'s entry while comb `j`'s mixed
addition runs, its loads spread among the addition's field operations (`maddZI_ok`, with
the selection's state `SelIZ` as the side code's), as the comb with Booth's digits does
(`Proof/Weierstrass/X86_64/TCombJP.lean`). The loop's invariant is `HInvJ` with `E` the
entry of comb `rbx` (`HEnt`); each step adds it and leaves the next (`stepHJP_ok`).
`combHJTV_ok`: the comb, pipelined or not, computes what `combHJT_ok` says.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64

open VG VG.X86_64 VG.Impl.Mont.X86_64 VG.Impl.Mont VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass
open VG.Proof.Mont.X86_64 VG.Proof.Mont VG.Proof.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps Keeps.trans Keeps.mono)
open VG.Proof.Weierstrass.Window5 (zmul_dvd mul_zero_pt zmul_zero' ne_inf_of_dbl)
open Spec.Weierstrass

variable {C : Curve}

/-! ## Inlining -/

/-- Field operations with side code, of a modulus whose products are written out, call
nothing. -/
theorem fprogBI_inline_self {M : Mod} (h₁ : M.fn = none) (h₂ : Mont.callOf M = none) (side : Nat → List Instr) :
    ∀ (ops : List FOp) (i : Nat), (fprogBI M ops side i).inline = fprogBI M ops side i
  | [], _ => rfl
  | op :: ops, i => by
    have hop : opProg M op = .block (opCode M op) := by
      cases op <;> simp [opProg, fnCall?, opCall?, h₁, h₂]
    simp only [fprogBI, Code.inline, hop, fprogBI_inline_self h₁ h₂ side ops (i + 1)]

/-- `xcall_inline`, for field operations with side code. -/
theorem xcallI_inline (K : TCombCfg) (op : String) (ops : List FOp) (side : Nat → List Instr) (i : Nat) :
    (K.xcall op (fprogBI K.M ops side i)).inline = (fprogBI K.M ops side i).inline := by
  unfold TCombCfg.xcall
  split
  · split
    · rename_i h
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
      exact (fprogBI_inline_self h.1 h.2 side ops i).symm
    · rfl
  · rfl

/-- Copies are scalar code. -/
theorem scalarI_copy : ∀ (n o a : Nat), (copy n o a).all scalarI = true
  | 0, _, _ => rfl
  | n + 1, o, a => by
    rw [copy, List.all_append, scalarI_copy n (o + 8) (a + 8)]; rfl

theorem scalCode_copyZ (K : TCombCfg) : scalCode (.block K.copyZ) = true := by
  simp only [scalCode, TCombCfg.copyZ, copyPt, List.all_append, scalarI_copy, Bool.and_self]

/-! ## The entry in `E` -/

/-- `E` represents `Q`, affine (`Z = 1`). -/
structure HEnt (K : TCombCfg) (C : Curve) (base : Addr) (Q : Point C) (s : State) : Prop where
  lt : ∀ x ∈ [K.E.x, K.E.y, K.E.z], wordsVal s.mem base x K.M.n < C.p
  rep : Rep C (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y) (tmv C K.M.n base s K.E.z) Q
  z : tmv C K.M.n base s K.E.z = 1

theorem HEnt.of_mem {K : TCombCfg} {base : Addr} {Q : Point C} {s t : State} (h : HEnt K C base Q s)
    (hm : t.mem = s.mem) : HEnt K C base Q t :=
  ⟨fun x hx => by rw [hm]; exact h.lt x hx, by unfold tmv; rw [hm]; exact h.rep, by unfold tmv; rw [hm]; exact h.z⟩

theorem HEntryPost.ent {K : TCombCfg} {base : Addr} {size : Nat} {Q : Point C} {s t : State}
    (h : HEntryPost K C base size Q s t) : HEnt K C base Q t := ⟨h.lt, h.rep, h.z⟩

/-- The invariant survives writes to `E`, `-y` and the temporary area that keep the
registers but `powClob`. -/
theorem HInvJ.after_entry {K : TCombCfg} {base : Addr} {size B : Nat} {T : Addr} {ws : List (BitVec 64)}
    {P : Point C} {s₀ s t : State} {g : Prop} {z : Int} {j j' : Nat} (hL : TCombLay K size)
    (hout : ∀ i < ws.length, ∀ b < 8, size ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    (I : HInvJ K C base size B T ws P s₀ s g z j)
    (hU : Unch base [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)] s.mem t.mem)
    (hk : KeepRegs (powClob K.M.n) s t) (hs : Scr t base size) (hb : t.gpr .rbx = BitVec.ofNat 64 j')
    (hsy : t.syms = s.syms) : HInvJ K C base size B T ws P s₀ t g z j' := by
  have hn := hs.nowrap
  obtain hsz : size ≤ 2 ^ 64 := by omega_using [hn]
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)], w ∈ combW K.toComb := combEntryW_sub (K := K.toComb)
  obtain U₁ : Unch base (combW K.toComb) s.mem t.mem := hU.mono hEW
  obtain hmoW := tcombW_mo hL I.mod
  obtain hAx : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal t.mem base x K.M.n = wordsVal s.mem base x K.M.n :=
    hL.comb.wordsVal_entry hsz hU
  obtain hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  obtain hZx : wordsVal t.mem base K.S.t5 K.M.n = wordsVal s.mem base K.S.t5 K.M.n := by
    refine wv_keep hL hsz hU (by tcomb_mem) fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Or.inr rfl | exact Or.inl ⟨by tcomb_mem, by nd_ne hnd, rfl⟩
  have hbl := hL.bits
  obtain hz' : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  obtain e : ∀ x ∈ [K.A.x, K.A.y, K.A.z], tmv C K.M.n base t x = tmv C K.M.n base s x :=
    fun x hx => by show toM _ _ _ = toM _ _ _; rw [hAx x hx]
  obtain eZ : tmv C K.M.n base t K.S.t5 = tmv C K.M.n base s K.S.t5 := by
    show toM _ _ _ = toM _ _ _; rw [hZx]
  refine ⟨hs, hb, I.keep.trans hk, (I.unch.trans U₁).mono fun w hw => ?_,
    I.mod.unch U₁ (fun w hw => hmoW w (List.mem_append_left _ hw)) hn, fun x hx => ?_,
    fun hg => by rw [e _ (by simp), e _ (by simp), e _ (by simp), eZ]; exact I.rep hg, fun t' ht => ?_,
    TblMem.of_unch I.tbl (by rw [hk.rd, hk.wr]) U₁ (fun w hw => tcombW_size hL I.mod w (List.mem_append_left _ hw))
      hout, by rw [hsy]; exact I.syms⟩
  · rcases List.mem_append.mp hw with hw | hw
    · exact hw
    · exact List.mem_append_left _ hw
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [hAx _ (by simp)]; exact I.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact I.lt _ (by simp)
    · rw [hAx _ (by simp)]; exact I.lt _ (by simp)
    · rw [hZx]; exact I.lt _ (by simp)
  · rw [U₁.byte (combW_bits hL ht) (by omega_using [hbl, hz', ht, hn])]
    exact I.bits t' ht

/-! ## The selection's state during the addition -/

/-- The selection of table `c`'s entry, for the magnitude `a ≤ H`, after its entries
`1 … e`: `SelX`, of table `c` rather than `j + 1`. -/
structure SelXZ (K : TCombCfg) (base : Addr) (size : Nat) (T : Addr) (c a : Nat) (mem : Mem) (e : Nat)
    (t : State) : Prop where
  ha : a ≤ K.H
  b13 : ∀ l < 2, t.lane .xmm13 l = bcast32 (BitVec.ofNat 32 a)
  b12 : ∀ l < 2, t.lane .xmm12 l = bcast32 (BitVec.ofNat 32 1)
  b14 : ∀ l < 2, t.lane .xmm14 l = bcast32 (BitVec.ofNat 32 (e + 1))
  acc : AccY t mem (T + BitVec.ofNat 64 (c * K.tblBytes)) (16 * K.M.n) a e ((K.M.n + 1) / 2) (qY K.M.n)
  reg : InRegions (t.rd ++ t.wr) (T + BitVec.ofNat 64 (c * K.tblBytes)) K.tblBytes
  tblm : ∀ b < K.tblBytes, t.mem (T + BitVec.ofNat 64 (c * K.tblBytes) + BitVec.ofNat 64 b) =
    mem (T + BitVec.ofNat 64 (c * K.tblBytes) + BitVec.ofNat 64 b)
  out : ∀ b < K.tblBytes, size ≤ ofs base (T + BitVec.ofNat 64 (c * K.tblBytes) + BitVec.ofNat 64 b)
  tmp : K.M.tmp + 8 * K.M.n ≤ size

/-- `SelXZ`, with `rbx = c + 1` and the tables' static at `T`. -/
structure SelIZ (K : TCombCfg) (base : Addr) (size : Nat) (T : Addr) (c a : Nat) (mem : Mem) (e : Nat)
    (t : State) : Prop where
  x : SelXZ K base size T c a mem e t
  rbx : t.gpr .rbx = BitVec.ofNat 64 (c + 1)
  tsym : t.syms K.tsym = T

/-- A field operation keeps the selection's state (`fprogBI_ok`'s `hstab`). -/
theorem SelIZ.stab {K : TCombCfg} {base : Addr} {size : Nat} {T : Addr} {c a e : Nat} {mem : Mem}
    {Sl : Nat → Prop} (hL : Lay K.M size Sl) {o : Nat} {t t' : State} (ho : Sl o)
    (h : SelIZ K base size T c a mem e t) (hk : OpKeep K.M base o t t') (hx : t'.xmm = t.xmm)
    (hy : t'.ymmHi = t.ymmHi) (hsy : t'.syms = t.syms) : SelIZ K base size T c a mem e t' := by
  obtain hl := lane_congr hx hy
  obtain hol := hL.le o ho
  refine ⟨⟨h.x.ha, fun l hl' => by rw [hl]; exact h.x.b13 l hl', fun l hl' => by rw [hl]; exact h.x.b12 l hl',
    fun l hl' => by rw [hl]; exact h.x.b14 l hl', fun c hc l hl' => by rw [hl]; exact h.x.acc c hc l hl',
    by rw [hk.rd, hk.wr]; exact h.x.reg, fun b hb => ?_, h.x.out, h.x.tmp⟩,
    by rw [hk.gpr _ (rbx_not_clob _)]; exact h.rbx, by rw [hsy]; exact h.tsym⟩
  have := h.x.out b hb
  have := h.x.tmp
  rw [hk.mem _ (Or.inr (by omega_arith)) (Or.inr (by omega_arith))]
  exact h.x.tblm b hb

/-- `rdx` = table `rbx - 1`'s address. -/
theorem selSetupPrev_ok (K : TCombCfg) (s : State) {c : Nat} {T : Addr} (hb : s.gpr .rbx = BitVec.ofNat 64 (c + 1))
    (hT : s.syms K.tsym = T) (htb : K.tblBytes < 2 ^ 31) :
    WP isa (.block K.selSetupPrev) s fun t => t.gpr .rdx = T + BitVec.ofNat 64 (c * K.tblBytes) ∧
      Keeps [.rax, .rcx, .rdx] s t ∧ t.xmm = s.xmm ∧ t.ymmHi = s.ymmHi ∧ t.syms = s.syms := by
  subst hT
  apply WP.of_runBlock
  simp only [TCombCfg.selSetupPrev, runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, readSrc32,
    execAlu, execMul, State.setReg32, imm32_eq htb, hb, dec_eq, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
    RegUpd.gpr_setFlags, Option.map_some, Option.bind_some, ite_true, ite_false, reduceCtorEq,
    Option.some.injEq, exists_eq_left']
  refine ⟨?_, ⟨fun r hr => ?_, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  · congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show K.tblBytes < 2 ^ 64 by omega_arith), Nat.mod_mul_mod]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.gpr_setFlags, hr.1, hr.2.1, hr.2.2,
      ite_false]

theorem nOpsZ_pos (K : TCombCfg) : 0 < K.nOpsZ := by
  simp only [TCombCfg.nOpsZ, maddZ, List.length_cons]; omega_arith

/-- A part of the selection (`fprogBI_ok`'s `hside`): from entry `chunkLoZ i` to
`chunkLoZ (i + 1)`. -/
theorem selChunkZ_ok (K : TCombCfg) {base : Addr} {size : Nat} {T : Addr} {c a : Nat} {mem : Mem}
    (hn : 2 ≤ K.M.n ∧ K.M.n ≤ 14) (hH : K.H < 2 ^ 31) (htb : K.tblBytes < 2 ^ 31) (i : Nat)
    {t : State} (hi : i < K.nOpsZ) (h : SelIZ K base size T c a mem (K.chunkLoZ i) t) :
    WP isa (.block (K.selChunkZ i)) t fun t' => SelIZ K base size T c a mem (K.chunkLoZ (i + 1)) t' ∧
      SideKeep K.M t t' := by
  obtain hlo : K.chunkLoZ i ≤ K.chunkLoZ (i + 1) :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega_arith))
  obtain hhi : K.chunkLoZ (i + 1) ≤ K.H := by
    unfold TCombCfg.chunkLoZ
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm K.nOpsZ]; exact Nat.mul_le_mul_left _ (by omega_arith))
  obtain hnp : (K.M.n + 1) / 2 ≤ 11 := by omega_arith
  unfold TCombCfg.selChunkZ
  split
  · next he => exact WP.block_nil ⟨by rw [he]; exact h, ⟨fun _ _ => rfl, rfl, rfl, rfl⟩⟩
  · rw [WP.block_append_iff]
    refine WP.mono_syms (selSetupPrev_ok K t h.rbx h.tsym htb) fun t₁ ⟨x₁, k₁, xx₁, xy₁, sy₁⟩ _ => ?_
    obtain hl₁ := lane_congr xx₁ xy₁
    have hm₁ : t₁.mem = t.mem := k₁.2.1
    have htbe : K.tblBytes = 16 * K.M.n * K.H := rfl
    refine WP.mono_syms (selEntriesFromY_ok (st := 16 * K.M.n) (q := qY K.M.n) (lo := K.chunkLoZ i) (a := a)
      (X := T + BitVec.ofNat 64 (c * K.tblBytes)) hnp
      (by have := h.x.ha; omega_arith) (K.chunkLoZ (i + 1) - K.chunkLoZ i) (by omega_arith) t₁ x₁
      (fun l hl => by rw [hl₁]; exact h.x.b13 l hl) (fun l hl => by rw [hl₁]; exact h.x.b12 l hl)
      (fun l hl => by rw [hl₁]; exact h.x.b14 l hl)
      (fun e he c' hc => by
        rw [k₁.2.2.1, k₁.2.2.2]
        refine VG.CallLay.inRegions_sub h.x.reg ?_ (by omega_arith)
        have := Nat.mul_le_mul_left (16 * K.M.n) (show K.chunkLoZ i + e + 1 ≤ K.H by omega_arith)
        rw [Nat.mul_succ] at this
        have := qY_le c' hn.1
        omega_arith)
      (fun c' hc l hl => by
        rw [hl₁, hm₁]
        exact AccY.congr (n := K.M.n) (H := K.H) h.x.ha hn.1
          (fun b hb => (h.x.tblm b (by rw [htbe]; exact hb)).symm) h.x.acc c' hc l hl))
      fun t' ⟨a', c', k'⟩ sy' => ?_
    obtain hm' : t'.mem = t.mem := by rw [k'.mem, hm₁]
    obtain hlo' : K.chunkLoZ i + (K.chunkLoZ (i + 1) - K.chunkLoZ i) = K.chunkLoZ (i + 1) := by omega_arith
    refine ⟨⟨⟨h.x.ha, fun l hl => ?_, fun l hl => ?_, fun l hl => by rw [← hlo']; exact c' l hl,
      fun c₁ hc l hl => ?_, by rw [k'.rd, k'.wr, k₁.2.2.1, k₁.2.2.2]; exact h.x.reg,
      fun b hb => by rw [hm']; exact h.x.tblm b hb, h.x.out, h.x.tmp⟩,
      by rw [k'.gpr _ List.not_mem_nil, k₁.1 _ (by decide)]; exact h.rbx,
      by rw [sy', sy₁]; exact h.tsym⟩, ⟨fun r hr => ?_, hm', by rw [k'.rd, k₁.2.2.1], by rw [k'.wr, k₁.2.2.2]⟩⟩
    · rw [k'.lane _ (by
        rintro (⟨c, hc, h'⟩ | h' | h' | h')
        · exact (selAcc_neY c (by omega_arith)).2.2.1 h'.symm
        all_goals exact absurd h' (by decide)), hl₁]
      exact h.x.b13 l hl
    · rw [k'.lane _ (by
        rintro (⟨c, hc, h'⟩ | h' | h' | h')
        · exact (selAcc_neY c (by omega_arith)).2.1 h'.symm
        all_goals exact absurd h' (by decide)), hl₁]
      exact h.x.b12 l hl
    · have e1 := a' c₁ hc l hl
      rw [hlo', hm₁] at e1
      rw [e1]
      obtain hq := qY_le c₁ hn.1
      exact accVal_congr (n := K.M.n) (H := K.H) h.x.ha (by omega_arith)
        fun b hb => h.x.tblm b (by rw [htbe]; exact hb)
    · rw [k'.gpr _ List.not_mem_nil, k₁.1 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun h' => hr (h' ▸ by simp [clob]), fun h' => hr (h' ▸ by simp [clob]),
          fun h' => hr (h' ▸ by simp [clob])⟩)]

/-- `maddZ_ok`, with the block `side (i + k)` after operation `k`. -/
theorem maddZI_ok {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} (hL : Lay M size Sl)
    (hm : UnitMod m (2 ^ (64 * M.n))) {S : RcbSlots} {p q o : Pt}
    (hA : RcbApart S p q o) (hSl : ∀ x ∈ rcbW S o ++ rcbR S p q, Sl x) {side : Nat → List Instr}
    {SI : Nat → State → Prop} {N : Nat}
    (hside : ∀ i t, i < N → SI i t → WP isa (.block (side i)) t fun t' => SI (i + 1) t' ∧ SideKeep M t t')
    (hstab : ∀ i o t t', Sl o → SI i t → OpKeep M base o t t' → t'.xmm = t.xmm → t'.ymmHi = t.ymmHi →
      t'.syms = t.syms → SI i t')
    (hsc : ∀ op ∈ maddZ S p q o, scalCode (opProg M op) = true) {i : Nat} (hiN : i + (maddZ S p q o).length ≤ N)
    {V : List Nat} {E : Nat → Fin m} {s : State} (hI : Inv M base size m Sl V E s) (hV : ∀ x ∈ rcbR S p q, x ∈ V)
    (hS : SI i s) :
    WP isa (fprogBI M (maddZ S p q o) side i).inline s fun s' => ProgKeep M base (rcbW S o) s s' ∧
      Inv M base size m Sl ([o.x, o.y, o.z, S.t5] ++ V) (runOps (maddZ S p q o) E) s' ∧
      (runOps (maddZ S p q o) E o.x, runOps (maddZ S p q o) E o.y, runOps (maddZ S p q o) E o.z,
        runOps (maddZ S p q o) E S.t5) = maddZF (E p.x) (E p.y) (E p.z) (E q.x) (E q.y) (E q.z) ∧
      SI (i + (maddZ S p q o).length) s' := by
  rw [maddZ_eq] at hsc hiN ⊢
  have hN := maddZN_ok
  have hR : readsOk (ofN maddZN S p q o) V = true := readsOk_mono (ofN_readsOk hN S p q o) hV
  refine WP.mono (fprogBI_ok hL hm hside hstab _ i hiN hsc hI hS (fun op hop x hx => hSl x (ofN_slots op hop x hx)) hR)
    fun s' ⟨hk, hI', hS'⟩ => ⟨hk.mono fun w hw => ?_, hI'.sub fun x hx => ?_, ?_, hS'⟩
  · obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hw
    exact ofN_out hN op hop
  · rw [mem_validAfter]
    simp only [List.cons_append, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | hx
    · exact Or.inr (ofN_out_mem hN (by simp))
    · exact Or.inr (ofN_out_mem hN (by simp))
    · exact Or.inr (ofN_out_mem hN (by simp))
    · refine Or.inr ?_
      obtain ⟨op, hop, h⟩ := List.mem_map.mp maddZN_out5
      rw [ofN, List.map_map]
      exact List.mem_map.mpr ⟨op, hop, by rw [Function.comp_apply, FOp.out_rename, h]; rfl⟩
    · exact Or.inl hx
  · exact (congr (congrArg Prod.mk (ofN_run hN hA E 6)) (congr (congrArg Prod.mk (ofN_run hN hA E 7))
      (congr (congrArg Prod.mk (ofN_run hN hA E 8)) (ofN_run hN hA E 5)))).trans (maddZN_run _)

/-! ## A step of the loop -/

/-- A state of the invariant holds the tables' bytes, past the working space, as `s₀` does. -/
theorem HInvJ.byte {K : TCombCfg} {base : Addr} {size B : Nat} {T : Addr} {ws : List (BitVec 64)}
    {P : Point C} {s₀ s : State} {g : Prop} {z : Int} {j : Nat} (hL : TCombLay K size)
    (I : HInvJ K C base size B T ws P s₀ s g z j) {x : Addr} (hx : size ≤ ofs base x) : s.mem x = s₀.mem x :=
  I.unch x fun w hw => Or.inr (Nat.le_trans (tcombW_size hL I.mod w hw) hx)

/-- Table `c`'s bytes are past the working space (`row_out`, of `nc` tables). -/
theorem row_outN {K : TCombCfg} {base T : Addr} {size nc : Nat} {ws : List (BitVec 64)}
    (hout : ∀ i < ws.length, ∀ b < 8, size ≤ ofs base (T + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    (hlen : nc * K.tblBytes ≤ 8 * ws.length) {c : Nat} (hc : c < nc) :
    ∀ b < K.tblBytes, size ≤ ofs base (T + BitVec.ofNat 64 (c * K.tblBytes) + BitVec.ofNat 64 b) := by
  intro b hb
  obtain h1 := Nat.mul_le_mul_right K.tblBytes (show c + 1 ≤ nc by omega_arith)
  rw [Nat.succ_mul] at h1
  obtain h := hout ((c * K.tblBytes + b) / 8) (by omega_arith) ((c * K.tblBytes + b) % 8) (Nat.mod_lt _ (by decide))
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at h
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h

/-- Before comb `c + 1`'s addition in round `i`: the selection of comb `c`'s entry
started (`SelIZ` at `0`), the rest as it was. -/
theorem prepNextZ_ok {K : TCombCfg} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hV : HVals K C P nc st tbl) {s₀ : State}
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st)
    {g : Prop} {z : Int} {c : Nat} {s : State} (hcn : c + 1 < nc)
    (hI : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g z (c + 1)) :
    WP isa (.block (K.prepNextZ st i)) s fun t =>
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ t g z (c + 1) ∧
      t.mem = s.mem ∧ SelIZ K base size T c (hIdx B K.w st c i + 1) s.mem 0 t := by
  have hs := hI.scr
  have hn := hs.nowrap
  have hw := hL.w
  have hnn := hL.n
  have hbl := hL.bits
  obtain hzw : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  obtain hwi : K.w * st * c + K.w * st ≤ K.w * K.J := by
    have := Nat.mul_le_mul_left (K.w * st) (show c + 1 ≤ nc by omega_arith)
    rw [Nat.mul_add_one] at this
    rw [hJ, ← Nat.mul_assoc]; exact this
  obtain hidx := hIdx_lt B K.w st c i
  obtain hHd : K.H = 2 ^ (K.w - 1) := rfl
  obtain hmag : hIdx B K.w st c i + 1 ≤ K.H := by omega_using [hidx, hHd]
  obtain hHle : K.H ≤ 128 := by
    unfold TCombCfg.H; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show K.w - 1 ≤ 7 by omega_using [hw]))
      (by decide)
  obtain hnp : (K.M.n + 1) / 2 ≤ 11 := by omega_using [hnn]
  unfold TCombCfg.prepNextZ
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono_syms (decRbxJ_ok s hI.rbx) fun s₁ ⟨b₁, k₁, _, _⟩ sy₁ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  rw [WP.block_append_iff]
  refine WP.mono_syms (hdigit_ok K hs₁ (B := B) (c := c) (N := K.w * K.J) hw.1 hw.2 hws hi hwi
    (by omega_using [hzw, hbl]) b₁ (fun q hq => by rw [k₁.2.1]; exact hI.bits q hq)) fun s₂ ⟨_, r₂, k₂⟩ sy₂ => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (incRbxJ_ok s₂ (j := c) (by rw [k₂.1 _ (by decide), b₁])) fun s₃ ⟨b₃, k₃, _, _⟩ sy₃ => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (selSetY_ok (a := hIdx B K.w st c i + 1) s₃ (by omega_using [hmag, hHle])
    (by rw [k₃.1 _ (by decide), r₂])) fun s₄ ⟨b13, b12, b14, k₄⟩ sy₄ => ?_
  refine WP.mono_syms (clearAccY_ok ((K.M.n + 1) / 2) hnp s₄) fun t ⟨z₅, k₅⟩ sy₅ => ?_
  obtain hm : t.mem = s.mem := by rw [k₅.mem, k₄.mem, k₃.2.1, k₂.2.1, k₁.2.1]
  obtain hrd : t.rd = s.rd := by rw [k₅.rd, k₄.rd, k₃.2.2.1, k₂.2.2.1, k₁.2.2.1]
  obtain hwr : t.wr = s.wr := by rw [k₅.wr, k₄.wr, k₃.2.2.2, k₂.2.2.2, k₁.2.2.2]
  obtain hsy : t.syms = s.syms := by rw [sy₅, sy₄, sy₃, sy₂, sy₁]
  obtain hcl : ∀ r, r ∉ powClob K.M.n → t.gpr r = s.gpr r := fun r hr => by
    obtain hr' : r ∉ [Reg.rbx, .rax, .rcx, .rdx, .r8] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨fun h => hr (h ▸ List.mem_cons_self ..), fun h => hr (h ▸ clob_powClob _ (by simp [clob])),
        fun h => hr (h ▸ clob_powClob _ (by simp [clob])), fun h => hr (h ▸ clob_powClob _ (by simp [clob])),
        fun h => hr (h ▸ clob_powClob _ (r8_mem_clob _))⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    rw [k₅.gpr r List.not_mem_nil, k₄.gpr r (by simp [hr'.2.2.1]), k₃.1 r (by simp [hr'.1]),
      k₂.1 r (by simp [hr'.2.1, hr'.2.2.1, hr'.2.2.2.1, hr'.2.2.2.2]), k₁.1 r (by simp [hr'.1])]
  obtain hk : KeepRegs (powClob K.M.n) s t := ⟨hcl, hrd, hwr⟩
  obtain hst : Scr t base size := ⟨by rw [hcl _ (rdi_not_powClob _)]; exact hs.rdi, by rw [hwr]; exact hs.wr, hn⟩
  obtain hbt : t.gpr .rbx = BitVec.ofNat 64 (c + 1) := by rw [k₅.gpr _ List.not_mem_nil, k₄.gpr _ (by decide), b₃]
  have hlen := tcombWords_length (n := K.M.n) (R := 2 ^ (64 * K.M.n)) (p := C.p) hV.hamb.len hV.hamb.lenH
  obtain e : 16 * K.M.n * K.H = 8 * (K.H * (2 * K.M.n)) := by
    rw [Nat.mul_comm K.H, ← Nat.mul_assoc, ← Nat.mul_assoc]
  refine ⟨HInvJ.after_entry hL hF.out hI (fun x _ => by rw [hm]) hk hst hbt hsy, hm,
    ⟨⟨hmag, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun c' hc l hl => ?_, ?_, fun b _ => by rw [hm],
      row_outN hF.out ?_ (show c < nc by omega_arith), hI.mod.tmp⟩, hbt, by rw [hsy, hI.syms]; exact hF.tsym⟩⟩
  · rw [k₅.lane _ (fun ⟨c, hc, h⟩ => (selAcc_neY c (by omega_using [hnp, hc])).2.2.1 h.symm)]; exact b13 l hl
  · rw [k₅.lane _ (fun ⟨c, hc, h⟩ => (selAcc_neY c (by omega_using [hnp, hc])).2.1 h.symm)]; exact b12 l hl
  · rw [k₅.lane _ (fun ⟨c, hc, h⟩ => (selAcc_neY c (by omega_using [hnp, hc])).2.2.2.1 h.symm)]; exact b14 l hl
  · rw [z₅ c' hc l hl, accVal, ite_eq_right_of_eq_false _ _ (eq_false (by omega_arith))]
  · obtain ⟨r, hr, hcn'⟩ := hI.tbl.rd
    refine ⟨r, by rw [hrd, hwr]; exact hr, Region.contains_off hcn' ?_⟩
    rw [hlen, TCombCfg.tblBytes]
    obtain h2 := Nat.mul_le_mul_right (16 * K.M.n * K.H) (show c + 1 ≤ nc by omega_arith)
    rw [Nat.succ_mul] at h2
    rw [← hHd, Nat.mul_left_comm 8 nc, ← e]
    omega_using [h2]
  · rw [hlen, TCombCfg.tblBytes, ← hHd, e, Nat.mul_left_comm]

/-- The mixed addition's point: `D` (and `neg`) XYZZ coordinates of `[z + d]P`, from `A`
(and `S.t5`) those of `[z]P` and `E` representing `[d]P`, affine, for `z` and `z - d`
not multiples of the order. -/
theorem madd_point {K : TCombCfg} {base : Addr} {P : Point C} (hC : Law C) (hO : ZDvd C P)
    (hP : onCurve C P = true) {s s' : State} {z d : Int} (hn0 : ¬ (C.n : Int) ∣ z)
    (hne : ¬ (C.n : Int) ∣ (z - d)) (hE : HEnt K C base (zmul d P) s)
    (hA : InvZ C (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z)
      (tmv C K.M.n base s K.S.t5) (zmul z P))
    (hD : (tmv C K.M.n base s' K.D.x, tmv C K.M.n base s' K.D.y, tmv C K.M.n base s' K.D.z,
      tmv C K.M.n base s' K.neg) =
      maddZF (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z)
        (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y) (tmv C K.M.n base s K.S.t5)) :
    InvZ C (tmv C K.M.n base s' K.D.x) (tmv C K.M.n base s' K.D.y) (tmv C K.M.n base s' K.D.z)
      (tmv C K.M.n base s' K.neg) (zmul (z + d) P) := by
  have hErep := hE.rep
  rw [hE.z] at hErep
  obtain hQa := Rep.eq_affine hC hErep
  obtain hQ0 : zmul z P ≠ .infinity := fun e => hn0 (by
    have := hO z 0 (by rw [e, zmul_zero']); simpa using this)
  obtain hne' : zmul z P ≠ zmul d P := fun e => hne (hO _ _ e)
  obtain hon : onCurve C (zmul d P) = true := hC.onCurve_zmul hP _
  rw [hQa] at hon hne'
  obtain h := InvZ.maddAny hC (hC.onCurve_zmul hP z) hon hA hQ0 hne'
  rw [← hD, ← hQa, hC.add_zmul hP] at h
  exact h

/-- The invariant's `Inv` for the mixed addition of `E` (`HEnt`) to `A`. -/
theorem HInvJ.maddInv {K : TCombCfg} {base : Addr} {size B : Nat} {T : Addr} {ws : List (BitVec 64)}
    {P : Point C} {s₀ s : State} {g : Prop} {z : Int} {j : Nat} {Q : Point C} (hL : TCombLay K size)
    (hF : TCombFixedZ K C base size s₀ B T ws) (I : HInvJ K C base size B T ws P s₀ s g z j)
    (hE : HEnt K C base Q s) :
    Inv K.M base size C.p (· ∈ combSlots K.toComb) (rcbR K.SZ K.A K.EZ) (tmv C K.M.n base s) s := by
  have hn := I.scr.nowrap
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hro : ∀ x ∈ combRo K.toComb, wordsVal s.mem base x K.M.n = wordsVal s₀.mem base x K.M.n :=
    fun x hx => I.unch.wordsVal (tcombW_ro hL hx) (by have := hle x (combRo_slots x hx); omega_using [hn, this])
  obtain hSl := rcbSlZ K (Or.inl rfl)
  refine ⟨I.scr, I.mod, fun x hx => hSl x (List.mem_append_right _ hx), fun x hx => ?_, fun _ _ => rfl⟩
  simp only [rcbR, TCombCfg.SZ, TCombCfg.EZ, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
  · rw [hro _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
  · exact I.lt _ (by simp)
  · exact I.lt _ (by simp)
  · exact I.lt _ (by simp)
  · exact hE.lt _ (by simp)
  · exact hE.lt _ (by simp)
  · exact I.lt _ (by simp)

/-- The values of `D` and `neg` after the mixed addition, from `Inv`'s. -/
theorem maddZ_vals {K : TCombCfg} {base : Addr} {size : Nat} {s s' : State}
    {V : List Nat} [NeZero C.p]
    (I : Inv K.M base size C.p (· ∈ combSlots K.toComb) ([K.D.x, K.D.y, K.D.z, K.SZ.t5] ++ V)
      (runOps (maddZ K.SZ K.A K.EZ K.D) (tmv C K.M.n base s)) s')
    (t : (runOps (maddZ K.SZ K.A K.EZ K.D) (tmv C K.M.n base s) K.D.x,
      runOps (maddZ K.SZ K.A K.EZ K.D) (tmv C K.M.n base s) K.D.y,
      runOps (maddZ K.SZ K.A K.EZ K.D) (tmv C K.M.n base s) K.D.z,
      runOps (maddZ K.SZ K.A K.EZ K.D) (tmv C K.M.n base s) K.SZ.t5) =
      maddZF (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z)
        (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y) (tmv C K.M.n base s K.S.t5)) :
    (tmv C K.M.n base s' K.D.x, tmv C K.M.n base s' K.D.y, tmv C K.M.n base s' K.D.z,
      tmv C K.M.n base s' K.neg) =
      maddZF (tmv C K.M.n base s K.A.x) (tmv C K.M.n base s K.A.y) (tmv C K.M.n base s K.A.z)
        (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y) (tmv C K.M.n base s K.S.t5) := by
  refine Eq.trans ?_ t
  show (toM _ _ _, toM _ _ _, toM _ _ _, toM _ _ _) = _
  rw [I.val _ (by simp), I.val _ (by simp), I.val _ (by simp), I.val _ (by simp [TCombCfg.SZ])]
  rfl

/-- Comb `j`'s addition (`rbx = j`), its entry in `E` (`HEnt`, `[d]P`): `A = [z + d]P` where
`g` holds the sum before it neither `O` nor the entry. -/
theorem maddTail_ok {K : TCombCfg} {base : Addr} {size B nc st : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) {s₀ : State}
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    {g : Prop} {j : Nat} {z d : Int} {s : State}
    (hsafe : g → ¬ (C.n : Int) ∣ z ∧ ¬ (C.n : Int) ∣ (z - d))
    (hI : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g z j)
    (hE : HEnt K C base (zmul d P) s) :
    WP isa (.seq (K.xcall "madd" (fprogB K.M (maddZ K.SZ K.A K.EZ K.D))).inline (.block K.copyZ)) s fun s' =>
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g (z + d) j := by
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  rw [xcall_inline]
  obtain hSl := rcbSlZ K (Or.inl rfl)
  refine WP.seq (WP.mono_syms (maddZ_ok hL.comb.lay hV.unit (rcbApart_Z hL (Or.inl rfl)) hSl
    (hI.maddInv hL hF hE) (fun _ h => h)) fun s₄ ⟨P₄, I₄, t₄⟩ sy₄ => ?_)
  dsimp only [TCombCfg.toComb] at P₄ I₄ t₄
  obtain hb₄ : s₄.gpr .rbx = BitVec.ofNat 64 j := by rw [P₄.gpr _ (rbx_not_clob _)]; exact hI.rbx
  obtain U₄ : Unch base (combW K.toComb) s.mem s₄.mem := progKeep_combWZ P₄
  obtain c₄ : KeepRegs (powClob K.M.n) s s₄ :=
    (⟨P₄.gpr, P₄.rd, P₄.wr⟩ : KeepRegs (clob K.M.n) s s₄).mono clob_powClob
  exact copyD_ok (B := B) (T := T) (z' := z + d) hL I₄.scr hb₄ (hI.keep.trans c₄) hI.unch U₄ hI.mod
    (fun x hx => I₄.lt x (List.mem_append_left _ hx))
    (fun hg => madd_point hC hO hV.hamb.onP (hsafe hg).1 (hsafe hg).2 hE (hI.rep hg) (maddZ_vals I₄ t₄))
    hI.bits hI.tbl (by rw [sy₄]; exact hI.syms) ⟨P₄.rd, P₄.wr⟩ hF.out

/-- Comb `c + 1` (`c + 1 < nc`) of round `i`, from `E` holding its entry: added to `A`
while comb `c`'s entry is selected, which `E` holds after it; `ZF` for `c = 0`. -/
theorem stepHJP_ok {K : TCombCfg} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st) (h10 : K.M.n ≤ 10) (h2 : 2 ≤ K.M.n)
    (hsc : ∀ op ∈ maddZ K.SZ K.A K.EZ K.D, scalCode (opProg K.M op) = true)
    {g : Prop} {c : Nat} {z : Int} {s : State} (hcn : c + 1 < nc)
    (hsafe : g → ¬ (C.n : Int) ∣ z ∧ ¬ (C.n : Int) ∣ (z - hDig B K.w st (c + 1) i))
    (hI : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g z (c + 1))
    (hE : HEnt K C base (zmul (hDig B K.w st (c + 1) i) P) s) :
    WP isa (K.stepHJP st i).inline s fun s' =>
      (HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g
        (z + hDig B K.w st (c + 1) i) c ∧ HEnt K C base (zmul (hDig B K.w st c i) P) s') ∧
        s'.zf = some (decide (c = 0)) := by
  have hn := hI.scr.nowrap
  have hnn := hL.n
  have hw := hL.w
  have hexy := hL.exy
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hEy := hle K.E.y (by tcomb_mem)
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hnc64 : nc < 2 ^ 64 := by
    have := hL.comb.J; rw [TCombCfg.toComb_J, hJ] at this
    have : nc ≤ st * nc := Nat.le_mul_of_pos_left nc (by omega_using [hi])
    omega_arith
  obtain hHle : K.H ≤ 128 := by
    unfold TCombCfg.H; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show K.w - 1 ≤ 7 by omega_using [hw]))
      (by decide)
  show WP isa (.seq (.block (K.prepNextZ st i))
    (.seq (K.xcall "maddp" (fprogBI K.M (maddZ K.SZ K.A K.EZ K.D) K.selChunkZ 0)).inline
      (.block (K.finNextZ st i)))) s _
  rw [xcallI_inline]
  refine WP.seq (WP.mono (prepNextZ_ok hL hV hF hJ hws hi hcn hI) fun sp ⟨Ip, hmp, Sp⟩ => ?_)
  obtain Ep := hE.of_mem hmp
  obtain hSl := rcbSlZ K (Or.inl rfl)
  obtain hH : K.chunkLoZ (0 + K.nOpsZ) = K.H := by
    rw [Nat.zero_add, TCombCfg.chunkLoZ, Nat.mul_div_cancel _ (nOpsZ_pos K)]
  refine WP.seq (WP.mono_syms (maddZI_ok hL.comb.lay hV.unit (rcbApart_Z hL (Or.inl rfl)) hSl
      (SI := fun k t => SelIZ K base size T c (hIdx B K.w st c i + 1) s.mem (K.chunkLoZ k) t) (N := K.nOpsZ)
      (fun k t hk h => selChunkZ_ok K ⟨h2, hnn.2⟩ (by omega_using [hHle]) hL.tbl k hk h)
      (fun _ _ _ _ ho h hk hx hy hsy => SelIZ.stab hL.comb.lay ho h hk hx hy hsy) hsc (i := 0)
      (Nat.le_of_eq (Nat.zero_add _)) (Ip.maddInv hL hF Ep) (fun _ h => h)
      (by rw [show K.chunkLoZ 0 = 0 by simp [TCombCfg.chunkLoZ]]; exact Sp))
    fun s₄ ⟨P₄, I₄, t₄, S₄⟩ sy₄ => ?_)
  change SelIZ K base size T c (hIdx B K.w st c i + 1) s.mem (K.chunkLoZ (0 + K.nOpsZ)) s₄ at S₄
  rw [hH] at S₄
  dsimp only [TCombCfg.toComb] at P₄ I₄ t₄
  obtain hb₄ : s₄.gpr .rbx = BitVec.ofNat 64 (c + 1) := by rw [P₄.gpr _ (rbx_not_clob _)]; exact Ip.rbx
  obtain U₄ : Unch base (combW K.toComb) sp.mem s₄.mem := progKeep_combWZ P₄
  obtain c₄ : KeepRegs (powClob K.M.n) sp s₄ :=
    (⟨P₄.gpr, P₄.rd, P₄.wr⟩ : KeepRegs (clob K.M.n) sp s₄).mono clob_powClob
  unfold TCombCfg.finNextZ
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono_syms (WP.vecKeep (scalCode_copyZ K) (copyD_ok (B := B) (T := T)
    (z' := z + hDig B K.w st (c + 1) i) hL I₄.scr hb₄ (Ip.keep.trans c₄) Ip.unch U₄ Ip.mod
    (fun x hx => I₄.lt x (List.mem_append_left _ hx))
    (fun hg => madd_point hC hO hV.hamb.onP (hsafe hg).1 (hsafe hg).2 Ep (Ip.rep hg) (maddZ_vals I₄ t₄))
    Ip.bits Ip.tbl (by rw [sy₄]; exact Ip.syms) ⟨P₄.rd, P₄.wr⟩ hF.out)) fun s₅ ⟨I₅, x₅, y₅⟩ sy₅ => ?_
  obtain hl₅ := lane_congr x₅ y₅
  rw [WP.block_append_iff]
  refine WP.mono_syms (storeAccY_ok (o := K.E.x) (n := K.M.n) (q := qY K.M.n)
    (V := accVal s.mem (T + BitVec.ofNat 64 (c * K.tblBytes)) (16 * K.M.n) (16 * ·) (hIdx B K.w st c i + 1) K.H)
    (by omega_using [hexy, hEy]) ((K.M.n + 1) / 2) s₅ I₅.scr (fun c' _ => qY_le c' h2)
    (fun c' hc l hl => by rw [hl₅]; exact S₄.x.acc c' hc l hl)) fun s₆ ⟨a₆, O₆, g₆, r₆, w₆, _⟩ sy₆ => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (vzeroupper_ok s₆) fun s₇ ⟨m₇, g₇, r₇, w₇⟩ sy₇ => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (decRbxJ_ok s₇ (j := c) (by rw [g₇, g₆]; exact I₅.rbx)) fun s₈ ⟨b₈, k₈, _, _⟩ sy₈ => ?_
  obtain hm₈ : s₈.mem = s₆.mem := by rw [k₈.2.1, m₇]
  obtain U₈ : Unch base [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)] s₅.mem s₈.mem := by
    rw [hm₈]
    obtain h : Unch base [(K.E.x, 8 * K.M.n), (K.E.x + 8 * K.M.n, 8 * K.M.n)] s₅.mem s₆.mem :=
      Unch.split (by rw [show 2 * (8 * K.M.n) = 16 * K.M.n by omega_arith]; exact O₆.unch)
    rw [← hexy] at h
    exact h.mono fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with h | h <;> simp [h]
  obtain hk₈ : KeepRegs (powClob K.M.n) s₅ s₈ :=
    (⟨fun r _ => by rw [g₇, g₆], by rw [r₇, r₆], by rw [w₇, w₆]⟩ : KeepRegs (powClob K.M.n) s₅ s₇).trans
      ((Keeps.regs k₈).mono fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..)
  obtain hs₈ : Scr s₈ base size := I₅.scr.of_keepRegs hk₈ (rdi_not_powClob _)
  obtain I₈ := HInvJ.after_entry hL hF.out I₅ U₈ hk₈ hs₈ b₈ (by rw [sy₈, sy₇, sy₆])
  obtain hz₈ : wordsVal s₈.mem base K.zero K.M.n = 0 := by
    rw [I₈.unch.wordsVal (tcombW_ro hL (x := K.zero) (by simp [combRo, TCombCfg.toComb]))
      (by have := hle K.zero (by tcomb_mem); omega_using [hn, this]), hF.zero]
  -- The selection's end, from the entry's pieces in `E`.
  obtain hsel : SelectOkAt K (.block K.selOne) s₈.mem base size c (hIdx B K.w st c i + 1) T := by
    intro u hu hsu _ hH' _ hexy' hy hz hxz hone _ h8 ha _ _
    refine selFinish_ok K hsu hexy' hy hz hxz hone h8 ha hH' (fun c' hc' => ?_)
    obtain ⟨c'', hc'', l, hl, e⟩ := qY_cover h2 hc'
    rw [hu, hm₈, ← e, a₆ c'' hc'' l hl]
    obtain hq := qY_le c'' h2
    refine accVal_congr (n := K.M.n) (H := K.H) ha (by omega_arith) fun b hb => ?_
    obtain hout := S₄.x.out b (by unfold TCombCfg.tblBytes; exact hb)
    rw [hI.byte hL hout, ← hm₈, I₈.byte hL hout]
  rw [WP.block_append_iff]
  refine WP.mono_syms (hentrySel_okR hL hC hV.toR hpn hs₈ I₈.mod hJ hws hi (c := c) (by omega_arith) b₈ I₈.bits
    hz₈ (by rw [I₈.syms]; exact hF.tsym) I₈.tbl hsel) fun s₉ h₉ sy₉ => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms h₉ fun s₁₀ h₁₀ sy₁₀ => ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms h₁₀ fun s₁₁ E₁₁ sy₁₁ => ?_
  obtain hb₁₁ : s₁₁.gpr .rbx = BitVec.ofNat 64 c := by rw [E₁₁.keep.gpr _ (rbx_not_clob _)]; exact b₈
  obtain I₁₁ := HInvJ.after_entry hL hF.out I₈ E₁₁.unch (E₁₁.keep.mono clob_powClob) E₁₁.scr hb₁₁
    (by rw [sy₁₁, sy₁₀, sy₉])
  refine WP.mono_syms (testRbx_ok s₁₁ (by omega_arith) hb₁₁) fun t ⟨zt, kt⟩ syt => ⟨⟨?_, E₁₁.ent.of_mem kt.2.1⟩, zt⟩
  exact HInvJ.after_entry hL hF.out I₁₁ (fun x _ => by rw [kt.2.1])
    ((Keeps.regs kt).mono fun r hr => absurd hr List.not_mem_nil) (I₁₁.scr.of_keeps kt (by decide))
    (by rw [kt.1 _ List.not_mem_nil]; exact hb₁₁) syt

/-! ## The full combs of a round, the rounds and the comb -/

/-- What the pipelined comb needs of the configuration (`pipeOkZ`). -/
theorem pipeOkZ_facts {K : TCombCfg} {s : Nat} (hP : K.pipeOkZ s = true) :
    2 ≤ K.M.n ∧ 2 ≤ K.J / s ∧ ∀ op ∈ maddZ K.SZ K.A K.EZ K.D, scalCode (opProg K.M op) = true := by
  simp only [TCombCfg.pipeOkZ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hP
  exact ⟨hP.1.1.2, hP.1.2, hP.2⟩

/-- The full combs of round `i` (`fullsHJP`, `2 ≤ nc`), from any `rbx`: their entries added
to `A`, from `x + hPartT nc = x` to `x + hRound i`, where `g` holds each sum before an
addition neither `O` nor the entry (as `roundLoopJT_ok`). -/
theorem fullsHJP_ok {K : TCombCfg} {base : Addr} {size B nc st i : Nat} {T : Addr} {P : Point C}
    {tbl : List (List (Nat × Nat))} (hL : TCombLay K size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State}
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hi : i < st) (h10 : K.M.n ≤ 10) (h2 : 2 ≤ K.M.n)
    (hsc : ∀ op ∈ maddZ K.SZ K.A K.EZ K.D, scalCode (opProg K.M op) = true) (hnc2 : 2 ≤ nc)
    (hnc31 : nc < 2 ^ 31) {g : Prop} {x : Int}
    (hsafe : g → ∀ j, 1 ≤ j → j ≤ nc → ¬ (C.n : Int) ∣ (x + hPartT B K.w st nc i j) ∧
      ¬ (C.n : Int) ∣ (x + hPartT B K.w st nc i j - hDig B K.w st (j - 1) i)) {j₀ : Nat} {s : State}
    (hI : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g
      (x + hPartT B K.w st nc i nc) j₀) :
    WP isa (K.fullsHJP st i).inline s fun s' =>
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g
        (x + hRound B K.w st nc i) 0 := by
  have hn := hI.scr.nowrap
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  obtain hJd : K.J / st = nc := by rw [hJ]; exact Nat.mul_div_cancel_left nc (by omega_using [hi])
  show WP isa (.seq (.block ([.mov32 .rbx (.imm (BitVec.ofNat 32 (K.J / st - 1)))] ++ K.hdigit st i))
    (.seq K.selH.inline (.seq (.block (K.hnegY st i)) (.seq (.loop (K.stepHJP st i).inline .ne)
    (.seq (K.xcall "madd" (fprogB K.M (maddZ K.SZ K.A K.EZ K.D))).inline (.block K.copyZ)))))) s _
  rw [hJd, inline_selH]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (movRbx_ok s (v := nc - 1) (by omega_arith)) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
  obtain hs₁ := hI.scr.of_keeps k₁ (by decide)
  have hm₁ : s₁.mem = s.mem := k₁.2.1
  obtain hz : wordsVal s₁.mem base K.zero K.M.n = 0 := by
    rw [hm₁, hI.unch.wordsVal (tcombW_ro hL (x := K.zero) (by simp [combRo, TCombCfg.toComb]))
      (by have := hle K.zero (by tcomb_mem); omega_using [hn, this]), hF.zero]
  obtain hTM : TblMem s₁ T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) :=
    hI.tbl.unch (by rw [k₁.2.2.1, k₁.2.2.2]) fun _ _ _ _ => by rw [hm₁]
  refine WP.mono_syms (hentryH_okR hL hC hV.toR hpn hs₁ (by rw [hm₁]; exact hI.mod) hJ hws hi (c := nc - 1)
      (by omega_arith) b₁ (fun q hq => by rw [hm₁]; exact hI.bits q hq) hz (by rw [sy₁, hI.syms]; exact hF.tsym)
      hTM h10)
    fun s₂' h₂' sy₂' => WP.seq (WP.mono_syms h₂' fun s₂ h₂ sy₂ => WP.seq (WP.mono_syms h₂ fun s₃ E₃ sy₃ => ?_))
  obtain c₁ : KeepRegs (powClob K.M.n) s s₁ := (Keeps.regs k₁).mono fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..
  obtain I₃ : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s₃ g
      (x + hPartT B K.w st nc i (nc - 1 + 1)) (nc - 1) := by
    rw [Nat.sub_add_cancel (by omega_arith : 1 ≤ nc)]
    exact HInvJ.after_entry hL hF.out hI (by rw [← hm₁]; exact E₃.unch) (c₁.trans (E₃.keep.mono clob_powClob))
      E₃.scr (by rw [E₃.keep.gpr _ (rbx_not_clob _)]; exact b₁) (by rw [sy₃, sy₂, sy₂', sy₁])
  refine WP.seq (WP.mono (countLoop_ok (Q := fun s' =>
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g
        (x + hPartT B K.w st nc i (0 + 1)) 0 ∧ HEnt K C base (zmul (hDig B K.w st 0 i) P) s')
    (Inv := fun r s' => HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g
      (x + hPartT B K.w st nc i (r + 1)) r ∧ HEnt K C base (zmul (hDig B K.w st r i) P) s') (n := nc - 1)
    (fun r s' h1 h2' hInv => ?_) (fun s' h => h) (by omega_arith) ⟨I₃, E₃.ent⟩) fun s₄ ⟨I₄, E₄⟩ => ?_)
  · obtain ⟨c, rfl⟩ : ∃ c, r = c + 1 := ⟨r - 1, by omega_arith⟩
    simp only [Nat.add_sub_cancel]
    refine WP.mono (stepHJP_ok hL hC hO hV hpn hF hJ hws hi h10 h2 hsc (c := c) (by omega_arith)
      (fun hg => by
        have := hsafe hg (c + 1 + 1) (by omega_arith) (by omega_arith)
        rwa [Nat.add_sub_cancel] at this) hInv.1 hInv.2) fun s'' ⟨⟨I', E'⟩, z'⟩ => ⟨⟨?_, E'⟩, z'⟩
    have e : x + hPartT B K.w st nc i (c + 1 + 1) + hDig B K.w st (c + 1) i = x + hPartT B K.w st nc i (c + 1) := by
      have := hPartT_step (B := B) (t := K.w) (s := st) (i := i) (show 1 ≤ c + 1 + 1 by omega_arith)
        (show c + 1 + 1 ≤ nc by omega_arith)
      rw [Nat.add_sub_cancel] at this
      rw [this]; omega_using []
    rw [e] at I'; exact I'
  · refine WP.mono (maddTail_ok hL hC hO hV hF (d := hDig B K.w st 0 i) (fun hg => by
      have := hsafe hg 1 (Nat.le_refl _) (by omega_arith)
      rwa [Nat.sub_self] at this) I₄ E₄) fun s₅ I₅ => ?_
    have e : x + hPartT B K.w st nc i (0 + 1) + hDig B K.w st 0 i = x + hRound B K.w st nc i := by
      have := hPartT_step (B := B) (t := K.w) (s := st) (i := i) (show 1 ≤ 1 by omega_arith)
        (show 1 ≤ nc by omega_arith)
      rw [Nat.sub_self, hPartT_zero] at this
      rw [this, Nat.zero_add]; omega_using []
    rw [e] at I₅; exact I₅

/-- `roundsHJT_ok` for the pipelined rounds (`roundsHJTP`). -/
theorem roundsHJTP_ok {K : TCombCfg} {base : Addr} {size B B' nc st t q : Nat} {T Tt : Addr} {P : Point C}
    {tsT : String} {tbl rowT : List (List (Nat × Nat))} (hL : TCombLay K size)
    (hLt : TCombLay (K.topCfg st t tsT) size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hVt : HValsR (K.topCfg st t tsT) C (zmul (2 ^ q) P) 1 st rowT)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hDb : HDblOk K C base s₀)
    (hF : TCombFixedZ K C base size s₀ B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hFT : TopFixedZ K (K.topCfg st t tsT) base size s₀ B' Tt (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p rowT))
    (hJ : K.J = st * nc) (hws : K.w * st < 2 ^ 31) (hwt : t * st < 2 ^ 31) (h10 : K.M.n ≤ 10) (h2 : 2 ≤ K.M.n)
    (hsc : ∀ op ∈ maddZ K.SZ K.A K.EZ K.D, scalCode (opProg K.M op) = true) (hnc2 : 2 ≤ nc)
    (hnc31 : nc < 2 ^ 31) {g : Prop} (hsafe : HSafeT C B B' K.w t st nc q g) :
    ∀ i, i < st → ∀ {j : Nat} {s : State},
      HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s g
        (hHiT B B' K.w t st nc q i) j →
      WP isa (K.roundsHJTP (K.topCfg st t tsT) st i).inline s fun s' => ∃ j',
        HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s' g
          (hHiT B B' K.w t st nc q 0) j'
  | 0, _, j, s, hI => WP.block_nil ⟨j, hI⟩
  | i + 1, hi, j, s, hI => by
    show WP isa (.seq K.dblHJ.inline (.seq (K.stepTop (K.topCfg st t tsT) st i).inline
      (.seq (K.fullsHJP st i).inline (K.roundsHJTP (K.topCfg st t tsT) st i).inline))) s _
    refine WP.seq (WP.mono (dblHJ_ok hL hC hV hDb hF hI) fun s₁ I₁ => ?_)
    refine WP.seq (WP.mono (stepTop_ok hL hLt hC hO hV hVt hpn hF hFT hwt (by omega_using [hi]) h10
      (fun hg => (hsafe hg).1 i hi) I₁) fun s₂ I₂ => ?_)
    obtain I₂' : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s₀ s₂ g
        ((2 * hHiT B B' K.w t st nc q (i + 1) + hTopD B' t st q i) + hPartT B K.w st nc i nc) 0 := by
      rw [hPartT_top, Int.add_zero]; exact I₂
    refine WP.seq (WP.mono (fullsHJP_ok hL hC hO hV hpn hF hJ hws (by omega_using [hi]) h10 h2 hsc hnc2 hnc31
      (fun hg j h1 h2 => (hsafe hg).2 i (by omega_using [hi]) j h1 h2) I₂') fun s₄ I₄ => ?_)
    rw [show 2 * hHiT B B' K.w t st nc q (i + 1) + hTopD B' t st q i + hRound B K.w st nc i =
        hHiT B B' K.w t st nc q i by rw [hHiT_step (r := i) (by omega_using [hi])]; omega_using []] at I₄
    exact roundsHJTP_ok hL hLt hC hO hV hVt hpn hDb hF hFT hJ hws hwt h10 h2 hsc hnc2 hnc31 hsafe i
      (by omega_using [hi]) I₄

/-- `combHJT_ok` for the pipelined comb (`K.combHJTP`, `Kt = K.topCfg st t tsT`): from the bits
of `B` (the full combs') and of `B'` (the top comb's, its rows over `[2^q]P`), `A = [hHiT 0]P`
in projective coordinates where `g` holds. -/
theorem combHJTP_ok {K : TCombCfg} {base : Addr} {size B B' nc st t q : Nat} {T Tt : Addr} {P : Point C}
    {tsT : String} {tbl rowT : List (List (Nat × Nat))} (hL : TCombLay K size)
    (hLt : TCombLay (K.topCfg st t tsT) size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hVt : HValsR (K.topCfg st t tsT) C (zmul (2 ^ q) P) 1 st rowT)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hDb : HDblOk K C base s)
    (hs : Scr s base size) (hM : ModOkW K.M size C.p s.mem base)
    (hF : TCombFixedZ K C base size s B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hFT : TopFixedZ K (K.topCfg st t tsT) base size s B' Tt (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p rowT))
    (hJ : K.J = st * nc) (hkb : K.kbytes = K.w * K.J) (hws : K.w * st < 2 ^ 31) (hwt : t * st < 2 ^ 31)
    (h10 : K.M.n ≤ 10) (h2 : 2 ≤ K.M.n) (hsc : ∀ op ∈ maddZ K.SZ K.A K.EZ K.D, scalCode (opProg K.M op) = true)
    (hst : 1 ≤ st) (hnc2 : 2 ≤ nc) (hnc31 : nc < 2 ^ 31) {g : Prop}
    (hsafe : HSafeT C B B' K.w t st nc q g) :
    WP isa (K.combHJTP (K.topCfg st t tsT) st).inline s fun s' => KeepRegs (powClob K.M.n) s s' ∧
      Unch base (tcombW K) s.mem s'.mem ∧ ModOkW K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      (g → Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (zmul (hHiT B B' K.w t st nc q 0) P)) := by
  have hn := hs.nowrap
  obtain hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  show WP isa (.seq (.block ([.mov32 .rbx (.imm 0)] ++ (K.topCfg st t tsT).hdigit st (st - 1)))
    (.seq (K.topCfg st t tsT).selH.inline (.seq (.block ((K.topCfg st t tsT).hnegY st (st - 1) ++
      copyPt K.M.n K.A K.E ++ copy K.M.n K.S.t5 K.E.z))
    (.seq (K.fullsHJP st (st - 1)).inline (.seq (K.roundsHJTP (K.topCfg st t tsT) st (st - 1)).inline
    (.seq (fprogB K.cold K.outOpsZ).inline (.block K.outFix))))))) s _
  rw [inline_selH]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (movRbx_ok s (v := 0) (by decide)) fun s₁ ⟨b₁, k₁⟩ sy₁ => ?_
  obtain hs₁ := hs.of_keeps k₁ (by decide)
  have hm₁ : s₁.mem = s.mem := k₁.2.1
  obtain hbits₁ : ∀ q' < (K.topCfg st t tsT).w * (K.topCfg st t tsT).J,
      s₁.mem (off base ((K.topCfg st t tsT).bits + q')) = if B'.testBit q' then 1 else 0 :=
    fun q' hq => by rw [hm₁]; exact hFT.bits q' hq
  obtain hTM₁ : TblMem s₁ Tt (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p rowT) :=
    hFT.tbl.unch (by rw [k₁.2.2.1, k₁.2.2.2]) fun _ _ _ _ => by rw [hm₁]
  refine WP.mono_syms (hentryH_okR hLt hC hVt hpn hs₁ (by rw [hm₁]; exact hM) (Nat.mul_one st).symm hwt
      (i := st - 1) (by omega_using [hst]) (c := 0) (by decide) b₁ hbits₁ (by rw [hm₁]; exact hF.zero)
      (by rw [sy₁]; exact hFT.tsym) hTM₁ h10)
    fun s₂' h₂' sy₂' => WP.seq (WP.mono_syms h₂' fun s₂ h₂ sy₂ => ?_)
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono_syms h₂ fun s₃ E₃ sy₃ => ?_
  dsimp only [TCombCfg.topCfg] at E₃
  refine WP.mono_syms (copyPt_ok E₃.scr (n := K.M.n) (o := K.A) (a := K.E) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hle _ (by tcomb_mem))
    (fun x hx y hy hxy => hL.comb.apart₂ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> tcomb_mem)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem) hxy)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with rfl | rfl | rfl <;> nd_ne hnd)
    ⟨by nd_ne hnd, by nd_ne hnd, by nd_ne hnd⟩) fun s₄' ⟨ex₄, ey₄, ez₄, k₄', O₄'⟩ sy₄' => ?_
  obtain hs₄' := E₃.scr.of_keepRegs k₄' (by decide)
  obtain hsz : size ≤ 2 ^ 64 := by omega_using [hn]
  refine WP.mono_syms (copy_ok K.M.n hs₄' (o := K.S.t5) (a := K.E.z) (hle _ (by tcomb_mem)) (hle _ (by tcomb_mem))
    (by have := hL.comb.lay.apart K.S.t5 K.E.z (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)
        dsimp only [TCombCfg.toComb] at this; omega_using [this])) fun s₄ ⟨e₅, k₅, O₅⟩ sy₅ => ?_
  obtain hA5 : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.E.z], wordsVal s₄.mem base x K.M.n = wordsVal s₄'.mem base x K.M.n := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact wv_keep hL hsz O₅.unch (by tcomb_mem) fun w hw => by
        simp only [List.mem_singleton] at hw; subst hw; exact Or.inl ⟨by tcomb_mem, by nd_ne hnd, rfl⟩
  obtain ezE : wordsVal s₄'.mem base K.E.z K.M.n = wordsVal s₃.mem base K.E.z K.M.n :=
    wv_keep hL hsz O₄' (by tcomb_mem) fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> exact Or.inl ⟨by tcomb_mem, by nd_ne hnd, rfl⟩
  obtain k₄ : KeepRegs [.rax] s₃ s₄ := k₄'.trans k₅
  obtain hEW : ∀ w ∈ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n), (K.neg, 8 * K.M.n),
      (K.M.tmp, 8 * K.M.n)], w ∈ combW K.toComb := combEntryW_sub (K := K.toComb)
  obtain U : Unch base (combW K.toComb) s.mem s₄.mem := by
    rw [← hm₁]
    exact ((E₃.unch.mono hEW).trans (O₄'.mono (combSelW_A_sub (K := K.toComb)))).trans
      (O₅.unch.mono (W' := combW K.toComb) fun w hw => by
        simp only [List.mem_singleton] at hw; subst hw; simp [combW, combWs, rcbW, TCombCfg.toComb]) |>.mono
      fun w hw => by
        rcases List.mem_append.mp hw with h | h
        · rcases List.mem_append.mp h with h | h <;> exact h
        · exact h
  obtain hmoW := tcombW_mo hL hM
  have hbl := hL.bits
  obtain hz' : K.w * K.J ≤ K.kbytes + 8 * K.zw := by unfold TCombCfg.zw; have := hL.kbytes; omega_using []
  obtain hs₄ := hs₄'.of_keepRegs k₅ (by decide)
  obtain I₄ : HInvJ K C base size B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl) P s s₄ g
      (2 * hHiT B B' K.w t st nc q (st - 1 + 1) + hTopD B' t st q (st - 1) + hPartT B K.w st nc (st - 1) nc) 0 := by
    rw [Nat.sub_add_cancel hst, hHiT_top, Int.mul_zero, Int.zero_add, hPartT_top, Int.add_zero]
    refine ⟨hs₄, by rw [k₄.gpr _ (by decide), E₃.keep.gpr _ (rbx_not_clob _), b₁], ?_,
      (Unch.mono U fun w hw => List.mem_append_left _ hw), hM.unch U (fun w hw => hmoW w (List.mem_append_left _ hw)) hn,
      fun x hx => ?_, fun _ => ?_, fun t ht => ?_, ?_, by rw [sy₅, sy₄', sy₃, sy₂, sy₂', sy₁]⟩
    · have c₁ : KeepRegs (powClob K.M.n) s s₁ := (Keeps.regs k₁).mono fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..
      exact c₁.trans ((E₃.keep.mono clob_powClob).trans (k₄.mono fun r hr => clob_powClob _ (by
        simp only [List.mem_singleton] at hr; subst hr; simp [clob])))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [hA5 _ (by simp), ex₄]; exact E₃.lt _ (by simp)
      · rw [hA5 _ (by simp), ey₄]; exact E₃.lt _ (by simp)
      · rw [hA5 _ (by simp), ez₄]; exact E₃.lt _ (by simp)
      · rw [e₅, ezE]; exact E₃.lt _ (by simp)
    · have e : ∀ {x y : Nat}, wordsVal s₄.mem base x K.M.n = wordsVal s₃.mem base y K.M.n →
          tmv C K.M.n base s₄ x = tmv C K.M.n base s₃ y := fun h => by show toM _ _ _ = toM _ _ _; rw [h]
      rw [e (by rw [hA5 _ (by simp), ex₄]), e (by rw [hA5 _ (by simp), ey₄]), e (by rw [hA5 _ (by simp), ez₄]),
        e (by rw [e₅, ezE]), E₃.z]
      have r := E₃.rep
      rw [E₃.z, hC.zmul_mul hV.hamb.onP] at r
      exact InvZ.of_rep1 r
    · rw [U.byte (combW_bits hL ht) (by omega_using [hbl, hz', ht, hn])]
      exact hF.bits t (by rw [hkb]; exact ht)
    · exact TblMem.of_unch hF.tbl (by rw [k₄.rd, k₄.wr, E₃.keep.rd, E₃.keep.wr, k₁.2.2.1, k₁.2.2.2]) U
        (fun w hw => tcombW_size hL hM w (List.mem_append_left _ hw)) hF.out
  refine WP.seq (WP.mono (fullsHJP_ok hL hC hO hV hpn hF hJ hws (by omega_using [hst]) h10 h2 hsc hnc2 hnc31
    (fun hg j h1 h2 => (hsafe hg).2 (st - 1) (by omega_using [hst]) j h1 h2) I₄) fun s₅ I₅ => ?_)
  rw [show 2 * hHiT B B' K.w t st nc q (st - 1 + 1) + hTopD B' t st q (st - 1) + hRound B K.w st nc (st - 1) =
      hHiT B B' K.w t st nc q (st - 1) by rw [hHiT_step (r := st - 1) (by omega_using [hst])]; omega_using []] at I₅
  refine WP.seq (WP.mono (roundsHJTP_ok hL hLt hC hO hV hVt hpn hDb hF hFT hJ hws hwt h10 h2 hsc hnc2 hnc31 hsafe
    (st - 1) (by omega_using [hst]) I₅) fun s₆ ⟨_, I₆⟩ => ?_)
  exact outZ_ok hL hC hV.unit hV.one_lt hV.one hpn hs hM hF.zero ⟨I₆.scr, I₆.keep, I₆.unch, I₆.lt, I₆.rep⟩


/-- The signed comb with a top comb, pipelined or not (`K.combHJTV`): what `combHJT_ok` says. -/
theorem combHJTV_ok {K : TCombCfg} {base : Addr} {size B B' nc st t q : Nat} {T Tt : Addr} {P : Point C}
    {tsT : String} {tbl rowT : List (List (Nat × Nat))} (hL : TCombLay K size)
    (hLt : TCombLay (K.topCfg st t tsT) size) (hC : Law C) (hO : ZDvd C P)
    (hV : HVals K C P nc st tbl) (hVt : HValsR (K.topCfg st t tsT) C (zmul (2 ^ q) P) 1 st rowT)
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hDb : HDblOk K C base s)
    (hs : Scr s base size) (hM : ModOkW K.M size C.p s.mem base)
    (hF : TCombFixedZ K C base size s B T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (hFT : TopFixedZ K (K.topCfg st t tsT) base size s B' Tt (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p rowT))
    (hJ : K.J = st * nc) (hkb : K.kbytes = K.w * K.J) (hws : K.w * st < 2 ^ 31) (hwt : t * st < 2 ^ 31)
    (h10 : K.M.n ≤ 10) (hst : 1 ≤ st) (hnc1 : 1 ≤ nc) (hnc31 : nc < 2 ^ 31) {g : Prop}
    (hsafe : HSafeT C B B' K.w t st nc q g) :
    WP isa (K.combHJTV (K.topCfg st t tsT) st).inline s fun s' => KeepRegs (powClob K.M.n) s s' ∧
      Unch base (tcombW K) s.mem s'.mem ∧ ModOkW K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      (g → Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
        (zmul (hHiT B B' K.w t st nc q 0) P)) := by
  unfold TCombCfg.combHJTV
  split
  · rename_i hP
    obtain ⟨h2, hJs, hsc⟩ := pipeOkZ_facts hP
    obtain hJd : K.J / st = nc := by rw [hJ]; exact Nat.mul_div_cancel_left nc (by omega_using [hst])
    exact combHJTP_ok hL hLt hC hO hV hVt hpn hDb hs hM hF hFT hJ hkb hws hwt h10 h2 hsc hst
      (by rw [← hJd]; exact hJs) hnc31 hsafe
  · exact combHJT_ok hL hLt hC hO hV hVt hpn hDb hs hM hF hFT hJ hkb hws hwt h10 hst hnc1 hnc31 hsafe

end VG.Proof.Weierstrass.X86_64
