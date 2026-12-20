module

-- separate module: the correctness of `xmssTree`, rebuilt without its constant-time proof's taint checks

public import VerifiedGarbage.Proof.SlhDsa.Arm.XmssLeaves
public import VerifiedGarbage.Proof.SlhDsa.Arm.LevelsCT
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Arm.ZeroLoop
import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA on ARMv7: `xmssTree`, the whole function

After the leaves (`XmssLeaves.lean`), as on AArch64
(`Proof/SlhDsa/AArch64/XmssMain.lean`): the authentication path zeroed and
`levels`'s parameters set in frame 3, `idx` its variable 4 (`hblock_ok`),
the call of `levels` on the `2^h′` leaves (`heights_ok`), the root copied to
`oMsg` and the caller's registers restored (`xmss_wp`), and so
`xmssContract`'s postcondition (`xmss_correct`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Xmss

open VG VG.Arm VG.Arm.Steps VG.Proof.SlhDsa.Arm.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Proof.SlhDsa.X86_64.XmssTree (leaf upNodes_xmss pick_xmss xorB_zero)

variable {p : Params}

/-! ## The parameters of `levels` -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- A parameter stored from an immediate, through `r12`. -/
theorem storeImm_ok {o v : Nat} (ho : o < 4096) (hf : (s.gpr .r4).toNat + o < 2 ^ 32)
    (hw : InRegions s.wr (at' (s.gpr .r4) o) 4)
    (k : ∀ s', s'.mem = s.mem.writeW (at' (s.gpr .r4) o) (BitVec.ofNat 32 v) →
      (∀ r, r ≠ .r12 → s'.gpr r = s.gpr r) → Keep s s' → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.Arm.Tree.Src.store o (.imm v) ++ is)) s Q := by
  simp only [Impl.SlhDsa.Arm.Tree.Src.store, List.append_assoc, List.singleton_append]
  refine movI_ok fun s₁ u₁ => ?_
  have e4 : s₁.gpr .r4 = s.gpr .r4 := u₁.other _ (by decide)
  refine wp_str' ho (by rw [e4]; exact hf) (by rw [u₁.wr, e4]; exact hw) fun s₂ u₂ => k s₂ ?_ ?_ ?_
  · rw [u₂.mem, e4, u₁.gpr, u₁.mem]
  · intro r hr; rw [u₂.gpr, u₁.other _ hr]
  · exact (upd_keep u₁).trans (mupd_keep u₂)

/-- A parameter stored from a register. -/
theorem storeReg_ok {o : Nat} {x : Reg} (ho : o < 4096) (hf : (s.gpr .r4).toNat + o < 2 ^ 32)
    (hw : InRegions s.wr (at' (s.gpr .r4) o) 4)
    (k : ∀ s', s'.mem = s.mem.writeW (at' (s.gpr .r4) o) (s.gpr x) →
      s'.gpr = s.gpr → Keep s s' → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.SlhDsa.Arm.Tree.Src.store o (.reg x) ++ is)) s Q := by
  simp only [Impl.SlhDsa.Arm.Tree.Src.store, List.singleton_append]
  exact wp_str' ho hf hw fun s₂ u₂ => k s₂ u₂.mem u₂.gpr (mupd_keep u₂)

end

theorem readW_wsep {m : Mem} {a b : Addr} (v : BitVec 32) (h : Mem.Sep a 4 b 4) :
    (m.writeW b v).readW a 32 = m.readW a 32 :=
  Mem.readW_writeW_sep h (by decide)

/-- The parameters' memory after `setParams`, from `m`. -/
abbrev parMem (m : Mem) (S : BitVec 32) (x : BitVec 32) : Mem :=
  ((((m.writeW (at' S (Layout.oVar 3 0)) (BitVec.ofNat 32 0)).writeW (at' S (Layout.oVar 3 1))
    (BitVec.ofNat 32 0)).writeW (at' S (Layout.oVar 3 2)) (BitVec.ofNat 32 2)).writeW (at' S (Layout.oVar 3 3))
    (BitVec.ofNat 32 0)).writeW (at' S (Layout.oVar 3 4)) x

theorem parMem_var (m : Mem) (S : BitVec 32) (x : BitVec 32) {i : Nat} (hi : i < 5) :
    varAt (parMem m S x) S 3 i = if i = 4 then x else if i = 2 then 2 else 0 := by
  have hsep : ∀ i j, i < 5 → j < 5 → i ≠ j → ∀ (m : Mem) (v : BitVec 32),
      (m.writeW (at' S (Layout.oVar 3 j)) v).readW (at' S (Layout.oVar 3 i)) 32 =
        m.readW (at' S (Layout.oVar 3 i)) 32 :=
    fun i j hi hj hij m v => readW_wsep v (Offset.sep _ (by rw [oVar3_eq, oVar3_eq]; omega)
      (by rw [oVar3_eq]; omega) (by rw [oVar3_eq]; omega))
  simp only [varAt, parMem]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · rw [hsep 0 4 (by decide) (by decide) (by decide), hsep 0 3 (by decide) (by decide) (by decide),
      hsep 0 2 (by decide) (by decide) (by decide), hsep 0 1 (by decide) (by decide) (by decide),
      Mem.readW_writeW_self32]; rfl
  · rw [hsep 1 4 (by decide) (by decide) (by decide), hsep 1 3 (by decide) (by decide) (by decide),
      hsep 1 2 (by decide) (by decide) (by decide), Mem.readW_writeW_self32]; rfl
  · rw [hsep 2 4 (by decide) (by decide) (by decide), hsep 2 3 (by decide) (by decide) (by decide),
      Mem.readW_writeW_self32]; rfl
  · rw [hsep 3 4 (by decide) (by decide) (by decide), Mem.readW_writeW_self32]; rfl
  · rw [Mem.readW_writeW_self32]; rfl

theorem parMem_frame (m : Mem) (S : BitVec 32) (x : BitVec 32) :
    Frame [⟨at' S (Layout.oVar 3 0), 20⟩] m (parMem m S x) := by
  have hc : ∀ i < 5, (⟨at' S (Layout.oVar 3 0), 20⟩ : Region).Contains (at' S (Layout.oVar 3 i)) (32 / 8) :=
    fun i hi => Offset.contains _ (by rw [oVar3_eq, oVar3_eq]; omega) (by rw [oVar3_eq, oVar3_eq]; omega)
      (by rw [oVar3_eq]; omega)
  exact (((((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (hc 0 (by decide))).writeW
    (List.mem_singleton_self _) _ (hc 1 (by decide))).writeW (List.mem_singleton_self _) _
    (hc 2 (by decide))).writeW (List.mem_singleton_self _) _ (hc 3 (by decide))).writeW
    (List.mem_singleton_self _) _ (hc 4 (by decide))

/-! ## The heights block -/

/-- The heights block, as `heights` has it. -/
abbrev hbList (n len hp : Nat) : Prog isa :=
  .seq (.block ([Impl.SlhDsa.Arm.mov .r3 .r6] ++ Impl.SlhDsa.Arm.addI .r3 (len * n) .r12 ++
      [Impl.SlhDsa.Arm.mov .r0 .r3]))
    (.seq (Impl.Words.Arm.zeroLoop .r12 .r0 .r1 (n / 4) hp)
      (.block (Impl.SlhDsa.Arm.Tree.setParams (.imm 0) (.imm 0) (.imm 2) (.imm 0) (.reg .r5) ++
        [Impl.SlhDsa.Arm.mov .r0 .r4] ++ Impl.SlhDsa.Arm.movI .r1 (2 ^ hp) ++ [.mov .r2 (.imm 0)])))

abbrev hbCode (p : Params) : Prog isa := hbList p.n p.len p.hp

/-- After the heights block, before the call of `levels`. -/
structure HB (p : Params) (u v : State) (S AU : BitVec 32) : Prop where
  r0 : v.gpr .r0 = S
  r1 : v.gpr .r1 = BitVec.ofNat 32 (2 ^ p.hp)
  r2 : v.gpr .r2 = 0
  r3 : v.gpr .r3 = AU
  other : ∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r2 → r ≠ .r3 → r ≠ .r12 → v.gpr r = u.gpr r
  keep : KeepM u v
  zero : bytesAt v.mem (State.addr AU) (p.hp * p.n) = List.replicate (p.hp * p.n) 0
  vars : ∀ i < 5, varAt v.mem S 3 i = if i = 4 then u.gpr .r5 else if i = 2 then 2 else 0
  frame : Frame [⟨State.addr AU, p.hp * p.n⟩, ⟨at' S (Layout.oVar 3 0), 20⟩] u.mem v.mem

/-- The heights block: the authentication path zeroed, `levels`'s parameters
and arguments. -/
theorem hblock_ok (hs : XSz p) {σ : State} {S sig : BitVec 32} {pk a : List Byte} (hX : XE p σ S sig pk a)
    {u : State} (h4 : u.gpr .r4 = S) (h6 : u.gpr .r6 = sig) (hwr : u.wr = σ.wr) {Q : State → Prop}
    (k : ∀ v, HB p u v S (sig + BitVec.ofNat 32 (p.len * p.n)) → Q v) :
    WP isa (hbCode p) u Q := by
  have hz := hs.sz
  have hn32 := hz.n32
  have hn8 := hz.n8
  have hln : p.len * p.n ≤ 2144 := by rw [hz.len]; rcases hz.nv with e | e | e <;> rw [e] <;> decide
  have hpn : p.hp * p.n ≤ 288 := Nat.mul_le_mul hs.hp9 hn32
  have hw4 : 4 * (p.hp * p.n / 4) = p.hp * p.n := by
    have : p.hp * p.n % 4 = 0 := by rw [Nat.mul_mod, show p.n % 4 = 0 by omega, Nat.mul_zero]
    omega
  have hSL := xmssSigLen_eq (p := p)
  have hsf := hX.sig_fit
  have hf := hX.fit
  have hpn1 : 1 ≤ p.hp * p.n := Nat.mul_pos (by have := hs.hp2; omega) (by have := hz.n16; omega)
  rw [hSL] at hsf
  obtain ⟨AU, hAU⟩ : ∃ AU, AU = sig + BitVec.ofNat 32 (p.len * p.n) := ⟨_, rfl⟩
  rw [← hAU] at k
  have hAUn : AU.toNat = sig.toNat + p.len * p.n := by
    rw [hAU, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show p.len * p.n < 2 ^ 32 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hAUa : State.addr AU = State.addr sig + BitVec.ofNat 64 (p.len * p.n) := by
    rw [hAU]; exact addr_add (by omega)
  rw [hbCode, hbList]
  refine WP.seq ?_
  simp only [Impl.SlhDsa.Arm.mov, List.append_assoc, List.cons_append, List.nil_append]
  refine wp_movr fun t₁ u₁ => addI_ok (by decide) fun t₂ u₂ => wp_movr fun t₂' u₂' => WP.block_nil ?_
  have h3 : t₂.gpr .r3 = AU := by rw [u₂.gpr, u₁.gpr, h6, hAU]
  have k₂ : Keep u t₂' := ((upd_keep u₁).trans u₂.keep).trans (upd_keep u₂')
  have hw0 : 4 * (p.n / 4 * p.hp) = p.hp * p.n := by rw [← Nat.mul_assoc, hz.n4, Nat.mul_comm]
  have e0 : State.addr (t₂'.gpr .r0) = State.addr AU := by rw [u₂'.gpr, h3]
  refine WP.seq (WP.mono (VG.Arm.ZeroLoop.zeroLoop_ok (s := t₂') (z := .r12) (p := .r0) (c := .r1) (w := p.n / 4)
    (n := p.hp) (by decide) (by decide) (by decide) (by have := hz.n16; omega) (by omega) (enc_lt (by omega))
    (by have := hs.hp2; omega) (enc_lt (by have := hs.hp9; omega))
    (by rw [u₂'.gpr, h3, hAUn, hw0]; omega)
    fun j hj => by
      rw [e0, k₂.wr, hwr]
      exact ⟨_, hX.sig_mem rfl, by
        rw [hAUa, ofNat_add']; exact Offset.contains_base _ (by rw [hSL]; omega) (by omega)⟩)
    fun t₃ ⟨_, z₃g, z₃rd, z₃wr, z₃sp, z₃syms, z₃f, z₃z⟩ => ?_)
  rw [e0, hw0] at z₃f
  rw [e0] at z₃z
  generalize hMV : Impl.SlhDsa.Arm.movI .r1 (2 ^ p.hp) = MV
  simp only [Impl.SlhDsa.Arm.Tree.setParams, Impl.SlhDsa.Arm.Tree.var, oVar3_eq, List.append_assoc]
  have g4 : ∀ {t : State}, (∀ r, r ≠ .r12 → t.gpr r = t₃.gpr r) → t.gpr .r4 = S := fun h => by
    rw [h _ (by decide), z₃g _ (by decide) (by decide) (by decide), u₂'.other _ (by decide),
      u₂.other _ (by decide) (by decide), u₁.other _ (by decide), h4]
  have g4₃ : t₃.gpr .r4 = S := g4 fun _ _ => rfl
  have k₃ : KeepM u t₃ := (KeepM.of k₂).trans ⟨z₃sp, z₃rd, z₃wr, z₃syms⟩
  have hin : ∀ {t : State}, t.wr = σ.wr → ∀ i < 5, InRegions t.wr (at' S (1256 + 4 * i)) 4 :=
    fun hw i hi => (hX.scr hw).inW (by omega)
  have hfo : ∀ i < 5, S.toNat + (1256 + 4 * i) < 2 ^ 32 := fun i hi => by omega
  -- `setParams`
  refine storeImm_ok (by omega) (by rw [g4₃]; exact hfo 0 (by decide))
    (by rw [g4₃]; exact hin (k₃.wr.trans hwr) 0 (by decide)) fun t₄ m₄ o₄ k₄ => ?_
  have g4₄ : t₄.gpr .r4 = S := g4 o₄
  refine storeImm_ok (by omega) (by rw [g4₄]; exact hfo 1 (by decide))
    (by rw [g4₄]; exact hin (k₄.wr.trans (k₃.wr.trans hwr)) 1 (by decide)) fun t₅ m₅ o₅ k₅ => ?_
  have g4₅ : t₅.gpr .r4 = S := by rw [o₅ _ (by decide), g4₄]
  refine storeImm_ok (by omega) (by rw [g4₅]; exact hfo 2 (by decide))
    (by rw [g4₅]; exact hin ((k₄.trans k₅).wr.trans (k₃.wr.trans hwr)) 2 (by decide)) fun t₆ m₆ o₆ k₆ => ?_
  have g4₆ : t₆.gpr .r4 = S := by rw [o₆ _ (by decide), g4₅]
  refine storeImm_ok (by omega) (by rw [g4₆]; exact hfo 3 (by decide))
    (by rw [g4₆]; exact hin (((k₄.trans k₅).trans k₆).wr.trans (k₃.wr.trans hwr)) 3 (by decide)) fun t₇ m₇ o₇ k₇ => ?_
  have g4₇ : t₇.gpr .r4 = S := by rw [o₇ _ (by decide), g4₆]
  refine storeReg_ok (x := .r5) (by omega) (by rw [g4₇]; exact hfo 4 (by decide))
    (by rw [g4₇]; exact hin ((((k₄.trans k₅).trans k₆).trans k₇).wr.trans (k₃.wr.trans hwr)) 4 (by decide))
    fun t₈ m₈ o₈ k₈ => ?_
  have k₈' : KeepM u t₈ := k₃.trans (KeepM.of ((((k₄.trans k₅).trans k₆).trans k₇).trans k₈))
  have g₈ : ∀ r, r ≠ .r12 → t₈.gpr r = t₃.gpr r := fun r h => by
    rw [o₈, o₇ _ h, o₆ _ h, o₅ _ h, o₄ _ h]
  have r5₇ : t₇.gpr .r5 = u.gpr .r5 := by
    rw [o₇ _ (by decide), o₆ _ (by decide), o₅ _ (by decide), o₄ _ (by decide), z₃g _ (by decide) (by decide) (by decide),
      u₂'.other _ (by decide), u₂.other _ (by decide) (by decide), u₁.other _ (by decide)]
  have hm₈ : t₈.mem = parMem t₃.mem S (u.gpr .r5) := by
    rw [m₈, m₇, m₆, m₅, m₄, g4₇, g4₆, g4₅, g4₄, g4₃, r5₇, parMem, oVar3_eq, oVar3_eq, oVar3_eq, oVar3_eq, oVar3_eq]
  -- the arguments
  refine wp_movr fun t₉ u₉ => ?_
  subst hMV
  refine movI_ok fun t₁₀ u₁₀ => wp_movi (by decide) fun t₁₁ u₁₁ => WP.block_nil (k t₁₁ ?_)
  have hm₁₁ : t₁₁.mem = t₈.mem := by rw [u₁₁.mem, u₁₀.mem, u₉.mem]
  refine ⟨?_, ?_, ?_, ?_, fun r h0 h1 h2 h3 h12 => ?_, k₈'.trans (KeepM.of (((upd_keep u₉).trans (upd_keep u₁₀)).trans
    (upd_keep u₁₁))), ?_, fun i hi => ?_, ?_⟩
  · rw [u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.gpr, g₈ _ (by decide), g4₃]
  · rw [u₁₁.other _ (by decide), u₁₀.gpr]
  · rw [u₁₁.gpr]
  · rw [u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), g₈ _ (by decide),
      z₃g _ (by decide) (by decide) (by decide), u₂'.other _ (by decide), h3]
  · rw [u₁₁.other _ h2, u₁₀.other _ h1, u₉.other _ h0, g₈ _ h12, z₃g _ h12 h0 h1, u₂'.other _ h0, u₂.other _ h3 h12,
      u₁.other _ h3]
  · rw [hm₁₁, hm₈]
    refine (bytesAt_frame (parMem_frame _ S _) (fun r hr => ?_) (by omega)).trans ?_
    · simp only [List.mem_singleton] at hr; subst hr
      rw [hAUa]
      exact hX.dsig (by omega) (by rw [oVar3_eq, oSigTmp_eq]; omega)
    · exact List.eq_replicate_iff.mpr ⟨by simp [bytesAt], fun b hb => by
        simp only [bytesAt, List.mem_map, List.mem_range] at hb
        obtain ⟨i, hi, rfl⟩ := hb
        exact bytes_of_words z₃z (by rw [hw0]; exact hi)⟩
  · rw [hm₁₁, hm₈, parMem_var _ _ _ hi]
  · rw [hm₁₁, hm₈]
    have f₃ : Frame [⟨State.addr AU, p.hp * p.n⟩] u.mem t₃.mem := by
      have := z₃f; rwa [u₂'.mem, u₂.mem, u₁.mem] at this
    exact (f₃.mono fun r hr => by simp at hr ⊢; simp [hr]).trans
      ((parMem_frame _ S _).mono fun r hr => by simp at hr ⊢; simp [hr])

theorem bytesAt_app (m : Mem) (a : Addr) (x y : Nat) :
    bytesAt m a (x + y) = bytesAt m a x ++ bytesAt m (a + BitVec.ofNat 64 x) y := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, BitVec.add_assoc, BitVec.ofNat_add]

/-- The `K` pieces of `n` bytes each. -/
theorem bytesAt_flat (m : Mem) (a : Addr) (n K : Nat) :
    bytesAt m a (K * n) = (List.range K).flatMap fun i => bytesAt m (a + BitVec.ofNat 64 (i * n)) n := by
  induction K with
  | zero => simp [bytesAt]
  | succ K ih =>
    rw [List.range_succ, List.flatMap_append, ← ih, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Nat.add_mul, Nat.one_mul, bytesAt_app]

/-- The regions of a call of `levels`. -/
abbrev lW (p : Params) (S AU : BitVec 32) : List Region := [⟨State.addr S, scratchLen⟩, ⟨State.addr AU, p.hp * p.n⟩]

/-- After the heights. -/
structure HPost (p : Params) (σ : State) (S sig : BitVec 32) (pk a sk M : List Byte) (w : State) : Prop where
  r4 : w.gpr .r4 = S
  kept : ∀ r ∈ kept, w.gpr r = σ.gpr r
  sp : w.sp = σ.sp
  rd : w.rd = σ.rd
  wr : w.wr = σ.wr
  env : Env p w.mem S pk a
  saved : ∀ i < 5, w.mem.readW (at' S (Layout.oSave 1 i)) 32 = σ.gpr (Impl.SlhDsa.Arm.Xmss.saved.getD i .r4)
  root : bytesAt w.mem (at' S Layout.oN) p.n = xmssNode p sk 0 p.hp pk (treeAdrs a)
  xsig : (σ.gpr .r1).toNat < 2 ^ p.hp →
    bytesAt w.mem (State.addr sig) p.xmssSigLen = xmssSign p M sk (σ.gpr .r1).toNat pk (treeAdrs a)
  frame : Frame (XC p S sig) σ.mem w.mem

/-- What a call of `levels` needs, after the heights block. -/
structure Call2 (p : Params) (σ : State) (S AU : BitVec 32) (v : State) : Prop where
  r0 : v.gpr .r0 = S
  r1 : v.gpr .r1 = BitVec.ofNat 32 (2 ^ p.hp)
  r2 : v.gpr .r2 = 0
  r3 : v.gpr .r3 = AU
  sp : v.sp = σ.sp
  pre : (levelsContract p).pre (v.callEntry.withRegions [] (lW p S AU))
  c₁ : Covers ([] ++ lW p S AU) (v.rd ++ v.wr)
  c₂ : Covers (lW p S AU) v.wr

/-- `levels`'s precondition at a call from `v`: the `2^h′` leaves at `oN`,
the authentication path at `AU`. -/
theorem call2_of (hs : XSz p) {σ : State} {S sig : BitVec 32} {pk a : List Byte} (hX : XE p σ S sig pk a)
    {AU : BitVec 32} (hAU : AU = sig + BitVec.ofNat 32 (p.len * p.n))
    {u v : State} (hv : HB p u v S AU) (hwr : u.wr = σ.wr) (hsp : u.sp = σ.sp)
    (h5 : u.gpr .r5 = σ.gpr .r1) (he : Env p v.mem S pk a) :
    Call2 p σ S AU v := by
  have hz := hs.sz
  have hn32 := hz.n32
  have h512 : 2 ^ p.hp ≤ 512 :=
    calc 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hs.hp9
      _ = 512 := rfl
  have hSL := xmssSigLen_eq (p := p)
  have hsf := hX.sig_fit
  have hpn1 : 1 ≤ p.hp * p.n := Nat.mul_pos (by have := hs.hp2; omega) (by have := hz.n16; omega)
  rw [hSL] at hsf
  have hln : p.len * p.n ≤ 2144 := by rw [hz.len]; rcases hz.nv with e | e | e <;> rw [e] <;> decide
  have hAUn : AU.toNat = sig.toNat + p.len * p.n := by
    rw [hAU, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show p.len * p.n < 2 ^ 32 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hAUa : State.addr AU = State.addr sig + BitVec.ofNat 64 (p.len * p.n) := by
    rw [hAU]; exact addr_add (by omega)
  have h2h : (BitVec.ofNat 32 (2 ^ p.hp)).toNat = 2 ^ p.hp := by rw [BitVec.toNat_ofNat]; omega
  have g0 := Wots4.ce_gpr (s := v) [] (lW p S AU) (r := .r0) (by decide)
  have g1 := Wots4.ce_gpr (s := v) [] (lW p S AU) (r := .r1) (by decide)
  have g2 := Wots4.ce_gpr (s := v) [] (lW p S AU) (r := .r2) (by decide)
  have g3 := Wots4.ce_gpr (s := v) [] (lW p S AU) (r := .r3) (by decide)
  have hlog : heightsOf (v.callEntry.withRegions [] (lW p S AU)) = p.hp := by
    simp only [heightsOf]; rw [g1, hv.r1, h2h, Nat.log2_two_pow]
  have hvw : v.wr = σ.wr := by rw [hv.keep.wr, hwr]
  have hsub : Region.Sub ⟨State.addr AU, p.hp * p.n⟩ ⟨State.addr sig, p.xmssSigLen⟩ := by
    rw [hAUa]; exact Offset.sub_base _ (by rw [hSL])
  have hvm : ∀ i < 5, varAt (v.callEntry.withRegions [] (lW p S AU)).mem S 3 i = varAt v.mem S 3 i := fun i _ => rfl
  have hc : Covers (lW p S AU) v.wr := Covers.of_sub fun r hr => by
    simp only [lW, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, by rw [hvw, hX.reg.wr_eq]; exact List.mem_cons_self .., 0, by simp, by simp⟩
    · exact ⟨_, hX.sig_mem hvw, p.len * p.n, by rw [hAUa], by simp only; omega⟩
  refine ⟨hv.r0, hv.r1, hv.r2, hv.r3, by rw [hv.keep.sp, hsp],
    ⟨⟨rfl, by rw [g0, g3, hv.r0, hv.r3, hlog]; rfl, by rw [g0, hv.r0]; exact hX.reg.scr_fit,
      by rw [g3, hv.r3, hlog]; simp only; rw [Wots4.addr_toNat, hAUn]; omega,
      by rw [g3, hv.r3, hlog, g0, hv.r0]; exact hX.reg.out_scr.sub_left hsub,
      fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩,
    ⟨pk, a, by rw [g0, hv.r0, State.withRegions_mem, State.callEntry_mem]; exact he⟩,
    by rw [hlog]; have := hs.hp2; omega, by rw [hlog, g2, hv.r2]; simp; have := hs.hp9; omega,
    by rw [hlog, g1, hv.r1, h2h],
    by rw [g1, hv.r1, h2h, nodeSlots_eq]; have := Nat.mul_le_mul (show 2 ^ p.hp + 8 ≤ 520 by omega) hn32; omega,
    ?_, ?_, ?_⟩, by rw [List.nil_append]; exact Covers.right hc, hc⟩
  · rw [g0, hv.r0, hvm 0 (by decide), hv.vars 0 (by decide)]; simp
  · rw [g0, hv.r0, hvm 1 (by decide), hv.vars 1 (by decide)]; simp
  · rw [g0, hv.r0, hvm 4 (by decide), hv.vars 4 (by decide), ite_eq_left rfl, h5]; exact hX.idx

/-- The code of the heights. -/
abbrev heightsCode (p : Params) (T : Thash4Impl p.family p.n) (t4name ln : String) : Prog isa :=
  Impl.SlhDsa.Arm.Xmss.heights ⟨p.n, p.len⟩ p.hp t4name ln T.code

theorem lch_mem {S : BitVec 32} {c : Nat} {r : Region} (h : r ∈ levelsChanges p S c) :
    (∃ k < 4, r = ⟨at' S (Layout.laneA k + p.n + 16), 16 + 2 * p.n⟩) ∨ r = ⟨State.addr S, workUsed⟩ ∨
      r = ⟨at' S (Layout.oFrame 3), Layout.frameLen⟩ ∨ r = ⟨at' S Layout.oN, (c + 8) * p.n⟩ := by
  simp only [levelsChanges, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with ⟨k, hk, rfl⟩ | h
  · exact .inl ⟨k, hk, rfl⟩
  · exact .inr h

/-- The regions of `levelsChanges` (with the path) are apart from a range of
`scratch` from `904` that misses frame 3, the lanes `A` and the nodes. -/
theorem lch_disj (hs : XSz p) {σ : State} {S sig : BitVec 32} {pk a : List Byte} (hX : XE p σ S sig pk a)
    {o l : Nat} (h₁ : workUsed ≤ o) (h₂ : o + l ≤ Layout.oFrame 3 ∨ (Layout.oFrame 3 + 64 ≤ o ∧ o + l ≤ Layout.oA))
    {c : Nat} (hc : (c + 8) * p.n ≤ 32 * Layout.nodeSlots) :
    ∀ r ∈ levelsChanges p S c ++ [⟨State.addr (sig + BitVec.ofNat 32 (p.len * p.n)), p.hp * p.n⟩],
      Region.Disjoint ⟨at' S o, l⟩ r := by
  have hz := hs.sz
  have hn32 := hz.n32
  have hSL := xmssSigLen_eq (p := p)
  have hsf := hX.sig_fit
  have hpn1 : 1 ≤ p.hp * p.n := Nat.mul_pos (by have := hs.hp2; omega) (by have := hz.n16; omega)
  rw [hSL] at hsf
  have hln : p.len * p.n ≤ 2144 := by rw [hz.len]; rcases hz.nv with e | e | e <;> rw [e] <;> decide
  have hAUa : State.addr (sig + BitVec.ofNat 32 (p.len * p.n)) = State.addr sig + BitVec.ofNat 64 (p.len * p.n) :=
    addr_add (by omega)
  simp only [Layout.oFrame, Layout.oVars, Layout.frameLen, oA_eq] at h₂
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases lch_mem hr with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
    · exact dS (by rw [laneA_eq]; omega) (by omega) (by rw [laneA_eq]; omega)
    · exact dW h₁ (by omega)
    · exact dS (by simp only [Layout.oFrame, Layout.oVars, Layout.frameLen]; omega) (by omega)
        (by simp only [Layout.oFrame, Layout.oVars, Layout.frameLen]; omega)
    · rw [nodeSlots_eq] at hc
      exact dS (by rw [oN_eq]; omega) (by omega) (by rw [oN_eq]; omega)
  · rw [List.mem_singleton.mp hr, hAUa]; exact (hX.dsig (by omega) (by rw [oSigTmp_eq]; omega)).symm

/-- The regions of `levelsChanges` (with the path) are among `xmssTree`'s. -/
theorem lch_sub (hs : XSz p) {S sig : BitVec 32} (hfit : sig.toNat + p.xmssSigLen ≤ 2 ^ 32) :
    ∀ r ∈ levelsChanges p S (2 ^ p.hp) ++ [⟨State.addr (sig + BitVec.ofNat 32 (p.len * p.n)), p.hp * p.n⟩],
      ∃ R ∈ XC p S sig, Region.Sub r R := by
  have hz := hs.sz
  have hn32 := hz.n32
  have hSL := xmssSigLen_eq (p := p)
  have h512 : 2 ^ p.hp ≤ 512 :=
    calc 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hs.hp9
      _ = 512 := rfl
  have hpn1 : 1 ≤ p.hp * p.n := Nat.mul_pos (by have := hs.hp2; omega) (by have := hz.n16; omega)
  rw [hSL] at hfit
  have hAUa : State.addr (sig + BitVec.ofNat 32 (p.len * p.n)) = State.addr sig + BitVec.ofNat 64 (p.len * p.n) :=
    addr_add (by omega)
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases lch_mem hr with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
    · refine ⟨⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩, ?_, Region.sub_prefix (by
        simp only [Layout.strideA]; omega)⟩
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_cons_self ..⟩)))
    · exact ⟨_, by simp [changes], fun _ h => h⟩
    · exact ⟨⟨at' S Layout.oVars, 4 * Layout.frameLen⟩, by simp [changes],
        Offset.sub _ (by simp [Layout.oFrame]) (by simp [Layout.oFrame, Layout.oVars, Layout.frameLen])⟩
    · exact ⟨⟨at' S Layout.oN, 32 * Layout.nodeSlots⟩, by simp [changes], Region.sub_prefix (by
        rw [nodeSlots_eq]; have := Nat.mul_le_mul (show 2 ^ p.hp + 8 ≤ 520 by omega) hn32; omega)⟩
  · rw [List.mem_singleton.mp hr]
    exact ⟨⟨State.addr sig, p.xmssSigLen⟩, by simp, by rw [hAUa]; exact Offset.sub_base _ (by omega)⟩

/-- The heights: the call of `levels` on the leaves. -/
theorem heights_ok (hs : XSz p) (T : Thash4Impl p.family p.n) (t4name ln : String) {σ : State}
    {S sig : BitVec 32} {pk a sk M : List Byte} (hX : XE p σ S sig pk a)
    {u : State} (hI : LInv p σ S sig pk a sk M (2 ^ (p.hp - 2)) u) :
    WP isa (heightsCode p T t4name ln) u (HPost p σ S sig pk a sk M) := by
  have hz := hs.sz
  have hn32 := hz.n32
  have hln : p.len * p.n ≤ 2144 := by rw [hz.len]; rcases hz.nv with e | e | e <;> rw [e] <;> decide
  have h512 : 2 ^ p.hp ≤ 512 :=
    calc 2 ^ p.hp ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hs.hp9
      _ = 512 := rfl
  have h4 := pow_hp hs.hp2
  have ha : a.length = 16 := Wots4.Env.a16_len hI.env
  have hSL := xmssSigLen_eq (p := p)
  have hsf := hX.sig_fit
  have hpn1 : 1 ≤ p.hp * p.n := Nat.mul_pos (by have := hs.hp2; omega) (by have := hz.n16; omega)
  have hsf' := hsf
  rw [hSL] at hsf'
  have hcap : (2 ^ p.hp + 8) * p.n ≤ 32 * Layout.nodeSlots := by
    rw [nodeSlots_eq]; have := Nat.mul_le_mul (show 2 ^ p.hp + 8 ≤ 520 by omega) hn32; omega
  unfold heightsCode Impl.SlhDsa.Arm.Xmss.heights
  refine WP.seq (hblock_ok hs hX hI.r4 hI.r6 hI.wr fun v hv => ?_)
  generalize hAU' : sig + BitVec.ofNat 32 (p.len * p.n) = AU at hv
  have hAU := hAU'.symm
  have hAUa : State.addr AU = State.addr sig + BitVec.ofNat 64 (p.len * p.n) := by
    rw [hAU]; exact addr_add (by omega)
  have hvfr : ∀ {o l : Nat}, (o + l ≤ 1256 ∨ 1276 ≤ o) → o + l ≤ Layout.oSigTmp →
      ∀ r ∈ [(⟨State.addr AU, p.hp * p.n⟩ : Region), ⟨at' S (Layout.oVar 3 0), 20⟩],
        Region.Disjoint ⟨at' S o, l⟩ r := by
    intro o l h₁ h₂ r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hAUa]; exact (hX.dsig (by omega) h₂).symm
    · exact dS (by rw [oVar3_eq]; omega) (by rw [oSigTmp_eq] at h₂; omega) (by rw [oVar3_eq]; omega)
  have hvenv : Env p v.mem S pk a := env_frame hn32 hI.env hv.frame fun {o l} h₁ h₂ =>
    hvfr (o := o) (l := l) (by rw [oA_eq] at h₁; simp only [Layout.oMid] at h₁; omega)
      (by rw [oN_eq] at h₂; rw [oSigTmp_eq]; omega)
  have c2 := call2_of hs hX hAU hv hI.wr hI.sp hI.r5 hvenv
  refine Levels.levelscall_ok hz.nv T hz.fok t4name ln c2.pre c2.c₁ c2.c₂ fun s' h₁ h₂ h₃ _ h₅ hpost => ?_
  -- what the call did
  have h2h : (BitVec.ofNat 32 (2 ^ p.hp)).toNat = 2 ^ p.hp := by rw [BitVec.toNat_ofNat]; omega
  have E0 := Wots4.ce_gpr (s := v) [] (lW p S AU) (r := .r0) (by decide)
  have E1 := Wots4.ce_gpr (s := v) [] (lW p S AU) (r := .r1) (by decide)
  have E2 := Wots4.ce_gpr (s := v) [] (lW p S AU) (r := .r2) (by decide)
  have E3 := Wots4.ce_gpr (s := v) [] (lW p S AU) (r := .r3) (by decide)
  have E1' : ((v.callEntry.withRegions [] (lW p S AU)).gpr .r1).toNat = 2 ^ p.hp := by rw [E1, c2.r1, h2h]
  have E2' : ((v.callEntry.withRegions [] (lW p S AU)).gpr .r2).toNat = 0 := by rw [E2, c2.r2]; rfl
  have hlog : heightsOf (v.callEntry.withRegions [] (lW p S AU)) = p.hp := by
    simp only [heightsOf]; rw [E1', Nat.log2_two_pow]
  have hV0 : (varAt v.mem S 3 0).toNat = 0 := by rw [hv.vars 0 (by decide)]; rfl
  have hV1 : (varAt v.mem S 3 1).toNat = 0 := by rw [hv.vars 1 (by decide)]; rfl
  have hV2 : (varAt v.mem S 3 2).toNat = TREE := by rw [hv.vars 2 (by decide)]; rfl
  have hV3 : (varAt v.mem S 3 3).toNat = 0 := by rw [hv.vars 3 (by decide)]; rfl
  have hV4 : (varAt v.mem S 3 4).toNat = (σ.gpr .r1).toNat := by
    rw [hv.vars 4 (by decide), ite_eq_left rfl, hI.r5]
  simp only [levelsContract, E0, E3, E1', E2', hlog, c2.r0, c2.r3, State.withRegions_mem, State.callEntry_mem,
    hV0, hV1, hV2, hV3, hV4] at hpost
  obtain ⟨env₂, root₂, auth₂, fr₂⟩ := hpost pk a hvenv
  -- the leaves, as `levels` read them
  have hL : nodesAt p v.mem (at' S Layout.oN) (2 ^ p.hp) =
      (List.range (2 ^ p.hp)).map fun j => xmssNode p sk j 0 pk (treeAdrs a) := by
    simp only [nodesAt]
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.mp hi
    have hin : (i + 1) * p.n ≤ 16384 := by have := Nat.mul_le_mul (show i + 1 ≤ 512 by omega) hn32; omega
    rw [← at'_add, bytesAt_frame hv.frame (hvfr (by rw [oN_eq]; omega)
      (by rw [oSigTmp_eq, oN_eq]; rw [Nat.add_mul, Nat.one_mul] at hin; omega)) (by omega)]
    exact hI.nodes i (by omega)
  have hup : ∀ r ≤ p.hp, upNodes p pk a TREE 0 0 0 (nodesAt p v.mem (at' S Layout.oN) (2 ^ p.hp)) r =
      (List.range (2 ^ (p.hp - r))).map fun j => xmssNode p sk j (0 + r) pk (treeAdrs a) := fun r hr => by
    rw [hL, show (List.range (2 ^ p.hp)).map (fun j => xmssNode p sk j 0 pk (treeAdrs a)) =
      (List.range (2 ^ (p.hp - r + r))).map (fun j => xmssNode p sk j 0 pk (treeAdrs a)) by
        rw [Nat.sub_add_cancel hr], upNodes_xmss ha sk pk r 0 (p.hp - r)]
  -- the frames
  have hsubv : ∀ r ∈ [(⟨State.addr AU, p.hp * p.n⟩ : Region), ⟨at' S (Layout.oVar 3 0), 20⟩],
      ∃ R ∈ XC p S sig, Region.Sub r R := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨⟨State.addr sig, p.xmssSigLen⟩, by simp, by rw [hAUa]; exact Offset.sub_base _ (by rw [hSL])⟩
    · exact ⟨⟨at' S Layout.oVars, 4 * Layout.frameLen⟩, by simp [changes],
        Offset.sub _ (by rw [oVar3_eq]; simp [Layout.oVars]) (by rw [oVar3_eq]; simp [Layout.oVars, Layout.frameLen])⟩
  have hcs : ∀ r ∈ preserved, r ≠ .lr → s'.gpr r = u.gpr r := fun r hr hl => by
    rw [h₅ r hr hl]
    simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
    refine hv.other r ?_ ?_ ?_ ?_ ?_ <;> rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | decide | exact absurd rfl hl
  -- the WOTS⁺ signature, outside what the heights change
  have hsigK : bytesAt s'.mem (State.addr sig) (p.len * p.n) = bytesAt u.mem (State.addr sig) (p.len * p.n) := by
    have hWA : Region.Disjoint ⟨State.addr sig, p.len * p.n⟩ ⟨State.addr AU, p.hp * p.n⟩ := by
      rw [hAUa]
      have h := Offset.disjoint (State.addr sig) (d := 0) (n := p.len * p.n) (e := p.len * p.n) (k := p.hp * p.n)
        (.inl (by omega)) (by omega) (by omega)
      rwa [BitVec.add_zero] at h
    have hlow : ∀ o l, o + l ≤ Layout.oSigTmp → Region.Disjoint ⟨State.addr sig, p.len * p.n⟩ ⟨at' S o, l⟩ :=
      fun _ _ h => hX.dsig0 (by omega) h
    rw [bytesAt_frame fr₂ (fun r hr => ?_) (by omega), bytesAt_frame hv.frame (fun r hr => ?_) (by omega)]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hWA
      · exact hlow _ _ (by rw [oSigTmp_eq, oVar3_eq]; omega)
    · rcases List.mem_append.mp hr with hr | hr
      · rcases lch_mem hr with ⟨k, hk, rfl⟩ | rfl | rfl | rfl
        · exact hlow _ _ (by rw [laneA_eq, oSigTmp_eq]; omega)
        · exact (hX.reg.out_scr.sub_left (Region.sub_prefix (by omega))).sub_right
            (Region.sub_prefix (by simp only [workUsed, oSigTmp_eq]; omega))
        · exact hlow _ _ (by rw [oSigTmp_eq]; simp only [Layout.oFrame, Layout.oVars, Layout.frameLen]; omega)
        · exact hlow _ _ (by rw [oSigTmp_eq, oN_eq]; rw [nodeSlots_eq] at hcap; omega)
      · rw [List.mem_singleton.mp hr]; exact hWA
  have hkt : ∀ r ∈ kept, s'.gpr r = σ.gpr r := fun r hr => by
    have hp : r ∈ preserved := by
      simp only [kept, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp [preserved]
    have hl : r ≠ .lr := by intro e; subst e; simp [kept] at hr
    rw [hcs r hp hl, hI.kept r hr]
  refine ⟨by rw [hcs _ (by simp [preserved]) (by decide), hI.r4], hkt,
    by rw [h₃, hv.keep.sp, hI.sp], by rw [h₁, hv.keep.rd, hI.rd], by rw [h₂, hv.keep.wr, hI.wr], env₂,
    fun i hi => ?_, ?_, fun hidx' => ?_,
    (hI.frame.trans (hv.frame.sub hsubv)).trans (fr₂.sub (by rw [hAU]; exact lch_sub hs hsf))⟩
  · rw [oSave1_eq, readW_frame fr₂ fun r hr => lch_disj hs hX (o := 1088 + 4 * i) (l := 4)
        (by simp only [workUsed]; omega) (.inl (by simp only [Layout.oFrame, Layout.oVars, Layout.frameLen]; omega))
        hcap r (by rw [← hAU]; exact hr),
      readW_frame hv.frame fun r hr => hvfr (o := 1088 + 4 * i) (l := 4) (by omega) (by rw [oSigTmp_eq]; omega) r hr,
      ← oSave1_eq]
    exact hI.saved i hi
  · rw [root₂, hup p.hp (Nat.le_refl _), Nat.sub_self, Nat.pow_zero, List.range_one, List.map_cons, List.map_nil,
      List.getD_cons_zero, Nat.zero_add]
  · rw [hSL, bytesAt_app, ← hAUa, bytesAt_flat s'.mem (State.addr AU) p.n p.hp, xmssSign_eq, hsigK,
      hI.wsig (by omega)]
    refine congrArg _ (Proof.SlhDsa.flatMap_range_congr fun r hr => ?_)
    have hz0 : bytesAt v.mem (State.addr AU + BitVec.ofNat 64 (r * p.n)) p.n = List.replicate p.n 0 := by
      have hrn : (r + 1) * p.n ≤ p.hp * p.n := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hrn
      refine List.eq_replicate_iff.mpr ⟨by simp [bytesAt], fun b hb => ?_⟩
      simp only [bytesAt, List.mem_map, List.mem_range] at hb
      obtain ⟨i, hi, rfl⟩ := hb
      have := congrArg (·.getD (r * p.n + i) 0) hv.zero
      rw [getD_bytesAt' _ _ (by omega)] at this
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, this]
      simp [show r * p.n + i < p.hp * p.n by omega]
    rw [auth₂ r hr, hz0, hup r (by omega), pick_xmss hr hidx',
      xorB_zero (xmssNode_length hn32 _ _ _ _ _), Nat.zero_add]

/-! ## The whole function -/

/-- `xmssTree`'s code. -/
abbrev xmssCode (p : Params) (T : Thash4Impl p.family p.n) (t4name wn ln : String) : Prog isa :=
  Impl.SlhDsa.Arm.Xmss.xmssTree ⟨p.n, p.len⟩ p.hp t4name wn ln T.code

/-- The tail: the root to `oMsg`, and the caller's registers. -/
theorem end_ok (hs : XSz p) {σ : State} {S sig : BitVec 32} {pk a sk M : List Byte} (hX : XE p σ S sig pk a)
    {w : State} (hw : HPost p σ S sig pk a sk M w) :
    WP isa (.block (Impl.SlhDsa.Arm.lea .r0 .r4 Layout.oN ++
        Impl.SlhDsa.Arm.copyWords .r4 Layout.oMsg .r0 0 (p.n / 4) ++
        Impl.SlhDsa.Arm.restoreRegs 1 Impl.SlhDsa.Arm.Xmss.saved)) w fun t =>
      (∀ r ∈ preserved, t.gpr r = σ.gpr r) ∧ t.sp = σ.sp ∧ Env p t.mem S pk a ∧
      bytesAt t.mem (at' S Layout.oMsg) p.n = xmssNode p sk 0 p.hp pk (treeAdrs a) ∧
      ((σ.gpr .r1).toNat < 2 ^ p.hp →
        bytesAt t.mem (State.addr sig) p.xmssSigLen = xmssSign p M sk (σ.gpr .r1).toNat pk (treeAdrs a)) ∧
      Frame (XC p S sig) σ.mem t.mem := by
  have hz := hs.sz
  have hn32 := hz.n32
  have hn4 := hz.n4
  have hf := hX.fit
  rw [List.append_assoc]
  refine lea_ok (.inl (by decide)) fun w₁ e₁ => ?_
  have r0₁ : w₁.gpr .r0 = S + BitVec.ofNat 32 Layout.oN := by rw [e₁.gpr, hw.r4]
  have r4₁ : w₁.gpr .r4 = S := by rw [e₁.other _ (by decide), hw.r4]
  have hscr : Scr w₁ S := hX.scr (by rw [e₁.wr, hw.wr])
  have hat : at' (w₁.gpr .r0) 0 = at' S Layout.oN := by rw [r0₁, Wots4.at'_reg _ (by rw [oN_eq]; omega), Nat.add_zero]
  refine WP.block_append (WP.mono (copyWords_ok (t := .r4) (sr := .r0) (d₁ := 0) (d₂ := Layout.oMsg) (w := p.n / 4)
    (by decide) (by decide) (by omega) (by rw [oMsg_eq]; omega)
    (by rw [r0₁, Wots4.toNat_reg (by rw [oN_eq]; omega), oN_eq]; omega) (by rw [r4₁, oMsg_eq]; omega)
    (by rw [hat]; exact hscr.inR (by rw [oN_eq]; omega)) (by rw [r4₁]; exact hscr.inW (by rw [oMsg_eq]; omega))
    (by rw [hat, r4₁]; exact dS (by rw [oMsg_eq, oN_eq]; omega) (by rw [oMsg_eq]; omega) (by rw [oN_eq]; omega)))
    fun w₂ c₂ => ?_)
  rw [hat, r4₁, hn4] at c₂
  have r4₂ : w₂.gpr .r4 = S := by rw [c₂.gpr _ (by decide) (by decide), r4₁]
  refine WP.mono (restoreRegsAt_ok (s := w₂) (o := Layout.oSave 1 0) (rs := Impl.SlhDsa.Arm.Xmss.saved)
    (by decide) (by decide) (by rw [r4₂, saved_len, oSave1_eq]; omega)
    (by rw [r4₂]; exact (hX.scr (by rw [c₂.keep.wr, e₁.wr, hw.wr])).inR (by rw [saved_len, oSave1_eq]; omega)))
    fun t rp => ?_
  rw [r4₂] at rp
  have hmt : t.mem = w₂.mem := rp.mem
  have hcopy : ∀ {o l : Nat}, (o + l ≤ Layout.oMsg ∨ Layout.oMsg + p.n ≤ o) → o + l ≤ 65536 →
      ∀ r ∈ [(⟨at' S Layout.oMsg, p.n⟩ : Region)], Region.Disjoint ⟨at' S o, l⟩ r := fun h₁ h₂ r hr => by
    rw [List.mem_singleton.mp hr]; exact dS h₁ h₂ (by rw [oMsg_eq]; omega)
  have fc : Frame [⟨at' S Layout.oMsg, p.n⟩] w.mem w₂.mem := by rw [← e₁.mem]; exact c₂.frame
  refine ⟨fun r hr => ?_, by rw [rp.keep.sp, c₂.keep.sp, e₁.sp, hw.sp], ?_, ?_, fun hi => ?_, ?_⟩
  · have hsv : ∀ i (h : i < 5), t.gpr (Impl.SlhDsa.Arm.Xmss.saved[i]'(by rw [saved_len]; exact h)) =
        σ.gpr (Impl.SlhDsa.Arm.Xmss.saved.getD i .r4) := fun i h => by
      rw [rp.regs i _, ← at'_add, show Layout.oSave 1 0 + 4 * i = Layout.oSave 1 i by simp [oSave1_eq],
        readW_frame fc fun r hr => hcopy (by rw [oSave1_eq, oMsg_eq]; omega) (by rw [oSave1_eq]; omega) r hr]
      exact hw.saved i h
    simp only [preserved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv 0 (by decide)
    · exact hsv 1 (by decide)
    · exact hsv 2 (by decide)
    · exact hsv 3 (by decide)
    all_goals first
      | exact hsv 4 (by decide)
      | (rw [rp.other _ (by decide), c₂.gpr _ (by decide) (by decide), e₁.other _ (by decide)]
         exact hw.kept _ (by decide))
  · rw [hmt]
    exact env_frame hn32 hw.env fc fun h₁ h₂ => hcopy (by rw [oA_eq] at h₁; simp only [Layout.oMid] at h₁; rw [oMsg_eq]; omega)
      (by rw [oN_eq] at h₂; omega)
  · rw [hmt, ← hw.root]
    refine bytesAt_ext fun i hi => ?_
    rw [c₂.bytes i hi, e₁.mem]
  · rw [hmt, bytesAt_frame fc (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact hX.dsig0 (Nat.le_refl _) (by rw [oMsg_eq, oSigTmp_eq]; omega))
      (by have := hX.sig_fit; omega)]
    exact hw.xsig hi
  · rw [hmt]
    exact hw.frame.trans (fc.sub fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact ⟨⟨at' S Layout.oMsg, 64⟩, by simp [changes], Region.sub_prefix (by omega)⟩)

/-- `xmssTree`, from its precondition: its postcondition and the calling convention. -/
theorem xmss_wp (hs : XSz p) (T : Thash4Impl p.family p.n) (t4name wn ln : String) {s : State}
    (hpre : (xmssContract p).pre s) :
    WP isa (xmssCode p T t4name wn ln) s fun s' => abiPreserved s s' ∧ (xmssContract p).post s s' := by
  obtain ⟨hR, ⟨pk, a, hE⟩, hidx⟩ := hpre
  obtain ⟨S, hS⟩ : ∃ S, s.gpr .r0 = S := ⟨_, rfl⟩
  obtain ⟨sig, hsig⟩ : ∃ sig, s.gpr .r2 = sig := ⟨_, rfl⟩
  rw [hS] at hR hE
  rw [hsig] at hR
  have hX : XE p s S sig pk a := ⟨hS, hsig, hR, hE, hidx⟩
  have hsk : SkAt p s.mem S (bytesAt s.mem (at' S Layout.oSkSeed) p.n) := rfl
  unfold xmssCode Impl.SlhDsa.Arm.Xmss.xmssTree
  refine WP.seq (WP.mono (entry_ok hs hX hsk) fun u hu => ?_)
  refine WP.seq (WP.mono (leaves_ok hs T t4name wn hX hu) fun u' hu' => ?_)
  refine WP.seq (WP.mono (heights_ok hs T t4name ln hX hu') fun w hw => ?_)
  refine WP.mono (end_ok hs hX hw) fun t ⟨hcs, hsp, henv, hroot, hxs, hF⟩ => ⟨⟨hcs, hsp⟩, ?_⟩
  intro pk' a' sk' hE' hsk'
  simp only [hS, hsig] at hE' hsk' ⊢
  have e₁ : pk' = pk := by rw [← hE'.seedA 0 (by decide), hE.seedA 0 (by decide)]
  have e₂ : a' = a := by rw [← hE'.adrsA 0 (by decide), hE.adrsA 0 (by decide)]
  have e₃ : sk' = bytesAt s.mem (at' S Layout.oSkSeed) p.n := hsk'.symm
  subst e₁ e₂ e₃
  exact ⟨henv, hroot, hxs, hF⟩

/-- The first part of `Verified`. -/
theorem xmss_correct (hs : XSz p) (T : Thash4Impl p.family p.n) (t4name wn ln : String) :
    ∀ s, (xmssContract p).pre s → ∃ t s',
      Exec isa (xmssCode p T t4name wn ln) s t s' ∧ abiPreserved s s' ∧ (xmssContract p).post s s' :=
  fun s h => by
    obtain ⟨t, s', e, abi, post⟩ := xmss_wp hs T t4name wn ln h
    exact ⟨t, s', e, abi, post⟩

end VG.Proof.SlhDsa.Arm.Xmss
