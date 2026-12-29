module

public import VerifiedGarbage.Proof.Framework.Arm.CodeFp
meta import VerifiedGarbage.Proof.Framework.Arm.CodeFp
public import VerifiedGarbage.Proof.SlhDsa.Arm.XmssMain
public import VerifiedGarbage.Proof.SlhDsa.Arm.XmssTaint
public import VerifiedGarbage.Proof.Framework.Arm.RelCT
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on ARMv7: `xmssTree` is constant time, and `Verified`

As on AArch64 (`Proof/SlhDsa/AArch64/XmssCT.lean`): two runs of `xmssTree`
from states of its precondition that agree on its public data (`scratch`,
`sig` and `sp`; not `idx`, the seeds or the message) leak the same trace
(`xmss_ct`). Each run's state satisfies, at every point of the code, the
invariants its correctness proof uses, at the same group `j` of leaves, so
two runs agree on the registers that address memory; the blocks are
constant time by the taint analysis from those registers (`XmssTaint`); the
calls of `wotsLeaves4` and `levels` by their contracts (`RelCT.call`), whose
public arguments `Call1` and `Call2` give; and the loop's condition, the Z
flag, agrees since each run's count is the same. `idx` reaches `levels`
through memory (variable 4 of frame 3), which its contract does not make
public.

Then `Verified` (`xmss_verified`, for `n` of 16, 24 or 32 bytes and `h′` of
3, 8 or 9: the parameter sets of the ARMv7 code), a call of it
(`xmsscall_ok`), and what the cleanup of its callers needs: it has no frames
(`xmss_noFrames`) and calls nothing indirectly (`xmss_codeOk`), given the
same of `thash4`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Xmss

open VG VG.Arm VG.Arm.Steps VG.Proof.SlhDsa.Arm.Blocks
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Arm.Scrub (CodeOk)

variable {p : Params}

/-! ## The sizes -/

theorem XSz.of (hz : Wots4.Sz p) (hh : Hps p.hp) : XSz p :=
  ⟨hz, by rcases hh with h | h | h <;> omega, by rcases hh with h | h | h <;> omega⟩

/-! ## Two runs -/

/-- Two runs of a loop, each with its invariant (as `VerifyBase.relLoop`). -/
theorem relLoop {body : Prog isa} {c : Cond} {I₁ I₂ : Nat → State → Prop} {Q₁ Q₂ : State → Prop}
    (cont : Nat → Bool) (g : Nat → Nat)
    (hct : ∀ m, RelCT isa (fun a b => I₁ m a ∧ I₂ m b) body fun _ _ => True)
    (h₁ : ∀ m s, I₁ m s → WP isa body s fun s' => isa.eval c s' = some (cont m) ∧
      (cont m = false → Q₁ s') ∧ (cont m = true → g m < m ∧ I₁ (g m) s'))
    (h₂ : ∀ m s, I₂ m s → WP isa body s fun s' => isa.eval c s' = some (cont m) ∧
      (cont m = false → Q₂ s') ∧ (cont m = true → g m < m ∧ I₂ (g m) s'))
    (n : Nat) : RelCT isa (fun a b => I₁ n a ∧ I₂ n b) (.loop body c) fun a b => Q₁ a ∧ Q₂ b :=
  RelCT.loop (fun m a b => I₁ m a ∧ I₂ m b) (fun m => RelCT.mono
    (RelCT.wp (hct m) fun a b h => ⟨h₁ m a h.1, h₂ m b h.2⟩) (fun _ _ h => h)
    fun a b ⟨_, ha, hb⟩ => ⟨by rw [ha.1, hb.1], fun hf => by
      rw [ha.1, Option.some.injEq] at hf; exact ⟨ha.2.1 hf, hb.2.1 hf⟩, fun ht => by
      rw [ha.1, Option.some.injEq] at ht; exact ⟨g m, (ha.2.2 ht).1, (ha.2.2 ht).2, (hb.2.2 ht).2⟩⟩) n

theorem taintC {P : State → State → Prop} {c : Prog isa} (rs : List Reg)
    (hr : ∀ x y, P x y → ∀ r ∈ rs, x.gpr r = y.gpr r) (h : Ck rs c) : RelCT isa P c fun _ _ => True := by
  obtain ⟨_, h⟩ := h
  exact Levels.taintR rs hr h

theorem wots_pub {σ₁ σ₂ u₁ u₂ v₁ v₂ : State} {S sig : BitVec 32} {j : Nat}
    (h₁ : Call1 p σ₁ S sig j u₁ v₁) (h₂ : Call1 p σ₂ S sig j u₂ v₂) (hsp : σ₁.sp = σ₂.sp) {W : List Region} :
    (wots4Contract p).pub (v₁.callEntry.withRegions [] W) (v₂.callEntry.withRegions [] W) := by
  simp only [wots4Contract]
  rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide),
    Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide),
    State.withRegions_sp, State.withRegions_sp, State.callEntry_sp, State.callEntry_sp,
    h₁.r0, h₂.r0, h₁.r1, h₂.r1, h₁.r3, h₂.r3, h₁.sp, h₂.sp, hsp]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A pass of the leaves' loop, in two runs at the same point. -/
theorem body_ct (hs : XSz p) (hh : Hps p.hp) (T : Thash4Impl p.family p.n) (t4name wn : String)
    {σ₁ σ₂ : State} {S sig : BitVec 32} {pk₁ a₁ sk₁ M₁ pk₂ a₂ sk₂ M₂ : List Byte}
    (hX₁ : XE p σ₁ S sig pk₁ a₁) (hX₂ : XE p σ₂ S sig pk₂ a₂) (hsp : σ₁.sp = σ₂.sp) (m : Nat) :
    RelCT isa (fun a b => LI p σ₁ S sig pk₁ a₁ sk₁ M₁ m a ∧ LI p σ₂ S sig pk₂ a₂ sk₂ M₂ m b)
      (leafCode p T t4name wn) fun _ _ => True := by
  have hz := hs.sz
  have h4 := pow_hp hs.hp2
  by_cases hm : 1 ≤ m ∧ m ≤ 2 ^ (p.hp - 2)
  · have key : ∀ {σ : State} {pk a sk M : List Byte} {u : State}, LI p σ S sig pk a sk M m u →
        LInv p σ S sig pk a sk M (2 ^ (p.hp - 2) - m) u := by
      rintro σ pk a sk M u ⟨j, rfl, hj, h⟩; rwa [show 2 ^ (p.hp - 2) - (2 ^ (p.hp - 2) - j) = j by omega]
    have hj : 4 * (2 ^ (p.hp - 2) - m + 1) ≤ 2 ^ p.hp := by omega
    have hv := Wots4.wots4_verified hz T t4name
    unfold leafCode Impl.SlhDsa.Arm.Xmss.leafBody
    refine Levels.relSeq (B₁ := fun v => ∃ u, Call1 p σ₁ S sig _ u v) (B₂ := fun v => ∃ u, Call1 p σ₂ S sig _ u v)
      (taintC [] (fun _ _ _ _ h => absurd h List.not_mem_nil) ck_args)
      (fun x hx => WP.mono (args_ok hs hX₁ hj (key hx)) fun v h => ⟨x, h⟩)
      (fun y hy => WP.mono (args_ok hs hX₂ hj (key hy)) fun v h => ⟨y, h⟩) ?_
    refine Levels.relSeq (B₁ := fun _ => True) (B₂ := fun _ => True)
      (RelCT.call hv.1 hv.2.1 [] (wW p S sig) fun x y ⟨⟨_, hx⟩, ⟨_, hy⟩⟩ =>
          ⟨hx.pre, hy.pre, wots_pub hx hy hsp, hx.c₁, hx.c₂, hy.c₁, hy.c₂⟩)
      (fun x ⟨_, hx⟩ => Wots4.wots4call_ok hz T t4name wn hx.pre hx.c₁ hx.c₂ fun _ _ _ _ _ _ _ => trivial)
      (fun y ⟨_, hy⟩ => Wots4.wots4call_ok hz T t4name wn hy.pre hy.c₁ hy.c₂ fun _ _ _ _ _ _ _ => trivial)
      (taintC [] (fun _ _ _ _ h => absurd h List.not_mem_nil) (ck_next hh))
  · exact RelCT.of_false fun x y ⟨⟨j, hj₁, hj₂, _⟩, _⟩ => hm ⟨by omega, by omega⟩

theorem levels_pub {σ₁ σ₂ v₁ v₂ : State} {S AU : BitVec 32}
    (h₁ : Call2 p σ₁ S AU v₁) (h₂ : Call2 p σ₂ S AU v₂) (hsp : σ₁.sp = σ₂.sp) {W : List Region} :
    (levelsContract p).pub (v₁.callEntry.withRegions [] W) (v₂.callEntry.withRegions [] W) := by
  simp only [levelsContract]
  rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide),
    Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide),
    Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide),
    State.withRegions_sp, State.withRegions_sp, State.callEntry_sp, State.callEntry_sp,
    h₁.r0, h₂.r0, h₁.r1, h₂.r1, h₁.r2, h₂.r2, h₁.r3, h₂.r3, h₁.sp, h₂.sp, hsp]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The heights block, to the call of `levels`. -/
theorem hb2_ok (hs : XSz p) {σ : State} {S sig : BitVec 32} {pk a sk M : List Byte} (hX : XE p σ S sig pk a)
    {u : State} (hI : LInv p σ S sig pk a sk M (2 ^ (p.hp - 2)) u) :
    WP isa (hbCode p) u (Call2 p σ S (sig + BitVec.ofNat 32 (p.len * p.n))) := by
  have hz := hs.sz
  have hn32 := hz.n32
  have hSL := xmssSigLen_eq (p := p)
  have hsf := hX.sig_fit
  have hpn1 : 1 ≤ p.hp * p.n := Nat.mul_pos (by have := hs.hp2; omega) (by have := hz.n16; omega)
  rw [hSL] at hsf
  refine hblock_ok hs hX hI.r4 hI.r6 hI.wr fun v hv => ?_
  generalize hAU' : sig + BitVec.ofNat 32 (p.len * p.n) = AU at hv ⊢
  have hAUa : State.addr AU = State.addr sig + BitVec.ofNat 64 (p.len * p.n) := by
    rw [← hAU']; exact addr_add (by omega)
  have hvenv : Env p v.mem S pk a := env_frame hn32 hI.env hv.frame fun {o l} h₁ h₂ r hr => by
    rw [oA_eq] at h₁; rw [oN_eq] at h₂; simp only [Layout.oMid] at h₁
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hAUa]; exact (hX.dsig (by omega) (by rw [oSigTmp_eq]; omega)).symm
    · exact dS (by rw [oVar3_eq]; omega) (by omega) (by rw [oVar3_eq]; omega)
  exact call2_of hs hX hAU'.symm hv hI.wr hI.sp hI.r5 hvenv

theorem hbCode_eq (hz : Wots4.Sz p) : hbCode p = hbList p.n (2 * p.n + 3) p.hp := by rw [← hz.len]

/-- The heights, in two runs. -/
theorem heights_ct (hs : XSz p) (hh : Hps p.hp) (T : Thash4Impl p.family p.n) (t4name ln : String)
    {σ₁ σ₂ : State} {S sig : BitVec 32} {pk₁ a₁ sk₁ M₁ pk₂ a₂ sk₂ M₂ : List Byte}
    (hX₁ : XE p σ₁ S sig pk₁ a₁) (hX₂ : XE p σ₂ S sig pk₂ a₂) (hsp : σ₁.sp = σ₂.sp) :
    RelCT isa (fun a b => LInv p σ₁ S sig pk₁ a₁ sk₁ M₁ (2 ^ (p.hp - 2)) a ∧
        LInv p σ₂ S sig pk₂ a₂ sk₂ M₂ (2 ^ (p.hp - 2)) b)
      (heightsCode p T t4name ln) fun _ _ => True := by
  have hz := hs.sz
  have hv := Levels.levels_verified hz.nv T hz.fok t4name
  unfold heightsCode Impl.SlhDsa.Arm.Xmss.heights
  refine Levels.relSeq (c₁ := hbCode p) (B₁ := Call2 p σ₁ S _) (B₂ := Call2 p σ₂ S _)
    (by
      rw [hbCode_eq hz]
      refine taintC _ (fun x y ⟨hx, hy⟩ r hr => ?_) (ck_hb hz.nv hh)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hx.r4, hy.r4]
      · rw [hx.r6, hy.r6])
    (fun x hx => hb2_ok hs hX₁ hx) (fun y hy => hb2_ok hs hX₂ hy)
    (RelCT.call hv.1 hv.2.1 [] _ fun x y ⟨hx, hy⟩ =>
      ⟨hx.pre, hy.pre, levels_pub hx hy hsp, hx.c₁, hx.c₂, hy.c₁, hy.c₂⟩)

/-- `xmssTree` is constant time. -/
theorem xmss_ct (hs : XSz p) (hh : Hps p.hp) (T : Thash4Impl p.family p.n) (t4name wn ln : String) :
    ConstantTime isa (xmssContract p).pre (xmssContract p).pub (xmssCode p T t4name wn ln) := by
  have hz := hs.sz
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂
  obtain ⟨hp0, hp2, hp3⟩ := hpub
  obtain ⟨hR₁, ⟨pk₁, a₁, hE₁⟩, hidx₁⟩ := h₁
  obtain ⟨hR₂, ⟨pk₂, a₂, hE₂⟩, hidx₂⟩ := h₂
  obtain ⟨S, eS⟩ : ∃ S, s₁.gpr .r0 = S := ⟨_, rfl⟩
  obtain ⟨sig, eG⟩ : ∃ sig, s₁.gpr .r2 = sig := ⟨_, rfl⟩
  have eS₂ : s₂.gpr .r0 = S := by rw [← hp0, eS]
  have eG₂ : s₂.gpr .r2 = sig := by rw [← hp2, eG]
  rw [eS, eG] at hR₁; rw [eS] at hE₁
  rw [eS₂, eG₂] at hR₂; rw [eS₂] at hE₂
  have hX₁ : XE p s₁ S sig pk₁ a₁ := ⟨eS, eG, hR₁, hE₁, hidx₁⟩
  have hX₂ : XE p s₂ S sig pk₂ a₂ := ⟨eS₂, eG₂, hR₂, hE₂, hidx₂⟩
  have hct : RelCT isa (fun a b => a = s₁ ∧ b = s₂) (xmssCode p T t4name wn ln) fun _ _ => True := by
    unfold xmssCode Impl.SlhDsa.Arm.Xmss.xmssTree
    refine Levels.relSeq (by
        have h := ck_entry hz.nv
        rw [← hz.len] at h
        exact taintC _ (fun x y ⟨hx, hy⟩ r hr => by
          simp only [List.mem_singleton] at hr; subst hr; rw [hx, hy, hp0]) h)
      (fun x hx => by
        rw [hx]; exact WP.mono (entry_ok hs hX₁ rfl) fun u hu => (⟨0, by omega, Nat.one_le_two_pow, hu⟩ :
          LI p s₁ S sig pk₁ a₁ _ _ (2 ^ (p.hp - 2)) u))
      (fun y hy => by
        rw [hy]; exact WP.mono (entry_ok hs hX₂ rfl) fun u hu => (⟨0, by omega, Nat.one_le_two_pow, hu⟩ :
          LI p s₂ S sig pk₂ a₂ _ _ (2 ^ (p.hp - 2)) u)) ?_
    refine Levels.relSeq (RelCT.mono (relLoop (fun m => decide (m ≠ 1)) (fun m => m - 1)
        (body_ct hs hh T t4name wn hX₁ hX₂ hp3)
        (leaves_step hs T t4name wn hX₁) (leaves_step hs T t4name wn hX₂) (2 ^ (p.hp - 2))) (fun _ _ h => h)
          fun _ _ _ => trivial)
      (fun x hx => wpLoop _ _ (leaves_step hs T t4name wn hX₁) _ hx)
      (fun y hy => wpLoop _ _ (leaves_step hs T t4name wn hX₂) _ hy) ?_
    refine Levels.relSeq (heights_ct hs hh T t4name ln hX₁ hX₂ hp3)
      (fun x hx => heights_ok hs T t4name ln hX₁ hx)
      (fun y hy => heights_ok hs T t4name ln hX₂ hy)
      (taintC _ (fun x y ⟨hx, hy⟩ r hr => ?_) (ck_tail hz.nv))
    simp only [List.mem_singleton] at hr; subst hr; rw [hx.r4, hy.r4]
  exact (hct _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

/-! ## A state satisfying the precondition -/

/-- The witness: zeros everywhere; `scratch` at `0x100000`, `sig` at
`0x10000`, `idx` 0. -/
def xsat (p : Params) : State where
  gpr r := match r with
    | .r0 => 0x100000 | .r2 => 0x10000 | _ => 0
  sp := 0x200000
  n := false
  z := false
  c := false
  v := false
  mem := satMem 0x100000 p.n
  rd := []
  wr := [⟨State.addr 0x100000, scratchLen⟩, ⟨State.addr 0x10000, p.xmssSigLen⟩]

theorem xsat_pre (hs : XSz p) : (xmssContract p).pre (xsat p) := by
  have hz := hs.sz
  have hn := hz.n32
  have hl := hz.len
  have hln : p.len * p.n ≤ 2144 := by rw [hl]; rcases hz.nv with e | e | e <;> rw [e] <;> decide
  have hSL : p.xmssSigLen ≤ 2432 := by rw [xmssSigLen_eq]; have := Nat.mul_le_mul hs.hp9 hn; omega
  have hS : (State.addr (0x100000 : BitVec 32)).toNat = 0x100000 := rfl
  have hG : (State.addr (0x10000 : BitVec 32)).toNat = 0x10000 := rfl
  refine ⟨⟨rfl, rfl, by show (0x100000 : BitVec 32).toNat + scratchLen ≤ _; decide,
    by show (State.addr (0x10000 : BitVec 32)).toNat + p.xmssSigLen ≤ _; rw [hG]; omega,
    Offset.disjoint_of_le (by show (State.addr (0x10000 : BitVec 32)).toNat + p.xmssSigLen ≤
        (State.addr (0x100000 : BitVec 32)).toNat; rw [hG, hS]; omega)
      (by show (State.addr (0x100000 : BitVec 32)).toNat + Layout.oSigTmp ≤ _; rw [hS]; decide),
    fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩,
    ⟨List.replicate p.n 0, List.replicate 16 0, satEnv p hn 0x100000⟩,
    by show (0 : BitVec 32).toNat < 2 ^ 31; decide⟩

/-! ## `Verified` -/

/-- `xmssTree` meets `xmssContract`, for every implementation of `thash4`,
for `n` of 16, 24 or 32 bytes (`Wots4.Sz`) and `h′` of 3, 8 or 9. -/
theorem xmss_verified (hz : Wots4.Sz p) (hh : Hps p.hp) (T : Thash4Impl p.family p.n) (t4name wn ln : String) :
    Verified Arm.target (Impl.SlhDsa.Arm.Xmss.xmssTree ⟨p.n, p.len⟩ p.hp t4name wn ln T.code) (xmssContract p) :=
  ⟨xmss_correct (XSz.of hz hh) T t4name wn ln, xmss_ct (XSz.of hz hh) hh T t4name wn ln,
    ⟨xsat p, xsat_pre (XSz.of hz hh)⟩⟩

/-! ## Frames, indirect calls, and calls of `xmssTree` -/

/-- `xmssTree` has no frames, as `thash4`. -/
theorem xmss_noFrames (L : Impl.SlhDsa.Arm.Layout) (hp : Nat) (t4name wn ln : String) {t4 : Prog isa}
    (h : t4.noFrames = true) : (Impl.SlhDsa.Arm.Xmss.xmssTree L hp t4name wn ln t4).noFrames = true := by
  simp only [Impl.SlhDsa.Arm.Xmss.xmssTree, Impl.SlhDsa.Arm.Xmss.leafBody, Impl.SlhDsa.Arm.Xmss.heights,
    Impl.SlhDsa.Arm.Xmss.digits, Impl.Words.Arm.zeroLoop, Code.noFrames, Wots4.wots4_noFrames L t4name h, Levels.levels_noFrames L t4name h, Bool.and_self]

/-- `xmssTree` writes `r11` only if `thash4` does. -/
theorem xmss_fp (L : Impl.SlhDsa.Arm.Layout) (hp : Nat) (t4name wn ln : String) {t4 : Prog isa}
    (h : noFp t4 = true) : noFp (Impl.SlhDsa.Arm.Xmss.xmssTree L hp t4name wn ln t4) = true := by
  have hl := Levels.levels_fp L t4name h
  code_fp

/-- What the cleanup of its callers needs of `xmssTree`: no frame and no
indirect call, given the same of `thash4`. -/
theorem xmss_codeOk (L : Impl.SlhDsa.Arm.Layout) (hp : Nat) (t4name wn ln : String) {t4 : Prog isa}
    (h : CodeOk t4 0) : CodeOk (Impl.SlhDsa.Arm.Xmss.xmssTree L hp t4name wn ln t4) 0 :=
  CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.loop (CodeOk.block _)) (CodeOk.block _))) (CodeOk.block _)))
    (CodeOk.seq (CodeOk.loop (CodeOk.seq (CodeOk.block _)
      (CodeOk.seq (CodeOk.call (Wots4.wots4_codeOk L t4name h)) (CodeOk.block _))))
    (CodeOk.seq (CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.loop (CodeOk.block _))) (CodeOk.block _)))
      (CodeOk.call (Levels.levels_codeOk L t4name h))) (CodeOk.block _)))

/-- A call of `xmssTree`, given its precondition at the call's entry
(narrowed to the regions `rd` and `wr`): it calls `wotsLeaves4` and
`levels`, and has no frames (`WP.callCalls`). -/
theorem xmsscall_ok (hz : Wots4.Sz p) (hh : Hps p.hp) (T : Thash4Impl p.family p.n) (t4name wn ln xn : String)
    {s : State} {rd wr : List Region} (hpre : (xmssContract p).pre (s.callEntry.withRegions rd wr))
    (hc : Covers (rd ++ wr) (s.rd ++ s.wr)) (hw : Covers wr s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → Frame wr s.mem s'.mem →
      (∀ r ∈ preserved, r ≠ .lr → s'.gpr r = s.gpr r) →
      (xmssContract p).post (s.callEntry.withRegions rd wr) (s'.withRegions rd wr) → Q s') :
    WP isa (.call xn (Impl.SlhDsa.Arm.Xmss.xmssTree ⟨p.n, p.len⟩ p.hp t4name wn ln T.code)) s Q :=
  WP.callCalls (xmss_correct (XSz.of hz hh) T t4name wn ln) hpre hc hw
    (fun s' h₁ h₂ h₃ h₄ h₅ _ h₇ => hQ s' h₁ h₂ h₃ h₄ h₅ h₇) (xmss_noFrames _ _ t4name wn ln T.noFrames)

end VG.Proof.SlhDsa.Arm.Xmss
