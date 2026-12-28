module

public import VerifiedGarbage.Proof.SlhDsa.X86.ForsSMain
public import VerifiedGarbage.Proof.SlhDsa.X86.TabWitness
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.SlhDsa.ForsSpec

-- separate module: the internal function's proof, which its callers use through `Instances`.

/-!
# SLH-DSA on x86 (32-bit): `forsSign` meets `forsContract`

The leaf (`fors_piece`), its postcondition as `forsContract`'s
(`post_of`), and `Verified` (`forsSign_verified`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.ForsS

open VG VG.X86 VG.X86.Wp
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Proof.MlKem.X86 (Piece E0 P0 frameR LeafEnd LeafPost)

/-- The leaf's frame, apart from the stack below it. -/
theorem below_below {E : BitVec 32} {a : Nat} (h : 16 + a ≤ E.toNat) :
    (below E 16).Disjoint (below (E - BitVec.ofNat 32 16) a) := by
  have h1 : 16 ≤ E.toNat := by omega_using [h]
  simp only [below]
  rw [Taint.sub_setWidth (show a ≤ (E - BitVec.ofNat 32 16).toNat by rw [sub_toNat h1]; omega_using [h]),
    Taint.sub_setWidth h1]
  exact Offset.base_disjoint_below _ (by have := E.isLt; omega_using [h, this])

/-- The return address, apart from the stack below it. -/
theorem ret_below' {E : BitVec 32} {n : Nat} (h : n ≤ E.toNat) :
    (⟨E.setWidth 64, 4⟩ : Region).Disjoint (below E n) := by
  simp only [below]
  rw [Taint.sub_setWidth h]
  exact Offset.base_disjoint_below _ (by have := E.isLt; omega_using [h, this])

section
variable {p : Params} {stack : Nat}

theorem FP_of {s₀ : State} (h : (forsContract p stack).pre s₀) : FP p stack s₀ := by
  obtain ⟨R, pk, a16, hE⟩ := h
  obtain rfl : pk = pkS p s₀ := (hE.seedA 0 (by decide)).symm
  obtain rfl : a16 = a16S p s₀ := (hE.adrsA 0 (by decide)).symm
  exact ⟨R, hE⟩

variable (hp : PF p) (hst : 36 ≤ stack)
include hp hst

/-- The body's parts are apart from the leaf's frame and return address. -/
theorem WF_apart {s₀ : State} (h₀ : FP p stack s₀) :
    ∀ r ∈ WF p stack s₀, (frameR s₀).Disjoint r ∧ (retR s₀).Disjoint r := by
  have hsp : stack ≤ (E0 s₀).toNat := h₀.R.sp
  have hE := h₀.E16 hst
  have fS : Region.Sub (frameR s₀) (below (E0 s₀) stack) := below_sub (by omega_using [hst]) hsp
  have ok := gW_ok hp hst h₀
  have sp' := h₀.R.sp'
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  have hox := ok x hx
  cases x with
  | s o l =>
    simp only [Pt.Ok] at hox
    have sub : Region.Sub ((Pt.s o l).reg (lay p stack s₀)) (scrR s₀) :=
      Offset.sub_base _ (by simp only [scratchLen]; rw [oSigTmp_eq] at hox; omega_using [hox])
    exact ⟨(h₀.R.stk_scr.sub_left fS).sub_right sub, h₀.R.ret_scr.sub_right sub⟩
  | g o l =>
    simp only [Pt.Ok, lay] at hox
    have sub : Region.Sub ((Pt.g o l).reg (lay p stack s₀)) ⟨Ga s₀, p.forsSigLen⟩ := Offset.sub_base _ hox
    exact ⟨(h₀.R.stk_out.sub_left fS).sub_right sub, h₀.R.ret_out.sub_right sub⟩
  | k q =>
    simp only [gW, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
      or_false] at hx
    rcases hx with ((h | h | h | h) | ⟨_, _, h | h⟩) | h | h | h | h | h | h | h | h <;> try (cases h; done)
    cases h
    refine ⟨below_below (by omega_using [hsp, hst]), ?_⟩
    exact (ret_below' (E := E0 s₀) (n := stack) hsp).sub_right
      (below_inner (sp := E0 s₀) (k := 16) (by omega_using [hst]) hsp)

include hp hst in
/-- The leaf. -/
theorem fors_piece {stk4 stkL : Nat} {nm lv : String} {t4 : Prog isa} (hps : PSet p) (h4 : 36 + stk4 ≤ stack)
    (hL : 36 + stkL ≤ stack)
    (hv : Verified X86.target t4 (thash4Contract (famOf p) p.n stk4)) (hsp : NoSp t4) (hsu : stackUse t4 ≤ stk4)
    (hvL : Verified X86.target (Impl.SlhDsa.X86.Tree.levels (LL p) nm t4) (levelsContract p stkL))
    (hspL : NoSp (Impl.SlhDsa.X86.Tree.levels (LL p) nm t4))
    (hsuL : stackUse (Impl.SlhDsa.X86.Tree.levels (LL p) nm t4) ≤ stkL) (hfp : noFp t4 = true)
    (hfpL : noFp (Impl.SlhDsa.X86.Tree.levels (LL p) nm t4) = true) :
    Piece (FP p stack) (PubF p stack) (fun s₀ s => s = s₀) (fun s₀ s' => LeafPost (PKE p stack s₀) s₀ s')
      (Impl.SlhDsa.X86.Fors.forsSign (LL p) p.a p.k nm lv t4) := by
  have hb := body_piece (lv := lv) hps h4 hL hv hsp hsu hvL hspL hsuL
  have hnb := fors_body_nosp (lv := lv) hps hsp hspL
  exact (Piece.leaf (WF p stack) hnb (fors_body_fp (lv := lv) hps hfp hfpL)
    (fun s₀ h₀ => ⟨h₀.E16 hst, by have := h₀.R.sp'; show (s₀.gpr .esp).toNat + 4 ≤ 2 ^ 32; omega_using [this]⟩)
    (fun s₀ h₀ => WF_apart hp hst h₀)
    (fun s₀ s₀' _ _ hpub => by obtain ⟨-, e₂, -⟩ := hpub; exact e₂)
    (hb.mono (fun _ _ _ h => h) fun _ _ _ h => h)).mono (fun _ _ _ h => h) fun _ _ _ h => by
      simpa [LeafPost] using h

end

/-! ## The postcondition -/

section
variable {p : Params} {stack : Nat} (hp : PF p) (hst : 36 ≤ stack)
include hp hst

omit hp in
/-- `gW`'s parts, among the contract's changes, the signature and the stack. -/
theorem gW_changes {s₀ : State} (h₀ : FP p stack s₀) :
    ∀ x ∈ gW p stack s₀, ∃ r ∈ changes p (scrA s₀) ++ [⟨(arg s₀ 0).setWidth 64, p.forsSigLen⟩, below (s₀.gpr .esp) stack],
      Region.Sub (x.reg (lay p stack s₀)) r := by
  have hsp : stack ≤ (E0 s₀).toNat := h₀.R.sp
  have z : ∀ (A : Addr) (l : Nat), Region.Sub ⟨A + BitVec.ofNat 64 0, l⟩ ⟨A, l⟩ := fun A l => by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact fun _ h => h
  intro x hx
  simp only [gW, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hx
  rcases hx with ((rfl | rfl | rfl | rfl) | ⟨k', hk', rfl | rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨scrA s₀, 1600⟩, by simp [changes], z _ _⟩
  · exact ⟨⟨at' (scrA s₀) 2368, 32⟩, by simp [changes], fun _ h => h⟩
  · exact ⟨⟨at' (scrA s₀) Layout.oVars, 384⟩, by simp [changes], fun _ h => h⟩
  · exact ⟨⟨at' (scrA s₀) (Layout.oFrame 4), 256⟩, by simp [changes], fun _ h => h⟩
  · exact ⟨⟨at' (scrA s₀) (Layout.laneA k' + p.n + 16), Layout.strideA - p.n - 16⟩,
      by simp only [changes, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons]; exact
        .inl (.inl (.inr ⟨k', hk', .inl rfl⟩)), fun _ h => h⟩
  · exact ⟨⟨at' (scrA s₀) (Layout.laneB k' + p.n + 16), Layout.strideB - p.n - 16⟩,
      by simp only [changes, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons]; exact
        .inl (.inl (.inr ⟨k', hk', .inr (.inl rfl)⟩)), fun _ h => h⟩
  · exact ⟨⟨at' (scrA s₀) Layout.oDigits, 128⟩, by simp [changes], fun _ h => h⟩
  · exact ⟨⟨at' (scrA s₀) Layout.oN, 32 * Layout.nodeSlots⟩, by simp [changes], fun _ h => h⟩
  · exact ⟨⟨at' (scrA s₀) Layout.oRoots, 1024⟩, by simp [changes], fun _ h => h⟩
  · exact ⟨⟨at' (scrA s₀) Layout.oMsg, 64⟩, by simp [changes], fun _ h => h⟩
  · exact ⟨⟨at' (scrA s₀) Layout.oFidx, 320⟩, by simp [changes], fun _ h => h⟩
  · exact ⟨⟨at' (scrA s₀) Layout.oKeccak, 512⟩, by simp [changes], fun _ h => h⟩
  · exact ⟨⟨(arg s₀ 0).setWidth 64, p.forsSigLen⟩, by simp, z _ _⟩
  · exact ⟨below (s₀.gpr .esp) stack, by simp, below_inner (sp := E0 s₀) (k := 16) (by omega_using [hst]) hsp⟩

/-- The leaf's postcondition gives `forsContract`'s. -/
theorem post_of {s₀ s' : State} (h₀ : FP p stack s₀) (hq : LeafPost (PKE p stack s₀) s₀ s') :
    abiPreserved s₀ s' ∧ (forsContract p stack).post s₀ s' := by
  obtain ⟨habi, -, -, s, hd, hm, -⟩ := hq
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have hsp : stack ≤ (E0 s₀).toNat := h₀.R.sp
  have hE := h₀.E16 hst
  have fS : Region.Sub (frameR s₀) (below (E0 s₀) stack) := below_sub (by omega_using [hst]) hsp
  have dS : ∀ r ∈ [frameR s₀], Region.Disjoint ⟨Sa s₀, 65536⟩ r := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact (h₀.R.stk_scr.sub_left fS).symm
  have dG : ∀ r ∈ [frameR s₀], Region.Disjoint ⟨Ga s₀, p.forsSigLen⟩ r := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact (h₀.R.stk_out.sub_left fS).symm
  refine ⟨habi, fun pk a16 sk hEn hS => ?_⟩
  obtain rfl : pk = pkS p s₀ := (hEn.seedA 0 (by decide)).symm
  obtain rfl : a16 = a16S p s₀ := (hEn.adrsA 0 (by decide)).symm
  obtain rfl : sk = skS p s₀ := hS.symm
  have hkp : KP s₀ < 2 ^ 32 := (arg s₀ 1).isLt
  have gfit : (Ga s₀).toNat + p.forsSigLen ≤ 2 ^ 64 := by
    have := h₀.R.out_fit; have := (Gb s₀).isLt
    simp only [Proof.MlKem.X86.toNat_setWidth64] at *; omega_using [this]
  refine ⟨env_frame (hd.gf.env hp hst h₀) hm dS hn32, ?_, ?_, ?_⟩
  · -- the signature
    rw [Proof.MlKem.bytesAt_frame hm (fun r hr => (dG r hr).sub_left fun _ h => h) (by omega_using [gfit]),
      sigLen_eq, bytesAt_flat, forsSign_eq]
    exact Proof.SlhDsa.flatMap_range_congr fun t ht => hd.trees t ht
  · -- the public key
    rw [Proof.MlKem.bytesAt_frame hm (fun r hr => (dS r hr).sub_left
        (Offset.sub_base _ (by rw [oMsg_eq]; omega_using [hn32]))) (by omega_using [hn32]), hd.msg,
      Proof.SlhDsa.forsPkFromSig_forsSign hn32 (by have := hp.k2a; omega_using [this]) _ _ _
        (X86_64.Fors.forsAdrs_length a16_length _),
      X86_64.Fors.roots_adrs a16_length _ hkp]
    rfl
  · -- the frame
    have hP := pushed_frame (rs := Impl.MlKem.X86.saveRegs) (s := s₀) (by decide)
      (by rw [Proof.MlKem.X86.saveRegs_len]; exact hE)
    rw [Proof.MlKem.X86.saveRegs_len] at hP
    have mT : below (s₀.gpr .esp) stack ∈ changes p (scrA s₀) ++
        [⟨(arg s₀ 0).setWidth 64, p.forsSigLen⟩, below (s₀.gpr .esp) stack] := by simp
    refine (hP.sub fun r hr => ?_).trans ((hd.gf.sub fun r hr => ?_).trans (hm.sub fun r hr => ?_))
    · simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, mT, fS⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      exact gW_changes hst h₀ x hx
    · simp only [List.mem_singleton] at hr; subst hr; exact ⟨_, mT, fS⟩

end

/-! ## A state satisfying the precondition -/

/-- The witness's memory: zero but for the argument `sig = 0x20000`. -/
def fmem : Mem := fun a => bif Nat.beq a.toNat 0x80000006 then 0x02 else 0

/-- `forsSign(0x20000, 0)` with `scratch` at `0x10000` and `esp` at `2^31`, and the table of `thash4`
over `fmem`. -/
def fsat (p : Params) : State where
  gpr r := match r with
    | .esp => 0x80000000 | .ebx => 0x10000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := withTab (BitVec.ofNat 64 0x10000) fmem
  rd := [⟨0x80000004, 8⟩]
  wr := [⟨0x10000, 65536⟩, ⟨0x20000, p.forsSigLen⟩]

theorem farg0 : (withTab (BitVec.ofNat 64 0x10000) fmem).readW (BitVec.setWidth 64 ((0x80000000 : BitVec 32) + BitVec.ofNat 32 (4 + 4 * 0))) 32 =
    0x20000 := by decide
theorem faddr0 : BitVec.setWidth 64 ((0x80000000 : BitVec 32) + BitVec.ofNat 32 (4 + 4 * 0)) = 0x80000004 := by
  decide

theorem fsat_zero (p : Params) {o l : Nat} (h₀ : 1632 ≤ o) (h : o + l ≤ 65536) :
    bytesAt (fsat p).mem (at' (BitVec.ofNat 64 0x10000) o) l = List.replicate l 0 :=
  (bytesAt_withTab _ fmem (.inr h₀) (by omega_arith)).trans <| Proof.MlKem.bytesAt_eq (by simp) fun i hi => by
    rw [List.getElem_replicate]
    have e : (BitVec.ofNat 64 0x10000 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = 0x10000 + o + i := by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat, BitVec.toNat_ofNat]; omega_arith
    have ne : Nat.beq (0x10000 + o + i) 0x80000006 = false :=
      Bool.eq_false_iff.mpr fun e => by have := Nat.eq_of_beq_eq_true e; omega_arith
    show fmem _ = 0
    simp only [fmem, e, ne, Bool.cond_false]

theorem fsat_pre {p : Params} (hp : PF p) {stack : Nat} (hs : stack ≤ 2 ^ 30) :
    (forsContract p stack).pre (fsat p) := by
  obtain a0 : arg (fsat p) 0 = 0x20000 := farg0
  obtain e0 : argAddr (fsat p) 0 = 0x80000004 := faddr0
  obtain esp : (fsat p).gpr .esp = 0x80000000 := rfl
  obtain ebx : (fsat p).gpr .ebx = 0x10000 := rfl
  have hn32 : p.n ≤ 32 := by rcases hp.n with h | h <;> omega_using [h]
  have hsig : p.forsSigLen ≤ 10560 := by rw [sigLen_eq]; exact hp.sig
  have hS : (BitVec.setWidth 64 (0x10000 : BitVec 32)) = BitVec.ofNat 64 0x10000 := by decide
  have hG : (BitVec.setWidth 64 (0x20000 : BitVec 32)) = BitVec.ofNat 64 0x20000 := by decide
  have hB : ((0x80000000 : BitVec 32) - BitVec.ofNat 32 stack).setWidth 64 = BitVec.ofNat 64 (0x80000000 - stack) := by
    rw [Taint.sub_setWidth (by rw [show (0x80000000 : BitVec 32).toNat = 0x80000000 from rfl]; omega_arith)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      show (BitVec.setWidth 64 (0x80000000 : BitVec 32)).toNat = 0x80000000 from rfl]
    omega_arith
  have dj : ∀ {a b la lb : Nat}, a + la ≤ b → b + lb < 2 ^ 64 →
      Region.Disjoint ⟨BitVec.ofNat 64 a, la⟩ ⟨BitVec.ofNat 64 b, lb⟩ := fun {a b la lb} h₁ h₂ =>
    Offset.disjoint_of_le (by
        show (BitVec.ofNat 64 a).toNat + la ≤ (BitVec.ofNat 64 b).toNat
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega_arith)
      (by show (BitVec.ofNat 64 b).toNat + lb ≤ 2 ^ 64; rw [BitVec.toNat_ofNat]; omega_arith)
  have tn : ∀ a : Nat, a < 2 ^ 64 → (BitVec.ofNat 64 a).toNat = a := fun a h => by rw [BitVec.toNat_ofNat]; omega_arith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
    ?_, ?_, ?_, ?_, fun _ h => absurd h List.not_mem_nil, ?_, ?_, fun _ h => absurd h List.not_mem_nil, ?_⟩,
    ⟨List.replicate p.n 0, List.replicate 16 0, ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩⟩
  all_goals simp only [scrR, scrA, argsR, Proof.SlhDsa.X86.retR, below, a0, e0, esp, ebx, hS, hG, hB, scratchLen]
  · rfl
  · rfl
  · rw [show (2147483648 : BitVec 32).toNat = 2147483648 from rfl]; omega_arith
  · decide
  · decide
  · rw [tn _ (by decide)]; omega_arith
  · exact (dj (a := 0x10000) (b := 0x20000) (by rw [show Layout.oSigTmp = 32160 from rfl]; decide)
      (by omega_arith)).symm
  · exact (dj (a := 0x10000) (b := 0x80000004) (by decide) (by decide)).symm
  · exact (dj (a := 0x20000) (b := 0x80000004) (by omega_arith) (by decide)).symm
  · rw [show BitVec.setWidth 64 (2147483648 : BitVec 32) = BitVec.ofNat 64 2147483648 by decide]
    exact (dj (a := 0x10000) (b := 0x80000000) (by decide) (by decide)).symm
  · rw [show BitVec.setWidth 64 (2147483648 : BitVec 32) = BitVec.ofNat 64 2147483648 by decide]
    exact (dj (a := 0x20000) (b := 0x80000000) (by omega_arith) (by decide)).symm
  · exact (dj (a := 0x10000) (b := 0x80000000 - stack) (by omega_arith) (by omega_arith)).symm
  · exact (dj (a := 0x20000) (b := 0x80000000 - stack) (by omega_arith) (by omega_arith)).symm
  · exact dj (a := 0x80000000 - stack) (b := 0x80000004) (by omega_arith) (by decide)
  · exact withTab_tab hp.fam _ _
  · exact fsat_zero p (o := Layout.laneA k) (l := p.n)
      (by rw [show Layout.laneA k = 3296 + 128 * k from rfl]; omega_arith)
      (by rw [show Layout.laneA k = 3296 + 128 * k from rfl]; omega_arith)
  · exact fsat_zero p (o := Layout.laneB k) (l := p.n)
      (by rw [show Layout.laneB k = 3808 + 2208 * k from rfl]; omega_arith)
      (by rw [show Layout.laneB k = 3808 + 2208 * k from rfl]; omega_arith)
  · exact fsat_zero p (o := Layout.laneA k + p.n) (l := 16)
      (by rw [show Layout.laneA k = 3296 + 128 * k from rfl]; omega_arith)
      (by rw [show Layout.laneA k = 3296 + 128 * k from rfl]; omega_arith)
  · exact fsat_zero p (o := Layout.laneB k + p.n) (l := 16)
      (by rw [show Layout.laneB k = 3808 + 2208 * k from rfl]; omega_arith)
      (by rw [show Layout.laneB k = 3808 + 2208 * k from rfl]; omega_arith)

/-! ## `Verified` -/

theorem PSet.shake {p : Params} (h : p = shake_128s ∨ p = shake_128f ∨ p = shake_256s) : PSet p := by
  rcases h with h | h | h
  exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h))]

section Final
variable {p : Params} {f : Impl.SlhDsa.X86.Shake.Fns} {stk4 stkL stack : Nat}

/-- `forsSign` of SHAKE-128s, SHAKE-128f, SHAKE-256s or SHA2-128s meets `forsContract`
with any stack of `36` bytes more than its callees' (and at most `2^30`),
for any `thash4` verified against `thash4Contract` with the stack `stk4` and
any `levels` verified against `levelsContract` with the stack `stkL`. -/
theorem forsSign_verified (hps : PSet p) (h4 : stk4 + 36 ≤ stack) (hL : stkL + 36 ≤ stack) (hs30 : stack ≤ 2 ^ 30)
    (hv : Verified X86.target f.t4 (thash4Contract (famOf p) p.n stk4)) (hsp : NoSp f.t4)
    (hsu : stackUse f.t4 ≤ stk4)
    (hvL : Verified X86.target (Impl.SlhDsa.X86.Shake.levelsCode p f) (levelsContract p stkL))
    (hspL : NoSp (Impl.SlhDsa.X86.Shake.levelsCode p f)) (hsuL : stackUse (Impl.SlhDsa.X86.Shake.levelsCode p f) ≤ stkL)
    (hfp : noFp f.t4 = true) (hfpL : noFp (Impl.SlhDsa.X86.Shake.levelsCode p f) = true) :
    Verified X86.target (Impl.SlhDsa.X86.Shake.forsCode p f) (forsContract p stack) := by
  have hp := hps.pf
  have hst : 36 ≤ stack := by omega_using [h4]
  exact Piece.verified (((fors_piece (lv := f.levelsName) hp hst hps (by omega_using [h4]) (by omega_using [hL])
    hv hsp hsu hvL hspL hsuL hfp hfpL).pre_mono (fun _ h => FP_of h) fun _ _ _ _ h => h).mono (fun _ _ _ h => h)
    fun s₀ s' h₀ hq => post_of hp hst (FP_of h₀) hq) ⟨fsat p, fsat_pre hp hs30⟩

/-- `forsSign` writes `esp` only by frames and calls. -/
theorem forsSign_nosp (hps : PSet p) (hsp : NoSp f.t4) (hspL : NoSp (Impl.SlhDsa.X86.Shake.levelsCode p f)) :
    NoSp (Impl.SlhDsa.X86.Shake.forsCode p f) :=
  fors_nosp hps hsp hspL

/-- `forsSign` writes `ebp` only if its callees do. -/
theorem forsSign_fp (hps : PSet p) (hsp : noFp f.t4 = true)
    (hspL : noFp (Impl.SlhDsa.X86.Shake.levelsCode p f) = true) : noFp (Impl.SlhDsa.X86.Shake.forsCode p f) = true :=
  fors_fp hps hsp hspL

/-- The stack `forsSign`'s frames and calls use. -/
theorem forsSign_stackUse (hsu : stackUse f.t4 ≤ stk4)
    (hsuL : stackUse (Impl.SlhDsa.X86.Shake.levelsCode p f) ≤ stkL) :
    stackUse (Impl.SlhDsa.X86.Shake.forsCode p f) ≤ max stk4 stkL + 36 :=
  fors_stackUse hsu hsuL

end Final

end VG.Proof.SlhDsa.X86.ForsS
