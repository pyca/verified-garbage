module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Impl.MlDsa.X86_64.Fn
public import VerifiedGarbage.Proof.MlDsa.X86_64.KeyGen.Inst
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Inst
public import VerifiedGarbage.Proof.MlDsa.X86_64.Verify.Prims
public import VerifiedGarbage.Proof.MlDsa.X86_64.PreparedKey.Prepare
public import VerifiedGarbage.Proof.Framework.PublicOut
public import VerifiedGarbage.Proof.MlDsa.X86_64.PkTr
public import VerifiedGarbage.Proof.MlDsa.X86_64.Scrub
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubFillG
public import VerifiedGarbage.Proof.Framework.X86_64.ForwardRegs
public import VerifiedGarbage.Proof.Sha3.X86_64.Scrub
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
import VerifiedGarbage.Proof.Framework.CallErase
import VerifiedGarbage.Proof.MlDsa.X86_64.Lea
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlDsa.KeyGen.Leak
import VerifiedGarbage.Proof.Framework.X86_64.GoFramed
import VerifiedGarbage.Proof.Framework.X86_64.ScrubVclear

/-!
# ML-DSA on x86-64, without secret residue

Each function as emitted (`Impl.MlDsa.X86_64.Fn`), over any implementation
of the polynomial arithmetic (`ArithImpl`), with its whole stack wiped by its
cleanup at the implementation's level. Its code is its code over a backend
whose functions' code is empty (`stub`), with the implementation's where it
calls them (`FillG`, `fill_gen`): the kernel evaluates what the cleanup needs
of the stub once, and the implementation what it needs of its functions where
it is defined (`ArithImpl.sides`).
-/

-- separate module: the kernel's evaluation of the cleanup's side conditions, which a registration file may not hold

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.FnScrub

open VG.X86_64 VG.X86_64.Scrub VG.Impl.Scrub.X86_64
open VG.Proof.MlDsa.X86_64 (ArithImpl)

/-- A backend whose functions' code is empty. -/
abbrev stub : Impl.MlDsa.X86_64.Arith.Backend := .empty

/-- The stack the backend's functions (called) need. -/
def stubStack : String → Nat := fun _ => 32

/-- The backend `B`'s functions, by the names the stub's code calls them by:
each with the name the code over `B` calls it by. -/
def table (B : Impl.MlDsa.X86_64.Arith.Backend) : List (String × String × Prog isa) := [
  ("vg_mldsa_ntt", "vg_mldsa_ntt" ++ B.nsfx, B.ntt),
  ("vg_mldsa_inv_ntt", (if B.montgomery then "vg_mldsa_montgomery_inv_ntt" else "vg_mldsa_inv_ntt") ++ B.nsfx, B.invNtt),
  ("vg_mldsa_sub", "vg_mldsa_sub" ++ B.nsfx, B.sub),
  ("vg_mldsa_high_pack", "vg_mldsa_high_pack" ++ B.nsfx, B.highPack),
  ("vg_mldsa_low_bits", "vg_mldsa_low_bits" ++ B.nsfx, B.lowBits),
  ("vg_mldsa_norm_lt", "vg_mldsa_norm_lt" ++ B.nsfx, B.normLt),
  ("vg_mldsa_hint_t0", "vg_mldsa_hint_t0" ++ B.nsfx, B.hintT0),
  ("vg_mldsa_use_hint_pack", "vg_mldsa_use_hint_pack" ++ B.nsfx, B.useHintPack),
  ("vg_mldsa_rej_ntt_poly8", "vg_mldsa_rej_ntt_poly8" ++ B.sfx, B.rej8),
  ("vg_mldsa_rej_ntt_poly7_absorb", "vg_mldsa_rej_ntt_poly7_absorb" ++ B.sfx, B.rej7),
  ("vg_mldsa_rej_ntt_poly3_absorb", "vg_mldsa_rej_ntt_poly3_absorb" ++ B.sfx, B.rej3),
  ("vg_mldsa_expand_mask_poly4", "vg_mldsa_expand_mask_poly4" ++ B.sfx, B.expandMask4),
  ("vg_mldsa_bounded_streams", "vg_mldsa_bounded_streams" ++ B.sfx, B.streams),
  ("vg_mldsa_bit_unpack", "vg_mldsa_bit_unpack" ++ B.nsfx, B.bitUnpack),
  ("vg_mldsa_unpack_t1", "vg_mldsa_unpack_t1" ++ B.nsfx, B.unpackT1),
  ("vg_mldsa_row_pack", "vg_mldsa_row_pack" ++ B.asfx, B.rowPack),
  ("vg_mldsa_bit_pack", "vg_mldsa_bit_pack" ++ B.asfx, B.bitPack),
  ("vg_mldsa_rej_bounded_poly", "vg_mldsa_rej_bounded_poly" ++ B.bsfx, B.rejBounded),
  (Impl.MlDsa.X86_64.Sign.dotName 4, Impl.MlDsa.X86_64.Sign.dotName 4 ++ B.nsfx, B.dot4),
  (Impl.MlDsa.X86_64.Sign.dotName 5, Impl.MlDsa.X86_64.Sign.dotName 5 ++ B.nsfx, B.dot5),
  (Impl.MlDsa.X86_64.Sign.dotName 7, Impl.MlDsa.X86_64.Sign.dotName 7 ++ B.nsfx, B.dot7),
  (Impl.MlDsa.X86_64.Verify.dotName 6, Impl.MlDsa.X86_64.Verify.dotName 6 ++ B.nsfx, B.dot6),
  (Impl.MlDsa.X86_64.Verify.dotName 8, Impl.MlDsa.X86_64.Verify.dotName 8 ++ B.nsfx, B.dot8)]

/-- The backend `B`'s functions, by the names the stub's code calls them by (`table`). -/
def sigma (B : Impl.MlDsa.X86_64.Arith.Backend) (f : String) : Option (String × Prog isa) := (table B).lookup f

theorem mem_of_lookup {f : String} {p : String × Prog isa} :
    ∀ {l : List (String × String × Prog isa)}, l.lookup f = some p → p ∈ l.map Prod.snd
  | [], h => by simp at h
  | (a, b) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · exact List.mem_cons.mpr (.inl (Option.some.inj h).symm)
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem table_side (v : ArithImpl) :
    ∀ f g d, (g, d) ∈ (table v.code).map Prod.snd → calleeSide (.call g d) v.level.level (stubStack f) = true := by
  intro f g d hm
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, _, h18, h19, h20, h21, h22, h23⟩ := v.sides
  simp only [table, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact FillG.calleeSide_call _ (by assumption)

theorem sigma_side (v : ArithImpl) :
    ∀ f g d, sigma v.code f = some (g, d) → calleeSide (.call g d) v.level.level (stubStack f) = true :=
  fun f g d h => table_side v f g d (mem_of_lookup h)

theorem sse_le (v : VecLevel) : VecLevel.sse.level ≤ v.level := by cases v <;> decide

/-! ### The sponge's functions, with any permutation -/

section
open Proof.Sha3.X86_64 (hole)
open Proof.Sha3.X86_64.Scrub (Variant)
open Impl.Sha3.X86_64.Stream (Callee absorbWith padWith squeezeWith)

theorem absorb_stub : stubCallee (absorbWith hole) VecLevel.sse.level (fun _ => 0) 24 = true := by lit_decide
theorem pad_stub : stubCallee (padWith hole) VecLevel.sse.level (fun _ => 0) 24 = true := by lit_decide
theorem squeeze_stub : stubCallee (squeezeWith hole) VecLevel.sse.level (fun _ => 0) 24 = true := by lit_decide

/-- What the cleanup of a caller needs of the sponge's functions with `V`'s
permutation, at its level, from what `V` proves of its own code. -/
theorem keccak_sides (V : Variant) :
    calleeSide (absorbWith V.callee) V.callee.vec.level 24 = true ∧
      calleeSide (padWith V.callee) V.callee.vec.level 24 = true ∧
        calleeSide (squeezeWith V.callee) V.callee.vec.level 24 = true := by
  have := V.side
  have := V.blocksSide
  exact ⟨calleeSide_of_fill (by fill_calls) (sse_le _) absorb_stub,
    calleeSide_of_fill (by fill_calls) (sse_le _) pad_stub,
    calleeSide_of_fill (by fill_calls) (sse_le _) squeeze_stub⟩

theorem ball_stub : stubCallee (Impl.MlDsa.X86_64.Sample.sampleInBall hole) VecLevel.sse.level (fun _ => 0) 24 = true := by
  lit_decide

/-- The same of `vg_mldsa_sample_in_ball` over it. -/
theorem ball_side (V : Variant) :
    calleeSide (Impl.MlDsa.X86_64.Sample.sampleInBall V.callee) V.callee.vec.level 24 = true := by
  have := V.side
  have := V.blocksSide
  exact calleeSide_of_fill (by fill_calls) (sse_le _) ball_stub

theorem ballOfState_stub : stubCallee (Impl.MlDsa.X86_64.Sample.ballOfState hole) VecLevel.sse.level (fun _ => 0) 24 = true := by
  lit_decide

/-- The same of `vg_mldsa_ball_of_state` over it. -/
theorem ballOfState_side (V : Variant) :
    calleeSide (Impl.MlDsa.X86_64.Sample.ballOfState V.callee) V.callee.vec.level 24 = true := by
  have := V.side
  have := V.blocksSide
  exact calleeSide_of_fill (by fill_calls) (sse_le _) ballOfState_stub

/-- The level of the verification over `v` and `V`'s permutation. -/
abbrev vlevel (v : ArithImpl) (V : Variant) : VecLevel := v.level.join V.callee.vec

/-- The verification's primitives with the backend `stub` and the sponge's
functions empty. -/
def vstub : Impl.MlDsa.X86_64.Verify.Prims :=
  { Proof.MlDsa.X86_64.Verify.primsWith stub with absorb := .block [], pad := .block [], squeeze := .block [], ball := .block [] }

/-- `table B` with the sponge's functions and `SampleInBall` over `K`. -/
def tableK (B : Impl.MlDsa.X86_64.Arith.Backend) (K : Callee) : List (String × String × Prog isa) :=
  table B ++ [
    ("vg_keccak_absorb_scratch", "vg_keccak_absorb_scratch" ++ K.suffix, absorbWith K),
    ("vg_keccak_pad_scratch", "vg_keccak_pad_scratch" ++ K.suffix, padWith K),
    ("vg_keccak_squeeze_scratch", "vg_keccak_squeeze_scratch" ++ K.suffix, squeezeWith K),
    ("vg_mldsa_sample_in_ball", "vg_mldsa_sample_in_ball" ++ K.suffix, Impl.MlDsa.X86_64.Sample.sampleInBall K)]

def sigmaK (B : Impl.MlDsa.X86_64.Arith.Backend) (K : Callee) (f : String) : Option (String × Prog isa) :=
  (tableK B K).lookup f

theorem sigmaK_side (v : ArithImpl) (V : Variant) :
    ∀ f g d, sigmaK v.code V.callee f = some (g, d) → calleeSide (.call g d) (vlevel v V).level (stubStack f) = true := by
  intro f g d h
  have hm := mem_of_lookup h
  simp only [tableK, List.map_append, List.mem_append] at hm
  rcases hm with hm | hm
  · exact calleeSide_mono (level_join_left _ _) (Nat.le_refl _) (table_side v f g d hm)
  · obtain ⟨ha, hp, hs⟩ := keccak_sides V
    have hb := ball_side V
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact calleeSide_call (calleeSide_mono (level_join_right _ _) (Nat.le_refl _) (by with_reducible assumption)) _

open VG.Impl.ForwardCall.X86_64 (leaCall) in
/-- What the cleanup needs of a call of `leaCall g d` is what it needs of one of `d`. -/
theorem calleeSide_leaCall (g : String) (d : Prog isa) (k n : Nat) :
    calleeSide (.call g (leaCall g d)) k n = calleeSide (.call g d) k n := by
  rw [calleeSide_eq, calleeSide_eq]
  simp [Code.x86_64Depth, lvAll, Code.allInstrs, UpperLock.inames, leaCall, lvOk, lvOkK_eq, Instr.vecLevelR,
    Instr.vecLevel, loadsMxcsr]
  rfl

/-- `sigmaK`, with each function reached with its address in `r11`, as the
calls through the slots reach it (`Slotted.slotR`). -/
def sigmaKR (B : Impl.MlDsa.X86_64.Arith.Backend) (K : Callee) (f : String) : Option (String × Prog isa) :=
  (sigmaK B K f).map fun gd => (gd.1, VG.Impl.ForwardCall.X86_64.leaCall gd.1 gd.2)

theorem sigmaKR_side (v : ArithImpl) (V : Variant) :
    ∀ f g d, sigmaKR v.code V.callee f = some (g, d) → calleeSide (.call g d) (vlevel v V).level (stubStack f) = true := by
  intro f g d h
  simp only [sigmaKR, Option.map_eq_some_iff] at h
  obtain ⟨⟨g', d'⟩, h', he⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  rw [calleeSide_leaCall]
  exact sigmaK_side v V f _ _ h'
end

/-! ### Key generation, through slots -/

section
open VG.Impl.MlDsa.X86_64.KeyGen (Prims slots viaR slotNames shared entry primsWith frame plan counts
  rejSlot rejName)
open VG.Impl.ForwardCall.X86_64 (leaCall)

theorem slotted_seqR {sl : List (Nat × String)} {f g : Nat → Prog isa} (h : ∀ i, Slotted sl 0 (f i) (g i)) :
    ∀ n a, Slotted sl 0 (Impl.MlKem.X86_64.seqR f a n) (Impl.MlKem.X86_64.seqR g a n)
  | 0, _ => .refl _
  | n + 1, a => .seq (h a) (slotted_seqR h n (a + 1))

/-- The sponge's functions, called through their slots. -/
theorem keccak_slotted (P : Prims) (p : Spec.MlDsa.Params) :
    (∀ c, Slotted (slotOffs 0 (slotNames P p)) 0 (viaR 8 ("vg_keccak_absorb_scratch" ++ P.ksfx) c)
      (slots 8 ("vg_keccak_absorb_scratch" ++ P.ksfx) c)) ∧
    (∀ c, Slotted (slotOffs 0 (slotNames P p)) 0 (viaR 9 ("vg_keccak_pad_scratch" ++ P.ksfx) c)
      (slots 9 ("vg_keccak_pad_scratch" ++ P.ksfx) c)) ∧
    ∀ c, Slotted (slotOffs 0 (slotNames P p)) 0 (viaR 10 ("vg_keccak_squeeze_scratch" ++ P.ksfx) c)
      (slots 10 ("vg_keccak_squeeze_scratch" ++ P.ksfx) c) :=
  ⟨fun _ => .slotR _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))),
    fun _ => .slotR _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))),
    fun _ => .slotR _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.head _)))))))))))⟩

theorem absAllC_slotted (P : Prims) (p : Spec.MlDsa.Params) (rate : Nat) (ps : List (Impl.MlKem.X86_64.Ptr × Nat)) :
    ∀ pos : Nat, Slotted (slotOffs 0 (slotNames P p)) 0
      (Impl.MlDsa.X86_64.KeyGen.absAllC P viaR rate ps pos) (Impl.MlDsa.X86_64.KeyGen.absAllC P slots rate ps pos) := by
  induction ps with
  | nil => intro _; exact .refl _
  | cons q ps ih =>
    intro pos
    unfold Impl.MlDsa.X86_64.KeyGen.absAllC Impl.MlDsa.X86_64.KeyGen.kabsC
    exact .seq (.seq (.refl _) ((keccak_slotted P p).1 _)) (ih _)

theorem hashC_slotted (P : Prims) (p : Spec.MlDsa.Params) (ps : List (Impl.MlKem.X86_64.Ptr × Nat))
    (rate suffix : Nat) (out : Impl.MlKem.X86_64.Ptr) (len : Nat) :
    Slotted (slotOffs 0 (slotNames P p)) 0 (Impl.MlDsa.X86_64.KeyGen.hashC P viaR ps rate suffix out len)
      (Impl.MlDsa.X86_64.KeyGen.hashC P slots ps rate suffix out len) := by
  obtain ⟨_, h₉, h₁₀⟩ := keccak_slotted P p
  unfold Impl.MlDsa.X86_64.KeyGen.hashC Impl.MlDsa.X86_64.KeyGen.kpadC Impl.MlDsa.X86_64.KeyGen.ksqzC
  exact .seq (.refl _) (.seq (absAllC_slotted P p _ _ _) (.seq (.seq (.refl _) (h₉ _)) (.seq (.refl _) (h₁₀ _))))

/-- The samplers a schedule calls, in the order of their slots. -/
theorem counts_cases (p : Spec.MlDsa.Params) : counts p = [] ∨ counts p = [.eight] ∨ counts p = [.eight, .four] := by
  unfold counts plan
  split
  · exact .inl (by decide)
  · split
    · exact .inr (.inl (by decide))
    · exact .inr (.inr (by decide))

theorem mem_counts (p : Spec.MlDsa.Params) : ∀ b ∈ plan p, ∀ N m, b.kind = .absorb N m → N ∈ counts p := fun b h N m hb => by
  unfold counts
  rw [List.mem_filter, List.any_eq_true]
  exact ⟨by cases N <;> decide, b, h, by rw [hb]; exact decide_eq_true rfl⟩

/-- The slot of a sampler that also absorbs is there if a batch calls it. -/
theorem rejh_slotted (P : Prims) (p : Spec.MlDsa.Params) {N : Impl.MlDsa.X86_64.Sample.Rej8.Count} (h : N ∈ counts p) (c : Prog isa) :
    Slotted (slotOffs 0 (slotNames P p)) 0 (viaR (rejSlot N) (rejName N ++ P.sfx) c)
      (slots (rejSlot N) (rejName N ++ P.sfx) c) := by
  unfold slotNames
  rcases counts_cases p with e | e | e <;> rw [e] at h ⊢
  · exact nomatch h
  · cases h with
    | head => exact .slotR _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    | tail _ h => exact nomatch h
  · cases h with
    | head => exact .slotR _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))
    | tail _ h => cases h with
      | head => exact .slotR _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))
      | tail _ h => exact nomatch h

theorem keyGen_slotted (P : Prims) (p : Spec.MlDsa.Params) :
    Slotted (slotOffs 0 (slotNames P p)) 0 (Impl.MlDsa.X86_64.KeyGen.keyGen P p viaR) (shared P p) := by
  have h₀ : ∀ c, Slotted (slotOffs 0 (slotNames P p)) 0 (viaR 0 ("vg_mldsa_ntt" ++ P.nsfx) c)
      (slots 0 ("vg_mldsa_ntt" ++ P.nsfx) c) := fun c => .slotR _ (.head _)
  have h₁ : ∀ c, Slotted (slotOffs 0 (slotNames P p)) 0 (viaR 1 (Impl.MlDsa.X86_64.Sign.dotName p.ℓ ++ P.nsfx) c)
      (slots 1 (Impl.MlDsa.X86_64.Sign.dotName p.ℓ ++ P.nsfx) c) := fun c => .slotR _ (.tail _ (.head _))
  have h₂ : ∀ c, Slotted (slotOffs 0 (slotNames P p)) 0 (viaR 2 ("vg_mldsa_row_pack" ++ P.asfx) c)
      (slots 2 ("vg_mldsa_row_pack" ++ P.asfx) c) := fun c => .slotR _ (.tail _ (.tail _ (.head _)))
  have h₃ : ∀ c, Slotted (slotOffs 0 (slotNames P p)) 0 (viaR 3 ("vg_mldsa_rej_ntt_poly8" ++ P.sfx) c)
      (slots 3 ("vg_mldsa_rej_ntt_poly8" ++ P.sfx) c) := fun c => .slotR _ (.tail _ (.tail _ (.tail _ (.head _))))
  have h₄ : ∀ c, Slotted (slotOffs 0 (slotNames P p)) 0 (viaR 4 ("vg_mldsa_bounded_streams" ++ P.sfx) c)
      (slots 4 ("vg_mldsa_bounded_streams" ++ P.sfx) c) :=
    fun c => .slotR _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have h₅ : ∀ c, Slotted (slotOffs 0 (slotNames P p)) 0 (viaR 5 P.invNttName c) (slots 5 P.invNttName c) :=
    fun c => .slotR _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have h₆ : ∀ c, Slotted (slotOffs 0 (slotNames P p)) 0 (viaR 6 ("vg_mldsa_bit_pack" ++ P.asfx) c)
      (slots 6 ("vg_mldsa_bit_pack" ++ P.asfx) c) :=
    fun c => .slotR _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  have h₇ : ∀ c, Slotted (slotOffs 0 (slotNames P p)) 0 (viaR 7 ("vg_mldsa_rej_bounded_poly" ++ P.bsfx) c)
      (slots 7 ("vg_mldsa_rej_bounded_poly" ++ P.bsfx) c) :=
    fun c => .slotR _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  have h : ∀ r e, Slotted (slotOffs 0 (slotNames P p)) 0 (Impl.MlDsa.X86_64.KeyGen.expA8 P p r e viaR)
      (Impl.MlDsa.X86_64.KeyGen.expA8 P p r e slots) := fun r e =>
    .seq (.refl _) (.seq (.seq (.refl _) (h₃ _)) (.refl _))
  have row : ∀ r i, Slotted (slotOffs 0 (slotNames P p)) 0 (Impl.MlDsa.X86_64.KeyGen.row P p r i viaR)
      (Impl.MlDsa.X86_64.KeyGen.row P p r i slots) := fun _ _ =>
    .seq (.seq (.refl _) (h₁ _)) (.seq (.seq (.refl _) (h₅ _)) (.seq (.refl _) (h₂ _)))
  have tr : ∀ d, Slotted (slotOffs 0 (slotNames P p)) 0 (Impl.MlDsa.X86_64.KeyGen.trHash P p d viaR)
      (Impl.MlDsa.X86_64.KeyGen.trHash P p d slots) := fun d => by
    obtain ⟨h₈, h₉, h₁₀⟩ := keccak_slotted P p
    exact .seq (absAllC_slotted P p _ _ _) (.seq (.seq (.refl _) (h₉ _)) (.seq (.refl _) (h₁₀ _)))
  have batches : ∀ l e r d, (∀ b ∈ l, ∀ N m, b.kind = .absorb N m → N ∈ counts p) →
      Slotted (slotOffs 0 (slotNames P p)) 0 (Impl.MlDsa.X86_64.KeyGen.batches P p viaR l e r d)
        (Impl.MlDsa.X86_64.KeyGen.batches P p slots l e r d) := by
    intro l
    induction l with
    | nil => exact fun _ _ d _ => tr d
    | cons b l ih =>
      intro e r d hl
      refine .seq ?_ (.seq (slotted_seqR (row r) _ _) (.seq (.refl _) (ih _ _ _ fun b h => hl b (.tail _ h))))
      obtain ⟨k, n⟩ := b
      cases k with
      | eight => exact h r e
      | absorb N m => exact .seq (.refl _) (.seq (.seq (.refl _) (rejh_slotted P p (hl _ (.head _) N m rfl) _)) (.refl _))
  unfold shared Impl.MlDsa.X86_64.KeyGen.keyGen Impl.MlDsa.X86_64.KeyGen.rest Impl.MlDsa.X86_64.KeyGen.seeds
  exact .seq (.refl _) (.seq (.seq (.refl _) (.seq (hashC_slotted _ _ _ _ _ _ _) (.refl _)))
    (.seq (slotted_seqR (fun g => .seq (.seq (.seq (.refl _) (h₄ _)) (.refl _))
      (slotted_seqR (fun r => .seq (.refl _) (.seq (.seq (.refl _) (h₇ _)) (.refl _))) _ _)) _ _)
    (.seq (.seq (.refl _) (.seq (slotted_seqR (fun r => .seq (.refl _) (h₆ _)) _ _)
      (.seq (slotted_seqR (fun j => .seq (.refl _) (h₀ _)) _ _)
        (.seq (.refl _) (batches _ _ _ _ (mem_counts p)))))) (.refl _))))

/-- `Same m` of key generation over any primitives `P` whose `mc` holds, and
over empty ones. -/
theorem keyGen_sameP {m mc : Prog isa → Bool} (hm : Comp m mc) {P : Prims} (h1 : mc P.ntt = true)
    (h5 : mc P.rowPack = true) (h6 : mc P.rej8 = true) (h7 : mc P.dot4 = true) (h8 : mc P.dot5 = true)
    (h9 : mc P.dot7 = true) (h10 : mc P.streams = true) (h11 : mc P.invNtt = true)
    (h13 : mc P.bitPack = true) (h15 : mc P.rejBounded = true) (h14 : mc P.rej7 = true) (h12 : mc P.rej3 = true) (h16 : mc P.absorb = true)
    (h17 : mc P.pad = true) (h18 : mc P.squeeze = true) (p : Spec.MlDsa.Params) :
    Same m (Impl.MlDsa.X86_64.KeyGen.keyGen P p) (Impl.MlDsa.X86_64.KeyGen.keyGen Proof.MlDsa.X86_64.KeyGen.primsEmpty p) := by
  have hd : mc (P.dot p.ℓ) = true := by
    unfold Prims.dot; split
    · exact h7
    · split
      · exact h8
      · exact h9
  have he : Proof.MlDsa.X86_64.KeyGen.primsEmpty.dot p.ℓ = .block [] := by
    unfold Prims.dot; split
    · rfl
    · split <;> rfl
  have hs : ∀ r n e, Same m (Impl.MlDsa.X86_64.KeyGen.shift p r n e) (Impl.MlDsa.X86_64.KeyGen.shift p r n e) := fun _ _ _ => rfl
  have hb : ∀ (l : List Impl.MlDsa.X86_64.KeyGen.Batch) (e r d : Nat), Same m
      (Impl.MlDsa.X86_64.KeyGen.batches P p Impl.MlDsa.X86_64.KeyGen.direct l e r d)
      (Impl.MlDsa.X86_64.KeyGen.batches Proof.MlDsa.X86_64.KeyGen.primsEmpty p Impl.MlDsa.X86_64.KeyGen.direct l e r d) := by
    intro l
    induction l with
    | nil => intro e r d; unfold Impl.MlDsa.X86_64.KeyGen.batches; same_tac hm
    | cons b l ih =>
      intro e r d
      obtain ⟨k, _⟩ := b
      unfold Impl.MlDsa.X86_64.KeyGen.batches
      refine Same.seq hm ?_ (Same.seq hm ?_ (Same.seq hm (hs _ _ _) (ih _ _ _)))
      · rcases k with _ | ⟨_ | _, _⟩ <;> same_tac hm
      · same_tac hm
        all_goals rw [he]; exact Same.call hm hd _ _
  unfold Impl.MlDsa.X86_64.KeyGen.keyGen
  same_tac hm
  any_goals exact hb _ _ _ _
  all_goals rw [he]; exact Same.call hm hd _ _

/-- Key generation calling each function with its address in `r11` (`viaR`)
is key generation over `P.lea`. -/
theorem keyGen_viaR (P : Prims) {p : Spec.MlDsa.Params}
    (hp : p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87) :
    Impl.MlDsa.X86_64.KeyGen.keyGen P p viaR = Impl.MlDsa.X86_64.KeyGen.keyGen P.lea p := by
  rcases hp with rfl | rfl | rfl <;> rfl

theorem keyGenR_verified (v : ArithImpl) (V : Proof.Sha3.X86_64.Scrub.Variant) {p : Spec.MlDsa.Params}
    (hp : p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87) :
    Verified X86_64.target (Impl.MlDsa.X86_64.KeyGen.keyGen (primsWith v.code V.callee) p viaR)
      (Spec.MlDsa.keyGenContract p X86_64.abi 32) := by
  rw [keyGen_viaR _ hp]
  exact Proof.MlDsa.X86_64.KeyGen.keyGen_verified
    (Lea.primsOk (Proof.MlDsa.X86_64.KeyGen.prims_okWith v V.toPermutation)) p hp

theorem keyGenR_spSafe (v : ArithImpl) (V : Proof.Sha3.X86_64.Scrub.Variant) {p : Spec.MlDsa.Params}
    (hp : p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87) :
    (Impl.MlDsa.X86_64.KeyGen.keyGen (primsWith v.code V.callee) p viaR).all (fun i => !isa.writesSp i) = true := by
  rw [keyGen_viaR _ hp]
  have hk := Proof.MlDsa.X86_64.KeyGen.keccak_sp V.toPermutation
  exact Code.all_of_allInstrs (Same.ok (keyGen_sameP (Comp.all _)
    (Proof.MlKem.X86_64.Lea.allInstrs rfl (Code.allInstrs_of_all v.ok.ntt.sp))
    (Proof.MlKem.X86_64.Lea.allInstrs rfl (Code.allInstrs_of_all v.ok.rowPack.sp)) (Proof.MlKem.X86_64.Lea.allInstrs rfl (Code.allInstrs_of_all v.ok.rej8.sp))
    (Proof.MlKem.X86_64.Lea.allInstrs rfl (Code.allInstrs_of_all (v.ok.dot 4 (.inl rfl)).sp))
    (Proof.MlKem.X86_64.Lea.allInstrs rfl (Code.allInstrs_of_all (v.ok.dot 5 (.inr (.inl rfl))).sp))
    (Proof.MlKem.X86_64.Lea.allInstrs rfl (Code.allInstrs_of_all (v.ok.dot 7 (.inr (.inr rfl))).sp))
    (v.ok.streams.elim fun _ h => Proof.MlKem.X86_64.Lea.allInstrs rfl (Code.allInstrs_of_all h.sp))
    (Proof.MlKem.X86_64.Lea.allInstrs rfl (Code.allInstrs_of_all v.ok.invNtt.sp)) (Proof.MlKem.X86_64.Lea.allInstrs rfl (Code.allInstrs_of_all v.ok.bitPack.sp))
    (Proof.MlKem.X86_64.Lea.allInstrs rfl (Code.allInstrs_of_all v.ok.rejBounded.sp)) (Proof.MlKem.X86_64.Lea.allInstrs rfl (Code.allInstrs_of_all v.ok.rej7.sp))
    (Proof.MlKem.X86_64.Lea.allInstrs rfl (Code.allInstrs_of_all v.ok.rej3.sp)) (Proof.MlKem.X86_64.Lea.allInstrs rfl hk.1) (Proof.MlKem.X86_64.Lea.allInstrs rfl hk.2.1)
    (Proof.MlKem.X86_64.Lea.allInstrs rfl hk.2.2) p) (Proof.MlDsa.X86_64.KeyGen.keyGen0_sp hp))

/-- The frame of a variant's entry holds the slots. -/
theorem frame_ok (P : Prims) (p : Spec.MlDsa.Params) :
    8 * (0 + (slotNames P p).length) ≤ frame p ∧ frame p < 4096 ∧ frame p % 8 = 0 := by
  unfold slotNames frame
  rcases counts_cases p with e | e | e <;> rw [e] <;> exact ⟨Nat.le_refl _, by decide, by decide⟩

theorem keyGen_sat {p : Spec.MlDsa.Params}
    (hp : p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87) :
    ∃ s, (Spec.MlDsa.keyGenContract p X86_64.abi (32 + frame p + 8 + 16)).pre s := by
  have hc : Sig.check abi (Spec.MlDsa.keyGenSig p) true (32 + frame p + 8 + 16) (satRegs (Spec.MlDsa.keyGenSig p)) = true := by
    rcases hp with rfl | rfl | rfl <;> decide +kernel
  exact sat_regs (sig := Spec.MlDsa.keyGenSig p) (pre := fun _ _ _ _ _ => True)
    (post := fun _ _ _ _ _ _ _ => True) (by show 4 ≤ 6; decide) (by rcases hp with rfl | rfl | rfl <;> decide) hc trivial

/-- `Fn.keyGen` over `v` and `V`'s permutation meets its contract in constant time and returns without
secret residue. -/
theorem keyGen_scrubbed (v : ArithImpl) (V : Proof.Sha3.X86_64.Scrub.Variant) {p : Spec.MlDsa.Params} (n : String)
    (hp : p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87)
    (he : Impl.MlDsa.X86_64.KeyGen.keyGen (primsWith v.code V.callee) p viaR =
      fillCallsG (sigmaKR v.code V.callee) (Impl.MlDsa.X86_64.KeyGen.keyGen Proof.MlDsa.X86_64.KeyGen.primsEmpty p))
    (ha : stubCalleeG (Impl.MlDsa.X86_64.KeyGen.keyGen Proof.MlDsa.X86_64.KeyGen.primsEmpty p) VecLevel.sse.level
      stubStack 32 = true) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.keyGen n (vlevel v V) v.code V.callee p)
      (Spec.MlDsa.keyGenContract p (X86_64.abi.withFns (slotNames (primsWith v.code V.callee) p)) (32 + frame p + 8 + 16)) 32 := by
  refine goVerifiedScrubbedSlottedRCall (sig := Spec.MlDsa.keyGenSig p) (stack := 32) (bytes := frame p) (vlevel v V)
    (keyGenR_verified v V hp) (keyGen_slotted _ p) (keyGenR_spSafe v V hp)
    (calleeSide_of_fillG (he ▸ fillG_of (sigmaKR_side v V) _) (Nat.zero_le _) ha) (by show 4 ≤ 6; decide) rfl (frame_ok _ p)
    (by rcases hp with rfl | rfl | rfl <;> decide) (fun vs m₁ m₂ hl hb h => ?_) (fun vs m₁ m₂ m' r hl hp hb h => ?_) (fun vs m m₁ m₂ r hl hp hb h => ?_)
    (keyGen_sat hp) (fun f hf vs m₁ m₂ hl hp hb _ => ?_) (hl := by rcases hp with rfl | rfl | rfl <;> decide)
  · match_len vs, hl with
    | [_, _, _, _], _ => exact h
  · match_len vs, hl with
    | [seed, pk, sk, sc], _ =>
      simp only [Spec.MlDsa.keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.MlDsa.Outcome (fun b => Spec.MlDsa.keyGenInternal p b (Spec.Sha3.bytesAt m₂ seed 32)) _ _
      rw [Proof.MlDsa.X86_64.Scrub.bytesAt_of (Nat.le_refl _) hb.1]
      exact h
  · match_len vs, hl with
    | [seed, pk, sk, sc], _ =>
      simp only [Spec.MlDsa.keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.MlDsa.Outcome _ r (Spec.Sha3.bytesAt m₂ pk p.pkLen, Spec.Sha3.bytesAt m₂ sk p.skLen)
      rw [Proof.MlDsa.X86_64.Scrub.bytesAt_of (Nat.le_refl _) hb.2.1, Scrub.bytesAt_of (Nat.le_refl _) hb.2.2.1]
      exact h
  · obtain rfl := Option.some.inj hf
    match_len vs, hl with
    | [seed, pk, sk, sc], _ =>
      simp only [Spec.MlDsa.keyGenSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.MlDsa.keyGenLeak p (Spec.Sha3.bytesAt m₁ seed 32) = Spec.MlDsa.keyGenLeak p (Spec.Sha3.bytesAt m₂ seed 32)
      rw [Proof.MlDsa.X86_64.Scrub.bytesAt_of (Nat.le_refl _) hb.1]

theorem keyGen_spSafe (v : ArithImpl) (V : Proof.Sha3.X86_64.Scrub.Variant) {p : Spec.MlDsa.Params} (n : String)
    (hp : p = Spec.MlDsa.mlDsa44 ∨ p = Spec.MlDsa.mlDsa65 ∨ p = Spec.MlDsa.mlDsa87) :
    (Impl.MlDsa.X86_64.Fn.keyGen n (vlevel v V) v.code V.callee p).all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKsCall_spSafe (forwardAt_spSafe ((keyGen_slotted _ p).all (fun _ => rfl) (keyGenR_spSafe v V hp)))

end

/-! ### Preparing keys, through slots -/

section
open VG.Impl.MlDsa (KeyKind)
open VG.Impl.MlDsa.X86_64.Verify (Prims viaR)
open VG.Impl.MlDsa.X86_64.PreparedKey (prepare slotNames slotOf slots shared unpackName)
open VG.Proof.MlDsa.X86_64.Verify (primsWith prims_okWith params)
open VG.Proof.MlDsa.Prepare (Prepared publicContract secretContract kinds mem_kinds)
open VG.Impl.ForwardCall.X86_64 (leaCall)

/-- `sigma`, with each function reached with its address in `r11` (`sigmaKR`). -/
def sigmaR (B : Impl.MlDsa.X86_64.Arith.Backend) (f : String) : Option (String × Prog isa) :=
  (sigma B f).map fun gd => (gd.1, leaCall gd.1 gd.2)

theorem sigmaR_side (v : ArithImpl) :
    ∀ f g d, sigmaR v.code f = some (g, d) → calleeSide (.call g d) v.level.level (stubStack f) = true := by
  intro f g d h
  simp only [sigmaR, Option.map_eq_some_iff] at h
  obtain ⟨⟨g', d'⟩, h', he⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  rw [calleeSide_leaCall]
  exact sigma_side v f _ _ h'

theorem prepare_slotted (P : Prims) (p : Spec.MlDsa.Params) (k : KeyKind) :
    Slotted (slotOffs 0 (slotNames P k)) 0 (prepare P p k viaR) (shared P p k) := by
  have seqR : ∀ {f g : Nat → Prog isa}, (∀ i, Slotted (slotOffs 0 (slotNames P k)) 0 (f i) (g i)) →
      ∀ n a, Slotted (slotOffs 0 (slotNames P k)) 0 (Impl.MlDsa.X86_64.Verify.seqR f a n)
        (Impl.MlDsa.X86_64.Verify.seqR g a n) := fun {f g} h n => by
    induction n with
    | zero => exact fun _ => .refl _
    | succ n ih => exact fun a => .seq (h a) (ih (a + 1))
  have h₀ : ∀ c, Slotted (slotOffs 0 (slotNames P k)) 0 (viaR 0 ("vg_mldsa_ntt" ++ P.nsfx) c)
      (slots 0 ("vg_mldsa_ntt" ++ P.nsfx) c) := fun c => .slotR _ (.head _)
  have h₆ : ∀ c, Slotted (slotOffs 0 (slotNames P k)) 0 (viaR 6 ("vg_mldsa_rej_ntt_poly8" ++ P.sfx) c)
      (slots 6 ("vg_mldsa_rej_ntt_poly8" ++ P.sfx) c) := fun c => .slotR _ (.tail _ (.head _))
  have oct : ∀ e, Slotted (slotOffs 0 (slotNames P k)) 0 (Impl.MlDsa.X86_64.PreparedKey.aOct P p k viaR e)
      (Impl.MlDsa.X86_64.PreparedKey.aOct P p k slots e) := fun e =>
    .seq (.refl _) (.seq (.seq (.seq (.refl _) (h₆ _)) (.refl _)) (.refl _))
  have un : ∀ r, Slotted (slotOffs 0 (slotNames P k)) 0 (Impl.MlDsa.X86_64.PreparedKey.unpack P p k viaR r)
      (Impl.MlDsa.X86_64.PreparedKey.unpack P p k slots r) := fun r => by
    cases k
    · exact .seq (.refl _) (.slotR _ (.tail _ (.tail _ (.head _))))
    · exact .seq (.refl _) (.slotR _ (.tail _ (.tail _ (.head _))))
  exact .seq (.refl _) (.seq (.refl _) (.seq (.seq (.refl _) (.seq (seqR (fun g => oct _) _ _) (seqR (fun _ => oct _) _ _)))
    (.seq (seqR (fun r => .seq (un r) (.seq (.seq (.refl _) (h₀ _)) (.refl _))) _ _) (.refl _))))

/-- The preparation calling each function with its address in `r11` (`viaR`) is
the preparation over `P.lea`. -/
theorem prepare_viaR (P : Prims) {p : Spec.MlDsa.Params} (hp : p ∈ params) (k : KeyKind) :
    prepare P p k viaR = prepare P.lea p k := by
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> cases k <;> rfl

theorem prepareR_spSafe (v : ArithImpl) {p : Spec.MlDsa.Params} (hp : p ∈ params) (k : KeyKind) :
    (prepare (primsWith v.code) p k viaR).all (fun i => !isa.writesSp i) = true := by
  rw [prepare_viaR _ hp]
  exact Proof.MlDsa.X86_64.Verify.Prepare.prepare_spSafe (Lea.verifyPrimsOk (prims_okWith v)) hp k

theorem prepare_eq (v : ArithImpl) {p : Spec.MlDsa.Params} (hp : p ∈ params) (k : KeyKind) :
    prepare (primsWith v.code) p k viaR = fillCallsG (sigmaR v.code) (prepare vstub p k) := by
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> cases k <;> kernel_rfl

theorem prepare_stub : ∀ p ∈ params, ∀ k ∈ kinds,
    stubCalleeG (prepare vstub p k) VecLevel.sse.level stubStack 32 = true := by decide +kernel

theorem prepare_side (v : ArithImpl) {p : Spec.MlDsa.Params} (hp : p ∈ params) (k : KeyKind) :
    calleeSide (prepare (primsWith v.code) p k viaR) v.level.level 32 = true :=
  calleeSide_of_fillG (prepare_eq v hp k ▸ fillG_of (sigmaR_side v) _) (Nat.zero_le _) (prepare_stub p hp k (mem_kinds k))

theorem prepare_spSafe (v : ArithImpl) {p : Spec.MlDsa.Params} (hp : p ∈ params) (n : String) (k : KeyKind) :
    (Impl.MlDsa.X86_64.Fn.prepare n v.level (primsWith v.code) p k).all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKsCall_spSafe (forwardAt_spSafe ((prepare_slotted _ p k).all (fun _ => rfl) (prepareR_spSafe v hp k)))

theorem keyB_lt : ∀ p ∈ params, ∀ k ∈ kinds, Proof.MlDsa.Prepare.keyB p k < 2 ^ 64 := by decide

/-- What the preparation leaves depends on the bytes of `prepared` alone. -/
theorem prepared_out {p : Spec.MlDsa.Params} (hp : p ∈ params) {k : KeyKind} {key : List Byte} {m₁ m₂ : Mem} {a : Addr}
    (hb : ∀ b, Region.Contains ⟨a, Proof.MlDsa.Prepare.keyB p k⟩ b 1 → m₁ b = m₂ b)
    (h : Prepared p k key m₁ a) : Prepared p k key m₂ a := by
  have hl := keyB_lt p hp k (mem_kinds k)
  exact h.congr fun i hi => (hb _ (Offset.contains_base _ (by omega) (by omega))).symm

theorem public_scrubbed (v : ArithImpl) {p : Spec.MlDsa.Params} (hp : p ∈ params) (n : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.prepare n v.level (primsWith v.code) p .verifying)
      (publicContract p (X86_64.abi.withFns (slotNames (primsWith v.code) .verifying)) 80) 0 := by
  refine goVerifiedScrubbedSlottedRCall (sig := Spec.MlDsa.preparePublicKeyMatrixSig p) (stack := 32) (bytes := 24) v.level
    (prepare_viaR _ hp .verifying ▸
      Proof.MlDsa.X86_64.Verify.Prepare.public_verified (Lea.verifyPrimsOk (prims_okWith v)) hp)
    (prepare_slotted _ p .verifying) (prepareR_spSafe v hp .verifying) (prepare_side v hp .verifying)
    (by show 3 ≤ 6; decide) rfl (by simp only [List.length_cons, List.length_nil]; decide)
    (by decide) (fun vs m₁ m₂ hl hb h => ?_) (fun vs m₁ m₂ m' r hl _ hb h => ?_) (fun vs m m₁ m₂ r hl _ hb h => ?_)
    (Proof.MlDsa.X86_64.Verify.Prepare.public_sat p hp) (fun f hf vs m₁ m₂ hl _ hb _ => ?_)
  · match_len vs, hl with
    | [_, _, _], _ => exact h
  · match_len vs, hl with
    | [pk, prep, sc], _ =>
      simp only [Spec.MlDsa.preparePublicKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      show Prepared p .verifying (Spec.Sha3.bytesAt m₂ pk p.pkLen) _ _
      rw [Proof.MlDsa.X86_64.Scrub.bytesAt_of (Nat.le_refl _) hb.1]
      exact h
  · match_len vs, hl with
    | [pk, prep, sc], _ =>
      simp only [Spec.MlDsa.preparePublicKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      exact prepared_out (k := .verifying) hp hb.2.1 h
  · obtain rfl := Option.some.inj hf
    match_len vs, hl with
    | [pk, prep, sc], _ =>
      simp only [Spec.MlDsa.preparePublicKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt m₁ pk p.pkLen) = Spec.MlDsa.leakBytes (Spec.Sha3.bytesAt m₂ pk p.pkLen)
      rw [Proof.MlDsa.X86_64.Scrub.bytesAt_of (Nat.le_refl _) hb.1]

theorem secret_scrubbed (v : ArithImpl) {p : Spec.MlDsa.Params} (hp : p ∈ params) (n : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.prepare n v.level (primsWith v.code) p .signing)
      (secretContract p (X86_64.abi.withFns (slotNames (primsWith v.code) .signing)) 80) 0 := by
  refine goVerifiedScrubbedSlottedRCall (sig := Spec.MlDsa.prepareSecretKeyMatrixSig p) (stack := 32) (bytes := 24) v.level
    (prepare_viaR _ hp .signing ▸
      Proof.MlDsa.X86_64.Verify.Prepare.secret_verified (Lea.verifyPrimsOk (prims_okWith v)) hp)
    (prepare_slotted _ p .signing) (prepareR_spSafe v hp .signing) (prepare_side v hp .signing)
    (by show 3 ≤ 6; decide) rfl (by simp only [List.length_cons, List.length_nil]; decide)
    (by decide) (fun vs m₁ m₂ hl hb h => ?_) (fun vs m₁ m₂ m' r hl _ hb h => ?_) (fun vs m m₁ m₂ r hl _ hb h => ?_)
    (Proof.MlDsa.X86_64.Verify.Prepare.secret_sat p hp) (fun f hf vs m₁ m₂ hl _ hb _ => ?_)
  · match_len vs, hl with
    | [_, _, _], _ => exact h
  · match_len vs, hl with
    | [sk, prep, sc], _ =>
      simp only [Spec.MlDsa.prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      show Prepared p .signing (Spec.Sha3.bytesAt m₂ sk p.skLen) _ _
      rw [Proof.MlDsa.X86_64.Scrub.bytesAt_of (Nat.le_refl _) hb.1]
      exact h
  · match_len vs, hl with
    | [sk, prep, sc], _ =>
      simp only [Spec.MlDsa.prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      exact prepared_out (k := .signing) hp hb.2.1 h
  · obtain rfl := Option.some.inj hf
    match_len vs, hl with
    | [sk, prep, sc], _ =>
      simp only [Spec.MlDsa.prepareSecretKeyMatrixSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
      show Spec.MlDsa.leakBytes (Spec.MlDsa.skDecode p (Spec.Sha3.bytesAt m₁ sk p.skLen)).1 =
        Spec.MlDsa.leakBytes (Spec.MlDsa.skDecode p (Spec.Sha3.bytesAt m₂ sk p.skLen)).1
      rw [Proof.MlDsa.X86_64.Scrub.bytesAt_of (Nat.le_refl _) hb.1]

/-- `Fn.prepare` of a public key over `v` meets its contract in constant time and returns without
secret residue. -/
theorem preparePublic_scrubbed (v : ArithImpl) {p : Spec.MlDsa.Params} (hp : p ∈ params) (n : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.prepare n v.level (primsWith v.code) p .verifying)
      (Spec.MlDsa.preparePublicKeyMatrixContract p (X86_64.abi.withFns (slotNames (primsWith v.code) .verifying)) 80) 0 :=
  (public_scrubbed v hp n).post_mono id fun _ _ _ _ _ _ h => h.public

/-- `Fn.prepare` of a private key over `v` meets its contract in constant time and returns without
secret residue. -/
theorem prepareSecret_scrubbed (v : ArithImpl) {p : Spec.MlDsa.Params} (hp : p ∈ params) (n : String) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.prepare n v.level (primsWith v.code) p .signing)
      (Spec.MlDsa.prepareSecretKeyMatrixContract p (X86_64.abi.withFns (slotNames (primsWith v.code) .signing)) 80) 0 :=
  (secret_scrubbed v hp n).post_mono id fun _ _ _ _ _ _ h => h.secret

/-- The flag of the private matrix key that `Fn.prepare` writes is public. -/
theorem prepareSecret_public (v : ArithImpl) {p : Spec.MlDsa.Params} (hp : p ∈ params) (n : String) :
    (Spec.MlDsa.prepareSecretKeyMatrixOut p).Of (X86_64.abi.withFns (slotNames (primsWith v.code) .signing))
      (Impl.MlDsa.X86_64.Fn.prepare n v.level (primsWith v.code) p .signing)
      (Spec.MlDsa.prepareSecretKeyMatrixContract p (X86_64.abi.withFns (slotNames (primsWith v.code) .signing)) 80) :=
  Proof.MlDsa.Prepare.secret_public (secret_scrubbed v hp n).verified

/-- `Spec.MlDsa.preparePublicKeyMatrix44Api`'s function as emitted over `v` meets its contract in constant
time and returns without secret residue. -/
theorem preparePublic44_scrubbed (v : ArithImpl) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.prepare "vg_mldsa44_prepare_verifying_key_matrix_shared"
      v.level (primsWith v.code) Spec.MlDsa.mlDsa44 .verifying)
      (Spec.MlDsa.preparePublicKeyMatrix44Api.contract (X86_64.abi.withFns (slotNames (primsWith v.code) .verifying)) 80) 0 :=
  preparePublic_scrubbed v (List.mem_cons_self ..) _

theorem preparePublic44_spSafe (v : ArithImpl) :
    (Impl.MlDsa.X86_64.Fn.prepare "vg_mldsa44_prepare_verifying_key_matrix_shared"
      v.level (primsWith v.code) Spec.MlDsa.mlDsa44 .verifying).all
      (fun i => !isa.writesSp i) = true :=
  prepare_spSafe v (List.mem_cons_self ..) _ _

/-- `Spec.MlDsa.prepareSecretKeyMatrix44Api`'s function as emitted over `v` meets its contract in constant
time and returns without secret residue. -/
theorem prepareSecret44_scrubbed (v : ArithImpl) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.prepare "vg_mldsa44_prepare_signing_key_matrix_shared"
      v.level (primsWith v.code) Spec.MlDsa.mlDsa44 .signing)
      (Spec.MlDsa.prepareSecretKeyMatrix44Api.contract (X86_64.abi.withFns (slotNames (primsWith v.code) .signing)) 80) 0 :=
  prepareSecret_scrubbed v (List.mem_cons_self ..) _

theorem prepareSecret44_spSafe (v : ArithImpl) :
    (Impl.MlDsa.X86_64.Fn.prepare "vg_mldsa44_prepare_signing_key_matrix_shared"
      v.level (primsWith v.code) Spec.MlDsa.mlDsa44 .signing).all
      (fun i => !isa.writesSp i) = true :=
  prepare_spSafe v (List.mem_cons_self ..) _ _

/-- The flag that `Spec.MlDsa.prepareSecretKeyMatrix44Api`'s function writes is public. -/
theorem prepareSecret44_public (v : ArithImpl) :
    Spec.MlDsa.prepareSecretKeyMatrix44Api.publicOut.elim True fun o =>
      o.Of (X86_64.abi.withFns (slotNames (primsWith v.code) .signing))
        (Impl.MlDsa.X86_64.Fn.prepare "vg_mldsa44_prepare_signing_key_matrix_shared"
      v.level (primsWith v.code) Spec.MlDsa.mlDsa44 .signing)
        (Spec.MlDsa.prepareSecretKeyMatrix44Api.contract (X86_64.abi.withFns (slotNames (primsWith v.code) .signing)) 80) :=
  prepareSecret_public v (List.mem_cons_self ..) _

/-- `Spec.MlDsa.preparePublicKeyMatrix65Api`'s function as emitted over `v` meets its contract in constant
time and returns without secret residue. -/
theorem preparePublic65_scrubbed (v : ArithImpl) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.prepare "vg_mldsa65_prepare_verifying_key_matrix_shared"
      v.level (primsWith v.code) Spec.MlDsa.mlDsa65 .verifying)
      (Spec.MlDsa.preparePublicKeyMatrix65Api.contract (X86_64.abi.withFns (slotNames (primsWith v.code) .verifying)) 80) 0 :=
  preparePublic_scrubbed v (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _

theorem preparePublic65_spSafe (v : ArithImpl) :
    (Impl.MlDsa.X86_64.Fn.prepare "vg_mldsa65_prepare_verifying_key_matrix_shared"
      v.level (primsWith v.code) Spec.MlDsa.mlDsa65 .verifying).all
      (fun i => !isa.writesSp i) = true :=
  prepare_spSafe v (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ _

/-- `Spec.MlDsa.prepareSecretKeyMatrix65Api`'s function as emitted over `v` meets its contract in constant
time and returns without secret residue. -/
theorem prepareSecret65_scrubbed (v : ArithImpl) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.prepare "vg_mldsa65_prepare_signing_key_matrix_shared"
      v.level (primsWith v.code) Spec.MlDsa.mlDsa65 .signing)
      (Spec.MlDsa.prepareSecretKeyMatrix65Api.contract (X86_64.abi.withFns (slotNames (primsWith v.code) .signing)) 80) 0 :=
  prepareSecret_scrubbed v (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _

theorem prepareSecret65_spSafe (v : ArithImpl) :
    (Impl.MlDsa.X86_64.Fn.prepare "vg_mldsa65_prepare_signing_key_matrix_shared"
      v.level (primsWith v.code) Spec.MlDsa.mlDsa65 .signing).all
      (fun i => !isa.writesSp i) = true :=
  prepare_spSafe v (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ _

/-- The flag that `Spec.MlDsa.prepareSecretKeyMatrix65Api`'s function writes is public. -/
theorem prepareSecret65_public (v : ArithImpl) :
    Spec.MlDsa.prepareSecretKeyMatrix65Api.publicOut.elim True fun o =>
      o.Of (X86_64.abi.withFns (slotNames (primsWith v.code) .signing))
        (Impl.MlDsa.X86_64.Fn.prepare "vg_mldsa65_prepare_signing_key_matrix_shared"
      v.level (primsWith v.code) Spec.MlDsa.mlDsa65 .signing)
        (Spec.MlDsa.prepareSecretKeyMatrix65Api.contract (X86_64.abi.withFns (slotNames (primsWith v.code) .signing)) 80) :=
  prepareSecret_public v (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _

/-- `Spec.MlDsa.preparePublicKeyMatrix87Api`'s function as emitted over `v` meets its contract in constant
time and returns without secret residue. -/
theorem preparePublic87_scrubbed (v : ArithImpl) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.prepare "vg_mldsa87_prepare_verifying_key_matrix_shared"
      v.level (primsWith v.code) Spec.MlDsa.mlDsa87 .verifying)
      (Spec.MlDsa.preparePublicKeyMatrix87Api.contract (X86_64.abi.withFns (slotNames (primsWith v.code) .verifying)) 80) 0 :=
  preparePublic_scrubbed v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) _

theorem preparePublic87_spSafe (v : ArithImpl) :
    (Impl.MlDsa.X86_64.Fn.prepare "vg_mldsa87_prepare_verifying_key_matrix_shared"
      v.level (primsWith v.code) Spec.MlDsa.mlDsa87 .verifying).all
      (fun i => !isa.writesSp i) = true :=
  prepare_spSafe v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) _ _

/-- `Spec.MlDsa.prepareSecretKeyMatrix87Api`'s function as emitted over `v` meets its contract in constant
time and returns without secret residue. -/
theorem prepareSecret87_scrubbed (v : ArithImpl) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.prepare "vg_mldsa87_prepare_signing_key_matrix_shared"
      v.level (primsWith v.code) Spec.MlDsa.mlDsa87 .signing)
      (Spec.MlDsa.prepareSecretKeyMatrix87Api.contract (X86_64.abi.withFns (slotNames (primsWith v.code) .signing)) 80) 0 :=
  prepareSecret_scrubbed v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) _

theorem prepareSecret87_spSafe (v : ArithImpl) :
    (Impl.MlDsa.X86_64.Fn.prepare "vg_mldsa87_prepare_signing_key_matrix_shared"
      v.level (primsWith v.code) Spec.MlDsa.mlDsa87 .signing).all
      (fun i => !isa.writesSp i) = true :=
  prepare_spSafe v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) _ _

/-- The flag that `Spec.MlDsa.prepareSecretKeyMatrix87Api`'s function writes is public. -/
theorem prepareSecret87_public (v : ArithImpl) :
    Spec.MlDsa.prepareSecretKeyMatrix87Api.publicOut.elim True fun o =>
      o.Of (X86_64.abi.withFns (slotNames (primsWith v.code) .signing))
        (Impl.MlDsa.X86_64.Fn.prepare "vg_mldsa87_prepare_signing_key_matrix_shared"
      v.level (primsWith v.code) Spec.MlDsa.mlDsa87 .signing)
        (Spec.MlDsa.prepareSecretKeyMatrix87Api.contract (X86_64.abi.withFns (slotNames (primsWith v.code) .signing)) 80) :=
  prepareSecret_public v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) _

end

theorem keyGen44_eq (v : ArithImpl) (K : Impl.Sha3.X86_64.Stream.Callee) :
    Impl.MlDsa.X86_64.KeyGen.keyGen (Impl.MlDsa.X86_64.KeyGen.primsWith v.code K) Spec.MlDsa.mlDsa44
      Impl.MlDsa.X86_64.KeyGen.viaR =
      fillCallsG (sigmaKR v.code K) (Impl.MlDsa.X86_64.KeyGen.keyGen Proof.MlDsa.X86_64.KeyGen.primsEmpty Spec.MlDsa.mlDsa44) := by
  kernel_rfl

theorem keyGen44_stub : stubCalleeG (Impl.MlDsa.X86_64.KeyGen.keyGen Proof.MlDsa.X86_64.KeyGen.primsEmpty Spec.MlDsa.mlDsa44) VecLevel.sse.level stubStack 32 = true := by decide +kernel

/-- `Spec.MlDsa.keyGen44Api`'s function as emitted over `v` and `V`'s permutation meets its contract
in constant time and returns without secret residue. -/
theorem keyGen44_scrubbed (v : ArithImpl) (V : Proof.Sha3.X86_64.Scrub.Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.keyGen "vg_mldsa44_keygen_shared" (vlevel v V) v.code V.callee Spec.MlDsa.mlDsa44)
      (Spec.MlDsa.keyGen44Api.contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.KeyGen.slotNames
        (Impl.MlDsa.X86_64.KeyGen.primsWith v.code V.callee) Spec.MlDsa.mlDsa44)) 144) 32 :=
  keyGen_scrubbed v V _ (.inl rfl) (keyGen44_eq v V.callee) keyGen44_stub

theorem keyGen44_spSafe (v : ArithImpl) (V : Proof.Sha3.X86_64.Scrub.Variant) :
    (Impl.MlDsa.X86_64.Fn.keyGen "vg_mldsa44_keygen_shared" (vlevel v V) v.code V.callee Spec.MlDsa.mlDsa44).all
      (fun i => !isa.writesSp i) = true :=
  keyGen_spSafe v V _ (.inl rfl)

theorem verifyBody44_eq (v : ArithImpl) (K : Impl.Sha3.X86_64.Stream.Callee) :
    Impl.MlDsa.X86_64.Verify.verify (Proof.MlDsa.X86_64.Verify.primsWith v.code K) Spec.MlDsa.mlDsa44
      Impl.MlDsa.X86_64.Verify.viaR = fillCallsG (sigmaKR v.code K) (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa44) := by
  kernel_rfl

/-- The verification over `v` and `V`'s permutation is its code over the stub with their functions. -/
theorem verifyBody44_fill (v : ArithImpl) (V : Proof.Sha3.X86_64.Scrub.Variant) :
    FillG (vlevel v V).level stubStack (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa44) (Impl.MlDsa.X86_64.Verify.verify (Proof.MlDsa.X86_64.Verify.primsWith v.code V.callee) Spec.MlDsa.mlDsa44
      Impl.MlDsa.X86_64.Verify.viaR) :=
  (verifyBody44_eq v V.callee) ▸ fillG_of (sigmaKR_side v V) _

theorem keyGen65_eq (v : ArithImpl) (K : Impl.Sha3.X86_64.Stream.Callee) :
    Impl.MlDsa.X86_64.KeyGen.keyGen (Impl.MlDsa.X86_64.KeyGen.primsWith v.code K) Spec.MlDsa.mlDsa65
      Impl.MlDsa.X86_64.KeyGen.viaR =
      fillCallsG (sigmaKR v.code K) (Impl.MlDsa.X86_64.KeyGen.keyGen Proof.MlDsa.X86_64.KeyGen.primsEmpty Spec.MlDsa.mlDsa65) := by
  kernel_rfl

theorem keyGen65_stub : stubCalleeG (Impl.MlDsa.X86_64.KeyGen.keyGen Proof.MlDsa.X86_64.KeyGen.primsEmpty Spec.MlDsa.mlDsa65) VecLevel.sse.level stubStack 32 = true := by decide +kernel

/-- `Spec.MlDsa.keyGen65Api`'s function as emitted over `v` and `V`'s permutation meets its contract
in constant time and returns without secret residue. -/
theorem keyGen65_scrubbed (v : ArithImpl) (V : Proof.Sha3.X86_64.Scrub.Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.keyGen "vg_mldsa65_keygen_shared" (vlevel v V) v.code V.callee Spec.MlDsa.mlDsa65)
      (Spec.MlDsa.keyGen65Api.contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.KeyGen.slotNames
        (Impl.MlDsa.X86_64.KeyGen.primsWith v.code V.callee) Spec.MlDsa.mlDsa65)) 152) 32 :=
  keyGen_scrubbed v V _ (.inr (.inl rfl)) (keyGen65_eq v V.callee) keyGen65_stub

theorem keyGen65_spSafe (v : ArithImpl) (V : Proof.Sha3.X86_64.Scrub.Variant) :
    (Impl.MlDsa.X86_64.Fn.keyGen "vg_mldsa65_keygen_shared" (vlevel v V) v.code V.callee Spec.MlDsa.mlDsa65).all
      (fun i => !isa.writesSp i) = true :=
  keyGen_spSafe v V _ (.inr (.inl rfl))

theorem verifyBody65_eq (v : ArithImpl) (K : Impl.Sha3.X86_64.Stream.Callee) :
    Impl.MlDsa.X86_64.Verify.verify (Proof.MlDsa.X86_64.Verify.primsWith v.code K) Spec.MlDsa.mlDsa65
      Impl.MlDsa.X86_64.Verify.viaR = fillCallsG (sigmaKR v.code K) (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa65) := by
  kernel_rfl

/-- The verification over `v` and `V`'s permutation is its code over the stub with their functions. -/
theorem verifyBody65_fill (v : ArithImpl) (V : Proof.Sha3.X86_64.Scrub.Variant) :
    FillG (vlevel v V).level stubStack (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa65) (Impl.MlDsa.X86_64.Verify.verify (Proof.MlDsa.X86_64.Verify.primsWith v.code V.callee) Spec.MlDsa.mlDsa65
      Impl.MlDsa.X86_64.Verify.viaR) :=
  (verifyBody65_eq v V.callee) ▸ fillG_of (sigmaKR_side v V) _

theorem keyGen87_eq (v : ArithImpl) (K : Impl.Sha3.X86_64.Stream.Callee) :
    Impl.MlDsa.X86_64.KeyGen.keyGen (Impl.MlDsa.X86_64.KeyGen.primsWith v.code K) Spec.MlDsa.mlDsa87
      Impl.MlDsa.X86_64.KeyGen.viaR =
      fillCallsG (sigmaKR v.code K) (Impl.MlDsa.X86_64.KeyGen.keyGen Proof.MlDsa.X86_64.KeyGen.primsEmpty Spec.MlDsa.mlDsa87) := by
  kernel_rfl

theorem keyGen87_stub : stubCalleeG (Impl.MlDsa.X86_64.KeyGen.keyGen Proof.MlDsa.X86_64.KeyGen.primsEmpty Spec.MlDsa.mlDsa87) VecLevel.sse.level stubStack 32 = true := by decide +kernel

/-- `Spec.MlDsa.keyGen87Api`'s function as emitted over `v` and `V`'s permutation meets its contract
in constant time and returns without secret residue. -/
theorem keyGen87_scrubbed (v : ArithImpl) (V : Proof.Sha3.X86_64.Scrub.Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.keyGen "vg_mldsa87_keygen_shared" (vlevel v V) v.code V.callee Spec.MlDsa.mlDsa87)
      (Spec.MlDsa.keyGen87Api.contract (X86_64.abi.withFns (Impl.MlDsa.X86_64.KeyGen.slotNames
        (Impl.MlDsa.X86_64.KeyGen.primsWith v.code V.callee) Spec.MlDsa.mlDsa87)) 160) 32 :=
  keyGen_scrubbed v V _ (.inr (.inr rfl)) (keyGen87_eq v V.callee) keyGen87_stub

theorem keyGen87_spSafe (v : ArithImpl) (V : Proof.Sha3.X86_64.Scrub.Variant) :
    (Impl.MlDsa.X86_64.Fn.keyGen "vg_mldsa87_keygen_shared" (vlevel v V) v.code V.callee Spec.MlDsa.mlDsa87).all
      (fun i => !isa.writesSp i) = true :=
  keyGen_spSafe v V _ (.inr (.inr rfl))

theorem verifyBody87_eq (v : ArithImpl) (K : Impl.Sha3.X86_64.Stream.Callee) :
    Impl.MlDsa.X86_64.Verify.verify (Proof.MlDsa.X86_64.Verify.primsWith v.code K) Spec.MlDsa.mlDsa87
      Impl.MlDsa.X86_64.Verify.viaR = fillCallsG (sigmaKR v.code K) (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa87) := by
  kernel_rfl

/-- The verification over `v` and `V`'s permutation is its code over the stub with their functions. -/
theorem verifyBody87_fill (v : ArithImpl) (V : Proof.Sha3.X86_64.Scrub.Variant) :
    FillG (vlevel v V).level stubStack (Impl.MlDsa.X86_64.Verify.verify vstub Spec.MlDsa.mlDsa87) (Impl.MlDsa.X86_64.Verify.verify (Proof.MlDsa.X86_64.Verify.primsWith v.code V.callee) Spec.MlDsa.mlDsa87
      Impl.MlDsa.X86_64.Verify.viaR) :=
  (verifyBody87_eq v V.callee) ▸ fillG_of (sigmaKR_side v V) _

/-! ## `pk_tr`, with any permutation -/

section
open Proof.Sha3.X86_64 (hole)
open Proof.Sha3.X86_64.Scrub (Variant)
open Impl.Sha3.X86_64.Stream (Callee)

/-- `pk_tr` never writes `rsp`: neither do the sponge's functions, whichever the permutation. -/
theorem pkTr_codeSp (P : Proof.Sha3.X86_64.Permutation) {p : Spec.MlDsa.Params} (hp : Proof.MlDsa.X86_64.PkTr.PS p) :
    (Impl.MlDsa.X86_64.PkTr.pkTr P.callee p).all (fun i => !isa.writesSp i) = true := by
  have sq : ∀ {a b : Prog isa}, a.all (fun i => !isa.writesSp i) = true → b.all (fun i => !isa.writesSp i) = true →
      (Code.seq a b).all (fun i => !isa.writesSp i) = true := fun ha hb => Bool.and_eq_true_iff.mpr ⟨ha, hb⟩
  obtain ⟨ha, hb, hc⟩ := Proof.MlDsa.X86_64.KeyGen.keccak_sp P
  have via : ∀ {i : Nat} {n : String} {b : Prog isa}, b.all (fun i => !isa.writesSp i) = true →
      (P.callee.via.call i n b).all (fun i => !isa.writesSp i) = true := fun hb => by
    have hv := P.viaOk
    revert hv
    cases P.callee.via with
    | direct => exact fun _ => hb
    | lea => exact fun _ => sq rfl hb
    | slots => exact fun hv => absurd hv Bool.false_ne_true
  have ha := via (i := 0) (n := "vg_keccak_absorb_scratch" ++ P.callee.suffix) (Code.all_of_allInstrs ha)
  have hb := via (i := 1) (n := "vg_keccak_pad_scratch" ++ P.callee.suffix) (Code.all_of_allInstrs hb)
  have hc := via (i := 2) (n := "vg_keccak_squeeze_scratch" ++ P.callee.suffix) (Code.all_of_allInstrs hc)
  rcases hp with rfl | rfl | rfl <;>
    exact sq (by decide +kernel) (sq (sq (by decide +kernel) (sq (sq (sq (by decide +kernel) ha) rfl)
      (sq (sq (by decide +kernel) hb) (sq (by decide +kernel) hc)))) (by decide +kernel))

theorem pkTr_lit : litSide 32 0 = true := by decide

theorem pkTr_fill (V : Variant) (p : Spec.MlDsa.Params) :
    Fill V.callee.vec.level (fun _ => 0) (Impl.MlDsa.X86_64.PkTr.pkTr hole p) (Impl.MlDsa.X86_64.PkTr.pkTr V.callee p) := by
  have := V.side
  have := V.blocksSide
  have e := V.direct
  fill_calls <;> simp only [Impl.Sha3.X86_64.Stream.absorbVia, Impl.Sha3.X86_64.Stream.padVia, Impl.Sha3.X86_64.Stream.squeezeVia, e] <;>
    fill_calls

/-- `pk_tr` with `V`'s permutation as emitted meets `r`'s contract in constant
time and returns without secret residue, from `stubSide` of its code with a
stub, `ha`. -/
theorem pkTr_scrubbed {api : Api} (V : Variant) (p : Spec.MlDsa.Params)
    (r : Unscrubbed api target) (hc : r.code = Impl.MlDsa.X86_64.PkTr.pkTr V.callee p)
    (hpost : PostOut r.contract (retBitsOf r)) (hn : r.stack = 32) (hb : retBitsOf r = 0) (ht : r.tables = [])
    (ha : stubSide (Impl.MlDsa.X86_64.PkTr.pkTr hole p) VecLevel.sse.level (fun _ => 0) 32 [] = true) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.pkTr.body V.callee p) r.contract 0 := by
  have hf : Fill V.callee.vec.level (fun _ => 0) (Impl.MlDsa.X86_64.PkTr.pkTr hole p) r.code := by
    rw [hc]; exact pkTr_fill V p
  have h := verifiedScrubbedAllFillCall (lm := Impl.Scrub.X86_64.loopMin) r V.callee.vec hpost hf (sse_le _) (Nat.le_refl _) [] hn hb ht ha (show 8 ≤ 32 by decide) pkTr_lit
  rwa [hc] at h

theorem pkTr44_stub : stubSide (Impl.MlDsa.X86_64.PkTr.pkTr hole Spec.MlDsa.mlDsa44) VecLevel.sse.level (fun _ => 0) 32 [] = true := by
  lit_decide
theorem pkTr65_stub : stubSide (Impl.MlDsa.X86_64.PkTr.pkTr hole Spec.MlDsa.mlDsa65) VecLevel.sse.level (fun _ => 0) 32 [] = true := by
  lit_decide
theorem pkTr87_stub : stubSide (Impl.MlDsa.X86_64.PkTr.pkTr hole Spec.MlDsa.mlDsa87) VecLevel.sse.level (fun _ => 0) 32 [] = true := by
  lit_decide

/-- `Spec.MlDsa.pkTr44Api`'s function as emitted with `V`'s permutation meets its contract in
constant time and returns without secret residue. -/
theorem pkTr44_scrubbed.body (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.pkTr.body V.callee Spec.MlDsa.mlDsa44) (Spec.MlDsa.pkTr44Api.contract X86_64.abi 32) 0 :=
  pkTr_scrubbed (api := Spec.MlDsa.pkTr44Api) V _
    { code := Impl.MlDsa.X86_64.PkTr.pkTr V.callee Spec.MlDsa.mlDsa44
      verified := Proof.MlDsa.X86_64.PkTr.pkTr44_verified V.toPermutation
      spSafe := pkTr_codeSp V.toPermutation (.inl rfl) } rfl
    (VG.Proof.MlDsa.X86_64.Scrub.pkTrOut Spec.MlDsa.mlDsa44 _) rfl rfl rfl pkTr44_stub

/-- `Spec.MlDsa.pkTr44Api`'s function as emitted with `V`'s permutation, in its frame record, meets
its contract in constant time and returns without secret residue. -/
theorem pkTr44_scrubbed (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.pkTr V.callee Spec.MlDsa.mlDsa44) (Spec.MlDsa.pkTr44Api.contract X86_64.abi 48) 0 := by
  have hf := fill_facts (pkTr_fill V Spec.MlDsa.mlDsa44) pkTr44_stub
  exact goFramed_scrubKsCall (c := Impl.MlDsa.X86_64.PkTr.pkTr V.callee Spec.MlDsa.mlDsa44) (n := 32) (pkTr44_scrubbed.body V)
    (VG.Proof.MlDsa.X86_64.Scrub.pkTrOut Spec.MlDsa.mlDsa44 _) (pkTr_codeSp V.toPermutation (.inl rfl)) hf.1 (by decide) (Nat.le_refl _) hf.2
    (hsat := by exact VG.Proof.MlDsa.X86_64.PkTr.pkTr_sat16 _ (.inl rfl))

theorem pkTr44_spSafe (V : Variant) : (Impl.MlDsa.X86_64.Fn.pkTr V.callee Spec.MlDsa.mlDsa44).all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKsCall_spSafe (pkTr_codeSp V.toPermutation (.inl rfl))

/-- `Spec.MlDsa.pkTr65Api`'s function as emitted with `V`'s permutation meets its contract in
constant time and returns without secret residue. -/
theorem pkTr65_scrubbed.body (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.pkTr.body V.callee Spec.MlDsa.mlDsa65) (Spec.MlDsa.pkTr65Api.contract X86_64.abi 32) 0 :=
  pkTr_scrubbed (api := Spec.MlDsa.pkTr65Api) V _
    { code := Impl.MlDsa.X86_64.PkTr.pkTr V.callee Spec.MlDsa.mlDsa65
      verified := Proof.MlDsa.X86_64.PkTr.pkTr65_verified V.toPermutation
      spSafe := pkTr_codeSp V.toPermutation (.inr (.inl rfl)) } rfl
    (VG.Proof.MlDsa.X86_64.Scrub.pkTrOut Spec.MlDsa.mlDsa65 _) rfl rfl rfl pkTr65_stub

/-- `Spec.MlDsa.pkTr65Api`'s function as emitted with `V`'s permutation, in its frame record, meets
its contract in constant time and returns without secret residue. -/
theorem pkTr65_scrubbed (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.pkTr V.callee Spec.MlDsa.mlDsa65) (Spec.MlDsa.pkTr65Api.contract X86_64.abi 48) 0 := by
  have hf := fill_facts (pkTr_fill V Spec.MlDsa.mlDsa65) pkTr65_stub
  exact goFramed_scrubKsCall (c := Impl.MlDsa.X86_64.PkTr.pkTr V.callee Spec.MlDsa.mlDsa65) (n := 32) (pkTr65_scrubbed.body V)
    (VG.Proof.MlDsa.X86_64.Scrub.pkTrOut Spec.MlDsa.mlDsa65 _) (pkTr_codeSp V.toPermutation (.inr (.inl rfl))) hf.1 (by decide) (Nat.le_refl _) hf.2
    (hsat := by exact VG.Proof.MlDsa.X86_64.PkTr.pkTr_sat16 _ (.inr (.inl rfl)))

theorem pkTr65_spSafe (V : Variant) : (Impl.MlDsa.X86_64.Fn.pkTr V.callee Spec.MlDsa.mlDsa65).all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKsCall_spSafe (pkTr_codeSp V.toPermutation (.inr (.inl rfl)))

/-- `Spec.MlDsa.pkTr87Api`'s function as emitted with `V`'s permutation meets its contract in
constant time and returns without secret residue. -/
theorem pkTr87_scrubbed.body (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.pkTr.body V.callee Spec.MlDsa.mlDsa87) (Spec.MlDsa.pkTr87Api.contract X86_64.abi 32) 0 :=
  pkTr_scrubbed (api := Spec.MlDsa.pkTr87Api) V _
    { code := Impl.MlDsa.X86_64.PkTr.pkTr V.callee Spec.MlDsa.mlDsa87
      verified := Proof.MlDsa.X86_64.PkTr.pkTr87_verified V.toPermutation
      spSafe := pkTr_codeSp V.toPermutation (.inr (.inr rfl)) } rfl
    (VG.Proof.MlDsa.X86_64.Scrub.pkTrOut Spec.MlDsa.mlDsa87 _) rfl rfl rfl pkTr87_stub

/-- `Spec.MlDsa.pkTr87Api`'s function as emitted with `V`'s permutation, in its frame record, meets
its contract in constant time and returns without secret residue. -/
theorem pkTr87_scrubbed (V : Variant) :
    VerifiedScrubbed target (Impl.MlDsa.X86_64.Fn.pkTr V.callee Spec.MlDsa.mlDsa87) (Spec.MlDsa.pkTr87Api.contract X86_64.abi 48) 0 := by
  have hf := fill_facts (pkTr_fill V Spec.MlDsa.mlDsa87) pkTr87_stub
  exact goFramed_scrubKsCall (c := Impl.MlDsa.X86_64.PkTr.pkTr V.callee Spec.MlDsa.mlDsa87) (n := 32) (pkTr87_scrubbed.body V)
    (VG.Proof.MlDsa.X86_64.Scrub.pkTrOut Spec.MlDsa.mlDsa87 _) (pkTr_codeSp V.toPermutation (.inr (.inr rfl))) hf.1 (by decide) (Nat.le_refl _) hf.2
    (hsat := by exact VG.Proof.MlDsa.X86_64.PkTr.pkTr_sat16 _ (.inr (.inr rfl)))

theorem pkTr87_spSafe (V : Variant) : (Impl.MlDsa.X86_64.Fn.pkTr V.callee Spec.MlDsa.mlDsa87).all (fun i => !isa.writesSp i) = true :=
  goFramed_spSafe <| scrubKsCall_spSafe (pkTr_codeSp V.toPermutation (.inr (.inr rfl)))

end

end VG.Proof.MlDsa.X86_64.FnScrub
