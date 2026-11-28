module

import VerifiedGarbage.Proof.Framework.X86.Wp

public import VerifiedGarbage.Proof.Argon2.X86.CompressLit
meta import VerifiedGarbage.Proof.Argon2.X86.CompressLit
public import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Argon2.X86.Compress
meta import VerifiedGarbage.Proof.Argon2.X86.Compress
import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.Sha256.X86.Lit
meta import VerifiedGarbage.Proof.Sha256.X86.Lit
public import VerifiedGarbage.Proof.Framework.TacticTemplate
public meta import VerifiedGarbage.Proof.Framework.TacticTemplate
import VerifiedGarbage.Proof.Argon2.Permutation
meta import VerifiedGarbage.Proof.Argon2.Permutation
import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Blake2.X86.CompressB.Body
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Bswap
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.X86.CallWith
import VerifiedGarbage.Proof.Framework.X86.Lit
import VerifiedGarbage.Proof.Framework.X86.Mmx
import VerifiedGarbage.Proof.Framework.X86.RegUpd
import VerifiedGarbage.Proof.Sha256.Stream
import VerifiedGarbage.Proof.Sha256.X86.Compress
import VerifiedGarbage.Proof.Sha512.Spec
meta import VerifiedGarbage.Proof.Blake2.X86.CompressB.Body
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Bswap
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.X86.CallWith
meta import VerifiedGarbage.Proof.Framework.X86.Lit
meta import VerifiedGarbage.Proof.Framework.X86.Mmx
meta import VerifiedGarbage.Proof.Framework.X86.RegUpd
meta import VerifiedGarbage.Proof.Sha256.Stream
meta import VerifiedGarbage.Proof.Sha256.X86.Compress
meta import VerifiedGarbage.Proof.Sha512.Spec
public import VerifiedGarbage.Proof.Argon2.Contract

@[expose] public section

section

/-!
# Argon2 compression on x86 (32-bit): the whole function

`correct`: the prologue, the initialization, the rows and columns and the
epilogue, with the calling convention's obligations.
-/

namespace VG.Proof.Argon2.X86

open VG VG.X86 VG.Spec.Argon2
open VG.Impl.Argon2.X86 (prologue initWord finishWord epilogue savedOff)
open VG.Proof.Sha512.X86 (Acc rd64 ea_of)
open VG.Proof.Sha256.X86.Stream (contains_addr wp_movm)

section
variable {B : BitVec 32} (hfit : B.toNat + 4096 ≤ 2 ^ 32)
include hfit

theorem permR_sub : Region.Sub (permR B) ⟨B.setWidth 64, 4096⟩ := by
  show Region.Sub ⟨addr B 1024, 1024⟩ _
  rw [addr_off hfit (by decide)]
  exact Offset.sub_base _ (by decide)

/-- A word of `scratch` outside the permuted block is unchanged by its writes. -/
theorem outside_perm {m m' : Mem} (hf : Frame [permR B] m m') {d : Nat} (hd : d + 4 ≤ 4096)
    (ho : d + 4 ≤ 1024 ∨ 2048 ≤ d) : m'.readW (addr B d) 32 = m.readW (addr B d) 32 := by
  refine hf.readW (r := ⟨addr B d, 4⟩) (Region.contains_self _ _) ?_ (by decide)
  simp only [List.mem_singleton, forall_eq]
  show Region.Disjoint _ ⟨addr B 1024, 1024⟩
  rw [addr_off hfit (by omega_using [hd]), addr_off hfit (by decide)]
  exact Offset.disjoint _ (by omega_using [ho]) (by omega_using [hd]) (by omega_using [])

theorem low_perm {m m' : Mem} (hf : Frame [permR B] m m') : blk m' B 0 = blk m B 0 := by
  apply Vector.ext
  intro j hj
  simp only [blk, Vector.getElem_ofFn, rd64]
  rw [outside_perm hfit hf (by omega_using [hj]) (by omega_using [hj]), outside_perm hfit hf (by omega_using [hj]) (by omega_using [hj])]

end

theorem words_zero {m : Mem} {B : BitVec 32} {f : Nat → BitVec 32} (h : Words m B 0 f 256) :
    blk m B 0 = ofWords f := blk_of_words fun i hi => h i hi

/-- One cursor value per permutation. Moving the cursor changes the encoded
addresses by the same amount as moving to the next row or column. -/
private theorem permute_cursor_eq (stride : Nat) (index : Fin 8 → Fin 16 → Fin 128)
    (move : ∀ i j, 8 * (index i j).val = 8 * (index 0 j).val + stride * i.val) (i : Fin 8) :
    Impl.Argon2.X86.permuteAt (index i) (stride * i.val) = Impl.Argon2.X86.permuteAt (index 0) := by
  have off (j : Fin 16) : Impl.Argon2.X86.wOff (index i j).val - stride * i.val =
      Impl.Argon2.X86.wOff (index 0 j).val := by
    simp only [Impl.Argon2.X86.wOff]
    rw [move i j, ← Nat.add_assoc, Nat.add_sub_cancel]
  simp only [Impl.Argon2.X86.permuteAt, Impl.Argon2.X86.gbAt, off, Nat.sub_zero]

private theorem permutationLoop_ok {s₀ s : State} (hp : Pre s₀)
    (hs : At (scr s₀) 0 s) (hrd : s.rd = s₀.rd) (hw : Frame [outR s₀, scrR s₀] s₀.mem s.mem)
    {stride : Nat} (hstride : 0 < stride) (hstride' : stride ≤ 128)
    (index : Fin 8 → Fin 16 → Fin 128) (injective : ∀ i, Function.Injective (index i))
    (move : ∀ i j, 8 * (index i j).val = 8 * (index 0 j).val + stride * i.val)
    (esp : s.gpr .esp = esp₀ s₀) :
    WP isa (Impl.Argon2.X86.permutationLoop stride (index 0)) s
      (Step (scr s₀) s ((List.finRange 8).foldl (fun b i => Spec.Argon2.permuteAt (index i) b)
        (working s.mem (scr s₀)))) := by
  let B := scr s₀
  let step := fun b i => Spec.Argon2.permuteAt (index i) b
  let result := (List.finRange 8).foldl step (working s.mem B)
  let Inv := fun (i : Nat) (t : State) => At B (stride * i) t ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
    (∀ r, r ≠ Reg.esi → r ∉ temps → t.gpr r = s.gpr r) ∧ Frame [permR B] s.mem t.mem ∧
    ((List.finRange 8).drop i).foldl step (working t.mem B) = result
  have init : Inv 0 s := ⟨by simpa only [Nat.mul_zero] using hs, rfl, rfl, fun _ _ _ => rfl,
    Frame.refl _ _, by rfl⟩
  have lim : stride * 8 ≤ 1024 := Nat.mul_le_mul_right 8 hstride'
  have permSub : ∀ r ∈ [permR B], ∃ q ∈ [outR s₀, scrR s₀], Region.Sub r q := by
    intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    exact ⟨scrR s₀, by simp, permR_sub hp.scr_fits⟩
  unfold Impl.Argon2.X86.permutationLoop
  refine WP.seq (WP.mono (Q := Inv 8) (WP.loop (M := isa) (Q := Inv 8) (fun fuel t => ∃ i < 8, fuel = 8 - i ∧ Inv i t)
    ?_ 8 s ⟨0, by decide, rfl, init⟩) fun t ht => ?_)
  · rintro fuel t ⟨i, hi, hfuel, atT, rdT, wrT, regsT, frT, valT⟩
    let j : Fin 8 := ⟨i, hi⟩
    have bound : stride * i ≤ 1024 := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt hi)) lim
    refine WP.seq (WP.mono (Q := Step B t (step (working t.mem B) j)) ?_ fun p pStep => ?_)
    · rw [← permute_cursor_eq stride index move j]
      exact permuteAt_ok hp.scr_fits bound (index j) (injective j) atT
    have espP : p.gpr .esp = esp₀ s₀ := by
      rw [pStep.keep.gpr _ (by decide), regsT _ (by decide) (by decide), esp]
    have frP : Frame [permR B] s.mem p.mem := frT.trans pStep.frame
    have argP : p.mem.readW (addr (esp₀ s₀) 16) 32 = B :=
      hp.arg_frame (hw.trans (frP.sub permSub)) (by decide) (by decide)
    refine X86.Wp.wp_addi fun p₁ u₁ => X86.Wp.wp_mov fun p₂ u₂ => X86.Wp.wp_subi fun p₃ u₃ _ _ => ?_
    have cursor : p₁.gpr .esi = B + BitVec.ofNat 32 (stride * (i + 1)) := by
      rw [u₁.gpr, pStep.keep.esi, atT.1, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    have eax : p₃.gpr .eax = B + BitVec.ofNat 32 (stride * (i + 1)) - BitVec.ofNat 32 (8 * stride) := by
      rw [u₃.gpr, u₂.gpr, cursor]
    have rdP₃ : p₃.rd = s.rd := by rw [u₃.rd, u₂.rd, u₁.rd, pStep.keep.rd, rdT]
    have memP₃ : p₃.mem = p.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
    have espP₃ : p₃.gpr .esp = esp₀ s₀ := by
      rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), espP]
    refine wp_movm (ea_of espP₃ 16) (hp.in_arg (rdP₃.trans hrd) (by decide) (by decide)) fun p₄ u₄ =>
      X86.Wp.wp_cmp fun u flags _ zf => WP.block_nil ?_
    have ecx : p₄.gpr .ecx = B := by rw [u₄.gpr, memP₃, argP]
    have eax : p₄.gpr .eax = B + BitVec.ofNat 32 (stride * (i + 1)) - BitVec.ofNat 32 (8 * stride) :=
      (u₄.other _ (by decide)).trans eax
    have preserved : ∀ r, r ≠ .esi → r ∉ temps → u.gpr r = s.gpr r := by
      intro r hesi ht
      have heax : r ≠ .eax := fun h => ht (h ▸ by decide)
      have hecx : r ≠ .ecx := fun h => ht (h ▸ by decide)
      rw [flags.gpr, u₄.other _ hecx, u₃.other _ heax, u₂.other _ heax, u₁.other _ hesi,
        pStep.keep.gpr _ ht, regsT _ hesi ht]
    have uMem : u.mem = p.mem := flags.mem.trans (u₄.mem.trans memP₃)
    have uAt : At B (stride * (i + 1)) u :=
      ⟨by rw [flags.gpr, u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), cursor],
        by rw [flags.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, pStep.keep.wr]; exact atT.2⟩
    have tail : ((List.finRange 8).drop (i + 1)).foldl step (working u.mem B) = result := by
      have hlt : i < (List.finRange 8).length := by simpa using hi
      have hj : (List.finRange 8)[i] = j := by apply Fin.ext; simp [j]
      rw [List.drop_eq_getElem_cons hlt, List.foldl_cons, hj] at valT
      rw [uMem, pStep.working]
      exact valT
    have inv : Inv (i + 1) u := ⟨uAt, flags.rd.trans (u₄.rd.trans rdP₃),
      by rw [flags.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, pStep.keep.wr, wrT], preserved, uMem ▸ frP, tail⟩
    by_cases done : i + 1 = 8
    · have zv : u.zf = some true := by
        rw [zf, eax, ecx, done, Nat.mul_comm stride 8,
          show B + BitVec.ofNat 32 (8 * stride) - BitVec.ofNat 32 (8 * stride) - B = 0 by bv_omega]
        rfl
      exact .inl ⟨by change u.zf.map (!·) = _; rw [zv]; rfl, done ▸ inv⟩
    · have ine : stride * (i + 1) ≠ 8 * stride := by
        rw [Nat.mul_comm 8 stride]
        exact fun eq => done (Nat.eq_of_mul_eq_mul_left hstride eq)
      have bne : BitVec.ofNat 32 (stride * (i + 1)) ≠ BitVec.ofNat 32 (8 * stride) := by
        intro eq
        have e := congrArg BitVec.toNat eq
        have h1 : stride * (i + 1) < 2 ^ 32 := by
          exact Nat.lt_of_le_of_lt
            (Nat.le_trans (Nat.mul_le_mul_left stride (show i + 1 ≤ 8 by omega_using [hi])) lim)
            (by decide)
        have h2 : 8 * stride < 2 ^ 32 := by rw [Nat.mul_comm]; omega_using [lim]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at e
        exact ine e
      have zv : u.zf = some false := by
        rw [zf, eax, ecx]
        have h : B + BitVec.ofNat 32 (stride * (i + 1)) - BitVec.ofNat 32 (8 * stride) - B ≠ 0 := by
          intro eq
          exact bne (by bv_omega)
        simpa only [beq_eq_false_iff_ne, Option.some.injEq] using h
      exact .inr ⟨by change u.zf.map (!·) = _; rw [zv]; rfl, 8 - (i + 1),
        by omega_using [hi, hfuel], i + 1, by omega_using [hi, done], rfl, inv⟩
  · obtain ⟨atT, rdT, wrT, regsT, frT, valT⟩ := ht
    refine X86.Wp.wp_subi fun u cursor _ _ => WP.block_nil ?_
    have esiU : u.gpr .esi = s.gpr .esi := by
      rw [cursor.gpr, atT.1, Nat.mul_comm stride 8, hs.1]
      change B + BitVec.ofNat 32 (8 * stride) - BitVec.ofNat 32 (8 * stride) = B + 0#32
      bv_omega
    refine ⟨⟨fun r ht => ?_, cursor.rd.trans rdT, cursor.wr.trans wrT⟩, ?_, cursor.mem ▸ frT⟩
    · by_cases hr : r = .esi
      · exact hr ▸ esiU
      · exact (cursor.other _ hr).trans (regsT r hr ht)
    · rw [cursor.mem]
      have hd : (List.finRange 8).drop 8 = [] := by decide
      rw [hd, List.foldl_nil] at valT
      exact valT

theorem correct {s₀ : State} (hp : Pre s₀) :
    WP isa Impl.Argon2.X86.compress s₀ fun t => abiPreserved s₀ t ∧ compressX86.post s₀ t := by
  have fits := hp.scr_fits
  unfold Impl.Argon2.X86.compress Impl.Argon2.X86.rounds
  refine WP.seq (WP.block_append ((prologue_ok hp).mono fun s₁ h₁ =>
    (init_ok hp h₁ 256 (Nat.le_refl _)).mono fun s₂ h₂ => ?_))
  have A₂ : At (scr s₀) 0 s₂ := ⟨by simpa using h₂.esi, hp.acc h₂.wr⟩
  have esp₂ : s₂.gpr .esp = esp₀ s₀ := h₂.regs _ (by decide) (by decide) (by decide) (by decide)
  have fr : ∀ r ∈ [permR (scr s₀)], ∃ q ∈ [outR s₀, scrR s₀], Region.Sub r q := by
    intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    exact ⟨scrR s₀, by simp, permR_sub fits⟩
  refine WP.seq (WP.seq ((permutationLoop_ok hp A₂ h₂.rd h₂.frame (by decide) (by decide) rowIndex
    Proof.Argon2.rowIndex_injective (fun i j => by simp [rowIndex]; omega_arith) esp₂).mono fun s₃ st₃ =>
      (permutationLoop_ok hp (A₂.of_step st₃) (st₃.keep.rd.trans h₂.rd) (h₂.frame.trans (st₃.frame.sub fr))
        (by decide) (by decide) colIndex Proof.Argon2.colIndex_injective
        (fun i j => by simp [colIndex]; omega_arith) ((st₃.keep.gpr _ (by decide)).trans esp₂)).mono
          fun s₄ st₄ => ?_))
  have k₄ := st₃.keep.trans st₄.keep
  have pf : Frame [permR (scr s₀)] s₂.mem s₄.mem := st₃.frame.trans st₄.frame
  have f₄ : Frame [outR s₀, scrR s₀] s₀.mem s₄.mem :=
    h₂.frame.trans (pf.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨scrR s₀, by simp, permR_sub fits⟩)
  have g₄ : ∀ r, r ≠ .eax → r ≠ .esi → r ≠ .ecx → r ≠ .edx → s₄.gpr r = s₀.gpr r := fun r h0 h6 h1 h2 =>
    (k₄.gpr r (by simp [temps, h0, h1, h2])).trans (h₂.regs r h0 h6 h1 h2)
  have sp₄ : s₄.gpr .esp = esp₀ s₀ := g₄ _ (by decide) (by decide) (by decide) (by decide)
  unfold epilogue
  simp only [List.cons_append]
  refine wp_movm (ea_of sp₄ 12) (by rw [k₄.rd, k₄.wr, h₂.rd, h₂.wr]; exact hp.in_arg rfl (by omega_using []) (by omega_using []))
    fun s₅ u₅ => ?_
  have h₅ : FinInv s₀ s₄ s₅ 0 :=
    ⟨by rw [u₅.other _ (by decide), k₄.esi, h₂.esi], by rw [u₅.gpr, hp.arg_frame f₄ (by omega_using []) (by omega_using [])]; rfl,
      fun r _ h1 => u₅.other r h1, by rw [u₅.rd, k₄.rd, h₂.rd], by rw [u₅.wr, k₄.wr, h₂.wr],
      by rw [u₅.mem]; exact Frame.refl _ _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  refine WP.block_append ((finish_ok hp h₅ 256 (Nat.le_refl _)).mono fun s₆ h₆ => ?_)
  refine wp_movm (ea_of h₆.esi savedOff) (hp.in_scr h₆.wr (by decide)) fun t u => WP.block_nil ?_
  have ft : Frame [outR s₀, scrR s₀] s₀.mem t.mem := by
    rw [u.mem]
    exact f₄.trans (h₆.frame.mono fun r hr => by simp only [List.mem_singleton] at hr; simp [hr])
  have gt : ∀ r, r ≠ .eax → r ≠ .esi → r ≠ .ecx → r ≠ .edx → t.gpr r = s₀.gpr r := fun r h0 h6 h1 h2 => by
    rw [u.other r h6, h₆.regs r h0 h1, g₄ r h0 h6 h1 h2]
  refine ⟨⟨fun r hr => ?_, ?_⟩, ?_⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact gt _ (by decide) (by decide) (by decide) (by decide)
    · rw [u.gpr, hp.scr_frame h₆.frame (by decide), outside_perm fits pf (by decide) (by decide)]
      exact h₂.saved
    · exact gt _ (by decide) (by decide) (by decide) (by decide)
    · exact gt _ (by decide) (by decide) (by decide) (by decide)
    · exact gt _ (by decide) (by decide) (by decide) (by decide)
  · refine ft.readW (r := retR s₀) (Region.contains_self _ _) ?_ (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hp.ret_out, hp.ret_scr⟩
  · -- The output.
    have R₂ : blk s₂.mem (scr s₀) 0 = ofWords (xy s₀) := words_zero h₂.low
    have W₂ : working s₂.mem (scr s₀) = ofWords (xy s₀) := by
      rw [working_eq]; exact blk_of_words fun i hi => h₂.high i hi
    have X : xorBlock (blockAt s₀.mem ((xp s₀).setWidth 64)) (blockAt s₀.mem ((yp s₀).setWidth 64)) =
        ofWords (xy s₀) := by
      rw [blockAt_eq hp.x_fits, blockAt_eq hp.y_fits,
        blk_of_words (f := fun i => s₀.mem.readW (addr (xp s₀) (4 * i)) 32)
          (fun i _ => by rw [Nat.zero_add]),
        blk_of_words (f := fun i => s₀.mem.readW (addr (yp s₀) (4 * i)) 32)
          (fun i _ => by rw [Nat.zero_add]), xor_words]
      rfl
    have O : blk t.mem (op s₀) 0 = xorBlock (working s₄.mem (scr s₀)) (blk s₄.mem (scr s₀) 0) := by
      rw [u.mem, words_zero h₆.out, working_eq,
        blk_of_words (f := fun i => s₄.mem.readW (addr (scr s₀) (1024 + 4 * i)) 32) (fun _ _ => rfl),
        blk_of_words (f := fun i => s₄.mem.readW (addr (scr s₀) (4 * i)) 32)
          (fun i _ => by rw [Nat.zero_add]), xor_words]
      rfl
    show blockAt t.mem ((op s₀).setWidth 64) = _
    rw [blockAt_eq hp.out_fits, O, low_perm fits pf, R₂, st₄.working, st₃.working, W₂, ← X]
    simp only [compress]

end VG.Proof.Argon2.X86

end

/-!
# Argon2 compression on x86 (32-bit): verified

Constant time, and the proof against `compressX86`.
-/

namespace VG.Proof.Argon2.X86

open VG VG.X86 VG.Spec.Argon2

/-! ## Constant time -/

/-- The taint analysis starts with the stack arguments public. It knows
nothing of the writable regions: the code never reads back a public value
from them, and tracking their public bytes would cost the kernel at every
store. -/
def τ₀ : VG.X86.Taint.T := { regs := .ofList [.esp], flags := false, argLen := 20 }

theorem wf₀ {s : State} (hp : Pre s) : VG.X86.Taint.Wf τ₀ s := by
  have hs := hp.esp_fits
  refine VG.X86.Taint.Wf.entry rfl rfl ⟨fun h => (h rfl).elim, fun _ h => (List.not_mem_nil h).elim,
    fun _ h => (List.not_mem_nil h).elim, fun _ => ⟨hs, ?_⟩, fun _ h => (List.not_mem_nil h).elim⟩
  simp only [hp.wr, List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl)
  · exact VG.X86.Taint.frame_disjoint (n := 16) (by omega) hp.ret_out hp.arg_out
  · exact VG.X86.Taint.frame_disjoint (n := 16) (by omega) hp.ret_scr hp.arg_scr

theorem agree₀ {s₁ s₂ : State} (h₁ : compressX86.pre s₁) (h₂ : compressX86.pre s₂)
    (hpub : compressX86.pub s₁ s₂) : VG.X86.Taint.Agree τ₀ s₁ s₂ := by
  obtain ⟨hesp, ha⟩ := hpub
  have hp₁ := pre_of _ h₁; have hp₂ := pre_of _ h₂
  refine ⟨⟨fun r hr => ?_, fun h => nomatch h⟩, fun h => (h rfl).elim, wf₀ hp₁, wf₀ hp₂,
    VG.X86.Taint.slotsOk_empty, VG.X86.Taint.slotsAgree_empty, fun _ => hesp,
    fun k h4 hk => ?_⟩
  · simp only [τ₀, RegSet.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; exact hesp
  · simp only [τ₀] at hk
    rw [show VG.X86.Taint.depth τ₀.stk = 0 from rfl, Nat.zero_add]
    rw [VG.X86.Taint.argByte_eq (by have := hp₁.esp_fits; omega) h4 hk,
      VG.X86.Taint.argByte_eq (by have := hp₂.esp_fits; omega) h4 hk,
      Mem.readW_byte s₁.mem _ (Nat.mod_lt _ (by omega_using [])), Mem.readW_byte s₂.mem _ (Nat.mod_lt _ (by omega_using []))]
    exact congrArg _ (ha _ (by omega_using [hk]))

theorem compress_ct : ConstantTime isa compressX86.pre compressX86.pub Impl.Argon2.X86.compress :=
  VG.Taint.constantTime (A := taint) τ₀ (fun _ _ h₁ h₂ hpub => agree₀ h₁ h₂ hpub) (by taint_decide)

/-! ## A state satisfying the precondition -/

/-- Memory holding the arguments `0x1000, 0x1400, 0x2000, 0x3000` at `0x5004`. -/
def satMem : Mem := fun a =>
  if a = 0x5005 then 0x10 else if a = 0x5009 then 0x14 else if a = 0x500D then 0x20 else
  if a = 0x5011 then 0x30 else 0

def satState : State where
  gpr r := match r with
    | .esp => 0x5000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem := satMem
  rd := [⟨0x1000, 1024⟩, ⟨0x1400, 1024⟩, ⟨0x5004, 16⟩]
  wr := [⟨0x2000, 1024⟩, ⟨0x3000, 4096⟩]

theorem sat_pre : compressX86.pre satState := by
  have a0 : arg satState 0 = 0x1000 := by decide
  have a1 : arg satState 1 = 0x1400 := by decide
  have a2 : arg satState 2 = 0x2000 := by decide
  have a3 : arg satState 3 = 0x3000 := by decide
  have e : argAddr satState 0 = 0x5004 := by decide
  simp only [compressX86, a0, a1, a2, a3, e]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide,
    by decide⟩ <;>
  exact Region.disjoint_of_sep (by decide)

theorem compress_verified : Verified X86.target Impl.Argon2.X86.compress compressX86 :=
  ⟨fun s hs => correct (pre_of s hs), compress_ct, ⟨satState, sat_pre⟩⟩

end VG.Proof.Argon2.X86
