module

-- separate module: the indices and the prologue, which `ForsSign` does not rebuild when it changes

public import VerifiedGarbage.Proof.SlhDsa.X86_64.ForsMain
public import VerifiedGarbage.Proof.SlhDsa.X86_64.ForsIdx
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA (SHAKE) on x86-64: `forsSign`, its prologue and epilogue

The prologue and the epilogue of `forsSign` and `forsPk`; their indices are
`ForsIdx.lean`'s.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Fors

open VG VG.X86_64
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Impl.SlhDsa.X86_64.Fors

/-! ## The prologue and the epilogue -/

theorem oSave2 (i : Nat) : Layout.oSave 2 i = 2656 + 8 * i := rfl

/-- After the prologue. -/
structure ProP (s t : State) : Prop where
  bx : t.gpr .rbx = s.gpr .rdi
  r14 : t.gpr .r14 = s.gpr .rsi
  r12 : t.gpr .r12 = s.gpr .rdx
  bp : t.gpr .rbp = at' (s.gpr .rdi) Layout.oDigest
  r15 : t.gpr .r15 = at' (s.gpr .rdi) Layout.oMsg
  sp : t.gpr .rsp = s.gpr .rsp
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  mx : t.mxcsr = s.mxcsr
  saved : ∀ i < 6, t.mem.readW (at' (s.gpr .rdi) (Layout.oSave 2 i)) 64 = s.gpr (Impl.SlhDsa.X86_64.savedRegs.getD i .rbx)
  frame : Frame [⟨at' (s.gpr .rdi) (Layout.oSave 2 0), 48⟩] s.mem t.mem

theorem pro_ok {s : State} (hw : (⟨s.gpr .rdi, 2 ^ 16⟩ : Region) ∈ s.wr) :
    WP isa (.block pro) s (ProP s) := by
  have hc : ∀ j < 6, Region.Contains ⟨at' (s.gpr .rdi) (Layout.oSave 2 0), 48⟩ (at' (s.gpr .rdi) (2656 + 8 * j)) 8 :=
    fun j hj => by
      rw [oSave2, show at' (s.gpr .rdi) (2656 + 8 * j) = at' (s.gpr .rdi) (2656 + 8 * 0) + BitVec.ofNat 64 (8 * j) by
        rw [Levels.add_add]]
      exact Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj])
  refine WP.mono_mx (by rfl) (Q := fun t => t.mxcsr = s.mxcsr → ProP s t) ?_ fun _ h hm => h hm
  unfold pro
  refine WP.block_append (WP.mono (Levels.wp_rangeMap (P := fun j t => t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      (∀ i < j, t.mem.readW (at' (s.gpr .rdi) (Layout.oSave 2 i)) 64 = s.gpr (Impl.SlhDsa.X86_64.savedRegs.getD i .rbx)) ∧
      Frame [⟨at' (s.gpr .rdi) (Layout.oSave 2 0), 48⟩] s.mem t.mem) 6
    ⟨rfl, rfl, rfl, fun _ h => absurd h (by omega_using []), Frame.refl _ _⟩ fun j hj t ⟨g, r, w, sv, f⟩ => ?_) fun t ht => ?_)
  · refine Proof.Sha3.X86_64.wp_store (a := at' (s.gpr .rdi) (Layout.oSave 2 j)) (by rw [Proof.Sha3.X86_64.ea_at, g]) (by
      rw [w, oSave2]; exact Levels.in_scr hw (by omega_using [hj])) fun t' g' m' r' w' => WP.block_nil ?_
    refine ⟨by rw [g', g], by rw [r', r], by rw [w', w], fun i hi => ?_, ?_⟩
    · rw [m']
      by_cases e : i = j
      · subst e; rw [Mem.readW_writeW_self64, g]
      · rw [Mem.readW_writeW_sep (Offset.sep _ (by rw [oSave2, oSave2]; omega_using [e, hi, hj]) (by rw [oSave2]; omega_using [hi, hj])
          (by rw [oSave2]; omega_using [hj])) (by decide), sv i (by omega_using [hi, e])]
    · rw [m']
      exact f.writeW (List.mem_singleton_self _) _ (by rw [oSave2]; exact hc j hj)
  obtain ⟨g, r, w, sv, f⟩ := ht
  refine Proof.Sha3.X86_64.wp_mov fun t₁ u₁ => Proof.Sha3.X86_64.wp_mov fun t₂ u₂ => Proof.Sha3.X86_64.wp_mov fun t₃ u₃ =>
    Proof.Sha3.X86_64.wp_mov fun t₄ u₄ => Proof.Sha3.X86_64.wp_addi fun t₅ u₅ => Proof.Sha3.X86_64.wp_mov fun t₆ u₆ =>
    Proof.Sha3.X86_64.wp_addi fun t₇ u₇ => WP.block_nil fun hmx => ?_
  have hm : t₇.mem = t.mem := by rw [u₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by rw [u₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd, r],
    by rw [u₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr, w], hmx, fun i hi => by rw [hm]; exact sv i hi, by rw [hm]; exact f⟩
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, g]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), g]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), g]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.gpr, u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), g, Levels.sx_ofNat (by decide)]
  · rw [u₇.gpr, u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), g, Levels.sx_ofNat (by decide)]
  · rw [u₇.other _ (by decide), u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide),
      u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), g]

/-- The epilogue: the callee-saved registers from frame 2. -/
theorem restore_ok {σ t : State} {S : Addr} (hbx : t.gpr .rbx = S) (hw : (⟨S, 2 ^ 16⟩ : Region) ∈ t.wr)
    (hsv : ∀ i < 6, t.mem.readW (at' S (Layout.oSave 2 i)) 64 = σ.gpr (Impl.SlhDsa.X86_64.savedRegs.getD i .rbx))
    (hsp : t.gpr .rsp = σ.gpr .rsp) {Q : State → Prop}
    (k : ∀ t', t'.mem = t.mem → t'.mxcsr = t.mxcsr → t'.rd = t.rd → t'.wr = t.wr → (∀ r ∈ calleeSaved, t'.gpr r = σ.gpr r) → Q t') :
    WP isa (.block (Impl.SlhDsa.X86_64.restoreRegs 2)) t Q := by
  have hin : ∀ (u : State), u.rd = t.rd → u.wr = t.wr → ∀ i < 6, InRegions (u.rd ++ u.wr) (at' S (Layout.oSave 2 i)) 8 :=
    fun u hr hw' i hi => by rw [hr, hw']; exact Levels.in_scr' hw (by rw [oSave2]; omega_using [hi])
  refine WP.mono_mx rfl (Q := fun u => u.mxcsr = t.mxcsr → Q u) ?_ fun _ h hm => h hm
  rw [show Impl.SlhDsa.X86_64.restoreRegs 2 = [Instr.mov .r15 (.mem (Impl.Sha3.X86_64.at_ .rbx (Layout.oSave 2 5))),
    .mov .r14 (.mem (Impl.Sha3.X86_64.at_ .rbx (Layout.oSave 2 4))), .mov .r13 (.mem (Impl.Sha3.X86_64.at_ .rbx (Layout.oSave 2 3))),
    .mov .r12 (.mem (Impl.Sha3.X86_64.at_ .rbx (Layout.oSave 2 2))), .mov .rbp (.mem (Impl.Sha3.X86_64.at_ .rbx (Layout.oSave 2 1))),
    .mov .rbx (.mem (Impl.Sha3.X86_64.at_ .rbx (Layout.oSave 2 0)))] from rfl]
  refine Proof.Sha3.X86_64.wp_movm (by rw [Proof.Sha3.X86_64.ea_at, hbx]) (hin t rfl rfl 5 (by decide)) fun t₁ u₁ => ?_
  refine Proof.Sha3.X86_64.wp_movm (by rw [Proof.Sha3.X86_64.ea_at, u₁.other _ (by decide), hbx]) (hin _ u₁.rd u₁.wr 4 (by decide)) fun t₂ u₂ => ?_
  refine Proof.Sha3.X86_64.wp_movm (by rw [Proof.Sha3.X86_64.ea_at, u₂.other _ (by decide), u₁.other _ (by decide), hbx])
    (hin _ (by rw [u₂.rd, u₁.rd]) (by rw [u₂.wr, u₁.wr]) 3 (by decide)) fun t₃ u₃ => ?_
  refine Proof.Sha3.X86_64.wp_movm (by rw [Proof.Sha3.X86_64.ea_at, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), hbx])
    (hin _ (by rw [u₃.rd, u₂.rd, u₁.rd]) (by rw [u₃.wr, u₂.wr, u₁.wr]) 2 (by decide)) fun t₄ u₄ => ?_
  refine Proof.Sha3.X86_64.wp_movm (by rw [Proof.Sha3.X86_64.ea_at, u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide),
      u₁.other _ (by decide), hbx])
    (hin _ (by rw [u₄.rd, u₃.rd, u₂.rd, u₁.rd]) (by rw [u₄.wr, u₃.wr, u₂.wr, u₁.wr]) 1 (by decide)) fun t₅ u₅ => ?_
  refine Proof.Sha3.X86_64.wp_movm (by rw [Proof.Sha3.X86_64.ea_at, u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), hbx])
    (hin _ (by rw [u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd]) (by rw [u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]) 0 (by decide))
    fun t₆ u₆ => WP.block_nil fun hmx => ?_
  have hm₁ : t₁.mem = t.mem := u₁.mem
  have hm₂ : t₂.mem = t.mem := by rw [u₂.mem, hm₁]
  have hm₃ : t₃.mem = t.mem := by rw [u₃.mem, hm₂]
  have hm₄ : t₄.mem = t.mem := by rw [u₄.mem, hm₃]
  have hm₅ : t₅.mem = t.mem := by rw [u₅.mem, hm₄]
  refine k t₆ (by rw [u₆.mem, hm₅]) hmx (by rw [u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₂.rd, u₁.rd])
    (by rw [u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₂.wr, u₁.wr]) fun r hr => ?_
  simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [u₆.gpr, hm₅]; exact hsv 0 (by decide)
  · rw [u₆.other _ (by decide), u₅.gpr, hm₄]; exact hsv 1 (by decide)
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.other _ (by decide), hsp]
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr, hm₃]; exact hsv 2 (by decide)
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, hm₂]
    exact hsv 3 (by decide)
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₂.gpr, hm₁]
    exact hsv 4 (by decide)
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₂.other _ (by decide), u₁.gpr]
    exact hsv 5 (by decide)

end VG.Proof.SlhDsa.X86_64.Fors
