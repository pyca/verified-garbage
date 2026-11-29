module

public import VerifiedGarbage.Proof.Aes.Rounds
public import VerifiedGarbage.Proof.Aes.RISCV64.Blocks
public import VerifiedGarbage.Spec.Aes.Contract
public import VerifiedGarbage.Proof.Framework.RISCV64.Taint
import VerifiedGarbage.Proof.Aes.RISCV64.Chain
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Aes.RISCV64.CodeLit
import VerifiedGarbage.Proof.Framework.RISCV64.TaintMono
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Aes.RISCV64.Blocks
meta import VerifiedGarbage.Proof.Aes.RISCV64.CodeLit
meta import VerifiedGarbage.Proof.Framework.RISCV64.TaintMono
meta import VerifiedGarbage.Proof.Framework.RISCV64.Taint
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Spec.Aes.Contract
meta import VerifiedGarbage.TCB.RISCV64.Target

/-!
# AES on whole blocks on RISC-V: `Verified`

Correctness (`Blocks.lean`), constant time (by taint tracking,
`taint_decide`: only the pointers, `rounds`, `n` and what is computed from
them reach addresses and branches), and a state satisfying the
precondition, against `Proof.Aes.blocksRISCV64`, then moved to the shared
contracts of `Spec/Aes/Contract.lean`.
-/

@[expose] public section

namespace VG.Proof.Aes.RISCV64

open VG VG.RISCV64 VG.Impl.Aes.RISCV64 VG.Proof.Aes VG.RISCV64.Straight

private theorem encrypt4Blocks_ok : BlockCryptOk encrypt4Blocks Spec.Aes.cipher := by
  intro s X R w S hp hin
  let a := wordAddr (s.gpr sb) raSlot
  have hal : a.toNat % 8 = 0 := wordAddr_al hp.scr.al raSlot (by decide)
  have hw : InRegions s.wr a 8 := ⟨_, hp.scr.wr, hp.scr.contains (by decide) (by decide)⟩
  have hR : R ≤ 14 := by rcases hp.rounds with h | h | h <;> omega
  unfold encrypt4Blocks
  refine WP.seq (Steps.wp_sd (by decide) rfl hal hw fun u su => WP.block_nil ?_)
  have f₁ : Frame [⟨a, 8⟩] s.mem u.mem := by
    rw [su.mem]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have hp₁ : EncPre u X R w := by
    refine ⟨hp.scr.congr su.wr (congrFun su.gpr _), ?_, hp.rounds, ?_, ?_⟩
    · rw [su.gpr]
      apply masks_frame f₁ _ hp.masks
      intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      exact ⟨Offset.disjoint _ (by decide) (by decide) (by decide),
        Offset.disjoint _ (by decide) (by decide) (by decide)⟩
    · rw [su.gpr, hp.k0]
    · rw [su.gpr, hp.k0]
      have keys := hp.keys
      rw [hp.k0] at keys
      refine keysAt_frame hR f₁ (fun r hr => ?_) keys
      simp only [List.mem_singleton] at hr
      subst r
      exact Offset.disjoint _ (by decide) (by decide) (by decide)
  have same : Q u = Q s := funext fun j => congrFun su.gpr (q j)
  have hin₁ : InRel (Q u) S := same ▸ hin
  refine WP.seq (WP.mono (encrypt4Call_ok hp₁ hin₁) fun v ⟨cv, result⟩ => ?_)
  have vbase : v.gpr sb = s.gpr sb := (cv.keep sb (by decide) (by decide)).trans (congrFun su.gpr _)
  have f₂ := cv.frame
  rw [su.gpr] at f₂
  have saved : v.mem.readW a 64 = s.gpr .ra := by
    rw [slot_kept f₂ (k := raSlot) (by decide) (by decide), su.mem, Mem.readW_writeW_self64]
  have hr : InRegions (v.rd ++ v.wr) a 8 := by
    rw [cv.wr, su.wr]
    rcases hw with ⟨r, hmem, hc⟩
    exact ⟨r, List.mem_append_right _ hmem, hc⟩
  refine Steps.wp_ld (by decide) (by rw [vbase]) hal hr fun t vt => WP.block_nil ?_
  refine ⟨⟨vt.rd.trans (cv.rd.trans su.rd), vt.wr.trans (cv.wr.trans su.wr),
    vt.sp.trans (cv.sp.trans su.sp), ?_, ?_⟩, ?_⟩
  · intro r h1 h2
    by_cases hra : r = .ra
    · subst r
      exact vt.gpr.trans saved
    · rw [vt.other _ hra, cv.keep _ (by simp [chainWritesFor, chainWrites, hra, h1]) h2, su.gpr]
  · rw [vt.mem]
    exact (f₁.mono (by simp [a, blockCryptRegions])).trans (f₂.mono (by simp [blockCryptRegions]))
  · have eq : Q t = Q v := by
      funext j
      exact vt.other _ (by unfold q; split <;> decide)
    rwa [eq]

theorem encryptBlocks_correct (s : State) (hs : (Proof.Aes.blocksRISCV64 Spec.Aes.cipher).pre s) :
    ∃ t s', Exec isa encryptBlocks s t s' ∧ abiPreserved s s' ∧
      (Proof.Aes.blocksRISCV64 Spec.Aes.cipher).post s s' := by
  obtain ⟨t, s', he, h₁, hra, h₂⟩ := correct_blocks encrypt4Blocks_ok hs
  exact ⟨t, s', he, ⟨h₁, Exec.sp he, hra⟩, h₂⟩

theorem decryptBlocks_correct (s : State) (hs : (Proof.Aes.blocksRISCV64 Spec.Aes.invCipher).pre s) :
    ∃ t s', Exec isa decryptBlocks s t s' ∧ abiPreserved s s' ∧
      (Proof.Aes.blocksRISCV64 Spec.Aes.invCipher).post s s' := by
  obtain ⟨t, s', he, h₁, hra, h₂⟩ := correct_blocks decrypt4_blocksOk hs
  exact ⟨t, s', he, ⟨h₁, Exec.sp he, hra⟩, h₂⟩

theorem blocks_agree (f : Nat → List Byte → Spec.Aes.State → Spec.Aes.State) :
    ∀ s₁ s₂, (Proof.Aes.blocksRISCV64 f).pre s₁ → (Proof.Aes.blocksRISCV64 f).pre s₂ →
      (Proof.Aes.blocksRISCV64 f).pub s₁ s₂ →
      taint.Agree (Taint.ofRegs [.a0, .a1, .a2, .a3, .a4]) s₁ s₂ := by
  rintro s₁ s₂ - - ⟨h0, h1, h2, h3, h4, hsp⟩
  refine ⟨hsp, fun r hr => ?_⟩
  simp only [Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  exacts [h0, h1, h2, h3, h4]

theorem encryptBlocks_ct : ConstantTime isa (Proof.Aes.blocksRISCV64 Spec.Aes.cipher).pre
    (Proof.Aes.blocksRISCV64 Spec.Aes.cipher).pub encryptBlocks :=
  VG.Taint.constantTime_of_exists (A := taint) (Taint.ofRegs [.a0, .a1, .a2, .a3, .a4]) (blocks_agree _)
    (by taint_decide_sum [Impl.Aes.RISCV64.encrypt4Sum])

theorem decryptBlocks_ct : ConstantTime isa (Proof.Aes.blocksRISCV64 Spec.Aes.invCipher).pre
    (Proof.Aes.blocksRISCV64 Spec.Aes.invCipher).pub decryptBlocks :=
  VG.Taint.constantTime_of_exists (A := taint) (Taint.ofRegs [.a0, .a1, .a2, .a3, .a4]) (blocks_agree _)
    (by taint_decide_sum [Impl.Aes.RISCV64.decrypt4Sum])

/-- A state satisfying the precondition (one block). -/
def blocksSat : State where
  gpr r := match r with
    | .a0 => 0x1000 | .a1 => 10 | .a2 => 0x3000 | .a3 => 1 | .a4 => 0x4000
    | _ => 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 240⟩]
  wr := [⟨0x3000, 16⟩, ⟨0x4000, 2048⟩]

theorem encryptBlocks_verified :
    Verified RISCV64.target encryptBlocks (Proof.Aes.encryptBlocksRoundsContract RISCV64.abi) :=
  Verified.of_correct encryptBlocks_correct encryptBlocks_ct (by
    sig_implies [Proof.Aes.encryptBlocksRoundsContract, Spec.Aes.blocksSig, Proof.Aes.blocksRISCV64,
      RISCV64.abi, RISCV64.argRegs] [blocksSat] using blocksSat)

theorem decryptBlocks_verified :
    Verified RISCV64.target decryptBlocks (Proof.Aes.decryptBlocksRoundsContract RISCV64.abi) :=
  Verified.of_correct decryptBlocks_correct decryptBlocks_ct (by
    sig_implies [Proof.Aes.decryptBlocksRoundsContract, Spec.Aes.blocksSig, Proof.Aes.blocksRISCV64,
      RISCV64.abi, RISCV64.argRegs] [blocksSat] using blocksSat)

end VG.Proof.Aes.RISCV64
