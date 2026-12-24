module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.InvIfmaBatch
import VerifiedGarbage.Proof.Weierstrass.X86_64.InvPacked
import VerifiedGarbage.Proof.Mont.X86_64.Wide
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.Omega
import Mathlib.Tactic.Ring

/-!
# The IFMA inversion on x86-64: the end

The last update, the sign of `f` (`-1` against `1`, or `±m` for `x = 0`),
`a`'s words, the seeded `finish`.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64.IV

open VG VG.X86_64 VG.Impl.Weierstrass.X86_64 VG.Impl.Weierstrass.X86_64.InvIfma VG.Impl.Mont.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.X25519.X86_64 (Keeps)
open VG.Proof.Divstep

/-- The last update on the numbers: the pending matrix's `-M (f, g)` and a run one update on. -/
theorem updLast_ok {base : Addr} {size D m mi : Nat} {x c : Int} {j n N : Nat} {d f g a b : Int} {s : State}
    (G : IGlob base size D m mi x) (B : PInv base size D m mi x c j n N d f g a b s) :
    WP isa (.block (update D)) s fun u => ∃ a' b' : Int,
      XRep u (w4 (-(pend N d f g).f) (-(pend N d f g).g) a' b') ∧
      RunOk m x c (j + 1) (n + N) (pend N d f g).d (-(pend N d f g).f) (-(pend N d f g).g) a' b' ∧
      GV.gp u = GV.gp s ∧ u.mem = s.mem ∧ u.rd = s.rd ∧ u.wr = s.wr := by
  have lay := G.lay
  simp only [oCnt] at lay
  refine WP.mono (update_ok s D (fun i hi => in32 B.scr (by simp only [oMT]; omega))
    (in32 B.scr (by simp only [oMI]; omega))) fun u hu => ?_
  have hm2 : (m : Int) % 2 = 1 := by have := G.m2; omega
  have hm0 : (0 : Int) < m := by have := G.m1; omega
  have hf := B.run.f_odd hm2
  obtain ⟨⟨f0, f1⟩, ⟨g0, g1⟩⟩ := B.run.fg_le hm2 hm0 G.x0 (by have := G.xm; omega)
  obtain ⟨e0, e1⟩ := rows_dvd (d := d) (g := g) hf B.hN
  have m384 := pow_int G.m384
  obtain ⟨xu, n0, n1, ⟨ka, ka0, ka1, hka⟩, ⟨kb, kb0, kb1, hkb⟩⟩ :=
    update_num (w := w4 f g a b) (m := m) (mi := mi) (D := D) B.xr B.bo B.tb (matOk_of d f g B.hN) G.hmi G.hmi64
      G.m384 ⟨le_trans (neg_le_neg m384) f0, le_trans f1 m384⟩
      ⟨le_trans (neg_le_neg m384) g0, le_trans g1 m384⟩ ⟨B.run.a0, B.run.a1⟩ ⟨B.run.b0, B.run.b1⟩
      (by simp only [w4]; rw [e0]; omega) (by simp only [w4]; rw [e1]; omega) hu
  simp only [w4] at n0 n1 hka hkb
  obtain ⟨ef, eg⟩ := fg_next hf B.hN n0 n1
  have R := upd_run hm2 hm0 B.run B.hN n0 n1 ⟨ka, ka0, ka1, hka⟩ ⟨kb, kb0, kb1, hkb⟩
  rw [ef, eg] at R
  refine ⟨wOf u 2, wOf u 3, xu.congr (fun j _ => rfl) fun k hk => ?_, R, hu.gp, hu.mem, hu.rd, hu.wr⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · exact ef
  · exact eg
  · rfl
  · rfl

end VG.Proof.Weierstrass.X86_64.IV
