module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Quad
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Omega

-- separate module: the kernel's checks of the steps' and the quadrupling's blocks, which no change to the loop's proof should repeat
/-!
# P-384 on x86-64 with AVX512_IFMA: the blocks of products on `zmm` registers

The code of `Impl/Fe48/X86_64/P384HComb4.lean` whose halves are the checked
code of `P384Quad.lean` (`Wide.Sim`), as each half's elements (`Holdsu`).
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.HComb4

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Proof.Weierstrass (Unch)
open VG.Proof.Mont.X86_64 (Scr)
open VG.Proof.Mont (word ofs off)
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.P384 VG.Proof.Fe48.X86_64.P384.Quad VG.Proof.Fe48.X86_64.Wide
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.P384 VG.Impl.Fe48.X86_64.P384.HComb4
open VG.Spec.P384 (p)

/-- What the code of products needs: where it runs, and the constants at `r10`. -/
structure Rd4 (base : Addr) (s : State) : Prop extends At geo4 base s where
  k : ∀ i < 30, word s.mem base (3296 + 8 * i) = BitVec.ofNat 64 (kwLit.getD i 0)
  kr : ∀ i < 12, word s.mem base (3600 + 8 * i) = BitVec.ofNat 64 (krows.getD i 0)

theorem cstM_get (a b : Nat) {i : Nat} (hi : i < 50) : (cstM a b).getD i 0 =
    if i < 30 then kwLit.getD i 0 else if i < 34 then a else if i < 38 then b else krows.getD (i - 38) 0 := by
  have : ∀ i < 50, (cstM a b).getD i 0 =
      if i < 30 then kwLit.getD i 0 else if i < 34 then a else if i < 38 then b else krows.getD (i - 38) 0 := by
    intro i hi
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i
    all_goals first | omega | rfl
  exact this i hi

theorem sgN_lt (b : Bool) : sgN b < 2 ^ 64 := by cases b <;> decide

/-- A half's context. -/
theorem Rd4.ctx {base : Addr} {s : State} (r : Rd4 base s) {z : Nat → Bool} (hz : Mks geo4 base z s.mem) {h : Nat} (hh : h < 2) :
    Ctx (parQ (sgN (z h)) (sgN (z 1))) (view geo4 base h s) := by
  have hs := r.scr
  have hn := hs.nowrap
  have h10 : (view geo4 base h s).gpr .r10 = base + BitVec.ofNat 64 3296 := r.r10
  have hdi : (view geo4 base h s).gpr .rdi = base := hs.rdi
  have hrd : (view geo4 base h s).rd = s.rd := rfl
  have hwr : (view geo4 base h s).wr = s.wr := rfl
  refine ⟨fun d hd => ?_, show 5632 < 2 ^ 62 by decide, fun b d _ _ hd => absurd (show d + 32 ≤ 0 from hd) (by omega),
    fun b d _ _ hd => absurd (show d + 32 ≤ 0 from hd) (by omega), fun d hd => ?_, fun d hd w hw => ?_, fun i hi => ?_,
    show Reg.r10 ≠ .rdi by decide⟩
  · rw [hdi, hwr]; exact in_wr hs (by have : d + 32 ≤ 5632 := hd; omega) (by decide)
  · have hd : d + 32 ≤ 400 := by have := hd; simp only [parQ, cstM_len] at this; omega
    show InRegions _ ((view geo4 base h s).gpr .r10 + BitVec.ofNat 64 d) 32
    rw [h10, hrd, hwr, Offset.add_add]
    exact in_rd hs (by omega) (by decide)
  · have hd : d + 32 ≤ 400 := by have := hd; simp only [parQ, cstM_len] at this; omega
    simp only [parQ, List.mem_singleton] at hw
    subst hw
    show Mem.Sep ((view geo4 base h s).gpr .r10 + BitVec.ofNat 64 d) 32 ((view geo4 base h s).gpr .rdi + BitVec.ofNat 64 4096) 1536
    rw [h10, hdi, Offset.add_add]
    exact Offset.sep base (Or.inl (by omega)) (by omega) (by omega)
  · have hi : i < 50 := by have := hi; simp only [parQ, cstM_len] at this; exact this
    show (nmem geo4 base h s.mem).readW ((view geo4 base h s).gpr .r10 + BitVec.ofNat 64 (8 * i)) 64 = BitVec.ofNat 64 ((cstM (sgN (z h)) (sgN (z 1))).getD i 0)
    rw [h10, Offset.add_add, cstM_get _ _ hi]
    have ok : geo4.Ok := by constructor <;> decide
    by_cases h30 : i < 30
    · rw [ite_eq_left h30, nmem_read geo4 (o := 3296 + 8 * i) (w := 64) (by omega) (by left; show _ ≤ 4096; omega)
        (by left; show _ ≤ 4096; omega) (by left; show _ ≤ 3296 + 240; omega)]
      exact r.k i h30
    · by_cases h34 : i < 38
      · rw [ite_eq_right h30]
        by_cases h3 : i < 34
        · rw [ite_eq_left h3, nmem_mask ok (by show 3296 + 240 ≤ _; omega) (by show _ ≤ 3296 + 272; omega)]
          have := hz h hh (i - 30) (by omega)
          rw [show geo4.k + 240 + 32 * h + 8 * (i - 30) = 3296 + 8 * i + 32 * h by show 3296 + _ + _ + _ = _; omega] at this
          refine this.trans ?_
          unfold sg sgN; cases z h <;> rfl
        · rw [ite_eq_right h3, ite_eq_left (by omega), nmem_read geo4 (o := 3296 + 8 * i) (w := 64) (by omega) (by left; show _ ≤ 4096; omega)
            (by left; show _ ≤ 4096; omega) (by right; show 3296 + 272 ≤ _; omega)]
          have := hz 1 (by decide) (i - 34) (by omega)
          rw [show geo4.k + 240 + 32 * 1 + 8 * (i - 34) = 3296 + 8 * i by show 3296 + _ + _ + _ = _; omega] at this
          refine this.trans ?_
          unfold sg sgN; cases z 1 <;> rfl
      · rw [ite_eq_right h30, ite_eq_right (by omega), ite_eq_right (by omega), nmem_read geo4 (o := 3296 + 8 * i) (w := 64) (by omega)
          (by left; show _ ≤ 4096; omega) (by left; show _ ≤ 4096; omega) (by right; show 3296 + 272 ≤ _; omega)]
        have := r.kr (i - 38) (by omega)
        rw [show 3600 + 8 * (i - 38) = 3296 + 8 * i by omega] at this
        exact this

/-- The code of products, on each half. -/
theorem sim_run {W N : Prog isa} (hS : Sim geo4 W N) {base : Addr} {s : State} (r : Rd4 base s) {z : Nat → Bool} (hz : Mks geo4 base z s.mem)
    {l : List NBlk} {K K' : List Ent} (hN : N = nseqC mul8nY l)
    (hR : ∀ a b, decide (Runu (parQ a b) 8 8 U8 [] K l K') = true) {x : Nat → Nat → Fin p}
    (hH : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h s) K (x h)) :
    WP isa W s fun t => Fr geo4 base s t ∧ ∀ h < 2, Holdsu U8 0 8 (view geo4 base h t) K' (nseqX (x h) l) := by
  subst hN
  refine WP.mono (hS.run base s r.toAt (fun h t => Holdsu U8 0 8 t K' (nseqX (x h) l)) fun h hh => ?_) fun t ⟨f, q⟩ => ⟨f, q⟩
  have hc := r.ctx hz hh
  exact WP.mono (nrun_ok (mul8n_mulu (P := parQ (sgN (z h)) (sgN (z 1))) rfl rfl []) (show 0 < 32 by decide) (of_decide_eq_true (hR _ _)) hc (hH h hh)
    fun _ _ => rfl) fun _ ⟨_, _, H⟩ => H

/-- `sim_run`, with each half's blocks of its own (which differ in the elements they leave, not in their code). -/
theorem sim_run' {W N : Prog isa} (hS : Sim geo4 W N) {base : Addr} {s : State} (r : Rd4 base s) {z : Nat → Bool} (hz : Mks geo4 base z s.mem)
    {l : Nat → List NBlk} {K K' : List Ent} (hN : ∀ h < 2, N = nseqC mul8nY (l h))
    (hR : ∀ h < 2, ∀ b, decide (Runu (parQ (sgN (z h)) b) 8 8 U8 [] K (l h) K') = true) {x : Nat → Nat → Fin p}
    (hH : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h s) K (x h)) :
    WP isa W s fun t => Fr geo4 base s t ∧ ∀ h < 2, Holdsu U8 0 8 (view geo4 base h t) K' (nseqX (x h) (l h)) := by
  refine WP.mono (hS.run base s r.toAt (fun h t => Holdsu U8 0 8 t K' (nseqX (x h) (l h))) fun h hh => ?_) fun t ⟨f, q⟩ => ⟨f, q⟩
  have hc := r.ctx hz hh
  rw [hN h hh]
  exact WP.mono (nrun_ok (mul8n_mulu (P := parQ (sgN (z h)) (sgN (z 1))) rfl rfl []) (show 0 < 32 by decide) (of_decide_eq_true (hR h hh _)) hc (hH h hh)
    fun _ _ => rfl) fun _ ⟨_, _, H⟩ => H

theorem stepA_ok {base : Addr} {s : State} (r : Rd4 base s) {z : Nat → Bool} (hz : Mks geo4 base z s.mem) {x : Nat → Nat → Fin p}
    (hH : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h s) mK0 (x h)) :
    WP isa stepA.inline s fun t => Fr geo4 base s t ∧ ∀ h < 2, Holdsu U8 0 8 (view geo4 base h t) mKA (nseqX (x h) mBA) :=
  sim_run ((Sim.nar (by constructor <;> decide) nar_madd1).seq ((Sim.nar (by constructor <;> decide) (mul8n_nar geo4)).seq
    (Sim.nar (by constructor <;> decide) nar_stSE))) r hz rfl mrunA hH

theorem stepB_ok {base : Addr} {s : State} (r : Rd4 base s) {z : Nat → Bool} (hz : Mks geo4 base z s.mem) {x : Nat → Nat → Fin p}
    (hH : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h s) mKA (x h)) :
    WP isa stepB.inline s fun t => Fr geo4 base s t ∧ ∀ h < 2, Holdsu U8 0 8 (view geo4 base h t) mKF (nseqX (x h) (mBBk (z h))) := by
  have ok : geo4.Ok := by constructor <;> decide
  have m := Sim.nar ok (mul8n_nar geo4)
  exact sim_run' ((Sim.nar ok nar_madd2).seq (m.seq ((Sim.nar ok nar_madd3).seq (m.seq (Sim.nar ok nar_madd4))))) r hz
    (l := fun h => mBBk (z h)) (fun _ _ => rfl) (fun h _ b => mrunBk (z h) b) hH

/-- `stepB_ok`, keeping slot `SN`'s elements `a h` and `c h`. -/
theorem stepB2_ok {base : Addr} {s : State} (r : Rd4 base s) {z : Nat → Bool} (hz : Mks geo4 base z s.mem) {x : Nat → Nat → Fin p} {a c : Nat → Fin p}
    (hH : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h s) (mKA ++ sn2) (ext2 (x h) 10 (a h) (c h))) :
    WP isa stepB.inline s fun t => Fr geo4 base s t ∧
      ∀ h < 2, Holdsu U8 0 8 (view geo4 base h t) (mKF ++ sn2) (ext2 (nseqX (x h) (mBBk (z h))) 6 (a h) (c h)) := by
  have ok : geo4.Ok := by constructor <;> decide
  have m := Sim.nar ok (mul8n_nar geo4)
  refine WP.mono (sim_run' ((Sim.nar ok nar_madd2).seq (m.seq ((Sim.nar ok nar_madd3).seq (m.seq (Sim.nar ok nar_madd4))))) r hz
    (l := fun h => keepB 192 10 (mBBk (z h))) (fun h _ => by rw [nseqC_keepB]; rfl) (fun h _ b => mrunBk2 (z h) b) hH) fun t ⟨f, q⟩ => ⟨f, fun h hh => ?_⟩
  obtain ⟨w, e⟩ := mwf (z h)
  refine holdsu_le (q h hh) (by decide) fun i hi => ?_
  have hi' : i < 8 := hi
  rw [keep_val 192 (mBBk (z h)) 10 (x h) _ w (fun _ _ => rfl) i (by rw [e]; exact hi'), e]

/-- `stepA_ok`, keeping slot `SN`'s elements `a h` and `c h` (listed twice). -/
theorem stepA2_ok {base : Addr} {s : State} (r : Rd4 base s) {z : Nat → Bool} (hz : Mks geo4 base z s.mem) {x : Nat → Nat → Fin p} {a c : Nat → Fin p}
    (hH : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h s) (mK0 ++ sn2) (ext2 (x h) 8 (a h) (c h))) :
    WP isa stepA.inline s fun t => Fr geo4 base s t ∧ ∀ h < 2, Holdsu U8 0 8 (view geo4 base h t) (mKA ++ sn2) (ext2 (nseqX (x h) mBA) 10 (a h) (c h)) := by
  refine WP.mono (sim_run ((Sim.nar (by constructor <;> decide) nar_madd1).seq ((Sim.nar (by constructor <;> decide) (mul8n_nar geo4)).seq
    (Sim.nar (by constructor <;> decide) nar_stSE))) r hz (l := keepB 192 8 mBA) (by rw [nseqC_keepB]; rfl) mrunA2 hH) fun t ⟨f, q⟩ => ⟨f, fun h hh => ?_⟩
  refine holdsu_le (q h hh) (by decide) fun i hi => ?_
  have hi' : i < 12 := hi
  rw [keep_val 192 mBA 8 (x h) _ mawf.1 (fun _ _ => rfl) i (by rw [mawf.2]; exact hi'), mawf.2]

/-- A doubling: `[ZZ, ZZZ, Y, X]` in slot `SA` and the entry in `SE`, to the same, by `dB`. -/
theorem dbl_ok {base : Addr} {s : State} (r : Rd4 base s) {z : Nat → Bool} (hz : Mks geo4 base z s.mem) {x : Nat → Nat → Fin p}
    (hH : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h s) dK0 (x h)) :
    WP isa dblBody.inline s fun t => Fr geo4 base s t ∧ ∀ h < 2, Holdsu U8 0 8 (view geo4 base h t) dK0 (nseqX (x h) dB) := by
  have ok : geo4.Ok := by constructor <;> decide
  have m := Sim.nar ok (mul8n_nar geo4)
  exact sim_run ((Sim.nar ok nar_dbl1).seq (m.seq ((Sim.nar ok nar_dbl2).seq (m.seq ((Sim.nar ok nar_dbl3).seq (m.seq (Sim.nar ok nar_dbl4)))))))
    r hz rfl drun hH

/-- The doubling, of the sum, which keeps nothing in slot `SE`. -/
theorem dbls_ok {base : Addr} {s : State} (r : Rd4 base s) {z : Nat → Bool} (hz : Mks geo4 base z s.mem) {x : Nat → Nat → Fin p}
    (hH : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h s) dK0s (x h)) :
    WP isa dblBody.inline s fun t => Fr geo4 base s t ∧ ∀ h < 2, Holdsu U8 0 8 (view geo4 base h t) dK0s (nseqX (x h) dBs) := by
  have ok : geo4.Ok := by constructor <;> decide
  have m := Sim.nar ok (mul8n_nar geo4)
  exact sim_run ((Sim.nar ok nar_dbl1).seq (m.seq ((Sim.nar ok nar_dbl2).seq (m.seq ((Sim.nar ok nar_dbl3).seq (m.seq (Sim.nar ok nar_dbl4)))))))
    r hz rfl druns hH

/-- The entry's `R` and `P`, keeping slot `SN`'s elements `a h` and `c h`. -/
theorem prep_ok {base : Addr} {s : State} (r : Rd4 base s) {z : Nat → Bool} (hz : Mks geo4 base z s.mem) {x : Nat → Nat → Fin p} {a c : Nat → Fin p}
    (hH : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h s) (dK0 ++ sn2) (ext2 (x h) 6 (a h) (c h))) :
    WP isa prep.inline s fun t => Fr geo4 base s t ∧ ∀ h < 2, Holdsu U8 0 8 (view geo4 base h t) (mKF ++ sn2) (ext2 (nseqX (x h) pB) 6 (a h) (c h)) := by
  have ok : geo4.Ok := by constructor <;> decide
  have m := Sim.nar ok (mul8n_nar geo4)
  refine WP.mono (sim_run ((Sim.nar ok nar_prep1).seq (m.seq (Sim.nar ok nar_prep2)))
    r hz (l := keepB 192 6 pB) (by rw [nseqC_keepB]; rfl) prun2 hH) fun t ⟨f, q⟩ => ⟨f, fun h hh => ?_⟩
  refine holdsu_le (q h hh) (by decide) fun i hi => ?_
  have hi' : i < 8 := hi
  rw [keep_val 192 pB 6 (x h) _ pwf.1 (fun _ _ => rfl) i (by rw [pwf.2]; exact hi'), pwf.2]

end VG.Proof.Fe48.X86_64.P384.HComb4
