module

public import VerifiedGarbage.Impl.Camellia.PPC64LE.ExpandKey
public import VerifiedGarbage.Proof.Camellia.Common
public import VerifiedGarbage.Proof.Camellia.PPC64LE.Crypt
public import VerifiedGarbage.Spec.Camellia.Contract
public import VerifiedGarbage.TCB.PPC64LE.Target
import VerifiedGarbage.Proof.Camellia.PPC64LE.Lit
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.VBlocks.PPC64LE.Copy
meta import VerifiedGarbage.Impl.Camellia.PPC64LE.ExpandKey
meta import VerifiedGarbage.Proof.Camellia.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
meta import VerifiedGarbage.Proof.Framework.Taint

/-!
# The Camellia key schedule on PPC64LE meets its contract

* `loadKey_wp`: the halves of `KL` and `KR`, as numbers, in `r6`–`r9`.
* `kaKb_wp`: three pairs of rounds (`kaRound_run`: the cipher's round, `fV_run`,
  with a constant from the table) leave `KA` and `KB` in the first doublewords
  of `vs6`, `vs7` and `vs11`, `vs12`. Only those doublewords matter: the
  second ones hold what `mtvsrd` left there.
* `storeSubkeys_ok`: each subkey, the half of a rotation (`rotHalf`), stored
  most significant byte first at its word of the schedule.

`expandKey_verified` adds that it is constant time, by the analysis of code
on vector registers (`vectorTaint`): only the pointers, the key's length and
what is computed from them are public.
-/

@[expose] public section

namespace VG.Proof.Camellia.PPC64LE

open VG VG.PPC64LE VG.PPC64LE.Bytes VG.PPC64LE.RegUpd VG.Impl.Camellia.PPC64LE
open VG.Impl.Aes.PPC64LE (movR)
open VG.Impl.VBlocks.PPC64LE VG.Proof.VBlocks.PPC64LE
open VG.Proof.Camellia (hiW loW sigE pair kaD1 kaD2 kaD3 kaW)
open VG.Spec.Camellia (wordAt)

/-! ## Loading the key -/

theorem loadWord_run {s : State} {r : Reg} {d : Nat} (hd : d < 32768)
    (h : InRegions (s.rd ++ s.wr) (s.gpr .r3 + BitVec.ofNat 64 d) 8) :
    ∃ t, runBlock isa (loadWord r d) s = some t ∧ Same [.r11, r] [] s t ∧ t.mem = s.mem ∧
      t.gpr r = wordAt s.mem (s.gpr .r3 + BitVec.ofNat 64 d) := by
  let a := s.write .r11 (BitVec.ofNat 64 d)
  have ea : a.gpr .r3 + a.gpr .r11 = s.gpr .r3 + BitVec.ofNat 64 d := by
    rw [gpr_write_self, gpr_write_of_ne _ _ (by decide)]
  refine ⟨a.write r (rev64 (a.mem.readW (a.gpr .r3 + a.gpr .r11) 64)), ?_,
    ((Same.write s _ _).imp (by simp) nil_sub).trans ((Same.write a _ _).imp (by simp) nil_sub), rfl, ?_⟩
  · rw [loadWord, runBlock_cons, exec_li hd, runStep_some, runBlock_cons, exec_loadRev_d (by decide) (by rw [ea]; exact h),
      runStep_some, runBlock_nil]
  · rw [gpr_write_self, ea]; exact rev_of_wordOf (wordOf_readW _ _)

theorem allOnes_eq : BitVec.ofNat 64 0 - BitVec.ofNat 64 1 = BitVec.allOnes 64 := by decide

def lgs : List Reg := [.r6, .r7, .r8, .r9, .r11, .r12]

theorem loadKey_wp {s : State} {len : Nat} (hkey : (⟨s.gpr .r3, len⟩ : Region) ∈ s.rd)
    (hlen : s.gpr .r4 = BitVec.ofNat 64 len) (hl : len = 16 ∨ len = 24 ∨ len = 32) :
    WP isa loadKey s fun t => Same lgs [] s t ∧ t.mem = s.mem ∧
      (t.gpr .r6, t.gpr .r7) = (hiW (Spec.Camellia.klkr (Spec.Camellia.bytesAt s.mem (s.gpr .r3) len)).1,
        loW (Spec.Camellia.klkr (Spec.Camellia.bytesAt s.mem (s.gpr .r3) len)).1) ∧
      (t.gpr .r8, t.gpr .r9) = (hiW (Spec.Camellia.klkr (Spec.Camellia.bytesAt s.mem (s.gpr .r3) len)).2,
        loW (Spec.Camellia.klkr (Spec.Camellia.bytesAt s.mem (s.gpr .r3) len)).2) := by
  obtain ⟨hK0, hK1, hK2, hK3⟩ := Proof.Camellia.klkr_halves s.mem (s.gpr .r3) hl
  rw [hK0, hK1, hK2, hK3]
  have word : ∀ {t : State} (r : Reg), r ∈ lgs → Same lgs [] s t → t.mem = s.mem → ∀ d, d + 8 ≤ len →
      ∃ u, runBlock isa (loadWord r d) t = some u ∧ Same lgs [] s u ∧ Same [.r11, r] [] t u ∧ u.mem = s.mem ∧
        u.gpr r = wordAt s.mem (s.gpr .r3 + BitVec.ofNat 64 d) := fun {t} r hr st mt d hd => by
    have t3 : t.gpr .r3 = s.gpr .r3 := st.gpr _ (by decide)
    obtain ⟨u, eu, su, mu, vu⟩ := loadWord_run (s := t) (r := r) (d := d) (by omega) (by
      rw [t3, st.rd]; exact ⟨_, List.mem_append_left _ hkey, VG.Offset.contains_base _ hd (by omega)⟩)
    refine ⟨u, eu, st.trans (su.imp (fun q hq => ?_) nil_sub), su, mu.trans mt, by rw [vu, t3, mt]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · decide
    · exact hr
  have wr : ∀ {t : State} (r : Reg) (v : BitVec 64), r ∈ lgs → Same lgs [] s t → Same lgs [] s (t.write r v) := fun r v hr st =>
    st.trans ((Same.write _ r v).imp (fun q hq => by rw [List.mem_singleton.mp hq]; exact hr) nil_sub)
  have cnt : ∀ {t : State} (k : Nat), k < 32768 → Same lgs [] s t →
      runBlock isa [.subi .r12 .r4 k] t = some (t.write .r12 (t.gpr .r4 - BitVec.ofNat 64 k)) ∧
      isa.eval (.zero .d .r12) (t.write .r12 (t.gpr .r4 - BitVec.ofNat 64 k)) = some (decide (len = k)) := fun {t} k hk st =>
    ⟨by rw [runBlock_cons, exec_subi (by decide) (Nat.le_of_lt hk), runStep_some, runBlock_nil], by
      rw [eval_zero, gpr_write_self, st.gpr _ (by decide), hlen, VG.Offset.ofNat_sub_ofNat_beq (by omega) (by omega)]⟩
  obtain ⟨a, ea, sa, -, ma, va⟩ := word .r6 (by decide) (.refl _ _ s) rfl 0 (by omega)
  obtain ⟨b, eb, sb, sab, mb, vb⟩ := word .r7 (by decide) sa ma 8 (by omega)
  obtain ⟨ec, vc⟩ := cnt 16 (by decide) sb
  have b6 : b.gpr .r6 = wordAt s.mem (s.gpr .r3) := by
    rw [sab.gpr _ (by decide), va]; exact congrArg _ (BitVec.add_zero _)
  refine WP.seq (WP.of_runBlock ⟨_, run_append (run_append ea eb) ec, ?_⟩)
  have sc := wr .r12 (b.gpr .r4 - BitVec.ofNat 64 16) (by decide) sb
  generalize hc : b.write .r12 (b.gpr .r4 - BitVec.ofNat 64 16) = c at vc sc
  have mc : c.mem = s.mem := by rw [← hc]; exact mb
  have c67 : ∀ r, r ≠ .r12 → c.gpr r = b.gpr r := fun r hr => by rw [← hc]; exact gpr_write_of_ne _ _ hr
  refine WP.ite _ vc (fun h16 => ?_) fun h16 => ?_
  · have h16 := of_decide_eq_true h16
    let d := c.write .r8 (BitVec.ofNat 64 0)
    refine WP.of_runBlock ⟨d.write .r9 (BitVec.ofNat 64 0), by
      rw [runBlock_cons, exec_li (by decide), runStep_some, runBlock_cons, exec_li (by decide), runStep_some, runBlock_nil],
      wr .r9 _ (by decide) (wr .r8 _ (by decide) sc), mc, ?_, ?_⟩
    · simp only [gpr_write_of_ne _ _ (show Reg.r6 ≠ .r9 by decide), gpr_write_of_ne _ _ (show Reg.r7 ≠ .r9 by decide), d,
        gpr_write_of_ne _ _ (show Reg.r6 ≠ .r8 by decide), gpr_write_of_ne _ _ (show Reg.r7 ≠ .r8 by decide),
        c67 _ (show Reg.r6 ≠ .r12 by decide), c67 _ (show Reg.r7 ≠ .r12 by decide), b6, vb]
    · rw [gpr_write_self, gpr_write_of_ne _ _ (by decide), gpr_write_self, ite_eq_left h16, ite_eq_left h16]; rfl
  · have h16 := of_decide_eq_false h16
    obtain ⟨d, ed, sd, scd, md, vd⟩ := word .r8 (by decide) sc mc 16 (by omega)
    obtain ⟨ee, ve⟩ := cnt 24 (by decide) sd
    refine WP.seq (WP.of_runBlock ⟨_, run_append ed ee, ?_⟩)
    have se := wr .r12 (d.gpr .r4 - BitVec.ofNat 64 24) (by decide) sd
    generalize he : d.write .r12 (d.gpr .r4 - BitVec.ofNat 64 24) = e at ve se
    have me : e.mem = s.mem := by rw [← he]; exact md
    have ge : ∀ r, r ≠ .r12 → e.gpr r = d.gpr r := fun r hr => by rw [← he]; exact gpr_write_of_ne _ _ hr
    have e6 : e.gpr .r6 = wordAt s.mem (s.gpr .r3) := by
      rw [ge _ (by decide), scd.gpr _ (by decide), c67 _ (by decide), b6]
    have e7 : e.gpr .r7 = wordAt s.mem (s.gpr .r3 + BitVec.ofNat 64 8) := by
      rw [ge _ (by decide), scd.gpr _ (by decide), c67 _ (by decide), vb]
    have e8 : e.gpr .r8 = wordAt s.mem (s.gpr .r3 + BitVec.ofNat 64 16) := by rw [ge _ (by decide), vd]
    rw [ite_eq_right h16, ite_eq_right h16]
    refine WP.ite _ ve (fun h24 => ?_) fun h24 => ?_
    · have h24 := of_decide_eq_true h24
      let f := e.write .r9 (BitVec.ofNat 64 0)
      let g := f.write .r9 (f.gpr .r9 - BitVec.ofNat 64 1)
      have k : ∀ r, r ≠ .r9 → g.gpr r = e.gpr r := fun r hr => (gpr_write_of_ne _ _ hr).trans (gpr_write_of_ne _ _ hr)
      refine WP.of_runBlock ⟨g.write .r9 (g.gpr .r9 ^^^ g.gpr .r8), by
        rw [runBlock_cons, exec_li (by decide), runStep_some, runBlock_cons, exec_subi (by decide) (by decide), runStep_some,
          runBlock_cons, exec_logic, runStep_some, runBlock_nil],
        wr .r9 _ (by decide) (wr .r9 _ (by decide) (wr .r9 _ (by decide) se)), me, ?_, ?_⟩
      · rw [gpr_write_of_ne _ _ (show Reg.r6 ≠ .r9 by decide), gpr_write_of_ne _ _ (show Reg.r7 ≠ .r9 by decide), k .r6 (by decide),
          k .r7 (by decide), e6, e7]
      · rw [gpr_write_self, gpr_write_of_ne _ _ (show Reg.r8 ≠ .r9 by decide), k .r8 (by decide), gpr_write_self, gpr_write_self, allOnes_eq, e8,
          ite_eq_left h24, BitVec.allOnes_xor]
    · have h24 := of_decide_eq_false h24
      obtain ⟨f, ef, sf, sef, mf, vf⟩ := word .r9 (by decide) se me 24 (by omega)
      refine WP.of_runBlock ⟨f, ef, sf, mf, ?_, ?_⟩
      · rw [sef.gpr _ (by decide), sef.gpr _ (by decide), e6, e7]
      · rw [sef.gpr _ (by decide), vf, e8, ite_eq_right h24]

/-! ## `KA` and `KB` -/

/-- The first doublewords of a pair of registers. -/
def pr (t : State) (a b : VSR) : BitVec 64 × BitVec 64 := (half (t.readX a) 0, half (t.readX b) 0)

theorem pr_congr {s t : State} {a b : VSR} (ha : t.readX a = s.readX a) (hb : t.readX b = s.readX b) : pr t a b = pr s a b := by
  rw [pr, ha, hb]; rfl

theorem toV_run (s : State) {x : VSR} (r : Reg) : ∃ t, runBlock isa (toV x r) s = some t ∧ Same [] [x, .v .v0] s t ∧
    t.mem = s.mem ∧ half (t.readX x) 0 = s.gpr r := by
  let v := s.gpr r ++ s.undef (s.unknowns 0) (s.gpr r) (s.vpr .v0)
  let a : State := { s.writeV .v0 v with unknowns := fun i => s.unknowns (i + 1) }
  let b := a.writeX x (a.readX (.v .v0))
  have sa : Same [] [x, .v .v0] s a := by
    refine ⟨fun _ _ => rfl, fun y hy => ?_, rfl, rfl, rfl, rfl, rfl⟩
    have := (Same.writeX s (.v .v0) v).vec y fun h => hy (by simp at h; simp [h])
    exact (by cases y <;> rfl : _ = (s.writeX (.v .v0) v).readX y).trans this
  refine ⟨b, ?_, sa.trans ((Same.writeX a _ _).imp nil_sub (by simp)), (OnlyX.writeX a _ _).mem, ?_⟩
  · rw [toV, runBlock_cons, exec_mtvsrd, runStep_some, runBlock_cons, exec_mov, runStep_some, runBlock_nil]
  · rw [readX_writeX_self, show a.readX (.v .v0) = v from readX_writeX_self s (.v .v0) v]
    exact (half_app _ _).1

theorem vdword_half (x : BitVec 128) : vdword x 0 = half x 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  show _ = (vword x (2 * 0) ++ vword x (2 * 0 + 1) : BitVec (32 + 32)).getLsbD i
  rw [BitVec.getLsbD_append]
  split
  · rename_i h
    simp only [vdword, vword, BitVec.getLsbD_extractLsb', hi, h, decide_true, Bool.true_and]
  · rename_i h
    simp only [vdword, vword, BitVec.getLsbD_extractLsb', hi, show i - 32 < 32 by omega, decide_true, Bool.true_and]
    exact congrArg _ (by omega)

theorem fromV_run (s : State) (r : Reg) {x : VSR} : ∃ t, runBlock isa (fromV r x) s = some t ∧ Same [r] [.v .v0] s t ∧
    t.mem = s.mem ∧ t.gpr r = half (s.readX x) 0 := by
  let a := s.writeX (.v .v0) (s.readX x)
  refine ⟨a.write r (vdword (a.vpr .v0) 0), ?_, ((Same.writeX s _ _).imp nil_sub fun _ h => h).trans ((Same.write a _ _).imp (fun _ h => h) nil_sub),
    rfl, ?_⟩
  · rw [fromV, runBlock_cons, exec_mov, runStep_some, runBlock_cons, exec_mfvsrd, runStep_some, runBlock_nil]
  · rw [gpr_write_self, vdword_half]
    exact congrArg (half · 0) (readX_writeX_self s (.v .v0) _)

theorem sig_tbl : ∀ i < 6, Dup (tblv tableWords (18 + i)) (sigE i) := by
  intro i hi e he; revert e; revert i; decide

/-- The registers a pair of rounds writes. -/
def kch : List VSR := .f .vs0 :: .f .vs1 :: .f .vs8 :: rtmps

theorem kaRound_run {s : State} (h : Regs s.readX) (h10 : s.gpr .r10 = s.syms tableSym) {i : Nat} (hi : i < 6)
    (h3 : s.gpr .r3 = BitVec.ofNat 64 (288 + 16 * i)) :
    ∃ t, runBlock isa kaRound s = some t ∧ Same [.r3, .r11] kch s t ∧ t.mem = s.mem ∧
      t.gpr .r3 = BitVec.ofNat 64 (288 + 16 * (i + 1)) ∧ t.gpr .r11 = s.gpr .r11 - BitVec.ofNat 64 1 ∧
      pr t (.f .vs0) (.f .vs1) = rnd (sigE i) (pr s (.f .vs0) (.f .vs1)) := by
  let a := s.writeX (.v .v0) (tblv tableWords (18 + i))
  let b := a.writeX (.f .vs8) (a.readX (.v .v0))
  let c := b.write .r3 (b.gpr .r3 + BitVec.ofNat 64 16)
  have ea : exec (.lxvd2xTbl .v0 .r10 .r3 tableSym tableWords) s = some a :=
    lxvd2xTbl_ok (by decide) h10 (by rw [h3, BitVec.toNat_ofNat]; omega)
      (by rw [show tableWords.length = 48 from rfl]; omega)
  have sc : Same [.r3, .r11] kch s c := ((Same.writeX s _ _).imp nil_sub (by decide)).trans
    (((Same.writeX a _ _).imp nil_sub (by decide)).trans ((Same.write b _ _).imp (by decide) nil_sub))
  have c8 : c.readX (.f .vs8) = tblv tableWords (18 + i) := (readX_write _ _ _ _).trans
    ((readX_writeX_self _ _ _).trans (readX_writeX_self _ _ _))
  have cx : ∀ x, x ≠ .v .v0 → x ≠ .f .vs8 → c.readX x = s.readX x := fun x h0 h8 => (readX_write _ _ _ _).trans
    ((readX_writeX_of_ne _ _ h8).trans (readX_writeX_of_ne _ _ h0))
  have rc : Regs c.readX := h.congr fun x hx => cx x (fun e => (consts_tmps x hx).1 (e ▸ by decide)) fun e =>
    (consts_tmps x hx).2 (e ▸ by decide)
  obtain ⟨d, ed, sd, md, vd⟩ := (fV_run rc (a := .f .vs0) (b := .f .vs1) (by decide) (by decide) (by decide)
    (by rw [c8]; exact sig_tbl i hi)).same
  let e := d.write .r11 (d.gpr .r11 - BitVec.ofNat 64 1)
  refine ⟨e, run_append (run_append (t := c) ?_ ed) ?_, sc.trans ((sd.imp nil_sub (by decide)).trans ((Same.write d _ _).imp (by decide) nil_sub)),
    md.trans ((OnlyX.writeX a _ _).mem.trans (OnlyX.writeX s _ _).mem), ?_, ?_, ?_⟩
  · rw [runBlock_cons, ea, runStep_some, runBlock_cons, exec_mov, runStep_some, runBlock_cons, exec_addi (by decide) (by decide),
      runStep_some, runBlock_nil]
  · rw [runBlock_cons, exec_subi (by decide) (by decide), runStep_some, runBlock_nil]
  · rw [gpr_write_of_ne _ _ (by decide), sd.gpr _ List.not_mem_nil, gpr_write_self, (Same.writeX a _ _).gpr _ List.not_mem_nil,
      (Same.writeX s _ _).gpr _ List.not_mem_nil, h3, ← BitVec.ofNat_add]
    exact congrArg _ (by omega)
  · rw [gpr_write_self, sd.gpr _ List.not_mem_nil, show c.gpr .r11 = s.gpr .r11 from (gpr_write_of_ne _ _ (by decide)).trans
      (((Same.writeX a _ _).gpr _ List.not_mem_nil).trans ((Same.writeX s _ _).gpr _ List.not_mem_nil))]
  · obtain ⟨p0, p1⟩ := vd 0 (by decide)
    rw [cx _ (by decide) (by decide), cx _ (by decide) (by decide)] at p0
    rw [cx _ (by decide) (by decide)] at p1
    exact Prod.ext ((congrArg (half · 0) (readX_write _ _ _ _)).trans p0) ((congrArg (half · 0) (readX_write _ _ _ _)).trans p1)

/-- The two rounds of a pair. -/
theorem kaPair_wp {s : State} (h : Regs s.readX) (h10 : s.gpr .r10 = s.syms tableSym) {i : Nat} (hi : i + 1 < 6)
    (h3 : s.gpr .r3 = BitVec.ofNat 64 (288 + 16 * i)) (h11 : s.gpr .r11 = BitVec.ofNat 64 2) :
    WP isa (.loop (.block kaRound) (.nonzero .d .r11)) s fun t => Same [.r3, .r11] kch s t ∧ t.mem = s.mem ∧
      t.gpr .r3 = BitVec.ofNat 64 (288 + 16 * (i + 2)) ∧
      pr t (.f .vs0) (.f .vs1) = pair (sigE i) (sigE (i + 1)) (pr s (.f .vs0) (.f .vs1)) := by
  refine WP.loop (M := isa) (fun m u => (1 ≤ m ∧ m ≤ 2) ∧ u.gpr .r11 = BitVec.ofNat 64 m ∧ Same [.r3, .r11] kch s u ∧ u.mem = s.mem ∧
    u.gpr .r3 = BitVec.ofNat 64 (288 + 16 * (i + (2 - m))) ∧ pr u (.f .vs0) (.f .vs1) = rds sigE i (2 - m) (pr s (.f .vs0) (.f .vs1)))
    (fun m u ⟨hm, u11, su, mu, u3, vu⟩ => ?_) 2 s ⟨by decide, h11, .refl _ _ _, rfl, h3, rfl⟩
  obtain ⟨t, et, st, mt, t3, t11, vt⟩ := kaRound_run (h.congr fun x hx => su.vec x ((by decide : ∀ x ∈ consts, x ∉ kch) x hx))
    (by rw [su.gpr _ (by decide), h10, su.syms]) (i := i + (2 - m)) (by omega) u3
  have ev : isa.eval (.nonzero .d .r11) t = some !(BitVec.ofNat 64 (m - 1) == 0) := by
    rw [eval_nonzero_beq, t11, u11, VG.Offset.ofNat_sub_ofNat (by omega)]
  rw [vu] at vt
  refine WP.of_runBlock ⟨t, et, ?_⟩
  rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
  · exact .inl ⟨ev, su.trans st, mt.trans mu, t3, vt⟩
  · exact .inr ⟨ev, 1, by decide, by decide, t11.trans (by rw [u11]; decide), su.trans st, mt.trans mu, t3, vt⟩

/-- The value after pair `m`, from 1. -/
def kaD (KL KR : BitVec 64 × BitVec 64) : Nat → BitVec 64 × BitVec 64
  | 1 => kaD1 KL KR
  | 2 => kaD2 KL KR
  | _ => kaD3 KL KR

/-- What is XORed in after `m` pairs. -/
def kaN (KL KR : BitVec 64 × BitVec 64) (m : Nat) : BitVec 64 × BitVec 64 := if m = 0 then KL else KR

theorem kaD_pair (KL KR : BitVec 64 × BitVec 64) : ∀ m < 3,
    pair (sigE (2 * m)) (sigE (2 * m + 1)) (kaW KL KR m) = kaD KL KR (m + 1)
  | 0, _ | 1, _ | 2, _ => rfl

theorem kaW_succ (KL KR : BitVec 64 × BitVec 64) : ∀ m < 2,
    ((kaD KL KR (m + 1)).1 ^^^ (kaN KL KR m).1, (kaD KL KR (m + 1)).2 ^^^ (kaN KL KR m).2) = kaW KL KR (m + 1)
  | 0, _ | 1, _ => rfl

def kgs : List Reg := [.r3, .r11, .r12]
def kall : List VSR := [.f .vs0, .f .vs1, .f .vs2, .f .vs3, .f .vs6, .f .vs7, .f .vs8, .f .vs11, .f .vs12] ++ rtmps

/-- After `m` pairs. -/
structure KInv (KL KR : BitVec 64 × BitVec 64) (s : State) (m : Nat) (t : State) : Prop where
  same : Same kgs kall s t
  mem : t.mem = s.mem
  r3 : t.gpr .r3 = BitVec.ofNat 64 (288 + 16 * (2 * m))
  r12 : t.gpr .r12 = BitVec.ofNat 64 (3 - m)
  now : m < 3 → pr t (.f .vs0) (.f .vs1) = kaW KL KR m
  nxt : pr t (.f .vs2) (.f .vs3) = kaN KL KR m
  last : 1 ≤ m → pr t (.f .vs11) (.f .vs12) = kaD KL KR m
  prev : 2 ≤ m → pr t (.f .vs6) (.f .vs7) = kaD KL KR (m - 1)

theorem kaNext_run (s : State) : ∃ t, runBlock isa kaNext s = some t ∧
    Same [.r12] [.f .vs0, .f .vs1, .f .vs2, .f .vs3, .f .vs6, .f .vs7, .f .vs11, .f .vs12] s t ∧ t.mem = s.mem ∧
    t.gpr .r12 = s.gpr .r12 - BitVec.ofNat 64 1 ∧
    pr t (.f .vs0) (.f .vs1) = ((pr s (.f .vs0) (.f .vs1)).1 ^^^ (pr s (.f .vs2) (.f .vs3)).1,
      (pr s (.f .vs0) (.f .vs1)).2 ^^^ (pr s (.f .vs2) (.f .vs3)).2) ∧
    pr t (.f .vs2) (.f .vs3) = pr s (.f .vs4) (.f .vs5) ∧ pr t (.f .vs11) (.f .vs12) = pr s (.f .vs0) (.f .vs1) ∧
    pr t (.f .vs6) (.f .vs7) = pr s (.f .vs11) (.f .vs12) := by
  have v : VRun [vmov (.f .vs6) (.f .vs11), vmov (.f .vs7) (.f .vs12), vmov (.f .vs11) (.f .vs0), vmov (.f .vs12) (.f .vs1),
      vxor (.f .vs0) (.f .vs0) (.f .vs2), vxor (.f .vs1) (.f .vs1) (.f .vs3),
      vmov (.f .vs2) (.f .vs4), vmov (.f .vs3) (.f .vs5)] s
      [.f .vs0, .f .vs1, .f .vs2, .f .vs3, .f .vs6, .f .vs7, .f .vs11, .f .vs12] fun t =>
      t.readX (.f .vs0) = s.readX (.f .vs0) ^^^ s.readX (.f .vs2) ∧ t.readX (.f .vs1) = s.readX (.f .vs1) ^^^ s.readX (.f .vs3) ∧
      t.readX (.f .vs2) = s.readX (.f .vs4) ∧ t.readX (.f .vs3) = s.readX (.f .vs5) ∧
      t.readX (.f .vs11) = s.readX (.f .vs0) ∧ t.readX (.f .vs12) = s.readX (.f .vs1) ∧
      t.readX (.f .vs6) = s.readX (.f .vs11) ∧ t.readX (.f .vs7) = s.readX (.f .vs12) := by
    refine .one exec_mov (by decide) (.one exec_mov (by decide) (.one exec_mov (by decide) (.one exec_mov (by decide)
      (.one exec_xor (by decide) (.one exec_xor (by decide) (.one exec_mov (by decide) (.one exec_mov (by decide) (.nil ?_))))))))
    simp only [readX_writeX, VSR.f.injEq, reduceCtorEq, ite_true, ite_false, and_self]
  obtain ⟨a, ea, sa, ma, p0, p1, p2, p3, p4, p5, p6, p7⟩ := v.same
  let b := a.write .r12 (a.gpr .r12 - BitVec.ofNat 64 1)
  have bx : ∀ x, b.readX x = a.readX x := fun x => readX_write _ _ _ _
  refine ⟨b, run_append ea (by rw [runBlock_cons, exec_subi (by decide) (by decide), runStep_some, runBlock_nil]),
    (sa.imp nil_sub fun _ h => h).trans ((Same.write a _ _).imp (fun _ h => h) nil_sub), ma,
    by rw [gpr_write_self, sa.gpr _ List.not_mem_nil], ?_, ?_, ?_, ?_⟩
  · simp only [pr, bx, p0, p1, half_xor]
  · simp only [pr, bx, p2, p3]
  · simp only [pr, bx, p4, p5]
  · simp only [pr, bx, p6, p7]

theorem kaKb_wp {KL KR : BitVec 64 × BitVec 64} {s : State} (h : Regs s.readX) (h10 : s.gpr .r10 = s.syms tableSym)
    (h45 : pr s (.f .vs4) (.f .vs5) = KR) (h0 : KInv KL KR s 0 s) : WP isa kaKb s (KInv KL KR s 3) := by
  refine WP.loop (M := isa) (fun n u => ∃ m, n + m = 3 ∧ m < 3 ∧ KInv KL KR s m u) (fun n u ⟨m, hn, hm, iu⟩ => ?_) 3 s ⟨0, rfl, by decide, h0⟩
  let a := u.write .r11 (BitVec.ofNat 64 2)
  have sa := iu.same.trans ((Same.write u .r11 (BitVec.ofNat 64 2)).imp (by decide) nil_sub)
  have ax : ∀ x, a.readX x = u.readX x := fun x => readX_write _ _ _ _
  refine WP.seq (WP.of_runBlock ⟨a, by rw [runBlock_cons, exec_li (by decide), runStep_some, runBlock_nil], WP.seq (WP.mono (kaPair_wp (s := a) (i := 2 * m)
    (h.congr fun x hx => sa.vec x ((by decide : ∀ x ∈ consts, x ∉ kall) x hx)) (by rw [sa.gpr _ (by decide), h10, sa.syms]) (by omega)
    ((gpr_write_of_ne _ _ (by decide)).trans iu.r3) (gpr_write_self _ _ _)) fun b ⟨sab, mb, b3, vb⟩ => ?_)⟩)
  obtain ⟨c, ec, sbc, mc, c12, v0, v2, v11, v6⟩ := kaNext_run b
  have sb := sa.trans (sab.imp (by decide) (by decide))
  have sc := sb.trans (sbc.imp (by decide) (by decide))
  have aw : pr a (.f .vs0) (.f .vs1) = kaW KL KR m := (pr_congr (ax _) (ax _)).trans (iu.now hm)
  rw [aw, kaD_pair _ _ _ hm] at vb
  have b2 : pr b (.f .vs2) (.f .vs3) = kaN KL KR m := (pr_congr (sab.vec _ (by decide)) (sab.vec _ (by decide))).trans
    ((pr_congr (ax _) (ax _)).trans iu.nxt)
  have b11 : pr b (.f .vs11) (.f .vs12) = pr u (.f .vs11) (.f .vs12) := (pr_congr (sab.vec _ (by decide)) (sab.vec _ (by decide))).trans
    (pr_congr (ax _) (ax _))
  have c12' : c.gpr .r12 = BitVec.ofNat 64 (3 - (m + 1)) := by
    rw [c12, sab.gpr _ (by decide), gpr_write_of_ne _ _ (by decide), iu.r12, VG.Offset.ofNat_sub_ofNat (by omega)]
    exact congrArg _ (by omega)
  have ic : KInv KL KR s (m + 1) c := by
    refine ⟨sc, mc.trans (mb.trans iu.mem), (sbc.gpr _ (by decide)).trans b3, c12', fun h2 => ?_, ?_, fun _ => ?_, fun h2 => ?_⟩
    · rw [v0, vb, b2]; exact kaW_succ KL KR m (by omega)
    · rw [v2, kaN, ite_eq_right (by omega), ← h45]; exact pr_congr (sb.vec _ (by decide)) (sb.vec _ (by decide))
    · rw [v11, vb]
    · rw [v6, b11, iu.last (by omega)]; rfl
  have ev : isa.eval (.nonzero .d .r12) c = some !(BitVec.ofNat 64 (3 - (m + 1)) == 0) := by rw [eval_nonzero_beq, c12']
  refine WP.of_runBlock ⟨c, ec, ?_⟩
  rcases (by omega : m = 2 ∨ m < 2) with rfl | hm2
  · exact .inl ⟨ev, ic⟩
  · exact .inr ⟨ev.trans (by rw [ne_zero_of (by omega) (by omega)]; rfl), 3 - (m + 1), by omega, m + 1, by omega, by omega, ic⟩

/-- The registers `kaHead` writes. -/
def hgs : List Reg := [.r0, .r3, .r10, .r11, .r12]
def hch : List VSR := [.f .vs0, .f .vs1, .f .vs2, .f .vs3, .f .vs4, .f .vs5, .v .v0, .v .v3] ++ consts

theorem kaHead_run (s : State) : ∃ t, runBlock isa kaHead s = some t ∧ Same hgs hch s t ∧ t.mem = s.mem ∧ Regs t.readX ∧
    t.gpr .r10 = t.syms tableSym ∧ pr t (.f .vs4) (.f .vs5) = (s.gpr .r8, s.gpr .r9) ∧
    KInv (s.gpr .r6, s.gpr .r7) (s.gpr .r8, s.gpr .r9) t 0 t := by
  obtain ⟨a, ea, sa, ma, va⟩ := toV_run s (x := .f .vs2) .r6
  obtain ⟨b, eb, sb, mb, vb⟩ := toV_run a (x := .f .vs3) .r7
  obtain ⟨c, ec, sc, mc, vc⟩ := toV_run b (x := .f .vs4) .r8
  obtain ⟨d, ed, sd, md, vd⟩ := toV_run c (x := .f .vs5) .r9
  let e := d.writeX (.f .vs0) (d.readX (.f .vs2) ^^^ d.readX (.f .vs4))
  let f := e.writeX (.f .vs1) (e.readX (.f .vs3) ^^^ e.readX (.f .vs5))
  obtain ⟨g, eg, sg, mg, g10⟩ := symAddr_run f (save := .r0) (d := .r10) (by decide) (by decide) tableSym
  obtain ⟨h, eh, sh, mh, rh⟩ := loadConsts_run g g10
  let i := h.write .r3 (BitVec.ofNat 64 288)
  let j := i.write .r12 (BitVec.ofNat 64 3)
  have se := Same.writeX d (.f .vs0) (d.readX (.f .vs2) ^^^ d.readX (.f .vs4))
  have sf := Same.writeX e (.f .vs1) (e.readX (.f .vs3) ^^^ e.readX (.f .vs5))
  have fj : Same hgs (.v .v3 :: consts) f j := (sg.imp (by decide) nil_sub).trans ((sh.imp (by decide) fun _ h => h).trans
    (((Same.write h _ _).imp (by decide) nil_sub).trans ((Same.write i _ _).imp (by decide) nil_sub)))
  have ej : j.readX = h.readX := funext fun x => (readX_write _ _ _ _).trans (readX_write _ _ _ _)
  have k : ∀ x ∈ [VSR.f .vs0, .f .vs1, .f .vs2, .f .vs3, .f .vs4, .f .vs5], j.readX x = f.readX x := fun x hx =>
    fj.vec x ((by decide : ∀ x ∈ [VSR.f .vs0, .f .vs1, .f .vs2, .f .vs3, .f .vs4, .f .vs5], x ∉ .v .v3 :: consts) x hx)
  have df : ∀ x, x ≠ .f .vs0 → x ≠ .f .vs1 → f.readX x = d.readX x := fun x h0 h1 =>
    (readX_writeX_of_ne _ _ h1).trans (readX_writeX_of_ne _ _ h0)
  have d2 : half (d.readX (.f .vs2)) 0 = s.gpr .r6 := by
    rw [sd.vec _ (by decide), sc.vec _ (by decide), sb.vec _ (by decide), va]
  have d3 : half (d.readX (.f .vs3)) 0 = s.gpr .r7 := by
    rw [sd.vec _ (by decide), sc.vec _ (by decide), vb, sa.gpr _ List.not_mem_nil]
  have d4 : half (d.readX (.f .vs4)) 0 = s.gpr .r8 := by
    rw [sd.vec _ (by decide), vc, sb.gpr _ List.not_mem_nil, sa.gpr _ List.not_mem_nil]
  have d5 : half (d.readX (.f .vs5)) 0 = s.gpr .r9 := by
    rw [vd, sc.gpr _ List.not_mem_nil, sb.gpr _ List.not_mem_nil, sa.gpr _ List.not_mem_nil]
  have f0 : f.readX (.f .vs0) = d.readX (.f .vs2) ^^^ d.readX (.f .vs4) :=
    (readX_writeX_of_ne _ _ (by decide)).trans (readX_writeX_self _ _ _)
  have f1 : f.readX (.f .vs1) = d.readX (.f .vs3) ^^^ d.readX (.f .vs5) := (readX_writeX_self _ _ _).trans
    (by rw [readX_writeX_of_ne _ _ (by decide), readX_writeX_of_ne _ _ (by decide)])
  refine ⟨j, ?_, ?_, ?_, by rw [ej]; exact rh, ?_, ?_, .refl _ _ _, rfl, ?_, gpr_write_self _ _ _, fun _ => ?_, ?_,
    fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · refine run_append (run_append (run_append (run_append (run_append (run_append (run_append ea eb) ec) ed) (u := f) ?_) eg) eh) ?_
    · rw [runBlock_cons, exec_xor, runStep_some, runBlock_cons, exec_xor, runStep_some, runBlock_nil]
    · rw [runBlock_cons, exec_li (by decide), runStep_some, runBlock_cons, exec_li (by decide), runStep_some, runBlock_nil]
  · exact ((sa.imp nil_sub (by decide)).trans ((sb.imp nil_sub (by decide)).trans ((sc.imp nil_sub (by decide)).trans
      ((sd.imp nil_sub (by decide)).trans ((se.imp nil_sub (by decide)).trans (sf.imp nil_sub (by decide))))))).trans
      (fj.imp (fun _ h => h) (by decide))
  · exact mh.trans (mg.trans ((OnlyX.writeX e _ _).mem.trans ((OnlyX.writeX d _ _).mem.trans (md.trans (mc.trans (mb.trans ma))))))
  · rw [gpr_write_of_ne _ _ (by decide), gpr_write_of_ne _ _ (by decide), sh.gpr _ (by decide), g10]
    exact (congrFun sh.syms _).symm
  · rw [pr, k _ (by decide), k _ (by decide), df _ (by decide) (by decide), df _ (by decide) (by decide), d4, d5]
  · rw [gpr_write_of_ne _ _ (by decide), gpr_write_self]
  · rw [pr, k _ (by decide), k _ (by decide), f0, f1, half_xor, half_xor, d2, d3, d4, d5]; rfl
  · rw [pr, k _ (by decide), k _ (by decide), df _ (by decide) (by decide), df _ (by decide) (by decide), d2, d3]; rfl

/-! ## Storing the subkeys -/

theorem regs_nm (x : Nat) : hiReg x ∉ [Reg.r4, .r0] ∧ loReg x ∉ [Reg.r4, .r0] := by
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ 4 ≤ x) with rfl | rfl | rfl | rfl | h
  iterate 4 decide
  simp [hiReg, loReg, List.getD_eq_getElem?_getD, List.getElem?_eq_none (l := [Reg.r6, .r8, .r10, .r3]) (by simpa using h),
    List.getElem?_eq_none (l := [Reg.r7, .r9, .r11, .r12]) (by simpa using h)]

/-- One subkey, at word `i` of `r5`. -/
theorem subkey_ok (s : State) {i v r : Nat} {hi : Bool} (hi34 : i < 34)
    (hw : InRegions s.wr (s.gpr .r5 + BitVec.ofNat 64 (8 * i)) 8) :
    ∃ s', runBlock isa (subkey i v r hi) s = some s' ∧
      s'.mem = s.mem.writeW (s.gpr .r5 + BitVec.ofNat 64 (8 * i))
        (rev64 (Proof.Camellia.rotHalf (s.gpr (hiReg v)) (s.gpr (loReg v)) r hi)) ∧ Same [.r4, .r0] [] s s' := by
  -- The two halves, `a` first.
  let a := if (r < 64) = (hi = true) then hiReg v else loReg v
  let b := if (r < 64) = (hi = true) then loReg v else hiReg v
  have hb : b ≠ .r4 := by
    have := regs_nm v
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    simp only [b]; split
    · exact this.2.1
    · exact this.1.1
  have hrot : Proof.Camellia.rotHalf (s.gpr (hiReg v)) (s.gpr (loReg v)) r hi =
      if r % 64 = 0 then s.gpr a else (s.gpr a <<< (r % 64)) ||| (s.gpr b >>> (64 - r % 64)) := by
    by_cases h64 : r < 64 <;> cases hi <;> simp [Proof.Camellia.rotHalf, a, b, h64]
  have hcode : subkey i v r hi =
      (if r % 64 = 0 then [movR .r4 a] else [.lsl .r4 a (r % 64), .lsr .d .r0 b (64 - r % 64), .logic .or .r4 .r4 .r0]) ++
        ([Instr.li .r0 (8 * i), .storeRev .d .r4 .r5 .r0] : List Instr) := by
    by_cases h64 : r < 64 <;> cases hi <;> simp [subkey, a, b, h64]
  have fst : ∃ t, runBlock isa (if r % 64 = 0 then [movR .r4 a] else [.lsl .r4 a (r % 64), .lsr .d .r0 b (64 - r % 64), .logic .or .r4 .r4 .r0]) s =
      some t ∧ Same [.r4, .r0] [] s t ∧ t.mem = s.mem ∧ t.gpr .r4 = Proof.Camellia.rotHalf (s.gpr (hiReg v)) (s.gpr (loReg v)) r hi := by
    by_cases h0 : r % 64 = 0
    · rw [ite_eq_left h0, hrot, ite_eq_left h0]
      exact ⟨s.write .r4 (s.gpr a), by rw [runBlock_cons, movR, exec_or_self, runStep_some, runBlock_nil],
        (Same.write s _ _).imp (by simp) nil_sub, rfl, gpr_write_self _ _ _⟩
    · rw [ite_eq_right h0, hrot, ite_eq_right h0]
      let c := s.write .r4 (s.gpr a <<< (r % 64))
      let d := c.write .r0 (c.gpr b >>> (64 - r % 64))
      refine ⟨d.write .r4 (d.gpr .r4 ||| d.gpr .r0), by
        rw [runBlock_cons, exec_lsl (by omega), runStep_some, runBlock_cons, exec_lsr_d (by omega), runStep_some, runBlock_cons,
          exec_logic, runStep_some, runBlock_nil],
        ((Same.write s _ _).imp (by simp) nil_sub).trans (((Same.write c _ _).imp (by simp) nil_sub).trans
          ((Same.write d _ _).imp (by simp) nil_sub)), rfl, ?_⟩
      rw [gpr_write_self, gpr_write_of_ne _ _ (by decide), gpr_write_self, gpr_write_self, gpr_write_of_ne _ _ hb]
  obtain ⟨t, et, st, mt, vt⟩ := fst
  let u := t.write .r0 (BitVec.ofNat 64 (8 * i))
  have u5 : u.gpr .r5 + u.gpr .r0 = s.gpr .r5 + BitVec.ofNat 64 (8 * i) := by
    rw [gpr_write_self, gpr_write_of_ne _ _ (by decide), st.gpr _ (by decide)]
  refine ⟨{ u with mem := u.mem.writeW (u.gpr .r5 + u.gpr .r0) (rev64 (u.gpr .r4)) }, ?_, ?_,
    (st.trans ((Same.write t _ _).imp (by simp) nil_sub)).mem _⟩
  · rw [hcode]
    refine run_append et ?_
    rw [runBlock_cons, exec_li (by omega), runStep_some, runBlock_cons, exec_storeRev_d (by decide) (by
      rw [u5]; show InRegions t.wr _ _; rw [st.wr]; exact hw), runStep_some, runBlock_nil]
  · show Mem.writeW _ _ _ = _
    rw [u5, gpr_write_of_ne _ _ (by decide), vt]; exact congrArg (Mem.writeW · _ _) mt

/-- Byte `j` of a byte-swapped word stored little-endian is byte `j` of the word, the most significant first. -/
theorem writeW_rev_byte (m : Mem) (a : Addr) (w : BitVec 64) {j : Nat} (hj : j < 8) :
    m.writeW a (rev64 w) (a + BitVec.ofNat 64 j) = Proof.Camellia.byteOf w j := by
  simp only [Mem.writeW, Mem.write, Mem.sub_ofNat_toNat a (show j < 2 ^ 64 by omega_arith),
    show j < 64 / 8 by omega_arith, ite_true, BitVec.setWidth_eq]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_extractLsb', Proof.Camellia.getLsbD_byteOf _ hj hk, show 8 * j + k = 8 * j + k from rfl]
  have := rev64_bit w (i := 7 - j) (j := k) (by omega_arith) hk
  rw [show 56 - 8 * (7 - j) + k = 8 * j + k by omega_arith] at this
  simp only [hk, decide_true, Bool.true_and, this]
  congr 1; omega_arith

/-- The subkey words `ks` from word `n` of `r5` on. -/
theorem storeSubkeys_ok (ks : List (Nat × Nat × Bool)) :
    ∀ (n : Nat) (s : State), (∀ i < ks.length, InRegions s.wr (s.gpr .r5 + BitVec.ofNat 64 (8 * (n + i))) 8) →
      n + ks.length ≤ 34 →
    ∃ s', runBlock isa ((ks.zipIdx n).flatMap fun ((v, r, hi), i) => subkey i v r hi) s = some s' ∧
      (∀ i < ks.length, ∀ j < 8,
        s'.mem (s.gpr .r5 + BitVec.ofNat 64 (8 * (n + i) + j)) =
          Proof.Camellia.byteOf (Proof.Camellia.rotHalf (s.gpr (hiReg (ks.getD i (0, 0, true)).1))
            (s.gpr (loReg (ks.getD i (0, 0, true)).1)) (ks.getD i (0, 0, true)).2.1
            (ks.getD i (0, 0, true)).2.2) j) ∧
      Frame [⟨s.gpr .r5 + BitVec.ofNat 64 (8 * n), 8 * ks.length⟩] s.mem s'.mem ∧
      Same [.r4, .r0] [] s s' := by
  induction ks with
  | nil => intro n s _ _; exact ⟨s, rfl, fun i hi => by simp at hi, Frame.refl _ _, .refl _ _ _⟩
  | cons k ks ih =>
    intro n s hw hfit
    obtain ⟨v, r, hi⟩ := k
    simp only [List.length_cons] at hfit
    obtain ⟨s₁, e₁, m₁, g₁⟩ := subkey_ok s (i := n) (v := v) (r := r) (hi := hi) (by omega_arith)
      (by simpa using hw 0 (by simp))
    have hx2 : s₁.gpr .r5 = s.gpr .r5 := g₁.gpr _ (by decide)
    obtain ⟨s', e', b', f', g'⟩ := ih (n + 1) s₁
      (fun i hi => by
        rw [g₁.wr, hx2, show n + 1 + i = n + (i + 1) by omega_arith]
        exact hw (i + 1) (by simp; omega_arith)) (by omega_arith)
    refine ⟨s', by
      rw [List.zipIdx_cons, List.flatMap_cons]; exact run_append e₁ e',
      fun i hi j hj => ?_, ?_, g₁.trans g'⟩
    · cases i with
      | zero =>
        have hout : ∀ R ∈ [(⟨s₁.gpr .r5 + BitVec.ofNat 64 (8 * (n + 1)), 8 * ks.length⟩ : Region)],
            ¬ R.Contains (s.gpr .r5 + BitVec.ofNat 64 (8 * (n + 0) + j)) 1 := fun R hR => by
          simp only [List.mem_singleton] at hR; subst hR; rw [hx2]
          by_cases h0 : ks.length = 0
          · simp only [Region.Contains, h0]; omega_arith
          · exact not_contains_off _ (Or.inl (by omega_arith)) (by omega_arith) (by omega_arith) (by omega_arith)
        rw [f' _ hout, m₁, Nat.add_zero, ← addr_add, writeW_rev_byte _ _ _ hj]
        simp only [List.getD_cons_zero]
      | succ i =>
        have := b' i (by simp at hi; omega_arith) j hj
        simp only [hx2, g₁.gpr _ (regs_nm _).1,
          g₁.gpr _ (regs_nm _).2] at this
        rw [show n + (i + 1) = n + 1 + i by omega_arith, this, List.getD_cons_succ]
    · have f₁ : Frame [⟨s.gpr .r5 + BitVec.ofNat 64 (8 * n), 8 * ((v, r, hi) :: ks).length⟩] s.mem s₁.mem := by
        rw [m₁]; exact frame_writeW _ (Region.sub_prefix (by simp only [List.length_cons]; omega_arith))
      refine f₁.trans (f'.sub fun R hR => ⟨_, List.mem_singleton_self _, ?_⟩)
      simp only [List.mem_singleton] at hR; subst hR
      rw [hx2]
      exact VG.Offset.sub _ (by omega_arith) (by simp; omega_arith)


/-- The stores of one key length's subkeys. -/
theorem stores_wp {s : State} {S : Addr} {len : Nat} {key : List Byte} {ks : List (Nat × Nat × Bool)}
    (hS : s.gpr .r5 = S) (hw : (⟨S, 272⟩ : Region) ∈ s.wr) (hv : ∀ k ∈ ks, k.1 < 4) (hks : ks.length ≤ 34)
    (hg : ∀ v < 4, s.gpr (hiReg v) = hiW ((Proof.Camellia.keyVals key).getD v 0) ∧
      s.gpr (loReg v) = loW ((Proof.Camellia.keyVals key).getD v 0))
    (hlen : 8 * Spec.Camellia.scheduleLength (Spec.Camellia.rounds len) = 8 * ks.length)
    (hks' : ks = if key.length = 16 then Impl.Camellia.subkeys128 else Impl.Camellia.subkeys256) :
    WP isa (.block (storeSubkeys ks)) s fun t => Same [.r4, .r0] [] s t ∧
      Spec.Camellia.bytesAt t.mem S (8 * Spec.Camellia.scheduleLength (Spec.Camellia.rounds len)) =
        Spec.Camellia.scheduleBytes (Spec.Camellia.expandKey key) := by
  obtain ⟨t, et, bt, -, st⟩ := storeSubkeys_ok ks 0 s (fun i hi => ⟨_, hw, by
    rw [hS]; exact VG.Offset.contains_base _ (by omega) (by omega)⟩) (by omega)
  refine WP.of_runBlock ⟨t, et, st, ?_⟩
  rw [hlen, Proof.Camellia.schedule_of_stores (H := fun v => s.gpr (hiReg v)) (L := fun v => s.gpr (loReg v)) hv hg
    (by rw [← hS]; exact bt), Spec.Camellia.scheduleBytes, Proof.Camellia.scheduleWords_expandKey, ← hks']; rfl

/-! ## The whole function -/

theorem kaTail_run (s : State) : ∃ t, runBlock isa kaTail s = some t ∧ Same [.r10, .r11, .r3, .r12, .r4] [.v .v0] s t ∧
    t.mem = s.mem ∧ (t.gpr .r10, t.gpr .r11) = pr s (.f .vs6) (.f .vs7) ∧ (t.gpr .r3, t.gpr .r12) = pr s (.f .vs11) (.f .vs12) ∧
    t.gpr .r4 = s.gpr .r4 - BitVec.ofNat 64 16 := by
  obtain ⟨a, ea, sa, ma, va⟩ := fromV_run s .r10 (x := .f .vs6)
  obtain ⟨b, eb, sb, mb, vb⟩ := fromV_run a .r11 (x := .f .vs7)
  obtain ⟨c, ec, sc, mc, vc⟩ := fromV_run b .r3 (x := .f .vs11)
  obtain ⟨d, ed, sd, md, vd⟩ := fromV_run c .r12 (x := .f .vs12)
  let e := d.write .r4 (d.gpr .r4 - BitVec.ofNat 64 16)
  have ge : ∀ r, r ≠ .r4 → e.gpr r = d.gpr r := fun r hr => gpr_write_of_ne _ _ hr
  refine ⟨e, run_append (run_append (run_append (run_append ea eb) ec) ed) (by
      rw [runBlock_cons, exec_subi (by decide) (by decide), runStep_some, runBlock_nil]),
    (sa.imp (by decide) (by decide)).trans ((sb.imp (by decide) (by decide)).trans ((sc.imp (by decide) (by decide)).trans
      ((sd.imp (by decide) (by decide)).trans ((Same.write d _ _).imp (by decide) nil_sub)))),
    md.trans (mc.trans (mb.trans ma)), ?_, ?_, ?_⟩
  · rw [ge _ (by decide), ge _ (by decide), sd.gpr _ (by decide), sd.gpr _ (by decide), sc.gpr _ (by decide), sc.gpr _ (by decide),
      sb.gpr _ (by decide), va, vb, sa.vec _ (by decide)]; rfl
  · rw [ge _ (by decide), ge _ (by decide), sd.gpr _ (by decide), vc, vd, sc.vec _ (by decide), sb.vec _ (by decide), sb.vec _ (by decide),
      sa.vec _ (by decide), sa.vec _ (by decide)]; rfl
  · rw [gpr_write_self, sd.gpr _ (by decide), sc.gpr _ (by decide), sb.gpr _ (by decide), sa.gpr _ (by decide)]

/-- The key schedule's contract on PPC64LE. -/
def expandKeyPPC64LE : Contract isa where
  pre s :=
    let key : Region := ⟨s.gpr .r3, (s.gpr .r4).toNat⟩
    let sched : Region := ⟨s.gpr .r5, 272⟩
    s.rd = [key] ∧ s.wr = [sched] ∧
      ((s.gpr .r4).toNat = 16 ∨ (s.gpr .r4).toNat = 24 ∨ (s.gpr .r4).toNat = 32)
  post s s' :=
    Spec.Camellia.bytesAt s'.mem (s.gpr .r5)
        (8 * Spec.Camellia.scheduleLength (Spec.Camellia.rounds (s.gpr .r4).toNat)) =
      Spec.Camellia.scheduleBytes
        (Spec.Camellia.expandKey (Spec.Camellia.bytesAt s.mem (s.gpr .r3) (s.gpr .r4).toNat))
  pub s₁ s₂ := s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.gpr .r5 = s₂.gpr .r5 ∧ s₁.sp = s₂.sp

/-- The registers the key schedule writes. -/
def egs : List Reg := [.r0, .r3, .r4, .r6, .r7, .r8, .r9, .r10, .r11, .r12]
def ech : List VSR := kall ++ hch

theorem egs_preserved : ∀ r ∈ preserved, r ∉ egs := by decide

theorem expandKey_correct (s : State) (hs : expandKeyPPC64LE.pre s) :
    ∃ t s', Exec isa expandKey s t s' ∧ abiPreserved s s' ∧ expandKeyPPC64LE.post s s' := by
  obtain ⟨hrd, hwr, hlen⟩ := hs
  show WP isa expandKey s fun s' => abiPreserved s s' ∧ expandKeyPPC64LE.post s s'
  refine WP.seq (WP.mono (loadKey_wp (len := (s.gpr .r4).toNat) (by rw [hrd]; exact List.mem_cons_self)
    (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) hlen) fun a ⟨sa, ma, kl, kr⟩ => ?_)
  let key := Spec.Camellia.bytesAt s.mem (s.gpr .r3) (s.gpr .r4).toNat
  have hklen : key.length = (s.gpr .r4).toNat := by simp [key, Spec.Camellia.bytesAt]
  obtain ⟨b, eb, sb, mb, rb, b10, b45, ib⟩ := kaHead_run a
  rw [kl, kr] at ib
  rw [kr] at b45
  refine WP.seq (WP.of_runBlock ⟨b, eb, WP.seq (WP.mono (kaKb_wp rb b10 b45 ib) fun c ic => ?_)⟩)
  obtain ⟨d, ed, sd, md, d2, d3, d4⟩ := kaTail_run c
  obtain ⟨hA, hB⟩ := Proof.Camellia.kaD_eq (Spec.Camellia.klkr key).1 (Spec.Camellia.klkr key).2
  rw [ic.prev (by decide)] at d2
  rw [ic.last (by decide)] at d3
  replace d2 := d2.trans hA
  replace d3 := d3.trans hB
  have sbd := (ic.same.imp (gs' := egs) (ch' := ech) (by decide) (by decide)).trans (sd.imp (by decide) (by decide))
  have se : Same egs ech s d := (sa.imp (by decide) nil_sub).trans ((sb.imp (by decide) (by decide)).trans sbd)
  have d67 : ∀ r ∈ [Reg.r6, .r7, .r8, .r9], d.gpr r = a.gpr r := fun r hr => by
    rw [sd.gpr _ ((by decide : ∀ r ∈ [Reg.r6, .r7, .r8, .r9], r ∉ [Reg.r10, .r11, .r3, .r12, .r4]) r hr),
      ic.same.gpr _ ((by decide : ∀ r ∈ [Reg.r6, .r7, .r8, .r9], r ∉ kgs) r hr),
      sb.gpr _ ((by decide : ∀ r ∈ [Reg.r6, .r7, .r8, .r9], r ∉ hgs) r hr)]
  have hg : ∀ v < 4, d.gpr (hiReg v) = hiW ((Proof.Camellia.keyVals key).getD v 0) ∧
      d.gpr (loReg v) = loW ((Proof.Camellia.keyVals key).getD v 0) := fun v hv => by
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) with rfl | rfl | rfl | rfl
    · exact ⟨(d67 .r6 (by decide)).trans (congrArg Prod.fst kl), (d67 .r7 (by decide)).trans (congrArg Prod.snd kl)⟩
    · exact ⟨(d67 .r8 (by decide)).trans (congrArg Prod.fst kr), (d67 .r9 (by decide)).trans (congrArg Prod.snd kr)⟩
    · exact ⟨congrArg Prod.fst d2, congrArg Prod.snd d2⟩
    · exact ⟨congrArg Prod.fst d3, congrArg Prod.snd d3⟩
  have ev : isa.eval (.zero .d .r4) d = some (decide ((s.gpr .r4).toNat = 16)) := by
    rw [eval_zero, d4, ic.same.gpr _ (by decide), sb.gpr _ (by decide), sa.gpr _ (by decide)]
    conv => lhs; rw [show s.gpr .r4 = BitVec.ofNat 64 (s.gpr .r4).toNat by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]]
    rw [VG.Offset.ofNat_sub_ofNat_beq (by omega) (by decide)]
  have d5 : d.gpr .r5 = s.gpr .r5 := se.gpr _ (by decide)
  have hw : (⟨s.gpr .r5, 272⟩ : Region) ∈ d.wr := by rw [se.wr, hwr]; exact List.mem_cons_self
  have fin : ∀ t, Same [.r4, .r0] [] d t ∧ Spec.Camellia.bytesAt t.mem (s.gpr .r5) (8 * Spec.Camellia.scheduleLength (Spec.Camellia.rounds (s.gpr .r4).toNat)) =
      Spec.Camellia.scheduleBytes (Spec.Camellia.expandKey key) → abiPreserved s t ∧ expandKeyPPC64LE.post s t := fun t ⟨st, bt⟩ =>
    have q := se.trans (st.imp (by decide) nil_sub)
    ⟨⟨fun r hr => q.gpr r (egs_preserved r hr), q.sp, q.lr⟩, bt⟩
  refine WP.seq (WP.of_runBlock ⟨d, ed, WP.ite _ ev (fun h16 => ?_) fun h16 => ?_⟩)
  · have h16 := of_decide_eq_true h16
    exact WP.mono (stores_wp d5 hw Proof.Camellia.subkeys_lt4.1 (by rw [Proof.Camellia.subkeys_length.1]; decide) hg
      (by rw [h16, Proof.Camellia.subkeys_length.1]; rfl) (by rw [hklen, ite_eq_left h16])) fin
  · have h16 := of_decide_eq_false h16
    exact WP.mono (stores_wp d5 hw Proof.Camellia.subkeys_lt4.2 (by rw [Proof.Camellia.subkeys_length.2]) hg
      (by rw [Proof.Camellia.subkeys_length.2]; simp only [Spec.Camellia.rounds, h16, ↓reduceIte]; rfl)
      (by rw [hklen, ite_eq_right h16])) fin

theorem expandKeyTaint_agree (s₁ s₂ : State) (_ : expandKeyPPC64LE.pre s₁) (_ : expandKeyPPC64LE.pre s₂)
    (hp : expandKeyPPC64LE.pub s₁ s₂) : VG.PPC64LE.Taint.Agree (Taint.ofRegs [.r3, .r4, .r5]) s₁ s₂ := by
  obtain ⟨h1, h2, h3, hsp⟩ := hp
  refine ⟨hsp, fun r hr => ?_⟩
  simp only [VG.PPC64LE.Taint.mem_ofRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> with_reducible assumption

theorem expandKey_ct : ConstantTime isa expandKeyPPC64LE.pre expandKeyPPC64LE.pub expandKey :=
  VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4, .r5]) expandKeyTaint_agree (by taint_decide)

/-- A state satisfying the precondition (a key of 16 bytes). -/
def expandKeySat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 16 | .r5 => 0x3000 | _ => 0
  lr := 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 16⟩]
  wr := [⟨0x3000, 272⟩]

theorem expandKey_verified : Verified target expandKey (Spec.Camellia.expandKeyContract abi) :=
  Verified.of_correct expandKey_correct expandKey_ct (by
    sig_implies [Spec.Camellia.expandKeyContract, Spec.Camellia.expandKeySig, Spec.Camellia.expandKeyPre,
      Spec.Camellia.expandKeyPost, expandKeyPPC64LE, abi, argRegs] [expandKeySat] using expandKeySat)

end VG.Proof.Camellia.PPC64LE
