module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Pair
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Sel4
public import VerifiedGarbage.Proof.Fe48.X86_64.P384HComb4Run
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem

/-!
# P-384 on x86-64 with AVX512_IFMA: a step of the comb of four rounds

The next entries, written to slot `SN` while an addition runs (`mid`), and
what each half's view keeps of the slots meanwhile.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64.P384.HComb4

open VG VG.X86_64
open VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Proof.Weierstrass.OddComb (sgn)
open VG.Impl.Fe48.X86_64 VG.Impl.Fe48.X86_64.Comb VG.Impl.Fe48.X86_64.P384.HComb4
open VG.Proof.Mont VG.Proof.Mont.X86_64
open VG.Proof.Fe48.X86_64 VG.Proof.Fe48.X86_64.Comb VG.Proof.P256.X86_64.Ifma
open VG.Proof.Fe48.X86_64.Wide (nmem view Geo)
open VG.Proof.Fe48.X86_64.P384.Quad (geo4 sn2)
open VG.Proof.Fe48.X86_64.P384.Pair (PI ent pair_hold pairC_ok)
open VG.Impl.Rsa.X86_64.CrtIfma (at_ vreg)
open VG.Spec.P384 (p)

/-! ## What the views keep -/

section
variable {base : Addr}

theorem hdu_unch {m : Nat} [NeZero m] {U : Fu} {s t : State} {n : Nat} {W : List (Nat × Nat)} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base)
    (hU : Unch base W s.mem t.mem) {a : Ent} (ha : 32 ≤ a.b ∧ a.b + n ≤ 2 ^ 20 ∧ a.k < 4) {x : Fin m}
    (hW : ∀ w ∈ W, ∀ j < n, 32 * (a.b + j - 32) + 8 * a.k + 8 ≤ w.1 ∨ w.1 + w.2 ≤ 32 * (a.b + j - 32) + 8 * a.k)
    (h : Hdu U 0 n s a x) : Hdu U 0 n t a x := by
  have e : ∀ j < n, pl 0 t (a.b + j) a.k = pl 0 s (a.b + j) a.k := fun j hj => by
    rw [pl_slot hs (by omega), pl_slot ht (by omega), hU.word (fun w hw => hW w hw j hj) (by omega)]
  refine ⟨fun j hj => by rw [e j hj]; exact h.bd j hj, ?_⟩
  rw [← h.val]
  exact congrArg _ (sumL_congr fun j hj => e j (List.mem_range.1 hj))

theorem holdsu_keep {m n : Nat} [NeZero m] {U : Fu} {s t : State} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) {W : List (Nat × Nat)}
    (hU : Unch base W s.mem t.mem) {lo hi : Nat} (hW : ∀ w ∈ W, w.1 + w.2 ≤ 32 * (lo - 32) ∨ 32 * (hi - 32) ≤ w.1) {K : List Ent}
    (hK : ∀ a ∈ K, lo ≤ a.b ∧ a.b + n ≤ hi ∧ a.k < 4) (h0 : 32 ≤ lo ∧ hi ≤ 2 ^ 20) {x : Nat → Fin m}
    (h : Holdsu U 0 n s K x) : Holdsu U 0 n t K x := fun i hi' => by
  have ha : K.getD i .zero ∈ K := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; exact List.getElem_mem _
  obtain ⟨h1, h2, h3⟩ := hK _ ha
  exact hdu_unch hs ht hU ⟨by omega, by omega, h3⟩ (fun w hw j hj => by have := hW w hw; omega) (h i hi')

/-- The views of memories that differ only in slot `SN`'s rows and apart from the slots and the masks differ only in slot `SN`'s. -/
theorem view_unch_sn {m m' : Mem} {W : List (Nat × Nat)} (hU : Unch base ((6144, 512) :: W) m m')
    (hW : ∀ w ∈ W, (w.1 + w.2 ≤ 4096 ∨ 7168 ≤ w.1) ∧ (w.1 + w.2 ≤ 3536 ∨ 3600 ≤ w.1)) {h : Nat} (hh : h < 2) :
    Unch base ((5120, 256) :: W) (nmem geo4 base h m) (nmem geo4 base h m') := by
  intro x hx
  have e : x = off base (ofs base x) := (Wide.off_ofs base x).symm
  have hlt : ofs base x < 2 ^ 64 := (x - base).isLt
  generalize ofs base x = o at hx hlt e
  subst e
  rw [Wide.nmem_off hlt, Wide.nmem_off hlt]
  have key (q : Nat) (hq : q < 2 ^ 64) (h' : (q < 6144 ∨ 6656 ≤ q) ∧ ∀ w ∈ W, q < w.1 ∨ w.1 + w.2 ≤ q) : m' (off base q) = m (off base q) :=
    hU _ fun w hw => by
      rw [Wide.ofs_off' _ hq]
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · dsimp only; omega
      · exact h'.2 w hw
  have hx0 := hx (5120, 256) List.mem_cons_self
  have hxW : ∀ w ∈ W, o < w.1 ∨ w.1 + w.2 ≤ o := fun w hw => hx w (List.mem_cons_of_mem _ hw)
  have gn : geo4.n = 4096 := rfl
  have gl : geo4.l = 1536 := rfl
  have gw : geo4.w = 4096 := rfl
  have gk : geo4.k = 3296 := rfl
  unfold Geo.src
  by_cases h1 : geo4.n ≤ o ∧ o < geo4.n + geo4.l
  · rw [ite_eq_left h1]
    exact key _ (by omega) ⟨by omega, fun w hw => by have := (hW w hw).1; omega⟩
  · rw [ite_eq_right h1]
    by_cases h2 : geo4.w ≤ o ∧ o < geo4.w + 2 * geo4.l
    · rw [ite_eq_left h2]
    · rw [ite_eq_right h2]
      by_cases h3 : geo4.k + 240 ≤ o ∧ o < geo4.k + 272
      · rw [ite_eq_left h3]; exact key _ (by omega) ⟨by omega, fun w hw => by have := (hW w hw).2; have := hxW w hw; omega⟩
      · rw [ite_eq_right h3]; exact key _ hlt ⟨by omega, hxW⟩

end

/-! ## Blocks of a few instructions -/

section
variable {base : Addr}

theorem store1_ok {s : State} (hs : Scr s base 8192) {d : Nat} (hd : d + 8 ≤ 8192) (r : Reg) :
    WP isa (.block [.store (at_ .rdi d) r]) s fun t => KeepRegs [] s t ∧ Unch base [(d, 8)] s.mem t.mem ∧ word t.mem base d = s.gpr r := by
  have nw := hs.nowrap
  have e : s.ea (at_ .rdi d) = base + BitVec.ofNat 64 d := by rw [Fe48.X86_64.ea_at, hs.rdi]
  have r' := in_wr hs (d := d) (n := 8) (by omega) (by decide)
  have U : Outside base d 8 s.mem (s.mem.writeW (base + BitVec.ofNat 64 d) (s.gpr r)) := writeW_outside _ _ _ (by omega)
  have e0 : exec (.store (at_ .rdi d) r) s = some { s with mem := s.mem.writeW (base + BitVec.ofNat 64 d) (s.gpr r) } := by
    simp only [exec, State.store64, e, r', ite_true]
  exact WP.block_cons_iff.2 ⟨_, e0, WP.block_nil ⟨⟨fun _ _ => rfl, rfl, rfl⟩, U.unch, word_writeW_self _ _ _ _⟩⟩

theorem addRbx_ok (s : State) {i c : Nat} (hc : c < 2 ^ 31) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .add .rbx (.imm (BitVec.ofNat 32 c))]) s fun t => (t.gpr .rbx = BitVec.ofNat 64 (i + c) ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  have e := se_imm hc
  refine wpk _ ?_ rfl
  xrun [hb, e]
  rw [BitVec.ofNat_add]

theorem subRbx_ok (s : State) {i c : Nat} (hc : c < 2 ^ 31) (hi : c ≤ i) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .sub .rbx (.imm (BitVec.ofNat 32 c))]) s fun t => (t.gpr .rbx = BitVec.ofNat 64 (i - c) ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  have e := se_imm hc
  refine wpk _ ?_ rfl
  xrun [hb, e]
  rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) hi]

theorem mov1312_ok (s : State) : WP isa (.block [.mov .r13 (.reg .r12)]) s fun t => (t.gpr .r13 = s.gpr .r12 ∧ t.mem = s.mem) ∧ KeepRegs [.r13] s t := by
  refine wpk _ ?_ rfl
  xrun []

end

/-! ## The next entries -/

section
variable {base T : Addr}

/-- The entry of digit `j`, from the table at `T`, `y` negated if its top tooth is clear. -/
def tent (m : Mem) (T : Addr) (X j : Nat) : Fin p × Fin p :=
  (Fin.ofNat p (wordsVal m T (3072 * (j % 16) + 96 * hIdx X 6 4 j 0) 6),
    sgn (!hTop X 6 4 j 0) (Fin.ofNat p (wordsVal m T (3072 * (j % 16) + 96 * hIdx X 6 4 j 0 + 48) 6)))

/-- The registers `mid` changes (`rbx` back to what it was). -/
def midR : List Reg := [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12, .r13, .rbx]
/-- The memory it writes. -/
def midW : List (Nat × Nat) := [(3008, 96), (3136, 96), (3776, 192), (3696, 64), (6144, 512)]

theorem tent_eq {m : Mem} {en : Nat} {X j : Nat} {mT : Mem}
    (h : ∀ i < 12, word m base (en + 8 * i) = mT.readW (T + BitVec.ofNat 64 (3072 * (j % 16) + 96 * hIdx X 6 4 j 0 + 8 * i)) 64) (b : Bool) (hb : b = !hTop X 6 4 j 0) :
    (Fin.ofNat p (wordsVal m (base + BitVec.ofNat 64 en) 0 6), sgn b (Fin.ofNat p (wordsVal m (base + BitVec.ofNat 64 en) 48 6))) = tent mT T X j := by
  subst hb
  unfold tent
  rw [words_eq (m' := mT) (B' := T) 6 0 (3072 * (j % 16) + 96 * hIdx X 6 4 j 0) fun i hi => by
      rw [Mont.word, Mont.word, off, off, Offset.add_add, Nat.zero_add]; exact h i (by omega),
    words_eq (m' := mT) (B' := T) 6 48 (3072 * (j % 16) + 96 * hIdx X 6 4 j 0 + 48) fun i hi => by
      rw [Mont.word, Mont.word, off, off, Offset.add_add, show 3072 * (j % 16) + 96 * hIdx X 6 4 j 0 + 48 + 8 * i = 3072 * (j % 16) + 96 * hIdx X 6 4 j 0 + 8 * (6 + i) by omega]
      have := h (6 + i) (by omega)
      rw [show en + 8 * (6 + i) = en + (48 + 8 * i) by omega] at this
      exact this]

theorem mid_ok {X : Nat} {s : State} (hs : Scr s base 8192) (h10 : s.gpr .r10 = base + BitVec.ofNat 64 3296) (hT : HTab4 base T s) (hB : Bits4 X base s.mem)
    {j : Nat} (hj : j + 17 < 32) (hb : s.gpr .rbx = BitVec.ofNat 64 j)
    (hm : s.mem.readW (base + BitVec.ofNat 64 (3296 + 96)) 64 = BitVec.ofNat 64 (2 ^ 48 - 1))
    (hmk : ∀ j < 4, s.mem.readW (base + BitVec.ofNat 64 (3296 + 136 + 8 * j)) 64 = if j = 1 then BitVec.allOnes 64 else 0)
    (hsg0 : ∀ k < 8, k ≠ 1 → k ≠ 5 → s.mem.readW (base + BitVec.ofNat 64 (SG4 + 8 * k)) 64 = 0) :
    WP isa mid.inline s fun t => KeepRegs midR s t ∧ t.gpr .rbx = s.gpr .rbx ∧ Unch base midW s.mem t.mem ∧ t.syms = s.syms ∧
      t.gpr .r13 = sg false ∧ t.gpr .r12 = sg false ∧
      (∀ k < 8, t.mem.readW (base + BitVec.ofNat 64 (SG4 + 8 * k)) 64 =
        if k = 1 then sg (!hTop X 6 4 (j + 1) 0) else if k = 5 then sg (!hTop X 6 4 (j + 17) 0) else 0) ∧
      ∀ h < 2, Holdsu U8 0 8 (view geo4 base h t) sn2 (fun i => if i = 0 then (tent s.mem T X (j + 1 + 16 * h)).1 else (tent s.mem T X (j + 1 + 16 * h)).2) := by
  have nw := hs.nowrap
  have e0 : mid.inline = .seq (.block [.alu .add .rbx (.imm (BitVec.ofNat 32 1))]) (.seq (selBody EN4)
      (.seq (.block [.store (at_ .rdi (SG4 + 8)) .r9, .mov .r13 (.reg .r12), .alu .add .rbx (.imm (BitVec.ofNat 32 16))]) (.seq (selBody EN24)
      (.block (([.store (at_ .rdi (SG4 + 40)) .r9, .alu .sub .rbx (.imm (BitVec.ofNat 32 17))] : List Instr) ++ pairC))))) := rfl
  rw [e0]
  -- rbx + 1
  refine WP.seq (WP.mono_syms (addRbx_ok s (c := 1) (by decide) hb) fun a ⟨⟨ab, am⟩, ka⟩ sa => ?_)
  have ha := hs.of_keepRegs ka (by decide)
  -- the first entry
  refine WP.seq (WP.mono_syms (selBody_ok ha (T := T) (X := X) ⟨by rw [sa]; exact hT.sym, by rw [ka.rd, ka.wr]; exact hT.rd, hT.far⟩ (by rw [am]; exact hB)
    (en := EN4) (Or.inl (by decide)) (by decide) (j := j + 1) (by omega) ab) fun b ⟨kb, ub, b12, b9, sb, wb⟩ sb' => ?_)
  have hb' := ha.of_keepRegs kb (by decide)
  -- its sign, and rbx + 16
  refine WP.seq ?_
  rw [show ([.store (at_ .rdi (SG4 + 8)) .r9, .mov .r13 (.reg .r12), .alu .add .rbx (.imm (BitVec.ofNat 32 16))] : List Instr) =
    [.store (at_ .rdi (SG4 + 8)) .r9] ++ [.mov .r13 (.reg .r12)] ++ [.alu .add .rbx (.imm (BitVec.ofNat 32 16))] from rfl, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono_syms (store1_ok hb' (d := SG4 + 8) (by decide) .r9) fun c ⟨kc, uc, wc⟩ sc => ?_
  have hc := hb'.of_keepRegs kc (by decide)
  refine WP.mono_syms (mov1312_ok c) fun c' ⟨⟨c13, cm⟩, kc'⟩ sc' => ?_
  have hc' := hc.of_keepRegs kc' (by decide)
  have cbx : c'.gpr .rbx = BitVec.ofNat 64 (j + 1) := by rw [kc'.gpr _ (by decide), kc.gpr _ (by decide), kb.gpr _ (by decide), ab]
  refine WP.mono_syms (addRbx_ok c' (c := 16) (by decide) cbx) fun d ⟨⟨db, dm⟩, kd⟩ sd => ?_
  have hd := hc'.of_keepRegs kd (by decide)
  -- what the second selection reads
  have Ubd : Unch base [(EN4, 96), (3776, 192), (SG4 + 8, 8)] s.mem d.mem := by
    rw [dm, cm, ← am]; exact ub.trans uc
  have Td : HTab4 base T d := ⟨by rw [sd, sc', sc, sb', sa]; exact hT.sym,
    by rw [kd.rd, kd.wr, kc'.rd, kc'.wr, kc.rd, kc.wr, kb.rd, kb.wr, ka.rd, ka.wr]; exact hT.rd, hT.far⟩
  have Bd : Bits4 X base d.mem := fun q hq => by
    rw [Ubd _ fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rw [Wide.ofs_off' base (by omega)]
      rcases hw with rfl | rfl | rfl <;> (dsimp only [SG4, EN4]; omega)]
    exact hB q hq
  refine WP.seq (WP.mono_syms (selBody_ok hd Td Bd (en := EN24) (Or.inl (by decide)) (by decide) (j := j + 1 + 16) (by omega) (by rw [db])) fun e ⟨ke, ue, e12, e9, se, we⟩ se' => ?_)
  have he := hd.of_keepRegs ke (by decide)
  rw [show ([.store (at_ .rdi (SG4 + 40)) .r9, .alu .sub .rbx (.imm (BitVec.ofNat 32 17))] : List Instr) ++ pairC =
    [.store (at_ .rdi (SG4 + 40)) .r9] ++ ([.alu .sub .rbx (.imm (BitVec.ofNat 32 17))] ++ pairC) from rfl, WP.block_append_iff]
  refine WP.mono_syms (store1_ok he (d := SG4 + 40) (by decide) .r9) fun f ⟨kf, uf, wf⟩ sf => ?_
  have hf := he.of_keepRegs kf (by decide)
  have fbx : f.gpr .rbx = BitVec.ofNat 64 (j + 1 + 16) := by rw [kf.gpr _ (by decide), ke.gpr _ (by decide), db]
  rw [WP.block_append_iff]
  refine WP.mono_syms (subRbx_ok f (c := 17) (by decide) (by omega) fbx) fun g ⟨⟨gb, gm⟩, kg⟩ sg' => ?_
  have hg := hf.of_keepRegs kg (by decide)
  -- the memory before the pair conversion
  have Usg : Unch base midW s.mem g.mem := by
    rw [gm]
    refine ((((Ubd.trans ue).trans uf)).cover fun w hw => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(3136, 96), by simp [midW], by simp [EN4], by simp [EN4]⟩
    · exact ⟨(3776, 192), by simp [midW], Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(3696, 64), by simp [midW], by simp [SG4], by simp [SG4]⟩
    · exact ⟨(3008, 96), by simp [midW], by simp [EN24], by simp [EN24]⟩
    · exact ⟨(3776, 192), by simp [midW], Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(3696, 64), by simp [midW], by simp [SG4], by simp [SG4]⟩
  have kg0 : KeepRegs midR s g := ((((((ka.mono (by decide)).trans (kb.mono (by decide))).trans (kc.mono (by decide))).trans (kc'.mono (by decide))).trans
    (kd.mono (by decide))).trans (ke.mono (by decide))).trans ((kf.mono (by decide)).trans (kg.mono (by decide)))
  have g10 : g.gpr .r10 = base + BitVec.ofNat 64 3296 := by rw [kg0.gpr _ (by decide)]; exact h10
  have rdS (dd : Nat) (hd1 : dd + 8 ≤ 3008 ∨ 3104 ≤ dd) (hd2 : dd + 8 ≤ 3136 ∨ 3232 ≤ dd) (hd3 : dd + 8 ≤ 3696 ∨ 3760 ≤ dd) (hd4 : dd + 8 ≤ 3776 ∨ 3968 ≤ dd)
      (hd5 : dd + 8 ≤ 6144 ∨ 6656 ≤ dd) (hd6 : dd + 8 ≤ 8192) :
      g.mem.readW (base + BitVec.ofNat 64 dd) 64 = s.mem.readW (base + BitVec.ofNat 64 dd) 64 :=
    Usg.word (d := dd) (fun w hw => by simp only [midW, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)) (by omega)
  have sgnA : sg (!hTop X 6 4 (j + 1) 0) = b.gpr .r9 := by rw [b9]; cases hTop X 6 4 (j + 1) 0 <;> rfl
  have sgnB : sg (!hTop X 6 4 (j + 17) 0) = e.gpr .r9 := by rw [e9]; cases hTop X 6 4 (j + 1 + 16) 0 <;> rfl
  have hEN4 (i : Nat) (hi : i < 12) : Mont.word g.mem base (EN4 + 8 * i) = Mont.word b.mem base (EN4 + 8 * i) := by
    rw [gm]
    refine (uf.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only [EN4, SG4]; omega) (by unfold EN4; omega)).trans ?_
    refine (ue.word (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> (dsimp only [EN4, EN24]; omega)) (by unfold EN4; omega)).trans ?_
    rw [dm, cm]
    exact uc.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only [EN4, SG4]; omega) (by unfold EN4; omega)
  have hEN24 (i : Nat) (hi : i < 12) : Mont.word g.mem base (EN24 + 8 * i) = Mont.word e.mem base (EN24 + 8 * i) := by
    rw [gm]
    exact uf.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only [EN24, SG4]; omega) (by unfold EN24; omega)
  have hsg : ∀ k < 8, g.mem.readW (base + BitVec.ofNat 64 (SG4 + 8 * k)) 64 = if k = 1 then sg (!hTop X 6 4 (j + 1) 0) else if k = 5 then sg (!hTop X 6 4 (j + 17) 0) else 0 := by
    intro k hk
    by_cases k1 : k = 1
    · subst k1
      rw [ite_eq_left rfl, sgnA, ← wc, gm]
      show Mont.word f.mem base (SG4 + 8) = Mont.word c.mem base (SG4 + 8)
      refine (uf.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only [SG4]; omega) (by unfold SG4; omega)).trans ?_
      refine (ue.word (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> (dsimp only [EN24, SG4]; omega)) (by unfold SG4; omega)).trans ?_
      rw [dm, cm]
    · by_cases k5 : k = 5
      · subst k5
        rw [ite_eq_right (by decide), ite_eq_left rfl, sgnB, ← wf, gm]
      · rw [ite_eq_right k1, ite_eq_right k5, ← hsg0 k hk k1 k5, gm]
        show Mont.word f.mem base (SG4 + 8 * k) = Mont.word s.mem base (SG4 + 8 * k)
        refine (uf.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only [SG4]; omega) (by unfold SG4; omega)).trans ?_
        refine (ue.word (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> (dsimp only [EN24, SG4]; omega)) (by unfold SG4; omega)).trans ?_
        exact Ubd.word (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> (dsimp only [EN4, SG4]; omega)) (by unfold SG4; omega)
  have hm' : g.mem.readW (base + BitVec.ofNat 64 (3296 + 96)) 64 = BitVec.ofNat 64 (2 ^ 48 - 1) := by
    rw [rdS _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hm
  have hmk' : ∀ i < 4, g.mem.readW (base + BitVec.ofNat 64 (3296 + 136 + 8 * i)) 64 = if i = 1 then BitVec.allOnes 64 else 0 := fun i hi => by
    rw [rdS _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hmk i hi
  refine WP.mono_syms (pairC_ok hg g10 hm' hmk' hsg) fun t ht st => ?_
  have trd : t.gpr .rdi = base := by rw [ht.gpr]; exact hg.rdi
  refine ⟨kg0.trans ⟨fun r _ => by rw [ht.gpr], ht.rd, ht.wr⟩, by rw [ht.gpr, gb, hb, show j + 1 + 16 - 17 = j by omega], ?_, by rw [st, sg', sf, se', sd, sc', sc, sb', sa],
    by rw [ht.gpr, kg.gpr _ (by decide), kf.gpr _ (by decide), ke.gpr _ (by decide), kd.gpr _ (by decide), c13, kc.gpr _ (by decide), b12],
    by rw [ht.gpr, kg.gpr _ (by decide), kf.gpr _ (by decide), e12], fun k hk => ?_, fun h hh => ?_⟩
  · refine (Usg.trans ht.mem).cover fun w hw => ?_
    rcases List.mem_append.1 hw with hw | hw
    · exact ⟨w, hw, Nat.le_refl _, Nat.le_refl _⟩
    · simp only [List.mem_singleton] at hw; subst hw
      exact ⟨(6144, 512), by simp [midW], by decide, by decide⟩
  · rw [Pair.pi_read hg ht (by unfold SG4; omega)]; exact hsg k hk
  · refine holdsu_le (pair_hold ht trd hh) (by decide) fun i hi => ?_
    have hi : i < 2 := hi
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · have E := tent_eq (base := base) (T := T) (m := g.mem) (en := EN4) (X := X) (j := j + 1) (mT := s.mem)
        (fun i hi => by rw [hEN4 i hi, wb i hi, am]) (!hTop X 6 4 (j + 1) 0) rfl
      rw [Pair.ent_zero, E]
    · have E := tent_eq (base := base) (T := T) (m := g.mem) (en := EN24) (X := X) (j := j + 1 + 16) (mT := s.mem)
        (fun i hi => by
          rw [hEN24 i hi, we i hi]
          refine hT.far.word (hU := Ubd) (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> (dsimp only [EN4, SG4]; omega)) ?_
          have := Nat.mod_lt (j + 1 + 16) (show 16 > 0 by decide)
          have := hIdx_lt X 6 4 (j + 1 + 16) 0
          omega) (!hTop X 6 4 (j + 17) 0) rfl
      rw [Pair.ent_one, E]

end

end VG.Proof.Fe48.X86_64.P384.HComb4
