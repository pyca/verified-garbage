module

public import VerifiedGarbage.Proof.Fe48.X86_64.P384Pair
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Sel4
public import VerifiedGarbage.Proof.Fe48.X86_64.P384HComb4Run
public import VerifiedGarbage.Proof.Fe48.X86_64.P384Sum4
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Avx512
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Weierstrass.X86_64.Copy
import VerifiedGarbage.Proof.Weierstrass.X86_64.AddConst
import VerifiedGarbage.Proof.Weierstrass.X86_64.Bits
import VerifiedGarbage.Proof.Mont.WordsCanonical
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.ResidueKeep
import VerifiedGarbage.Proof.Fe48.X86_64.P384HComb4Lit
public import VerifiedGarbage.Impl.Scrub.X86_64

-- separate module: the steps, the set-up and the passes, which no change to the composition or the points' arithmetic (P384Comb4) should rebuild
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
open VG.Proof.Fe48.X86_64.P384.Quad (geo4 sn2 dK0 dB dbl_val prep_val dK0s dBs dbl_vals)
open VG.Proof.Fe48.X86_64.P384.Pair (PI ent pair_hold pairP_ok)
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


/-- The views of memories that differ only in slot `f`'s rows and apart from the slots and the masks differ only in slot `f`'s. -/
theorem view_unch_slot {f : Nat} (hf : f < 6) {m m' : Mem} {W : List (Nat × Nat)} (hU : Unch base ((4096 + 512 * f, 512) :: W) m m')
    (hW : ∀ w ∈ W, (w.1 + w.2 ≤ 4096 ∨ 7168 ≤ w.1) ∧ (w.1 + w.2 ≤ 3536 ∨ 3600 ≤ w.1)) {h : Nat} (hh : h < 2) :
    Unch base ((4096 + 256 * f, 256) :: W) (nmem geo4 base h m) (nmem geo4 base h m') := by
  intro x hx
  have e : x = off base (ofs base x) := (Wide.off_ofs base x).symm
  have hlt : ofs base x < 2 ^ 64 := (x - base).isLt
  generalize ofs base x = o at hx hlt e
  subst e
  rw [Wide.nmem_off hlt, Wide.nmem_off hlt]
  have key (q : Nat) (hq : q < 2 ^ 64) (h' : (q < 4096 + 512 * f ∨ 4096 + 512 * f + 512 ≤ q) ∧ ∀ w ∈ W, q < w.1 ∨ w.1 + w.2 ≤ q) : m' (off base q) = m (off base q) :=
    hU _ fun w hw => by
      rw [Wide.ofs_off' _ hq]
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · dsimp only; omega
      · exact h'.2 w hw
  have hx0 := hx (4096 + 256 * f, 256) List.mem_cons_self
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

theorem cmpC_ok (s : State) {i N : Nat} (hi : i < 2 ^ 31) (hN : N < 2 ^ 31) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .cmp .rbx (.imm (BitVec.ofNat 32 N))]) s fun t =>
      (t.cf = some (decide (i < N)) ∧ t.zf = some (decide (i = N)) ∧ t.mem = s.mem ∧ t.gpr .rbx = s.gpr .rbx) ∧ KeepRegs [.rbx] s t := by
  have e := se_imm hN
  refine wpk _ ?_ rfl
  xrun [hb, e]
  refine ⟨by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)], ?_⟩
  by_cases h : i = N
  · subst h; rw [BitVec.sub_self, decide_eq_true rfl]; rfl
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro e'
    have := congrArg BitVec.toNat e'
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (show N < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)] at this
    omega

theorem mov1312_ok (s : State) : WP isa (.block [.mov .r13 (.reg .r12)]) s fun t => (t.gpr .r13 = s.gpr .r12 ∧ t.mem = s.mem) ∧ KeepRegs [.r13] s t := by
  refine wpk _ ?_ rfl
  xrun []

end

/-! ## The next entries -/

section
variable {base T : Addr}

/-- The entry of digit `j`, from the table at `T`, `y` negated if its top tooth is clear. -/
def tent (m : Mem) (T : Addr) (X j : Nat) : Fin p × Fin p :=
  (Fin.ofNat p (colsVal m T (3072 * (j % 16) + 8 * hIdx X 6 4 j 0) 6),
    sgn (!hTop X 6 4 j 0) (Fin.ofNat p (colsVal m T (3072 * (j % 16) + 8 * hIdx X 6 4 j 0 + 1536) 6)))

/-- The registers `mid` changes (`rbx` back to what it was). -/
def midR : List Reg := [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12, .r13, .rbx]
/-- The memory it writes. -/
def midW : List (Nat × Nat) := [(3008, 120), (3136, 120), (3776, 192), (3696, 64), (6144, 512)]

theorem tent_eq {m : Mem} {en : Nat} {X j : Nat} {mT : Mem}
    (h : ∀ i < 12, word m base (en + 8 * i) = mT.readW (T + BitVec.ofNat 64 (3072 * (j % 16) + 256 * i + 8 * hIdx X 6 4 j 0)) 64) (b : Bool) (hb : b = !hTop X 6 4 j 0) :
    (Fin.ofNat p (wordsVal m (base + BitVec.ofNat 64 en) 0 6), sgn b (Fin.ofNat p (wordsVal m (base + BitVec.ofNat 64 en) 48 6))) = tent mT T X j := by
  subst hb
  unfold tent
  rw [words_cols (m' := mT) (T := T) 6 0 (3072 * (j % 16) + 8 * hIdx X 6 4 j 0) fun i hi => by
      rw [Mont.word, off, Offset.add_add, Nat.zero_add, show 3072 * (j % 16) + 8 * hIdx X 6 4 j 0 + 256 * i = 3072 * (j % 16) + 256 * i + 8 * hIdx X 6 4 j 0 by omega]
      exact h i (by omega),
    words_cols (m' := mT) (T := T) 6 48 (3072 * (j % 16) + 8 * hIdx X 6 4 j 0 + 1536) fun i hi => by
      rw [Mont.word, off, Offset.add_add, show 3072 * (j % 16) + 8 * hIdx X 6 4 j 0 + 1536 + 256 * i = 3072 * (j % 16) + 256 * (6 + i) + 8 * hIdx X 6 4 j 0 by omega]
      have := h (6 + i) (by omega)
      rw [show en + 8 * (6 + i) = en + (48 + 8 * i) by omega] at this
      exact this]

/-- What `selPair` writes before its pair conversion. -/
def pre4 : List (Nat × Nat) := [(3008, 120), (3136, 120), (3776, 192), (3696, 64)]
/-- What it writes. -/
def pW (f : Nat) : List (Nat × Nat) := pre4 ++ [(4096 + 512 * f, 512)]

theorem holdsu_congr {U : Fu} {al n : Nat} {s : State} {K : List Ent} {x y : Nat → Fin p} (h : Holdsu U al n s K x) (hx : ∀ i < K.length, x i = y i) :
    Holdsu U al n s K y := fun i hi => by rw [← hx i hi]; exact h i hi

theorem ptr11_ok (s : State) {f : Nat} (hf : f < 6) : WP isa (.block (ptr11 f)) s fun t =>
    (t.gpr .r11 = s.gpr .rdi + BitVec.ofNat 64 (4096 + 512 * f) ∧ t.mem = s.mem) ∧ KeepRegs [.r11] s t := by
  refine wpk _ ?_ rfl
  have i1 : (BitVec.ofNat 32 (W4 + 512 * f)).signExtend 64 = BitVec.ofNat 64 (4096 + 512 * f) := by
    rcases (by omega : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 ∨ f = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold ptr11
  xrun [i1]

theorem enR_ok (s : State) {d : Nat} (hd : d < 2 ^ 31) : WP isa (.block (enR d)) s fun t =>
    (t.gpr .r11 = s.gpr .rdi + BitVec.ofNat 64 d ∧ t.mem = s.mem) ∧ KeepRegs [.r11] s t := by
  refine wpk _ ?_ rfl
  have i1 := se_imm hd
  unfold enR
  xrun [i1]

theorem selPair_ok {X : Nat} {s : State} (hs : Scr s base 8192) (h10 : s.gpr .r10 = base + BitVec.ofNat 64 3296) (hT : HTab4 base T s) (hB : Bits4 X base s.mem)
    {f cc j : Nat} (hf : f < 6) (hcc : cc ≤ j + 16) (hj : j + 16 < 32) (hb : s.gpr .rbx = BitVec.ofNat 64 j)
    (hm : s.mem.readW (base + BitVec.ofNat 64 (3296 + 96)) 64 = BitVec.ofNat 64 (2 ^ 48 - 1))
    (hmk : ∀ j < 4, s.mem.readW (base + BitVec.ofNat 64 (3296 + 136 + 8 * j)) 64 = if j = 1 then BitVec.allOnes 64 else 0)
    (hsg0 : ∀ k < 8, k ≠ 1 → k ≠ 5 → s.mem.readW (base + BitVec.ofNat 64 (SG4 + 8 * k)) 64 = 0) :
    WP isa (selPair f cc).inline s fun t => KeepRegs midR s t ∧ t.gpr .rbx = BitVec.ofNat 64 (j + 16 - cc) ∧ Unch base (pW f) s.mem t.mem ∧ t.syms = s.syms ∧
      t.gpr .r13 = sg false ∧ t.gpr .r12 = sg false ∧
      (∀ k < 8, t.mem.readW (base + BitVec.ofNat 64 (SG4 + 8 * k)) 64 =
        if k = 1 then sg (!hTop X 6 4 j 0) else if k = 5 then sg (!hTop X 6 4 (j + 16) 0) else 0) ∧
      ∀ h < 2, Holdsu U8 0 8 (view geo4 base h t) [⟨160 + 8 * f, 0, 1⟩, ⟨160 + 8 * f, 1, 1⟩]
        (fun i => if i = 0 then (tent s.mem T X (j + 16 * h)).1 else (tent s.mem T X (j + 16 * h)).2) := by
  have nw := hs.nowrap
  have e0 : (selPair f cc).inline = .seq (.block (enR EN4)) (.seq selBody
      (.seq (.block (([.store (at_ .rdi (SG4 + 8)) .r9, .mov .r13 (.reg .r12), .alu .add .rbx (.imm (BitVec.ofNat 32 16))] : List Instr) ++ enR EN24))
      (.seq selBody (.seq (.block (([.store (at_ .rdi (SG4 + 40)) .r9, .alu .sub .rbx (.imm (BitVec.ofNat 32 cc))] : List Instr) ++ ptr11 f))
      (.block pairP))))) := rfl
  rw [e0]
  -- `r11` at `EN4`
  refine WP.seq (WP.mono_syms (enR_ok s (d := EN4) (by decide)) fun a0 ⟨⟨a11, a0m⟩, ka0⟩ sa0 => ?_)
  have ha := hs.of_keepRegs ka0 (by decide)
  have Ta0 : HTab4 base T a0 := ⟨by rw [sa0]; exact hT.sym, by rw [ka0.rd, ka0.wr]; exact hT.rd, hT.far⟩
  -- the first entry
  refine WP.seq (WP.mono_syms (selBody_ok ha (T := T) (X := X) Ta0 (by rw [a0m]; exact hB)
    (en := EN4) (by decide) (by rw [a11, hs.rdi]) (j := j) (by omega) (by rw [ka0.gpr _ (by decide)]; exact hb)) fun b ⟨kb1, ub, b12, b9, sb, wb⟩ sb' => ?_)
  rw [a0m] at ub wb
  rw [sa0] at sb'
  have kb : KeepRegs midR s b := (ka0.mono (by decide)).trans (kb1.mono (by decide))
  have hb' := hs.of_keepRegs kb (by decide)
  -- its sign, rbx + 16 and `r11` at `EN24`
  refine WP.seq ?_
  rw [show ([.store (at_ .rdi (SG4 + 8)) .r9, .mov .r13 (.reg .r12), .alu .add .rbx (.imm (BitVec.ofNat 32 16))] : List Instr) ++ enR EN24 =
    [.store (at_ .rdi (SG4 + 8)) .r9] ++ ([.mov .r13 (.reg .r12)] ++ ([.alu .add .rbx (.imm (BitVec.ofNat 32 16))] ++ enR EN24)) from rfl, WP.block_append_iff]
  refine WP.mono_syms (store1_ok hb' (d := SG4 + 8) (by decide) .r9) fun c ⟨kc, uc, wc⟩ sc => ?_
  have hc := hb'.of_keepRegs kc (by decide)
  rw [WP.block_append_iff]
  refine WP.mono_syms (mov1312_ok c) fun c' ⟨⟨c13, cm⟩, kc'⟩ sc' => ?_
  have hc' := hc.of_keepRegs kc' (by decide)
  have cbx : c'.gpr .rbx = BitVec.ofNat 64 j := by rw [kc'.gpr _ (by decide), kc.gpr _ (by decide), kb1.gpr _ (by decide), ka0.gpr _ (by decide), hb]
  rw [WP.block_append_iff]
  refine WP.mono_syms (addRbx_ok c' (c := 16) (by decide) cbx) fun d1 ⟨⟨db1, dm1⟩, kd1⟩ sd1 => ?_
  refine WP.mono_syms (enR_ok d1 (d := EN24) (by decide)) fun d ⟨⟨d11, dm2⟩, kd2⟩ sd2 => ?_
  have kd : KeepRegs [.rbx, .r11] c' d := (kd1.mono (by decide)).trans (kd2.mono (by decide))
  have dm : d.mem = c'.mem := dm2.trans dm1
  have db : d.gpr .rbx = BitVec.ofNat 64 (j + 16) := by rw [kd2.gpr _ (by decide)]; exact db1
  have sd : d.syms = c'.syms := by rw [sd2, sd1]
  have hd := hc'.of_keepRegs kd (by decide)
  -- what the second selection reads
  have Ubd : Unch base [(EN4, 120), (SG4 + 8, 8)] s.mem d.mem := by
    rw [dm, cm]; exact ub.trans uc
  have Td : HTab4 base T d := ⟨by rw [sd, sc', sc, sb']; exact hT.sym,
    by rw [kd.rd, kd.wr, kc'.rd, kc'.wr, kc.rd, kc.wr, kb.rd, kb.wr]; exact hT.rd, hT.far⟩
  have Bd : Bits4 X base d.mem := fun q hq => by
    rw [Ubd _ fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rw [Wide.ofs_off' base (by omega)]
      rcases hw with rfl | rfl <;> (dsimp only [SG4, EN4]; omega)]
    exact hB q hq
  refine WP.seq (WP.mono_syms (selBody_ok hd Td Bd (en := EN24) (by decide) (by rw [d11, kd1.gpr _ (by decide), hc'.rdi]) (j := j + 16) (by omega) (by rw [db]))
    fun e ⟨ke, ue, e12, e9, se, we⟩ se' => ?_)
  have he := hd.of_keepRegs ke (by decide)
  refine WP.seq ?_
  rw [show ([.store (at_ .rdi (SG4 + 40)) .r9, .alu .sub .rbx (.imm (BitVec.ofNat 32 cc))] : List Instr) ++ ptr11 f =
    [.store (at_ .rdi (SG4 + 40)) .r9] ++ ([.alu .sub .rbx (.imm (BitVec.ofNat 32 cc))] ++ ptr11 f) from rfl, WP.block_append_iff]
  refine WP.mono_syms (store1_ok he (d := SG4 + 40) (by decide) .r9) fun f' ⟨kf, uf, wf⟩ sf => ?_
  have hf' := he.of_keepRegs kf (by decide)
  have fbx : f'.gpr .rbx = BitVec.ofNat 64 (j + 16) := by rw [kf.gpr _ (by decide), ke.gpr _ (by decide), db]
  rw [WP.block_append_iff]
  refine WP.mono_syms (subRbx_ok f' (c := cc) (by omega) hcc fbx) fun g ⟨⟨gb, gm⟩, kg⟩ sg' => ?_
  have hg := hf'.of_keepRegs kg (by decide)
  -- the memory before the pair conversion
  have Usg : Unch base pre4 s.mem g.mem := by
    rw [gm]
    refine ((((Ubd.trans ue).trans uf)).cover fun w hw => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨(3136, 120), by simp [pre4], by simp [EN4], by simp [EN4]⟩
    · exact ⟨(3696, 64), by simp [pre4], by simp [SG4], by simp [SG4]⟩
    · exact ⟨(3008, 120), by simp [pre4], by simp [EN24], by simp [EN24]⟩
    · exact ⟨(3696, 64), by simp [pre4], by simp [SG4], by simp [SG4]⟩
  have kg0 : KeepRegs midR s g := (((((kb.mono (by decide)).trans (kc.mono (by decide))).trans (kc'.mono (by decide))).trans
    (kd.mono (by decide))).trans (ke.mono (by decide))).trans ((kf.mono (by decide)).trans (kg.mono (by decide)))
  have g10 : g.gpr .r10 = base + BitVec.ofNat 64 3296 := by rw [kg0.gpr _ (by decide)]; exact h10
  have rdS (dd : Nat) (hd1 : dd + 8 ≤ 3008 ∨ 3128 ≤ dd) (hd2 : dd + 8 ≤ 3136 ∨ 3256 ≤ dd) (hd3 : dd + 8 ≤ 3696 ∨ 3760 ≤ dd) (hd4 : dd + 8 ≤ 3776 ∨ 3968 ≤ dd)
      (hd6 : dd + 8 ≤ 8192) :
      g.mem.readW (base + BitVec.ofNat 64 dd) 64 = s.mem.readW (base + BitVec.ofNat 64 dd) 64 :=
    Usg.word (d := dd) (fun w hw => by simp only [pre4, List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl | rfl <;> (dsimp only; omega)) (by omega)
  have sgnA : sg (!hTop X 6 4 j 0) = b.gpr .r9 := by rw [b9]; cases hTop X 6 4 j 0 <;> rfl
  have sgnB : sg (!hTop X 6 4 (j + 16) 0) = e.gpr .r9 := by rw [e9]; cases hTop X 6 4 (j + 16) 0 <;> rfl
  have hEN4 (i : Nat) (hi : i < 12) : Mont.word g.mem base (EN4 + 8 * i) = Mont.word b.mem base (EN4 + 8 * i) := by
    rw [gm]
    refine (uf.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only [EN4, SG4]; omega) (by unfold EN4; omega)).trans ?_
    refine (ue.word (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> (dsimp only [EN4, EN24]; omega)) (by unfold EN4; omega)).trans ?_
    rw [dm, cm]
    exact uc.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only [EN4, SG4]; omega) (by unfold EN4; omega)
  have hEN24 (i : Nat) (hi : i < 12) : Mont.word g.mem base (EN24 + 8 * i) = Mont.word e.mem base (EN24 + 8 * i) := by
    rw [gm]
    exact uf.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only [EN24, SG4]; omega) (by unfold EN24; omega)
  have hsg : ∀ k < 8, g.mem.readW (base + BitVec.ofNat 64 (SG4 + 8 * k)) 64 = if k = 1 then sg (!hTop X 6 4 j 0) else if k = 5 then sg (!hTop X 6 4 (j + 16) 0) else 0 := by
    intro k hk
    by_cases k1 : k = 1
    · subst k1
      rw [ite_eq_left rfl, sgnA, ← wc, gm]
      show Mont.word f'.mem base (SG4 + 8) = Mont.word c.mem base (SG4 + 8)
      refine (uf.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only [SG4]; omega) (by unfold SG4; omega)).trans ?_
      refine (ue.word (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> (dsimp only [EN24, SG4]; omega)) (by unfold SG4; omega)).trans ?_
      rw [dm, cm]
    · by_cases k5 : k = 5
      · subst k5
        rw [ite_eq_right (by decide), ite_eq_left rfl, sgnB, ← wf, gm]
      · rw [ite_eq_right k1, ite_eq_right k5, ← hsg0 k hk k1 k5, gm]
        show Mont.word f'.mem base (SG4 + 8 * k) = Mont.word s.mem base (SG4 + 8 * k)
        refine (uf.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only [SG4]; omega) (by unfold SG4; omega)).trans ?_
        refine (ue.word (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> (dsimp only [EN24, SG4]; omega)) (by unfold SG4; omega)).trans ?_
        exact Ubd.word (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> (dsimp only [EN4, SG4]; omega)) (by unfold SG4; omega)
  have hm' : g.mem.readW (base + BitVec.ofNat 64 (3296 + 96)) 64 = BitVec.ofNat 64 (2 ^ 48 - 1) := by
    rw [rdS _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hm
  have hmk' : ∀ i < 4, g.mem.readW (base + BitVec.ofNat 64 (3296 + 136 + 8 * i)) 64 = if i = 1 then BitVec.allOnes 64 else 0 := fun i hi => by
    rw [rdS _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hmk i hi
  refine WP.mono_syms (ptr11_ok g hf) fun g2 ⟨⟨g11, g2m⟩, kg2⟩ sg2 => ?_
  have hg2 := hg.of_keepRegs kg2 (by decide)
  refine WP.mono_syms (pairP_ok (f := f) hf hg2 (by rw [kg2.gpr _ (by decide)]; exact g10) (by rw [g2m]; exact hm') (by rw [g2m]; exact hmk')
    (by rw [g2m]; exact hsg) (by rw [g11, hg.rdi])) fun t ht st => ?_
  have tm : Unch base [((4096 + 512 * f), 64 * 8)] g.mem t.mem := by rw [← g2m]; exact ht.mem
  have trd : t.gpr .rdi = base := by rw [ht.gpr]; exact hg2.rdi
  have tg (r : Reg) (hr : r ≠ .r11) : t.gpr r = g.gpr r := by rw [ht.gpr, kg2.gpr _ (by simpa using hr)]
  refine ⟨(kg0.trans ⟨fun r hr => tg r (by intro e; subst e; exact hr (by decide)), by rw [ht.rd, kg2.rd], by rw [ht.wr, kg2.wr]⟩).mono (by decide),
    by rw [tg _ (by decide), gb], ?_, by rw [st, sg2, sg', sf, se', sd, sc', sc, sb'],
    by rw [tg _ (by decide), kg.gpr _ (by decide), kf.gpr _ (by decide), ke.gpr _ (by decide), kd.gpr _ (by decide), c13, kc.gpr _ (by decide), b12],
    by rw [tg _ (by decide), kg.gpr _ (by decide), kf.gpr _ (by decide), e12], fun k hk => ?_, fun h hh => ?_⟩
  · refine (Usg.trans tm).cover fun w hw => ?_
    rcases List.mem_append.1 hw with hw | hw
    · exact ⟨w, by simp only [pW]; exact List.mem_append_left _ hw, Nat.le_refl _, Nat.le_refl _⟩
    · simp only [List.mem_singleton] at hw; subst hw
      exact ⟨(4096 + 512 * f, 512), by simp [pW], Nat.le_refl _, by omega⟩
  · rw [Pair.pi_read hg2 ht (by unfold SG4; omega), g2m]; exact hsg k hk
  · refine holdsu_congr (pair_hold hf ht trd hh) fun i hi => ?_
    have hi : i < 2 := hi
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · have E := tent_eq (base := base) (T := T) (m := g.mem) (en := EN4) (X := X) (j := j) (mT := s.mem)
        (fun i hi => by rw [hEN4 i hi, wb i hi]) (!hTop X 6 4 j 0) rfl
      rw [Pair.ent_zero, g2m, E, Nat.mul_zero, Nat.add_zero]
    · have E := tent_eq (base := base) (T := T) (m := g.mem) (en := EN24) (X := X) (j := j + 16) (mT := s.mem)
        (fun i hi => by
          rw [hEN24 i hi, we i hi]
          refine hT.far.word (hU := Ubd) (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl | rfl <;> (dsimp only [EN4, SG4]; omega)) ?_
          have := Nat.mod_lt (j + 16) (show 16 > 0 by decide)
          have := hIdx_lt X 6 4 (j + 16) 0
          omega) (!hTop X 6 4 (j + 16) 0) rfl
      rw [Pair.ent_one, g2m, E, Nat.mul_one]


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
  have e0 : mid.inline = .seq (.block [.alu .add .rbx (.imm (BitVec.ofNat 32 1))]) (selPair SN 17).inline := rfl
  rw [e0]
  refine WP.seq (WP.mono_syms (addRbx_ok s (i := j) (c := 1) (by decide) hb) fun a ⟨⟨ab, am⟩, ka⟩ sa => ?_)
  refine WP.mono (selPair_ok (X := X) (T := T) (hs.of_keepRegs ka (by decide)) ((ka.gpr _ (by decide)).trans h10) ⟨by rw [sa]; exact hT.sym, by rw [ka.rd, ka.wr]; exact hT.rd, hT.far⟩
    (by rw [am]; exact hB) (f := SN) (cc := 17) (j := j + 1) (by decide) (by omega) (by omega) ab (by rw [am]; exact hm) (by rw [am]; exact hmk) (by rw [am]; exact hsg0))
    fun t ⟨k, tb, U, sy, r13, r12, sgs, H⟩ => ⟨(ka.mono (by decide)).trans k, by rw [tb, hb, show j + 1 + 16 - 17 = j by omega],
      by rw [show midW = pW SN by decide, ← am]; exact U, by rw [sy, sa], r13, r12, fun k hk => by rw [sgs k hk, show j + 1 + 16 = j + 17 by omega],
      fun h hh => by rw [← am]; exact H h hh⟩

end

/-! ## A step -/

section
variable {base T : Addr}
open VG.Proof.Fe48.X86_64.P384.Quad (mK0 mKA mKF mBA mBB mBBk madd_val nseqX_append)

/-- The elements of a half at the top of the loop: the accumulator `A`, `R` and `P` of the entry `e` to add, and the next entry `n`. -/
def vals (A : OddComb.J3 p) (e n : Fin p × Fin p) : Nat → Fin p :=
  fun i => [A.Z * A.Z, A.Z * A.Z * A.Z, A.Y, A.X, A.Z * A.Z * A.Z * e.2 - A.Y, A.Z * A.Z * e.1 - A.X, n.1, n.2].getD i 0

/-- What the loop keeps. -/
structure SInv (base T : Addr) (X : Nat) (s : State) : Prop where
  rd : Rd4 base s
  tab : HTab4 base T s
  bits : Bits4 X base s.mem
  sg0 : ∀ k < 8, k ≠ 1 → k ≠ 5 → s.mem.readW (base + BitVec.ofNat 64 (SG4 + 8 * k)) 64 = 0
  r15 : s.gpr .r15 = sg false
  r14 : s.gpr .r14 = sg false
  r13 : s.gpr .r13 = sg false
  r12 : s.gpr .r12 = sg false

theorem kw_mask {s : State} (r : Rd4 base s) : s.mem.readW (base + BitVec.ofNat 64 (3296 + 96)) 64 = BitVec.ofNat 64 (2 ^ 48 - 1) :=
  (r.k 12 (by decide)).trans (by decide)

theorem kw_masks {s : State} (r : Rd4 base s) : ∀ j < 4, s.mem.readW (base + BitVec.ofNat 64 (3296 + 136 + 8 * j)) 64 = if j = 1 then BitVec.allOnes 64 else 0 := by
  intro j hj
  have := r.k (17 + j) (by omega)
  rw [show 3296 + 8 * (17 + j) = 3296 + 136 + 8 * j by omega] at this
  rw [Mont.word, off] at this
  rw [this]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> decide

/-- Elements listed twice. -/
theorem holdsu_dup {U : Fu} {s : State} {x : Nat → Fin p} (h : Holdsu U 0 8 s mK0 x) : Holdsu U 0 8 s (mK0 ++ sn2) (ext2 x 8 (x 6) (x 7)) := by
  intro i hi
  have hi : i < 10 := hi
  by_cases h8 : i < 8
  · have := h i h8
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by exact h8), ← List.getD_eq_getElem?_getD]
    simp only [ext2, h8, ↓reduceIte]; exact this
  · rcases (by omega : i = 8 ∨ i = 9) with rfl | rfl
    · exact h 6 (by decide)
    · exact h 7 (by decide)

/-- Two lists of elements, one after the other. -/
theorem holdsu_ext2 {U : Fu} {s : State} {K : List Ent} {x : Nat → Fin p} {a c : Fin p} (h : Holdsu U 0 8 s K x)
    (h' : Holdsu U 0 8 s sn2 (fun i => if i = 0 then a else c)) : Holdsu U 0 8 s (K ++ sn2) (ext2 x K.length a c) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hk : i < K.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]
    simp only [ext2, hk, ↓reduceIte]; exact h i hk
  · have : i - K.length < 2 := by have : sn2.length = 2 := rfl; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD]
    have := h' (i - K.length) this
    rcases (by omega : i - K.length = 0 ∨ i - K.length = 1) with e | e
    · have ei : i = K.length := by omega
      subst ei; rw [e] at this ⊢; simp only [ext2, Nat.lt_irrefl, ↓reduceIte] at this ⊢; exact this
    · rw [e] at this ⊢; simp only [ext2, hk, ↓reduceIte, show ¬ i = K.length by omega, Nat.one_ne_zero] at this ⊢; exact this

end

section
variable {base : Addr}

theorem putKeep4_ok {s : State} (hs : Scr s base 8192) (h10 : s.gpr .r10 = base + BitVec.ofNat 64 3296) (h15 : s.gpr .r15 = sg false) (h14 : s.gpr .r14 = sg false) :
    WP isa (.block putKeep4) s fun t => KeepRegs [] s t ∧ Unch base [(3536, 64)] s.mem t.mem ∧ Wide.Mks geo4 base (fun _ => false) t.mem := by
  unfold putKeep4
  rw [WP.block_append_iff]
  refine WP.mono (put_ok hs (kb := 3296) (o := 240) (r := .r15) (by decide) (by decide) h10 4 (by decide)) fun a ⟨ka, Ua, wa⟩ => ?_
  refine WP.mono (put_ok (hs.of_keepRegs ka (by decide)) (kb := 3296) (o := 272) (r := .r14) (by decide) (by decide) ((ka.gpr _ (by decide)).trans h10) 4 (by decide)) fun t ⟨kt, Ut, wt⟩ => ?_
  refine ⟨ka.trans kt, (Ua.trans Ut).cover fun w hw => ⟨_, List.mem_singleton_self _, ?_⟩, fun h hh i hi => ?_⟩
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> dsimp only <;> omega
  · show Mont.word t.mem base (3296 + 240 + 32 * h + 8 * i) = _
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · rw [Ut.word (by simp; omega) (by omega)]; exact (wa i hi).trans h15
    · exact (wt i hi).trans ((ka.gpr _ (by decide)).trans h14)

theorem movs_ok (s : State) {i : Nat} (hi : i < 2 ^ 31) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.mov .r15 (.reg .r13), .mov .r14 (.reg .r12), .alu .cmp .rbx (.imm (BitVec.ofNat 32 15))]) s fun t =>
      (t.gpr .r15 = s.gpr .r13 ∧ t.gpr .r14 = s.gpr .r12 ∧ t.cf = some (decide (i < 15)) ∧ t.mem = s.mem ∧ t.gpr .rbx = s.gpr .rbx) ∧ KeepRegs [.r15, .r14, .rbx] s t := by
  rw [show ([.mov .r15 (.reg .r13), .mov .r14 (.reg .r12), .alu .cmp .rbx (.imm (BitVec.ofNat 32 15))] : List Instr) =
    [.mov .r15 (.reg .r13), .mov .r14 (.reg .r12)] ++ [.alu .cmp .rbx (.imm (BitVec.ofNat 32 15))] from rfl, WP.block_append_iff]
  have h1 : WP isa (.block [.mov .r15 (.reg .r13), .mov .r14 (.reg .r12)]) s fun t => (t.gpr .r15 = s.gpr .r13 ∧ t.gpr .r14 = s.gpr .r12 ∧ t.mem = s.mem) ∧ KeepRegs [.r15, .r14] s t := by
    refine wpk _ ?_ rfl
    xrun []
  refine WP.mono h1 fun a ⟨⟨a15, a14, am⟩, ka⟩ => ?_
  refine WP.mono (cmpC_ok a (N := 15) hi (by decide) (by rw [ka.gpr _ (by decide)]; exact hb)) fun t ⟨⟨tc, _, tm, tb⟩, kt⟩ => ?_
  exact ⟨⟨by rw [kt.gpr _ (by decide)]; exact a15, by rw [kt.gpr _ (by decide)]; exact a14, tc, tm.trans am, tb.trans (ka.gpr _ (by decide))⟩, (ka.mono (by decide)).trans (kt.mono (by decide))⟩

end

section
variable {base T : Addr}
open VG.Proof.Fe48.X86_64.P384.Quad (mK0 mKA mKF mBA mBB mBBk madd_val nseqX_append)

theorem Rd4.next {s t : State} (r : Rd4 base s) {l : List Reg} (k : KeepRegs l s t) (hl : .rdi ∉ l ∧ .r10 ∉ l) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, (w.1 + w.2 ≤ 3296 ∨ 3536 ≤ w.1) ∧ (w.1 + w.2 ≤ 3600 ∨ 3696 ≤ w.1) ∧ w.1 + w.2 ≤ 8192) : Rd4 base t :=
  ⟨⟨r.scr.of_keepRegs k hl.1, (k.gpr _ hl.2).trans r.r10⟩, fun i hi => by rw [hU.word (fun w hw => by have := hW w hw; omega) (by have := r.scr.nowrap; omega)]; exact r.k i hi,
    fun i hi => by rw [hU.word (fun w hw => by have := hW w hw; omega) (by have := r.scr.nowrap; omega)]; exact r.kr i hi⟩

theorem Bits4.next {X : Nat} {m m' : Mem} (h : Bits4 X base m) {W : List (Nat × Nat)} (hU : Unch base W m m')
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ 2240 ∨ 3008 ≤ w.1) : Bits4 X base m' := fun q hq => by
  rw [hU _ fun w hw => by rw [Wide.ofs_off' base (by omega)]; have := hW w hw; omega]; exact h q hq

theorem HTab4.next {s t : State} (h : HTab4 base T s) {l : List Reg} (k : KeepRegs l s t) (hs : t.syms = s.syms) : HTab4 base T t :=
  ⟨by rw [hs]; exact h.sym, by rw [k.rd, k.wr]; exact h.rd, h.far⟩

theorem Mks.next {z : Nat → Bool} {m m' : Mem} (h : Wide.Mks geo4 base z m) {W : List (Nat × Nat)} (hU : Unch base W m m')
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ 3536 ∨ 3600 ≤ w.1) : Wide.Mks geo4 base z m' := fun h' hh i hi => by
  rw [hU.word (fun w hw => by have := hW w hw; show _ ∨ _; simp only [geo4]; omega) (by simp only [geo4]; omega)]; exact h h' hh i hi

theorem Fr.syms {s t : State} (f : Wide.Fr geo4 base s t) : t.syms = s.syms := by rw [← f.eq]; rfl

/-- The registers a step changes. -/
def stepR : List Reg := [.rax, .rcx, .rdx, .r8, .r9, .r11, .r12, .r13, .r14, .r15, .rbx]
/-- The memory it writes. -/
def stepW : List (Nat × Nat) := [(3008, 120), (3136, 120), (3536, 64), (3696, 64), (3776, 192), (4096, 3072)]

/-- The state of a half after a step. -/
def nxt (A : OddComb.J3 p) (e : Fin p × Fin p) : OddComb.J3 p := A.next (A.Z * A.Z * A.Z * e.2 - A.Y) (A.Z * A.Z * e.1 - A.X)

theorem step_vals (A : OddComb.J3 p) (e n n' : Fin p × Fin p) : ∀ i < 8,
    ext2 (nseqX (nseqX (vals A e n) mBA) (mBBk false)) 6 n'.1 n'.2 i = vals (nxt A e) n n' i := by
  intro i hi
  have := fun is => madd_val is A (A.Z * A.Z * A.Z * e.2 - A.Y) (A.Z * A.Z * e.1 - A.X) n.1 n.2 false
  rw [mBBk, nseqX_append]
  simp only [nseqX]
  unfold vals at this ⊢
  rw [this]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [ext2, nxt, Bool.false_eq_true, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceLT, Nat.lt_irrefl, Nat.reduceEqDiff]

end

section
variable {base T : Addr}
open VG.Proof.Fe48.X86_64.P384.Quad (mK0 mKA mKF mBA mBB mBBk madd_val nseqX_append)

/-- The views keep the slots' elements through a write that misses the slots and is apart from the masks or covers them. -/
theorem holdsu_views {s t : State} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base) {W : List (Nat × Nat)} (hU : Unch base W s.mem t.mem)
    (hW : ∀ w ∈ W, (w.1 + w.2 ≤ 4096 ∨ 7168 ≤ w.1) ∧ (w.1 + w.2 ≤ 3536 ∨ 3600 ≤ w.1 ∨ w.1 ≤ 3536 ∧ 3600 ≤ w.1 + w.2)) {K : List Ent}
    (hK : ∀ a ∈ K, 160 ≤ a.b ∧ a.b + 8 ≤ 200 ∧ a.k < 4) {h : Nat} (hh : h < 2) {x : Nat → Fin p}
    (H : Holdsu U8 0 8 (view geo4 base h s) K x) : Holdsu U8 0 8 (view geo4 base h t) K x :=
  holdsu_keep (s := view geo4 base h s) (t := view geo4 base h t) hs ht (Wide.nmem_unch (by constructor <;> decide) hU (fun w hw => by
      have := hW w hw; simp only [geo4]; omega) hh) (lo := 160) (hi := 200) (fun w hw => by have := hW w hw; omega) hK (by decide) H


theorem holdsu_left {U : Fu} {s : State} {K K' : List Ent} {x y : Nat → Fin p} (h : Holdsu U 0 8 s (K ++ K') y) (hx : ∀ i < K.length, y i = x i) :
    Holdsu U 0 8 s K x := fun i hi => by
  have := h i (by rw [List.length_append]; omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD, hx i hi] at this
  exact this

theorem tent_unch {X : Nat} {s : State} (hT : HTab4 base T s) {m : Mem} {W : List (Nat × Nat)} (hU : Unch base W s.mem m) (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8192) (j : Nat) :
    tent m T X j = tent s.mem T X j := by
  have hj := Nat.mod_lt j (show 16 > 0 by decide)
  have he := hIdx_lt X 6 4 j 0
  unfold tent
  rw [colsVal_congr (m := s.mem) (m' := m) 6 _ fun i hi => hT.far.word hU hW (by omega),
    colsVal_congr (m := s.mem) (m' := m) 6 (3072 * (j % 16) + 8 * hIdx X 6 4 j 0 + 1536) fun i hi => hT.far.word hU hW (by omega)]

theorem step4_ok {X : Nat} {s : State} (I : SInv base T X s) {i : Nat} (hi : i < 16) (hb : s.gpr .rbx = BitVec.ofNat 64 i)
    {A : Nat → OddComb.J3 p} {e n : Nat → Fin p × Fin p} (hH : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h s) mK0 (vals (A h) (e h) (n h))) :
    WP isa step4.inline s fun t => SInv base T X t ∧ t.gpr .rbx = BitVec.ofNat 64 (i + 1) ∧ t.zf = some (decide (i + 1 = 16)) ∧
      KeepRegs stepR s t ∧ Unch base stepW s.mem t.mem ∧ t.syms = s.syms ∧ Wide.Mks geo4 base (fun _ => false) t.mem ∧
      ∀ h < 2, Holdsu U8 0 8 (view geo4 base h t) mK0 (vals (nxt (A h) (e h)) (n h) (if i + 1 < 15 then tent s.mem T X (i + 2 + 16 * h) else n h)) := by
  have hs := I.rd.scr
  have nw := hs.nowrap
  have e0 : step4.inline = .seq (.block (putKeep4 ++ [.alu .add .rbx (.imm (BitVec.ofNat 32 1))])) (.seq stepA.inline
      (.seq (.block [.mov .r15 (.reg .r13), .mov .r14 (.reg .r12), .alu .cmp .rbx (.imm (BitVec.ofNat 32 15))]) (.seq (.ite .ae (.block []) mid.inline)
      (.seq stepB.inline (.block [.alu .cmp .rbx (.imm (BitVec.ofNat 32 16))]))))) := rfl
  rw [e0]
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (putKeep4_ok hs I.rd.r10 I.r15 I.r14) fun a ⟨ka, Ua, Ma⟩ sa => ?_
  refine WP.mono_syms (addRbx_ok a (i := i) (c := 1) (by decide) (by rw [ka.gpr _ (by decide)]; exact hb)) fun a' ⟨⟨ab, am⟩, ka'⟩ sa' => ?_
  have kaa : KeepRegs [.rbx] s a' := (ka.mono (by decide)).trans ka'
  have Uaa : Unch base [(3536, 64)] s.mem a'.mem := by rw [am]; exact Ua
  have Ra : Rd4 base a' := I.rd.next kaa (by decide) Uaa (by decide)
  have Ma' : Wide.Mks geo4 base (fun _ => false) a'.mem := by rw [am]; exact Ma
  have hrd {u : State} (k : KeepRegs stepR s u) : u.gpr .rdi = base := (k.gpr _ (by decide)).trans hs.rdi
  -- the first products
  refine WP.seq (WP.mono_syms (stepA2_ok Ra Ma' (x := fun h => vals (A h) (e h) (n h)) (a := fun h => (n h).1) (c := fun h => (n h).2) fun h hh =>
      holdsu_dup (holdsu_views hs.rdi (hrd (kaa.mono (by decide))) Uaa (by decide) (by decide) hh (hH h hh)))
    fun b ⟨Fb, Hb⟩ sb => ?_)
  have kb : KeepRegs stepR s b := (kaa.mono (by decide)).trans (Fb.keep.mono (by decide))
  have Ub : Unch base [(3536, 64), (4096, 3072)] s.mem b.mem := Uaa.trans Fb.mem
  have Rb : Rd4 base b := Ra.next Fb.keep (by decide) Fb.mem (by decide)
  have Mb : Wide.Mks geo4 base (fun _ => false) b.mem := Mks.next Ma' Fb.mem (by decide)
  have bbx : b.gpr .rbx = BitVec.ofNat 64 (i + 1) := by rw [Fb.gpr]; exact ab
  -- the masks of the next step, and whether the next entries are selected
  refine WP.seq (WP.mono_syms (movs_ok b (i := i + 1) (by omega) bbx) fun c ⟨⟨c15, c14, cc, cm, cb⟩, kc⟩ sc => ?_)
  have kc0 : KeepRegs stepR s c := kb.trans (kc.mono (by decide))
  have Rc : Rd4 base c := Rb.next kc (by decide) (W := []) (by rw [cm]; exact Unch.refl _ _ _) (by simp)
  have Mc : Wide.Mks geo4 base (fun _ => false) c.mem := by rw [cm]; exact Mb
  have cbx : c.gpr .rbx = BitVec.ofNat 64 (i + 1) := by rw [cb]; exact bbx
  have Hc : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h c) (mKA ++ sn2) (ext2 (nseqX (vals (A h) (e h) (n h)) mBA) 10 (n h).1 (n h).2) := fun h hh =>
    holdsu_keep (s := view geo4 base h b) (t := view geo4 base h c) (show b.gpr .rdi = base from hrd kb) (show c.gpr .rdi = base from hrd kc0) (W := []) (by show Unch base [] (nmem geo4 base h b.mem) (nmem geo4 base h c.mem); rw [cm]; exact Unch.refl _ _ _)
      (lo := 160) (hi := 200) (by simp) (by decide) (by decide) (Hb h hh)
  have Uc : Unch base [(3536, 64), (4096, 3072)] s.mem c.mem := by rw [cm]; exact Ub
  have csy : c.syms = s.syms := by rw [sc, sb, sa', sa]
  have Tc : HTab4 base T c := I.tab.next kc0 csy
  have Bc : Bits4 X base c.mem := I.bits.next Uc (by decide)
  have g0c : ∀ k < 8, k ≠ 1 → k ≠ 5 → c.mem.readW (base + BitVec.ofNat 64 (SG4 + 8 * k)) 64 = 0 := fun k hk h1 h5 => by
    show Mont.word c.mem base (SG4 + 8 * k) = 0
    rw [Uc.word (d := SG4 + 8 * k) (fun w hw => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> (dsimp only [SG4]; omega))
      (by unfold SG4; omega)]; exact I.sg0 k hk h1 h5
  have c15' : c.gpr .r15 = sg false := by rw [c15, Fb.gpr, kaa.gpr _ (by decide)]; exact I.r13
  have c14' : c.gpr .r14 = sg false := by rw [c14, Fb.gpr, kaa.gpr _ (by decide)]; exact I.r12
  -- the next entries, but after the last
  have N : WP isa (.ite .ae (.block []) mid.inline) c fun (d : State) => KeepRegs stepR s d ∧ Unch base stepW s.mem d.mem ∧ d.syms = s.syms ∧ Rd4 base d ∧ Wide.Mks geo4 base (fun _ => false) d.mem ∧
      d.gpr .rbx = BitVec.ofNat 64 (i + 1) ∧ (∀ k < 8, k ≠ 1 → k ≠ 5 → d.mem.readW (base + BitVec.ofNat 64 (SG4 + 8 * k)) 64 = 0) ∧
      d.gpr .r15 = sg false ∧ d.gpr .r14 = sg false ∧ d.gpr .r13 = sg false ∧ d.gpr .r12 = sg false ∧ HTab4 base T d ∧ Bits4 X base d.mem ∧
      ∀ h < 2, Holdsu U8 0 8 (view geo4 base h d) (mKA ++ sn2) (ext2 (nseqX (vals (A h) (e h) (n h)) mBA) 10
        (if i + 1 < 15 then tent s.mem T X (i + 2 + 16 * h) else n h).1 (if i + 1 < 15 then tent s.mem T X (i + 2 + 16 * h) else n h).2) := by
    refine WP.ite (!decide (i + 1 < 15)) (by show c.cf.map (!·) = _; rw [cc]; rfl) (fun hb' => ?_) fun hb' => ?_
    · have hl : ¬ i + 1 < 15 := by simpa using hb'
      refine WP.block_nil ⟨kc0, Uc.cover fun w hw => ?_, csy, Rc, Mc, cbx, g0c, c15', c14',
        by rw [kc.gpr _ (by decide), Fb.gpr, kaa.gpr _ (by decide)]; exact I.r13, by rw [kc.gpr _ (by decide), Fb.gpr, kaa.gpr _ (by decide)]; exact I.r12, Tc, Bc, fun h hh => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact ⟨(3536, 64), by simp [stepW], Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨(4096, 3072), by simp [stepW], Nat.le_refl _, Nat.le_refl _⟩
      · simp only [hl, ↓reduceIte]; exact Hc h hh
    · have hl : i + 1 < 15 := by simpa using hb'
      refine WP.mono_syms (mid_ok Rc.scr Rc.r10 Tc Bc (j := i + 1) (by omega) cbx (kw_mask Rc) (kw_masks Rc) g0c)
        fun d ⟨kd, dbx, Ud, _, d13, d12, dsg, Hd⟩ sd => ?_
      have kcd : KeepRegs stepR s d := kc0.trans (kd.mono (by decide))
      refine ⟨kcd, (Uc.trans Ud).cover fun w hw => ?_, by rw [sd, csy], Rc.next kd (by decide) Ud (by decide), Mks.next Mc Ud (by decide), by rw [dbx, cbx],
        fun k hk h1 h5 => by rw [dsg k hk, ite_eq_right h1, ite_eq_right h5], by rw [kd.gpr _ (by decide)]; exact c15', by rw [kd.gpr _ (by decide)]; exact c14',
        d13, d12, Tc.next kd sd, Bc.next Ud (by decide), fun h hh => ?_⟩
      · simp only [midW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨(3536, 64), by simp [stepW], Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨(4096, 3072), by simp [stepW], Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨(3008, 120), by simp [stepW], Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨(3136, 120), by simp [stepW], Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨(3776, 192), by simp [stepW], Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨(3696, 64), by simp [stepW], Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨(4096, 3072), by simp [stepW], by decide, by decide⟩
      · simp only [hl, ↓reduceIte]
        have Ud' : Unch base ((6144, 512) :: [(3008, 120), (3136, 120), (3776, 192), (3696, 64)]) c.mem d.mem :=
          Ud.cover fun w hw => ⟨w, by simp only [midW, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with h | h | h | h | h <;> simp [h], Nat.le_refl _, Nat.le_refl _⟩
        have V := view_unch_sn Ud' (by decide) hh
        refine holdsu_ext2 (K := mKA) (holdsu_keep (s := view geo4 base h c) (t := view geo4 base h d) (show c.gpr .rdi = base from hrd kc0)
          (show d.gpr .rdi = base from hrd kcd) V (lo := 160) (hi := 184) (by decide) (by decide) (by decide)
          (holdsu_left (Hc h hh) (x := nseqX (vals (A h) (e h) (n h)) mBA) fun i hi => by simp only [ext2, show i < 10 from hi, ↓reduceIte])) ?_
        have := Hd h hh
        rw [tent_unch I.tab Uc (by decide), show i + 1 + 1 = i + 2 by omega] at this
        exact this
  refine WP.seq (WP.mono N fun d ⟨kd, Ud, sd, Rd, Md, dbx, g0d, d15, d14, d13, d12, Td, Bd, Hd⟩ => ?_)
  refine WP.seq (WP.mono_syms (stepB2_ok Rd Md (x := fun h => nseqX (vals (A h) (e h) (n h)) mBA)
      (a := fun h => (if i + 1 < 15 then tent s.mem T X (i + 2 + 16 * h) else n h).1) (c := fun h => (if i + 1 < 15 then tent s.mem T X (i + 2 + 16 * h) else n h).2) Hd)
    fun t' ⟨Ft, Ht⟩ st' => ?_)
  refine WP.mono_syms (cmpC_ok t' (i := i + 1) (N := 16) (by omega) (by decide) (by rw [Ft.gpr]; exact dbx)) fun t ⟨⟨_, tz, tm, tb⟩, kt⟩ st => ?_
  have Ut : Unch base [(4096, 3072)] d.mem t.mem := by rw [tm]; exact Ft.mem
  have kdt : KeepRegs [.rbx] d t := (Ft.keep.mono (by decide)).trans kt
  refine ⟨⟨Rd.next kdt (by decide) Ut (by decide), Td.next kdt (by rw [st, st']), Bd.next Ut (by decide), fun k hk h1 h5 => ?_,
      by rw [kdt.gpr _ (by decide)]; exact d15, by rw [kdt.gpr _ (by decide)]; exact d14, by rw [kdt.gpr _ (by decide)]; exact d13,
      by rw [kdt.gpr _ (by decide)]; exact d12⟩, by rw [tb, Ft.gpr]; exact dbx, tz, kd.trans (kdt.mono (by decide)), (Ud.trans Ut).cover fun w hw => ?_,
    by rw [st, st', sd], Mks.next Md Ut (by decide), fun h hh => ?_⟩
  · show Mont.word t.mem base (SG4 + 8 * k) = 0
    rw [Ut.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only [SG4]; omega) (by unfold SG4; omega)]; exact g0d k hk h1 h5
  · rcases List.mem_append.1 hw with hw | hw
    · exact ⟨w, hw, Nat.le_refl _, Nat.le_refl _⟩
    · simp only [List.mem_singleton] at hw; subst hw; exact ⟨(4096, 3072), by simp [stepW], Nat.le_refl _, Nat.le_refl _⟩
  · have H := holdsu_keep (s := view geo4 base h t') (t := view geo4 base h t) (show t'.gpr .rdi = base by rw [Ft.gpr]; exact Rd.scr.rdi)
      (show t.gpr .rdi = base by rw [kdt.gpr _ (by decide)]; exact Rd.scr.rdi) (W := []) (by show Unch base [] (nmem geo4 base h t'.mem) (nmem geo4 base h t.mem); rw [tm]; exact Unch.refl _ _ _)
      (lo := 160) (hi := 200) (by simp) (by decide) (by decide) (Ht h hh)
    exact holdsu_le H (by decide) fun i hi => step_vals (A h) (e h) (n h) _ i hi

end

/-! ## The loop of steps -/

section
variable {base T : Addr}
open VG.Proof.Fe48.X86_64.P384.Quad (mK0)

/-- A half's accumulator, entry to add and next entry, after the step at `i`, with the entries of the table in `m`. -/
def stp (m : Mem) (T : Addr) (X h i : Nat) (st : OddComb.J3 p × (Fin p × Fin p) × (Fin p × Fin p)) : OddComb.J3 p × (Fin p × Fin p) × (Fin p × Fin p) :=
  (nxt st.1 st.2.1, st.2.2, if i + 1 < 15 then tent m T X (i + 2 + 16 * h) else st.2.2)

/-- After `k` steps from `i`. -/
def iter (m : Mem) (T : Addr) (X h : Nat) : Nat → Nat → OddComb.J3 p × (Fin p × Fin p) × (Fin p × Fin p) → OddComb.J3 p × (Fin p × Fin p) × (Fin p × Fin p)
  | 0, _, st => st
  | k + 1, i, st => iter m T X h k (i + 1) (stp m T X h i st)

theorem iter_succ' (m : Mem) (T : Addr) (X h : Nat) : ∀ (k i : Nat) st, iter m T X h (k + 1) i st = stp m T X h (i + k) (iter m T X h k i st)
  | 0, i, st => rfl
  | k + 1, i, st => by
    rw [iter, iter_succ' m T X h k (i + 1), show i + 1 + k = i + (k + 1) by omega]; rfl

/-- What the loop keeps and has done, `k` steps from `i₀`. -/
abbrev LInv (s : State) (X i₀ : Nat) (st : Nat → OddComb.J3 p × (Fin p × Fin p) × (Fin p × Fin p)) (k : Nat) (t : State) : Prop :=
  SInv base T X t ∧ t.gpr .rbx = BitVec.ofNat 64 (i₀ + k) ∧ KeepRegs stepR s t ∧ Unch base stepW s.mem t.mem ∧ t.syms = s.syms ∧
    (0 < k → Wide.Mks geo4 base (fun _ => false) t.mem) ∧ ∀ h < 2, Holdsu U8 0 8 (view geo4 base h t) mK0 (vals (iter s.mem T X h k i₀ (st h)).1 (iter s.mem T X h k i₀ (st h)).2.1 (iter s.mem T X h k i₀ (st h)).2.2)

theorem loop4_ok {X : Nat} {s : State} (I : SInv base T X s) {i₀ : Nat} (hi : i₀ < 16) (hb : s.gpr .rbx = BitVec.ofNat 64 i₀)
    {st : Nat → OddComb.J3 p × (Fin p × Fin p) × (Fin p × Fin p)} (hH : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h s) mK0 (vals (st h).1 (st h).2.1 (st h).2.2)) :
    WP isa (.loop step4.inline .ne) s (LInv (base := base) (T := T) s X i₀ st (16 - i₀)) := by
  refine WP.loop (M := isa) (Inv := fun (m : Nat) (t : State) => ∃ k, m = 16 - i₀ - k ∧ i₀ + k < 16 ∧ LInv (base := base) (T := T) s X i₀ st k t) ?_ (16 - i₀ - 0) s
    ⟨0, rfl, by omega, I, by rw [hb, Nat.add_zero], ⟨fun _ _ => rfl, rfl, rfl⟩, Unch.refl _ _ _, rfl, fun h => absurd h (Nat.lt_irrefl 0), hH⟩
  intro m t hI
  obtain ⟨k, hm, hk, L⟩ := hI
  obtain ⟨Lt, Lb, Lk, LU, Ls, _, LH⟩ := L
  refine WP.mono (step4_ok Lt hk Lb (A := fun h => (iter s.mem T X h k i₀ (st h)).1) (e := fun h => (iter s.mem T X h k i₀ (st h)).2.1)
    (n := fun h => (iter s.mem T X h k i₀ (st h)).2.2) LH) fun u ⟨Iu, ub, uz, ku, Uu, su, Mu, Hu⟩ => ?_
  have L' : LInv (base := base) (T := T) s X i₀ st (k + 1) u := by
    refine ⟨Iu, by rw [ub, Nat.add_assoc], Lk.trans (ku.mono (by decide)), (LU.trans Uu).cover fun w hw => ⟨w, ?_, Nat.le_refl _, Nat.le_refl _⟩, by rw [su, Ls], fun _ => Mu, fun h hh => ?_⟩
    · rcases List.mem_append.1 hw with hw | hw <;> exact hw
    · have := Hu h hh
      rw [tent_unch (X := X) I.tab LU (by decide)] at this
      rw [iter_succ']
      exact this
  by_cases he : i₀ + k + 1 = 16
  · left
    refine ⟨by show u.zf.map (!·) = _; rw [uz, decide_eq_true he]; rfl, ?_⟩
    rw [show 16 - i₀ = k + 1 by omega]; exact L'
  · right
    exact ⟨by show u.zf.map (!·) = _; rw [uz, decide_eq_false he]; rfl, 16 - i₀ - (k + 1), by omega, k + 1, rfl, by omega, L'⟩

end

/-! ## The accumulators' start -/

section
variable {base : Addr}
open VG.Proof.Fe48.X86_64.P384.Quad (parS sK0 sO1 sK1 sO2 mKF srun1 srun2 sle1 sle2)

theorem Ctx.same {P : Par} {s t : State} (hc : Ctx P s) (hg : t.gpr = s.gpr) (hm : t.mem = s.mem) (hrd : t.rd = s.rd) (hwr : t.wr = s.wr) : Ctx P t :=
  ⟨fun d hd => by rw [hg, hwr]; exact hc.win d hd, hc.small, fun b d h1 h2 h3 => by rw [hg, hrd, hwr]; exact hc.rd b d h1 h2 h3,
    fun b d h1 h2 h3 => by rw [hg]; exact hc.sep b d h1 h2 h3, fun d hd => by rw [hg, hrd, hwr]; exact hc.crd d hd,
    fun d hd => by rw [hg]; exact hc.csep d hd, fun i hi => by rw [hg, hm]; exact hc.cst i hi, hc.cb⟩

/-- A half's context before the masks are written. -/
theorem Rd4.ctxS {s : State} (r : Rd4 base s) {h : Nat} : Ctx parS (view geo4 base h s) := by
  have hs := r.scr
  have hn := hs.nowrap
  have h10 : (view geo4 base h s).gpr .r10 = base + BitVec.ofNat 64 3296 := r.r10
  have hdi : (view geo4 base h s).gpr .rdi = base := hs.rdi
  have hrd : (view geo4 base h s).rd = s.rd := rfl
  have hwr : (view geo4 base h s).wr = s.wr := rfl
  have hlen : VG.Proof.Fe48.X86_64.P384.kwLit.length = 30 := rfl
  refine ⟨fun d hd => ?_, show 5632 < 2 ^ 62 by decide, fun b d _ _ hd => absurd (show d + 32 ≤ 0 from hd) (by omega),
    fun b d _ _ hd => absurd (show d + 32 ≤ 0 from hd) (by omega), fun d hd => ?_, fun d hd w hw => ?_, fun i hi => ?_,
    show Reg.r10 ≠ .rdi by decide⟩
  · rw [hdi, hwr]; exact in_wr hs (by have : d + 32 ≤ 5632 := hd; omega) (by decide)
  · have hd : d + 32 ≤ 240 := by have := hd; simp only [parS, hlen] at this; omega
    show InRegions _ ((view geo4 base h s).gpr .r10 + BitVec.ofNat 64 d) 32
    rw [h10, hrd, hwr, Offset.add_add]
    exact in_rd hs (by omega) (by decide)
  · have hd : d + 32 ≤ 240 := by have := hd; simp only [parS, hlen] at this; omega
    simp only [parS, List.mem_singleton] at hw
    subst hw
    show Mem.Sep ((view geo4 base h s).gpr .r10 + BitVec.ofNat 64 d) 32 ((view geo4 base h s).gpr .rdi + BitVec.ofNat 64 4096) 1536
    rw [h10, hdi, Offset.add_add]
    exact Offset.sep base (Or.inl (by omega)) (by omega) (by omega)
  · have hi : i < 30 := by have := hi; simp only [parS, hlen] at this; exact this
    show (nmem geo4 base h s.mem).readW ((view geo4 base h s).gpr .r10 + BitVec.ofNat 64 (8 * i)) 64 = BitVec.ofNat 64 (VG.Proof.Fe48.X86_64.P384.kwLit.getD i 0)
    rw [h10, Offset.add_add, Wide.nmem_read geo4 (o := 3296 + 8 * i) (w := 64) (by omega) (by left; show _ ≤ 4096; omega)
        (by left; show _ ≤ 4096; omega) (by left; show _ ≤ 3296 + 240; omega)]
    exact r.k i hi

/-- The limbs of one. -/
def oneL (i : Nat) : Nat := 1 / 2 ^ (48 * i) % 2 ^ 48

theorem one_l : Wide.RhoL p 8 (Fin.ofNat p 1) oneL := ⟨fun _ _ => Nat.mod_lt _ (by decide), by
  exact (congrArg (ofI p) (P384.sum_limbs (V := 1) (by decide) _ fun i _ => rfl)).trans (ofI_natCast _)⟩

/-- One, in each lane of the second vector. -/
theorem one_ok {s : State} (hs : Scr s base 8192) (hr : Wide.RhoM 8 8112 oneL base s.mem) {x : Nat → Fin p} (H : Holdsu U8 0 8 s (sK1.take 4) x) :
    WP isa (.block (rhoV 8 8112)) s fun t => (t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr) ∧
      Holdsu U8 0 8 t sK1 (fun i => if i < 4 then x i else Fin.ofNat p 1) := by
  refine WP.mono (Wide.rhoB_ok hs (N := 8) (d := 8112) (L := oneL) (by decide) (by decide) hr 8 (Nat.le_refl _)) fun t ⟨⟨tg, tm, td, tw⟩, hi, ho⟩ =>
    ⟨⟨tg, tm, td, tw⟩, fun i hi' => ?_⟩
  have hi' : i < 8 := hi'
  by_cases h4 : i < 4
  · have h' := H i (show i < (sK1.take 4).length from h4)
    simp only [h4, ↓reduceIte]
    have hK : sK1.getD i .zero = ⟨0, i, 1⟩ := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
    have hK' : (sK1.take 4).getD i .zero = ⟨0, i, 1⟩ := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
    rw [hK] ; rw [hK'] at h'
    obtain ⟨b1, v1⟩ := (hdu_reg (by decide)).1 h'
    have e : ∀ j < 8, (envOf t).v (0 + j) i = (envOf s).v (0 + j) i := fun j hj =>
      congrArg BitVec.toInt (ho _ (by omega) _)
    refine (hdu_reg (by decide)).2 ⟨fun j hj => by rw [e j hj]; exact b1 j hj, ?_⟩
    rw [← v1]; exact congrArg _ (sumL_congr fun j hj => e j (List.mem_range.1 hj))
  · simp only [h4, ↓reduceIte]
    have hK : sK1.getD i .zero = ⟨8, i - 4, 1⟩ := by
      rcases (by omega : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl <;> rfl
    rw [hK]
    have hv : ∀ j < 8, (envOf t).v (8 + j) (i - 4) = (oneL j : Int) := fun j hj => by
      have hlt := one_l.lt j hj
      have e : (BitVec.ofNat 64 (oneL j)).toNat = oneL j := by rw [BitVec.toNat_ofNat]; omega
      have : (envOf t).v (8 + j) (i - 4) = (VG.Proof.Bignum.X86_64.Ifma.qv t (vreg (8 + j)) (i - 4)).toInt := rfl
      rw [this, hi j hj (i - 4) (by omega), toInt48 (by rw [e]; exact hlt), e]
    refine (hdu_reg (by decide)).2 ⟨fun j hj => by rw [hv j hj]; have := one_l.lt j hj; simp only [U8]; omega, ?_⟩
    rw [← one_l.val]
    exact congrArg _ (sumL_congr fun j hj => hv j (List.mem_range.1 hj))

end

section
variable {base : Addr}
open VG.Proof.Fe48.X86_64.P384.Quad (parS sK0 sO1 sK1 sO2 mKF srun1 srun2 sle1 sle2 nar_start1 nar_start2 nY)

attribute [local irreducible] VG.Spec.P384.p

/-- The accumulator `(1, 1, y, x)` of the first point `(x, y)`, and `R` and `P` of the next, `(x', y')`. -/
def sv (x y x' y' : Fin p) : Nat → Fin p := fun i => [1, 1, y, x, y' - y, x' - x].getD i 0

set_option linter.unusedSimpArgs false in
theorem sv_eq (x y x' y' : Fin p) : ∀ i < 6, outX (fun i => if i < 4 then outX (fun i => [x, y, x', y'].getD i 0) sO1 i else Fin.ofNat p 1) sO2 i = sv x y x' y' i := by
  intro i hi
  have e1 : Fin.ofNat p 1 = 1 := Fin.ext (by rw [Fin.val_ofNat]; rfl)
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [outX, sO1, sO2, sv, evF, List.getD_cons_zero, List.getD_cons_succ, Bool.cond_false, Bool.cond_true, Nat.reduceLT, ↓reduceIte, e1,
      Fin.zero_add, Fin.one_mul, fin1] <;> grind -lia

theorem startB_ok {s : State} (r : Rd4 base s) (hr : Wide.RhoM 8 8112 oneL base s.mem) {x y x' y' : Nat → Fin p}
    (h0 : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h s) [⟨184, 0, 1⟩, ⟨184, 1, 1⟩] (fun i => if i = 0 then x h else y h))
    (h1 : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h s) [⟨160, 0, 1⟩, ⟨160, 1, 1⟩] (fun i => if i = 0 then x' h else y' h)) :
    WP isa (.block (Comb.start1 8 W4 ++ rhoZ 8 ONE ++ Comb.start2 8 W4)) s fun t => Wide.Fr geo4 base s t ∧
      ∀ h < 2, Holdsu U8 0 8 (view geo4 base h t) mKF (sv (x h) (y h) (x' h) (y' h)) := by
  have ok : geo4.Ok := by constructor <;> decide
  have hd : Wide.Dr 8 8112 geo4 := by constructor <;> decide
  refine (((Wide.Sim.nar ok nar_start1).app hd.sim).app (Wide.Sim.nar ok nar_start2)).run base s r.toAt (fun h t => Holdsu U8 0 8 t mKF (sv (x h) (y h) (x' h) (y' h))) fun h hh => ?_
  have hc := r.ctxS (h := h)
  have H0 : Holdsu U8 0 8 (view geo4 base h s) sK0 (fun i => [x h, y h, x' h, y' h].getD i 0) := fun i hi => by
    have hi : i < 4 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact h0 h hh 0 (by decide)
    · exact h0 h hh 1 (by decide)
    · exact h1 h hh 0 (by decide)
    · exact h1 h hh 1 (by decide)
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (lin_oku (by decide) (by decide) hc H0 srun1) fun a ⟨⟨σ, ra⟩, Ha⟩ => ?_
  have va := ra.vs hc.small
  have hca := hc.vs (by decide) va
  have hrv : Wide.RhoM 8 8112 oneL base a.mem := fun i hi => by
    have hs := r.scr
    have hn := hs.nowrap
    have vm := va.mem
    rw [show (view geo4 base h s).gpr .rdi = base from r.scr.rdi] at vm
    rw [vm.word (d := 8112 + 8 * i) ?_ (by omega)]
    · refine Eq.trans ?_ (hr i hi)
      exact Wide.nmem_read geo4 (o := 8112 + 8 * i) (w := 64) (by omega) (by right; show 4096 + 1536 ≤ _; omega) (by right; show 4096 + 2 * 1536 ≤ _; omega)
        (by right; show 3296 + 272 ≤ _; omega)
    · intro w hw; simp only [parS, List.mem_singleton] at hw; subst hw
      dsimp only; omega
  refine WP.mono (one_ok (base := base) ⟨by rw [va.gpr]; exact r.scr.rdi, by rw [va.wr]; exact r.scr.wr, r.scr.nowrap⟩ hrv
    (holdsu_le Ha sle1 fun _ _ => rfl)) fun b ⟨⟨bg, bm, bd, bw⟩, Hb⟩ => ?_
  have hcb := Ctx.same hca bg bm bd bw
  refine WP.mono (lin_oku (by decide) (by decide) hcb Hb srun2) fun t ⟨_, Ht⟩ => ?_
  exact holdsu_le Ht sle2 fun i hi => sv_eq (x h) (y h) (x' h) (y' h) i hi

end

/-! ## The set-up of the loop -/

section
variable {base T : Addr}
open VG.Proof.Fe48.X86_64.P384.Quad (mKF)

theorem mov2_ok (s : State) : WP isa (.block [.mov .r15 (.reg .r13), .mov .r14 (.reg .r12)]) s fun t =>
    (t.gpr .r15 = s.gpr .r13 ∧ t.gpr .r14 = s.gpr .r12 ∧ t.mem = s.mem) ∧ KeepRegs [.r15, .r14] s t := by
  refine wpk _ ?_ rfl
  xrun []

/-- What the set-up writes. -/
def setW : List (Nat × Nat) := [(3008, 120), (3136, 120), (3696, 64), (3776, 192), (4096, 3072)]

theorem RhoM.next {L : Nat → Nat} {m m' : Mem} (h : Wide.RhoM 8 8112 L base m) {W : List (Nat × Nat)} (hU : Unch base W m m')
    (hW : ∀ w ∈ W, w.1 + w.2 ≤ 8112) : Wide.RhoM 8 8112 L base m' := fun i hi => by
  rw [hU.word (fun w hw => by have := hW w hw; omega) (by omega)]; exact h i hi

theorem set4_ok {X : Nat} {s : State} (r : Rd4 base s) (hT : HTab4 base T s) (hB : Bits4 X base s.mem)
    (hsg : ∀ k < 8, s.mem.readW (base + BitVec.ofNat 64 (SG4 + 8 * k)) 64 = 0) (hone : Wide.RhoM 8 8112 oneL base s.mem) (hb : s.gpr .rbx = BitVec.ofNat 64 0) :
    WP isa set4.inline s fun t => SInv base T X t ∧ t.gpr .rbx = BitVec.ofNat 64 1 ∧ KeepRegs stepR s t ∧ Unch base setW s.mem t.mem ∧ t.syms = s.syms ∧
      Wide.RhoM 8 8112 oneL base t.mem ∧
      ∀ h < 2, Holdsu U8 0 8 (view geo4 base h t) mKF (sv (tent s.mem T X (16 * h)).1 (tent s.mem T X (16 * h)).2 (tent s.mem T X (1 + 16 * h)).1 (tent s.mem T X (1 + 16 * h)).2) := by
  have hs := r.scr
  have nw := hs.nowrap
  have e0 : set4.inline = .seq (selPair ST 16).inline (.seq (.block [.alu .add .rbx (.imm (BitVec.ofNat 32 1))]) (.seq (selPair SE 16).inline
      (.block (Comb.start1 8 W4 ++ rhoZ 8 ONE ++ Comb.start2 8 W4 ++ ([.mov .r15 (.reg .r13), .mov .r14 (.reg .r12)] : List Instr))))) := rfl
  rw [e0]
  -- the first points, to slot `ST`
  refine WP.seq (WP.mono_syms (selPair_ok (X := X) (T := T) hs r.r10 hT hB (f := ST) (cc := 16) (j := 0) (by decide) (by decide) (by decide) hb (kw_mask r) (kw_masks r)
    fun k hk _ _ => hsg k hk) fun a ⟨ka, ab, Ua, sa, a13, a12, asg, Ha⟩ sa' => ?_)
  have Ra : Rd4 base a := r.next ka (by decide) Ua (by decide)
  refine WP.seq (WP.mono_syms (addRbx_ok a (i := 0) (c := 1) (by decide) ab) fun b ⟨⟨bb, bm⟩, kb⟩ sb => ?_)
  have Rb : Rd4 base b := Ra.next kb (by decide) (W := []) (by rw [bm]; exact Unch.refl _ _ _) (by simp)
  have Tb : HTab4 base T b := ⟨by rw [sb, sa]; exact hT.sym, by rw [kb.rd, kb.wr, ka.rd, ka.wr]; exact hT.rd, hT.far⟩
  have Ub : Unch base (pW ST) s.mem b.mem := by rw [bm]; exact Ua
  have Bb : Bits4 X base b.mem := fun q hq => by
    rw [Ub _ fun w hw => by
      rw [Wide.ofs_off' base (by omega)]
      simp only [pW, pre4, Impl.Fe48.X86_64.ST, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)]
    exact hB q hq
  -- the next points, to slot `SE`
  refine WP.seq (WP.mono_syms (selPair_ok (X := X) (T := T) Rb.scr Rb.r10 Tb Bb (f := SE) (cc := 16) (j := 1) (by decide) (by decide) (by decide) bb (kw_mask Rb) (kw_masks Rb)
    fun k hk h1 h5 => by rw [bm, asg k hk, ite_eq_right h1, ite_eq_right h5]) fun c ⟨kc, cb, Uc, sc, c13, c12, csg, Hc⟩ sc' => ?_)
  have Rc : Rd4 base c := Rb.next kc (by decide) Uc (by decide)
  have Ubc : Unch base [(3008, 120), (3136, 120), (3776, 192), (3696, 64), (4096, 512), (5632, 512)] s.mem c.mem :=
    (Ub.trans Uc).cover fun w hw => ⟨w, by
      simp only [pW, pre4, Impl.Fe48.X86_64.SE, Impl.Fe48.X86_64.ST, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with ((h | h | h | h) | h) | ((h | h | h | h) | h) <;> simp [h], Nat.le_refl _, Nat.le_refl _⟩
  -- slot `ST` kept
  have mU : ∀ w ∈ pW SE, w ∈ (4096 + 512 * 0, 512) :: pre4 := fun w hw => by
    simp only [pW, pre4, Impl.Fe48.X86_64.SE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    rcases hw with (h | h | h | h) | h <;> simp [h]
  have Uc' : Unch base ((4096 + 512 * 0, 512) :: pre4) b.mem c.mem := Uc.cover fun w hw => ⟨w, mU w hw, Nat.le_refl _, Nat.le_refl _⟩
  have Hc0 : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h c) [⟨184, 0, 1⟩, ⟨184, 1, 1⟩]
      (fun i => if i = 0 then (tent s.mem T X (16 * h)).1 else (tent s.mem T X (16 * h)).2) := fun h hh => by
    have Ha' := Ha h hh
    simp only [Nat.zero_add] at Ha'
    have Hb := holdsu_keep (s := view geo4 base h a) (t := view geo4 base h b) (show a.gpr .rdi = base from Ra.scr.rdi) (show b.gpr .rdi = base from Rb.scr.rdi)
      (W := []) (by show Unch base [] (nmem geo4 base h a.mem) (nmem geo4 base h b.mem); rw [bm]; exact Unch.refl _ _ _)
      (lo := 184) (hi := 192) (by simp) (by decide) (by decide) Ha'
    have V := view_unch_slot (f := 0) (by decide) Uc' (by decide) hh
    exact holdsu_keep (s := view geo4 base h b) (t := view geo4 base h c) (show b.gpr .rdi = base from Rb.scr.rdi) (show c.gpr .rdi = base from Rc.scr.rdi) V
      (lo := 184) (hi := 192) (by decide) (by decide) (by decide) Hb
  have Hc1 : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h c) [⟨160, 0, 1⟩, ⟨160, 1, 1⟩]
      (fun i => if i = 0 then (tent s.mem T X (1 + 16 * h)).1 else (tent s.mem T X (1 + 16 * h)).2) := fun h hh => by
    have := Hc h hh
    rw [tent_unch hT Ub (by decide)] at this
    exact this
  -- the accumulators
  rw [WP.block_append_iff]
  refine WP.mono (startB_ok Rc (RhoM.next hone Ubc (by decide)) Hc0 Hc1) fun d ⟨Fd, Hd⟩ => ?_
  refine WP.mono_syms (mov2_ok d) fun t ⟨⟨t15, t14, tm⟩, kt⟩ st => ?_
  have Udt : Unch base [(4096, 3072)] c.mem t.mem := by rw [tm]; exact Fd.mem
  have kct : KeepRegs [.r15, .r14] c t := (Fd.keep.mono (by decide)).trans kt
  have Ust : Unch base setW s.mem t.mem := (Ubc.trans Udt).cover fun w hw => by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(3008, 120), by simp [setW], Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(3136, 120), by simp [setW], Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(3776, 192), by simp [setW], Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(3696, 64), by simp [setW], Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(4096, 3072), by simp [setW], by decide, by decide⟩
    · exact ⟨(4096, 3072), by simp [setW], by decide, by decide⟩
    · exact ⟨(4096, 3072), by simp [setW], Nat.le_refl _, Nat.le_refl _⟩
  have syt : t.syms = s.syms := by rw [st, Fr.syms Fd, sc', sb, sa']
  refine ⟨⟨Rc.next kct (by decide) Udt (by decide), ⟨by rw [syt]; exact hT.sym, by rw [kct.rd, kct.wr, kc.rd, kc.wr, kb.rd, kb.wr, ka.rd, ka.wr]; exact hT.rd, hT.far⟩,
      hB.next Ust (by decide), fun k hk h1 h5 => ?_, by rw [t15, Fd.gpr]; exact c13, by rw [t14, Fd.gpr]; exact c12,
      by rw [kt.gpr _ (by decide), Fd.gpr]; exact c13, by rw [kt.gpr _ (by decide), Fd.gpr]; exact c12⟩,
    by rw [kct.gpr _ (by decide), cb], ((ka.mono (by decide)).trans (kb.mono (by decide))).trans ((kc.mono (by decide)).trans (kct.mono (by decide))),
    Ust, syt, RhoM.next hone Ust (by decide), fun h hh => ?_⟩
  · show Mont.word t.mem base (SG4 + 8 * k) = 0
    rw [Udt.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only [SG4]; omega) (by unfold SG4; omega)]
    show c.mem.readW _ 64 = 0
    rw [csg k hk, ite_eq_right h1, ite_eq_right h5]
  · exact holdsu_keep (s := view geo4 base h d) (t := view geo4 base h t) (show d.gpr .rdi = base by rw [Fd.gpr]; exact Rc.scr.rdi)
      (show t.gpr .rdi = base by rw [kct.gpr _ (by decide)]; exact Rc.scr.rdi) (W := [])
      (by show Unch base [] (nmem geo4 base h d.mem) (nmem geo4 base h t.mem); rw [tm]; exact Unch.refl _ _ _)
      (lo := 160) (hi := 200) (by simp) (by decide) (by decide) (Hd h hh)
end

/-! ## The bits of a pass -/

section
variable {base : Addr}

/-- The bits of `B` at `TB2`. -/
def Bits2 (B : Nat) (base : Addr) (m : Mem) : Prop := ∀ q < 448, m (off base (7168 + q)) = if B.testBit q then 1 else 0

/-- What a pass reads: the bits of `⌊B / 2^sh⌋`, then those of `⌊B / 2^(sh + 1)⌋`. -/
def XB (B sh : Nat) : Nat := 2 ^ 384 * (B / 2 ^ (sh + 1) % 2 ^ 384) + B / 2 ^ sh % 2 ^ 384

theorem XB_bitG (B sh w : Nat) {q : Nat} (hq : q < 2 * w) :
    (2 ^ w * (B / 2 ^ (sh + 1) % 2 ^ w) + B / 2 ^ sh % 2 ^ w).testBit q = if q < w then B.testBit (q + sh) else B.testBit (q - w + (sh + 1)) := by
  rw [Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  split
  · rw [Nat.testBit_mod_two_pow, decide_eq_true (by assumption : q < w), Bool.true_and, Nat.testBit_div_two_pow]
  · rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega : q - w < w), Bool.true_and, Nat.testBit_div_two_pow]

theorem XB_bit (B sh : Nat) {q : Nat} (hq : q < 768) : (XB B sh).testBit q = if q < 384 then B.testBit (q + sh) else B.testBit (q - 384 + (sh + 1)) := by
  unfold XB; exact XB_bitG B sh 384 hq

theorem byte_w (m : Mem) (d : Nat) {b : Nat} (hb : b < 8) : m (off base (d + b)) = (Mont.word m base d).extractLsb' (8 * b) 8 := by
  show m (base + BitVec.ofNat 64 (d + b)) = (m.readW (base + BitVec.ofNat 64 d) 64).extractLsb' (8 * b) 8
  rw [← Offset.add_add, ← Mem.extractLsb'_read m _ (n := 8) hb]
  rfl

theorem copy_b {m m' : Mem} {o a n : Nat} (h : wordsVal m' base o n = wordsVal m base a n) {i : Nat} (hi : i < 8 * n) :
    m' (off base (o + i)) = m (off base (a + i)) := by
  have hw : Mont.word m' base (o + 8 * (i / 8)) = Mont.word m base (a + 8 * (i / 8)) :=
    BitVec.eq_of_toNat_eq (by rw [← wordsVal_word (j := i / 8) (n := n) (by omega), ← wordsVal_word (j := i / 8) (n := n) (by omega), h])
  have e (x : Nat) : x + i = x + 8 * (i / 8) + i % 8 := by omega
  rw [e o, e a, byte_w m' _ (Nat.mod_lt i (by decide)), byte_w m _ (Nat.mod_lt i (by decide)), hw]

theorem ubt {m m' : Mem} {W : List (Nat × Nat)} (h : Unch base W m m') {x : Nat} (hx : x < 8192) (hW : ∀ w ∈ W, x < w.1 ∨ w.1 + w.2 ≤ x) :
    m' (off base x) = m (off base x) :=
  h _ (by rw [Wide.ofs_off' base (by omega)]; exact hW)

/-- The four lanes of a 64-byte value, back together. -/
theorem cat4 (x : BitVec 512) : x.extractLsb' 384 128 ++ x.extractLsb' 256 128 ++ x.extractLsb' 128 128 ++ x.extractLsb' 0 128 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  rcases (by omega : i < 128 ∨ (128 ≤ i ∧ i < 256) ∨ (256 ≤ i ∧ i < 384) ∨ 384 ≤ i) with h | h | h | h
  · simp [h]
  · simp [show ¬ i < 128 by omega, show i - 128 < 128 by omega, show 128 + (i - 128) = i by omega]
  · simp [show ¬ i < 128 by omega, show ¬ i - 128 < 128 by omega, show i - 128 - 128 < 128 by omega, show 256 + (i - 128 - 128) = i by omega]
  · simp [show ¬ i < 128 by omega, show ¬ i - 128 < 128 by omega, show ¬ i - 128 - 128 < 128 by omega, show i - 128 - 128 - 128 < 128 by omega,
      show 384 + (i - 128 - 128 - 128) = i by omega]

theorem byte64 (m : Mem) (A B : Addr) {i : Nat} (hi : i < 64) :
    (m.writeW A (m.readW B 512)) (A + BitVec.ofNat 64 i) = m (B + BitVec.ofNat 64 i) := by
  simp only [Mem.writeW, Mem.write, Offset.add_sub_cancel_left]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [show (512 : Nat) / 8 = 64 from rfl, hi, ite_true, BitVec.setWidth_eq, Mem.readW]
  exact Mem.extractLsb'_read m B hi

theorem copyZ1_ok {s : State} (hs : Scr s base 8192) {o a : Nat} (ho : o + 64 ≤ 8192) (ha : a + 64 ≤ 8192) :
    WP isa (.block [.e5Load (.lo .xmm0) (at_ .rdi a), .e5Store (at_ .rdi o) (.lo .xmm0)]) s fun t =>
      t.mem = s.mem.writeW (base + BitVec.ofNat 64 o) (s.mem.readW (base + BitVec.ofNat 64 a) 512) ∧ KeepRegs [] s t := by
  have h1 : InRegions (s.rd ++ s.wr) (base + BitVec.ofNat 64 a) 64 := in_rd hs ha (by decide)
  have h2 : InRegions s.wr (base + BitVec.ofNat 64 o) 64 := in_wr hs ho (by decide)
  have ea (d : Nat) (t : State) (ht : t.gpr .rdi = base) : t.ea (at_ .rdi d) = base + BitVec.ofNat 64 d := by
    rw [show at_ .rdi d = VG.Impl.Mont.X86_64.sc d from rfl, ea_sc, ht]
  let v := s.mem.readW (base + BitVec.ofNat 64 a) 512
  let s1 := s.setVz (.lo .xmm0) (v.extractLsb' 0 128) (v.extractLsb' 128 128) (v.extractLsb' 256 128) (v.extractLsb' 384 128)
  have e0 : exec (.e5Load (.lo .xmm0) (at_ .rdi a)) s = some s1 := by
    simp only [reduceExec, State.load512, ea a s hs.rdi, h1, ite_true, Option.map_some]; rfl
  have hz (i : Nat) (hi : i < 4) : s1.vz (.lo .xmm0) i = v.extractLsb' (128 * i) 128 :=
    (vz_setVz s (.lo .xmm0) (.lo .xmm0) (fun i => v.extractLsb' (128 * i) 128) hi).trans (ite_eq_left rfl)
  have e1 : exec (.e5Store (at_ .rdi o) (.lo .xmm0)) s1 = some { s1 with mem := s.mem.writeW (base + BitVec.ofNat 64 o) v } := by
    have r1 : s1.gpr .rdi = base := hs.rdi
    have w1 : InRegions s1.wr (base + BitVec.ofNat 64 o) 64 := h2
    simp only [reduceExec, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), State.store512, ea o s1 r1, w1, ite_true]
    rw [show 128 * 3 = 384 from rfl, show 128 * 2 = 256 from rfl, show 128 * 1 = 128 from rfl, show 128 * 0 = 0 from rfl, cat4]; rfl
  exact WP.block_cons_iff.2 ⟨_, e0, WP.block_cons_iff.2 ⟨_, e1, WP.block_nil ⟨rfl, ⟨fun _ _ => rfl, rfl, rfl⟩⟩⟩⟩

theorem writeW512_outside (m : Mem) (base : Addr) {d : Nat} (v : BitVec 512) (h : d + 64 ≤ 2 ^ 64) :
    Outside base d 64 m (m.writeW (off base d) v) := by
  intro x hx
  simp only [Mem.writeW]
  apply Mem.write_apply
  rw [Offset.lt_iff x base (by omega_arith)]
  simp only [ofs] at hx
  omega_arith

theorem copyZ_ok : ∀ (n : Nat) {s : State} {o a : Nat}, Scr s base 8192 → o + 64 * n ≤ 8192 → a + 64 * n ≤ 8192 → (a + 64 * n ≤ o ∨ o + 64 * n ≤ a) →
    WP isa (.block (copyZ n o a)) s fun t =>
      (∀ i < 64 * n, t.mem (off base (o + i)) = s.mem (off base (a + i))) ∧ KeepRegs [] s t ∧ Outside base o (64 * n) s.mem t.mem
  | 0, _, _, _, _, _, _, _ => WP.block_nil ⟨fun _ h => absurd h (by omega), ⟨fun _ _ => rfl, rfl, rfl⟩, Outside.refl _ _ _ _⟩
  | n + 1, s, o, a, hs, ho, ha, hsep => by
    have hn := hs.nowrap
    rw [copyZ, WP.block_append_iff]
    refine WP.mono (copyZ1_ok hs (o := o) (a := a) (by omega) (by omega)) fun s₁ ⟨m₁, k₁⟩ => ?_
    have hs₁ := hs.of_keepRegs k₁ (by decide)
    have O₁ : Outside base o 64 s.mem s₁.mem := by rw [m₁]; exact writeW512_outside _ _ _ (by omega)
    refine WP.mono (copyZ_ok n hs₁ (o := o + 64) (a := a + 64) (by omega) (by omega) (by omega)) fun t ⟨tb, kt, Ot⟩ => ?_
    refine ⟨fun i hi => ?_, k₁.trans kt, fun x hx => by rw [Ot x (by omega), O₁ x (by omega)]⟩
    by_cases h64 : i < 64
    · rw [Ot _ (by rw [ofs_off0 base (by omega)]; omega), m₁]
      have := byte64 s.mem (base + BitVec.ofNat 64 o) (base + BitVec.ofNat 64 a) h64
      rw [Offset.add_add, Offset.add_add] at this
      exact this
    · have := tb (i - 64) (by omega)
      rw [show o + 64 + (i - 64) = o + i by omega, show a + 64 + (i - 64) = a + i by omega] at this
      rw [this, O₁ _ (by rw [ofs_off0 base (by omega)]; omega)]

/-- The bits a pass reads, copied from those of `B`. -/
theorem retable_ok {s : State} (hs : Scr s base 8192) {B sh : Nat} (hsh : sh ≤ 3) (h2 : Bits2 B base s.mem) :
    WP isa (.block (retab sh)) s fun t => KeepRegs [] s t ∧ Unch base [(2240, 768)] s.mem t.mem ∧ Bits4 (XB B sh) base t.mem := by
  have hn := hs.nowrap
  unfold retab
  rw [WP.block_append_iff]
  refine WP.mono (copyZ_ok 6 hs (o := 2240) (a := 7168 + sh) (by decide) (by omega) (Or.inr (by omega))) fun c ⟨cv, kc, Oc⟩ => ?_
  have hc := hs.of_keepRegs kc (by decide)
  refine WP.mono (copyZ_ok 6 hc (o := 2624) (a := 7168 + sh + 1) (by decide) (by omega) (Or.inr (by omega))) fun d ⟨dv, kd, Od⟩ => ?_
  refine ⟨kc.trans kd, (Oc.unch.trans Od.unch).cover (by decide), fun q hq => ?_⟩
  rw [XB_bit _ _ hq]
  by_cases h1 : q < 384
  · rw [ite_eq_left h1, Od _ (by rw [ofs_off0 base (by omega)]; omega), cv q (by omega), show 7168 + sh + q = 7168 + (q + sh) by omega]
    exact h2 _ (by omega)
  · rw [ite_eq_right h1]
    have := dv (q - 384) (by omega)
    rw [show 2624 + (q - 384) = 2240 + q by omega] at this
    rw [this, Oc _ (by rw [ofs_off0 base (by omega)]; omega), show 7168 + sh + 1 + (q - 384) = 7168 + (q - 384 + (sh + 1)) by omega]
    exact h2 _ (by omega)

end

/-! ## Between the passes -/

section
variable {base T : Addr}
open VG.Proof.Fe48.X86_64.P384.Quad (mK0 mKF)

theorem rbx0_ok (s : State) : WP isa (.block [.mov32 .rbx (.imm 0)]) s fun t => (t.gpr .rbx = BitVec.ofNat 64 0 ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  xrun []

/-- What the phase between the passes writes. -/
def quadW : List (Nat × Nat) := [(2240, 768), (3008, 120), (3136, 120), (3696, 64), (3776, 192), (4096, 3072)]

private theorem setFlags_kreg4 (s : State) (a b c d : Option Bool) : (s.setFlags a b c d).kreg = s.kreg := rfl
private theorem setReg_kreg4 (s : State) (r : Reg) (v : BitVec 64) : (s.setReg r v).kreg = s.kreg := rfl
private theorem setK_kreg4 (s : State) (k : KReg) (v : BitVec 64) : (s.setK k v).kreg k = v := by simp only [State.setK, ↓reduceIte]
private theorem setK_gpr4 (s : State) (k : KReg) (v : BitVec 64) : (s.setK k v).gpr = s.gpr := rfl
private theorem setK_mem4 (s : State) (k : KReg) (v : BitVec 64) : (s.setK k v).mem = s.mem := rfl
private theorem setK_zf4 (s : State) (k : KReg) (v : BitVec 64) : (s.setK k v).zf = s.zf := rfl

theorem cmpRaxK_ok (s : State) {i N : Nat} (hi : i < 2 ^ 31) (hN : N < 2 ^ 31) (hb : s.gpr .rax = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .cmp .rax (.imm (BitVec.ofNat 32 N))]) s fun t => (t.zf = some (decide (i = N)) ∧ t.mem = s.mem ∧ t.kreg = s.kreg) ∧ KeepRegs [.rax] s t := by
  have e := se_imm hN
  refine wpk _ ?_ rfl
  xrun [hb, e, setFlags_kreg4]
  by_cases h : i = N
  · subst h; rw [BitVec.sub_self, decide_eq_true rfl]; rfl
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro e'
    have := congrArg BitVec.toNat e'
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (show N < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)] at this
    omega

/-- The pass, from `k7` to `rax`. -/
theorem kmovR_ok (s : State) {i : Nat} (hi : i < 2 ^ 16) (hb : s.kreg .k7 = BitVec.ofNat 64 i) :
    WP isa (.block [.kmovwR .rax .k7]) s fun t => (t.gpr .rax = BitVec.ofNat 64 i ∧ t.mem = s.mem ∧ t.kreg = s.kreg) ∧ KeepRegs [.rax] s t := by
  have e : (((BitVec.ofNat 64 i).setWidth 16).setWidth 32).setWidth 64 = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  refine wpk _ ?_ rfl
  xrun [hb, e, setReg_kreg4]

/-- The pass, from `rax` to `k7`. -/
theorem kmovK_ok (s : State) {i : Nat} (hi : i < 2 ^ 16) (hb : s.gpr .rax = BitVec.ofNat 64 i) :
    WP isa (.block [.kmovwK .k7 .rax]) s fun t => (t.kreg .k7 = BitVec.ofNat 64 i ∧ t.mem = s.mem ∧ t.zf = s.zf) ∧ KeepRegs [] s t := by
  have e : kmovw (BitVec.ofNat 64 i) = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    simp only [kmovw, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  refine wpk _ ?_ rfl
  xrun [hb, e, setK_kreg4, setK_gpr4, setK_mem4, setK_zf4]

/-- A check of the pass. -/
theorem passRd_ok (s : State) {i N : Nat} (hi : i < 2 ^ 16) (hN : N < 2 ^ 31) (hb : s.kreg .k7 = BitVec.ofNat 64 i) :
    WP isa (.block (passRd N)) s fun t => (t.zf = some (decide (i = N)) ∧ t.mem = s.mem ∧ t.kreg = s.kreg) ∧ KeepRegs [.rax] s t := by
  rw [show passRd N = [.kmovwR .rax .k7] ++ [.alu .cmp .rax (.imm (BitVec.ofNat 32 N))] from rfl, WP.block_append_iff]
  refine WP.mono (kmovR_ok s hi hb) fun b ⟨⟨b0, bm, bk⟩, kb⟩ => ?_
  refine WP.mono (cmpRaxK_ok b (i := i) (N := N) (by omega) hN b0) fun t ⟨⟨tz, tm, tk⟩, kt⟩ => ?_
  exact ⟨⟨tz, tm.trans bm, tk.trans bk⟩, kb.trans kt⟩

private theorem kmovw0 : kmovw 0 = 0 := rfl

private theorem testBit_lor7 (a b j : Nat) : (Nat.lor a b).testBit j = (a.testBit j || b.testBit j) := Nat.testBit_or a b j

/-- Code none of whose instructions writes `k7` keeps it. -/
theorem WP.keepK7 {c : Prog isa} (hc : (VG.Impl.Scrub.X86_64.kMask c).testBit 7 = false) {s : State} {Q : State → Prop}
    (h : WP isa c s fun t => t.kreg .k7 = s.kreg .k7 → Q t) : WP isa c s Q := by
  obtain ⟨t, s', e, q⟩ := h
  refine ⟨t, s', e, q (VG.X86_64.Residue.Exec.kregKeepQ (q := .k7) (fun i hi => ?_) e)⟩
  rw [VG.X86_64.Residue.testBit_kMask, List.any_eq_false] at hc
  have h' : (VG.Impl.Scrub.X86_64.kWrites i).testBit 7 = false := by simpa using hc i hi
  exact h'

theorem kMask_inline (c : Prog isa) : VG.Impl.Scrub.X86_64.kMask c.inline = VG.Impl.Scrub.X86_64.kMask c := by
  induction c with
  | block _ => rfl
  | seq a b iha ihb => simp only [Code.inline, VG.Impl.Scrub.X86_64.kMask, iha, ihb]
  | ite _ t e iht ihe => simp only [Code.inline, VG.Impl.Scrub.X86_64.kMask, iht, ihe]
  | loop b _ ih => simp only [Code.inline, VG.Impl.Scrub.X86_64.kMask, ih]
  | call _ b _ => rfl
  | frame i b j ih => simp only [Code.inline, VG.Impl.Scrub.X86_64.kMask, ih]
  | icall _ _ _ _ _ _ => rfl

/-! Which pieces of the comb write `k7`: none, but the passes' count. -/

theorem step4_k7 : (VG.Impl.Scrub.X86_64.kMask step4.inline).testBit 7 = false := by rw [kMask_inline]; lit_decide
private theorem kMask_loop7 (b : Prog isa) (c : Cond) : VG.Impl.Scrub.X86_64.kMask (Code.loop b c : Prog isa) = VG.Impl.Scrub.X86_64.kMask b := rfl
theorem step4L_k7 : (VG.Impl.Scrub.X86_64.kMask (Code.loop step4.inline .ne : Prog isa)).testBit 7 = false := by
  rw [kMask_loop7]; exact step4_k7
theorem pre1_k7 : (VG.Impl.Scrub.X86_64.kMask pre1.inline).testBit 7 = false := by rw [kMask_inline]; lit_decide
theorem tail_k7 : (VG.Impl.Scrub.X86_64.kMask tail.inline).testBit 7 = false := by rw [kMask_inline]; lit_decide
theorem set4_k7 : (VG.Impl.Scrub.X86_64.kMask set4.inline).testBit 7 = false := by rw [kMask_inline]; lit_decide
theorem pre2_k7 : (VG.Impl.Scrub.X86_64.kMask (.block pre2 : Prog isa)).testBit 7 = false := by lit_decide

theorem dblLoop_k7 : (VG.Impl.Scrub.X86_64.kMask dblLoop.inline).testBit 7 = false := by
  have h := tail_k7
  rw [kMask_inline] at h ⊢
  simp only [tail, VG.Impl.Scrub.X86_64.kMask, testBit_lor7, Bool.or_eq_false_iff] at h
  exact h.1

theorem mid_k7 : (VG.Impl.Scrub.X86_64.kMask mid.inline).testBit 7 = false := by
  have h := tail_k7
  rw [kMask_inline] at h ⊢
  simp only [tail, VG.Impl.Scrub.X86_64.kMask, testBit_lor7, Bool.or_eq_false_iff] at h
  exact h.2.2.2.1

theorem mov3_ok (s : State) : WP isa (.block [.mov .r15 (.reg .r13), .mov .r14 (.reg .r12), .mov32 .rcx (.imm 2)]) s fun t =>
    (t.gpr .r15 = s.gpr .r13 ∧ t.gpr .r14 = s.gpr .r12 ∧ t.gpr .rcx = BitVec.ofNat 64 2 ∧ t.mem = s.mem) ∧ KeepRegs [.r15, .r14, .rcx] s t := by
  refine wpk _ ?_ rfl
  xrun []

theorem subRcx_ok (s : State) {i : Nat} (hi : 1 ≤ i ∧ i ≤ 2) (hb : s.gpr .rcx = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .sub .rcx (.imm 1)]) s fun t =>
      (t.gpr .rcx = BitVec.ofNat 64 (i - 1) ∧ t.zf = some (decide (i - 1 = 0)) ∧ t.mem = s.mem) ∧ KeepRegs [.rcx] s t := by
  refine wpk _ ?_ rfl
  rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl <;> xrun [hb]

/-- An accumulator's elements, with the entry. -/
def dv (A : OddComb.J3 p) (ex ey : Fin p) : Nat → Fin p := fun i => [A.Z * A.Z, A.Z * A.Z * A.Z, A.Y, A.X, ex, ey].getD i 0

/-- An accumulator's elements. -/
def dv4 (A : OddComb.J3 p) : Nat → Fin p := fun i => [A.Z * A.Z, A.Z * A.Z * A.Z, A.Y, A.X].getD i 0

theorem movRcx1_ok (s : State) : WP isa (.block [.mov32 .rcx (.imm 1)]) s fun t => (t.gpr .rcx = BitVec.ofNat 64 1 ∧ t.mem = s.mem) ∧ KeepRegs [.rcx] s t := by
  refine wpk _ ?_ rfl
  xrun []

/-- The doubling, twice. -/
theorem dblLoop_ok {c : State} (Rc : Rd4 base c) (Mc : Wide.Mks geo4 base (fun _ => false) c.mem) (hc : c.gpr .rcx = BitVec.ofNat 64 2)
    {A : Nat → OddComb.J3 p} {ex ey : Nat → Fin p} (H : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h c) dK0 (dv (A h) (ex h) (ey h))) :
    WP isa (.loop (.seq dblBody.inline (.block [.alu .sub .rcx (.imm 1)])) .ne) c fun d => KeepRegs [.rcx] c d ∧
      Unch base [(4096, 3072)] c.mem d.mem ∧ d.syms = c.syms ∧ ∀ h < 2, Holdsu U8 0 8 (view geo4 base h d) dK0 (dv (A h).dbl.dbl (ex h) (ey h)) := by
  refine WP.loop (M := isa) (Inv := fun (m : Nat) (t : State) => (m = 2 ∨ m = 1) ∧ t.gpr .rcx = BitVec.ofNat 64 m ∧ KeepRegs [.rcx] c t ∧
    Unch base [(4096, 3072)] c.mem t.mem ∧ t.syms = c.syms ∧
    ∀ h < 2, Holdsu U8 0 8 (view geo4 base h t) dK0 (dv (if m = 2 then A h else (A h).dbl) (ex h) (ey h))) ?_ 2 c
    ⟨Or.inl rfl, hc, ⟨fun _ _ => rfl, rfl, rfl⟩, Unch.refl _ _ _, rfl, fun h hh => by simpa using H h hh⟩
  intro m t ⟨hm, tc, kt, Ut, st, Ht⟩
  have Rt : Rd4 base t := Rc.next kt (by decide) Ut (by decide)
  have Mt : Wide.Mks geo4 base (fun _ => false) t.mem := Mks.next Mc Ut (by decide)
  refine WP.seq (WP.mono_syms (HComb4.dbl_ok Rt Mt Ht) fun u ⟨Fu, Hu⟩ su => ?_)
  refine WP.mono_syms (subRcx_ok u (i := m) (by omega) (by rw [Fu.gpr]; exact tc)) fun v ⟨⟨vc, vz, vm⟩, kv⟩ sv => ?_
  have kcv : KeepRegs [.rcx] c v := (kt.trans (Fu.keep.mono (by decide))).trans kv
  have Ucv : Unch base [(4096, 3072)] c.mem v.mem := by rw [vm]; exact (Ut.trans Fu.mem).cover (by decide)
  have svc : v.syms = c.syms := by rw [sv, Fr.syms Fu, st]
  have Hv : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h v) dK0 (dv (if m = 2 then A h else (A h).dbl).dbl (ex h) (ey h)) := fun h hh => by
    have H1 := holdsu_keep (s := view geo4 base h u) (t := view geo4 base h v) (show u.gpr .rdi = base by rw [Fu.gpr]; exact Rt.scr.rdi)
      (show v.gpr .rdi = base by rw [kv.gpr _ (by decide), Fu.gpr]; exact Rt.scr.rdi) (W := [])
      (by show Unch base [] (nmem geo4 base h u.mem) (nmem geo4 base h v.mem); rw [vm]; exact Unch.refl _ _ _) (lo := 160) (hi := 200) (by simp) (by decide)
      (by decide) (Hu h hh)
    unfold dv at H1 ⊢
    rw [dbl_val] at H1
    exact H1
  rcases hm with rfl | rfl
  · refine Or.inr ⟨by show v.zf.map (!·) = _; rw [vz]; rfl, 1, by decide, Or.inr rfl, vc, kcv, Ucv, svc, fun h hh => ?_⟩
    simpa using Hv h hh
  · refine Or.inl ⟨by show v.zf.map (!·) = _; rw [vz]; rfl, kcv, Ucv, svc, fun h hh => ?_⟩
    simpa using Hv h hh

/-- The doubling, once, of the accumulators without the entry. -/
theorem dblLoop1_ok {c : State} (Rc : Rd4 base c) (Mc : Wide.Mks geo4 base (fun _ => false) c.mem) (hc : c.gpr .rcx = BitVec.ofNat 64 1)
    {A : Nat → OddComb.J3 p} (H : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h c) dK0s (dv4 (A h))) :
    WP isa dblLoop.inline c fun d => KeepRegs [.rcx] c d ∧ Unch base [(4096, 3072)] c.mem d.mem ∧ d.syms = c.syms ∧
      ∀ h < 2, Holdsu U8 0 8 (view geo4 base h d) dK0s (dv4 (A h).dbl) := by
  show WP isa (.loop (.seq dblBody.inline (.block [.alu .sub .rcx (.imm 1)])) .ne) c _
  refine WP.loop (M := isa) (Inv := fun (m : Nat) (t : State) => m = 1 ∧ t = c) ?_ 1 c ⟨rfl, rfl⟩
  intro m t ⟨_, ht⟩
  subst ht
  refine WP.seq (WP.mono_syms (HComb4.dbls_ok Rc Mc H) fun u ⟨Fu, Hu⟩ su => ?_)
  refine WP.mono_syms (subRcx_ok u (i := 1) (by omega) (by rw [Fu.gpr]; exact hc)) fun v ⟨⟨_, vz, vm⟩, kv⟩ sv => ?_
  refine Or.inl ⟨by show v.zf.map (!·) = _; rw [vz]; rfl, (Fu.keep.mono (by decide)).trans kv, by rw [vm]; exact Fu.mem, by rw [sv, Fr.syms Fu],
    fun h hh => ?_⟩
  have H1 := holdsu_keep (s := view geo4 base h u) (t := view geo4 base h v) (show u.gpr .rdi = base by rw [Fu.gpr]; exact Rc.scr.rdi)
    (show v.gpr .rdi = base by rw [kv.gpr _ (by decide), Fu.gpr]; exact Rc.scr.rdi) (W := [])
    (by show Unch base [] (nmem geo4 base h u.mem) (nmem geo4 base h v.mem); rw [vm]; exact Unch.refl _ _ _) (lo := 160) (hi := 200) (by simp) (by decide)
    (by decide) (Hu h hh)
  unfold dv4 at H1 ⊢
  rw [dbl_vals] at H1
  exact H1

theorem quad1_ok {X B : Nat} {s : State} (I : SInv base T X s) (h2 : Bits2 B base s.mem) (hz : Wide.Mks geo4 base (fun _ => false) s.mem)
    (hp : s.kreg .k7 = BitVec.ofNat 64 1)
    {A : Nat → OddComb.J3 p} {e n : Nat → Fin p × Fin p} (hH : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h s) mK0 (vals (A h) (e h) (n h))) :
    WP isa (.seq pre1.inline tail.inline) s fun t => SInv base T (XB B 0) t ∧ t.gpr .rbx = BitVec.ofNat 64 0 ∧ KeepRegs stepR s t ∧ Unch base quadW s.mem t.mem ∧
      t.syms = s.syms ∧ Wide.Mks geo4 base (fun _ => false) t.mem ∧
      ∀ h < 2, Holdsu U8 0 8 (view geo4 base h t) mK0 (vals (A h).dbl.dbl (tent s.mem T (XB B 0) (16 * h)) (tent s.mem T (XB B 0) (1 + 16 * h))) := by
  have hs := I.rd.scr
  have nw := hs.nowrap
  have e0 : (Code.seq pre1.inline tail.inline : Prog isa) = .seq (.seq (.block (retab 0 ++
      ([.mov32 .rbx (.imm 0)] : List Instr))) (.seq (selPair SE 16).inline (.block [.mov .r15 (.reg .r13), .mov .r14 (.reg .r12), .mov32 .rcx (.imm 2)])))
      (.seq (.loop (.seq dblBody.inline (.block [.alu .sub .rcx (.imm 1)])) .ne) (.seq (.block (passRd 1))
        (.ite .ne (.block []) (.seq mid.inline prep.inline)))) := rfl
  have hA : (VG.Impl.Scrub.X86_64.kMask (Code.seq (.block (retab 0 ++ ([.mov32 .rbx (.imm 0)] : List Instr)))
      (.seq (selPair SE 16).inline (.block [.mov .r15 (.reg .r13), .mov .r14 (.reg .r12), .mov32 .rcx (.imm 2)])) : Prog isa)).testBit 7 = false := pre1_k7
  rw [e0]
  refine WP.seq (WP.keepK7 hA ?_)
  -- the bits of rounds 0 and 1
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono_syms (retable_ok hs (sh := 0) (by decide) h2) fun a ⟨ka, Ua, Ba⟩ sa => ?_
  refine WP.mono_syms (rbx0_ok a) fun a' ⟨⟨ab, am⟩, ka'⟩ sa' => ?_
  have kaa : KeepRegs [.rax, .rbx] s a' := (ka.mono (by decide)).trans (ka'.mono (by decide))
  have Uaa : Unch base [(2240, 768)] s.mem a'.mem := by rw [am]; exact Ua
  have Ra : Rd4 base a' := I.rd.next kaa (by decide) Uaa (by decide)
  have Ta : HTab4 base T a' := I.tab.next kaa (by rw [sa', sa])
  have Ba' : Bits4 (XB B 0) base a'.mem := by rw [am]; exact Ba
  have g0a : ∀ k < 8, k ≠ 1 → k ≠ 5 → a'.mem.readW (base + BitVec.ofNat 64 (SG4 + 8 * k)) 64 = 0 := fun k hk h1 h5 => by
    show Mont.word a'.mem base (SG4 + 8 * k) = 0
    rw [Uaa.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only [SG4]; omega) (by unfold SG4; omega)]; exact I.sg0 k hk h1 h5
  -- the first points of the second pass, to slot `SE`
  refine WP.seq (WP.mono_syms (selPair_ok (X := XB B 0) (T := T) Ra.scr Ra.r10 Ta Ba' (f := SE) (cc := 16) (j := 0) (by decide) (by decide) (by decide) ab
    (kw_mask Ra) (kw_masks Ra) g0a) fun b ⟨kb, bb, Ub, sb, b13, b12, bsg, Hb⟩ sb' => ?_)
  have Rb : Rd4 base b := Ra.next kb (by decide) Ub (by decide)
  refine WP.mono_syms (mov3_ok b) fun c ⟨⟨c15, c14, cc, cm⟩, kc⟩ sc => ?_
  intro ck7
  have Rc : Rd4 base c := Rb.next kc (by decide) (W := []) (by rw [cm]; exact Unch.refl _ _ _) (by simp)
  have Usb : Unch base ((2240, 768) :: pW SE) s.mem b.mem := Uaa.trans Ub
  have Usc : Unch base ((2240, 768) :: pW SE) s.mem c.mem := by rw [cm]; exact Usb
  have Mc : Wide.Mks geo4 base (fun _ => false) c.mem := Mks.next hz Usc (by decide)
  have P0e : ∀ h, tent a'.mem T (XB B 0) (0 + 16 * h) = tent s.mem T (XB B 0) (16 * h) := fun h => by
    rw [tent_unch I.tab Uaa (by decide), Nat.zero_add]
  -- the elements the doublings start from
  have Hq : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h c) dK0 (dv (A h) (tent s.mem T (XB B 0) (16 * h)).1 (tent s.mem T (XB B 0) (16 * h)).2) := fun h hh => by
    have HA := holdsu_views hs.rdi (Ra.scr.rdi) Uaa (by decide) (by decide) hh (hH h hh)
    have mU : ∀ w ∈ pW SE, w ∈ (4096 + 512 * 0, 512) :: pre4 := fun w hw => by
      simp only [pW, pre4, Impl.Fe48.X86_64.SE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with (h | h | h | h) | h <;> simp [h]
    have Ub' : Unch base ((4096 + 512 * 0, 512) :: pre4) a'.mem b.mem := Ub.cover fun w hw => ⟨w, mU w hw, Nat.le_refl _, Nat.le_refl _⟩
    have HB := holdsu_keep (s := view geo4 base h a') (t := view geo4 base h b) (show a'.gpr .rdi = base from Ra.scr.rdi) (show b.gpr .rdi = base from Rb.scr.rdi)
      (view_unch_slot (f := 0) (by decide) Ub' (by decide) hh) (lo := 168) (hi := 200) (by decide) (by decide) (by decide) HA
    have keepC {K : List Ent} {x : Nat → Fin p} (hK : ∀ a ∈ K, 160 ≤ a.b ∧ a.b + 8 ≤ 200 ∧ a.k < 4) (H : Holdsu U8 0 8 (view geo4 base h b) K x) :
        Holdsu U8 0 8 (view geo4 base h c) K x :=
      holdsu_keep (s := view geo4 base h b) (t := view geo4 base h c) (show b.gpr .rdi = base from Rb.scr.rdi) (show c.gpr .rdi = base from Rc.scr.rdi) (W := [])
        (by show Unch base [] (nmem geo4 base h b.mem) (nmem geo4 base h c.mem); rw [cm]; exact Unch.refl _ _ _) (lo := 160) (hi := 200) (by simp) hK (by decide) H
    have HC := keepC (by decide) HB
    have HE := keepC (by decide) (Hb h hh)
    rw [P0e] at HE
    intro i hi
    have hi : i < 6 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact HC 0 (by decide)
    · exact HC 1 (by decide)
    · exact HC 2 (by decide)
    · exact HC 3 (by decide)
    · exact HE 0 (by decide)
    · exact HE 1 (by decide)
  -- the doublings
  refine WP.seq (WP.keepK7 dblLoop_k7 (WP.mono_syms (dblLoop_ok Rc Mc cc Hq) fun d0 ⟨kd0, Ucd0, sd0, Hd0⟩ _ => ?_))
  intro dk7
  have dp : d0.kreg .k7 = BitVec.ofNat 64 1 := by rw [dk7, ck7]; exact hp
  refine WP.seq (WP.mono_syms (passRd_ok d0 (i := 1) (N := 1) (by decide) (by decide) dp) fun d ⟨⟨dz, dm, _⟩, kd1⟩ sd1 => ?_)
  refine WP.ite false (by show d.zf.map (!·) = _; rw [dz]; rfl) (fun h => absurd h (by decide)) fun _ => ?_
  have kd : KeepRegs [.rax, .rcx] c d := (kd0.mono (by decide)).trans (kd1.mono (by decide))
  have Ucd : Unch base [(4096, 3072)] c.mem d.mem := by rw [dm]; exact Ucd0
  have sd : d.syms = c.syms := by rw [sd1, sd0]
  have Hd : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h d) dK0 (dv (A h).dbl.dbl (tent s.mem T (XB B 0) (16 * h)).1 (tent s.mem T (XB B 0) (16 * h)).2) := fun h hh =>
    holdsu_keep (s := view geo4 base h d0) (t := view geo4 base h d) (show d0.gpr .rdi = base by rw [kd0.gpr _ (by decide)]; exact Rc.scr.rdi)
      (show d.gpr .rdi = base by rw [kd.gpr _ (by decide)]; exact Rc.scr.rdi) (W := [])
      (by show Unch base [] (nmem geo4 base h d0.mem) (nmem geo4 base h d.mem); rw [dm]; exact Unch.refl _ _ _) (lo := 160) (hi := 200) (by simp) (by decide)
      (by decide) (Hd0 h hh)
  have Rd : Rd4 base d := Rc.next kd (by decide) Ucd (by decide)
  have Md : Wide.Mks geo4 base (fun _ => false) d.mem := Mks.next Mc Ucd (by decide)
  have Td : HTab4 base T d := Ta.next ((kb.mono (by decide)).trans ((kc.mono (by decide)).trans (kd.mono (by decide))) : KeepRegs stepR a' d)
    (by rw [sd, sc, sb'])
  have Bd : Bits4 (XB B 0) base d.mem := (Ba'.next Ub (by decide)).next (W := [(4096, 3072)]) (by rw [← cm]; exact Ucd) (by decide)
  have dbx : d.gpr .rbx = BitVec.ofNat 64 0 := by rw [kd.gpr _ (by decide), kc.gpr _ (by decide), bb]
  have g0d : ∀ k < 8, k ≠ 1 → k ≠ 5 → d.mem.readW (base + BitVec.ofNat 64 (SG4 + 8 * k)) 64 = 0 := fun k hk h1 h5 => by
    show Mont.word d.mem base (SG4 + 8 * k) = 0
    rw [Ucd.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only [SG4]; omega) (by unfold SG4; omega)]
    show c.mem.readW _ 64 = 0
    rw [cm, bsg k hk, ite_eq_right h1, ite_eq_right h5]
  have Usd : Unch base ((2240, 768) :: pW SE ++ [(4096, 3072)]) s.mem d.mem := Usc.trans Ucd
  -- the next entries
  refine WP.seq (WP.mono_syms (mid_ok (X := XB B 0) (T := T) Rd.scr Rd.r10 Td Bd (j := 0) (by decide) dbx (kw_mask Rd) (kw_masks Rd) g0d)
    fun u ⟨ke, eb, Ue, se, e13, e12, esg, He⟩ se' => ?_)
  have Re : Rd4 base u := Rd.next ke (by decide) Ue (by decide)
  have Me : Wide.Mks geo4 base (fun _ => false) u.mem := Mks.next Md Ue (by decide)
  have He' : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h u) (dK0 ++ sn2) (ext2 (dv (A h).dbl.dbl (tent s.mem T (XB B 0) (16 * h)).1 (tent s.mem T (XB B 0) (16 * h)).2) 6
      (tent s.mem T (XB B 0) (1 + 16 * h)).1 (tent s.mem T (XB B 0) (1 + 16 * h)).2) := fun h hh => by
    have mW : ∀ w ∈ midW, w ∈ (6144, 512) :: [(3008, 120), (3136, 120), (3776, 192), (3696, 64)] := fun w hw => by
      simp only [midW, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; rcases hw with h | h | h | h | h <;> simp [h]
    have Ue' : Unch base ((6144, 512) :: [(3008, 120), (3136, 120), (3776, 192), (3696, 64)]) d.mem u.mem := Ue.cover fun w hw => ⟨w, mW w hw, Nat.le_refl _, Nat.le_refl _⟩
    refine holdsu_ext2 (K := dK0) (holdsu_keep (s := view geo4 base h d) (t := view geo4 base h u) (show d.gpr .rdi = base from Rd.scr.rdi)
      (show u.gpr .rdi = base from Re.scr.rdi) (view_unch_sn Ue' (by decide) hh) (lo := 160) (hi := 176) (by decide) (by decide) (by decide) (Hd h hh)) ?_
    have := He h hh
    rw [tent_unch I.tab Usd (by decide), Nat.zero_add] at this
    exact this
  -- the entry's `R` and `P`
  refine WP.mono_syms (HComb4.prep_ok Re Me He') fun t ⟨Ft, Ht⟩ st => ?_
  have kst : KeepRegs stepR s t := ((((kaa.mono (by decide)).trans (kb.mono (by decide))).trans (kc.mono (by decide))).trans (kd.mono (by decide))).trans
    ((ke.mono (by decide)).trans (Ft.keep.mono (by decide)))
  have Uut : Unch base [(4096, 3072)] u.mem t.mem := Ft.mem
  have Ust : Unch base quadW s.mem t.mem := ((Usd.trans Ue).trans Uut).cover (by decide)
  have syt : t.syms = s.syms := by rw [st, se', sd, sc, sb', sa', sa]
  refine ⟨⟨Re.next Ft.keep (by decide) Ft.mem (by decide), ⟨by rw [syt]; exact I.tab.sym, by rw [kst.rd, kst.wr]; exact I.tab.rd, I.tab.far⟩,
      (Bd.next Ue (by decide)).next Uut (by decide), fun k hk h1 h5 => ?_,
      by rw [Ft.gpr, ke.gpr _ (by decide), kd.gpr _ (by decide), c15]; exact b13, by rw [Ft.gpr, ke.gpr _ (by decide), kd.gpr _ (by decide), c14]; exact b12,
      by rw [Ft.gpr]; exact e13, by rw [Ft.gpr]; exact e12⟩,
    by rw [Ft.gpr, eb, dbx], kst, Ust, syt, Mks.next Me Uut (by decide), fun h hh => ?_⟩
  · show Mont.word t.mem base (SG4 + 8 * k) = 0
    rw [Uut.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only [SG4]; omega) (by unfold SG4; omega)]
    show u.mem.readW _ 64 = 0
    rw [esg k hk, ite_eq_right h1, ite_eq_right h5]
  · refine holdsu_le (Ht h hh) (by decide) fun i hi => ?_
    have hi : i < 8 := hi
    unfold dv at ⊢
    rw [prep_val]
    unfold vals
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [ext2, ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceLT, Nat.lt_irrefl, Nat.reduceEqDiff]
end

/-! ## The sum's halves -/

section
variable {base : Addr}
open VG.Proof.Fe48.X86_64.P384.Sum4 (geoS K4)
open VG.Proof.Fe48.X86_64.P384.Quad (mK0)

theorem nmem_wordS {m : Mem} {h j k : Nat} (hj : 32 * j + 32 ≤ 1056) (hk : k < 4) :
    (nmem geoS base h m).readW (base + BitVec.ofNat 64 (2240 + 32 * j + 8 * k)) 64 = m.readW (base + BitVec.ofNat 64 (4096 + 64 * j + 32 * h + 8 * k)) 64 :=
  Wide.readW_congr2 fun i hi => by
    rw [Offset.add_add, Offset.add_add]
    refine (Wide.nmem_off (g := geoS) (by have := hi; omega)).trans ?_
    have e := geoS.src_slot (h := h) (j := j) hj (i := 8 * k + i) (by have := hi; omega)
    rw [show geoS.n + 32 * j + (8 * k + i) = 2240 + 32 * j + 8 * k + i by show 2240 + _ + _ = _; omega] at e
    rw [e]; show m (base + BitVec.ofNat 64 (4096 + 64 * j + 32 * h + (8 * k + i))) = _; rw [Nat.add_assoc (4096 + 64 * j + 32 * h)]

/-- Slot `SA` of a half, as the sum's halves have it. -/
theorem pl_SA {t : State} (hrdi : t.gpr .rdi = base) {h j k : Nat} (hj : j < 8) (hk : k < 4) :
    pl 0 (view geoS base h t) (110 + j) k = pl 0 (view geo4 base h t) (168 + j) k := by
  unfold pl leafP
  rw [show Nat.blt (110 + j) 32 = false from Bool.eq_false_iff.mpr fun hb => by have := Nat.blt_eq.mp hb; omega,
    show Nat.blt (168 + j) 32 = false from Bool.eq_false_iff.mpr fun hb => by have := Nat.blt_eq.mp hb; omega]
  show ((nmem geoS base h t.mem).readW (t.gpr .rdi + BitVec.ofNat 64 (Nat.add 0 (Nat.mul 32 (Nat.sub (110 + j) 32)) + 8 * k)) 64).toInt =
    ((nmem geo4 base h t.mem).readW (t.gpr .rdi + BitVec.ofNat 64 (Nat.add 0 (Nat.mul 32 (Nat.sub (168 + j) 32)) + 8 * k)) 64).toInt
  rw [hrdi, show Nat.add 0 (Nat.mul 32 (Nat.sub (110 + j) 32)) + 8 * k = 2240 + 32 * (8 + j) + 8 * k by show 0 + 32 * (110 + j - 32) + 8 * k = _; omega,
    show Nat.add 0 (Nat.mul 32 (Nat.sub (168 + j) 32)) + 8 * k = 4096 + 32 * (8 + j) + 8 * k by show 0 + 32 * (168 + j - 32) + 8 * k = _; omega,
    nmem_wordS (by omega) hk, Pair.nmem_word4 (by omega) hk]

theorem bd_mono {u D E : Nat} {v : Int} (hDE : D ≤ E) (h : -((u * D : Nat) : Int) ≤ v ∧ v ≤ (u * D : Nat)) :
    -((u * E : Nat) : Int) ≤ v ∧ v ≤ (u * E : Nat) := by
  have := Nat.mul_le_mul_left u hDE
  omega

/-- The first accumulator's elements, for the sum. -/
theorem holds_sum {t : State} (hrdi : t.gpr .rdi = base) {K : List Ent} (hK4 : ∀ i < 4, i < K.length ∧ K.getD i .zero = mK0.getD i .zero) {h : Nat} {x : Nat → Fin p}
    (H : Holdsu U8 0 8 (view geo4 base h t) K x) : Holds 0 8 (view geoS base h t) (K4 8 102) x := fun i hi => by
  have hi : i < 4 := hi
  have H' := H i (hK4 i hi).1
  rw [(hK4 i hi).2] at H'
  have hK : mK0.getD i .zero = ⟨168, i, (K4 8 102).getD i .zero |>.u⟩ := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
  have hK' : (K4 8 102).getD i .zero = ⟨110, i, (K4 8 102).getD i .zero |>.u⟩ := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
  rw [hK] at H'
  rw [hK']
  have e : ∀ j < 8, pl 0 (view geoS base h t) (110 + j) i = pl 0 (view geo4 base h t) (168 + j) i := fun j hj => pl_SA hrdi hj hi
  have hu : ((K4 8 102).getD i .zero).u ≤ 4 := by rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide
  refine ⟨fun j hj => ?_, ?_⟩
  · have b := H'.bd j hj
    rw [e j hj]
    simp only [U8, Nat.sub_zero] at b
    rw [show nn 8 = 0 from rfl, Nat.sub_zero]
    exact bd_mono (by decide) b
  · rw [← H'.val]; exact congrArg _ (sumL_congr fun j hj => e j (List.mem_range.1 hj))

end

/-! ## The pass -/

section
variable {base : Addr}

theorem loadRax_ok {s : State} (hs : Scr s base 8192) {d : Nat} (hd : d + 8 ≤ 8192) :
    WP isa (.block [.mov .rax (.mem (at_ .rdi d))]) s fun t => (t.gpr .rax = Mont.word s.mem base d ∧ t.mem = s.mem) ∧ KeepRegs [.rax] s t := by
  refine wpk _ ?_ rfl
  apply WP.of_runBlock
  set_option linter.unusedSimpArgs false in
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, Option.map_some, State.load64, Fe48.X86_64.ea_at, hs.rdi,
    show at_ .rdi d = VG.Impl.Mont.X86_64.sc d from rfl, ea_sc, ld_sc hs (d := d) hd, ite_true, RegUpd.gpr_setReg, RegUpd.mem_setReg, reduceCtorEq,
    Option.some.injEq, exists_eq_left']
  exact ⟨trivial, trivial⟩

end

section
variable {base : Addr}

theorem addRax_ok (s : State) {i c : Nat} (hc : c < 2 ^ 31) (hb : s.gpr .rax = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .add .rax (.imm (BitVec.ofNat 32 c))]) s fun t => (t.gpr .rax = BitVec.ofNat 64 (i + c) ∧ t.mem = s.mem) ∧ KeepRegs [.rax] s t := by
  have e := se_imm hc
  refine wpk _ ?_ rfl
  xrun [hb, e]
  rw [BitVec.ofNat_add]

theorem cmpRax_ok (s : State) {i N : Nat} (hi : i < 2 ^ 31) (hN : N < 2 ^ 31) (hb : s.gpr .rax = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .cmp .rax (.imm (BitVec.ofNat 32 N))]) s fun t => (t.zf = some (decide (i = N)) ∧ t.mem = s.mem) ∧ KeepRegs [.rax] s t := by
  have e := se_imm hN
  refine wpk _ ?_ rfl
  xrun [hb, e]
  by_cases h : i = N
  · subst h; rw [BitVec.sub_self, decide_eq_true rfl]; rfl
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro e'
    have := congrArg BitVec.toNat e'
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.mod_eq_of_lt (show N < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)] at this
    omega

theorem addRaxK_ok (s : State) {i c : Nat} (hc : c < 2 ^ 31) (hb : s.gpr .rax = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .add .rax (.imm (BitVec.ofNat 32 c))]) s fun t => (t.gpr .rax = BitVec.ofNat 64 (i + c) ∧ t.mem = s.mem ∧ t.kreg = s.kreg) ∧ KeepRegs [.rax] s t := by
  have e := se_imm hc
  refine wpk _ ?_ rfl
  xrun [hb, e, setReg_kreg4, setFlags_kreg4]
  rw [BitVec.ofNat_add]

/-- One more pass. -/
theorem passInc_ok (s : State) {c : Nat} (hc : c < 2) (hp : s.kreg .k7 = BitVec.ofNat 64 c) :
    WP isa (.block passInc) s fun t =>
      (t.kreg .k7 = BitVec.ofNat 64 (c + 1) ∧ t.zf = some (decide (c + 1 = 1)) ∧ t.mem = s.mem) ∧ KeepRegs [.rax] s t := by
  rw [show passInc = [.kmovwR .rax .k7] ++ [.alu .add .rax (.imm (BitVec.ofNat 32 1))] ++ [.kmovwK .k7 .rax] ++
    [.alu .cmp .rax (.imm (BitVec.ofNat 32 1))] from rfl, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (kmovR_ok s (i := c) (by omega) hp) fun a ⟨⟨a0, am, _⟩, ka⟩ => ?_
  refine WP.mono (addRaxK_ok a (i := c) (c := 1) (by decide) a0) fun b ⟨⟨b0, bm, _⟩, kb⟩ => ?_
  refine WP.mono (kmovK_ok b (i := c + 1) (by omega) b0) fun d ⟨⟨dk, dm, _⟩, kd⟩ => ?_
  refine WP.mono (cmpRaxK_ok d (i := c + 1) (N := 1) (by omega) (by decide) (by rw [kd.gpr _ (by decide)]; exact b0)) fun t ⟨⟨tz, tm, tk⟩, kt⟩ => ?_
  exact ⟨⟨by rw [tk]; exact dk, tz, ((tm.trans dm).trans bm).trans am⟩, ((ka.trans kb).trans (kd.mono (by decide))).trans kt⟩

/-- Whether that was the last. -/
theorem passChk_ok (s : State) {c : Nat} (hc : c < 3) (hp : s.kreg .k7 = BitVec.ofNat 64 c) :
    WP isa (.block (passRd 2)) s fun t => (t.zf = some (decide (c = 2)) ∧ t.mem = s.mem ∧ t.kreg = s.kreg) ∧ KeepRegs [.rax] s t :=
  passRd_ok s (i := c) (N := 2) (by omega) (by decide) hp

end

section
variable {base T : Addr}
open VG.Proof.Fe48.X86_64.P384.Quad (mK0)

theorem iter_mem {m m' : Mem} {X : Nat} (h : ∀ j, tent m T X j = tent m' T X j) (hh : Nat) :
    ∀ k i st, iter m T X hh k i st = iter m' T X hh k i st
  | 0, _, _ => rfl
  | k + 1, i, st => by
    rw [iter, iter, iter_mem h hh k (i + 1)]
    unfold stp; rw [h]

/-- What the passes write. -/
def passW : List (Nat × Nat) := [(2240, 1056), (3008, 120), (3136, 120), (3536, 64), (3696, 64), (3776, 192), (4096, 3072), (7936, 8)]

/-- A half's state at the start of the second pass. -/
def st2 (m : Mem) (T : Addr) (B h : Nat) (st : OddComb.J3 p × (Fin p × Fin p) × (Fin p × Fin p)) : OddComb.J3 p × (Fin p × Fin p) × (Fin p × Fin p) :=
  ((iter m T (XB B 2) h 15 1 st).1.dbl.dbl, tent m T (XB B 0) (16 * h), tent m T (XB B 0) (1 + 16 * h))

/-- What the second pass starts from. -/
def Q2 (s : State) (B : Nat) (st : Nat → OddComb.J3 p × (Fin p × Fin p) × (Fin p × Fin p)) (t : State) : Prop :=
  SInv base T (XB B 0) t ∧ t.gpr .rbx = BitVec.ofNat 64 0 ∧ t.kreg .k7 = BitVec.ofNat 64 1 ∧ KeepRegs stepR s t ∧ Unch base passW s.mem t.mem ∧
    t.syms = s.syms ∧ ∀ h < 2, Holdsu U8 0 8 (view geo4 base h t) mK0 (vals (st2 s.mem T B h (st h)).1 (st2 s.mem T B h (st h)).2.1 (st2 s.mem T B h (st h)).2.2)

end

section
variable {base T : Addr}
open VG.Proof.Fe48.X86_64.P384.Quad (mK0)

/-- A pass's body. -/
def passBody : Prog isa :=
  .seq (.loop step4.inline .ne) <|
    .seq (.block passInc) <|
    .seq (.seq (.ite .ne (.block pre2) pre1.inline) tail.inline) (.block (passRd 2))

theorem passes_eq : passes.inline = .loop passBody .ne := rfl

theorem pass1_ok {B : Nat} {s : State} (I : SInv base T (XB B 2) s) (h2 : Bits2 B base s.mem) (hb : s.gpr .rbx = BitVec.ofNat 64 1)
    (hp : s.kreg .k7 = BitVec.ofNat 64 0) {st : Nat → OddComb.J3 p × (Fin p × Fin p) × (Fin p × Fin p)}
    (hH : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h s) mK0 (vals (st h).1 (st h).2.1 (st h).2.2)) :
    WP isa passBody s fun t => isa.eval .ne t = some true ∧ Q2 (base := base) (T := T) s B st t := by
  have hPT : (VG.Impl.Scrub.X86_64.kMask (Code.seq pre1.inline tail.inline : Prog isa)).testBit 7 = false := by
    simp only [VG.Impl.Scrub.X86_64.kMask, testBit_lor7]
    rw [Bool.or_eq_false_iff]; exact ⟨pre1_k7, tail_k7⟩
  have hs := I.rd.scr
  have nw := hs.nowrap
  refine WP.seq (WP.keepK7 step4L_k7 (WP.mono_syms (loop4_ok I (i₀ := 1) (by decide) hb hH) fun a ⟨Ia, ab, ka, Ua, sa, Ma, Ha⟩ sa' => ?_))
  intro ak7
  refine WP.seq (WP.mono_syms (passInc_ok a (c := 0) (by decide) (by rw [ak7]; exact hp)) fun b ⟨⟨bp, bz, bm⟩, kb⟩ sb => ?_)
  have Ub : Unch base [(7936, 8)] a.mem b.mem := by rw [bm]; exact Unch.refl _ _ _
  have Rb : Rd4 base b := Ia.rd.next kb (by decide) Ub (by decide)
  have Uab : Unch base (stepW ++ [(7936, 8)]) s.mem b.mem := Ua.trans Ub
  have Ib : SInv base T (XB B 2) b := ⟨Rb, Ia.tab.next kb sb, Ia.bits.next Ub (by decide), fun k hk h1 h5 => by
      show Mont.word b.mem base (SG4 + 8 * k) = 0
      rw [Ub.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only [SG4]; omega) (by unfold SG4; omega)]
      exact Ia.sg0 k hk h1 h5, by rw [kb.gpr _ (by decide)]; exact Ia.r15, by rw [kb.gpr _ (by decide)]; exact Ia.r14,
    by rw [kb.gpr _ (by decide)]; exact Ia.r13, by rw [kb.gpr _ (by decide)]; exact Ia.r12⟩
  have h2b : Bits2 B base b.mem := fun q hq => by
    rw [ubt Uab (by omega) fun w hw => by
      simp only [stepW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)]
    exact h2 q hq
  have Mb : Wide.Mks geo4 base (fun _ => false) b.mem := Mks.next (Ma (by decide)) Ub (by decide)
  have Hb : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h b) mK0 (vals (iter s.mem T (XB B 2) h 15 1 (st h)).1 (iter s.mem T (XB B 2) h 15 1 (st h)).2.1
      (iter s.mem T (XB B 2) h 15 1 (st h)).2.2) := fun h hh =>
    holdsu_views (Ia.rd.scr.rdi) (Rb.scr.rdi) Ub (by decide) (by decide) hh (Ha h hh)
  -- the quadrupling
  refine WP.seq (WP.seq (WP.ite false (by show b.zf.map (!·) = _; rw [bz]; rfl) (fun h => absurd h (by decide)) fun _ =>
    WP.seq_iff.1 (WP.keepK7 hPT (WP.mono_syms (quad1_ok Ib h2b Mb bp Hb) fun c ⟨Ic, cb, kc, Uc, sc, _, Hc⟩ sc' => ?_))))
  intro ck7
  have cp : c.kreg .k7 = BitVec.ofNat 64 1 := by rw [ck7]; exact bp
  refine WP.mono_syms (passChk_ok c (c := 1) (by decide) cp) fun t ⟨⟨tz, tm, tp⟩, kt⟩ st' => ?_
  have Ust : Unch base passW s.mem t.mem := by rw [tm]; exact (Uab.trans Uc).cover (by decide)
  refine ⟨by show t.zf.map (!·) = _; rw [tz]; rfl, ⟨Ic.rd.next kt (by decide) (W := []) (by rw [tm]; exact Unch.refl _ _ _) (by simp), Ic.tab.next kt st', by rw [tm]; exact Ic.bits,
      fun k hk h1 h5 => by rw [tm]; exact Ic.sg0 k hk h1 h5, by rw [kt.gpr _ (by decide)]; exact Ic.r15, by rw [kt.gpr _ (by decide)]; exact Ic.r14,
      by rw [kt.gpr _ (by decide)]; exact Ic.r13, by rw [kt.gpr _ (by decide)]; exact Ic.r12⟩,
    by rw [kt.gpr _ (by decide)]; exact cb, by rw [tp]; exact cp, (((ka.mono (by decide)).trans (kb.mono (by decide))).trans (kc.mono (by decide))).trans (kt.mono (by decide)), Ust,
    by rw [st', sc', sb, sa'], fun h hh => ?_⟩
  have H := holdsu_keep (s := view geo4 base h c) (t := view geo4 base h t) (show c.gpr .rdi = base from Ic.rd.scr.rdi)
    (show t.gpr .rdi = base by rw [kt.gpr _ (by decide)]; exact Ic.rd.scr.rdi) (W := [])
    (by show Unch base [] (nmem geo4 base h c.mem) (nmem geo4 base h t.mem); rw [tm]; exact Unch.refl _ _ _) (lo := 160) (hi := 200) (by simp) (by decide) (by decide) (Hc h hh)
  rw [tent_unch I.tab Uab (by decide), tent_unch I.tab Uab (by decide)] at H
  exact H

end

section
variable {base T : Addr}
open VG.Proof.Fe48.X86_64.P384.Quad (mK0)

/-- A half's state after the second pass. -/
def fin (m : Mem) (T : Addr) (B h : Nat) (st : OddComb.J3 p × (Fin p × Fin p) × (Fin p × Fin p)) : OddComb.J3 p × (Fin p × Fin p) × (Fin p × Fin p) :=
  iter m T (XB B 0) h 16 0 (st2 m T B h st)

/-- What the passes leave: the accumulators doubled, and the first in slot
`SA` from `SLOTS`, for the sum. -/
def PF (s : State) (B : Nat) (st : Nat → OddComb.J3 p × (Fin p × Fin p) × (Fin p × Fin p)) (t : State) : Prop :=
  Rd4 base t ∧ KeepRegs stepR s t ∧ Unch base passW s.mem t.mem ∧ t.syms = s.syms ∧
    (∀ h < 2, Holdsu U8 0 8 (view geo4 base h t) dK0s (dv4 (fin s.mem T B h (st h)).1.dbl)) ∧
    ∀ i < 4, Hd 0 8 t ((Wide.uK 8 102).getD i .zero) (Wide.uX 1 (fin s.mem T B 0 (st 0)).1 (fin s.mem T B 1 (st 1)).1 i)

theorem pass2_ok {B : Nat} {s v : State} {st : Nat → OddComb.J3 p × (Fin p × Fin p) × (Fin p × Fin p)} (hT : HTab4 base T s) (Q : Q2 (base := base) (T := T) s B st v) :
    WP isa passBody v fun t => isa.eval .ne t = some false ∧ PF (base := base) (T := T) s B st t := by
  obtain ⟨Iv, vb, vp, kv, Uv, sv', Hv⟩ := Q
  have hs := Iv.rd.scr
  have nw := hs.nowrap
  refine WP.seq (WP.keepK7 step4L_k7 (WP.mono_syms (loop4_ok Iv (i₀ := 0) (by decide) vb Hv) fun a ⟨Ia, ab, ka, Ua, sa, Ma, Ha⟩ sa' => ?_))
  intro ak7
  refine WP.seq (WP.mono_syms (passInc_ok a (c := 1) (by decide) (by rw [ak7]; exact vp)) fun b ⟨⟨bp, bz, bm⟩, kb⟩ sb => ?_)
  have Uab : Unch base [(7936, 8)] a.mem b.mem := by rw [bm]; exact Unch.refl _ _ _
  have Rb : Rd4 base b := Ia.rd.next kb (by decide) Uab (by decide)
  have Mb : Wide.Mks geo4 base (fun _ => false) b.mem := Mks.next (Ma (by decide)) Uab (by decide)
  have Hb : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h b) mK0 (vals (fin s.mem T B h (st h)).1 (fin s.mem T B h (st h)).2.1 (fin s.mem T B h (st h)).2.2) :=
    fun h hh => by
      have H := holdsu_views (Ia.rd.scr.rdi) (Rb.scr.rdi) Uab (by decide) (by decide) hh (Ha h hh)
      rw [iter_mem (fun j => tent_unch hT Uv (by decide) j) h] at H
      exact H
  refine WP.seq (WP.seq (WP.ite true (by show b.zf.map (!·) = _; rw [bz]; rfl) (fun _ => WP.keepK7 pre2_k7 ?_) fun h => absurd h (by decide)))
  -- the first accumulator into its slot, for the sum
  have rb : Wide.Rd par0 Sum4.geoS base b := ⟨⟨Rb.scr, Rb.r10⟩, fun i hi => Rb.k i hi⟩
  have hH : ∀ h < 2, Holds 0 8 (view Sum4.geoS base h b) (Sum4.K4 8 102) (cX 1 (fin s.mem T B h (st h)).1 0 0 0 0) := fun h hh i hi => by
    have hi : i < 4 := hi
    have H := holds_sum Rb.scr.rdi (fun i hi => ⟨by simp [mK0]; omega, rfl⟩) (Hb h hh) i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simpa only [vals, cX, List.getD_cons_zero, List.getD_cons_succ, Fin.mul_one] using H
  rw [show pre2 = part2 8 Sum4.geoS.n Sum4.geoS.w ++ [.mov32 .rcx (.imm 1)] from rfl, WP.block_append_iff]
  refine WP.mono_syms (Sum4.part4_ok Sum4.wokS Sum4.sokS (by decide) rb hH) fun c ⟨⟨kc, Uc⟩, Hc⟩ sc => ?_
  refine WP.mono_syms (movRcx1_ok c) fun c' ⟨⟨c1, cm⟩, kc'⟩ sc' => ?_
  intro ck7
  have Ubc : Unch base [(2240, 1056)] b.mem c'.mem := by rw [cm]; exact Uc
  have kbc : KeepRegs [.rcx] b c' := (kc.mono (by decide)).trans kc'
  have Rc : Rd4 base c' := Rb.next kbc (by decide) Ubc (by decide)
  have Mc : Wide.Mks geo4 base (fun _ => false) c'.mem := Mks.next Mb Ubc (by decide)
  have Hs : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h c') dK0s (dv4 (fin s.mem T B h (st h)).1) := fun h hh => by
    refine holdsu_le (holdsu_views Rb.scr.rdi Rc.scr.rdi Ubc (by decide) (by decide) hh (Hb h hh)) (by decide) fun i hi => ?_
    have hi : i < 4 := hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
  -- the doubling, once
  refine WP.seq (WP.keepK7 dblLoop_k7 (WP.mono_syms (dblLoop1_ok Rc Mc c1 Hs) fun d ⟨kd, Ud, sd, Hd⟩ _ => ?_))
  intro dk7
  have dp : d.kreg .k7 = BitVec.ofNat 64 2 := by rw [dk7, ck7]; exact bp
  refine WP.seq (WP.mono_syms (passRd_ok d (i := 2) (N := 1) (by decide) (by decide) dp) fun e ⟨⟨ez, em, ep⟩, ke⟩ se => ?_)
  refine WP.ite true (by show e.zf.map (!·) = _; rw [ez]; rfl) (fun _ => WP.block_nil ?_) fun h => absurd h (by decide)
  refine WP.mono_syms (passChk_ok e (c := 2) (by decide) (by rw [ep]; exact dp)) fun t ⟨⟨tz, tm, _⟩, kt⟩ st' => ?_
  have kdt : KeepRegs [.rax] d t := ke.trans kt
  have kst : KeepRegs stepR s t := (((kv.trans (ka.mono (by decide))).trans (kb.mono (by decide))).trans
    ((kbc.mono (by decide)).trans (kd.mono (by decide)))).trans (kdt.mono (by decide))
  have Uct : Unch base [(4096, 3072)] c'.mem t.mem := by rw [tm, em]; exact Ud
  have trdi : t.gpr .rdi = base := by rw [kdt.gpr _ (by decide), kd.gpr _ (by decide)]; exact Rc.scr.rdi
  refine ⟨by show t.zf.map (!·) = _; rw [tz]; rfl, Rc.next ((kd.mono (by decide)).trans (kdt.mono (by decide)) : KeepRegs [.rax, .rcx] c' t) (by decide) Uct (by decide),
    kst, ((((Uv.trans Ua).trans Uab).trans Ubc).trans Uct).cover (by decide), by rw [st', se, sd, sc', sc, sb, sa', sv'], fun h hh => ?_, fun i hi => ?_⟩
  · exact holdsu_keep (s := view geo4 base h d) (t := view geo4 base h t) (show d.gpr .rdi = base by rw [kd.gpr _ (by decide)]; exact Rc.scr.rdi) trdi (W := [])
      (by show Unch base [] (nmem geo4 base h d.mem) (nmem geo4 base h t.mem); rw [tm, em]; exact Unch.refl _ _ _) (lo := 160) (hi := 200) (by simp) (by decide)
      (by decide) (Hd h hh)
  · have Uct' : Unch base [(4096, 3072)] c.mem t.mem := by rw [← cm]; exact Uct
    have crdi : c.gpr .rdi = base := by rw [kc.gpr _ (by decide)]; exact Rb.scr.rdi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      exact hd_unch crdi trdi Uct' (by decide) (fun w hw j hj => by simp only [List.mem_singleton] at hw; subst hw; simp [Wide.uK]; omega) (Hc _ (by decide))

theorem passes_ok {B : Nat} {s : State} (I : SInv base T (XB B 2) s) (h2 : Bits2 B base s.mem) (hb : s.gpr .rbx = BitVec.ofNat 64 1)
    (hp : s.kreg .k7 = BitVec.ofNat 64 0) {st : Nat → OddComb.J3 p × (Fin p × Fin p) × (Fin p × Fin p)}
    (hH : ∀ h < 2, Holdsu U8 0 8 (view geo4 base h s) mK0 (vals (st h).1 (st h).2.1 (st h).2.2)) :
    WP isa passes.inline s (PF (base := base) (T := T) s B st) := by
  rw [passes_eq]
  refine WP.loop (M := isa) (Inv := fun (m : Nat) (t : State) => (m = 2 ∧ t = s) ∨ (m = 1 ∧ Q2 (base := base) (T := T) s B st t)) ?_ 2 s (Or.inl ⟨rfl, rfl⟩)
  intro m t hI
  rcases hI with ⟨rfl, rfl⟩ | ⟨rfl, Q⟩
  · exact WP.mono (pass1_ok I h2 hb hp hH) fun u ⟨ue, Qu⟩ => Or.inr ⟨ue, 1, by decide, Or.inr ⟨rfl, Qu⟩⟩
  · exact WP.mono (pass2_ok I.tab Q) fun u ⟨ue, Fu⟩ => Or.inl ⟨ue, Fu⟩

end

/-! ## The set-up -/

section
variable {base : Addr}

theorem c0_lt : P384.HComb.c0 < 2 ^ (64 * 6) := by decide +kernel
theorem pow_c : 2 * 2 ^ (64 * 6) ≤ 2 ^ (64 * (6 + 1)) := by decide +kernel
theorem c0_lt7 : P384.HComb.c0 < 2 ^ (64 * (6 + 1)) := by decide +kernel
theorem k_c0 {w : Nat} (hw : w < 2 ^ (64 * 6)) : w + P384.HComb.c0 < 2 ^ (64 * (6 + 1)) := by
  have h1 := c0_lt
  have h2 := pow_c
  generalize 2 ^ (64 * 6) = P at *
  generalize 2 ^ (64 * (6 + 1)) = Q at *
  omega

theorem ptr4_ok (s : State) : WP isa (.block [.mov .r10 (.reg .rdi), .alu .add .r10 (.imm (BitVec.ofNat 32 P384.Comb.KC))]) s fun t =>
    (t.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 3296 ∧ t.mem = s.mem) ∧ KeepRegs [.r10] s t := by
  refine wpk _ ?_ rfl
  have i1 : (BitVec.ofNat 32 P384.Comb.KC).signExtend 64 = BitVec.ofNat 64 3296 := by decide
  xrun [i1]

theorem xorRbx_ok (s : State) : WP isa (.block [.alu32 .xor .rbx (.reg .rbx), .kxorw .k7 .k7 .k7]) s fun t =>
    (t.gpr .rbx = BitVec.ofNat 64 0 ∧ t.kreg .k7 = BitVec.ofNat 64 0 ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  xrun [setK_kreg4, setK_gpr4, setK_mem4, BitVec.xor_self, kmovw0]

/-- Words from a number. -/
theorem words_of {m : Mem} {o n x : Nat} (h : wordsVal m base o n = x) {i : Nat} (hi : i < n) :
    Mont.word m base (o + 8 * i) = BitVec.ofNat 64 (x / 2 ^ (64 * i) % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [← wordsVal_word (o := o) hi, h, BitVec.toNat_ofNat, Nat.mod_mod]

/-- What the set-up writes. -/
def initW : List (Nat × Nat) := [(2240, 768), (3296, 240), (3600, 96), (3696, 64), (3968, 56), (7168, 448), (7680, 64), (7936, 8), (8112, 64)]

theorem init4_ok {s : State} (hs : Scr s base 8192) :
    WP isa init4 s fun t => Rd4 base t ∧ Bits4 (XB (wordsVal s.mem base 1552 6 + P384.HComb.c0) 2) base t.mem ∧
      Bits2 (wordsVal s.mem base 1552 6 + P384.HComb.c0) base t.mem ∧ (∀ k < 8, t.mem.readW (base + BitVec.ofNat 64 (SG4 + 8 * k)) 64 = 0) ∧
      t.kreg .k7 = BitVec.ofNat 64 0 ∧ Wide.RhoM 8 8112 oneL base t.mem ∧ Wide.RhoM 8 7680 P384.Comb.riL base t.mem ∧
      t.gpr .rbx = BitVec.ofNat 64 0 ∧ KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s t ∧ Unch base initW s.mem t.mem := by
  have hn := hs.nowrap
  unfold init4
  refine WP.seq (WP.mono (addConst_ok hs (n := 6) (src := 1552) (dst := 3968) (c := P384.HComb.c0) (by decide) (by decide) (by decide) (Or.inl (by decide))
    c0_lt7 (k_c0 (wordsVal_lt s.mem base 1552 6)))
    fun a ⟨av, ka, Oa⟩ => ?_)
  have ha := hs.of_keepRegs ka (by decide)
  refine WP.seq (WP.mono (bits_ok ha (n := 7) (src := 3968) (dst := 7168) (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))) fun b ⟨bv, kb, Ob⟩ => ?_)
  rw [av] at bv
  have hb := ha.of_keepRegs kb (by decide)
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (retable_ok hb (sh := 2) (B := wordsVal s.mem base 1552 6 + P384.HComb.c0) (by decide) fun q hq => bv q (by omega)) fun c ⟨kc, Uc, Bc⟩ => ?_
  have hc := hb.of_keepRegs kc (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hc (n := 8) (o := RI4) (x := P384.limbWords P384.rInv) (by decide) (by decide +kernel)) fun d ⟨dv, kd, Od⟩ => ?_
  have hd := hc.of_keepRegs kd (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hd (n := 30) (o := P384.Comb.KC) (x := P384.knum) (by decide) (by decide +kernel)) fun e ⟨ev, ke, Oe⟩ => ?_
  have he := hd.of_keepRegs ke (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (ptr4_ok e) fun f ⟨⟨f10, fm⟩, kf⟩ => ?_
  have hf := he.of_keepRegs kf (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hf (n := 12) (o := P384.Comb.KC + P384.KR) (x := kRowsNum) (by decide) (by decide +kernel)) fun g ⟨gv, kg, Og⟩ => ?_
  have hg := hf.of_keepRegs kg (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hg (n := 8) (o := SG4) (x := 0) (by decide) (by decide)) fun g2 ⟨g2v, kg2, Og2⟩ => ?_
  have hg2 := hg.of_keepRegs kg2 (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (setConst_ok hg2 (n := 8) (o := ONE) (x := 1) (by decide) (by decide)) fun g3 ⟨g3v, kg3, Og3⟩ => ?_
  refine WP.mono (xorRbx_ok g3) fun t ⟨⟨tb, tp, tm⟩, kt⟩ => ?_
  have Ugt : Unch base [(7936, 8), (3696, 64), (8112, 64)] g.mem t.mem := by
    rw [tm]; exact (Og2.unch.trans Og3.unch).cover (by decide)
  have Uet : Unch base [(3600, 96), (7936, 8), (3696, 64), (8112, 64)] e.mem t.mem := by rw [← fm]; exact Og.unch.trans Ugt
  have Uct : Unch base [(7680, 64), (3296, 240), (3600, 96), (7936, 8), (3696, 64), (8112, 64)] c.mem t.mem := (Od.unch.trans Oe.unch).trans Uet
  have Ubt : Unch base ((2240, 768) :: [(7680, 64), (3296, 240), (3600, 96), (7936, 8), (3696, 64), (8112, 64)]) b.mem t.mem := Uc.trans Uct
  have K : KeepRegs [.rax, .rcx, .rdx, .r8, .r10, .rbx] s t :=
    ((((ka.mono (by decide)).trans (kb.mono (by decide))).trans ((kc.mono (by decide)).trans (kd.mono (by decide)))).trans
      (((ke.mono (by decide)).trans (kf.mono (by decide))).trans (kg.mono (by decide)))).trans
      (((kg2.mono (by decide)).trans (kg3.mono (by decide))).trans (kt.mono (by decide)))
  have t10 : t.gpr .r10 = base + BitVec.ofNat 64 3296 := by
    rw [kt.gpr _ (by decide), kg3.gpr _ (by decide), kg2.gpr _ (by decide), kg.gpr _ (by decide), f10, he.rdi]
  refine ⟨⟨⟨hs.of_keepRegs K (by decide), t10⟩, fun i hi => ?_, fun i hi => ?_⟩, fun q hq => ?_, fun q hq => ?_, fun k hk => ?_, tp, fun i hi => ?_, fun i hi => ?_,
    tb, K, ((((Oa.unch.trans Ob.unch).trans Uc).trans Uct)).cover (by decide)⟩
  · rw [Uet.word (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with h | h | h | h <;> subst h <;> (dsimp only; omega)) (by omega), show (3296 : Nat) + 8 * i = P384.Comb.KC + 8 * i from rfl, words_of ev hi]
    exact congrArg _ ((by decide +kernel : ∀ i < 30, P384.knum / 2 ^ (64 * i) % 2 ^ 64 = VG.Proof.Fe48.X86_64.P384.kwLit.getD i 0) i hi)
  · rw [Ugt.word (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with h | h | h <;> subst h <;> (dsimp only; omega)) (by omega)]
    have := words_of (base := base) gv hi
    rw [show P384.Comb.KC + P384.KR + 8 * i = 3600 + 8 * i from rfl] at this
    rw [this]
    exact congrArg _ ((by decide +kernel : ∀ i < 12, kRowsNum / 2 ^ (64 * i) % 2 ^ 64 = P384.krows.getD i 0) i hi)
  · rw [ubt Uct (by omega) fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with h | h | h | h | h | h <;> subst h <;> (dsimp only; omega)]
    exact Bc q hq
  · rw [ubt Ubt (by omega) fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with h | h | h | h | h | h | h <;> subst h <;> (dsimp only; omega)]
    exact bv q (by omega)
  · show Mont.word t.mem base (SG4 + 8 * k) = 0
    rw [tm, Og3.unch.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only [SG4, ONE]; omega) (by unfold SG4; omega), words_of g2v hk]
    simp
  · show Mont.word t.mem base (8112 + 8 * i) = _
    have := words_of (base := base) g3v hi
    rw [show ONE + 8 * i = 8112 + 8 * i from rfl] at this
    rw [tm, this]
    exact congrArg _ ((by decide : ∀ i < 8, 1 / 2 ^ (64 * i) % 2 ^ 64 = oneL i) i hi)
  · rw [Uet.word (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with h | h | h | h <;> subst h <;> (dsimp only; omega)) (by omega),
      (Oe.unch.word (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; dsimp only [P384.Comb.KC]; omega) (by omega) : Mont.word e.mem base (7680 + 8 * i) = _),
      show (7680 : Nat) + 8 * i = RI4 + 8 * i from rfl, words_of dv hi]
    exact congrArg _ ((by decide +kernel : ∀ i < 8, P384.limbWords P384.rInv / 2 ^ (64 * i) % 2 ^ 64 = P384.Comb.riL i) i hi)
end

end VG.Proof.Fe48.X86_64.P384.HComb4
