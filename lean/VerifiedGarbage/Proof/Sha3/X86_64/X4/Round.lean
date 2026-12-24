module

public import VerifiedGarbage.Proof.Sha3.X86_64.X4.Wp
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Sha3.X86_64.Permute
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.Sha3.Lanes
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.AddrArith

/-!
# Keccak-f[1600] four times at once on x86-64: the states in memory

The four interleaved states (`Lanes4`), 256-bit loads and stores of their
lanes, and the transpose of the output (`unzip4_ok`).
-/

@[expose] public section

namespace VG.Proof.Sha3.X86_64.X4

open VG VG.X86_64 VG.Impl.Sha3.X86_64.X4
open VG.Impl.Sha3.X86_64 (at_)
open VG.Proof.Sha3 (C D B out rotl outState)
open VG.Impl.Sha3 (piSrc rhoOff)
open VG.Proof.Sha3.X86_64 (ea_at wp_mov wp_movm wp_store wp_addi wp_cmp wp_nil)

abbrev KState := Spec.Sha3.State
abbrev Lane := Spec.Sha3.Lane

/-! ## The four states in memory -/

/-- Lane `i` of state `k` of the four at `p`. -/
abbrev la (p : Addr) (i k : Nat) : Addr := p + BitVec.ofNat 64 (32 * i + 8 * k)

/-- The four states at `p` hold `A 0`, …, `A 3`. -/
def Lanes4 (m : Mem) (p : Addr) (A : Nat → KState) : Prop :=
  ∀ i < 25, ∀ k < 4, m.readW (la p i k) 64 = (A k)[i]!

theorem la_eq (p : Addr) (i k : Nat) :
    p + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 (8 * k) = la p i k := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem la_contains (p : Addr) {i k : Nat} (hi : i < 25) (hk : k < 4) :
    (⟨p, 800⟩ : Region).Contains (la p i k) (64 / 8) :=
  Offset.contains_base p (by omega_arith) (by omega_arith)

theorem not_eq_xor (v : Lane) : ~~~v = v ^^^ 0xffffffffffffffff := by
  rw [BitVec.xor_comm]; rfl

/-- The 64-bit element `k` of a 256-bit write, read back. -/
theorem readW_write256 (m : Mem) (a : Addr) (v : BitVec 256) {k : Nat} (hk : k < 4) :
    (m.writeW a v).readW (a + BitVec.ofNat 64 (8 * k)) 64 = v.extractLsb' (64 * k) 64 := by
  have e := readW_writeW_inside m a v (k := 8 * k) (n := 8) (by omega_arith) (by decide)
  rw [show 8 * (8 * k) = 64 * k by omega_arith] at e
  exact e

/-! ## The transpose of the output (`unzip4`) -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- A load of 32 bytes and an operation of it with `a`, on each lane. -/
theorem wp_vbl {op : VBinOp} {d a : XReg} {m : MemOp} {p : Addr} (hp : s.ea m = p)
    (hin : InRegions (s.rd ++ s.wr) p 32)
    (k : ∀ s', VUpd s s' d (fun i => qword (op.sse.eval (s.lane a (i / 2)) ((s.mem.readW p 256).extractLsb' (128 * (i / 2)) 128)) (i % 2)) →
      WP isa (.block is) s' Q) :
    WP isa (.block (.vbinLoad op .l256 d a m :: is)) s Q := by
  refine WP.cons (s' := s.setV .l256 d (op.sse.eval (s.lane a 0) ((s.mem.readW p 256).extractLsb' 0 128))
    (op.sse.eval (s.lane a 1) ((s.mem.readW p 256).extractLsb' 128 128)))
    (by simp only [reduceExec, hp, State.load256, hin, ite_true, Option.map_some])
    (k _ ⟨fun i hi => ?_, fun r hr i _ => ?_, by simp, by simp, by simp, by simp, rfl⟩)
  · simp only [q4, State.lane_setV256, ite_true]
    rcases cases4 hi with rfl | rfl | rfl | rfl <;> rfl
  · simp only [q4, State.lane_setV256, ite_eq_right hr]

theorem qword_load (m : Mem) (p : Addr) {i : Nat} (hi : i < 4) :
    qword ((m.readW p 256).extractLsb' (128 * (i / 2)) 128) (i % 2) = m.readW (p + BitVec.ofNat 64 (8 * i)) 64 := by
  rw [qword, extract_extract _ _ _ _ _ (by omega_arith), show 128 * (i / 2) + 64 * (i % 2) = 8 * (8 * i) by omega_arith]
  exact readW_extract _ _ (k := 8 * i) (n := 8) (by omega_arith)

/-- `vpunpcklqdq`: the even quadwords of the two, alternately. -/
theorem wp_vlo {d a : XReg} {m : MemOp} {p : Addr} (hp : s.ea m = p) (hin : InRegions (s.rd ++ s.wr) p 32)
    (k : ∀ s', VUpd s s' d (fun i => if i % 2 = 0 then q4 s a i else s.mem.readW (p + BitVec.ofNat 64 (8 * (i - 1))) 64) →
      WP isa (.block is) s' Q) :
    WP isa (.block (.vbinLoad .vpunpcklqdq .l256 d a m :: is)) s Q :=
  wp_vbl hp hin fun s' u => k s' ⟨fun i hi => by
    rw [u.val i hi]
    simp only [reduceVBinOpSse, reduceXBinOpEval]
    rcases cases4 hi with rfl | rfl | rfl | rfl
    · exact qword_app0 _ _
    · exact (qword_app1 _ _).trans (qword_load _ _ (i := 0) (by decide))
    · exact qword_app0 _ _
    · exact (qword_app1 _ _).trans (qword_load _ _ (i := 2) (by decide)), u.other, u.gpr, u.mem, u.rd, u.wr, u.syms⟩

/-- `vpunpckhqdq`: the odd quadwords of the two, alternately. -/
theorem wp_vhi {d a : XReg} {m : MemOp} {p : Addr} (hp : s.ea m = p) (hin : InRegions (s.rd ++ s.wr) p 32)
    (k : ∀ s', VUpd s s' d (fun i => if i % 2 = 0 then q4 s a (i + 1) else s.mem.readW (p + BitVec.ofNat 64 (8 * i)) 64) →
      WP isa (.block is) s' Q) :
    WP isa (.block (.vbinLoad .vpunpckhqdq .l256 d a m :: is)) s Q :=
  wp_vbl hp hin fun s' u => k s' ⟨fun i hi => by
    rw [u.val i hi]
    simp only [reduceVBinOpSse, reduceXBinOpEval]
    rcases cases4 hi with rfl | rfl | rfl | rfl
    · exact qword_app0 _ _
    · exact (qword_app1 _ _).trans (qword_load _ _ (i := 1) (by decide))
    · exact qword_app0 _ _
    · exact (qword_app1 _ _).trans (qword_load _ _ (i := 3) (by decide)), u.other, u.gpr, u.mem, u.rd, u.wr, u.syms⟩

/-- `vperm2i128` of the low halves of the two. -/
theorem wp_vp20 {d a b : XReg}
    (k : ∀ s', VUpd s s' d (fun i => if i < 2 then q4 s a i else q4 s b (i - 2)) → WP isa (.block is) s' Q) :
    WP isa (.block (.vop (.vperm2i128 d a b 0x20) :: is)) s Q := by
  refine WP.cons rfl (k _ ⟨fun i hi => ?_, fun r hr i _ => ?_, VOp.exec_gpr _ _, VOp.exec_mem _ _,
    VOp.exec_rd _ _, VOp.exec_wr _ _, VOp.exec_syms _ _⟩)
  · simp only [VOp.exec, q4, State.lane_setV256, ite_true]
    rcases cases4 hi with rfl | rfl | rfl | rfl <;> rfl
  · simp only [VOp.exec, q4, State.lane_setV256, ite_eq_right hr]

/-- `vperm2i128` of the high halves of the two. -/
theorem wp_vp31 {d a b : XReg}
    (k : ∀ s', VUpd s s' d (fun i => if i < 2 then q4 s a (i + 2) else q4 s b i) → WP isa (.block is) s' Q) :
    WP isa (.block (.vop (.vperm2i128 d a b 0x31) :: is)) s Q := by
  refine WP.cons rfl (k _ ⟨fun i hi => ?_, fun r hr i _ => ?_, VOp.exec_gpr _ _, VOp.exec_mem _ _,
    VOp.exec_rd _ _, VOp.exec_wr _ _, VOp.exec_syms _ _⟩)
  · simp only [VOp.exec, q4, State.lane_setV256, ite_true]
    rcases cases4 hi with rfl | rfl | rfl | rfl <;> rfl
  · simp only [VOp.exec, q4, State.lane_setV256, ite_eq_right hr]

end

/-- Quadword `i` of the output of state `k`, at `D + e + st k`. -/
abbrev ua (D : Addr) (e st k i : Nat) : Addr := D + BitVec.ofNat 64 (e + (st * k + 8 * i))

/-- Where `unzip4` writes `L` lanes of each state. -/
def unzipR (D : Addr) (e st L : Nat) : List Region := (List.range 4).map fun k => ⟨D + BitVec.ofNat 64 (e + st * k), 8 * L⟩

/-- During `unzip4`, with the quadwords `W` of the lanes `S` written. -/
structure Unz (s₀ : State) (D : Addr) (e st L : Nat) (S : Nat → Nat → BitVec 64) (W : Nat → Nat → Prop) (s : State) : Prop where
  gpr : ∀ r, r ≠ .rax → s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  fr : Frame (unzipR D e st L) s₀.mem s.mem
  out : ∀ k < 4, ∀ i < L, W k i → s.mem.readW (ua D e st k i) 64 = S k i

theorem contains_quad {R : Region} {a : Addr} (h : R.Contains a 32) {k : Nat} (hk : k < 4) : R.Contains (a + BitVec.ofNat 64 (8 * k)) 8 := by
  unfold Region.Contains at h ⊢
  bv_omega

/-- What `unzip4` needs: rows of the lanes `S` at `P + f` to read, and its output to write, apart from them. -/
structure UnzPre (s₀ : State) (P D : Addr) (f e st L : Nat) (S : Nat → Nat → BitVec 64) : Prop where
  src : ∀ i < L, ∀ k < 4, s₀.mem.readW (P + BitVec.ofNat 64 (f + (32 * i + 8 * k))) 64 = S k i
  rin : ∀ i < L, InRegions (s₀.rd ++ s₀.wr) (P + BitVec.ofNat 64 (f + 32 * i)) 32
  win : ∀ k < 4, ∀ a n, a + n ≤ 8 * L → InRegions s₀.wr (D + BitVec.ofNat 64 (e + (st * k + a))) n
  dis : ∀ r ∈ unzipR D e st L, Region.Disjoint ⟨P + BitVec.ofNat 64 f, 32 * L⟩ r
  le : 8 * L ≤ st
  lt : e + 4 * st < 2 ^ 63
  fl : f + 32 * L < 2 ^ 63

section
variable {s₀ : State} {P D : Addr} {f e st L : Nat} {S : Nat → Nat → BitVec 64} {W : Nat → Nat → Prop}

/-- A byte of the output. -/
theorem Unz.byte {s : State} (h : Unz s₀ D e st L S W s) {k q : Nat} (hk : k < 4) (hq : q < 8 * L) (hw : W k (q / 8)) :
    s.mem (D + BitVec.ofNat 64 (e + (st * k + q))) = (S k (q / 8)).extractLsb' (8 * (q % 8)) 8 := by
  rw [← h.out k hk (q / 8) (by omega_arith) hw, byte_readW _ _ (by omega_arith), Offset.add_add,
    show e + (st * k + 8 * (q / 8)) + q % 8 = e + (st * k + q) by omega_arith]

/-- A byte apart from the output. -/
theorem Unz.old {s : State} (h : Unz s₀ D e st L S W s) (hl : 8 * L ≤ st) (ht : e + 4 * st < 2 ^ 63) {a : Nat} (ha : a < 2 ^ 63)
    (hd : ∀ k < 4, a < e + st * k ∨ e + st * k + 8 * L ≤ a) : s.mem (D + BitVec.ofNat 64 a) = s₀.mem (D + BitVec.ofNat 64 a) := by
  have := h.fr.bytes (R := ⟨D + BitVec.ofNat 64 a, 1⟩) (fun r hr => ?_) (show 1 ≤ 2 ^ 64 by decide) (i := 0) (show 0 < 1 by decide)
  · rwa [BitVec.add_zero] at this
  · simp only [unzipR, List.mem_map, List.mem_range] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    have h4 : st * k ≤ st * 3 := Nat.mul_le_mul_left _ (by omega_arith)
    exact Offset.disjoint _ (by have := hd k hk; omega_arith) (by omega_arith) (by omega_arith)

theorem UnzPre.read (h : UnzPre s₀ P D f e st L S) {s : State} (hu : Unz s₀ D e st L S W s) {i k : Nat} (hi : i < L) (hk : k < 4) :
    s.mem.readW (P + BitVec.ofNat 64 (f + 32 * i) + BitVec.ofNat 64 (8 * k)) 64 = S k i := by
  rw [Offset.add_add, show f + 32 * i + 8 * k = f + (32 * i + 8 * k) by omega_arith, hu.fr.readW (r := ⟨P + BitVec.ofNat 64 f, 32 * L⟩) (by
    exact Offset.contains _ (by omega_arith) (by omega_arith) (by have := h.fl; omega_arith)) h.dis (by decide)]
  exact h.src i hi k hk

/-- A write of `n` quadwords of state `k`, from lane `i`. -/
theorem Unz.write (hp : UnzPre s₀ P D f e st L S) {s s' : State} (h : Unz s₀ D e st L S W s) {k i n : Nat} (hk : k < 4) (hi : i + n ≤ L)
    {v : BitVec (8 * (8 * n))} (hm : s'.mem = s.mem.writeW (ua D e st k i) v)
    (hv : ∀ j < n, s'.mem.readW (ua D e st k i + BitVec.ofNat 64 (8 * j)) 64 = S k (i + j))
    (hg : ∀ r, r ≠ .rax → s'.gpr r = s.gpr r) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) :
    Unz s₀ D e st L S (fun k' i' => W k' i' ∨ k' = k ∧ i ≤ i' ∧ i' < i + n) s' := by
  have hl := hp.le
  have ht := hp.lt
  have h4 : st * k ≤ st * 3 := Nat.mul_le_mul_left _ (by omega_arith)
  have hw : 8 * (8 * n) / 8 = 8 * n := by omega_arith
  refine ⟨fun r hr => (hg r hr).trans (h.gpr r hr), hrd.trans h.rd, hwr.trans h.wr, ?_, fun k' hk' i' hi' hc => ?_⟩
  · rw [hm]
    refine h.fr.writeW (r := ⟨D + BitVec.ofNat 64 (e + st * k), 8 * L⟩) (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩) _ ?_
    rw [hw]
    exact Offset.contains _ (by omega_arith) (by omega_arith) (by omega_arith)
  · by_cases c : k' = k ∧ i ≤ i' ∧ i' < i + n
    · obtain ⟨rfl, h₁, h₂⟩ := c
      have := hv (i' - i) (by omega_arith)
      rwa [Offset.add_add, show e + (st * k' + 8 * i) + 8 * (i' - i) = e + (st * k' + 8 * i') by omega_arith,
        Nat.add_sub_cancel' h₁] at this
    · rw [hm, Mem.readW_writeW_sep ?_ (by decide), h.out k' hk' i' hi' (hc.resolve_right c)]
      rw [hw]
      refine Offset.sep _ ?_ (by have : st * k' ≤ st * 3 := Nat.mul_le_mul_left _ (by omega_arith); omega_arith) (by omega_arith)
      rcases Nat.lt_trichotomy k' k with hh | rfl | hh
      · have : st * (k' + 1) ≤ st * k := Nat.mul_le_mul_left _ hh
        rw [Nat.mul_succ] at this
        omega_arith
      · omega_arith
      · have : st * (k + 1) ≤ st * k' := Nat.mul_le_mul_left _ hh
        rw [Nat.mul_succ] at this
        omega_arith

theorem Unz.vec (hp : UnzPre s₀ P D f e st L S) {s s' : State} (h : Unz s₀ D e st L S W s) {k i : Nat} (hk : k < 4) (hi : i + 4 ≤ L)
    {y : XReg} (hm : s'.mem = s.mem.writeW (ua D e st k i) (s.ymm y)) (hy : ∀ j < 4, q4 s y j = S k (i + j))
    (hg : s'.gpr = s.gpr) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) :
    Unz s₀ D e st L S (fun k' i' => W k' i' ∨ k' = k ∧ i ≤ i' ∧ i' < i + 4) s' :=
  h.write hp hk hi (n := 4) hm (fun j hj => by rw [hm, readW_write256 _ _ _ hj, q4_ymm _ _ hj, hy j hj]) (fun _ _ => congrFun hg _) hrd hwr

theorem Unz.keepV {s s' : State} (h : Unz s₀ D e st L S W s) {d : XReg} {v : Nat → BitVec 64} (u : VUpd s s' d v) : Unz s₀ D e st L S W s' :=
  ⟨fun r hr => by rw [u.gpr]; exact h.gpr r hr, u.rd.trans h.rd, u.wr.trans h.wr, by rw [u.mem]; exact h.fr, by rw [u.mem]; exact h.out⟩

theorem Unz.mono {W' : Nat → Nat → Prop} {s : State} (h : Unz s₀ D e st L S W s) (hw : ∀ k < 4, ∀ i < L, W' k i → W k i) :
    Unz s₀ D e st L S W' s := ⟨h.gpr, h.rd, h.wr, h.fr, fun k hk i hi c => h.out k hk i hi (hw k hk i hi c)⟩

variable {p d : Reg} {so o : Nat} {A B : Addr}

theorem tr4_ok (hp : UnzPre s₀ P D f e st L S) (hpa : p ≠ .rax) (hda : d ≠ .rax) (hsp : ∀ x, s₀.gpr p + BitVec.ofNat 64 (so + x) = P + BitVec.ofNat 64 (f + x))
    (hdp : ∀ x, s₀.gpr d + BitVec.ofNat 64 (o + x) = D + BitVec.ofNat 64 (e + x)) {i : Nat} (hi : i + 4 ≤ L) {s : State}
    (h : Unz s₀ D e st L S (fun _ j => j < i) s) :
    WP isa (.block (tr4 p d so o st i)) s (Unz s₀ D e st L S fun _ j => j < i + 4) := by
  have ha : ∀ {W} {t : State}, Unz s₀ D e st L S W t → ∀ x, t.ea (at_ p (so + x)) = P + BitVec.ofNat 64 (f + x) := fun h x => by
    rw [ea_at, h.gpr p hpa, hsp]
  have hb : ∀ {W} {t : State}, Unz s₀ D e st L S W t → ∀ x, t.ea (at_ d (o + x)) = D + BitVec.ofNat 64 (e + x) := fun h x => by
    rw [ea_at, h.gpr d hda, hdp]
  have hr : ∀ {W} {t : State}, Unz s₀ D e st L S W t → ∀ j < L, InRegions (t.rd ++ t.wr) (P + BitVec.ofNat 64 (f + 32 * j)) 32 := fun h j hj => by
    rw [h.rd, h.wr]; exact hp.rin j hj
  have hw : ∀ {W} {t : State}, Unz s₀ D e st L S W t → ∀ k < 4, InRegions t.wr (ua D e st k i) 32 := fun h k hk => by
    rw [h.wr]; exact hp.win k hk _ _ (by omega_arith)
  refine wp_vld (ha h _) (hr h i (by omega_arith)) fun s₁ u₁ => ?_
  have h₁ := h.keepV u₁
  refine wp_vld (ha h₁ _) (hr h₁ (i + 2) (by omega_arith)) fun s₂ u₂ => ?_
  have h₂ := h₁.keepV u₂
  refine wp_vlo (ha h₂ _) (hr h₂ (i + 1) (by omega_arith)) fun s₃ u₃ => ?_
  have h₃ := h₂.keepV u₃
  refine wp_vhi (ha h₃ _) (hr h₃ (i + 1) (by omega_arith)) fun s₄ u₄ => ?_
  have h₄ := h₃.keepV u₄
  refine wp_vlo (ha h₄ _) (hr h₄ (i + 3) (by omega_arith)) fun s₅ u₅ => ?_
  have h₅ := h₄.keepV u₅
  refine wp_vhi (ha h₅ _) (hr h₅ (i + 3) (by omega_arith)) fun s₆ u₆ => ?_
  have h₆ := h₅.keepV u₆
  refine wp_vp20 fun s₇ u₇ => wp_vp31 fun s₈ u₈ => wp_vp20 fun s₉ u₉ => wp_vp31 fun t u => ?_
  have ht := (((h₆.keepV u₇).keepV u₈).keepV u₉).keepV u
  -- The registers after the reads: even and odd quadwords of rows `i`, `i + 1` and of `i + 2`, `i + 3`.
  have a0 : ∀ k < 4, q4 s₂ .xmm0 k = S k i := fun k hk => by
    rw [u₂.other _ (by decide) k hk, u₁.val k hk]; exact hp.read h (by omega_arith) hk
  have a1 : ∀ k < 4, q4 s₄ .xmm1 k = S k (i + 2) := fun k hk => by
    rw [u₄.other _ (by decide) k hk, u₃.other _ (by decide) k hk, u₂.val k hk]; exact hp.read h₁ (by omega_arith) hk
  have b2 : ∀ k < 4, q4 s₆ .xmm2 k = if k % 2 = 0 then S k i else S (k - 1) (i + 1) := fun k hk => by
    rw [u₆.other _ (by decide) k hk, u₅.other _ (by decide) k hk, u₄.other _ (by decide) k hk, u₃.val k hk, a0 k hk,
      hp.read h₂ (by omega_arith) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk)]
  have b0 : ∀ k < 4, q4 s₆ .xmm0 k = if k % 2 = 0 then S (k + 1) i else S k (i + 1) := fun k hk => by
    rw [u₆.other _ (by decide) k hk, u₅.other _ (by decide) k hk, u₄.val k hk, hp.read h₃ (by omega_arith) hk]
    split
    · rw [u₃.other _ (by decide) _ (by omega_arith), a0 _ (by omega_arith)]
    · rfl
  have b3 : ∀ k < 4, q4 s₆ .xmm3 k = if k % 2 = 0 then S k (i + 2) else S (k - 1) (i + 3) := fun k hk => by
    rw [u₆.other _ (by decide) k hk, u₅.val k hk, a1 k hk, hp.read h₄ (by omega_arith) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk)]
  have b1 : ∀ k < 4, q4 s₆ .xmm1 k = if k % 2 = 0 then S (k + 1) (i + 2) else S k (i + 3) := fun k hk => by
    rw [u₆.val k hk, hp.read h₅ (by omega_arith) hk]
    split
    · rw [u₅.other _ (by decide) _ (by omega_arith), a1 _ (by omega_arith)]
    · rfl
  have c4 : ∀ j < 4, q4 t .xmm4 j = S 0 (i + j) := fun j hj => by
    rw [u.other _ (by decide) j hj, u₉.other _ (by decide) j hj, u₈.other _ (by decide) j hj, u₇.val j hj]
    rcases cases4 hj with rfl | rfl | rfl | rfl
    · exact b2 0 (by decide)
    · exact b2 1 (by decide)
    · exact b3 0 (by decide)
    · exact b3 1 (by decide)
  have c2 : ∀ j < 4, q4 t .xmm2 j = S 2 (i + j) := fun j hj => by
    rw [u.other _ (by decide) j hj, u₉.other _ (by decide) j hj, u₈.val j hj]
    rcases cases4 hj with rfl | rfl | rfl | rfl
    · exact (u₇.other _ (by decide) 2 (by decide)).trans (b2 2 (by decide))
    · exact (u₇.other _ (by decide) 3 (by decide)).trans (b2 3 (by decide))
    · exact (u₇.other _ (by decide) 2 (by decide)).trans (b3 2 (by decide))
    · exact (u₇.other _ (by decide) 3 (by decide)).trans (b3 3 (by decide))
  have d0 : ∀ j < 4, q4 s₈ .xmm0 j = q4 s₆ .xmm0 j := fun j hj => by rw [u₈.other _ (by decide) j hj, u₇.other _ (by decide) j hj]
  have d1 : ∀ j < 4, q4 s₈ .xmm1 j = q4 s₆ .xmm1 j := fun j hj => by rw [u₈.other _ (by decide) j hj, u₇.other _ (by decide) j hj]
  have c3 : ∀ j < 4, q4 t .xmm3 j = S 1 (i + j) := fun j hj => by
    rw [u.other _ (by decide) j hj, u₉.val j hj]
    rcases cases4 hj with rfl | rfl | rfl | rfl
    · exact (d0 0 (by decide)).trans (b0 0 (by decide))
    · exact (d0 1 (by decide)).trans (b0 1 (by decide))
    · exact (d1 0 (by decide)).trans (b1 0 (by decide))
    · exact (d1 1 (by decide)).trans (b1 1 (by decide))
  have c0 : ∀ j < 4, q4 t .xmm0 j = S 3 (i + j) := fun j hj => by
    rw [u.val j hj]
    rcases cases4 hj with rfl | rfl | rfl | rfl
    · exact (u₉.other _ (by decide) 2 (by decide)).trans ((d0 2 (by decide)).trans (b0 2 (by decide)))
    · exact (u₉.other _ (by decide) 3 (by decide)).trans ((d0 3 (by decide)).trans (b0 3 (by decide)))
    · exact (u₉.other _ (by decide) 2 (by decide)).trans ((d1 2 (by decide)).trans (b1 2 (by decide)))
    · exact (u₉.other _ (by decide) 3 (by decide)).trans ((d1 3 (by decide)).trans (b1 3 (by decide)))
  refine wp_vst (hb ht _) (hw ht 0 (by decide)) fun t₁ g₁ q₁ m₁ r₁ w₁ => ?_
  have e₁ := ht.vec hp (k := 0) (by decide) hi m₁ c4 g₁ r₁ w₁
  refine wp_vst (hb e₁ _) (hw e₁ 2 (by decide)) fun t₂ g₂ q₂ m₂ r₂ w₂ => ?_
  have e₂ := e₁.vec hp (k := 2) (by decide) hi m₂ (fun j hj => (q₁ _ j).trans (c2 j hj)) g₂ r₂ w₂
  refine wp_vst (hb e₂ _) (hw e₂ 1 (by decide)) fun t₃ g₃ q₃ m₃ r₃ w₃ => ?_
  have e₃ := e₂.vec hp (k := 1) (by decide) hi m₃ (fun j hj => (q₂ _ j).trans ((q₁ _ j).trans (c3 j hj))) g₃ r₃ w₃
  refine wp_vst (hb e₃ _) (hw e₃ 3 (by decide)) fun t₄ g₄ q₄ m₄ r₄ w₄ => wp_nil ?_
  have e₄ := e₃.vec hp (k := 3) (by decide) hi m₄ (fun j hj => (q₃ _ j).trans ((q₂ _ j).trans ((q₁ _ j).trans (c0 j hj)))) g₄ r₄ w₄
  exact e₄.mono fun k hk j _ hj => by omega_arith

/-- The first `4 g + 1` lanes of each state. -/
theorem unzip4_ok {g : Nat} (hp : UnzPre s₀ P D f e st (4 * g + 1) S) (hpa : p ≠ .rax) (hda : d ≠ .rax)
    (hsp : ∀ x, s₀.gpr p + BitVec.ofNat 64 (so + x) = P + BitVec.ofNat 64 (f + x))
    (hdp : ∀ x, s₀.gpr d + BitVec.ofNat 64 (o + x) = D + BitVec.ofNat 64 (e + x)) :
    WP isa (.block (unzip4 p d so o st g)) s₀ (Unz s₀ D e st (4 * g + 1) S fun _ _ => True) := by
  unfold unzip4
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (fun j s => Unz s₀ D e st (4 * g + 1) S (fun _ i => i < 4 * j) s)
    (fun j s hj h => tr4_ok hp hpa hda hsp hdp (show 4 * j + 4 ≤ 4 * g + 1 by omega_arith) h) g (Nat.le_refl _) s₀
    ⟨fun _ _ => rfl, rfl, rfl, Frame.refl _ _, fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩) fun s₁ h₁ => ?_
  refine WP.mono (wp_range_flatMap (M := isa) (fun k s => Unz s₀ D e st (4 * g + 1) S (fun k' i => i < 4 * g ∨ k' < k) s)
    (fun k s hk h => ?_) 4 (Nat.le_refl _) s₁ (h₁.mono fun _ _ _ _ h => h.resolve_right (Nat.not_lt_zero _))) fun _ h =>
      h.mono fun _ hk _ _ _ => .inr hk
  refine wp_movm (a := P + BitVec.ofNat 64 (f + 32 * (4 * g)) + BitVec.ofNat 64 (8 * k))
    (by rw [ea_at, h.gpr p hpa, hsp, Offset.add_add, Nat.add_assoc])
    (by
      rw [h.rd, h.wr]
      obtain ⟨R, hR, c⟩ := hp.rin (4 * g) (by omega_arith)
      exact ⟨R, hR, contains_quad c hk⟩) fun s₂ u₂ => ?_
  refine wp_store (a := ua D e st k (4 * g)) (by rw [ea_at, u₂.other _ hda, h.gpr d hda, hdp])
    (by rw [u₂.wr, h.wr]; exact hp.win k hk _ _ (by omega_arith)) fun s₃ g₃ m₃ r₃ w₃ => wp_nil ?_
  have hm : s₃.mem = s.mem.writeW (ua D e st k (4 * g)) (S k (4 * g)) := by
    rw [m₃, u₂.mem, u₂.gpr, hp.read h (by omega_arith) hk]
  exact (h.write hp hk (i := 4 * g) (n := 1) (Nat.le_refl _) hm (fun j hj => by
    obtain rfl : j = 0 := by omega_arith
    rw [hm, BitVec.add_zero]
    exact Mem.readW_writeW_self64 _ _ _) (fun r hr => by rw [g₃, u₂.other r hr]) (r₃.trans u₂.rd) (w₃.trans u₂.wr)).mono
      fun k' _ i _ c => by omega_arith

end

end VG.Proof.Sha3.X86_64.X4
