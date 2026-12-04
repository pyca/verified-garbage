module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejBoundedShortCT
public import VerifiedGarbage.Proof.MlKem.X86_64.S4Wide
import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttCT
import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttLoop
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.X86_64.Decode12Avx2
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.Framework.X86_64.Words
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.RejBounded
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT

-- separate module: only a CPU with AVX2 runs this, and it costs more to check than its imports.

/-!
# ML-DSA on x86-64: `vg_mldsa_rej_bounded_poly_avx2`

The first loop of the sampler with AVX2 (`rbLoopY`). The 16 half-bytes of 8
bytes are in the words of `ymm0` (`cand_word`), the masks of those accepted in
`eax`; ML-KEM's `vputA` and `vputB` store the accepted ones of each lane at the
end of the list, which are those that the scalar code adds to it (`ac_four`).
The rest of the function is the scalar one's.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sample.RejBoundedY

open VG VG.X86_64
open VG.Proof.MlKem.X86_64
open VG.Proof.MlKem.X86_64.S4
open VG.Proof.MlKem.X86_64.D12Y (wp_vzu)
open VG.Impl.MlDsa.X86_64.Sample
open VG.Impl.MlKem.X86_64.Sample4 (setBits idxV tblName vputA vputB)
open VG.Proof.MlDsa.X86_64.Sample.RejBounded VG.Proof.MlDsa.X86_64.Sample.RejBoundedShort
open VG.Proof.MlDsa.Sample
open VG.Spec.MlDsa (H)
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.Sha3.X86_64 (WP.cons)

/-! ## The half-bytes of eight bytes -/

/-- Half-byte `k` of the bytes `b`. -/
def nb (b : Nat → Nat) (k : Nat) : Nat := if k % 2 = 0 then b (k / 2) % 16 else b (k / 2) / 16

/-- The mask of the half-bytes of 4 bytes, from byte `4 l`, that are accepted. -/
abbrev nbM (η : Nat) (b : Nat → Nat) (l : Nat) : Nat := bsum (fun i => decide (nb b (8 * l + i) < rbB η)) 8

theorem foldl_hbA (η : Nat) : ∀ (L A : List Nat), L.foldl (hbA η) A = A ++ L.filter fun b => decide (b < rbB η)
  | [], A => (List.append_nil A).symm
  | b :: L, A => by
    rw [List.foldl_cons, foldl_hbA η L, hbA, List.filter_cons]
    by_cases h : b < rbB η
    · rw [ifp h, ifp (decide_eq_true h), List.append_assoc]; rfl
    · rw [ifn h, ifn (by simp [h])]

/-- Four bytes add their accepted half-bytes to the list. -/
theorem ac_four {σ : State} {t l : Nat} {b : Nat → Nat} (hl : l < 2) (hb : ∀ k < 8, b k = (Zb σ (t + k)).toNat) :
    Ac σ (t + 4 * l + 4) = Ac σ (t + 4 * l) ++ (setBits (nbM (etaOf σ) b l)).map fun i => nb b (8 * l + i) := by
  have e : ((List.range 8).map fun i => nb b (8 * l + i)) =
      [(Zb σ (t + 4 * l)).toNat % 16, (Zb σ (t + 4 * l)).toNat / 16, (Zb σ (t + 4 * l + 1)).toNat % 16,
        (Zb σ (t + 4 * l + 1)).toNat / 16, (Zb σ (t + 4 * l + 2)).toNat % 16, (Zb σ (t + 4 * l + 2)).toNat / 16,
        (Zb σ (t + 4 * l + 3)).toNat % 16, (Zb σ (t + 4 * l + 3)).toNat / 16] := by
    have h : ∀ j < 4, b (4 * l + j) = (Zb σ (t + 4 * l + j)).toNat := fun j hj => by
      rw [hb _ (by omega_using [hl, hj]), Nat.add_assoc]
    have h0 := h 0 (by decide)
    rw [Nat.add_zero, Nat.add_zero] at h0
    rw [← h0, ← h 1 (by decide), ← h 2 (by decide), ← h 3 (by decide)]
    rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl <;> rfl
  rw [setBits_bsum, show (fun i => decide (nb b (8 * l + i) < rbB (etaOf σ))) =
    (fun c => decide (c < rbB (etaOf σ))) ∘ fun i => nb b (8 * l + i) from rfl, ← List.filter_map, e, ← foldl_hbA]
  rw [show t + 4 * l + 4 = t + 4 * l + 3 + 1 from rfl, ac_succ, ac_succ σ (t + 4 * l + 2), ac_succ σ (t + 4 * l + 1), ac_succ σ (t + 4 * l)]
  rfl

/-- The words of `V` that the mask has, to the end of the list. -/
theorem wds_put {m : Mem} {p : Addr} {A : List Nat} (h : Wds m p A) (hA : A.length < 1024) {V : BitVec 128} (M : Nat)
    {f : Nat → Nat} (hf : ∀ i < 8, (word V i).toNat = f i) :
    Wds (m.writeW (p + BitVec.ofNat 64 (2 * A.length)) (compV V M)) p (A ++ (setBits M).map f) := by
  intro i hi
  have h8 := setBits_length_le M
  rw [List.length_append, List.length_map] at hi
  by_cases hi' : i < A.length
  · rw [Mem.readW_writeW_sep (Offset.sep _ (by omega_using [hi']) (by omega_using [hi', hA]) (by omega_using [hA])) (by decide),
      List.getD_eq_getElem?_getD, List.getElem?_append_left hi', ← List.getD_eq_getElem?_getD]
    exact h i hi'
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi')
    have hc : c < (setBits M).length := by omega_using [hi]
    have e : p + BitVec.ofNat 64 (2 * (A.length + c)) = p + BitVec.ofNat 64 (2 * A.length) + BitVec.ofNat 64 (2 * c) := by
      rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
    rw [e, show (16 : Nat) = 8 * 2 from rfl, readW_writeW_inside _ _ _ (by omega_using [hc, h8]) (by decide),
      show 8 * (2 * c) = 16 * c by omega_using []]
    show word (compV V M) c = _
    have eg : (A ++ (setBits M).map f).getD (A.length + c) 0 = f ((setBits M).getD c 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
      rfl
    rw [pshufb_idxV _ hc, eg, ← hf _ (setBits_lt hc)]
    exact (BitVec.ofNat_toNat 16 _ |>.trans (BitVec.setWidth_eq _)).symm

/-! ## The constants -/

def shufN (l : Nat) : BitVec 128 :=
  if l = 0 then 0x80038003800280028001800180008000#128 else 0x80078007800680068005800580048004#128

def n15 : BitVec 128 := 0x000F000F000F000F000F000F000F000F#128

def bnd (η : Nat) : BitVec 128 := if η = 2 then n15 else 0x00090009000900090009000900090009#128

/-- The constants of the loop. -/
structure YC (η : Nat) (s : State) : Prop where
  c8 : ∀ l < 2, s.lane .xmm8 l = shufN l
  c9 : ∀ l < 2, s.lane .xmm9 l = n15
  c10 : ∀ l < 2, s.lane .xmm10 l = bnd η
  r11 : s.gpr .r11 = s.syms tblName

theorem YC.of {η : Nat} {s s' : State} (h : YC η s) (hl : ∀ r ∈ [XReg.xmm8, .xmm9, .xmm10], ∀ l < 2, s'.lane r l = s.lane r l)
    (hr : s'.gpr .r11 = s.gpr .r11) (hs : s'.syms = s.syms) : YC η s' :=
  ⟨fun l h' => by rw [hl _ (by decide) l h', h.c8 l h'], fun l h' => by rw [hl _ (by decide) l h', h.c9 l h'],
    fun l h' => by rw [hl _ (by decide) l h', h.c10 l h'], by rw [hr, hs, h.r11]⟩

theorem consts_ok {η : Nat} (hη : η = 2 ∨ η = 4) (s : State) :
    WP isa (.block (rbConstsY η)) s fun s' => YC η s' ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      ∀ r, r ≠ .r11 → s'.gpr r = s.gpr r := by
  have ea : ∀ (st : State) (d : Nat), d < 2 ^ 31 → st.gpr .r11 = st.syms rbTblName →
      (st.ea (Impl.MlKem.X86_64.at_ .r11 d) - st.syms rbTblName).toNat = d := fun st d hd hst => by
    rw [ea_at, hst, Offset.add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hd])]
  have hrow : rbRow η < 2 ^ 31 ∧ ∃ o, rbRow η = 8 * o ∧ o + 4 ≤ rbTblY.length ∧ (∀ l < 2, (if l = 0 then
      rbTblY.getD (o + 1) 0 ++ rbTblY.getD o 0 else rbTblY.getD (o + 3) 0 ++ rbTblY.getD (o + 2) 0) = bnd η) := by
    rcases hη with rfl | rfl
    · exact ⟨by decide, 4, rfl, by decide, by decide⟩
    · exact ⟨by decide, 8, rfl, by decide, by decide⟩
  obtain ⟨hr1, o, hr2, ho, hrv⟩ := hrow
  refine WP.cons (s' := s.setReg .r11 (s.syms rbTblName)) rfl ?_
  have u0 := GUpd.setReg s .r11 (s.syms rbTblName)
  generalize s.setReg .r11 (s.syms rbTblName) = s0 at u0 ⊢
  have t0 : s0.gpr .r11 = s0.syms rbTblName := by rw [u0.gpr, u0.syms]
  refine wp_vtbl (o := 0) t0 (ea _ _ (by decide) t0) (by decide) fun s1 u1 => ?_
  have t1 : s1.gpr .r11 = s1.syms rbTblName := by rw [u1.gpr, u1.syms, t0]
  refine wp_vtbl (o := 4) t1 (ea _ _ (by decide) t1) (by decide) fun s2 u2 => ?_
  have t2 : s2.gpr .r11 = s2.syms rbTblName := by rw [u2.gpr, u2.syms, t1]
  refine wp_vtbl (o := o) t2 (by rw [ea _ _ hr1 t2, hr2]) ho fun s3 u3 => ?_
  refine WP.cons (s' := s3.setReg .r11 (s3.syms tblName)) rfl (WP.block_nil ?_)
  have u4 := GUpd.setReg s3 .r11 (s3.syms tblName)
  generalize s3.setReg .r11 (s3.syms tblName) = s4 at u4 ⊢
  refine ⟨⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, by rw [u4.gpr, u4.syms]⟩, by rw [u4.mem, u3.mem, u2.mem, u1.mem, u0.mem],
    by rw [u4.rd, u3.rd, u2.rd, u1.rd, u0.rd], by rw [u4.wr, u3.wr, u2.wr, u1.wr, u0.wr],
    fun r hr => by rw [u4.other r hr, u3.gpr, u2.gpr, u1.gpr, u0.other r hr]⟩
  · rw [u4.lane, u3.other _ (by decide) l hl, u2.other _ (by decide) l hl, u1.val l hl]
    revert l; decide
  · rw [u4.lane, u3.other _ (by decide) l hl, u2.val l hl]
    revert l; decide
  · rw [u4.lane, u3.val l hl, hrv l hl]

/-! ## The candidates -/

/-- The bytes of `X`. -/
abbrev bX (X : BitVec 128) (k : Nat) : Nat := (byte X k).toNat

/-- Lane `l` of the half-bytes. -/
def candB (X : BitVec 128) (l : Nat) : BitVec 128 :=
  let P := XBinOp.eval .pshufb X (shufN l)
  XBinOp.eval .pand (blendWords P (XShiftOp.eval .psrlw P 4) 0xAA) n15

theorem pshufb_shufN (a : BitVec 128) {l : Nat} (hl : l < 2) :
    XBinOp.eval .pshufb a (shufN l) = ofBytes fun j => if j % 2 = 0 then byte a (4 * l + j / 4) else 0 := by
  rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl <;>
  · simp only [XBinOp.eval, ofBytes, shufN]
    rfl

theorem word_n15 {i : Nat} (hi : i < 8) : word n15 i = 15#16 := by revert i; decide

theorem blend_odd : ∀ i < 8, (0xAA : BitVec 8).getLsbD i = decide (i % 2 = 1) := by decide

theorem cand_word (X : BitVec 128) {l i : Nat} (hl : l < 2) (hi : i < 8) :
    (word (candB X l) i).toNat = nb (bX X) (8 * l + i) := by
  have hP : (word (XBinOp.eval .pshufb X (shufN l)) i).toNat = bX X (4 * l + i / 2) := by
    rw [pshufb_shufN _ hl, toNat_word_ofBytes _ hi, ifp (by omega_using []), ifn (by omega_using []),
      show 2 * i / 4 = i / 2 by omega_using []]
    rfl
  have hb : bX X (4 * l + i / 2) < 256 := (byte X _).isLt
  have hd : (8 * l + i) / 2 = 4 * l + i / 2 := by omega_using []
  simp only [candB]
  rw [word_pand, BitVec.toNat_and, word_n15 hi, show (15#16).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    blendWords, word_ofWords _ hi, nb, hd]
  rw [blend_odd i hi]
  by_cases h : i % 2 = 1
  · rw [ifp (decide_eq_true h), ifn (show ¬ (8 * l + i) % 2 = 0 by omega_using [h]), XShiftOp.eval]
    dsimp only
    rw [ifn (show ¬ 15 < (4 : BitVec 8).toNat by decide), word_ofWords _ hi, BitVec.toNat_ushiftRight, hP,
      Nat.shiftRight_eq_div_pow, show (4 : BitVec 8).toNat = 4 from rfl]
    omega_using [hb]
  · rw [ifn (by simp [h]), ifp (show (8 * l + i) % 2 = 0 by omega_using [h]), hP]

theorem nb_lt {b : Nat → Nat} (hb : ∀ k, b k < 256) (k : Nat) : nb b k < 16 := by
  have := hb (k / 2)
  unfold nb; split <;> omega_using [this]

theorem slt_bnd {η : Nat} (hη : η = 2 ∨ η = 4) : ∀ i < 8, ∀ x < 16,
    (BitVec.ofNat 16 x).slt (word (bnd η) i) = decide (x < rbB η) := by
  rcases hη with rfl | rfl <;> decide

/-- A state with the half-bytes of the 8 bytes from byte `t` and the masks of those accepted. -/
structure CY (σ : State) (pos : BitVec 64) (t : Nat) (s : State) : Prop where
  ls : LS σ pos 272 8 t s
  yc : YC (etaOf σ) s
  v : ∃ X : BitVec 128, (∀ k < 8, bX X k = (Zb σ (t + k)).toNat) ∧ (∀ l < 2, s.lane .xmm0 l = candB X l)
  rax : (s.gpr .rax).toNat = nbM (etaOf σ) (fun k => (Zb σ (t + k)).toNat) 0 + 256 * nbM (etaOf σ) (fun k => (Zb σ (t + k)).toNat) 0 +
    65536 * nbM (etaOf σ) (fun k => (Zb σ (t + k)).toNat) 1 + 16777216 * nbM (etaOf σ) (fun k => (Zb σ (t + k)).toNat) 1

theorem nbM_congr {η : Nat} {b b' : Nat → Nat} (h : ∀ k < 8, b k = b' k) {l : Nat} (hl : l < 2) : nbM η b l = nbM η b' l :=
  bsum_congr fun i hi => by
    have e : nb b (8 * l + i) = nb b' (8 * l + i) := by rw [nb, nb, h _ (by omega_using [hl, hi])]
    rw [e]

/-- The same registers but the vector ones. -/
theorem le_same {σ : State} {pos : BitVec 64} {M t : Nat} {s s' : State} (h : LE σ pos M t s) (hg : s'.gpr = s.gpr) (hm : s'.mem = s.mem)
    (hr : s'.rd = s.rd) (hw : s'.wr = s.wr) : LE σ pos M t s' :=
  ⟨h.toPB.keep hm ⟨fun _ _ => by rw [hg], hr, hw⟩, h.le, h.len, h.lst⟩

section
variable {σ : State} {pos : BitVec 64} (hp : rbK.pre σ)
include hp

theorem cand_ok {t : Nat} {s : State} (h : LS σ pos 272 8 t s) (hc : YC (etaOf σ) s) :
    WP isa (.block rbCandY) s (CY σ pos t) := by
  have hle := h.add_le
  have hη := RejBounded.eta hp
  generalize hX : s.mem.readW (s.gpr .rsi) 128 = X
  have hb : ∀ k < 8, bX X k = (Zb σ (t + k)).toNat := fun k hk => by
    have e : s.gpr .rsi + BitVec.ofNat 64 k = (spOf σ pos).at' 840 + BitVec.ofNat 64 (t + k) := by
      rw [h.rsi, at_add, at_add, Nat.add_assoc]
    have := congrArg (fun L => L.getD (t + k) 0) h.out
    rw [Proof.MlKem.bytesAt_getD _ _ (by omega_using [hk, hle])] at this
    rw [bX, byte, ← hX, byte_readW _ _ (by omega_using [hk]), e, this, Zb, ← H_take (B σ) (show t + k + 1 ≤ 272 by omega_using [hk, hle]),
      List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (Nat.lt_succ_self _)]
  refine wp_vbcast128 (a := s.gpr .rsi) (by rw [ea_at, add_ofNat_zero])
      (by rw [h.rsi]; exact inScrRd (spOk hp) h.env (by omega_using [hle])) fun s1 u1 =>
    wp_vbin fun s3 u3 => wp_vshift fun s4 u4 => wp_vpblendw fun s5 u5 =>
    wp_vbin fun s6 u6 => wp_vbin fun s7 u7 => wp_vbin fun s8 u8 => wp_vpmovmskb fun s9 u9 => WP.block_nil ?_
  have k8 : ∀ r, r ≠ .xmm0 → r ≠ .xmm1 → ∀ l < 2, s9.lane r l = s.lane r l := fun r h0 h1 l hl => by
    rw [u9.lane, u8.other r h1 l hl, u7.other r h1 l hl, u6.other r h0 l hl, u5.other r h0 l hl, u4.other r h1 l hl,
      u3.other r h0 l hl, u1.other r h0 l hl]
  have l3 : ∀ l < 2, s3.lane .xmm0 l = XBinOp.eval .pshufb X (shufN l) := fun l hl => by
    rw [u3.val l hl, u1.val l hl, u1.other _ (by decide) l hl, hc.c8 l hl, hX]; rfl
  have l5 : ∀ l < 2, s5.lane .xmm0 l = blendWords (XBinOp.eval .pshufb X (shufN l))
      (XShiftOp.eval .psrlw (XBinOp.eval .pshufb X (shufN l)) 4) 0xAA := fun l hl => by
    rw [u5.val l hl, u4.other _ (by decide) l hl, u4.val l hl, l3 l hl]
  have l6 : ∀ l < 2, s6.lane .xmm0 l = candB X l := fun l hl => by
    rw [u6.val l hl, l5 l hl, u5.other _ (by decide) l hl, u4.other _ (by decide) l hl, u3.other _ (by decide) l hl,
      u1.other _ (by decide) l hl, hc.c9 l hl]; rfl
  have l7 : ∀ l < 2, s7.lane .xmm1 l = XBinOp.eval .pcmpgtw (bnd (etaOf σ)) (candB X l) := fun l hl => by
    rw [u7.val l hl, l6 l hl, u6.other _ (by decide) l hl, u5.other _ (by decide) l hl, u4.other _ (by decide) l hl,
      u3.other _ (by decide) l hl, u1.other _ (by decide) l hl, hc.c10 l hl]; rfl
  have l8 : ∀ l < 2, s8.lane .xmm1 l = XBinOp.eval .packsswb (XBinOp.eval .pcmpgtw (bnd (etaOf σ)) (candB X l))
      (XBinOp.eval .pcmpgtw (bnd (etaOf σ)) (candB X l)) := fun l hl => by rw [u8.val l hl, l7 l hl]; rfl
  have g8 : s8.gpr = s.gpr := by rw [u8.gpr, u7.gpr, u6.gpr, u5.gpr, u4.gpr, u3.gpr, u1.gpr]
  have m8 : s9.mem = s.mem := by rw [u9.mem, u8.mem, u7.mem, u6.mem, u5.mem, u4.mem, u3.mem, u1.mem]
  have hk : Keep [.rax, .rdx] s s9 := ⟨fun r hr => by rw [u9.other r (by simp at hr; exact hr.1), g8],
    by rw [u9.rd, u8.rd, u7.rd, u6.rd, u5.rd, u4.rd, u3.rd, u1.rd], by rw [u9.wr, u8.wr, u7.wr, u6.wr, u5.wr, u4.wr, u3.wr, u1.wr]⟩
  refine ⟨⟨h.toPB.keep m8 hk, h.dvd, h.lt, h.len⟩, hc.of (fun r hr => k8 r (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide))
      (hk.gpr (by decide)) (by rw [u9.syms, u8.syms, u7.syms, u6.syms, u5.syms, u4.syms, u3.syms, u1.syms]),
    ⟨X, hb, fun l hl => by rw [u9.lane, u8.other _ (by decide) l hl, u7.other _ (by decide) l hl, l6 l hl]⟩, ?_⟩
  rw [u9.gpr, State.ymm_eq, l8 1 (by decide), l8 0 (by decide), ← nbM_congr hb (by decide), ← nbM_congr hb (by decide)]
  refine mask_gen (P := fun l => XBinOp.eval .packsswb (XBinOp.eval .pcmpgtw (bnd (etaOf σ)) (candB X l))
      (XBinOp.eval .pcmpgtw (bnd (etaOf σ)) (candB X l))) (G := fun l i => decide (nb (bX X) (8 * l + i) < rbB (etaOf σ)))
    fun l hl j hj => packs_bit (g := fun i => decide (nb (bX X) (8 * l + i) < rbB (etaOf σ))) (fun i hi => ?_) hj
  have hw := cand_word X hl hi
  rw [word_pcmpgtw _ _ hi, show word (candB X l) i = BitVec.ofNat 16 (nb (bX X) (8 * l + i)) by rw [← hw, BitVec.ofNat_toNat, BitVec.setWidth_eq],
    slt_bnd hη i hi _ (nb_lt (fun k => (byte X k).isLt) _)]
  rfl

/-! ## The stores -/

omit hp in
theorem rdiN {t : Nat} {s : State} (h : LS σ pos 272 8 t s) : (s.gpr .rdi).toNat = (Ac σ t).length := by
  rw [h.rdi, ofNat64_toNat (by have := h.len; omega_arith)]

/-- After `vputA`. -/
structure AY (σ : State) (pos : BitVec 64) (t : Nat) (s : State) : Prop where
  ex : ∃ s₁ X, CY σ pos t s₁ ∧ (∀ k < 8, bX X k = (Zb σ (t + k)).toNat) ∧
    VPG .r9 (candB X) (nbM (etaOf σ) fun k => (Zb σ (t + k)).toNat) s₁ s

theorem putA_ok {t : Nat} {s : State} (h : CY σ pos t s) : WP isa (.block (vputA .r9)) s (AY σ pos t) := by
  obtain ⟨X, hb, hv⟩ := h.v
  have hA := h.ls.len
  refine WP.mono (vputA_gen (b := .r9) (by decide) (by decide) hv (bsum_lt _ 8) (bsum_lt _ 8) h.rax h.yc.r11
    (by rw [rdiN h.ls]; omega_using [hA]) ?_) fun s' hs => ⟨s, X, h, hb, hs⟩
  rw [rdiN h.ls, h.ls.r9, at_add]
  exact inScr (spOk hp) h.ls.env (by omega_using [hA])

/-- After `vputB`: the list with the accepted half-bytes of the 8 bytes. -/
structure BY (σ : State) (pos : BitVec 64) (t : Nat) (s : State) : Prop where
  env : Env (spOf σ pos) σ s
  out : bytesAt s.mem ((spOf σ pos).at' 840) 272 = H (B σ) 272
  rsi : s.gpr .rsi = (spOf σ pos).at' (840 + (t + 8))
  r9 : s.gpr .r9 = (spOf σ pos).at' 1384
  rdi : s.gpr .rdi = BitVec.ofNat 64 (Ac σ (t + 8)).length
  rcx : s.gpr .rcx = BitVec.ofNat 64 (272 - t)
  wds : Wds s.mem ((spOf σ pos).at' 1384) (Ac σ (t + 8))
  stream : SpongeStream.Stream 136 272 (spOf σ pos) σ pos s
  len : (Ac σ (t + 8)).length < 272
  le : t + 8 ≤ 272
  yc : YC (etaOf σ) s

theorem putB_ok {t : Nat} {s : State} (h : AY σ pos t s) : WP isa (.block (vputB .r9 8)) s (BY σ pos t) := by
  obtain ⟨s₁, X, hc, hb, hv⟩ := h.ex
  have hA := hc.ls.len
  have hp' := spOk (pos := pos) hp
  have hbz : ∀ k < 8, (fun k => (Zb σ (t + k)).toNat) k = (Zb σ (t + k)).toNat := fun _ _ => rfl
  have a1 : Ac σ (t + 4) = Ac σ t ++ (setBits (nbM (etaOf σ) (fun k => (Zb σ (t + k)).toNat) 0)).map fun i =>
      nb (fun k => (Zb σ (t + k)).toNat) (8 * 0 + i) := ac_four (t := t) (l := 0) (by decide) hbz
  have a2 := ac_four (t := t) (l := 1) (by decide) hbz
  change Ac σ (t + 8) = Ac σ (t + 4) ++ _ at a2
  have l0 := setBits_length_le (nbM (etaOf σ) (fun k => (Zb σ (t + k)).toNat) 0)
  have l1 := setBits_length_le (nbM (etaOf σ) (fun k => (Zb σ (t + k)).toNat) 1)
  have n1 : (Ac σ (t + 4)).length = (Ac σ t).length + (setBits (nbM (etaOf σ) (fun k => (Zb σ (t + k)).toNat) 0)).length := by
    rw [a1, List.length_append, List.length_map]
  have n2 : (Ac σ (t + 8)).length = (Ac σ (t + 4)).length + (setBits (nbM (etaOf σ) (fun k => (Zb σ (t + k)).toNat) 1)).length := by
    rw [a2, List.length_append, List.length_map]
  have r9 := hc.ls.r9
  have hd := rdiN hc.ls
  refine WP.mono (vputB_gen (b := .r9) (n := 8) (by decide) (by decide) (by decide) (bsum_lt _ 8) hv hc.yc.r11
    (by rw [hd]; omega_using [hA]) ?_) fun s' hs => ?_
  · rw [hd, ← n1, r9, at_add]
    exact inScr hp' hc.ls.env (by omega_using [hA, n1, l0])
  have hm := hs.mem
  rw [hd, ← n1, r9] at hm
  have f1 : ∀ l < 2, ∀ i < 8, (word (candB X l) i).toNat = nb (fun k => (Zb σ (t + k)).toNat) (8 * l + i) := fun l hl i hi => by
    rw [cand_word X hl hi, nb, nb, hb _ (by omega_using [hl, hi])]
  have hw : Wds s'.mem ((spOf σ pos).at' 1384) (Ac σ (t + 8)) := by
    rw [hm, a2]
    refine wds_put ?_ (by omega_using [n1, hA, l0]) _ (f1 1 (by decide))
    have := wds_put hc.ls.wds (by omega_using [hA]) (nbM (etaOf σ) (fun k => (Zb σ (t + k)).toNat) 0) (f1 0 (by decide))
    rw [← a1] at this
    exact this
  have hf : Frame [⟨(spOf σ pos).at' 1384, 544⟩] s₁.mem s'.mem := by
    rw [hm]
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hA]) (by omega_using [hA]))).writeW
      (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [n1, hA, l0]) (by omega_using [n1, hA, l0]))
  refine ⟨Env.call hp' hc.ls.env (rs := [⟨(spOf σ pos).at' 1384, 544⟩])
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact Offset.sub_base _ (by decide))
      hs.rd hs.wr (fun r hr => hs.gpr r (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide)
        (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide)) (hf.mono (by simp)), ?_, ?_,
    (hs.gpr _ (by decide) (by decide) (by decide) (by decide)).trans r9, ?_,
    (hs.gpr _ (by decide) (by decide) (by decide) (by decide)).trans hc.ls.rcx, hw,
    (hc.ls.stream rfl).frame hf (by simpa using disj_scr0 (P := spOf σ pos) (n := 200) (b := 1384) (m := 544) (by decide) (by decide)),
    by omega_using [n1, n2, l0, l1, hA], hc.ls.add_le, hc.yc.of (fun r hr => hs.lane r (by rintro rfl; revert hr; decide)
      (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide)) (hs.gpr _ (by decide) (by decide) (by decide) (by decide)) hs.syms⟩
  · have hds := disj_scr (P := spOf σ pos) (a := 840) (n := 272) (b := 1384) (m := 544) (by decide) (by decide)
    rw [Proof.MlKem.bytesAt_frame hf (by simpa using hds) (by decide)]
    exact hc.ls.out
  · rw [hs.rsi, hc.ls.rsi, show BitVec.signExtend 64 (8 : BitVec 32) = BitVec.ofNat 64 8 from by decide, at_add, Nat.add_assoc]
  · apply BitVec.eq_of_toNat_eq
    rw [hs.rdi, hd, ← n1, ← n2, ofNat64_toNat (by omega_using [n1, n2, l0, l1, hA])]

omit hp in
theorem end_ok {t : Nat} {s : State} (h : BY σ pos t s) : WP isa (.block (rbEnd 8)) s fun s' =>
    (PB σ pos 272 (t + 8) (Ac σ (t + 8)) s' ∧ s'.zf = some (decide (Lst σ 272 (t + 8)))) ∧ YC (etaOf σ) s' := by
  have hle := h.le
  refine WP.mono (rbEnd_ok (u := 8) (c := 272 - t) (by decide) (by omega_using [hle]) (by omega_using [])
    (by have := h.len; omega_using [this]) s h.rdi h.rcx) fun s' ⟨⟨hcx, hdi, hm, hz, hl, hy⟩, hk⟩ =>
    ⟨⟨⟨h.env.keep hm (hk.mono (by decide)), by rw [hm]; exact h.out, (hk.gpr (by decide)).trans h.rsi,
      (hk.gpr (by decide)).trans h.r9, hdi.trans h.rdi, by rw [hcx, Nat.sub_sub], by rw [hm]; exact h.wds,
      fun _ => h.stream.mem_eq hm⟩, ?_⟩, h.yc.of (fun _ _ l _ => hl _ l) (hk.gpr (by decide)) hy⟩
  rw [hz]; exact congrArg some (decide_eq_decide.mpr (by omega_using [hle]))

theorem start_ok {s : State} (h : LS σ pos 272 8 0 s) : WP isa (.block (rbConstsY (etaOf σ))) s fun s' =>
    LS σ pos 272 8 0 s' ∧ YC (etaOf σ) s' := by
  refine WP.mono (consts_ok (RejBounded.eta hp) s) fun s1 ⟨c1, m1, r1, w1, g1⟩ => ⟨?_, c1⟩
  have k1 : Keep [.r11] s s1 := ⟨fun r hr => g1 r (by simpa using hr), r1, w1⟩
  exact ⟨⟨h.env.keep m1 (k1.mono (by decide)), by rw [m1]; exact h.out, (k1.gpr (by decide)).trans h.rsi,
    (k1.gpr (by decide)).trans h.r9, (k1.gpr (by decide)).trans h.rdi, (k1.gpr (by decide)).trans h.rcx, by rw [m1]; exact h.wds,
    fun e => (h.stream e).mem_eq m1⟩, h.dvd, h.lt, h.len⟩

theorem first_ok {s : State} (h : LS σ pos 272 8 0 s) :
    WP isa (rbLoopY (etaOf σ)) s fun s' => ∃ t, LE σ pos 272 t s' := by
  refine WP.seq (WP.mono (start_ok hp h) fun s1 ⟨p1, c1⟩ => ?_)
  refine WP.seq (WP.mono (loop_gen (I := YC (etaOf σ)) (by decide) (by decide) (fun t s h hc => WP.seq (WP.mono (cand_ok hp h hc) fun _ h1 =>
    WP.seq (WP.mono (putA_ok hp h1) fun _ h2 => WP.seq (WP.mono (putB_ok hp h2) fun _ h3 => end_ok h3)))) p1 c1) fun s2 ⟨t, h2⟩ => ?_)
  exact wp_vzu fun s3 g3 m3 r3 w3 => WP.block_nil ⟨t, le_same h2 g3 m3 r3 w3⟩

end

/-! ## Constant time -/

theorem ok_iff {η : Nat} (hη : η = 2 ∨ η = 4) {a b : Nat} (h : Spec.MlDsa.halfByteOk η a = Spec.MlDsa.halfByteOk η b) :
    decide (a < rbB η) = decide (b < rbB η) := by
  rw [halfByteOk_eq hη, halfByteOk_eq hη] at h
  refine decide_eq_decide.mpr ?_
  by_cases h1 : a < rbB η <;> by_cases h2 : b < rbB η
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · rw [ifp h1, ifn h2] at h; cases h
  · rw [ifn h1, ifp h2] at h; cases h
  · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩

/-- The masks are the same in both runs. -/
theorem nbM_pub {σ₁ σ₂ : State} (hq : rbK.pub σ₁ σ₂) (p : rbK.pre σ₁) {t l : Nat} (ht : t + 8 ≤ 272) (hl : l < 2) :
    nbM (etaOf σ₁) (fun k => (Zb σ₁ (t + k)).toNat) l = nbM (etaOf σ₂) (fun k => (Zb σ₂ (t + k)).toNat) l := by
  rw [← pub_eta hq]
  refine bsum_congr fun i hi => ?_
  have h := pub_ok hq (t := t + (8 * l + i) / 2) (by omega_using [ht, hl, hi])
  simp only [hbOks, Prod.mk.injEq] at h
  rw [nb, nb]
  split
  · exact ok_iff (RejBounded.eta p) h.1
  · exact ok_iff (RejBounded.eta p) h.2

theorem ay_rax {σ : State} {pos : BitVec 64} {t : Nat} {s : State} (h : AY σ pos t s) :
    (s.gpr .rax).toNat = 2 * nbM (etaOf σ) (fun k => (Zb σ (t + k)).toNat) 1 ∧ s.gpr .r9 = (spOf σ pos).at' 1384 ∧
      s.gpr .rdi = BitVec.ofNat 64 (Ac σ (t + 4)).length ∧ s.gpr .rsi = (spOf σ pos).at' (840 + t) ∧ t + 8 ≤ 272 := by
  obtain ⟨s₁, X, hc, hb, hv⟩ := h.ex
  have a1 : Ac σ (t + 4) = Ac σ t ++ (setBits (nbM (etaOf σ) (fun k => (Zb σ (t + k)).toNat) 0)).map fun i =>
      nb (fun k => (Zb σ (t + k)).toNat) (8 * 0 + i) := ac_four (t := t) (l := 0) (by decide) fun _ _ => rfl
  have l0 := setBits_length_le (nbM (etaOf σ) (fun k => (Zb σ (t + k)).toNat) 0)
  have hA := hc.ls.len
  refine ⟨hv.rax, (hv.gpr _ (by decide) (by decide) (by decide)).trans hc.ls.r9, ?_,
    (hv.gpr _ (by decide) (by decide) (by decide)).trans hc.ls.rsi, hc.ls.add_le⟩
  apply BitVec.eq_of_toNat_eq
  rw [hv.rdi, rdiN hc.ls, a1, List.length_append, List.length_map, ofNat64_toNat (by omega_using [l0, hA])]

section
variable {pos : BitVec 64} {η : Nat} (hη : η = 2 ∨ η = 4)

theorem body_ct (t : Nat) : RelCT isa (RR η fun σ s => LS σ pos 272 8 t s ∧ YC (etaOf σ) s)
    (.seq (.block rbCandY) (.seq (.block (vputA .r9)) (.seq (.block (vputB .r9 8)) (.block (rbEnd 8)))))
    (RR η fun σ s => ((∃ s₀, LS σ pos 272 8 t s₀) ∧ PB σ pos 272 (t + 8) (Ac σ (t + 8)) s ∧
      s.zf = some (decide (Lst σ 272 (t + 8)))) ∧ YC (etaOf σ) s) := by
  refine relI (fun σ s hp _ h => WP.mono (Q := fun s' : State => (PB σ pos 272 (t + 8) (Ac σ (t + 8)) s' ∧
      s'.zf = some (decide (Lst σ 272 (t + 8)))) ∧ YC (etaOf σ) s') (WP.seq (WP.mono (cand_ok hp h.1 h.2) fun _ h1 =>
    WP.seq (WP.mono (putA_ok hp h1) fun _ h2 => WP.seq (WP.mono (putB_ok hp h2) fun _ h3 => end_ok h3)))) fun _ h' =>
      ⟨⟨⟨s, h.1⟩, h'.1⟩, h'.2⟩) ?_
  refine RelCT.seq (relI (I' := fun σ => CY σ pos t) (fun σ s hp _ h => cand_ok hp h.1 h.2)
    (taintRel [.rsi] (fun x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      rw [h₁.2.1.rsi, h₂.2.1.rsi]; exact at_pub (spPub hq) _) (by taint_decide))) ?_
  refine RelCT.seq (relI (I' := fun σ => AY σ pos t) (fun σ s hp _ h => putA_ok hp h)
    (taintRel [.rax, .r9, .rdi] (fun x y ⟨σ₁, σ₂, p₁, _, hq, h₁, h₂⟩ r hr => by
      have hle := h₁.2.ls.add_le
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · apply BitVec.eq_of_toNat_eq
        rw [h₁.2.rax, h₂.2.rax, nbM_pub hq p₁ hle (by decide), nbM_pub hq p₁ hle (by decide)]
      · rw [h₁.2.ls.r9, h₂.2.ls.r9]; exact at_pub (spPub hq) _
      · rw [h₁.2.ls.rdi, h₂.2.ls.rdi, pub_len hq p₁ (by omega_using [hle])]) (by taint_decide))) ?_
  refine RelCT.seq (relI (I' := fun σ => BY σ pos t) (fun σ s hp _ h => putB_ok hp h)
    (taintRel [.rax, .r9, .rdi, .rsi] (fun x y ⟨σ₁, σ₂, p₁, _, hq, h₁, h₂⟩ r hr => by
      obtain ⟨a₁, b₁, d₁, e₁, hle⟩ := ay_rax h₁.2
      obtain ⟨a₂, b₂, d₂, e₂, _⟩ := ay_rax h₂.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · apply BitVec.eq_of_toNat_eq
        rw [a₁, a₂, nbM_pub hq p₁ hle (by decide)]
      · rw [b₁, b₂]; exact at_pub (spPub hq) _
      · rw [d₁, d₂, pub_len hq p₁ (by omega_using [hle])]
      · rw [e₁, e₂]; exact at_pub (spPub hq) _) (by taint_decide))) ?_
  exact taintRel [] nil_regs (by taint_decide)

include hη

theorem first_ct (pos : BitVec 64) : RelCT isa (RR η fun σ => LS σ pos 272 8 0) (rbLoopY η)
    fun x y => ∃ t, RR η (fun σ => LE σ pos 272 t) x y := by
  have hc : ∃ h : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs []) (.block (rbConstsY η)) h).isSome = true := by
    rcases hη with rfl | rfl <;> exact ⟨_, by taint_decide⟩
  obtain ⟨_, hc⟩ := hc
  refine RelCT.seq (relI (I' := fun σ s => LS σ pos 272 8 0 s ∧ YC (etaOf σ) s) (fun σ s hp e h => by subst e; exact start_ok hp h)
    (taintRel [] nil_regs hc)) (RelCT.seq (loopGen_ct (by decide) (by decide) (by decide) body_ct 0) ?_)
  apply RelCT.exists_
  intro t
  exact RelCT.mono (relI (I' := fun σ => LE σ pos 272 t)
    (fun σ s _ _ h => wp_vzu fun s3 g3 m3 r3 w3 => WP.block_nil (le_same h g3 m3 r3 w3)) (taintRel [] nil_regs (by taint_decide)))
    (fun _ _ h => h) fun _ _ h => ⟨t, h⟩

end

theorem verified : Verified X86_64.target rejBoundedAvx2 (Sample.rejBoundedContract X86_64.abi 16) :=
  verifiedWith (fun _ _ _ hp h => first_ok hp h) mx_avx2 fun _ hη pos => first_ct hη pos

end VG.Proof.MlDsa.X86_64.Sample.RejBoundedY
