module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejBoundedShortCT
public import VerifiedGarbage.Proof.MlKem.X86_64.S4Wide
import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttCT
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.YBase
import VerifiedGarbage.Proof.MlKem.X86_64.Encode12Avx2
import VerifiedGarbage.Proof.MlKem.X86_64.YLanes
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

The first loop of the sampler with AVX2 (`rbLoopY`), whose iterations are two of
`rbHalfY`. The 16 half-bytes of 8 bytes are in the words of `ymm0` (`cand_word`), the masks of those accepted in
`eax`; ML-KEM's `vputA` and `vputB` store the accepted ones of each lane at the
end of the list, which are those that the scalar code adds to it (`ac_four`).
The last loop with AVX2 (`rbExpandY`) makes the same coefficients as the
baseline one, sixteen at a time. The rest of the function is the scalar one's.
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

/-- Byte `d` of the table. -/
theorem tbl_ea (st : State) (d : Nat) (hd : d < 2 ^ 31) (hst : st.gpr .r11 = st.syms rbTblName) :
    (st.ea (Impl.MlKem.X86_64.at_ .r11 d) - st.syms rbTblName).toNat = d := by
  rw [ea_at, hst, Offset.add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hd])]

theorem consts_ok {η : Nat} (hη : η = 2 ∨ η = 4) (s : State) :
    WP isa (.block (rbConstsY η)) s fun s' => YC η s' ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      ∀ r, r ≠ .r11 → s'.gpr r = s.gpr r := by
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
  refine wp_vtbl (o := 0) t0 (tbl_ea _ _ (by decide) t0) (by decide) fun s1 u1 => ?_
  have t1 : s1.gpr .r11 = s1.syms rbTblName := by rw [u1.gpr, u1.syms, t0]
  refine wp_vtbl (o := 4) t1 (tbl_ea _ _ (by decide) t1) (by decide) fun s2 u2 => ?_
  have t2 : s2.gpr .r11 = s2.syms rbTblName := by rw [u2.gpr, u2.syms, t1]
  refine wp_vtbl (o := o) t2 (by rw [tbl_ea _ _ hr1 t2, hr2]) ho fun s3 u3 => ?_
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

/-- At byte `t` of the iteration that started at byte `t₀`: the list has the half-bytes accepted so far. -/
structure HS (σ : State) (pos : BitVec 64) (t₀ t : Nat) (s : State) : Prop where
  env : Env (spOf σ pos) σ s
  out : bytesAt s.mem ((spOf σ pos).at' 840) 272 = H (B σ) 272
  rsi : s.gpr .rsi = (spOf σ pos).at' (840 + t)
  r9 : s.gpr .r9 = (spOf σ pos).at' 1384
  rdi : s.gpr .rdi = BitVec.ofNat 64 (Ac σ t).length
  rcx : s.gpr .rcx = BitVec.ofNat 64 (272 - t₀)
  wds : Wds s.mem ((spOf σ pos).at' 1384) (Ac σ t)
  stream : SpongeStream.Stream 136 272 (spOf σ pos) σ pos s
  len : (Ac σ t).length + 2 * t₀ < 256 + 2 * t
  yc : YC (etaOf σ) s

/-- The 8 bytes from byte `t` are in the output, and in the iteration that started at byte `t₀`. -/
abbrev Hb (t₀ t : Nat) : Prop := t₀ ≤ t ∧ t ≤ t₀ + 8 ∧ t + 8 ≤ 272

/-- A state with the half-bytes of the 8 bytes from byte `t` and the masks of those accepted. -/
structure CY (σ : State) (pos : BitVec 64) (t₀ t : Nat) (s : State) : Prop where
  ls : HS σ pos t₀ t s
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

theorem cand_ok {t₀ t : Nat} (ht : Hb t₀ t) {s : State} (h : HS σ pos t₀ t s) :
    WP isa (.block rbCandY) s (CY σ pos t₀ t) := by
  have hle := ht.2.2
  have hc := h.yc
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
  refine ⟨⟨h.env.keep m8 (hk.mono (by decide)), by rw [m8]; exact h.out, (hk.gpr (by decide)).trans h.rsi, (hk.gpr (by decide)).trans h.r9,
      (hk.gpr (by decide)).trans h.rdi, (hk.gpr (by decide)).trans h.rcx, by rw [m8]; exact h.wds, h.stream.mem_eq m8, h.len, hc.of (fun r hr => k8 r (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide))
      (hk.gpr (by decide)) (by rw [u9.syms, u8.syms, u7.syms, u6.syms, u5.syms, u4.syms, u3.syms, u1.syms])⟩,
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
theorem HS.len_lt {t₀ t : Nat} (ht : Hb t₀ t) {s : State} (h : HS σ pos t₀ t s) : (Ac σ t).length < 272 := by
  have := h.len; omega_using [this, ht]

omit hp in
theorem rdiN {t₀ t : Nat} (ht : Hb t₀ t) {s : State} (h : HS σ pos t₀ t s) : (s.gpr .rdi).toNat = (Ac σ t).length := by
  rw [h.rdi, ofNat64_toNat (by have := h.len_lt ht; omega_using [this])]

/-- After `vputA`. -/
structure AY (σ : State) (pos : BitVec 64) (t₀ t : Nat) (s : State) : Prop where
  ex : ∃ s₁ X, CY σ pos t₀ t s₁ ∧ (∀ k < 8, bX X k = (Zb σ (t + k)).toNat) ∧
    VPG .r9 (candB X) (nbM (etaOf σ) fun k => (Zb σ (t + k)).toNat) s₁ s

theorem putA_ok {t₀ t : Nat} (ht : Hb t₀ t) {s : State} (h : CY σ pos t₀ t s) :
    WP isa (.block (vputA .r9)) s (AY σ pos t₀ t) := by
  obtain ⟨X, hb, hv⟩ := h.v
  have hA := h.ls.len_lt ht
  refine WP.mono (vputA_gen (b := .r9) (by decide) (by decide) hv (bsum_lt _ 8) (bsum_lt _ 8) h.rax h.ls.yc.r11
    (by rw [rdiN ht h.ls]; omega_using [hA]) ?_) fun s' hs => ⟨s, X, h, hb, hs⟩
  rw [rdiN ht h.ls, h.ls.r9, at_add]
  exact inScr (spOk hp) h.ls.env (by omega_using [hA])

/-- After `vputB`: the list with the accepted half-bytes of the 8 bytes. -/
theorem putB_ok {t₀ t : Nat} (ht : Hb t₀ t) {s : State} (h : AY σ pos t₀ t s) :
    WP isa (.block (vputB .r9 8)) s (HS σ pos t₀ (t + 8)) := by
  obtain ⟨s₁, X, hc, hb, hv⟩ := h.ex
  have hA := hc.ls.len_lt ht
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
  have hd := rdiN ht hc.ls
  refine WP.mono (vputB_gen (b := .r9) (n := 8) (by decide) (by decide) (by decide) (bsum_lt _ 8) hv hc.ls.yc.r11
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
  have hf : Frame [⟨(spOf σ pos).at' 1384, 576⟩] s₁.mem s'.mem := by
    rw [hm]
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [hA]) (by omega_using [hA]))).writeW
      (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using [n1, hA, l0]) (by omega_using [n1, hA, l0]))
  refine ⟨Env.call hp' hc.ls.env (rs := [⟨(spOf σ pos).at' 1384, 576⟩])
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact Offset.sub_base _ (by decide))
      hs.rd hs.wr (fun r hr => hs.gpr r (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide)
        (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide)) (hf.mono (by simp)), ?_, ?_,
    (hs.gpr _ (by decide) (by decide) (by decide) (by decide)).trans r9, ?_,
    (hs.gpr _ (by decide) (by decide) (by decide) (by decide)).trans hc.ls.rcx, hw,
    hc.ls.stream.frame hf (by simpa using disj_scr0 (P := spOf σ pos) (n := 200) (b := 1384) (m := 576) (by decide) (by decide)),
    by have := hc.ls.len; omega_using [n1, n2, l0, l1, this], hc.ls.yc.of (fun r hr => hs.lane r (by rintro rfl; revert hr; decide)
      (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide)) (hs.gpr _ (by decide) (by decide) (by decide) (by decide)) hs.syms⟩
  · have hds := disj_scr (P := spOf σ pos) (a := 840) (n := 272) (b := 1384) (m := 576) (by decide) (by decide)
    rw [Proof.MlKem.bytesAt_frame hf (by simpa using hds) (by decide)]
    exact hc.ls.out
  · rw [hs.rsi, hc.ls.rsi, show BitVec.signExtend 64 (8 : BitVec 32) = BitVec.ofNat 64 8 from by decide, at_add, Nat.add_assoc]
  · apply BitVec.eq_of_toNat_eq
    rw [hs.rdi, hd, ← n1, ← n2, ofNat64_toNat (by omega_using [n1, n2, l0, l1, hA])]

/-- Half an iteration. -/
theorem half_ok {t₀ t : Nat} (ht : Hb t₀ t) {s : State} (h : HS σ pos t₀ t s) : WP isa rbHalfY s (HS σ pos t₀ (t + 8)) :=
  WP.seq (WP.mono (cand_ok hp ht h) fun _ h1 => WP.seq (WP.mono (putA_ok hp ht h1) fun _ h2 => putB_ok hp ht h2))

omit hp in
theorem HS.of {t : Nat} {s : State} (h : LS σ pos 272 16 t s) (hc : YC (etaOf σ) s) : HS σ pos t t s :=
  ⟨h.env, h.out, h.rsi, h.r9, h.rdi, h.rcx, h.wds, h.stream rfl, Nat.add_lt_add_right h.len _, hc⟩

omit hp in
theorem end_ok {t : Nat} (hle : t + 16 ≤ 272) {s : State} (h : HS σ pos t (t + 16) s) : WP isa (.block (rbEnd 16)) s fun s' =>
    (PB σ pos 272 (t + 16) (Ac σ (t + 16)) s' ∧ s'.zf = some (decide (Lst σ 272 (t + 16)))) ∧ YC (etaOf σ) s' := by
  refine WP.mono (rbEnd_ok (u := 16) (c := 272 - t) (by decide) (by omega_using [hle]) (by omega_using [])
    (by have := h.len; omega_using [this]) s h.rdi h.rcx) fun s' ⟨⟨hcx, hdi, hm, hz, hl, hy⟩, hk⟩ =>
    ⟨⟨⟨h.env.keep hm (hk.mono (by decide)), by rw [hm]; exact h.out, (hk.gpr (by decide)).trans h.rsi,
      (hk.gpr (by decide)).trans h.r9, hdi.trans h.rdi, by rw [hcx, Nat.sub_sub], by rw [hm]; exact h.wds,
      fun _ => h.stream.mem_eq hm⟩, ?_⟩, h.yc.of (fun _ _ l _ => hl _ l) (hk.gpr (by decide)) hy⟩
  rw [hz]; exact congrArg some (decide_eq_decide.mpr (by omega_using [hle]))

/-- An iteration. -/
theorem iter_ok {t : Nat} {s : State} (h : LS σ pos 272 16 t s) (hc : YC (etaOf σ) s) :
    WP isa (.seq rbHalfY (.seq rbHalfY (.block (rbEnd 16)))) s fun s' =>
      (PB σ pos 272 (t + 16) (Ac σ (t + 16)) s' ∧ s'.zf = some (decide (Lst σ 272 (t + 16)))) ∧ YC (etaOf σ) s' :=
  have hle := h.add_le
  WP.seq (WP.mono (half_ok hp ⟨Nat.le_refl _, Nat.le_add_right _ _, by omega_using [hle]⟩ (.of h hc)) fun _ h1 =>
    WP.seq (WP.mono (half_ok hp ⟨Nat.le_add_right _ _, Nat.le_refl _, hle⟩ h1) fun _ h2 => end_ok hle h2))

theorem start_ok {s : State} (h : LS σ pos 272 8 0 s) : WP isa (.block (rbConstsY (etaOf σ))) s fun s' =>
    LS σ pos 272 16 0 s' ∧ YC (etaOf σ) s' := by
  refine WP.mono (consts_ok (RejBounded.eta hp) s) fun s1 ⟨c1, m1, r1, w1, g1⟩ => ⟨?_, c1⟩
  have k1 : Keep [.r11] s s1 := ⟨fun r hr => g1 r (by simpa using hr), r1, w1⟩
  exact ⟨⟨h.env.keep m1 (k1.mono (by decide)), by rw [m1]; exact h.out, (k1.gpr (by decide)).trans h.rsi,
    (k1.gpr (by decide)).trans h.r9, (k1.gpr (by decide)).trans h.rdi, (k1.gpr (by decide)).trans h.rcx, by rw [m1]; exact h.wds,
    fun e => (h.stream e).mem_eq m1⟩, by decide, h.lt, h.len⟩

theorem first_ok {s : State} (h : LS σ pos 272 8 0 s) :
    WP isa (rbLoopY (etaOf σ)) s fun s' => ∃ t, LE σ pos 272 t s' := by
  refine WP.seq (WP.mono (start_ok hp h) fun s1 ⟨p1, c1⟩ => ?_)
  refine WP.seq (WP.mono (loop_gen (I := YC (etaOf σ)) (by decide) (by decide) (fun t s h hc => iter_ok hp h hc) p1 c1) fun s2 ⟨t, h2⟩ => ?_)
  exact wp_vzu fun s3 g3 m3 r3 w3 => WP.block_nil ⟨t, le_same h2 g3 m3 r3 w3⟩

end

/-! ## The coefficients -/

/-- The `vpshufb` table of `b mod 5`. -/
def tab5 : BitVec 128 := 0x00040302010004030201000403020100#128

/-- The constants of `rbExpandBodyY`. -/
structure EY (η : Nat) (s : State) : Prop where
  c4 : ∀ l < 2, ∀ i < 8, word (s.lane .xmm4 l) i = BitVec.ofNat 16 η
  c5 : ∀ l < 2, ∀ i < 8, word (s.lane .xmm5 l) i = 0xE001#16
  c6 : ∀ l < 2, ∀ i < 8, word (s.lane .xmm6 l) i = 0x007F#16
  c7 : ∀ l < 2, s.lane .xmm7 l = tab5

theorem EY.of {η : Nat} {s s' : State} (h : EY η s) (hl : ∀ r ∈ [XReg.xmm4, .xmm5, .xmm6, .xmm7], ∀ l < 2, s'.lane r l = s.lane r l) :
    EY η s' :=
  ⟨fun l h' => by rw [hl _ (by decide) l h']; exact h.c4 l h', fun l h' => by rw [hl _ (by decide) l h']; exact h.c5 l h',
    fun l h' => by rw [hl _ (by decide) l h']; exact h.c6 l h', fun l h' => by rw [hl _ (by decide) l h', h.c7 l h']⟩

/-- `x mod 5` for `η = 2`, or `x`. -/
def modY (η x : Nat) : Nat := if η = 2 then x % 5 else x

theorem tab5_byte : ∀ x < 16, byte tab5 x = BitVec.ofNat 8 (x % 5) := by decide

theorem half_bytes : ∀ x < 16, (BitVec.ofNat 16 x).extractLsb' 0 8 = BitVec.ofNat 8 x ∧
    (BitVec.ofNat 16 x).extractLsb' 8 8 = 0#8 ∧ (BitVec.ofNat 8 x).msb = false ∧
    ((BitVec.ofNat 8 x).extractLsb' 0 4).toNat = x ∧ BitVec.ofNat 8 (0 % 5) ++ BitVec.ofNat 8 (x % 5) = BitVec.ofNat 16 (x % 5) := by
  decide

theorem byte_of_word (v : BitVec 128) (i : Nat) : byte v (2 * i) = (word v i).extractLsb' 0 8 ∧
    byte v (2 * i + 1) = (word v i).extractLsb' 8 8 := by
  constructor <;>
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [byte, word, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
      show 0 + j < 16 by omega_using [hj], show 8 + j < 16 by omega_using [hj]]
    exact congrArg _ (by omega_using [])

theorem word_mod5 {v : BitVec 128} {i : Nat} (hi : i < 8) {x : Nat} (hx : x < 16) (h : word v i = BitVec.ofNat 16 x) :
    word (XBinOp.eval .pshufb tab5 v) i = BitVec.ofNat 16 (x % 5) := by
  obtain ⟨b0, b1⟩ := byte_of_word v i
  obtain ⟨e0, e1, e2, e3, e4⟩ := half_bytes x hx
  rw [word_bytes, XBinOp.eval, byte_ofBytes' _ (by omega_using [hi]), byte_ofBytes' _ (by omega_using [hi])]
  dsimp only
  rw [b0, b1, h, e0, e1, e2, e3, tab5_byte x hx, ← e4]
  rfl

theorem outW_mod {η : Nat} (hη : η = 2 ∨ η = 4) : ∀ x < 16, let y := BitVec.ofNat 16 η - BitVec.ofNat 16 (modY η x)
    (y.sshiftRight 15 &&& 0x007F#16) ++ (y + (y.sshiftRight 15 &&& 0xE001#16)) = outW η (BitVec.ofNat 16 x) := by
  rcases hη with rfl | rfl <;> decide

theorem modY_ok {η : Nat} (hη : η = 2 ∨ η = 4) {s : State} (hc : EY η s) : WP isa (.block (rbModY η)) s fun s' =>
    ∃ v, LUpd s s' .xmm0 v ∧ ∀ l < 2, ∀ i < 8, ∀ x < 16, word (s.lane .xmm0 l) i = BitVec.ofNat 16 x →
      word (v l) i = BitVec.ofNat 16 (modY η x) := by
  rcases hη with rfl | rfl
  · exact wp_vbin fun s1 u1 => WP.block_nil ⟨_, u1, fun l hl i hi x hx h => by
      show word (XBinOp.eval .pshufb (s.lane .xmm7 l) (s.lane .xmm0 l)) i = _
      rw [hc.c7 l hl]; exact word_mod5 hi hx h⟩
  · exact WP.block_nil ⟨s.lane .xmm0, ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ _ _ _ h => h⟩

/-- `rbEtaY` of the half-bytes `x`, each less than 5 or 9. -/
theorem etaY_ok {η : Nat} {s : State} (hc : EY η s) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', (∀ r, r ≠ .xmm0 → r ≠ .xmm1 → r ≠ .xmm2 → ∀ l < 2, s'.lane r l = s.lane r l) → s'.gpr = s.gpr → s'.mem = s.mem →
      s'.rd = s.rd → s'.wr = s.wr → (∀ l < 2, ∀ j < 4, ∀ y, word (s.lane .xmm0 l) j = y →
        dword (s'.lane .xmm1 l) j = ((BitVec.ofNat 16 η - y).sshiftRight 15 &&& 0x007F#16) ++
          ((BitVec.ofNat 16 η - y) + ((BitVec.ofNat 16 η - y).sshiftRight 15 &&& 0xE001#16))) →
      (∀ l < 2, ∀ j < 4, ∀ y, word (s.lane .xmm0 l) (4 + j) = y →
        dword (s'.lane .xmm0 l) j = ((BitVec.ofNat 16 η - y).sshiftRight 15 &&& 0x007F#16) ++
          ((BitVec.ofNat 16 η - y) + ((BitVec.ofNat 16 η - y).sshiftRight 15 &&& 0xE001#16))) → WP isa (.block is) s' Q) :
    WP isa (.block (rbEtaY ++ is)) s Q := by
  refine wp_vbin fun s1 u1 => wp_vshift fun s2 u2 => wp_vbin fun s3 u3 => wp_vbin fun s4 u4 => wp_vbin fun s5 u5 =>
    wp_vbin fun s6 u6 => wp_vbin fun s7 u7 => ?_
  have a1 : ∀ l < 2, ∀ i < 8, word (s1.lane .xmm0 l) i = BitVec.ofNat 16 η - word (s.lane .xmm0 l) i := fun l hl i hi => by
    rw [u1.val l hl, VBinOp.sse, word_psubw _ _ hi, hc.c4 l hl i hi]
  have a2 : ∀ l < 2, ∀ i < 8, word (s2.lane .xmm2 l) i = (BitVec.ofNat 16 η - word (s.lane .xmm0 l) i).sshiftRight 15 := fun l hl i hi => by
    rw [u2.val l hl, word_psraw _ _ hi, a1 l hl i hi]; rfl
  have a3 : ∀ l < 2, ∀ i < 8, word (s3.lane .xmm1 l) i = (BitVec.ofNat 16 η - word (s.lane .xmm0 l) i).sshiftRight 15 &&& 0xE001#16 :=
    fun l hl i hi => by
      rw [u3.val l hl, VBinOp.sse, word_pand, a2 l hl i hi, u2.other _ (by decide) l hl, u1.other _ (by decide) l hl, hc.c5 l hl i hi]
  have a4 : ∀ l < 2, ∀ i < 8, word (s4.lane .xmm0 l) i = (BitVec.ofNat 16 η - word (s.lane .xmm0 l) i) +
      ((BitVec.ofNat 16 η - word (s.lane .xmm0 l) i).sshiftRight 15 &&& 0xE001#16) := fun l hl i hi => by
    rw [u4.val l hl, VBinOp.sse, word_paddw _ _ hi, a3 l hl i hi, u3.other _ (by decide) l hl, u2.other _ (by decide) l hl, a1 l hl i hi]
  have a5 : ∀ l < 2, ∀ i < 8, word (s5.lane .xmm2 l) i = (BitVec.ofNat 16 η - word (s.lane .xmm0 l) i).sshiftRight 15 &&& 0x007F#16 :=
    fun l hl i hi => by
      rw [u5.val l hl, VBinOp.sse, word_pand, u4.other _ (by decide) l hl, u3.other _ (by decide) l hl, a2 l hl i hi,
        u4.other _ (by decide) l hl, u3.other _ (by decide) l hl, u2.other _ (by decide) l hl, u1.other _ (by decide) l hl, hc.c6 l hl i hi]
  refine k s7 (fun r h0 h1 h2 l hl => ?_) (by rw [u7.gpr, u6.gpr, u5.gpr, u4.gpr, u3.gpr, u2.gpr, u1.gpr])
    (by rw [u7.mem, u6.mem, u5.mem, u4.mem, u3.mem, u2.mem, u1.mem]) (by rw [u7.rd, u6.rd, u5.rd, u4.rd, u3.rd, u2.rd, u1.rd])
    (by rw [u7.wr, u6.wr, u5.wr, u4.wr, u3.wr, u2.wr, u1.wr]) (fun l hl j hj y hy => ?_) (fun l hl j hj y hy => ?_)
  · rw [u7.other r h0 l hl, u6.other r h1 l hl, u5.other r h2 l hl, u4.other r h0 l hl, u3.other r h1 l hl, u2.other r h2 l hl, u1.other r h0 l hl]
  · rw [u7.other _ (by decide) l hl, u6.val l hl, VBinOp.sse, dword_lwd _ _ hj, a5 l hl j (by omega_using [hj]),
      u5.other _ (by decide) l hl, a4 l hl j (by omega_using [hj]), hy]
  · rw [u7.val l hl, VBinOp.sse, dword_hwd _ _ hj, u6.other _ (by decide) l hl, u6.other _ (by decide) l hl,
      a5 l hl _ (by omega_using [hj]), u5.other _ (by decide) l hl, a4 l hl _ (by omega_using [hj]), hy]

/-- Half-byte `k` of those at `p`. -/
abbrev hbAt (m : Mem) (p : Addr) (k : Nat) : BitVec 16 := word (m.readW (p + BitVec.ofNat 64 (16 * (k / 8))) 128) (k % 8)

/-- Sixteen half-bytes to coefficients. -/
theorem expandBody_ok {η : Nat} (hη : η = 2 ∨ η = 4) {s : State} (hc : EY η s)
    (h1 : InRegions (s.rd ++ s.wr) (s.gpr .rsi) 32) (h2 : InRegions s.wr (s.gpr .rdx) 32)
    (h3 : InRegions s.wr (s.gpr .rdx + BitVec.ofNat 64 32) 32) :
    WP isa (.block (rbExpandBodyY η)) s fun s' => (EY η s' ∧ s'.gpr .rsi = s.gpr .rsi + BitVec.ofNat 64 32 ∧
      s'.gpr .rdx = s.gpr .rdx + BitVec.ofNat 64 64 ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0) ∧
      ∃ X Y : BitVec 256, s'.mem = (s.mem.writeW (s.gpr .rdx) X).writeW (s.gpr .rdx + BitVec.ofNat 64 32) Y ∧
        ∀ j < 8, ∀ x < 16, (hbAt s.mem (s.gpr .rsi) j = BitVec.ofNat 16 x → X.extractLsb' (32 * j) 32 = outW η (BitVec.ofNat 16 x)) ∧
          (hbAt s.mem (s.gpr .rsi) (8 + j) = BitVec.ofNat 16 x → Y.extractLsb' (32 * j) 32 = outW η (BitVec.ofNat 16 x))) ∧
      Keep [.rsi, .rdx, .rcx] s s' := by
  rw [rbExpandBodyY, List.append_assoc, List.append_assoc]
  refine wp_vld256 (a := s.gpr .rsi) (by rw [ea_at, add_ofNat_zero]) h1 fun s1 u1 => E12Y.wp_vpermqD8 fun s2 u2 => ?_
  have c2 : EY η s2 := hc.of fun r hr l hl => by
    rw [u2.other r (by rintro rfl; revert hr; decide) l hl, u1.other r (by rintro rfl; revert hr; decide) l hl]
  have ld : ∀ l < 2, s1.lane .xmm0 l = s.mem.readW (s.gpr .rsi + BitVec.ofNat 64 (16 * l)) 128 := fun l hl => by
    rw [u1.val l hl, ← lane_readW256 _ _ hl]
    rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl <;> rfl
  have pl : ∀ l < 2, ∀ j < 4, word (s2.lane .xmm0 l) j = hbAt s.mem (s.gpr .rsi) (4 * l + j) ∧
      word (s2.lane .xmm0 l) (4 + j) = hbAt s.mem (s.gpr .rsi) (8 + (4 * l + j)) := fun l hl j hj => by
    rw [u2.val l hl, hbAt, hbAt, show (4 * l + j) / 8 = 0 by omega_using [hl, hj], show (8 + (4 * l + j)) / 8 = 1 by omega_using [hl, hj],
      show (4 * l + j) % 8 = 4 * l + j by omega_using [hl, hj], show (8 + (4 * l + j)) % 8 = 4 * l + j by omega_using [hl, hj],
      ← ld 0 (by decide), ← ld 1 (by decide)]
    rcases (by omega_using [hl] : l = 0 ∨ l = 1) with rfl | rfl
    · rw [ifp rfl, word_punpcklqdq _ _ (by omega_using [hj]), word_punpcklqdq _ _ (by omega_using [hj]), ifp hj,
        ifn (show ¬ 4 + j < 4 by omega_using []), Nat.add_sub_cancel_left, Nat.mul_zero, Nat.zero_add]
      exact ⟨rfl, rfl⟩
    · rw [ifn (by decide), word_punpckhqdq _ _ (by omega_using [hj]), word_punpckhqdq _ _ (by omega_using [hj]), ifp hj,
        ifn (show ¬ 4 + j < 4 by omega_using [])]
      exact ⟨rfl, rfl⟩
  rw [List.append_eq, List.nil_append, WP.block_append_iff]
  refine WP.mono (modY_ok hη c2) fun s3 ⟨v, u3, hv⟩ => ?_
  refine etaY_ok (c2.of fun r hr l hl => u3.other r (by rintro rfl; revert hr; decide) l hl) fun s4 o4 g4 m4 r4 w4 lo hi => ?_
  have g : s4.gpr = s.gpr := by rw [g4, u3.gpr, u2.gpr, u1.gpr]
  have m : s4.mem = s.mem := by rw [m4, u3.mem, u2.mem, u1.mem]
  have r : s4.rd = s.rd := by rw [r4, u3.rd, u2.rd, u1.rd]
  have w : s4.wr = s.wr := by rw [w4, u3.wr, u2.wr, u1.wr]
  refine wp_vst256 (a := s.gpr .rdx) (by rw [ea_at, g, add_ofNat_zero]) (by rw [w]; exact h2) fun s5 g5 l5 m5 r5 w5 =>
    wp_vst256 (a := s.gpr .rdx + BitVec.ofNat 64 32) (by rw [ea_at, g5, g]) (by rw [w5, w]; exact h3) fun s6 g6 l6 m6 r6 w6 =>
    wp_addi' fun s7 u7 => wp_addi' fun s8 u8 => D12Y.wp_subi' fun s9 u9 hz => WP.block_nil ?_
  have g' : s6.gpr = s.gpr := by rw [g6, g5, g]
  have cx : s8.gpr .rcx = s.gpr .rcx := by rw [u8.other _ (by decide), u7.other _ (by decide), g']
  have wd : ∀ l < 2, ∀ i < 8, ∀ x < 16, word (s2.lane .xmm0 l) i = BitVec.ofNat 16 x → word (s3.lane .xmm0 l) i = BitVec.ofNat 16 (modY η x) :=
    fun l hl i hi x hx h => by rw [u3.val l hl]; exact hv l hl i hi x hx h
  refine ⟨⟨hc.of fun r hr l hl => ?_, ?_, ?_, by rw [u9.gpr, cx]; rfl, by rw [hz, cx]; rfl, s4.ymm .xmm1, s4.ymm .xmm0, ?_, fun j hj x hx => ?_⟩, ?_⟩
  · rw [u9.lane, u8.lane, u7.lane, l6, l5, o4 r (by rintro rfl; revert hr; decide) (by rintro rfl; revert hr; decide)
      (by rintro rfl; revert hr; decide) l hl, u3.other r (by rintro rfl; revert hr; decide) l hl,
      u2.other r (by rintro rfl; revert hr; decide) l hl, u1.other r (by rintro rfl; revert hr; decide) l hl]
  · rw [u9.other _ (by decide), u8.other _ (by decide), u7.gpr, g']; rfl
  · rw [u9.other _ (by decide), u8.gpr, u7.other _ (by decide), g']; rfl
  · rw [u9.mem, u8.mem, u7.mem, m6, m5, m, State.ymm_eq s5, l5, l5, ← State.ymm_eq]
  · have hl : j / 4 < 2 := by omega_using [hj]
    have hr : j % 4 < 4 := by omega_using []
    have e : 4 * (j / 4) + j % 4 = j := by omega_using []
    obtain ⟨p1, p2⟩ := pl (j / 4) hl (j % 4) hr
    rw [e] at p1 p2
    have ex : ∀ r, (s4.ymm r).extractLsb' (32 * j) 32 = dword (s4.lane r (j / 4)) (j % 4) := fun r => by
      rw [State.ymm_eq, Arith.extract_ymm _ _ hj]
      by_cases h4 : j < 4
      · rw [ifp h4, show j / 4 = 0 by omega_using [h4], show j % 4 = j by omega_using [h4]]
      · rw [ifn h4, show j / 4 = 1 by omega_using [h4, hj], show j % 4 = j - 4 by omega_using [h4, hj]]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [ex, lo _ hl _ hr _ (wd _ hl _ (by omega_using [hr]) x hx (p1.trans h))]; exact outW_mod hη x hx
    · rw [ex, hi _ hl _ hr _ (wd _ hl _ (by omega_using [hr]) x hx (p2.trans h))]; exact outW_mod hη x hx
  · exact ⟨fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [u9.other r hr.2.2, u8.other r hr.2.1, u7.other r hr.1, g'],
      by rw [u9.rd, u8.rd, u7.rd, r6, r5, r], by rw [u9.wr, u8.wr, u7.wr, w6, w5, w]⟩

/-- The constants and the pointers. -/
theorem expandArgs_ok {η : Nat} (hη : η = 2 ∨ η = 4) (s : State) :
    WP isa (.block (rbExpandConstsY η ++ ([.mov .rsi (.reg .rbx), .alu .add .rsi (.imm (BitVec.ofNat 32 oNib)), .mov .rdx (.reg .r15),
      .mov32 .rcx (.imm 16)] : List Instr))) s fun s' => (EY η s' ∧ s'.gpr .rsi = s.gpr .rbx + BitVec.ofNat 64 1384 ∧
        s'.gpr .rdx = s.gpr .r15 ∧ s'.gpr .rcx = BitVec.ofNat 64 16 ∧ s'.mem = s.mem) ∧ Keep [.rsi, .rdx, .rcx, .r11] s s' := by
  have hrow : rbEtaRow η < 2 ^ 31 ∧ ∃ o, rbEtaRow η = 8 * o ∧ o + 4 ≤ rbTblY.length ∧ (∀ l < 2, ∀ i < 8, word (if l = 0 then
      rbTblY.getD (o + 1) 0 ++ rbTblY.getD o 0 else rbTblY.getD (o + 3) 0 ++ rbTblY.getD (o + 2) 0) i = BitVec.ofNat 16 η) := by
    rcases hη with rfl | rfl
    · exact ⟨by decide, 12, rfl, by decide, by decide⟩
    · exact ⟨by decide, 16, rfl, by decide, by decide⟩
  obtain ⟨hr1, o, hr2, ho, hrv⟩ := hrow
  refine WP.cons (s' := s.setReg .r11 (s.syms rbTblName)) rfl ?_
  have u0 := GUpd.setReg s .r11 (s.syms rbTblName)
  generalize s.setReg .r11 (s.syms rbTblName) = s0 at u0 ⊢
  have t0 : s0.gpr .r11 = s0.syms rbTblName := by rw [u0.gpr, u0.syms]
  refine wp_vtbl (o := o) t0 (by rw [tbl_ea _ _ hr1 t0, hr2]) ho fun s1 u1 => ?_
  have t1 : s1.gpr .r11 = s1.syms rbTblName := by rw [u1.gpr, u1.syms, t0]
  refine wp_vtbl (o := 20) t1 (tbl_ea _ _ (by decide) t1) (by decide) fun s2 u2 => ?_
  have t2 : s2.gpr .r11 = s2.syms rbTblName := by rw [u2.gpr, u2.syms, t1]
  refine wp_vtbl (o := 24) t2 (tbl_ea _ _ (by decide) t2) (by decide) fun s3 u3 => ?_
  have t3 : s3.gpr .r11 = s3.syms rbTblName := by rw [u3.gpr, u3.syms, t2]
  refine wp_vtbl (o := 28) t3 (tbl_ea _ _ (by decide) t3) (by decide) fun s4 u4 => ?_
  have g4 : s4.gpr = s0.gpr := by rw [u4.gpr, u3.gpr, u2.gpr, u1.gpr]
  refine WP.cons (s' := s4.setReg .rsi (s4.gpr .rbx)) rfl ?_
  have u5 := GUpd.setReg s4 .rsi (s4.gpr .rbx)
  generalize s4.setReg .rsi (s4.gpr .rbx) = s5 at u5 ⊢
  refine wp_addi' fun s6 u6 => WP.cons (s' := s6.setReg .rdx (s6.gpr .r15)) rfl ?_
  have u7 := GUpd.setReg s6 .rdx (s6.gpr .r15)
  generalize s6.setReg .rdx (s6.gpr .r15) = s7 at u7 ⊢
  refine D12Y.wp_mov32i fun s8 u8 => WP.block_nil ⟨⟨⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩, ?_, ?_, ?_, ?_⟩, ⟨fun r hr => ?_, ?_, ?_⟩⟩
  · rw [u8.lane, u7.lane, u6.lane, u5.lane, u4.other _ (by decide) l hl, u3.other _ (by decide) l hl, u2.other _ (by decide) l hl, u1.val l hl]
    exact hrv l hl
  · rw [u8.lane, u7.lane, u6.lane, u5.lane, u4.other _ (by decide) l hl, u3.other _ (by decide) l hl, u2.val l hl]
    revert l; decide
  · rw [u8.lane, u7.lane, u6.lane, u5.lane, u4.other _ (by decide) l hl, u3.val l hl]
    revert l; decide
  · rw [u8.lane, u7.lane, u6.lane, u5.lane, u4.val l hl]
    revert l; decide
  · rw [u8.other _ (by decide), u7.other _ (by decide), u6.gpr, u5.gpr, g4, u0.other _ (by decide)]; rfl
  · rw [u8.other _ (by decide), u7.gpr, u6.other _ (by decide), u5.other _ (by decide), g4, u0.other _ (by decide)]
  · rw [u8.gpr]; rfl
  · rw [u8.mem, u7.mem, u6.mem, u5.mem, u4.mem, u3.mem, u2.mem, u1.mem, u0.mem]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [u8.other r hr.2.2.1, u7.other r hr.2.1, u6.other r hr.1, u5.other r hr.1, g4, u0.other r hr.2.2.2]
  · rw [u8.rd, u7.rd, u6.rd, u5.rd, u4.rd, u3.rd, u2.rd, u1.rd, u0.rd]
  · rw [u8.wr, u7.wr, u6.wr, u5.wr, u4.wr, u3.wr, u2.wr, u1.wr, u0.wr]

/-- After `i` iterations of `rbExpandY`. -/
structure ExY (σ : State) (pos : BitVec 64) (A : List Nat) (i : Nat) (s : State) : Prop where
  dn : Dn σ pos A s
  cs : EY (etaOf σ) s
  rsi : s.gpr .rsi = (spOf σ pos).at' (1384 + 32 * i)
  rdx : s.gpr .rdx = σ.gpr .rdx + BitVec.ofNat 64 (64 * i)
  val : ∀ k < 16 * i, k < A.length → coeffAt s.mem (σ.gpr .rdx) k = outW (etaOf σ) (BitVec.ofNat 16 (A.getD k 0))

section
variable {σ : State} {pos : BitVec 64} (hp : rbK.pre σ)
include hp

theorem expand_step {A : List Nat} {i : Nat} (hi : i < 16) {s : State} (h : ExY σ pos A i s) :
    WP isa (.block (rbExpandBodyY (etaOf σ))) s fun s' => ExY σ pos A (i + 1) s' ∧ s'.gpr .rcx = s.gpr .rcx - 1 ∧
      s'.zf = some (s.gpr .rcx - 1 == 0) := by
  have hp' := spOk (pos := pos) hp
  have ha : ∀ d, d + 32 ≤ 1024 → InRegions s.wr (σ.gpr .rdx + BitVec.ofNat 64 d) 32 := fun d hd =>
    ⟨pR (σ.gpr .rdx), by rw [h.dn.env.wr, hp.2.1]; simp, Offset.contains_base _ hd (by omega_using [hd])⟩
  refine WP.mono (expandBody_ok (RejBounded.eta hp) h.cs (by rw [h.rsi]; exact inScrRd hp' h.dn.env (by omega_using [hi]))
    (by rw [h.rdx]; exact ha _ (by omega_using [hi])) (by rw [h.rdx, offAdd]; exact ha _ (by omega_using [hi])))
    fun s' ⟨⟨hc, hsi, hdx, hcx, hz, X, Y, hm, hXY⟩, hk⟩ => ⟨?_, hcx, hz⟩
  have e1 : s.gpr .rdx = Arith.coeffAddr (σ.gpr .rdx) (16 * i) := by
    rw [h.rdx]; exact congrArg (σ.gpr .rdx + BitVec.ofNat 64 ·) (by omega_using [])
  have e2 : s.gpr .rdx + BitVec.ofNat 64 32 = Arith.coeffAddr (σ.gpr .rdx) (16 * i + 8) := by
    rw [h.rdx, offAdd]; exact congrArg (σ.gpr .rdx + BitVec.ofNat 64 ·) (by omega_using [])
  have lw : ∀ e < 16, 16 * i + e < A.length → hbAt s.mem (s.gpr .rsi) e = BitVec.ofNat 16 (A.getD (16 * i + e) 0) ∧
      A.getD (16 * i + e) 0 < 16 := fun e he hl => by
    refine ⟨?_, ?_⟩
    · rw [hbAt, word_readW _ _ (Nat.mod_lt _ (by decide)), h.rsi, at_add, at_add, ← h.dn.wds _ hl, at_add]
      rw [show 1384 + 32 * i + 16 * (e / 8) + 2 * (e % 8) = 1384 + 2 * (16 * i + e) by omega_using []]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
      exact Nat.lt_of_lt_of_le (h.dn.lt _ (List.getElem_mem hl)) (Nat.le_succ_of_le (rbB_le _))
  rw [e2, e1] at hm
  have hf : Frame [pR (σ.gpr .rdx)] s.mem s'.mem := by
    rw [hm]; exact Arith.frame_write2Y (Frame.refl _ _) (by omega_using [hi]) (by omega_using [hi]) X Y
  refine ⟨dn_poly hp h.dn hf (hk.mono (by decide)), hc, by rw [hsi, h.rsi, at_add, Nat.mul_succ, Nat.add_assoc],
    by rw [hdx, h.rdx, offAdd, Nat.mul_succ], fun k hk hl => ?_⟩
  rw [hm, Arith.coeffAt_write256 _ _ (by omega_using [hi]) _ (by omega_using [hi, hk]),
    Arith.coeffAt_write256 _ _ (by omega_using [hi]) _ (by omega_using [hi, hk])]
  by_cases h1 : 16 * i + 8 ≤ k
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
    have hj : j < 8 := by omega_using [hk]
    rw [Nat.add_assoc] at hl
    obtain ⟨w1, w2⟩ := lw (8 + j) (by omega_using [hj]) hl
    rw [ifp ⟨h1, by omega_using [hj]⟩, Nat.add_sub_cancel_left, (hXY j hj _ w2).2 w1, Nat.add_assoc]
  · rw [ifn (fun h => h1 h.1)]
    by_cases h2 : 16 * i ≤ k
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2
      have hj : j < 8 := by omega_using [h1]
      obtain ⟨w1, w2⟩ := lw j (by omega_using [hj]) hl
      rw [ifp ⟨h2, by omega_using [hj]⟩, Nat.add_sub_cancel_left, (hXY j hj _ w2).1 w1]
    · rw [ifn (fun h => h2 h.1)]
      exact h.val k (by omega_using [h2]) hl

theorem expandY_ok {A : List Nat} {s : State} (h : Dn σ pos A s) : WP isa (rbExpandY (etaOf σ)) s (Sx σ pos A) := by
  refine WP.seq (WP.mono (Q := fun s' : State => ExY σ pos A 0 s' ∧ s'.gpr .rcx = BitVec.ofNat 64 16) ?_ fun _ ⟨h1, hcx⟩ =>
    WP.seq (WP.mono (wp_countdown (by decide) (by decide) (ExY σ pos A) (fun _ hi _ hI _ => expand_step hp hi hI) (fun _ h => h) h1 hcx)
      fun s2 h2 => wp_vzu fun s3 g3 m3 r3 w3 => WP.block_nil ⟨dn_poly hp h2.dn (by rw [m3]; exact Frame.refl _ _)
        ⟨fun _ _ => by rw [g3], r3, w3⟩, by rw [m3]; exact h2.val⟩))
  refine WP.mono (expandArgs_ok (RejBounded.eta hp) s) fun s' ⟨⟨hc, hsi, hdx, hcx, hm⟩, hk⟩ => ⟨⟨dn_poly hp h
    (by rw [hm]; exact Frame.refl _ _) (hk.mono (by decide)), hc, by rw [hsi, h.env.rbx], ?_, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩, hcx⟩
  rw [hdx, h.env.r15]; exact (BitVec.add_zero _).symm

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

theorem ay_rax {σ : State} {pos : BitVec 64} {t₀ t : Nat} (ht : Hb t₀ t) {s : State} (h : AY σ pos t₀ t s) :
    (s.gpr .rax).toNat = 2 * nbM (etaOf σ) (fun k => (Zb σ (t + k)).toNat) 1 ∧ s.gpr .r9 = (spOf σ pos).at' 1384 ∧
      s.gpr .rdi = BitVec.ofNat 64 (Ac σ (t + 4)).length ∧ s.gpr .rsi = (spOf σ pos).at' (840 + t) := by
  obtain ⟨s₁, X, hc, hb, hv⟩ := h.ex
  have a1 : Ac σ (t + 4) = Ac σ t ++ (setBits (nbM (etaOf σ) (fun k => (Zb σ (t + k)).toNat) 0)).map fun i =>
      nb (fun k => (Zb σ (t + k)).toNat) (8 * 0 + i) := ac_four (t := t) (l := 0) (by decide) fun _ _ => rfl
  have l0 := setBits_length_le (nbM (etaOf σ) (fun k => (Zb σ (t + k)).toNat) 0)
  have hA := hc.ls.len_lt ht
  refine ⟨hv.rax, (hv.gpr _ (by decide) (by decide) (by decide)).trans hc.ls.r9, ?_,
    (hv.gpr _ (by decide) (by decide) (by decide)).trans hc.ls.rsi⟩
  apply BitVec.eq_of_toNat_eq
  rw [hv.rdi, rdiN ht hc.ls, a1, List.length_append, List.length_map, ofNat64_toNat (by omega_using [l0, hA])]

section
variable {pos : BitVec 64} {η : Nat} (hη : η = 2 ∨ η = 4)

theorem half_ct {t₀ t : Nat} (ht : Hb t₀ t) : RelCT isa (RR η fun σ => HS σ pos t₀ t) rbHalfY (RR η fun σ => HS σ pos t₀ (t + 8)) := by
  have hle := ht.2.2
  refine RelCT.seq (relI (I' := fun σ => CY σ pos t₀ t) (fun σ s hp _ h => cand_ok hp ht h)
    (taintRel [.rsi] (fun x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      rw [h₁.2.rsi, h₂.2.rsi]; exact at_pub (spPub hq) _) (by taint_decide))) ?_
  refine RelCT.seq (relI (I' := fun σ => AY σ pos t₀ t) (fun σ s hp _ h => putA_ok hp ht h)
    (taintRel [.rax, .r9, .rdi] (fun x y ⟨σ₁, σ₂, p₁, _, hq, h₁, h₂⟩ r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · apply BitVec.eq_of_toNat_eq
        rw [h₁.2.rax, h₂.2.rax, nbM_pub hq p₁ hle (by decide), nbM_pub hq p₁ hle (by decide)]
      · rw [h₁.2.ls.r9, h₂.2.ls.r9]; exact at_pub (spPub hq) _
      · rw [h₁.2.ls.rdi, h₂.2.ls.rdi, pub_len hq p₁ (by omega_using [hle])]) (by taint_decide))) ?_
  refine relI (fun σ s hp _ h => putB_ok hp ht h)
    (taintRel [.rax, .r9, .rdi, .rsi] (fun x y ⟨σ₁, σ₂, p₁, _, hq, h₁, h₂⟩ r hr => by
      obtain ⟨a₁, b₁, d₁, e₁⟩ := ay_rax ht h₁.2
      obtain ⟨a₂, b₂, d₂, e₂⟩ := ay_rax ht h₂.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · apply BitVec.eq_of_toNat_eq
        rw [a₁, a₂, nbM_pub hq p₁ hle (by decide)]
      · rw [b₁, b₂]; exact at_pub (spPub hq) _
      · rw [d₁, d₂, pub_len hq p₁ (by omega_using [hle])]
      · rw [e₁, e₂]; exact at_pub (spPub hq) _) (by taint_decide))

theorem body_ct (t : Nat) : RelCT isa (RR η fun σ s => LS σ pos 272 16 t s ∧ YC (etaOf σ) s)
    (.seq rbHalfY (.seq rbHalfY (.block (rbEnd 16))))
    (RR η fun σ s => ((∃ s₀, LS σ pos 272 16 t s₀) ∧ PB σ pos 272 (t + 16) (Ac σ (t + 16)) s ∧
      s.zf = some (decide (Lst σ 272 (t + 16)))) ∧ YC (etaOf σ) s) := by
  refine relI (fun σ s hp _ h => WP.mono (iter_ok hp h.1 h.2) fun _ h' => ⟨⟨⟨s, h.1⟩, h'.1⟩, h'.2⟩) ?_
  by_cases hle : t + 16 ≤ 272
  · exact RelCT.seq (RelCT.mono (half_ct (t₀ := t) (t := t) ⟨Nat.le_refl _, Nat.le_add_right _ _, by omega_using [hle]⟩)
        (fun _ _ ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁, p₂, hq, ⟨h₁.1, .of h₁.2.1 h₁.2.2⟩, ⟨h₂.1, .of h₂.2.1 h₂.2.2⟩⟩) fun _ _ h => h)
      (RelCT.seq (half_ct ⟨Nat.le_add_right _ _, Nat.le_refl _, hle⟩) (taintRel [] nil_regs (by taint_decide)))
  · exact RelCT.of_false fun _ _ ⟨_, _, _, _, _, h, _⟩ => hle h.2.1.add_le

include hη

theorem first_ct (pos : BitVec 64) : RelCT isa (RR η fun σ => LS σ pos 272 8 0) (rbLoopY η)
    fun x y => ∃ t, RR η (fun σ => LE σ pos 272 t) x y := by
  have hc : ∃ h : VG.Taint.Hint X86_64.Taint.T, (taint.check (X86_64.Taint.ofRegs []) (.block (rbConstsY η)) h).isSome = true := by
    rcases hη with rfl | rfl <;> exact ⟨_, by taint_decide⟩
  obtain ⟨_, hc⟩ := hc
  refine RelCT.seq (relI (I' := fun σ s => LS σ pos 272 16 0 s ∧ YC (etaOf σ) s) (fun σ s hp e h => by subst e; exact start_ok hp h)
    (taintRel [] nil_regs hc)) (RelCT.seq (loopGen_ct (by decide) (by decide) (by decide) body_ct 0) ?_)
  apply RelCT.exists_
  intro t
  exact RelCT.mono (relI (I' := fun σ => LE σ pos 272 t)
    (fun σ s _ _ h => wp_vzu fun s3 g3 m3 r3 w3 => WP.block_nil (le_same h g3 m3 r3 w3)) (taintRel [] nil_regs (by taint_decide)))
    (fun _ _ h => h) fun _ _ h => ⟨t, h⟩

end

theorem verified : Verified X86_64.target rejBoundedAvx2 (Sample.rejBoundedContract X86_64.abi 16) :=
  verifiedWith (fun _ _ _ hp h => first_ok hp h) (fun _ _ _ _ hp h => expandY_ok hp h) mx_avx2 (fun _ hη pos => first_ct hη pos)
    fun _ hη => by rcases hη with rfl | rfl <;> exact ⟨_, by taint_decide⟩

theorem verified_ret : RetPub (Sample.rejBoundedContract X86_64.abi 16) rejBoundedAvx2 :=
  retPub verified (correct (fun _ _ _ hp h => first_ok hp h) (fun _ _ _ _ hp h => expandY_ok hp h) mx_avx2)

end VG.Proof.MlDsa.X86_64.Sample.RejBoundedY
