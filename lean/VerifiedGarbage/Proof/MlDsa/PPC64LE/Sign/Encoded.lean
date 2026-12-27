module

-- separate module: its proof, generic over the two functions it calls, builds in parallel with those of the primitives, which `Inst` also imports
public import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sign.Inst
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Message.Sign
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.PreparedKey.Prepare
public import VerifiedGarbage.Proof.MlDsa.PPC64LE.Sign.Entry
import VerifiedGarbage.Proof.MlDsa.PPC64LE.Message.SignCT
import VerifiedGarbage.Proof.MlDsa.Sign.Leak
import VerifiedGarbage.Proof.MlDsa.KeyForm
import VerifiedGarbage.Proof.MlDsa.Message.Common
import VerifiedGarbage.Proof.Ed25519.PPC64LE.Whole.Common
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlKem.PPC64LE.SampleCT
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
meta import VerifiedGarbage.Impl.MlDsa.PPC64LE.Sign.Inst
meta import VerifiedGarbage.Proof.MlDsa.PPC64LE.Message.SignCT
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Taint

/-!
# ML-DSA signing on PPC64LE: `vg_mldsa*_sign`

`signEncoded` (`Impl/MlDsa/PPC64LE/Sign/Inst.lean`) prepares a matrix key in
its working space and signs with it. The proof is as `sign_message`'s
(`Proof/MlDsa/PPC64LE/Message/Sign.lean`), whose lemmas on the saved
registers it uses: the setup keeps `EInv`; preparing the key leaves the key's
encoding, its rows and its flag (`Prepared`), which is what the signing
function on a matrix key asks for; and that gives the result. Two runs that
agree on what `signContract` makes public agree on `ρ`, and so on the flag,
which the signing function may leak.
-/

@[expose] public section

namespace VG.Proof.MlDsa.PPC64LE.Sign.Encoded

open VG VG.PPC64LE
open VG.Impl.MlDsa.PPC64LE.Sign
open VG.Impl.MlDsa.PPC64LE.Message (oE base)
open VG.Impl.Ed25519.PPC64LE.Whole (saveRegs restoreRegs)
open VG.Impl.Sha3.PPC64LE.Stream (mov)
open VG.Proof.Ed25519.PPC64LE.Whole (Inv slotArea restore_ok restoreList)
open VG.Proof.X25519.PPC64LE (Upd)
open VG.Proof.MlDsa.PPC64LE.Message (eAt e_add base_ok setup_ok inv_rebase ce_gpr ct_prog)
open VG.Proof.MlDsa.PPC64LE.KeyGen (reg)
open VG.Proof.MlKem.PPC64LE.Sample (relct_wp)
open VG.Proof.MlDsa.Prepare (Prepared secretContract keyB)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-! ## The precondition -/

/-- The bytes of `scratch`. -/
abbrev cLen (p : Params) : Nat := scratchWords p * 8

/-- `signContract`'s precondition, by register. -/
structure EPre (p : Params) (STK : Nat) (s : State) : Prop where
  stk : STK ≤ s.sp.toNat
  rd : s.rd = [reg (sSk s) p.skLen, reg (sMu s) 64, reg (sRnd s) 32]
  wr : s.wr = [reg (sSig s) p.sigLen, reg (sScr s) (cLen p)]
  d_kg : (reg (sSk s) p.skLen).Disjoint (reg (sSig s) p.sigLen)
  d_kc : (reg (sSk s) p.skLen).Disjoint (reg (sScr s) (cLen p))
  d_mg : (reg (sMu s) 64).Disjoint (reg (sSig s) p.sigLen)
  d_mc : (reg (sMu s) 64).Disjoint (reg (sScr s) (cLen p))
  d_rg : (reg (sRnd s) 32).Disjoint (reg (sSig s) p.sigLen)
  d_rc : (reg (sRnd s) 32).Disjoint (reg (sScr s) (cLen p))
  d_gc : (reg (sSig s) p.sigLen).Disjoint (reg (sScr s) (cLen p))
  b_k : (below s.sp STK).Disjoint (reg (sSk s) p.skLen)
  b_m : (below s.sp STK).Disjoint (reg (sMu s) 64)
  b_r : (below s.sp STK).Disjoint (reg (sRnd s) 32)
  b_g : (below s.sp STK).Disjoint (reg (sSig s) p.sigLen)
  b_c : (below s.sp STK).Disjoint (reg (sScr s) (cLen p))
  l_k : (⟨s.sp + 16, 8⟩ : Region).Disjoint (reg (sSk s) p.skLen)
  l_m : (⟨s.sp + 16, 8⟩ : Region).Disjoint (reg (sMu s) 64)
  l_r : (⟨s.sp + 16, 8⟩ : Region).Disjoint (reg (sRnd s) 32)
  l_g : (⟨s.sp + 16, 8⟩ : Region).Disjoint (reg (sSig s) p.sigLen)
  l_c : (⟨s.sp + 16, 8⟩ : Region).Disjoint (reg (sScr s) (cLen p))
  f_k : (sSk s).toNat + p.skLen ≤ 2 ^ 64
  f_m : (sMu s).toNat + 64 ≤ 2 ^ 64
  f_r : (sRnd s).toNat + 32 ≤ 2 ^ 64
  f_g : (sSig s).toNat + p.sigLen ≤ 2 ^ 64
  f_c : (sScr s).toNat + cLen p ≤ 2 ^ 64

theorem epre_of {p : Params} {k : Nat} {s : State} (h : (signContract p PPC64LE.abi (k + 1)).pre s) :
    EPre p (k + 1) s := by
  sig_pre [signContract, signSig, PPC64LE.abi, PPC64LE.argRegs] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, l1, l2, l3, l4, l5, h15, h16, h17, h18,
    h19⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, l1, l2, l3, l4, l5, h15, h16, h17, h18, h19⟩

/-- What the proof uses of a parameter set. -/
structure EF (p : Params) : Prop where
  fits : oE (kWords p) + oKey + kLen p ≤ cLen p
  lt : cLen p < 2 ^ 31
  prep : prepareScratchWords * 8 ≤ kWords p * 8
  sk : p.skLen < 2 ^ 15
  pos : 0 < kLen p

theorem ef {p : Params} (h : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) : EF p := by
  rcases h with rfl | rfl | rfl <;>
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## The invariant -/

/-- The matrix key, from `scratch`. -/
abbrev kAt (p : Params) (x : Addr) : Addr := eAt (kWords p) x + BitVec.ofNat 64 oKey

/-- What the registers hold: the arguments, and `E`. -/
def encV (p : Params) (s : State) : Reg → BitVec 64
  | .r25 => sSk s | .r26 => sMu s | .r27 => sRnd s | .r28 => sSig s | .r29 => sScr s
  | .r30 => eAt (kWords p) (sScr s) | _ => 0

/-- What the body may write. -/
abbrev eW (p : Params) (STK : Nat) (s : State) : List Region :=
  [reg (sScr s) (cLen p), reg (sSig s) p.sigLen, below s.sp STK]

abbrev EInv (p : Params) (STK : Nat) (s : State) : State → Prop :=
  Inv s (eAt (kWords p) (sScr s)) 0 encRegs (encV p s) (eW p STK s)

theorem encRegs_pres : ∀ r ∈ encRegs, r ∈ preserved := by decide

section
variable {p : Params} {STK : Nat} {s : State} (hF : EF p) (hp : EPre p STK s)

theorem i_e {t : State} (h : EInv p STK s t) : t.gpr .r30 = eAt (kWords p) (sScr s) := h.regs _ (by decide)

include hF

/-- A region of `scratch` from `E`. -/
theorem e_sub {d n : Nat} (h : d + n ≤ oKey + kLen p) :
    Region.Sub ⟨eAt (kWords p) (sScr s) + BitVec.ofNat 64 d, n⟩ (reg (sScr s) (cLen p)) := by
  have := hF.fits
  rw [e_add]; exact Offset.sub_base _ (by omega_using [h, this])

/-- The working space of the functions called. -/
theorem w_sub {n : Nat} (h : n ≤ kWords p * 8) : Region.Sub (reg (sScr s) n) (reg (sScr s) (cLen p)) := by
  have := hF.fits
  exact Region.sub_prefix (by simp only [oE] at this; omega_using [h, this])

/-- A region from `E` lies apart from the working space of the functions called. -/
theorem e_w {d n m : Nat} (h : d + n ≤ oKey + kLen p) (hm : m ≤ kWords p * 8) :
    Region.Disjoint (reg (sScr s) m) ⟨eAt (kWords p) (sScr s) + BitVec.ofNat 64 d, n⟩ := by
  have h1 := hF.fits; have h2 := hF.lt
  rw [e_add]; exact Offset.base_disjoint _ (by simp only [oE]; omega_using [hm]) (by omega_using [h, h1, h2])

theorem slot_w {m : Nat} (hm : m ≤ kWords p * 8) :
    (slotArea (eAt (kWords p) (sScr s)) 0 encRegs).Disjoint (reg (sScr s) m) :=
  (e_w hF (show 0 + 56 ≤ oKey + kLen p by simp only [oKey]; omega_using []) hm).symm

theorem slot_k : (slotArea (eAt (kWords p) (sScr s)) 0 encRegs).Disjoint (reg (kAt p (sScr s)) (kLen p)) := by
  have h1 := hF.fits; have h2 := hF.lt
  exact Offset.disjoint _ (.inl (by decide)) (by decide) (by omega_using [h1, h2])

theorem slot_sub : Region.Sub (slotArea (eAt (kWords p) (sScr s)) 0 encRegs) (reg (sScr s) (cLen p)) :=
  e_sub hF (show 0 + 56 ≤ oKey + kLen p by simp only [oKey]; omega_using [])

theorem key_sub : Region.Sub (reg (kAt p (sScr s)) (kLen p)) (reg (sScr s) (cLen p)) := e_sub hF (Nat.le_refl _)

include hp

theorem key_fit : (kAt p (sScr s)).toNat + kLen p ≤ 2 ^ 64 := by
  have h1 := hF.fits; have h2 := hF.lt; have h3 := hp.f_c; have h4 := hF.pos
  rw [kAt, e_add, VG.Proof.MlDsa.Message.toNat_add_ofNat (by omega_using [h1, h3, h4])]; omega_using [h1, h3]

theorem e_in {t : State} (hw : t.wr = s.wr) {d n : Nat} (h : d + n ≤ oKey + kLen p) :
    InRegions t.wr (eAt (kWords p) (sScr s) + BitVec.ofNat 64 d) n := by
  have h1 := hF.fits; have h2 := hF.lt
  rw [hw, hp.wr, e_add]
  exact ⟨reg (sScr s) (cLen p), by simp, Offset.contains_base _ (by omega_using [h, h1]) (by omega_using [h, h1, h2])⟩

omit hF hp in
/-- The inputs, while the body runs: none of them is in `eW`. -/
theorem i_keep {t : State} (h : EInv p STK s t) {R : Region} (hn : R.len < 2 ^ 64)
    (hg : R.Disjoint (reg (sSig s) p.sigLen)) (hc : R.Disjoint (reg (sScr s) (cLen p)))
    (hb : (below s.sp STK).Disjoint R) : bytesAt t.mem R.base R.len = bytesAt s.mem R.base R.len := by
  refine Proof.Sha3.PPC64LE.Pieces.bytes_keep h.frame hn fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact hc
  · exact hg
  · exact hb.symm

/-! ## The setup -/

theorem setup_wp : WP isa (.block (encEnter p)) s (EInv p STK s) := by
  have h1 := hF.fits; have h2 := hF.lt
  unfold encEnter
  refine WP.block_append_iff.mpr (WP.mono (base_ok (by simp only [oKey] at h1; omega_using [h1, h2]) (by decide) s)
    fun u₁ ⟨h₁, l₁⟩ => ?_)
  rw [← List.append_nil (saveRegs _ _ _ ++ _)]
  refine setup_ok (v := encV p s) (W := eW p STK s) (by decide) (by decide) (by decide)
    (fun q hq => by
      rw [h₁.gpr]
      have : q.2 + 8 ≤ oKey := by revert q; decide
      exact e_in hF hp h₁.wr (by omega_using [this]))
    ⟨reg (sScr s) (cLen p), by simp, by rw [h₁.gpr]; exact slot_sub hF⟩ rfl (by decide) (by decide) (fun q hq => by
      simp only [encMs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      iterate 5 exact (h₁.other _ (by decide)).symm
      exact h₁.gpr.symm)
    fun t₁ i₁ => WP.block_nil ?_
  rw [h₁.gpr] at i₁
  exact inv_rebase i₁ encRegs_pres h₁.rd h₁.wr h₁.sp l₁
    (fun r hr => h₁.other r fun e => by revert hr; rw [e]; decide) h₁.mem

end

/-! ## Preparing the key -/

/-- After the arguments of the first call. -/
structure PA (p : Params) (STK : Nat) (s u : State) : Prop where
  inv : EInv p STK s u
  r3 : u.gpr .r3 = sSk s
  r4 : u.gpr .r4 = kAt p (sScr s)
  r5 : u.gpr .r5 = sScr s

theorem prepArgs_ok {p : Params} {STK : Nat} {s t : State} (h : EInv p STK s t) :
    WP isa (.block prepArgs) t (PA p STK s) := by
  have g25 : t.gpr .r25 = sSk s := h.regs _ (by decide)
  have g29 : t.gpr .r29 = sScr s := h.regs _ (by decide)
  have g30 := i_e h
  unfold prepArgs mov
  refine Proof.Ed25519.PPC64LE.Whole.args3_ok (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) fun u hu a3 a4 a5 =>
    ⟨h.step encRegs_pres hu.rd hu.wr hu.sp hu.pres (by rw [hu.mem]; exact Frame.refl _ _)
      (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil), ?_, ?_, ?_⟩
  · rw [a3, g25, BitVec.add_zero]
  · rw [a4, g30]
  · rw [a5, g29, BitVec.add_zero]

abbrev pRd (p : Params) (s : State) : List Region := [reg (sSk s) p.skLen]
abbrev pWr (p : Params) (s : State) : List Region :=
  [reg (kAt p (sScr s)) (kLen p), reg (sScr s) (prepareScratchWords * 8)]

theorem prep_pre {p : Params} {k : Nat} {x : State} {a b c : Addr} (g3 : x.gpr .r3 = a) (g4 : x.gpr .r4 = b)
    (g5 : x.gpr .r5 = c) (hrd : x.rd = [reg a p.skLen]) (hwr : x.wr = [reg b (kLen p), reg c (prepareScratchWords * 8)])
    (hsp : k + 1 ≤ x.sp.toNat)
    (d1 : (reg a p.skLen).Disjoint (reg b (kLen p))) (d2 : (reg a p.skLen).Disjoint (reg c (prepareScratchWords * 8)))
    (d3 : (reg b (kLen p)).Disjoint (reg c (prepareScratchWords * 8)))
    (b1 : (below x.sp (k + 1)).Disjoint (reg a p.skLen)) (b2 : (below x.sp (k + 1)).Disjoint (reg b (kLen p)))
    (b3 : (below x.sp (k + 1)).Disjoint (reg c (prepareScratchWords * 8)))
    (l1 : (⟨x.sp + 16, 8⟩ : Region).Disjoint (reg a p.skLen)) (l2 : (⟨x.sp + 16, 8⟩ : Region).Disjoint (reg b (kLen p)))
    (l3 : (⟨x.sp + 16, 8⟩ : Region).Disjoint (reg c (prepareScratchWords * 8)))
    (f1 : a.toNat + p.skLen ≤ 2 ^ 64) (f2 : b.toNat + kLen p ≤ 2 ^ 64) (f3 : c.toNat + prepareScratchWords * 8 ≤ 2 ^ 64) :
    (secretContract p PPC64LE.abi (k + 1)).pre x := by
  sig_pre [secretContract, prepareSecretKeyMatrixSig, PPC64LE.abi, PPC64LE.argRegs]
  simp only [g3, g4, g5]
  exact ⟨hsp, hrd, hwr, d1, d2, d3, b1, b2, b3, l1, l2, l3, f1, f2, f3⟩

section
variable {p : Params} {STK : Nat} {s : State} (hF : EF p) (hp : EPre p STK s)
include hF hp

theorem prepCall_pre {k : Nat} (hk : k + 1 ≤ STK) {u : State} (h : PA p STK s u) :
    (secretContract p PPC64LE.abi (k + 1)).pre (u.callEntry.withRegions (pRd p s) (pWr p s)) ∧
      PPC64LE.Covers (pRd p s ++ pWr p s) (u.rd ++ u.wr) ∧ PPC64LE.Covers (pWr p s) u.wr := by
  have hs := hp.stk
  have usp : u.sp = s.sp := h.inv.sp
  have bs : Region.Sub (below s.sp (k + 1)) (below s.sp STK) := below_sub (by omega_using [hk]) (by omega_arith)
  have cs : Region.Sub (reg (sScr s) (prepareScratchWords * 8)) (reg (sScr s) (cLen p)) := w_sub hF hF.prep
  have ks := key_sub (s := s) hF
  have fc := hp.f_c
  have hc : prepareScratchWords * 8 ≤ cLen p := by
    have h1 := hF.prep; have h2 := hF.fits; simp only [oE] at h2; omega_using [h1, h2]
  refine ⟨prep_pre ((ce_gpr _ _ _ (by decide)).trans h.r3) ((ce_gpr _ _ _ (by decide)).trans h.r4)
    ((ce_gpr _ _ _ (by decide)).trans h.r5) rfl rfl
    (by simp only [State.withRegions_sp, State.callEntry_sp, usp]; omega_using [hk, hs])
    (hp.d_kc.sub_right ks) (hp.d_kc.sub_right cs) (e_w hF (Nat.le_refl _) hF.prep).symm ?_ ?_ ?_ ?_ ?_ ?_
    hp.f_k (key_fit hF hp) (by omega_using [fc, hc]), ?_, ?_⟩
  all_goals try simp only [State.withRegions_sp, State.callEntry_sp, usp]
  · exact hp.b_k.sub_left bs
  · exact (hp.b_c.sub_left bs).sub_right ks
  · exact (hp.b_c.sub_left bs).sub_right cs
  · exact hp.l_k
  · exact hp.l_c.sub_right ks
  · exact hp.l_c.sub_right cs
  · rw [h.inv.rd, h.inv.wr, hp.rd, hp.wr]
    refine Covers.of_sub fun r hr => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨reg (sSk s) p.skLen, by simp, 0, by simp, by simp⟩
    · exact ⟨reg (sScr s) (cLen p), by simp, oE (kWords p) + oKey, e_add _ _ _, hF.fits⟩
    · exact ⟨reg (sScr s) (cLen p), by simp, 0, by simp, by simpa using hc⟩
  · rw [h.inv.wr, hp.wr]
    refine Covers.of_sub fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨reg (sScr s) (cLen p), by simp, oE (kWords p) + oKey, e_add _ _ _, hF.fits⟩
    · exact ⟨reg (sScr s) (cLen p), by simp, 0, by simp, by simpa using hc⟩

end

/-- With the matrix key prepared. -/
structure KE (p : Params) (STK : Nat) (s t : State) : Prop where
  inv : EInv p STK s t
  key : Prepared p .signing (skOf p s) t.mem (kAt p (sScr s))

/-- What the proof uses of the function that prepares the key. -/
structure PrepOk (p : Params) (STK : Nat) (c : Prog isa) (k : Nat) : Prop where
  verified : Verified PPC64LE.target c (secretContract p PPC64LE.abi (k + 1))
  stk : k + 1 ≤ STK
  depth : sdepth c ≤ STK

/-- What the proof uses of the function that signs. -/
structure KernOk (p : Params) (STK : Nat) (c : Prog isa) (k : Nat) : Prop where
  verified : Verified PPC64LE.target c (matrixSignContractW p (kWords p) PPC64LE.abi (k + 1))
  stk : k + 1 ≤ STK
  depth : sdepth c ≤ STK

section
variable {p : Params} {STK : Nat} {s : State} (hF : EF p) (hp : EPre p STK s) {prep kernel : Prog isa} {k k' : Nat}
  (hP : PrepOk p STK prep k) (hK : KernOk p STK kernel k')
include hF hp

/-- What a call writes keeps the invariant. -/
theorem call_step {u t : State} (iu : EInv p STK s u) {W : List Region} {c : Prog isa} (hd : sdepth c ≤ STK)
    (rd' : t.rd = u.rd) (wr' : t.wr = u.wr) (sp' : t.sp = u.sp)
    (fr' : Frame (W ++ [below u.sp (sdepth c)]) u.mem t.mem) (cs' : ∀ r ∈ preserved, t.gpr r = u.gpr r)
    (hW : ∀ r ∈ W, (∃ R ∈ eW p STK s, Region.Sub r R) ∧ (slotArea (eAt (kWords p) (sScr s)) 0 encRegs).Disjoint r) :
    EInv p STK s t := by
  have hs := hp.stk
  have bs : Region.Sub (below s.sp (sdepth c)) (below s.sp STK) := below_sub hd (by omega_arith)
  refine iu.step encRegs_pres rd' wr' sp' cs' fr' (fun r hr => ?_) fun r hr => ?_
  · rcases List.mem_append.mp hr with hr | hr
    · exact (hW r hr).1
    · rw [List.mem_singleton.mp hr, iu.sp]; exact ⟨below s.sp STK, by simp, bs⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact (hW r hr).2
    · rw [List.mem_singleton.mp hr, iu.sp]
      exact (hp.b_c.symm.sub_left (slot_sub hF)).sub_right bs

include hP

theorem prepCall_ok {n : String} {u : State} (h : PA p STK s u) :
    WP isa (.call n prep) u (KE p STK s) := by
  have hs := hp.stk; have hd := hP.depth
  obtain ⟨hpre, hc, hw⟩ := prepCall_pre hF hp hP.stk h
  refine WP.callAny hP.verified.1 hpre hc hw (fun t rd' wr' sp' fr' cs' post' => ⟨?_, ?_⟩) (by omega_arith)
  · refine call_step hF hp h.inv hd rd' wr' sp' fr' cs' fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨⟨_, List.mem_cons_self, key_sub hF⟩, slot_k hF⟩
    · exact ⟨⟨_, List.mem_cons_self, w_sub hF hF.prep⟩, slot_w hF hF.prep⟩
  · sig_post [secretContract, prepareSecretKeyMatrixSig, PPC64LE.abi, PPC64LE.argRegs] at post'
    simp only [h.r3, h.r4] at post'
    have hsk := hF.sk
    rw [i_keep h.inv (R := reg (sSk s) p.skLen) (show p.skLen < 2 ^ 64 by omega_using [hsk]) hp.d_kg hp.d_kc hp.b_k]
      at post'
    exact post'

end

/-! ## Signing -/

/-- After the arguments of the second call. -/
structure MA (p : Params) (STK : Nat) (s u : State) : Prop where
  ke : KE p STK s u
  r3 : u.gpr .r3 = kAt p (sScr s)
  r4 : u.gpr .r4 = sMu s
  r5 : u.gpr .r5 = sRnd s
  r6 : u.gpr .r6 = sSig s
  r7 : u.gpr .r7 = sScr s

theorem matArgs_ok {p : Params} {STK : Nat} {s t : State} (hk : KE p STK s t) :
    WP isa (.block matArgs) t (MA p STK s) := by
  have h := hk.inv
  have g26 : t.gpr .r26 = sMu s := h.regs _ (by decide)
  have g27 : t.gpr .r27 = sRnd s := h.regs _ (by decide)
  have g28 : t.gpr .r28 = sSig s := h.regs _ (by decide)
  have g29 : t.gpr .r29 = sScr s := h.regs _ (by decide)
  have g30 := i_e h
  unfold matArgs mov
  refine Proof.Ed25519.PPC64LE.Whole.args5_ok (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) fun u hu a3 a4 a5 a6 a7 =>
    ⟨⟨h.step encRegs_pres hu.rd hu.wr hu.sp hu.pres (by rw [hu.mem]; exact Frame.refl _ _)
      (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil), by rw [hu.mem]; exact hk.key⟩,
      ?_, ?_, ?_, ?_, ?_⟩
  · rw [a3, g30]
  · rw [a4, g26, BitVec.add_zero]
  · rw [a5, g27, BitVec.add_zero]
  · rw [a6, g28, BitVec.add_zero]
  · rw [a7, g29, BitVec.add_zero]

abbrev kRd (p : Params) (s : State) : List Region := [reg (kAt p (sScr s)) (kLen p), reg (sMu s) 64, reg (sRnd s) 32]
abbrev kWr (p : Params) (s : State) : List Region := [reg (sSig s) p.sigLen, reg (sScr s) (kWords p * 8)]

theorem kern_pre {p : Params} {k : Nat} {x : State} {a m r g c : Addr} (g3 : x.gpr .r3 = a) (g4 : x.gpr .r4 = m)
    (g5 : x.gpr .r5 = r) (g6 : x.gpr .r6 = g) (g7 : x.gpr .r7 = c)
    (hrd : x.rd = [reg a (kLen p), reg m 64, reg r 32]) (hwr : x.wr = [reg g p.sigLen, reg c (kWords p * 8)])
    (hsp : k + 1 ≤ x.sp.toNat)
    (d1 : (reg a (kLen p)).Disjoint (reg g p.sigLen)) (d2 : (reg a (kLen p)).Disjoint (reg c (kWords p * 8)))
    (d3 : (reg m 64).Disjoint (reg g p.sigLen)) (d4 : (reg m 64).Disjoint (reg c (kWords p * 8)))
    (d5 : (reg r 32).Disjoint (reg g p.sigLen)) (d6 : (reg r 32).Disjoint (reg c (kWords p * 8)))
    (d7 : (reg g p.sigLen).Disjoint (reg c (kWords p * 8)))
    (b1 : (below x.sp (k + 1)).Disjoint (reg a (kLen p))) (b2 : (below x.sp (k + 1)).Disjoint (reg m 64))
    (b3 : (below x.sp (k + 1)).Disjoint (reg r 32)) (b4 : (below x.sp (k + 1)).Disjoint (reg g p.sigLen))
    (b5 : (below x.sp (k + 1)).Disjoint (reg c (kWords p * 8)))
    (l1 : (⟨x.sp + 16, 8⟩ : Region).Disjoint (reg a (kLen p))) (l2 : (⟨x.sp + 16, 8⟩ : Region).Disjoint (reg m 64))
    (l3 : (⟨x.sp + 16, 8⟩ : Region).Disjoint (reg r 32)) (l4 : (⟨x.sp + 16, 8⟩ : Region).Disjoint (reg g p.sigLen))
    (l5 : (⟨x.sp + 16, 8⟩ : Region).Disjoint (reg c (kWords p * 8)))
    (f1 : a.toNat + kLen p ≤ 2 ^ 64) (f2 : m.toNat + 64 ≤ 2 ^ 64) (f3 : r.toNat + 32 ≤ 2 ^ 64)
    (f4 : g.toNat + p.sigLen ≤ 2 ^ 64) (f5 : c.toNat + kWords p * 8 ≤ 2 ^ 64) (hk : MatrixSecretKey p x.mem a) :
    (matrixSignContractW p (kWords p) PPC64LE.abi (k + 1)).pre x := by
  sig_pre [matrixSignContractW, matrixSignSigW, PPC64LE.abi, PPC64LE.argRegs]
  simp only [g3, g4, g5, g6, g7]
  exact ⟨hsp, hrd, hwr, d1, d2, d3, d4, d5, d6, d7, b1, b2, b3, b4, b5, l1, l2, l3, l4, l5, f1, f2, f3, f4, f5, hk⟩

section
variable {p : Params} {STK : Nat} {s : State} (hF : EF p) (hp : EPre p STK s) {prep kernel : Prog isa} {k k' : Nat}
  (hP : PrepOk p STK prep k) (hK : KernOk p STK kernel k')
include hF hp

theorem kernCall_pre (hk : k + 1 ≤ STK) {u : State} (h : MA p STK s u) :
    (matrixSignContractW p (kWords p) PPC64LE.abi (k + 1)).pre (u.callEntry.withRegions (kRd p s) (kWr p s)) ∧
      PPC64LE.Covers (kRd p s ++ kWr p s) (u.rd ++ u.wr) ∧ PPC64LE.Covers (kWr p s) u.wr := by
  have hs := hp.stk
  have iu := h.ke.inv
  have usp : u.sp = s.sp := iu.sp
  have bs : Region.Sub (below s.sp (k + 1)) (below s.sp STK) := below_sub (by omega_using [hk]) (by omega_arith)
  have cs : Region.Sub (reg (sScr s) (kWords p * 8)) (reg (sScr s) (cLen p)) := w_sub hF (Nat.le_refl _)
  have ks := key_sub (s := s) hF
  have fc := hp.f_c
  have hc : kWords p * 8 ≤ cLen p := by have h2 := hF.fits; simp only [oE] at h2; omega_using [h2]
  refine ⟨kern_pre ((ce_gpr _ _ _ (by decide)).trans h.r3) ((ce_gpr _ _ _ (by decide)).trans h.r4)
    ((ce_gpr _ _ _ (by decide)).trans h.r5) ((ce_gpr _ _ _ (by decide)).trans h.r6)
    ((ce_gpr _ _ _ (by decide)).trans h.r7) rfl rfl
    (by simp only [State.withRegions_sp, State.callEntry_sp, usp]; omega_using [hk, hs])
    (hp.d_gc.symm.sub_left ks) (e_w hF (Nat.le_refl _) (Nat.le_refl _)).symm hp.d_mg (hp.d_mc.sub_right cs) hp.d_rg
    (hp.d_rc.sub_right cs) (hp.d_gc.sub_right cs) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (key_fit hF hp) hp.f_m hp.f_r hp.f_g (by omega_using [fc, hc]) (Prepared.secret h.ke.key).2, ?_, ?_⟩
  all_goals try simp only [State.withRegions_sp, State.callEntry_sp, usp]
  · exact (hp.b_c.sub_left bs).sub_right ks
  · exact hp.b_m.sub_left bs
  · exact hp.b_r.sub_left bs
  · exact hp.b_g.sub_left bs
  · exact (hp.b_c.sub_left bs).sub_right cs
  · exact hp.l_c.sub_right ks
  · exact hp.l_m
  · exact hp.l_r
  · exact hp.l_g
  · exact hp.l_c.sub_right cs
  · rw [iu.rd, iu.wr, hp.rd, hp.wr]
    refine Covers.of_sub fun r hr => ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨reg (sScr s) (cLen p), by simp, oE (kWords p) + oKey, e_add _ _ _, hF.fits⟩
    · exact ⟨reg (sMu s) 64, by simp, 0, by simp, by simp⟩
    · exact ⟨reg (sRnd s) 32, by simp, 0, by simp, by simp⟩
    · exact ⟨reg (sSig s) p.sigLen, by simp, 0, by simp, by simp⟩
    · exact ⟨reg (sScr s) (cLen p), by simp, 0, by simp, by simpa using hc⟩
  · rw [iu.wr, hp.wr]
    refine Covers.of_sub fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨reg (sSig s) p.sigLen, by simp, 0, by simp, by simp⟩
    · exact ⟨reg (sScr s) (cLen p), by simp, 0, by simp, by simpa using hc⟩

omit hF in
/-- `μ` and the randomness, while the body runs. -/
theorem mr_keep {u : State} (h : EInv p STK s u) :
    bytesAt u.mem (sMu s) 64 = muOf s ∧ bytesAt u.mem (sRnd s) 32 = rndOf s :=
  ⟨i_keep h (R := reg (sMu s) 64) (show 64 < 2 ^ 64 by decide) hp.d_mg hp.d_mc hp.b_m,
    i_keep h (R := reg (sRnd s) 32) (show 32 < 2 ^ 64 by decide) hp.d_rg hp.d_rc hp.b_r⟩

/-- The result of signing, in `t`. -/
def Res (p : Params) (s t : State) : Prop :=
  Outcome (fun b => signMu p b (skOf p s) (muOf s) (rndOf s)) ((t.gpr .r3).setWidth 32) (bytesAt t.mem (sSig s) p.sigLen)

include hK in
theorem kernCall_ok {n : String} {u : State} (h : MA p STK s u) :
    WP isa (.call n kernel) u fun t => EInv p STK s t ∧ Res p s t := by
  have hs := hp.stk; have hd := hK.depth
  obtain ⟨hpre, hc, hw⟩ := kernCall_pre hF hp hK.stk h
  refine WP.callAny hK.verified.1 hpre hc hw (fun t rd' wr' sp' fr' cs' post' => ⟨?_, ?_⟩) (by omega_arith)
  · refine call_step hF hp h.ke.inv hd rd' wr' sp' fr' cs' fun r hr => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨⟨reg (sSig s) p.sigLen, by simp, fun _ h => h⟩, hp.d_gc.symm.sub_left (slot_sub hF)⟩
    · exact ⟨⟨_, List.mem_cons_self, w_sub hF (Nat.le_refl _)⟩, slot_w hF (Nat.le_refl _)⟩
  · sig_post [matrixSignContractW, matrixSignSigW, PPC64LE.abi, PPC64LE.argRegs] at post'
    simp only [h.r3, h.r4, h.r5, h.r6] at post'
    rw [(Prepared.secret h.ke.key).1, (mr_keep hp h.ke.inv).1, (mr_keep hp h.ke.inv).2] at post'
    exact post'

/-! ## The function -/

include hP hK in
theorem encoded_ok {m : String} : WP isa (signEncoded p m prep kernel) s fun t => abiPreserved s t ∧ Res p s t := by
  unfold signEncoded
  refine WP.seq (WP.mono (setup_wp hF hp) fun t₁ h₁ => ?_)
  refine WP.seq (WP.seq (WP.mono (prepArgs_ok h₁) fun u₁ a₁ => WP.mono (prepCall_ok hF hp hP a₁) fun t₂ h₂ => ?_))
  refine WP.seq (WP.seq (WP.mono (matArgs_ok h₂) fun u₂ a₂ => WP.mono (kernCall_ok hF hp hK a₂) fun t₃ ⟨h₃, r₃⟩ => ?_))
  have hrl : ∀ q ∈ restoreList 0 encRegs, q.2 + 8 ≤ oKey := by decide
  refine restore_ok h₃ (by decide) (i_e h₃) (by decide) (by decide) (by decide) (by decide)
    (fun q hq => by
      have := hrl q hq
      obtain ⟨R, hR, hc⟩ := e_in hF hp (n := 8) (d := q.2) h₃.wr (by omega_using [this])
      exact ⟨R, List.mem_append_right _ hR, hc⟩)
    fun t₄ g₄ sp₄ lr₄ m₄ o₄ => ⟨⟨g₄, sp₄, lr₄⟩, ?_⟩
  rw [Res, o₄ .r3 (by decide) (by decide), m₄]
  exact r₃

end

/-! ## Two runs -/

/-- The argument registers. -/
abbrev eArgs : List Reg := [.r3, .r4, .r5, .r6, .r7]

/-- What two runs agree on. -/
def EPub (p : Params) (s₁ s₂ : State) : Prop :=
  s₁.sp = s₂.sp ∧ signLeak p (skOf p s₁) (muOf s₁) (rndOf s₁) = signLeak p (skOf p s₂) (muOf s₂) (rndOf s₂) ∧
    ∀ r ∈ eArgs, s₁.gpr r = s₂.gpr r

/-- The setup, from the arguments, for any parameter set: the taint analysis reads no immediate. -/
theorem enter_taint (p : Params) : (VG.PPC64LE.taint.check (Taint.ofRegs eArgs) (.block (encEnter p))
    (VG.Taint.hintOf VG.PPC64LE.taint (Taint.ofRegs eArgs) (.block (encEnter mlDsa44)))).isSome = true := rfl

theorem encV_eq {p : Params} {s₁ s₂ : State} (h : ∀ r ∈ eArgs, s₁.gpr r = s₂.gpr r) :
    ∀ r ∈ encRegs, encV p s₁ r = encV p s₂ r := by
  intro r hr
  simp only [encRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  iterate 5 exact h _ (by decide)
  show eAt (kWords p) (s₁.gpr .r7) = eAt (kWords p) (s₂.gpr .r7)
  rw [h .r7 (by decide)]

theorem inv_regs {p : Params} {STK : Nat} {s₁ s₂ a b : State} (h : ∀ r ∈ eArgs, s₁.gpr r = s₂.gpr r)
    (ha : EInv p STK s₁ a) (hb : EInv p STK s₂ b) : ∀ r ∈ encRegs, a.gpr r = b.gpr r := fun r hr =>
  (ha.regs r hr).trans ((encV_eq h r hr).trans (hb.regs r hr).symm)

theorem encoded_ct {p : Params} (hF : EF p) {STK : Nat} {prep kernel : Prog isa} {k k' : Nat}
    (hP : PrepOk p STK prep k) (hK : KernOk p STK kernel k') {m : String} :
    ConstantTime isa (EPre p STK) (EPub p) (signEncoded p m prep kernel) := by
  refine RelCT.constantTime (Q := fun _ _ => True) ?_
  refine RelCT.mono (P := fun a b => ∃ x : State × State, a = x.1 ∧ b = x.2 ∧ EPre p STK x.1 ∧ EPre p STK x.2 ∧
    EPub p x.1 x.2) (RelCT.exists_ fun ⟨s₁, s₂⟩ => ?_) (fun a b h => ⟨(a, b), rfl, rfl, h⟩) (fun _ _ h => h)
  by_cases hH : EPre p STK s₁ ∧ EPre p STK s₂ ∧ EPub p s₁ s₂
  swap
  · exact RelCT.of_false fun a b h => hH h.2.2
  obtain ⟨hp₁, hp₂, psp, pl, preg⟩ := hH
  refine RelCT.mono (P := fun a b => a = s₁ ∧ b = s₂) ?_ (fun a b h => ⟨h.1, h.2.1⟩) (fun _ _ h => h)
  have eρ : (skOf p s₁).take 32 = (skOf p s₂).take 32 :=
    leak_rho (Proof.MlKem.bytesAt_length _ _ _) (Proof.MlKem.bytesAt_length _ _ _) pl
  have e3 := preg .r3 (by decide); have e4 := preg .r4 (by decide); have e5 := preg .r5 (by decide)
  have e6 := preg .r6 (by decide); have e7 := preg .r7 (by decide)
  unfold signEncoded
  refine RelCT.seq (R := fun a b => EInv p STK s₁ a ∧ EInv p STK s₂ b)
    (relct_wp (ct_prog eArgs (fun a b hab => by rw [hab.1, hab.2, psp]) (fun a b hab r hr => by
      rw [hab.1, hab.2]; exact preg r hr) (enter_taint p)) fun a b hab => by
      rw [hab.1, hab.2]; exact ⟨setup_wp hF hp₁, setup_wp hF hp₂⟩) ?_
  refine RelCT.seq (R := fun a b => KE p STK s₁ a ∧ KE p STK s₂ b) (RelCT.seq (R := fun a b => PA p STK s₁ a ∧ PA p STK s₂ b)
    (relct_wp (ct_prog [.r25, .r29, .r30] (fun a b hab => hab.1.sp.trans (psp.trans hab.2.sp.symm))
      (fun a b hab r hr => inv_regs preg hab.1 hab.2 r (by revert r hr; decide)) (by taint_decide))
      fun a b hab => ⟨prepArgs_ok hab.1, prepArgs_ok hab.2⟩)
    (relct_wp ?_ fun a b hab => ⟨prepCall_ok hF hp₁ hP hab.1, prepCall_ok hF hp₂ hP hab.2⟩)) ?_
  · -- Preparing the key.
    refine RelCT.call hP.verified.1 hP.verified.2.1 (pRd p s₁) (pWr p s₁) fun a b hab => ?_
    have hpre₁ := prepCall_pre hF hp₁ hP.stk hab.1
    have hpre₂ := prepCall_pre hF hp₂ hP.stk hab.2
    have eRd : pRd p s₂ = pRd p s₁ := by simp only [pRd, sSk, e3]
    have eWr : pWr p s₂ = pWr p s₁ := by simp only [pWr, sScr, e7]
    rw [eRd, eWr] at hpre₂
    refine ⟨hpre₁.1, hpre₂.1, ?_, hpre₁.2.1, hpre₁.2.2, hpre₂.2.1, hpre₂.2.2⟩
    have hsk := hF.sk
    sig_pub [secretContract, prepareSecretKeyMatrixSig, PPC64LE.abi, PPC64LE.argRegs]
    simp only [hab.1.r3, hab.1.r4, hab.1.r5, hab.2.r3, hab.2.r4, hab.2.r5]
    rw [i_keep hab.1.inv (R := reg (sSk s₁) p.skLen) (show p.skLen < 2 ^ 64 by omega_using [hsk]) hp₁.d_kg hp₁.d_kc hp₁.b_k,
      i_keep hab.2.inv (R := reg (sSk s₂) p.skLen) (show p.skLen < 2 ^ 64 by omega_using [hsk]) hp₂.d_kg hp₂.d_kc hp₂.b_k]
    refine ⟨hab.1.inv.sp.trans (psp.trans hab.2.inv.sp.symm), ?_, e3, by rw [show sScr s₁ = sScr s₂ from e7], e7⟩
    exact congrArg leakBytes eρ
  -- Signing with it.
  refine RelCT.seq (R := fun a b => EInv p STK s₁ a ∧ EInv p STK s₂ b) (RelCT.seq (R := fun a b => MA p STK s₁ a ∧ MA p STK s₂ b)
    (relct_wp (ct_prog [.r26, .r27, .r28, .r29, .r30] (fun a b hab => hab.1.inv.sp.trans (psp.trans hab.2.inv.sp.symm))
      (fun a b hab r hr => inv_regs preg hab.1.inv hab.2.inv r (by revert r hr; decide)) (by taint_decide))
      fun a b hab => ⟨matArgs_ok hab.1, matArgs_ok hab.2⟩)
    (relct_wp ?_ fun a b hab => ⟨WP.mono (kernCall_ok hF hp₁ hK hab.1) fun _ h => h.1,
      WP.mono (kernCall_ok hF hp₂ hK hab.2) fun _ h => h.1⟩))
    (ct_prog [.r30] (fun a b hab => hab.1.sp.trans (psp.trans hab.2.sp.symm))
      (fun a b hab r hr => by rw [List.mem_singleton.mp hr]; exact inv_regs preg hab.1 hab.2 _ (by decide))
      (by taint_decide))
  refine RelCT.call hK.verified.1 hK.verified.2.1 (kRd p s₁) (kWr p s₁) fun a b hab => ?_
  have hpre₁ := kernCall_pre hF hp₁ hK.stk hab.1
  have hpre₂ := kernCall_pre hF hp₂ hK.stk hab.2
  have eRd : kRd p s₂ = kRd p s₁ := by simp only [kRd, sScr, sMu, sRnd, e4, e5, e7]
  have eWr : kWr p s₂ = kWr p s₁ := by simp only [kWr, sScr, sSig, e6, e7]
  rw [eRd, eWr] at hpre₂
  refine ⟨hpre₁.1, hpre₂.1, ?_, hpre₁.2.1, hpre₁.2.2, hpre₂.2.1, hpre₂.2.2⟩
  sig_pub [matrixSignContractW, matrixSignSigW, PPC64LE.abi, PPC64LE.argRegs]
  simp only [hab.1.r3, hab.1.r4, hab.1.r5, hab.1.r6, hab.1.r7,
    hab.2.r3, hab.2.r4, hab.2.r5, hab.2.r6, hab.2.r7]
  rw [(Prepared.secret hab.1.ke.key).1, (Prepared.secret hab.2.ke.key).1, (mr_keep hp₁ hab.1.ke.inv).1,
    (mr_keep hp₁ hab.1.ke.inv).2, (mr_keep hp₂ hab.2.ke.inv).1, (mr_keep hp₂ hab.2.ke.inv).2]
  refine ⟨hab.1.ke.inv.sp.trans (psp.trans hab.2.ke.inv.sp.symm), Message.leak_eq ?_ pl, by rw [show sScr s₁ = sScr s₂ from e7], e4, e5, e6, e7⟩
  rw [show matrixKeyFlag p.skLen a.mem (kAt p (sScr s₁)) = _ from hab.1.ke.key.2.2,
    show matrixKeyFlag p.skLen b.mem (kAt p (sScr s₂)) = _ from hab.2.ke.key.2.2]
  rw [Proof.MlDsa.Prepare.keyF, Proof.MlDsa.Prepare.keyF,
    ite_congr (propext (Proof.MlDsa.Prepare.allF_congr eρ)) (fun _ => rfl) fun _ => rfl]

/-- `vg_mldsa*_sign`, for verified functions that prepare the key and sign with it. -/
theorem encoded_verified {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {K : Nat} {prep kernel : Prog isa}
    {k k' : Nat} (hP : PrepOk p (K + 1) prep k) (hK : KernOk p (K + 1) kernel k') {m : String}
    (hsat : ∃ s, (signContract p PPC64LE.abi (K + 1)).pre s) :
    Verified PPC64LE.target (signEncoded p m prep kernel) (signContract p PPC64LE.abi (K + 1)) := by
  have hF := ef hp3
  refine ⟨fun s hs => WP.mono (encoded_ok hF (epre_of hs) hP hK) fun t ⟨ha, hq⟩ => ⟨ha, ?_⟩,
    fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂ =>
      encoded_ct hF hP hK s₁ s₂ t₁ t₂ s₁' s₂' (epre_of h₁) (epre_of h₂) ?_ e₁ e₂, hsat⟩
  · sig_post [signContract, signSig, PPC64LE.abi, PPC64LE.argRegs]
    exact hq
  · sig_pub [signContract, signSig, PPC64LE.abi, PPC64LE.argRegs] at hpub
    obtain ⟨hsp, hl, h3, h4, h5, h6, h7⟩ := hpub
    refine ⟨hsp, hl, fun r hr => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    exacts [h3, h4, h5, h6, h7]

end VG.Proof.MlDsa.PPC64LE.Sign.Encoded
