module

public import VerifiedGarbage.Proof.Dsa.PPC64LE.Sizes
public import VerifiedGarbage.Proof.Dsa.PPC64LE.Elem
public import VerifiedGarbage.Proof.Dsa.Accepted
import VerifiedGarbage.Proof.Dsa.SizeBounds
import VerifiedGarbage.Proof.Dsa.PPC64LE.Ptr
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.Offset

/-!
# DSA on PPC64LE: the check of the domain and of the key's public part

`checkParams_ok`: `checkParams rest fail` runs `rest` exactly when the domain
p||q||g passes the specification's checks (`ParamsOk`: `shapeValid` and
`parametersValid`'s algebra), in the P space with p and `R² mod p` in its
arrays 0 and 24, q in the Q space's array 0, and q's significant octets in
`r2` (`Checked`); else `fail`, with the lengths still in `r2` (`Regs`).
`checkKey_ok`: `checkKey rest fail`, which checks y after it, the same for the
key's public part (`KeyOk`: `shapeValid` and `publicChecks`,
`Proof/Dsa/Accepted.lean`). Memory changes only past `scratch`'s header
(`Body`), which keeps the saved registers (`Kept.ofBody`).
-/

@[expose] public section

namespace VG.Proof.Dsa.PPC64LE

open VG VG.PPC64LE VG.Proof.Mont VG.Proof.Bignum.PPC64LE VG.Proof.MillerRabin.PPC64LE
open VG.Impl.Bignum VG.Impl.Bignum.PPC64LE VG.Impl.Dsa.PPC64LE
open VG.Proof.Bignum (slot)

/-- The domain passes the specification's checks: `shapeValid` and
`parametersValid`'s algebra (`publicChecks` without y's). -/
def ParamsOk (m : Mem) (L : Lay) (key : Addr) : Prop :=
  VG.Proof.Dsa.shapeValid (pOf m L key) (qOf m L key) ∧
    (1 < gOf m L key ∧ gOf m L key < pOf m L key) ∧ (pOf m L key - 1) % qOf m L key = 0 ∧
      gOf m L key ^ qOf m L key % pOf m L key = 1

instance (m : Mem) (L : Lay) (key : Addr) : Decidable (ParamsOk m L key) := by
  unfold ParamsOk
  infer_instance

/-- The key's public part passes the specification's checks. -/
def KeyOk (m : Mem) (L : Lay) (key : Addr) : Prop :=
  VG.Proof.Dsa.shapeValid (pOf m L key) (qOf m L key) ∧
    VG.Proof.Dsa.publicChecks (pOf m L key) (qOf m L key) (gOf m L key) (yOf m L key)

/-- Memory changed only in `scratch`, apart from the saved registers. -/
structure Kept (L : Lay) (m m' : Mem) : Prop where
  out : Outside L.S 0 L.Z m m'
  sav : ∀ i < 19, word m' L.S (saveOff i) = word m L.S (saveOff i)

theorem Kept.refl (L : Lay) (m : Mem) : Kept L m m := ⟨Outside.refl _ _ _ _, fun _ _ => rfl⟩

theorem Kept.trans {L : Lay} {m₁ m₂ m₃ : Mem} (h₁ : Kept L m₁ m₂) (h₂ : Kept L m₂ m₃) : Kept L m₁ m₃ :=
  ⟨h₁.out.trans h₂.out, fun i hi => (h₂.sav i hi).trans (h₁.sav i hi)⟩

theorem Kept.ofBody {L : Lay} (hL : L.Ok) {m m' : Mem} (h : Body L m m') : Kept L m m' :=
  ⟨h.mono (Nat.zero_le _) (by have := hL.z256; omega_arith), fun i hi =>
    Outside.word h (Or.inl (by simp only [saveOff]; omega_arith))
      (by have := hL.nowrap; have := hL.z256; simp only [saveOff]; omega_arith)⟩

/-- A buffer apart from `scratch`, kept. -/
theorem Src.kept {s : State} {L : Lay} {D : Addr} {n : Nat} (h : Src s L D n) {m m' : Mem}
    (hk : Outside L.S 0 L.Z m m') :
    Spec.Rsa.bytesAt m' D n = Spec.Rsa.bytesAt m D n := by
  simp only [Spec.Rsa.bytesAt]
  refine List.map_congr_left fun i hi => hk _ (Or.inr ?_)
  obtain hi := List.mem_range.mp hi
  by_contra hc
  exact h.sep i hi (D + BitVec.ofNat 64 i) (by omega) rfl

/-- The domain's values, kept. -/
theorem params_kept {s : State} {L : Lay} {key : Addr} (hk : Src s L key (2 * L.pl + L.ql)) {m m' : Mem}
    (h : Outside L.S 0 L.Z m m') :
    pOf m' L key = pOf m L key ∧ qOf m' L key = qOf m L key ∧ gOf m' L key = gOf m L key := by
  refine ⟨?_, ?_, ?_⟩
  · have e := (hk.sub (o := 0) (k := L.pl) (by omega_arith)).kept h
    simp only [off, BitVec.add_zero] at e
    simp only [pOf]; rw [e]
  · simp only [qOf]; rw [(hk.sub (o := L.pl) (k := L.ql) (by omega_arith)).kept h]
  · simp only [gOf]; rw [(hk.sub (o := L.pl + L.ql) (k := L.pl) (by omega_arith)).kept h]

/-- The key's values, kept. -/
theorem key_kept {s : State} {L : Lay} {key : Addr} (hk : Src s L key (3 * L.pl + L.ql)) {m m' : Mem}
    (h : Outside L.S 0 L.Z m m') :
    pOf m' L key = pOf m L key ∧ qOf m' L key = qOf m L key ∧ gOf m' L key = gOf m L key ∧
      yOf m' L key = yOf m L key := by
  obtain ⟨a, b, c⟩ := params_kept (hk.take (by omega_arith)) h
  refine ⟨a, b, c, ?_⟩
  simp only [yOf]; rw [(hk.sub (o := 2 * L.pl + L.ql) (k := L.pl) (by omega_arith)).kept h]

/-- The address `lrSlot` computes: the P space's array 25. -/
theorem lr_addr {L : Lay} :
    BitVec.ofNat 64 25 * BitVec.ofNat 64 (8 * (L.wp + 2)) + off L.S (slot L.wp 0) = off L.S (slot L.wp 25) := by
  obtain e : slot L.wp 25 = slot L.wp 0 + 25 * (8 * (L.wp + 2)) := by simp only [Lay.slot_eq]; omega_arith
  simp only [off, e, ← BitVec.ofNat_add_ofNat, ← BitVec.ofNat_mul_ofNat]
  ac_rfl

/-- `elemFn`, from where its call enters it: `checkElem_ok` for the number at
`E` (`r3`), with `r25` kept (in array 25 while `checkElem` runs). -/
theorem elemFn_ok {s : State} {L : Lay} {key sig dig E : Addr} {p : Nat} (hL : L.Ok) (hs : ScrL s L)
    (hr : Regs s L key sig dig) (hk : Src s L key (2 * L.pl + L.ql))
    (he : Src s L E L.pl) (h3 : s.gpr .r3 = E) (h6 : s.gpr .r6 = BitVec.ofNat 64 L.pl)
    (hp0 : arrP s.mem L 0 = p) (hz0 : word s.mem L.S (slot L.wp 0 + 8 * L.wp) = 0) (hp : 2 ≤ p)
    (hpo : p % 2 = 1) (hrr : arrP s.mem L 24 = 2 ^ (128 * L.wp) % p) :
    WP isa elemFn s fun t =>
      (InP t L ∧ arrP t.mem L 0 = p ∧ word t.mem L.S (slot L.wp 0 + 8 * L.wp) = 0 ∧
        arrP t.mem L 24 = arrP s.mem L 24 ∧
        (t.gpr .r0 = 0 ↔ (1 < Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem E L.pl) ∧
          Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem E L.pl) < p ∧
          Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem E L.pl) ^ qOf s.mem L key % p = 1)) ∧
        PBody L s.mem t.mem) ∧ t.gpr .r25 = s.gpr .r25 ∧ Keep (elemRegs ++ enterRegs) s t := by
  have hw := hL.wp_ge
  have hnw := hL.nowrap
  obtain hqZ : L.qOff + 1600 ≤ L.Z := by have := hL.buf_end; simp only [Lay.bOff] at this; omega_arith
  have hq28 : L.qOff = slot L.wp 28 := rfl
  obtain e0 := Lay.slot_eq L.wp 0; have e1 := Lay.slot_eq L.wp 1; have e24 := Lay.slot_eq L.wp 24
  have e25 := Lay.slot_eq L.wp 25; have e28 := Lay.slot_eq L.wp 28
  unfold elemFn
  refine WP.seq (WP.mono (WP.keep [.r12] (Q := fun u => u.gpr .r12 = E ∧ u.mem = s.mem)
    (by prun [h3, BitVec.add_zero]) (by decide)) fun s₁ ⟨⟨a12, m1⟩, k1⟩ => ?_)
  refine WP.seq (WP.mono (enterP_ok hL (hs.congr k1.wr) (hr.keep k1)) fun s₂ ⟨⟨in2, m2⟩, k2⟩ => ?_)
  obtain k12 := k1.trans k2
  obtain h25 : s₂.gpr .r25 = s.gpr .r25 := k12.gpr .r25 (by decide)
  refine WP.seq (WP.mono (WP.keep [.r3] (Q := fun u => u.gpr .r3 = off L.S (slot L.wp 25) ∧
      u.mem = s₂.mem.writeW (off L.S (slot L.wp 25)) (s.gpr .r25)) ?_ (by decide))
    fun s₃ ⟨⟨a3, m3⟩, k3⟩ => ?_)
  · prun [lrSlot, List.cons_append, List.nil_append, in2.env.h29, in2.env.h10, exec_mul, lr_addr, h25, BitVec.add_zero,
      in2.env.hs.st (show slot L.wp 25 + 8 ≤ L.qOff by omega_arith)]
  obtain W : Outside L.S (slot L.wp 25) 8 s.mem s₃.mem := by
    rw [m3, m2, m1]; exact writeW_outside _ _ _ (by omega_arith)
  obtain WZ : Outside L.S 0 L.Z s.mem s₃.mem := W.mono (Nat.zero_le _) (by omega_arith)
  obtain k13 := k12.trans k3
  obtain hin3 : InP s₃ L := in2.keep k3 (by decide)
  refine WP.seq (WP.mono (checkElem_ok hL (hr.keep k13) hin3 (hk.keep k13.rd k13.wr) (he.keep k13.rd k13.wr)
      ((k3.gpr .r12 (by decide)).trans ((k2.gpr .r12 (by decide)).trans a12)) ((k13.gpr .r6 (by decide)).trans h6)
      (by show val32 s₃.mem L.S (slot L.wp 0) (2 * L.wp) = p
          rw [Outside.val32 W (by omega_arith) (by omega_arith)]; exact hp0)
      (by rw [Outside.word W (by omega_arith) (by omega_arith)]; exact hz0) hp hpo
      (by show val32 s₃.mem L.S (slot L.wp 24) (2 * L.wp) = _
          rw [Outside.val32 W (by omega_arith) (by omega_arith)]; exact hrr))
    fun s₄ ⟨⟨in4, p04, z04, r244, r04, o4⟩, k4⟩ => ?_)
  obtain k14 := k13.trans k4
  refine WP.mono (WP.keep [.r3, .r25] (Q := fun t => t.gpr .r25 = word s₄.mem L.S (slot L.wp 25) ∧
      t.mem = s₄.mem) ?_ (by decide)) fun t ⟨⟨t25, tm⟩, k5⟩ => ?_
  · prun [lrSlot, List.cons_append, List.nil_append, in4.env.h29, in4.env.h10, exec_mul, lr_addr, BitVec.add_zero,
      in4.env.hs.ld (show slot L.wp 25 + 8 ≤ L.qOff by omega_arith)]
  rw [tm]
  refine ⟨⟨in4.keep k5 (by decide), p04, z04, ?_, ?_, ?_⟩, ?_, (k14.trans k5).mono (by decide)⟩
  · rw [r244]
    show val32 s₃.mem L.S (slot L.wp 24) (2 * L.wp) = val32 s.mem L.S (slot L.wp 24) (2 * L.wp)
    rw [Outside.val32 W (by omega_arith) (by omega_arith)]
  · rw [k5.gpr .r0 (by decide), r04, (he.keep k13.rd k13.wr).kept WZ, (params_kept hk WZ).2.1]
  · exact (W.mono (by omega_arith) (by omega_arith)).trans (o4.mono (by omega_arith) (by omega_arith))
  · rw [t25, Outside.word o4 (Or.inr (by omega_arith)) (by omega_arith), m3, word_writeW_self]

/-- `elemCall ptr`, for `ptr` setting `r12` to the number's address `E` and
`r6` to `p_len`: `elemFn_ok` through the call, the return address waiting in
`r25`. -/
theorem elemCall_ok {ptr : List Instr} {s : State} {L : Lay} {key sig dig E : Addr} {p : Nat} (hL : L.Ok)
    (hs : ScrL s L) (hr : Regs s L key sig dig) (hk : Src s L key (2 * L.pl + L.ql)) (he : Src s L E L.pl)
    (hptr : WP isa (.block ptr) s fun t =>
      (t.gpr .r12 = E ∧ t.gpr .r6 = BitVec.ofNat 64 L.pl ∧ t.mem = s.mem) ∧ Keep [.r0, .r6, .r12] s t)
    (hp0 : arrP s.mem L 0 = p) (hz0 : word s.mem L.S (slot L.wp 0 + 8 * L.wp) = 0) (hp : 2 ≤ p)
    (hpo : p % 2 = 1) (hrr : arrP s.mem L 24 = 2 ^ (128 * L.wp) % p) :
    WP isa (elemCall ptr) s fun t =>
      (InP t L ∧ arrP t.mem L 0 = p ∧ word t.mem L.S (slot L.wp 0 + 8 * L.wp) = 0 ∧
        arrP t.mem L 24 = arrP s.mem L 24 ∧
        (t.gpr .r0 = 0 ↔ (1 < Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem E L.pl) ∧
          Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem E L.pl) < p ∧
          Spec.Dsa.decodeBE (Spec.Rsa.bytesAt s.mem E L.pl) ^ qOf s.mem L key % p = 1)) ∧
        PBody L s.mem t.mem) ∧ Keep (elemRegs ++ enterRegs) s t := by
  unfold elemCall
  refine WP.seq (WP.mono hptr fun s₁ ⟨⟨a12, a6, m1⟩, k1⟩ => ?_)
  refine WP.seq (WP.mono (WP.keep [.r3, .r25] (Q := fun u => u.gpr .r3 = E ∧ u.gpr .r25 = s₁.lr ∧ u.mem = s₁.mem)
    (by prun [exec_mflr, a12, BitVec.add_zero]) (by decide)) fun s₂ ⟨⟨a3, a25, m2⟩, k2⟩ => ?_)
  obtain k12 := k1.trans k2
  obtain ce : ∀ r, r ∉ ([.r0, .r3, .r6, .r11, .r12, .r25] : List Reg) → s₂.callEntry.gpr r = s.gpr r :=
    fun r hr => by
      rw [State.callEntry_gpr s₂ fun h => hr ((by decide : ∀ x ∈ linkRegs,
          x ∈ ([.r0, .r3, .r6, .r11, .r12, .r25] : List Reg)) r h),
        (k12.mono (rs' := [.r0, .r3, .r6, .r11, .r12, .r25]) (by decide)).gpr r hr]
  obtain me : s₂.callEntry.mem = s.mem := (State.callEntry_mem s₂).trans (m2.trans m1)
  obtain hr₁ : Regs s₂.callEntry L key sig dig :=
    ⟨(ce _ (by decide)).trans hr.r21, (ce _ (by decide)).trans hr.r27, (ce _ (by decide)).trans hr.r28,
      (ce _ (by decide)).trans hr.r26, by rw [ce _ (by decide)]; exact hr.pl, by rw [ce _ (by decide)]; exact hr.ql⟩
  obtain kw : s₂.callEntry.wr = s.wr := (State.callEntry_wr s₂).trans k12.wr
  obtain kr : s₂.callEntry.rd = s.rd := (State.callEntry_rd s₂).trans k12.rd
  refine WP.seq (Pub.WP.callRaw (WP.mono (elemFn_ok hL (hs.congr kw) hr₁ (hk.keep kr kw) (he.keep kr kw)
    ((State.callEntry_gpr s₂ (by decide)).trans a3)
    ((State.callEntry_gpr s₂ (by decide)).trans ((k2.gpr .r6 (by decide)).trans a6))
    (by rw [me]; exact hp0) (by rw [me]; exact hz0) hp hpo (by rw [me]; exact hrr))
    fun t ⟨post, t25, kt⟩ => ⟨kt.lr, ?_⟩))
  rw [me] at post
  apply WP.of_runBlock
  simp only [runBlock_cons, exec_mtlr, runStep_some, runBlock_nil]
  obtain ⟨⟨e, h21, h23⟩, post'⟩ := post
  refine ⟨_, rfl, ⟨⟨⟨e.hs.congr rfl, e.h10, e.h29, e.h11, e.h31, e.hw, e.hw', e.hZ⟩, h21, h23⟩, post'⟩,
    ⟨fun r hr => ?_, kt.rd.trans kr, kt.wr.trans kw, kt.sp.trans (k12.sp), ?_⟩⟩
  · show t.gpr r = s.gpr r
    rw [kt.gpr r hr, ce r fun h => hr ((by decide : ∀ x ∈ ([.r0, .r3, .r6, .r11, .r12, .r25] : List Reg),
      x ∈ elemRegs ++ enterRegs) r h)]
  · show t.gpr .r25 = s.lr
    rw [t25, State.callEntry_gpr s₂ (by decide), a25, k1.lr]

/-- `p ≡ 1 (mod q)`, as the code checks it. -/
theorem pmod_iff {p q : Nat} (hp : 1 ≤ p) (hq : 2 ≤ q) : (p - 1) % q = 0 ↔ p % q = 1 := by
  obtain h := Nat.div_add_mod p q
  obtain hr := Nat.mod_lt p (show 0 < q by omega_arith)
  generalize p / q = a at h
  generalize p % q = r at h hr ⊢
  subst h
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · rcases a with _ | b
    · simp only [Nat.mul_zero, Nat.add_zero] at hp; omega_arith
    · rw [show q * (b + 1) + 0 - 1 = (q - 1) + q * b by rw [Nat.mul_succ]; omega_arith, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega_arith)]
      omega_arith
  · rw [show q * a + r - 1 = (r - 1) + q * a by omega_arith, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega_arith)]
    omega_arith

/-- A change in the P space's arrays keeps the Q space. -/
theorem PBody.keepQ {L : Lay} (hL : L.Ok) {m m' : Mem} (h : PBody L m m') :
    Outside L.Q 1600 (2 ^ 64 - 1600) m m' := by
  intro x hx
  obtain hq : L.qOff ≤ 11456 := by rw [hL.qOff_eq]; rcases hL.pl with e | e | e <;> omega_arith
  obtain h256 : 256 ≤ L.qOff := by rw [hL.qOff_eq]; omega_arith
  obtain hlt := (x - L.S).isLt
  obtain hlt' := (x - L.Q).isLt
  refine h x (Or.inr ?_)
  simp only [ofs, Lay.Q, off] at hx ⊢
  rw [Offset.toNat_sub_add x L.S (by omega_arith)] at hx
  by_cases hd : L.qOff ≤ (x - L.S).toNat
  · omega_arith
  · rw [Nat.mod_eq_of_lt (by omega_arith)] at hx; omega_arith

theorem PBody.arrQ {L : Lay} (hL : L.Ok) {m m' : Mem} (h : PBody L m m') (j : Nat) (hj : j < 28) :
    arrQ m' L j = arrQ m L j :=
  Outside.val32 (h.keepQ hL) (by have := slot_lt (w := 4) hj; simp only [Lay.slot_eq] at this ⊢; omega_arith)
    (by have := slot_lt (w := 4) hj; simp only [Lay.slot_eq] at this ⊢; omega_arith)

theorem PBody.qtop {L : Lay} (hL : L.Ok) {m m' : Mem} (h : PBody L m m') :
    word m' L.Q (slot 4 0 + 32) = word m L.Q (slot 4 0 + 32) :=
  Outside.word (h.keepQ hL) (by decide) (by decide)

/-- What the check leaves for `rest`, from the entry state `s` (`r2` holding
`pack p_len q_len 0 d`). -/
structure Checked (s t : State) (L : Lay) (key sig dig : Addr) (d : Nat) : Prop where
  inp : InP t L
  scr : ScrL t L
  regs : Regs t L key sig dig
  p0 : arrP t.mem L 0 = pOf s.mem L key
  ptop : word t.mem L.S (slot L.wp 0 + 8 * L.wp) = 0
  p8 : arrP t.mem L 24 = 2 ^ (128 * L.wp) % pOf s.mem L key
  q0 : arrQ t.mem L 0 = qOf s.mem L key
  qtop : word t.mem L.Q (slot 4 0 + 32) = 0
  r2 : t.gpr .r2 = pack L.pl L.ql (Spec.Dsa.bitLength (qOf s.mem L key) / 8) d

/-- The registers `checkKey` writes. -/
def ckRegs : List Reg := sizesRegs ++ pModQRegs ++ setupPRegs ++ elemRegs

/-- `KeyOk` is `ParamsOk` and y's checks. -/
theorem keyOk_iff {m : Mem} {L : Lay} {key : Addr} :
    KeyOk m L key ↔ ParamsOk m L key ∧ (1 < yOf m L key ∧ yOf m L key < pOf m L key) ∧
      yOf m L key ^ qOf m L key % pOf m L key = 1 := by
  simp only [KeyOk, ParamsOk, VG.Proof.Dsa.publicChecks]
  constructor
  · rintro ⟨sh, ⟨g, y⟩, d, gq, yq⟩
    exact ⟨⟨sh, g, d, gq⟩, y, yq⟩
  · rintro ⟨⟨sh, g, d, gq⟩, y, yq⟩
    exact ⟨sh, ⟨g, y⟩, d, gq, yq⟩

theorem checkParams_ok {s : State} {L : Lay} {key sig dig : Addr} {d : Nat} {Q : State → Prop}
    {rest fail : Prog isa} (hL : L.Ok) (hs : ScrL s L) (hr : Regs s L key sig dig)
    (h2 : s.gpr .r2 = pack L.pl L.ql 0 d) (hd : d < 2 ^ 16) (hk : Src s L key (2 * L.pl + L.ql))
    (hrest : ∀ t, ParamsOk s.mem L key → Checked s t L key sig dig d → Body L s.mem t.mem → Keep ckRegs s t →
      WP isa rest t Q)
    (hfail : ∀ t, ¬ ParamsOk s.mem L key → Body L s.mem t.mem → Regs t L key sig dig → ScrL t L →
      Keep ckRegs s t → WP isa fail t Q) :
    WP isa (checkParams rest fail) s Q := by
  have hZ := hL.z256
  have hpl := hL.pl
  have hql := hL.ql
  have hw := hL.wp_ge
  generalize hP : pOf s.mem L key = p
  generalize hQ' : qOf s.mem L key = q
  generalize hG : gOf s.mem L key = g
  obtain vals : ∀ {m : Mem}, Body L s.mem m → pOf m L key = p ∧ qOf m L key = q ∧ gOf m L key = g := fun hm => by
    obtain ⟨a, b, c⟩ := params_kept hk (Kept.ofBody hL hm).out
    exact ⟨a.trans hP, b.trans hQ', c.trans hG⟩
  obtain hPar : ParamsOk s.mem L key ↔ VG.Proof.Dsa.shapeValid p q ∧
      (1 < g ∧ g < p) ∧ (p - 1) % q = 0 ∧ g ^ q % p = 1 := by
    rw [ParamsOk, hP, hQ', hG]
  unfold checkParams
  refine sizes_ok hL hr h2 hk hd (fun t₁ hSz m₁ r2₁ k₁ => ?_) (fun t₁ hn m₁ k₁ hr₁ =>
    hfail t₁ (fun hK => hn hK.1.1) (by rw [m₁]; exact Body.refl _ _) hr₁
      (hs.congr k₁.wr) (k₁.mono (by decide)))
  simp only [SizesOk] at hSz
  rw [hP, hQ'] at hSz
  rw [hQ'] at r2₁
  obtain hqb : Spec.Dsa.bitLength q / 8 < 2 ^ 16 := by
    unfold Spec.Dsa.supportedSizes at hSz; simp only [Nat.reducePow]; omega_arith
  obtain K₁ : Body L s.mem t₁.mem := by rw [m₁]; exact Body.refl _ _
  obtain hs₁ : ScrL t₁ L := hs.congr k₁.wr
  obtain hr₁ : Regs t₁ L key sig dig :=
    Regs.of_pack hL ((k₁.gpr .r21 (by decide)).trans hr.r21) ((k₁.gpr .r27 (by decide)).trans hr.r27)
      ((k₁.gpr .r28 (by decide)).trans hr.r28) ((k₁.gpr .r26 (by decide)).trans hr.r26) r2₁ hqb hd
  refine odds_ok hL hr₁ (hk.keep k₁.rd k₁.wr) (fun t₂ hpo hqo m₂ k₂ => ?_)
    (fun t₂ hn m₂ k₂ => hfail t₂ (fun hK => hn (by
        obtain ⟨ep, eq, -⟩ := vals K₁
        rw [ep, eq]; have := (hPar.mp hK).1; exact ⟨this.2.2, this.2.1⟩))
      (by rw [m₂]; exact K₁) (hr₁.keep k₂) (hs₁.congr k₂.wr)
      ((k₁.trans k₂).mono (by decide)))
  obtain ⟨ep₁, eq₁, -⟩ := vals K₁
  rw [ep₁] at hpo
  rw [eq₁] at hqo
  obtain B := VG.Proof.Dsa.supported_bounds hSz
  obtain K₂ : Body L s.mem t₂.mem := by rw [m₂]; exact K₁
  obtain k₁₂ := k₁.trans k₂
  obtain hs₂ : ScrL t₂ L := hs.congr k₁₂.wr
  obtain hr₂ := hr₁.keep k₂
  obtain hk₂ := hk.keep k₁₂.rd k₁₂.wr
  -- `p mod q = 1`.
  refine WP.seq (WP.mono (pModQ_ok hL hs₂ hr₂ hk₂ (by rw [(vals K₂).2.1]; omega_arith))
    fun t₃ ⟨⟨iq₃, q0₃, qtop₃, r0₃, qb₃⟩, k₃⟩ => ?_)
  rw [(vals K₂).1, (vals K₂).2.1] at r0₃
  rw [(vals K₂).2.1] at q0₃
  obtain B₃ : Body L t₂.mem t₃.mem := qb₃.body hL
  obtain K₃ := K₂.trans B₃
  obtain k₁₃ := k₁₂.trans k₃
  obtain hs₃ : ScrL t₃ L := hs.congr k₁₃.wr
  obtain hr₃ := hr₂.keep k₃
  refine WP.ite (t₃.gpr .r0 == 0) (eval_zero _ _) (fun hb₃ => ?_) (fun hb₃ => hfail t₃ (fun hK => by
      have := (hPar.mp hK).2.2.1
      rw [pmod_iff (by omega_arith) (by omega_arith)] at this
      exact absurd (r0₃.mpr this) (by simpa using hb₃)) K₃ hr₃ hs₃ (k₁₃.mono (by decide)))
  obtain pm : p % q = 1 := r0₃.mp (by simpa using hb₃)
  -- The P space.
  refine WP.seq (WP.mono (setupPCall_ok hL hs₃ hr₃ (hk.keep k₁₃.rd k₁₃.wr)
      (by rw [(vals K₃).1]; omega_arith) (by rw [(vals K₃).1]; exact hpo)) fun t₄ ⟨⟨ip₄, p0₄, ptop₄, p8₄, pb₄⟩, k₄⟩ => ?_)
  rw [(vals K₃).1] at p0₄ p8₄
  obtain B₄ : Body L t₃.mem t₄.mem := pb₄.body hL
  obtain K₄ := K₃.trans B₄
  obtain k₁₄ := k₁₃.trans k₄
  obtain hr₄ := hr₃.keep k₄
  obtain hk₄ := hk.keep k₁₄.rd k₁₄.wr
  -- g.
  obtain hs₄ : ScrL t₄ L := hs.congr k₁₄.wr
  refine WP.seq (WP.mono (elemCall_ok hL hs₄ hr₄ hk₄ (hk₄.sub (o := L.pl + L.ql) (k := L.pl) (by omega_arith))
      (ptrG_ok hr₄) p0₄ ptop₄ (by omega_arith) hpo p8₄)
    fun t₆ ⟨⟨ip₆, p0₆, ptop₆, p8₆, r0₆, pb₆⟩, k₆⟩ => ?_)
  obtain eg : Spec.Dsa.decodeBE (Spec.Rsa.bytesAt t₄.mem (off key (L.pl + L.ql)) L.pl) = g := (vals K₄).2.2
  rw [eg, (vals K₄).2.1] at r0₆
  obtain K₆ := K₄.trans (pb₆.body hL)
  obtain k₁₆ := k₁₄.trans k₆
  obtain hs₆ : ScrL t₆ L := hs.congr k₁₆.wr
  obtain hr₆ := hr₄.keep k₆
  refine WP.ite (t₆.gpr .r0 == 0) (eval_zero _ _) (fun hb₆ => ?_) (fun hb₆ => hfail t₆ (fun hK => by
      obtain H := hPar.mp hK
      exact absurd (r0₆.mpr ⟨H.2.1.1, H.2.1.2, H.2.2.2⟩) (by simpa using hb₆)) K₆ hr₆ hs₆
      (k₁₆.mono (by decide)))
  obtain hg := r0₆.mp (by simpa using hb₆)
  -- `rest`.
  obtain hok : ParamsOk s.mem L key := hPar.mpr ⟨⟨hSz, hqo, hpo⟩, ⟨hg.1, hg.2.1⟩,
    (pmod_iff (by omega_arith) (by omega_arith)).mpr pm, hg.2.2⟩
  obtain k₂₆ := (((k₂.trans k₃).trans k₄).trans k₆)
  refine hrest t₆ hok ⟨ip₆, hs₆, hr₆, ?_, ptop₆, ?_, ?_, ?_, ?_⟩ K₆ (k₁₆.mono (by decide))
  · rw [hP]; exact p0₆
  · rw [p8₆, hP]; exact p8₄
  · rw [hQ', (pb₄.trans pb₆).arrQ hL 0 (by decide)]; exact q0₃
  · rw [(pb₄.trans pb₆).qtop hL]; exact qtop₃
  · rw [hQ', k₂₆.gpr .r2 (by decide)]; exact r2₁

theorem checkKey_ok {s : State} {L : Lay} {key sig dig : Addr} {d : Nat} {Q : State → Prop}
    {rest fail : Prog isa} (hL : L.Ok) (hs : ScrL s L) (hr : Regs s L key sig dig)
    (h2 : s.gpr .r2 = pack L.pl L.ql 0 d) (hd : d < 2 ^ 16) (hk : Src s L key (3 * L.pl + L.ql))
    (hrest : ∀ t, KeyOk s.mem L key → Checked s t L key sig dig d → Body L s.mem t.mem → Keep ckRegs s t →
      WP isa rest t Q)
    (hfail : ∀ t, ¬ KeyOk s.mem L key → Body L s.mem t.mem → Regs t L key sig dig → ScrL t L →
      Keep ckRegs s t → WP isa fail t Q) :
    WP isa (checkKey rest fail) s Q := by
  unfold checkKey
  refine checkParams_ok hL hs hr h2 hd (hk.take (by omega_arith)) (fun t hP hc hb kc => ?_)
    (fun t hn hb hrt hst kc => hfail t (fun hK => hn (keyOk_iff.mp hK).1) hb hrt hst kc)
  obtain ⟨ip, hst, hrt, p0, ptop, p8, q0, qtop, r2⟩ := hc
  have hpo : pOf s.mem L key % 2 = 1 := hP.1.2.2
  obtain hp2 : 2 ≤ pOf s.mem L key := (VG.Proof.Dsa.supported_bounds hP.1.1).1
  unfold andThen
  obtain hk₀ := hk.keep kc.rd kc.wr
  refine WP.seq (WP.mono (elemCall_ok hL hst hrt (hk₀.take (by omega_arith))
      (hk₀.sub (o := 2 * L.pl + L.ql) (k := L.pl) (by omega_arith)) (ptrY_ok hrt) p0 ptop hp2 hpo p8)
    fun t₈ ⟨⟨ip₈, p0₈, ptop₈, p8₈, r0₈, pb₈⟩, k₈⟩ => ?_)
  obtain ⟨-, eq₇, -, ey₇⟩ := key_kept hk (Kept.ofBody hL hb).out
  have ey : Spec.Dsa.decodeBE (Spec.Rsa.bytesAt t.mem (off key (2 * L.pl + L.ql)) L.pl) = yOf s.mem L key :=
    ey₇
  rw [ey, eq₇] at r0₈
  obtain K₈ := hb.trans (pb₈.body hL)
  obtain k₀₈ := kc.trans k₈
  refine WP.ite (t₈.gpr .r0 == 0) (eval_zero _ _) (fun hb₈ => ?_) (fun hb₈ => hfail t₈ (fun hK => by
      obtain H := (keyOk_iff.mp hK).2
      exact absurd (r0₈.mpr ⟨H.1.1, H.1.2, H.2⟩) (by simpa using hb₈)) K₈ (hrt.keep k₈)
      (hs.congr k₀₈.wr) (k₀₈.mono (by decide)))
  obtain hy := r0₈.mp (by simpa using hb₈)
  refine hrest t₈ (keyOk_iff.mpr ⟨hP, ⟨hy.1, hy.2.1⟩, hy.2.2⟩)
    ⟨ip₈, hs.congr k₀₈.wr, hrt.keep k₈, p0₈, ptop₈, ?_, ?_, ?_, ?_⟩ K₈ (k₀₈.mono (by decide))
  · rw [p8₈]; exact p8
  · rw [pb₈.arrQ hL 0 (by decide)]; exact q0
  · rw [pb₈.qtop hL]; exact qtop
  · rw [k₈.gpr .r2 (by decide)]; exact r2

end VG.Proof.Dsa.PPC64LE
