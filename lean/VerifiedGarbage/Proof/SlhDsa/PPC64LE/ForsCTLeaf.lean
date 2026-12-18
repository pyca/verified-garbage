module

-- separate module: the two-run proofs of `forsSign`'s leaves, rebuilt only when they change

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.ForsLeaves
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.ForsCTBase
public import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE: `forsSign`'s leaves are constant time

A call of `thash4` on lanes, in two runs (`tcall_ct`): both have `scratch`
in `r19` and the same stack pointer, so its arguments are the same, and its
precondition holds in each. Four leaves (`leaf_ct`), in two runs at the same
leaf `J` of the same subtree `U2` of the same tree `V4`, with the same
signature `AU` (`LPre`, which every part of the body but the last keeps);
then the loop of leaves (`leaves_ct`), whose runs have the same counter.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.Fors

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.PPC64LE (Layout thashArgs)
open VG.Proof.SlhDsa.PPC64LE.TreeBase
open VG.Proof.X25519.PPC64LE (Upd Mupd wp_li wp_addi)

variable {p : Params}

/-! ## A call of `thash4` on lanes -/

/-- What `thashArgs` leaves. -/
structure TA (n : Nat) (S : Addr) (o st len : Nat) (t u : State) : Prop where
  r3 : u.gpr .r3 = at' S o
  r4 : u.gpr .r4 = BitVec.ofNat 64 st
  r5 : u.gpr .r5 = BitVec.ofNat 64 len
  r6 : u.gpr .r6 = at' S (o + n + 32)
  r7 : u.gpr .r7 = S
  sp : u.sp = t.sp
  wr : u.wr = t.wr
  other : ∀ r, r ≠ .r3 → r ≠ .r4 → r ≠ .r5 → r ≠ .r6 → r ≠ .r7 → u.gpr r = t.gpr r

theorem targs_wp (L : Layout) {o st len : Nat} (ho : o < 2 ^ 15) (hst : st < 2 ^ 15) (hlen : len < 2 ^ 15)
    (hn : L.n + 32 < 2 ^ 15) {S : Addr} {t : State} (h19 : t.gpr .r19 = S) :
    WP isa (.block (thashArgs L o st len)) t (TA L.n S o st len t) := by
  rw [Wots4.thashArgs_eq L ho]
  refine wp_addi (imm := o) (by decide) ho fun t₂ e₂ => wp_li hst fun t₃ e₃ => wp_li hlen fun t₄ e₄ =>
    wp_addi (imm := L.n + 32) (by decide) hn fun t₅ e₅ => wp_addi (imm := 0) (by decide) (by decide) fun t₆ e₆ =>
    WP.block_nil ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, by rw [e₆.sp, e₅.sp, e₄.sp, e₃.sp, e₂.sp], by rw [e₆.wr, e₅.wr, e₄.wr, e₃.wr, e₂.wr],
    fun r h0 h1 h2 h3 h4 => by rw [e₆.other _ h4, e₅.other _ h3, e₄.other _ h2, e₃.other _ h1, e₂.other _ h0]⟩
  · rw [e₆.other _ (by decide), e₅.other _ (by decide), e₄.other _ (by decide), e₃.other _ (by decide), e₂.gpr, h19]
  · rw [e₆.other _ (by decide), e₅.other _ (by decide), e₄.other _ (by decide), e₃.gpr]
  · rw [e₆.other _ (by decide), e₅.other _ (by decide), e₄.gpr]
  · rw [e₆.other _ (by decide), e₅.gpr, e₄.other _ (by decide), e₃.other _ (by decide), e₂.gpr, h19, at_add,
      Nat.add_assoc]
  · rw [e₆.gpr, e₅.other _ (by decide), e₄.other _ (by decide), e₃.other _ (by decide), e₂.other _ (by decide), h19,
      Wots4.add0]

/-- A call of `thash4` on the lanes at `o`, in two runs with `scratch` in `r19`
and the same stack pointer. -/
theorem tcall_ct (T : Thash4Impl p.family p.n) (name : String) (L : Layout) (hLn : L.n = p.n) (hn32 : p.n ≤ 32)
    {o st len : Nat}
    (hct : ∀ {P : State → State → Prop}, Agree P [.r19] → RelCT isa P (.block (thashArgs L o st len)) fun _ _ => True)
    (ho : 1024 ≤ o) (ho' : o < 2 ^ 15) (hol : o + 4 * st ≤ 65536) (hlp : 0 < len) (hlm : len % 8 = 0)
    (hll : len ≤ st) (hno : p.n + 32 + p.n ≤ st) (hlo : (famOf p).LenOk p.n len) {S : Addr}
    (hfit : S.toNat + 65536 ≤ 2 ^ 64) {A₁ A₂ : State → Prop} (h₁ : ∀ a, A₁ a → a.gpr .r19 = S ∧ (⟨S, 65536⟩ : Region) ∈ a.wr)
    (h₂ : ∀ b, A₂ b → b.gpr .r19 = S ∧ (⟨S, 65536⟩ : Region) ∈ b.wr)
    (hsp : ∀ a b, A₁ a → A₂ b → a.sp = b.sp)
    (hs₁ : ∀ a, A₁ a → t4Stack ≤ a.sp.toNat ∧ (below a.sp t4Stack).Disjoint ⟨S, 65536⟩)
    (hs₂ : ∀ b, A₂ b → t4Stack ≤ b.sp.toNat ∧ (below b.sp t4Stack).Disjoint ⟨S, 65536⟩) :
    RelCT isa (fun a b => A₁ a ∧ A₂ b) (Impl.SlhDsa.PPC64LE.thashCall L name T.code o st len) fun _ _ => True := by
  have hst : st < 2 ^ 15 := by omega
  unfold Impl.SlhDsa.PPC64LE.thashCall
  refine relSeq (B₁ := fun u => ∃ a, A₁ a ∧ TA L.n S o st len a u) (B₂ := fun u => ∃ b, A₂ b ∧ TA L.n S o st len b u)
    (hct fun a b ⟨ha, hb⟩ => ⟨hsp a b ha hb, fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [(h₁ a ha).1, (h₂ b hb).1]⟩)
    (fun a ha => WP.mono (targs_wp L ho' hst (by omega) (by omega) (h₁ a ha).1) fun u hu => ⟨a, ha, hu⟩)
    (fun b hb => WP.mono (targs_wp L ho' hst (by omega) (by omega) (h₂ b hb).1) fun u hu => ⟨b, hb, hu⟩) ?_
  refine RelCT.call T.verified.1 T.verified.2.1 ((famOf p).rds S) (Wots4.t4wr S o st) fun u v ⟨⟨a, ha, hu⟩, ⟨b, hb, hv⟩⟩ => ?_
  have hu3 := hu.r6
  have hv3 := hv.r6
  rw [hLn] at hu3 hv3
  obtain ⟨c₁, w₁⟩ := Wots4.t4cov (F := famOf p) (s := u) (by rw [hu.wr]; exact (h₁ a ha).2) hol
  obtain ⟨c₂, w₂⟩ := Wots4.t4cov (F := famOf p) (s := v) (by rw [hv.wr]; exact (h₂ b hb).2) hol
  refine ⟨Wots4.t4pre hfit ho hol hu.r3 hu.r4 hu.r5 hu3 hu.r7 hlp hlm hll hno hlo (by rw [hu.sp]; exact (hs₁ a ha).1)
      (by rw [hu.sp]; exact (hs₁ a ha).2),
    Wots4.t4pre hfit ho hol hv.r3 hv.r4 hv.r5 hv3 hv.r7 hlp hlm hll hno hlo (by rw [hv.sp]; exact (hs₂ b hb).1)
      (by rw [hv.sp]; exact (hs₂ b hb).2), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, c₁, w₁, c₂, w₂⟩
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), hu.r3, hv.r3]
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), hu.r4, hv.r4]
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), hu.r5, hv.r5]
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), hu3, hv3]
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), hu.r7, hv.r7]
  · simp only [State.withRegions_sp, State.callEntry_sp]; rw [hu.sp, hv.sp, hsp a b ha hb]

/-- A call of `thash4` on the lanes at `o`, from `scratch` in `r19`: what it keeps. -/
theorem tcall_wp (T : Thash4Impl p.family p.n) (name : String) (L : Layout) (hLn : L.n = p.n) (hn32 : p.n ≤ 32)
    {o st len : Nat} (ho : 1024 ≤ o) (ho' : o < 2 ^ 15) (hol : o + 4 * st ≤ 65536) (hlp : 0 < len)
    (hlm : len % 8 = 0) (hll : len ≤ st) (hno : p.n + 32 + p.n ≤ st) (hlo : (famOf p).LenOk p.n len) {S : Addr} {t : State}
    (h19 : t.gpr .r19 = S) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 64)
    (hsp : t4Stack ≤ t.sp.toNat) (hstk : (below t.sp t4Stack).Disjoint ⟨S, 65536⟩) :
    WP isa (Impl.SlhDsa.PPC64LE.thashCall L name T.code o st len) t fun t' =>
      t'.sp = t.sp ∧ t'.wr = t.wr ∧ ∀ r ∈ preserved, t'.gpr r = t.gpr r := by
  unfold Impl.SlhDsa.PPC64LE.thashCall
  refine WP.seq (WP.mono (targs_wp L ho' (by omega) (by omega) (by omega) h19) fun u hu => ?_)
  have hu3 := hu.r6
  rw [hLn] at hu3
  refine Wots4.t4call_ok' T name (by rw [hu.wr]; exact hw) hfit ho hol hu.r3 hu.r4 hu.r5 hu3 hu.r7 hlp hlm hll hno hlo
    (by rw [hu.sp]; exact hsp) (by rw [hu.sp]; exact hstk) fun s' _ w sp g _ _ => ⟨by rw [sp, hu.sp], by rw [w, hu.wr], fun r hr => ?_⟩
  rw [g r hr, hu.other r (by revert r; decide) (by revert r; decide) (by revert r; decide) (by revert r; decide)
    (by revert r; decide)]

/-! ## Four leaves -/

/-- What every part of `leafBody` but the last needs and keeps: the leaf
`J` of the subtree `U2` of the tree `V4`, the signature `AU`, the tree's
index `idx`, and the stack pointer `sp`. -/
structure LPre (p : Params) (S AU : Addr) (V4 U2 J idx : Nat) (sp₀ : BitVec 64) (u : State) : Prop where
  r19 : u.gpr .r19 = S
  kp : (u.gpr .r20).toNat < 2 ^ 32
  r21 : u.gpr .r21 = BitVec.ofNat 64 idx
  idx : idx < 2 ^ 32
  r24 : u.gpr .r24 = AU
  r25 : u.gpr .r25 = BitVec.ofNat 64 U2
  r26 : u.gpr .r26 = BitVec.ofNat 64 J
  r27 : u.gpr .r27 = BitVec.ofNat 64 V4
  sp : u.sp = sp₀
  scr : (⟨S, 65536⟩ : Region) ∈ u.wr
  fit : S.toNat + 65536 ≤ 2 ^ 64
  X : V4 + U2 + J + 4 < 2 ^ 32
  out : InRegions u.wr AU p.n
  d : Region.Disjoint ⟨AU, p.n⟩ ⟨S, Layout.oSigTmp⟩
  sp_le : t4Stack ≤ sp₀.toNat
  stk : (below sp₀ t4Stack).Disjoint ⟨S, 65536⟩

/-- The registers `LPre` reads. -/
abbrev lregs : List Reg := [.r19, .r20, .r21, .r24, .r25, .r26, .r27]

section
variable {S AU : Addr} {V4 U2 J idx : Nat} {sp : BitVec 64} {u v : State}

theorem LPre.of (h : LPre p S AU V4 U2 J idx sp u) (hg : ∀ r ∈ lregs, v.gpr r = u.gpr r) (hs : v.sp = u.sp)
    (hw : v.wr = u.wr) : LPre p S AU V4 U2 J idx sp v :=
  ⟨by rw [hg _ (by decide), h.r19], by rw [hg _ (by decide)]; exact h.kp, by rw [hg _ (by decide), h.r21], h.idx,
    by rw [hg _ (by decide), h.r24], by rw [hg _ (by decide), h.r25], by rw [hg _ (by decide), h.r26],
    by rw [hg _ (by decide), h.r27], by rw [hs, h.sp], by rw [hw]; exact h.scr, h.fit, h.X, by rw [hw]; exact h.out,
    h.d, h.sp_le, h.stk⟩

theorem LPre.keep {rs : List Reg} (h : LPre p S AU V4 U2 J idx sp u) (k : Keep rs u v)
    (hrs : ∀ r ∈ lregs, r ∉ rs := by decide) : LPre p S AU V4 U2 J idx sp v :=
  h.of (fun r hr => k.gpr r (hrs r hr)) k.sp k.wr

theorem LPre.acall (h : LPre p S AU V4 U2 J idx sp u) (k : ACall p S u v) : LPre p S AU V4 U2 J idx sp v :=
  h.of (fun r hr => k.cs r (by revert r; decide)) k.sp k.wr

theorem LPre.agree {idx' : Nat} {v' : State} (h : LPre p S AU V4 U2 J idx sp u) (h' : LPre p S AU V4 U2 J idx' sp v')
    {rs : List Reg} (hrs : ∀ r ∈ rs, r ∈ [Reg.r19, .r24, .r25, .r26, .r27] := by decide) :
    u.sp = v'.sp ∧ ∀ r ∈ rs, u.gpr r = v'.gpr r := by
  refine ⟨by rw [h.sp, h'.sp], fun r hr => ?_⟩
  have := hrs r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl
  · rw [h.r19, h'.r19]
  · rw [h.r24, h'.r24]
  · rw [h.r25, h'.r25]
  · rw [h.r26, h'.r26]
  · rw [h.r27, h'.r27]

end

/-- A call of `thash4` on the lanes `A`, in two runs with `LPre`. -/
theorem acall_ct (hz : Sz p) (hA : As p) (T : Thash4Impl p.family p.n) (name : String) {S AU : Addr} {V4 U2 J idx₁ idx₂ : Nat}
    {sp : BitVec 64} :
    RelCT isa (fun a b => LPre p S AU V4 U2 J idx₁ sp a ∧ LPre p S AU V4 U2 J idx₂ sp b)
      (Impl.SlhDsa.PPC64LE.thashCall ⟨p.n, p.len⟩ name T.code Layout.oA Layout.strideA (2 * p.n + 32))
      fun _ _ => True := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  have h16 := hz.n16
  by_cases hS : ∃ u, LPre p S AU V4 U2 J idx₁ sp u
  · obtain ⟨u₀, hu₀⟩ := hS
    exact tcall_ct T name ⟨p.n, p.len⟩ rfl hn32 (hlo := hz.fok.lenF) (fun h => ct_argsA hz hA h) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by simp only [Layout.strideA]; omega) (by simp only [Layout.strideA]; omega) hu₀.fit
      (fun a h => ⟨h.r19, h.scr⟩) (fun b h => ⟨h.r19, h.scr⟩) (fun a b h h' => by rw [h.sp, h'.sp])
      (fun a h => ⟨by rw [h.sp]; exact h.sp_le, by rw [h.sp]; exact h.stk⟩)
      (fun b h => ⟨by rw [h.sp]; exact h.sp_le, by rw [h.sp]; exact h.stk⟩)
  · exact RelCT.of_false fun a b ⟨h, _⟩ => hS ⟨a, h⟩

/-- Four leaves, in two runs at the same leaf of the same subtree. -/
theorem leaf_ct (hz : Sz p) (hA : As p) (T : Thash4Impl p.family p.n) (name : String) {S AU : Addr} {V4 U2 J idx₁ idx₂ : Nat}
    {sp : BitVec 64} :
    RelCT isa (fun a b => LPre p S AU V4 U2 J idx₁ sp a ∧ LPre p S AU V4 U2 J idx₂ sp b)
      (Impl.SlhDsa.PPC64LE.Fors.leafBody ⟨p.n, p.len⟩ p.a name T.code) fun _ _ => True := by
  unfold Impl.SlhDsa.PPC64LE.Fors.leafBody
  refine relSeq (ct_lanes hz hA fun a b ⟨ha, hb⟩ => ha.agree hb)
    (fun a ha => WP.mono (blockA_ok hz ha.r19 ha.kp ha.r25 ha.r26 ha.r27 ha.X ha.scr) fun _ h => ha.keep h.keep)
    (fun b hb => WP.mono (blockA_ok hz hb.r19 hb.kp hb.r25 hb.r26 hb.r27 hb.X hb.scr) fun _ h => hb.keep h.keep) ?_
  refine relSeq (acall_ct hz hA T name) (fun a ha => acall_ok hz T name ha.r19 ha.scr ha.fit (by rw [ha.sp]; exact ha.sp_le)
      (by rw [ha.sp]; exact ha.stk) fun _ h => ha.acall h)
    (fun b hb => acall_ok hz T name hb.r19 hb.scr hb.fit (by rw [hb.sp]; exact hb.sp_le)
      (by rw [hb.sp]; exact hb.stk) fun _ h => hb.acall h) ?_
  refine relSeq (ct_cap hz hA fun a b ⟨ha, hb⟩ => ha.agree hb)
    (fun a ha => WP.mono (capB_ok hz ha.r19 ha.r21 ha.r24 ha.r25 ha.r26 (by have := ha.X; omega) ha.idx ha.scr
      ha.out ha.d) fun _ h => ha.keep h.keep)
    (fun b hb => WP.mono (capB_ok hz hb.r19 hb.r21 hb.r24 hb.r25 hb.r26 (by have := hb.X; omega) hb.idx hb.scr
      hb.out hb.d) fun _ h => hb.keep h.keep) ?_
  refine relSeq (acall_ct hz hA T name) (fun a ha => acall_ok hz T name ha.r19 ha.scr ha.fit (by rw [ha.sp]; exact ha.sp_le)
      (by rw [ha.sp]; exact ha.stk) fun _ h => ha.acall h)
    (fun b hb => acall_ok hz T name hb.r19 hb.scr hb.fit (by rw [hb.sp]; exact hb.sp_le)
      (by rw [hb.sp]; exact hb.stk) fun _ h => hb.acall h) ?_
  exact ct_out hz hA fun a b ⟨ha, hb⟩ => ha.agree hb

/-! ## The loop of leaves -/

section
variable {S AU : Addr} {V4 U2 idx : Nat} {pk a16 sk : List Byte} {t₀ : State}

/-- `LPre` from the loop's invariant. -/
theorem LI.lpre (h19 : t₀.gpr .r19 = S) (hKP : (t₀.gpr .r20).toNat < 2 ^ 32)
    (h21 : t₀.gpr .r21 = BitVec.ofNat 64 idx) (hidx : idx < 2 ^ 32) (h24 : t₀.gpr .r24 = AU)
    (h25 : t₀.gpr .r25 = BitVec.ofNat 64 U2) (h27 : t₀.gpr .r27 = BitVec.ofNat 64 V4)
    (hw : (⟨S, 65536⟩ : Region) ∈ t₀.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 64)
    (hX : V4 + U2 + 2 ^ Impl.SlhDsa.PPC64LE.Fors.s p.a < 2 ^ 32) (hout : InRegions t₀.wr AU p.n)
    (hd : Region.Disjoint ⟨AU, p.n⟩ ⟨S, Layout.oSigTmp⟩) (hsp : t4Stack ≤ t₀.sp.toNat)
    (hstk : (below t₀.sp t4Stack).Disjoint ⟨S, 65536⟩) {kp m : Nat} {u : State}
    (h : LI p S AU pk a16 sk kp V4 U2 idx t₀ m u) :
    LPre p S AU V4 U2 (2 ^ Impl.SlhDsa.PPC64LE.Fors.s p.a - 4 * m) idx t₀.sp u := by
  obtain ⟨J, hJ, hm, hI⟩ := h
  have g := hI.cs
  rw [show 2 ^ Impl.SlhDsa.PPC64LE.Fors.s p.a - 4 * m = J by omega]
  exact ⟨by rw [g .r19 (by decide) (by decide), h19],
    by rw [g .r20 (by decide) (by decide)]; exact hKP, by rw [g .r21 (by decide) (by decide), h21],
    hidx, by rw [g .r24 (by decide) (by decide), h24], by rw [g .r25 (by decide) (by decide), h25],
    hI.r26, by rw [g .r27 (by decide) (by decide), h27], hI.sp, by rw [hI.wr]; exact hw, hfit,
    by omega, by rw [hI.wr]; exact hout, hd, hsp, hstk⟩

end

/-- The loop of leaves, in two runs of the same subtree of the same tree,
with the same signature and stack pointer. -/
theorem leaves_ct (hz : Sz p) (hA : As p) (T : Thash4Impl p.family p.n) (name : String) {S AU : Addr} {V4 U2 idx₁ idx₂ : Nat}
    {pk₁ a₁ sk₁ pk₂ a₂ sk₂ : List Byte} {t₁ t₂ : State}
    (h19₁ : t₁.gpr .r19 = S) (hKP₁ : (t₁.gpr .r20).toNat < 2 ^ 32) (h21₁ : t₁.gpr .r21 = BitVec.ofNat 64 idx₁)
    (hidx₁ : idx₁ < 2 ^ 32) (h24₁ : t₁.gpr .r24 = AU) (h25₁ : t₁.gpr .r25 = BitVec.ofNat 64 U2)
    (h27₁ : t₁.gpr .r27 = BitVec.ofNat 64 V4) (hw₁ : (⟨S, 65536⟩ : Region) ∈ t₁.wr) (hout₁ : InRegions t₁.wr AU p.n)
    (h19₂ : t₂.gpr .r19 = S) (hKP₂ : (t₂.gpr .r20).toNat < 2 ^ 32) (h21₂ : t₂.gpr .r21 = BitVec.ofNat 64 idx₂)
    (hidx₂ : idx₂ < 2 ^ 32) (h24₂ : t₂.gpr .r24 = AU) (h25₂ : t₂.gpr .r25 = BitVec.ofNat 64 U2)
    (h27₂ : t₂.gpr .r27 = BitVec.ofNat 64 V4) (hw₂ : (⟨S, 65536⟩ : Region) ∈ t₂.wr) (hout₂ : InRegions t₂.wr AU p.n)
    (hfit : S.toNat + 65536 ≤ 2 ^ 64) (hX : V4 + U2 + 2 ^ Impl.SlhDsa.PPC64LE.Fors.s p.a < 2 ^ 32)
    (hd : Region.Disjoint ⟨AU, p.n⟩ ⟨S, Layout.oSigTmp⟩) (hsp : t₁.sp = t₂.sp) (hspl : t4Stack ≤ t₁.sp.toNat)
    (hstk : (below t₁.sp t4Stack).Disjoint ⟨S, 65536⟩) (hAs : (below t₁.sp t4Stack).Disjoint ⟨AU, p.n⟩) (n : Nat) :
    RelCT isa (fun a b => LI p S AU pk₁ a₁ sk₁ (t₁.gpr .r20).toNat V4 U2 idx₁ t₁ n a ∧
        LI p S AU pk₂ a₂ sk₂ (t₂.gpr .r20).toNat V4 U2 idx₂ t₂ n b)
      (.loop (Impl.SlhDsa.PPC64LE.Fors.leafBody ⟨p.n, p.len⟩ p.a name T.code) (.nonzero .d .r9))
      fun a b => LS p S AU pk₁ a₁ sk₁ (t₁.gpr .r20).toNat V4 U2 idx₁ t₁ (2 ^ Impl.SlhDsa.PPC64LE.Fors.s p.a) a ∧
        LS p S AU pk₂ a₂ sk₂ (t₂.gpr .r20).toNat V4 U2 idx₂ t₂ (2 ^ Impl.SlhDsa.PPC64LE.Fors.s p.a) b :=
  relLoop (fun m => decide (m ≠ 1)) (fun m => m - 1)
    (fun m => RelCT.mono (leaf_ct hz hA T name (sp := t₁.sp))
      (fun a b ⟨ha, hb⟩ => ⟨LI.lpre h19₁ hKP₁ h21₁ hidx₁ h24₁ h25₁ h27₁ hw₁ hfit hX hout₁ hd hspl hstk ha,
        by
          have := LI.lpre h19₂ hKP₂ h21₂ hidx₂ h24₂ h25₂ h27₂ hw₂ hfit hX hout₂ hd (by rw [← hsp]; exact hspl)
            (by rw [← hsp]; exact hstk) hb
          rw [← hsp] at this; exact this⟩)
      fun _ _ h => h)
    (leaves_step hz T name h19₁ hKP₁ h21₁ hidx₁ h24₁ h25₁ h27₁ hw₁ hfit hX hout₁ hd hspl hstk hAs)
    (leaves_step hz T name h19₂ hKP₂ h21₂ hidx₂ h24₂ h25₂ h27₂ hw₂ hfit hX hout₂ hd (by rw [← hsp]; exact hspl)
      (by rw [← hsp]; exact hstk) (by rw [← hsp]; exact hAs)) n

end VG.Proof.SlhDsa.PPC64LE.Fors
