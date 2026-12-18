module

-- separate module: a stage of forsPk's proof, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyForsMain
public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyForsCTBase
public import VerifiedGarbage.Proof.Framework.PPC64LE.RelCT
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE: `forsPk` is constant time, a group

As AArch64's (`Proof/SlhDsa/AArch64/VerifyForsCT.lean`). Two runs of
`forsPk` from states of its precondition that agree on its public data,
which include the digest and so the FORS indices, leak the same trace. Each
run keeps the facts of its own correctness (with the indices `I` of the
first run, which are the second's too); the registers the taint analysis
needs public hold the same values in both, functions of the indices and of
the counters: so do the conditions of the branches and loops. A call of
`thash4` or `thash1` in two runs (`tcall_ct`, `tcall1_ct`), by its contract (`RelCT.call`); a height
(`up_rel`), the heights (`heights_rel`), the leaves (`leaves_rel`) and a
group (`group_rel`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.ForsPk

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout thashArgs)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (relSeq relLoop wpLoop)

variable {p : Params}

/-- `FK` with other indices that agree on the trees. -/
theorem FK.ofI {σ : State} {S sig : Addr} {pk a : List Byte} {I I' : Nat → Nat} {t : State}
    (h : FK p σ S sig pk a I t) (hI : ∀ i < p.k, I i = I' i) : FK p σ S sig pk a I' t :=
  ⟨h.r19, h.r20, h.r21, h.kr, h.sp, h.rd, h.wr, h.env, h.saved, fun i hi => by rw [h.fidx i hi, hI i hi],
    h.frame, h.sp_le, h.stk⟩

/-! ## A call of `thash4` on lanes, in two runs -/

/-- A call of a code `c` that meets `thash1Contract` on the lanes at `o`, in
two runs with `scratch` in `r19` and the same stack pointer. -/
theorem tcallC_ct (hz : Sz p) {c : Prog isa} (hv : Verified PPC64LE.target c (thash1Contract (famOf p) p.n))
    (name : String) {o st len : Nat} (hl : Wots4.Lanes o st)
    (hct : ∀ {P : State → State → Prop}, Agree P [.r19] →
      RelCT isa P (.block (thashArgs ⟨p.n, p.len⟩ o st len)) fun _ _ => True)
    (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st) (hlo : (famOf p).LenOk p.n len) {S : Addr}
    (hfit : S.toNat + 65536 ≤ 2 ^ 64) {A₁ A₂ : State → Prop}
    (h₁ : ∀ a, A₁ a → a.gpr .r19 = S ∧ (⟨S, 65536⟩ : Region) ∈ a.wr)
    (h₂ : ∀ b, A₂ b → b.gpr .r19 = S ∧ (⟨S, 65536⟩ : Region) ∈ b.wr)
    (hsp : ∀ a b, A₁ a → A₂ b → a.sp = b.sp)
    (hs₁ : ∀ a, A₁ a → t4Stack ≤ a.sp.toNat ∧ (below a.sp t4Stack).Disjoint ⟨S, 65536⟩)
    (hs₂ : ∀ b, A₂ b → t4Stack ≤ b.sp.toNat ∧ (below b.sp t4Stack).Disjoint ⟨S, 65536⟩) :
    RelCT isa (fun a b => A₁ a ∧ A₂ b) (Impl.SlhDsa.PPC64LE.thashCall ⟨p.n, p.len⟩ name c o st len)
      fun _ _ => True := by
  have hn32 := hz.n32
  have hst : st < 2 ^ 15 := by rcases hl with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have ho : o < 2 ^ 15 := by rcases hl with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have ho' : 1024 ≤ o := by rcases hl with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hol : o + 4 * st ≤ 65536 := by rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hno : p.n + 32 + p.n ≤ st := by rcases hl with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  unfold Impl.SlhDsa.PPC64LE.thashCall
  refine relSeq (B₁ := fun u => ∃ a, A₁ a ∧ TA p.n S o st len a u) (B₂ := fun u => ∃ b, A₂ b ∧ TA p.n S o st len b u)
    (hct fun a b ⟨ha, hb⟩ => ⟨hsp a b ha hb, fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [(h₁ a ha).1, (h₂ b hb).1]⟩)
    (fun a ha => WP.mono (targs_wp ⟨p.n, p.len⟩ ho hst (by omega) (by dsimp only; omega) (h₁ a ha).1)
      fun u hu => ⟨a, ha, hu⟩)
    (fun b hb => WP.mono (targs_wp ⟨p.n, p.len⟩ ho hst (by omega) (by dsimp only; omega) (h₂ b hb).1)
      fun u hu => ⟨b, hb, hu⟩) ?_
  refine RelCT.call hv.1 hv.2.1 ((famOf p).rds S) (Wots4.t4wr S o st) fun u v ⟨⟨a, ha, hu⟩, ⟨b, hb, hv⟩⟩ => ?_
  obtain ⟨c₁, w₁⟩ := Wots4.t4cov (F := famOf p) (s := u) (by rw [hu.only.wr]; exact (h₁ a ha).2) hol
  obtain ⟨c₂, w₂⟩ := Wots4.t4cov (F := famOf p) (s := v) (by rw [hv.only.wr]; exact (h₂ b hb).2) hol
  refine ⟨Wots4.t4pre hfit ho' hol hu.r3 hu.r4 hu.r5 hu.r6 hu.r7 hlp hlm hll hno hlo
      (by rw [hu.only.sp]; exact (hs₁ a ha).1) (by rw [hu.only.sp]; exact (hs₁ a ha).2),
    Wots4.t4pre hfit ho' hol hv.r3 hv.r4 hv.r5 hv.r6 hv.r7 hlp hlm hll hno hlo
      (by rw [hv.only.sp]; exact (hs₂ b hb).1) (by rw [hv.only.sp]; exact (hs₂ b hb).2),
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, c₁, w₁, c₂, w₂⟩
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), hu.r3, hv.r3]
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), hu.r4, hv.r4]
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), hu.r5, hv.r5]
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), hu.r6, hv.r6]
  · rw [Wots4.ce_gpr _ _ (by decide), Wots4.ce_gpr _ _ (by decide), hu.r7, hv.r7]
  · simp only [State.withRegions_sp, State.callEntry_sp]; rw [hu.only.sp, hv.only.sp, hsp a b ha hb]

/-- A call of `thash4` on the lanes at `o`, in two runs with `scratch` in `r19`
and the same stack pointer. -/
theorem tcall_ct (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String) {o st len : Nat} (hl : Wots4.Lanes o st)
    (hct : ∀ {P : State → State → Prop}, Agree P [.r19] →
      RelCT isa P (.block (thashArgs ⟨p.n, p.len⟩ o st len)) fun _ _ => True)
    (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st) (hlo : (famOf p).LenOk p.n len) {S : Addr}
    (hfit : S.toNat + 65536 ≤ 2 ^ 64) {A₁ A₂ : State → Prop}
    (h₁ : ∀ a, A₁ a → a.gpr .r19 = S ∧ (⟨S, 65536⟩ : Region) ∈ a.wr)
    (h₂ : ∀ b, A₂ b → b.gpr .r19 = S ∧ (⟨S, 65536⟩ : Region) ∈ b.wr)
    (hsp : ∀ a b, A₁ a → A₂ b → a.sp = b.sp)
    (hs₁ : ∀ a, A₁ a → t4Stack ≤ a.sp.toNat ∧ (below a.sp t4Stack).Disjoint ⟨S, 65536⟩)
    (hs₂ : ∀ b, A₂ b → t4Stack ≤ b.sp.toNat ∧ (below b.sp t4Stack).Disjoint ⟨S, 65536⟩) :
    RelCT isa (fun a b => A₁ a ∧ A₂ b) (Impl.SlhDsa.PPC64LE.thashCall ⟨p.n, p.len⟩ name T.code o st len)
      fun _ _ => True :=
  tcallC_ct hz (verified_thash1 T.verified) name hl hct hlp hlm hll hlo hfit h₁ h₂ hsp hs₁ hs₂

/-- A call of `thash1` on the lanes at `o`, in two runs with `scratch` in `r19`
and the same stack pointer. -/
theorem tcall1_ct (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String) {o st len : Nat} (hl : Wots4.Lanes o st)
    (hct : ∀ {P : State → State → Prop}, Agree P [.r19] →
      RelCT isa P (.block (thashArgs ⟨p.n, p.len⟩ o st len)) fun _ _ => True)
    (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st) (hlo : (famOf p).LenOk p.n len) {S : Addr}
    (hfit : S.toNat + 65536 ≤ 2 ^ 64) {A₁ A₂ : State → Prop}
    (h₁ : ∀ a, A₁ a → a.gpr .r19 = S ∧ (⟨S, 65536⟩ : Region) ∈ a.wr)
    (h₂ : ∀ b, A₂ b → b.gpr .r19 = S ∧ (⟨S, 65536⟩ : Region) ∈ b.wr)
    (hsp : ∀ a b, A₁ a → A₂ b → a.sp = b.sp)
    (hs₁ : ∀ a, A₁ a → t4Stack ≤ a.sp.toNat ∧ (below a.sp t4Stack).Disjoint ⟨S, 65536⟩)
    (hs₂ : ∀ b, A₂ b → t4Stack ≤ b.sp.toNat ∧ (below b.sp t4Stack).Disjoint ⟨S, 65536⟩) :
    RelCT isa (fun a b => A₁ a ∧ A₂ b) (Impl.SlhDsa.PPC64LE.thashCall ⟨p.n, p.len⟩ name T.t1 o st len)
      fun _ _ => True :=
  tcallC_ct hz T.t1_verified name hl hct hlp hlm hll hlo hfit h₁ h₂ hsp hs₁ hs₂

/-- What a call of `thash4` on the lanes at `o` keeps, from `scratch` in `r19`. -/
theorem tcall_wp (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String) {o st len : Nat} (hl : Wots4.Lanes o st)
    (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st) (hlo : (famOf p).LenOk p.n len) {S : Addr} {t : State}
    (h19 : t.gpr .r19 = S) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 64)
    (hsp : t4Stack ≤ t.sp.toNat) (hstk : (below t.sp t4Stack).Disjoint ⟨S, 65536⟩) :
    WP isa (Impl.SlhDsa.PPC64LE.thashCall ⟨p.n, p.len⟩ name T.code o st len) t fun t' =>
      t'.sp = t.sp ∧ t'.wr = t.wr ∧ ∀ r ∈ preserved, t'.gpr r = t.gpr r :=
  tcall_ok hz T name hl hlp hlm hll hlo h19 hw hfit hsp hstk fun _ hc => ⟨hc.sp, hc.wr, hc.cs⟩

/-- What a call of `thash1` on the lanes at `o` keeps, from `scratch` in `r19`. -/
theorem tcall1_wp (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String) {o st len : Nat} (hl : Wots4.Lanes o st)
    (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st) (hlo : (famOf p).LenOk p.n len) {S : Addr} {t : State}
    (h19 : t.gpr .r19 = S) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 64)
    (hsp : t4Stack ≤ t.sp.toNat) (hstk : (below t.sp t4Stack).Disjoint ⟨S, 65536⟩) :
    WP isa (Impl.SlhDsa.PPC64LE.thashCall ⟨p.n, p.len⟩ name T.t1 o st len) t fun t' =>
      t'.sp = t.sp ∧ t'.wr = t.wr ∧ ∀ r ∈ preserved, t'.gpr r = t.gpr r :=
  tcall1_ok hz T name hl hlp hlm hll hlo h19 hw hfit hsp hstk fun _ hc => ⟨hc.sp, hc.wr, hc.cs⟩

section
variable (hF : FP p) (hA : As p) {σ₁ σ₂ : State} {S sig : Addr} (c₁ : Ctx p σ₁ S sig) (c₂ : Ctx p σ₂ S sig)
  {pk₁ a₁ pk₂ a₂ : List Byte} {I : Nat → Nat} (hIa : ∀ i < p.k, I i < 2 ^ p.a)
  (hsp : σ₁.sp = σ₂.sp) (hkp : σ₁.gpr .r5 = σ₂.gpr .r5) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.PPC64LE.Shake.Fns}
  (ht : f.t4 = T.code)

/-! ## A height -/

include hA hsp in
theorem lane_rel {t₀ z : Nat} {X₁ X₂ : Nat → List Byte} {u₁ u₂ : State} {j : Nat} (hj : j < 4) :
    RelCT isa (fun a b => UP p σ₁ S sig pk₁ a₁ I t₀ z X₁ u₁ j a ∧ UP p σ₂ S sig pk₂ a₂ I t₀ z X₂ u₂ j b)
      (Impl.SlhDsa.PPC64LE.Verify.forsUpLane p j) fun _ _ => True :=
  ct_upLane hA hj fun x y ⟨hx, hy⟩ => ⟨by rw [hx.fk.sp, hy.fk.sp, hsp], fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · rw [hx.fk.r19, hy.fk.r19]
    · rw [hx.fk.r21, hy.fk.r21]
    · rw [hx.r22, hy.r22]
    · rw [hx.r23, hy.r23]
    · rw [(hx.todo j hj (Nat.le_refl _)).idx, (hy.todo j hj (Nat.le_refl _)).idx]⟩

theorem up0 {σ : State} {pk a : List Byte} {t₀ m : Nat} {u₀ u : State}
    (h : HI p σ S sig pk a I t₀ u₀ m u) :
    UP p σ S sig pk a I t₀ (p.a - m) (fun k' => rootZ p σ.mem sig pk a (σ.gpr .r5).toNat I (tOf p t₀ k') (p.a - m))
      u₀ 0 u :=
  ⟨h.2.2.1.fk, h.2.2.1.r22, h.2.2.2, h.2.2.1.frame, fun _ h' => absurd h' (by omega),
    fun k' hk _ => h.2.2.1.lanes k' hk⟩

include hF hA c₁ c₂ hIa hsp ht in
theorem up_rel {t₀ : Nat} (ht₀ : t₀ < 2 ^ 32) {u₁ u₂ : State} (m : Nat) :
    RelCT isa (fun a b => HI p σ₁ S sig pk₁ a₁ I t₀ u₁ m a ∧ HI p σ₂ S sig pk₂ a₂ I t₀ u₂ m b)
      (Impl.SlhDsa.PPC64LE.Verify.forsUp p f) fun _ _ => True := by
  have hn32 := hF.n32
  have hn8 := hF.n8
  by_cases hm : 1 ≤ m ∧ m ≤ p.a
  swap
  · exact RelCT.of_false fun a b ⟨h, _⟩ => hm ⟨h.1, h.2.1⟩
  have hz : p.a - m < p.a := by omega
  let X₁ := fun k' => rootZ p σ₁.mem sig pk₁ a₁ (σ₁.gpr .r5).toNat I (tOf p t₀ k') (p.a - m)
  let X₂ := fun k' => rootZ p σ₂.mem sig pk₂ a₂ (σ₂.gpr .r5).toNat I (tOf p t₀ k') (p.a - m)
  unfold Impl.SlhDsa.PPC64LE.Verify.forsUp
  refine RelCT.mono (P := fun a b => UP p σ₁ S sig pk₁ a₁ I t₀ (p.a - m) X₁ u₁ 0 a ∧
    UP p σ₂ S sig pk₂ a₂ I t₀ (p.a - m) X₂ u₂ 0 b) ?_ (fun a b ⟨ha, hb⟩ => ⟨up0 ha, up0 hb⟩) fun _ _ h => h
  refine relSeq (lane_rel hA hsp (by decide)) (fun a h => upStep hF c₁ hIa ht₀ hz (by decide) h)
    (fun b h => upStep hF c₂ hIa ht₀ hz (by decide) h) ?_
  refine relSeq (lane_rel hA hsp (by decide)) (fun a h => upStep hF c₁ hIa ht₀ hz (by decide) h)
    (fun b h => upStep hF c₂ hIa ht₀ hz (by decide) h) ?_
  refine relSeq (lane_rel hA hsp (by decide)) (fun a h => upStep hF c₁ hIa ht₀ hz (by decide) h)
    (fun b h => upStep hF c₂ hIa ht₀ hz (by decide) h) ?_
  refine relSeq (lane_rel hA hsp (by decide)) (fun a h => upStep hF c₁ hIa ht₀ hz (by decide) h)
    (fun b h => upStep hF c₂ hIa ht₀ hz (by decide) h) ?_
  rw [ht]
  refine relSeq (B₁ := fun w => w.sp = σ₁.sp) (B₂ := fun w => w.sp = σ₂.sp)
    (tcall_ct hF.sz T f.t4name (Or.inl ⟨rfl, rfl⟩) (fun h => ct_argsH hA h) (by omega) (by omega)
      (by omega) hF.sz.fok.lenH c₁.fit
      (fun a h => ⟨h.fk.r19, by rw [h.fk.wr]; exact c₁.scr⟩) (fun b h => ⟨h.fk.r19, by rw [h.fk.wr]; exact c₂.scr⟩)
      (fun a b ha hb => by rw [ha.fk.sp, hb.fk.sp, hsp]) (fun a h => ⟨h.fk.spLe, h.fk.stkS⟩)
      (fun b h => ⟨h.fk.spLe, h.fk.stkS⟩))
    (fun a h => WP.mono (tcall_wp hF.sz T f.t4name (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega)
      (by omega) hF.sz.fok.lenH h.fk.r19
      (by rw [h.fk.wr]; exact c₁.scr) c₁.fit h.fk.spLe h.fk.stkS) fun w hw => by rw [hw.1, h.fk.sp])
    (fun b h => WP.mono (tcall_wp hF.sz T f.t4name (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega)
      (by omega) hF.sz.fok.lenH h.fk.r19
      (by rw [h.fk.wr]; exact c₂.scr) c₂.fit h.fk.spLe h.fk.stkS) fun w hw => by rw [hw.1, h.fk.sp]) ?_
  exact ct_utail hA fun x y ⟨hx, hy⟩ => ⟨by rw [hx, hy, hsp], fun _ h => absurd h List.not_mem_nil⟩

include hF hA c₁ c₂ hIa hsp ht in
theorem heights_rel {t₀ : Nat} (ht₀ : t₀ < 2 ^ 32) {u₁ u₂ : State} :
    RelCT isa (fun a b => HI p σ₁ S sig pk₁ a₁ I t₀ u₁ p.a a ∧ HI p σ₂ S sig pk₂ a₂ I t₀ u₂ p.a b)
      (.loop (Impl.SlhDsa.PPC64LE.Verify.forsUp p f) (.nonzero .d .r9)) fun a b =>
      GS p σ₁ S sig pk₁ a₁ I t₀ p.a (fun k' => rootZ p σ₁.mem sig pk₁ a₁ (σ₁.gpr .r5).toNat I (tOf p t₀ k') p.a) u₁ a ∧
      GS p σ₂ S sig pk₂ a₂ I t₀ p.a (fun k' => rootZ p σ₂.mem sig pk₂ a₂ (σ₂.gpr .r5).toNat I (tOf p t₀ k') p.a) u₂ b :=
  relLoop (fun m => decide (m ≠ 1)) (· - 1) (up_rel hF hA c₁ c₂ hIa hsp T ht ht₀)
    (heights_step hF c₁ hIa T ht ht₀) (heights_step hF c₂ hIa T ht ht₀) p.a

include hF hA c₁ c₂ hIa hsp hkp ht in
theorem leaves_rel {t₀ : Nat} (ht₀ : t₀ < 2 ^ 32) :
    RelCT isa (fun a b => GP p σ₁ S sig pk₁ a₁ I t₀ a ∧ GP p σ₂ S sig pk₂ a₂ I t₀ b)
      (Impl.SlhDsa.PPC64LE.Verify.forsLeaves p f) fun _ _ => True := by
  have hn32 := hF.n32
  have hn8 := hF.n8
  unfold Impl.SlhDsa.PPC64LE.Verify.forsLeaves
  refine relSeq (B₁ := fun u => FK p σ₁ S sig pk₁ a₁ I u) (B₂ := fun u => FK p σ₂ S sig pk₂ a₂ I u)
    (ct_leaves hA fun x y ⟨hx, hy⟩ => ⟨by rw [hx.fk.sp, hy.fk.sp, hsp], fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [hx.fk.r19, hy.fk.r19]
      · rw [hx.fk.r20, hy.fk.r20, hkp]
      · rw [hx.fk.r21, hy.fk.r21]
      · rw [hx.r22, hy.r22]⟩)
    (fun a h => WP.mono (leavesBlock_ok hF c₁ hIa ht₀ h.fk h.r22) fun _ h' => h'.1)
    (fun b h => WP.mono (leavesBlock_ok hF c₂ hIa ht₀ h.fk h.r22) fun _ h' => h'.1) ?_
  rw [ht]
  exact tcall_ct hF.sz T f.t4name (Or.inl ⟨rfl, rfl⟩) (fun h => ct_argsA hA h) (by omega) (by omega)
    (by omega) hF.sz.fok.lenF
    c₁.fit (fun a h => ⟨h.r19, by rw [h.wr]; exact c₁.scr⟩) (fun b h => ⟨h.r19, by rw [h.wr]; exact c₂.scr⟩)
    (fun a b ha hb => by rw [ha.sp, hb.sp, hsp]) (fun a h => ⟨h.spLe, h.stkS⟩) (fun b h => ⟨h.spLe, h.stkS⟩)

include hF hA c₁ c₂ hIa hsp hkp ht in
theorem group_rel (t₀ : Nat) :
    RelCT isa (fun a b => GP p σ₁ S sig pk₁ a₁ I t₀ a ∧ GP p σ₂ S sig pk₂ a₂ I t₀ b)
      (Impl.SlhDsa.PPC64LE.Verify.forsGroup p f) fun _ _ => True := by
  by_cases hk : t₀ < p.k
  swap
  · exact RelCT.of_false fun a b ⟨h, _⟩ => hk h.lt
  have ht₀ : t₀ < 2 ^ 32 := by have := hF.k; omega
  unfold Impl.SlhDsa.PPC64LE.Verify.forsGroup
  refine relSeq (B₁ := fun t => ∃ u, GP p σ₁ S sig pk₁ a₁ I t₀ u ∧ GS p σ₁ S sig pk₁ a₁ I t₀ 0
      (fun k' => F p pk₁ (adrsOf a₁ 3 (σ₁.gpr .r5).toNat 0 (lOf p I t₀ k')) (skOf p σ₁.mem sig t₀ k')) u t)
    (B₂ := fun t => ∃ u, GP p σ₂ S sig pk₂ a₂ I t₀ u ∧ GS p σ₂ S sig pk₂ a₂ I t₀ 0
      (fun k' => F p pk₂ (adrsOf a₂ 3 (σ₂.gpr .r5).toNat 0 (lOf p I t₀ k')) (skOf p σ₂.mem sig t₀ k')) u t)
    (leaves_rel hF hA c₁ c₂ hIa hsp hkp T ht ht₀)
    (fun a h => WP.mono (forsLeaves_ok hF c₁ hIa T ht ht₀ h.fk h.r22) fun t h' => ⟨a, h, h'.1⟩)
    (fun b h => WP.mono (forsLeaves_ok hF c₂ hIa T ht ht₀ h.fk h.r22) fun t h' => ⟨b, h, h'.1⟩) ?_
  refine RelCT.mono (P := fun a b => ∃ u₁ u₂, (GP p σ₁ S sig pk₁ a₁ I t₀ u₁ ∧ GS p σ₁ S sig pk₁ a₁ I t₀ 0
      (fun k' => F p pk₁ (adrsOf a₁ 3 (σ₁.gpr .r5).toNat 0 (lOf p I t₀ k')) (skOf p σ₁.mem sig t₀ k')) u₁ a) ∧
      (GP p σ₂ S sig pk₂ a₂ I t₀ u₂ ∧ GS p σ₂ S sig pk₂ a₂ I t₀ 0
      (fun k' => F p pk₂ (adrsOf a₂ 3 (σ₂.gpr .r5).toNat 0 (lOf p I t₀ k')) (skOf p σ₂.mem sig t₀ k')) u₂ b))
    ?_ (fun a b ⟨⟨u₁, h₁⟩, ⟨u₂, h₂⟩⟩ => ⟨u₁, u₂, h₁, h₂⟩) fun _ _ h => h
  refine RelCT.exists_ fun u₁ => RelCT.exists_ fun u₂ => ?_
  refine relSeq (ct_r23 fun x y ⟨hx, hy⟩ => ⟨by rw [hx.2.fk.sp, hy.2.fk.sp, hsp], fun _ h => absurd h List.not_mem_nil⟩)
    (fun a h => heights_start hF h.2) (fun b h => heights_start hF h.2) ?_
  refine relSeq (RelCT.mono (heights_rel hF hA c₁ c₂ hIa hsp T ht ht₀) (fun _ _ h => h) fun _ _ _ => trivial)
    (fun a h => wpLoop _ _ (heights_step hF c₁ hIa T ht ht₀) _ h)
    (fun b h => wpLoop _ _ (heights_step hF c₂ hIa T ht ht₀) _ h) ?_
  exact ct_roots hA fun x y ⟨hx, hy⟩ => ⟨by rw [hx.fk.sp, hy.fk.sp, hsp], fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [hx.fk.r19, hy.fk.r19]
    · rw [hx.r22, hy.r22]⟩

end

end VG.Proof.SlhDsa.PPC64LE.ForsPk
