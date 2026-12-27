module

public import VerifiedGarbage.Proof.MlDsa.Arm.Sign.Inst
public import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.MlDsa.Arm.Pack.Unpack
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Arm.Scrub
meta import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.MlDsa.Arm.Sign.PhaseDCT
import VerifiedGarbage.Proof.MlDsa.Arm.Sign.SignCT
import VerifiedGarbage.Proof.Framework.RelCT
import VerifiedGarbage.Proof.Framework.Arm.Frame
import VerifiedGarbage.Proof.Framework.Arm.RelCT
import VerifiedGarbage.Proof.Framework.Arm.Inline
public import VerifiedGarbage.Proof.Argon2.Arm.Push
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.Mem
public import VerifiedGarbage.Proof.MlDsa.Arm.Sign.PhaseD
public import VerifiedGarbage.Proof.MlDsa.Arm.Sign.Blocks
public import VerifiedGarbage.Proof.MlDsa.Arm.Sign.Top
public import VerifiedGarbage.Impl.MlDsa.Arm.PreparedKey
public import VerifiedGarbage.Proof.MlDsa.Prepare
public import VerifiedGarbage.Proof.MlDsa.Arm.Sign.PhaseA
public import VerifiedGarbage.Proof.MlDsa.Arm.Sign.BlockTr
import VerifiedGarbage.Proof.Framework.Arm.Steps
import VerifiedGarbage.Proof.Rc2.PairMem
meta import VerifiedGarbage.Proof.MlDsa.Arm.Sign.PhaseDCT
meta import VerifiedGarbage.Proof.MlDsa.Arm.Sign.SignCT
meta import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Framework.Arm.Frame
meta import VerifiedGarbage.Proof.Framework.Arm.RelCT
meta import VerifiedGarbage.Proof.Framework.Arm.Inline
meta import VerifiedGarbage.Proof.Argon2.Arm.Push
meta import VerifiedGarbage.Proof.Framework.Arm.Contract
meta import VerifiedGarbage.Proof.Framework.Arm.RegUpd
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.MlKem.Mem
meta import VerifiedGarbage.Proof.MlDsa.Arm.Sign.PhaseD
meta import VerifiedGarbage.Proof.MlDsa.Arm.Sign.Blocks
meta import VerifiedGarbage.Proof.MlDsa.Arm.Sign.Top
meta import VerifiedGarbage.Impl.MlDsa.Arm.PreparedKey
meta import VerifiedGarbage.Proof.MlDsa.Prepare
meta import VerifiedGarbage.Proof.MlDsa.Arm.Sign.BlockTr
meta import VerifiedGarbage.Proof.Framework.Arm.Steps
meta import VerifiedGarbage.Proof.Rc2.PairMem

/-! ### `MlDsa.Arm.PreparedKey.CT`, which only this module used -/

section

/-! ### `MlDsa.Arm.PreparedKey.Entry`, which this module and modules that import it used -/

section

/-! ### `MlDsa.Arm.PreparedKey.Body`, which this module and modules that import it used -/

section

/-!
# ML-DSA on ARMv7, preparing keys: the body

In the layout of the key (`r4`, read) and of `prepared` and `scratch`
(`r8` and `r7`, written): the copy of the key to `prepared`, then each
polynomial unpacked to its place after it and transformed there
(`publicPoly_ok`, `secretPoly_ok`), so that after the loop `prepared` holds
the prepared key (`public_body`, `secret_body`), as on AArch64. The call of
`vg_mldsa_unpack_t1` is proven as the signing function's calls are
(`t1At_ok`, in `Sign/PrimsC.lean`'s style).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.Sign

open VG VG.Arm VG.Impl.MlDsa.Arm.Sign
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

section
variable {D : Nat} {rbs wbs : List (Reg × Nat)}

theorem t1Args_ok {v f : Ptr} (b1 : v.1 ∈ bases) (b2 : f.1 ∈ bases) : [Arg.ptr v, .ptr f].all Arg.ok = true := by
  simp [Arg.ok, b1, b2]

theorem t1Pre {S : Nat} {s E : State} (En : Ent D rbs wbs s S E) {v f : Ptr}
    (hc : rwChk (rbs ++ wbs) wbs v 320 f 1024 = true)
    (g0 : E.gpr .r0 = s.gpr v.1 + BitVec.ofNat 32 v.2) (g1 : E.gpr .r1 = s.gpr f.1 + BitVec.ofNat 32 f.2)
    (hrd : E.rd = [⟨pa s v, 320⟩]) (hwr : E.wr = [pR (pa s f)]) :
    (unpackT1Contract Arm.abi S).pre E := by
  obtain ⟨_, i1, i2, d12, _⟩ := rwChk_spec hc
  sig_pre [unpackT1Contract, unpackT1Sig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
  simp only [g0, g1, En.L.w i1 (by decide), En.L.w i2 (by decide)]
  exact ⟨wf0 En.wf, hrd, hwr, En.L.disj d12, En.conj (bs := [(v, 320), (f, 1024)]) (by simp [i1, i2]),
    En.L.fit i1 (by decide), En.L.fit i2 (by decide)⟩

theorem t1At_ok {n : String} {c : Prog isa} (C : Callee (fun S => unpackT1Contract Arm.abi S) 0 D c)
    {s : State} (L : Lay D rbs wbs s) {v f : Ptr} (hc : rwChk (rbs ++ wbs) wbs v 320 f 1024 = true) :
    WP isa (callR n c [.ptr v, .ptr f]) s fun s' => PPostB D s s' [(f, 1024)] ∧ CS s s' ∧
      PolyIs s'.mem (pa s f) ((simpleBitUnpack (bytesAt s.mem (pa s v) 320) t1Max).map
        fun c => ofInt (c * 2 ^ d : Nat)) := by
  obtain ⟨w1, i1, i2, _, b1, b2⟩ := rwChk_spec hc
  refine WP.mono (callR_ok C.ver.1 (by have := C.su; have := C.hS; omega_arith) (t1Args_ok b1 b2) L.sp
    (rd := [⟨pa s v, 320⟩]) (wr := [pR (pa s f)])
    (fun s1 hA k => t1Pre (ent_R L k (by have := C.hS; omega_using [this]) _ _) hc
      (by rw [vR _ _ _ nl0]; exact (argsIn2 hA).1) (by rw [vR _ _ _ nl1]; exact (argsIn2 hA).2) rfl rfl)
    (Covers.append_left (L.cR i1) (Covers.right (L.cW w1))) (L.cW w1))
    fun s' ⟨hpost, hcs, s1, hA, k, hq⟩ => ⟨hpost, hcs, ?_⟩
  obtain ⟨e1, e2⟩ := argsIn2 hA
  sig_post [unpackT1Contract, unpackT1Sig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at hq
  simp only [e1, e2, Arg.val, k.mem, L.w i1 (by decide), L.w i2 (by decide)] at hq
  exact hq

theorem t1At_tr {n : String} {c : Prog isa} (C : Callee (fun S => unpackT1Contract Arm.abi S) 0 D c)
    {v f : Ptr} (hc : rwChk (rbs ++ wbs) wbs v 320 f 1024 = true) :
    RelCT isa (LRel D rbs wbs) (callR n c [.ptr v, .ptr f]) fun _ _ => True := by
  obtain ⟨w1, i1, i2, _, b1, b2⟩ := rwChk_spec hc
  have hS : C.S ≤ D := by have := C.hS; omega_using [this]
  refine callR_tr C.ver.1 C.ver.2.1 (t1Args_ok b1 b2) fun x y x1 y1 R ⟨hAx, kx⟩ ⟨hAy, ky⟩ =>
    ⟨_, _, _, _, t1Pre (ent_R R.lx kx hS [⟨pa x v, 320⟩] [pR (pa x f)]) hc
      (by rw [vR _ _ _ nl0]; exact (argsIn2 hAx).1) (by rw [vR _ _ _ nl1]; exact (argsIn2 hAx).2) rfl rfl,
      t1Pre (ent_R R.ly ky hS [⟨pa y v, 320⟩] [pR (pa y f)]) hc
      (by rw [vR _ _ _ nl0]; exact (argsIn2 hAy).1) (by rw [vR _ _ _ nl1]; exact (argsIn2 hAy).2) rfl rfl, ?_,
      by rw [kx.rd, kx.wr]; exact Covers.append_left (R.lx.cR i1) (Covers.right (R.lx.cW w1)),
      by rw [kx.wr]; exact R.lx.cW w1,
      by rw [ky.rd, ky.wr]; exact Covers.append_left (R.ly.cR i1) (Covers.right (R.ly.cW w1)),
      by rw [ky.wr]; exact R.ly.cW w1⟩
  obtain ⟨hx1, hx2⟩ := argsIn2 hAx
  obtain ⟨hy1, hy2⟩ := argsIn2 hAy
  sig_pub [unpackT1Contract, unpackT1Sig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
  simp only [kx.sp, ky.sp, hx1, hx2, hy1, hy2, Arg.val, R.eq i1, R.eq i2, R.sp, and_self]

end

end VG.Proof.MlDsa.Arm.Sign


namespace VG.Proof.MlDsa.Arm.PreparedKey

open VG VG.Arm VG.Spec.MlDsa
open VG.Impl.MlDsa (KeyKind)
open VG.Impl.MlDsa.Arm.PreparedKey
open VG.Impl.MlDsa.Arm.Sign (Prims Ptr Arg callR callS copy seqR sc oRS oPS lea setB skT0)
open VG.Proof.MlDsa.Arm.Sign

open VG.Proof.MlDsa.Verify (vRho aSeed)
open VG.Proof.MlDsa.Prepare
open VG.Spec.Sha3 (bytesAt)

/-- What the proof needs of the primitives: that they are correct and constant time, and when the
sampler succeeds. -/
structure PrepOk (P : Prims) (D : Nat) extends PrimsOk P D where
  unpackT1 : Callee (fun S => unpackT1Contract Arm.abi S) 0 D Impl.MlDsa.Arm.Pack.unpackT1
  rejVal : ∀ s t s', (rejNTTContract Arm.abi rejNTT.S).pre s → Exec isa P.rejNTT s t s' →
    s'.gpr .r0 = if Full (bytesAt s.mem (State.addr (s.gpr .r0)) 34) then 1 else 0

/-! ## The layout -/

/-- The size of `scratch`, in bytes. -/
abbrev scrLen (_ : Params) : Nat := 8 * prepareScratchWords

/-- The parameter sets. -/
def params : List Params := [mlDsa44, mlDsa65, mlDsa87]

/-- The key. -/
abbrev rb (p : Params) (k : KeyKind) : List (Reg × Nat) := [(.r4, k.len p)]
/-- `prepared` and `scratch`. -/
abbrev wb (p : Params) (k : KeyKind) : List (Reg × Nat) := [(.r8, keyB p k), (.r7, scrLen p)]

theorem bases_io (p : Params) (k : KeyKind) : ∀ b ∈ rb p k ++ wb p k, b.1 ∈ bases := by
  intro b hb
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> dsimp only <;> decide

/-- The encoded key. -/
abbrev key (p : Params) (k : KeyKind) (s : State) : List Byte := bytesAt s.mem (pa s (.r4, 0)) (k.len p)

/-- The buffers written. -/
abbrev outs (p : Params) (k : KeyKind) : List (Ptr × Nat) := [((.r8, 0), keyB p k), ((.r7, 0), scrLen p)]

/-- What holds throughout a run from `σ`, the state with the buffers in their registers. -/
structure Base (D : Nat) (p : Params) (k : KeyKind) (σ s : State) : Prop where
  lay : Lay D (rb p k) (wb p k) s
  post : PPostB D σ s (outs p k)
  cs : CS σ s
  src : key p k s = key p k σ

/-- What a piece that writes `ws` needs of the layout to keep `Base`. -/
def bChk (p : Params) (k : KeyKind) (ws : List (Ptr × Nat)) : Bool :=
  keepB (rb p k ++ wb p k) ws (.r4, 0) (k.len p) && ws.all fun w => inB (wb p k) w.1 w.2 && decide (w.1.1 ∈ bases)

section
variable {D : Nat} {p : Params} {k : KeyKind}

theorem Base.start {σ : State} (L : Lay D (rb p k) (wb p k) σ) : Base D p k σ σ :=
  ⟨L, PostB.refl _ _ _, fun _ _ _ => rfl, rfl⟩

theorem Base.step {σ s s' : State} (h : Base D p k σ s) {ws : List (Ptr × Nat)} (hP : PPostB D s s' ws) (hcs : CS s s')
    (hc : bChk p k ws = true) : Base D p k σ s' := by
  simp only [bChk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨c1, c2⟩ := hc
  refine ⟨h.lay.post hP (bases_io p k), ⟨hP.rd.trans h.post.rd, hP.wr.trans h.post.wr,
    fun r hr => (hP.bs r hr).trans (h.post.bs r hr), hP.sp.trans h.post.sp, h.post.frame.trans ?_⟩, h.cs.trans hcs,
    (h.lay.keepBytes hP c1).trans h.src⟩
  have f := hP.frame
  rw [h.post.sp, map_toR_post h.post fun w hw => (c2 w hw).2] at f
  refine f.sub fun R hR => ?_
  rcases List.mem_append.mp hR with hR | hR
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hR
    obtain ⟨n, hn, hl⟩ := inB_spec (c2 w hw).1
    refine ⟨toR σ ((w.1.1, 0), n), List.mem_append_left _ (List.mem_map_of_mem ?_), ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hn ⊢
      rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨⟨h1, trivial⟩, h2⟩
      · exact .inr ⟨⟨h1, trivial⟩, h2⟩
    · simp only [toR, pa, BitVec.add_zero]
      exact Offset.sub_base _ hl
  · exact ⟨R, List.mem_append_right _ hR, fun _ h => h⟩

theorem Base.slice {σ s : State} (h : Base D p k σ s) {o l : Nat} (hl : o + l ≤ k.len p) :
    bytesAt s.mem (pa s (.r4, o)) l = ((key p k σ).drop o).take l := by
  rw [← h.src, key, pa, pa, BitVec.add_zero, MlKem.bytesAt_slice _ _ hl]

/-- Two runs in the same layout, with the same `ρ`, each satisfying `I` from its own initial state. -/
def Two (D : Nat) (p : Params) (k : KeyKind) (I : State → State → Prop) (x y : State) : Prop :=
  ∃ σ₁ σ₂, LRel D (rb p k) (wb p k) σ₁ σ₂ ∧ vRho (key p k σ₁) = vRho (key p k σ₂) ∧ I σ₁ x ∧ I σ₂ y

theorem Base.two {σ₁ σ₂ x y : State} (h : LRel D (rb p k) (wb p k) σ₁ σ₂) (h₁ : Base D p k σ₁ x)
    (h₂ : Base D p k σ₂ y) : LRel D (rb p k) (wb p k) x y :=
  h.post (bases_io p k) h₁.post h₂.post

/-- `c` takes each run from `I` to `J`, and leaks the same in two runs related by `I`. -/
structure Pc (D : Nat) (p : Params) (k : KeyKind) (I J : State → State → Prop) (c : Prog isa) : Prop where
  ok : ∀ σ s, I σ s → WP isa c s (J σ)
  tr : RelCT isa (Two D p k I) c fun _ _ => True

variable {I J K : State → State → Prop}

theorem Pc.rel {c : Prog isa} (h : Pc D p k I J c) : RelCT isa (Two D p k I) c (Two D p k J) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hr e₁ e₂
  refine ⟨(h.tr _ _ _ _ _ _ hr e₁ e₂).1, ?_⟩
  obtain ⟨σ₁, σ₂, r, q, i₁, i₂⟩ := hr
  obtain ⟨_, _, f₁, g₁⟩ := h.ok σ₁ s₁ i₁
  obtain ⟨_, _, f₂, g₂⟩ := h.ok σ₂ s₂ i₂
  obtain ⟨-, rfl⟩ := Exec.det e₁ f₁
  obtain ⟨-, rfl⟩ := Exec.det e₂ f₂
  exact ⟨σ₁, σ₂, r, q, g₁, g₂⟩

theorem Pc.seq {c₁ c₂ : Prog isa} (h₁ : Pc D p k I J c₁) (h₂ : Pc D p k J K c₂) : Pc D p k I K (.seq c₁ c₂) :=
  ⟨fun σ s hs => WP.seq (WP.mono (h₁.ok σ s hs) fun s' h => h₂.ok σ s' h), RelCT.seq h₁.rel h₂.tr⟩

theorem Pc.seqR {f : Nat → Prog isa} {I : Nat → State → State → Prop} (n a : Nat)
    (h : ∀ j, a ≤ j → j < a + n → Pc D p k (I j) (I (j + 1)) (f j)) : Pc D p k (I a) (I (a + n)) (seqR f a n) :=
  ⟨fun σ s hs => seqR_ok (I := fun j => I j σ) n a (fun j h₁ h₂ s hs => (h j h₁ h₂).ok σ s hs) s hs,
    RelCT.mono (seqR_tr (R := fun j => Two D p k (I j)) n a fun j h₁ h₂ => (h j h₁ h₂).rel) (fun _ _ h => h)
      fun _ _ _ => trivial⟩

theorem Pc.mono {c : Prog isa} {I' J' : State → State → Prop} (h : Pc D p k I J c) (hI : ∀ σ s, I' σ s → I σ s)
    (hJ : ∀ σ s, J σ s → J' σ s) : Pc D p k I' J' c :=
  ⟨fun σ s hs => WP.mono (h.ok σ s (hI σ s hs)) fun s' h => hJ σ s' h,
    RelCT.mono h.tr (fun _ _ ⟨σ₁, σ₂, r, q, i₁, i₂⟩ => ⟨σ₁, σ₂, r, q, hI _ _ i₁, hI _ _ i₂⟩) fun _ _ h => h⟩

/-- Constant time of a piece, from a relation of two runs in the same layout. -/
theorem lrel {c : Prog isa} (hI : ∀ σ s, I σ s → Base D p k σ s)
    (h : RelCT isa (LRel D (rb p k) (wb p k)) c fun _ _ => True) : RelCT isa (Two D p k I) c fun _ _ => True :=
  RelCT.mono h (fun _ _ ⟨_, _, r, _, i₁, i₂⟩ => (hI _ _ i₁).two r (hI _ _ i₂)) fun _ _ h => h

end

/-! ## The matrix key so far -/

/-- The start of the rows. -/
abbrev rows (p : Params) (k : KeyKind) : Nat := matrixKeyRows (k.len p)

/-- With the first `e` entries of `Â` and the polynomials of the first `t` rows, in the first `N`
bytes of `prepared`, and the flag of those entries. -/
structure Inv (D : Nat) (p : Params) (k : KeyKind) (N e t : Nat) (σ s : State) : Prop where
  base : Base D p k σ s
  seed : bytesAt s.mem (pa s (sc oRS)) 32 = vRho (key p k σ)
  enc : bytesAt s.mem (pa s (.r8, 0)) (k.len p) = key p k σ
  lo : s.mem.readW (pa s (.r8, k.len p)) 32 = bit (AllF p (key p k σ) e)
  hi : s.mem.readW (pa s (.r8, k.len p + 4)) 32 = 0
  polys : ∀ r < t, (rowAt p k r).2 + 1024 ≤ N ∧ PolyIs s.mem (pa s (rowAt p k r)) (keyPoly p k (key p k σ) r)
  mats : ∀ e' < e, (entAt p k e').2 + 1024 ≤ N ∧
    (AllF p (key p k σ) e → PolyIs s.mem (pa s (entAt p k e')) (ent (eSeed p (key p k σ) e')))

/-- What a piece that writes `ws`, after the first `N` bytes of `prepared`, needs of the layout. -/
def iChk (p : Params) (k : KeyKind) (N : Nat) (ws : List (Ptr × Nat)) : Bool :=
  bChk p k ws && keepB (rb p k ++ wb p k) ws (sc oRS) 32 && keepB (rb p k ++ wb p k) ws (.r8, 0) N &&
    decide (k.len p + 8 ≤ N)

section
variable {D : Nat} {p : Params} {k : KeyKind}

theorem Inv.step {N e t : Nat} {σ s s' : State} (h : Inv D p k N e t σ s) {ws : List (Ptr × Nat)}
    (hP : PPostB D s s' ws) (hcs : CS s s') (hc : iChk p k N ws = true) : Inv D p k N e t σ s' := by
  simp only [iChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
  have L := h.base.lay
  have sub : ∀ {o l : Nat}, o + l ≤ N → keepB (rb p k ++ wb p k) ws (.r8, o) l = true := fun ho =>
    keepB_sub c3 (Nat.zero_le _) (by rw [Nat.zero_add]; exact ho)
  exact ⟨h.base.step hP hcs c1, (L.keepBytes hP c2).trans h.seed, (L.keepBytes hP (sub (by omega_using [c4]))).trans h.enc,
    (L.keepW hP (sub (by omega_using [c4]))).trans h.lo, (L.keepW hP (sub (by omega_using [c4]))).trans h.hi,
    fun r hr => ⟨(h.polys r hr).1, L.keepPoly hP (sub (h.polys r hr).1) (h.polys r hr).2⟩,
    fun e' he => ⟨(h.mats e' he).1, fun ha => L.keepPoly hP (sub (h.mats e' he).1) ((h.mats e' he).2 ha)⟩⟩

theorem Inv.more {N N' e t : Nat} (hN : N ≤ N') {σ s : State} (h : Inv D p k N e t σ s) : Inv D p k N' e t σ s :=
  { h with
    polys := fun r hr => ⟨Nat.le_trans (h.polys r hr).1 hN, (h.polys r hr).2⟩
    mats := fun e' he => ⟨Nat.le_trans (h.mats e' he).1 hN, (h.mats e' he).2⟩ }

/-! ## The flag -/

/-- What a block that writes memory through `r0`, `r1` and `r2` leaves. -/
theorem postB_low {s s' : State} {q : Ptr} {l : Nat} (hg : ∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r2 → s'.gpr r = s.gpr r)
    (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) (hsp : s'.sp = s.sp) (hf : Frame [⟨pa s q, l⟩] s.mem s'.mem) :
    PPostB D s s' [(q, l)] ∧ CS s s' :=
  have c : CS s s' := fun r hr _ => hg r (fun h => by subst h; exact absurd hr (by decide))
    (fun h => by subst h; exact absurd hr (by decide)) fun h => by subst h; exact absurd hr (by decide)
  ⟨PostB.of_cs c hrd hwr hsp hf, c⟩

/-- The address `lea` gives, and 4 bytes on. -/
theorem flag_addr {s : State} (L : Lay D (rb p k) (wb p k) s) (hin : inB (wb p k) (.r8, k.len p) 8 = true) {o : Nat}
    (ho : o ≤ 4) : State.addr (s.gpr .r8 + BitVec.ofNat 32 (k.len p) + BitVec.ofNat 32 o) = pa s (.r8, k.len p + o) := by
  obtain ⟨n, hn, hl⟩ := inB_spec hin
  have := L.nw _ (List.mem_append_right _ hn)
  dsimp only at this hl
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact addr_add (by omega_using [this, hl, ho])

theorem initFlag_ok {s : State} (L : Lay D (rb p k) (wb p k) s) (hin : inB (wb p k) (.r8, k.len p) 8 = true) :
    WP isa (.block (initFlag p k)) s fun s' => PPostB D s s' [((.r8, k.len p), 8)] ∧ CS s s' ∧
      s'.mem.readW (pa s (.r8, k.len p)) 32 = 1 ∧ s'.mem.readW (pa s (.r8, k.len p + 4)) 32 = 0 := by
  have a0 := flag_addr L hin (o := 0) (by decide)
  have a4 := flag_addr L hin (o := 4) (by decide)
  have i0 : InRegions s.wr (pa s (.r8, k.len p)) 4 := L.iW (inB_sub hin (by omega_using []))
  have i4 : InRegions s.wr (pa s (.r8, k.len p + 4)) 4 := L.iW (inB_sub hin (by omega_using []))
  rw [Nat.add_zero] at a0
  have e4 : pa s (.r8, k.len p + 4) = pa s (.r8, k.len p) + BitVec.ofNat 64 4 := pa_add s .r8 _ 4
  refine WP.block_append_iff.mpr (WP.mono (lea_ok .r1 (.r8, k.len p) (show Reg.r8 ≠ .r1 by decide) s) fun s₁ ⟨g₁, k₁⟩ => ?_)
  dsimp only at g₁
  refine Steps.wp_movi (by decide) fun s₂ u₂ => Steps.wp_str (a := pa s (.r8, k.len p)) (by decide)
    (by rw [u₂.other _ (by decide), g₁]; exact a0) (by rw [u₂.wr, k₁.wr]; exact i0) fun s₃ u₃ =>
    Steps.wp_movi (by decide) fun s₄ u₄ => Steps.wp_str (a := pa s (.r8, k.len p + 4)) (by decide)
    (by rw [u₄.other _ (by decide), u₃.gpr, u₂.other _ (by decide), g₁]; exact a4)
    (by rw [u₄.wr, u₃.wr, u₂.wr, k₁.wr]; exact i4) fun s₅ u₅ => WP.block_nil ?_
  have hm : s₅.mem = (s.mem.writeW (pa s (.r8, k.len p)) (1 : BitVec 32)).writeW (pa s (.r8, k.len p + 4)) (0 : BitVec 32) := by
    rw [u₅.mem, u₄.gpr, u₄.mem, u₃.mem, u₂.gpr, u₂.mem, k₁.mem]
  have hf : Frame [⟨pa s (.r8, k.len p), 8⟩] s.mem s₅.mem := by
    rw [hm, e4]
    exact ((Frame.refl _ _).writeW (List.mem_singleton_self _) _ ((by simp [Region.Contains]))).writeW
      (List.mem_singleton_self _) _ (Offset.contains_base _ (by decide) (by decide))
  obtain ⟨hP, hcs⟩ := postB_low (D := D) (s := s) (s' := s₅) (q := (.r8, k.len p)) (l := 8)
    (fun r h0 h1 _ => by rw [u₅.gpr, u₄.other _ h0, u₃.gpr, u₂.other _ h0, k₁.gpr r (by simpa using h1)])
    (by rw [u₅.rd, u₄.rd, u₃.rd, u₂.rd, k₁.rd]) (by rw [u₅.wr, u₄.wr, u₃.wr, u₂.wr, k₁.wr])
    (by rw [u₅.sp, u₄.sp, u₃.sp, u₂.sp, k₁.sp]) hf
  refine ⟨hP, hcs, ?_, ?_⟩
  · have hd : Region.Disjoint ⟨pa s (.r8, k.len p), 4⟩ ⟨pa s (.r8, k.len p + 4), 4⟩ := by
      rw [e4]
      exact (Offset.disjoint_base _ (Nat.le_refl _) (by decide)).symm
    rw [hm, ((Frame.refl [⟨pa s (.r8, k.len p + 4), 4⟩] _).writeW (List.mem_singleton_self _) _
      (Region.contains_self _ _)).readW (Region.contains_self _ _) (fun R hR => by
        rw [List.mem_singleton.mp hR]; exact hd) (by decide), Mem.readW_writeW_self32]
  · rw [hm, Mem.readW_writeW_self32]

theorem andFlag_ok {s : State} (L : Lay D (rb p k) (wb p k) s) (hin : inB (wb p k) (.r8, k.len p) 8 = true) :
    WP isa (.block (andFlag p k)) s fun s' => PPostB D s s' [((.r8, k.len p), 4)] ∧ CS s s' ∧
      s'.mem.readW (pa s (.r8, k.len p)) 32 = s.mem.readW (pa s (.r8, k.len p)) 32 &&& s.gpr .r0 := by
  have a0 := flag_addr L hin (o := 0) (by decide)
  have i0 : InRegions s.wr (pa s (.r8, k.len p)) 4 := L.iW (inB_sub hin (by omega_using []))
  rw [Nat.add_zero] at a0
  refine WP.block_append_iff.mpr (WP.mono (lea_ok .r1 (.r8, k.len p) (show Reg.r8 ≠ .r1 by decide) s) fun s₁ ⟨g₁, k₁⟩ => ?_)
  dsimp only at g₁
  refine Steps.wp_ldr (a := pa s (.r8, k.len p)) (by decide) (by rw [g₁]; exact a0)
    (by rw [k₁.wr, k₁.rd]; obtain ⟨R, hR, hc⟩ := i0; exact ⟨R, List.mem_append_right _ hR, hc⟩) fun s₂ u₂ =>
    Steps.wp_andr fun s₃ u₃ => Steps.wp_str (a := pa s (.r8, k.len p)) (by decide)
    (by rw [u₃.other _ (by decide), u₂.other _ (by decide), g₁]; exact a0) (by rw [u₃.wr, u₂.wr, k₁.wr]; exact i0)
    fun s₄ u₄ => WP.block_nil ?_
  have hm : s₄.mem = s.mem.writeW (pa s (.r8, k.len p)) (s.mem.readW (pa s (.r8, k.len p)) 32 &&& s.gpr .r0) := by
    rw [u₄.mem, u₃.gpr, u₃.mem, u₂.gpr, u₂.mem, u₂.other _ (by decide), k₁.mem, k₁.gpr .r0 (by decide)]
  have hf : Frame [⟨pa s (.r8, k.len p), 4⟩] s.mem s₄.mem := by
    rw [hm]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  obtain ⟨hP, hcs⟩ := postB_low (D := D) (s := s) (s' := s₄) (q := (.r8, k.len p)) (l := 4)
    (fun r _ h1 h2 => by rw [u₄.gpr, u₃.other _ h2, u₂.other _ h2, k₁.gpr r (by simpa using h1)])
    (by rw [u₄.rd, u₃.rd, u₂.rd, k₁.rd]) (by rw [u₄.wr, u₃.wr, u₂.wr, k₁.wr])
    (by rw [u₄.sp, u₃.sp, u₂.sp, k₁.sp]) hf
  refine ⟨hP, hcs, ?_⟩
  rw [hm, Mem.readW_writeW_self32]

/-- A block whose accesses are through `r1`, which it sets from `r8`, leaks only the address. -/
theorem flag_tr {is : List Instr} (h1 : blockOk [.r1] is = true) {P : State → State → Prop}
    (hP : ∀ x y, P x y → x.gpr .r8 = y.gpr .r8) :
    RelCT isa P (.block (lea .r1 (.r8, k.len p) ++ is)) fun _ _ => True := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  refine ⟨?_, trivial⟩
  have hn : ∀ i ∈ lea .r1 (.r8, k.len p), ∀ s, isa.addrs i s = [] := by
    intro i hi _
    simp only [lea, Impl.MlDsa.Arm.Sign.movi, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  have key : ∀ {s s' : State} {t : List Leak}, Exec isa (.block (lea .r1 (.r8, k.len p) ++ is)) s t s' →
      ∃ u, u.gpr .r1 = s.gpr .r8 + BitVec.ofNat 32 (k.len p) ∧ Exec isa (.block is) u t s' := by
    intro s s' t h
    obtain ⟨t₀, u, e, g, _⟩ := lea_ok .r1 (.r8, k.len p) (show Reg.r8 ≠ .r1 by decide) s
    rw [Exec.block_iff] at h e
    rw [execBlock_append, e, Option.bind_some] at h
    obtain ⟨⟨u', l'⟩, h₁, eq₁⟩ := Option.map_eq_some_iff.mp h
    cases eq₁
    rw [execBlock_nomem hn e, List.nil_append]
    exact ⟨u, g, Exec.block_iff.mpr h₁⟩
  obtain ⟨u₁, g₁, f₁⟩ := key e₁
  obtain ⟨u₂, g₂, f₂⟩ := key e₂
  exact (block_tr (P := fun x y => x.gpr .r1 = y.gpr .r1) h1 (fun x y h r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact h) _ _ _ _ _ _ (g₁.trans ((congrArg (· + _) (hP _ _ hp)).trans g₂.symm)) f₁ f₂).1

end

/-- The result of a call of the sampler. -/
theorem rejRes_ok {P : Prims} {D : Nat} (hP : PrepOk P D) {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay D rbs wbs s)
    {a : Ptr} (hc : rejChk (rbs ++ wbs) wbs a = true) :
    WP isa (callR "vg_mldsa_rej_ntt_poly" P.rejNTT [.ptr (sc oRS), .ptr a, .ptr (sc oPS)]) s fun s' =>
      s'.gpr .r0 = if Full (bytesAt s.mem (pa s (sc oRS)) 34) then 1 else 0 := by
  obtain ⟨w1, w2, i1, i2, i3, _, _, _, ok⟩ := rejChk_spec hc
  refine WP.mono (callR_ok (hv_with hP.rejNTT.ver.1 hP.rejVal) (by have := hP.rejNTT.su; have := hP.rejNTT.hS; omega_arith)
    ok L.sp (rd := [⟨pa s (sc oRS), 34⟩]) (wr := [⟨pa s a, 1024⟩, ⟨pa s (sc oPS), 2048⟩])
    (fun s1 hA k => rejPre (ent_R L k (by have := hP.rejNTT.hS; omega_using [this]) _ _) hc
      (by rw [vR _ _ _ nl0]; exact (argsIn3 hA).1) (by rw [vR _ _ _ nl1]; exact (argsIn3 hA).2.1)
      (by rw [vR _ _ _ nl2]; exact (argsIn3 hA).2.2) rfl rfl)
    (Covers.append_left (L.cR i1) (Covers.right (Covers.cons (L.cW w1) (L.cW w2)))) (Covers.cons (L.cW w1) (L.cW w2)))
    fun s' ⟨_, _, s1, hA, k, _, hx⟩ => ?_
  obtain ⟨e1, _, _⟩ := argsIn3 hA
  simp only [State.withRegions_gpr, State.withRegions_mem, vR _ _ _ nl0, State.callEntry_mem, e1, Arg.val, k.mem,
    State.addr, L.w (p := sc oRS) i1 (by decide)] at hx
  exact hx

/-! ## The pieces -/

section
variable {P : Prims} {D : Nat} (hP : PrepOk P D) {p : Params} (hp : p ∈ params) {k : KeyKind}

/-- What the copies of the key and of `ρ`, and the flag, need of the layout. -/
def startChk (p : Params) (k : KeyKind) : Bool :=
  copyChk (rb p k ++ wb p k) (wb p k) (.r8, 0) (.r4, 0) (k.len p) && bChk p k [((.r8, 0), k.len p)] &&
    copyChk (rb p k ++ wb p k) (wb p k) (sc oRS) (.r4, 0) 32 && bChk p k [(sc oRS, 32)] &&
    keepB (rb p k ++ wb p k) [(sc oRS, 32)] (.r8, 0) (k.len p) && bChk p k [((.r8, k.len p), 8)] &&
    keepB (rb p k ++ wb p k) [((.r8, k.len p), 8)] (.r8, 0) (k.len p) &&
    keepB (rb p k ++ wb p k) [((.r8, k.len p), 8)] (sc oRS) 32 && inB (wb p k) (.r8, k.len p) 8 &&
    decide (32 ≤ k.len p)

theorem start_chk : ∀ p ∈ params, ∀ k ∈ kinds, startChk p k = true := by decide +kernel

include hp

omit hp in
theorem copy_lrel {dst src : Ptr} {n n₁ n₂ : Nat} (h1 : (dst.1, n₁) ∈ rb p k ++ wb p k) (h2 : (src.1, n₂) ∈ rb p k ++ wb p k)
    (b1 : src.1 ∈ bases) (b2 : dst.1 ∈ bases) : RelCT isa (LRel D (rb p k) (wb p k)) (copy dst src n) fun _ _ => True :=
  copy_tr b1 b2 fun _ _ h => ⟨h.regs (dst.1, n₁) h1, h.regs (src.1, n₂) h2⟩

theorem start_pc {K : State → State → Prop} {c : Prog isa} (hr : Pc D p k (Inv D p k (rows p k) 0 0) K c) :
    Pc D p k (fun σ s => Lay D (rb p k) (wb p k) σ ∧ s = σ) K
      (.seq (copy (.r8, 0) (.r4, 0) (k.len p)) (.seq (copy (sc oRS) (.r4, 0) 32) (.seq (.block (initFlag p k)) c))) := by
  have hc := start_chk p hp k (mem_kinds k)
  simp only [startChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩ := hc
  refine Pc.seq (J := fun σ s => Base D p k σ s ∧ bytesAt s.mem (pa s (.r8, 0)) (k.len p) = key p k σ)
    ⟨fun σ s ⟨L, e⟩ => ?_, lrel (fun _ _ h => by obtain ⟨L, rfl⟩ := h; exact Base.start L)
      (copy_lrel (n₁ := keyB p k) (n₂ := k.len p) (by simp) (by simp) (by decide) (by decide))⟩
    (Pc.seq (J := fun σ s => (Base D p k σ s ∧ bytesAt s.mem (pa s (.r8, 0)) (k.len p) = key p k σ) ∧
        bytesAt s.mem (pa s (sc oRS)) 32 = vRho (key p k σ))
      ⟨fun σ s ⟨h, he⟩ => ?_, lrel (fun _ _ h => h.1)
        (copy_lrel (n₁ := scrLen p) (n₂ := k.len p) (by simp) (by simp) (by decide) (by decide))⟩
      (Pc.seq ⟨fun σ s ⟨⟨h, he⟩, hs⟩ => ?_, lrel (fun _ _ h => h.1.1)
        (flag_tr (by decide) fun _ _ h => h.regs (.r8, keyB p k) (by simp))⟩ hr))
  · subst e
    refine WP.mono (copy_okB L c1) fun t ⟨hP', hcs, hb⟩ => ⟨(Base.start L).step hP' hcs c2, ?_⟩
    rw [hP'.pa (p := (.r8, 0)) (show Reg.r8 ∈ bases by decide), hb]
  · refine WP.mono (copy_okB h.lay c3) fun t ⟨hP', hcs, hb⟩ =>
      ⟨⟨h.step hP' hcs c4, (h.lay.keepBytes hP' c5).trans he⟩, ?_⟩
    rw [hP'.pa (p := sc oRS) (show Reg.r7 ∈ bases by decide), hb, h.slice (by omega_using [c10]), List.drop_zero]; rfl
  · refine WP.mono (initFlag_ok h.lay c9) fun t ⟨hP', hcs, h1, h0⟩ =>
      ⟨h.step hP' hcs c6, (h.lay.keepBytes hP' c8).trans hs, (h.lay.keepBytes hP' c7).trans he, ?_, ?_,
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
    · rw [hP'.pa (p := (.r8, k.len p)) (show Reg.r8 ∈ bases by decide), h1]
      exact (ite_eq_left (allF_zero p _)).symm
    · rw [hP'.pa (p := (.r8, k.len p + 4)) (show Reg.r8 ∈ bases by decide), h0]

/-! ### The polynomial of a row -/

/-- With `f` in row `t`. -/
def RT (D : Nat) (p : Params) (k : KeyKind) (f : List Byte → Poly) (e t : Nat) (σ s : State) : Prop :=
  Inv D p k (rowAt p k t).2 e t σ s ∧ PolyIs s.mem (pa s (rowAt p k t)) (f (key p k σ))

/-- Where the polynomial of the key for row `r` is in the key, and its length. -/
def srcP (p : Params) : KeyKind → Nat → Ptr × Nat
  | .verifying, r => ((.r4, 32 + 320 * r), 320)
  | .signing, r => ((.r4, skT0 p r), 416)

omit hp in
theorem unpack_chk : ∀ p ∈ params, ∀ k ∈ kinds, ∀ r < 8, r < p.k →
    (rwChk (rb p k ++ wb p k) (wb p k) (srcP p k r).1 (srcP p k r).2 (rowAt p k r) 1024 &&
      iChk p k (rowAt p k r).2 [(rowAt p k r, 1024)] && decide ((srcP p k r).1.2 + (srcP p k r).2 ≤ k.len p) &&
      decide (skT0 p r = t0Off p r) && ipChkW (rb p k ++ wb p k) (wb p k) (rowAt p k r) (sc oPS) &&
      iChk p k (rowAt p k r).2 [(rowAt p k r, 1024), (sc oPS, 1024)]) = true := by
  decide +kernel

omit hp in
theorem kl_all : ∀ p ∈ params, 0 < p.ℓ ∧ p.ℓ < 8 ∧ p.k * p.ℓ ≤ 56 ∧ p.k ≤ 8 := by decide

include hP in
theorem unpack_pc {e r : Nat} (hr : r < p.k) :
    Pc D p k (Inv D p k (rowAt p k r).2 e r) (RT D p k (keyPoly0 p k · r) e r) (unpack P p k r) := by
  have hkl := kl_all p hp
  have hc := unpack_chk p hp k (mem_kinds k) r (by omega_using [hr, hkl]) hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, _⟩, _⟩, _⟩ := hc
  cases k
  · refine ⟨fun σ s h => ?_, lrel (fun _ _ h => h.base) (t1At_tr hP.unpackT1 c1)⟩
    refine WP.mono (t1At_ok hP.unpackT1 h.base.lay c1) fun t ⟨hP', hcs, hq⟩ => ⟨h.step hP' hcs c2, ?_⟩
    rw [hP'.pa (p := rowAt p .verifying r) (show Reg.r8 ∈ bases by decide)]
    have e : bytesAt s.mem (pa s (.r4, 32 + 320 * r)) 320 = ((key p .verifying σ).drop (32 + 320 * r)).take 320 :=
      h.base.slice c3
    rw [e] at hq
    exact hq
  · refine ⟨fun σ s h => ?_, lrel (fun _ _ h => h.base) (bupAt_tr hP.toPrimsOk (by decide) (by decide) c1)⟩
    refine WP.mono (bupAt_ok hP.toPrimsOk h.base.lay (by decide) (by decide) c1) fun t ⟨hP', hcs, hq⟩ =>
      ⟨h.step hP' hcs c2, ?_⟩
    rw [hP'.pa (p := rowAt p .signing r) (show Reg.r8 ∈ bases by decide)]
    have e : bytesAt s.mem (pa s (.r4, skT0 p r)) 416 = ((key p .signing σ).drop (skT0 p r)).take 416 :=
      h.base.slice c3
    rw [e] at hq
    show PolyIs _ _ (toRq (bitUnpack ((List.drop (t0Off p r) _).take 416) 4095 4096))
    exact hq

include hP in
theorem ntt_pc {e r : Nat} (hr : r < p.k) : Pc D p k (RT D p k (keyPoly0 p k · r) e r)
    (Inv D p k ((rowAt p k r).2 + 1024) e (r + 1)) (Impl.MlDsa.Arm.Sign.nttAt P (rowAt p k r)) := by
  have hkl := kl_all p hp
  have hc := unpack_chk p hp k (mem_kinds k) r (by omega_using [hr, hkl]) hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨_, c5⟩, c6⟩ := hc
  refine ⟨fun σ s ⟨h, hf⟩ => ?_, RelCT.mono (ipAtW_tr (t := ntt) hP.ntt c5)
    (fun _ _ ⟨_, _, r, _, i₁, i₂⟩ => ⟨i₁.1.base.two r i₂.1.base, i₁.2.1, i₂.2.1⟩) fun _ _ h => h⟩
  refine WP.mono (ipAtW_ok (t := ntt) hP.ntt h.base.lay c5 hf.1) fun t ⟨hP', hcs, hq⟩ => ?_
  have h' := (h.step hP' hcs c6).more (N' := (rowAt p k r).2 + 1024) (Nat.le_add_right _ _)
  refine { h' with polys := fun r' hr' => ?_ }
  rcases (by omega_using [hr'] : r' < r ∨ r' = r) with hlt | rfl
  · exact h'.polys r' hlt
  · refine ⟨Nat.le_refl _, ?_⟩
    rw [hf.2, keyPoly_eq] at hq
    rw [hP'.pa (p := rowAt p k r') (show Reg.r8 ∈ bases by decide)]
    exact hq

/-! ### An entry of `Â` -/

/-- The bytes written of the seed. -/
abbrev w1 : List (Ptr × Nat) := [(sc (oRS + 32), 1)]
abbrev w2 : List (Ptr × Nat) := [(sc (oRS + 33), 1)]
/-- What the sampler writes. -/
abbrev w3 (p : Params) (k : KeyKind) (e : Nat) : List (Ptr × Nat) := [(entAt p k e, 1024), (sc oPS, 2048)]
/-- What `andFlag` writes. -/
abbrev w4 (p : Params) (k : KeyKind) : List (Ptr × Nat) := [((.r8, k.len p), 4)]

omit hp in
theorem sample_chk : ∀ p ∈ params, ∀ k ∈ kinds, ∀ e < 56, e < p.k * p.ℓ →
    (iChk p k (entAt p k e).2 w1 && iChk p k (entAt p k e).2 w2 && iChk p k (entAt p k e).2 (w3 p k e) &&
      rejChk (rb p k ++ wb p k) (wb p k) (entAt p k e)) = true := by
  decide +kernel

/-- What `andFlag` and the bytes of the seeds need of the layout. -/
def flagChk (p : Params) (k : KeyKind) : Bool :=
  bChk p k (w4 p k) && keepB (rb p k ++ wb p k) (w4 p k) (sc oRS) 32 &&
    keepB (rb p k ++ wb p k) (w4 p k) (.r8, 0) (k.len p) && keepB (rb p k ++ wb p k) (w4 p k) (.r8, k.len p + 4) 4 &&
    keepB (rb p k ++ wb p k) (w4 p k) (.r8, rows p k) (keyB p k - rows p k) && inB (wb p k) (.r8, k.len p) 8 &&
    inB (wb p k) (sc (oRS + 32)) 1 && inB (wb p k) (sc (oRS + 33)) 1 &&
    keepB (rb p k ++ wb p k) w2 (sc (oRS + 32)) 1

omit hp in
theorem flag_chk : ∀ p ∈ params, ∀ k ∈ kinds, flagChk p k = true := by decide +kernel

omit hp in
theorem ent_le : ∀ p ∈ params, ∀ k ∈ kinds, ∀ e < 56, e < p.k * p.ℓ → (entAt p k e).2 + 1024 ≤ keyB p k := by
  decide +kernel

omit hp in
theorem rowAt_ge (p : Params) (k : KeyKind) (r : Nat) : rows p k ≤ (rowAt p k r).2 := by
  dsimp only [rowAt]; exact Nat.le_add_right (rows p k) (1024 * ((p.ℓ + 1) * r))

omit hp in
theorem entAt_ge (p : Params) (k : KeyKind) (e : Nat) : rows p k ≤ (entAt p k e).2 := by
  dsimp only [entAt]; exact Nat.le_add_right (rows p k) (1024 * ((p.ℓ + 1) * (e / p.ℓ) + (e % p.ℓ + 1)))

omit hp in
theorem byte_one (x : Nat) : integerToBytes x 1 = [BitVec.ofNat 8 x] := by
  simp [integerToBytes]

omit hp in
theorem bytes1_write (m : Mem) (a : Addr) (v : Byte) : bytesAt (m.writeW a v) a 1 = [v] := by
  simp only [bytesAt, List.range_one, List.map_cons, List.map_nil, BitVec.add_zero,
    VG.Proof.MlKem.writeW8_apply, ite_true]

omit hp in
theorem seed34 {m : Mem} {a : Addr} {key : List Byte} (hρ : bytesAt m a 32 = vRho key) {j i : Nat}
    (hj : bytesAt m (a + BitVec.ofNat 64 32) 1 = [BitVec.ofNat 8 j])
    (hi : bytesAt m (a + BitVec.ofNat 64 33) 1 = [BitVec.ofNat 8 i]) :
    bytesAt m a 34 = aSeed key i j := by
  rw [VG.Proof.MlKem.bytesAt_add m a 33 1, VG.Proof.MlKem.bytesAt_add m a 32 1, hρ, hj, hi, aSeed, byte_one, byte_one]

/-- With the seed of entry `e`. -/
def SE (D : Nat) (p : Params) (k : KeyKind) (e t : Nat) (σ s : State) : Prop :=
  Inv D p k (entAt p k e).2 e t σ s ∧ bytesAt s.mem (pa s (sc oRS)) 34 = eSeed p (key p k σ) e

theorem seed_pc {e t : Nat} (he : e < p.k * p.ℓ) : Pc D p k (Inv D p k (entAt p k e).2 e t) (SE D p k e t)
    (.block (setB (sc (oRS + 32)) (e % p.ℓ) ++ setB (sc (oRS + 33)) (e / p.ℓ))) := by
  have hkl := kl_all p hp
  have hc := sample_chk p hp k (mem_kinds k) e (by omega_using [he, hkl]) he
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨c1, c2⟩, _⟩, _⟩ := hc
  have hf := flag_chk p hp k (mem_kinds k)
  simp only [flagChk, Bool.and_eq_true] at hf
  obtain ⟨⟨⟨_, i1⟩, i2⟩, k12⟩ := hf
  have hj : e % p.ℓ < 256 := by have := Nat.mod_lt e hkl.1; omega_using [this, hkl]
  have hi : e / p.ℓ < 256 := by
    have : e / p.ℓ < p.k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
    omega_using [this, hkl]
  refine ⟨fun σ s h => ?_, lrel (fun _ _ h => h.base) (block_tr (rs := [.r7]) rfl fun x y h r hr => ?_)⟩
  · rw [WP.block_append_iff]
    refine WP.mono (setB_okB h.base.lay hj (by decide) (by decide) i1) fun s₁ ⟨hP₁, hcs₁, hm₁⟩ => ?_
    have h₁ := h.step hP₁ hcs₁ c1
    refine WP.mono (setB_okB h₁.base.lay hi (by decide) (by decide) i2) fun s₂ ⟨hP₂, hcs₂, hm₂⟩ => ?_
    have h₂ := h₁.step hP₂ hcs₂ c2
    refine ⟨h₂, seed34 h₂.seed ?_ ?_⟩
    · rw [pa_sc_add, h₁.base.lay.keepBytes hP₂ k12, hm₁, hP₁.pa (by decide)]; exact bytes1_write _ _ _
    · rw [pa_sc_add, hm₂, hP₂.pa (by decide)]; exact bytes1_write _ _ _
  · simp only [List.mem_singleton] at hr; subst hr
    exact h.regs (.r7, scrLen p) (by simp)

/-- After the sampler of entry `e`. -/
def JE (D : Nat) (p : Params) (k : KeyKind) (e t : Nat) (σ s : State) : Prop :=
  Inv D p k (entAt p k e).2 e t σ s ∧ s.gpr .r0 = bit (Full (eSeed p (key p k σ) e)) ∧
    (Full (eSeed p (key p k σ) e) → PolyIs s.mem (pa s (entAt p k e)) (ent (eSeed p (key p k σ) e)))

omit hp in
theorem eSeed_congr {key key' : List Byte} (h : vRho key = vRho key') (e : Nat) : eSeed p key e = eSeed p key' e := by
  rw [eSeed, eSeed, aSeed, aSeed, h]

include hP in
theorem call_pc {e t : Nat} (he : e < p.k * p.ℓ) : Pc D p k (SE D p k e t) (JE D p k e t)
    (callR "vg_mldsa_rej_ntt_poly" P.rejNTT [.ptr (sc oRS), .ptr (entAt p k e), .ptr (sc oPS)]) := by
  have hkl := kl_all p hp
  have hc := sample_chk p hp k (mem_kinds k) e (by omega_using [he, hkl]) he
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨_, c3⟩, c4⟩ := hc
  refine ⟨fun σ s ⟨h, hs⟩ => ?_, RelCT.mono (rejCall_tr hP.toPrimsOk c4)
    (fun _ _ ⟨_, _, r, q, i₁, i₂⟩ => ⟨i₁.1.base.two r i₂.1.base, by rw [i₁.2, i₂.2, eSeed_congr q]⟩)
    fun _ _ _ => trivial⟩
  refine WP.mono (WP.conj (rejCall_ok hP.toPrimsOk h.base.lay c4) (rejRes_ok hP h.base.lay c4))
    fun s' ⟨⟨hP', hcs, hred, hout, _⟩, hx⟩ => ?_
  rw [hs] at hx hout
  refine ⟨h.step hP' hcs c3, hx, fun hf => ?_⟩
  rw [hx, ite_eq_left hf] at hred hout
  rw [hP'.pa (p := entAt p k e) (show Reg.r8 ∈ bases by decide)]
  rcases hout with ⟨_, b, hb⟩ | ⟨h0, _⟩
  · exact ⟨hred rfl, hf.eq hb⟩
  · exact absurd h0 (by decide)

theorem and_pc {e t : Nat} (he : e < p.k * p.ℓ) :
    Pc D p k (JE D p k e t) (Inv D p k ((entAt p k e).2 + 1024) (e + 1) t) (.block (andFlag p k)) := by
  have hkl := kl_all p hp
  have hle := ent_le p hp k (mem_kinds k) e (by omega_using [he, hkl]) he
  have hf := flag_chk p hp k (mem_kinds k)
  simp only [flagChk, Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, _⟩, _⟩, _⟩ := hf
  refine ⟨fun σ s ⟨h, h0, hv⟩ => ?_, lrel (fun _ _ h => h.1.base)
    (flag_tr (by decide) fun _ _ h => h.regs (.r8, keyB p k) (by simp))⟩
  have L := h.base.lay
  refine WP.mono (andFlag_ok L c6) fun s' ⟨hP', hcs, hx⟩ => ?_
  have sub : ∀ {o : Nat}, o + 1024 ≤ (entAt p k e).2 + 1024 → rows p k ≤ o →
      keepB (rb p k ++ wb p k) (w4 p k) (.r8, o) 1024 = true := fun h1 h2 =>
    keepB_sub c5 h2 (by omega_using [h1, h2, hle])
  refine ⟨h.base.step hP' hcs c1, (L.keepBytes hP' c2).trans h.seed, (L.keepBytes hP' c3).trans h.enc, ?_,
    (L.keepW hP' c4).trans h.hi, fun r hr => ?_, fun e' he' => ?_⟩
  · rw [hP'.pa (p := (.r8, k.len p)) (show Reg.r8 ∈ bases by decide), hx, bit_and h.lo h0]
    exact ite_congr (propext allF_succ) (fun _ => rfl) fun _ => rfl
  · obtain ⟨a, b⟩ := h.polys r hr
    have a' := Nat.le_trans a (Nat.le_add_right (entAt p k e).2 1024)
    exact ⟨a', L.keepPoly hP' (sub a' (rowAt_ge p k r)) b⟩
  · rcases (by omega_using [he'] : e' < e ∨ e' = e) with hlt | rfl
    · obtain ⟨a, b⟩ := h.mats e' hlt
      have a' := Nat.le_trans a (Nat.le_add_right (entAt p k e).2 1024)
      exact ⟨a', fun ha => L.keepPoly hP' (sub a' (entAt_ge p k e'))
        (b (allF_succ.mpr ha).1)⟩
    · exact ⟨Nat.le_refl _, fun ha => L.keepPoly hP' (sub (Nat.le_refl _) (entAt_ge p k e')) (hv (allF_succ.mpr ha).2)⟩

include hP in
theorem sample_pc {e t : Nat} (he : e < p.k * p.ℓ) :
    Pc D p k (Inv D p k (entAt p k e).2 e t) (Inv D p k ((entAt p k e).2 + 1024) (e + 1) t) (sample P p k e) :=
  (seed_pc hp he).seq ((call_pc hP hp he).seq (and_pc hp he))

/-! ### The rows -/

include hP in
theorem row_pc {r : Nat} (hr : r < p.k) : Pc D p k (Inv D p k (rowAt p k r).2 (p.ℓ * r) r)
    (Inv D p k (rowAt p k (r + 1)).2 (p.ℓ * (r + 1)) (r + 1)) (row P p k r) := by
  -- Where the entry at `c` of the row is.
  have off : ∀ c, (rowAt p k r).2 + 1024 * (c + 1) = rows p k + 1024 * ((p.ℓ + 1) * r + (c + 1)) := fun c => by
    show rows p k + 1024 * ((p.ℓ + 1) * r) + 1024 * (c + 1) = _
    rw [Nat.mul_add 1024 _ (c + 1), Nat.add_assoc]
  have ent : ∀ c < p.ℓ, (entAt p k (p.ℓ * r + c)).2 = (rowAt p k r).2 + 1024 * (c + 1) := fun c hc => by
    rw [off]; show rows p k + 1024 * ((p.ℓ + 1) * ((p.ℓ * r + c) / p.ℓ) + ((p.ℓ * r + c) % p.ℓ + 1)) = _
    rw [(entry_eq hc).1, (entry_eq hc).2]
  refine (unpack_pc hP hp hr).seq ((ntt_pc hP hp hr).seq ?_)
  have := Pc.seqR (D := D) (p := p) (k := k) (f := sample P p k)
    (I := fun e => Inv D p k ((rowAt p k r).2 + 1024 * (e - p.ℓ * r + 1)) e (r + 1)) p.ℓ (p.ℓ * r) fun e h1 h2 => by
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h1
      have hc : c < p.ℓ := by omega_using [h2]
      have h := sample_pc hP hp (D := D) (k := k) (t := r + 1) (entry_lt hr hc)
      rw [ent c hc] at h
      rw [Nat.add_sub_cancel_left, Nat.add_assoc (p.ℓ * r) c 1, Nat.add_sub_cancel_left]
      rwa [Nat.add_assoc (rowAt p k r).2, ← Nat.mul_succ] at h
  rw [Nat.sub_self, Nat.add_sub_cancel_left, ← Nat.mul_succ] at this
  refine this.mono (fun _ _ h => h) fun _ _ h => ?_
  rw [off] at h
  exact h

omit hp in
theorem Inv.prepared {σ s : State} (h : Inv D p k (rowAt p k p.k).2 (p.ℓ * p.k) p.k σ s) :
    Prepared p k (key p k σ) s.mem (pa s (.r8, 0)) := by
  have e8 : ∀ o, pa s (.r8, o) = pa s (.r8, 0) + BitVec.ofNat 64 o := fun o => by simp only [pa, BitVec.add_zero]
  have hlo := h.lo
  rw [Nat.mul_comm] at hlo
  refine Prepared.of h.enc ?_ (fun r hr => ?_) fun ha r hr c hc => ?_
  · have hv := VG.Proof.Rc2.Word32.readW64_lo s.mem (pa s (.r8, k.len p))
    have hw := VG.Proof.Rc2.Word32.readW64_hi s.mem (pa s (.r8, k.len p))
    rw [← pa_add s .r8 (k.len p) 4, h.hi] at hw
    rw [hlo] at hv
    rw [matrixKeyFlag, ← e8, keyF]
    generalize s.mem.readW (pa s (.r8, k.len p)) 64 = v at hv hw
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat hv
    have h2 := congrArg BitVec.toNat hw
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero] at h1
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at h2
    have := v.isLt
    change v.toNat / 2 ^ 32 % 2 ^ 32 = 0 at h2
    by_cases ha : AllF p (key p k σ) (p.k * p.ℓ)
    · rw [bit, ite_eq_left ha] at h1; rw [ite_eq_left ha]
      change v.toNat % 2 ^ 32 = 1 at h1
      change v.toNat = 1; omega_using [h1, h2, this]
    · rw [bit, ite_eq_right ha] at h1; rw [ite_eq_right ha]
      change v.toNat % 2 ^ 32 = 0 at h1
      change v.toNat = 0; omega_using [h1, h2, this]
  · rw [← e8]; exact (h.polys r hr).2
  · have he : p.ℓ * r + c < p.ℓ * p.k := by rw [Nat.mul_comm p.ℓ p.k]; exact entry_lt hr hc
    have := (h.mats _ he).2 (by rw [Nat.mul_comm]; exact ha)
    rw [eSeed, (entry_eq hc).1, (entry_eq hc).2] at this
    rw [← e8]
    have e : entAt p k (p.ℓ * r + c) = (.r8, matrixKeyRows (k.len p) + 1024 * ((p.ℓ + 1) * r + (c + 1))) := by
      show ((.r8, matrixKeyRows (k.len p) + 1024 * ((p.ℓ + 1) * ((p.ℓ * r + c) / p.ℓ) + ((p.ℓ * r + c) % p.ℓ + 1))) : Ptr) = _
      rw [(entry_eq hc).1, (entry_eq hc).2]
    rwa [e] at this

include hP in
/-- The body. -/
theorem body_pc : Pc D p k (fun σ s => Lay D (rb p k) (wb p k) σ ∧ s = σ)
    (fun σ s => Base D p k σ s ∧ Prepared p k (key p k σ) s.mem (pa s (.r8, 0))) (body P p k) := by
  have h := Pc.seqR (D := D) (p := p) (k := k) (f := row P p k) (I := fun r => Inv D p k (rowAt p k r).2 (p.ℓ * r) r) p.k 0
    fun r _ hr => row_pc hP hp (by omega_using [hr])
  rw [Nat.zero_add] at h
  exact start_pc hp (h.mono (fun _ _ h => h) fun _ _ h => ⟨h.base, h.prepared⟩)

end

end VG.Proof.MlDsa.Arm.PreparedKey

end

end

/-!
# ML-DSA on ARMv7, preparing keys: the entry

The precondition of the contracts, spelled out (`EntryPre`); the frame
saving `r4`, `r7`, `r8` and `lr`, and the moves of the arguments, after which
the buffers are a layout (`entry_lay`); and the loads and the pop that
restore the registers saved, so that a body that prepares the key prepares
it in `prepared` and keeps the registers the ABI preserves (`entry_correct`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.PreparedKey

open VG VG.Arm VG.Spec.MlDsa
open VG.Impl.MlDsa (KeyKind)
open VG.Impl.MlDsa.Arm.PreparedKey
open VG.Impl.MlDsa.Arm.Sign (Prims Ptr)
open VG.Proof.MlDsa.Verify (vRho)
open VG.Proof.MlDsa.Prepare
open VG.Proof.MlDsa.Arm.Sign
open VG.Spec.Sha3 (bytesAt)

/-- The stack of the calls of the body. -/
abbrev callStack : Nat := 28

/-- The stack of the preparations: their frame (16 bytes) and that of the calls. -/
abbrev prepStack : Nat := 44

/-- The precondition of `publicContract` and `secretContract`. -/
structure EntryPre (p : Params) (k : KeyKind) (s : State) : Prop where
  stk : prepStack ≤ s.sp.toNat
  rd : s.rd = [⟨State.addr (s.gpr .r0), k.len p⟩]
  wr : s.wr = [⟨State.addr (s.gpr .r1), keyB p k⟩, ⟨State.addr (s.gpr .r2), scrLen p⟩]
  io : Region.Disjoint ⟨State.addr (s.gpr .r0), k.len p⟩ ⟨State.addr (s.gpr .r1), keyB p k⟩
  it : Region.Disjoint ⟨State.addr (s.gpr .r0), k.len p⟩ ⟨State.addr (s.gpr .r2), scrLen p⟩
  ot : Region.Disjoint ⟨State.addr (s.gpr .r1), keyB p k⟩ ⟨State.addr (s.gpr .r2), scrLen p⟩
  si : (Argon2.Arm.stkR s.sp prepStack).Disjoint ⟨State.addr (s.gpr .r0), k.len p⟩
  so : (Argon2.Arm.stkR s.sp prepStack).Disjoint ⟨State.addr (s.gpr .r1), keyB p k⟩
  st : (Argon2.Arm.stkR s.sp prepStack).Disjoint ⟨State.addr (s.gpr .r2), scrLen p⟩
  ni : (s.gpr .r0).toNat + k.len p ≤ 2 ^ 32
  no : (s.gpr .r1).toNat + (keyB p k) ≤ 2 ^ 32
  nt : (s.gpr .r2).toNat + scrLen p ≤ 2 ^ 32

theorem public_pre {p : Params} {s : State} (h : (publicContract p Arm.abi prepStack).pre s) :
    EntryPre p .verifying s := by
  sig_pre [publicContract, preparePublicKeyMatrixSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val] at h
  simp only [Nat.mul_comm prepareScratchWords 8] at h
  obtain ⟨h0, -, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem secret_pre {p : Params} {s : State} (h : (secretContract p Arm.abi prepStack).pre s) :
    EntryPre p .signing s := by
  sig_pre [secretContract, prepareSecretKeyMatrixSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val] at h
  simp only [Nat.mul_comm prepareScratchWords 8] at h
  obtain ⟨h0, -, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem sizes : ∀ p ∈ params, ∀ k ∈ kinds, k.len p < 2 ^ 32 ∧ keyB p k < 2 ^ 32 ∧ scrLen p < 2 ^ 32 ∧ k.len p ≤ keyB p k := by
  decide +kernel

/-! ## The moves of the arguments -/

/-- The registers saved. -/
abbrev saved : List Reg := [.r4, .r7, .r8, .lr]

theorem movs_ok (s : State) :
    WP isa (.block [.mov .r4 (.reg .r0), .mov .r8 (.reg .r1), .mov .r7 (.reg .r2)]) s fun u =>
      u.gpr .r4 = s.gpr .r0 ∧ u.gpr .r8 = s.gpr .r1 ∧ u.gpr .r7 = s.gpr .r2 ∧
      (∀ r, r ≠ .r4 → r ≠ .r8 → r ≠ .r7 → u.gpr r = s.gpr r) ∧ u.mem = s.mem ∧ u.rd = s.rd ∧ u.wr = s.wr ∧
      u.sp = s.sp := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, isa, exec, Op2.eval,
    Option.map_some, Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg, RegUpd.mem_setReg, RegUpd.rd_setReg,
    RegUpd.wr_setReg, RegUpd.sp_setReg, ↓reduceIte, reduceCtorEq, and_self]
  exact ⟨trivial, trivial, trivial, fun r h4 h8 h7 => by simp only [h4, h8, h7, ite_false], trivial⟩

section
variable {p : Params} {k : KeyKind} {σ : State} (h : EntryPre p k σ)
include h

theorem h16 : 16 ≤ σ.sp.toNat := by have := h.stk; simp only [prepStack] at this; omega_using [this]

/-- The frame, below `σ`'s stack pointer. -/
theorem frame_sub : Region.Sub (Argon2.Arm.stkR σ.sp 16) (Argon2.Arm.stkR σ.sp prepStack) :=
  Argon2.Arm.stkR_sub (by decide) h.stk

/-- The buffers, in `σ`. -/
theorem buf_disj {u : State} (h4 : u.gpr .r4 = σ.gpr .r0) (h8 : u.gpr .r8 = σ.gpr .r1)
    (h7 : u.gpr .r7 = σ.gpr .r2) :
    ∀ b ∈ rb p k ++ wb p k,
      (Argon2.Arm.stkR σ.sp prepStack).Disjoint ⟨State.addr (u.gpr b.1), b.2⟩ := by
  intro b hb
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · rw [h4]; exact h.si
  · rw [h8]; exact h.so
  · rw [h7]; exact h.st

/-- After the push and the moves, the buffers are a layout. -/
theorem entry_lay (hp : p ∈ params) {u : State}
    (h4 : u.gpr .r4 = σ.gpr .r0) (h8 : u.gpr .r8 = σ.gpr .r1) (h7 : u.gpr .r7 = σ.gpr .r2)
    (hsp : u.sp = σ.sp - BitVec.ofNat 32 16) (hrd : u.rd = σ.rd)
    (hwr : u.wr = ⟨State.addr (σ.sp - BitVec.ofNat 32 16), 16⟩ :: σ.wr) :
    Lay callStack (rb p k) (wb p k) u := by
  obtain ⟨hb, ho, hs, -⟩ := sizes p hp k (mem_kinds k)
  have h16 := h16 h
  have hst : Region.Sub (belowA u.sp callStack) (Argon2.Arm.stkR σ.sp prepStack) := by
    rw [hsp]; exact Argon2.Arm.stkR_inner (by decide) h.stk
  have mem : ∀ R ∈ σ.rd ++ σ.wr, InRegions (u.rd ++ u.wr) R.base R.len := fun R hR =>
    ⟨R, by
      rw [hrd, hwr]
      rcases List.mem_append.mp hR with hR | hR
      · exact List.mem_append_left _ hR
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hR), Region.contains_self _ _⟩
  refine ⟨?_, ?_, fun b hb => ((buf_disj h h4 h8 h7) b hb).sub_left hst, ?_, ?_, ?_, ?_⟩
  · intro b hb'
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl | rfl
    exacts [hb, ho, hs]
  · intro b hb' b' hb'' hne _
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb' hb''
    rcases hb' with rfl | rfl | rfl <;> rcases hb'' with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hne
      | simp only [h4, h8, h7]
        first | exact h.io | exact h.it | exact h.ot | exact h.io.symm | exact h.it.symm | exact h.ot.symm
  · intro b hb'
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl | rfl <;> simp only [h4, h8, h7]
    exacts [h.ni, h.no, h.nt]
  · intro b hb'
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl | rfl <;> simp only [h4, h8, h7]
    · exact mem ⟨State.addr (σ.gpr .r0), k.len p⟩ (by rw [h.rd, h.wr]; simp)
    · exact mem ⟨State.addr (σ.gpr .r1), keyB p k⟩ (by rw [h.rd, h.wr]; simp)
    · exact mem ⟨State.addr (σ.gpr .r2), scrLen p⟩ (by rw [h.rd, h.wr]; simp)
  · intro b hb'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl <;> simp only [h8, h7] <;>
      exact ⟨_, by rw [hwr, h.wr]; simp, Region.contains_self _ _⟩
  · rw [hsp, FrameStack.sub_toNat' (by omega_using [h16])]
    have := h.stk; simp only [prepStack, callStack] at this ⊢; omega_using [this]

/-- The key, after the push. -/
theorem pushed_key (hp : p ∈ params) {u : State} (gm : u.mem = (pushed saved σ).mem) :
    bytesAt u.mem (State.addr (σ.gpr .r0)) (k.len p) = bytesAt σ.mem (State.addr (σ.gpr .r0)) (k.len p) := by
  have h16 := h16 h
  have hb := (sizes p hp k (mem_kinds k)).1
  rw [gm]
  exact VG.Proof.MlKem.bytesAt_frame (Argon2.Arm.pushed_stk (rs := saved) (s := σ)
    (by simp only [List.length_cons, List.length_nil]; omega_using [h16])) (fun R hR => by
      simp only [List.mem_singleton] at hR; subst hR; exact (h.si.sub_left (frame_sub h)).symm) (by omega_using [hb])

/-- The word `i` of the frame. -/
theorem word_sub {i : Nat} (hi : i < 4) :
    Region.Sub ⟨State.addr (σ.sp - BitVec.ofNat 32 16 + BitVec.ofNat 32 (4 * i)), 4⟩ (Argon2.Arm.stkR σ.sp 16) := by
  have h16 := h16 h
  have e : State.addr (σ.sp - BitVec.ofNat 32 16 + BitVec.ofNat 32 (4 * i)) =
      (State.addr σ.sp - BitVec.ofNat 64 16) + BitVec.ofNat 64 (4 * i) := by
    rw [addr_add (by rw [FrameStack.sub_toNat' h16]; have := σ.sp.isLt; omega_using [hi]), FrameStack.addr_sub' h16]
  rw [e]
  exact Offset.sub_base _ (by omega_using [hi])

end

/-! ## The loads of the registers saved -/

theorem ldrSp_ok (r : Reg) {off : Nat} (ho : off < 4096) (s : State)
    (hA : InRegions (s.rd ++ s.wr) (State.addr (s.sp + BitVec.ofNat 32 off)) 4) :
    WP isa (.block [.ldrSp r off]) s (· = s.setReg r (s.mem.readW (State.addr (s.sp + BitVec.ofNat 32 off)) 32)) := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, isa, exec, State.load32, hA, ho, ↓reduceIte,
    Option.map_some, Option.some.injEq, exists_eq_left']

/-- The address of word `i` of the frame. -/
theorem word_addr {sp : BitVec 32} (h16 : 16 ≤ sp.toNat) {i : Nat} (hi : i < 4) :
    State.addr (sp - BitVec.ofNat 32 16 + BitVec.ofNat 32 (4 * i)) =
      State.addr (sp - BitVec.ofNat 32 16) + BitVec.ofNat 64 (4 * i) :=
  addr_add (by rw [FrameStack.sub_toNat' h16]; have := sp.isLt; omega_using [hi])

/-! ## The entry -/

theorem entry_correct {p : Params} {k : KeyKind} {body : Prog isa} (hp : p ∈ params) {B : List Byte → Mem → Addr → Prop}
    (hbody : ∀ u, Lay callStack (rb p k) (wb p k) u → WP isa body u fun t =>
      Base callStack p k u t ∧ B (key p k u) t.mem (pa t (.r8, 0)))
    (hBl : ∀ l m m' a, bytesAt m' a (keyB p k) = bytesAt m a (keyB p k) → B l m a → B l m' a)
    {σ : State} (h : EntryPre p k σ) :
    WP isa (entry body) σ fun s' => abiPreserved σ s' ∧
      B (bytesAt σ.mem (State.addr (σ.gpr .r0)) (k.len p)) s'.mem (State.addr (σ.gpr .r1)) := by
  obtain ⟨hb, ho, hs, hbt⟩ := sizes p hp k (mem_kinds k)
  have h16 := h16 h
  unfold entry
  refine WP.frame (rs := saved) (r := .r4) (by decide) (by simp only [List.length_cons, List.length_nil]; omega_using [h16])
    (by decide) ?_
  refine WP.seq (WP.mono (movs_ok _) fun u ⟨g4, g8, g7, g, gm, grd, gwr, gsp⟩ => ?_)
  have u4 : u.gpr .r4 = σ.gpr .r0 := by rw [g4, pushed_gpr]
  have u8 : u.gpr .r8 = σ.gpr .r1 := by rw [g8, pushed_gpr]
  have u7 : u.gpr .r7 = σ.gpr .r2 := by rw [g7, pushed_gpr]
  have usp : u.sp = σ.sp - BitVec.ofNat 32 16 := by rw [gsp, pushed_sp]; rfl
  have urd : u.rd = σ.rd := by rw [grd, pushed_rd]
  have uwr : u.wr = ⟨State.addr (σ.sp - BitVec.ofNat 32 16), 16⟩ :: σ.wr := by rw [gwr, pushed_wr]; rfl
  have L := entry_lay h hp u4 u8 u7 usp urd uwr
  refine WP.seq (WP.mono (hbody u L) fun t ⟨⟨_, hP, hcs, _⟩, hB⟩ => ?_)
  have umem : u.mem = storeWords σ.mem (σ.sp - BitVec.ofNat 32 16) (saved.map σ.gpr) := gm
  -- The words of the frame are kept.
  have word : ∀ i (hi : i < 4), t.mem.readW (State.addr (σ.sp - BitVec.ofNat 32 16 + BitVec.ofNat 32 (4 * i))) 32 =
      (saved.map σ.gpr)[i]'(by simpa using hi) := by
    intro i hi
    rw [hP.frame.readW (Region.contains_self _ _) ?_ (by decide), umem]
    · exact Argon2.Arm.storeWords_readW _ _ _ (by rw [FrameStack.sub_toNat' h16]; have := σ.sp.isLt; simp; omega_using [])
        (by simpa using hi)
    · intro R hR
      have ws := word_sub h hi
      rcases List.mem_append.mp hR with hR | hR
      · obtain ⟨b, hb', hsub⟩ : ∃ b ∈ rb p k ++ wb p k, R = ⟨State.addr (u.gpr b.1), b.2⟩ := by
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hR
          rcases hR with rfl | rfl
          · exact ⟨(.r8, keyB p k), by simp, by simp only [toR, pa, BitVec.add_zero]⟩
          · exact ⟨(.r7, scrLen p), by simp, by simp only [toR, pa, BitVec.add_zero]⟩
        rw [hsub]
        exact ((buf_disj h u4 u8 u7) b hb').sub_left fun x hx => frame_sub h x (ws x hx)
      · rw [List.mem_singleton] at hR; subst hR
        rw [usp, word_addr h16 hi]
        show Region.Disjoint _ ⟨State.addr (σ.sp - BitVec.ofNat 32 16) - BitVec.ofNat 64 callStack, callStack⟩
        exact Offset.disjoint_below _ (by simp only [callStack]; omega_using [hi])
  have tsp : t.sp = σ.sp - BitVec.ofNat 32 16 := hP.sp.trans usp
  have twr : t.wr = ⟨State.addr (σ.sp - BitVec.ofNat 32 16), 16⟩ :: σ.wr := hP.wr.trans uwr
  have inF : ∀ (s : State) (i : Nat), i < 4 → s.sp = σ.sp - BitVec.ofNat 32 16 →
      s.wr = ⟨State.addr (σ.sp - BitVec.ofNat 32 16), 16⟩ :: σ.wr →
      InRegions (s.rd ++ s.wr) (State.addr (s.sp + BitVec.ofNat 32 (4 * i))) 4 := fun s i hi hs hw =>
    ⟨_, List.mem_append_right _ (by rw [hw]; exact List.mem_cons_self ..), by
      rw [hs, word_addr h16 hi]; exact Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩
  refine WP.seq (WP.mono (ldrSp_ok .r7 (off := 4 * 1) (by decide) t (inF t 1 (by decide) tsp twr)) fun t₁ e₁ => ?_)
  subst e₁
  refine WP.seq (WP.mono (ldrSp_ok .r8 (off := 4 * 2) (by decide) _ (inF _ 2 (by decide) tsp twr)) fun t₂ e₂ => ?_)
  subst e₂
  refine WP.mono (ldrSp_ok .lr (off := 4 * 3) (by decide) _ (inF _ 3 (by decide) tsp twr)) fun t₃ e₃ => ?_
  subst e₃
  intro mL uL hfl
  -- The prepared key is apart from the released frame.
  rw [FrameStack.addr_sub' (by simp only [List.length_cons, List.length_nil]; omega_using [h16])] at hfl
  have hdo : ∀ R ∈ [Argon2.Arm.stkR σ.sp (4 * saved.length)],
      Region.Disjoint ⟨State.addr (σ.gpr .r1), keyB p k⟩ R := fun R hR => by
    simp only [List.mem_singleton] at hR; subst hR
    have := (buf_disj h u4 u8 u7) (.r8, keyB p k) (by simp)
    rw [u8] at this
    exact (this.sub_left (frame_sub h)).symm
  have hLo : bytesAt mL (State.addr (σ.gpr .r1)) (keyB p k) =
      bytesAt t.mem (State.addr (σ.gpr .r1)) (keyB p k) :=
    VG.Proof.MlKem.bytesAt_frame hfl hdo (by omega_using [ho])
  dsimp only
  have w0 := word 0 (by decide)
  have w1 := word 1 (by decide)
  have w2 := word 2 (by decide)
  have w3 := word 3 (by decide)
  simp only [Nat.mul_zero, BitVec.add_zero, List.map_cons, List.map_nil, List.getElem_cons_zero,
    List.getElem_cons_succ] at w0 w1 w2 w3
  simp only [RegUpd.sp_setReg, RegUpd.mem_setReg, tsp]
  rw [w1, w2, w3]
  have e8 : t.gpr .r8 = σ.gpr .r1 := (hP.bs .r8 (by decide)).trans u8
  refine ⟨⟨fun r hr => ?_, ?_⟩, ?_⟩
  all_goals try simp only [popped, RegUpd.sp_setReg, RegUpd.mem_setReg]
  · simp only [RegUpd.gpr_setReg]
    by_cases e4 : r = .r4
    · subst e4; simp only [↓reduceIte]; rw [tsp, w0]
    by_cases e7 : r = .r7
    · subst e7; simp only [↓reduceIte, reduceCtorEq]
    by_cases e8' : r = .r8
    · subst e8'; simp only [↓reduceIte, reduceCtorEq]
    by_cases el : r = .lr
    · subst el; simp only [↓reduceIte, reduceCtorEq]
    simp only [e4, e7, e8', el, ite_false]
    rw [hcs r hr el, g r e4 e8' e7, pushed_gpr]
  · rw [tsp]; exact BitVec.sub_add_cancel _ _
  · simp only [key, pa, BitVec.add_zero, e8, u4, pushed_key h hp gm] at hB
    exact hBl _ _ _ _ hLo hB

end VG.Proof.MlDsa.Arm.PreparedKey

end

end

/-!
# ML-DSA on ARMv7, preparing keys: constant time

Two runs in the same layout whose keys have the same `ρ` leak the same: the
body by `body_pc`, and the frame, the moves and the loads of the registers
saved leak only the stack pointer (`entry_tr`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.PreparedKey

open VG VG.Arm VG.Spec.MlDsa
open VG.Impl.MlDsa (KeyKind)
open VG.Impl.MlDsa.Arm.PreparedKey
open VG.Proof.MlDsa.Verify (vRho)
open VG.Proof.MlDsa.Prepare
open VG.Proof.MlDsa.Arm.Sign
open VG.Spec.Sha3 (bytesAt)

/-! ## The entry -/

theorem ldrSp_tr {r : Reg} {off : Nat} {P : State → State → Prop} (hP : ∀ x y, P x y → x.sp = y.sp) :
    RelCT isa P (.block [.ldrSp r off]) fun x y => x.sp = y.sp := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  refine ⟨?_, show s₁'.sp = s₂'.sp by rw [(Exec.rdwr e₁).2.2, (Exec.rdwr e₂).2.2, hP _ _ hp]⟩
  rw [Exec.block_iff] at e₁ e₂
  rw [ldrSp_leak e₁, ldrSp_leak e₂, hP _ _ hp]

theorem movs_nomem :
    ∀ i ∈ ([.mov .r4 (.reg .r0), .mov .r8 (.reg .r1), .mov .r7 (.reg .r2)] : List Instr), ∀ s, isa.addrs i s = [] := by
  intro i hi s
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl <;> rfl

/-- The entry states of two runs: preconditions and public data. -/
abbrev Ent2 (p : Params) (k : KeyKind) (x y : State) : Prop :=
  EntryPre p k x ∧ EntryPre p k y ∧ x.sp = y.sp ∧ x.gpr .r0 = y.gpr .r0 ∧
    x.gpr .r1 = y.gpr .r1 ∧ x.gpr .r2 = y.gpr .r2 ∧
    vRho (bytesAt x.mem (State.addr (x.gpr .r0)) (k.len p)) = vRho (bytesAt y.mem (State.addr (y.gpr .r0)) (k.len p))

theorem entry_tr {body : Prog isa} {p : Params} {k : KeyKind} (hp : p ∈ params)
    (hbody : RelCT isa (fun x y => LRel callStack (rb p k) (wb p k) x y ∧ vRho (key p k x) = vRho (key p k y)) body
      fun x y => x.sp = y.sp) :
    RelCT isa (Ent2 p k) (entry body) fun _ _ => True := by
  unfold entry
  refine RelCT.frame (fun s₁ s₂ h => h.2.2.1) ?_
  refine RelCT.mono (P := fun a b => ∃ q : State × State, Ent2 p k q.1 q.2 ∧
      a = pushed saved q.1 ∧ b = pushed saved q.2) ?_
    (fun a b ⟨s₁, s₂, hp, pa, pb⟩ => ⟨(s₁, s₂), hp, Argon2.Arm.push_eq (by decide) pa,
      Argon2.Arm.push_eq (by decide) pb⟩) (fun _ _ h => h)
  refine RelCT.exists_ fun ⟨σ₁, σ₂⟩ => ?_
  let F (σ u : State) : Prop :=
    u.gpr .r4 = σ.gpr .r0 ∧ u.gpr .r8 = σ.gpr .r1 ∧ u.gpr .r7 = σ.gpr .r2 ∧ u.sp = σ.sp - BitVec.ofNat 32 16 ∧
      u.rd = σ.rd ∧ u.wr = ⟨State.addr (σ.sp - BitVec.ofNat 32 16), 16⟩ :: σ.wr ∧ u.mem = (pushed saved σ).mem
  have mv : ∀ σ : State, WP isa (.block [.mov .r4 (.reg .r0), .mov .r8 (.reg .r1), .mov .r7 (.reg .r2)])
      (pushed saved σ) (F σ) := fun σ =>
    WP.mono (movs_ok _) fun u ⟨g4, g8, g7, _, gm, grd, gwr, gsp⟩ =>
      ⟨by rw [g4, pushed_gpr], by rw [g8, pushed_gpr], by rw [g7, pushed_gpr], by rw [gsp, pushed_sp]; rfl,
        by rw [grd, pushed_rd], by rw [gwr, pushed_wr]; rfl, gm⟩
  refine RelCT.seq (RelCT.wp (F₁ := fun u => Ent2 p k σ₁ σ₂ ∧ F σ₁ u) (F₂ := F σ₂)
    (block_nomem_tr movs_nomem) fun a b ⟨h, ha, hb⟩ => ⟨ha ▸ WP.mono (mv σ₁) fun _ e => ⟨h, e⟩, hb ▸ mv σ₂⟩) ?_
  refine RelCT.seq (RelCT.mono hbody (fun x y ⟨_, ⟨h, f₁⟩, f₂⟩ => ?_) fun _ _ h => h) ?_
  · obtain ⟨h₁, h₂, psp, p0, p1, p2, pk⟩ := h
    obtain ⟨x4, x8, x7, xsp, xrd, xwr, xm⟩ := f₁
    obtain ⟨y4, y8, y7, ysp, yrd, ywr, ym⟩ := f₂
    refine ⟨⟨entry_lay h₁ hp x4 x8 x7 xsp xrd xwr, entry_lay h₂ hp y4 y8 y7 ysp yrd ywr, fun b hb' => ?_,
      by rw [xsp, ysp, psp]⟩, by simp only [key, pa, BitVec.add_zero, x4, y4, pushed_key h₁ hp xm, pushed_key h₂ hp ym]; exact pk⟩
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl | rfl
    · rw [x4, y4, p0]
    · rw [x8, y8, p1]
    · rw [x7, y7, p2]
  · exact RelCT.seq (ldrSp_tr fun x y h => h) (RelCT.seq (ldrSp_tr fun x y h => h)
      (RelCT.mono (ldrSp_tr fun x y h => h) (fun _ _ h => h) fun _ _ _ => trivial))

end VG.Proof.MlDsa.Arm.PreparedKey

end

end

/-!
# ML-DSA on ARMv7, preparing keys: verified

`vg_mldsa*_prepare_verifying_key_matrix` and `vg_mldsa*_prepare_signing_key_matrix`,
with the ARM implementations of the primitives, are verified against
`publicContract` and `secretContract` (`Proof/MlDsa/Prepare.lean`) with 44 bytes
of stack.
-/

@[expose] public section

namespace VG.Proof.MlDsa.Arm.PreparedKey

open VG VG.Arm VG.Spec.MlDsa
open VG.Impl.MlDsa (KeyKind)
open VG.Impl.MlDsa.Arm.PreparedKey
open VG.Proof.MlDsa.Verify (vRho)
open VG.Proof.MlDsa.Prepare
open VG.Proof.MlDsa.Arm.Sign
open VG.Spec.Sha3 (bytesAt)

/-- The primitives satisfy what the proof of the preparations needs of them. -/
def prepOk : PrepOk prims callStack where
  toPrimsOk := prims_ok
  unpackT1 := ⟨0, by decide, Pack.unpackT1_verified, by decide +kernel⟩
  rejVal := fun _ _ _ h e => rn_ret h e

/-- A state satisfying the precondition of the preparations, with 48 bytes of stack, the frame size
of the model after their 44. -/
def prepSat (p : Params) (k : KeyKind) : State where
  gpr r := match r with
    | .r0 => 0x1000 | .r1 => 0x200000 | .r2 => 0x10000 | _ => 0
  sp := 0x80000
  n := false
  z := false
  c := false
  v := false
  mem _ := 0
  rd := [⟨0x1000, k.len p⟩]
  wr := [⟨0x200000, keyB p k⟩, ⟨0x10000, scrLen p⟩]

theorem public_sat {p : Params} (hp : p ∈ params) :
    (publicContract p Arm.abi 48).pre (prepSat p .verifying) := by
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
  sig_sat_check [publicContract, preparePublicKeyMatrixSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, prepSat]

theorem secret_sat {p : Params} (hp : p ∈ params) :
    (secretContract p Arm.abi 48).pre (prepSat p .signing) := by
  simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
  sig_sat_check [secretContract, prepareSecretKeyMatrixSig, Arm.abi, Arm.argRegs, Arm.reduceClassify,
    Arm.Loc.val, prepSat]

theorem prepare_correct {p : Params} (hp : p ∈ params) {k : KeyKind} {σ : State} (h : EntryPre p k σ) :
    WP isa (prepare prims p k) σ fun s' => abiPreserved σ s' ∧
      Prepared p k (bytesAt σ.mem (State.addr (σ.gpr .r0)) (k.len p)) s'.mem (State.addr (σ.gpr .r1)) :=
  entry_correct hp (B := Prepared p k) (fun u L => (body_pc prepOk hp).ok u u ⟨L, rfl⟩)
    (fun _ _ _ _ hb h => h.congr (MatrixKey.bytes_ptwise hb)) h

theorem prepare_tr {p : Params} (hp : p ∈ params) (k : KeyKind) :
    RelCT isa (Ent2 p k) (prepare prims p k) fun _ _ => True :=
  entry_tr hp (RelCT.mono (body_pc prepOk hp).rel
    (fun x y ⟨h, e⟩ => ⟨x, y, h, e, ⟨h.lx, rfl⟩, h.ly, rfl⟩)
    fun _ _ ⟨_, _, h, _, i₁, i₂⟩ => (i₁.1.two h i₂.1).sp)

theorem public_verified {p : Params} (hp : p ∈ params) :
    Verified Arm.target (prepare prims p .verifying) (publicContract p Arm.abi prepStack) := by
  refine ⟨fun σ hσ => ?_, ?_, Arm.Scrub.sat_stack_le (by decide) ⟨_, public_sat hp⟩⟩
  · obtain ⟨t, s', he, ha, hk⟩ := prepare_correct hp (public_pre hσ)
    refine ⟨t, s', he, ha, ?_⟩
    sig_post [publicContract, preparePublicKeyMatrixSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    exact hk
  · refine RelCT.constantTime (RelCT.mono (prepare_tr hp .verifying) (fun x y ⟨hx, hy, hpub⟩ => ?_) fun _ _ h => h)
    sig_pub [publicContract, preparePublicKeyMatrixSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at hpub
    obtain ⟨hsp, hb, h0, h1, h2⟩ := hpub
    exact ⟨public_pre hx, public_pre hy, hsp, h0, h1, h2, congrArg vRho (VG.Proof.MlDsa.Sign.leakBytes_inj hb)⟩

theorem secret_verified {p : Params} (hp : p ∈ params) :
    Verified Arm.target (prepare prims p .signing) (secretContract p Arm.abi prepStack) := by
  refine ⟨fun σ hσ => ?_, ?_, Arm.Scrub.sat_stack_le (by decide) ⟨_, secret_sat hp⟩⟩
  · obtain ⟨t, s', he, ha, hk⟩ := prepare_correct hp (secret_pre hσ)
    refine ⟨t, s', he, ha, ?_⟩
    sig_post [secretContract, prepareSecretKeyMatrixSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val]
    exact hk
  · refine RelCT.constantTime (RelCT.mono (prepare_tr hp .signing) (fun x y ⟨hx, hy, hpub⟩ => ?_) fun _ _ h => h)
    sig_pub [secretContract, prepareSecretKeyMatrixSig, Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val] at hpub
    obtain ⟨hsp, hb, h0, h1, h2⟩ := hpub
    exact ⟨secret_pre hx, secret_pre hy, hsp, h0, h1, h2, VG.Proof.MlDsa.Sign.leakBytes_inj hb⟩

end VG.Proof.MlDsa.Arm.PreparedKey
