module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Inv
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Prims
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.MlDsa.Sign.Setup
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.MlKem.X86_64.SampleLoop
import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Blocks
import VerifiedGarbage.Proof.MlDsa.Sign.Bounds
import VerifiedGarbage.Proof.Sha3.X86_64.Round

/-! ### `MlDsa.X86_64.Sign.PrimsB`, which only this module used -/

section

/-!
# ML-DSA signing on x86-64: calls of addition, subtraction and the samplers

As `Prims.lean`, for `vg_mldsa_add`, `vg_mldsa_sub`, `vg_mldsa_rej_ntt_poly`,
`vg_mldsa_expand_mask_poly` and `vg_mldsa_sample_in_ball`. The samplers'
results are public in two runs whose seeds agree (`rejCall_tr`,
`ballCall_tr`), and they succeed only if the algorithm finishes within
`maxBounds` (`rejCall_ok`, `ballCall_ok`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sign

variable {SL : List String}

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sign
open VG.Proof.MlKem.X86_64 (Keep)
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- `k` with the fact `X` of each run added to its postcondition. -/
def withPost (k : Contract isa) (X : State → State → Prop) : Contract isa :=
  { k with post := fun s s' => k.post s s' ∧ X s s' }

theorem hv_with {c : Prog isa} {k : Contract isa} {X : State → State → Prop}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hx : ∀ s t s', k.pre s → Exec isa c s t s' → X s s') :
    ∀ s, (withPost k X).pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ (withPost k X).post s s' :=
  fun s hs => let ⟨t, s', e, a, p⟩ := hv s hs; ⟨t, s', e, a, p, hx s t s' hs e⟩

section
variable {D : Nat} {SL : List String} {rbs wbs : List (Reg × Nat)}

/-! ## Addition and subtraction -/

/-- The contract of `vg_mldsa_add` (`t = add`) or `vg_mldsa_sub` (`t = sub`). -/
abbrev accC (t : Poly → Poly → Poly) (S : Nat) : Contract isa :=
  accSig.contract X86_64.abi
    (pre := fun f g m => Reduced m f ∧ Reduced m g)
    (post := fun f g m m' _ => PolyIs m' f (t (polyAt m f) (polyAt m g)))
    (writeArgs := true)
    (stack := S)

/-- What a call of `vg_mldsa_add` or `vg_mldsa_sub` on `f`, `g` needs of the layout. -/
def accChk (bs wbs : List (Reg × Nat)) (f g : Ptr) : Bool :=
  inB wbs f 1024 && inB bs f 1024 && inB bs g 1024 && sepB bs f 1024 g 1024 && decide (f.1 ∈ bases) &&
    decide (f.2 < 2 ^ 31) && decide (g.1 ∈ bases) && decide (g.2 < 2 ^ 31)

theorem accChk_spec {bs wbs : List (Reg × Nat)} {f g : Ptr} (hc : accChk bs wbs f g = true) :
    inB wbs f 1024 = true ∧ inB bs f 1024 = true ∧ inB bs g 1024 = true ∧ sepB bs f 1024 g 1024 = true ∧
      ([Arg.ptr f, .ptr g].all Arg.ok) = true := by
  simp only [accChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hc
  exact ⟨h1, h2, h3, h4, by simp [Arg.ok, h5, h6, h7, h8]⟩

theorem accPre {t : Poly → Poly → Poly} {S : Nat} (hS : S + 8 ≤ D) {s s1 : State} (A : At D SL rbs wbs s s1)
    {f g : Ptr} (hc : accChk (rbs ++ wbs) wbs f g = true) (hA : ArgsIn [.ptr f, .ptr g] s s1)
    (rf : Reduced s.mem (pa s f)) (rg : Reduced s.mem (pa s g)) :
    (accC t S).pre (s1.callEntry.withRegions [pR (pa s g)] [pR (pa s f)]) := by
  obtain ⟨_, i1, i2, d12, _⟩ := accChk_spec hc
  obtain ⟨e1, e2⟩ := argsIn2 hA
  have hD : 8 ≤ D := by omega_arith
  have hwf := ce_wfS (ws := [64, 64]) (by decide) hS (A.rsp ▸ A.L.sp) [pR (pa s g)] [pR (pa s f)]
  sig_pre [accSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [e1, e2, Arg.val]
  refine ⟨hwf, trivial, trivial, A.L.disj d12, A.ret i1 hD, ?_, A.L.nwp i1, A.L.nwp i2, A.red' i1 hD rf,
    A.red' i2 hD rg⟩
  refine Sig.conj_cons.mpr ⟨A.ret i2 hD, conj_stk [pR (pa s f), pR (pa s g)] ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨A.stk hS i1, A.stk hS i2⟩

theorem accAt_ok {t : Poly → Poly → Poly} {v : Bool} {i : Nat} {n : String} {c : Prog isa} (C : Callee (fun S => accC t S) D c)
    (hsl : v = true → SL[i]? = some n)
    {s : State} (L : Lay D SL rbs wbs s) {f g : Ptr} (hc : accChk (rbs ++ wbs) wbs f g = true)
    (rf : Reduced s.mem (pa s f)) (rg : Reduced s.mem (pa s g)) :
    WP isa (callV v i n c [.ptr f, .ptr g]) s fun s' => PPostB D s s' [(f, 1024)] ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      PolyIs s'.mem (pa s f) (t (polyAt s.mem (pa s f)) (polyAt s.mem (pa s g))) := by
  obtain ⟨w1, i1, i2, _, ok⟩ := accChk_spec hc
  have hD : 8 ≤ D := by have := C.hS; omega_arith
  refine WP.mono (callV_ok C.ver.1 C.nosp C.depth L.dsm ok L hsl
    (fun s1 hA hm k => accPre C.hS (At.of L hm k) hc hA rf rg)
    (Covers.append_left (L.cR i2) (Covers.right (L.cW w1))) (L.cW w1))
    fun s' ⟨hpost, hcs, s1, hA, hm, k, s₂, hm₂, _, hq⟩ => ⟨hpost, hcs, ?_⟩
  have A := At.of L hm k
  obtain ⟨e1, e2⟩ := argsIn2 hA
  sig_post [accSig, X86_64.abi, VG.X86_64.argRegs] at hq
  simp only [e1, e2, Arg.val, hm₂, A.poly' i1 hD, A.poly' i2 hD] at hq
  exact hq

theorem accAt_tr {t : Poly → Poly → Poly} {v : Bool} {i : Nat} {n : String} {c : Prog isa} (C : Callee (fun S => accC t S) D c)
    (hsl : v = true → SL[i]? = some n)
    {f g : Ptr} (hc : accChk (rbs ++ wbs) wbs f g = true) :
    RelCT isa (fun x y => LRel D SL rbs wbs x y ∧ (Reduced x.mem (pa x f) ∧ Reduced x.mem (pa x g)) ∧
      (Reduced y.mem (pa y f) ∧ Reduced y.mem (pa y g))) (callV v i n c [.ptr f, .ptr g]) fun _ _ => True := by
  obtain ⟨w1, i1, i2, _, ok⟩ := accChk_spec hc
  refine callV_tr C.okMx (C.ctMx fun _ _ h => h) ok (fun _ _ h => h.1) hsl
    fun x y x1 y1 ⟨R, ⟨rfx, rgx⟩, ⟨rfy, rgy⟩⟩ ⟨⟨hAx, hmx⟩, kx⟩ ⟨⟨hAy, hmy⟩, ky⟩ =>
      ⟨_, _, _, _, accPre (t := t) C.hS (At.of R.lx hmx kx) hc hAx rfx rgx, accPre (t := t) C.hS (At.of R.ly hmy ky) hc hAy rfy rgy, ?_,
        by rw [kx.2.1, kx.2.2]; exact Covers.append_left (R.lx.cR i2) (Covers.right (R.lx.cW w1)),
        by rw [kx.2.2]; exact R.lx.cW w1,
        by rw [ky.2.1, ky.2.2]; exact Covers.append_left (R.ly.cR i2) (Covers.right (R.ly.cW w1)),
        by rw [ky.2.2]; exact R.ly.cW w1,
        by rw [(At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp]⟩
  obtain ⟨hx1, hx2⟩ := argsIn2 hAx
  obtain ⟨hy1, hy2⟩ := argsIn2 hAy
  sig_pub [Contract.mxFree, accSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hx1, hx2, hy1, hy2, Arg.val, R.pa i1, R.pa i2,
    (At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp, and_self]

theorem addAt_ok {P : Prims} (hP : PrimsOk P D SL) {s : State} (L : Lay D SL rbs wbs s) {f g : Ptr}
    (hc : accChk (rbs ++ wbs) wbs f g = true) (rf : Reduced s.mem (pa s f)) (rg : Reduced s.mem (pa s g)) :
    WP isa (addAt P f g) s fun s' => PPostB D s s' [(f, 1024)] ∧ (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      PolyIs s'.mem (pa s f) (add (polyAt s.mem (pa s f)) (polyAt s.mem (pa s g))) :=
  accAt_ok (t := add) hP.add hP.sl.add L hc rf rg

theorem subAt_ok {P : Prims} (hP : PrimsOk P D SL) {s : State} (L : Lay D SL rbs wbs s) {f g : Ptr}
    (hc : accChk (rbs ++ wbs) wbs f g = true) (rf : Reduced s.mem (pa s f)) (rg : Reduced s.mem (pa s g)) :
    WP isa (subAt P f g) s fun s' => PPostB D s s' [(f, 1024)] ∧ (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      PolyIs s'.mem (pa s f) (sub (polyAt s.mem (pa s f)) (polyAt s.mem (pa s g))) :=
  accAt_ok (t := sub) hP.sub hP.sl.sub L hc rf rg

theorem addAt_tr {P : Prims} (hP : PrimsOk P D SL) {f g : Ptr} (hc : accChk (rbs ++ wbs) wbs f g = true) :
    RelCT isa (fun x y => LRel D SL rbs wbs x y ∧ (Reduced x.mem (pa x f) ∧ Reduced x.mem (pa x g)) ∧
      (Reduced y.mem (pa y f) ∧ Reduced y.mem (pa y g))) (addAt P f g) fun _ _ => True :=
  accAt_tr (t := add) hP.add hP.sl.add hc

theorem subAt_tr {P : Prims} (hP : PrimsOk P D SL) {f g : Ptr} (hc : accChk (rbs ++ wbs) wbs f g = true) :
    RelCT isa (fun x y => LRel D SL rbs wbs x y ∧ (Reduced x.mem (pa x f) ∧ Reduced x.mem (pa x g)) ∧
      (Reduced y.mem (pa y f) ∧ Reduced y.mem (pa y g))) (subAt P f g) fun _ _ => True :=
  accAt_tr (t := sub) hP.sub hP.sl.sub hc

/-! ## `RejNTTPoly` eight times -/

/-- What the call of `vg_mldsa_rej_ntt_poly8` from the seeds at `RS8` to the eight polynomials from `a`,
with the working space `w`, needs of the layout. -/
def rej8Chk (bs wbs : List (Reg × Nat)) (a w : Ptr) : Bool :=
  inB wbs a 8192 && inB wbs w 9216 && inB bs (sc oRS8) 272 && inB bs a 8192 && inB bs w 9216 &&
    sepB bs (sc oRS8) 272 a 8192 && sepB bs (sc oRS8) 272 w 9216 && sepB bs a 8192 w 9216 &&
    decide (a.1 ∈ bases) && decide (a.2 < 2 ^ 31) && decide (w.1 ∈ bases) && decide (w.2 < 2 ^ 31)

theorem rej8Chk_spec {bs wbs : List (Reg × Nat)} {a w : Ptr} (hc : rej8Chk bs wbs a w = true) :
    inB wbs a 8192 = true ∧ inB wbs w 9216 = true ∧ inB bs (sc oRS8) 272 = true ∧ inB bs a 8192 = true ∧
      inB bs w 9216 = true ∧ sepB bs (sc oRS8) 272 a 8192 = true ∧ sepB bs (sc oRS8) 272 w 9216 = true ∧
      sepB bs a 8192 w 9216 = true ∧ ([Arg.ptr (sc oRS8), .ptr a, .ptr w].all Arg.ok) = true := by
  simp only [rej8Chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := hc
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  simp only [List.all_cons, List.all_nil, Arg.ok, h9, h10, h11, h12, decide_true, Bool.and_true]
  decide

theorem rej8Pre {S : Nat} (hS : S + 8 ≤ D) {s s1 : State} (A : At D SL rbs wbs s s1) {a w : Ptr}
    (hc : rej8Chk (rbs ++ wbs) wbs a w = true) (hA : ArgsIn [.ptr (sc oRS8), .ptr a, .ptr w] s s1) :
    (rejNTT8Contract X86_64.abi S).pre
      (s1.callEntry.withRegions [⟨pa s (sc oRS8), 272⟩] [⟨pa s a, 8192⟩, ⟨pa s w, 9216⟩]) := by
  obtain ⟨_, _, i1, i2, i3, d12, d13, d23, _⟩ := rej8Chk_spec hc
  obtain ⟨e1, e2, e3⟩ := argsIn3 hA
  have hD : 8 ≤ D := by omega_arith
  have hwf := ce_wfS (ws := [64, 64, 64]) (by decide) hS (A.rsp ▸ A.L.sp) [⟨pa s (sc oRS8), 272⟩]
    [⟨pa s a, 8192⟩, ⟨pa s w, 9216⟩]
  sig_pre [rejNTT8Contract, rejNTT8Sig, X86_64.abi, VG.X86_64.argRegs]
  simp only [e1, e2, e3, Arg.val]
  refine ⟨hwf, trivial, trivial, A.L.disj d12, A.L.disj d13, A.L.disj d23, A.ret i1 hD, A.ret i2 hD, ?_,
    A.L.nwp i1, A.L.nwp i2, A.L.nwp i3⟩
  refine Sig.conj_cons.mpr ⟨A.ret i3 hD, conj_stk [⟨pa s (sc oRS8), 272⟩, ⟨pa s a, 8192⟩, ⟨pa s w, 9216⟩] ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨A.stk hS i1, A.stk hS i2, A.stk hS i3⟩

/-- The seeds on entry to the call are those before it. -/
theorem At.seeds34 {s s1 : State} (A : At D SL rbs wbs s s1) (hi : inB (rbs ++ wbs) (sc oRS8) 272 = true) (hD : 8 ≤ D)
    {k : Nat} (hk : k < 8) :
    seed4 (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s (sc oRS8)) k = seed4 s.mem (pa s (sc oRS8)) k := by
  unfold seed4
  rw [← VG.Proof.MlKem.bytesAt_slice _ _ (show 34 * k + 34 ≤ 272 by omega_arith),
    ← VG.Proof.MlKem.bytesAt_slice s.mem _ (show 34 * k + 34 ≤ 272 by omega_arith), A.bytes' hi hD]

/-- The call of `vg_mldsa_rej_ntt_poly8`: its outcome, and that it succeeds
only if `RejNTTPoly` finishes within `maxBounds` on each seed. -/
theorem rej8Call_ok {P : Prims} (hP : PrimsOk P D SL) {s : State} (L : Lay D SL rbs wbs s) {a w : Ptr}
    (hc : rej8Chk (rbs ++ wbs) wbs a w = true) :
    WP isa (callV P.viaSlots 6 ("vg_mldsa_rej_ntt_poly8" ++ P.sfx) P.rej8 [.ptr (sc oRS8), .ptr a, .ptr w]) s fun s' =>
      PPostB D s s' [(a, 8192), (w, 9216)] ∧ (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      ((s'.gpr .rax).setWidth 32 = 1 → ∀ k < 8, Reduced s'.mem (poly4 (pa s a) k)) ∧
      (((s'.gpr .rax).setWidth 32 = 1 ∧ ∀ k < 8, ∃ b : Bounds,
          rejNTTPoly b.rejNTT (seed4 s.mem (pa s (sc oRS8)) k) = some (polyAt s'.mem (poly4 (pa s a) k))) ∨
        ((s'.gpr .rax).setWidth 32 = 0 ∧ ∃ k < 8,
          rejNTTPoly minBounds.rejNTT (seed4 s.mem (pa s (sc oRS8)) k) = none)) ∧
      ((s'.gpr .rax).setWidth 32 = 1 → ∀ k < 8,
        (rejNTTPoly maxBounds.rejNTT (seed4 s.mem (pa s (sc oRS8)) k)).isSome) := by
  obtain ⟨w1, w2, i1, i2, i3, _, _, _, ok⟩ := rej8Chk_spec hc
  have hD : 8 ≤ D := by have := hP.rej8.hS; omega_arith
  refine WP.mono (callV_ok (hv_with hP.rej8.ver.1 hP.rej8Max) hP.rej8.nosp hP.rej8.depth L.dsm ok L hP.sl.rej8
    (fun s1 hA hm k => rej8Pre hP.rej8.hS (At.of L hm k) hc hA)
    (Covers.append_left (L.cR i1) (Covers.right (Covers.cons (L.cW w1) (L.cW w2)))) (Covers.cons (L.cW w1) (L.cW w2)))
    fun s' ⟨hpost, hcs, s1, hA, hm, k, s₂, hm₂, hg₂, hq, hx⟩ => ⟨hpost, hcs, ?_⟩
  have A := At.of L hm k
  obtain ⟨e1, e2, e3⟩ := argsIn3 hA
  have er : s₂.gpr .rax = s'.gpr .rax := hg₂ .rax (by decide)
  sig_post [rejNTT8Contract, rejNTT8Sig, X86_64.abi, VG.X86_64.argRegs] at hq
  simp only [e1, e2, Arg.val, hm₂, er] at hq
  simp only [State.withRegions_gpr, State.withRegions_mem, State.callEntry_gpr _ (by decide : Reg.rdi ≠ .rsp),
    e1, Arg.val, er] at hx
  obtain ⟨hr, ho⟩ := hq
  refine ⟨hr, ?_, fun h1 k hk => by rw [← A.seeds34 i1 hD hk]; exact hx h1 k hk⟩
  rcases ho with ⟨h1, hb⟩ | ⟨h0, k, hk, hn⟩
  · exact .inl ⟨h1, fun k hk => by rw [← A.seeds34 i1 hD hk]; exact hb k hk⟩
  · exact .inr ⟨h0, k, hk, by rw [← A.seeds34 i1 hD hk]; exact hn⟩

theorem rej8Call_tr {P : Prims} (hP : PrimsOk P D SL) {a w : Ptr} (hc : rej8Chk (rbs ++ wbs) wbs a w = true) :
    RelCT isa (fun x y => LRel D SL rbs wbs x y ∧
        bytesAt x.mem (pa x (sc oRS8)) 272 = bytesAt y.mem (pa y (sc oRS8)) 272)
      (callV P.viaSlots 6 ("vg_mldsa_rej_ntt_poly8" ++ P.sfx) P.rej8 [.ptr (sc oRS8), .ptr a, .ptr w])
      fun x y => (x.gpr .rax).setWidth 32 = (y.gpr .rax).setWidth 32 := by
  obtain ⟨w1, w2, i1, i2, i3, _, _, _, ok⟩ := rej8Chk_spec hc
  have hD : 8 ≤ D := by have := hP.rej8.hS; omega_arith
  refine callVRet_tr hP.rej8.okMx (RetPub.mxFree hP.rej8Ret hP.rej8.mx fun _ _ h => h) ok (fun _ _ h => h.1) hP.sl.rej8
    fun x y x1 y1 ⟨R, hb⟩ ⟨⟨hAx, hmx⟩, kx⟩ ⟨⟨hAy, hmy⟩, ky⟩ =>
      ⟨_, _, _, _, rej8Pre hP.rej8.hS (At.of R.lx hmx kx) hc hAx, rej8Pre hP.rej8.hS (At.of R.ly hmy ky) hc hAy, ?_,
        by rw [kx.2.1, kx.2.2]; exact Covers.append_left (R.lx.cR i1) (Covers.right (Covers.cons (R.lx.cW w1) (R.lx.cW w2))),
        by rw [kx.2.2]; exact Covers.cons (R.lx.cW w1) (R.lx.cW w2),
        by rw [ky.2.1, ky.2.2]; exact Covers.append_left (R.ly.cR i1) (Covers.right (Covers.cons (R.ly.cW w1) (R.ly.cW w2))),
        by rw [ky.2.2]; exact Covers.cons (R.ly.cW w1) (R.ly.cW w2),
        by rw [(At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp]⟩
  obtain ⟨hx1, hx2, hx3⟩ := argsIn3 hAx
  obtain ⟨hy1, hy2, hy3⟩ := argsIn3 hAy
  have Ax := At.of R.lx hmx kx
  have Ay := At.of R.ly hmy ky
  sig_pub [Contract.mxFree, rejNTT8Contract, rejNTT8Sig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hx1, hx2, hx3, hy1, hy2, hy3, Arg.val, Ax.bytes' i1 hD, Ay.bytes' i1 hD, hb]
  simp only [Ax.rsp, Ay.rsp, R.rsp, R.pa i1, R.pa i2, R.pa i3, and_self]

/-! ## `ExpandMask` four times -/

/-- What the call of `vg_mldsa_expand_mask_poly4` from the seeds at `MS4` to the four polynomials from `a`,
with the working space `w`, needs of the layout. -/
def mask4Chk (bs wbs : List (Reg × Nat)) (a w : Ptr) : Bool :=
  inB wbs a 4096 && inB wbs w 8192 && inB bs (sc oMS4) 264 && inB bs a 4096 && inB bs w 8192 &&
    sepB bs (sc oMS4) 264 a 4096 && sepB bs (sc oMS4) 264 w 8192 && sepB bs a 4096 w 8192 &&
    decide (a.1 ∈ bases) && decide (a.2 < 2 ^ 31) && decide (w.1 ∈ bases) && decide (w.2 < 2 ^ 31)

theorem mask4Chk_spec {bs wbs : List (Reg × Nat)} {a w : Ptr} (hc : mask4Chk bs wbs a w = true) :
    inB wbs a 4096 = true ∧ inB wbs w 8192 = true ∧ inB bs (sc oMS4) 264 = true ∧ inB bs a 4096 = true ∧
      inB bs w 8192 = true ∧ sepB bs (sc oMS4) 264 a 4096 = true ∧ sepB bs (sc oMS4) 264 w 8192 = true ∧
      sepB bs a 4096 w 8192 = true ∧ a.1 ∈ bases ∧ a.2 < 2 ^ 31 ∧ w.1 ∈ bases ∧ w.2 < 2 ^ 31 := by
  simp only [mask4Chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := hc
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

theorem mask4Pre {S : Nat} (hS : S + 8 ≤ D) {s s1 : State} (A : At D SL rbs wbs s s1) {γ : Nat} {a w : Ptr}
    (hγ : γ = 2 ^ 17 ∨ γ = 2 ^ 19) (hc : mask4Chk (rbs ++ wbs) wbs a w = true)
    (hA : ArgsIn [.ptr (sc oMS4), .imm γ, .ptr a, .ptr w] s s1) :
    (expandMask4Contract X86_64.abi S).pre
      (s1.callEntry.withRegions [⟨pa s (sc oMS4), 264⟩] [⟨pa s a, 4096⟩, ⟨pa s w, 8192⟩]) := by
  obtain ⟨_, _, i1, i2, i3, d12, d13, d23, _⟩ := mask4Chk_spec hc
  obtain ⟨e1, e2, e3, e4⟩ := argsIn4 hA
  have hD : 8 ≤ D := by omega_arith
  have hγ' : γ < 2 ^ 32 := by omega_arith
  have hwf := ce_wfS (ws := [64, 32, 64, 64]) (by decide) hS (A.rsp ▸ A.L.sp) [⟨pa s (sc oMS4), 264⟩]
    [⟨pa s a, 4096⟩, ⟨pa s w, 8192⟩]
  sig_pre [expandMask4Contract, expandMask4Sig, X86_64.abi, VG.X86_64.argRegs]
  simp only [e1, e2, e3, e4, Arg.val, sw32_ofNat hγ']
  refine ⟨hwf, trivial, trivial, A.L.disj d12, A.L.disj d13, A.L.disj d23, A.ret i1 hD, A.ret i2 hD, ?_,
    A.L.nwp i1, A.L.nwp i2, A.L.nwp i3, hγ⟩
  refine Sig.conj_cons.mpr ⟨A.ret i3 hD, conj_stk [⟨pa s (sc oMS4), 264⟩, ⟨pa s a, 4096⟩, ⟨pa s w, 8192⟩] ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨A.stk hS i1, A.stk hS i2, A.stk hS i3⟩

/-- The seeds on entry to the call are those before it. -/
theorem At.seeds66 {s s1 : State} (A : At D SL rbs wbs s s1) (hi : inB (rbs ++ wbs) (sc oMS4) 264 = true) (hD : 8 ≤ D)
    {k : Nat} (hk : k < 4) :
    seed66 (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s (sc oMS4)) k = seed66 s.mem (pa s (sc oMS4)) k := by
  unfold seed66
  rw [← VG.Proof.MlKem.bytesAt_slice _ _ (show 66 * k + 66 ≤ 264 by omega_arith),
    ← VG.Proof.MlKem.bytesAt_slice s.mem _ (show 66 * k + 66 ≤ 264 by omega_arith), A.bytes' hi hD]

/-- The call of `vg_mldsa_expand_mask_poly4`. -/
theorem mask4Call_ok {P : Prims} (hP : PrimsOk P D SL) {ℓ : Nat} (ha : P.ahead ℓ = none)
    (hsl : P.viaSlots = true → SL[7]? = some (P.orAhead ℓ "vg_mldsa_expand_mask_poly4" P.expandMask4).1) {s : State} (L : Lay D SL rbs wbs s)
    {γ : Nat} {a w : Ptr} (hγ : γ = 2 ^ 17 ∨ γ = 2 ^ 19) (hc : mask4Chk (rbs ++ wbs) wbs a w = true) :
    WP isa (mask4At P ℓ γ a w) s fun s' => PPostB D s s' [(a, 4096), (w, 8192)] ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧ ∀ k < 4,
      PolyIs s'.mem (poly4 (pa s a) k) (toRq (bitUnpack
        (H (seed66 s.mem (pa s (sc oMS4)) k) (32 * (1 + bitlen (γ - 1)))) (γ - 1) γ)) := by
  unfold mask4At
  rw [orAhead_none ha] at hsl ⊢
  obtain ⟨w1, w2, i1, i2, i3, _, _, _, b1, o1, b2, o2⟩ := mask4Chk_spec hc
  have hD : 8 ≤ D := by have := hP.expandMask4.hS; omega_arith
  have hγ' : γ < 2 ^ 32 := by omega_arith
  refine WP.mono (callV_ok hP.expandMask4.ver.1 hP.expandMask4.nosp hP.expandMask4.depth L.dsm
    (by simp only [List.all_cons, List.all_nil, Arg.ok, b1, o1, b2, o2, decide_true, Bool.and_true,
      decide_eq_true hγ']; decide) L hsl
    (fun s1 hA hm k => mask4Pre hP.expandMask4.hS (At.of L hm k) hγ hc hA)
    (Covers.append_left (L.cR i1) (Covers.right (Covers.cons (L.cW w1) (L.cW w2)))) (Covers.cons (L.cW w1) (L.cW w2)))
    fun s' ⟨hpost, hcs, s1, hA, hm, k, s₂, hm₂, _, hq⟩ => ⟨hpost, hcs, ?_⟩
  have A := At.of L hm k
  obtain ⟨e1, e2, e3, _⟩ := argsIn4 hA
  sig_post [expandMask4Contract, expandMask4Sig, X86_64.abi, VG.X86_64.argRegs] at hq
  simp only [e1, e2, e3, Arg.val, hm₂, sw32_ofNat hγ'] at hq
  exact fun k hk => by rw [← A.seeds66 i1 hD hk]; exact hq k hk

theorem mask4Call_tr {P : Prims} (hP : PrimsOk P D SL) {ℓ : Nat} (ha : P.ahead ℓ = none)
    (hsl : P.viaSlots = true → SL[7]? = some (P.orAhead ℓ "vg_mldsa_expand_mask_poly4" P.expandMask4).1) {γ : Nat} {a w : Ptr}
    (hγ : γ = 2 ^ 17 ∨ γ = 2 ^ 19) (hc : mask4Chk (rbs ++ wbs) wbs a w = true) :
    RelCT isa (LRel D SL rbs wbs) (mask4At P ℓ γ a w) fun _ _ => True := by
  unfold mask4At
  rw [orAhead_none ha] at hsl ⊢
  obtain ⟨w1, w2, i1, i2, i3, _, _, _, b1, o1, b2, o2⟩ := mask4Chk_spec hc
  have hγ' : γ < 2 ^ 32 := by omega_arith
  refine callV_tr hP.expandMask4.okMx (hP.expandMask4.ctMx fun _ _ h => h)
    (by simp only [List.all_cons, List.all_nil, Arg.ok, b1, o1, b2, o2, decide_true, Bool.and_true,
      decide_eq_true hγ']; decide) (fun _ _ h => h) hsl
    fun x y x1 y1 R ⟨⟨hAx, hmx⟩, kx⟩ ⟨⟨hAy, hmy⟩, ky⟩ =>
      ⟨_, _, _, _, mask4Pre hP.expandMask4.hS (At.of R.lx hmx kx) hγ hc hAx,
        mask4Pre hP.expandMask4.hS (At.of R.ly hmy ky) hγ hc hAy, ?_,
        by rw [kx.2.1, kx.2.2]; exact Covers.append_left (R.lx.cR i1) (Covers.right (Covers.cons (R.lx.cW w1) (R.lx.cW w2))),
        by rw [kx.2.2]; exact Covers.cons (R.lx.cW w1) (R.lx.cW w2),
        by rw [ky.2.1, ky.2.2]; exact Covers.append_left (R.ly.cR i1) (Covers.right (Covers.cons (R.ly.cW w1) (R.ly.cW w2))),
        by rw [ky.2.2]; exact Covers.cons (R.ly.cW w1) (R.ly.cW w2),
        by rw [(At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp]⟩
  obtain ⟨hx1, hx2, hx3, hx4⟩ := argsIn4 hAx
  obtain ⟨hy1, hy2, hy3, hy4⟩ := argsIn4 hAy
  sig_pub [Contract.mxFree, expandMask4Contract, expandMask4Sig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hx1, hx2, hx3, hx4, hy1, hy2, hy3, hy4, Arg.val, R.pa i1, R.pa i2, R.pa i3,
    (At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp, and_self]

/-! ## `ExpandMask` eight times -/

/-- What the call of `vg_mldsa_expand_mask_poly8` from the seeds at `MS8` to the eight polynomials from `a`,
with the working space `w`, needs of the layout. -/
def mask8Chk (bs wbs : List (Reg × Nat)) (a w : Ptr) : Bool :=
  inB wbs a 8192 && inB wbs w 7840 && inB bs (sc oMS8) 528 && inB bs a 8192 && inB bs w 7840 &&
    sepB bs (sc oMS8) 528 a 8192 && sepB bs (sc oMS8) 528 w 7840 && sepB bs a 8192 w 7840 &&
    decide (a.1 ∈ bases) && decide (a.2 < 2 ^ 31) && decide (w.1 ∈ bases) && decide (w.2 < 2 ^ 31)

theorem mask8Chk_spec {bs wbs : List (Reg × Nat)} {a w : Ptr} (hc : mask8Chk bs wbs a w = true) :
    inB wbs a 8192 = true ∧ inB wbs w 7840 = true ∧ inB bs (sc oMS8) 528 = true ∧ inB bs a 8192 = true ∧
      inB bs w 7840 = true ∧ sepB bs (sc oMS8) 528 a 8192 = true ∧ sepB bs (sc oMS8) 528 w 7840 = true ∧
      sepB bs a 8192 w 7840 = true ∧ a.1 ∈ bases ∧ a.2 < 2 ^ 31 ∧ w.1 ∈ bases ∧ w.2 < 2 ^ 31 := by
  simp only [mask8Chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := hc
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

theorem mask8Pre {S : Nat} (hS : S + 8 ≤ D) {s s1 : State} (A : At D SL rbs wbs s s1) {γ : Nat} {a w : Ptr}
    (hγ : γ = 2 ^ 17 ∨ γ = 2 ^ 19) (hc : mask8Chk (rbs ++ wbs) wbs a w = true)
    (hA : ArgsIn [.ptr (sc oMS8), .imm γ, .ptr a, .ptr w] s s1) :
    (expandMask8Contract X86_64.abi S).pre
      (s1.callEntry.withRegions [⟨pa s (sc oMS8), 528⟩] [⟨pa s a, 8192⟩, ⟨pa s w, 7840⟩]) := by
  obtain ⟨_, _, i1, i2, i3, d12, d13, d23, _⟩ := mask8Chk_spec hc
  obtain ⟨e1, e2, e3, e4⟩ := argsIn4 hA
  have hD : 8 ≤ D := by omega_arith
  have hγ' : γ < 2 ^ 32 := by omega_arith
  have hwf := ce_wfS (ws := [64, 32, 64, 64]) (by decide) hS (A.rsp ▸ A.L.sp) [⟨pa s (sc oMS8), 528⟩]
    [⟨pa s a, 8192⟩, ⟨pa s w, 7840⟩]
  sig_pre [expandMask8Contract, expandMask8Sig, X86_64.abi, VG.X86_64.argRegs]
  simp only [e1, e2, e3, e4, Arg.val, sw32_ofNat hγ']
  refine ⟨hwf, trivial, trivial, A.L.disj d12, A.L.disj d13, A.L.disj d23, A.ret i1 hD, A.ret i2 hD, ?_,
    A.L.nwp i1, A.L.nwp i2, A.L.nwp i3, hγ⟩
  refine Sig.conj_cons.mpr ⟨A.ret i3 hD, conj_stk [⟨pa s (sc oMS8), 528⟩, ⟨pa s a, 8192⟩, ⟨pa s w, 7840⟩] ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨A.stk hS i1, A.stk hS i2, A.stk hS i3⟩

/-- The seeds on entry to the call are those before it. -/
theorem At.seeds66x8 {s s1 : State} (A : At D SL rbs wbs s s1) (hi : inB (rbs ++ wbs) (sc oMS8) 528 = true) (hD : 8 ≤ D)
    {k : Nat} (hk : k < 8) :
    seed66 (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s (sc oMS8)) k = seed66 s.mem (pa s (sc oMS8)) k := by
  unfold seed66
  rw [← VG.Proof.MlKem.bytesAt_slice _ _ (show 66 * k + 66 ≤ 528 by omega_arith),
    ← VG.Proof.MlKem.bytesAt_slice s.mem _ (show 66 * k + 66 ≤ 528 by omega_arith), A.bytes' hi hD]

/-- The call of `vg_mldsa_expand_mask_poly8`. -/
theorem mask8Call_ok {P : Prims} (hP : PrimsOk P D SL) {ℓ : Nat} (ha : P.ahead ℓ = none)
    (hsl : P.viaSlots = true → SL[7]? = some (P.orAhead ℓ "vg_mldsa_expand_mask_poly8" P.expandMask8).1) {s : State} (L : Lay D SL rbs wbs s)
    {γ : Nat} {a w : Ptr} (hγ : γ = 2 ^ 17 ∨ γ = 2 ^ 19) (hc : mask8Chk (rbs ++ wbs) wbs a w = true) :
    WP isa (mask8At P ℓ γ a w) s fun s' => PPostB D s s' [(a, 8192), (w, 7840)] ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧ ∀ k < 8,
      PolyIs s'.mem (poly4 (pa s a) k) (toRq (bitUnpack
        (H (seed66 s.mem (pa s (sc oMS8)) k) (32 * (1 + bitlen (γ - 1)))) (γ - 1) γ)) := by
  unfold mask8At
  rw [orAhead_none ha] at hsl ⊢
  obtain ⟨w1, w2, i1, i2, i3, _, _, _, b1, o1, b2, o2⟩ := mask8Chk_spec hc
  have hD : 8 ≤ D := by have := hP.expandMask8.hS; omega_arith
  have hγ' : γ < 2 ^ 32 := by omega_arith
  refine WP.mono (callV_ok hP.expandMask8.ver.1 hP.expandMask8.nosp hP.expandMask8.depth L.dsm
    (by simp only [List.all_cons, List.all_nil, Arg.ok, b1, o1, b2, o2, decide_true, Bool.and_true,
      decide_eq_true hγ']; decide) L hsl
    (fun s1 hA hm k => mask8Pre hP.expandMask8.hS (At.of L hm k) hγ hc hA)
    (Covers.append_left (L.cR i1) (Covers.right (Covers.cons (L.cW w1) (L.cW w2)))) (Covers.cons (L.cW w1) (L.cW w2)))
    fun s' ⟨hpost, hcs, s1, hA, hm, k, s₂, hm₂, _, hq⟩ => ⟨hpost, hcs, ?_⟩
  have A := At.of L hm k
  obtain ⟨e1, e2, e3, _⟩ := argsIn4 hA
  sig_post [expandMask8Contract, expandMask8Sig, X86_64.abi, VG.X86_64.argRegs] at hq
  simp only [e1, e2, e3, Arg.val, hm₂, sw32_ofNat hγ'] at hq
  exact fun k hk => by rw [← A.seeds66x8 i1 hD hk]; exact hq k hk

theorem mask8Call_tr {P : Prims} (hP : PrimsOk P D SL) {ℓ : Nat} (ha : P.ahead ℓ = none)
    (hsl : P.viaSlots = true → SL[7]? = some (P.orAhead ℓ "vg_mldsa_expand_mask_poly8" P.expandMask8).1) {γ : Nat} {a w : Ptr}
    (hγ : γ = 2 ^ 17 ∨ γ = 2 ^ 19) (hc : mask8Chk (rbs ++ wbs) wbs a w = true) :
    RelCT isa (LRel D SL rbs wbs) (mask8At P ℓ γ a w) fun _ _ => True := by
  unfold mask8At
  rw [orAhead_none ha] at hsl ⊢
  obtain ⟨w1, w2, i1, i2, i3, _, _, _, b1, o1, b2, o2⟩ := mask8Chk_spec hc
  have hγ' : γ < 2 ^ 32 := by omega_arith
  refine callV_tr hP.expandMask8.okMx (hP.expandMask8.ctMx fun _ _ h => h)
    (by simp only [List.all_cons, List.all_nil, Arg.ok, b1, o1, b2, o2, decide_true, Bool.and_true,
      decide_eq_true hγ']; decide) (fun _ _ h => h) hsl
    fun x y x1 y1 R ⟨⟨hAx, hmx⟩, kx⟩ ⟨⟨hAy, hmy⟩, ky⟩ =>
      ⟨_, _, _, _, mask8Pre hP.expandMask8.hS (At.of R.lx hmx kx) hγ hc hAx,
        mask8Pre hP.expandMask8.hS (At.of R.ly hmy ky) hγ hc hAy, ?_,
        by rw [kx.2.1, kx.2.2]; exact Covers.append_left (R.lx.cR i1) (Covers.right (Covers.cons (R.lx.cW w1) (R.lx.cW w2))),
        by rw [kx.2.2]; exact Covers.cons (R.lx.cW w1) (R.lx.cW w2),
        by rw [ky.2.1, ky.2.2]; exact Covers.append_left (R.ly.cR i1) (Covers.right (Covers.cons (R.ly.cW w1) (R.ly.cW w2))),
        by rw [ky.2.2]; exact Covers.cons (R.ly.cW w1) (R.ly.cW w2),
        by rw [(At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp]⟩
  obtain ⟨hx1, hx2, hx3, hx4⟩ := argsIn4 hAx
  obtain ⟨hy1, hy2, hy3, hy4⟩ := argsIn4 hAy
  sig_pub [Contract.mxFree, expandMask8Contract, expandMask8Sig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hx1, hx2, hx3, hx4, hy1, hy2, hy3, hy4, Arg.val, R.pa i1, R.pa i2, R.pa i3,
    (At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp, and_self]

/-! ## The masks of the next attempt, beside the commitment hash -/

/-- What the call of `vg_mldsa_masks_ahead` or `vg_mldsa_masks_ahead4` on the `n`-byte message at `msg`, with the output and the working space
at `w`, needs of the layout. -/
def aheadChk (bs wbs : List (Reg × Nat)) (n : Nat) (msg w : Ptr) : Bool :=
  let t : Ptr := (w.1, w.2 + 5440)
  inB wbs w 5440 && inB wbs (sc 0) 200 && inB wbs t 2368 && inB bs (sc oMS) 72 && inB bs msg n && inB bs w 5440 &&
    inB bs (sc 0) 200 && inB bs t 2368 &&
    (sepB bs (sc oMS) 72 w 5440 && sepB bs (sc oMS) 72 (sc 0) 200 && sepB bs (sc oMS) 72 t 2368 &&
      sepB bs msg n w 5440 && sepB bs msg n (sc 0) 200 && sepB bs msg n t 2368 &&
      sepB bs w 5440 t 2368 && sepB bs w 5440 (sc 0) 200 && sepB bs (sc 0) 200 t 2368) &&
    decide (msg.1 ∈ bases) && decide (msg.2 < 2 ^ 31) && decide (w.1 ∈ bases) && decide (w.2 + 5440 < 2 ^ 31)

theorem aheadChk_spec {bs wbs : List (Reg × Nat)} {n : Nat} {msg w : Ptr} (hc : aheadChk bs wbs n msg w = true) :
    (inB wbs w 5440 = true ∧ inB wbs (sc 0) 200 = true ∧ inB wbs (w.1, w.2 + 5440) 2368 = true ∧
      inB bs (sc oMS) 72 = true ∧ inB bs msg n = true ∧ inB bs w 5440 = true ∧ inB bs (sc 0) 200 = true ∧
      inB bs (w.1, w.2 + 5440) 2368 = true) ∧
    (sepB bs (sc oMS) 72 w 5440 = true ∧ sepB bs (sc oMS) 72 (sc 0) 200 = true ∧
      sepB bs (sc oMS) 72 (w.1, w.2 + 5440) 2368 = true ∧ sepB bs msg n w 5440 = true ∧
      sepB bs msg n (sc 0) 200 = true ∧ sepB bs msg n (w.1, w.2 + 5440) 2368 = true ∧
      sepB bs w 5440 (w.1, w.2 + 5440) 2368 = true ∧ sepB bs w 5440 (sc 0) 200 = true ∧
      sepB bs (sc 0) 200 (w.1, w.2 + 5440) 2368 = true) ∧
    msg.1 ∈ bases ∧ msg.2 < 2 ^ 31 ∧ w.1 ∈ bases ∧ w.2 + 5440 < 2 ^ 31 := by
  simp only [aheadChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, ⟨⟨⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩, d8⟩, d9⟩⟩, b1⟩, b2⟩, b3⟩, b4⟩ := hc
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩, b1, b2, b3, b4⟩

/-- The arguments of `vg_mldsa_masks_ahead` or `vg_mldsa_masks_ahead4`. -/
abbrev aheadArgs (msg w : Ptr) : List Arg := [.ptr (sc oMS), .ptr msg, .ptr w, .ptr (sc 0), .ptr (w.1, w.2 + 5440)]
/-- What it reads. -/
abbrev aheadRd (n : Nat) (s : State) (msg : Ptr) : List Region := [⟨pa s (sc oMS), 72⟩, ⟨pa s msg, n⟩]
/-- What it writes. -/
abbrev aheadWr (s : State) (w : Ptr) : List Region := [⟨pa s w, 5440⟩, ⟨pa s (sc 0), 200⟩, ⟨pa s (w.1, w.2 + 5440), 2368⟩]

theorem aheadPre {s s1 : State} (hD : 8 ≤ D) (A : At D SL rbs wbs s s1) {n m : Nat} {off : Nat → Nat} {msg w : Ptr}
    (hc : aheadChk (rbs ++ wbs) wbs n msg w = true) (hκ : (s.mem.readW (pa s (sc oKN)) 64).toNat + 7 ≤ 2 ^ 16)
    (hA : ArgsIn (aheadArgs msg w) s s1) :
    (Sample.Ahead.aheadC n m off).pre (s1.callEntry.withRegions (aheadRd n s msg) (aheadWr s w)) ∧
      Sample.Ahead.kapOf (s1.callEntry.withRegions (aheadRd n s msg) (aheadWr s w)) = (s.mem.readW (pa s (sc oKN)) 64).toNat := by
  obtain ⟨⟨_, _, _, i1, i2, i3, i4, i5⟩, ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩, _⟩ := aheadChk_spec hc
  obtain ⟨e1, e2, e3, e4, e5⟩ := argsIn5 hA
  have hk : Sample.Ahead.kapOf (s1.callEntry.withRegions (aheadRd n s msg) (aheadWr s w)) =
      (s.mem.readW (pa s (sc oKN)) 64).toNat := by
    show ((s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)).readW (s1.gpr .rdi + BitVec.ofNat 64 64) 64).toNat = _
    rw [e1]
    simp only [Arg.val]
    rw [show pa s (sc oMS) + BitVec.ofNat 64 64 = pa s (sc oKN) from VG.Proof.MlKem.X86_64.off_add _ _ _, A.mem]
    refine congrArg _ (Mem.readW_writeW_sep ?_ (by decide))
    refine (A.ret i1 hD).symm.sep ?_ (Region.contains_self _ _)
    rw [← show pa s (sc oMS) + BitVec.ofNat 64 64 = pa s (sc oKN) from VG.Proof.MlKem.X86_64.off_add _ _ _]
    exact contains_offset' (by omega_using []) (by omega_using [])
  have g : ∀ r, r ≠ .rsp → (s1.callEntry.withRegions (aheadRd n s msg) (aheadWr s w)).gpr r = s1.gpr r :=
    fun r hr => State.callEntry_gpr s1 hr
  have gsp : retR (s1.callEntry.withRegions (aheadRd n s msg) (aheadWr s w)) = ⟨s1.gpr .rsp - 8, 8⟩ := by
    simp only [retR, State.withRegions_gpr, State.callEntry_rsp]
  refine ⟨⟨?_, ?_, by rw [hk]; exact hκ, ?_, ?_, ?_, ?_⟩, hk⟩
  all_goals simp only [gsp, g _ (show Reg.rdi ≠ .rsp by decide), g _ (show Reg.rsi ≠ .rsp by decide),
    g _ (show Reg.rdx ≠ .rsp by decide), g _ (show Reg.rcx ≠ .rsp by decide), g _ (show Reg.r8 ≠ .rsp by decide),
    e1, e2, e3, e4, e5, Arg.val]
  · rfl
  · rfl
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    exacts [⟨A.L.disj d1, A.L.disj d4, A.ret i3 hD⟩, ⟨A.L.disj d2, A.L.disj d5, A.ret i4 hD⟩,
      ⟨A.L.disj d3, A.L.disj d6, A.ret i5 hD⟩]
  · exact A.L.disj d7
  · exact A.L.disj d8
  · exact A.L.disj d9

theorem aheadArgs_ok {msg w : Ptr} (b1 : msg.1 ∈ bases) (b2 : msg.2 < 2 ^ 31) (b3 : w.1 ∈ bases) (b4 : w.2 + 5440 < 2 ^ 31) :
    (aheadArgs msg w).all Arg.ok = true := by
  have b5 : w.2 < 2 ^ 31 := by omega_arith
  simp only [List.all_cons, List.all_nil, Arg.ok, b1, b2, b3, b4, b5, decide_true, Bool.and_true]
  decide

/-- The call of `vg_mldsa_masks_ahead` or `vg_mldsa_masks_ahead4`: the outputs of the seeds of the masks from the counter at `KN`, and
the state that absorbed the first `lenOf ℓ` bytes of the message. -/
theorem aheadCall_ok {P : Prims} (hP : PrimsOk P D SL) {ℓ : Nat} {c : Prog isa} (ha : P.ahead ℓ = some c)
    (hsl : P.viaSlots = true → SL[7]? = some (P.orAhead ℓ (maskName ℓ) (P.mask ℓ)).1) {s : State} (L : Lay D SL rbs wbs s)
    {msg w : Ptr} (hc : aheadChk (rbs ++ wbs) wbs (Impl.MlDsa.X86_64.Sample.Ahead4.lenOf ℓ) msg w = true)
    (hκ : (s.mem.readW (pa s (sc oKN)) 64).toNat + 7 ≤ 2 ^ 16) :
    WP isa (aheadAt P ℓ msg w) s fun s' => PPostB D s s' [(w, 5440), (sc 0, 200), ((w.1, w.2 + 5440), 2368)] ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      (∀ k < Sample.Ahead4.cntOf ℓ, ∀ q < 680, s'.mem (pa s w + BitVec.ofNat 64 (Impl.MlDsa.X86_64.Sample.Ahead4.offOf ℓ k + q)) =
        VG.Proof.Sha3.Seed66.sByte (Sample.Ahead.seedK (bytesAt s.mem (pa s (sc oMS)) 64)
          (s.mem.readW (pa s (sc oKN)) 64).toNat k) q) ∧
      VG.Spec.Sha3.stateAt s'.mem (pa s (sc 0)) = VG.Spec.Sha3.absorb 136 (bytesAt s.mem (pa s msg) (Impl.MlDsa.X86_64.Sample.Ahead4.lenOf ℓ)) := by
  unfold aheadAt
  rw [orAhead_some ha] at hsl ⊢
  have C := hP.ahead ℓ c ha
  obtain ⟨⟨w1, w2, w3, i1, i2, i3, i4, i5⟩, _, b1, b2, b3, b4⟩ := aheadChk_spec hc
  have hD : 8 ≤ D := by have := C.hS; omega_arith
  refine WP.mono (callV_ok C.ver.1 C.nosp C.depth L.dsm (aheadArgs_ok b1 b2 b3 b4) L hsl
    (rd := aheadRd (Impl.MlDsa.X86_64.Sample.Ahead4.lenOf ℓ) s msg) (wr := aheadWr s w)
    (fun s1 hA hm k => (aheadPre (m := Sample.Ahead4.cntOf ℓ) (off := Impl.MlDsa.X86_64.Sample.Ahead4.offOf ℓ) hD (At.of L hm k) hc hκ hA).1)
    (Covers.append_left (Covers.cons (L.cR i1) (L.cR i2)) (Covers.right (Covers.cons (L.cW w1) (Covers.cons (L.cW w2) (L.cW w3)))))
    (Covers.cons (L.cW w1) (Covers.cons (L.cW w2) (L.cW w3))))
    fun s' ⟨hpost, hcs, s1, hA, hm, k, s₂, hm₂, _, hq⟩ => ⟨hpost, hcs, ?_⟩
  have A := At.of L hm k
  obtain ⟨e1, e2, e3, e4, _⟩ := argsIn5 hA
  have hk := (aheadPre (m := Sample.Ahead4.cntOf ℓ) (off := Impl.MlDsa.X86_64.Sample.Ahead4.offOf ℓ) hD A hc hκ hA).2
  obtain ⟨q1, q2⟩ := hq
  have g : ∀ r, r ≠ .rsp → (s1.callEntry.withRegions (aheadRd (Impl.MlDsa.X86_64.Sample.Ahead4.lenOf ℓ) s msg) (aheadWr s w)).gpr r = s1.gpr r :=
    fun r hr => State.callEntry_gpr s1 hr
  have m1 : bytesAt (s1.callEntry.withRegions (aheadRd (Impl.MlDsa.X86_64.Sample.Ahead4.lenOf ℓ) s msg) (aheadWr s w)).mem (pa s (sc oMS)) 64 =
      bytesAt s.mem (pa s (sc oMS)) 64 := by
    have := A.bytes' i1 hD
    rw [← VG.Proof.MlKem.bytesAt_take _ _ (show 64 ≤ 72 by decide), ← VG.Proof.MlKem.bytesAt_take s.mem _ (show 64 ≤ 72 by decide)]
    exact congrArg _ this
  have m2 : bytesAt (s1.callEntry.withRegions (aheadRd (Impl.MlDsa.X86_64.Sample.Ahead4.lenOf ℓ) s msg) (aheadWr s w)).mem (pa s msg) (Impl.MlDsa.X86_64.Sample.Ahead4.lenOf ℓ) =
      bytesAt s.mem (pa s msg) (Impl.MlDsa.X86_64.Sample.Ahead4.lenOf ℓ) := A.bytes' i2 hD
  rw [g _ (by decide), e3] at q1
  rw [g _ (by decide), g _ (by decide), e4, e2] at q2
  rw [hk, g _ (by decide), e1] at q1
  simp only [Arg.val, hm₂, m1, m2] at q1 q2
  exact ⟨q1, q2⟩

theorem aheadCall_tr {P : Prims} (hP : PrimsOk P D SL) {ℓ : Nat} {c : Prog isa} (ha : P.ahead ℓ = some c)
    (hsl : P.viaSlots = true → SL[7]? = some (P.orAhead ℓ (maskName ℓ) (P.mask ℓ)).1)
    {msg w : Ptr} (hc : aheadChk (rbs ++ wbs) wbs (Impl.MlDsa.X86_64.Sample.Ahead4.lenOf ℓ) msg w = true) :
    RelCT isa (fun x y => LRel D SL rbs wbs x y ∧ (x.mem.readW (pa x (sc oKN)) 64).toNat + 7 ≤ 2 ^ 16 ∧
      (y.mem.readW (pa y (sc oKN)) 64).toNat + 7 ≤ 2 ^ 16) (aheadAt P ℓ msg w) fun _ _ => True := by
  unfold aheadAt
  rw [orAhead_some ha] at hsl ⊢
  have C := hP.ahead ℓ c ha
  obtain ⟨⟨w1, w2, w3, i1, i2, i3, i4, i5⟩, _, b1, b2, b3, b4⟩ := aheadChk_spec hc
  have hD : 8 ≤ D := by have := C.hS; omega_arith
  refine callV_tr C.okMx (C.ctMx fun _ _ h => h) (aheadArgs_ok b1 b2 b3 b4) (fun _ _ h => h.1) hsl
    fun x y x1 y1 ⟨R, hx, hy⟩ ⟨⟨hAx, hmx⟩, kx⟩ ⟨⟨hAy, hmy⟩, ky⟩ =>
      ⟨aheadRd (Impl.MlDsa.X86_64.Sample.Ahead4.lenOf ℓ) x msg, aheadWr x w, aheadRd (Impl.MlDsa.X86_64.Sample.Ahead4.lenOf ℓ) y msg, aheadWr y w, (aheadPre (m := Sample.Ahead4.cntOf ℓ) (off := Impl.MlDsa.X86_64.Sample.Ahead4.offOf ℓ) hD (At.of R.lx hmx kx) hc hx hAx).1,
        (aheadPre (m := Sample.Ahead4.cntOf ℓ) (off := Impl.MlDsa.X86_64.Sample.Ahead4.offOf ℓ) hD (At.of R.ly hmy ky) hc hy hAy).1, ?_,
        by rw [kx.2.1, kx.2.2]; exact Covers.append_left (Covers.cons (R.lx.cR i1) (R.lx.cR i2)) (Covers.right (Covers.cons (R.lx.cW w1) (Covers.cons (R.lx.cW w2) (R.lx.cW w3)))),
        by rw [kx.2.2]; exact Covers.cons (R.lx.cW w1) (Covers.cons (R.lx.cW w2) (R.lx.cW w3)),
        by rw [ky.2.1, ky.2.2]; exact Covers.append_left (Covers.cons (R.ly.cR i1) (R.ly.cR i2)) (Covers.right (Covers.cons (R.ly.cW w1) (Covers.cons (R.ly.cW w2) (R.ly.cW w3)))),
        by rw [ky.2.2]; exact Covers.cons (R.ly.cW w1) (Covers.cons (R.ly.cW w2) (R.ly.cW w3)),
        by rw [(At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp]⟩
  obtain ⟨hx1, hx2, hx3, hx4, hx5⟩ := argsIn5 hAx
  obtain ⟨hy1, hy2, hy3, hy4, hy5⟩ := argsIn5 hAy
  have g : ∀ (s : State) rd wr r, r ≠ .rsp → (s.callEntry.withRegions rd wr).gpr r = s.gpr r :=
    fun s _ _ r hr => State.callEntry_gpr s hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g _ _ _ _ (by decide), g _ _ _ _ (by decide), hx1, hy1]; exact R.pa i1
  · rw [g _ _ _ _ (by decide), g _ _ _ _ (by decide), hx2, hy2]; exact R.pa i2
  · rw [g _ _ _ _ (by decide), g _ _ _ _ (by decide), hx3, hy3]; exact R.pa i3
  · rw [g _ _ _ _ (by decide), g _ _ _ _ (by decide), hx4, hy4]; exact R.pa i4
  · rw [g _ _ _ _ (by decide), g _ _ _ _ (by decide), hx5, hy5]; exact R.pa i5
  · show x1.callEntry.gpr .rsp = y1.callEntry.gpr .rsp
    rw [State.callEntry_rsp, State.callEntry_rsp, (At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp]

/-! ## `SampleInBall` -/

/-- What a call of `vg_mldsa_sample_in_ball` of the `len` bytes at `CT` to `c` needs of the layout. -/
def ballChk (bs wbs : List (Reg × Nat)) (len : Nat) (c : Ptr) : Bool :=
  inB wbs c 1024 && inB wbs (sc oPS) 2048 && inB bs (sc oCT) len && inB bs c 1024 && inB bs (sc oPS) 2048 &&
    sepB bs (sc oCT) len c 1024 && sepB bs (sc oCT) len (sc oPS) 2048 && sepB bs c 1024 (sc oPS) 2048 &&
    decide (c.1 ∈ bases) && decide (c.2 < 2 ^ 31)

theorem ballChk_spec {bs wbs : List (Reg × Nat)} {len : Nat} {c : Ptr} (hc : ballChk bs wbs len c = true) :
    inB wbs c 1024 = true ∧ inB wbs (sc oPS) 2048 = true ∧ inB bs (sc oCT) len = true ∧ inB bs c 1024 = true ∧
      inB bs (sc oPS) 2048 = true ∧ sepB bs (sc oCT) len c 1024 = true ∧ sepB bs (sc oCT) len (sc oPS) 2048 = true ∧
      sepB bs c 1024 (sc oPS) 2048 = true ∧ c.1 ∈ bases ∧ c.2 < 2 ^ 31 := by
  simp only [ballChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := hc
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem ballArgs_ok {len tau : Nat} {c : Ptr} (hp : (len, tau) ∈ ballParams) (b1 : c.1 ∈ bases)
    (o1 : c.2 < 2 ^ 31) : [Arg.ptr (sc oCT), .imm len, .imm tau, .ptr c, .ptr (sc oPS)].all Arg.ok = true := by
  have : len < 2 ^ 32 ∧ tau < 2 ^ 32 := by
    simp only [ballParams, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp; omega_arith
  simp only [List.all_cons, List.all_nil, Arg.ok, b1, o1, decide_true, Bool.and_true, decide_eq_true this.1,
    decide_eq_true this.2]
  decide

theorem ballPre {S : Nat} (hS : S + 8 ≤ D) {s s1 : State} (A : At D SL rbs wbs s s1) {len tau : Nat} {c : Ptr}
    (hp : (len, tau) ∈ ballParams) (hc : ballChk (rbs ++ wbs) wbs len c = true)
    (hA : ArgsIn [.ptr (sc oCT), .imm len, .imm tau, .ptr c, .ptr (sc oPS)] s s1) :
    (sampleInBallContract X86_64.abi S).pre
      (s1.callEntry.withRegions [⟨pa s (sc oCT), len⟩] [pR (pa s c), ⟨pa s (sc oPS), 2048⟩]) := by
  obtain ⟨_, _, i1, i2, i3, d12, d13, d23, _⟩ := ballChk_spec hc
  obtain ⟨e1, e2, e3, e4, e5⟩ := argsIn5 hA
  have hD : 8 ≤ D := by omega_arith
  have hl : len < 2 ^ 32 ∧ tau < 2 ^ 32 := by
    simp only [ballParams, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp; omega_arith
  have hwf := ce_wfS (ws := [64, 64, 32, 64, 64]) (by decide) hS (A.rsp ▸ A.L.sp) [⟨pa s (sc oCT), len⟩]
    [pR (pa s c), ⟨pa s (sc oPS), 2048⟩]
  sig_pre [sampleInBallContract, sampleInBallSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [e1, e2, e3, e4, e5, Arg.val, sw32_ofNat hl.2, toNat64 hl.1]
  refine ⟨hwf, trivial, trivial, A.L.disj d12, A.L.disj d13, A.L.disj d23, A.ret i1 hD, A.ret i2 hD, ?_,
    A.L.nwp i1, A.L.nwp i2, A.L.nwp i3, hp⟩
  refine Sig.conj_cons.mpr ⟨A.ret i3 hD, conj_stk [⟨pa s (sc oCT), len⟩, pR (pa s c), ⟨pa s (sc oPS), 2048⟩] ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨A.stk hS i1, A.stk hS i2, A.stk hS i3⟩

/-- The call of `vg_mldsa_sample_in_ball`: its outcome, and that it succeeds
only if `SampleInBall` finishes within `maxBounds`. -/
theorem ballCall_ok {P : Prims} (hP : PrimsOk P D SL) {s : State} (L : Lay D SL rbs wbs s) {len tau : Nat} {c : Ptr}
    (hp : (len, tau) ∈ ballParams) (hc : ballChk (rbs ++ wbs) wbs len c = true) :
    WP isa (ballAt P len tau c) s fun s' =>
      PPostB D s s' [(c, 1024), (sc oPS, 2048)] ∧ (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      ((s'.gpr .rax).setWidth 32 = 1 → Reduced s'.mem (pa s c)) ∧
      Outcome (fun b => (sampleInBall tau b.ball (bytesAt s.mem (pa s (sc oCT)) len)).map toRq)
        ((s'.gpr .rax).setWidth 32) (polyAt s'.mem (pa s c)) ∧
      ((s'.gpr .rax).setWidth 32 = 1 → (sampleInBall tau maxBounds.ball (bytesAt s.mem (pa s (sc oCT)) len)).isSome) := by
  obtain ⟨w1, w2, i1, i2, i3, _, _, _, b1, o1⟩ := ballChk_spec hc
  have hD : 8 ≤ D := by have := hP.ball.hS; omega_arith
  have hl : len < 2 ^ 32 ∧ tau < 2 ^ 32 := by
    simp only [ballParams, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp; omega_arith
  refine WP.mono (callV_ok (hv_with hP.ball.ver.1 hP.ballMax) hP.ball.nosp hP.ball.depth L.dsm (ballArgs_ok hp b1 o1) L hP.sl.ball
    (fun s1 hA hm k => ballPre hP.ball.hS (At.of L hm k) hp hc hA)
    (Covers.append_left (L.cR i1) (Covers.right (Covers.cons (L.cW w1) (L.cW w2)))) (Covers.cons (L.cW w1) (L.cW w2)))
    fun s' ⟨hpost, hcs, s1, hA, hm, k, s₂, hm₂, hg₂, hq, hx⟩ => ⟨hpost, hcs, ?_⟩
  have A := At.of L hm k
  obtain ⟨e1, e2, e3, e4, _⟩ := argsIn5 hA
  have er : s₂.gpr .rax = s'.gpr .rax := hg₂ .rax (by decide)
  sig_post [sampleInBallContract, sampleInBallSig, X86_64.abi, VG.X86_64.argRegs] at hq
  simp only [e1, e2, e3, e4, Arg.val, hm₂, er, sw32_ofNat hl.2, toNat64 hl.1, A.bytes' i1 hD] at hq
  simp only [State.withRegions_gpr, State.withRegions_mem, State.callEntry_gpr _ (by decide : Reg.rdi ≠ .rsp),
    State.callEntry_gpr _ (by decide : Reg.rsi ≠ .rsp), State.callEntry_gpr _ (by decide : Reg.rdx ≠ .rsp),
    e1, e2, e3, Arg.val, er, sw32_ofNat hl.2, toNat64 hl.1, A.bytes i1 hD] at hx
  exact ⟨hq.1, hq.2, hx⟩

theorem ballCall_tr {P : Prims} (hP : PrimsOk P D SL) {len tau : Nat} {c : Ptr} (hp : (len, tau) ∈ ballParams)
    (hc : ballChk (rbs ++ wbs) wbs len c = true) :
    RelCT isa (fun x y => LRel D SL rbs wbs x y ∧ bytesAt x.mem (pa x (sc oCT)) len = bytesAt y.mem (pa y (sc oCT)) len)
      (ballAt P len tau c) fun x y => (x.gpr .rax).setWidth 32 = (y.gpr .rax).setWidth 32 := by
  obtain ⟨w1, w2, i1, i2, i3, _, _, _, b1, o1⟩ := ballChk_spec hc
  have hD : 8 ≤ D := by have := hP.ball.hS; omega_arith
  have hl : len < 2 ^ 32 ∧ tau < 2 ^ 32 := by
    simp only [ballParams, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp; omega_arith
  refine callVRet_tr hP.ball.okMx (RetPub.mxFree hP.ballRet hP.ball.mx fun _ _ h => h) (ballArgs_ok hp b1 o1)
    (fun _ _ h => h.1) hP.sl.ball
    fun x y x1 y1 ⟨R, hb⟩ ⟨⟨hAx, hmx⟩, kx⟩ ⟨⟨hAy, hmy⟩, ky⟩ =>
      ⟨_, _, _, _, ballPre hP.ball.hS (At.of R.lx hmx kx) hp hc hAx, ballPre hP.ball.hS (At.of R.ly hmy ky) hp hc hAy,
        ?_,
        by rw [kx.2.1, kx.2.2]; exact Covers.append_left (R.lx.cR i1) (Covers.right (Covers.cons (R.lx.cW w1) (R.lx.cW w2))),
        by rw [kx.2.2]; exact Covers.cons (R.lx.cW w1) (R.lx.cW w2),
        by rw [ky.2.1, ky.2.2]; exact Covers.append_left (R.ly.cR i1) (Covers.right (Covers.cons (R.ly.cW w1) (R.ly.cW w2))),
        by rw [ky.2.2]; exact Covers.cons (R.ly.cW w1) (R.ly.cW w2),
        by rw [(At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp]⟩
  obtain ⟨hx1, hx2, hx3, hx4, hx5⟩ := argsIn5 hAx
  obtain ⟨hy1, hy2, hy3, hy4, hy5⟩ := argsIn5 hAy
  have Ax := At.of R.lx hmx kx
  have Ay := At.of R.ly hmy ky
  sig_pub [Contract.mxFree, sampleInBallContract, sampleInBallSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hx1, hx2, hx3, hx4, hx5, hy1, hy2, hy3, hy4, hy5, Arg.val, toNat64 hl.1, Ax.bytes' i1 hD,
    Ay.bytes' i1 hD, hb]
  simp only [Ax.rsp, Ay.rsp, R.rsp, R.pa i1, R.pa i2, R.pa i3, and_self]

end

end VG.Proof.MlDsa.X86_64.Sign

end

end


/-!
# ML-DSA signing on x86-64: `ExpandA`

Entry `e = ℓi + j` of `Â` is sampled from the seed `ρ ‖ j ‖ i`, with `r15` the
AND of the results (`IA`): if it is 1, every entry so far is `RejNTTPoly`'s
within `maxBounds`; if it is 0, one entry's `RejNTTPoly` does not finish within
`minBounds`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sign

variable {SL : List String}

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sign
open VG.Proof.MlKem.X86_64 (Keep Keep.gpr WP.keep)
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

section
variable (p : Params)

/-- The slot of `Â[0, 0]`; entry `e = ℓi + j` is in slot `aBase + e`. -/
abbrev aBase : Nat := 5 + 4 * p.k + 3 * p.ℓ

/-- `ρ`. -/
abbrev rhoOf (σ : State) : List Byte := (skOf p σ).take 32

/-- The seed of entry `e`. -/
abbrev seedE (σ : State) (e : Nat) : List Byte := aSeed (rhoOf p σ) (e / p.ℓ) (e % p.ℓ)

/-- Entry `e` of `Â`, within `maxBounds`. -/
abbrev aVal (σ : State) (e : Nat) : Poly := aF maxBounds.rejNTT (rhoOf p σ) (e / p.ℓ) (e % p.ℓ)

end

theorem aP_eq (p : Params) (e : Nat) : aP p (e / p.ℓ) (e % p.ℓ) = pS (aBase p + e) := by
  show pS (5 + 4 * p.k + 3 * p.ℓ + p.ℓ * (e / p.ℓ) + e % p.ℓ) = pS (5 + 4 * p.k + 3 * p.ℓ + e)
  rw [Nat.add_assoc _ (p.ℓ * _), Nat.div_add_mod]

theorem Fam.snoc {s : State} {b m : Nat} {f : Nat → Poly} (h : Fam s b m f) (h' : Pl s (b + m) (f m)) :
    Fam s b (m + 1) f := fun j hj => by
  rcases (by omega_using [hj] : j < m ∨ j = m) with hj | rfl
  exacts [h j hj, h']

/-- `ExpandA` after `e` entries. -/
structure IA (p : Params) (D : Nat) (SL : List String) (σ : State) (e : Nat) (s : State) : Prop where
  st : St p D SL σ s
  r01 : s.gpr .r15 = 0 ∨ s.gpr .r15 = 1
  ok : s.gpr .r15 = 1 → (∀ e' < e, (rejNTTPoly maxBounds.rejNTT (seedE p σ e')).isSome) ∧
    Fam s (aBase p) e (aVal p σ)
  bad : s.gpr .r15 = 0 → ∃ e' < p.k * p.ℓ, rejNTTPoly minBounds.rejNTT (seedE p σ e') = none

/-! ## The seed -/

theorem integerToBytes_one {x : Nat} : integerToBytes x 1 = [BitVec.ofNat 8 x] := by
  simp [integerToBytes]

theorem seed34 {m : Mem} {a : Addr} {ρ : List Byte} (hρ : bytesAt m a 32 = ρ) {j i : Nat}
    (hj : bytesAt m (a + BitVec.ofNat 64 32) 1 = [BitVec.ofNat 8 j])
    (hi : bytesAt m (a + BitVec.ofNat 64 33) 1 = [BitVec.ofNat 8 i]) :
    bytesAt m a 34 = aSeed ρ i j := by
  rw [VG.Proof.MlKem.bytesAt_add m a 33 1, VG.Proof.MlKem.bytesAt_add m a 32 1, hρ, hj, hi, aSeed,
    integerToBytes_one, integerToBytes_one]

theorem pa_sc_add (s : State) (a b : Nat) : pa s (sc a) + BitVec.ofNat 64 b = pa s (sc (a + b)) :=
  VG.Proof.MlKem.X86_64.off_add _ _ _

theorem bytes1_write (m : Mem) (a : Addr) (v : Byte) : bytesAt (m.writeW a v) a 1 = [v] := by
  simp only [bytesAt, List.range_one, List.map_cons, List.map_nil, BitVec.add_zero,
    VG.Proof.MlKem.writeW8_apply, ite_true]

/-- The result of `vg_mldsa_rej_ntt_poly`, if it succeeded within `maxBounds`. -/
theorem rej_val {x : List Byte} {r : BitVec 32} {out : Poly}
    (h : Outcome (fun b => rejNTTPoly b.rejNTT x) r out) (h1 : r = 1)
    (hm : (rejNTTPoly maxBounds.rejNTT x).isSome) : out = (rejNTTPoly maxBounds.rejNTT x).getD zero := by
  rcases h with ⟨_, b, hb⟩ | ⟨h0, _⟩
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hm
    have e1 := rejNTTPoly_mono (Nat.le_max_left b.rejNTT maxBounds.rejNTT) hb
    have e2 := rejNTTPoly_mono (Nat.le_max_right b.rejNTT maxBounds.rejNTT) hy
    rw [e1] at e2
    rw [hy, Option.some.inj e2]; rfl
  · rw [h1] at h0; cases h0

theorem outcome01 {α : Type} {f : Bounds → Option α} {r : BitVec 32} {out : α} (h : Outcome f r out) :
    r = 1 ∨ r = 0 := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩
  exacts [.inl h, .inr h]

theorem Fam.of_eq {s s' : State} (hm : s'.mem = s.mem) (hb : s'.gpr .rbx = s.gpr .rbx) {b m : Nat}
    {f : Nat → Poly} (h : Fam s b m f) : Fam s' b m f := fun j hj => by
  simp only [Pl, pa, hm, hb]; exact h j hj

end VG.Proof.MlDsa.X86_64.Sign
