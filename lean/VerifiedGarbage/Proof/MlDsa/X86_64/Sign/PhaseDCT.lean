module

import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.BlockTr
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.PhaseA
public import VerifiedGarbage.Proof.MlKem.X86_64.Rel
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Sha3.X86_64.Round
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Top
import VerifiedGarbage.Proof.MlKem.X86_64.SampleLoop
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Blocks
import VerifiedGarbage.Proof.MlDsa.Arith.Mem
import VerifiedGarbage.Proof.MlDsa.MatrixKey
import VerifiedGarbage.Proof.MlDsa.PreparedKey.Values
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Prims

/-! ### `MlDsa.X86_64.Sign.PhaseD`, which this module and modules that import it used -/

section

/-! ### `MlDsa.X86_64.Sign.PrimsD`, which this module and modules that import it used -/

section

/-! ### `MlDsa.X86_64.Sign.PrimsC`, which this module and modules that import it used -/

section

/-!
# ML-DSA signing on x86-64: calls of rounding, norms, hints and packing

As `Prims.lean`, for `vg_mldsa_high_pack`, `vg_mldsa_low_bits`,
`vg_mldsa_norm_lt`, `vg_mldsa_hint_t0`, `vg_mldsa_bit_pack`,
`vg_mldsa_bit_unpack` and `vg_mldsa_hint_bit_pack`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sign

variable {SL : List String}

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sign
open VG.Proof.MlKem.X86_64 (Keep)
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

section
variable {D : Nat} {SL : List String} {rbs wbs : List (Reg × Nat)}

/-- What a call with a polynomial `f` read and a buffer `out` of `l` bytes
written needs of the layout. -/
def rwChk (bs wbs : List (Reg × Nat)) (f : Ptr) (lf : Nat) (out : Ptr) (l : Nat) : Bool :=
  inB wbs out l && inB bs f lf && inB bs out l && sepB bs f lf out l && decide (f.1 ∈ bases) &&
    decide (f.2 < 2 ^ 31) && decide (out.1 ∈ bases) && decide (out.2 < 2 ^ 31)

theorem rwChk_spec {bs wbs : List (Reg × Nat)} {f out : Ptr} {lf l : Nat} (hc : rwChk bs wbs f lf out l = true) :
    inB wbs out l = true ∧ inB bs f lf = true ∧ inB bs out l = true ∧ sepB bs f lf out l = true ∧
      f.1 ∈ bases ∧ f.2 < 2 ^ 31 ∧ out.1 ∈ bases ∧ out.2 < 2 ^ 31 := by
  simp only [rwChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hc
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-! ## `LowBits` -/

theorem gamma2_lt {γ : Nat} (h : γ ∈ gamma2s) : γ < 2 ^ 32 := by
  simp only [gamma2s, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> decide

theorem bitsArgs_ok {bs : List (Reg × Nat)} {r out : Ptr} {γ : Nat} (hγ : γ ∈ gamma2s) (hc : rwChk bs wbs r 1024 out 1024 = true) :
    [Arg.ptr r, .imm γ, .ptr out].all Arg.ok = true := by
  obtain ⟨_, _, _, _, b1, o1, b2, o2⟩ := rwChk_spec hc
  simp only [List.all_cons, List.all_nil, Arg.ok, b1, o1, b2, o2, decide_true, Bool.and_true,
    decide_eq_true (gamma2_lt hγ)]

/-- The contract of `vg_mldsa_low_bits`: `bitsSig`'s,
with the postcondition `Q`. -/
abbrev bitsC (Q : Nat → Poly → Mem → Addr → Prop) (S : Nat) : Contract isa :=
  bitsSig.contract X86_64.abi
    (pre := fun r gamma2 _out m => gamma2.toNat ∈ gamma2s ∧ Reduced m r)
    (post := fun r gamma2 out m m' _ => Q gamma2.toNat (polyAt m r) m' out)
    (writeArgs := true)
    (stack := S)

theorem bitsPre {Q : Nat → Poly → Mem → Addr → Prop} {S : Nat} (hS : S + 8 ≤ D) {s s1 : State}
    (A : At D SL rbs wbs s s1) {r out : Ptr} {γ : Nat} (hγ : γ ∈ gamma2s)
    (hc : rwChk (rbs ++ wbs) wbs r 1024 out 1024 = true) (hA : ArgsIn [.ptr r, .imm γ, .ptr out] s s1)
    (hr : Reduced s.mem (pa s r)) :
    (bitsC Q S).pre (s1.callEntry.withRegions [pR (pa s r)] [pR (pa s out)]) := by
  obtain ⟨_, i1, i2, d12, _⟩ := rwChk_spec hc
  obtain ⟨e1, e2, e3⟩ := argsIn3 hA
  have hD : 8 ≤ D := by omega_using [hS]
  have hwf := ce_wfS (ws := [64, 32, 64]) (by decide) hS (A.rsp ▸ A.L.sp) [pR (pa s r)] [pR (pa s out)]
  sig_pre [bitsSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [e1, e2, e3, Arg.val, sw32_ofNat (gamma2_lt hγ)]
  refine ⟨hwf, trivial, trivial, A.L.disj d12, A.ret i1 hD, ?_, A.L.nwp i1, A.L.nwp i2, hγ, A.red' i1 hD hr⟩
  refine Sig.conj_cons.mpr ⟨A.ret i2 hD, conj_stk [pR (pa s r), pR (pa s out)] ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨A.stk hS i1, A.stk hS i2⟩

theorem bitsAt_ok {Q : Nat → Poly → Mem → Addr → Prop} {v : Bool} {i : Nat} {n : String} {c : Prog isa} (hsl : v = true → SL[i]? = some n)
    (C : Callee (fun S => bitsC Q S) D c) {s : State} (L : Lay D SL rbs wbs s) {r out : Ptr} {γ : Nat}
    (hγ : γ ∈ gamma2s) (hc : rwChk (rbs ++ wbs) wbs r 1024 out 1024 = true) (hr : Reduced s.mem (pa s r)) :
    WP isa (callV v i n c [.ptr r, .imm γ, .ptr out]) s fun s' => PPostB D s s' [(out, 1024)] ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧ Q γ (polyAt s.mem (pa s r)) s'.mem (pa s out) := by
  obtain ⟨w1, i1, i2, _, _⟩ := rwChk_spec hc
  have hD : 8 ≤ D := by have := C.hS; omega_using [this]
  refine WP.mono (callV_ok C.ver.1 C.nosp C.depth L.dsm (bitsArgs_ok hγ hc) L hsl
    (fun s1 hA hm k => bitsPre C.hS (At.of L hm k) hγ hc hA hr)
    (Covers.append_left (L.cR i1) (Covers.right (L.cW w1))) (L.cW w1))
    fun s' ⟨hpost, hcs, s1, hA, hm, k, s₂, hm₂, _, hq⟩ => ⟨hpost, hcs, ?_⟩
  have A := At.of L hm k
  obtain ⟨e1, e2, e3⟩ := argsIn3 hA
  sig_post [bitsSig, X86_64.abi, VG.X86_64.argRegs] at hq
  simp only [e1, e2, e3, Arg.val, hm₂, A.poly' i1 hD, sw32_ofNat (gamma2_lt hγ)] at hq
  exact hq

theorem bitsAt_tr {Q : Nat → Poly → Mem → Addr → Prop} {v : Bool} {i : Nat} {n : String} {c : Prog isa} (hsl : v = true → SL[i]? = some n)
    (C : Callee (fun S => bitsC Q S) D c) {r out : Ptr} {γ : Nat} (hγ : γ ∈ gamma2s)
    (hc : rwChk (rbs ++ wbs) wbs r 1024 out 1024 = true) :
    RelCT isa (fun x y => LRel D SL rbs wbs x y ∧ Reduced x.mem (pa x r) ∧ Reduced y.mem (pa y r))
      (callV v i n c [.ptr r, .imm γ, .ptr out]) fun _ _ => True := by
  obtain ⟨w1, i1, i2, _, _⟩ := rwChk_spec hc
  refine callV_tr C.okMx (C.ctMx fun _ _ h => h) (bitsArgs_ok hγ hc) (fun _ _ h => h.1) hsl
    fun x y x1 y1 ⟨R, rx, ry⟩ ⟨⟨hAx, hmx⟩, kx⟩ ⟨⟨hAy, hmy⟩, ky⟩ =>
      ⟨_, _, _, _, bitsPre (Q := Q) C.hS (At.of R.lx hmx kx) hγ hc hAx rx, bitsPre (Q := Q) C.hS (At.of R.ly hmy ky) hγ hc hAy ry, ?_,
        by rw [kx.2.1, kx.2.2]; exact Covers.append_left (R.lx.cR i1) (Covers.right (R.lx.cW w1)),
        by rw [kx.2.2]; exact R.lx.cW w1,
        by rw [ky.2.1, ky.2.2]; exact Covers.append_left (R.ly.cR i1) (Covers.right (R.ly.cW w1)),
        by rw [ky.2.2]; exact R.ly.cW w1,
        by rw [(At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp]⟩
  obtain ⟨hx1, hx2, hx3⟩ := argsIn3 hAx
  obtain ⟨hy1, hy2, hy3⟩ := argsIn3 hAy
  sig_pub [Contract.mxFree, bitsSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hx1, hx2, hx3, hy1, hy2, hy3, Arg.val, R.pa i1, R.pa i2,
    (At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp, and_self]

theorem lowBitsAt_ok {P : Prims} (hP : PrimsOk P D SL) {s : State} (L : Lay D SL rbs wbs s) {r out : Ptr} {γ : Nat}
    (hγ : γ ∈ gamma2s) (hc : rwChk (rbs ++ wbs) wbs r 1024 out 1024 = true) (hr : Reduced s.mem (pa s r)) :
    WP isa (lowBitsAt P r γ out) s fun s' => PPostB D s s' [(out, 1024)] ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      PolyIs s'.mem (pa s out) ((polyAt s.mem (pa s r)).map fun c => ofInt (lowBits γ c)) :=
  bitsAt_ok (Q := fun γ f m out => PolyIs m out (f.map fun c => ofInt (lowBits γ c))) hP.sl.lowBits hP.lowBits L hγ hc hr

theorem lowBitsAt_tr {P : Prims} (hP : PrimsOk P D SL) {r out : Ptr} {γ : Nat} (hγ : γ ∈ gamma2s)
    (hc : rwChk (rbs ++ wbs) wbs r 1024 out 1024 = true) :
    RelCT isa (fun x y => LRel D SL rbs wbs x y ∧ Reduced x.mem (pa x r) ∧ Reduced y.mem (pa y r))
      (lowBitsAt P r γ out) fun _ _ => True :=
  bitsAt_tr (Q := fun γ f m out => PolyIs m out (f.map fun c => ofInt (lowBits γ c))) hP.sl.lowBits hP.lowBits hγ hc

/-! ## Norms -/

/-- What a call of `vg_mldsa_norm_lt` on `f` needs of the layout. -/
def normChk (bs : List (Reg × Nat)) (f : Ptr) : Bool :=
  inB bs f 1024 && decide (f.1 ∈ bases) && decide (f.2 < 2 ^ 31)

theorem normPre {S : Nat} (hS : S + 8 ≤ D) {s s1 : State} (A : At D SL rbs wbs s s1) {f : Ptr} {B : Nat}
    (hc : normChk (rbs ++ wbs) f = true) (hA : ArgsIn [.ptr f, .imm B] s s1)
    (hr : Reduced s.mem (pa s f)) :
    (normLtContract X86_64.abi S).pre (s1.callEntry.withRegions [pR (pa s f)] []) := by
  simp only [normChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨i1, _⟩, _⟩ := hc
  obtain ⟨e1, e2⟩ := argsIn2 hA
  have hD : 8 ≤ D := by omega_using [hS]
  have hwf := ce_wfS (ws := [64, 32]) (by decide) hS (A.rsp ▸ A.L.sp) [pR (pa s f)] []
  sig_pre [normLtContract, normLtSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [e1, Arg.val]
  refine ⟨hwf, trivial, ?_, A.L.nwp i1, A.red' i1 hD hr⟩
  refine Sig.conj_cons.mpr ⟨A.ret i1 hD, conj_stk [pR (pa s f)] ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq]
  exact A.stk hS i1

theorem normArgs_ok {bs : List (Reg × Nat)} {f : Ptr} {B : Nat} (hB : B < 2 ^ 32) (hc : normChk bs f = true) :
    [Arg.ptr f, .imm B].all Arg.ok = true := by
  simp only [normChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  simp only [List.all_cons, List.all_nil, Arg.ok, hc.1.2, hc.2, decide_true, Bool.and_true, decide_eq_true hB]

theorem normCall_ok {v : Bool} {i : Nat} {nm : String} {P : Prims} (hP : PrimsOk P D SL) (hsl : v = true → SL[i]? = some nm) {s : State} (L : Lay D SL rbs wbs s) {f : Ptr} {B : Nat}
    (hB : B < 2 ^ 32) (hc : normChk (rbs ++ wbs) f = true) (hr : Reduced s.mem (pa s f)) :
    WP isa (callV v i nm P.normLt [.ptr f, .imm B]) s fun s' => PPostB D s s' [] ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      (s'.gpr .rax).setWidth 32 = if normRq [polyAt s.mem (pa s f)] < B then 1 else 0 := by
  have i1 : inB (rbs ++ wbs) f 1024 = true := by
    simp only [normChk, Bool.and_eq_true] at hc; exact hc.1.1
  have hD : 8 ≤ D := by have := hP.normLt.hS; omega_using [this]
  refine WP.mono (callV_ok hP.normLt.ver.1 hP.normLt.nosp hP.normLt.depth L.dsm (normArgs_ok hB hc) L hsl
    (fun s1 hA hm k => normPre hP.normLt.hS (At.of L hm k) hc hA hr)
    (Covers.append_left (L.cR i1) Covers.nil) Covers.nil)
    fun s' ⟨hpost, hcs, s1, hA, hm, k, s₂, hm₂, hg₂, hq⟩ => ⟨hpost, hcs, ?_⟩
  have A := At.of L hm k
  obtain ⟨e1, e2⟩ := argsIn2 hA
  have er : s₂.gpr .rax = s'.gpr .rax := hg₂ .rax (by decide)
  sig_post [normLtContract, normLtSig, X86_64.abi, VG.X86_64.argRegs] at hq
  simp only [e1, e2, Arg.val, er, A.poly' i1 hD, sw32_ofNat hB] at hq
  exact hq

theorem normCall_tr {v : Bool} {i : Nat} {nm : String} {P : Prims} (hP : PrimsOk P D SL) (hsl : v = true → SL[i]? = some nm) {f : Ptr} {B : Nat} (hB : B < 2 ^ 32)
    (hc : normChk (rbs ++ wbs) f = true) :
    RelCT isa (fun x y => LRel D SL rbs wbs x y ∧ Reduced x.mem (pa x f) ∧ Reduced y.mem (pa y f))
      (callV v i nm P.normLt [.ptr f, .imm B]) fun _ _ => True := by
  have i1 : inB (rbs ++ wbs) f 1024 = true := by
    simp only [normChk, Bool.and_eq_true] at hc; exact hc.1.1
  refine callV_tr hP.normLt.okMx (hP.normLt.ctMx fun _ _ h => h) (normArgs_ok hB hc) (fun _ _ h => h.1) hsl
    fun x y x1 y1 ⟨R, rx, ry⟩ ⟨⟨hAx, hmx⟩, kx⟩ ⟨⟨hAy, hmy⟩, ky⟩ =>
      ⟨_, _, _, _, normPre hP.normLt.hS (At.of R.lx hmx kx) hc hAx rx,
        normPre hP.normLt.hS (At.of R.ly hmy ky) hc hAy ry, ?_,
        by rw [kx.2.1, kx.2.2]; exact Covers.append_left (R.lx.cR i1) Covers.nil, Covers.nil,
        by rw [ky.2.1, ky.2.2]; exact Covers.append_left (R.ly.cR i1) Covers.nil, Covers.nil,
        by rw [(At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp]⟩
  obtain ⟨hx1, hx2⟩ := argsIn2 hAx
  obtain ⟨hy1, hy2⟩ := argsIn2 hAy
  sig_pub [Contract.mxFree, normLtContract, normLtSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hx1, hx2, hy1, hy2, Arg.val, R.pa i1, (At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp,
    and_self]

/-! ## The hints of a row -/

/-- The working space of `vg_mldsa_hint_t0`, after the offsets of the windows. -/
abbrev hwP : Ptr := sc (oWN + 1376)

/-- What a call of `vg_mldsa_hint_t0` for the packed `t₀` at `v`, with the low bits at `low` of the polynomial at `u`,
needs of the layout. -/
def hintChk (p : Params) (bs wbs : List (Reg × Nat)) (v low u : Ptr) : Bool :=
  inB wbs (sc oWN) 3232 && inB wbs low 1024 && inB bs v 416 && inB bs (sc oWN) 3232 && inB bs (sc oWN) 244 && inB bs low 1024 &&
    inB bs u 1024 && sepB bs v 416 (sc oWN) 3232 && sepB bs v 416 low 1024 && sepB bs (sc oWN) 3232 low 1024 &&
    sepB bs (sc oWN) 3232 u 1024 && sepB bs low 1024 u 1024 &&
    [Arg.ptr v, .ptr (sc oWN), .imm p.τ, .imm p.γ₂, .ptr low, .ptr u].all Arg.ok &&
    decide (p.γ₂ ∈ gamma2s ∧ 0 < p.τ ∧ p.τ ≤ 60)

/-- What the call needs of the state: the windows of the challenge `c`, the polynomial `f` at `u` and its low bits at `low`. -/
structure HintIn (p : Params) (c : IPoly) (f : Poly) (low u : Ptr) (s : State) : Prop where
  chal : Chal p.τ c
  win : WinAt s.mem (pa s (sc oWN)) c
  low : PolyIs s.mem (pa s low) (f.map fun r => ofInt (lowBits p.γ₂ r))
  u : PolyIs s.mem (pa s u) f

theorem gamma2_le {γ : Nat} (h : γ ∈ gamma2s) : 0 < γ ∧ γ ≤ 524288 := by
  simp only [gamma2s, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> decide

theorem hintChk_spec {p : Params} {bs wbs : List (Reg × Nat)} {v low u : Ptr} (hc : hintChk p bs wbs v low u = true) :
    (inB wbs (sc oWN) 3232 = true ∧ inB wbs low 1024 = true) ∧
      (inB bs v 416 = true ∧ inB bs (sc oWN) 3232 = true ∧ inB bs (sc oWN) 244 = true ∧ inB bs low 1024 = true ∧ inB bs u 1024 = true) ∧
      (sepB bs v 416 (sc oWN) 3232 = true ∧ sepB bs v 416 low 1024 = true ∧ sepB bs (sc oWN) 3232 low 1024 = true ∧
        sepB bs (sc oWN) 3232 u 1024 = true ∧ sepB bs low 1024 u 1024 = true) ∧
      [Arg.ptr v, .ptr (sc oWN), .imm p.τ, .imm p.γ₂, .ptr low, .ptr u].all Arg.ok = true ∧
      p.γ₂ ∈ gamma2s ∧ 0 < p.τ ∧ p.τ ≤ 60 := by
  simp only [hintChk, Bool.and_eq_true (_ && _), Bool.and_eq_true (inB _ _ _), decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w1, w2⟩, i1⟩, i2⟩, i3⟩, i4⟩, i5⟩, d1⟩, d2⟩, d3⟩, d4⟩, d5⟩, ok⟩, hp⟩ := hc
  exact ⟨⟨w1, w2⟩, ⟨i1, i2, i3, i4, i5⟩, ⟨d1, d2, d3, d4, d5⟩, ok, hp⟩

/-- The state the call finds. -/
theorem hintIn_call {p : Params} {s s1 : State} {v low u : Ptr} {c : IPoly} {f : Poly}
    (hc : hintChk p (rbs ++ wbs) wbs v low u = true) (hD : 8 ≤ D) (A : At D SL rbs wbs s s1) (h : HintIn p c f low u s) :
    WinAt (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s (sc oWN)) c ∧
      PolyIs (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s low) (f.map fun r => ofInt (lowBits p.γ₂ r)) ∧
      PolyIs (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s u) f := by
  obtain ⟨_, ⟨_, _, i3, i4, i5⟩, _, _, _, _, ht⟩ := hintChk_spec hc
  exact ⟨h.win.congr h.chal (by omega_using [ht]) (bytes_of_bytesAt (A.bytes' i3 hD)),
    ⟨A.red' i4 hD h.low.1, (A.poly' i4 hD).trans h.low.2⟩, ⟨A.red' i5 hD h.u.1, (A.poly' i5 hD).trans h.u.2⟩⟩

theorem hintPre {p : Params} {S : Nat} (hS : S + 8 ≤ D) {s s1 : State} (A : At D SL rbs wbs s s1) {v low u : Ptr} {c : IPoly} {f : Poly}
    (hc : hintChk p (rbs ++ wbs) wbs v low u = true)
    (hA : ArgsIn [.ptr v, .ptr (sc oWN), .imm p.τ, .imm p.γ₂, .ptr low, .ptr u] s s1) (h : HintIn p c f low u s) :
    (HintT0.hintContract X86_64.abi S).pre
      (s1.callEntry.withRegions [⟨pa s v, 416⟩, pR (pa s u)] [⟨pa s (sc oWN), 3232⟩, pR (pa s low)]) := by
  have hD : 8 ≤ D := by omega_using [hS]
  obtain ⟨hw, hl, hu⟩ := hintIn_call hc hD A h
  obtain ⟨_, ⟨i1, i2, _, i4, i5⟩, ⟨d1, d2, d3, d4, d5⟩, _, hg, ht0, ht⟩ := hintChk_spec hc
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := argsIn6 hA
  have hgl := gamma2_le hg
  have hwf := ce_wfS (ws := [64, 64, 64, 64, 64, 64]) (by decide) hS (A.rsp ▸ A.L.sp)
    [⟨pa s v, 416⟩, pR (pa s u)] [⟨pa s (sc oWN), 3232⟩, pR (pa s low)]
  have hH : HintT0.HintPre (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s (sc oWN)) (pa s low) (pa s u) p.τ p.γ₂ := by
    refine ⟨ht0, by omega_using [ht], hgl.1, hgl.2, fun k hk => ?_, fun j hj => ?_, hu.1⟩
    · have hk' := hk
      rw [← h.chal.len] at hk'
      rw [hw k hk', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
      exact winOffs_le _ 256 (Nat.le_refl _) _ (List.getElem_mem hk')
    · obtain ⟨g1, _, g2, g3⟩ := HintT0.signed_low hg f[j]!
      have e : (coeffAt (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s low) j).toNat = (ofInt (lowBits p.γ₂ f[j]!)).val := by
        rw [← VG.Proof.MlDsa.Arith.polyAt_val hl.1 hj, hl.2, getElem!_pos _ j hj, Vector.getElem_map, ← getElem!_pos f j hj]
      rw [e, g1]
      exact ⟨(ofInt (lowBits p.γ₂ f[j]!)).isLt, by omega_using [g2, hgl], by omega_using [g3, hgl]⟩
  sig_pre [HintT0.hintContract, HintT0.hintSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [e1, e2, e3, e4, e5, e6, Arg.val, toNat64 (show p.τ < 2 ^ 32 by omega_using [ht]), toNat64 (gamma2_lt hg)]
  refine ⟨hwf, trivial, trivial, A.L.disj d1, A.L.disj d2, A.L.disj d3, A.L.disj d4, A.L.disj d5, A.ret i1 hD, A.ret i2 hD, A.ret i4 hD, ?_,
    A.L.nwp i1, A.L.nwp i2, A.L.nwp i4, A.L.nwp i5, hH⟩
  refine Sig.conj_cons.mpr ⟨A.ret i5 hD, conj_stk [⟨pa s v, 416⟩, ⟨pa s (sc oWN), 3232⟩, pR (pa s low), pR (pa s u)] ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨A.stk hS i1, A.stk hS i2, A.stk hS i4, A.stk hS i5⟩

/-- The call of `hintT0At`. -/
abbrev hintCall (P : Prims) (p : Params) (v low u : Ptr) : Prog isa :=
  callV P.viaSlots 8 ("vg_mldsa_hint_t0" ++ P.nsfx) P.hintT0 [.ptr v, .ptr (sc oWN), .imm p.τ, .imm p.γ₂, .ptr low, .ptr u]

theorem hintCall_ok {P : Prims} (hP : PrimsOk P D SL) {p : Params} {s : State} (L : Lay D SL rbs wbs s) {v low u : Ptr}
    {c : IPoly} {f : Poly} (hc : hintChk p (rbs ++ wbs) wbs v low u = true) (h : HintIn p c f low u s) :
    WP isa (hintCall P p v low u) s fun s' =>
      let t := HintT0.ct0 s.mem (pa s v) c
      let g := Vector.zipWith (fun ci fi => makeHint p.γ₂ (-ci) (fi + ci)) t f
      PPostB D s s' [(hwP, 1856), (low, 1024)] ∧ (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧ HintIs s'.mem (pa s low) 1 [g] ∧
      s'.gpr .rax = BitVec.ofNat 64 (hintOnes [g] + if normRq [t] < p.γ₂ then 4294967296 else 0) := by
  obtain ⟨⟨w1, w2⟩, ⟨i1, i2, i3, i4, i5⟩, _, ok, hg, _, ht⟩ := hintChk_spec hc
  have C := hP.hintT0
  have hD : 8 ≤ D := by have := C.hS; omega_using [this]
  refine WP.mono (callV_ok C.ver.1 C.nosp C.depth L.dsm ok L hP.sl.hintT0
    (fun s1 hA hm k => hintPre C.hS (At.of L hm k) hc hA h)
    (Covers.append_left (Covers.cons (L.cR i1) (L.cR i5)) (Covers.right (Covers.cons (L.cW w1) (L.cW w2)))) (Covers.cons (L.cW w1) (L.cW w2)))
    fun s' ⟨hpost, hcs, s1, hA, hm, k, s₂, hm₂, hg₂, hq⟩ => ?_
  have A := At.of L hm k
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := argsIn6 hA
  obtain ⟨hw, hl, hu⟩ := hintIn_call hc hD A h
  have hgl := gamma2_le hg
  have er : s₂.gpr .rax = s'.gpr .rax := hg₂ .rax (by decide)
  sig_post [HintT0.hintContract, HintT0.hintSig, X86_64.abi, VG.X86_64.argRegs] at hq
  simp only [e1, e2, e3, e4, e5, e6, Arg.val, hm₂, er, toNat64 (show p.τ < 2 ^ 32 by omega_using [ht]), toNat64 (gamma2_lt hg)] at hq
  obtain ⟨h1, h2, h3⟩ := hq
  have et : HintT0.ct0 (s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) (pa s v) c = HintT0.ct0 s.mem (pa s v) c := by
    unfold HintT0.ct0; rw [A.bytes' i1 hD]
  have hv := fun j hj => HintT0.hintAt_eq (p := pa s v) hg (by omega_using [ht]) h.chal hw hl hu (j := j) hj
  rw [et] at hv
  refine ⟨⟨hpost.rd, hpost.wr, hpost.bs, hpost.rsp, ?_, hpost.syms, hpost.wfr⟩, hcs, ⟨rfl, fun k hk j hj => ?_⟩, ?_⟩
  · refine Frame.trans (m₂ := s1.mem.writeW (s1.gpr .rsp - 8) (s1.unknowns 0)) ?_ (h3.mono fun r hr => ?_)
    · rw [hm, A.rsp]
      exact ((Frame.refl [⟨s.gpr .rsp - 8, 8⟩] _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)).sub fun r hr => by
        rw [List.mem_singleton] at hr; subst hr
        exact ⟨below (s.gpr .rsp) D, by simp, ret_sub hD (by have := L.dsm; omega_using [this])⟩
    · simp only [List.map_cons, List.map_nil, toR, List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append] at hr ⊢
      rcases hr with rfl | rfl
      · exact .inl (congrArg (fun a => (⟨a, 1856⟩ : Region)) (VG.Proof.MlKem.X86_64.off_add _ _ _))
      · exact .inr (.inl rfl)
  · obtain rfl : k = 0 := by omega_using [hk]
    simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero]
    rw [h1 j hj, hv j hj]
    rfl
  · rw [h2, HintT0.sumNat_ones _ hv]
    simp only [HintT0.prodsOk_iff hgl (by omega_using [ht] : p.τ ≤ 61) h.chal hw, et]

/-- It leaks the offsets of the windows, which the challenge gives. -/
theorem hintCall_tr {P : Prims} (hP : PrimsOk P D SL) {p : Params} {v low u : Ptr} (hc : hintChk p (rbs ++ wbs) wbs v low u = true) :
    RelCT isa (fun x y => LRel D SL rbs wbs x y ∧ ∃ c, (∃ f, HintIn p c f low u x) ∧ ∃ f, HintIn p c f low u y)
      (hintCall P p v low u) fun _ _ => True := by
  obtain ⟨⟨w1, w2⟩, ⟨i1, i2, i3, i4, i5⟩, _, ok, hg, _, ht⟩ := hintChk_spec hc
  have C := hP.hintT0
  have hD : 8 ≤ D := by have := C.hS; omega_using [this]
  refine callV_tr C.okMx (C.ctMx fun _ _ h => h) ok (fun _ _ h => h.1) hP.sl.hintT0
    fun x y x1 y1 ⟨R, c, ⟨_, hx⟩, ⟨_, hy⟩⟩ ⟨⟨hAx, hmx⟩, kx⟩ ⟨⟨hAy, hmy⟩, ky⟩ =>
      ⟨_, _, _, _, hintPre C.hS (At.of R.lx hmx kx) hc hAx hx, hintPre C.hS (At.of R.ly hmy ky) hc hAy hy, ?_,
        by rw [kx.2.1, kx.2.2]; exact Covers.append_left (Covers.cons (R.lx.cR i1) (R.lx.cR i5)) (Covers.right (Covers.cons (R.lx.cW w1) (R.lx.cW w2))),
        by rw [kx.2.2]; exact Covers.cons (R.lx.cW w1) (R.lx.cW w2),
        by rw [ky.2.1, ky.2.2]; exact Covers.append_left (Covers.cons (R.ly.cR i1) (R.ly.cR i5)) (Covers.right (Covers.cons (R.ly.cW w1) (R.ly.cW w2))),
        by rw [ky.2.2]; exact Covers.cons (R.ly.cW w1) (R.ly.cW w2),
        by rw [(At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp]⟩
  obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩ := argsIn6 hAx
  obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩ := argsIn6 hAy
  have Ax := At.of R.lx hmx kx
  have Ay := At.of R.ly hmy ky
  have hl : bytesAt (x1.mem.writeW (x1.gpr .rsp - 8) (x1.unknowns 0)) (pa x (sc oWN)) (4 * p.τ) =
      bytesAt (y1.mem.writeW (y1.gpr .rsp - 8) (y1.unknowns 0)) (pa y (sc oWN)) (4 * p.τ) := by
    have hx' := (hintIn_call hc hD Ax hx).1
    have hy' := (hintIn_call hc hD Ay hy).1
    rw [R.pa i2] at hx' ⊢
    exact hx'.bytes hx.chal (by omega_using [ht]) hy'
  sig_pub [Contract.mxFree, HintT0.hintContract, HintT0.hintSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hx1, hx2, hx3, hx4, hx5, hx6, hy1, hy2, hy3, hy4, hy5, hy6, Arg.val, toNat64 (show p.τ < 2 ^ 32 by omega_using [ht]), hl]
  simp only [R.pa i1, R.pa i2, R.pa i4, R.pa i5, Ax.rsp, Ay.rsp, R.rsp, and_self]

end

end VG.Proof.MlDsa.X86_64.Sign

end

end

/-!
# ML-DSA signing on x86-64: calls of the packing primitives

As `Prims.lean`, for `vg_mldsa_high_pack`, `vg_mldsa_bit_pack`,
`vg_mldsa_bit_unpack` and `vg_mldsa_hint_bit_pack` (which may leak the hint:
two runs leak the same when their hints agree, `hbpAt_tr`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sign

variable {SL : List String}

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sign
open VG.Proof.MlKem.X86_64 (Keep)
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

section
variable {D : Nat} {SL : List String} {rbs wbs : List (Reg × Nat)}

/-! ## `SimpleBitPack` -/

theorem hp_small {γ len : Nat} (hb : γ ∈ gamma2s) (hl : len = 32 * bitlen (highMax γ)) : γ < 2 ^ 32 ∧ len < 2 ^ 32 := by
  simp only [gamma2s, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl <;> subst hl <;> decide

theorem hpArgs_ok {bs : List (Reg × Nat)} {r out : Ptr} {γ len : Nat} (hb : γ < 2 ^ 32) (hl : len < 2 ^ 32)
    (hc : rwChk bs wbs r 1024 out len = true) : [Arg.ptr r, .imm γ, .ptr out, .imm len].all Arg.ok = true := by
  obtain ⟨_, _, _, _, b1, o1, b2, o2⟩ := rwChk_spec hc
  simp only [List.all_cons, List.all_nil, Arg.ok, b1, o1, b2, o2, decide_true, Bool.and_true,
    decide_eq_true hb, decide_eq_true hl]

theorem hpPre {S : Nat} (hS : S + 8 ≤ D) {s s1 : State} (A : At D SL rbs wbs s s1) {r out : Ptr} {γ len : Nat}
    (hb : γ ∈ gamma2s) (hl : len = 32 * bitlen (highMax γ)) (hc : rwChk (rbs ++ wbs) wbs r 1024 out len = true)
    (hA : ArgsIn [.ptr r, .imm γ, .ptr out, .imm len] s s1)
    (hr : Reduced s.mem (pa s r)) :
    (w1HighContract X86_64.abi S).pre (s1.callEntry.withRegions [pR (pa s r)] [⟨pa s out, len⟩]) := by
  obtain ⟨_, i1, i2, d12, _⟩ := rwChk_spec hc
  obtain ⟨e1, e2, e3, e4⟩ := argsIn4 hA
  have hD : 8 ≤ D := by omega_arith
  have hb' := hp_small hb hl
  have hwf := ce_wfS (ws := [64, 32, 64, 64]) (by decide) hS (A.rsp ▸ A.L.sp) [pR (pa s r)] [⟨pa s out, len⟩]
  sig_pre [w1HighContract, w1HighSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [e1, e2, e3, e4, Arg.val, sw32_ofNat hb'.1, toNat64 hb'.2]
  refine ⟨hwf, trivial, trivial, A.L.disj d12, A.ret i1 hD, ?_, A.L.nwp i1, A.L.nwp i2, hb, hl,
    A.red' i1 hD hr⟩
  refine Sig.conj_cons.mpr ⟨A.ret i2 hD, conj_stk [pR (pa s r), ⟨pa s out, len⟩] ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨A.stk hS i1, A.stk hS i2⟩

theorem highPackAt_ok {P : Prims} (hP : PrimsOk P D SL) {s : State} (L : Lay D SL rbs wbs s) {r out : Ptr} {γ len : Nat}
    (hb : γ ∈ gamma2s) (hl : len = 32 * bitlen (highMax γ)) (hc : rwChk (rbs ++ wbs) wbs r 1024 out len = true)
    (hr : Reduced s.mem (pa s r)) :
    WP isa (highPackAt P r γ out len) s fun s' => PPostB D s s' [(out, len)] ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      bytesAt s'.mem (pa s out) len =
        simpleBitPack ((polyAt s.mem (pa s r)).map fun c => (highBits γ c).toNat) (highMax γ) := by
  obtain ⟨w1, i1, i2, _, _⟩ := rwChk_spec hc
  have hD : 8 ≤ D := by have := hP.highPack.hS; omega_arith
  have hb' := hp_small hb hl
  refine WP.mono (callV_ok hP.highPack.ver.1 hP.highPack.nosp hP.highPack.depth L.dsm
    (hpArgs_ok hb'.1 hb'.2 hc) L hP.sl.highPack (fun s1 hA hm k => hpPre hP.highPack.hS (At.of L hm k) hb hl hc hA hr)
    (Covers.append_left (L.cR i1) (Covers.right (L.cW w1))) (L.cW w1))
    fun s' ⟨hpost, hcs, s1, hA, hm, k, s₂, hm₂, _, hq⟩ => ⟨hpost, hcs, ?_⟩
  have A := At.of L hm k
  obtain ⟨e1, e2, e3, e4⟩ := argsIn4 hA
  sig_post [w1HighContract, w1HighSig, X86_64.abi, VG.X86_64.argRegs] at hq
  simp only [e1, e2, e3, e4, Arg.val, hm₂, A.poly' i1 hD, sw32_ofNat hb'.1, toNat64 hb'.2] at hq
  exact hq

theorem highPackAt_tr {P : Prims} (hP : PrimsOk P D SL) {r out : Ptr} {γ len : Nat}
    (hb : γ ∈ gamma2s) (hl : len = 32 * bitlen (highMax γ)) (hc : rwChk (rbs ++ wbs) wbs r 1024 out len = true) :
    RelCT isa (fun x y => LRel D SL rbs wbs x y ∧ Reduced x.mem (pa x r) ∧
      Reduced y.mem (pa y r)) (highPackAt P r γ out len) fun _ _ => True := by
  obtain ⟨w1, i1, i2, _, _⟩ := rwChk_spec hc
  have hb' := hp_small hb hl
  refine callV_tr hP.highPack.okMx (hP.highPack.ctMx fun _ _ h => h) (hpArgs_ok hb'.1 hb'.2 hc) (fun _ _ h => h.1) hP.sl.highPack
    fun x y x1 y1 ⟨R, rx, ry⟩ ⟨⟨hAx, hmx⟩, kx⟩ ⟨⟨hAy, hmy⟩, ky⟩ =>
      ⟨_, _, _, _, hpPre hP.highPack.hS (At.of R.lx hmx kx) hb hl hc hAx rx,
        hpPre hP.highPack.hS (At.of R.ly hmy ky) hb hl hc hAy ry, ?_,
        by rw [kx.2.1, kx.2.2]; exact Covers.append_left (R.lx.cR i1) (Covers.right (R.lx.cW w1)),
        by rw [kx.2.2]; exact R.lx.cW w1,
        by rw [ky.2.1, ky.2.2]; exact Covers.append_left (R.ly.cR i1) (Covers.right (R.ly.cW w1)),
        by rw [ky.2.2]; exact R.ly.cW w1,
        by rw [(At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp]⟩
  obtain ⟨hx1, hx2, hx3, hx4⟩ := argsIn4 hAx
  obtain ⟨hy1, hy2, hy3, hy4⟩ := argsIn4 hAy
  sig_pub [Contract.mxFree, w1HighContract, w1HighSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hx1, hx2, hx3, hx4, hy1, hy2, hy3, hy4, Arg.val, R.pa i1, R.pa i2,
    (At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp, and_self]

/-! ## `BitPack` -/

theorem bitPackParams_lt {a b : Nat} (h : (a, b) ∈ bitPackParams) :
    a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ 32 * bitlen (a + b) < 2 ^ 32 := by
  simp only [bitPackParams, d, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem bpArgs_ok {bs : List (Reg × Nat)} {f out : Ptr} {a b len : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hl : len < 2 ^ 32)
    (hc : rwChk bs wbs f 1024 out len = true) : [Arg.ptr f, .imm a, .imm b, .ptr out, .imm len].all Arg.ok = true := by
  obtain ⟨_, _, _, _, b1, o1, b2, o2⟩ := rwChk_spec hc
  simp only [List.all_cons, List.all_nil, Arg.ok, b1, o1, b2, o2, decide_true, Bool.and_true,
    decide_eq_true ha, decide_eq_true hb, decide_eq_true hl]

/-- The coefficients of a polynomial of `R` in `[-a, b]`. -/
def InRange (m : Mem) (p : Addr) (a b : Nat) : Prop :=
  ∀ i < 256, -(a : Int) ≤ modPm (coeffAt m p i).toNat q ∧ modPm (coeffAt m p i).toNat q ≤ b

theorem bpPre {S : Nat} (hS : S + 8 ≤ D) {s s1 : State} (A : At D SL rbs wbs s s1) {f out : Ptr} {a b len : Nat}
    (hp : (a, b) ∈ bitPackParams) (hl : len = 32 * bitlen (a + b)) (hc : rwChk (rbs ++ wbs) wbs f 1024 out len = true)
    (hA : ArgsIn [.ptr f, .imm a, .imm b, .ptr out, .imm len] s s1) (hr : Reduced s.mem (pa s f))
    (hrg : InRange s.mem (pa s f) a b) :
    (bitPackContract X86_64.abi S).pre (s1.callEntry.withRegions [pR (pa s f)] [⟨pa s out, len⟩]) := by
  obtain ⟨_, i1, i2, d12, _⟩ := rwChk_spec hc
  obtain ⟨e1, e2, e3, e4, e5⟩ := argsIn5 hA
  have hD : 8 ≤ D := by omega_arith
  obtain ⟨ha', hb', hl'⟩ := bitPackParams_lt hp
  rw [← hl] at hl'
  have hwf := ce_wfS (ws := [64, 32, 32, 64, 64]) (by decide) hS (A.rsp ▸ A.L.sp) [pR (pa s f)] [⟨pa s out, len⟩]
  sig_pre [bitPackContract, bitPackSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [e1, e2, e3, e4, e5, Arg.val, sw32_ofNat ha', sw32_ofNat hb', toNat64 hl']
  refine ⟨hwf, trivial, trivial, A.L.disj d12, A.ret i1 hD, ?_, A.L.nwp i1, A.L.nwp i2, hp, hl, A.red' i1 hD hr,
    fun i hi => by rw [A.coeff' i1 hD hi]; exact hrg i hi⟩
  refine Sig.conj_cons.mpr ⟨A.ret i2 hD, conj_stk [pR (pa s f), ⟨pa s out, len⟩] ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨A.stk hS i1, A.stk hS i2⟩

theorem bpAt_ok {P : Prims} (hP : PrimsOk P D SL) {s : State} (L : Lay D SL rbs wbs s) {f out : Ptr} {a b len : Nat}
    (hp : (a, b) ∈ bitPackParams) (hl : len = 32 * bitlen (a + b)) (hc : rwChk (rbs ++ wbs) wbs f 1024 out len = true)
    (hr : Reduced s.mem (pa s f)) (hrg : InRange s.mem (pa s f) a b) :
    WP isa (bitPackAt P f a b out len) s fun s' => PPostB D s s' [(out, len)] ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      bytesAt s'.mem (pa s out) len = bitPack ((polyAt s.mem (pa s f)).map fun c => modPm c.val q) a b := by
  obtain ⟨w1, i1, i2, _, _⟩ := rwChk_spec hc
  have hD : 8 ≤ D := by have := hP.bitPack.hS; omega_arith
  obtain ⟨ha', hb', hl'⟩ := bitPackParams_lt hp
  rw [← hl] at hl'
  refine WP.mono (callV_ok hP.bitPack.ver.1 hP.bitPack.nosp hP.bitPack.depth L.dsm (bpArgs_ok ha' hb' hl' hc) L hP.sl.bitPack
    (fun s1 hA hm k => bpPre hP.bitPack.hS (At.of L hm k) hp hl hc hA hr hrg)
    (Covers.append_left (L.cR i1) (Covers.right (L.cW w1))) (L.cW w1))
    fun s' ⟨hpost, hcs, s1, hA, hm, k, s₂, hm₂, _, hq⟩ => ⟨hpost, hcs, ?_⟩
  have A := At.of L hm k
  obtain ⟨e1, e2, e3, e4, e5⟩ := argsIn5 hA
  sig_post [bitPackContract, bitPackSig, X86_64.abi, VG.X86_64.argRegs] at hq
  simp only [e1, e2, e3, e4, e5, Arg.val, hm₂, A.poly' i1 hD, sw32_ofNat ha', sw32_ofNat hb', toNat64 hl'] at hq
  exact hq

theorem bpAt_tr {P : Prims} (hP : PrimsOk P D SL) {f out : Ptr} {a b len : Nat}
    (hp : (a, b) ∈ bitPackParams) (hl : len = 32 * bitlen (a + b)) (hc : rwChk (rbs ++ wbs) wbs f 1024 out len = true) :
    RelCT isa (fun x y => LRel D SL rbs wbs x y ∧ (Reduced x.mem (pa x f) ∧ InRange x.mem (pa x f) a b) ∧
      (Reduced y.mem (pa y f) ∧ InRange y.mem (pa y f) a b)) (bitPackAt P f a b out len) fun _ _ => True := by
  obtain ⟨w1, i1, i2, _, _⟩ := rwChk_spec hc
  obtain ⟨ha', hb', hl'⟩ := bitPackParams_lt hp
  rw [← hl] at hl'
  refine callV_tr hP.bitPack.okMx (hP.bitPack.ctMx fun _ _ h => h) (bpArgs_ok ha' hb' hl' hc) (fun _ _ h => h.1) hP.sl.bitPack
    fun x y x1 y1 ⟨R, ⟨rx, gx⟩, ⟨ry, gy⟩⟩ ⟨⟨hAx, hmx⟩, kx⟩ ⟨⟨hAy, hmy⟩, ky⟩ =>
      ⟨_, _, _, _, bpPre hP.bitPack.hS (At.of R.lx hmx kx) hp hl hc hAx rx gx,
        bpPre hP.bitPack.hS (At.of R.ly hmy ky) hp hl hc hAy ry gy, ?_,
        by rw [kx.2.1, kx.2.2]; exact Covers.append_left (R.lx.cR i1) (Covers.right (R.lx.cW w1)),
        by rw [kx.2.2]; exact R.lx.cW w1,
        by rw [ky.2.1, ky.2.2]; exact Covers.append_left (R.ly.cR i1) (Covers.right (R.ly.cW w1)),
        by rw [ky.2.2]; exact R.ly.cW w1,
        by rw [(At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp]⟩
  obtain ⟨hx1, hx2, hx3, hx4, hx5⟩ := argsIn5 hAx
  obtain ⟨hy1, hy2, hy3, hy4, hy5⟩ := argsIn5 hAy
  sig_pub [Contract.mxFree, bitPackContract, bitPackSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hx1, hx2, hx3, hx4, hx5, hy1, hy2, hy3, hy4, hy5, Arg.val, R.pa i1, R.pa i2,
    (At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp, and_self]

/-! ## `BitUnpack` -/

theorem bupArgs_ok {bs : List (Reg × Nat)} {v f : Ptr} {a b len : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hl : len < 2 ^ 32)
    (hc : rwChk bs wbs v len f 1024 = true) : [Arg.ptr v, .imm len, .imm a, .imm b, .ptr f].all Arg.ok = true := by
  obtain ⟨_, _, _, _, b1, o1, b2, o2⟩ := rwChk_spec hc
  simp only [List.all_cons, List.all_nil, Arg.ok, b1, o1, b2, o2, decide_true, Bool.and_true,
    decide_eq_true ha, decide_eq_true hb, decide_eq_true hl]

theorem bupPre {S : Nat} (hS : S + 8 ≤ D) {s s1 : State} (A : At D SL rbs wbs s s1) {v f : Ptr} {a b len : Nat}
    (hp : (a, b) ∈ bitPackParams) (hl : len = 32 * bitlen (a + b)) (hc : rwChk (rbs ++ wbs) wbs v len f 1024 = true)
    (hA : ArgsIn [.ptr v, .imm len, .imm a, .imm b, .ptr f] s s1) :
    (bitUnpackContract X86_64.abi S).pre (s1.callEntry.withRegions [⟨pa s v, len⟩] [pR (pa s f)]) := by
  obtain ⟨_, i1, i2, d12, _⟩ := rwChk_spec hc
  obtain ⟨e1, e2, e3, e4, e5⟩ := argsIn5 hA
  have hD : 8 ≤ D := by omega_arith
  obtain ⟨ha', hb', hl'⟩ := bitPackParams_lt hp
  rw [← hl] at hl'
  have hwf := ce_wfS (ws := [64, 64, 32, 32, 64]) (by decide) hS (A.rsp ▸ A.L.sp) [⟨pa s v, len⟩] [pR (pa s f)]
  sig_pre [bitUnpackContract, bitUnpackSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [e1, e2, e3, e4, e5, Arg.val, sw32_ofNat ha', sw32_ofNat hb', toNat64 hl']
  refine ⟨hwf, trivial, trivial, A.L.disj d12, A.ret i1 hD, ?_, A.L.nwp i1, A.L.nwp i2, hp, hl⟩
  refine Sig.conj_cons.mpr ⟨A.ret i2 hD, conj_stk [⟨pa s v, len⟩, pR (pa s f)] ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨A.stk hS i1, A.stk hS i2⟩

theorem bupAt_ok {P : Prims} (hP : PrimsOk P D SL) {s : State} (L : Lay D SL rbs wbs s) {v f : Ptr} {a b len : Nat}
    (hp : (a, b) ∈ bitPackParams) (hl : len = 32 * bitlen (a + b)) (hc : rwChk (rbs ++ wbs) wbs v len f 1024 = true) :
    WP isa (bitUnpackAt P v len a b f) s fun s' => PPostB D s s' [(f, 1024)] ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      PolyIs s'.mem (pa s f) (toRq (bitUnpack (bytesAt s.mem (pa s v) len) a b)) := by
  obtain ⟨w1, i1, i2, _, _⟩ := rwChk_spec hc
  have hD : 8 ≤ D := by have := hP.bitUnpack.hS; omega_arith
  obtain ⟨ha', hb', hl'⟩ := bitPackParams_lt hp
  rw [← hl] at hl'
  refine WP.mono (callV_ok hP.bitUnpack.ver.1 hP.bitUnpack.nosp hP.bitUnpack.depth L.dsm (bupArgs_ok ha' hb' hl' hc) L hP.sl.bitUnpack
    (fun s1 hA hm k => bupPre hP.bitUnpack.hS (At.of L hm k) hp hl hc hA)
    (Covers.append_left (L.cR i1) (Covers.right (L.cW w1))) (L.cW w1))
    fun s' ⟨hpost, hcs, s1, hA, hm, k, s₂, hm₂, _, hq⟩ => ⟨hpost, hcs, ?_⟩
  have A := At.of L hm k
  obtain ⟨e1, e2, e3, e4, e5⟩ := argsIn5 hA
  sig_post [bitUnpackContract, bitUnpackSig, X86_64.abi, VG.X86_64.argRegs] at hq
  simp only [e1, e2, e3, e4, e5, Arg.val, hm₂, A.bytes' i1 hD, sw32_ofNat ha', sw32_ofNat hb', toNat64 hl'] at hq
  exact hq

theorem bupAt_tr {P : Prims} (hP : PrimsOk P D SL) {v f : Ptr} {a b len : Nat}
    (hp : (a, b) ∈ bitPackParams) (hl : len = 32 * bitlen (a + b)) (hc : rwChk (rbs ++ wbs) wbs v len f 1024 = true) :
    RelCT isa (LRel D SL rbs wbs) (bitUnpackAt P v len a b f) fun _ _ => True := by
  obtain ⟨w1, i1, i2, _, _⟩ := rwChk_spec hc
  obtain ⟨ha', hb', hl'⟩ := bitPackParams_lt hp
  rw [← hl] at hl'
  refine callV_tr hP.bitUnpack.okMx (hP.bitUnpack.ctMx fun _ _ h => h) (bupArgs_ok ha' hb' hl' hc) (fun _ _ h => h) hP.sl.bitUnpack
    fun x y x1 y1 R ⟨⟨hAx, hmx⟩, kx⟩ ⟨⟨hAy, hmy⟩, ky⟩ =>
      ⟨_, _, _, _, bupPre hP.bitUnpack.hS (At.of R.lx hmx kx) hp hl hc hAx,
        bupPre hP.bitUnpack.hS (At.of R.ly hmy ky) hp hl hc hAy, ?_,
        by rw [kx.2.1, kx.2.2]; exact Covers.append_left (R.lx.cR i1) (Covers.right (R.lx.cW w1)),
        by rw [kx.2.2]; exact R.lx.cW w1,
        by rw [ky.2.1, ky.2.2]; exact Covers.append_left (R.ly.cR i1) (Covers.right (R.ly.cW w1)),
        by rw [ky.2.2]; exact R.ly.cW w1,
        by rw [(At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp]⟩
  obtain ⟨hx1, hx2, hx3, hx4, hx5⟩ := argsIn5 hAx
  obtain ⟨hy1, hy2, hy3, hy4, hy5⟩ := argsIn5 hAy
  sig_pub [Contract.mxFree, bitUnpackContract, bitUnpackSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hx1, hx2, hx3, hx4, hx5, hy1, hy2, hy3, hy4, hy5, Arg.val, R.pa i1, R.pa i2,
    (At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp, and_self]

/-! ## `HintBitPack` -/

theorem hbpArgs_ok {bs : List (Reg × Nat)} {h y : Ptr} {hlen ω len : Nat} (h1 : hlen < 2 ^ 32) (h2 : ω < 2 ^ 32) (h3 : len < 2 ^ 32)
    (hc : rwChk bs wbs h (hlen * 4) y len = true) :
    [Arg.ptr h, .imm hlen, .imm ω, .ptr y, .imm len].all Arg.ok = true := by
  obtain ⟨_, _, _, _, b1, o1, b2, o2⟩ := rwChk_spec hc
  simp only [List.all_cons, List.all_nil, Arg.ok, b1, o1, b2, o2, decide_true, Bool.and_true,
    decide_eq_true h1, decide_eq_true h2, decide_eq_true h3]

theorem hintParams_lt {ω k : Nat} (h : (ω, k) ∈ hintParams) : ω < 2 ^ 32 ∧ ω + k < 2 ^ 32 ∧ 256 * k < 2 ^ 32 := by
  simp only [hintParams, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem hbpPre {S : Nat} (hS : S + 8 ≤ D) {s s1 : State} (A : At D SL rbs wbs s s1) {h y : Ptr} {ω k : Nat}
    (hp : (ω, k) ∈ hintParams) (hc : rwChk (rbs ++ wbs) wbs h (256 * k * 4) y (ω + k) = true)
    (hA : ArgsIn [.ptr h, .imm (256 * k), .imm ω, .ptr y, .imm (ω + k)] s s1)
    (hones : hintOnes (hintAt s.mem (pa s h) k) ≤ ω) :
    (hintBitPackContract X86_64.abi S).pre
      (s1.callEntry.withRegions [⟨pa s h, 256 * k * 4⟩] [⟨pa s y, ω + k⟩]) := by
  obtain ⟨_, i1, i2, d12, _⟩ := rwChk_spec hc
  obtain ⟨e1, e2, e3, e4, e5⟩ := argsIn5 hA
  have hD : 8 ≤ D := by omega_arith
  obtain ⟨h1, h2, h3⟩ := hintParams_lt hp
  have hwf := ce_wfS (ws := [64, 64, 32, 64, 64]) (by decide) hS (A.rsp ▸ A.L.sp) [⟨pa s h, 256 * k * 4⟩]
    [⟨pa s y, ω + k⟩]
  have ek : ω + k - ω = k := by omega_arith
  have i1' : inB (rbs ++ wbs) h (1024 * k) = true := by rw [show 1024 * k = 256 * k * 4 by omega_arith]; exact i1
  sig_pre [hintBitPackContract, hintBitPackSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [e1, e2, e3, e4, e5, Arg.val, sw32_ofNat h1, toNat64 h2, toNat64 h3, ek]
  refine ⟨hwf, trivial, trivial, A.L.disj d12, A.ret i1 hD, ?_, A.L.nwp i1, A.L.nwp i2, hp, by omega_arith, trivial,
    by rw [A.hint i1' hD]; exact hones⟩
  refine Sig.conj_cons.mpr ⟨A.ret i2 hD, conj_stk [⟨pa s h, 256 * k * 4⟩, ⟨pa s y, ω + k⟩] ?_⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨A.stk hS i1, A.stk hS i2⟩

theorem hbpAt_ok {P : Prims} (hP : PrimsOk P D SL) {s : State} (L : Lay D SL rbs wbs s) {h y : Ptr} {ω k : Nat}
    (hp : (ω, k) ∈ hintParams) (hc : rwChk (rbs ++ wbs) wbs h (256 * k * 4) y (ω + k) = true)
    (hones : hintOnes (hintAt s.mem (pa s h) k) ≤ ω) :
    WP isa (hintBitPackAt P h (256 * k) ω y (ω + k)) s fun s' => PPostB D s s' [(y, ω + k)] ∧
      (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      bytesAt s'.mem (pa s y) (ω + k) = hintBitPack ω k (hintAt s.mem (pa s h) k) := by
  obtain ⟨w1, i1, i2, _, _⟩ := rwChk_spec hc
  have hD : 8 ≤ D := by have := hP.hintBitPack.hS; omega_arith
  obtain ⟨h1, h2, h3⟩ := hintParams_lt hp
  have ek : ω + k - ω = k := by omega_arith
  have i1' : inB (rbs ++ wbs) h (1024 * k) = true := by rw [show 1024 * k = 256 * k * 4 by omega_arith]; exact i1
  refine WP.mono (callP_ok hP.hintBitPack.ver.1 hP.hintBitPack.nosp hP.hintBitPack.depth L.dsm
    (hbpArgs_ok h3 h1 h2 hc) (fun s1 hA hm k => hbpPre hP.hintBitPack.hS (At.of L hm k) hp hc hA hones)
    (Covers.append_left (L.cR i1) (Covers.right (L.cW w1))) (L.cW w1))
    fun s' ⟨hpost, hcs, s1, hA, hm, k', s₂, hm₂, _, hq⟩ => ⟨hpost, hcs, ?_⟩
  have A := At.of L hm k'
  obtain ⟨e1, e2, e3, e4, e5⟩ := argsIn5 hA
  sig_post [hintBitPackContract, hintBitPackSig, X86_64.abi, VG.X86_64.argRegs] at hq
  simp only [e1, e3, e4, e5, Arg.val, hm₂, sw32_ofNat h1, toNat64 h2, ek, A.hint i1' hD] at hq
  exact hq

/-- Two runs leak the same when their hints (as the `u32`s at `h`) agree. -/
theorem hbpAt_tr {P : Prims} (hP : PrimsOk P D SL) {h y : Ptr} {ω k : Nat} (hp : (ω, k) ∈ hintParams)
    (hc : rwChk (rbs ++ wbs) wbs h (256 * k * 4) y (ω + k) = true) :
    RelCT isa (fun x z => LRel D SL rbs wbs x z ∧ hintOnes (hintAt x.mem (pa x h) k) ≤ ω ∧
      hintOnes (hintAt z.mem (pa z h) k) ≤ ω ∧
      (List.range (256 * k)).map (fun i => (coeffAt x.mem (pa x h) i).toNat) =
        (List.range (256 * k)).map (fun i => (coeffAt z.mem (pa z h) i).toNat))
      (hintBitPackAt P h (256 * k) ω y (ω + k)) fun _ _ => True := by
  obtain ⟨w1, i1, i2, _, _⟩ := rwChk_spec hc
  have hD : 8 ≤ D := by have := hP.hintBitPack.hS; omega_arith
  obtain ⟨h1, h2, h3⟩ := hintParams_lt hp
  refine callP_tr hP.hintBitPack.okMx (hP.hintBitPack.ctMx fun _ _ h => h) (hbpArgs_ok h3 h1 h2 hc)
    fun x z x1 z1 ⟨R, ox, oz, hl⟩ ⟨⟨hAx, hmx⟩, kx⟩ ⟨⟨hAz, hmz⟩, kz⟩ =>
      ⟨_, _, _, _, hbpPre hP.hintBitPack.hS (At.of R.lx hmx kx) hp hc hAx ox,
        hbpPre hP.hintBitPack.hS (At.of R.ly hmz kz) hp hc hAz oz, ?_,
        by rw [kx.2.1, kx.2.2]; exact Covers.append_left (R.lx.cR i1) (Covers.right (R.lx.cW w1)),
        by rw [kx.2.2]; exact R.lx.cW w1,
        by rw [kz.2.1, kz.2.2]; exact Covers.append_left (R.ly.cR i1) (Covers.right (R.ly.cW w1)),
        by rw [kz.2.2]; exact R.ly.cW w1,
        by rw [(At.of R.lx hmx kx).rsp, (At.of R.ly hmz kz).rsp, R.rsp]⟩
  obtain ⟨hx1, hx2, hx3, hx4, hx5⟩ := argsIn5 hAx
  obtain ⟨hz1, hz2, hz3, hz4, hz5⟩ := argsIn5 hAz
  have Ax := At.of R.lx hmx kx
  have Az := At.of R.ly hmz kz
  sig_pub [Contract.mxFree, hintBitPackContract, hintBitPackSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hx1, hx2, hx3, hx4, hx5, hz1, hz2, hz3, hz4, hz5, Arg.val, toNat64 h3, Ax.coeffs (len := 256 * k) i1 hD,
    Az.coeffs (len := 256 * k) i1 hD, hl]
  simp only [Ax.rsp, Az.rsp, R.rsp, R.pa i1, R.pa i2, and_self]

end

end VG.Proof.MlDsa.X86_64.Sign

end

end

/-!
# ML-DSA signing on x86-64: the private key and `ρ″`

Once `Â` is sampled (`IM`), the tables of `s₁[r]` and `s₂[i]` in their slots
(`ID`), and `ρ″ = H(K ‖ rnd ‖ μ, 64)` at `MS` (`decode_ok`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sign

variable {SL : List String}

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sign
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

section
variable (p : Params)

/-- The slots of the tables of `s₁` and `s₂`. -/
abbrev s1Base : Nat := 1 + 2 * p.k + 2 * p.ℓ
abbrev s2Base : Nat := 1 + 2 * p.k + 3 * p.ℓ

/-- `ŝ₁[r]`, `ŝ₂[i]` and `t̂₀[i]`, and the encodings of `s₁[r]` and `s₂[i]`, of the function
entered in `σ`. -/
abbrev S1v (σ : State) (r : Nat) : Poly := s1F p (skOf p σ) r
abbrev S2v (σ : State) (i : Nat) : Poly := s2F p (skOf p σ) i
abbrev S1b (σ : State) (r : Nat) : List Byte := ((skOf p σ).drop (128 + lenS p * r)).take (lenS p)
abbrev S2b (σ : State) (i : Nat) : List Byte := ((skOf p σ).drop (128 + lenS p * p.ℓ + lenS p * i)).take (lenS p)
abbrev T0v (σ : State) (i : Nat) : Poly := t0F p (skOf p σ) i

/-- `ρ″ = H(K ‖ rnd ‖ μ, 64)`. -/
abbrev rppOf (σ : State) : List Byte := H (((skOf p σ).drop 32).take 32 ++ rndOf σ ++ muOf σ) 64

end

/-! ## `Â` -/

/-- `Â` sampled within `maxBounds`: in its slots without the flag, and in the key's rows with it. -/
structure IM (p : Params) (D : Nat) (SL : List String) (σ s : State) : Prop where
  st : St p D SL σ s
  ok : ∀ e < p.k * p.ℓ, (rejNTTPoly maxBounds.rejNTT (seedE p σ e)).isSome
  A : σ.gpr .r9 = 0 → Fam s (aBase p) (p.k * p.ℓ) (aVal p σ)
  K : σ.gpr .r9 ≠ 0 → ∀ i < p.k, ∀ j < p.ℓ,
    PolyIs s.mem (pa s (rowP p i (1 + j))) (aF maxBounds.rejNTT (rhoOf p σ) i j)

/-- The rows of a matrix key. -/
abbrev rowsP (p : Params) : Ptr := (.r13, matrixKeyRows p.skLen)

def imChk (p : Params) (ws : List (Ptr × Nat)) : Bool :=
  stChk p ws && famChk (sgBF p) ws (aBase p) (p.k * p.ℓ) &&
    keepB (sgRP p ++ sgW p) ws (rowsP p) (1024 * ((p.ℓ + 1) * p.k))

theorem keepB_row {p : Params} {ws : List (Ptr × Nat)}
    (h : keepB (sgRP p ++ sgW p) ws (rowsP p) (1024 * ((p.ℓ + 1) * p.k)) = true) {r i : Nat} (hr : r < p.k)
    (hi : i < p.ℓ + 1) : keepB (sgRP p ++ sgW p) ws (rowP p r i) 1024 = true := by
  have hm : (p.ℓ + 1) * r + (p.ℓ + 1) ≤ (p.ℓ + 1) * p.k := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hr
  exact keepB_sub h (Nat.le_add_right _ _) (by omega_using [hm, hi])

theorem IM.step {p : Params} {D : Nat} {σ s s' : State} (h : IM p D SL σ s) {ws : List (Ptr × Nat)}
    (hP : PPostB D s s' ws) (hc : imChk p ws = true) : IM p D SL σ s' := by
  simp only [imChk, Bool.and_eq_true] at hc
  exact ⟨h.st.step hP hc.1.1, h.ok, fun h9 => Fam.keep (h.st.layF h9) hP hc.1.2 (h.A h9),
    fun h9 i hi j hj => (h.st.layK h9).keepPoly hP (keepB_row hc.2 hi (by omega_using [hj])) (h.K h9 i hi j hj)⟩

/-! ## The private key -/

/-- The table of the polynomial of `η` with the encoding `l`, in slot `j`. -/
abbrev TabAt (SL : List String) (s : State) (η j : Nat) (l : List Byte) : Prop :=
  Half.TabOf (tabSL SL) s.mem (pa s (pS j)) η l

/-- Such tables of `g 0`, …, `g (m - 1)` in the slots from `b`. -/
def TFam (SL : List String) (s : State) (η b m : Nat) (g : Nat → List Byte) : Prop := ∀ j < m, TabAt SL s η (b + j) (g j)

theorem TFam.keep {D η : Nat} {SL : List String} {rbs wbs : List (Reg × Nat)} {s s' : State} (L : Lay D SL rbs wbs s)
    {ws : List (Ptr × Nat)} (hP : PPostB D s s' ws) {b m : Nat} {g : Nat → List Byte}
    (hc : famChk (rbs ++ wbs) ws b m = true) (h : TFam SL s η b m g) : TFam SL s' η b m g := fun j hj => by
  have hk := L.keepBytes hP (famChk_one hc hj)
  show Half.TabOf _ s'.mem (pa s' (pS (b + j))) _ _
  rw [hP.pa (keepB_cs (famChk_one hc hj))] at hk ⊢
  exact (h j hj).congr (bytes_of_bytesAt hk)

theorem TFam.snoc {SL : List String} {s : State} {η b m : Nat} {g : Nat → List Byte} (h : TFam SL s η b m g) (h' : TabAt SL s η (b + m) (g m)) :
    TFam SL s η b (m + 1) g := fun j hj => by
  rcases (by omega_using [hj] : j < m ∨ j = m) with hj | rfl
  exacts [h j hj, h']

/-- `Â`, and the first `a` tables of `s₁` and `b` of `s₂`. -/
structure ID (p : Params) (D : Nat) (SL : List String) (σ : State) (a b : Nat) (s : State) : Prop where
  im : IM p D SL σ s
  s1 : TFam SL s p.η (s1Base p) a (S1b p σ)
  s2 : TFam SL s p.η (s2Base p) b (S2b p σ)

def idChk (p : Params) (ws : List (Ptr × Nat)) (a b : Nat) : Bool :=
  imChk p ws && famChk (sgB p) ws (s1Base p) a && famChk (sgB p) ws (s2Base p) b

theorem ID.step {p : Params} {D : Nat} {σ s s' : State} {a b : Nat} (h : ID p D SL σ a b s)
    {ws : List (Ptr × Nat)} (hP : PPostB D s s' ws) (hc : idChk p ws a b = true) : ID p D SL σ a b s' := by
  simp only [idChk, Bool.and_eq_true] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  have L := h.im.st.lay
  exact ⟨h.im.step hP h1, TFam.keep L hP h2 h.s1, TFam.keep L hP h3 h.s2⟩

theorem pS_bases (j : Nat) : (pS j).1 ∈ bases := List.mem_cons_self ..

theorem sc_bases (o : Nat) : (sc o).1 ∈ bases := List.mem_cons_self ..

theorem pa_add (s : State) (r : Reg) (a b : Nat) : pa s (r, a) + BitVec.ofNat 64 b = pa s (r, a + b) :=
  VG.Proof.MlKem.X86_64.off_add _ _ _

theorem sk_slice {p : Params} {D : Nat} {σ s : State} (h : St p D SL σ s) {o len : Nat} (hk : o + len ≤ p.skLen) :
    bytesAt s.mem (pa s (.r13, o)) len = ((skOf p σ).drop o).take len := by
  rw [← h.sk, VG.Proof.MlKem.bytesAt_slice _ _ hk, pa_add, Nat.zero_add]

/-- What a table of the `sLen p` bytes at `src` in slot `j` needs of the layout. -/
def tbChk (p : Params) (a b : Nat) (src : Ptr) (j : Nat) : Bool :=
  tabChk p.η (sgB p) (sgW p) src (pS j) && idChk p [(pS j, 1024)] a b

/-- What `decode` needs of the layout. -/
def dChk (p : Params) : Bool :=
  (List.range p.ℓ).all (fun r => tbChk p r 0 (.r13, skS1 p r) (s1Base p + r) &&
      decide (skS1 p r + sLen p ≤ p.skLen)) &&
    (List.range p.k).all (fun i => tbChk p p.ℓ i (.r13, skS2 p i) (s2Base p + i) &&
      decide (skS2 p i + sLen p ≤ p.skLen)) &&
    (List.range p.k).all (fun i => decide (skT0 p i + 416 ≤ p.skLen)) &&
    shakeChk (sgB p) (sgW p) [((.r13, 32), 32), (sc oRND, 32), ((.r12, 0), 64)] (sc oMS) 64 &&
    idChk p [(sc 0, 200), (sc 200, 640), (sc oMS, 64)] p.ℓ p.k && inB (sgB p) (sc oMS) 64 &&
    decide (p.η = 2 ∨ p.η = 4) && decide (64 ≤ p.skLen)

theorem dChk_ok {p : Params} (h : Ok3 p) : dChk p = true := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

/-- Decoded: `Â`, the tables of `s₁` and `s₂`, and `ρ″` at `MS`. -/
structure IK (p : Params) (D : Nat) (SL : List String) (σ s : State) : Prop where
  d : ID p D SL σ p.ℓ p.k s
  rpp : bytesAt s.mem (pa s (sc oMS)) 64 = rppOf p σ

theorem dChk_spec {p : Params} (hc : dChk p = true) :
    (∀ r < p.ℓ, tbChk p r 0 (.r13, skS1 p r) (s1Base p + r) = true ∧ skS1 p r + sLen p ≤ p.skLen) ∧
    (∀ i < p.k, tbChk p p.ℓ i (.r13, skS2 p i) (s2Base p + i) = true ∧ skS2 p i + sLen p ≤ p.skLen) ∧
    (∀ i < p.k, skT0 p i + 416 ≤ p.skLen) ∧
    shakeChk (sgB p) (sgW p) [((.r13, 32), 32), (sc oRND, 32), ((.r12, 0), 64)] (sc oMS) 64 = true ∧
    idChk p [(sc 0, 200), (sc 200, 640), (sc oMS, 64)] p.ℓ p.k = true ∧ inB (sgB p) (sc oMS) 64 = true ∧
    (p.η = 2 ∨ p.η = 4) ∧ 64 ≤ p.skLen := by
  simp only [dChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hη⟩, hsk⟩ := hc
  exact ⟨h1, h2, h3, h4, h5, h6, hη, hsk⟩

theorem sLen_eq (p : Params) : sLen p = 32 * bitlen (p.η + p.η) := by rw [← Nat.two_mul]

section
variable {P : Prims} {D : Nat} {SL : List String} (hP : PrimsOk P D SL) {p : Params} (hdot : DotSl P p SL) (hc : dChk p = true) {σ : State}
include hP hdot hc

theorem tab_ok {a b : Nat} {src : Ptr} {j : Nat} (ht : tbChk p a b src j = true) {s : State} (h : ID p D SL σ a b s) :
    WP isa (smallTableAt P p.η src (pS j)) s fun s' =>
      ID p D SL σ a b s' ∧ TabAt SL s' p.η j (bytesAt s.mem (pa s src) (sLen p)) := by
  simp only [tbChk, Bool.and_eq_true] at ht
  refine WP.mono (tabAt_ok (hP.smallTable p.η (dChk_spec hc).2.2.2.2.2.2.1) h.im.st.lay hdot.tab ht.1) fun s' ⟨hP', _, hq⟩ =>
    ⟨h.step hP' ht.2, ?_⟩
  show Half.TabOf _ s'.mem (pa s' (pS j)) _ _
  rw [hP'.pa (pS_bases j), sLen_eq]
  exact hq

theorem decS1_ok {r : Nat} (hr : r < p.ℓ) {s : State} (hs : ID p D SL σ r 0 s) :
    WP isa (decS1 P p r) s (ID p D SL σ (r + 1) 0) := by
  obtain ⟨c, ck⟩ := (dChk_spec hc).1 r hr
  refine WP.mono (tab_ok hP hdot hc c hs) fun s' ⟨I', hq⟩ => ⟨I'.im, TFam.snoc I'.s1 ?_, I'.s2⟩
  rw [sk_slice hs.im.st ck] at hq
  exact hq

theorem decS2_ok {i : Nat} (hi : i < p.k) {s : State} (hs : ID p D SL σ p.ℓ i s) :
    WP isa (decS2 P p i) s (ID p D SL σ p.ℓ (i + 1)) := by
  obtain ⟨c, ck⟩ := (dChk_spec hc).2.1 i hi
  refine WP.mono (tab_ok hP hdot hc c hs) fun s' ⟨I', hq⟩ => ⟨I'.im, I'.s1, TFam.snoc I'.s2 ?_⟩
  rw [sk_slice hs.im.st ck] at hq
  exact hq

omit hdot in
theorem rpp_ok {s : State} (hs : ID p D SL σ p.ℓ p.k s) : WP isa (rpp P) s (IK p D SL σ) := by
  unfold rpp
  obtain ⟨_, _, _, h4, h5, _, _, hsk⟩ := dChk_spec hc
  refine WP.mono (shake_ok hP.kok (sgB_bases p) hP.hD h4 hs.im.st.lay) fun s4 ⟨hP4, _, hb⟩ =>
    ⟨hs.step hP4 h5, ?_⟩
  rw [hP4.pa (by decide), hb]
  simp only [pieces, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [sk_slice hs.im.st (o := 32) (len := 32) (by omega_using [hsk]), hs.im.st.rnd, hs.im.st.mu, ← List.append_assoc]

end

/-! ## The rows of a matrix key -/

/-- What reading the flag and the key's rows needs of the layout. -/
def pkChk (p : Params) : Bool :=
  inB (sgB p) (sc oFL) 8 && stChk p [] && decide (matrixSecretKeyBytes p < 2 ^ 32 ∧ scrLen p < 2 ^ 32 ∧ p.sigLen < 2 ^ 32)

theorem pkChk_ok {p : Params} (h : Ok3 p) : pkChk p = true := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

theorem pkChk_spec {p : Params} (hc : pkChk p = true) :
    inB (sgB p) (sc oFL) 8 = true ∧ stChk p [] = true ∧ matrixSecretKeyBytes p < 2 ^ 32 ∧ scrLen p < 2 ^ 32 ∧ p.sigLen < 2 ^ 32 := by
  simp only [pkChk, Bool.and_eq_true (_ && _), Bool.and_eq_true (inB _ _ _), decide_eq_true_eq] at hc
  exact ⟨hc.1.1, hc.1.2, hc.2⟩

/-- Polynomial `i` of row `r` of the matrix key of the function entered in `σ`. -/
abbrev keyP (p : Params) (σ : State) (r i : Nat) : Addr :=
  σ.gpr .rdi + BitVec.ofNat 64 (matrixKeyRows p.skLen + 1024 * ((p.ℓ + 1) * r + i))

/-- What the key's rows hold. -/
theorem KeyRows.polys {p : Params} {σ : State} (h : KeyRows p σ) :
    (∀ r < p.k, PolyIs σ.mem (keyP p σ r 0) (T0v p σ r)) ∧
    ∀ r < p.k, ∀ c < p.ℓ, (rejNTTPoly maxBounds.rejNTT (aSeed (rhoOf p σ) r c)).isSome ∧
      PolyIs σ.mem (keyP p σ r (1 + c)) (aF maxBounds.rejNTT (rhoOf p σ) r c) := by
  obtain ⟨A, hA, hR⟩ := MatrixKey.rows_of h
  have e : ∀ r i, keyP p σ r i = σ.gpr .rdi + BitVec.ofNat 64 (matrixKeyRows p.skLen) +
      BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * r + i)) := fun r i => by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  refine ⟨fun r hr => ?_, fun r hr c hc => ?_⟩
  · have h0 := (hR r hr).1
    dsimp only at h0
    rw [MatrixKey.secret_poly p _ hr] at h0
    rw [e]; exact h0
  · have hs : rejNTTPoly maxBounds.rejNTT (aSeed (rhoOf p σ) r c) = some (A r c) := hA r hr c hc
    refine ⟨by rw [hs]; rfl, ?_⟩
    rw [e, ← Nat.add_assoc, aF, hs]; exact (hR r hr).2 c hc

/-- The key's rows are unchanged since entry. -/
theorem St.polyK {p : Params} {D : Nat} {σ s : State} (h : St p D SL σ s) (hpre : (signKS p D SL).pre σ) (hf : σ.gpr .r9 ≠ 0)
    {r i : Nat} (hr : r < p.k) (hi : i < p.ℓ + 1) {f : Poly} (hpoly : PolyIs σ.mem (keyP p σ r i) f) :
    PolyIs s.mem (pa s (rowP p r i)) f := by
  obtain ⟨-, hwr, d1, d2, -, -, -, -, -, -, -, -, -, -, k1, -, -, -, -, -, -, -, -, -, -, -⟩ := hpre.1
  have hL : skL p σ = matrixSecretKeyBytes p := by simp only [skL, hf, ite_false]
  rw [hL] at d1 d2 k1
  have e2 : s.gpr .r13 = σ.gpr .rdi := h.top.regs (.r13, .rdi) (by decide)
  have hsub : Region.Sub ⟨keyP p σ r i, 1024⟩ ⟨σ.gpr .rdi, matrixSecretKeyBytes p⟩ :=
    Offset.sub_base _ (MatrixKey.poly_le p p.skLen hr hi)
  have hσ : bytesAt s.mem (keyP p σ r i) 1024 = bytesAt σ.mem (keyP p σ r i) 1024 := by
    refine VG.Proof.MlKem.bytesAt_frame h.fr (fun r hr => ?_) (by decide)
    rw [hwr] at hr
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    exacts [d1.sub_left hsub, d2.sub_left hsub, (k1.sub_right hsub).symm]
  simp only [pa, e2]
  exact PreparedKey.polyIs_of_copy hσ hpoly

/-- The flag at `FL` is the entry's `r9`. -/
theorem testFlag_ok {D : Nat} {σ s : State} (ht : Top σ s) (hin : InRegions (s.rd ++ s.wr) (pa s (sc oFL)) 8) :
    WP isa (.block testFlag) s fun s' => PPostB D s s' [] ∧ (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      s'.mem = s.mem ∧ s'.zf = some (σ.gpr .r9 == 0) := by
  have e := ht.flag
  simp only [pa] at hin e
  unfold testFlag
  refine WP.mono_syms (VG.Proof.MlKem.X86_64.WP.keep [.rax] (Q := fun s' => s'.mem = s.mem ∧
      s'.zf = some (s.mem.readW (s.gpr .rbx + BitVec.ofNat 64 oFL) 64 &&&
        s.mem.readW (s.gpr .rbx + BitVec.ofNat 64 oFL) 64 == 0)) (by xrun [hin]) (by decide))
    fun s' ⟨⟨hm, hz⟩, k⟩ hy => ⟨⟨k.2.1, k.2.2, fun r hr => k.gpr (by
        simp only [bases, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide), k.gpr (by decide),
        by rw [hm]; exact Frame.refl _ _, hy, by rw [hm]; exact Frame.refl _ _⟩,
      fun r hr => k.gpr (by
        simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide), hm, by rw [hz, e, BitVec.and_self]⟩

theorem decode_ok {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (hdot : DotSl P p SL) (hc : dChk p = true) {σ s : State} (h : IM p D SL σ s) :
    WP isa (decode P p) s (IK p D SL σ) := by
  unfold decode
  refine WP.seq (WP.mono (seqR_ok (I := fun r => ID p D SL σ r 0) p.ℓ 0
    (fun r _ hr s hs => decS1_ok hP hdot hc (by omega_using [hr]) hs) s
    ⟨h, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun s1 hs1 => ?_)
  rw [Nat.zero_add] at hs1
  refine WP.seq (WP.mono (seqR_ok (I := fun i => ID p D SL σ p.ℓ i) p.k 0
    (fun i _ hi s hs => decS2_ok hP hdot hc (by omega_using [hi]) hs) s1
    ⟨hs1.im, hs1.s1, fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun s2 hs2 => ?_)
  rw [Nat.zero_add] at hs2
  exact rpp_ok hP hc hs2

end VG.Proof.MlDsa.X86_64.Sign

end

end

/-! ### `MlDsa.X86_64.Sign.Rel`, which this module and modules that import it used -/

section

/-!
# ML-DSA signing on x86-64: two runs

Constant time is proven piece by piece (`RelCT`) for two runs from entry
states that satisfy `signK`'s precondition and agree on its public data, each
satisfying the invariant `I` of the correctness proof, and related by `E`
(`RR`): each piece leaks the same, correctness gives each run's next
invariant, and the piece's own proof the next relation (`relInvE`). The runs
are in the same layout (`RR.lrel`) and agree on `ρ` (`RR.rho`), which the
leakage begins with.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sign

variable {SL : List String}

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sign
open VG.Proof.MlKem.X86_64 (Rel2)
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- Two runs, each satisfying `I` from its entry state, related by `E`. -/
def RR (p : Params) (D : Nat) (SL : List String) (I E : State → State → Prop) (x y : State) : Prop :=
  Rel2 (signKS p D SL).pre (signKS p D SL).pub I x y ∧ E x y

section
variable {p : Params} {D : Nat} {SL : List String}

theorem relInvE {I J E E' : State → State → Prop} {c : Prog isa}
    (hw : ∀ σ s, (signKS p D SL).pre σ → I σ s → WP isa c s (J σ))
    (ht : RelCT isa (RR p D SL I E) c E') : RelCT isa (RR p D SL I E) c (RR p D SL J E') := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hr e₁ e₂
  obtain ⟨ht', he⟩ := ht _ _ _ _ _ _ hr e₁ e₂
  obtain ⟨⟨σ₁, σ₂, p₁, p₂, hpub, i₁, i₂⟩, _⟩ := hr
  obtain ⟨_, u₁, f₁, g₁⟩ := hw σ₁ s₁ p₁ i₁
  obtain ⟨_, u₂, f₂, g₂⟩ := hw σ₂ s₂ p₂ i₂
  obtain ⟨-, rfl⟩ := Exec.det e₁ f₁
  obtain ⟨-, rfl⟩ := Exec.det e₂ f₂
  exact ⟨ht', ⟨σ₁, σ₂, p₁, p₂, hpub, g₁, g₂⟩, he⟩

theorem RR.mono {I I' E E' : State → State → Prop} {x y : State} (h : RR p D SL I E x y)
    (hI : ∀ σ s, I σ s → I' σ s) (hE : E x y → E' x y) : RR p D SL I' E' x y := by
  obtain ⟨⟨σ₁, σ₂, p₁, p₂, hpub, i₁, i₂⟩, e⟩ := h
  exact ⟨⟨σ₁, σ₂, p₁, p₂, hpub, hI _ _ i₁, hI _ _ i₂⟩, hE e⟩

theorem RR.lrel {I E : State → State → Prop} (hI : ∀ σ s, I σ s → St p D SL σ s) {x y : State}
    (h : RR p D SL I E x y) : LRel D SL (sgR p) (sgW p) x y := by
  obtain ⟨⟨σ₁, σ₂, _, _, hpub, i₁, i₂⟩, _⟩ := h
  have S₁ := hI _ _ i₁
  have S₂ := hI _ _ i₂
  obtain ⟨h1, h2, -, h4, h5, h6, _⟩ := hpub.1
  refine ⟨S₁.lay, S₂.lay, fun b hb => ?_, by rw [S₁.top.rsp, S₂.top.rsp, h6],
    fun n hn => by rw [S₁.syms, S₂.syms]; exact hpub.2 n hn⟩
  have r₁ := S₁.top.regs
  have r₂ := S₂.top.regs
  simp only [sgR, sgW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · rw [r₁ (.r13, .rdi) (by decide), r₂ (.r13, .rdi) (by decide), h1]
  · rw [r₁ (.r12, .rsi) (by decide), r₂ (.r12, .rsi) (by decide), h2]
  · rw [r₁ (.rbx, .r8) (by decide), r₂ (.rbx, .r8) (by decide), h5]
  · rw [r₁ (.r14, .rcx) (by decide), r₂ (.r14, .rcx) (by decide), h4]

theorem WP.conj {c : Prog isa} {s : State} {Q₁ Q₂ : State → Prop} (h₁ : WP isa c s Q₁) (h₂ : WP isa c s Q₂) :
    WP isa c s fun s' => Q₁ s' ∧ Q₂ s' := by
  obtain ⟨t, s', e, q₁⟩ := h₁
  obtain ⟨_, _, e', q₂⟩ := h₂
  obtain ⟨-, rfl⟩ := Exec.det e e'
  exact ⟨t, _, e, q₁, q₂⟩

/-- A piece that takes each run from `I` to `J` and from `s` to `s'` with
`F s s'`, and leaks the same from runs related by `RR p D SL I E`, with `Q₀` of
the final states. -/
theorem stepRR {I J E E' Q₀ F : State → State → Prop} {c : Prog isa}
    (hw : ∀ σ s, (signKS p D SL).pre σ → I σ s → WP isa c s fun s' => J σ s' ∧ F s s')
    (ht : RelCT isa (RR p D SL I E) c Q₀)
    (hE : ∀ x y x' y', RR p D SL I E x y → F x x' → F y y' → Q₀ x' y' → E' x' y') :
    RelCT isa (RR p D SL I E) c (RR p D SL J E') := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hr e₁ e₂
  obtain ⟨ht', hq⟩ := ht _ _ _ _ _ _ hr e₁ e₂
  obtain ⟨⟨σ₁, σ₂, p₁, p₂, hpub, i₁, i₂⟩, he⟩ := hr
  obtain ⟨_, u₁, f₁, g₁, k₁⟩ := hw σ₁ s₁ p₁ i₁
  obtain ⟨_, u₂, f₂, g₂, k₂⟩ := hw σ₂ s₂ p₂ i₂
  obtain ⟨-, rfl⟩ := Exec.det e₁ f₁
  obtain ⟨-, rfl⟩ := Exec.det e₂ f₂
  exact ⟨ht', ⟨σ₁, σ₂, p₁, p₂, hpub, g₁, g₂⟩, hE _ _ _ _ ⟨⟨σ₁, σ₂, p₁, p₂, hpub, i₁, i₂⟩, he⟩ k₁ k₂ hq⟩

end

/-! ## Runs related through their entry states -/

/-- Two runs, each satisfying `I` from its entry state, the entry states related by `E`. -/
def RS (p : Params) (D : Nat) (SL : List String) (E I : State → State → Prop) (x y : State) : Prop :=
  ∃ σ₁ σ₂, (signKS p D SL).pre σ₁ ∧ (signKS p D SL).pre σ₂ ∧ (signKS p D SL).pub σ₁ σ₂ ∧ E σ₁ σ₂ ∧ I σ₁ x ∧ I σ₂ y

section
variable {p : Params} {D : Nat} {SL : List String}

theorem lrel_of {σ₁ σ₂ x y : State} (hpub : (signKS p D SL).pub σ₁ σ₂) (S₁ : St p D SL σ₁ x) (S₂ : St p D SL σ₂ y) :
    LRel D SL (sgR p) (sgW p) x y := by
  obtain ⟨h1, h2, -, h4, h5, h6, _⟩ := hpub.1
  refine ⟨S₁.lay, S₂.lay, fun b hb => ?_, by rw [S₁.top.rsp, S₂.top.rsp, h6],
    fun n hn => by rw [S₁.syms, S₂.syms]; exact hpub.2 n hn⟩
  have r₁ := S₁.top.regs
  have r₂ := S₂.top.regs
  simp only [sgR, sgW, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · rw [r₁ (.r13, .rdi) (by decide), r₂ (.r13, .rdi) (by decide), h1]
  · rw [r₁ (.r12, .rsi) (by decide), r₂ (.r12, .rsi) (by decide), h2]
  · rw [r₁ (.rbx, .r8) (by decide), r₂ (.rbx, .r8) (by decide), h5]
  · rw [r₁ (.r14, .rcx) (by decide), r₂ (.r14, .rcx) (by decide), h4]

theorem regsF (p : Params) : ∀ r ∈ (sgR p ++ sgF p).map Prod.fst, r ∈ (sgR p ++ sgW p).map Prod.fst := fun r h => by
  simpa only [List.cons_append, List.nil_append, List.map_cons, List.map_nil] using h
theorem regsK (p : Params) : ∀ r ∈ (sgRP p ++ sgW p).map Prod.fst, r ∈ (sgR p ++ sgW p).map Prod.fst := fun r h => by
  simpa only [List.cons_append, List.nil_append, List.map_cons, List.map_nil] using h

/-- Two runs in other layouts of the same registers. -/
theorem LRel.lays {rbs wbs rbs' wbs' : List (Reg × Nat)} {x y : State} (R : LRel D SL rbs wbs x y)
    (hx : Lay D SL rbs' wbs' x) (hy : Lay D SL rbs' wbs' y)
    (h : ∀ r ∈ (rbs' ++ wbs').map Prod.fst, r ∈ (rbs ++ wbs).map Prod.fst) : LRel D SL rbs' wbs' x y := by
  refine ⟨hx, hy, fun b hb => ?_, R.rsp, R.sy⟩
  obtain ⟨b', hb', e⟩ := List.mem_map.mp (h _ (List.mem_map_of_mem hb))
  rw [← e]; exact R.regs b' hb'

theorem RS.lrel {E I : State → State → Prop} (hI : ∀ σ s, I σ s → St p D SL σ s) {x y : State}
    (h : RS p D SL E I x y) : LRel D SL (sgR p) (sgW p) x y := by
  obtain ⟨σ₁, σ₂, _, _, hpub, _, i₁, i₂⟩ := h
  exact lrel_of hpub (hI _ _ i₁) (hI _ _ i₂)

theorem RS.mono {E I E' I' : State → State → Prop} {x y : State} (h : RS p D SL E I x y)
    (hE : ∀ σ₁ σ₂, E σ₁ σ₂ → E' σ₁ σ₂) (hI : ∀ σ s, I σ s → I' σ s) : RS p D SL E' I' x y := by
  obtain ⟨σ₁, σ₂, p₁, p₂, hpub, e, i₁, i₂⟩ := h
  exact ⟨σ₁, σ₂, p₁, p₂, hpub, hE _ _ e, hI _ _ i₁, hI _ _ i₂⟩

/-- A piece that leaks the same from two runs in the layout that satisfy `T`, and takes each run from
`I` to `J`. -/
theorem liftL {E I J : State → State → Prop} {T : State → Prop} {c : Prog isa}
    (hI : ∀ σ s, I σ s → St p D SL σ s ∧ T s) (hw : ∀ σ s, (signKS p D SL).pre σ → I σ s → WP isa c s (J σ))
    (ht : RelCT isa (fun x y => LRel D SL (sgR p) (sgW p) x y ∧ T x ∧ T y) c fun _ _ => True) :
    RelCT isa (RS p D SL E I) c (RS p D SL E J) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hr e₁ e₂
  obtain ⟨σ₁, σ₂, p₁, p₂, hpub, he, i₁, i₂⟩ := hr
  obtain ⟨ht', -⟩ := ht _ _ _ _ _ _ ⟨lrel_of hpub (hI _ _ i₁).1 (hI _ _ i₂).1, (hI _ _ i₁).2, (hI _ _ i₂).2⟩ e₁ e₂
  obtain ⟨_, u₁, f₁, g₁⟩ := hw σ₁ s₁ p₁ i₁
  obtain ⟨_, u₂, f₂, g₂⟩ := hw σ₂ s₂ p₂ i₂
  obtain ⟨-, rfl⟩ := Exec.det e₁ f₁
  obtain ⟨-, rfl⟩ := Exec.det e₂ f₂
  exact ⟨ht', σ₁, σ₂, p₁, p₂, hpub, he, g₁, g₂⟩

/-- `liftL`, with a leakage proof from any relation the runs satisfy. -/
theorem liftR {E I J : State → State → Prop} {c : Prog isa}
    (hw : ∀ σ s, (signKS p D SL).pre σ → I σ s → WP isa c s (J σ))
    (ht : RelCT isa (RS p D SL E I) c fun _ _ => True) : RelCT isa (RS p D SL E I) c (RS p D SL E J) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hr e₁ e₂
  obtain ⟨ht', -⟩ := ht _ _ _ _ _ _ hr e₁ e₂
  obtain ⟨σ₁, σ₂, p₁, p₂, hpub, he, i₁, i₂⟩ := hr
  obtain ⟨_, u₁, f₁, g₁⟩ := hw σ₁ s₁ p₁ i₁
  obtain ⟨_, u₂, f₂, g₂⟩ := hw σ₂ s₂ p₂ i₂
  obtain ⟨-, rfl⟩ := Exec.det e₁ f₁
  obtain ⟨-, rfl⟩ := Exec.det e₂ f₂
  exact ⟨ht', σ₁, σ₂, p₁, p₂, hpub, he, g₁, g₂⟩

/-- Two pieces in sequence, from two runs in the layout that satisfy `I` (what the first piece needs),
each piece leaving the layout. -/
theorem seqL {c₁ c₂ : Prog isa} {I J : State → Prop} {Q : State → State → Prop}
    (h₁ : RelCT isa (fun x y => LRel D SL (sgR p) (sgW p) x y ∧ I x ∧ I y) c₁ fun _ _ => True)
    (w₁ : ∀ x, Lay D SL (sgR p) (sgW p) x → I x → WP isa c₁ x fun x' => (∃ W, PostB D x x' W) ∧ J x')
    (h₂ : RelCT isa (fun x y => LRel D SL (sgR p) (sgW p) x y ∧ J x ∧ J y) c₂ Q) :
    RelCT isa (fun x y => LRel D SL (sgR p) (sgW p) x y ∧ I x ∧ I y) (.seq c₁ c₂) Q :=
  RelCT.seq (VG.Proof.MlKem.X86_64.RelCT.postDep h₁ (F := fun x x' => (∃ W, PostB D x x' W) ∧ J x')
    (fun x y h => ⟨w₁ x h.1.lx h.2.1, w₁ y h.1.ly h.2.2⟩)
    fun _ _ _ _ h ⟨⟨_, hx⟩, jx⟩ ⟨⟨_, hy⟩, jy⟩ => ⟨h.1.post (sgB_bases p) hx hy, jx, jy⟩) h₂

end

/-! ## `ρ` -/

theorem signLeak_head (p : Params) (sk μ rnd : List Byte) :
    ∃ X, signLeak p sk μ rnd = leakBytes (sk.take 32) ++ X := by
  unfold signLeak
  rcases e : skDecode p sk with ⟨ρ, K, tr, s₁, s₂, t₀⟩
  have hρ : ρ = sk.take 32 := by rw [← skRho_eq p sk, e]
  subst hρ
  exact ⟨_, rfl⟩

theorem leak_rho {p : Params} {sk₁ sk₂ μ₁ μ₂ r₁ r₂ : List Byte} (h1 : sk₁.length = p.skLen)
    (h2 : sk₂.length = p.skLen) (h : signLeak p sk₁ μ₁ r₁ = signLeak p sk₂ μ₂ r₂) :
    sk₁.take 32 = sk₂.take 32 := by
  obtain ⟨X₁, e₁⟩ := signLeak_head p sk₁ μ₁ r₁
  obtain ⟨X₂, e₂⟩ := signLeak_head p sk₂ μ₂ r₂
  rw [e₁, e₂] at h
  refine leakBytes_inj (List.append_inj h ?_).1
  rw [leakBytes_length, leakBytes_length, List.length_take, List.length_take, h1, h2]

theorem pub_rho {p : Params} {D : Nat} {σ₁ σ₂ : State} (h : (signKS p D SL).pub σ₁ σ₂) :
    rhoOf p σ₁ = rhoOf p σ₂ :=
  leak_rho (VG.Proof.MlKem.bytesAt_length _ _ _) (VG.Proof.MlKem.bytesAt_length _ _ _) h.1.2.2.2.2.2.2.1

end VG.Proof.MlDsa.X86_64.Sign

end

end

/-!
# ML-DSA signing on x86-64: decoding leaks only the pointers

Each call while decoding leaks only its pointers, so two runs agree on what
decoding leaks (`decode_tr`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sign

variable {SL : List String}

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sign
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- A piece that leaks only its pointers, from runs in the layout. -/
theorem liftT {p : Params} {D : Nat} {SL : List String} {E I J : State → State → Prop} {c : Prog isa}
    (hI : ∀ σ s, I σ s → St p D SL σ s) (hw : ∀ σ s, (signKS p D SL).pre σ → I σ s → WP isa c s (J σ))
    (ht : RelCT isa (LRel D SL (sgR p) (sgW p)) c fun _ _ => True) : RelCT isa (RS p D SL E I) c (RS p D SL E J) :=
  liftL (T := fun _ => True) (fun σ s h => ⟨hI σ s h, trivial⟩) hw (RelCT.mono ht (fun _ _ h => h.1) fun _ _ h => h)

theorem decode_tr {P : Prims} {D : Nat} (hP : PrimsOk P D SL) {p : Params} (hdot : DotSl P p SL) (hc : dChk p = true) {E : State → State → Prop} :
    RelCT isa (RS p D SL E (IM p D SL)) (decode P p) (RS p D SL E (IK p D SL)) := by
  have hs := dChk_spec hc
  have ht : ∀ {a b : Nat} {src : Ptr} {j : Nat}, tbChk p a b src j = true →
      RelCT isa (LRel D SL (sgR p) (sgW p)) (smallTableAt P p.η src (pS j)) fun _ _ => True := fun h => by
    simp only [tbChk, Bool.and_eq_true] at h
    exact tabAt_tr (hP.smallTable p.η hs.2.2.2.2.2.2.1) hdot.tab h.1
  unfold decode
  refine RelCT.seq (R := RS p D SL E fun σ s => ID p D SL σ p.ℓ 0 s) ?_ (RelCT.seq (R := RS p D SL E fun σ s => ID p D SL σ p.ℓ p.k s) ?_ ?_)
  · refine RelCT.mono (seqR_tr (R := fun r => RS p D SL E fun σ s => ID p D SL σ r 0 s) p.ℓ 0 fun r _ hr =>
      liftT (fun _ _ h => h.im.st) (fun _ _ _ h => decS1_ok hP hdot hc (by omega_using [hr]) h)
        (ht (hs.1 r (by omega_using [hr])).1)) (fun x y h => h.mono (fun _ _ h => h) fun _ _ h =>
          ⟨h, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩) fun x y h => by rwa [Nat.zero_add] at h
  · refine RelCT.mono (seqR_tr (R := fun i => RS p D SL E fun σ s => ID p D SL σ p.ℓ i s) p.k 0 fun i _ hi =>
      liftT (fun _ _ h => h.im.st) (fun _ _ _ h => decS2_ok hP hdot hc (by omega_using [hi]) h)
        (ht (hs.2.1 i (by omega_using [hi])).1)) (fun x y h => h.mono (fun _ _ h => h) fun _ _ h =>
          ⟨h.im, h.s1, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
      fun x y h => by rwa [Nat.zero_add] at h
  · exact liftT (fun _ _ h => h.im.st) (fun _ _ _ h => rpp_ok hP hc h)
      (RelCT.mono (shake_tr hP.kok (sgB_bases p) hP.hD hs.2.2.2.1) (fun _ _ h => h) fun _ _ _ => trivial)

end VG.Proof.MlDsa.X86_64.Sign
