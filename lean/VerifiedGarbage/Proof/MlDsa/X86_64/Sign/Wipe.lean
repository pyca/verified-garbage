module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Inv
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Prims
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sign.Sign
public import VerifiedGarbage.Proof.MlDsa.Pack.HintMem
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Syms
meta import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
meta import VerifiedGarbage.Proof.MlKem.X86_64.Wp
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Sign.Sign

/-!
# ML-DSA signing on x86-64: wiping parts of `scratch`

`wipe P o n` zeroes the `n` bytes of `scratch` from `o` by the variant's wipe
(`wipe_ok`, `wipe_tr`): a call that writes only them (`PPostB`) and keeps the
callee-saved registers. `epiWipe` restores those registers, then zeroes the
words of `scratch` that held them (`epiWipe_ok`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sign

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sign
open VG.Proof.MlKem.X86_64 (Keep Keep.refl Keep.trans Keep.mono Keep.gpr WP.keep)
open VG.Impl.MlKem.X86_64 (at_)
open VG.Spec.Zeroize (zeros)
open VG.Proof.MlDsa.Pack (ZeroFill)

section
variable {D : Nat} {SL : List String} {rbs wbs : List (Reg × Nat)}

theorem zeroArgs_ok {o n : Nat} (ho : o < 2 ^ 31) (hn : n < 2 ^ 32) :
    [Arg.ptr (.rbx, o), .imm n].all Arg.ok = true := by
  simp only [List.all_cons, List.all_nil, Arg.ok, decide_eq_true ho, decide_eq_true hn, Bool.and_true]
  rfl

theorem zeroPre {S : Nat} (hS : S + 8 ≤ D) {s s1 : State} (A : At D SL rbs wbs s s1) {o n : Nat}
    (hn : n < 2 ^ 32) (hin : inB (rbs ++ wbs) (.rbx, o) n = true) (hA : ArgsIn [.ptr (.rbx, o), .imm n] s s1) :
    (Spec.Zeroize.zeroizeContract X86_64.abi S).pre (s1.callEntry.withRegions [] [⟨pa s (.rbx, o), n⟩]) := by
  obtain ⟨e1, e2⟩ := argsIn2 hA
  have hD : 8 ≤ D := by omega_using [hS]
  have hwf := ce_wfS (ws := [64, 64]) (by decide) hS (A.rsp ▸ A.L.sp) [] [⟨pa s (.rbx, o), n⟩]
  sig_pre [Spec.Zeroize.zeroizeSig, X86_64.abi, VG.X86_64.argRegs]
  have hl : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_using [hn])
  simp only [e1, e2, Arg.val, hl]
  refine ⟨hwf, trivial, Sig.conj_cons.mpr ⟨A.ret hin hD, conj_stk [⟨pa s (.rbx, o), n⟩] ?_⟩, A.L.nwp hin⟩
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq]
  exact A.stk hS hin

/-- `wipe P o n` zeroes the `n` bytes of `scratch` (in `rbx`) from `o`, within the written buffers `wbs`, and
writes nothing else; it keeps the callee-saved registers. -/
theorem wipe_ok {P : Prims} (hP : PrimsOk P D SL) {s : State} (L : Lay D SL rbs wbs s) {o n : Nat}
    (ho : o < 2 ^ 31) (hn : n < 2 ^ 32) (hw : inB wbs (.rbx, o) n = true) (hr : inB (rbs ++ wbs) (.rbx, o) n = true) :
    WP isa (wipe P o n) s fun s' => PPostB D s s' [((.rbx, o), n)] ∧ (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) ∧
      Spec.Zeroize.bytesAt s'.mem (pa s (.rbx, o)) n = zeros n := by
  have C := hP.zero
  refine WP.mono (callV_ok C.ver.1 C.nosp C.depth L.dsm (zeroArgs_ok ho hn) L hP.sl.zero
    (fun s1 hA hm k => zeroPre C.hS (At.of L hm k) hn hr hA) (L.cR hr) (L.cW hw))
    fun s' ⟨hpost, hcs, s1, hA, hm, k, s₂, hm₂, _, hq⟩ => ⟨hpost, hcs, ?_⟩
  obtain ⟨e1, e2⟩ := argsIn2 hA
  have hl : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_using [hn])
  sig_post [Spec.Zeroize.zeroizeSig, X86_64.abi, VG.X86_64.argRegs] at hq
  simp only [e1, e2, Arg.val, hm₂, hl] at hq
  exact hq

/-- Two runs of `wipe P o n` from states in related layouts leak the same. -/
theorem wipe_tr {P : Prims} (hP : PrimsOk P D SL) {o n : Nat} (ho : o < 2 ^ 31) (hn : n < 2 ^ 32)
    (hw : inB wbs (.rbx, o) n = true) (hr : inB (rbs ++ wbs) (.rbx, o) n = true) :
    RelCT isa (LRel D SL rbs wbs) (wipe P o n) fun _ _ => True := by
  have C := hP.zero
  refine callV_tr C.okMx (C.ctMx fun _ _ h => h) (zeroArgs_ok ho hn) (fun _ _ h => h) hP.sl.zero
    fun x y x1 y1 R ⟨⟨hAx, hmx⟩, kx⟩ ⟨⟨hAy, hmy⟩, ky⟩ =>
      ⟨_, _, _, _, zeroPre C.hS (At.of R.lx hmx kx) hn hr hAx, zeroPre C.hS (At.of R.ly hmy ky) hn hr hAy, ?_,
        by rw [kx.2.1, kx.2.2]; exact R.lx.cR hr, by rw [kx.2.2]; exact R.lx.cW hw,
        by rw [ky.2.1, ky.2.2]; exact R.ly.cR hr, by rw [ky.2.2]; exact R.ly.cW hw,
        by rw [(At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp]⟩
  obtain ⟨hx1, hx2⟩ := argsIn2 hAx
  obtain ⟨hy1, hy2⟩ := argsIn2 hAy
  sig_pub [Contract.mxFree, Spec.Zeroize.zeroizeSig, X86_64.abi, VG.X86_64.argRegs]
  simp only [hx1, hx2, hy1, hy2, Arg.val, R.pa hr, (At.of R.lx hmx kx).rsp, (At.of R.ly hmy ky).rsp, R.rsp, and_self]

end

/-- Eight more zero bytes. -/
theorem zeroFill_write8 {p a : Addr} {n : Nat} {m m' : Mem} (h : ZeroFill p n m m') (hn : n + 8 ≤ 2 ^ 64)
    (ha : a = p + BitVec.ofNat 64 n) : ZeroFill p (n + 8) m (m'.writeW a (0 : BitVec 64)) := fun x => by
  subst ha
  have e : (x - (p + BitVec.ofNat 64 n)).toNat < 8 ↔ n ≤ (x - p).toNat ∧ (x - p).toNat < n + 8 := by
    rw [← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n) (by omega_using [hn])]
    have := (x - p).isLt
    omega_using [hn]
  show (if (x - (p + BitVec.ofNat 64 n)).toNat < 64 / 8 then _ else m' x) = _
  rw [h x]
  by_cases h₁ : (x - p).toNat < n
  · rw [ite_eq_right (by rw [show 64 / 8 = 8 from rfl, e]; omega_using [h₁]), ite_eq_left h₁, ite_eq_left (by omega_using [h₁])]
  · by_cases h₂ : (x - p).toNat < n + 8
    · rw [ite_eq_left (by rw [show 64 / 8 = 8 from rfl, e]; exact ⟨by omega_using [h₁], h₂⟩), ite_eq_left h₂]; simp
    · rw [ite_eq_right (by rw [show 64 / 8 = 8 from rfl, e]; omega_using [h₂]), ite_eq_right h₁, ite_eq_right h₂]

theorem zeroFill_bytes {p : Addr} {n : Nat} {m m' : Mem} (h : ZeroFill p n m m') (hn : n ≤ 2 ^ 64) :
    Spec.Zeroize.bytesAt m' p n = zeros n := by
  simp only [Spec.Zeroize.bytesAt, zeros]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
  rw [h, ite_eq_left]
  rw [List.length_map, List.length_range] at h1
  rw [Mem.sub_ofNat_toNat p (by omega_using [hn, h1])]
  exact h1

theorem epiWipe_eq : epiWipe = [.mov32 .rax (.reg .r15), .mov .r9 (.reg .rbx),
    .mov .r15 (.mem (at_ .rbx 880)), .mov .r14 (.mem (at_ .rbx 872)), .mov .r13 (.mem (at_ .rbx 864)),
    .mov .r12 (.mem (at_ .rbx 856)), .mov .rbx (.mem (at_ .rbx 840)), .alu32 .xor .r10 (.reg .r10),
    .store (at_ .r9 840) .r10, .store (at_ .r9 848) .r10, .store (at_ .r9 856) .r10,
    .store (at_ .r9 864) .r10, .store (at_ .r9 872) .r10, .store (at_ .r9 880) .r10,
    .store (at_ .r9 888) .r10] := rfl

/-- The callee-saved registers restored, then the words of `scratch` that held them, and the word after them,
zeroed. -/
theorem epiWipe_ok {σ s : State}
    (hsv : ∀ k < 6, s.mem.readW (pa s (sc (oSV + 8 * k))) 64 = σ.gpr (savedReg k))
    (hbp : s.gpr .rbp = σ.gpr .rbp) (hsp : s.gpr .rsp = σ.gpr .rsp)
    (hin : ∀ k < 6, InRegions (s.rd ++ s.wr) (pa s (sc (oSV + 8 * k))) 8)
    (hw : ∀ k < 7, InRegions s.wr (pa s (sc (oSV + 8 * k))) 8) :
    WP isa (.block epiWipe) s fun s' => (s'.gpr .rax).setWidth 32 = (s.gpr .r15).setWidth 32 ∧
      (∀ r ∈ calleeSaved, s'.gpr r = σ.gpr r) ∧ ZeroFill (pa s (sc oSV)) 56 s.mem s'.mem ∧
      s'.rd = s.rd ∧ s'.wr = s.wr := by
  have e : ∀ k < 6, s.mem.readW (s.gpr .rbx + BitVec.ofNat 64 (840 + 8 * k)) 64 = σ.gpr (savedReg k) :=
    fun k hk => hsv k hk
  have i : ∀ k < 6, InRegions (s.rd ++ s.wr) (s.gpr .rbx + BitVec.ofNat 64 (840 + 8 * k)) 8 := hin
  have w : ∀ k < 7, InRegions s.wr (s.gpr .rbx + BitVec.ofNat 64 (840 + 8 * k)) 8 := hw
  have e0 := e 0 (by decide); have e2 := e 2 (by decide)
  have e3 := e 3 (by decide); have e4 := e 4 (by decide); have e5 := e 5 (by decide)
  have i0 := i 0 (by decide); have i2 := i 2 (by decide)
  have i3 := i 3 (by decide); have i4 := i 4 (by decide); have i5 := i 5 (by decide)
  have w0 := w 0 (by decide); have w1 := w 1 (by decide); have w2 := w 2 (by decide)
  have w3 := w 3 (by decide); have w4 := w 4 (by decide); have w5 := w 5 (by decide); have w6 := w 6 (by decide)
  rw [show savedReg 0 = .rbx from rfl] at e0
  rw [show savedReg 2 = .r12 from rfl] at e2; rw [show savedReg 3 = .r13 from rfl] at e3
  rw [show savedReg 4 = .r14 from rfl] at e4; rw [show savedReg 5 = .r15 from rfl] at e5
  simp only [Nat.reduceMul, Nat.reduceAdd] at e0 e2 e3 e4 e5 i0 i2 i3 i4 i5 w0 w1 w2 w3 w4 w5 w6
  rw [epiWipe_eq]
  refine WP.mono (WP.keep [.rax, .r9, .r15, .r14, .r13, .r12, .rbx, .r10] (Q := fun s' =>
    s'.gpr .rax = BitVec.setWidth 64 ((s.gpr .r15).setWidth 32) ∧ s'.gpr .r15 = σ.gpr .r15 ∧
    s'.gpr .r14 = σ.gpr .r14 ∧ s'.gpr .r13 = σ.gpr .r13 ∧ s'.gpr .r12 = σ.gpr .r12 ∧
    s'.gpr .rbx = σ.gpr .rbx ∧ ZeroFill (s.gpr .rbx + BitVec.ofNat 64 840) 56 s.mem s'.mem)
    (by
      xrun [i0, i2, i3, i4, i5, e0, e2, e3, e4, e5, w0, w1, w2, w3, w4, w5, w6]
      have z := ZeroFill.none (s.gpr .rbx + 840#64) s.mem
      exact zeroFill_write8 (zeroFill_write8 (zeroFill_write8 (zeroFill_write8 (zeroFill_write8 (zeroFill_write8
        (zeroFill_write8 z (by decide) (BitVec.add_zero _).symm) (by decide) (by rw [BitVec.add_assoc]; rfl))
        (by decide) (by rw [BitVec.add_assoc]; rfl)) (by decide) (by rw [BitVec.add_assoc]; rfl))
        (by decide) (by rw [BitVec.add_assoc]; rfl)) (by decide) (by rw [BitVec.add_assoc]; rfl))
        (by decide) (by rw [BitVec.add_assoc]; rfl))
    (by rfl))
    fun s' ⟨⟨hax, h15, h14, h13, h12, hbx, hz⟩, k⟩ => ⟨?_, fun r hr => ?_, hz, k.2.1, k.2.2⟩
  · rw [hax]; apply BitVec.eq_of_toNat_eq; simp
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hbx, by rw [k.gpr (by decide), hbp], by rw [k.gpr (by decide), hsp], h12, h13, h14, h15]

end VG.Proof.MlDsa.X86_64.Sign
