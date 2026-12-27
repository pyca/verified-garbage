module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.Inv
public import VerifiedGarbage.Proof.MlDsa.X86_64.Pack.HintUnpack
public import VerifiedGarbage.Impl.MlDsa.X86_64.Sign.Sign
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Syms
meta import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
meta import VerifiedGarbage.Proof.MlKem.X86_64.Wp
meta import VerifiedGarbage.Impl.MlDsa.X86_64.Sign.Sign

/-!
# ML-DSA signing on x86-64: wiping parts of `scratch`

`wipe o n` zeroes the `64 n` bytes of `scratch` from `o` (`wipe_ok`), a piece
that writes only them (`PPostB`) and keeps every register but `r9` and `r10`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sign

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Sign
open VG.Proof.MlKem.X86_64 (Keep Keep.refl Keep.trans Keep.mono Keep.gpr WP.keep wp_countdown)
open VG.Proof.MlDsa.Pack (ZeroFill)
open VG.Impl.MlKem.X86_64 (at_)

/-- `N` blocks of 64 bytes from `r9` zeroed, within the writable regions. -/
theorem zeroBlocksR_ok (s : State) {p : Addr} {N : Nat} (hN0 : 0 < N) (hN : 64 * N < 2 ^ 64) (h0 : s.xmm .xmm0 = 0)
    (h9 : s.gpr .r9 = p) (h10 : s.gpr .r10 = BitVec.ofNat 64 N) (hw : InRegions s.wr p (64 * N)) :
    WP isa Impl.MlDsa.X86_64.Pack.zeroBlocks s fun s' => ZeroFill p (64 * N) s.mem s'.mem ∧ Keep [.r9, .r10] s s' := by
  refine wp_countdown (cnt := .r10) (N := N) (by omega_using [hN]) hN0
    (fun t s' => s'.gpr .r9 = p + BitVec.ofNat 64 (64 * t) ∧ s'.xmm .xmm0 = 0 ∧ ZeroFill p (64 * t) s.mem s'.mem ∧
      Keep [.r9, .r10] s s') (fun t ht s1 ⟨h9, hx, hz, hk⟩ _ => ?_) (fun s1 ⟨_, _, hz, hk⟩ => ⟨hz, hk⟩)
    ⟨by rw [h9]; simp, h0, .none _ _, Keep.refl _ _⟩ h10
  refine WP.mono (Pack.zeroStep64_ok s1 hx fun j hj => by
    rw [hk.2.2, h9, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact CallLay.inRegions_sub hw (by omega_using [ht, hj]) hN)
    fun s' ⟨⟨hm, h9', hx', h10, hz'⟩, k'⟩ => ⟨⟨?_, hx', ?_, (hk.trans k').mono (by decide)⟩, h10, hz'⟩
  · rw [h9', h9, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_succ]
  · rw [hm, h9]
    simp only [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    exact (((hz.write (by omega_using [hN, ht])).write (by omega_using [hN, ht])).write (by omega_using [hN, ht])).write
      (by omega_using [hN, ht])

private theorem ea_atW (s : State) (b : Reg) (d : Nat) : s.ea (at_ b d) = s.gpr b + BitVec.ofNat 64 d := by
  simp only [State.ea, at_]
  congr 1

theorem wipeSetup_ok (s : State) (o n : Nat) :
    WP isa (.block (wipeSetup o n)) s fun s' =>
      (s'.gpr .r9 = s.gpr .rbx + BitVec.ofNat 64 o ∧ s'.gpr .r10 = (BitVec.ofNat 32 n).setWidth 64 ∧
        s'.mem = s.mem ∧ s'.xmm .xmm0 = 0) ∧ Keep [.r9, .r10] s s' := by
  refine WP.keep _ ?_ (Proof.MlKem.X86_64.writesOnly_of (by rfl))
  xrun [wipeSetup, ea_atW, XOp.exec, XBinOp.eval, State.setXmm, BitVec.xor_self]

theorem setWidth_ofNat32 {n : Nat} (hn : n < 2 ^ 32) : (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega_using [hn]

theorem bases_r910 : ∀ r ∈ bases, r ∉ [Reg.r9, .r10] := by decide

/-- `wipe o n` zeroes the `64 n` bytes of `scratch` (in `rbx`) from `o`, within the written buffers `wbs`, and
writes nothing else; it keeps every register but `r9` and `r10`. -/
theorem wipe_ok {D : Nat} {SL : List String} {rbs wbs : List (Reg × Nat)} {s : State} (L : Lay D SL rbs wbs s)
    {o n : Nat} (hn0 : 0 < n) (hn : n < 2 ^ 31) (hin : inB wbs (.rbx, o) (64 * n) = true) :
    WP isa (wipe o n) s fun s' => PPostB D s s' [((.rbx, o), 64 * n)] ∧
      ZeroFill (pa s (.rbx, o)) (64 * n) s.mem s'.mem ∧ Keep [.r9, .r10] s s' := by
  have hw := L.iW hin
  unfold wipe
  refine WP.seq (WP.mono_syms (wipeSetup_ok s o n) fun s1 ⟨⟨h9, h10, hm, hx⟩, k1⟩ hy1 => ?_)
  refine WP.mono_syms (zeroBlocksR_ok s1 (p := pa s (.rbx, o)) hn0 (by omega_using [hn]) hx h9
    (by rw [h10, setWidth_ofNat32 (by omega_using [hn])]) (by rw [k1.2.2]; exact hw)) fun s2 ⟨hz, k2⟩ hy2 => ?_
  rw [hm] at hz
  have k := (k1.trans k2).mono (by decide : ∀ r ∈ [Reg.r9, .r10] ++ [.r9, .r10], r ∈ [Reg.r9, .r10])
  obtain ⟨R, hR, hc⟩ := hw
  have hsub := sub_of_contains hc (by omega_using [hn])
  refine ⟨⟨k.2.1, k.2.2, fun r hr => k.1 r (bases_r910 r hr), k.1 _ (by decide), ?_, hy2.trans hy1, ?_⟩, hz, k⟩
  · exact Frame.sub (hz.frame (Nat.le_refl _)) fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _), fun _ h => h⟩
  · exact Frame.sub (hz.frame (Nat.le_refl _)) fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact ⟨R, List.mem_append_left _ hR, hsub⟩

section
variable {p : Spec.MlDsa.Params}

theorem epiWipe_eq (p : Spec.MlDsa.Params) : epiWipe p = [.mov32 .rax (.reg .r15), .mov .r9 (.reg .rbx),
    .mov .r15 (.mem (at_ .rbx 880)), .mov .r14 (.mem (at_ .rbx 872)), .mov .r13 (.mem (at_ .rbx 864)),
    .mov .r12 (.mem (at_ .rbx 856)), .mov .rbx (.mem (at_ .rbx 840)),
    .mov32 .r10 (.imm (BitVec.ofNat 32 (oA p / 64))), .xop (.bin .pxor .xmm0 .xmm0)] := rfl

/-- `topEpi`, keeping `scratch`'s address in `r9`, with `r10` and `xmm0` set for `zeroBlocks`. -/
theorem epiWipe_ok {σ s : State} (h : Top σ s)
    (hin : ∀ k < 6, InRegions (s.rd ++ s.wr) (pa s (sc (oSV + 8 * k))) 8) :
    WP isa (.block (epiWipe p)) s fun s' => (s'.gpr .rax).setWidth 32 = (s.gpr .r15).setWidth 32 ∧
      gprPreserved σ s' ∧ s'.mem = s.mem ∧ s'.gpr .r9 = s.gpr .rbx ∧
      s'.gpr .r10 = (BitVec.ofNat 32 (oA p / 64)).setWidth 64 ∧ s'.xmm .xmm0 = 0 ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  have e : ∀ k < 6, s.mem.readW (s.gpr .rbx + BitVec.ofNat 64 (840 + 8 * k)) 64 = σ.gpr (savedReg k) :=
    fun k hk => h.saved k hk
  have i : ∀ k < 6, InRegions (s.rd ++ s.wr) (s.gpr .rbx + BitVec.ofNat 64 (840 + 8 * k)) 8 := hin
  have e0 := e 0 (by decide); have e2 := e 2 (by decide)
  have e3 := e 3 (by decide); have e4 := e 4 (by decide); have e5 := e 5 (by decide)
  have i0 := i 0 (by decide); have i2 := i 2 (by decide)
  have i3 := i 3 (by decide); have i4 := i 4 (by decide); have i5 := i 5 (by decide)
  rw [show savedReg 0 = .rbx from rfl] at e0
  rw [show savedReg 2 = .r12 from rfl] at e2; rw [show savedReg 3 = .r13 from rfl] at e3
  rw [show savedReg 4 = .r14 from rfl] at e4; rw [show savedReg 5 = .r15 from rfl] at e5
  simp only [Nat.reduceMul, Nat.reduceAdd] at e0 e2 e3 e4 e5 i0 i2 i3 i4 i5
  rw [epiWipe_eq]
  refine WP.mono (WP.keep [.rax, .r9, .r15, .r14, .r13, .r12, .rbx, .r10] (Q := fun s' =>
    s'.gpr .rax = BitVec.setWidth 64 ((s.gpr .r15).setWidth 32) ∧ s'.gpr .r9 = s.gpr .rbx ∧ s'.gpr .r15 = σ.gpr .r15 ∧
    s'.gpr .r14 = σ.gpr .r14 ∧ s'.gpr .r13 = σ.gpr .r13 ∧ s'.gpr .r12 = σ.gpr .r12 ∧
    s'.gpr .rbx = σ.gpr .rbx ∧ s'.gpr .r10 = (BitVec.ofNat 32 (oA p / 64)).setWidth 64 ∧ s'.mem = s.mem ∧
    s'.xmm .xmm0 = 0)
    (by xrun [i0, i2, i3, i4, i5, e0, e2, e3, e4, e5, XOp.exec, XBinOp.eval, State.setXmm, BitVec.xor_self])
    (by rfl))
    fun s' ⟨⟨hax, h9, h15, h14, h13, h12, hbx, h10, hm, hx⟩, k⟩ => ⟨?_, ⟨fun r hr => ?_, ?_⟩, hm, h9, h10, hx, k.2.1, k.2.2⟩
  · rw [hax]; apply BitVec.eq_of_toNat_eq; simp
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hbx, by rw [k.gpr (by decide), h.bp], by rw [k.gpr (by decide), h.rsp], h12, h13, h14, h15]
  · rw [hm]; exact h.ret

end

end VG.Proof.MlDsa.X86_64.Sign
