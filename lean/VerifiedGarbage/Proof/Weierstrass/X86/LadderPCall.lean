module

public import VerifiedGarbage.Proof.Weierstrass.Point0Contract
public import VerifiedGarbage.Proof.Weierstrass.Env
import VerifiedGarbage.Proof.Weierstrass.X86.Fprog
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Weierstrass.X86.Copy
public import VerifiedGarbage.Impl.Weierstrass.X86.LadderP
import VerifiedGarbage.Proof.Framework.X86.CallWith
import VerifiedGarbage.Proof.Mont.X86.Chain
public import VerifiedGarbage.Proof.Weierstrass.X86.MontShared
public import VerifiedGarbage.Impl.Weierstrass.X86.Point
import VerifiedGarbage.Proof.Mont.X86.Instr

/-! ### `Weierstrass.X86.PointCall`, which this module and modules that import it used -/

section

/-!
# Calls of the Montgomery functions from a point function, on x86 (32-bit)

`callB enc f body o a b` (`Impl/Weierstrass/X86/Point.lean`) is `callOp`:
it pushes the working space at `edi` and the offsets `enc o`, `enc a` and
`enc b` as the arguments of the function `f`, whose code is `body`, and calls
it (`callB_ok`). As `callOp_ok` (`MontShared.lean`), from the point function's
view of its state (`ScrP`: `edi` and its argument the working space's base,
the working space writable, the stack the call uses apart from it), the call
changes only `eax`, `ecx` and `edx`, the number at `o`, the functions' own working space and memory
outside the working space, but none of it outside the working space and the
20 bytes below `esp` (`CallKeepB`), and does what `body` does.
`mulCallB_ok`, `addCallB_ok` and `subCallB_ok` are the calls of `mulFn`,
`addFn` and `subFn`.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86.Point

open VG VG.X86 VG.X86.Wp VG.Impl.Mont VG.Impl.Mont.X86 VG.Impl.Weierstrass.X86.Mont
open VG.Impl.Weierstrass.X86.Point
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Weierstrass.X86.Mont

/-- The point function's argument is the working space's base `base`,
readable; the working space is writable, below `2³²`; and the stack a call
uses is apart from it. -/
structure ArgP (s : State) (base : Addr) : Prop where
  ws : (arg s 0).setWidth 64 = base
  rd : (⟨argAddr s 0, 4⟩ : Region) ∈ s.rd
  wr : (⟨base, 8192⟩ : Region) ∈ s.wr
  nowrap : base.toNat + 8192 ≤ 2 ^ 32
  stk : StkOk (s.gpr .esp) base 8192
  sp_fit : (s.gpr .esp).toNat + 8 ≤ 2 ^ 32
  args_ws : Region.Disjoint ⟨argAddr s 0, 4⟩ ⟨base, 8192⟩

/-- The point function's view of the state after its entry: also `edi` is
the working space's base. -/
structure ScrP (s : State) (base : Addr) : Prop extends ArgP s base where
  edi : (s.gpr .edi).setWidth 64 = base

/-- What a call writing `[o]` keeps: the registers but `eax`, `ecx` and
`edx`, the regions, the memory but `callW`, and the memory outside the
working space and the 20 bytes below `esp`. -/
structure CallKeepB (k : Nat) (base : Addr) (o : Nat) (s s' : State) : Prop where
  gpr : ∀ r, r ∉ [Reg.eax, .ecx, .edx] → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  mem : Outs base (callW k o) s.mem s'.mem
  fr : Frame [⟨base, 8192⟩, below (s.gpr .esp) 20] s.mem s'.mem

theorem argAddr0_toNat (s : State) (h : (s.gpr .esp).toNat + 8 ≤ 2 ^ 32) :
    (argAddr s 0).toNat = (s.gpr .esp).toNat + 4 := by
  simp only [argAddr, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega_arith

theorem below_toNat (sp : BitVec 32) {n : Nat} (h : n ≤ sp.toNat) : (below sp n).base.toNat = sp.toNat - n := by
  show ((sp - BitVec.ofNat 32 n).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, sub_toNat h]; omega_arith

/-- The argument is apart from the 20 bytes below `esp`. -/
theorem args_below {s : State} (h20 : 20 ≤ (s.gpr .esp).toNat) (h : (s.gpr .esp).toNat + 8 ≤ 2 ^ 32) :
    Region.Disjoint ⟨argAddr s 0, 4⟩ (below (s.gpr .esp) 20) :=
  Region.disjoint_of_le (.inr (by
    show (below (s.gpr .esp) 20).base.toNat + 20 ≤ (argAddr s 0).toNat
    rw [below_toNat _ h20, argAddr0_toNat s h]; omega_arith))
    (by show (argAddr s 0).toNat + 4 ≤ _; rw [argAddr0_toNat s h]; omega_arith)
    (by show (below (s.gpr .esp) 20).base.toNat + 20 ≤ _; rw [below_toNat _ h20]; omega_arith)

/-- The argument survives a change of memory within the working space and
the stack below `esp`. -/
theorem ScrP.keep {s s' : State} {base : Addr} (hs : ScrP s base) (hsp : s'.gpr .esp = s.gpr .esp)
    (hedi : s'.gpr .edi = s.gpr .edi)
    (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr)
    (hf : Frame [⟨base, 8192⟩, below (s.gpr .esp) 20] s.mem s'.mem) : ScrP s' base := by
  obtain e : argAddr s' 0 = argAddr s 0 := by simp only [argAddr, hsp]
  obtain harg : arg s' 0 = arg s 0 := by
    simp only [arg, e]
    refine hf.readW (r := ⟨argAddr s 0, 4⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hs.args_ws
    · exact args_below hs.stk.1 hs.sp_fit
  exact ⟨⟨by rw [harg]; exact hs.ws, by rw [hrd, e]; exact hs.rd, by rw [hwr]; exact hs.wr, hs.nowrap,
    by rw [hsp]; exact hs.stk, by rw [hsp]; exact hs.sp_fit, by rw [e]; exact hs.args_ws⟩, by rw [hedi]; exact hs.edi⟩

/-- A call of `body`, which from the working space `ws` and the offsets
`enc o`, `enc a` and `enc b` as its arguments changes only `[enc o]` and its
own working space, preserves the callee-saved registers, and relates the
memory before and after by `V`. -/
theorem callB_ok {enc : Nat → Nat} {f : String} {body : Prog isa} (hsp : NoSp body) (hst : stackUse body = 0)
    {k : Nat} (hk0 : 0 < k) (hk9 : k ≤ 9) {s : State} {base : Addr} (hs : ScrP s base) {o a b : Nat}
    (ho : enc o + 8 * k ≤ own k) (ha : enc a + 8 * k ≤ own k) (hb : enc b + 8 * k ≤ own k)
    {V : Mem → Mem → Prop}
    (hbody : ∀ t, Pre k t → wsOf t = base → (arg t 1).toNat = enc o → (arg t 2).toNat = enc a →
      (arg t 3).toNat = enc b → Frame [below (s.gpr .esp) 20] s.mem t.mem →
      WP isa body t fun t' => abiPreserved t t' ∧ Outs base (outs k t) t.mem t'.mem ∧ V t.mem t'.mem) :
    WP isa (callB enc f body o a b) s fun s' => CallKeepB k base (enc o) s s' ∧
      ∃ m m', Frame [below (s.gpr .esp) 20] s.mem m ∧ V m m' ∧ Frame [below (s.gpr .esp) 20] m' s'.mem := by
  obtain hown := (saveAt_le hk0 hk9).2
  have hn := hs.nowrap
  obtain ⟨h20, hz⟩ := hs.stk
  obtain hspN := (s.gpr .esp).isLt
  rw [callB, callOp]
  refine WP.seq (wp_movS rfl fun s₁ u₁ _ => wp_movS rfl fun s₂ u₂ _ => wp_movS rfl fun s₃ u₃ _ =>
    WP.block_nil ?_)
  obtain g : ∀ r, r ∉ [Reg.eax, .ecx, .edx] → s₃.gpr r = s.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [u₃.other _ hr.2.2, u₂.other _ hr.2.1, u₁.other _ hr.1]
  obtain m₃ : s₃.mem = s.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  obtain rd₃ : s₃.rd = s.rd := by rw [u₃.rd, u₂.rd, u₁.rd]
  obtain wr₃ : s₃.wr = s.wr := by rw [u₃.wr, u₂.wr, u₁.wr]
  obtain esp₃ : s₃.gpr .esp = s.gpr .esp := g _ (by decide)
  obtain edi₃ : s₃.gpr .edi = s.gpr .edi := g _ (by decide)
  obtain eax₃ : s₃.gpr .eax = BitVec.ofNat 32 (enc b) := by
    rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr]
  obtain ecx₃ : s₃.gpr .ecx = BitVec.ofNat 32 (enc a) := by rw [u₃.other _ (by decide), u₂.gpr]
  have edx₃ : s₃.gpr .edx = BitVec.ofNat 32 (enc o) := u₃.gpr
  obtain hfit : 4 * [Reg.eax, .ecx, .edx, .edi].length + 4 ≤ (s₃.gpr .esp).toNat := by
    rw [esp₃]; simp only [List.length_cons, List.length_nil]; omega_arith
  -- The callee's view.
  let t := ((pushed [Reg.eax, .ecx, .edx, .edi] s₃).callEntry).withRegions
    [below (s₃.gpr .esp) 16] [⟨base, 8192⟩]
  obtain targ : ∀ i (hi : i < 4), arg t i = s₃.gpr ([Reg.eax, .ecx, .edx, .edi][3 - i]'(by simp; omega_arith)) :=
    fun i hi => callEntry_arg hfit (by decide) (by simpa using hi)
  obtain a0 : arg t 0 = s.gpr .edi := by rw [targ 0 (by decide)]; exact edi₃
  obtain hlt : ∀ x, x < 4096 → (BitVec.ofNat 32 x).toNat = x := fun x hx => by
    rw [BitVec.toNat_ofNat]; omega_arith
  obtain a1 : (arg t 1).toNat = enc o := by
    rw [targ 1 (by decide)]; show (s₃.gpr .edx).toNat = enc o; rw [edx₃, hlt _ (by omega_arith)]
  obtain a2 : (arg t 2).toNat = enc a := by
    rw [targ 2 (by decide)]; show (s₃.gpr .ecx).toNat = enc a; rw [ecx₃, hlt _ (by omega_arith)]
  obtain a3 : (arg t 3).toNat = enc b := by
    rw [targ 3 (by decide)]; show (s₃.gpr .eax).toNat = enc b; rw [eax₃, hlt _ (by omega_arith)]
  obtain hws : wsOf t = base := by show (arg t 0).setWidth 64 = base; rw [a0]; exact hs.edi
  obtain hwsN : (arg t 0).toNat = base.toNat := by
    rw [a0, ← hs.edi, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (s.gpr .edi).isLt
      (Nat.pow_le_pow_right (by decide) (by decide)))]
  obtain espT : (t.gpr .esp).toNat = (s.gpr .esp).toNat - 20 := by
    show ((pushed _ s₃).callEntry.gpr .esp).toNat = _
    rw [callEntry_espNat hfit, esp₃]; rfl
  obtain argA : argAddr t 0 = (s₃.gpr .esp - BitVec.ofNat 32 16).setWidth 64 := callEntry_argAddr0 _ _
  obtain argN : (argAddr t 0).toNat = (s.gpr .esp).toNat - 16 := by
    rw [argA, esp₃, BitVec.toNat_setWidth, sub_toNat (by omega_arith)]
    exact Nat.mod_eq_of_lt (by omega_arith)
  obtain retN : ((t.gpr .esp).setWidth 64).toNat = (s.gpr .esp).toNat - 20 := by
    rw [BitVec.toNat_setWidth, espT]; exact Nat.mod_eq_of_lt (by omega_arith)
  obtain fr : Frame [below (s.gpr .esp) 20] s.mem t.mem := by
    have := callEntry_frame hfit (rs := [Reg.eax, .ecx, .edx, .edi]) (by decide)
    rw [m₃, esp₃] at this
    exact this
  obtain hpre : Pre k t := by
    obtain hwsT : (wsOf t).toNat = base.toNat := by rw [hws]
    refine ⟨by show [below (s₃.gpr .esp) 16] = [(⟨argAddr t 0, 16⟩ : Region)]; rw [argA],
      by show [(⟨base, 8192⟩ : Region)] = _; rw [hws], by rw [hwsN]; exact hn, by rw [espT]; omega_arith,
      Region.disjoint_of_le (by simp only; rw [argN, hwsT]; omega_arith) (by simp only; rw [argN]; omega_arith)
        (by simp only; rw [hwsT]; omega_arith),
      Region.disjoint_of_le (by simp only; rw [retN, hwsT]; omega_arith) (by simp only; rw [retN]; omega_arith)
        (by simp only; rw [hwsT]; omega_arith),
      hk0, hk9, by rw [a1]; exact ho, by rw [a2]; exact ha, by rw [a3]; exact hb⟩
  let K : Contract isa :=
    { pre := fun u => Pre k u ∧ wsOf u = base ∧ (arg u 1).toNat = enc o ∧ (arg u 2).toNat = enc a ∧
        (arg u 3).toNat = enc b ∧ Frame [below (s.gpr .esp) 20] s.mem u.mem
      post := fun u u' => Outs base (outs k u) u.mem u'.mem ∧ V u.mem u'.mem
      pub := fun _ _ => True }
  refine WP.callWith (k := K) (fun u ⟨h1, h2, h3, h4, h5, h6⟩ => by
      obtain ⟨tr, u', he, A, O, W⟩ := hbody u h1 h2 h3 h4 h5 h6
      exact ⟨tr, u', he, A, O, W⟩) hsp (by decide) (by decide)
    (by rw [hst]; exact hfit) (rd := [below (s₃.gpr .esp) 16]) (wr := [⟨base, 8192⟩])
    ⟨⟨hpre, hws, a1, a2, a3, fr⟩, ?_, ?_⟩ ?_
  · refine Covers.append_left (Covers.of_mem fun r hr => ?_) (Covers.of_mem fun r hr => ?_)
    · rw [List.mem_singleton.mp hr]; simp
    · rw [List.mem_singleton.mp hr, wr₃]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hs.wr)
  · exact Covers.of_mem fun r hr => by rw [List.mem_singleton.mp hr, wr₃]; exact List.mem_cons_of_mem _ hs.wr
  intro s' rd' wr' cs' F' ⟨s₂, m₂, O₂, V₂⟩
  rw [hst, esp₃] at F'
  obtain m₂ : Frame [below (s.gpr .esp) 20] s₂.mem s'.mem := by
    rw [esp₃] at m₂; exact Frame.below_mono (wr := []) m₂ (by decide) h20
  refine ⟨⟨fun r hr => ?_, by rw [rd', rd₃], by rw [wr', wr₃], fun x hx => ?_, ?_⟩, t.mem, s₂.mem, fr, V₂, m₂⟩
  · rw [← g r hr]
    refine cs' r ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3⟩ := hr
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false]
    revert h1 h2 h3; cases r <;> decide
  · by_cases hzx : (below (s.gpr .esp) 20).Contains x 1
    · have h1 : 8192 ≤ ofs base x := by
        have hn' := hs.nowrap
        simp only [Region.Contains] at hzx
        simp only [ofs]
        obtain e : ((s.gpr .esp - BitVec.ofNat 32 20).setWidth 64).toNat = (s.gpr .esp).toNat - 20 := by
          rw [BitVec.toNat_setWidth, sub_toNat h20]
          exact Nat.mod_eq_of_lt (by omega_arith)
        generalize ((s.gpr .esp - BitVec.ofNat 32 20).setWidth 64) = z at hzx e
        bv_omega_arith
      obtain h2 := hx outW (by simp)
      obtain h3 : ofs base x < 2 ^ 64 := (x - base).isLt
      simp only at h2
      omega_arith
    · rw [m₂ x (fun r hr => by rw [List.mem_singleton.mp hr]; exact hzx), O₂ x fun r hr => ?_]
      · exact fr x fun r hr => by rw [List.mem_singleton.mp hr]; exact hzx
      simp only [outs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [a1]; exact hx _ (List.mem_cons_self ..)
      · exact hx _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · rw [← m₃]
    refine F'.mono fun r hr => ?_
    simp only [List.mem_append, List.mem_singleton] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hr with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl

/-- The stack a call uses is past the working space. -/
theorem zone_ofsP {s : State} {base : Addr} (hs : ScrP s base) {x : Addr}
    (hx : (below (s.gpr .esp) 20).Contains x 1) : 8192 ≤ ofs base x := by
  obtain ⟨h20, hz⟩ := hs.stk
  have hn := hs.nowrap
  obtain hsp := (s.gpr .esp).isLt
  simp only [Region.Contains] at hx
  simp only [ofs]
  obtain e : ((s.gpr .esp - BitVec.ofNat 32 20).setWidth 64).toNat = (s.gpr .esp).toNat - 20 := by
    rw [BitVec.toNat_setWidth, sub_toNat h20]
    exact Nat.mod_eq_of_lt (by omega_arith)
  generalize ((s.gpr .esp - BitVec.ofNat 32 20).setWidth 64) = z at hx e
  bv_omega_arith

/-- Memory that changed only in the stack a call uses keeps the working space. -/
theorem frame_val32P {s : State} {base : Addr} (hs : ScrP s base) {m m' : Mem}
    (hF : Frame [below (s.gpr .esp) 20] m m') {d n : Nat} (h : d + 4 * n ≤ 8192) :
    val32 m' base d n = val32 m base d n := by
  have hn := hs.nowrap
  refine val32_congr fun j hj => congrArg BitVec.toNat (Mem.readW_congr fun i hi => hF _ fun r hr hc => ?_)
  rw [List.mem_singleton.mp hr] at hc
  have := zone_ofsP hs hc
  rw [ofs_off base (by omega_arith)] at this
  omega_arith

section
variable {enc : Nat → Nat} {S : Impl.Weierstrass.Mont.Modulus} (hF : FnOk S) {s : State} {base : Addr}
  (hs : ScrP s base) {o a b : Nat}
  (ho : enc o + 8 * S.k ≤ own S.k) (ha : enc a + 8 * S.k ≤ own S.k) (hb : enc b + 8 * S.k ≤ own S.k)
include hF hs ho ha hb

/-- `[o] = [a] [b] R⁻¹ mod m` by a call of `vg_<curve>_mul_mod_<p|n>`. -/
theorem mulCallB_ok (hB : wordsVal s.mem base (enc b) S.k < S.m) (hu0 : stackUse (mulFn S.k S.m) = 0) :
    WP isa (callB enc (S.fn "mul") (mulFn S.k S.m) o a b) s fun s' => CallKeepB S.k base (enc o) s s' ∧
      wordsVal s'.mem base (enc o) S.k < S.m ∧
      wordsVal s'.mem base (enc o) S.k * 2 ^ (64 * S.k) % S.m =
        wordsVal s.mem base (enc a) S.k * wordsVal s.mem base (enc b) S.k % S.m := by
  obtain hown := (saveAt_le hF.mul.k0 hF.k9).2
  refine WP.mono (callB_ok hF.nsMul hu0 hF.mul.k0 hF.k9 hs ho ha hb
    (V := fun m m' => val32 m' base (enc o) (2 * S.k) < S.m ∧
      val32 m' base (enc o) (2 * S.k) * 2 ^ (64 * S.k) % S.m =
        val32 m base (enc a) (2 * S.k) * val32 m base (enc b) (2 * S.k) % S.m)
    fun t hp hws h1 h2 h3 hfr => ?_) fun s' ⟨K, m, m', hm, ⟨V₁, V₂⟩, hm'⟩ => ?_
  · refine WP.mono (mulFn_ok hF.mul hp hF.nsMul hF.fpMul (by rw [hu0]; omega_arith)
      (by rw [hu0]; exact below_zero_disjoint _ _) (by
      rw [hws, h3, frame_val32P hs hfr (by omega_arith), ← wordsVal_eq_val32]; exact hB))
      fun t' ⟨A, O, L, C⟩ => ⟨A, hws ▸ OutsSp.outs0 (hu0 ▸ O), ?_⟩
    rw [hws, h1] at L
    rw [hws, h1, h2, h3] at C
    exact ⟨L, C⟩
  · rw [frame_val32P hs hm (by omega_arith), frame_val32P hs hm (by omega_arith),
      ← frame_val32P hs hm' (by omega_arith)] at V₂
    rw [← frame_val32P hs hm' (by omega_arith)] at V₁
    refine ⟨K, ?_, ?_⟩
    · rw [wordsVal_eq_val32]; exact V₁
    · rw [wordsVal_eq_val32, wordsVal_eq_val32, wordsVal_eq_val32]; exact V₂

/-- `[o] = [a] + [b] mod m` by a call of `vg_<curve>_add_mod_<p|n>`. -/
theorem addCallB_ok (hAB : wordsVal s.mem base (enc a) S.k + wordsVal s.mem base (enc b) S.k < 2 * S.m) :
    WP isa (callB enc (S.fn "add") (addFn S.k S.m) o a b) s fun s' => CallKeepB S.k base (enc o) s s' ∧
      wordsVal s'.mem base (enc o) S.k =
        (wordsVal s.mem base (enc a) S.k + wordsVal s.mem base (enc b) S.k) % S.m := by
  obtain hown := (saveAt_le hF.mul.k0 hF.k9).2
  refine WP.mono (callB_ok hF.nsAdd rfl hF.mul.k0 hF.k9 hs ho ha hb
    (V := fun m m' => val32 m' base (enc o) (2 * S.k) =
      (val32 m base (enc a) (2 * S.k) + val32 m base (enc b) (2 * S.k)) % S.m)
    fun t hp hws h1 h2 h3 hfr => ?_) fun s' ⟨K, m, m', hm, V, hm'⟩ => ?_
  · refine WP.mono (addFn_ok hF.mul hp (by
      rw [hws, h2, h3, frame_val32P hs hfr (by omega_arith), frame_val32P hs hfr (by omega_arith), ← wordsVal_eq_val32,
        ← wordsVal_eq_val32]; exact hAB))
      fun t' ⟨A, O, L⟩ => ⟨A, hws ▸ O, ?_⟩
    rw [hws, h1, h2, h3] at L
    exact L
  · rw [frame_val32P hs hm (by omega_arith), frame_val32P hs hm (by omega_arith),
      ← frame_val32P hs hm' (by omega_arith)] at V
    refine ⟨K, ?_⟩
    rw [wordsVal_eq_val32, wordsVal_eq_val32, wordsVal_eq_val32]; exact V

/-- `[o] = [a] - [b] mod m` by a call of `vg_<curve>_sub_mod_<p|n>`. -/
theorem subCallB_ok (hA : wordsVal s.mem base (enc a) S.k < S.m) (hB : wordsVal s.mem base (enc b) S.k < S.m) :
    WP isa (callB enc (S.fn "sub") (subFn S.k S.m) o a b) s fun s' => CallKeepB S.k base (enc o) s s' ∧
      wordsVal s'.mem base (enc o) S.k =
        (wordsVal s.mem base (enc a) S.k + S.m - wordsVal s.mem base (enc b) S.k) % S.m := by
  obtain hown := (saveAt_le hF.mul.k0 hF.k9).2
  refine WP.mono (callB_ok hF.nsSub rfl hF.mul.k0 hF.k9 hs ho ha hb
    (V := fun m m' => val32 m' base (enc o) (2 * S.k) =
      (val32 m base (enc a) (2 * S.k) + S.m - val32 m base (enc b) (2 * S.k)) % S.m)
    fun t hp hws h1 h2 h3 hfr => ?_) fun s' ⟨K, m, m', hm, V, hm'⟩ => ?_
  · refine WP.mono (subFn_ok hF.mul hp
      (by rw [hws, h2, frame_val32P hs hfr (by omega_arith), ← wordsVal_eq_val32]; exact hA)
      (by rw [hws, h3, frame_val32P hs hfr (by omega_arith), ← wordsVal_eq_val32]; exact hB))
      fun t' ⟨A, O, L⟩ => ⟨A, hws ▸ O, ?_⟩
    rw [hws, h1, h2, h3] at L
    exact L
  · rw [frame_val32P hs hm (by omega_arith), frame_val32P hs hm (by omega_arith),
      ← frame_val32P hs hm' (by omega_arith)] at V
    refine ⟨K, ?_⟩
    rw [wordsVal_eq_val32, wordsVal_eq_val32, wordsVal_eq_val32]; exact V

end

end VG.Proof.Weierstrass.X86.Point

end

end

/-! ### `Weierstrass.X86.PointFn`, which only this module used -/

section

/-! ### `Weierstrass.X86.PointFprog`, which only this module used -/

section

/-!
# Field programs on slots at offsets known at run time, on x86 (32-bit)

`fprogB σ S ops` (`Impl/Weierstrass/X86/Point.lean`) runs the field
operations `ops`, on slots named by number, each slot `x` at the offset
`σ x`, by calls of the functions of the modulus `S`. As on 32-bit ARM
(`Proof/Weierstrass/Arm/PointFprog.lean`), what the slots stand for (`toM`)
follows `runOps ops` (`fprogB_ok`), and only the slots the program writes
(`W`) must be apart from every other (`LayR`). `opsB_ok` runs a formula on
the function's slots (`OpsOk`), such as the complete addition
(`rcbIds_opsOk`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86.Point

open VG VG.X86 VG.X86.Wp VG.Impl.Mont VG.Impl.Mont.X86 VG.Impl.Weierstrass.X86.Mont
open VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Weierstrass.X86.Point
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86.Mont

/-- The slots `x < N` at offsets `σ x` of numbers of `k` words: below the
functions' own working space, and each of `W` apart from every other. -/
structure LayR (k N : Nat) (W : List Nat) (σ : Nat → Nat) : Prop where
  le : ∀ x < N, σ x + 8 * k ≤ own k
  apart : ∀ w ∈ W, ∀ x < N, x ≠ w → σ x + 8 * k ≤ σ w ∨ σ w + 8 * k ≤ σ x

/-- The state holds the environment `E` in Montgomery's form in the slots `V`
(below `N`), below `m`, in the point function's view (`ScrP`). -/
structure InvR (k N : Nat) (σ : Nat → Nat) (base : Addr) (m : Nat) [NeZero m]
    (V : List Nat) (E : Nat → Fin m) (s : State) : Prop where
  scr : ScrP s base
  ids : ∀ x ∈ V, x < N
  lt : ∀ x ∈ V, wordsVal s.mem base (σ x) k < m
  val : ∀ x ∈ V, toM m (2 ^ (64 * k)) (wordsVal s.mem base (σ x) k) = E x

/-- What a program writing the slots `W` keeps: the registers but `eax`,
`ecx` and `edx`, the regions, the memory but the slots `W`, the
functions' own working space and memory outside the working space, and
the memory outside the working space and the 20 bytes below `esp`. -/
structure KeepR (k : Nat) (σ : Nat → Nat) (base : Addr) (W : List Nat) (s s' : State) : Prop where
  gpr : ∀ r, r ∉ [Reg.eax, .ecx, .edx] → s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  mem : Outs base (W.map (fun w => (σ w, 8 * k)) ++ [(own k, 64 * k), outW]) s.mem s'.mem
  fr : Frame [⟨base, 8192⟩, below (s.gpr .esp) 20] s.mem s'.mem

theorem KeepR.refl (k : Nat) (σ : Nat → Nat) (base : Addr) (W : List Nat) (s : State) : KeepR k σ base W s s :=
  ⟨fun _ _ => rfl, rfl, rfl, Outs.refl _ _ _, Frame.refl _ _⟩

theorem KeepR.trans {k : Nat} {σ : Nat → Nat} {base : Addr} {W : List Nat} {s₁ s₂ s₃ : State}
    (h₁ : KeepR k σ base W s₁ s₂) (h₂ : KeepR k σ base W s₂ s₃) : KeepR k σ base W s₁ s₃ :=
  ⟨fun r hr => (h₂.gpr r hr).trans (h₁.gpr r hr), h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr, h₁.mem.trans h₂.mem,
    h₁.fr.trans (by rw [← h₁.gpr .esp (by decide)]; exact h₂.fr)⟩

theorem KeepR.mono {k : Nat} {σ : Nat → Nat} {base : Addr} {W W' : List Nat} {s s' : State}
    (h : KeepR k σ base W s s') (hW : ∀ w ∈ W, w ∈ W') : KeepR k σ base W' s s' :=
  ⟨h.gpr, h.rd, h.wr, h.mem.mono fun r hr => by
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with ⟨w, hw, rfl⟩ | hr
    · exact .inl ⟨w, hW w hw, rfl⟩
    · exact .inr hr, h.fr⟩

/-- A call's frame, as a program's. -/
theorem KeepR.of_call {k : Nat} {σ : Nat → Nat} {base : Addr} {o : Nat} {s s' : State}
    (h : CallKeepB k base (σ o) s s') : KeepR k σ base [o] s s' :=
  ⟨h.gpr, h.rd, h.wr, h.mem.mono (by
    intro r hr
    simp only [callW, List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false]
    rcases hr with rfl | rfl | rfl <;> simp), h.fr⟩

/-- An operation writing `o`, which then holds `v`, keeps the invariant. -/
theorem InvR.update {k N : Nat} {σ : Nat → Nat} {base : Addr} {m : Nat} [NeZero m]
    {W : List Nat} (hL : LayR k N W σ) {V : List Nat} {E : Nat → Fin m} {s s' : State}
    (hI : InvR k N σ base m V E s) {o : Nat} (hoW : o ∈ W) (hoN : o < N) (hk : KeepR k σ base [o] s s')
    (hr : wordsVal s'.mem base (σ o) k < m) {v : Fin m}
    (hv : toM m (2 ^ (64 * k)) (wordsVal s'.mem base (σ o) k) = v) :
    InvR k N σ base m (o :: V) (Fun.update E o v) s' := by
  have hn := hI.scr.nowrap
  obtain heq : ∀ x ∈ V, x ≠ o → wordsVal s'.mem base (σ x) k = wordsVal s.mem base (σ x) k := by
    intro x hx hxo
    obtain hxN := hI.ids x hx
    obtain h1 := hL.le x hxN
    obtain h2 := hL.apart o hoW x hxN hxo
    obtain hown : own k ≤ 4096 := Nat.sub_le _ _
    refine Outs.wordsVal hk.mem (fun r hr => ?_) (by omega_using [h1, hown])
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h2
    · exact .inl h1
    · exact .inl (show σ x + 8 * k ≤ 8192 by omega_using [h1, hown])
  refine ⟨hI.scr.keep (hk.gpr .esp (by decide)) (hk.gpr .edi (by decide)) hk.rd hk.wr hk.fr, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hoN
    · exact hI.ids x hx
  · intro x hx
    by_cases hxo : x = o
    · subst hxo; exact hr
    · have hx' := List.mem_of_ne_of_mem hxo hx
      rw [heq x hx' hxo]; exact hI.lt x hx'
  · intro x hx
    by_cases hxo : x = o
    · subst hxo; rw [Fun.update_self]; exact hv
    · have hx' := List.mem_of_ne_of_mem hxo hx
      rw [heq x hx' hxo, Fun.update_of_ne hxo]
      exact hI.val x hx'

/-- One operation. -/
theorem fopB_ok {k N : Nat} {σ : Nat → Nat} {base : Addr} {S : Impl.Weierstrass.Mont.Modulus}
    [NeZero S.m] (hF : FnOk S) (hu0 : stackUse (mulFn S.k S.m) = 0) (hk : S.k = k) {W : List Nat} (hL : LayR k N W σ)
    (hm : UnitMod S.m (2 ^ (64 * k))) {V : List Nat} {E : Nat → Fin S.m} {s : State}
    (hI : InvR k N σ base S.m V E s) {op : FOp} (hW : op.out ∈ W) (hN : ∀ x ∈ op.out :: op.ins, x < N)
    (hR : ∀ x ∈ op.ins, x ∈ V) :
    WP isa (opCodeB σ S op) s fun s' =>
      KeepR k σ base [op.out] s s' ∧ InvR k N σ base S.m (op.out :: V) (op.run E) s' := by
  subst hk
  cases op with
  | mul o a b =>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hW hN hR
    refine WP.mono (mulCallB_ok (enc := σ) hF hI.scr (hL.le o hN.1) (hL.le a hN.2.1) (hL.le b hN.2.2)
        (hI.lt b hR.2) hu0)
      fun s' ⟨K, hlt, heq⟩ => ?_
    refine ⟨.of_call K, hI.update hL hW hN.1 (.of_call K) hlt ?_⟩
    rw [toM_mul hm heq, hI.val a hR.1, hI.val b hR.2]
  | add o a b =>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hW hN hR
    obtain hA := hI.lt a hR.1
    obtain hB := hI.lt b hR.2
    refine WP.mono (addCallB_ok (enc := σ) hF hI.scr (hL.le o hN.1) (hL.le a hN.2.1) (hL.le b hN.2.2)
        (by omega_using [hA, hB]))
      fun s' ⟨K, heq⟩ => ?_
    refine ⟨.of_call K, hI.update hL hW hN.1 (.of_call K) ?_ ?_⟩
    · rw [heq]; exact Nat.mod_lt _ (by omega_using [hA])
    · rw [heq, toM_add, hI.val a hR.1, hI.val b hR.2]
  | sub o a b =>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hW hN hR
    obtain hA := hI.lt a hR.1
    obtain hB := hI.lt b hR.2
    refine WP.mono (subCallB_ok (enc := σ) hF hI.scr (hL.le o hN.1) (hL.le a hN.2.1) (hL.le b hN.2.2)
        hA hB)
      fun s' ⟨K, heq⟩ => ?_
    refine ⟨.of_call K, hI.update hL hW hN.1 (.of_call K) ?_ ?_⟩
    · rw [heq]; exact Nat.mod_lt _ (by omega_using [hA])
    · rw [heq, toM_sub (by omega_using [hB]), hI.val a hR.1, hI.val b hR.2]

/-- A field program. -/
theorem fprogB_ok {k N : Nat} {σ : Nat → Nat} {base : Addr} {S : Impl.Weierstrass.Mont.Modulus}
    [NeZero S.m] (hF : FnOk S) (hu0 : stackUse (mulFn S.k S.m) = 0) (hk : S.k = k) {W : List Nat} (hL : LayR k N W σ)
    (hm : UnitMod S.m (2 ^ (64 * k))) :
    ∀ (ops : List FOp) {V : List Nat} {E : Nat → Fin S.m} {s : State},
      InvR k N σ base S.m V E s → (∀ op ∈ ops, op.out ∈ W ∧ ∀ x ∈ op.out :: op.ins, x < N) →
      readsOk ops V = true →
      WP isa (fprogB σ S ops) s fun s' => KeepR k σ base (ops.map FOp.out) s s' ∧
        InvR k N σ base S.m (validAfter ops V) (runOps ops E) s'
  | [], _, _, s, hI, _, _ => WP.block_nil ⟨KeepR.refl _ _ _ _ s, hI⟩
  | op :: ops, V, E, s, hI, hS, hR => by
    simp only [readsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hR
    obtain hop := hS op (List.mem_cons_self ..)
    refine progs_wp _ _ (WP.mono (fopB_ok hF hu0 hk hL hm hI hop.1 hop.2 hR.1) fun s₁ ⟨k₁, I₁⟩ => ?_)
    refine WP.mono (fprogB_ok hF hu0 hk hL hm ops I₁ (fun op' h => hS op' (List.mem_cons_of_mem _ h)) hR.2)
      fun s₂ ⟨k₂, I₂⟩ => ⟨(k₁.mono fun w hw => ?_).trans (k₂.mono fun w hw => ?_), I₂⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      simp [hw]
    · simp [hw]

end VG.Proof.Weierstrass.X86.Point

end

end

/-!
# Complete point addition and doubling as functions, on x86 (32-bit): correctness

`fnOps S dbl ops` (`Impl/Weierstrass/X86/Point.lean`), for field operations
`ops` that write only the result and the temporaries (`OpsOk`), from a
state that its
precondition describes (`PrePt`: the working space the argument, writable,
the arguments, the return address and the stack its calls use apart from
it, and every coordinate it reads below the prime), returns with the
callee-saved registers and the return address kept, the working space
changed only at `O` and in the own working space, and `O`'s coordinates
below the prime, standing for what `ops` computes from what the constants
and the operands stand for (`fnOps_ok`).
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86.Point

open VG VG.X86 VG.X86.Wp VG.Impl.Mont VG.Impl.Mont.X86 VG.Impl.Weierstrass.X86.Mont
open VG.Impl.Weierstrass VG.Impl.Weierstrass.X86 VG.Impl.Weierstrass.X86.Point
open VG.Proof.Mont VG.Proof.Mont.X86 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86.Mont

/-- The numbers of the layout, for `omega`. -/
theorem lay_nums {k : Nat} (hk3 : 3 ≤ k) (hk6 : k ≤ 6) :
    Impl.Weierstrass.Point.ownAt k + 64 + 6 * Impl.Weierstrass.Point.elemBytes k = own k ∧ own k + 64 * k = 4096 ∧ Impl.Weierstrass.Point.elemBytes k = 8 * k ∧
    Impl.Weierstrass.Point.b3At k + Impl.Weierstrass.Point.elemBytes k = Impl.Weierstrass.Point.ownAt k ∧ Impl.Weierstrass.Point.aAt k + Impl.Weierstrass.Point.elemBytes k = Impl.Weierstrass.Point.b3At k ∧
    Impl.Weierstrass.Point.qAt k + 3 * Impl.Weierstrass.Point.elemBytes k = Impl.Weierstrass.Point.aAt k ∧ Impl.Weierstrass.Point.pAt k + 3 * Impl.Weierstrass.Point.elemBytes k = Impl.Weierstrass.Point.qAt k ∧
    Impl.Weierstrass.Point.oAt k + 3 * Impl.Weierstrass.Point.elemBytes k = Impl.Weierstrass.Point.pAt k ∧ 1000 ≤ Impl.Weierstrass.Point.oAt k := by
  unfold Impl.Weierstrass.Point.oAt Impl.Weierstrass.Point.pAt Impl.Weierstrass.Point.qAt Impl.Weierstrass.Point.aAt Impl.Weierstrass.Point.b3At Impl.Weierstrass.Point.ownAt Impl.Weierstrass.Point.elemBytes own Impl.Weierstrass.Mont.ownAt
    Impl.Weierstrass.Mont.ownBytes
  omega

end VG.Proof.Weierstrass.X86.Point

end

end

/-!
# The ladder by calls of the point functions, on x86 (32-bit): copies and calls

`copyPt n o a` copies the point at `a` to `o` (`copyPt_ok`), and
`ptCall S dbl arg` calls `vg_<curve>_point_double` or `vg_<curve>_point_add`
on the working space at `edi`, then loads `edi` again from the caller's
argument holding it (`ptCall_ok`): it changes only `eax`, `ecx` and `edx`,
`O`, the point functions' own working space and the 28 bytes of stack below
`esp`, and `O` then holds `rcbAdd` of what `a`, `3b`, `P` and `Q` (or `P`)
stood for (`ptVal`).
-/

@[expose] public section
