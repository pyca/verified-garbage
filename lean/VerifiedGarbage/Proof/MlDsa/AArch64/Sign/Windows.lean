module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Windows
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Small
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Call
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Base
public import VerifiedGarbage.Proof.MlDsa.RawInverseContract
public import VerifiedGarbage.Proof.MlDsa.Sparse
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Residue
import VerifiedGarbage.Proof.Framework.Omega

/-!
# ML-DSA signing on AArch64: calls of the products by a challenge

`sumWindowsAt` writes `c · s` from the windows of the challenge `c`
(`windowsAt`) and the table of `s` (`smallTableAt`).
-/

@[expose] public section

namespace VG.Proof.MlDsa

open VG VG.Spec VG.Spec.MlDsa
open VG.Proof.MlDsa.Arith

/-- The sum of the windows of the table of `v`, less the bias, is `c · v`. -/
theorem sum_windows {m m' : Mem} {f w e : Addr} {τ b : Nat} {c v : IPoly} (hc : Chal τ c) (hw : WinAt m w c)
    (hs : TableOf 1024 m e b fun i => v[i]!) (hb : b * τ ≤ 4096) (hl : ∀ j < 256, winSum m w e τ j ≤ 4096)
    (hp : ∀ j < 256, (coeffAt m' f j).toInt = (winSum m w e τ j : Int) - (b * τ : Nat)) :
    RawPolyIs m' f (nttInv (multiplyNTT (ntt (toRq c)) (ntt (toRq v)))) := by
  refine ⟨fun j hj => ?_, ext_getElem! fun j hj => ?_⟩
  · have h1 := hl j hj
    have h2 := hp j hj
    rw [h2, q_eq]
    omega_using [h1, hb]
  · rw [inv_mul _ _ hj, getElem!_pos _ j hj]
    simp only [signedPolyAt, Vector.getElem_ofFn]
    have hn (v : Nat) : ofInt (v : Int) = ofNat v := by
      apply Fin.ext
      change ((v : Int) % (q : Int)).toNat % q = v % q
      rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_mod]
    rw [hp j hj, AArch64.Optimized.ofInt_sub, hn, hn, winSum_get hc hw hs.win hj]
    grind

end VG.Proof.MlDsa

namespace VG.Proof.MlDsa.AArch64.Sign

open VG VG.AArch64 VG.Spec.MlDsa
open VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (Ptr Arg callAt sc)
open VG.Proof.MlDsa.AArch64.Optimized.Small
open VG.Spec.Sha3 (bytesAt)

section
variable {S : Nat} {rbs wbs : List (Reg × Nat)}

/-! ## The sums of windows -/

/-- The parameters of the products by the challenge. -/
def csParams (p : Params) : Bool :=
  decide (p.η = 2 ∨ p.η = 4) && decide (0 < p.τ ∧ p.τ ≤ 60 ∧ 0 < 255 / (2 * tabB p.η) ∧ tabB p.η * p.τ ≤ 4096 ∧
    255 / (2 * tabB p.η) * (2 * tabB p.η) ≤ 255 ∧ p.τ * (2 * tabB p.η) ≤ 4096)

/-- What `sumWindowsAt` to `f` of the table at `t` needs of the layout. -/
def csChk (p : Params) (rbs wbs : List (Reg × Nat)) (f t : Ptr) : Bool :=
  inB wbs f 1024 && inB (rbs ++ wbs) f 1024 && inB (rbs ++ wbs) (sc oPS) 244 && inB (rbs ++ wbs) t 768 &&
    sepB rbs wbs f 1024 (sc oPS) 244 && sepB rbs wbs f 1024 t 768 && csParams p

/-- What `sumWindowsAt` needs of the state: the windows of the challenge `c`, and a table at `t`. -/
structure CsIn (p : Params) (c : IPoly) (t : Ptr) (l : List Byte) (s : State) : Prop where
  win : WinAt s.mem (pa s (sc oPS)) c
  tab : TableOf 1024 s.mem (pa s t) (tabB p.η) fun i => (bitUnpack l p.η p.η)[i]!

theorem sumWindows_callee (S : Nat) : CalleeOk S Impl.MlDsa.AArch64.Optimized.Small.sumWindows (sumWindowsContract abi) :=
  CalleeOk.of_ct sumWindows_verified.1 sumWindows_verified.2.1 (by lit_decide) (fun _ _ h => h) (Nat.zero_le _)

private theorem toNat64 {v : Nat} (h : v < 2 ^ 32) : (BitVec.ofNat 64 v).toNat = v := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [h])]

theorem csWin {p : Params} {m : Mem} {w t : Addr} {c : IPoly} {l : List Byte} (hc : csParams p = true) (hC : Chal p.τ c)
    (hw : WinAt m w c) (ht : TableOf 1024 m t (tabB p.η) fun i => (bitUnpack l p.η p.η)[i]!) :
    WinsPre m w t (BitVec.ofNat 64 p.τ).toNat (BitVec.ofNat 64 (255 / (2 * tabBias p))).toNat (BitVec.ofNat 64 (tabBias p * p.τ)).toNat := by
  simp only [csParams, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hη, hp⟩ := hc
  have e : tabBias p = tabB p.η := rfl
  have := Nat.div_le_self 255 (2 * tabB p.η)
  rw [e, toNat64 (by omega_using [hp]), toNat64 (by omega_using [this]), toNat64 (by omega_using [hp])]
  exact (winsPre hη hC hw ht (by omega_using [hp])).1

theorem csPre {p : Params} {s s1 : State} (L : Lay S rbs wbs s) {f t : Ptr} {c : IPoly} {l : List Byte}
    (hc : csChk p rbs wbs f t = true) (hC : Chal p.τ c) (h : CsIn p c t l s) (h1 : Args (sumWindowsArgs p f t) s s1) :
    (sumWindowsContract abi).pre (s1.callEntry.withRegions [⟨pa s (sc oPS), 244⟩, ⟨pa s t, 768⟩] [⟨pa s f, 1024⟩]) := by
  simp only [csChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨_, i1⟩, i2⟩, i3⟩, d12⟩, d13⟩, hp⟩ := hc
  sig_pre [sumWindowsContract, sumWindowsSig, addWindowsSig, abi, argRegs]
  have a5 := h1.1.1 (.x5, .imm (tabBias p * p.τ)) (by simp [sumWindowsArgs])
  rw [Args.r0 h1, Args.r1 h1, Args.r2 h1, Args.r3 h1, Args.r4 h1, a5, Args.mem h1]
  simp only [Arg.val]
  sig_and_intros
  exacts [trivial, trivial, L.disj d12, L.disj d13, L.nwp i1, L.nwp i2, L.nwp i3, csWin hp hC h.win h.tab]

theorem sumWindowsArgs_ok {p : Params} {f t : Ptr} (hf : f.1 ∈ keptRegs) (ht : t.1 ∈ keptRegs) :
    ∀ a ∈ sumWindowsArgs p f t, a.2.Ok ∧ a.1 ∈ argRegs := by
  simp only [sumWindowsArgs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨ptr_ok hf, by decide⟩, ⟨ptr_ok (by simp), by decide⟩, ⟨ptr_ok ht, by decide⟩, ⟨trivial, by decide⟩,
    ⟨trivial, by decide⟩, trivial, by decide⟩

/-- `sumWindowsAt` writes `c · s`. -/
theorem sumWindowsAt_ok {p : Params} {s : State} (L : Lay S rbs wbs s) {f t : Ptr} {c : IPoly} {l : List Byte}
    (hc : csChk p rbs wbs f t = true) (hC : Chal p.τ c) (h : CsIn p c t l s) :
    WP isa (sumWindowsAt p f t) s fun u => PPostB S s u [(f, 1024)] ∧ u.gpr .x24 = s.gpr .x24 ∧
      RawPolyIs u.mem (pa s f) (nttInv (multiplyNTT (ntt (toRq c)) (ntt (toRq (bitUnpack l p.η p.η))))) := by
  have hc' := hc
  simp only [csChk, Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨⟨⟨⟨w1, i1⟩, i2⟩, i3⟩, _⟩, _⟩, hp⟩ := hc'
  refine WP.mono (callAt_ok L.s64 (sumWindows_callee S) (sumWindowsArgs_ok (L.ptrBs i1) (L.ptrBs i3)) (by simp)
    (fun s1 h1 => csPre L hc hC h h1) (Covers.cons (L.cR i2) (Covers.cons (L.cR i3) (L.cR i1))) (L.cW w1))
    fun u ⟨hP, s1, h1, hq⟩ => ⟨hP.b, hP.cs .x24 (by decide) (by decide), ?_⟩
  have hW := csWin hp hC h.win h.tab
  sig_post [sumWindowsContract, sumWindowsSig, addWindowsSig, abi, argRegs] at hq
  have a5 := h1.1.1 (.x5, .imm (tabBias p * p.τ)) (by simp [sumWindowsArgs])
  rw [Args.r0 h1, Args.r1 h1, Args.r2 h1, Args.r3 h1, a5, Args.mem h1] at hq
  simp only [Arg.val] at hq
  simp only [csParams, Bool.and_eq_true, decide_eq_true_eq] at hp
  have e : tabBias p = tabB p.η := rfl
  rw [e, toNat64 (by omega_using [hp]), toNat64 (by omega_using [hp])] at hq
  have hl := hW.sum_le (Nat.le_refl _)
  rw [toNat64 (by omega_using [hp])] at hl
  exact sum_windows hC h.win h.tab hp.2.2.2.2.1 hl hq

/-- It leaks the offsets of the windows, which the challenge gives. -/
theorem sumWindowsAt_tr {p : Params} {f t : Ptr} (hc : csChk p rbs wbs f t = true) {Q : State → State → Prop}
    (hb : f.1 ∈ bases ∧ t.1 ∈ bases)
    (hQ : ∀ x y, Q x y → LRel S rbs wbs x y ∧ ∃ c, Chal p.τ c ∧ (∃ l, CsIn p c t l x) ∧ ∃ l, CsIn p c t l y) :
    RelCT isa Q (sumWindowsAt p f t) fun _ _ => True := by
  have hc' := hc
  simp only [csChk, Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨⟨⟨⟨w1, i1⟩, i2⟩, i3⟩, _⟩, _⟩, hp⟩ := hc'
  refine callAt_tr (sumWindows_callee S) (sumWindowsArgs_ok (bases_kept _ hb.1) (bases_kept _ hb.2)) (by simp)
    fun x y x1 y1 h h1 h2 => ?_
  obtain ⟨R, c, hC, ⟨_, hx⟩, ⟨_, hy⟩⟩ := hQ x y h
  have e1 := R.pa hb.1
  have e2 := R.pa hb.2
  have e3 : pa x (sc oPS) = pa y (sc oPS) := R.pa (by decide)
  refine ⟨_, _, csPre R.lx hc hC hx h1, ?_, ?_, Covers.cons (R.lx.cR i2) (Covers.cons (R.lx.cR i3) (R.lx.cR i1)), R.lx.cW w1, ?_, ?_⟩
  · rw [e1, e2, e3]; exact csPre R.ly hc hC hy h2
  · sig_pub [sumWindowsContract, sumWindowsSig, addWindowsSig, abi, argRegs]
    have a5 := h1.1.1 (.x5, .imm (tabBias p * p.τ)) (by simp [sumWindowsArgs])
    have b5 := h2.1.1 (.x5, .imm (tabBias p * p.τ)) (by simp [sumWindowsArgs])
    simp only [csParams, Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [Args.r0 h1, Args.r1 h1, Args.r2 h1, Args.r3 h1, Args.r4 h1, a5, Args.mem h1, Args.sp h1,
      Args.r0 h2, Args.r1 h2, Args.r2 h2, Args.r3 h2, Args.r4 h2, b5, Args.mem h2, Args.sp h2]
    simp only [Arg.val, e1, e2, e3, R.sp, toNat64 (show p.τ < 2 ^ 32 by omega_using [hp])]
    have hw := hx.win
    rw [e3] at hw
    rw [hw.bytes hC (by omega_using [hp]) hy.win]
    simp only [and_self]
  · rw [e1, e2, e3]; exact Covers.cons (R.ly.cR i2) (Covers.cons (R.ly.cR i3) (R.ly.cR i1))
  · rw [e1]; exact R.ly.cW w1

/-! ## The challenge's windows -/

theorem windows_callee (S : Nat) : CalleeOk S Impl.MlDsa.AArch64.Optimized.Small.windows (windowsContract abi) :=
  CalleeOk.of_ct windows_verified.1 windows_verified.2.1 (by lit_decide) (fun _ _ h => h) (Nat.zero_le _)

/-- What `windowsAt` of the challenge at `c` needs of the layout. -/
def winChk (rbs wbs : List (Reg × Nat)) (c : Ptr) : Bool :=
  inB wbs (sc oPS) 244 && inB (rbs ++ wbs) (sc oPS) 244 && inB (rbs ++ wbs) c 1024 && sepB rbs wbs c 1024 (sc oPS) 244

theorem winPre {s s1 : State} (L : Lay S rbs wbs s) {a : Ptr} {τ : Nat} {c : IPoly} (hc : winChk rbs wbs a = true)
    (h1 : Args [(.x0, .ptr a), (.x1, .ptr (sc oPS))] s s1) (hC : Chal τ c) (hτ : τ ≤ 60)
    (h : PolyIs s.mem (pa s a) (toRq c)) :
    (windowsContract abi).pre (s1.callEntry.withRegions [⟨pa s a, 1024⟩] [⟨pa s (sc oPS), 244⟩]) := by
  simp only [winChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨_, i1⟩, i2⟩, d12⟩ := hc
  sig_pre [windowsContract, windowsSig, abi, argRegs]
  rw [Args.r0 h1, Args.r1 h1, Args.mem h1]
  simp only [Arg.val]
  sig_and_intros
  exacts [trivial, trivial, L.disj d12, L.nwp i2, L.nwp i1, hC.at hτ h]

theorem ptrArgs_ok {a b : Ptr} (ha : a.1 ∈ keptRegs) (hb : b.1 ∈ keptRegs) :
    ∀ r ∈ [(Reg.x0, Arg.ptr a), (.x1, .ptr b)], r.2.Ok ∧ r.1 ∈ argRegs := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨ptr_ok ha, by decide⟩, ptr_ok hb, by decide⟩

theorem windowsAt_ok {s : State} (L : Lay S rbs wbs s) {a : Ptr} {τ : Nat} {c : IPoly} (hc : winChk rbs wbs a = true)
    (hC : Chal τ c) (hτ : τ ≤ 60) (h : PolyIs s.mem (pa s a) (toRq c)) :
    WP isa (windowsAt a) s fun u => PPostB S s u [(sc oPS, 244)] ∧ u.gpr .x24 = s.gpr .x24 ∧ WinAt u.mem (pa s (sc oPS)) c := by
  have hc' := hc
  simp only [winChk, Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨w1, i1⟩, i2⟩, _⟩ := hc'
  refine WP.mono (callAt_ok L.s64 (windows_callee S) (ptrArgs_ok (L.ptrBs i2) (L.ptrBs i1)) (by simp)
    (fun s1 h1 => winPre L hc h1 hC hτ h) (Covers.cons (L.cR i2) (L.cR i1)) (L.cW w1))
    fun u ⟨hP, s1, h1, hq⟩ => ⟨hP.b, hP.cs .x24 (by decide) (by decide), ?_⟩
  sig_post [windowsContract, windowsSig, abi, argRegs] at hq
  rw [Args.r0 h1, Args.r1 h1, Args.mem h1] at hq
  exact winAt_of h hq

theorem windowsAt_tr {a : Ptr} {τ : Nat} (hτ : τ ≤ 60) (hc : winChk rbs wbs a = true) (hb : a.1 ∈ bases)
    {Q : State → State → Prop}
    (hQ : ∀ x y, Q x y → LRel S rbs wbs x y ∧ ∃ c, Chal τ c ∧ PolyIs x.mem (pa x a) (toRq c) ∧ PolyIs y.mem (pa y a) (toRq c)) :
    RelCT isa Q (windowsAt a) fun _ _ => True := by
  have hc' := hc
  simp only [winChk, Bool.and_eq_true] at hc'
  obtain ⟨⟨⟨w1, i1⟩, i2⟩, _⟩ := hc'
  refine callAt_tr (windows_callee S) (ptrArgs_ok (bases_kept _ hb) (by simp)) (by simp) fun x y x1 y1 h h1 h2 => ?_
  obtain ⟨R, c, hC, hx, hy⟩ := hQ x y h
  have e1 := R.pa hb
  have e2 : pa x (sc oPS) = pa y (sc oPS) := R.pa (by decide)
  refine ⟨_, _, winPre R.lx hc h1 hC hτ hx, ?_, ?_, Covers.cons (R.lx.cR i2) (R.lx.cR i1), R.lx.cW w1, ?_, ?_⟩
  · rw [e1, e2]; exact winPre R.ly hc h2 hC hτ hy
  · sig_pub [windowsContract, windowsSig, abi, argRegs]
    rw [Args.r0 h1, Args.r1 h1, Args.mem h1, Args.sp h1, Args.r0 h2, Args.r1 h2, Args.mem h2, Args.sp h2]
    simp only [Arg.val, e1, e2, R.sp]
    rw [e1] at hx
    rw [polyIs_bytes hx hy]
    simp only [and_self]
  · rw [e1, e2]; exact Covers.cons (R.ly.cR i2) (R.ly.cR i1)
  · rw [e2]; exact R.ly.cW w1

/-! ## The tables of the secrets -/

theorem smallTable_callee (S : Nat) {η : Nat} (hη : η = 2 ∨ η = 4) :
    CalleeOk S (Impl.MlDsa.AArch64.Optimized.Small.smallTable η) (smallTableContract η abi) :=
  CalleeOk.of_ct (smallTable_verified hη).1 (smallTable_verified hη).2.1
    (by rcases hη with rfl | rfl <;> lit_decide) (fun _ _ h => h) (by rcases hη with rfl | rfl <;> exact Nat.zero_le _)

/-- What `smallTableAt` of the polynomial at `v` to `t` needs of the layout. -/
def tabChk (p : Params) (rbs wbs : List (Reg × Nat)) (v t : Ptr) : Bool :=
  inB wbs t 1024 && inB (rbs ++ wbs) t 1024 && inB (rbs ++ wbs) v (32 * bitlen (p.η + p.η)) &&
    sepB rbs wbs v (32 * bitlen (p.η + p.η)) t 1024 && decide (p.η = 2 ∨ p.η = 4)

theorem tabPre {p : Params} {s s1 : State} (L : Lay S rbs wbs s) {v t : Ptr} (hc : tabChk p rbs wbs v t = true)
    (h1 : Args [(.x0, .ptr v), (.x1, .ptr t)] s s1) :
    (smallTableContract p.η abi).pre (s1.callEntry.withRegions [⟨pa s v, 32 * bitlen (p.η + p.η)⟩] [⟨pa s t, 1024⟩]) := by
  simp only [tabChk, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨_, i1⟩, i2⟩, d12⟩, _⟩ := hc
  sig_pre [smallTableContract, smallTableSig, abi, argRegs]
  rw [Args.r0 h1, Args.r1 h1]
  simp only [Arg.val]
  sig_and_intros
  exacts [trivial, trivial, L.disj d12, L.nwp i2, L.nwp i1]

theorem smallTableAt_ok {p : Params} {s : State} (L : Lay S rbs wbs s) {v t : Ptr} (hc : tabChk p rbs wbs v t = true) :
    WP isa (smallTableAt p v t) s fun u => PPostB S s u [(t, 1024)] ∧
      TableOf 1024 u.mem (pa s t) (tabB p.η)
        fun i => (bitUnpack (bytesAt s.mem (pa s v) (32 * bitlen (p.η + p.η))) p.η p.η)[i]! := by
  have hc' := hc
  simp only [tabChk, Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨w1, i1⟩, i2⟩, _⟩, hη⟩ := hc'
  refine WP.mono (callAt_ok L.s64 (smallTable_callee S hη) (ptrArgs_ok (L.ptrBs i2) (L.ptrBs i1)) (by simp)
    (fun s1 h1 => tabPre L hc h1) (Covers.cons (L.cR i2) (L.cR i1)) (L.cW w1))
    fun u ⟨hP, s1, h1, hq⟩ => ⟨hP.b, ?_⟩
  sig_post [smallTableContract, smallTableSig, abi, argRegs] at hq
  rw [Args.r0 h1, Args.r1 h1, Args.mem h1] at hq
  exact hq

theorem smallTableAt_tr {p : Params} {v t : Ptr} (hc : tabChk p rbs wbs v t = true) (hb : v.1 ∈ bases ∧ t.1 ∈ bases) :
    RelCT isa (LRel S rbs wbs) (smallTableAt p v t) fun _ _ => True := by
  have hc' := hc
  simp only [tabChk, Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨w1, i1⟩, i2⟩, _⟩, hη⟩ := hc'
  refine callAt_tr (smallTable_callee S hη) (ptrArgs_ok (bases_kept _ hb.1) (bases_kept _ hb.2)) (by simp)
    fun x y x1 y1 R h1 h2 => ?_
  have e1 := R.pa hb.1
  have e2 := R.pa hb.2
  refine ⟨_, _, tabPre R.lx hc h1, ?_, ?_, Covers.cons (R.lx.cR i2) (R.lx.cR i1), R.lx.cW w1, ?_, ?_⟩
  · rw [e1, e2]; exact tabPre R.ly hc h2
  · sig_pub [smallTableContract, smallTableSig, abi, argRegs]
    rw [Args.r0 h1, Args.r1 h1, Args.sp h1, Args.r0 h2, Args.r1 h2, Args.sp h2]
    simp only [Arg.val, e1, e2, R.sp, and_self]
  · rw [e1, e2]; exact Covers.cons (R.ly.cR i2) (R.ly.cR i1)
  · rw [e2]; exact R.ly.cW w1

end

end VG.Proof.MlDsa.AArch64.Sign
