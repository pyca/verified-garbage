module

public import VerifiedGarbage.Impl.MlDsa.AArch64.Sign.Windows
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Call
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Hash
public import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Small
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Base
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseA
public import VerifiedGarbage.Proof.MlDsa.RawInverseContract
public import VerifiedGarbage.Proof.MlDsa.Sparse
public import VerifiedGarbage.Proof.MlDsa.ResponseZContract
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Entry
import VerifiedGarbage.Proof.MlDsa.AArch64.Optimized.Residue
import VerifiedGarbage.Proof.MlDsa.Sign.Mem
import VerifiedGarbage.Proof.MlKem.Mem


/-!
# ML-DSA signing on AArch64: calls of the products by a challenge

`sumWindowsAt` writes `c · s` from the windows of the challenge `c`
(`windowsAt`) and the table of `s` (`smallTableAt`).
-/

@[expose] public section

namespace VG.Proof.MlDsa

open VG VG.Spec VG.Spec.MlDsa
open VG.Proof.MlDsa.Arith

/-- The sum of the windows, less the bias, is small. -/
theorem sum_small {m m' : Mem} {f w e : Addr} {τ b : Nat} (hb : b * τ ≤ 4096) (hl : ∀ j < 256, winSum m w e τ j ≤ 4096)
    (hp : ∀ j < 256, (coeffAt m' f j).toInt = (winSum m w e τ j : Int) - (b * τ : Nat)) : ChallengeProduct m' f := by
  intro j hj
  have h1 := hl j hj
  rw [hp j hj]
  omega_using [h1, hb]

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
      RawPolyIs u.mem (pa s f) (nttInv (multiplyNTT (ntt (toRq c)) (ntt (toRq (bitUnpack l p.η p.η))))) ∧ ChallengeProduct u.mem (pa s f) := by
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
  exact ⟨sum_windows hC h.win h.tab hp.2.2.2.2.1 hl hq, sum_small hp.2.2.2.2.1 hl hq⟩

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

end

/-!
# ML-DSA signing on AArch64: the private key and `ρ″`

Once `Â` is sampled (`IM`): the tables of `s₁[r]` and `s₂[i]` (`TFam`), the
`BitUnpack` of their pieces of `sk` (`S1b`, `S2b`), and `t̂₀[i]`, the `NTT` of
the `BitUnpack` of its (`T0v`; `S1v` and `S2v` are `ŝ₁` and `ŝ₂`), and
`ρ″ = H(K ‖ rnd ‖ μ, 64)` (`rppOf`); and the layout checks of decoding
(`idChk`, `decChk`, `dChk`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign

variable {keccak : VG.Proof.Sha3.AArch64.Permutation}

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (Ptr sc Arg glue callAt setB and24 seqR movV lea)
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

section
variable (p : Params)

/-- The slots of the tables of `s₁` and `s₂`, and of `t̂₀`. -/
abbrev s1Base : Nat := 5 + 2 * p.k + 2 * p.ℓ
abbrev s2Base : Nat := 5 + 2 * p.k + 3 * p.ℓ
abbrev t0Base : Nat := 5 + 3 * p.k + 3 * p.ℓ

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

/-- `Â` sampled within `maxBounds`, in its slots. -/
structure IM (p : Params) (D : Nat) (σ s : State) : Prop where
  st : St p D σ s
  ok : ∀ e < p.k * p.ℓ, (rejNTTPoly maxBounds.rejNTT (seedE p σ e)).isSome
  A : Fam s (aBase p) (p.k * p.ℓ) (aVal p σ)

def imChk (p : Params) (ws : List (Ptr × Nat)) : Bool := stChk p ws && famChk (sgR p) (sgW p) ws (aBase p) (p.k * p.ℓ)

theorem IM.step {p : Params} {D : Nat} {σ s s' : State} (h : IM p D σ s) {ws : List (Ptr × Nat)}
    (hP : PPostB D s s' ws) (hc : imChk p ws = true) : IM p D σ s' := by
  simp only [imChk, Bool.and_eq_true] at hc
  exact ⟨h.st.step hP hc.1, h.ok, Fam.keep h.st.lay hP hc.2 h.A⟩

/-! ## The private key -/

/-- The table of the polynomial of `η` with the encoding `l`, in slot `j`. -/
abbrev TabAt (s : State) (η j : Nat) (l : List Byte) : Prop :=
  TableOf 1024 s.mem (pa s (pS j)) (tabB η) fun i => (bitUnpack l η η)[i]!

/-- Such tables of `g 0`, …, `g (m - 1)` in the slots from `b`. -/
def TFam (s : State) (η b m : Nat) (g : Nat → List Byte) : Prop := ∀ j < m, TabAt s η (b + j) (g j)

theorem TFam.keep {D η : Nat} {rbs wbs : List (Reg × Nat)} {s s' : State} (L : Lay D rbs wbs s)
    {ws : List (Ptr × Nat)} (hP : PPostB D s s' ws) {b m : Nat} {g : Nat → List Byte}
    (hc : famChk rbs wbs ws b m = true) (h : TFam s η b m g) : TFam s' η b m g := fun j hj => by
  have hk := famChk_one hc hj
  have hb := L.keepBytes hP hk
  show TableOf 1024 s'.mem (pa s' (pS (b + j))) _ _
  rw [hP.pa (L.keepBs hk)] at hb ⊢
  exact (h j hj).congr (bytes_of_bytesAt hb)

theorem TFam.snoc {s : State} {η b m : Nat} {g : Nat → List Byte} (h : TFam s η b m g) (h' : TabAt s η (b + m) (g m)) :
    TFam s η b (m + 1) g := fun j hj => by
  rcases (by omega_using [hj] : j < m ∨ j = m) with hj | rfl
  exacts [h j hj, h']

def idChk (p : Params) (ws : List (Ptr × Nat)) (a b c : Nat) : Bool :=
  imChk p ws && famChk (sgR p) (sgW p) ws (s1Base p) a && famChk (sgR p) (sgW p) ws (s2Base p) b && famChk (sgR p) (sgW p) ws (t0Base p) c

theorem pS_bases (j : Nat) : (pS j).1 ∈ keptRegs := by simp

theorem sc_bases (o : Nat) : (sc o).1 ∈ keptRegs := by simp

theorem pa_add (s : State) (r : Reg) (a b : Nat) : pa s (r, a) + BitVec.ofNat 64 b = pa s (r, a + b) := by
  rw [pa, pa, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem sk_slice {p : Params} {D : Nat} {σ s : State} (h : St p D σ s) {o len : Nat} (hk : o + len ≤ p.skLen) :
    bytesAt s.mem (pa s (.x25, o)) len = ((skOf p σ).drop o).take len := by
  rw [← h.sk, VG.Proof.MlKem.bytesAt_slice _ _ hk, pa_add, Nat.zero_add]

/-- What decoding a polynomial of `len` bytes at `src` to slot `j` needs of the layout. -/
def decChk (p : Params) (a b c : Nat) (src : Ptr) (len j : Nat) : Bool :=
  rwChk (sgR p) (sgW p) src len (pS j) 1024 && ipChkS (sgR p) (sgW p) (pS j) &&
    idChk p [(pS j, 1024)] a b c && idChk p [(pS j, 1024), (sc oPS, 1024)] a b c

/-- What a table of the `sLen p` bytes at `src` in slot `j` needs of the layout. -/
def tbChk (p : Params) (a b : Nat) (src : Ptr) (j : Nat) : Bool :=
  tabChk p (sgR p) (sgW p) src (pS j) && idChk p [(pS j, 1024)] a b 0

/-- What decoding the private key needs of the layout. -/
def dChk (p : Params) : Bool :=
  (List.range p.ℓ).all (fun r => tbChk p r 0 (.x25, skS1 p r) (s1Base p + r) &&
      decide (skS1 p r + sLen p ≤ p.skLen)) &&
    (List.range p.k).all (fun i => tbChk p p.ℓ i (.x25, skS2 p i) (s2Base p + i) &&
      decide (skS2 p i + sLen p ≤ p.skLen)) &&
    (List.range p.k).all (fun i => decChk p p.ℓ p.k i (.x25, skT0 p i) 416 (t0Base p + i) &&
      decide (skT0 p i + 416 ≤ p.skLen)) &&
    hashChk (sgR p) (sgW p) [⟨.x25, 32, 32⟩, ⟨.x26, oRND, 32⟩, ⟨.x27, 0, 64⟩] ⟨.x26, oMS, 64⟩ &&
    idChk p [(sc 0, 200), (sc 200, 640), (sc oMS, 64)] p.ℓ p.k p.k && inB (sgB p) (sc oMS) 64 &&
    decide (64 ≤ p.skLen)

theorem dChk_ok {p : Params} (h : Ok3 p) : dChk p = true := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

theorem dChk_spec {p : Params} (hc : dChk p = true) :
    (∀ r < p.ℓ, tbChk p r 0 (.x25, skS1 p r) (s1Base p + r) = true ∧ skS1 p r + sLen p ≤ p.skLen) ∧
    (∀ i < p.k, tbChk p p.ℓ i (.x25, skS2 p i) (s2Base p + i) = true ∧ skS2 p i + sLen p ≤ p.skLen) ∧
    (∀ i < p.k, decChk p p.ℓ p.k i (.x25, skT0 p i) 416 (t0Base p + i) = true ∧ skT0 p i + 416 ≤ p.skLen) ∧
    hashChk (sgR p) (sgW p) [⟨.x25, 32, 32⟩, ⟨.x26, oRND, 32⟩, ⟨.x27, 0, 64⟩] ⟨.x26, oMS, 64⟩ = true ∧
    idChk p [(sc 0, 200), (sc 200, 640), (sc oMS, 64)] p.ℓ p.k p.k = true ∧ inB (sgB p) (sc oMS) 64 = true ∧
    64 ≤ p.skLen := by
  simp only [dChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hsk⟩ := hc
  exact ⟨h1, h2, h3, h4, h5, h6, hsk⟩

theorem sLen_eq (p : Params) : sLen p = 32 * bitlen (p.η + p.η) := by rw [← Nat.two_mul]

end VG.Proof.MlDsa.AArch64.Sign
