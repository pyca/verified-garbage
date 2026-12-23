module

public import VerifiedGarbage.Proof.MlKem.X86_64.KpkeAcc
public import VerifiedGarbage.Proof.MlKem.Kpke16Contract
public import VerifiedGarbage.Proof.MlKem.X86_64.EncMul
import VerifiedGarbage.Proof.Framework.Offset

/-! ### `MlKem.X86_64.KgMul`, which the modules that import this one used -/

section

/-!
# ML-KEM on x86-64: `keygen_mul`'s steps

The invariants and steps of `vg_mlkem_keygen_mul` (`Impl/MlKem/X86_64/KpkeMul.lean`),
as `encryptMul` (`EncMul.lean`): the prologue saves the callee-saved registers in `scratch`
and keeps the pointers in registers; after `j` iterations of the first loop,
`s[0], …, s[j - 1]` hold `ŝ = NTT(s)` and `t[0], …, t[j - 1]` hold `NTT(e)`
(`NInv`, `nttStep_ok`); after `i` iterations of the second loop, `t[0], …, t[i - 1]`
hold `t̂` (`RInv`): an iteration stores the first product `Â[i, 0] ×_T ŝ[0]` in the
accumulator at `scratch + 1024` (`setStep_ok`) and adds the others (`prodStep_ok`).
`KgMulV.lean` runs the loops of the code.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open DecMul (sub_c sub_c0 sub_v in_c in_c0 in_v cov_one sx1024)
open EncMul (hiR hi_dis_c hi_dis_c0 hi_dis_tab sub_hi in_vec)

/-- `vg_mlkem*_keygen_mul(t = rdi, s = rsi, a = rdx, e = rcx, scratch = r8)` of rank `k`, with
`Â` stored at `a` in the region `aR a`, reduced as `aRed` says, as the matrix `aMat`, and `e`
stored at `e` in the region `eR e`, reduced as `eRed` says, as the vector `eVec`. -/
def kgMulKG (k : Nat) (aR : Addr → Region) (aRed : Mem → Addr → Prop) (aMat : Mem → Addr → List (List Poly))
    (eR : Addr → Region) (eRed : Mem → Addr → Prop) (eVec : Mem → Addr → List Poly) : Contract isa where
  pre s :=
    s.rd = [aR (s.gpr .rdx), eR (s.gpr .rcx)] ∧
    s.wr = [vR (s.gpr .rdi) k, vR (s.gpr .rsi) k, cR (s.gpr .r8)] ∧
    (vR (s.gpr .rdi) k).Disjoint (vR (s.gpr .rsi) k) ∧
    (vR (s.gpr .rdi) k).Disjoint (aR (s.gpr .rdx)) ∧
    (vR (s.gpr .rdi) k).Disjoint (eR (s.gpr .rcx)) ∧
    (vR (s.gpr .rdi) k).Disjoint (cR (s.gpr .r8)) ∧
    (vR (s.gpr .rsi) k).Disjoint (aR (s.gpr .rdx)) ∧
    (vR (s.gpr .rsi) k).Disjoint (eR (s.gpr .rcx)) ∧
    (vR (s.gpr .rsi) k).Disjoint (cR (s.gpr .r8)) ∧
    (aR (s.gpr .rdx)).Disjoint (cR (s.gpr .r8)) ∧ (eR (s.gpr .rcx)).Disjoint (cR (s.gpr .r8)) ∧
    (retR s).Disjoint (vR (s.gpr .rdi) k) ∧ (retR s).Disjoint (vR (s.gpr .rsi) k) ∧
    (retR s).Disjoint (aR (s.gpr .rdx)) ∧ (retR s).Disjoint (eR (s.gpr .rcx)) ∧
    (retR s).Disjoint (cR (s.gpr .r8)) ∧
    VecReduced s.mem (s.gpr .rsi) k ∧ aRed s.mem (s.gpr .rdx) ∧ eRed s.mem (s.gpr .rcx)
  post s s' :=
    VecIs s'.mem (s.gpr .rsi) k ((vecAt s.mem (s.gpr .rsi) k).map ntt) ∧
    VecIs s'.mem (s.gpr .rdi) k (addVec (mulMatVec (aMat s.mem (s.gpr .rdx)) ((vecAt s.mem (s.gpr .rsi) k).map ntt))
      ((eVec s.mem (s.gpr .rcx)).map ntt))
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .rsp = s₂.gpr .rsp

/-- `kgMulKG` with `e` as `k` polynomials of `u32`s. -/
abbrev kgMulKA (k : Nat) (aR : Addr → Region) (aRed : Mem → Addr → Prop) (aMat : Mem → Addr → List (List Poly)) :
    Contract isa :=
  kgMulKG k aR aRed aMat (fun p => vR p k) (fun m p => VecReduced m p k) (fun m p => vecAt m p k)

/-- `kgMulKA` with `Â` as `k²` polynomials of `u32`s. -/
abbrev kgMulK (k : Nat) : Contract isa :=
  kgMulKA k (fun p => vR p (k * k)) (fun m p => VecReduced m p (k * k)) (fun m p => matAt m p k)

/-- `vg_mlkem_keygen_mul(t = rdi, s = rsi, a = rdx, e = rcx, scratch = r8, k = r9)`, of rank `k`:
`kgMulK k`, with `k` in `r9`. -/
def kgMulRK (k : Nat) : Contract isa where
  pre s := (kgMulK k).pre s ∧ s.gpr .r9 = BitVec.ofNat 64 k
  post := (kgMulK k).post
  pub := (kgMulK k).pub

namespace KgMul

theorem add_comm_poly (f g : Poly) : add f g = add g f :=
  ext_getElem! fun i hi => by
    rw [add_get _ _ hi, add_get _ _ hi]; exact Fin.ext (by rw [val_add', val_add', Nat.add_comm])

section
variable (k : Nat) (s₀ : State)

abbrev tP : Addr := s₀.gpr .rdi
abbrev sP : Addr := s₀.gpr .rsi
abbrev aP : Addr := s₀.gpr .rdx
abbrev eP : Addr := s₀.gpr .rcx
abbrev cP : Addr := s₀.gpr .r8
abbrev sv : List Poly := (vecAt s₀.mem (sP s₀) k).map ntt
abbrev ev : List Poly := (vecAt s₀.mem (eP s₀) k).map ntt
/-- Row `i` of `Â`. -/
abbrev rowA (i : Nat) : List Poly := vecAt s₀.mem (aP s₀ + BitVec.ofNat 64 (1024 * (k * i))) k
/-- Entry `i` of `t̂`, with the rows `rA` of `Â` and `ê = Ev`. -/
abbrev tgtG (Ev : List Poly) (rA : Nat → List Poly) (i : Nat) : Poly := add (dot (rA i) (sv k s₀)) (Ev[i]!)
/-- Entry `i` of `t̂`. -/
abbrev tgt (i : Nat) : Poly := tgtG k s₀ (ev k s₀) (rowA k s₀) i

/-- What the loops keep. -/
structure Base (s : State) : Prop where
  rbx : s.gpr .rbx = cP s₀
  rsp : s.gpr .rsp = s₀.gpr .rsp
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  frame : Frame [vR (tP s₀) k, vR (sP s₀) k, cR (cP s₀)] s₀.mem s.mem
  saved : Spill.Saved s.mem (cP s₀) s₀.gpr KpkeMul.slots

/-- After `j` iterations of the first loop, with `ê = Ev` and `e`'s
polynomials `se` bytes apart. -/
structure NInv (Ev : List Poly) (se j : Nat) (s : State) : Prop extends Base k s₀ s where
  r12 : s.gpr .r12 = sP s₀ + BitVec.ofNat 64 (1024 * j)
  r15 : s.gpr .r15 = eP s₀ + BitVec.ofNat 64 (se * j)
  r11 : s.gpr .r11 = tP s₀ + BitVec.ofNat 64 (1024 * j)
  r13 : s.gpr .r13 = aP s₀
  sdone : ∀ j' < j, PolyIs s.mem (sP s₀ + BitVec.ofNat 64 (1024 * j')) ((sv k s₀)[j']!)
  srest : ∀ j', j ≤ j' → j' < k →
    PolyIs s.mem (sP s₀ + BitVec.ofNat 64 (1024 * j')) (polyAt s₀.mem (sP s₀ + BitVec.ofNat 64 (1024 * j')))
  tdone : ∀ j' < j, PolyIs s.mem (tP s₀ + BitVec.ofNat 64 (1024 * j')) (Ev[j']!)

theorem NInv.setFlags {k : Nat} {s₀ : State} {Ev : List Poly} {se j : Nat} {s : State}
    (h : NInv k s₀ Ev se j s) (a b c d : Option Bool) : NInv k s₀ Ev se j (s.setFlags a b c d) :=
  ⟨⟨h.rbx, h.rsp, h.rd, h.wr, h.frame, h.saved⟩, h.r12, h.r15, h.r11, h.r13, h.sdone, h.srest, h.tdone⟩

/-- After `i` iterations of the second loop, with `ê = Ev` and the rows `rA`
of `Â`, `ra` bytes between their polynomials. -/
structure RInvG (Ev : List Poly) (ra : Nat) (rA : Nat → List Poly) (R : AccRep) (T : TabRep) (i : Nat) (s : State) :
    Prop extends Base k s₀ s where
  r11 : s.gpr .r11 = cP s₀ + BitVec.ofNat 64 1024
  r12 : s.gpr .r12 = sP s₀
  r13 : s.gpr .r13 = aP s₀ + BitVec.ofNat 64 (ra * (k * i))
  r15 : s.gpr .r15 = tP s₀ + BitVec.ofNat 64 (1024 * i)
  tab : T.is s.mem (cP s₀)
  shat : ∀ j < k, PolyIs s.mem (sP s₀ + BitVec.ofNat 64 (1024 * j)) ((sv k s₀)[j]!)
  tdone : ∀ i' < i, PolyIs s.mem (tP s₀ + BitVec.ofNat 64 (1024 * i')) (tgtG k s₀ Ev rA i')
  trest : ∀ i', i ≤ i' → i' < k → PolyIs s.mem (tP s₀ + BitVec.ofNat 64 (1024 * i')) (Ev[i']!)

/-- `RInvG` of `Â` and `e` as `u32`s. -/
abbrev RInv (R : AccRep) (T : TabRep) (i : Nat) (s : State) : Prop := RInvG k s₀ (ev k s₀) 1024 (rowA k s₀) R T i s

/-- After the products `0, …, j - 1` of row `i`, accumulated. -/
structure PInv (R : AccRep) (T : TabRep) (i j : Nat) (c14 : BitVec 64) (s : State) : Prop
    extends RInvG k s₀ (ev k s₀) 1024 (rowA k s₀) R T i s where
  r14 : s.gpr .r14 = c14
  acc : R.is s.mem (cP s₀ + BitVec.ofNat 64 1024) (dotP (rowA k s₀ i) (sv k s₀) j)

end

/-! ## Regions of the arguments -/

section
variable {k : Nat} {s₀ : State} {aR : Addr → Region} {aRed : Mem → Addr → Prop}
  {aMat : Mem → Addr → List (List Poly)} {eR : Addr → Region} {eRed : Mem → Addr → Prop}
  {eVec : Mem → Addr → List Poly} (hp : (kgMulKG k aR aRed aMat eR eRed eVec).pre s₀)
include hp

theorem dTS : (vR (tP s₀) k).Disjoint (vR (sP s₀) k) := hp.2.2.1
theorem dTA : (vR (tP s₀) k).Disjoint (aR (aP s₀)) := hp.2.2.2.1
theorem dTE : (vR (tP s₀) k).Disjoint (eR (eP s₀)) := hp.2.2.2.2.1
theorem dTC : (vR (tP s₀) k).Disjoint (cR (cP s₀)) := hp.2.2.2.2.2.1
theorem dSA : (vR (sP s₀) k).Disjoint (aR (aP s₀)) := hp.2.2.2.2.2.2.1
theorem dSE : (vR (sP s₀) k).Disjoint (eR (eP s₀)) := hp.2.2.2.2.2.2.2.1
theorem dSC : (vR (sP s₀) k).Disjoint (cR (cP s₀)) := hp.2.2.2.2.2.2.2.2.1
theorem dAC : (aR (aP s₀)).Disjoint (cR (cP s₀)) := hp.2.2.2.2.2.2.2.2.2.1
theorem dEC : (eR (eP s₀)).Disjoint (cR (cP s₀)) := hp.2.2.2.2.2.2.2.2.2.2.1
theorem rT : (retR s₀).Disjoint (vR (tP s₀) k) := hp.2.2.2.2.2.2.2.2.2.2.2.1
theorem rS : (retR s₀).Disjoint (vR (sP s₀) k) := hp.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem rA : (retR s₀).Disjoint (aR (aP s₀)) := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem rC : (retR s₀).Disjoint (cR (cP s₀)) := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem redS : VecReduced s₀.mem (sP s₀) k := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem redA : aRed s₀.mem (aP s₀) := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem redE : eRed s₀.mem (eP s₀) := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

omit hp in
/-- A polynomial of `a` or `e`, as at the start, in memory that differs only in `t`, `s` and `scratch`. -/
theorem ro_frame {m : Mem} (hf : Frame [vR (tP s₀) k, vR (sP s₀) k, cR (cP s₀)] s₀.mem m) {p : Addr} {n e : Nat}
    (he : e < n) (hT : (vR (tP s₀) k).Disjoint (vR p n)) (hS : (vR (sP s₀) k).Disjoint (vR p n))
    (hC : (vR p n).Disjoint (cR (cP s₀))) (hr : VecReduced s₀.mem p n) :
    PolyIs m (p + BitVec.ofNat 64 (1024 * e)) (polyAt s₀.mem (p + BitVec.ofNat 64 (1024 * e))) := by
  refine polyIs_frame hf (fun r hr' => ?_) ⟨hr e he, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl | rfl
  · exact (hT.sub_right (sub_v _ he)).symm
  · exact (hS.sub_right (sub_v _ he)).symm
  · exact hC.sub_left (sub_v _ he)

end

section
variable {k : Nat} {s₀ : State} {aR : Addr → Region} {aRed : Mem → Addr → Prop}
  {aMat : Mem → Addr → List (List Poly)} (hp : (kgMulKA k aR aRed aMat).pre s₀)
include hp

theorem e_frame {m : Mem} (hf : Frame [vR (tP s₀) k, vR (sP s₀) k, cR (cP s₀)] s₀.mem m) {e : Nat} (he : e < k) :
    PolyIs m (eP s₀ + BitVec.ofNat 64 (1024 * e)) (polyAt s₀.mem (eP s₀ + BitVec.ofNat 64 (1024 * e))) :=
  ro_frame hf he (dTE hp :) (dSE hp :) (dEC hp :) (redE hp :)

end

section
variable {k : Nat} {s₀ : State} (hp : (kgMulK k).pre s₀)
include hp

theorem a_frame {m : Mem} (hf : Frame [vR (tP s₀) k, vR (sP s₀) k, cR (cP s₀)] s₀.mem m) {e : Nat} (he : e < k * k) :
    PolyIs m (aP s₀ + BitVec.ofNat 64 (1024 * e)) (polyAt s₀.mem (aP s₀ + BitVec.ofNat 64 (1024 * e))) :=
  ro_frame hf he (dTA hp :) (dSA hp :) (dAC hp :) (redA hp :)

end

/-! ## Steps -/

theorem vv_dis (p : Addr) {n i i' : Nat} (hn : n ≤ 16) (hi : i < n) (hi' : i' < n) (hne : i ≠ i') :
    (pR (p + BitVec.ofNat 64 (1024 * i))).Disjoint (pR (p + BitVec.ofNat 64 (1024 * i'))) :=
  Offset.disjoint _ (by omega_arith) (by omega_arith) (by omega_arith)

theorem vr_dis {p p' : Addr} {n n' i i' : Nat} (h : (vR p n).Disjoint (vR p' n')) (hi : i < n) (hi' : i' < n') :
    (pR (p + BitVec.ofNat 64 (1024 * i))).Disjoint (pR (p' + BitVec.ofNat 64 (1024 * i'))) :=
  (h.sub_left (sub_v _ hi)).sub_right (sub_v _ hi')

theorem vc_dis {p C : Addr} {n i o m : Nat} (h : (vR p n).Disjoint (cR C)) (hi : i < n) (ho : o + m ≤ 4096) :
    (pR (p + BitVec.ofNat 64 (1024 * i))).Disjoint ⟨C + BitVec.ofNat 64 o, m⟩ :=
  (h.sub_left (sub_v _ hi)).sub_right (sub_c ho)

theorem vc0_dis {p C : Addr} {n i : Nat} (h : (vR p n).Disjoint (cR C)) (hi : i < n) :
    (pR (p + BitVec.ofNat 64 (1024 * i))).Disjoint (pR C) :=
  (h.sub_left (sub_v _ hi)).sub_right (sub_c0 _)

theorem Base.step {k : Nat} {s₀ s s' : State} (hb : Base k s₀ s) {rs : List Region} (hf : Frame rs s.mem s'.mem)
    (hsub : ∀ r ∈ rs, Region.Sub r (vR (tP s₀) k) ∨ Region.Sub r (vR (sP s₀) k) ∨ Region.Sub r (cR (cP s₀)))
    (hhi : ∀ r ∈ rs, (hiR (cP s₀)).Disjoint r) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr)
    (hcs : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) : Base k s₀ s' :=
  ⟨by rw [hcs .rbx (by decide), hb.rbx], by rw [hcs .rsp (by decide), hb.rsp], hrd.trans hb.rd, hwr.trans hb.wr,
    hb.frame.trans (hf.sub fun r hr => (hsub r hr).elim (fun h => ⟨_, by simp, h⟩)
      fun h => h.elim (fun h => ⟨_, by simp, h⟩) fun h => ⟨_, by simp, h⟩),
    hb.saved.frame hf fun p hp' r hr => (hhi r hr).sub_left (sub_hi (DecMul.slots_bound p hp').1 (by
      have := (DecMul.slots_bound p hp').2; omega_arith))⟩

section
variable {k : Nat} {s₀ : State} {aR : Addr → Region} {aRed : Mem → Addr → Prop}
  {aMat : Mem → Addr → List (List Poly)} (hp : (kgMulKA k aR aRed aMat).pre s₀) (hk : k ≤ 4) {B : Bodies}
  {R : AccRep} {T : TabRep} (hB : BodiesOk B R T)
include hp hk hB

omit hp hk hB in
theorem dChi {p : Addr} {n i : Nat} (h : (vR p n).Disjoint (cR (cP s₀))) (hi : i < n) :
    (hiR (cP s₀)).Disjoint (pR (p + BitVec.ofNat 64 (1024 * i))) :=
  ((h.sub_left (sub_v _ hi)).sub_right (sub_c (by decide))).symm

set_option linter.unusedSimpArgs false in
/-- An iteration of the first loop: `NTT(s[j])` in place, and `NTT(e[j])` to `t[j]`. -/
theorem nttStep_ok {j : Nat} (hj : j < k) {s : State} (hI : NInv k s₀ (ev k s₀) 1024 j s) :
    WP isa (KpkeMul.nttK B) s fun s' => NInv k s₀ (ev k s₀) 1024 (j + 1) s' ∧ s'.gpr .r14 = s.gpr .r14 - 1 ∧
      s'.zf = some (s.gpr .r14 - 1 == 0) := by
  obtain hsr : s.rd = [aR (aP s₀), vR (eP s₀) k] := by rw [hI.rd, hp.1]
  obtain hsw : s.wr = [vR (tP s₀) k, vR (sP s₀) k, cR (cP s₀)] := by rw [hI.wr, hp.2.1]
  obtain cs : ∀ {rs : List Reg}, (∀ r ∈ calleeSaved, r ∉ rs) → ∀ {a b : State}, Keep rs a b → ∀ r ∈ calleeSaved,
      b.gpr r = a.gpr r := fun h _ _ kk r hr => kk.gpr (h r hr)
  obtain hS := hI.srest j (Nat.le_refl _) hj
  unfold KpkeMul.nttK KpkeMul.nttKg
  -- `NTT(s[j])` in place
  refine WP.seq (WP.mono (Q := fun (s1 : State) => s1.gpr .rdi = sP s₀ + BitVec.ofNat 64 (1024 * j) ∧
      s1.gpr .rsi = cP s₀ ∧ s1.gpr .r10 = sP s₀ + BitVec.ofNat 64 (1024 * j) ∧ s1.mem = s.mem ∧
      Keep [.rdi, .rsi, .r10] s s1) (by
        vrunm [hI.r12, hI.rbx]
        refine ⟨fun r hr => ?_, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr, ite_false]) fun s1 ⟨h1di, h1si, h1r10, hm1, k1⟩ => ?_)
  obtain hsp1 : s1.gpr .rsp = s₀.gpr .rsp := by rw [k1.gpr (by decide), hI.rsp]
  refine WP.seq (WP.inline (k := nttOK) hB.nttO (rd := [pR (sP s₀ + BitVec.ofNat 64 (1024 * j))])
    (wr := [pR (sP s₀ + BitVec.ofNat 64 (1024 * j)), pR (cP s₀)]) ?_ ?_ ?_
    (fun s2 hrd2 hwr2 habi2 hf2 hk2 hpost2 => ?_) hB.nc.1)
  · simp only [nttOK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, State.withRegions_mem,
      h1di, h1si, h1r10, hsp1, hm1, retR]
    exact ⟨trivial, trivial, vc0_dis (dSC hp :) hj, vc0_dis (dSC hp :) hj, (rS hp :).sub_right (sub_v _ hj),
      (rC hp :).sub_right (sub_c0 _), hS.1⟩
  · rw [k1.2.1, k1.2.2, hsr, hsw]
    exact (cov_one (by simp) (in_vec _ (by omega_arith) hj)).cons ((cov_one (by simp) (in_vec _ (by omega_arith) hj)).cons
      ((cov_one (by simp) (in_c0 _)).cons Covers.nil))
  · rw [k1.2.2, hsw]
    exact (cov_one (by simp) (in_vec _ (by omega_arith) hj)).cons ((cov_one (by simp) (in_c0 _)).cons Covers.nil)
  simp only [nttOK, State.withRegions_gpr, State.withRegions_mem, h1di, h1r10, hm1, hS.2] at hpost2
  rw [← vecAt_map_get _ _ hj] at hpost2
  rw [hm1] at hf2
  obtain g2 : ∀ r ∈ calleeSaved, s2.gpr r = s.gpr r := fun r hr => by rw [habi2.1 r hr, cs (by decide) k1 r hr]
  obtain e2 : s2.gpr .r11 = s.gpr .r11 := by rw [hk2 .r11 (keeps11 hB.k11.1), k1.gpr (by decide)]
  obtain hb2 : Base k s₀ s2 := hI.toBase.step hf2 (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [.inr (.inl (sub_v _ hj)), .inr (.inr (sub_c0 _))]) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [dChi (dSC hp :) hj, hi_dis_c0 _]) (by rw [hrd2, k1.2.1]) (by rw [hwr2, k1.2.2]) g2
  obtain hE := e_frame hp hb2.frame hj
  -- `NTT(e[j])` to `t[j]`
  refine WP.seq (WP.mono (Q := fun (s3 : State) => s3.gpr .rdi = eP s₀ + BitVec.ofNat 64 (1024 * j) ∧
      s3.gpr .rsi = cP s₀ ∧ s3.gpr .r10 = tP s₀ + BitVec.ofNat 64 (1024 * j) ∧ s3.mem = s2.mem ∧
      Keep [.rdi, .rsi, .r10] s2 s3) (by
        vrunm [g2 .r15 (by decide), g2 .rbx (by decide), e2, hI.r15, hI.rbx, hI.r11]
        refine ⟨fun r hr => ?_, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, hr, ite_false]) fun s3 ⟨h3di, h3si, h3r10, hm3, k3⟩ => ?_)
  obtain hsp3 : s3.gpr .rsp = s₀.gpr .rsp := by rw [k3.gpr (by decide), hb2.rsp]
  obtain hsr2 : s3.rd = [aR (aP s₀), vR (eP s₀) k] := by rw [k3.2.1, hb2.rd, hp.1]
  obtain hsw2 : s3.wr = [vR (tP s₀) k, vR (sP s₀) k, cR (cP s₀)] := by rw [k3.2.2, hb2.wr, hp.2.1]
  refine WP.seq (WP.inline (k := nttOK) hB.nttO (rd := [pR (eP s₀ + BitVec.ofNat 64 (1024 * j))])
    (wr := [pR (tP s₀ + BitVec.ofNat 64 (1024 * j)), pR (cP s₀)]) ?_ ?_ ?_
    (fun s4 hrd4 hwr4 habi4 hf4 hk4 hpost4 => ?_) hB.nc.1)
  · simp only [nttOK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, State.withRegions_mem,
      h3di, h3si, h3r10, hsp3, hm3, retR]
    exact ⟨trivial, trivial, vc0_dis (dEC hp :) hj, vc0_dis (dTC hp :) hj, (rT hp :).sub_right (sub_v _ hj),
      (rC hp :).sub_right (sub_c0 _), hE.1⟩
  · rw [hsr2, hsw2]
    exact (cov_one (by simp) (in_vec _ (by omega_arith) hj)).cons ((cov_one (by simp) (in_vec _ (by omega_arith) hj)).cons
      ((cov_one (by simp) (in_c0 _)).cons Covers.nil))
  · rw [hsw2]
    exact (cov_one (by simp) (in_vec _ (by omega_arith) hj)).cons ((cov_one (by simp) (in_c0 _)).cons Covers.nil)
  simp only [nttOK, State.withRegions_gpr, State.withRegions_mem, h3di, h3r10, hm3, hE.2] at hpost4
  rw [← vecAt_map_get _ _ hj] at hpost4
  rw [hm3] at hf4
  obtain g4 : ∀ r ∈ calleeSaved, s4.gpr r = s.gpr r := fun r hr => by
    rw [habi4.1 r hr, cs (by decide) k3 r hr, g2 r hr]
  obtain e4 : s4.gpr .r11 = s.gpr .r11 := by rw [hk4 .r11 (keeps11 hB.k11.1), k3.gpr (by decide), e2]
  obtain hb4 : Base k s₀ s4 := hb2.step hf4 (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [.inl (sub_v _ hj), .inr (.inr (sub_c0 _))]) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [dChi (dTC hp :) hj, hi_dis_c0 _]) (by rw [hrd4, k3.2.1]) (by rw [hwr4, k3.2.2])
    (fun r hr => by rw [habi4.1 r hr, cs (by decide) k3 r hr])
  -- what the two writes keep
  obtain fS2 : ∀ {j'}, j' < k → j' ≠ j → ∀ r ∈ [pR (sP s₀ + BitVec.ofNat 64 (1024 * j)), pR (cP s₀)],
      (pR (sP s₀ + BitVec.ofNat 64 (1024 * j'))).Disjoint r := fun hj' hne r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [vv_dis _ (by omega_arith) hj' hj hne, vc0_dis (dSC hp :) hj']
  obtain fS4 : ∀ {j'}, j' < k → ∀ r ∈ [pR (tP s₀ + BitVec.ofNat 64 (1024 * j)), pR (cP s₀)],
      (pR (sP s₀ + BitVec.ofNat 64 (1024 * j'))).Disjoint r := fun hj' r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [vr_dis (dTS hp :).symm hj' hj, vc0_dis (dSC hp :) hj']
  obtain fT2 : ∀ {j'}, j' < k → ∀ r ∈ [pR (sP s₀ + BitVec.ofNat 64 (1024 * j)), pR (cP s₀)],
      (pR (tP s₀ + BitVec.ofNat 64 (1024 * j'))).Disjoint r := fun hj' r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [vr_dis (dTS hp :) hj' hj, vc0_dis (dTC hp :) hj']
  obtain fT4 : ∀ {j'}, j' < k → j' ≠ j → ∀ r ∈ [pR (tP s₀ + BitVec.ofNat 64 (1024 * j)), pR (cP s₀)],
      (pR (tP s₀ + BitVec.ofNat 64 (1024 * j'))).Disjoint r := fun hj' hne r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [vv_dis _ (by omega_arith) hj' hj hne, vc0_dis (dTC hp :) hj']
  -- the next `j`
  vrunm [g4 .r12 (by decide), g4 .r15 (by decide), e4, g4 .r14 (by decide), hI.r12, hI.r15,
    hI.r11, sx1024]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, fun j' hj' => ?_, fun j' hj1 hj2 => ?_, fun j' hj' => ?_⟩
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]; exact hb4.rbx
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]; exact hb4.rsp
  · simp only [RegUpd.rd_setReg, RegUpd.rd_setFlags]; exact hb4.rd
  · simp only [RegUpd.wr_setReg, RegUpd.wr_setFlags]; exact hb4.wr
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]; exact hb4.frame
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]; exact hb4.saved
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_true, ite_false, reduceCtorEq]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  · simp only [RegUpd.gpr_setReg, RegUpd.gpr_setFlags, ite_false, reduceCtorEq]
    rw [g4 .r13 (by decide), hI.r13]
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
    refine polyIs_frame hf4 (fS4 (by omega_arith)) ?_
    by_cases h : j' = j
    · subst h; exact hpost2
    · exact polyIs_frame hf2 (fS2 (by omega_arith) h) (hI.sdone j' (by omega_arith))
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
    exact polyIs_frame hf4 (fS4 hj2) (polyIs_frame hf2 (fS2 hj2 (by omega_arith)) (hI.srest j' (by omega_arith) hj2))
  · simp only [RegUpd.mem_setReg, RegUpd.mem_setFlags]
    by_cases h : j' = j
    · subst h; exact hpost4
    · exact polyIs_frame hf4 (fT4 (by omega_arith) h) (polyIs_frame hf2 (fT2 (by omega_arith)) (hI.tdone j' (by omega_arith)))

end

/-! ## The second loop -/

/-- What a product writes: the accumulator, and `scratch`'s working spaces. -/
abbrev wrP (C : Addr) : List Region := [pR (C + BitVec.ofNat 64 1024), pR C, tmpR C]

theorem wrP_dis {p C : Addr} {n i : Nat} (h : (vR p n).Disjoint (cR C)) (hi : i < n) :
    ∀ r ∈ wrP C, (pR (p + BitVec.ofNat 64 (1024 * i))).Disjoint r := fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  exacts [vc_dis h hi (by decide), vc0_dis h hi, vc_dis h hi (by decide)]

theorem wrP_tab (C : Addr) : ∀ r ∈ wrP C, (tabR C).Disjoint r := fun r hr => by
  obtain pd := DecMul.prod_dis C
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  exacts [Offset.disjoint C (.inr (by decide)) (by decide) (by decide), pd.2.2.2.1.symm, pd.2.2.2.2.symm]

theorem wrP_hi (C : Addr) : ∀ r ∈ wrP C, (hiR C).Disjoint r := fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  exacts [hi_dis_c (by decide), hi_dis_c0 _, hi_dis_c (by decide)]

theorem wrP_sub {k : Nat} {s₀ : State} : ∀ r ∈ wrP (cP s₀),
    Region.Sub r (vR (tP s₀) k) ∨ Region.Sub r (vR (sP s₀) k) ∨ Region.Sub r (cR (cP s₀)) := fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  exacts [.inr (.inr (sub_c (by decide))), .inr (.inr (sub_c0 _)), .inr (.inr (sub_c (by decide)))]

theorem rowA_get (m : Mem) (p : Addr) {k i j : Nat} (hj : j < k) :
    (vecAt m (p + BitVec.ofNat 64 (1024 * (k * i))) k)[j]! = polyAt m (p + BitVec.ofNat 64 (1024 * (k * i + j))) := by
  rw [vecAt_get _ _ hj, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]

/-- `RInv`, after writes to `wrP`. -/
theorem RInvG.step {k : Nat} {s₀ : State} (hp : (kgMulK k).pre s₀) {R : AccRep} {T : TabRep} {i : Nat}
    (hik : i ≤ k) {s s' : State} (hI : RInv k s₀ R T i s) (hf : Frame (wrP (cP s₀)) s.mem s'.mem) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr)
    (hcs : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) (h11 : s'.gpr .r11 = s.gpr .r11) : RInv k s₀ R T i s' :=
  ⟨hI.toBase.step hf wrP_sub (wrP_hi _) hrd hwr hcs, by rw [h11, hI.r11],
    by rw [hcs .r12 (by decide), hI.r12], by rw [hcs .r13 (by decide), hI.r13], by rw [hcs .r15 (by decide), hI.r15],
    T.frame hf (wrP_tab _) hI.tab, fun j hj => polyIs_frame hf (wrP_dis (dSC hp :) hj) (hI.shat j hj),
    fun i' hi' => polyIs_frame hf (wrP_dis (dTC hp :) (by omega_arith)) (hI.tdone i' hi'),
    fun i' h1 h2 => polyIs_frame hf (wrP_dis (dTC hp :) h2) (hI.trest i' h1 h2)⟩

section
variable {k : Nat} {s₀ : State} (hp : (kgMulK k).pre s₀) (hk : k ≤ 4) {B : Bodies} {R : AccRep} {T : TabRep}
  (hB : BodiesOk B R T)
include hp hk hB

/-- Term `0` of row `i`, stored to the accumulator. -/
theorem setStep_ok {i : Nat} (hi : i < k) {s : State} (hI : RInv k s₀ R T i s) :
    WP isa (KpkeMul.prodSetK B) s (PInv k s₀ R T i 1 (s.gpr .r14)) := by
  obtain h0 : 0 < k := by omega_arith
  obtain e : k * i + 0 < k * k := by
    have := Nat.mul_le_mul_left k (show i + 1 ≤ k by omega_arith); rw [Nat.mul_succ] at this; omega_arith
  obtain hkk : k * k ≤ 64 := Nat.le_trans (Nat.mul_le_mul hk hk) (by decide)
  obtain hsr : s.rd = [vR (aP s₀) (k * k), vR (eP s₀) k] := by rw [hI.rd, hp.1]
  obtain hsw : s.wr = [vR (tP s₀) k, vR (sP s₀) k, cR (cP s₀)] := by rw [hI.wr, hp.2.1]
  obtain cs : ∀ {rs : List Reg}, (∀ r ∈ calleeSaved, r ∉ rs) → ∀ {a b : State}, Keep rs a b → ∀ r ∈ calleeSaved,
      b.gpr r = a.gpr r := fun h _ _ kk r hr => kk.gpr (h r hr)
  obtain hA := a_frame hp hI.frame e
  obtain hS := hI.shat 0 h0
  obtain pd := DecMul.prod_dis (cP s₀)
  unfold KpkeMul.prodSetK
  refine WP.seq (WP.mono (Q := fun (s1 : State) => s1.gpr .rdi = cP s₀ + BitVec.ofNat 64 1024 ∧
      s1.gpr .rsi = aP s₀ + BitVec.ofNat 64 (1024 * (k * i + 0)) ∧
      s1.gpr .rdx = sP s₀ + BitVec.ofNat 64 (1024 * 0) ∧ s1.gpr .rcx = cP s₀ ∧ s1.mem = s.mem ∧
      Keep [.rdi, .rsi, .rdx, .rcx] s s1) (by
        vrunm [hI.r11, hI.r13, hI.r12, hI.rbx]
        refine ⟨by rw [Nat.add_zero], by rw [Nat.mul_zero, add_ofNat_zero], fun r hr => ?_, rfl, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp only [RegUpd.gpr_setReg, hr, ite_false]) fun s1 ⟨h1di, h1si, h1dx, h1cx, hm1, k1⟩ => ?_)
  obtain hsp1 : s1.gpr .rsp = s₀.gpr .rsp := by rw [k1.gpr (by decide), hI.rsp]
  obtain hbx1 : s1.gpr .rbx = cP s₀ := by rw [k1.gpr (by decide), hI.rbx]
  refine WP.inline (k := mulSetK R T) hB.mulSet
    (rd := [pR (aP s₀ + BitVec.ofNat 64 (1024 * (k * i + 0))), pR (sP s₀ + BitVec.ofNat 64 (1024 * 0)),
      tabR (cP s₀)])
    (wr := wrP (cP s₀)) ?_ ?_ ?_ (fun s2 hrd2 hwr2 habi2 hf2 hk2 hpost2 => ?_) hB.ncSet
  · simp only [mulSetK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, State.withRegions_mem,
      h1di, h1si, h1dx, h1cx, hsp1, hbx1, hm1, retR]
    exact ⟨trivial, trivial, (vc_dis (dAC hp :) e (by decide)).symm, (vc_dis (dSC hp :) h0 (by decide)).symm,
      pd.1, pd.2.1, Offset.disjoint _ (.inl (by decide)) (by decide) (by decide),
      vc0_dis (dAC hp :) e, vc_dis (dAC hp :) e (by decide), vc0_dis (dSC hp :) h0, vc_dis (dSC hp :) h0 (by decide),
      pd.2.2.1, pd.2.2.2.1, pd.2.2.2.2, (rC hp :).sub_right (sub_c (by decide)), (rA hp :).sub_right (sub_v _ e),
      (rS hp :).sub_right (sub_v _ h0), (rC hp :).sub_right (sub_c0 _), (rC hp :).sub_right (sub_c (by decide)),
      (rC hp :).sub_right (sub_c (by decide)), trivial, hA.1, hS.1, hI.tab⟩
  · rw [k1.2.1, k1.2.2, hsr, hsw]
    exact (cov_one (by simp) (in_vec _ hkk e)).cons ((cov_one (by simp) (in_vec _ (by omega_arith) h0)).cons
      ((cov_one (by simp) (in_c (by decide))).cons ((cov_one (by simp) (in_c (by decide))).cons
      ((cov_one (by simp) (in_c0 _)).cons ((cov_one (by simp) (in_c (by decide))).cons Covers.nil)))))
  · rw [k1.2.2, hsw]
    exact (cov_one (by simp) (in_c (by decide))).cons ((cov_one (by simp) (in_c0 _)).cons
      ((cov_one (by simp) (in_c (by decide))).cons Covers.nil))
  simp only [mulSetK, State.withRegions_gpr, State.withRegions_mem, h1di, h1si, h1dx, hm1] at hpost2
  rw [hm1] at hf2
  rw [hA.2, hS.2, ← rowA_get _ _ h0, ← zero_add_poly (multiplyNTTs _ _), ← dotP_zero (rowA k s₀ i) (sv k s₀),
    ← dotP_succ (by rw [vecAt_length]; exact h0) (by rw [List.length_map, vecAt_length]; exact h0)] at hpost2
  obtain g2 : ∀ r ∈ calleeSaved, s2.gpr r = s.gpr r := fun r hr => by rw [habi2.1 r hr, cs (by decide) k1 r hr]
  exact ⟨hI.step hp (by omega_arith) hf2 (by rw [hrd2, k1.2.1]) (by rw [hwr2, k1.2.2]) g2
    (by rw [hk2 .r11 (keeps11 hB.k11.2.2.2.2.1), k1.gpr (by decide)]),
    by rw [g2 .r14 (by decide)], hpost2⟩

end

/-! ## The whole function -/

theorem tgt_eqG (M : List (List Poly)) {k i : Nat} (hi : i < k) (hM : M.length = k) (v w : List Poly)
    (hw : w.length = k) : (addVec (mulMatVec M v) w).getD i zero = add (dot (M.getD i []) v) (w[i]!) := by
  rw [getElem!_pos w i (by omega_arith)]
  simp [addVec, mulMatVec, List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_map,
    List.getElem?_eq_getElem (show i < M.length by omega_arith), List.getElem?_eq_getElem (show i < w.length by omega_arith)]

theorem tgt_eq (m : Mem) (aP : Addr) {k i : Nat} (hi : i < k) (v w : List Poly) (hw : w.length = k) :
    (addVec (mulMatVec (matAt m aP k) v) w).getD i zero =
      add (dot (vecAt m (aP + BitVec.ofNat 64 (1024 * (k * i))) k) v) (w[i]!) := by
  rw [getElem!_pos w i (by omega_arith)]
  simp [addVec, mulMatVec, matAt, List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_map,
    List.getElem?_range hi, List.getElem?_eq_getElem (show i < w.length by omega_arith)]

theorem getD_get (l : List Poly) {i : Nat} (h : i < l.length) : l.getD i zero = l[i]! := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some, getElem!_pos l i h]

end KgMul

end VG.Proof.MlKem.X86_64

end

end
