module

public import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.DecapsMat
public import VerifiedGarbage.Spec.MlKem.Matrix
public import VerifiedGarbage.Proof.MlKem.MatrixWiden
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.MlKem.Bits
import VerifiedGarbage.Proof.Framework.EntryBranch
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.AArch64.DepthFill
import VerifiedGarbage.TCB.Axioms
import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.ShapesCorrect
import VerifiedGarbage.Proof.MlKem.MatrixRead
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.PairTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.BeginTiming
meta import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.DecapsMat
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.AArch64.DepthFill
meta import VerifiedGarbage.TCB.Axioms

/-!
# ML-KEM-768 on AArch64: `vg_mlkem768_decaps_matrix`'s body

`Kem16P.decapsM` loads the flag after `Â` in `dk`: where it is zero, it runs
`decaps`, on `dk` narrowed to the key; where it is not, `decapsMat`, which
reads `Â` from after the key (`decapsMat_correct`). `decapsMat` branches on no
secret: its constant time is the taint analyses' before and after the calls
of `jPrfBody`, and `jPrfs_relCT`'s of the calls (`decapsMat768_ct`).
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Kem16P

open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Proof.MlKem.AArch64
open VG.Proof.MlKem.AArch64.Optimized
open VG.Proof.MlKem.AArch64.FixedHash (fixedHash hole prfW_valid symSums deStart768_depth)

/-! ## The checks of ML-KEM-768's instance -/

/-- The blocks of `J(z ‖ c)` absorbed after the calls of `jPrfBody`, the
copies of `J(z ‖ c)` and `Â`, and the rest of the decapsulation. -/
abbrev restM768 (c : Impl.Sha3.AArch64.Callee) : Prog isa :=
  Impl.MlKem.AArch64.seqs [Impl.MlKem.AArch64.Kem16P.jTopFrom c lay768 (Impl.MlKem.AArch64.Kem16P.placed lay768
      (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc lay768)) / 2),
    .block Impl.MlKem.AArch64.Kem16.tailJ, Impl.MlKem.AArch64.Kem16P.copyMat lay768,
    Impl.MlKem.AArch64.Kem16P.deRestP (FixedHash.prfW c) lay768 (Impl.MlKem.AArch64.Kem16P.placed lay768
      (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc lay768)))]

theorem restM768_taint (c : Impl.Sha3.AArch64.Callee)
    (hS : Taint.AllOk (VectorSymbols.analysis restSymbols) (Proof.Sha3.AArch64.Callers.sums c)) :
    ∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [.x25,.x26,.x27,.x28])
      (Code.eraseI (restM768 c)) h).isSome = true := by
  taint_decide_generic c := hole using hS

theorem restM768_icalls (c : Impl.Sha3.AArch64.Callee) : Code.IcallsP (· = c.name) (restM768 c) := by
  rw [show restM768 c = Code.fillHoles c.name c.code (restM768 hole) by kernel_rfl]
  exact Code.icallsP_fillHoles (by decide +kernel)

theorem jArgs768_taint : ∀ b < Impl.MlKem.AArch64.Kem16P.placed lay768
    (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc lay768)) / 2,
    ∃ h, (taint.check (Taint.ofRegs [.x28]) (.block (Impl.MlKem.AArch64.Kem16P.jArgs lay768 b)) h).isSome = true := by
  intro b hb
  obtain e : Impl.MlKem.AArch64.Kem16P.placed lay768
      (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc lay768)) / 2 = 3 := by decide
  rw [e] at hb
  rcases (by omega_using [hb] : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩

theorem jPrfs768_depth {sha3 : Bool} :
    (Impl.MlKem.AArch64.seqs ((List.range (Impl.MlKem.AArch64.Kem16P.placed lay768
      (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc lay768)) / 2)).map
        (Impl.MlKem.AArch64.Kem16P.jPrf sha3 lay768))).aarch64Depth ≤ 8 := by
  cases sha3
  · decide +kernel
  · decide +kernel

theorem jTopFrom768_depth (v : Proof.Sha3.AArch64.Permutation) :
    (Impl.MlKem.AArch64.Kem16P.jTopFrom v.callee lay768 (Impl.MlKem.AArch64.Kem16P.placed lay768
      (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc lay768)) / 2)).aarch64Depth ≤ 8 :=
  Code.aarch64Depth_le_of_fillHoles (n := v.callee.name)
    (e := Impl.MlKem.AArch64.Kem16P.jTopFrom hole lay768 (Impl.MlKem.AArch64.Kem16P.placed lay768
      (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc lay768)) / 2))
    (by kernel_rfl) (Proof.Sha3.AArch64.fdepth_of_noFrames v.noFrames) (by decide +kernel)

theorem copyMat768_depth : (Impl.MlKem.AArch64.Kem16P.copyMat lay768).aarch64Depth ≤ 8 := by
  decide +kernel

/-! ## `dk` followed by `Â` and the flag -/

section
variable {P : KemLay}
open VG.Proof.MlKem.AArch64.Kem
open VG.Proof.MlKem.AArch64.Decaps (deL)
open VG.Proof.MlKem.AArch64.Hybrid (decapsAArch64S entryContractS preSD entryS_tables entryS_symbols)
open VG.Spec.Sha3 (bytesAt)

/-- The bytes after the key: `Â`, `512 k²` bytes, and the flag. -/
abbrev mLenD (P : KemLay) : Nat := 512 * (P.k * P.k) + 8

/-- `decapsAArch64S` with `dk` followed by `Â` and the flag, whose bytes `Q`
holds of, with `ρ` of the key. -/
def decapsAArch64M (P : KemLay) (Q : List Byte → List Byte → Prop) : Contract AArch64.isa where
  pre s :=
    let dk : Region := ⟨s.gpr .x0, P.dkLen + mLenD P⟩
    let ct : Region := ⟨s.gpr .x1, P.ctLen⟩
    let key : Region := ⟨s.gpr .x2, 32⟩
    let scratch : Region := ⟨s.gpr .x3, P.scl⟩
    let stack : Region := ⟨s.sp - 128, 128⟩
    s.rd = [dk, ct] ∧ s.wr = [key, scratch] ∧ dk.Disjoint key ∧ dk.Disjoint scratch ∧ ct.Disjoint key ∧
    ct.Disjoint scratch ∧ key.Disjoint scratch ∧ 128 ≤ s.sp.toNat ∧ stack.Disjoint dk ∧ stack.Disjoint ct ∧
    stack.Disjoint key ∧ stack.Disjoint scratch ∧
    Q (Spec.MlKem.dkRho P.params (bytesAt s.mem (s.gpr .x0) P.dkLen))
      (bytesAt s.mem (s.gpr .x0 + BitVec.ofNat 64 P.dkLen) (mLenD P))
  post := (decapsAArch64 P).post
  pub := (decapsAArch64 P).pub

/-- `s` permitted to read `dk` without the bytes after the key. -/
def narrowD (P : KemLay) (s : State) : State :=
  s.withRegions (⟨s.gpr .x0, P.dkLen⟩ :: s.rd.tail) s.wr

/-- `narrowD`, also permitted to read the bytes after the key. -/
def readD (P : KemLay) (s : State) : State :=
  s.withRegions (⟨s.gpr .x0, P.dkLen + mLenD P⟩ :: ⟨s.gpr .x0, P.dkLen⟩ :: s.rd.tail) s.wr

theorem dkD_sub (P : KemLay) (s : State) :
    Region.Sub ⟨s.gpr .x0, P.dkLen⟩ ⟨s.gpr .x0, P.dkLen + mLenD P⟩ :=
  Region.sub_prefix (Nat.le_add_right _ _)

/-- The first region of a state of the contract is `dk`, with the bytes after the key. -/
theorem rd_cons {Q : List Byte → List Byte → Prop} {s : State}
    (h : (decapsAArch64M P Q).pre (stripConsts constants s)) :
    ∃ rest, s.rd = ⟨s.gpr .x0, P.dkLen + mLenD P⟩ :: rest ∧
      (stripConsts constants (narrowD P s)).rd = [⟨s.gpr .x0, P.dkLen⟩, ⟨s.gpr .x1, P.ctLen⟩] ∧
      (narrowD P s).rd.drop ((narrowD P s).rd.length - constants.length) =
        s.rd.drop (s.rd.length - constants.length) := by
  have rd : (s.rd.take (s.rd.length - constants.length)) =
      [⟨s.gpr .x0, P.dkLen + mLenD P⟩, ⟨s.gpr .x1, P.ctLen⟩] := h.1
  rcases e : s.rd with _ | ⟨a, rest⟩
  · rw [e] at rd; simp at rd
  rw [e] at rd
  rcases hn : (List.length (a :: rest) - constants.length) with _ | n
  · rw [hn] at rd; simp at rd
  rw [hn, List.take_succ_cons, List.cons.injEq] at rd
  obtain ⟨rfl, r2⟩ := rd
  refine ⟨rest, rfl, ?_, ?_⟩
  · show (List.take ((⟨s.gpr .x0, P.dkLen⟩ :: s.rd.tail).length - constants.length)
      (⟨s.gpr .x0, P.dkLen⟩ :: s.rd.tail)) = _
    rw [e, List.tail_cons, show (⟨s.gpr .x0, P.dkLen⟩ :: rest : List Region).length = (⟨s.gpr .x0, P.dkLen + mLenD P⟩ :: rest : List Region).length from rfl,
      hn, List.take_succ_cons, r2]
  · show List.drop ((⟨s.gpr .x0, P.dkLen⟩ :: s.rd.tail).length - constants.length)
      (⟨s.gpr .x0, P.dkLen⟩ :: s.rd.tail) = _
    rw [e, List.tail_cons, show (⟨s.gpr .x0, P.dkLen⟩ :: rest : List Region).length = (⟨s.gpr .x0, P.dkLen + mLenD P⟩ :: rest : List Region).length from rfl,
      hn, List.drop_succ_cons, List.drop_succ_cons]

theorem entryD_narrow {Q : List Byte → List Byte → Prop} {s : State}
    (h : (entryContractS (decapsAArch64M P Q)).pre s) :
    (entryContractS (decapsAArch64S P)).pre (narrowD P s) := by
  obtain ⟨rest, hrd, hn, hdrop⟩ := rd_cons h.1
  obtain ⟨-, wr, d02, d03, d12, d13, d23, sp128, k0, k1, k2, k3, -⟩ := h.1
  have sub := dkD_sub P s
  refine ⟨⟨hn, wr, d02.sub_left sub, d03.sub_left sub, d12, d13, d23, sp128, k0.sub_right sub, k1, k2, k3⟩, ?_⟩
  obtain ⟨c1, c2, c3, c4⟩ := h.2
  exact ⟨by rw [hdrop]; exact c1, c2, c3, c4⟩

/-- Code run from `s` narrowed to `r` runs from `s`, to the state it ends in
with the regions of `s`. -/
theorem exec_widen {c : Prog isa} {s s₁ : State} {r : List Region} {t : List Leak}
    (hc : Covers (r ++ s.wr) (s.rd ++ s.wr)) (he : Exec isa c (s.withRegions r s.wr) t s₁) :
    Exec isa c s t (s₁.withRegions s.rd s.wr) :=
  (regionModel.inline (s := s) (r := r) (w := s.wr) he hc (Covers.refl _)).1

theorem covers_narrowD {Q : List Byte → List Byte → Prop} {s : State}
    (h : (decapsAArch64M P Q).pre (stripConsts constants s)) :
    Covers ((narrowD P s).rd ++ s.wr) (s.rd ++ s.wr) ∧ Covers ((readD P s).rd ++ s.wr) (s.rd ++ s.wr) := by
  obtain ⟨rest, hrd, -, -⟩ := rd_cons h
  have hw : Covers [⟨s.gpr .x0, P.dkLen + mLenD P⟩] (s.rd ++ s.wr) :=
    Covers.of_mem fun r hr => by rw [List.mem_singleton.mp hr, hrd]; exact List.mem_cons_self ..
  have hn : Covers [⟨s.gpr .x0, P.dkLen⟩] (s.rd ++ s.wr) :=
    (Covers.of_sub fun r hr => ⟨_, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp hr]; exact ⟨0, by simp, by simp⟩⟩).trans hw
  have ht : Covers (s.rd.tail ++ s.wr) (s.rd ++ s.wr) :=
    Covers.of_mem fun r hr => by
      rw [hrd, List.tail_cons] at hr
      rw [hrd]
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ hr)
      · exact List.mem_append_right _ hr
  exact ⟨Covers.cons hn ht, Covers.cons hw (Covers.cons hn ht)⟩

/-- What the re-encryption with `Â` from `dk` leaves: `decapsAArch64`'s
postcondition, where every entry of `Â` is `SampleNTT`'s, within `iters`
iterations, of `ρ` of the key. -/
theorem post_ofMat {s₀ s' : State} {mB : Mem} {iters : Nat} {a : Nat → Nat → Spec.MlKem.Poly}
    (hs : ∀ i < P.k, ∀ j < P.k, Spec.MlKem.sampleNTT iters
      (matSeed (Spec.MlKem.dkRho P.params (bytesAt s₀.mem (s₀.gpr .x0) P.dkLen)) i j) = some (a i j))
    (ha : ∀ i < P.k, ∀ j < P.k, aMW true P (deL P) s₀ mB i j = a i j)
    (hD : Decaps.DoneW P s₀ mB 1 s') : (decapsAArch64 P).post s₀ s' := by
  show Spec.MlKem.Outcome (fun iters => Spec.MlKem.decapsInternal P.params iters (bytesAt s₀.mem (s₀.gpr .x0) P.dkLen)
    (bytesAt s₀.mem (s₀.gpr .x1) P.ctLen)) ((s'.gpr .x0).setWidth 32) (bytesAt s'.mem (s₀.gpr .x2) 32)
  have key : bytesAt s'.mem (s₀.gpr .x2) 32 =
      if Decaps.cD P s₀ = Decaps.cprW P s₀ mB then (Decaps.gD P s₀).1 else Decaps.jD P s₀ := hD.key
  rw [key, hD.x0]
  refine .inl ⟨rfl, iters, ?_⟩
  show Spec.MlKem.decapsInternal P.params iters (Decaps.dkD P s₀) (Decaps.cD P s₀) = _
  rw [KPke.decapsInternal_eq, KPke.kpkeEncrypt_some (p := P.params) ⟨rfl, rfl⟩
    (a := aMW true P (deL P) s₀ mB) fun i hi j hj => by
      rw [KPke.ekRho_dkEk, ha i hi j hj]; exact hs i hi j hj]
  rfl

end

/-! ## ML-KEM-768's two branches -/

section
variable {sha3 : Bool}
open VG.Proof.MlKem.AArch64.Kem
open VG.Proof.MlKem.AArch64.Decaps (deL)
open VG.Proof.MlKem.AArch64.Hybrid (decapsAArch64S entryContractS preSD entryS_tables entryS_symbols srcOkJ768
  hashOkJ768 TStk startJ768_taint startJ768_icalls)
open VG.Proof.MlKem.AArch64.FixedHash (deG768_correct)
open VG.Spec.Sha3 (bytesAt)

/-- The contract of the branch for a flag of zero, over the permutation `nm`. -/
abbrev kN (nm : String) : Contract isa :=
  Proof.Sha3.AArch64.Contract.d8 nm (entryContractS (decapsAArch64M lay768 fun _ _ => True))

/-- The contract of the branch for `Â` after the key. -/
abbrev kM (nm : String) : Contract isa :=
  Proof.Sha3.AArch64.Contract.d8 nm
    (entryContractS (decapsAArch64M lay768 (Spec.MlKem.MatrixOf Spec.MlKem.mlKem768)))

theorem runN (v : Proof.Sha3.AArch64.Permutation) {s : State} (h : (kN v.callee.name).pre s) :
    WP isa (Impl.MlKem.AArch64.Kem16P.decaps sha3 (fixedHash v.callee) (FixedHash.prfW v.callee) lay768)
      (narrowD lay768 s) fun t => abiPreserved (narrowD lay768 s) t ∧ (decapsAArch64 lay768).post (narrowD lay768 s) t := by
  have hN := entryD_narrow h.1
  have ss := preSD hN.1
  have ts := entryS_tables hN
  exact using_correctDP (sha3 := sha3) (fixedHash v.callee) (prfW_valid v) (deG768_correct v)
    (kem_unstrip (Decaps.pre_of VG.Proof.MlKem.AArch64.KeyGen.wf768 ss.1)) ⟨ss.2.sp, ss.2.args⟩
    srcOkJ768 hashOkJ768 (by decide) Noise.room768 VG.Proof.MlKem.AArch64.Encaps.calls768 ts.1 ts.2
    (by decide) (by decide) (deStart768_depth v) (matrixPJ768_depth (sha3 := sha3)) h.2

/-- **The branch for a flag of zero**: `decaps`, on `dk` narrowed to the key. -/
theorem decapsN768_ok (v : Proof.Sha3.AArch64.Permutation) :
    (∀ s, (kN v.callee.name).pre s → ∃ t s', Exec isa (Impl.MlKem.AArch64.Kem16P.decaps sha3 (fixedHash v.callee)
      (FixedHash.prfW v.callee) lay768) s t s' ∧ AArch64.target.abiPreserved s s' ∧ (kN v.callee.name).post s s') ∧
    ConstantTime isa (kN v.callee.name).pre (kN v.callee.name).pub
      (Impl.MlKem.AArch64.Kem16P.decaps sha3 (fixedHash v.callee) (FixedHash.prfW v.callee) lay768) := by
  refine ⟨fun s h => ?_, fun s u tr ur t w hs hu hp et eu => ?_⟩
  · obtain ⟨t, s₁, he, ha, hq⟩ := runN (sha3 := sha3) v h
    exact ⟨t, _, exec_widen (covers_narrowD h.1.1).1 he, ha, hq⟩
  · obtain ⟨t₁, s₁, f₁, -⟩ := runN (sha3 := sha3) v hs
    obtain ⟨t₂, s₂, f₂, -⟩ := runN (sha3 := sha3) v hu
    rw [(Exec.det et (exec_widen (covers_narrowD hs.1.1).1 f₁)).1,
      (Exec.det eu (exec_widen (covers_narrowD hu.1.1).1 f₂)).1]
    exact decapsP768_ct (sha3 := sha3) v _ _ _ _ _ _ ⟨entryD_narrow hs.1, hs.2⟩ ⟨entryD_narrow hu.1, hu.2⟩ hp f₁ f₂

/-- `Tables` with one more region to read. -/
theorem tables_cons {s : State} (h : Optimized.Tables s) (r : Region) :
    Optimized.Tables (s.withRegions (r :: s.rd) s.wr) := by
  have cov : ∀ {x : List Region}, Covers x (s.rd ++ s.wr) → Covers x ((r :: s.rd) ++ s.wr) := fun hc =>
    hc.trans (Covers.of_mem fun q hq => List.mem_cons_of_mem _ hq)
  exact ⟨h.shuffle, cov h.shuffleRead, h.shuffleApart, h.shuffleStack, h.gamma, cov h.gammaRead, h.gammaApart,
    h.gammaStack, ⟨⟨h.transforms.forward.1, cov h.transforms.forward.2.1, h.transforms.forward.2.2⟩,
      ⟨h.transforms.inverse.1, cov h.transforms.inverse.2.1, h.transforms.inverse.2.2⟩,
      h.transforms.forwardStack, h.transforms.inverseStack⟩⟩

/-- What the branch for `Â` after the key runs from: the state permitted to read the bytes after the key. -/
theorem readyM (v : Proof.Sha3.AArch64.Permutation) {s : State} (h : (kM v.callee.name).pre s) :
    Pre lay768 (deL lay768) (readD lay768 s) ∧ Hybrid.Stk128 lay768 (deL lay768) (readD lay768 s) ∧
      Optimized.Tables (readD lay768 s) ∧ TStk (readD lay768 s) ∧
      Proof.Sha3.AArch64.D8 v.callee.name (readD lay768 s) := by
  obtain ⟨hE, d⟩ := h
  have hN := entryD_narrow hE
  have ss := preSD hN.1
  have ts := entryS_tables hN
  have hp0 : Pre lay768 (deL lay768) (narrowD lay768 s) :=
    kem_unstrip (Decaps.pre_of VG.Proof.MlKem.AArch64.KeyGen.wf768 ss.1)
  exact ⟨⟨fun b hb => List.mem_cons_of_mem _ (hp0.rd b hb), hp0.wr, hp0.args, hp0.sp16, hp0.slots, hp0.scw,
    hp0.scl, hp0.wf⟩, ⟨ss.2.sp, ss.2.args⟩, tables_cons ts.1 _, Hybrid.TStk.of ts.2 rfl rfl, d⟩

/-- **The branch for `Â` after the key** is correct, run from the state permitted to read the bytes after the key. -/
theorem decapsMat768_runR (v : Proof.Sha3.AArch64.Permutation) {s : State} (h : (kM v.callee.name).pre s) :
    ∃ t s', Exec isa (Impl.MlKem.AArch64.Kem16P.decapsMat sha3 (fixedHash v.callee) (FixedHash.prfW v.callee)
      v.callee lay768) (readD lay768 s) t s' ∧ AArch64.target.abiPreserved s (s'.withRegions s.rd s.wr) ∧
      (kM v.callee.name).post s (s'.withRegions s.rd s.wr) := by
  obtain ⟨hp, hk, tb, tk, d⟩ := readyM v h
  obtain ⟨hE, -⟩ := h
  have ss := preSD (entryD_narrow hE).1
  obtain ⟨-, wr, d02, d03, -, -, -, -, k0, -, -, -, hQ⟩ := hE.1
  have sub : Region.Sub (tlR lay768 (readD lay768 s)) ⟨s.gpr .x0, lay768.dkLen + mLenD lay768⟩ :=
    R.sub (by decide)
  have ht : TailPre lay768 (readD lay768 s) :=
    ⟨List.mem_cons_self .., by decide, fun r hr => by
      rcases List.mem_cons.mp (show r ∈ [_, _] by rw [← wr]; exact hr) with rfl | hr
      · exact d02.sub_left sub
      · rw [List.mem_singleton.mp hr]; exact d03.sub_left sub, (k0.sub_right sub).symm⟩
  obtain ⟨iters, a, hsamp, hent⟩ := matrixOf_mem (p := Spec.MlKem.mlKem768) hQ
  have W := decapsMat_correct (s₀ := readD lay768 s) sha3 (fixedHash v.callee) v (prfW_valid v)
    (deG768_correct v) hp hk srcOkJ768 hashOkJ768 (by decide) Noise.room768 VG.Proof.MlKem.AArch64.Encaps.calls768
    tb tk ht (a := a) (fun e he => by
      show PolyIsW 16 s.mem (s.gpr .x0 + BitVec.ofNat 64 (lay768.dkLen + 512 * e)) _
      rw [← ptr_add]; exact hent e he)
    (by decide) (by decide) (by decide) (deStart768_depth v) (by decide) (by decide) (by decide)
    (jPrfs768_depth (sha3 := sha3)) (jTopFrom768_depth v) copyMat768_depth d
  obtain ⟨t, s₁, he, ha, mB, hab, hD⟩ := W
  exact ⟨t, s₁, he, ha, (post_ofMat hsamp hab hD :)⟩

/-- **The branch for `Â` after the key** is correct. -/
theorem decapsMat768_run (v : Proof.Sha3.AArch64.Permutation) {s : State} (h : (kM v.callee.name).pre s) :
    ∃ t s', Exec isa (Impl.MlKem.AArch64.Kem16P.decapsMat sha3 (fixedHash v.callee) (FixedHash.prfW v.callee)
      v.callee lay768) s t s' ∧ AArch64.target.abiPreserved s s' ∧ (kM v.callee.name).post s s' := by
  obtain ⟨t, s₁, he, ha, hq⟩ := decapsMat768_runR (sha3 := sha3) v h
  exact ⟨t, _, exec_widen (covers_narrowD h.1.1).2 he, ha, hq⟩

/-- **The branch for `Â` after the key** is constant time: `m'`, `G` and
`z ‖ c` by the taint analysis from the arguments' registers, the calls of
`jPrfBody` by `jPrfs_relCT`, and the rest by the taint analysis from the
registers that keep the arguments. -/
theorem decapsMat768_ct (v : Proof.Sha3.AArch64.Permutation) :
    ConstantTime isa (kM v.callee.name).pre (kM v.callee.name).pub
      (Impl.MlKem.AArch64.Kem16P.decapsMat sha3 (fixedHash v.callee) (FixedHash.prfW v.callee) v.callee lay768) := by
  intro s u tr ur t w hs hu ⟨hpub, called⟩ et eu
  obtain ⟨t₁, x₁, f₁, -⟩ := decapsMat768_runR (sha3 := sha3) v hs
  obtain ⟨t₂, x₂, f₂, -⟩ := decapsMat768_runR (sha3 := sha3) v hu
  rw [(Exec.det et (exec_widen (covers_narrowD hs.1.1).2 f₁)).1,
    (Exec.det eu (exec_widen (covers_narrowD hu.1.1).2 f₂)).1]
  obtain ⟨hpS, hkS, tbS, -, dS⟩ := readyM v hs
  obtain ⟨hpU, hkU, tbU, -, dU⟩ := readyM v hu
  have rs : ∀ r ∈ [Reg.x0,.x1,.x2,.x3], (readD lay768 s).gpr r = (readD lay768 u).gpr r := by
    intro r hr
    rcases mem4 hr with rfl | rfl | rfl | rfl
    · exact hpub.1.1
    · exact hpub.1.2.1
    · exact hpub.1.2.2.1
    · exact hpub.1.2.2.2.1
  have sp : (readD lay768 s).sp = (readD lay768 u).sp := hpub.1.2.2.2.2.1
  have sym : ∀ name ∈ restSymbols, (readD lay768 s).syms name = (readD lay768 u).syms name :=
    (entryS_symbols hpub).2
  have ptr : ∀ i < 4, kA (readD lay768 s) ((deL lay768).slot i) = kA (readD lay768 u) ((deL lay768).slot i) := by
    intro i hi
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      exact rs _ (by simp [deL, argReg])
  have regs : ∀ {a b : State}, KB lay768 (deL lay768) (readD lay768 s) a → KB lay768 (deL lay768) (readD lay768 u) b →
      ∀ r ∈ [Reg.x25,.x26,.x27,.x28], a.gpr r = b.gpr r := by
    intro a b ha hb r hr
    rcases mem4 hr with rfl | rfl | rfl | rfl
    · rw [ha.x25, hb.x25, ptr 0 (by decide)]
    · rw [ha.x26, hb.x26, ptr 1 (by decide)]
    · rw [ha.x27, hb.x27, ptr 2 (by decide)]
    · rw [ha.x28, hb.x28, ptr 3 (by decide)]
  -- `m'`, `G` and `z ‖ c`
  obtain ⟨sQ, ta, tb, rfl, ea, eb⟩ := Paired.seq_parts f₁
  obtain ⟨uQ, ua, ub, rfl, fa, fb⟩ := Paired.seq_parts f₂
  obtain ⟨sA', tc, td, rfl, ec, ed⟩ := Paired.seq_parts eb
  obtain ⟨uA', uc, ud, rfl, fc, fd⟩ := Paired.seq_parts fb
  have aeq := symbol_taintI [.x0,.x1,.x2,.x3] (Q := (· = v.callee.name)) sp rs sym (fun n hn => hn ▸ called)
    (startJ768_icalls v.callee) (startJ768_taint v.callee (symSums v)) (Exec.seq ea ec) (Exec.seq fa fc)
  obtain ⟨JS, DS⟩ := Paired.exec_post (prefixM_ok (fixedHash v.callee) v (deG768_correct v) hpS
    VG.Proof.MlKem.AArch64.Encaps.calls768 (by decide) tbS (deStart768_depth v) dS) (Exec.seq ea ec)
  obtain ⟨JU, DU⟩ := Paired.exec_post (prefixM_ok (fixedHash v.callee) v (deG768_correct v) hpU
    VG.Proof.MlKem.AArch64.Encaps.calls768 (by decide) tbU (deStart768_depth v) dU) (Exec.seq fa fc)
  have syA : sA'.syms = (readD lay768 s).syms := Exec.syms (Exec.seq ea ec)
  have uyA : uA'.syms = (readD lay768 u).syms := Exec.syms (Exec.seq fa fc)
  -- the calls of `jPrfBody`
  obtain ⟨sC, te, tf, rfl, ee, ef⟩ := Paired.seq_parts ed
  obtain ⟨uC, ue, uf, rfl, fe, ff⟩ := Paired.seq_parts fd
  obtain ⟨JC, -, -⟩ := Paired.exec_post (jPrfs_ok (sha3 := sha3) v hpS hkS (by decide) (by decide) JS DS) ee
  obtain ⟨JD, -, -⟩ := Paired.exec_post (jPrfs_ok (sha3 := sha3) v hpU hkU (by decide) (by decide) JU DU) fe
  rw [List.range_eq_range'] at ee fe
  have eeq := (jPrfs_relCT (sha3 := sha3) v hpS hkS hpU hkU (ptr 3 (by decide)) sp (by decide) jArgs768_taint
    (by decide) (Nat.le_refl _) JS (fun _ h => absurd h (Nat.not_lt_zero _)) DS JU
    (fun _ h => absurd h (Nat.not_lt_zero _)) DU _ _ _ _ _ _ ⟨rfl, rfl⟩ ee fe).1
  -- the rest
  have ceq := symbol_taintI [.x25,.x26,.x27,.x28] (Q := (· = v.callee.name))
    (by rw [JC.kb.sp, JD.kb.sp]; exact sp) (regs JC.kb JD.kb)
    (fun name hn => by rw [Exec.syms ee, Exec.syms fe, syA, uyA]; exact sym name hn)
    (fun n hn => by subst hn; rw [Exec.syms ee, Exec.syms fe, syA, uyA]; exact called)
    (restM768_icalls v.callee) (restM768_taint v.callee (symSums v)) ef ff
  rw [← List.append_assoc ta, ← List.append_assoc ua, aeq, eeq, ceq]

end


/-! ## The flag, and the body's contract -/

section
open VG.Proof.MlKem.AArch64.Hybrid (entryContractS)
open VG.Spec.Sha3 (bytesAt)

/-- The body's contract without the tables, with `Q` of `ρ` and the bytes after the key. -/
abbrev bodyB (Q : List Byte → List Byte → Prop) : Contract isa :=
  Proof.MlKem.Scrubbed.decapsMatrixBodyContract abi 128 Q

/-- The body's contract, over the permutation `nm` it calls by the address in `d8`. -/
abbrev bodyK (nm : String) : Contract isa :=
  Proof.Sha3.AArch64.Contract.d8 nm (Proof.MlKem.Scrubbed.decapsMatrixBodyContract (abi.withConsts constants) 128)

/-- `ρ` of the key at `x0`. -/
abbrev rhoOf (s : State) : List Byte := Spec.MlKem.dkRho Spec.MlKem.mlKem768 (bytesAt s.mem (s.gpr .x0) 2400)
/-- The bytes after the key at `x0`. -/
abbrev tailOf (s : State) : List Byte := bytesAt s.mem (s.gpr .x0 + 2400) 4616

theorem baseM_pre (Q : List Byte → List Byte → Prop) :
    ∀ s, (bodyB Q).pre s → (decapsAArch64M lay768 Q).pre s := by
  intro s h
  sig_pre [bodyB, Proof.MlKem.Scrubbed.decapsMatrixBodyContract, Spec.MlKem.decapsMatrixSig,
    Spec.MlKem.decapsMatrixSigOf, decapsAArch64M, lay768, KemLay.params, Spec.MlKem.mlKem768, KemLay.dkLen,
    KemLay.ctLen, KemLay.k, mLenD, AArch64.abi, AArch64.argRegs, Spec.MlKem.Params.dkMatrixLen,
    Spec.MlKem.Params.dkLen, Spec.MlKem.Params.matrixLen] at h
  obtain ⟨sp, rd, wr, d02, d03, d12, d13, d23, k0, k1, k2, k3, -, -, -, -, hq⟩ := h
  exact ⟨rd, wr, d02, d03, d12, d13, d23, sp, k0, k1, k2, k3, hq⟩

theorem baseM_post (Q : List Byte → List Byte → Prop) :
    ∀ s s', (bodyB Q).pre s → (decapsAArch64 lay768).post s s' → (bodyB Q).post s s' := by
  sig_implies_post [bodyB, Proof.MlKem.Scrubbed.decapsMatrixBodyContract, Proof.MlKem.Scrubbed.decapsPost,
    Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, decapsAArch64, lay768, KemLay.params,
    Spec.MlKem.mlKem768, KemLay.dkLen, KemLay.ctLen, AArch64.abi, AArch64.argRegs]

theorem baseM_pub (Q : List Byte → List Byte → Prop) {s₁ s₂ : State} (h : (bodyB Q).pub s₁ s₂) :
    (decapsAArch64 lay768).pub s₁ s₂ ∧ tailOf s₁ = tailOf s₂ := by
  sig_pub [bodyB, Proof.MlKem.Scrubbed.decapsMatrixBodyContract, Spec.MlKem.decapsMatrixSig,
    Spec.MlKem.decapsMatrixSigOf, AArch64.abi, AArch64.argRegs] at h
  obtain ⟨hsp, hb, h0, h1, h2, h3⟩ := h
  obtain ⟨h₁, h₂⟩ := List.append_inj' hb
    (by simp only [Spec.MlKem.leakRho, List.length_map, Proof.MlKem.Scrubbed.bytesAt_length])
  exact ⟨⟨h0, h1, h2, h3, hsp, h₁⟩, VG.Proof.MlKem.map_toNat_inj h₂⟩

theorem body_pre {nm : String} {s : State} (h : (bodyK nm).pre s) :
    (entryContractS (decapsAArch64M lay768 (Spec.MlKem.MatrixGiven Spec.MlKem.mlKem768))).pre s ∧
      Proof.Sha3.AArch64.D8 nm s := by
  obtain ⟨h, d⟩ := h
  unfold Proof.MlKem.Scrubbed.decapsMatrixBodyContract constants at h
  have hp := pre_consts.mp h
  exact ⟨⟨baseM_pre _ _ hp.1, hp.2⟩, d⟩

theorem body_post {nm : String} {s t : State} (h : (bodyK nm).pre s) (hp : (decapsAArch64 lay768).post s t) :
    (bodyK nm).post s t := by
  obtain ⟨h, -⟩ := h
  unfold Proof.MlKem.Scrubbed.decapsMatrixBodyContract constants at h
  unfold bodyK Proof.Sha3.AArch64.Contract.d8 Proof.MlKem.Scrubbed.decapsMatrixBodyContract constants
  exact baseM_post _ (stripConsts _ s) t (pre_consts.mp h).1 hp

theorem body_pub {nm : String} {s t : State} (hp : (bodyK nm).pub s t) :
    (entryContractS (decapsAArch64 lay768)).pub s t ∧ s.syms nm = t.syms nm ∧ s.gpr .x0 = t.gpr .x0 ∧
      tailOf s = tailOf t := by
  obtain ⟨hp, hn⟩ := hp
  unfold Proof.MlKem.Scrubbed.decapsMatrixBodyContract constants at hp
  have hpp := pub_consts.mp hp
  obtain ⟨a, b⟩ := baseM_pub _ hpp.1
  exact ⟨⟨a, hpp.2⟩, hn, a.1, b⟩

/-- The flag word after `Â`. -/
abbrev flagW (s : State) : BitVec 64 := s.mem.readW (s.gpr .x0 + BitVec.ofNat 64 7008) 64

/-- The guard's state: `x9` holds the flag word. -/
abbrev guarded (s : State) : State := s.write .x .x9 (flagW s)

theorem flagOff : lay768.dkLen + 512 * (lay768.k * lay768.k) = 7008 := by decide

theorem guard_run (s : State) (h : InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 7008) 8) :
    execBlock isa [.ldr .x .x9 .x0 (lay768.dkLen + 512 * (lay768.k * lay768.k))] s =
      some (guarded s, [.addr (s.gpr .x0 + BitVec.ofNat 64 7008)]) := by
  rw [flagOff]
  simp only [execBlock, isa, exec_ldr_x (by decide) h, Option.map_some, addrs, List.map_cons, List.map_nil,
    List.append_nil]

theorem guard_eval (s : State) : isa.eval (.zero .x .x9) (guarded s) = some (flagW s == 0) := by
  simp [guarded, eval, State.write, State.read]

theorem flag_in {Q : List Byte → List Byte → Prop} {s : State}
    (h : (decapsAArch64M lay768 Q).pre (stripConsts constants s)) :
    InRegions (s.rd ++ s.wr) (s.gpr .x0 + BitVec.ofNat 64 7008) 8 := by
  obtain ⟨rest, hrd, -, -⟩ := rd_cons h
  exact ⟨_, List.mem_append_left _ (by rw [hrd]; exact List.mem_cons_self ..),
    contains_off (len := lay768.dkLen + mLenD lay768) (by decide) (by decide)⟩

theorem preM_write {Q Q' : List Byte → List Byte → Prop} {t : State} (w : BitVec 64)
    (h : (decapsAArch64M lay768 Q).pre t) (hq : Q (rhoOf t) (tailOf t) → Q' (rhoOf t) (tailOf t)) :
    (decapsAArch64M lay768 Q').pre (t.write .x .x9 w) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have e0 := RegUpd.gpr_write_of_ne t .x w (r := .x9) (r' := .x0) (by decide)
  have e1 := RegUpd.gpr_write_of_ne t .x w (r := .x9) (r' := .x1) (by decide)
  have e2 := RegUpd.gpr_write_of_ne t .x w (r := .x9) (r' := .x2) (by decide)
  have e3 := RegUpd.gpr_write_of_ne t .x w (r := .x9) (r' := .x3) (by decide)
  dsimp only [decapsAArch64M]
  rw [e0, e1, e2, e3]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hq h13⟩

theorem post_write {t s' : State} {w : BitVec 64} (h : (decapsAArch64 lay768).post (t.write .x .x9 w) s') :
    (decapsAArch64 lay768).post t s' := by
  have e0 := RegUpd.gpr_write_of_ne t .x w (r := .x9) (r' := .x0) (by decide)
  have e1 := RegUpd.gpr_write_of_ne t .x w (r := .x9) (r' := .x1) (by decide)
  have e2 := RegUpd.gpr_write_of_ne t .x w (r := .x9) (r' := .x2) (by decide)
  dsimp only [decapsAArch64] at h ⊢
  rw [e0, e1, e2] at h
  exact h

theorem pub_write {s t : State} {w w' : BitVec 64} (h : (decapsAArch64 lay768).pub s t) :
    (decapsAArch64 lay768).pub (s.write .x .x9 w) (t.write .x .x9 w') := by
  obtain ⟨a0, a1, a2, a3, asp, ar⟩ := h
  dsimp only [decapsAArch64]
  simp only [RegUpd.gpr_write_of_ne _ _ _ (show ¬Reg.x0 = .x9 by decide),
    RegUpd.gpr_write_of_ne _ _ _ (show ¬Reg.x1 = .x9 by decide),
    RegUpd.gpr_write_of_ne _ _ _ (show ¬Reg.x2 = .x9 by decide),
    RegUpd.gpr_write_of_ne _ _ _ (show ¬Reg.x3 = .x9 by decide)]
  exact ⟨a0, a1, a2, a3, asp, ar⟩

theorem not9p : ∀ r ∈ preserved, r ≠ .x9 := by decide

theorem abi_write {s s' : State} {w : BitVec 64} (h : AArch64.target.abiPreserved (s.write .x .x9 w) s') :
    AArch64.target.abiPreserved s s' :=
  ⟨fun r hr => by rw [h.1 r hr, RegUpd.gpr_write_of_ne _ _ _ (not9p r hr)], h.2.1, h.2.2⟩

/-- Byte `4608 + i` of the bytes after the key is byte `i` of the flag word. -/
theorem tail_byte (s : State) {i : Nat} (hi : i < 8) :
    (tailOf s)[4608 + i]? = some (s.mem (s.gpr .x0 + BitVec.ofNat 64 7008 + BitVec.ofNat 64 i)) := by
  rw [tailOf, bytesAt, List.getElem?_map, List.getElem?_range (by omega_using [hi]), Option.map_some,
    BitVec.add_assoc, BitVec.add_assoc]
  refine congrArg (fun a => some (s.mem (s.gpr .x0 + a))) (BitVec.eq_of_toNat_eq ?_)
  have e₂ : (2400 : BitVec 64).toNat = 2400 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, e₂]
  omega_using [hi]

private theorem readZero (a : Addr) : ∀ n, Mem.read (fun _ => 0) a n = 0
  | 0 => rfl
  | n + 1 => by
    rw [Mem.read, readZero (a + 1) n]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_append]
    have (w : Nat) : (0 : BitVec w).toNat = 0 := BitVec.toNat_zero
    rw [this, this, this]
    rfl

theorem zeroW (a : Addr) : Mem.readW (fun _ => 0) a 64 = 0 := by
  rw [Mem.readW, readZero]
  have z (w : Nat) : (0 : BitVec w).toNat = 0 := BitVec.toNat_zero
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, z, Nat.zero_mod])

/-- Where the flag after the matrix is zero, the flag word is. -/
theorem flagW_zero {s : State} (h : Spec.MlKem.MatrixFlagZero Spec.MlKem.mlKem768 (tailOf s)) : flagW s = 0 := by
  have e : s.mem.readW (s.gpr .x0 + BitVec.ofNat 64 7008) 64 =
      Mem.readW (fun _ => 0) (s.gpr .x0 + BitVec.ofNat 64 7008) 64 :=
    Mem.readW_congr fun i hi => by
      have hb := tail_byte s (i := i) (by omega_using [hi])
      have hz : (tailOf s)[4608 + i]? = some 0 := by
        rw [← List.getElem?_drop]
        simp only [Spec.MlKem.MatrixFlagZero, Spec.MlKem.Params.matrixLen, Spec.MlKem.mlKem768] at h
        rw [h, List.getElem?_replicate, ite_eq_left (by omega_using [hi])]
      rw [hb] at hz
      exact Option.some.inj hz
  rw [flagW, e, zeroW]

/-- States with the same bytes after the key, at the same `x0`, have the same flag word. -/
theorem flagW_eq {s s' : State} (hr : s.gpr .x0 = s'.gpr .x0) (h : tailOf s = tailOf s') :
    flagW s = flagW s' := by
  rw [flagW, flagW, ← hr, Mem.readW_congr fun i hi => ?_]
  have h₁ := tail_byte s (i := i) (by omega_using [hi])
  have h₂ := tail_byte s' (i := i) (by omega_using [hi])
  rw [h, h₂, ← hr] at h₁
  exact (Option.some.inj h₁).symm

end


/-! ## The body -/

section
variable {sha3 : Bool}

/-- **`vg_mlkem768_decaps_matrix`'s body** (`Kem16P.decapsM`): `decaps` where
the flag after `Â` is zero, `decapsMat`, which reads `Â`, where it is not. -/
theorem decapsM768_verified (v : Proof.Sha3.AArch64.Permutation) (hsat : ∃ s, (bodyK v.callee.name).pre s) :
    Verified AArch64.target
      (Impl.MlKem.AArch64.Kem16P.decapsM sha3 (fixedHash v.callee) (FixedHash.prfW v.callee) v.callee lay768)
      (bodyK v.callee.name) := by
  have run (s : State) (hs : (bodyK v.callee.name).pre s) := guard_run s (flag_in (body_pre hs).1.1)
  refine Verified.entryBranchC (k₁ := kN v.callee.name) (k₂ := kM v.callee.name)
    (p := fun s => flagW s == 0) (fun s => [.addr (s.gpr .x0 + BitVec.ofNat 64 7008)])
    (decapsN768_ok (sha3 := sha3) v) ⟨fun _ h => decapsMat768_run (sha3 := sha3) v h, decapsMat768_ct (sha3 := sha3) v⟩ (fun s hs => ?_) ?_ hsat
  · obtain ⟨⟨hm, hc⟩, d⟩ := body_pre hs
    refine ⟨guarded s, run s hs, guard_eval s,
      fun _ => ⟨⟨⟨(preM_write (Q' := fun _ _ => True) (flagW s) hm fun _ => trivial :), hc⟩, d⟩,
        fun _ a q => ⟨abi_write a, body_post hs (post_write q)⟩⟩,
      fun hp => ⟨⟨⟨(preM_write (Q' := Spec.MlKem.MatrixOf Spec.MlKem.mlKem768) (flagW s) hm fun hg => ?_ :), hc⟩, d⟩,
        fun _ a q => ⟨abi_write a, body_post hs (post_write q)⟩⟩⟩
    rcases hg with hz | hm
    · have h0 : flagW s = 0 := flagW_zero (s := s) hz
      simp only [h0] at hp
      exact absurd hp (by decide)
    · exact hm
  · intro s s' u u' hs hs' hq e e'
    rw [run s hs] at e
    rw [run s' hs'] at e'
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e')
    obtain ⟨⟨hp, hc⟩, hn, hr, ht⟩ := body_pub hq
    exact ⟨by rw [hr], by rw [flagW_eq hr ht], fun _ => ⟨⟨pub_write hp, hc⟩, hn⟩, fun _ => ⟨⟨pub_write hp, hc⟩, hn⟩⟩

end

end VG.Proof.MlKem.AArch64.Kem16P

end
