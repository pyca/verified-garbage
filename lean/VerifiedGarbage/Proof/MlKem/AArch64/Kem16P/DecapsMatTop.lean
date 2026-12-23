module

public import VerifiedGarbage.Impl.MlKem1024.AArch64.KeyGen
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
import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.TableApart
import VerifiedGarbage.Proof.Framework.Cold
import VerifiedGarbage.Proof.Framework.Merge
meta import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.DecapsMat
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.AArch64.DepthFill
meta import VerifiedGarbage.TCB.Axioms

/-!
# ML-KEM on AArch64: the body of `decaps_matrix`

`Kem16P.decapsM` computes `m'`, `G` and `z ‖ c`, which both ways share, and
loads the flag after `Â` in `dk` (`prefixF_ok`): where it is zero, it runs the
rest of `decaps` (`decapsRestP_ok`); where it is not, the rest of the
decapsulation that reads `Â` from after the key (`matRest_ok`). The flag is
public, as the bytes after the key are: the start's constant time is the
taint analysis's and the load's, the rest of `decaps`'s is `decapsRestP_ct`,
and the other branch's the taint analyses' before and after the calls of
`jPrfBody`, and `jPrfs_relCT`'s of the calls (`decapsM_ct`). Both are proven
for any parameter set whose instance has the facts and checks of
`MatInst` (`decapsM_verified`): ML-KEM-768's and ML-KEM-1024's.
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Kem16P

open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Proof.MlKem.AArch64
open VG.Proof.MlKem.AArch64.Optimized
open VG.Proof.MlKem.AArch64.FixedHash (fixedHash hole prfW_valid symSums deStart768_depth deStart1024_depth)

/-! ## The checks of the instances -/

/-- How many calls of `jPrfBody` the branch for `Â` after the key makes: the PRF outputs the
hashes place, two to a call. -/
abbrev nJ (P : KemLay) : Nat :=
  (Impl.MlKem.AArch64.Kem16P.placed P (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P)) + 1) / 2

/-- The blocks of `J(z ‖ c)` absorbed after the calls of `jPrfBody`, the
copy of `J(z ‖ c)`, and the rest of the decapsulation, reading `Â` from `dk`. -/
abbrev restM (c : Impl.Sha3.AArch64.Callee) (P : KemLay) : Prog isa :=
  Impl.MlKem.AArch64.seqs [Impl.MlKem.AArch64.Kem16P.jTopFrom c P (nJ P),
    .block Impl.MlKem.AArch64.Kem16.tailJ,
    Impl.MlKem.AArch64.Kem16P.encryptRestCall (FixedHash.prfW c) P (Impl.MlKem.AArch64.Kem16P.placed P
      (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P))) .x25 (384 * P.k) .x27
      (Impl.MlKem.AArch64.KEM.CB P) .key,
    P.deCmp]

theorem restM768_taint (c : Impl.Sha3.AArch64.Callee)
    (hS : Taint.AllOk (VectorSymbols.analysis restSymbols) (Proof.Sha3.AArch64.Callers.sums c)) :
    ∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [.x25,.x26,.x27])
      (Code.eraseI (restM c lay768)) h).isSome = true := by
  taint_decide_generic c := hole using hS

theorem restM1024_taint (c : Impl.Sha3.AArch64.Callee)
    (hS : Taint.AllOk (VectorSymbols.analysis restSymbols) (Proof.Sha3.AArch64.Callers.sums c)) :
    ∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [.x25,.x26,.x27])
      (Code.eraseI (restM c Impl.MlKem1024.AArch64.lay1024)) h).isSome = true := by
  taint_decide_generic c := hole using hS

theorem restM768_icalls (c : Impl.Sha3.AArch64.Callee) : Code.IcallsP (· = c.name) (restM c lay768) := by
  rw [show restM c lay768 = Code.fillHoles c.name c.code (restM hole lay768) by kernel_rfl]
  exact Code.icallsP_fillHoles (by decide +kernel)

theorem restM1024_icalls (c : Impl.Sha3.AArch64.Callee) :
    Code.IcallsP (· = c.name) (restM c Impl.MlKem1024.AArch64.lay1024) := by
  rw [show restM c Impl.MlKem1024.AArch64.lay1024 =
    Code.fillHoles c.name c.code (restM hole Impl.MlKem1024.AArch64.lay1024) by kernel_rfl]
  exact Code.icallsP_fillHoles (by decide +kernel)

theorem jArgs768_taint : ∀ b < nJ lay768,
    ∃ h, (taint.check (Taint.ofRegs [.x27]) (.block (Impl.MlKem.AArch64.Kem16P.jArgs lay768 b)) h).isSome = true := by
  intro b hb
  obtain e : nJ lay768 = 3 := by decide
  rw [e] at hb
  rcases (by omega_using [hb] : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩

theorem jArgs1024_taint : ∀ b < nJ Impl.MlKem1024.AArch64.lay1024,
    ∃ h, (taint.check (Taint.ofRegs [.x27])
      (.block (Impl.MlKem.AArch64.Kem16P.jArgs Impl.MlKem1024.AArch64.lay1024 b)) h).isSome = true := by
  intro b hb
  obtain e : nJ Impl.MlKem1024.AArch64.lay1024 = 5 := by decide
  rw [e] at hb
  rcases (by omega_using [hb] : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩
  · exact ⟨_, by taint_decide⟩

theorem jPrfs768_depth {sha3 : Impl.Sha3.AArch64.PairKernel} :
    (Impl.MlKem.AArch64.seqs ((List.range (nJ lay768)).map
        (Impl.MlKem.AArch64.Kem16P.jPrf sha3 lay768))).aarch64Depth ≤ 8 := by
  cases sha3
  · decide +kernel
  · decide +kernel

theorem jPrfs1024_depth {sha3 : Impl.Sha3.AArch64.PairKernel} :
    (Impl.MlKem.AArch64.seqs ((List.range (nJ Impl.MlKem1024.AArch64.lay1024)).map
        (Impl.MlKem.AArch64.Kem16P.jPrf sha3 Impl.MlKem1024.AArch64.lay1024))).aarch64Depth ≤ 8 := by
  cases sha3
  · decide +kernel
  · decide +kernel

theorem jTopFrom768_depth (v : Proof.Sha3.AArch64.Permutation) :
    (Impl.MlKem.AArch64.Kem16P.jTopFrom v.callee lay768 (nJ lay768)).aarch64Depth ≤ 8 :=
  Code.aarch64Depth_le_of_fillHoles_le (d := 5) (n := v.callee.name)
    (e := Impl.MlKem.AArch64.Kem16P.jTopFrom hole lay768 (nJ lay768))
    (by kernel_rfl) v.depth (by decide +kernel)

theorem jTopFrom1024_depth (v : Proof.Sha3.AArch64.Permutation) :
    (Impl.MlKem.AArch64.Kem16P.jTopFrom v.callee Impl.MlKem1024.AArch64.lay1024
      (nJ Impl.MlKem1024.AArch64.lay1024)).aarch64Depth ≤ 8 :=
  Code.aarch64Depth_le_of_fillHoles_le (d := 5) (n := v.callee.name)
    (e := Impl.MlKem.AArch64.Kem16P.jTopFrom hole Impl.MlKem1024.AArch64.lay1024 (nJ Impl.MlKem1024.AArch64.lay1024))
    (by kernel_rfl) v.depth (by decide +kernel)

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
    (ha : ∀ i < P.k, ∀ j < P.k, aMW true (dkM P s₀) mB i j = a i j)
    (hD : Decaps.DoneW P s₀ (dkM P s₀) mB 1 s') : (decapsAArch64 P).post s₀ s' := by
  show Spec.MlKem.Outcome (fun iters => Spec.MlKem.decapsInternal P.params iters (bytesAt s₀.mem (s₀.gpr .x0) P.dkLen)
    (bytesAt s₀.mem (s₀.gpr .x1) P.ctLen)) ((s'.gpr .x0).setWidth 32) (bytesAt s'.mem (s₀.gpr .x2) 32)
  have key : bytesAt s'.mem (s₀.gpr .x2) 32 =
      if Decaps.cD P s₀ = Decaps.cprW P s₀ (dkM P s₀) mB then (Decaps.gD P s₀).1 else Decaps.jD P s₀ := hD.key
  rw [key, hD.x0]
  refine .inl ⟨rfl, iters, ?_⟩
  show Spec.MlKem.decapsInternal P.params iters (Decaps.dkD P s₀) (Decaps.cD P s₀) = _
  rw [KPke.decapsInternal_eq, KPke.kpkeEncrypt_some (p := P.params) ⟨rfl, rfl⟩
    (a := aMW true (dkM P s₀) mB) fun i hi j hj => by
      rw [KPke.ekRho_dkEk, ha i hi j hj]; exact hs i hi j hj]
  rfl

end

/-! ## An instance's two branches -/

section
variable {sha3 : Impl.Sha3.AArch64.PairKernel} {P : KemLay}
open VG.Proof.MlKem.AArch64.Kem
open VG.Proof.MlKem.AArch64.Decaps (deL)
open VG.Proof.MlKem.AArch64.Hybrid (decapsAArch64S entryContractS preSD entryS_tables entryS_symbols TStk)
open VG.Spec.Sha3 (bytesAt)

/-- What `decapsM` needs of a parameter set `P`, over the permutation `v`:
the facts its proofs take of `P`, and the checks of its code. -/
structure MatInst (sha3 : Impl.Sha3.AArch64.PairKernel) (v : Proof.Sha3.AArch64.Permutation) (P : KemLay) : Prop where
  wf : P.Wf
  hG : FixedHash.HashCorrect (fixedHash v.callee) v.callee.name .x27 Impl.MlKem.AArch64.KEM.ST
    Impl.MlKem.AArch64.KEM.WK 72 6 [⟨.x27,Impl.MlKem.AArch64.KEM.MB,32⟩,⟨.x25,768*P.k+32,32⟩]
    [⟨.x27,Impl.MlKem.AArch64.KEM.KP,32⟩,⟨.x27,Impl.MlKem.AArch64.KEM.RB,32⟩]
  srcOk : Hybrid.SrcOk (Impl.MlKem.AArch64.Kem16.jSrc P)
  hashOk : Hybrid.HashOk P (Impl.MlKem.AArch64.Kem16.jSrc P)
  h8 : 8 * (P.ctLen / 8) = P.ctLen
  room : Noise.Room P
  calls : Widths P
  hpl : 2 * P.k ≤ Impl.MlKem.AArch64.Kem16P.placed P
    (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P))
  hfin : finalCount P (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P)) =
    Impl.MlKem.AArch64.Kem16P.placed P (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P))
  depthA : (Impl.MlKem.AArch64.FixedHashDecaps.deStartUsing (fixedHash v.callee) P).aarch64Depth ≤ 4
  depthM : (Impl.MlKem.AArch64.Kem16P.matrixP sha3 P (Impl.MlKem.AArch64.Kem16.jSrc P)
    (.block Impl.MlKem.AArch64.Kem16.tailJ)).aarch64Depth ≤ 8
  habs : ∀ blk, 136 * blk < (Impl.MlKem.AArch64.Kem16.jSrc P).len → ∃ h,
    (taint.check (Taint.ofRegs [(Impl.MlKem.AArch64.Kem16.jSrc P).r, .x27])
      (.block (Impl.MlKem.AArch64.Hybrid.absorbBlock (Impl.MlKem.AArch64.Kem16.jSrc P) blk)) h).isSome = true
  restPIcalls : Code.IcallsP (· = v.callee.name) (.seq (Impl.MlKem.AArch64.Kem16P.encryptRestCall
    (FixedHash.prfW v.callee) P (Impl.MlKem.AArch64.Kem16P.placed P
      (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P))) .x25 (384 * P.k) .x27
      (Impl.MlKem.AArch64.KEM.CB P)) P.deCmp)
  restPTaint : ∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [.x25,.x26,.x27])
    (Code.eraseI (.seq (Impl.MlKem.AArch64.Kem16P.encryptRestCall (FixedHash.prfW v.callee) P
      (Impl.MlKem.AArch64.Kem16P.placed P (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P)))
      .x25 (384 * P.k) .x27 (Impl.MlKem.AArch64.KEM.CB P)) P.deCmp)) h).isSome = true
  k1 : 1 ≤ P.k * P.k
  len : P.dkLen + (512 * (P.k * P.k) + 8) < 2 ^ 64
  hroom : ∀ N < 2 * nJ P, N < 256 ∧ Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP P) N + 128 ≤
    Impl.MlKem.AArch64.KEM.SV P ∧ Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP P) N < 65536
  hjp : ∀ b < nJ P, 136 * b + 136 ≤ 32 + P.ctLen ∧ 2 * b + 0x1f00 < 65536 ∧
    Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP P) (2 * b) + 296 ≤ Impl.MlKem.AArch64.KEM.CB P - 32 ∧
    Impl.MlKem.AArch64.Kem16P.bufOff (Impl.MlKem.AArch64.KEM.TP P) (2 * b) < 65536 ∧
    Impl.MlKem.AArch64.KEM.CB P - 32 + 136 * b < 65536
  hjb : nJ P < Impl.MlKem.AArch64.Hybrid.blocks (Impl.MlKem.AArch64.Kem16.jSrc P)
  jn : 1 ≤ nJ P
  depthP : (Impl.MlKem.AArch64.seqs ((List.range (nJ P)).map
    (Impl.MlKem.AArch64.Kem16P.jPrf sha3 P))).aarch64Depth ≤ 8
  depthJ : (Impl.MlKem.AArch64.Kem16P.jTopFrom v.callee P (nJ P)).aarch64Depth ≤ 8
  jArgs : ∀ b < nJ P, ∃ h, (taint.check (Taint.ofRegs [.x27])
    (.block (Impl.MlKem.AArch64.Kem16P.jArgs P b)) h).isSome = true
  startIcalls : Code.IcallsP (· = v.callee.name)
    (.seq (Impl.MlKem.AArch64.FixedHashDecaps.deStartUsing (fixedHash v.callee) P)
      (.block (Impl.MlKem.AArch64.Kem16.startJ P)))
  startTaint : ∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [.x0,.x1,.x2,.x3])
    (Code.eraseI (.seq (Impl.MlKem.AArch64.FixedHashDecaps.deStartUsing (fixedHash v.callee) P)
      (.block (Impl.MlKem.AArch64.Kem16.startJ P)))) h).isSome = true
  restIcalls : Code.IcallsP (· = v.callee.name) (restM v.callee P)
  restTaint : ∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [.x25,.x26,.x27])
    (Code.eraseI (restM v.callee P)) h).isSome = true
  selTaint : ∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [.x14,.x25,.x26,.x27])
    (.block (deSel ++ P.kemEpilogue)) h).isSome = true

variable {v : Proof.Sha3.AArch64.Permutation}

/-- `Tables` with one more region to read. -/
theorem tables_cons {s : State} (h : Optimized.Tables s) (r : Region) :
    Optimized.Tables (s.withRegions (r :: s.rd) s.wr) := by
  have cov : ∀ {x : List Region}, Covers x (s.rd ++ s.wr) → Covers x ((r :: s.rd) ++ s.wr) := fun hc =>
    hc.trans (Covers.of_mem fun q hq => List.mem_cons_of_mem _ hq)
  exact ⟨h.shuffle, cov h.shuffleRead, h.shuffleApart, h.shuffleStack, h.gamma, cov h.gammaRead, h.gammaApart,
    h.gammaStack, ⟨⟨h.transforms.forward.1, cov h.transforms.forward.2.1, h.transforms.forward.2.2⟩,
      ⟨h.transforms.inverse.1, cov h.transforms.inverse.2.1, h.transforms.inverse.2.2⟩,
      h.transforms.forwardStack, h.transforms.inverseStack⟩⟩

/-- What the body runs from: the state permitted to read the bytes after the key. -/
theorem readyM (I : MatInst sha3 v P) {Q : List Byte → List Byte → Prop} {s : State}
    (h : (Proof.Sha3.AArch64.Contract.d8 v.callee.name (entryContractS (decapsAArch64M P Q))).pre s) :
    Pre P (deL P) (readD P s) ∧ Hybrid.Stk128 P (deL P) (readD P s) ∧
      Optimized.Tables (readD P s) ∧ TStk (readD P s) ∧
      Proof.Sha3.AArch64.D8 v.callee.name (readD P s) := by
  obtain ⟨hE, d⟩ := h
  have hN := entryD_narrow hE
  have ss := preSD hN.1
  have ts := entryS_tables hN
  have hp0 : Pre P (deL P) (narrowD P s) := kem_unstrip (Decaps.pre_of I.wf ss.1)
  exact ⟨⟨fun b hb => List.mem_cons_of_mem _ (hp0.rd b hb), hp0.wr, hp0.args, hp0.sp64, hp0.slots, hp0.scw,
    hp0.scl, hp0.wf⟩, ⟨ss.2.sp, ss.2.args⟩, tables_cons ts.1 _, Hybrid.TStk.of ts.2 rfl rfl, d⟩

/-- `Â` after the key, which the body may read and never writes. -/
theorem tailPre_of (I : MatInst sha3 v P) {Q : List Byte → List Byte → Prop} {s : State}
    (h : (Proof.Sha3.AArch64.Contract.d8 v.callee.name (entryContractS (decapsAArch64M P Q))).pre s) :
    TailPre P (readD P s) := by
  obtain ⟨-, wr, d02, d03, -, -, -, -, k0, -, -, -, -⟩ := h.1.1
  have sub : Region.Sub (tlR P (readD P s)) ⟨s.gpr .x0, P.dkLen + mLenD P⟩ :=
    R.sub (by show _ ≤ P.dkLen + (512 * (P.k * P.k) + 8); omega_using [])
  exact ⟨List.mem_cons_self .., I.len, fun r hr => by
    rcases List.mem_cons.mp (show r ∈ [_, _] by rw [← wr]; exact hr) with rfl | hr
    · exact d02.sub_left sub
    · rw [List.mem_singleton.mp hr]; exact d03.sub_left sub, (k0.sub_right sub).symm⟩

end

/-! ## ML-KEM-768's and ML-KEM-1024's instances -/

section
open VG.Proof.MlKem.AArch64.Hybrid (srcOkJ768 hashOkJ768 srcOkJ1024 hashOkJ1024 startJ768_taint startJ768_icalls
  startJ1024_taint startJ1024_icalls habsJ768 habsJ1024)
open VG.Proof.MlKem.AArch64.FixedHash (deG768_correct deG1024_correct)

theorem matInst768 {sha3 : Impl.Sha3.AArch64.PairKernel} (v : Proof.Sha3.AArch64.Permutation) : MatInst sha3 v lay768 :=
  ⟨VG.Proof.MlKem.AArch64.KeyGen.wf768, deG768_correct v, srcOkJ768, hashOkJ768, by decide, Noise.room768,
    VG.Proof.MlKem.AArch64.Encaps.widths768, by decide, by decide, deStart768_depth v,
    matrixPJ768_depth (sha3 := sha3), habsJ768, deRestP768_icalls v.callee,
    deRestP768_taint v.callee (symSums v), by decide, by decide, by decide, by decide,
    by decide, by decide, jPrfs768_depth (sha3 := sha3), jTopFrom768_depth v, jArgs768_taint,
    startJ768_icalls v.callee, startJ768_taint v.callee (symSums v), restM768_icalls v.callee,
    restM768_taint v.callee (symSums v), deSel768_taint⟩

theorem matInst1024 {sha3 : Impl.Sha3.AArch64.PairKernel} (v : Proof.Sha3.AArch64.Permutation) :
    MatInst sha3 v Impl.MlKem1024.AArch64.lay1024 :=
  ⟨VG.Proof.MlKem1024.AArch64.KeyGen.wf1024, deG1024_correct v, srcOkJ1024, hashOkJ1024, by decide,
    Noise.room1024, VG.Proof.MlKem1024.AArch64.Encaps.widths1024, by decide, by decide, deStart1024_depth v,
    matrixPJ1024_depth (sha3 := sha3), habsJ1024, deRestP1024_icalls v.callee,
    deRestP1024_taint v.callee (symSums v), by decide, by decide, by decide, by decide,
    by decide, by decide, jPrfs1024_depth (sha3 := sha3), jTopFrom1024_depth v, jArgs1024_taint,
    startJ1024_icalls v.callee, startJ1024_taint v.callee (symSums v), restM1024_icalls v.callee,
    restM1024_taint v.callee (symSums v), deSel1024_taint⟩

end

/-! ## The flag -/

section
variable {P : KemLay}
open VG.Proof.MlKem.AArch64.Hybrid (entryContractS)
open VG.Spec.Sha3 (bytesAt)

/-- The offset of the flag after `Â` in `dk`. -/
abbrev flagOff (P : KemLay) : Nat := P.dkLen + 512 * (P.k * P.k)

/-- The bytes after the key at `x0`. -/
abbrev tailOf (P : KemLay) (s : State) : List Byte := bytesAt s.mem (s.gpr .x0 + BitVec.ofNat 64 P.dkLen) (mLenD P)

/-- The flag word after `Â`. -/
abbrev flagW (P : KemLay) (s : State) : BitVec 64 := s.mem.readW (s.gpr .x0 + BitVec.ofNat 64 (flagOff P)) 64

/-- Byte `512 k² + i` of the bytes after the key is byte `i` of the flag word. -/
theorem tail_byte (s : State) {i : Nat} (hi : i < 8) :
    (tailOf P s)[P.params.matrixLen + i]? =
      some (s.mem (s.gpr .x0 + BitVec.ofNat 64 (flagOff P) + BitVec.ofNat 64 i)) := by
  have em : P.params.matrixLen = 512 * (P.k * P.k) := by
    show 512 * P.k * P.k = _; rw [Nat.mul_assoc]
  have hm : mLenD P = 512 * (P.k * P.k) + 8 := rfl
  have ef : flagOff P = P.dkLen + 512 * (P.k * P.k) := rfl
  rw [tailOf, bytesAt, List.getElem?_map, List.getElem?_range (by omega_using [hi, em, hm]), Option.map_some,
    BitVec.add_assoc, BitVec.add_assoc]
  refine congrArg (fun a => some (s.mem (s.gpr .x0 + a))) ?_
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega_using [em, ef])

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
theorem flagW_zero {s : State}
    (h : Spec.MlKem.MatrixFlagZero P.params (tailOf P s)) : flagW P s = 0 := by
  have e : s.mem.readW (s.gpr .x0 + BitVec.ofNat 64 (flagOff P)) 64 =
      Mem.readW (fun _ => 0) (s.gpr .x0 + BitVec.ofNat 64 (flagOff P)) 64 :=
    Mem.readW_congr fun i hi => by
      have hb := tail_byte (P := P) s (i := i) (by omega_using [hi])
      have hz : (tailOf P s)[P.params.matrixLen + i]? = some 0 := by
        rw [← List.getElem?_drop]
        unfold Spec.MlKem.MatrixFlagZero at h
        rw [h, List.getElem?_replicate, ite_eq_left (by omega_using [hi])]
      rw [hb] at hz
      exact Option.some.inj hz
  rw [flagW, e, zeroW]

/-- States with the same bytes after the key, at the same `x0`, have the same flag word. -/
theorem flagW_eq {s s' : State} (hr : s.gpr .x0 = s'.gpr .x0)
    (h : tailOf P s = tailOf P s') : flagW P s = flagW P s' := by
  rw [flagW, flagW, ← hr, Mem.readW_congr fun i hi => ?_]
  have h₁ := tail_byte (P := P) s (i := i) (by omega_using [hi])
  have h₂ := tail_byte (P := P) s' (i := i) (by omega_using [hi])
  rw [h, h₂, ← hr] at h₁
  exact (Option.some.inj h₁).symm

end

/-! ## The body -/

section
variable {sha3 : Impl.Sha3.AArch64.PairKernel} {P : KemLay} {v : Proof.Sha3.AArch64.Permutation}
open VG.Proof.MlKem.AArch64.Kem
open VG.Proof.MlKem.AArch64.Decaps (deL rhoD)
open VG.Proof.MlKem.AArch64.Hybrid (entryContractS entryS_symbols TStk)
open VG.Spec.Sha3 (bytesAt)

/-- The contract of the body: the entry's, with `MatrixGiven`, whose public
parts include the bytes after the key. -/
def kG (P : KemLay) (nm : String) : Contract isa where
  pre := (Proof.Sha3.AArch64.Contract.d8 nm
    (entryContractS (decapsAArch64M P (Spec.MlKem.MatrixGiven P.params)))).pre
  post := (Proof.Sha3.AArch64.Contract.d8 nm
    (entryContractS (decapsAArch64M P (Spec.MlKem.MatrixGiven P.params)))).post
  pub s t := (Proof.Sha3.AArch64.Contract.d8 nm
    (entryContractS (decapsAArch64M P (Spec.MlKem.MatrixGiven P.params)))).pub s t ∧ tailOf P s = tailOf P t

/-- Writing `x9` keeps every register a register of `x9`'s list does not name. -/
theorem keep_x9 (t : State) (w : BitVec 64) : Keep [.x9] t (t.write .x .x9 w) :=
  ⟨fun _ hr => RegUpd.gpr_write_of_ne _ _ _ fun e => hr (by rw [e]; exact List.mem_singleton_self _),
    rfl, rfl, rfl, fun _ _ => rfl⟩

/-- What `startJ` leaves holds still once `x9` is written. -/
theorem afterJ_write {r t : State} (h : Hybrid.AfterJ P r t) (w : BitVec 64) :
    Hybrid.AfterJ P r (t.write .x .x9 w) :=
  ⟨⟨h.a.kb.frame (keep_x9 t w) (Frame.refl [] _) (by decide) (fun _ h => by simp at h),
    by rw [RegUpd.gpr_write_of_ne _ _ _ (by decide : ¬Reg.x24 = .x9)]; exact h.a.x24,
    h.a.m, h.a.kp, h.a.r, h.a.rho⟩, h.zero, h.msg⟩

/-- The load of the flag, from `x25` with the flag's offset. -/
theorem ldr_run (t : State) (hf : flagOff P % 8 = 0 ∧ flagOff P < 32768)
    (h : InRegions (t.rd ++ t.wr) (t.gpr .x25 + BitVec.ofNat 64 (flagOff P)) 8) :
    execBlock isa [.ldr .x .x9 .x25 (P.dkLen + 512 * (P.k * P.k))] t =
      some (t.write .x .x9 (t.mem.readW (t.gpr .x25 + BitVec.ofNat 64 (flagOff P)) 64),
        [.addr (t.gpr .x25 + BitVec.ofNat 64 (flagOff P))]) := by
  simp only [execBlock, isa, exec_ldr_x hf h, Option.map_some, addrs, List.map_cons, List.map_nil,
    List.append_nil]

/-- Memory that the entry's writable regions and stack frame bound leaves the flag as it was. -/
theorem flag_frame {Q : List Byte → List Byte → Prop} {s : State}
    (h : (decapsAArch64M P Q).pre (stripConsts constants s)) (hl : P.dkLen + mLenD P < 2 ^ 64) {m : Mem}
    (hf : Frame (s.wr ++ [below s.sp 128]) s.mem m) :
    m.readW (s.gpr .x0 + BitVec.ofNat 64 (flagOff P)) 64 = flagW P s := by
  obtain ⟨-, wr, d02, d03, -, -, -, -, k0, -, -, -, -⟩ := h
  have hc : (⟨s.gpr .x0, P.dkLen + mLenD P⟩ : Region).Contains (s.gpr .x0 + BitVec.ofNat 64 (flagOff P)) 8 :=
    contains_off (by show P.dkLen + 512 * (P.k * P.k) + 8 ≤ P.dkLen + (512 * (P.k * P.k) + 8); omega_using []) hl
  show (m.read _ (64 / 8)).setWidth 64 = (s.mem.read _ (64 / 8)).setWidth 64
  rw [Frame.read hf hc (fun r hr => ?_) (by decide)]
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_cons.mp (show r ∈ [_, _] by rw [← wr]; exact hr) with rfl | hr
    · exact d02
    · rw [List.mem_singleton.mp hr]; exact d03
  · rw [List.mem_singleton.mp hr]; exact k0.symm

/-- `WP` with the frame the code's writable regions and 128 bytes of stack bound. -/
theorem WP.frameDk {c : Prog isa} {s : State} {Q : State → Prop} (h : WP isa c s Q) (hn : c.aarch64Depth ≤ 8) :
    WP isa c s fun t => Q t ∧ Frame (s.wr ++ [below s.sp 128]) s.mem t.mem := by
  obtain ⟨tr, t, he, hq⟩ := h
  exact ⟨tr, t, he, hq, Frame.below_mono (VG.AArch64.Exec.frameSp he (by omega_using [hn]))
    (by omega_using [hn]) (by decide)⟩

/-- **The start both ways share**: `m'`, `G`, `z ‖ c` and the flag in `x9`. -/
theorem prefixF_ok (I : MatInst sha3 v P) (hf : flagOff P % 8 = 0 ∧ flagOff P < 32768)
    {Q : List Byte → List Byte → Prop} {s : State}
    (h : (Proof.Sha3.AArch64.Contract.d8 v.callee.name (entryContractS (decapsAArch64M P Q))).pre s) :
    WP isa (.seq (Impl.MlKem.AArch64.FixedHashDecaps.deStartUsing (fixedHash v.callee) P)
      (.block (Impl.MlKem.AArch64.Kem16.startJ P ++
        ([.ldr .x .x9 .x25 (P.dkLen + 512 * (P.k * P.k))] : List Instr))))
      (readD P s) fun t =>
      Hybrid.AfterJ P (readD P s) t ∧ Optimized.Tables t ∧ TStk t ∧ t.syms = (readD P s).syms ∧
        TailAt P (readD P s) (readD P s).mem t.mem ∧ t.gpr .x9 = flagW P s := by
  obtain ⟨hp, -, tb, tk, d⟩ := readyM I h
  have ht := tailPre_of I h
  have hw := hp.wf
  have scratch0 : Covers [⟨kA (readD P s) (deL P).sc,P.scl⟩] (readD P s).wr := by
    have hh := cov_w₀ hp (b:=(deL P).sc) (o:=0) (l:=P.scl) ⟨hp.scw,hp.scb⟩
      (by rw [hp.scl]; omega_using [])
    simpa only [R,ptr_zero] using hh
  have W : WP isa (.seq (Impl.MlKem.AArch64.FixedHashDecaps.deStartUsing (fixedHash v.callee) P) (.block (Impl.MlKem.AArch64.Kem16.startJ P))) (readD P s)
      fun t => Hybrid.AfterJ P (readD P s) t ∧ Optimized.Tables t ∧ TStk t ∧ t.syms = (readD P s).syms := by
    refine WP.seq (WP.mono_syms (Optimized.WP.tablesDepth (Decaps.start_using_ok (fixedHash v.callee) I.hG hp
      I.calls tb.transforms tb.gamma tb.gammaRead (Optimized.apart_of_covers tb.gammaApart scratch0) d) tb
      I.depthA) fun uA ⟨hA, ta⟩ syA => ?_)
    have tsA : TStk uA := tk.of syA (by rw [hA.kb.sp])
    exact WP.mono_syms (Optimized.WP.tablesDepth (Hybrid.startJ_ok hp I.h8 hA) ta (Nat.zero_le _))
      fun sJ ⟨hJ, tj⟩ syJ => ⟨hJ, tj, tsA.of syJ (by rw [hJ.a.kb.sp, hA.kb.sp]), syJ.trans syA⟩
  have W' := WP.frameDk W (by simp only [Code.aarch64Depth, Nat.max_le]; exact ⟨Nat.le_trans I.depthA (by decide), Nat.zero_le _⟩)
  rw [WP.seq_iff] at W' ⊢
  refine WP.mono W' fun a ha => ?_
  rw [WP.block_append_iff]
  refine WP.mono ha fun t ⟨⟨hJ, tj, tsJ, syJ⟩, fr⟩ => ?_
  have x25 : t.gpr .x25 = s.gpr .x0 := hJ.a.kb.x25
  have hc : (⟨s.gpr .x0, P.dkLen + mLenD P⟩ : Region).Contains (s.gpr .x0 + BitVec.ofNat 64 (flagOff P)) 8 :=
    contains_off (by show P.dkLen + 512 * (P.k * P.k) + 8 ≤ P.dkLen + (512 * (P.k * P.k) + 8); omega_using []) I.len
  have hin : InRegions (t.rd ++ t.wr) (t.gpr .x25 + BitVec.ofNat 64 (flagOff P)) 8 :=
    ⟨_, List.mem_append_left _ (by rw [hJ.a.kb.rd]; exact List.mem_cons_self ..), by rw [x25]; exact hc⟩
  exact ⟨_, _, .block (ldr_run t hf hin), afterJ_write hJ _, Optimized.Tables.frame tj rfl rfl rfl rfl (Frame.refl _ _),
    tsJ.of rfl rfl, syJ, TailAt.frame ht (fun _ _ => rfl) fr,
    by rw [RegUpd.gpr_write_self, x25]; exact flag_frame h.1.1 I.len fr⟩

/-- The load of the flag leaks its address, the flag's in `dk`. -/
theorem ldr_trace (hf : flagOff P % 8 = 0 ∧ flagOff P < 32768) {s : State}
    (hl : P.dkLen + mLenD P < 2 ^ 64) {x y : State} {tl : List Leak}
    (hb : KB P (deL P) (readD P s) x)
    (e : Exec isa (.block [.ldr .x .x9 .x25 (P.dkLen + 512 * (P.k * P.k))]) x tl y) :
    tl = [.addr (s.gpr .x0 + BitVec.ofNat 64 (flagOff P))] := by
  have x25 : x.gpr .x25 = s.gpr .x0 := hb.x25
  have hc : (⟨s.gpr .x0, P.dkLen + mLenD P⟩ : Region).Contains (s.gpr .x0 + BitVec.ofNat 64 (flagOff P)) 8 :=
    contains_off (by show P.dkLen + 512 * (P.k * P.k) + 8 ≤ P.dkLen + (512 * (P.k * P.k) + 8); omega_using []) hl
  have hin : InRegions (x.rd ++ x.wr) (x.gpr .x25 + BitVec.ofNat 64 (flagOff P)) 8 :=
    ⟨_, List.mem_append_left _ (by rw [hb.rd]; exact List.mem_cons_self ..), by rw [x25]; exact hc⟩
  rw [Exec.block_iff, ldr_run x hf hin] at e
  rw [← x25]; exact (Prod.mk.inj (Option.some.inj e)).2.symm

/-- Where the flag is not zero, `dk` is followed by `Â`. -/
theorem matOf {s : State} (h : (kG P v.callee.name).pre s) (hz : (flagW P s == 0) = false) :
    Spec.MlKem.MatrixOf P.params (Spec.MlKem.dkRho P.params (bytesAt s.mem (s.gpr .x0) P.dkLen)) (tailOf P s) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hQ⟩ := h.1.1
  rcases hQ with hz' | hm
  · rw [flagW_zero (s := s) hz'] at hz; exact absurd hz (by decide)
  · exact hm

/-- The branch for `Â` after the key, from what the start leaves. -/
theorem matRest_ok (I : MatInst sha3 v P) {s : State} (h : (kG P v.callee.name).pre s)
    (hz : (flagW P s == 0) = false) {sL : State} (hJ : Hybrid.AfterJ P (readD P s) sL)
    (tj : Optimized.Tables sL) (tsJ : TStk sL) (syJ : sL.syms = (readD P s).syms)
    (tJ : TailAt P (readD P s) (readD P s).mem sL.mem) :
    WPs [Impl.MlKem.AArch64.seqs ((List.range (nJ P)).map (Impl.MlKem.AArch64.Kem16P.jPrf sha3 P)),
      Impl.MlKem.AArch64.Kem16P.jTopFrom v.callee P (nJ P), .block Impl.MlKem.AArch64.Kem16.tailJ] sL
      fun u => WP isa (Impl.MlKem.AArch64.Kem16P.encryptRestCall (FixedHash.prfW v.callee) P (Impl.MlKem.AArch64.Kem16P.placed P (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P))) .x25
          (384 * P.k) .x27 (Impl.MlKem.AArch64.KEM.CB P) .key) u
        fun d => WP isa P.deCmp d fun e => KB P (deL P) (readD P s) e ∧
          WP isa (.seq (Impl.MlKem.AArch64.keyTo14 P) (.block (deSel ++ P.kemEpilogue))) e fun t =>
            abiPreserved (readD P s) t ∧ (decapsAArch64 P).post (readD P s) t := by
  obtain ⟨hp, hk, -, -, d⟩ := readyM I h
  obtain ⟨iters, a, hsamp, hent⟩ := matrixOf_mem (p := P.params) (matOf h hz)
  have j0 : JT P (readD P s) 0 sL := ⟨hJ.a.kb, hJ.a.x24, hJ.a.rho, hJ.a.kp, hJ.a.r, hJ.a.m, hJ.msg,
    by rw [Hybrid.hstate_zero]; exact hJ.zero⟩
  have R := decapsMatRest_ok sha3 v (prfW_valid v) hp hk I.srcOk I.hashOk I.h8 I.room I.calls (tailPre_of I h)
    (a := a) (fun e he => by
      show PolyIsW 16 s.mem (s.gpr .x0 + BitVec.ofNat 64 (P.dkLen + 512 * e)) _
      rw [← ptr_add]; exact hent e he)
    I.k1 I.hpl I.hroom I.hjp I.hjb I.depthP I.depthJ d j0 tj tsJ tJ syJ
  exact WP.mono R fun _ h => WP.mono h fun _ h => WP.mono h fun _ h => WP.mono h fun _ h => WP.mono h fun _ h =>
    ⟨h.1, WP.mono h.2 fun _ ⟨ha, _, hab, hD⟩ => ⟨ha, post_ofMat (s₀ := readD P s) hsamp hab hD⟩⟩

theorem eval_zero9 (t : State) : isa.eval (.zero .x .x9) t = some (t.gpr .x9 == 0) := by
  simp [eval, State.read]

/-- **The body is correct**, run from the state permitted to read the bytes after the key. -/
theorem decapsM_runR (I : MatInst sha3 v P) (hf : flagOff P % 8 = 0 ∧ flagOff P < 32768) {s : State}
    (h : (kG P v.callee.name).pre s) :
    WP isa (Impl.MlKem.AArch64.Kem16P.decapsM sha3 (fixedHash v.callee) (FixedHash.prfW v.callee) v.callee P)
      (readD P s) fun t => abiPreserved (readD P s) t ∧ (decapsAArch64 P).post (readD P s) t := by
  obtain ⟨hp, hk, -, -, d⟩ := readyM I h
  have F := prefixF_ok I hf h
  unfold Impl.MlKem.AArch64.Kem16P.decapsM
  rw [WP.seq_iff] at F ⊢
  refine WP.mono F fun a ha => WP.seq (WP.mono ha fun t ⟨hJ, tj, tsJ, syJ, tJ, x9⟩ => ?_)
  rw [WP.iteCold_iff]
  cases hz : (flagW P s == 0)
  · obtain ⟨tr, t', e, q⟩ : WP isa (Impl.MlKem.AArch64.seqs
        [Impl.MlKem.AArch64.seqs ((List.range (nJ P)).map (Impl.MlKem.AArch64.Kem16P.jPrf sha3 P)),
          Impl.MlKem.AArch64.Kem16P.jTopFrom v.callee P (nJ P), .block Impl.MlKem.AArch64.Kem16.tailJ,
          Impl.MlKem.AArch64.Kem16P.deRestP (FixedHash.prfW v.callee) P (Impl.MlKem.AArch64.Kem16P.placed P (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P))) .key]) t
        (fun t => abiPreserved (readD P s) t ∧ (decapsAArch64 P).post (readD P s) t) := by
      refine WPs.seqs (List.cons_ne_nil _ _) ?_
      exact WP.mono (matRest_ok I h hz hJ tj tsJ syJ tJ) fun _ h => WP.mono h fun _ h => WP.mono h fun _ h =>
        WP.seq (WP.mono h fun _ h => WP.seq (WP.mono h fun _ h => h.2))
    exact ⟨_, t', .iteF (by rw [eval_zero9, x9, hz]) e, q⟩
  · obtain ⟨tr, t', e, q⟩ : WP isa (.seq (Impl.MlKem.AArch64.Kem16P.matrixP sha3 P (Impl.MlKem.AArch64.Kem16.jSrc P)
        (.block Impl.MlKem.AArch64.Kem16.tailJ)) (Impl.MlKem.AArch64.Kem16P.deRestP (FixedHash.prfW v.callee) P (Impl.MlKem.AArch64.Kem16P.placed P (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P))))) t
        (fun t => abiPreserved (readD P s) t ∧ (decapsAArch64 P).post (readD P s) t) := by
      have R := decapsRestP_ok (sha3 := sha3) (prfW_valid v) hp hk I.srcOk I.hashOk I.room I.calls I.hpl I.hfin
        I.depthM d (jPost_of hp hJ tj tsJ) tj tsJ syJ
      exact WP.seq (WP.mono R fun _ h => WP.seq (WP.mono h fun _ h => WP.seq (WP.mono h fun _ h => h.2)))
    exact ⟨_, t', .iteT (by rw [eval_zero9, x9, hz]) e, q⟩

/-- **The body is correct.** -/
theorem decapsM_run (I : MatInst sha3 v P) (hf : flagOff P % 8 = 0 ∧ flagOff P < 32768) {s : State}
    (h : (kG P v.callee.name).pre s) :
    ∃ t s', Exec isa (Impl.MlKem.AArch64.Kem16P.decapsM sha3 (fixedHash v.callee) (FixedHash.prfW v.callee)
      v.callee P) s t s' ∧ AArch64.target.abiPreserved s s' ∧ (kG P v.callee.name).post s s' := by
  obtain ⟨t, s₁, he, ha, hq⟩ := decapsM_runR I hf h
  exact ⟨t, _, exec_widen (covers_narrowD h.1.1).2 he, ha, hq⟩

/-- The branch for `Â` after the key keeps the invariant up to the load of the key's pointer. -/
theorem matKB (I : MatInst sha3 v P) {s : State} (h : (kG P v.callee.name).pre s)
    (hz : (flagW P s == 0) = false) {sL : State} (hJ : Hybrid.AfterJ P (readD P s) sL)
    (tj : Optimized.Tables sL) (tsJ : TStk sL) (syJ : sL.syms = (readD P s).syms)
    (tJ : TailAt P (readD P s) (readD P s).mem sL.mem)
    {s₃ s₄ s₅ s₆ s₇ : State} {t₃ t₄ t₅ t₆ t₇ : List Leak}
    (e₃ : Exec isa (Impl.MlKem.AArch64.seqs ((List.range (nJ P)).map (Impl.MlKem.AArch64.Kem16P.jPrf sha3 P))) sL t₃ s₃)
    (e₄ : Exec isa (Impl.MlKem.AArch64.Kem16P.jTopFrom v.callee P (nJ P)) s₃ t₄ s₄)
    (e₅ : Exec isa (.block Impl.MlKem.AArch64.Kem16.tailJ) s₄ t₅ s₅)
    (e₆ : Exec isa (Impl.MlKem.AArch64.Kem16P.encryptRestCall (FixedHash.prfW v.callee) P (Impl.MlKem.AArch64.Kem16P.placed P (Impl.MlKem.AArch64.Hybrid.hashPairs (Impl.MlKem.AArch64.Kem16.jSrc P))) .x25 (384 * P.k) .x27
      (Impl.MlKem.AArch64.KEM.CB P) .key) s₅ t₆ s₆)
    (e₇ : Exec isa P.deCmp s₆ t₇ s₇) : KB P (deL P) (readD P s) s₇ :=
  (Paired.exec_post (Paired.exec_post (Paired.exec_post (Paired.exec_post (Paired.exec_post
    (matRest_ok I h hz hJ tj tsJ syJ tJ) e₃) e₄) e₅) e₆) e₇).1

/-- **The body is constant time**: the start by the taint analysis from the
arguments' registers and the load of the flag from `dk`, which both runs find
the same (the bytes after the key are public); then the branch the flag
chooses: `decapsRestP_ct`, or the calls of `jPrfBody` by `jPrfs_relCT` and the
rest by the taint analysis from the registers that keep the arguments. -/
theorem decapsM_ct (I : MatInst sha3 v P) (hf : flagOff P % 8 = 0 ∧ flagOff P < 32768) :
    ConstantTime isa (kG P v.callee.name).pre (kG P v.callee.name).pub
      (Impl.MlKem.AArch64.Kem16P.decapsM sha3 (fixedHash v.callee) (FixedHash.prfW v.callee) v.callee P) := by
  intro s u tr ur t w hs hu ⟨⟨hpub, called⟩, htail⟩ et eu
  obtain ⟨t₁, x₁, f₁, -⟩ := decapsM_runR I hf hs
  obtain ⟨t₂, x₂, f₂, -⟩ := decapsM_runR I hf hu
  rw [(Exec.det et (exec_widen (covers_narrowD hs.1.1).2 f₁)).1,
    (Exec.det eu (exec_widen (covers_narrowD hu.1.1).2 f₂)).1]
  obtain ⟨hpS, hkS, tbS, -, dS⟩ := readyM I hs
  obtain ⟨hpU, hkU, tbU, -, dU⟩ := readyM I hu
  have rs : ∀ r ∈ [Reg.x0,.x1,.x2,.x3], (readD P s).gpr r = (readD P u).gpr r := by
    intro r hr
    rcases mem4 hr with rfl | rfl | rfl | rfl
    · exact hpub.1.1
    · exact hpub.1.2.1
    · exact hpub.1.2.2.1
    · exact hpub.1.2.2.2.1
  have sp : (readD P s).sp = (readD P u).sp := hpub.1.2.2.2.2.1
  have sym := entryS_symbols hpub
  have rho : rhoD P (readD P s) = rhoD P (readD P u) := map_toNat_inj hpub.1.2.2.2.2.2
  have ptr : ∀ i < 4, kA (readD P s) ((deL P).slot i) = kA (readD P u) ((deL P).slot i) := by
    intro i hi
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      exact rs _ (by simp [deL, argReg])
  have regs : ∀ {a b : State}, KB P (deL P) (readD P s) a → KB P (deL P) (readD P u) b →
      ∀ r ∈ [Reg.x25,.x26,.x27], a.gpr r = b.gpr r := by
    intro a b ha hb r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [ha.x25, hb.x25, ptr 0 (by decide)]
    · rw [ha.x26, hb.x26, ptr 1 (by decide)]
    · rw [ha.x27, hb.x27, ptr 3 (by decide)]
  -- `m'`, `G` and `z ‖ c`, then the flag
  obtain ⟨sQ, ta, tb, rfl, ea, eb⟩ := Paired.seq_parts f₁
  obtain ⟨uQ, ua, ub, rfl, fa, fb⟩ := Paired.seq_parts f₂
  obtain ⟨sL, tc, td, rfl, ec, ed⟩ := Paired.seq_parts eb
  obtain ⟨uL, uc, ud, rfl, fc, fd⟩ := Paired.seq_parts fb
  obtain ⟨sJ, tc₁, tc₂, rfl, ec₁, ec₂⟩ := Paired.seq_parts (Exec.block_append.mp ec)
  obtain ⟨uJ, uc₁, uc₂, rfl, fc₁, fc₂⟩ := Paired.seq_parts (Exec.block_append.mp fc)
  have aeq := symbol_taintI [.x0,.x1,.x2,.x3] (Q := (· = v.callee.name)) sp rs sym.2 (fun n hn => hn ▸ called)
    I.startIcalls I.startTaint (Exec.seq ea ec₁) (Exec.seq fa fc₁)
  obtain ⟨JS, -⟩ := Paired.exec_post (prefixM_ok (fixedHash v.callee) v I.hG hpS I.calls I.h8 tbS I.depthA dS)
    (Exec.seq ea ec₁)
  obtain ⟨JU, -⟩ := Paired.exec_post (prefixM_ok (fixedHash v.callee) v I.hG hpU I.calls I.h8 tbU I.depthA dU)
    (Exec.seq fa fc₁)
  have beq : tc₂ = uc₂ := by
    rw [ldr_trace hf I.len JS.kb ec₂, ldr_trace hf I.len JU.kb fc₂, hpub.1.1]
  obtain ⟨hJS, tjS, tsS, syS, tlS, x9S⟩ := Paired.exec_post (prefixF_ok I hf hs) (Exec.seq ea ec)
  obtain ⟨hJU, tjU, tsU, syU, tlU, x9U⟩ := Paired.exec_post (prefixF_ok I hf hu) (Exec.seq fa fc)
  have feq : flagW P s = flagW P u := flagW_eq hpub.1.1 htail
  have e3 : ∀ a b c d : List Leak, a ++ ((b ++ c) ++ d) = (a ++ b) ++ (c ++ d) := by
    intros; simp only [List.append_assoc]
  rw [e3, e3, aeq, beq]
  refine congrArg _ (congrArg _ ?_)
  -- the branch the flag chooses
  have ed := Exec.iteCold_iff.mp ed
  have fd := Exec.iteCold_iff.mp fd
  cases hz : (flagW P s == 0)
  · cases ed with
    | iteT hc _ => rw [eval_zero9, x9S, hz] at hc; cases hc
    | iteF _ ed =>
    cases fd with
    | iteT hc _ => rw [eval_zero9, x9U, ← feq, hz] at hc; cases hc
    | iteF _ fd =>
    refine congrArg _ ?_
    have DS := dS.of hJS.a.kb.vcs syS
    have DU := dU.of hJU.a.kb.vcs syU
    have JS' : JT P (readD P s) 0 sL := ⟨hJS.a.kb, hJS.a.x24, hJS.a.rho, hJS.a.kp, hJS.a.r, hJS.a.m, hJS.msg,
      by rw [Hybrid.hstate_zero]; exact hJS.zero⟩
    have JU' : JT P (readD P u) 0 uL := ⟨hJU.a.kb, hJU.a.x24, hJU.a.rho, hJU.a.kp, hJU.a.r, hJU.a.m, hJU.msg,
      by rw [Hybrid.hstate_zero]; exact hJU.zero⟩
    have hzU : (flagW P u == 0) = false := by rw [← feq]; exact hz
    obtain ⟨sC, te, tf, rfl, ee, ef⟩ := Paired.seq_parts ed
    obtain ⟨uC, ue, uf, rfl, fe, ff⟩ := Paired.seq_parts fd
    obtain ⟨sD, tD, tg, rfl, eD, eg⟩ := Paired.seq_parts ef
    obtain ⟨uD, uD', ug, rfl, fD, fg⟩ := Paired.seq_parts ff
    obtain ⟨sE, tE, tF, rfl, eE, eF⟩ := Paired.seq_parts eg
    obtain ⟨uE, uE', uF, rfl, fE, fF⟩ := Paired.seq_parts fg
    obtain ⟨sR, tR, th, rfl, eR, eh⟩ := Paired.seq_parts eF
    obtain ⟨uR, uR', uh, rfl, fR, fh⟩ := Paired.seq_parts fF
    obtain ⟨sK, tK, tL, rfl, eK, eL⟩ := Paired.seq_parts eh
    obtain ⟨uK, uK', uL₂, rfl, fK, fL⟩ := Paired.seq_parts fh
    have kK := matKB I hs hz hJS tjS tsS syS tlS ee eD eE eR eK
    have kK' := matKB I hu hzU hJU tjU tsU syU tlU fe fD fE fR fK
    obtain ⟨JC, -, -⟩ := Paired.exec_post (jPrfs_ok (sha3 := sha3) v hpS hkS I.jn I.hjp JS' DS) ee
    obtain ⟨JD, -, -⟩ := Paired.exec_post (jPrfs_ok (sha3 := sha3) v hpU hkU I.jn I.hjp JU' DU) fe
    rw [List.range_eq_range'] at ee fe
    have eeq := (jPrfs_relCT (sha3 := sha3) v hpS hkS hpU hkU (ptr 3 (by decide)) sp I.hjp I.jArgs
      I.jn (Nat.le_of_eq (Nat.zero_add _)) JS' (fun _ h => absurd h (Nat.not_lt_zero _)) DS JU'
      (fun _ h => absurd h (Nat.not_lt_zero _)) DU _ _ _ _ _ _ ⟨rfl, rfl⟩ ee fe).1
    have ceq := symbol_taintI [.x25,.x26,.x27] (Q := (· = v.callee.name))
      (by rw [JC.kb.sp, JD.kb.sp]; exact sp) (regs JC.kb JD.kb)
      (fun name hn => by rw [Exec.syms ee, Exec.syms fe, syS, syU]; exact sym.2 name hn)
      (fun n hn => by subst hn; rw [Exec.syms ee, Exec.syms fe, syS, syU]; exact called)
      I.restIcalls I.restTaint (Exec.seq eD (Exec.seq eE (Exec.seq eR eK))) (Exec.seq fD (Exec.seq fE (Exec.seq fR fK)))
    have ysK : sK.syms = (readD P s).syms := by
      rw [Exec.syms eK, Exec.syms eR, Exec.syms eE, Exec.syms eD, Exec.syms ee, syS]
    have yuK : uK.syms = (readD P u).syms := by
      rw [Exec.syms fK, Exec.syms fR, Exec.syms fE, Exec.syms fD, Exec.syms fe, syU]
    have deq := ld_taint [.x25,.x26,.x27] (r := .x14) (b := .x27) (off := Impl.MlKem.AArch64.KEM.A2 P) (by decide)
      (by rw [kK.sp, kK'.sp]; exact sp) (regs kK kK')
      (fun name hn => by rw [ysK, yuK]; exact sym.2 name hn)
      (by rw [kK.a2, kK'.a2]; exact ptr 2 (by decide)) I.selTaint eL fL
    have e4 : ∀ a b c d e : List Leak, a ++ (b ++ (c ++ (d ++ e))) = (a ++ (b ++ (c ++ d))) ++ e := by
      intros; simp only [List.append_assoc]
    rw [eeq, e4 tD, e4 uD', ceq, deq]
  · cases ed with
    | iteF hc _ => rw [eval_zero9, x9S, hz] at hc; cases hc
    | iteT _ ed =>
    cases fd with
    | iteF hc _ => rw [eval_zero9, x9U, ← feq, hz] at hc; cases hc
    | iteT _ fd =>
    refine congrArg _ ?_
    exact decapsRestP_ct (sha3 := sha3) (FixedHash.prfW v.callee) I.calls I.srcOk I.hashOk I.habs I.restPIcalls
      tailJ_taint I.restPTaint I.selTaint (prfW_valid v) I.room I.hpl I.hfin I.depthM hpS hpU hkS hkU dS dU sp ptr
      rho sym called
      (by obtain ⟨a1, a2, a3, a4, a5⟩ := jPost_of hpS hJS tjS tsS; exact ⟨a1, a2, a3, a4, a5, tjS, tsS, syS⟩)
      (by obtain ⟨a1, a2, a3, a4, a5⟩ := jPost_of hpU hJU tjU tsU; exact ⟨a1, a2, a3, a4, a5, tjU, tsU, syU⟩)
      ed fd

/-- **The body of `decaps_matrix`** (`Kem16P.decapsM`): the start both ways
share, then the rest of `decaps` where the flag after `Â` is zero, and of the
decapsulation that reads `Â` where it is not; under a contract `B`
whose states are the entry's, with `MatrixGiven`, and whose public parts
include the bytes after the key. -/
theorem decapsM_verified (I : MatInst sha3 v P) (hf : flagOff P % 8 = 0 ∧ flagOff P < 32768)
    {B : Contract isa}
    (body_pre : ∀ {s}, B.pre s →
      (entryContractS (decapsAArch64M P (Spec.MlKem.MatrixGiven P.params))).pre s ∧
        Proof.Sha3.AArch64.D8 v.callee.name s)
    (body_post : ∀ {s t}, B.pre s → (decapsAArch64 P).post s t → B.post s t)
    (body_pub : ∀ {s t}, B.pub s t → (entryContractS (decapsAArch64 P)).pub s t ∧
      s.syms v.callee.name = t.syms v.callee.name ∧ s.gpr .x0 = t.gpr .x0 ∧ tailOf P s = tailOf P t)
    (hsat : ∃ s, B.pre s) :
    Verified AArch64.target
      (Impl.MlKem.AArch64.Kem16P.decapsM sha3 (fixedHash v.callee) (FixedHash.prfW v.callee) v.callee P) B := by
  refine Verified.of_correct (T := AArch64.target) (k := kG P v.callee.name) (fun _ h => decapsM_run I hf h)
    (decapsM_ct I hf) ⟨fun _ hs => body_pre hs, fun _ _ hs q => body_post hs q, fun s t _ _ hq => ?_, hsat⟩
  obtain ⟨hp, hn, -, htl⟩ := body_pub hq
  exact ⟨⟨hp, hn⟩, htl⟩

end

/-! ## ML-KEM-768's body -/

section
variable {sha3 : Impl.Sha3.AArch64.PairKernel}
open VG.Proof.MlKem.AArch64.Hybrid (entryContractS)
open VG.Spec.Sha3 (bytesAt)

/-- The body's contract without the tables, with `Q` of `ρ` and the bytes after the key. -/
abbrev bodyB768 (Q : List Byte → List Byte → Prop) : Contract isa :=
  Proof.MlKem.Scrubbed.decapsMatrixBodyContract abi 128 Q

/-- The body's contract, over the permutation `nm` it calls by the address in `d8`. -/
abbrev bodyK768 (nm : String) : Contract isa :=
  Proof.Sha3.AArch64.Contract.d8 nm (Proof.MlKem.Scrubbed.decapsMatrixBodyContract (abi.withConsts constants) 128)

theorem baseM768_pre (Q : List Byte → List Byte → Prop) :
    ∀ s, (bodyB768 Q).pre s → (decapsAArch64M lay768 Q).pre s := by
  intro s h
  sig_pre [bodyB768, Proof.MlKem.Scrubbed.decapsMatrixBodyContract, Spec.MlKem.decapsMatrixSig,
    Spec.MlKem.decapsMatrixSigOf, decapsAArch64M, lay768, KemLay.params, Spec.MlKem.mlKem768, KemLay.dkLen,
    KemLay.ctLen, KemLay.k, mLenD, AArch64.abi, AArch64.argRegs, Spec.MlKem.Params.dkMatrixLen,
    Spec.MlKem.Params.dkLen, Spec.MlKem.Params.matrixLen] at h
  obtain ⟨sp, rd, wr, d02, d03, d12, d13, d23, k0, k1, k2, k3, -, -, -, -, hq⟩ := h
  exact ⟨rd, wr, d02, d03, d12, d13, d23, sp, k0, k1, k2, k3, hq⟩

theorem baseM768_post (Q : List Byte → List Byte → Prop) :
    ∀ s s', (bodyB768 Q).pre s → (decapsAArch64 lay768).post s s' → (bodyB768 Q).post s s' := by
  sig_implies_post [bodyB768, Proof.MlKem.Scrubbed.decapsMatrixBodyContract, Proof.MlKem.Scrubbed.decapsPost,
    Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf, decapsAArch64, lay768, KemLay.params,
    Spec.MlKem.mlKem768, KemLay.dkLen, KemLay.ctLen, AArch64.abi, AArch64.argRegs]

theorem baseM768_pub (Q : List Byte → List Byte → Prop) {s₁ s₂ : State} (h : (bodyB768 Q).pub s₁ s₂) :
    (decapsAArch64 lay768).pub s₁ s₂ ∧ tailOf lay768 s₁ = tailOf lay768 s₂ := by
  sig_pub [bodyB768, Proof.MlKem.Scrubbed.decapsMatrixBodyContract, Spec.MlKem.decapsMatrixSig,
    Spec.MlKem.decapsMatrixSigOf, AArch64.abi, AArch64.argRegs] at h
  obtain ⟨hsp, hb, h0, h1, h2, h3⟩ := h
  obtain ⟨h₁, h₂⟩ := List.append_inj' hb
    (by simp only [Spec.MlKem.leakRho, List.length_map, Proof.MlKem.Scrubbed.bytesAt_length])
  exact ⟨⟨h0, h1, h2, h3, hsp, h₁⟩, VG.Proof.MlKem.map_toNat_inj h₂⟩

theorem body768_pre {nm : String} {s : State} (h : (bodyK768 nm).pre s) :
    (entryContractS (decapsAArch64M lay768 (Spec.MlKem.MatrixGiven lay768.params))).pre s ∧
      Proof.Sha3.AArch64.D8 nm s := by
  obtain ⟨h, d⟩ := h
  unfold Proof.MlKem.Scrubbed.decapsMatrixBodyContract constants at h
  have hp := pre_consts.mp h
  exact ⟨⟨baseM768_pre _ _ hp.1, hp.2⟩, d⟩

theorem body768_post {nm : String} {s t : State} (h : (bodyK768 nm).pre s)
    (hp : (decapsAArch64 lay768).post s t) : (bodyK768 nm).post s t := by
  obtain ⟨h, -⟩ := h
  unfold Proof.MlKem.Scrubbed.decapsMatrixBodyContract constants at h
  unfold bodyK768 Proof.Sha3.AArch64.Contract.d8 Proof.MlKem.Scrubbed.decapsMatrixBodyContract constants
  exact baseM768_post _ (stripConsts _ s) t (pre_consts.mp h).1 hp

theorem body768_pub {nm : String} {s t : State} (hp : (bodyK768 nm).pub s t) :
    (entryContractS (decapsAArch64 lay768)).pub s t ∧ s.syms nm = t.syms nm ∧ s.gpr .x0 = t.gpr .x0 ∧
      tailOf lay768 s = tailOf lay768 t := by
  obtain ⟨hp, hn⟩ := hp
  unfold Proof.MlKem.Scrubbed.decapsMatrixBodyContract constants at hp
  have hpp := pub_consts.mp hp
  obtain ⟨a, b⟩ := baseM768_pub _ hpp.1
  exact ⟨⟨a, hpp.2⟩, hn, a.1, b⟩

/-- **`vg_mlkem768_decaps_matrix`'s body** (`Kem16P.decapsM`). -/
theorem decapsM768_verified (v : Proof.Sha3.AArch64.Permutation) (hsat : ∃ s, (bodyK768 v.callee.name).pre s) :
    Verified AArch64.target
      (Impl.MlKem.AArch64.Kem16P.decapsM sha3 (fixedHash v.callee) (FixedHash.prfW v.callee) v.callee lay768)
      (bodyK768 v.callee.name) :=
  decapsM_verified (matInst768 (sha3 := sha3) v) (by decide) body768_pre body768_post body768_pub hsat

end

/-! ## ML-KEM-1024's body -/

section
variable {sha3 : Impl.Sha3.AArch64.PairKernel}
open VG.Proof.MlKem.AArch64.Hybrid (entryContractS)
open VG.Spec.Sha3 (bytesAt)

/-- The body's contract without the tables, with `Q` of `ρ` and the bytes after the key. -/
abbrev bodyB1024 (Q : List Byte → List Byte → Prop) : Contract isa :=
  Proof.MlKem.Scrubbed.decapsMatrix1024BodyContract abi 128 Q

/-- The body's contract, over the permutation `nm` it calls by the address in `d8`. -/
abbrev bodyK1024 (nm : String) : Contract isa :=
  Proof.Sha3.AArch64.Contract.d8 nm (Proof.MlKem.Scrubbed.decapsMatrix1024BodyContract (abi.withConsts constants) 128)

theorem baseM1024_pre (Q : List Byte → List Byte → Prop) :
    ∀ s, (bodyB1024 Q).pre s → (decapsAArch64M Impl.MlKem1024.AArch64.lay1024 Q).pre s := by
  intro s h
  sig_pre [bodyB1024, Proof.MlKem.Scrubbed.decapsMatrix1024BodyContract, Spec.MlKem1024.decapsMatrixSig,
    Spec.MlKem.decapsMatrixSigOf, decapsAArch64M, Impl.MlKem1024.AArch64.lay1024, KemLay.params,
    Spec.MlKem.mlKem1024, KemLay.dkLen, KemLay.ctLen, KemLay.k, mLenD, AArch64.abi, AArch64.argRegs,
    Spec.MlKem.Params.dkMatrixLen, Spec.MlKem.Params.dkLen, Spec.MlKem.Params.matrixLen] at h
  obtain ⟨sp, rd, wr, d02, d03, d12, d13, d23, k0, k1, k2, k3, -, -, -, -, hq⟩ := h
  exact ⟨rd, wr, d02, d03, d12, d13, d23, sp, k0, k1, k2, k3, hq⟩

theorem baseM1024_post (Q : List Byte → List Byte → Prop) :
    ∀ s s', (bodyB1024 Q).pre s → (decapsAArch64 Impl.MlKem1024.AArch64.lay1024).post s s' →
      (bodyB1024 Q).post s s' := by
  sig_implies_post [bodyB1024, Proof.MlKem.Scrubbed.decapsMatrix1024BodyContract,
    Proof.MlKem.Scrubbed.decaps1024Post, Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf,
    decapsAArch64, Impl.MlKem1024.AArch64.lay1024, KemLay.params, Spec.MlKem.mlKem1024, KemLay.dkLen,
    KemLay.ctLen, AArch64.abi, AArch64.argRegs]

theorem baseM1024_pub (Q : List Byte → List Byte → Prop) {s₁ s₂ : State} (h : (bodyB1024 Q).pub s₁ s₂) :
    (decapsAArch64 Impl.MlKem1024.AArch64.lay1024).pub s₁ s₂ ∧
      tailOf Impl.MlKem1024.AArch64.lay1024 s₁ = tailOf Impl.MlKem1024.AArch64.lay1024 s₂ := by
  sig_pub [bodyB1024, Proof.MlKem.Scrubbed.decapsMatrix1024BodyContract, Spec.MlKem1024.decapsMatrixSig,
    Spec.MlKem.decapsMatrixSigOf, AArch64.abi, AArch64.argRegs] at h
  obtain ⟨hsp, hb, h0, h1, h2, h3⟩ := h
  obtain ⟨h₁, h₂⟩ := List.append_inj' hb
    (by simp only [Spec.MlKem.leakRho, List.length_map, Proof.MlKem.Scrubbed.bytesAt_length])
  exact ⟨⟨h0, h1, h2, h3, hsp, h₁⟩, VG.Proof.MlKem.map_toNat_inj h₂⟩

theorem body1024_pre {nm : String} {s : State} (h : (bodyK1024 nm).pre s) :
    (entryContractS (decapsAArch64M Impl.MlKem1024.AArch64.lay1024
      (Spec.MlKem.MatrixGiven Impl.MlKem1024.AArch64.lay1024.params))).pre s ∧ Proof.Sha3.AArch64.D8 nm s := by
  obtain ⟨h, d⟩ := h
  unfold Proof.MlKem.Scrubbed.decapsMatrix1024BodyContract constants at h
  have hp := pre_consts.mp h
  exact ⟨⟨baseM1024_pre _ _ hp.1, hp.2⟩, d⟩

theorem body1024_post {nm : String} {s t : State} (h : (bodyK1024 nm).pre s)
    (hp : (decapsAArch64 Impl.MlKem1024.AArch64.lay1024).post s t) : (bodyK1024 nm).post s t := by
  obtain ⟨h, -⟩ := h
  unfold Proof.MlKem.Scrubbed.decapsMatrix1024BodyContract constants at h
  unfold bodyK1024 Proof.Sha3.AArch64.Contract.d8 Proof.MlKem.Scrubbed.decapsMatrix1024BodyContract constants
  exact baseM1024_post _ (stripConsts _ s) t (pre_consts.mp h).1 hp

theorem body1024_pub {nm : String} {s t : State} (hp : (bodyK1024 nm).pub s t) :
    (entryContractS (decapsAArch64 Impl.MlKem1024.AArch64.lay1024)).pub s t ∧ s.syms nm = t.syms nm ∧
      s.gpr .x0 = t.gpr .x0 ∧ tailOf Impl.MlKem1024.AArch64.lay1024 s = tailOf Impl.MlKem1024.AArch64.lay1024 t := by
  obtain ⟨hp, hn⟩ := hp
  unfold Proof.MlKem.Scrubbed.decapsMatrix1024BodyContract constants at hp
  have hpp := pub_consts.mp hp
  obtain ⟨a, b⟩ := baseM1024_pub _ hpp.1
  exact ⟨⟨a, hpp.2⟩, hn, a.1, b⟩

/-- **`vg_mlkem1024_decaps_matrix`'s body** (`Kem16P.decapsM`). -/
theorem decapsM1024_verified (v : Proof.Sha3.AArch64.Permutation) (hsat : ∃ s, (bodyK1024 v.callee.name).pre s) :
    Verified AArch64.target
      (Impl.MlKem.AArch64.Kem16P.decapsM sha3 (fixedHash v.callee) (FixedHash.prfW v.callee) v.callee
        Impl.MlKem1024.AArch64.lay1024)
      (bodyK1024 v.callee.name) :=
  decapsM_verified (matInst1024 (sha3 := sha3) v) (by decide) body1024_pre body1024_post body1024_pub hsat

end

end VG.Proof.MlKem.AArch64.Kem16P

end
