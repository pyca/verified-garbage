module

public import VerifiedGarbage.Proof.MlKem.X86_64.DecapsLanes
public import VerifiedGarbage.Proof.MlKem.MatrixWiden
public import VerifiedGarbage.Proof.MlKem.X86_64.Sample4Impl
public import VerifiedGarbage.Impl.MlKem.X86_64.Matrix
public import VerifiedGarbage.Proof.Framework.X86_64.FlagBranch
import VerifiedGarbage.Proof.MlKem.X86_64.Top768
public import VerifiedGarbage.Proof.MlKem1024.X86_64.Top
public import VerifiedGarbage.Proof.MlKem.X86_64.Narrow
public import VerifiedGarbage.Impl.MlKem1024.X86_64.Kem
import VerifiedGarbage.Proof.MlKem.X86_64.Instances
import VerifiedGarbage.Proof.Framework.X86_64.CalleeSide
import VerifiedGarbage.Proof.MlKem.Bits
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.WidenArg
meta import VerifiedGarbage.Proof.MlKem1024.X86_64.Top
meta import VerifiedGarbage.Impl.MlKem1024.X86_64.Kem
meta import VerifiedGarbage.Proof.MlKem.X86_64.Narrow

/-!
# ML-KEM on x86-64: decapsulation with the matrix kept after the key

`decapsMWith K c d` (`Impl/MlKem/X86_64/Matrix.lean`) reads the flag after
the matrix in `dk` (`testWord`) and, where it is set, decapsulates with the
`Â` it finds there (`kemDecapsMatSel`, `DecapsLanes.lean`), and otherwise as
`decaps`, `d`. `MatrixGiven` says that the flag is 0 or that `Â` is there
with the flag 1 (`MatrixOf`): so where the word is at least 1, `Â` is there.
The flag is part of what the contract leaks, so two runs with the same
public data take the same branch. That holds for any parameter set
(`onWord_verifiedG`), from what each body's contract says of the flag
(`FlagC`).

The code that reads `Â` is proven against `decapsKM` (`DcMat16.lean`) for
the parameter set with the `512 k² + 8` bytes of the matrix and the flag
after the key (`kem768m`, `kem1024m`), which the code does not depend on.
No state is shown to hold a matrix sampled from its `ρ`, which would mean
running `SampleNTT` in the kernel: the branch takes that code's correctness
and constant time alone (`entryBranchC`), its contract's precondition
following from the function's where the flag is set.
-/

-- separate module: only the decapsulation with the matrix kept imports it

@[expose] public section

namespace VG.Proof.MlKem.X86_64.DecapsMat

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.X86_64.RegUpd
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)

/-! ## Correctness and constant time, without a state of the precondition -/

/-- Correctness and constant time of `c` against `k`, from `Verified` where
`k`'s precondition holds of some state: where it holds of none, both are
vacuous. -/
theorem pair_of {c : Prog isa} {k : Contract isa} (h : (∃ s, k.pre s) → Verified target c k) :
    (∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ target.abiPreserved s s' ∧ k.post s s') ∧
      ConstantTime isa k.pre k.pub c := by
  by_cases hs : ∃ s, k.pre s
  · exact ⟨(h hs).1, (h hs).2.1⟩
  · exact ⟨fun s p => absurd ⟨s, p⟩ hs, fun _ _ _ _ _ _ p => absurd ⟨_, p⟩ hs⟩

theorem decapsKM_pre {L : Kem} {n : Nat} (hn : n ≤ L.scr) {s : State} (hs : (decapsKM L).pre s) :
    (decapsKM (narrowL L n)).pre (s.withRegions s.rd [⟨s.gpr .rdx, 32⟩, ⟨s.gpr .rcx, n⟩]) :=
  ⟨decapsK_pre hn hs.1, hs.2⟩

/-- `decapsKM` of the first `n` bytes of `scratch`, widened to all of it. -/
theorem decapsKM_widen {L : Kem} {n : Nat} (hn : n ≤ L.scr) {c : Prog isa}
    (h : Verified target c (decapsKM (narrowL L n))) (hsat : ∃ s, (decapsKM L).pre s) :
    Verified target c (decapsKM L) :=
  X86_64.Verified.widen h (fun s => [⟨s.gpr .rdx, 32⟩, ⟨s.gpr .rcx, n⟩])
    (fun _ hs => decapsKM_pre hn hs) (fun _ hs => by rw [hs.1.2.1]; exact prefix2 hn)
    (fun _ _ _ h => h) (fun _ _ _ _ h => h) hsat

/-! ## The flag, for any parameter set -/

/-- The flag word at `rdi + F`. -/
abbrev flagW (F : Nat) (s : State) : Nat := (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 F) 64).toNat

/-- The `l` bytes after the key of `n` bytes at `rdi`. -/
abbrev tailOf (n l : Nat) (s : State) : List Byte := bytesAt s.mem (s.gpr .rdi + BitVec.ofNat 64 n) l

theorem testWord_run (F : Nat) (s : State) (hin : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 F) 8) :
    ∃ u, execBlock isa (testWord F 1) s = some (u, [.addr (s.gpr .rdi + BitVec.ofNat 64 F)]) ∧ Same s u ∧
      eval .ae u = some (decide (1 ≤ flagW F s)) := by
  have ea : s.ea { base := .rdi, disp := ((F : Nat) : Int) } = s.gpr .rdi + BitVec.ofNat 64 F := by
    simp only [State.ea, BitVec.ofInt_natCast]
  refine ⟨?u, ?h1, ⟨?h2, ?h3, ?h4, ?h5, ?h6⟩, ?h7⟩
  case h1 =>
    simp only [execBlock, testWord, reduceExec, readSrc, ea, addrs, srcAddrs, State.load64, hin, ↓reduceIte]
    rfl
  case h3 => rfl
  case h4 => rfl
  case h5 => rfl
  case h6 => rfl
  case h2 =>
    intro r hr
    simp only [gpr_arithFlags, gpr_setReg, hr, ↓reduceIte]
  case h7 =>
    simp only [eval, cf_arithFlags, gpr_setReg, ↓reduceIte, Option.map_some]
    have e : ((BitVec.ofNat 32 1).signExtend 64).toNat = 1 := rfl
    simp only [e, Option.some.injEq]
    simp only [← decide_not, Nat.not_lt]

/-- Byte `m + i` of the bytes after the key is byte `i` of the word at `rdi + F`, `F = n + m`. -/
theorem tail_byte {n m l F : Nat} (hF : F = n + m) (s : State) {i : Nat} (hi : m + i < l) :
    (tailOf n l s)[m + i]? = some (s.mem (s.gpr .rdi + BitVec.ofNat 64 F + BitVec.ofNat 64 i)) := by
  rw [tailOf, bytesAt, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, hF, Nat.add_assoc]

theorem zeroW (a : Addr) : Mem.readW (fun _ => 0) a 64 = 0 := by
  rw [Mem.readW, read_zero]
  have z (w : Nat) : (0 : BitVec w).toNat = 0 := BitVec.toNat_zero
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, z, Nat.zero_mod])

/-- Where the flag after the matrix is zero, the flag word is. -/
theorem flagW_zero {P : Params} {n l F : Nat} (hF : F = n + P.matrixLen) (hl : l = P.matrixLen + 8) {s : State}
    (h : MatrixFlagZero P (tailOf n l s)) : flagW F s = 0 := by
  have e : s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 F) 64 = Mem.readW (fun _ => 0) (s.gpr .rdi + BitVec.ofNat 64 F) 64 :=
    Mem.readW_congr fun i hi => by
      have hb := tail_byte (m := P.matrixLen) (l := l) hF s (i := i) (by omega_using [hi, hl])
      have hz : (tailOf n l s)[P.matrixLen + i]? = some 0 := by
        rw [← List.getElem?_drop]
        simp only [MatrixFlagZero] at h
        rw [h, List.getElem?_replicate, ite_eq_left (by omega_using [hi])]
      rw [hb] at hz
      exact Option.some.inj hz
  rw [flagW, e, zeroW]
  rfl

/-- States with the same bytes after the key, at the same `rdi`, have the same flag word. -/
theorem flagW_eq {n m l F : Nat} (hF : F = n + m) (hl : m + 8 ≤ l) {s s' : State} (hr : s.gpr .rdi = s'.gpr .rdi)
    (h : tailOf n l s = tailOf n l s') : flagW F s = flagW F s' := by
  rw [flagW, flagW, ← hr, Mem.readW_congr fun i hi => ?_]
  have h₁ := tail_byte (m := m) (l := l) hF s (i := i) (by omega_using [hi, hl])
  have h₂ := tail_byte (m := m) (l := l) hF s' (i := i) (by omega_using [hi, hl])
  rw [h, h₂, ← hr] at h₁
  exact (Option.some.inj h₁).symm

/-- What the branch on the flag needs of the contracts `kc P` of a body
(`P` of `ρ` and of the bytes after the key, of `l` bytes after the `n` of
the key), the flag being the word at `rdi + F`: they read the states as
their signature does (`pre_same`, …), only their preconditions depend on
`P`, which they state of the bytes after the key, and two runs with the
same public data have those bytes. -/
structure FlagC (P : Params) (n F l : Nat) (rho : State → List Byte)
    (kc : (List Byte → List Byte → Prop) → Contract isa) : Prop where
  hF : F = n + P.matrixLen
  hl : l = P.matrixLen + 8
  pre_same : ∀ Q {s u : State}, Same s u → ((kc Q).pre u ↔ (kc Q).pre s)
  post_same : ∀ Q {s u s' : State}, Same s u → ((kc Q).post u s' ↔ (kc Q).post s s')
  pub_same : ∀ Q {s u s' u' : State}, Same s u → Same s' u' → ((kc Q).pub u u' ↔ (kc Q).pub s s')
  post_eq : ∀ Q R {s s' : State}, (kc Q).post s s' → (kc R).post s s'
  pub_eq : ∀ Q R {s s' : State}, (kc Q).pub s s' → (kc R).pub s s'
  mono : ∀ {Q R : List Byte → List Byte → Prop} {s : State}, (kc Q).pre s →
    (Q (rho s) (tailOf n l s) → R (rho s) (tailOf n l s)) → (kc R).pre s
  flag : ∀ {Q : List Byte → List Byte → Prop} {s : State}, (kc Q).pre s →
    InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 F) 8 ∧ Q (rho s) (tailOf n l s)
  pub : ∀ {Q : List Byte → List Byte → Prop} {s s' : State}, (kc Q).pub s s' →
    s.gpr .rdi = s'.gpr .rdi ∧ tailOf n l s = tailOf n l s'

/-- The body with 16-bit polynomials: `Â` read from `dk` where the flag is
set (`cm`), sampled where it is not (`cd`). -/
theorem onWord_verifiedG {P : Params} {n F l : Nat} {rho : State → List Byte}
    {kc : (List Byte → List Byte → Prop) → Contract isa} (C : FlagC P n F l rho kc) {cm cd : Prog isa}
    (hm : (∀ s, (kc (MatrixOf P)).pre s → ∃ t s', Exec isa cm s t s' ∧ target.abiPreserved s s' ∧
        (kc (MatrixOf P)).post s s') ∧ ConstantTime isa (kc (MatrixOf P)).pre (kc (MatrixOf P)).pub cm)
    (hd : Verified target cd (kc (MatrixGiven P))) :
    Verified target (onWord F 1 cm cd) (kc (MatrixGiven P)) := by
  have run (s : State) (hs : (kc (MatrixGiven P)).pre s) := testWord_run F s (C.flag hs).1
  refine Verified.entryBranchC (k₁ := kc (MatrixOf P)) (k₂ := kc (MatrixGiven P))
    (p := fun s => decide (1 ≤ flagW F s)) (fun s => [.addr (s.gpr .rdi + BitVec.ofNat 64 F)]) hm ⟨hd.1, hd.2.1⟩
    (fun s hs => ?_) ?_ hd.2.2
  · obtain ⟨u, e, hS, ev⟩ := run s hs
    refine ⟨u, e, ev, fun hp => ⟨(C.pre_same _ hS).mpr (C.mono hs fun hg => ?_),
        fun s' a q => ⟨hS.abi a, C.post_eq _ _ ((C.post_same _ hS).mp q)⟩⟩,
      fun _ => ⟨(C.pre_same _ hS).mpr hs, fun s' a q => ⟨hS.abi a, (C.post_same _ hS).mp q⟩⟩⟩
    rcases hg with hz | hm
    · rw [flagW_zero C.hF C.hl hz] at hp
      exact absurd hp (by decide)
    · exact hm
  · intro s s' u u' hs hs' hq e e'
    obtain ⟨u₀, e₀, hS, -⟩ := run s hs
    obtain ⟨u₀', e₀', hS', -⟩ := run s' hs'
    rw [e₀] at e; rw [e₀'] at e'
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e')
    obtain ⟨hr, ht⟩ := C.pub hq
    exact ⟨by rw [hr], by rw [flagW_eq C.hF (by rw [C.hl]) hr ht],
      fun _ => (C.pub_same _ hS hS').mpr (C.pub_eq _ _ hq), fun _ => (C.pub_same _ hS hS').mpr hq⟩

/-! ## ML-KEM-768 -/

/-- ML-KEM-768's layout, with the 4616 bytes of `Â` and the flag after the
key that decapsulation may read. -/
def kem768m : Kem16 := { kem768w with L := { kem768w.L with dkX := 4616 } }

/-- The code does not depend on the bytes after the key. -/
theorem kemDecapsMat_m (c : Callee4) : kemDecapsMatSel kem768m c = kemDecapsMatSel kem768w c := rfl

theorem kpke768m {M : KMul} : KpkeOk kem768m.L M :=
  ⟨KpkeOk.k768.kg, KpkeOk.k768.enc, KpkeOk.k768.dec⟩

theorem kemWf768m : KemWf kem768m.L := by kem_wf

theorem dm768 : DcMat.DmWf kem768m := by kem_wf kemWf768m

theorem ln768 : Lanes.LnWf kem768m := by kem_wf

/-- `kem768m` with the K-PKE functions' working space that those with AVX-512 need. -/
abbrev kem768mz : Kem16 := { kem768m with L := kem768m.L.withZl 9216 }

theorem kpke768mz : KpkeOk kem768mz.L .avx512 :=
  ⟨(KpkeOk.k768z (z := 9216) (by decide)).kg, (KpkeOk.k768z (z := 9216) (by decide)).enc,
    (KpkeOk.k768z (z := 9216) (by decide)).dec⟩

theorem kemWf768mz : KemWf (narrowL kem768mz.L 21504) := by kem_wf

/-- With AVX-512, the code reading `Â` writes the first 21504 bytes of `scratch`. -/
theorem dm768z : DcMat.DmWf (narrowK kem768mz 21504) := by kem_wf kemWf768mz

theorem ln768z : Lanes.LnWf (narrowK kem768mz 21504) := by kem_wf

theorem kemDecapsMat_ctl768 (v : Sample4Impl) : ctlOk (kemDecapsMatSel kem768w v.callee) = true := by
  unfold kemDecapsMatSel; split <;> s4_ctl v <;> first | exact kpke768.dec.ctl | exact kpke768.enc.ctl

/-- With AVX-512, the code reading `Â`, against the contract of the first
21504 bytes of `scratch`. -/
theorem kemDecapsMat_narrow768 (v : Sample4Impl) (hM : v.callee.mul = .avx512)
    (hsat : ∃ s, (decapsKM kem768m.L).pre s) :
    Verified target (kemDecapsMatSel kem768w v.callee) (decapsKM (narrowL kem768m.L 21504)) :=
  have hK : KpkeOk (narrowK kem768mz 21504).L v.callee.mul := hM ▸ kpke768mz.narrow 21504
  Verified.of_correct (kemDecapsMatSel_correct (K := narrowK kem768mz 21504) v hK dm768z ln768z (kemDecapsMat_ctl768 v))
    (kemDecapsMatSel_ct (K := narrowK kem768mz 21504) v hK dm768z ln768z)
    (.refl (hsat.elim fun _ hs => ⟨_, decapsKM_pre (by decide) hs⟩))

/-- The body's contract, with `P` of `ρ` and the bytes after the key. -/
abbrev bodyK (P : List Byte → List Byte → Prop) : Contract isa :=
  Scrubbed.decapsMatrixBodyContract X86_64.abi 32 P

theorem matPre : ∀ s, (bodyK (MatrixOf mlKem768)).pre s → (decapsKM kem768m.L).pre s := by
  sig_implies_pre [Scrubbed.decapsMatrixBodyContract, Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf,
    decapsKM, decapsK, Decaps.dcDk, Decaps.dcTail, X86_64.abi, VG.X86_64.argRegs, kem768m, kem768w, kem768,
    Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, Params.dkMatrixLen,
    Params.matrixLen, mlKem768]

theorem matPost : ∀ s s', (bodyK (MatrixOf mlKem768)).pre s → (decapsKM kem768m.L).post s s' →
    (bodyK (MatrixOf mlKem768)).post s s' := by
  sig_implies_post [Scrubbed.decapsMatrixBodyContract, Scrubbed.decapsPost, Spec.MlKem.decapsMatrixSig,
    Spec.MlKem.decapsMatrixSigOf, decapsKM, decapsK, X86_64.abi, VG.X86_64.argRegs, kem768m, kem768w, kem768,
    Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, Params.dkMatrixLen,
    Params.matrixLen, mlKem768]

theorem matPub : ∀ s₁ s₂, (bodyK (MatrixOf mlKem768)).pre s₁ → (bodyK (MatrixOf mlKem768)).pre s₂ →
    (bodyK (MatrixOf mlKem768)).pub s₁ s₂ → (decapsKM kem768m.L).pub s₁ s₂ := by
  intro s₁ s₂ _ _ h
  sig_pub [Scrubbed.decapsMatrixBodyContract, Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf,
    X86_64.abi, VG.X86_64.argRegs] at h
  obtain ⟨hsp, hb, hdi, hsi, hdx, hcx⟩ := h
  obtain ⟨h₁, h₂⟩ := List.append_inj' hb (by simp only [leakRho, List.length_map, Scrubbed.bytesAt_length])
  exact ⟨hdi, hsi, hdx, hcx, hsp, map_toNat_inj h₁, map_toNat_inj h₂⟩

/-- The code that reads `Â` meets the body's contract for `Â` given, in
constant time: its precondition need not be shown to hold of any state. -/
theorem matC (v : Sample4Impl) :
    (∀ s, (bodyK (MatrixOf mlKem768)).pre s → ∃ t s', Exec isa (kemDecapsMatSel kem768w v.callee) s t s' ∧
      target.abiPreserved s s' ∧ (bodyK (MatrixOf mlKem768)).post s s') ∧
    ConstantTime isa (bodyK (MatrixOf mlKem768)).pre (bodyK (MatrixOf mlKem768)).pub
      (kemDecapsMatSel kem768w v.callee) := by
  rw [← kemDecapsMat_m]
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_⟩
  · obtain ⟨t, s', e, a, q⟩ := kemDecapsMatSel_correct v kpke768m dm768 ln768
      (by unfold kemDecapsMatSel; split <;> s4_ctl v <;> first | exact kpke768m.dec.ctl | exact kpke768m.enc.ctl) s (matPre s hs)
    exact ⟨t, s', e, a, matPost s s' hs q⟩
  · exact kemDecapsMatSel_ct v kpke768m dm768 ln768 s₁ s₂ t₁ t₂ s₁' s₂' (matPre _ h₁) (matPre _ h₂)
      (matPub _ _ h₁ h₂ hp) e₁ e₂

/-- `ρ` of the key at `rdi`. -/
abbrev rhoOf (s : State) : List Byte := dkRho mlKem768 (bytesAt s.mem (s.gpr .rdi) 2400)

theorem flag768 : FlagC mlKem768 2400 7008 4616 rhoOf bodyK where
  hF := rfl
  hl := rfl
  pre_same _ _ _ h := pre_same h
  post_same _ _ _ _ h := post_same h
  pub_same _ _ _ _ _ h h' := pub_same h h'
  post_eq _ _ _ _ h := h
  pub_eq _ _ _ _ h := h
  mono {_ _ _} h hq := by
    sig_pre [Scrubbed.decapsMatrixBodyContract, Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf,
      X86_64.abi, VG.X86_64.argRegs] at h ⊢
    iterate 20 (refine ⟨h.1, ?_⟩; replace h := h.2)
    exact hq h
  flag {_ s} h := by
    sig_pre [Scrubbed.decapsMatrixBodyContract, Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf,
      X86_64.abi, VG.X86_64.argRegs, Params.dkMatrixLen, Params.dkLen, Params.matrixLen, mlKem768] at h
    refine ⟨⟨_, List.mem_append_left _ (by rw [h.2.1]; exact List.mem_cons_self ..), ?_⟩, ?_⟩
    · simp only [Region.Contains]
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
      have h1 : (BitVec.ofNat 64 7008).toNat = 7008 := rfl
      omega
    · iterate 20 (replace h := h.2)
      exact h
  pub {_ _ _} h := by
    sig_pub [Scrubbed.decapsMatrixBodyContract, Spec.MlKem.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf,
      X86_64.abi, VG.X86_64.argRegs] at h
    obtain ⟨-, hb, hdi, -⟩ := h
    exact ⟨hdi, map_toNat_inj (List.append_inj' hb
      (by simp only [leakRho, List.length_map, Scrubbed.bytesAt_length])).2⟩

/-- `vg_mlkem768_decaps_matrix`'s body, for any implementation. -/
theorem decapsM_verified (v : Sample4Impl) (hsat : ∃ s, (bodyK (MatrixGiven mlKem768)).pre s) :
    Verified target (Impl.MlKem.X86_64.decapsM v.callee) (bodyK (MatrixGiven mlKem768)) := by
  have hd := Scrubbed.decapsMatrixBody_verified argRegions (decaps_verified v) hsat
  unfold Impl.MlKem.X86_64.decapsM decapsMWith
  split
  · exact onWord_verifiedG flag768 (matC v) hd
  · exact hd

/-- The body writes `rsp` nowhere. -/
theorem decapsM_spSafe (v : Sample4Impl) :
    (Impl.MlKem.X86_64.decapsM v.callee).all (fun i => !isa.writesSp i) = true := by
  unfold Impl.MlKem.X86_64.decapsM decapsMWith
  split
  · have h₁ : (kemDecapsMatSel kem768w v.callee).all (fun i => !isa.writesSp i) = true := by
      unfold kemDecapsMatSel; split <;> s4_sp v <;> first | exact kpke768.dec.sp | exact kpke768.enc.sp
    simp only [onWord, Code.iteCold, Code.all, h₁, decaps_spSafe v, Bool.and_true]
    rfl
  · exact decaps_spSafe v

/-- The body's calls and frames use at most 32 bytes of stack. -/
theorem decapsM_xd (v : Sample4Impl) : (Impl.MlKem.X86_64.decapsM v.callee).x86_64Depth ≤ 32 := by
  have h := v.sides.decapsM
  rw [X86_64.Scrub.calleeSide_eq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

/-! ## ML-KEM-1024 -/

open VG.Proof.MlKem1024.X86_64 (scr16 kpke1024 decaps1024_verified)
open VG.Impl.MlKem1024.X86_64 (kem1024w decaps1024)

/-- ML-KEM-1024's layout, with the 8200 bytes of `Â` and the flag after the
key that decapsulation may read. -/
def kem1024m : Kem16 := { kem1024w with L := { kem1024w.L with dkX := 8200 } }

theorem kpke1024m {M : KMul} : KpkeOk kem1024m.L M :=
  ⟨kpke1024.kg, kpke1024.enc, kpke1024.dec⟩

theorem kemWf1024mn : KemWf (narrowL kem1024m.L scr16) := by kem_wf

/-- The code reading `Â` writes the first `scr16` bytes of `scratch`. -/
theorem dm1024 : DcMat.DmWf (narrowK kem1024m scr16) := by kem_wf kemWf1024mn

theorem ln1024 : Lanes.LnWf (narrowK kem1024m scr16) := by kem_wf

theorem kemDecapsMat_ctl1024 (v : Sample4Impl) : ctlOk (kemDecapsMatSel kem1024w v.callee) = true := by
  unfold kemDecapsMatSel; split <;> s4_ctl v <;> first | exact kpke1024.dec.ctl | exact kpke1024.enc.ctl

/-- The code reading `Â`, against the contract of the first `scr16` bytes of `scratch`. -/
theorem kemDecapsMat_narrow1024 (v : Sample4Impl) (hsat : ∃ s, (decapsKM kem1024m.L).pre s) :
    Verified target (kemDecapsMatSel kem1024w v.callee) (decapsKM (narrowL kem1024m.L scr16)) :=
  Verified.of_correct (kemDecapsMatSel_correct (K := narrowK kem1024m scr16) v (kpke1024m.narrow scr16) dm1024 ln1024
      (kemDecapsMat_ctl1024 v))
    (kemDecapsMatSel_ct (K := narrowK kem1024m scr16) v (kpke1024m.narrow scr16) dm1024 ln1024)
    (.refl (hsat.elim fun _ hs => ⟨_, decapsKM_pre (by decide) hs⟩))

/-- `kem1024m` with the K-PKE functions' working space that those with AVX-512 need. -/
abbrev kem1024mz : Kem16 := { kem1024m with L := kem1024m.L.withZl 9216 }

theorem kpke1024mz : KpkeOk kem1024mz.L .avx512 :=
  ⟨(Proof.MlKem1024.X86_64.KpkeOk.k1024z (z := 9216) (by decide)).kg,
    (Proof.MlKem1024.X86_64.KpkeOk.k1024z (z := 9216) (by decide)).enc,
    (Proof.MlKem1024.X86_64.KpkeOk.k1024z (z := 9216) (by decide)).dec⟩

theorem kemWf1024mz : KemWf (narrowL kem1024mz.L 26240) := by kem_wf

/-- With AVX-512, the code reading `Â` writes the first 26240 bytes of `scratch`. -/
theorem dm1024z : DcMat.DmWf (narrowK kem1024mz 26240) := by kem_wf kemWf1024mz

theorem ln1024z : Lanes.LnWf (narrowK kem1024mz 26240) := by kem_wf

/-- `kemDecapsMat_narrow1024`, with the bytes that the K-PKE functions of `v` need. -/
theorem kemDecapsMat_narrowDec1024 (v : Sample4Impl) (hsat : ∃ s, (decapsKM kem1024m.L).pre s) :
    Verified target (kemDecapsMatSel kem1024w v.callee) (decapsKM (narrowL kem1024m.L (scrDec1024 v.callee.mul))) :=
  match hM : v.callee.mul with
  | .avx2 => kemDecapsMat_narrow1024 v hsat
  | .avx512 =>
    have hK : KpkeOk (narrowK kem1024mz 26240).L v.callee.mul := hM ▸ kpke1024mz.narrow 26240
    Verified.of_correct (kemDecapsMatSel_correct (K := narrowK kem1024mz 26240) v hK dm1024z ln1024z (kemDecapsMat_ctl1024 v))
      (kemDecapsMatSel_ct (K := narrowK kem1024mz 26240) v hK dm1024z ln1024z)
      (.refl (hsat.elim fun _ hs => ⟨_, decapsKM_pre (by decide) hs⟩))

/-- The body's contract, with `P` of `ρ` and the bytes after the key. -/
abbrev bodyK1024 (P : List Byte → List Byte → Prop) : Contract isa :=
  Scrubbed.decapsMatrix1024BodyContract X86_64.abi 32 P

theorem matPre1024 : ∀ s, (bodyK1024 (MatrixOf mlKem1024)).pre s → (decapsKM kem1024m.L).pre s := by
  sig_implies_pre [Scrubbed.decapsMatrix1024BodyContract, Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf,
    decapsKM, decapsK, Decaps.dcDk, Decaps.dcTail, X86_64.abi, VG.X86_64.argRegs, kem1024m, kem1024w,
    VG.Impl.MlKem1024.X86_64.kem1024,
    Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, Params.dkMatrixLen,
    Params.matrixLen, mlKem1024]

theorem matPost1024 : ∀ s s', (bodyK1024 (MatrixOf mlKem1024)).pre s → (decapsKM kem1024m.L).post s s' →
    (bodyK1024 (MatrixOf mlKem1024)).post s s' := by
  sig_implies_post [Scrubbed.decapsMatrix1024BodyContract, Scrubbed.decaps1024Post, Spec.MlKem1024.decapsMatrixSig,
    Spec.MlKem.decapsMatrixSigOf, decapsKM, decapsK, X86_64.abi, VG.X86_64.argRegs, kem1024m, kem1024w,
    VG.Impl.MlKem1024.X86_64.kem1024,
    Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, Params.dkMatrixLen,
    Params.matrixLen, mlKem1024]

theorem matPub1024 : ∀ s₁ s₂, (bodyK1024 (MatrixOf mlKem1024)).pre s₁ → (bodyK1024 (MatrixOf mlKem1024)).pre s₂ →
    (bodyK1024 (MatrixOf mlKem1024)).pub s₁ s₂ → (decapsKM kem1024m.L).pub s₁ s₂ := by
  intro s₁ s₂ _ _ h
  sig_pub [Scrubbed.decapsMatrix1024BodyContract, Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf,
    X86_64.abi, VG.X86_64.argRegs] at h
  obtain ⟨hsp, hb, hdi, hsi, hdx, hcx⟩ := h
  obtain ⟨h₁, h₂⟩ := List.append_inj' hb (by simp only [leakRho, List.length_map, Scrubbed.bytesAt_length])
  exact ⟨hdi, hsi, hdx, hcx, hsp, map_toNat_inj h₁, map_toNat_inj h₂⟩

/-- The code that reads `Â` meets the body's contract for `Â` given, in
constant time: its precondition need not be shown to hold of any state. -/
theorem matC1024 (v : Sample4Impl) :
    (∀ s, (bodyK1024 (MatrixOf mlKem1024)).pre s → ∃ t s', Exec isa (kemDecapsMatSel kem1024w v.callee) s t s' ∧
      target.abiPreserved s s' ∧ (bodyK1024 (MatrixOf mlKem1024)).post s s') ∧
    ConstantTime isa (bodyK1024 (MatrixOf mlKem1024)).pre (bodyK1024 (MatrixOf mlKem1024)).pub
      (kemDecapsMatSel kem1024w v.callee) := by
  obtain ⟨ok, ct⟩ := pair_of fun hs => decapsKM_widen (by decide) (kemDecapsMat_narrow1024 v hs) hs
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_⟩
  · obtain ⟨t, s', e, a, q⟩ := ok s (matPre1024 s hs)
    exact ⟨t, s', e, a, matPost1024 s s' hs q⟩
  · exact ct s₁ s₂ t₁ t₂ s₁' s₂' (matPre1024 _ h₁) (matPre1024 _ h₂) (matPub1024 _ _ h₁ h₂ hp) e₁ e₂

/-- `ρ` of the key at `rdi`. -/
abbrev rhoOf1024 (s : State) : List Byte := dkRho mlKem1024 (bytesAt s.mem (s.gpr .rdi) 3168)

theorem flag1024 : FlagC mlKem1024 3168 11360 8200 rhoOf1024 bodyK1024 where
  hF := rfl
  hl := rfl
  pre_same _ _ _ h := pre_same h
  post_same _ _ _ _ h := post_same h
  pub_same _ _ _ _ _ h h' := pub_same h h'
  post_eq _ _ _ _ h := h
  pub_eq _ _ _ _ h := h
  mono {_ _ _} h hq := by
    sig_pre [Scrubbed.decapsMatrix1024BodyContract, Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf,
      X86_64.abi, VG.X86_64.argRegs] at h ⊢
    iterate 20 (refine ⟨h.1, ?_⟩; replace h := h.2)
    exact hq h
  flag {_ s} h := by
    sig_pre [Scrubbed.decapsMatrix1024BodyContract, Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf,
      X86_64.abi, VG.X86_64.argRegs, Params.dkMatrixLen, Params.dkLen, Params.matrixLen, mlKem1024] at h
    refine ⟨⟨_, List.mem_append_left _ (by rw [h.2.1]; exact List.mem_cons_self ..), ?_⟩, ?_⟩
    · simp only [Region.Contains]
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
      have h1 : (BitVec.ofNat 64 11360).toNat = 11360 := rfl
      omega
    · iterate 20 (replace h := h.2)
      exact h
  pub {_ _ _} h := by
    sig_pub [Scrubbed.decapsMatrix1024BodyContract, Spec.MlKem1024.decapsMatrixSig, Spec.MlKem.decapsMatrixSigOf,
      X86_64.abi, VG.X86_64.argRegs] at h
    obtain ⟨-, hb, hdi, -⟩ := h
    exact ⟨hdi, map_toNat_inj (List.append_inj' hb
      (by simp only [leakRho, List.length_map, Scrubbed.bytesAt_length])).2⟩

/-- `vg_mlkem1024_decaps_matrix`'s body, for any implementation. -/
theorem decaps1024M_verified (v : Sample4Impl) (hsat : ∃ s, (bodyK1024 (MatrixGiven mlKem1024)).pre s) :
    Verified target (Impl.MlKem.X86_64.decaps1024M v.callee) (bodyK1024 (MatrixGiven mlKem1024)) := by
  have hd := Scrubbed.decapsMatrix1024Body_verified argRegions (decaps1024_verified v) hsat
  unfold Impl.MlKem.X86_64.decaps1024M decapsMWith
  split
  · exact onWord_verifiedG flag1024 (matC1024 v) hd
  · exact hd

/-- The body writes `rsp` nowhere. -/
theorem decaps1024M_spSafe (v : Sample4Impl) :
    (Impl.MlKem.X86_64.decaps1024M v.callee).all (fun i => !isa.writesSp i) = true := by
  unfold Impl.MlKem.X86_64.decaps1024M decapsMWith
  split
  · have h₁ : (kemDecapsMatSel kem1024w v.callee).all (fun i => !isa.writesSp i) = true := by
      unfold kemDecapsMatSel; split <;> s4_sp v <;> first | exact kpke1024.dec.sp | exact kpke1024.enc.sp
    simp only [onWord, Code.iteCold, Code.all, h₁, decaps1024_spSafe v, Bool.and_true]
    rfl
  · exact decaps1024_spSafe v

/-- The body's calls and frames use at most 32 bytes of stack. -/
theorem decaps1024M_xd (v : Sample4Impl) : (Impl.MlKem.X86_64.decaps1024M v.callee).x86_64Depth ≤ 32 := by
  have h := v.sides.decaps1024M
  rw [X86_64.Scrub.calleeSide_eq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

end VG.Proof.MlKem.X86_64.DecapsMat
