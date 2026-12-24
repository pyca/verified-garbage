module

public import VerifiedGarbage.Proof.MlKem.MatrixWiden
public import VerifiedGarbage.Proof.Framework.AArch64.WidenArg
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega

/-!
# ML-KEM on AArch64: the contracts over the part of `scratch` the code uses

The contracts of `Spec/MlKem/` give each function 4096 (ML-KEM-768) or 6144
(ML-KEM-1024) words of `scratch`; the code uses the first 1920 or 2592
(`KemLay.scl`), and wipes those. The bodies are proven against the contracts
here, which are those of `Scrubbed.lean` and `MatrixWiden.lean` with a
`scratch` of that many words (`encapsBodyContract`, …), and so are the
functions, which leave all of it zero (`encapsContract`, …). Code changes
memory only within its writable regions and its stack, so with the longer
`scratch` of `Spec/` it leaves the rest of it as it was (`widen`), which
gives the functions the contracts of `Scrubbed.lean` and `MatrixWiden.lean`,
with that many bytes zero (`encaps_widen`, …).
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.Short

open VG.AArch64
open VG.Spec.MlKem (Outcome leakRho MatrixFlagZero MatrixGiven)
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem

/-! ## A longer `scratch` -/

/-- A buffer whose first `w` bytes are all zero, of which nothing after them has changed. -/
theorem wiped_tail {w len : Nat} (hw : len < 2 ^ 64) {m m' : Mem} {p : Addr} (h : Scrubbed.Wiped w m m' p w)
    (ht : ∀ x, (⟨p, len⟩ : Region).Contains x 1 → ¬ (⟨p, w⟩ : Region).Contains x 1 → m' x = m x) :
    Scrubbed.Wiped w m m' p len := by
  intro i hi
  by_cases hiw : i < w
  · exact h i hiw
  · have e : (p + BitVec.ofNat 64 i - p).toNat = i := by
      rw [Offset.add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hi hw)]
    simp only [hiw, decide_false, Bool.false_eq_true, ite_false]
    apply ht <;> simp only [Region.Contains, e] <;> omega_using [hi, hiw]

/-- Every parameter of a list written out is an array. -/
macro "all_arrays" : tactic => `(tactic|
  (unfold AllArrays
   repeat' refine List.forall_mem_cons.mpr ⟨⟨_, _, _, rfl⟩, ?_⟩
   exact Scrubbed.allArrays_nil))

/-- A proof with a last array of `n` words, moved to a contract with `n'`: the code leaves the words
after the first `n` as they were. A state for the longer array gives one for the shorter, which the
proof may use. -/
theorem widen {c₀ : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))} {fns : List String}
    {ps₁ : List (String × Param)} {nm : String} {n n' stack : Nat} {ret : Option IntTy} {c : Prog isa}
    {pre : Curry ((arraySig ps₁ nm true .u64 n [] ret).words ((abi.withConsts (c₀ :: cs)).withFns fns).ptrBits) (Mem → Prop)}
    {pre' : Curry ((arraySig ps₁ nm true .u64 n' [] ret).words ((abi.withConsts (c₀ :: cs)).withFns fns).ptrBits) (Mem → Prop)}
    {post : (arraySig ps₁ nm true .u64 n [] ret).Post ((abi.withConsts (c₀ :: cs)).withFns fns).ptrBits}
    {post' : (arraySig ps₁ nm true .u64 n' [] ret).Post ((abi.withConsts (c₀ :: cs)).withFns fns).ptrBits}
    {f : Curry ((arraySig ps₁ nm true .u64 n [] ret).words ((abi.withConsts (c₀ :: cs)).withFns fns).ptrBits) (Mem → List Nat)}
    {f' : Curry ((arraySig ps₁ nm true .u64 n' [] ret).words ((abi.withConsts (c₀ :: cs)).withFns fns).ptrBits) (Mem → List Nat)}
    (hd : 16 * c.aarch64Depth ≤ stack) (hst : stack < 2 ^ 64) (hn : n ≤ n')
    (hw : ((arraySig ps₁ nm true .u64 n [] ret).words 64).length ≤ 8) (h₁ : AllArrays ps₁)
    (hl : ps₁.length < ((arraySig ps₁ nm true .u64 n [] ret).words 64).length)
    (h : (∃ s, ((arraySig ps₁ nm true .u64 n [] ret).contract ((abi.withConsts (c₀ :: cs)).withFns fns)
        pre post true stack (some f)).pre s) →
      Verified target c ((arraySig ps₁ nm true .u64 n [] ret).contract ((abi.withConsts (c₀ :: cs)).withFns fns)
        pre post true stack (some f)))
    (hp : ∀ vs m, Curry.apply _ pre' vs m → Curry.apply _ pre vs m)
    (hleak : ∀ vs₁ vs₂ m₁ m₂, Curry.apply _ f' vs₁ m₁ = Curry.apply _ f' vs₂ m₂ →
      Curry.apply _ f vs₁ m₁ = Curry.apply _ f vs₂ m₂)
    (hpost : ∀ vs m m' r, vs.length = ((arraySig ps₁ nm true .u64 n [] ret).words 64).length →
      Curry.apply _ post vs m m' r →
      (∀ x, (⟨vs.getD ps₁.length 0, n' * 8⟩ : Region).Contains x 1 →
        ¬ (⟨vs.getD ps₁.length 0, n * 8⟩ : Region).Contains x 1 → m' x = m x) →
      Curry.apply _ post' vs m m' r)
    (hsat : ∃ s, ((arraySig ps₁ nm true .u64 n' [] ret).contract ((abi.withConsts (c₀ :: cs)).withFns fns)
      pre' post' true stack (some f')).pre s) :
    Verified target c ((arraySig ps₁ nm true .u64 n' [] ret).contract ((abi.withConsts (c₀ :: cs)).withFns fns)
      pre' post' true stack (some f')) := by
  have hb : ((abi.withConsts (c₀ :: cs)).withFns fns).ptrBits = 64 := Abi.ptrBits_withFns _ _
  have ha : ((abi.withConsts (c₀ :: cs)).withFns fns).args = abi.args := Abi.args_withFns _ _
  have h := h (hsat.elim fun _ hs => ⟨_, ((argRegionsConsts c₀ cs).withFns fns).pre_narrowArg hn h₁ hp hs⟩)
  refine ((argRegionsConsts c₀ cs).withFns fns).verified_widenArg hn h₁ h hp hleak (fun s t s₁ hs he hq => ?_) hsat
  refine ((argRegionsConsts c₀ cs).withFns fns).post_narrowArg hs (fun vals hv hq => ?_) hq
  have hlen : (vals s).length = ((arraySig ps₁ nm true .u64 n [] ret).words 64).length := by
    have hv' := hv
    rw [ha, hb] at hv'
    have := abi_args_length hv' (by rw [List.length_map]; exact hw) s
    rwa [List.length_map] at this
  refine hpost _ _ _ _ hlen hq fun x hx hxn => ?_
  refine ((argRegionsConsts c₀ cs).withFns fns).tail_frame h₁ hs ?_ hv (hlen ▸ hl) hx hxn
  have hf := frame_reserved hd hst he
  rw [← ((argRegionsConsts c₀ cs).withFns fns).mem_narrowArg (sig := arraySig ps₁ nm true .u64 n [] ret) (wa := true) s,
    ← ((argRegionsConsts c₀ cs).withFns fns).reserved_narrowArg (sig := arraySig ps₁ nm true .u64 n [] ret) (wa := true) stack s]
  cases fns <;> exact hf

/-! ## ML-KEM-768: 1920 words, 15360 bytes -/

/-- `Spec.MlKem.encapsSig` with the shorter `scratch`. -/
def encapsSig : Sig where
  params := [("ek", .array false .u8 1184), ("m", .array false .u8 32),
    ("key", .array true .u8 32), ("ct", .array true .u8 1088), ("scratch", .array true .u64 1920)]
  ret := some .u32

/-- `Spec.MlKem.encapsHSig` with the shorter `scratch`. -/
def encapsHSig : Sig := Spec.MlKem.encapsHSigOf 1184 1088 1920

/-- `Spec.MlKem.keyGenMatrixSig` with the shorter `scratch`. -/
def keyGenMatrixSig : Sig := Spec.MlKem.keyGenMatrixSigOf Spec.MlKem.mlKem768 1920

/-- `Spec.MlKem.decapsMatrixSig` with the shorter `scratch`. -/
def decapsMatrixSig : Sig := Spec.MlKem.decapsMatrixSigOf Spec.MlKem.mlKem768 1920

/-- `Scrubbed.encapsBodyContract` with the shorter `scratch`. -/
def encapsBodyContract (A : Abi isa) (stack : Nat := 0) : Contract isa :=
  encapsSig.contract A
    (post := fun ek msg key ct _scratch m m' r =>
      Outcome (fun iters => Spec.MlKem.encapsInternal Spec.MlKem.mlKem768 iters (bytesAt m ek 1184)
          (bytesAt m msg 32)) r
        (bytesAt m' key 32, bytesAt m' ct 1088))
    (writeArgs := true) (stack := stack)
    (leak := some fun ek _msg _key _ct _scratch m =>
      leakRho (Spec.MlKem.ekRho Spec.MlKem.mlKem768 (bytesAt m ek 1184)))

/-- `Scrubbed.encapsHBodyContract` with the shorter `scratch`. -/
def encapsHBodyContract (A : Abi isa) (stack : Nat := 0) : Contract isa :=
  encapsHSig.contract A
    (pre := fun ek h _msg _key _ct _scratch m => bytesAt m h 32 = Spec.MlKem.H (bytesAt m ek 1184))
    (post := fun ek _h msg key ct _scratch m m' r =>
      Outcome (fun iters => Spec.MlKem.encapsInternal Spec.MlKem.mlKem768 iters (bytesAt m ek 1184)
          (bytesAt m msg 32)) r
        (bytesAt m' key 32, bytesAt m' ct 1088))
    (writeArgs := true) (stack := stack)
    (leak := some fun ek _h _msg _key _ct _scratch m =>
      leakRho (Spec.MlKem.ekRho Spec.MlKem.mlKem768 (bytesAt m ek 1184)))

/-- `Scrubbed.keyGenMatrixWriteBodyContract` with the shorter `scratch`. -/
def keyGenMatrixWriteBodyContract (A : Abi isa) (stack : Nat)
    (F : List Byte → List Byte → List Byte) : Contract isa :=
  keyGenMatrixSig.contract A
    (pre := fun _seed _ek dk _scratch m => MatrixFlagZero Spec.MlKem.mlKem768 (bytesAt m (dk + 2400) 4616))
    (post := Scrubbed.keyGenMatrixWritePost F A.ptrBits) (writeArgs := true) (stack := stack)
    (leak := some fun seed _ek dk _scratch m =>
      leakRho (Spec.MlKem.keyGenRho Spec.MlKem.mlKem768 (bytesAt m seed 32)) ++
        leakRho (bytesAt m (dk + 2400) 4616))

/-- `Scrubbed.decapsMatrixBodyContract` with the shorter `scratch`. -/
def decapsMatrixBodyContract (A : Abi isa) (stack : Nat := 0)
    (P : List Byte → List Byte → Prop := MatrixGiven Spec.MlKem.mlKem768) : Contract isa :=
  decapsMatrixSig.contract A
    (pre := fun dk _ct _key _scratch m =>
      P (Spec.MlKem.dkRho Spec.MlKem.mlKem768 (bytesAt m dk 2400)) (bytesAt m (dk + 2400) 4616))
    (post := Scrubbed.decapsPost A.ptrBits) (writeArgs := true) (stack := stack)
    (leak := some fun dk _ct _key _scratch m =>
      leakRho (Spec.MlKem.dkRho Spec.MlKem.mlKem768 (bytesAt m dk 2400)) ++
        leakRho (bytesAt m (dk + 2400) 4616))

/-- `encapsBodyContract`, and all of `scratch` zero on return. -/
def encapsContract (A : Abi isa) (stack : Nat := 0) : Contract isa :=
  encapsSig.contract A
    (post := Scrubbed.wipe5 15360 15360 (Scrubbed.encapsPost A.ptrBits)) (writeArgs := true) (stack := stack)
    (leak := some fun ek _msg _key _ct _scratch m =>
      leakRho (Spec.MlKem.ekRho Spec.MlKem.mlKem768 (bytesAt m ek 1184)))

/-- `encapsHBodyContract`, and all of `scratch` zero on return. -/
def encapsHContract (A : Abi isa) (stack : Nat := 0) : Contract isa :=
  encapsHSig.contract A
    (pre := fun ek h _msg _key _ct _scratch m => bytesAt m h 32 = Spec.MlKem.H (bytesAt m ek 1184))
    (post := Scrubbed.wipe6 15360 15360 (Scrubbed.encapsHPost A.ptrBits)) (writeArgs := true) (stack := stack)
    (leak := some fun ek _h _msg _key _ct _scratch m =>
      leakRho (Spec.MlKem.ekRho Spec.MlKem.mlKem768 (bytesAt m ek 1184)))

/-- `keyGenMatrixWriteBodyContract`, and all of `scratch` zero on return. -/
def keyGenMatrixWriteContract (A : Abi isa) (stack : Nat)
    (F : List Byte → List Byte → List Byte) : Contract isa :=
  keyGenMatrixSig.contract A
    (pre := fun _seed _ek dk _scratch m => MatrixFlagZero Spec.MlKem.mlKem768 (bytesAt m (dk + 2400) 4616))
    (post := Scrubbed.wipe4 15360 15360 (Scrubbed.keyGenMatrixWritePost F A.ptrBits)) (writeArgs := true) (stack := stack)
    (leak := some fun seed _ek dk _scratch m =>
      leakRho (Spec.MlKem.keyGenRho Spec.MlKem.mlKem768 (bytesAt m seed 32)) ++
        leakRho (bytesAt m (dk + 2400) 4616))

/-- `decapsMatrixBodyContract`, and all of `scratch` zero on return. -/
def decapsMatrixContract (A : Abi isa) (stack : Nat := 0) : Contract isa :=
  decapsMatrixSig.contract A
    (pre := fun dk _ct _key _scratch m =>
      MatrixGiven Spec.MlKem.mlKem768 (Spec.MlKem.dkRho Spec.MlKem.mlKem768 (bytesAt m dk 2400))
        (bytesAt m (dk + 2400) 4616))
    (post := Scrubbed.wipe4 15360 15360 (Scrubbed.decapsPost A.ptrBits)) (writeArgs := true) (stack := stack)
    (leak := some fun dk _ct _key _scratch m =>
      leakRho (Spec.MlKem.dkRho Spec.MlKem.mlKem768 (bytesAt m dk 2400)) ++
        leakRho (bytesAt m (dk + 2400) 4616))

section
variable {c₀ : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))} {fns : List String}
  {c : Prog isa} {stack : Nat}

/-- `encapsContract`'s proof, with all of the function's `scratch`: its first 15360 bytes
zero on return, the others unchanged. -/
theorem encaps_widen (hd : 16 * c.aarch64Depth ≤ stack) (hst : stack < 2 ^ 64)
    (h : (∃ s, (encapsContract ((abi.withConsts (c₀ :: cs)).withFns fns) stack).pre s) →
      Verified target c (encapsContract ((abi.withConsts (c₀ :: cs)).withFns fns) stack))
    (hsat : ∃ s, (Scrubbed.encapsContract ((abi.withConsts (c₀ :: cs)).withFns fns) stack 15360).pre s) :
    Verified target c (Scrubbed.encapsContract ((abi.withConsts (c₀ :: cs)).withFns fns) stack 15360) :=
  widen (ps₁ := [("ek", .array false .u8 1184), ("m", .array false .u8 32),
      ("key", .array true .u8 32), ("ct", .array true .u8 1088)])
    (n := 1920) (n' := 4096) hd hst (by decide) (by decide) (by all_arrays) (by decide) h
    (fun vs m _ => (congrFun (Curry.apply_const (α := Mem → Prop) (fun _ => True) _ vs) m).mpr trivial)
    (fun _ _ _ _ hf => hf)
    (fun vs m m' r hl hp ht => by
      obtain ⟨a, b, c, d, e, rfl⟩ := Scrubbed.vs5 hl
      exact ⟨hp.1, wiped_tail (by decide) hp.2 ht⟩) hsat

/-- `encapsHContract`'s proof, with all of the function's `scratch`: its first 15360 bytes
zero on return, the others unchanged. -/
theorem encapsH_widen (hd : 16 * c.aarch64Depth ≤ stack) (hst : stack < 2 ^ 64)
    (h : (∃ s, (encapsHContract ((abi.withConsts (c₀ :: cs)).withFns fns) stack).pre s) →
      Verified target c (encapsHContract ((abi.withConsts (c₀ :: cs)).withFns fns) stack))
    (hsat : ∃ s, (Scrubbed.encapsHContract ((abi.withConsts (c₀ :: cs)).withFns fns) stack 15360).pre s) :
    Verified target c (Scrubbed.encapsHContract ((abi.withConsts (c₀ :: cs)).withFns fns) stack 15360) :=
  widen (ps₁ := [("ek", .array false .u8 1184), ("h", .array false .u8 32), ("m", .array false .u8 32),
      ("key", .array true .u8 32), ("ct", .array true .u8 1088)])
    (n := 1920) (n' := 4096) hd hst (by decide) (by decide) (by all_arrays) (by decide) h
    (fun _ _ hp => hp) (fun _ _ _ _ hf => hf)
    (fun vs m m' r hl hp ht => by
      obtain ⟨a, b, c, d, e, f, rfl⟩ := Scrubbed.vs6 hl
      exact ⟨hp.1, wiped_tail (by decide) hp.2 ht⟩) hsat

/-- `keyGenMatrixWriteContract`'s proof, with all of the function's `scratch`: its first 15360 bytes
zero on return, the others unchanged. -/
theorem keyGenMatrixWrite_widen {F : List Byte → List Byte → List Byte}
    (hd : 16 * c.aarch64Depth ≤ stack) (hst : stack < 2 ^ 64)
    (h : (∃ s, (keyGenMatrixWriteContract ((abi.withConsts (c₀ :: cs)).withFns fns) stack F).pre s) →
      Verified target c (keyGenMatrixWriteContract ((abi.withConsts (c₀ :: cs)).withFns fns) stack F))
    (hsat : ∃ s, (Scrubbed.keyGenMatrixWriteContract ((abi.withConsts (c₀ :: cs)).withFns fns) stack 15360 F).pre s) :
    Verified target c (Scrubbed.keyGenMatrixWriteContract ((abi.withConsts (c₀ :: cs)).withFns fns) stack 15360 F) :=
  widen (ps₁ := [("seed", .array false .u8 64), ("ek", .array true .u8 1184), ("dk", .array true .u8 7016)])
    (n := 1920) (n' := 4096) hd hst (by decide) (by decide) (by all_arrays) (by decide) h
    (fun _ _ hp => hp) (fun _ _ _ _ hf => hf)
    (fun vs m m' r hl hp ht => by
      obtain ⟨a, b, c, d, rfl⟩ := Scrubbed.vs4 hl
      exact ⟨hp.1, wiped_tail (by decide) hp.2 ht⟩) hsat

/-- `decapsMatrixContract`'s proof, with all of the function's `scratch`: its first 15360 bytes
zero on return, the others unchanged. -/
theorem decapsMatrix_widen (hd : 16 * c.aarch64Depth ≤ stack) (hst : stack < 2 ^ 64)
    (h : (∃ s, (decapsMatrixContract ((abi.withConsts (c₀ :: cs)).withFns fns) stack).pre s) →
      Verified target c (decapsMatrixContract ((abi.withConsts (c₀ :: cs)).withFns fns) stack))
    (hsat : ∃ s, (Scrubbed.decapsMatrixContract ((abi.withConsts (c₀ :: cs)).withFns fns) stack 15360).pre s) :
    Verified target c (Scrubbed.decapsMatrixContract ((abi.withConsts (c₀ :: cs)).withFns fns) stack 15360) :=
  widen (ps₁ := [("dk", .array false .u8 7016), ("ct", .array false .u8 1088), ("key", .array true .u8 32)])
    (n := 1920) (n' := 4096) hd hst (by decide) (by decide) (by all_arrays) (by decide) h
    (fun _ _ hp => hp) (fun _ _ _ _ hf => hf)
    (fun vs m m' r hl hp ht => by
      obtain ⟨a, b, c, d, rfl⟩ := Scrubbed.vs4 hl
      exact ⟨hp.1, wiped_tail (by decide) hp.2 ht⟩) hsat

end

/-! ## ML-KEM-1024: 2592 words, 20736 bytes -/

/-- `Spec.MlKem1024.encapsSig` with the shorter `scratch`. -/
def encaps1024Sig : Sig where
  params := [("ek", .array false .u8 1568), ("m", .array false .u8 32),
    ("key", .array true .u8 32), ("ct", .array true .u8 1568), ("scratch", .array true .u64 2592)]
  ret := some .u32

/-- `Spec.MlKem1024.encapsHSig` with the shorter `scratch`. -/
def encapsH1024Sig : Sig := Spec.MlKem.encapsHSigOf 1568 1568 2592

/-- `Spec.MlKem1024.keyGenMatrixSig` with the shorter `scratch`. -/
def keyGenMatrix1024Sig : Sig := Spec.MlKem.keyGenMatrixSigOf Spec.MlKem.mlKem1024 2592

/-- `Spec.MlKem1024.decapsMatrixSig` with the shorter `scratch`. -/
def decapsMatrix1024Sig : Sig := Spec.MlKem.decapsMatrixSigOf Spec.MlKem.mlKem1024 2592

/-- `Scrubbed.encaps1024BodyContract` with the shorter `scratch`. -/
def encaps1024BodyContract (A : Abi isa) (stack : Nat := 0) : Contract isa :=
  encaps1024Sig.contract A
    (post := fun ek msg key ct _scratch m m' r =>
      Outcome (fun iters => Spec.MlKem.encapsInternal Spec.MlKem.mlKem1024 iters (bytesAt m ek 1568)
          (bytesAt m msg 32)) r
        (bytesAt m' key 32, bytesAt m' ct 1568))
    (writeArgs := true) (stack := stack)
    (leak := some fun ek _msg _key _ct _scratch m =>
      leakRho (Spec.MlKem.ekRho Spec.MlKem.mlKem1024 (bytesAt m ek 1568)))

/-- `Scrubbed.encapsH1024BodyContract` with the shorter `scratch`. -/
def encapsH1024BodyContract (A : Abi isa) (stack : Nat := 0) : Contract isa :=
  encapsH1024Sig.contract A
    (pre := fun ek h _msg _key _ct _scratch m => bytesAt m h 32 = Spec.MlKem.H (bytesAt m ek 1568))
    (post := fun ek _h msg key ct _scratch m m' r =>
      Outcome (fun iters => Spec.MlKem.encapsInternal Spec.MlKem.mlKem1024 iters (bytesAt m ek 1568)
          (bytesAt m msg 32)) r
        (bytesAt m' key 32, bytesAt m' ct 1568))
    (writeArgs := true) (stack := stack)
    (leak := some fun ek _h _msg _key _ct _scratch m =>
      leakRho (Spec.MlKem.ekRho Spec.MlKem.mlKem1024 (bytesAt m ek 1568)))

/-- `Scrubbed.keyGenMatrix1024WriteBodyContract` with the shorter `scratch`. -/
def keyGenMatrix1024WriteBodyContract (A : Abi isa) (stack : Nat)
    (F : List Byte → List Byte → List Byte) : Contract isa :=
  keyGenMatrix1024Sig.contract A
    (pre := fun _seed _ek dk _scratch m => MatrixFlagZero Spec.MlKem.mlKem1024 (bytesAt m (dk + 3168) 8200))
    (post := Scrubbed.keyGenMatrix1024WritePost F A.ptrBits) (writeArgs := true) (stack := stack)
    (leak := some fun seed _ek dk _scratch m =>
      leakRho (Spec.MlKem.keyGenRho Spec.MlKem.mlKem1024 (bytesAt m seed 32)) ++
        leakRho (bytesAt m (dk + 3168) 8200))

/-- `Scrubbed.decapsMatrix1024BodyContract` with the shorter `scratch`. -/
def decapsMatrix1024BodyContract (A : Abi isa) (stack : Nat := 0)
    (P : List Byte → List Byte → Prop := MatrixGiven Spec.MlKem.mlKem1024) : Contract isa :=
  decapsMatrix1024Sig.contract A
    (pre := fun dk _ct _key _scratch m =>
      P (Spec.MlKem.dkRho Spec.MlKem.mlKem1024 (bytesAt m dk 3168)) (bytesAt m (dk + 3168) 8200))
    (post := Scrubbed.decaps1024Post A.ptrBits) (writeArgs := true) (stack := stack)
    (leak := some fun dk _ct _key _scratch m =>
      leakRho (Spec.MlKem.dkRho Spec.MlKem.mlKem1024 (bytesAt m dk 3168)) ++
        leakRho (bytesAt m (dk + 3168) 8200))

/-- `encaps1024BodyContract`, and all of `scratch` zero on return. -/
def encaps1024Contract (A : Abi isa) (stack : Nat := 0) : Contract isa :=
  encaps1024Sig.contract A
    (post := Scrubbed.wipe5 20736 20736 (Scrubbed.encaps1024Post A.ptrBits)) (writeArgs := true) (stack := stack)
    (leak := some fun ek _msg _key _ct _scratch m =>
      leakRho (Spec.MlKem.ekRho Spec.MlKem.mlKem1024 (bytesAt m ek 1568)))

/-- `encapsH1024BodyContract`, and all of `scratch` zero on return. -/
def encapsH1024Contract (A : Abi isa) (stack : Nat := 0) : Contract isa :=
  encapsH1024Sig.contract A
    (pre := fun ek h _msg _key _ct _scratch m => bytesAt m h 32 = Spec.MlKem.H (bytesAt m ek 1568))
    (post := Scrubbed.wipe6 20736 20736 (Scrubbed.encapsH1024Post A.ptrBits)) (writeArgs := true) (stack := stack)
    (leak := some fun ek _h _msg _key _ct _scratch m =>
      leakRho (Spec.MlKem.ekRho Spec.MlKem.mlKem1024 (bytesAt m ek 1568)))

/-- `keyGenMatrix1024WriteBodyContract`, and all of `scratch` zero on return. -/
def keyGenMatrix1024WriteContract (A : Abi isa) (stack : Nat)
    (F : List Byte → List Byte → List Byte) : Contract isa :=
  keyGenMatrix1024Sig.contract A
    (pre := fun _seed _ek dk _scratch m => MatrixFlagZero Spec.MlKem.mlKem1024 (bytesAt m (dk + 3168) 8200))
    (post := Scrubbed.wipe4 20736 20736 (Scrubbed.keyGenMatrix1024WritePost F A.ptrBits)) (writeArgs := true) (stack := stack)
    (leak := some fun seed _ek dk _scratch m =>
      leakRho (Spec.MlKem.keyGenRho Spec.MlKem.mlKem1024 (bytesAt m seed 32)) ++
        leakRho (bytesAt m (dk + 3168) 8200))

/-- `decapsMatrix1024BodyContract`, and all of `scratch` zero on return. -/
def decapsMatrix1024Contract (A : Abi isa) (stack : Nat := 0) : Contract isa :=
  decapsMatrix1024Sig.contract A
    (pre := fun dk _ct _key _scratch m =>
      MatrixGiven Spec.MlKem.mlKem1024 (Spec.MlKem.dkRho Spec.MlKem.mlKem1024 (bytesAt m dk 3168))
        (bytesAt m (dk + 3168) 8200))
    (post := Scrubbed.wipe4 20736 20736 (Scrubbed.decaps1024Post A.ptrBits)) (writeArgs := true) (stack := stack)
    (leak := some fun dk _ct _key _scratch m =>
      leakRho (Spec.MlKem.dkRho Spec.MlKem.mlKem1024 (bytesAt m dk 3168)) ++
        leakRho (bytesAt m (dk + 3168) 8200))

section
variable {c₀ : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))} {fns : List String}
  {c : Prog isa} {stack : Nat}

/-- `encaps1024Contract`'s proof, with all of the function's `scratch`: its first 20736 bytes
zero on return, the others unchanged. -/
theorem encaps1024_widen (hd : 16 * c.aarch64Depth ≤ stack) (hst : stack < 2 ^ 64)
    (h : (∃ s, (encaps1024Contract ((abi.withConsts (c₀ :: cs)).withFns fns) stack).pre s) →
      Verified target c (encaps1024Contract ((abi.withConsts (c₀ :: cs)).withFns fns) stack))
    (hsat : ∃ s, (Scrubbed.encaps1024Contract ((abi.withConsts (c₀ :: cs)).withFns fns) stack 20736).pre s) :
    Verified target c (Scrubbed.encaps1024Contract ((abi.withConsts (c₀ :: cs)).withFns fns) stack 20736) :=
  widen (ps₁ := [("ek", .array false .u8 1568), ("m", .array false .u8 32),
      ("key", .array true .u8 32), ("ct", .array true .u8 1568)])
    (n := 2592) (n' := 6144) hd hst (by decide) (by decide) (by all_arrays) (by decide) h
    (fun vs m _ => (congrFun (Curry.apply_const (α := Mem → Prop) (fun _ => True) _ vs) m).mpr trivial)
    (fun _ _ _ _ hf => hf)
    (fun vs m m' r hl hp ht => by
      obtain ⟨a, b, c, d, e, rfl⟩ := Scrubbed.vs5 hl
      exact ⟨hp.1, wiped_tail (by decide) hp.2 ht⟩) hsat

/-- `encapsH1024Contract`'s proof, with all of the function's `scratch`: its first 20736 bytes
zero on return, the others unchanged. -/
theorem encapsH1024_widen (hd : 16 * c.aarch64Depth ≤ stack) (hst : stack < 2 ^ 64)
    (h : (∃ s, (encapsH1024Contract ((abi.withConsts (c₀ :: cs)).withFns fns) stack).pre s) →
      Verified target c (encapsH1024Contract ((abi.withConsts (c₀ :: cs)).withFns fns) stack))
    (hsat : ∃ s, (Scrubbed.encapsH1024Contract ((abi.withConsts (c₀ :: cs)).withFns fns) stack 20736).pre s) :
    Verified target c (Scrubbed.encapsH1024Contract ((abi.withConsts (c₀ :: cs)).withFns fns) stack 20736) :=
  widen (ps₁ := [("ek", .array false .u8 1568), ("h", .array false .u8 32), ("m", .array false .u8 32),
      ("key", .array true .u8 32), ("ct", .array true .u8 1568)])
    (n := 2592) (n' := 6144) hd hst (by decide) (by decide) (by all_arrays) (by decide) h
    (fun _ _ hp => hp) (fun _ _ _ _ hf => hf)
    (fun vs m m' r hl hp ht => by
      obtain ⟨a, b, c, d, e, f, rfl⟩ := Scrubbed.vs6 hl
      exact ⟨hp.1, wiped_tail (by decide) hp.2 ht⟩) hsat

/-- `keyGenMatrix1024WriteContract`'s proof, with all of the function's `scratch`: its first 20736 bytes
zero on return, the others unchanged. -/
theorem keyGenMatrix1024Write_widen {F : List Byte → List Byte → List Byte}
    (hd : 16 * c.aarch64Depth ≤ stack) (hst : stack < 2 ^ 64)
    (h : (∃ s, (keyGenMatrix1024WriteContract ((abi.withConsts (c₀ :: cs)).withFns fns) stack F).pre s) →
      Verified target c (keyGenMatrix1024WriteContract ((abi.withConsts (c₀ :: cs)).withFns fns) stack F))
    (hsat : ∃ s, (Scrubbed.keyGenMatrix1024WriteContract ((abi.withConsts (c₀ :: cs)).withFns fns) stack 20736 F).pre s) :
    Verified target c (Scrubbed.keyGenMatrix1024WriteContract ((abi.withConsts (c₀ :: cs)).withFns fns) stack 20736 F) :=
  widen (ps₁ := [("seed", .array false .u8 64), ("ek", .array true .u8 1568), ("dk", .array true .u8 11368)])
    (n := 2592) (n' := 6144) hd hst (by decide) (by decide) (by all_arrays) (by decide) h
    (fun _ _ hp => hp) (fun _ _ _ _ hf => hf)
    (fun vs m m' r hl hp ht => by
      obtain ⟨a, b, c, d, rfl⟩ := Scrubbed.vs4 hl
      exact ⟨hp.1, wiped_tail (by decide) hp.2 ht⟩) hsat

/-- `decapsMatrix1024Contract`'s proof, with all of the function's `scratch`: its first 20736 bytes
zero on return, the others unchanged. -/
theorem decapsMatrix1024_widen (hd : 16 * c.aarch64Depth ≤ stack) (hst : stack < 2 ^ 64)
    (h : (∃ s, (decapsMatrix1024Contract ((abi.withConsts (c₀ :: cs)).withFns fns) stack).pre s) →
      Verified target c (decapsMatrix1024Contract ((abi.withConsts (c₀ :: cs)).withFns fns) stack))
    (hsat : ∃ s, (Scrubbed.decapsMatrix1024Contract ((abi.withConsts (c₀ :: cs)).withFns fns) stack 20736).pre s) :
    Verified target c (Scrubbed.decapsMatrix1024Contract ((abi.withConsts (c₀ :: cs)).withFns fns) stack 20736) :=
  widen (ps₁ := [("dk", .array false .u8 11368), ("ct", .array false .u8 1568), ("key", .array true .u8 32)])
    (n := 2592) (n' := 6144) hd hst (by decide) (by decide) (by all_arrays) (by decide) h
    (fun _ _ hp => hp) (fun _ _ _ _ hf => hf)
    (fun vs m m' r hl hp ht => by
      obtain ⟨a, b, c, d, rfl⟩ := Scrubbed.vs4 hl
      exact ⟨hp.1, wiped_tail (by decide) hp.2 ht⟩) hsat

end

end VG.Proof.MlKem.AArch64.Short
