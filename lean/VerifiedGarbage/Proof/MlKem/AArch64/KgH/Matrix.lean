module

public import VerifiedGarbage.Proof.MlKem.AArch64.KgH.Final
public import VerifiedGarbage.Impl.MlKem.AArch64.Matrix
public import VerifiedGarbage.Proof.MlKem.MatrixRead
public import VerifiedGarbage.Proof.MlKem.MatrixWiden
import VerifiedGarbage.Proof.MlDsa.AArch64.PreparedKey.Copy
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.AArch64.VectorCaller
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.PairTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.BeginTiming
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.AArch64.DepthFill
import VerifiedGarbage.TCB.Axioms
import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.ShapesCorrect
meta import VerifiedGarbage.Proof.MlKem.AArch64.KgH.Final
meta import VerifiedGarbage.Impl.MlKem.AArch64.Matrix
meta import VerifiedGarbage.Proof.MlKem.MatrixRead
meta import VerifiedGarbage.Proof.MlKem.MatrixWiden
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.TCB.Axioms
meta import VerifiedGarbage.Proof.Framework.AArch64.VectorCaller

/-!
# ML-KEM on AArch64: key generation keeping `Â` after the key

`Kem16P.keyGenM` (`Impl/MlKem/AArch64/Matrix.lean`) is key generation with
`keepMat` before the epilogue. Its contract, `keyGenAArch64M`, is
`keyGenAArch64S`'s with `dk` followed by the `512 k² + 8` bytes of `Â` and
the flag, and these bytes on return (`matKeptF`): `Â` and the flag where
every `SampleNTT` succeeded within 280 iterations, those on entry otherwise.

Key generation up to the epilogue is proven on `dk` without them
(`using_correctWith`), so it runs from the state narrowed to the key
(`narrowK`) and changes no byte after it (`wp_narrowSp`). `keepMat` copies
each entry of `Â` from `scratch`, where key generation leaves it
(`Copied`), and sets the flag (`keepMat_ok`); the epilogue then runs on the
narrowed state again.
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.KeyGen

open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KG VG.Proof.MlKem.AArch64
open VG.Proof.MlKem.AArch64.Optimized
open VG.Proof.MlKem.AArch64.Hybrid (TStk entryContractS entryS_tables entryS_symbols frame)
open VG.Proof.MlKem (matOk matKept matKeptF polyIsW16_of_bytesAt bytesAt_writeW_flag bytesAt_matrixBytes)
open VG.Spec.Sha3 (bytesAt)
open VG.Spec.MlKem (matrixFlag sampleNTT zero)

variable {P : KemLay}

/-- The bytes after the key: `Â`, `512 k²` bytes, and the flag. -/
abbrev mLen (P : KemLay) : Nat := 512 * P.k * P.k + 8

/-- The arguments' lengths, with `dk` followed by `Â` and the flag. -/
def kLM (P : KemLay) : Nat → Nat
  | 0 => 64
  | 1 => P.ekLen
  | 2 => P.dkLen + mLen P
  | _ => P.scl

/-- `keyGenAArch64S` with `dk` followed by `Â` and the flag, and the bytes
there on return. -/
def keyGenAArch64M (P : KemLay) : Contract AArch64.isa where
  pre s :=
    let seed : Region := ⟨s.gpr .x0, 64⟩
    let ek : Region := ⟨s.gpr .x1, P.ekLen⟩
    let dk : Region := ⟨s.gpr .x2, P.dkLen + mLen P⟩
    let scratch : Region := ⟨s.gpr .x3, P.scl⟩
    let stack : Region := ⟨s.sp - 128, 128⟩
    s.rd = [seed] ∧ s.wr = [ek, dk, scratch] ∧ seed.Disjoint ek ∧ seed.Disjoint dk ∧
    seed.Disjoint scratch ∧ ek.Disjoint dk ∧ ek.Disjoint scratch ∧ dk.Disjoint scratch ∧
    128 ≤ s.sp.toNat ∧ stack.Disjoint seed ∧ stack.Disjoint ek ∧ stack.Disjoint dk ∧
    stack.Disjoint scratch
  post s s' := (keyGenAArch64 P).post s s' ∧
    bytesAt s'.mem (s.gpr .x2 + BitVec.ofNat 64 P.dkLen) (mLen P) =
      matKeptF P.k (rhoK P s) (bytesAt s.mem (s.gpr .x2 + BitVec.ofNat 64 P.dkLen) (mLen P))
  pub := (keyGenAArch64 P).pub

/-- The arguments of `keyGenAArch64M`, with `dk` followed by `Â` and the flag. -/
structure WideM (P : KemLay) (s : State) : Prop where
  args : Args (kA s) (kLM P) 4 s.sp
  stk : ∀ b < 4, (frame s.sp).Disjoint ⟨kA s b, kLM P b⟩

theorem preM_wide (hP : P.Wf) (hl : P.dkLen + mLen P ≤ 65536) {s : State} (h : (keyGenAArch64M P).pre s) :
    WideM P s := by
  obtain ⟨-, -, d01, d02, d03, d12, d13, d23, -, k0, k1, k2, k3⟩ := h
  have sub : Region.Sub ⟨s.sp - 64, 64⟩ (frame s.sp) := below_sub (by decide) (by decide)
  have stk : ∀ b < 4, (frame s.sp).Disjoint ⟨kA s b, kLM P b⟩ := fun b hb => by
    rcases (by omega_using [hb] : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl
    exacts [k0, k1, k2, k3]
  refine ⟨⟨fun b hb c hc hbc => ?_, fun b hb => ?_, fun b hb => (stk b hb).sub_left sub⟩, stk⟩
  · have e : ∀ {x y : Region}, x.Disjoint y → y.Disjoint x := fun h => h.symm
    rcases (by omega_using [hb] : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega_using [hc] : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
    simp only [kA, kLM] <;>
    first | exact absurd rfl hbc | with_reducible assumption | exact e ‹_›
  · rcases (by omega_using [hb] : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl
    · simp only [kLM]; decide
    · exact kL_le hP 1
    · exact hl
    · exact kL_le hP 3

/-! ## Narrowing to the key -/

/-- `s` permitted to write `dk` without the bytes after the key. -/
def narrowK (P : KemLay) (s : State) : State :=
  s.withRegions s.rd [⟨s.gpr .x1, P.ekLen⟩, ⟨s.gpr .x2, P.dkLen⟩, ⟨s.gpr .x3, P.scl⟩]

theorem dk_sub (P : KemLay) (s : State) :
    Region.Sub ⟨s.gpr .x2, P.dkLen⟩ ⟨s.gpr .x2, P.dkLen + mLen P⟩ :=
  Region.sub_prefix (Nat.le_add_right _ _)

theorem preM_narrow {s : State} (h : (keyGenAArch64M P).pre s) : (keyGenAArch64S P).pre (narrowK P s) := by
  obtain ⟨rd, -, d01, d02, d03, d12, d13, d23, sp128, k0, k1, k2, k3⟩ := h
  have sub := dk_sub P s
  exact ⟨rd, rfl, d01, d02.sub_right sub, d03, d12.sub_right sub, d13, d23.sub_left sub, sp128, k0, k1,
    k2.sub_right sub, k3⟩

theorem entryM_narrow {s : State} (h : (entryContractS (keyGenAArch64M P)).pre s) :
    (entryContractS (keyGenAArch64S P)).pre (narrowK P s) := by
  refine ⟨preM_narrow h.1, h.2.1, h.2.2.1, fun t ht => ⟨(h.2.2.2.1 t ht).1, fun r hr => ?_,
    (h.2.2.2.1 t ht).2.2⟩, h.2.2.2.2⟩
  have hwr : s.wr = [⟨s.gpr .x1, P.ekLen⟩, ⟨s.gpr .x2, P.dkLen + mLen P⟩, ⟨s.gpr .x3, P.scl⟩] := h.1.2.1
  have hd := (h.2.2.2.1 t ht).2.1
  rw [hwr] at hd
  simp only [narrowK, State.withRegions_wr, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact hd _ (List.mem_cons_self ..)
  · exact (hd _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).sub_right (dk_sub P s)
  · exact hd _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

/-- Code proven from `s` with its permissions narrowed to `r` and `w` runs
from `s`, to a state with the permissions of `s` that differs from it in
memory only within `w` and the frames of the code's calls. -/
theorem wp_narrowSp {c : Prog isa} {s : State} {r w : List Region} {Q₀ Q : State → Prop}
    (h : WP isa c (s.withRegions r w) Q₀) (hc : Covers (r ++ w) (s.rd ++ s.wr)) (hw : Covers w s.wr)
    (hd : 16 * c.aarch64Depth < 2 ^ 64)
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → Frame (w ++ [below s.sp (16 * c.aarch64Depth)]) s.mem s'.mem →
      Q₀ (s'.withRegions r w) → Q s') : WP isa c s Q := by
  obtain ⟨t, s₁, he, hq⟩ := h
  obtain ⟨he', e⟩ := regionModel.inline (s := s) (r := r) (w := w) he hc hw
  refine ⟨t, _, he', hQ _ rfl rfl (Exec.frameSp he hd) ?_⟩
  show Q₀ (regionModel.withRegions (regionModel.withRegions s₁ (regionModel.rd s) (regionModel.wr s)) r w)
  rw [e]
  exact hq

/-! ## `keepMat` -/

/-- What `keepMat` needs of the layout: `Â` within `scratch`, at least one
entry, and the flag's offset fits a store. -/
structure MatFit (P : KemLay) : Prop where
  ah : AH + 1024 * (P.k * P.k) ≤ P.scl
  k1 : 1 ≤ P.k * P.k
  fl : (P.dkLen + 512 * P.k * P.k) % 8 = 0 ∧ P.dkLen + 512 * P.k * P.k < 4096 * 8

/-- The bytes after the key in `dk`. -/
abbrev tailR (P : KemLay) (s₀ : State) : Region := R (kA s₀) 2 P.dkLen (mLen P)

/-- After `keepMat` from `u`: the bytes after the key, `Â` and the flag where
every `SampleNTT` succeeded, as they were otherwise. -/
structure KM (P : KemLay) (s₀ : State) (ρ : List Byte) (u v : State) : Prop where
  keep : Keep [.x0, .x1, .x2, .x3] u v
  frame : Frame [tailR P s₀] u.mem v.mem
  tail : bytesAt v.mem (kA s₀ 2 + BitVec.ofNat 64 P.dkLen) (mLen P) =
    if matOk P.k ρ then matKept P.k ρ else bytesAt u.mem (kA s₀ 2 + BitVec.ofNat 64 P.dkLen) (mLen P)

theorem len_lt {s₀ : State} (hA : Args (kA s₀) (kLM P) 4 s₀.sp) {b : Nat} (hb : b < 4) : kLM P b < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (hA.len b hb) (by decide)

section
variable {s₀ u : State} {ρ : List Byte} (hF : MatFit P) (hA : Args (kA s₀) (kLM P) 4 s₀.sp)
  (hx27 : u.gpr .x3 = kA s₀ 2) (hx28 : u.gpr .x27 = kA s₀ 3)
  (hdk : (⟨kA s₀ 2, kLM P 2⟩ : Region) ∈ u.wr) (hsc : (⟨kA s₀ 3, kLM P 3⟩ : Region) ∈ u.wr)
include hF hA hx27 hx28 hdk hsc

/-- The copies of the first `i` entries of `Â`. -/
def Copies (P : KemLay) (s₀ u : State) (i : Nat) (v : State) : Prop :=
  Keep [.x0, .x1, .x2] u v ∧ Frame [tailR P s₀] u.mem v.mem ∧
    ∀ e < i, bytesAt v.mem (kA s₀ 2 + BitVec.ofNat 64 (P.dkLen + 512 * e)) 512 =
      bytesAt u.mem (kA s₀ 3 + BitVec.ofNat 64 (AH + 1024 * e)) 512

/-- Entry `i` of `Â`, from `scratch` to after the key. -/
theorem copyE_ok {i : Nat} (hi : i < P.k * P.k) (v : State) (hv : Copies P s₀ u i v) :
    WP isa (Impl.MlDsa.AArch64.PreparedKey.copy (.x3, P.dkLen + 512 * i) (.x27, AH + 1024 * i) 512) v
      (Copies P s₀ u (i + 1)) := by
  obtain ⟨hk, hf, hb⟩ := hv
  have e27 : v.gpr .x3 = kA s₀ 2 := by rw [hk.get .x3, hx27]
  have e28 : v.gpr .x27 = kA s₀ 3 := by rw [hk.get .x27, hx28]
  have hah := hF.ah
  obtain hi' : 1024 * i + 1024 ≤ 1024 * (P.k * P.k) := by omega_using [hi]
  have ld : P.dkLen + 512 * i + 512 ≤ kLM P 2 := by
    simp only [kLM, mLen]
    have := Nat.mul_le_mul_left 512 hi
    rw [← Nat.mul_assoc] at this
    omega_using [this]
  have ls : AH + 1024 * i + 512 ≤ kLM P 3 := by simp only [kLM]; omega_using [hi', hah]
  have h := VG.Proof.MlDsa.AArch64.PreparedKey.copy_core' (dst := (.x3, P.dkLen + 512 * i))
    (src := (.x27, AH + 1024 * i)) (n := 32) (by decide) (by decide) (by simp) (by simp) (by simp) v
    (by
      show InRegions _ (v.gpr .x27 + BitVec.ofNat 64 (AH + 1024 * i)) _
      rw [e28, hk.wr]
      exact ⟨_, List.mem_append_right _ hsc, contains_off ls (len_lt hA (by decide))⟩)
    (by
      show InRegions _ (v.gpr .x3 + BitVec.ofNat 64 (P.dkLen + 512 * i)) _
      rw [e27, hk.wr]
      exact ⟨_, hdk, contains_off ld (len_lt hA (by decide))⟩)
    (by
      show Region.Disjoint ⟨v.gpr .x27 + BitVec.ofNat 64 (AH + 1024 * i), _⟩
        ⟨v.gpr .x3 + BitVec.ofNat 64 (P.dkLen + 512 * i), _⟩
      rw [e27, e28]
      exact hA.rdisj (b₁ := 3) (b₂ := 2) (by decide) (by decide) ls ld (.inl (by decide)))
  refine WP.mono h fun v' ⟨hb', hf', hk'⟩ => ?_
  simp only [VG.Proof.MlDsa.AArch64.pa, e27, e28] at hb' hf'
  have hsub : Region.Sub (R (kA s₀) 2 (P.dkLen + 512 * i) 512) (tailR P s₀) :=
    R.sub2 (Nat.le_add_right _ _) (by
      simp only [mLen]
      have := Nat.mul_le_mul_left 512 hi
      rw [← Nat.mul_assoc] at this
      omega_using [this])
  refine ⟨(hk.trans hk').mono, hf.trans (hf'.sub fun r hr => ⟨_, List.mem_singleton_self _, by
    rw [List.mem_singleton.mp hr]; exact hsub⟩), fun e he => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
  · obtain he' : 1024 * e + 1024 ≤ 1024 * (P.k * P.k) := by omega_using [he, hi]
    rw [bytesAt_frame hf' (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact hA.rdisj (b₁ := 2) (b₂ := 2) (by decide) (by decide)
        (Nat.le_trans (by omega_using [he]) ld) ld (.inr (.inl (by omega_using [he])))) (by decide)]
    exact hb e he
  · refine hb'.trans (bytesAt_frame hf (fun r hr => ?_) (by decide))
    rw [List.mem_singleton.mp hr]
    exact hA.rdisj (b₁ := 3) (b₂ := 2) (by decide) (by decide) ls (by simp only [kLM]; exact Nat.le_refl _)
      (.inl (by decide))
/-- `keepMat`: where every `SampleNTT` succeeded (`x24` is 1), each entry of
`Â` from `scratch` to after the key, and the flag after them. -/
theorem keepMat_ok
    (hx24 : u.gpr .x24 = if matOk P.k ρ then 1 else 0)
    (hent : matOk P.k ρ → ∀ e < P.k * P.k, PolyIsW 16 u.mem (kA s₀ 3 + BitVec.ofNat 64 (AH + 1024 * e))
      ((sampleNTT 280 (matSeed ρ (e / P.k) (e % P.k))).getD zero)) :
    WP isa (Kem16P.keepMatAt P) u (KM P s₀ ρ u) := by
  unfold Kem16P.keepMatAt
  refine WP.ite _ (eval_zero u .x24) (fun hb => ?_) (fun hb => ?_)
  · have ho : ¬ matOk P.k ρ := fun ho => by
      rw [hx24, ite_eq_left ho] at hb; exact absurd hb (by decide)
    exact wp_nil ⟨Keep.refl _ _, Frame.refl _ _, by rw [ite_eq_right ho]⟩
  have ho : matOk P.k ρ := Classical.byContradiction fun ho => by
    rw [hx24, ite_eq_right ho] at hb; exact absurd hb (by decide)
  have h1 : u.gpr .x24 = 1 := by rw [hx24, ite_eq_left ho]
  refine WP.seq (WP.mono (WPs.seqs (map_range_ne_nil hF.k1 _)
    (WPs.range (I := Copies P s₀ u) (fun i hi v hv => copyE_ok hF hA hx27 hx28 hdk hsc hi v hv)
      ⟨Keep.refl _ _, Frame.refl _ _, fun e he => absurd he (Nat.not_lt_zero e)⟩)) fun v ⟨hk, hf, hb⟩ => ?_)
  have e27 : v.gpr .x3 = kA s₀ 2 := by rw [hk.get .x3, hx27]
  have e24 : v.gpr .x24 = BitVec.ofNat 64 1 := by rw [hk.get .x24, h1]; rfl
  have ld : P.dkLen + 512 * P.k * P.k + 8 ≤ kLM P 2 := by simp only [kLM, mLen]; omega_using []
  have hl := len_lt hA (b := 2) (by decide)
  refine wp_strx (a := kA s₀ 2 + BitVec.ofNat 64 (P.dkLen + 512 * P.k * P.k)) hF.fl (by rw [e27])
    (by rw [hk.wr]; exact ⟨_, hdk, contains_off ld hl⟩) fun w hw => wp_nil ?_
  rw [e24] at hw
  have hfa : Frame [⟨kA s₀ 2 + BitVec.ofNat 64 (P.dkLen + 512 * P.k * P.k), 8⟩] v.mem w.mem := by
    rw [hw.mem]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _
      (by simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero]; decide)
  refine ⟨(hk.trans hw.keep).mono, hf.trans (hfa.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      rw [List.mem_singleton.mp hr]
      exact R.sub2 (A := kA s₀) (b := 2) (Nat.le_add_right _ _) (by simp only [mLen]; omega_using [])⟩), ?_⟩
  have h₁ : bytesAt w.mem (kA s₀ 2 + BitVec.ofNat 64 P.dkLen) (512 * P.k * P.k) =
      bytesAt v.mem (kA s₀ 2 + BitVec.ofNat 64 P.dkLen) (512 * P.k * P.k) :=
    bytesAt_frame hfa (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact hA.rdisj (b₁ := 2) (b₂ := 2) (o₂ := P.dkLen + 512 * P.k * P.k) (l₂ := 8) (by decide) (by decide)
        (by simp only [kLM, mLen]; omega_using []) ld (.inr (.inl (Nat.le_refl _))))
      (by omega_using [ld, hl])
  have h₂ : bytesAt w.mem (kA s₀ 2 + BitVec.ofNat 64 (P.dkLen + 512 * P.k * P.k)) 8 = matrixFlag := by
    rw [hw.mem]; exact bytesAt_writeW_flag _ _
  rw [ite_eq_left ho, show mLen P = 512 * P.k * P.k + 8 from rfl, bytesAt_add, ptr_add, h₁, h₂, matKept,
    bytesAt_matrixBytes (a := fun i j => (sampleNTT 280 (matSeed ρ i j)).getD zero) fun e he => by
      rw [ptr_add]; exact polyIsW16_of_bytesAt (hent ho e he) (hb e he)]
end

/-- `keepMat`: `dk`'s pointer from `scratch` (`DK`) into `x3`, then `keepMatAt`. -/
theorem keepMatL_ok {s₀ u : State} {ρ : List Byte} (hF : MatFit P) (hA : Args (kA s₀) (kLM P) 4 s₀.sp)
    (hx27 : u.gpr .x27 = kA s₀ 3) (hdkm : u.mem.readW (kA s₀ 3 + BitVec.ofNat 64 (DK P)) 64 = kA s₀ 2)
    (hal : DK P % 8 = 0 ∧ DK P < 4096 * 8) (hdl : DK P + 8 ≤ kLM P 3)
    (hdk : (⟨kA s₀ 2, kLM P 2⟩ : Region) ∈ u.wr) (hsc : (⟨kA s₀ 3, kLM P 3⟩ : Region) ∈ u.wr)
    (hx24 : u.gpr .x24 = if matOk P.k ρ then 1 else 0)
    (hent : matOk P.k ρ → ∀ e < P.k * P.k, PolyIsW 16 u.mem (kA s₀ 3 + BitVec.ofNat 64 (AH + 1024 * e))
      ((sampleNTT 280 (matSeed ρ (e / P.k) (e % P.k))).getD zero)) :
    WP isa (Kem16P.keepMat P) u (KM P s₀ ρ u) := by
  unfold Kem16P.keepMat
  refine WP.seq (wp_ldrx (a := kA s₀ 3 + BitVec.ofNat 64 (DK P)) hal (by rw [hx27])
    ⟨_, List.mem_append_right _ hsc, contains_off hdl (len_lt hA (by decide))⟩ fun u₁ h₁ e₁ => wp_nil ?_)
  have hm : u₁.mem = u.mem := h₁.mem
  refine WP.mono (keepMat_ok hF hA (u := u₁) (by rw [e₁, hdkm]) (by rw [h₁.get .x27 (by decide), hx27])
    (by rw [h₁.wr]; exact hdk) (by rw [h₁.wr]; exact hsc) (by rw [h₁.get .x24 (by decide), hx24])
    (by rw [hm]; exact hent)) fun v hv => ⟨(h₁.keep.trans hv.keep).mono (by simp), by rw [← hm]; exact hv.frame,
      by rw [hv.tail, hm]⟩

/-! ## Key generation keeping `Â` -/

/-- The writable regions narrowed to the key. -/
abbrev wK (P : KemLay) (s : State) : List Region :=
  [⟨s.gpr .x1, P.ekLen⟩, ⟨s.gpr .x2, P.dkLen⟩, ⟨s.gpr .x3, P.scl⟩]

theorem covK {s : State}
    (hwr : s.wr = [⟨s.gpr .x1, P.ekLen⟩, ⟨s.gpr .x2, P.dkLen + mLen P⟩, ⟨s.gpr .x3, P.scl⟩]) :
    Covers (wK P s) s.wr := by
  rw [hwr]
  refine Covers.of_sub fun r hr => ?_
  simp only [wK, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨_, List.mem_cons_self .., 0, (ptr_zero _).symm, Nat.le_of_eq (Nat.zero_add _)⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), 0, (ptr_zero _).symm,
      by rw [Nat.zero_add]; exact Nat.le_add_right _ _⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), 0, (ptr_zero _).symm,
      Nat.le_of_eq (Nat.zero_add _)⟩

/-- Key generation up to `keepMat`, on `dk` narrowed to the key. -/
theorem runK {sha3 : Impl.Sha3.AArch64.PairKernel} (v : Proof.Sha3.AArch64.Permutation) (hash : FixedHash.HashFn)
    (hG : FixedHash.HashCorrect hash v.callee.name .x27 ST WK 72 6
      [⟨.x25,0,32⟩,⟨.x27,BK,1⟩] [⟨.x27,SB,32⟩,⟨.x27,SG,32⟩])
    (hw : P.Wf) (hr : Noise.Room P) (hk3 : 3 ≤ P.k)
    (depthA : (FixedHashCallers.kgAUsing hash P).aarch64Depth ≤ 4)
    (depthP : (Impl.MlKem.AArch64.Kem16P.kgPre sha3 P).aarch64Depth ≤ 4)
    {s : State} (h : (entryContractS (keyGenAArch64M P)).pre s) (hd : Proof.Sha3.AArch64.D8 v.callee.name s) :
    WP isa (Kem16P.keyGenWith sha3 hash P (Kem16.kgTailWith v.callee P [Kem16.dkTo10 P, .block (Kem16.kgFin P)]))
      (narrowK P s) fun u => ∃ sB, BInvW true P (narrowK P s) (P.k * P.k) sB ∧
        Copied P (narrowK P s) sB.mem (sB.gpr .x24) u := by
  have hn := entryM_narrow h
  have ss := preKS hn.1
  have ts := entryS_tables hn
  have hp : Pre P (narrowK P s) := keygen_unstrip (pre_of hw ss.1)
  exact using_correctWith v hash hG hp ⟨ss.2.1, ss.2.2⟩ hr hk3 ts.1 ts.2 depthA depthP hd fun sB hIL d =>
    tail_okWith v hp hIL d fun u hu => by
      simp only [WPs]
      unfold Kem16.dkTo10
      exact ldDK_ok hp hu.kb (t := .x10) (by decide) (is := []) fun u' kb' o' e' => wp_nil
        (WP.mono (fin_ok hp (hu.reg hp kb' o'.mem (o'.get .x24 (by decide))) e') fun _ hc => ⟨sB, hIL.b, hc⟩)

/-- **Key generation keeping `Â` after the key**: key generation on `dk`
narrowed to the key, `keepMat`, and the epilogue. -/
theorem keyGenM_correct {sha3 : Impl.Sha3.AArch64.PairKernel} (v : Proof.Sha3.AArch64.Permutation) (hash : FixedHash.HashFn)
    (hG : FixedHash.HashCorrect hash v.callee.name .x27 ST WK 72 6
      [⟨.x25,0,32⟩,⟨.x27,BK,1⟩] [⟨.x27,SB,32⟩,⟨.x27,SG,32⟩])
    (hw : P.Wf) (hl : P.dkLen + mLen P ≤ 65536) (hF : MatFit P) (hr : Noise.Room P) (hk3 : 3 ≤ P.k)
    (depthA : (FixedHashCallers.kgAUsing hash P).aarch64Depth ≤ 4)
    (depthP : (Impl.MlKem.AArch64.Kem16P.kgPre sha3 P).aarch64Depth ≤ 4)
    (hdep : 16 * (Kem16P.keyGenWith sha3 hash P
      (Kem16.kgTailWith v.callee P [Kem16.dkTo10 P, .block (Kem16.kgFin P)])).aarch64Depth ≤ 128)
    {s : State} (h : (entryContractS (keyGenAArch64M P)).pre s) (hd : Proof.Sha3.AArch64.D8 v.callee.name s) :
    WP isa (Kem16P.keyGenM sha3 hash v.callee P) s fun t => abiPreserved s t ∧ (keyGenAArch64M P).post s t := by
  have hn := entryM_narrow h
  have hp : Pre P (narrowK P s) := keygen_unstrip (pre_of hw (preKS hn.1).1)
  have hW0 := preM_wide hw hl h.1
  have hW : WideM P s := ⟨hW0.args, hW0.stk⟩
  have hwr : s.wr = [⟨s.gpr .x1, P.ekLen⟩, ⟨s.gpr .x2, P.dkLen + mLen P⟩, ⟨s.gpr .x3, P.scl⟩] := h.1.2.1
  have hcw : Covers (wK P s) s.wr := covK hwr
  have run := runK v hash hG hw hr hk3 depthA depthP h hd
  unfold Kem16P.keyGenM
  refine WP.seq (wp_narrowSp (r := s.rd) (w := wK P s) run (Covers.append (Covers.refl _) hcw) hcw
    (Nat.lt_of_le_of_lt hdep (by decide)) fun s' hrd hwr' hf ⟨sB, hB, hC⟩ => ?_)
  have hdk : (⟨kA s 2, kLM P 2⟩ : Region) ∈ s'.wr := by
    rw [hwr', hwr]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hsc : (⟨kA s 3, kLM P 3⟩ : Region) ∈ s'.wr := by
    rw [hwr', hwr]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hx24 : s'.gpr .x24 = if matOk P.k (rhoK P (narrowK P s)) then 1 else 0 := by
    rw [show s'.gpr .x24 = sB.gpr .x24 from hC.tl.c.x24, hB.acc]
    by_cases ho : matOk P.k (rhoK P (narrowK P s))
    · rw [ite_eq_left (show allOk P (narrowK P s) (P.k * P.k) from ho), ite_eq_left ho]
    · rw [ite_eq_right (show ¬ allOk P (narrowK P s) (P.k * P.k) from ho), ite_eq_right ho]
  have hent : matOk P.k (rhoK P (narrowK P s)) → ∀ e < P.k * P.k,
      PolyIsW 16 s'.mem (kA s 3 + BitVec.ofNat 64 (AH + 1024 * e))
        ((sampleNTT 280 (matSeed (rhoK P (narrowK P s)) (e / P.k) (e % P.k))).getD zero) := fun ho e he => by
    obtain ⟨hred, hpa⟩ := hC.tl.c.ahat e he
    refine ⟨hred, ?_⟩
    rcases hB.res e he with hs | hs
    · exact absurd (ho e he) (by rw [hs]; decide)
    · rw [hs, Option.getD_some]; exact hpa
  refine WP.seq (WP.mono (keepMatL_ok (s₀ := s) (u := s') hF hW.args (show s'.gpr .x27 = kA s 3 from hC.kb.x27)
    (by have := hC.kb.dk; rw [hC.kb.x27] at this; exact this) (by have := hp.wf; simp only [DK]; lom)
    (by have := hp.wf; simp only [DK, kLM]; lom) hdk hsc hx24 hent) fun w hv => ?_)
  have hcw' : Covers (wK P s) w.wr := by rw [hv.keep.wr, hwr']; exact hcw
  have hcr : Covers (s.rd ++ wK P s) (w.rd ++ w.wr) :=
    Covers.append (by rw [hv.keep.rd, hrd]; exact Covers.refl _) hcw'
  have kbw : KB P (narrowK P s) (w.withRegions s.rd (wK P s)) :=
    hC.kb.frame (s' := w.withRegions s.rd (wK P s)) ⟨hv.keep.gpr, rfl, rfl, hv.keep.sp, hv.keep.vcs⟩ hv.frame
      (by decide) fun r hr => by
        rw [List.mem_singleton.mp hr]
        exact ⟨hW.args.rdisj (b₁ := 3) (b₂ := 2) (by decide) (by decide) hp.sv (Nat.le_refl _) (.inl (by decide)),
          hW.args.rdisj (b₁ := 0) (b₂ := 2) (by decide) (by decide) (Nat.le_refl 64) (Nat.le_refl _)
            (.inl (by decide))⟩
  refine regionModel.wp_narrow (r := s.rd) (w := wK P s) (restore_ok hp kbw) hcr
    hcw' rfl (.inl rfl) fun _ u' _ _ _ _ ⟨hab, hx0, hm⟩ => ?_
  have hm' : u'.mem = w.mem := hm
  have l1 := len_lt hW.args (b := 1) (by decide)
  have l2 := len_lt hW.args (b := 2) (by decide)
  have ek : bytesAt w.mem (kA s 1 + BitVec.ofNat 64 0) P.ekLen = bytesAt s'.mem (kA s 1 + BitVec.ofNat 64 0) P.ekLen :=
    bytesAt_frame hv.frame (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact hW.args.rdisj (b₁ := 1) (b₂ := 2) (by decide) (by decide) (by simp only [kLM, Nat.zero_add]; exact Nat.le_refl _)
        (Nat.le_refl _) (.inl (by decide))) (Nat.le_of_lt l1)
  have dk : bytesAt w.mem (kA s 2 + BitVec.ofNat 64 0) P.dkLen = bytesAt s'.mem (kA s 2 + BitVec.ofNat 64 0) P.dkLen :=
    bytesAt_frame hv.frame (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact hW.args.rdisj (b₁ := 2) (b₂ := 2) (by decide) (by decide)
        (by simp only [kLM, Nat.zero_add]; exact Nat.le_add_right _ _) (Nat.le_refl _)
        (.inr (.inl (Nat.le_of_eq (Nat.zero_add _))))) (by simp only [kLM] at l2; omega_using [l2])
  rw [ptr_zero] at ek
  rw [ptr_zero] at dk
  have t0 : bytesAt s'.mem (kA s 2 + BitVec.ofNat 64 P.dkLen) (mLen P) =
      bytesAt s.mem (kA s 2 + BitVec.ofNat 64 P.dkLen) (mLen P) :=
    bytesAt_frame hf (fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · simp only [wK, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · have := hW.args.rdisj (b₁ := 2) (b₂ := 1) (o₂ := 0) (by decide) (by decide) (Nat.le_refl _)
            (by simp only [kLM, Nat.zero_add]; exact Nat.le_refl _) (.inl (by decide))
          simp only [R, ptr_zero] at this; exact this
        · have := hW.args.rdisj (b₁ := 2) (b₂ := 2) (o₂ := 0) (l₂ := P.dkLen) (by decide) (by decide) (Nat.le_refl _)
            (by simp only [kLM, Nat.zero_add]; exact Nat.le_add_right _ _) (.inr (.inr (Nat.le_of_eq (Nat.zero_add _))))
          simp only [R, ptr_zero] at this; exact this
        · have := hW.args.rdisj (b₁ := 2) (b₂ := 3) (o₂ := 0) (by decide) (by decide) (Nat.le_refl _)
            (by simp only [kLM, Nat.zero_add]; exact Nat.le_refl _) (.inl (by decide))
          simp only [R, ptr_zero] at this; exact this
      · rw [List.mem_singleton.mp hr]
        exact (((hW.stk 2 (by decide)).sub_left (below_sub hdep (by decide))).sub_right
          (R.sub (A := kA s) (b := 2) (Nat.le_refl _))).symm)
      (by simp only [kLM] at l2; omega_using [l2])
  have hd0 : DoneW P (narrowK P s) sB.mem (sB.gpr .x24) (u'.withRegions s.rd (wK P s)) :=
    ⟨hab, show u'.gpr .x0 = sB.gpr .x24 by
      rw [show u'.gpr .x0 = w.gpr .x24 from hx0, hv.keep.get .x24 (by decide)]; exact hC.tl.c.x24,
      show bytesAt u'.mem (kA s 1) P.ekLen = _ by rw [hm', ek]; exact hC.ek,
      show bytesAt u'.mem (kA s 2) P.dkLen = _ by rw [hm', dk]; exact hC.dk⟩
  have hpo := post_ofW hB hd0
  refine ⟨hab, hpo, ?_⟩
  show bytesAt u'.mem (kA s 2 + BitVec.ofNat 64 P.dkLen) (mLen P) =
    matKeptF P.k (rhoK P (narrowK P s)) (bytesAt s.mem (kA s 2 + BitVec.ofNat 64 P.dkLen) (mLen P))
  rw [hm', hv.tail, t0]
  rfl

/-! ## Constant time -/

/-- The run up to `keepMat` from a state of the contract, as from the state
narrowed to the key. -/
theorem runK_exec {sha3 : Impl.Sha3.AArch64.PairKernel} (v : Proof.Sha3.AArch64.Permutation) (hash : FixedHash.HashFn)
    (hG : FixedHash.HashCorrect hash v.callee.name .x27 ST WK 72 6
      [⟨.x25,0,32⟩,⟨.x27,BK,1⟩] [⟨.x27,SB,32⟩,⟨.x27,SG,32⟩])
    (hw : P.Wf) (hr : Noise.Room P) (hk3 : 3 ≤ P.k)
    (depthA : (FixedHashCallers.kgAUsing hash P).aarch64Depth ≤ 4)
    (depthP : (Impl.MlKem.AArch64.Kem16P.kgPre sha3 P).aarch64Depth ≤ 4)
    {s : State} (h : (entryContractS (keyGenAArch64M P)).pre s) (hd : Proof.Sha3.AArch64.D8 v.callee.name s)
    {tr : List Leak} {sA : State}
    (e : Exec isa (Kem16P.keyGenWith sha3 hash P (Kem16.kgTailWith v.callee P [Kem16.dkTo10 P, .block (Kem16.kgFin P)]))
      s tr sA) :
    ∃ s₁, Exec isa (Kem16P.keyGenWith sha3 hash P (Kem16.kgTailWith v.callee P [Kem16.dkTo10 P, .block (Kem16.kgFin P)]))
      (narrowK P s) tr s₁ ∧ sA.gpr = s₁.gpr ∧ sA.sp = s₁.sp ∧ sA.mem = s₁.mem ∧ sA.syms = s₁.syms ∧
      ∃ sB, BInvW true P (narrowK P s) (P.k * P.k) sB ∧ Copied P (narrowK P s) sB.mem (sB.gpr .x24) s₁ := by
  obtain ⟨t₁, s₁, e₁, q₁⟩ := runK v hash hG hw hr hk3 depthA depthP h hd
  have hwr : s.wr = [⟨s.gpr .x1, P.ekLen⟩, ⟨s.gpr .x2, P.dkLen + mLen P⟩, ⟨s.gpr .x3, P.scl⟩] := h.1.2.1
  have hcw := covK hwr
  obtain ⟨e₁', -⟩ := regionModel.inline (s := s) (r := s.rd) (w := wK P s) e₁ (Covers.append (Covers.refl _) hcw) hcw
  obtain ⟨rfl, rfl⟩ := Exec.det e e₁'
  exact ⟨s₁, e₁, rfl, rfl, rfl, rfl, q₁⟩

theorem keyGenM_ct {sha3 : Impl.Sha3.AArch64.PairKernel} (v : Proof.Sha3.AArch64.Permutation) (hash : FixedHash.HashFn)
    (hG : FixedHash.HashCorrect hash v.callee.name .x27 ST WK 72 6
      [⟨.x25,0,32⟩,⟨.x27,BK,1⟩] [⟨.x27,SB,32⟩,⟨.x27,SG,32⟩])
    (hw : P.Wf) (hr : Noise.Room P) (hk3 : 3 ≤ P.k)
    (depthA : (FixedHashCallers.kgAUsing hash P).aarch64Depth ≤ 4)
    (depthP : (Kem16P.kgPre sha3 P).aarch64Depth ≤ 4)
    (qa : Code.IcallsP (· = v.callee.name) (FixedHashCallers.kgAUsing hash P))
    (qm : Code.IcallsP (· = v.callee.name) (seqs (tailMid v.callee P)))
    (ha : ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x0,.x1,.x2,.x3])
      (Code.eraseI (FixedHashCallers.kgAUsing hash P)) h).isSome = true)
    (hpre : PreTaint sha3 P)
    (hrow : ∀ i < P.k, RowTaint P i)
    (habs : ∀ blk, 136 * blk < (Kem16.kgSrc P).len → ∃ h, (taint.check (Taint.ofRegs [(Kem16.kgSrc P).r, .x27])
      (.block (Hybrid.absorbBlock (Kem16.kgSrc P) blk)) h).isSome = true)
    (hmid : ∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [.x10, .x25, .x26, .x27])
      (Code.eraseI (seqs (tailMid v.callee P))) h).isSome = true)
    (hfin : ∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [.x10, .x25, .x26, .x27])
      (.block (Kem16.kgFin P)) h).isSome = true)
    (hrest : ∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [.x3, .x24, .x25, .x26, .x27])
      (.seq (Kem16P.keepMatAt P) (.block (Kem16.kgEpi P))) h).isSome = true) :
    ConstantTime isa (Proof.Sha3.AArch64.Contract.d8 v.callee.name (entryContractS (keyGenAArch64M P))).pre
      (Proof.Sha3.AArch64.Contract.d8 v.callee.name (entryContractS (keyGenAArch64M P))).pub
      (Kem16P.keyGenM sha3 hash v.callee P) := by
  intro s u tr ur t w ⟨hs, ds⟩ ⟨hu, du⟩ ⟨hpub, called⟩ et eu
  have ns := entryM_narrow hs
  have nu := entryM_narrow hu
  have ss := preKS ns.1
  have su := preKS nu.1
  have ps : Pre P (narrowK P s) := keygen_unstrip (pre_of hw ss.1)
  have pu : Pre P (narrowK P u) := keygen_unstrip (pre_of hw su.1)
  have ts := entryS_tables ns
  have tu := entryS_tables nu
  have ptr : ∀ i, kA (narrowK P s) i = kA (narrowK P u) i
    | 0 => hpub.1.1
    | 1 => hpub.1.2.1
    | 2 => hpub.1.2.2.1
    | _+3 => hpub.1.2.2.2.1
  have sp : (narrowK P s).sp = (narrowK P u).sp := hpub.1.2.2.2.2.1
  have rho : rhoK P (narrowK P s) = rhoK P (narrowK P u) := by
    have hh := map_toNat_inj hpub.1.2.2.2.2.2
    unfold rhoK dB
    rw [ptr_zero, ptr_zero]
    exact hh
  have sm : SameK P (narrowK P s) (narrowK P u) := ⟨ptr, sp, rho⟩
  have sym := entryS_symbols hpub
  have et' : Exec isa (.seq (Kem16P.keyGenWith sha3 hash P
      (Kem16.kgTailWith v.callee P [Kem16.dkTo10 P, .block (Kem16.kgFin P)]))
      (.seq (Kem16P.keepMat P) (.block (Kem16.kgEpi P)))) s tr t := et
  have eu' : Exec isa (.seq (Kem16P.keyGenWith sha3 hash P
      (Kem16.kgTailWith v.callee P [Kem16.dkTo10 P, .block (Kem16.kgFin P)]))
      (.seq (Kem16P.keepMat P) (.block (Kem16.kgEpi P)))) u ur w := eu
  obtain ⟨sA, ta, tb, rfl, ea, eb⟩ := Paired.seq_parts et'
  obtain ⟨uA, ua, ub, rfl, fa, fb⟩ := Paired.seq_parts eu'
  obtain ⟨s₁, ea₁, gs, sps, ms, ys, sB, hBs, hCs⟩ := runK_exec v hash hG hw hr hk3 depthA depthP hs ds ea
  obtain ⟨u₁, fa₁, gu, spu, mu, yu, uB, hBu, hCu⟩ := runK_exec v hash hG hw hr hk3 depthA depthP hu du fa
  have aeq := (keyGenWith_relCT v hash hG ps pu ⟨ss.2.1, ss.2.2⟩ ⟨su.2.1, su.2.2⟩ hr hk3 ts.1 tu.1 ts.2 tu.2
    sm sym.1 sym.2 ds du called qa depthA depthP ha hpre hrow habs
    (fun _ _ _ _ _ _ H ds du cl et eu => tail_leaks v ps pu sm (by simp) qm hmid (fin_relCT sm hfin) H ds du cl et eu)
    _ _ _ _ _ _ ⟨rfl, rfl⟩ ea₁ fa₁).1
  have ok : allOk P (narrowK P s) (P.k * P.k) ↔ allOk P (narrowK P u) (P.k * P.k) := by
    unfold allOk; rw [rho]
  have x24 : sA.gpr .x24 = uA.gpr .x24 := by
    rw [gs, gu, hCs.tl.c.x24, hCu.tl.c.x24, hBs.acc, hBu.acc]
    by_cases ho : allOk P (narrowK P s) (P.k * P.k)
    · rw [ite_eq_left ho, ite_eq_left (ok.mp ho)]
    · rw [ite_eq_right ho, ite_eq_right (mt ok.mpr ho)]
  obtain ⟨sK, tk, te, rfl, ek, ee⟩ := Paired.seq_parts eb
  obtain ⟨uK, uk, ue, rfl, fk, fe⟩ := Paired.seq_parts fb
  obtain ⟨sL, tl, tm, rfl, el, em⟩ := Paired.seq_parts
    (show Exec isa (.seq (.block [.ldr .x .x3 .x27 (DK P)]) (Kem16P.keepMatAt P)) sA tk sK from ek)
  obtain ⟨uL, ul, um, rfl, fl, fm⟩ := Paired.seq_parts
    (show Exec isa (.seq (.block [.ldr .x .x3 .x27 (DK P)]) (Kem16P.keepMatAt P)) uA uk uK from fk)
  have g27 : sA.gpr .x27 = s₁.gpr .x27 := congrFun gs _
  have u27 : uA.gpr .x27 = u₁.gpr .x27 := congrFun gu _
  have beq := ld_taint [.x24, .x25, .x26, .x27] (r := .x3) (b := .x27) (off := DK P) (by decide)
    (by rw [sps, spu, hCs.kb.sp, hCu.kb.sp]; exact sp)
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact x24
      · rw [gs, gu, hCs.kb.x25, hCu.kb.x25]; exact ptr 0
      · rw [gs, gu, hCs.kb.x26, hCu.kb.x26]; exact ptr 1
      · rw [gs, gu, hCs.kb.x27, hCu.kb.x27]; exact ptr 3)
    (fun n hn => by rw [ys, yu, Exec.syms ea₁, Exec.syms fa₁]; exact sym.2 n hn)
    (by rw [ms, mu, g27, u27, hCs.kb.dk, hCu.kb.dk]; exact ptr 2)
    hrest (Exec.seq el (Exec.seq em ee)) (Exec.seq fl (Exec.seq fm fe))
  simp only [List.append_assoc] at beq ⊢
  rw [aeq, beq]

/-! ## ML-KEM-768 -/

section
variable {sha3 : Impl.Sha3.AArch64.PairKernel}
open VG.Proof.MlKem.AArch64.FixedHash (fixedHash hole symSums)

theorem matFit768 : MatFit lay768 := ⟨by decide, by decide, by decide⟩

theorem kgFinM768_taint : ∃ h, ((VectorSymbols.analysis restSymbols).check
    (VectorTaint.ofRegs [.x10, .x25, .x26, .x27]) (.block (Kem16.kgFin lay768)) h).isSome = true :=
  ⟨_, by taint_decide⟩

theorem keepEpi768_taint : ∃ h, ((VectorSymbols.analysis restSymbols).check
    (VectorTaint.ofRegs [.x3, .x24, .x25, .x26, .x27])
    (.seq (Kem16P.keepMatAt lay768) (.block (Kem16.kgEpi lay768))) h).isSome = true :=
  ⟨_, by taint_decide⟩

theorem keyGenWithM768_depth (v : Proof.Sha3.AArch64.Permutation) :
    16 * (Kem16P.keyGenWith sha3 (fixedHash v.callee) lay768
      (Kem16.kgTailWith v.callee lay768 [Kem16.dkTo10 lay768, .block (Kem16.kgFin lay768)])).aarch64Depth ≤ 128 := by
  cases sha3
  · rw [show Kem16P.keyGenWith .general (fixedHash v.callee) lay768 (Kem16.kgTailWith v.callee lay768 [Kem16.dkTo10 lay768, .block (Kem16.kgFin lay768)]) =
      Code.fillHoles v.callee.name v.callee.code (Kem16P.keyGenWith .general (fixedHash hole) lay768 (Kem16.kgTailWith hole lay768 [Kem16.dkTo10 lay768, .block (Kem16.kgFin lay768)])) by kernel_rfl]
    have := Code.aarch64Depth_fillHoles_le v.callee.name v.callee.code (Kem16P.keyGenWith .general (fixedHash hole) lay768 (Kem16.kgTailWith hole lay768 [Kem16.dkTo10 lay768, .block (Kem16.kgFin lay768)]))
    have : (Kem16P.keyGenWith .general (fixedHash hole) lay768 (Kem16.kgTailWith hole lay768 [Kem16.dkTo10 lay768, .block (Kem16.kgFin lay768)])).aarch64Depth ≤ 5 := by decide +kernel
    have := v.depth
    omega
  · rw [show Kem16P.keyGenWith .simd (fixedHash v.callee) lay768 (Kem16.kgTailWith v.callee lay768 [Kem16.dkTo10 lay768, .block (Kem16.kgFin lay768)]) =
      Code.fillHoles v.callee.name v.callee.code (Kem16P.keyGenWith .simd (fixedHash hole) lay768 (Kem16.kgTailWith hole lay768 [Kem16.dkTo10 lay768, .block (Kem16.kgFin lay768)])) by kernel_rfl]
    have := Code.aarch64Depth_fillHoles_le v.callee.name v.callee.code (Kem16P.keyGenWith .simd (fixedHash hole) lay768 (Kem16.kgTailWith hole lay768 [Kem16.dkTo10 lay768, .block (Kem16.kgFin lay768)]))
    have : (Kem16P.keyGenWith .simd (fixedHash hole) lay768 (Kem16.kgTailWith hole lay768 [Kem16.dkTo10 lay768, .block (Kem16.kgFin lay768)])).aarch64Depth ≤ 5 := by decide +kernel
    have := v.depth
    omega
  · rw [show Kem16P.keyGenWith .generalGo (fixedHash v.callee) lay768 (Kem16.kgTailWith v.callee lay768 [Kem16.dkTo10 lay768, .block (Kem16.kgFin lay768)]) =
      Code.fillHoles v.callee.name v.callee.code (Kem16P.keyGenWith .generalGo (fixedHash hole) lay768 (Kem16.kgTailWith hole lay768 [Kem16.dkTo10 lay768, .block (Kem16.kgFin lay768)])) by kernel_rfl]
    have := Code.aarch64Depth_fillHoles_le v.callee.name v.callee.code (Kem16P.keyGenWith .generalGo (fixedHash hole) lay768 (Kem16.kgTailWith hole lay768 [Kem16.dkTo10 lay768, .block (Kem16.kgFin lay768)]))
    have : (Kem16P.keyGenWith .generalGo (fixedHash hole) lay768 (Kem16.kgTailWith hole lay768 [Kem16.dkTo10 lay768, .block (Kem16.kgFin lay768)])).aarch64Depth ≤ 5 := by decide +kernel
    have := v.depth
    omega

/-- The body's contract on AArch64: `Â` and the flag after the key where
every `SampleNTT` succeeded (`matKeptF`). -/
def keyGenM768Base : Contract isa :=
  Proof.MlKem.Scrubbed.keyGenMatrixWriteBodyContract (abi.withConsts constants) 128 (matKeptF 3)

theorem keyGenM768_base (hsat : ∃ s, (Proof.MlKem.Scrubbed.keyGenMatrixWriteBodyContract abi 128 (matKeptF 3)).pre s) :
    (keyGenAArch64M lay768).Implies (Proof.MlKem.Scrubbed.keyGenMatrixWriteBodyContract abi 128 (matKeptF 3)) where
  pre := by
    sig_implies_pre [Proof.MlKem.Scrubbed.keyGenMatrixWriteBodyContract, Spec.MlKem.keyGenMatrixSig,
      Spec.MlKem.keyGenMatrixSigOf, keyGenAArch64M, lay768, KemLay.params, Spec.MlKem.mlKem768, KemLay.ekLen,
      KemLay.dkLen, mLen, AArch64.abi, AArch64.argRegs, Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen,
      Spec.MlKem.Params.dkLen, Spec.MlKem.Params.matrixLen]
  post := by
    intro s s' _ h
    sig_post [Proof.MlKem.Scrubbed.keyGenMatrixWriteBodyContract, Proof.MlKem.Scrubbed.keyGenMatrixWritePost,
      Proof.MlKem.Scrubbed.keyGenPost, Spec.MlKem.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, AArch64.abi,
      AArch64.argRegs]
    obtain ⟨h₁, h₂⟩ := h
    have er : rhoK lay768 s = Spec.MlKem.keyGenRho Spec.MlKem.mlKem768 (bytesAt s.mem (s.gpr .x0) 32) := by
      unfold rhoK dB; rw [ptr_zero]; rfl
    have e : bytesAt s'.mem (s.gpr .x2 + 2400) 4616 = matKeptF 3
        (Spec.MlKem.keyGenRho Spec.MlKem.mlKem768 (bytesAt s.mem (s.gpr .x0) 32))
        (bytesAt s.mem (s.gpr .x2 + 2400) 4616) := by rw [← er]; exact h₂
    refine ⟨h₁, e, fun _ => ?_⟩
    rw [e]
    exact matrixLeft_matKeptF Spec.MlKem.mlKem768 _ _
  pub := by
    intro s₁ s₂ _ _ h
    sig_pub [Proof.MlKem.Scrubbed.keyGenMatrixWriteBodyContract, Spec.MlKem.keyGenMatrixSig,
      Spec.MlKem.keyGenMatrixSigOf, AArch64.abi, AArch64.argRegs] at h
    obtain ⟨hsp, hb, h0, h1, h2, h3⟩ := h
    obtain ⟨h₁, -⟩ := List.append_inj' hb (by simp only [Spec.MlKem.leakRho, List.length_map, Proof.MlKem.Scrubbed.bytesAt_length])
    exact ⟨h0, h1, h2, h3, hsp, h₁⟩
  sat := hsat

end

section
variable {sha3 : Impl.Sha3.AArch64.PairKernel}
open VG.Proof.MlKem.AArch64.FixedHash (fixedHash hole symSums)
variable (hsat : ∃ s, (Proof.MlKem.Scrubbed.keyGenMatrixWriteBodyContract abi 128 (matKeptF 3)).pre s)
include hsat

theorem keyGenM768_entry {s : State} (h : keyGenM768Base.pre s) :
    (entryContractS (keyGenAArch64M lay768)).pre s := by
  unfold keyGenM768Base Proof.MlKem.Scrubbed.keyGenMatrixWriteBodyContract constants at h
  have hp := pre_consts.mp h
  exact ⟨(keyGenM768_base hsat).pre _ hp.1, hp.2⟩

theorem keyGenM768_post {s t : State} (h : keyGenM768Base.pre s)
    (hp : (keyGenAArch64M lay768).post s t) : keyGenM768Base.post s t := by
  unfold keyGenM768Base Proof.MlKem.Scrubbed.keyGenMatrixWriteBodyContract constants at h ⊢
  have hh := pre_consts.mp h
  exact (keyGenM768_base hsat).post (stripConsts constants s) t hh.1 hp

theorem keyGenM768_pub {s t : State} (hs : keyGenM768Base.pre s) (ht : keyGenM768Base.pre t)
    (hp : keyGenM768Base.pub s t) : (entryContractS (keyGenAArch64M lay768)).pub s t := by
  unfold keyGenM768Base Proof.MlKem.Scrubbed.keyGenMatrixWriteBodyContract constants at hs ht hp
  have hsp := pre_consts.mp hs
  have htp := pre_consts.mp ht
  have hpp := pub_consts.mp hp
  exact ⟨(keyGenM768_base hsat).pub (stripConsts constants s) (stripConsts constants t) hsp.1 htp.1 hpp.1, hpp.2⟩

/-- **`Kem16P.keyGenM` for ML-KEM-768**, over the permutation `v` it calls by
the address in `d8`. -/
theorem keyGenM768_verified (v : Proof.Sha3.AArch64.Permutation)
    (hsatD : ∃ s, (Proof.Sha3.AArch64.Contract.d8 v.callee.name keyGenM768Base).pre s) :
    Verified AArch64.target (Kem16P.keyGenM sha3 (fixedHash v.callee) v.callee lay768)
      (Proof.Sha3.AArch64.Contract.d8 v.callee.name keyGenM768Base) := by
  refine Verified.of_correct (T := AArch64.target)
    (k := Proof.Sha3.AArch64.Contract.d8 v.callee.name (entryContractS (keyGenAArch64M lay768))) ?_
    (keyGenM_ct (sha3 := sha3) v (fixedHash v.callee) (FixedHash.kgG768_correct v) wf768 Noise.room768 (by decide)
      (FixedHash.kgA768_depth v) (kgPre768_depth (sha3 := sha3)) (FixedHash.kgA768_icalls v.callee)
      (kgTailMid768_icalls v.callee) (FixedHash.kgA768_taint v.callee v.callerSums) (kgPre768_taint (sha3 := sha3))
      kgRow768_taint habsK768 (kgTailMid768_taint v.callee (symSums v)) kgFinM768_taint keepEpi768_taint) ?_
  · intro s ⟨h, d⟩
    exact keyGenM_correct v (fixedHash v.callee) (FixedHash.kgG768_correct v) wf768 (by decide) matFit768
      Noise.room768 (by decide) (FixedHash.kgA768_depth v) (kgPre768_depth (sha3 := sha3)) (keyGenWithM768_depth v) h d
  · exact ⟨fun _ h => ⟨keyGenM768_entry hsat h.1, h.2⟩, fun _ _ h hp => keyGenM768_post hsat h.1 hp,
      fun _ _ hs ht hp => ⟨keyGenM768_pub hsat hs.1 ht.1 hp.1, hp.2⟩, hsatD⟩

end

/-! ## ML-KEM-1024 -/

section
variable {sha3 : Impl.Sha3.AArch64.PairKernel}
open VG.Proof.MlKem.AArch64.FixedHash (fixedHash hole symSums)

theorem matFit1024 : MatFit Impl.MlKem1024.AArch64.lay1024 := ⟨by decide, by decide, by decide⟩

theorem kgFinM1024_taint : ∃ h, ((VectorSymbols.analysis restSymbols).check
    (VectorTaint.ofRegs [.x10, .x25, .x26, .x27]) (.block (Kem16.kgFin Impl.MlKem1024.AArch64.lay1024)) h).isSome = true :=
  ⟨_, by taint_decide⟩

theorem keepEpi1024_taint : ∃ h, ((VectorSymbols.analysis restSymbols).check
    (VectorTaint.ofRegs [.x3, .x24, .x25, .x26, .x27])
    (.seq (Kem16P.keepMatAt Impl.MlKem1024.AArch64.lay1024) (.block (Kem16.kgEpi Impl.MlKem1024.AArch64.lay1024))) h).isSome
      = true :=
  ⟨_, by taint_decide⟩

theorem keyGenWithM1024_depth (v : Proof.Sha3.AArch64.Permutation) :
    16 * (Kem16P.keyGenWith sha3 (fixedHash v.callee) Impl.MlKem1024.AArch64.lay1024
      (Kem16.kgTailWith v.callee Impl.MlKem1024.AArch64.lay1024 [Kem16.dkTo10 Impl.MlKem1024.AArch64.lay1024, .block (Kem16.kgFin Impl.MlKem1024.AArch64.lay1024)])).aarch64Depth ≤ 128 := by
  cases sha3
  · rw [show Kem16P.keyGenWith .general (fixedHash v.callee) Impl.MlKem1024.AArch64.lay1024 (Kem16.kgTailWith v.callee Impl.MlKem1024.AArch64.lay1024 [Kem16.dkTo10 Impl.MlKem1024.AArch64.lay1024, .block (Kem16.kgFin Impl.MlKem1024.AArch64.lay1024)]) =
      Code.fillHoles v.callee.name v.callee.code (Kem16P.keyGenWith .general (fixedHash hole) Impl.MlKem1024.AArch64.lay1024 (Kem16.kgTailWith hole Impl.MlKem1024.AArch64.lay1024 [Kem16.dkTo10 Impl.MlKem1024.AArch64.lay1024, .block (Kem16.kgFin Impl.MlKem1024.AArch64.lay1024)])) by kernel_rfl]
    have := Code.aarch64Depth_fillHoles_le v.callee.name v.callee.code (Kem16P.keyGenWith .general (fixedHash hole) Impl.MlKem1024.AArch64.lay1024 (Kem16.kgTailWith hole Impl.MlKem1024.AArch64.lay1024 [Kem16.dkTo10 Impl.MlKem1024.AArch64.lay1024, .block (Kem16.kgFin Impl.MlKem1024.AArch64.lay1024)]))
    have : (Kem16P.keyGenWith .general (fixedHash hole) Impl.MlKem1024.AArch64.lay1024 (Kem16.kgTailWith hole Impl.MlKem1024.AArch64.lay1024 [Kem16.dkTo10 Impl.MlKem1024.AArch64.lay1024, .block (Kem16.kgFin Impl.MlKem1024.AArch64.lay1024)])).aarch64Depth ≤ 5 := by decide +kernel
    have := v.depth
    omega
  · rw [show Kem16P.keyGenWith .simd (fixedHash v.callee) Impl.MlKem1024.AArch64.lay1024 (Kem16.kgTailWith v.callee Impl.MlKem1024.AArch64.lay1024 [Kem16.dkTo10 Impl.MlKem1024.AArch64.lay1024, .block (Kem16.kgFin Impl.MlKem1024.AArch64.lay1024)]) =
      Code.fillHoles v.callee.name v.callee.code (Kem16P.keyGenWith .simd (fixedHash hole) Impl.MlKem1024.AArch64.lay1024 (Kem16.kgTailWith hole Impl.MlKem1024.AArch64.lay1024 [Kem16.dkTo10 Impl.MlKem1024.AArch64.lay1024, .block (Kem16.kgFin Impl.MlKem1024.AArch64.lay1024)])) by kernel_rfl]
    have := Code.aarch64Depth_fillHoles_le v.callee.name v.callee.code (Kem16P.keyGenWith .simd (fixedHash hole) Impl.MlKem1024.AArch64.lay1024 (Kem16.kgTailWith hole Impl.MlKem1024.AArch64.lay1024 [Kem16.dkTo10 Impl.MlKem1024.AArch64.lay1024, .block (Kem16.kgFin Impl.MlKem1024.AArch64.lay1024)]))
    have : (Kem16P.keyGenWith .simd (fixedHash hole) Impl.MlKem1024.AArch64.lay1024 (Kem16.kgTailWith hole Impl.MlKem1024.AArch64.lay1024 [Kem16.dkTo10 Impl.MlKem1024.AArch64.lay1024, .block (Kem16.kgFin Impl.MlKem1024.AArch64.lay1024)])).aarch64Depth ≤ 5 := by decide +kernel
    have := v.depth
    omega
  · rw [show Kem16P.keyGenWith .generalGo (fixedHash v.callee) Impl.MlKem1024.AArch64.lay1024 (Kem16.kgTailWith v.callee Impl.MlKem1024.AArch64.lay1024 [Kem16.dkTo10 Impl.MlKem1024.AArch64.lay1024, .block (Kem16.kgFin Impl.MlKem1024.AArch64.lay1024)]) =
      Code.fillHoles v.callee.name v.callee.code (Kem16P.keyGenWith .generalGo (fixedHash hole) Impl.MlKem1024.AArch64.lay1024 (Kem16.kgTailWith hole Impl.MlKem1024.AArch64.lay1024 [Kem16.dkTo10 Impl.MlKem1024.AArch64.lay1024, .block (Kem16.kgFin Impl.MlKem1024.AArch64.lay1024)])) by kernel_rfl]
    have := Code.aarch64Depth_fillHoles_le v.callee.name v.callee.code (Kem16P.keyGenWith .generalGo (fixedHash hole) Impl.MlKem1024.AArch64.lay1024 (Kem16.kgTailWith hole Impl.MlKem1024.AArch64.lay1024 [Kem16.dkTo10 Impl.MlKem1024.AArch64.lay1024, .block (Kem16.kgFin Impl.MlKem1024.AArch64.lay1024)]))
    have : (Kem16P.keyGenWith .generalGo (fixedHash hole) Impl.MlKem1024.AArch64.lay1024 (Kem16.kgTailWith hole Impl.MlKem1024.AArch64.lay1024 [Kem16.dkTo10 Impl.MlKem1024.AArch64.lay1024, .block (Kem16.kgFin Impl.MlKem1024.AArch64.lay1024)])).aarch64Depth ≤ 5 := by decide +kernel
    have := v.depth
    omega

/-- The body's contract on AArch64: `Â` and the flag after the key where
every `SampleNTT` succeeded (`matKeptF`). -/
def keyGenM1024Base : Contract isa :=
  Proof.MlKem.Scrubbed.keyGenMatrix1024WriteBodyContract (abi.withConsts constants) 128 (matKeptF 4)

theorem keyGenM1024_base (hsat : ∃ s, (Proof.MlKem.Scrubbed.keyGenMatrix1024WriteBodyContract abi 128 (matKeptF 4)).pre s) :
    (keyGenAArch64M Impl.MlKem1024.AArch64.lay1024).Implies (Proof.MlKem.Scrubbed.keyGenMatrix1024WriteBodyContract abi 128 (matKeptF 4)) where
  pre := by
    sig_implies_pre [Proof.MlKem.Scrubbed.keyGenMatrix1024WriteBodyContract, Spec.MlKem1024.keyGenMatrixSig,
      Spec.MlKem.keyGenMatrixSigOf, keyGenAArch64M, Impl.MlKem1024.AArch64.lay1024, KemLay.params, Spec.MlKem.mlKem1024, KemLay.ekLen,
      KemLay.dkLen, mLen, AArch64.abi, AArch64.argRegs, Spec.MlKem.Params.ekLen, Spec.MlKem.Params.dkMatrixLen,
      Spec.MlKem.Params.dkLen, Spec.MlKem.Params.matrixLen]
  post := by
    intro s s' _ h
    sig_post [Proof.MlKem.Scrubbed.keyGenMatrix1024WriteBodyContract, Proof.MlKem.Scrubbed.keyGenMatrix1024WritePost,
      Proof.MlKem.Scrubbed.keyGen1024Post, Spec.MlKem1024.keyGenMatrixSig, Spec.MlKem.keyGenMatrixSigOf, AArch64.abi,
      AArch64.argRegs]
    obtain ⟨h₁, h₂⟩ := h
    have er : rhoK Impl.MlKem1024.AArch64.lay1024 s = Spec.MlKem.keyGenRho Spec.MlKem.mlKem1024 (bytesAt s.mem (s.gpr .x0) 32) := by
      unfold rhoK dB; rw [ptr_zero]; rfl
    have e : bytesAt s'.mem (s.gpr .x2 + 3168) 8200 = matKeptF 4
        (Spec.MlKem.keyGenRho Spec.MlKem.mlKem1024 (bytesAt s.mem (s.gpr .x0) 32))
        (bytesAt s.mem (s.gpr .x2 + 3168) 8200) := by rw [← er]; exact h₂
    refine ⟨h₁, e, fun _ => ?_⟩
    rw [e]
    exact matrixLeft_matKeptF Spec.MlKem.mlKem1024 _ _
  pub := by
    intro s₁ s₂ _ _ h
    sig_pub [Proof.MlKem.Scrubbed.keyGenMatrix1024WriteBodyContract, Spec.MlKem1024.keyGenMatrixSig,
      Spec.MlKem.keyGenMatrixSigOf, AArch64.abi, AArch64.argRegs] at h
    obtain ⟨hsp, hb, h0, h1, h2, h3⟩ := h
    obtain ⟨h₁, -⟩ := List.append_inj' hb (by simp only [Spec.MlKem.leakRho, List.length_map, Proof.MlKem.Scrubbed.bytesAt_length])
    exact ⟨h0, h1, h2, h3, hsp, h₁⟩
  sat := hsat

end

section
variable {sha3 : Impl.Sha3.AArch64.PairKernel}
open VG.Proof.MlKem.AArch64.FixedHash (fixedHash hole symSums)
variable (hsat : ∃ s, (Proof.MlKem.Scrubbed.keyGenMatrix1024WriteBodyContract abi 128 (matKeptF 4)).pre s)
include hsat

theorem keyGenM1024_entry {s : State} (h : keyGenM1024Base.pre s) :
    (entryContractS (keyGenAArch64M Impl.MlKem1024.AArch64.lay1024)).pre s := by
  unfold keyGenM1024Base Proof.MlKem.Scrubbed.keyGenMatrix1024WriteBodyContract constants at h
  have hp := pre_consts.mp h
  exact ⟨(keyGenM1024_base hsat).pre _ hp.1, hp.2⟩

theorem keyGenM1024_post {s t : State} (h : keyGenM1024Base.pre s)
    (hp : (keyGenAArch64M Impl.MlKem1024.AArch64.lay1024).post s t) : keyGenM1024Base.post s t := by
  unfold keyGenM1024Base Proof.MlKem.Scrubbed.keyGenMatrix1024WriteBodyContract constants at h ⊢
  have hh := pre_consts.mp h
  exact (keyGenM1024_base hsat).post (stripConsts constants s) t hh.1 hp

theorem keyGenM1024_pub {s t : State} (hs : keyGenM1024Base.pre s) (ht : keyGenM1024Base.pre t)
    (hp : keyGenM1024Base.pub s t) : (entryContractS (keyGenAArch64M Impl.MlKem1024.AArch64.lay1024)).pub s t := by
  unfold keyGenM1024Base Proof.MlKem.Scrubbed.keyGenMatrix1024WriteBodyContract constants at hs ht hp
  have hsp := pre_consts.mp hs
  have htp := pre_consts.mp ht
  have hpp := pub_consts.mp hp
  exact ⟨(keyGenM1024_base hsat).pub (stripConsts constants s) (stripConsts constants t) hsp.1 htp.1 hpp.1, hpp.2⟩

/-- **`Kem16P.keyGenM` for ML-KEM-1024**, over the permutation `v` it calls by
the address in `d8`. -/
theorem keyGenM1024_verified (v : Proof.Sha3.AArch64.Permutation)
    (hsatD : ∃ s, (Proof.Sha3.AArch64.Contract.d8 v.callee.name keyGenM1024Base).pre s) :
    Verified AArch64.target (Kem16P.keyGenM sha3 (fixedHash v.callee) v.callee Impl.MlKem1024.AArch64.lay1024)
      (Proof.Sha3.AArch64.Contract.d8 v.callee.name keyGenM1024Base) := by
  refine Verified.of_correct (T := AArch64.target)
    (k := Proof.Sha3.AArch64.Contract.d8 v.callee.name (entryContractS (keyGenAArch64M Impl.MlKem1024.AArch64.lay1024))) ?_
    (keyGenM_ct (sha3 := sha3) v (fixedHash v.callee) (FixedHash.kgG1024_correct v) VG.Proof.MlKem1024.AArch64.KeyGen.wf1024 Noise.room1024 (by decide)
      (FixedHash.kgA1024_depth v) (kgPre1024_depth (sha3 := sha3)) (FixedHash.kgA1024_icalls v.callee)
      (kgTailMid1024_icalls v.callee) (FixedHash.kgA1024_taint v.callee v.callerSums) (kgPre1024_taint (sha3 := sha3))
      kgRow1024_taint habsK1024 (kgTailMid1024_taint v.callee (symSums v)) kgFinM1024_taint keepEpi1024_taint) ?_
  · intro s ⟨h, d⟩
    exact keyGenM_correct v (fixedHash v.callee) (FixedHash.kgG1024_correct v) VG.Proof.MlKem1024.AArch64.KeyGen.wf1024 (by decide) matFit1024
      Noise.room1024 (by decide) (FixedHash.kgA1024_depth v) (kgPre1024_depth (sha3 := sha3)) (keyGenWithM1024_depth v) h d
  · exact ⟨fun _ h => ⟨keyGenM1024_entry hsat h.1, h.2⟩, fun _ _ h hp => keyGenM1024_post hsat h.1 hp,
      fun _ _ hs ht hp => ⟨keyGenM1024_pub hsat hs.1 ht.1 hp.1, hp.2⟩, hsatD⟩

end

end VG.Proof.MlKem.AArch64.KeyGen
