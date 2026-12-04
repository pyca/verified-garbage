module

public import VerifiedGarbage.Impl.MlKem.X86_64.Sample8
public import VerifiedGarbage.Proof.MlKem.X86_64.S4Squeeze
public import VerifiedGarbage.Proof.MlKem.X86_64.S4Base
public import VerifiedGarbage.Proof.MlKem.X86_64.Sample4Impl
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.MlKem.X86_64.S4Top
public import VerifiedGarbage.Proof.MlKem.X86_64.S4SqT
import VerifiedGarbage.Proof.MlKem.X86_64.S4CT
import VerifiedGarbage.Proof.MlKem.X86_64.SHCT
import VerifiedGarbage.Proof.MlKem.X86_64.WritesOnly
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Impl.MlKem.X86_64.Sample8
meta import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Proof.MlKem.X86_64.S4CT
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT

/-!
# ML-KEM on x86-64: `SampleNTT` on eight seeds at once, with AVX-512

The contracts of the three functions of `Impl/MlKem/X86_64/Sample8.lean` and
their proofs. `SqM m p B n` is what the working space `p` of a group of four
seeds `B` holds after `n` blocks of each.
-/

-- separate module: its proofs cost more than their imports, and `Kg16` changes with every top-level layout
@[expose] public section

namespace VG.Proof.MlKem.X86_64.S8

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Sample8
open VG.Impl.MlKem.X86_64.Sample4 (oBuf oRc oSave pro absorb4 epi fin4)
open VG.Spec.Sha3 (RC keccakF)
open VG.Proof.MlKem (xofByte)
open VG.Proof.Sha3 (iterF iterF_succ byteOf byteOf_eq)
open VG.Proof.Sha3.Seed34 (A0 xofByte_A0)
open VG.Proof.Sha3.X86_64.X4 (la Lanes4 Pre4)
open VG.Proof.Sha3.X86_64 (wp_mov wp_movm wp_store wp_nil wp_addi wp_subi wp_mov32i)
open VG.Proof.MlKem.X86_64.S4 (wb_in wb_out)

/-- The states of the seeds `B` permuted `l` times, with `n` blocks of their output in the buffers, and the round constants. -/
structure SqX (m : Mem) (p : Addr) (B : Nat → List Byte) (l n : Nat) : Prop where
  rc : ∀ r < 24, ∀ k < 4, m.readW (la p (50 + r) k) 64 = RC r
  lanes : Lanes4 m p fun k => iterF l (A0 (B k))
  buf : ∀ k < 4, ∀ q < 168 * n, m (p + BitVec.ofNat 64 (oBuf + 504 * k + q)) = xofByte (B k) q

/-- After `n` blocks of each of the seeds `B`. -/
abbrev SqM (m : Mem) (p : Addr) (B : Nat → List Byte) (n : Nat) : Prop := SqX m p B n n

/-- After writes past the states, or of the states. -/
theorem SqX.perm {m m' : Mem} {p : Addr} {B : Nat → List Byte} {l l' n : Nat} (hn : n ≤ 3) (h : SqX m p B l n) {rs : List Region}
    (hf : Frame rs m m') (hd : ∀ r ∈ rs, Region.Disjoint ⟨p + BitVec.ofNat 64 1600, 2784⟩ r)
    (hl : Lanes4 m' p fun k => iterF l' (A0 (B k))) : SqX m' p B l' n := by
  refine ⟨fun r hr k hk => ?_, hl, fun k hk q hq => ?_⟩
  · rw [hf.readW (Region.contains_self _ _) (fun R hR => (hd R hR).sub_left
      (Offset.sub p (d := 32 * (50 + r) + 8 * k) (n := 8) (e := 1600) (k := 2784) (by omega_arith) (by omega_arith))) (by decide)]
    exact h.rc r hr k hk
  · rw [hf _ fun R hR hc => (hd R hR).sub_left
      (Offset.sub p (d := oBuf + 504 * k + q) (n := 1) (e := 1600) (k := 2784) (by simp only [oBuf]; omega_arith) (by simp only [oBuf]; omega_arith)) _
      (Region.contains_self _ _) hc]
    exact h.buf k hk q hq

theorem SqX.frame {m m' : Mem} {p : Addr} {B : Nat → List Byte} {l n : Nat} (hn : n ≤ 3) (h : SqX m p B l n) {rs : List Region}
    (hf : Frame rs m m') (hd : ∀ r ∈ rs, Region.Disjoint ⟨p, oSave⟩ r) : SqX m' p B l n :=
  h.perm hn hf (fun r hr => (hd r hr).sub_left (Offset.sub_base p (by decide))) fun i hi k hk => by
    rw [hf.readW (Region.contains_self _ _) (fun R hR => (hd R hR).sub_left
      (Offset.sub_base p (d := 32 * i + 8 * k) (by simp only [oSave]; omega_arith))) (by decide)]
    exact h.lanes i hi k hk

theorem SqX.congr {m : Mem} {p : Addr} {B B' : Nat → List Byte} {l n : Nat} (h : SqX m p B l n) (e : ∀ k < 4, B k = B' k) : SqX m p B' l n :=
  ⟨h.rc, fun i hi k hk => (h.lanes i hi k hk).trans (congrArg (fun B => (iterF l (A0 B))[i]!) (e k hk)),
    fun k hk q hq => (h.buf k hk q hq).trans (congrArg (xofByte · q) (e k hk))⟩

/-! ## A block copied out -/

/-- During `ext` to block `n`: the first `I` lanes of state `K` copied, and all of the states before it. -/
structure XI (s₀ : State) (P : Addr) (S : Nat → Spec.Sha3.State) (n K I : Nat) (s : State) : Prop where
  keep : Keep [.rax] s₀ s
  fr : Frame [⟨P + BitVec.ofNat 64 oBuf, 2016⟩] s₀.mem s.mem
  out : ∀ k < 4, ∀ q < 504, s.mem (P + BitVec.ofNat 64 (oBuf + 504 * k + q)) =
    if 168 * n ≤ q ∧ q < 168 * n + 168 ∧ (k < K ∨ k = K ∧ q < 168 * n + 8 * I) then byteOf (S k) (q - 168 * n)
    else s₀.mem (P + BitVec.ofNat 64 (oBuf + 504 * k + q))

theorem XI.congr {s₀ s : State} {P : Addr} {S : Nat → Spec.Sha3.State} {n K I K' I' : Nat} (h : XI s₀ P S n K I s)
    (hc : ∀ k < 4, ∀ q, 168 * n ≤ q ∧ q < 168 * n + 168 → ((k < K ∨ k = K ∧ q < 168 * n + 8 * I) ↔ (k < K' ∨ k = K' ∧ q < 168 * n + 8 * I'))) :
    XI s₀ P S n K' I' s :=
  ⟨h.keep, h.fr, fun k hk q hq => (h.out k hk q hq).trans (ite_congr (propext ⟨fun ⟨a, b, c⟩ => ⟨a, b, (hc k hk q ⟨a, b⟩).mp c⟩,
    fun ⟨a, b, c⟩ => ⟨a, b, (hc k hk q ⟨a, b⟩).mpr c⟩⟩) (fun _ => rfl) fun _ => rfl)⟩

section
variable {s₀ : State} {P : Addr} {S : Nat → Spec.Sha3.State} {p d : Reg} {n : Nat}

theorem ext_step (hpa : p ≠ .rax) (hda : d ≠ .rax) (hp : s₀.gpr p = P)
    (hd : s₀.gpr d = P + BitVec.ofNat 64 (oBuf + 168 * n)) (hw : ⟨P, 4384⟩ ∈ s₀.wr) (hl : Lanes4 s₀.mem P S)
    (hn : n < 3) {K I : Nat} (hK : K < 4) (hI : I < 21) {s : State} (h : XI s₀ P S n K I s) :
    WP isa (.block [.mov .rax (.mem (at_ p (32 * I + 8 * K))), .store (at_ d (504 * K + 8 * I)) .rax]) s
      (XI s₀ P S n K (I + 1)) := by
  refine wp_movm (a := P + BitVec.ofNat 64 (32 * I + 8 * K)) (by rw [ea_at, h.keep.gpr (by simpa using hpa), hp])
    ⟨⟨P, 4384⟩, List.mem_append_right _ (by rw [h.keep.2.2]; exact hw), Offset.contains_base _ (by omega_arith) (by omega_arith)⟩
    fun s₁ u₁ => wp_store (a := P + BitVec.ofNat 64 (oBuf + 504 * K + (168 * n + 8 * I)))
      (by rw [ea_at, u₁.other _ hda, h.keep.gpr (by simpa using hda), hd, Offset.add_add,
        show oBuf + 168 * n + (504 * K + 8 * I) = oBuf + 504 * K + (168 * n + 8 * I) by omega_arith])
      ⟨⟨P, 4384⟩, by rw [u₁.wr, h.keep.2.2]; exact hw, Offset.contains_base _ (by simp only [oBuf]; omega_arith) (by simp only [oBuf]; omega_arith)⟩
      fun s₂ g₂ m₂ r₂ w₂ => wp_nil ?_
  have hv : s.mem.readW (P + BitVec.ofNat 64 (32 * I + 8 * K)) 64 = (S K)[I]! := by
    rw [h.fr.readW (Region.contains_self _ _) (by
      simpa using Offset.disjoint P (d := 32 * I + 8 * K) (n := 8) (e := oBuf) (k := 2016) (.inl (by simp only [oBuf]; omega_arith)) (by omega_arith)
        (by simp only [oBuf]; omega_arith)) (by decide)]
    exact hl I (by omega_arith) K hK
  have hm : s₂.mem = s.mem.writeW (P + BitVec.ofNat 64 (oBuf + 504 * K + (168 * n + 8 * I))) (S K)[I]! := by
    rw [m₂, u₁.mem, u₁.gpr, hv]
  refine ⟨⟨fun r hr => by rw [g₂, u₁.other r (by simpa using hr), h.keep.gpr hr], (r₂.trans u₁.rd).trans h.keep.2.1,
    (w₂.trans u₁.wr).trans h.keep.2.2⟩, ?_, fun k hk q hq => ?_⟩
  · rw [hm]
    exact h.fr.writeW (List.mem_singleton_self _) _ (Offset.contains _ (by simp only [oBuf]; omega_arith) (by simp only [oBuf]; omega_arith)
      (by simp only [oBuf]; omega_arith))
  · rw [hm]
    by_cases e : k = K ∧ 168 * n + 8 * I ≤ q ∧ q < 168 * n + 8 * I + 8
    · obtain ⟨rfl, h₁, h₂⟩ := e
      obtain ⟨j, rfl⟩ : ∃ j, q = 168 * n + (8 * I + j) := ⟨q - 168 * n - 8 * I, by omega_arith⟩
      rw [wb_in _ _ _ (by omega_arith) (by omega_arith) (by decide), ite_eq_left ⟨by omega_arith, by omega_arith, .inr ⟨rfl, by omega_arith⟩⟩,
        show 8 * (oBuf + 504 * k + (168 * n + (8 * I + j)) - (oBuf + 504 * k + (168 * n + 8 * I))) = 8 * j by omega_arith,
        Nat.add_sub_cancel_left, byteOf_eq _ (by omega_arith) (by omega_arith), VG.Proof.Sha3.getElem!_eq _ (by omega_arith)]
    · rw [wb_out _ _ _ (by omega_arith) (by simp only [oBuf]; omega_arith) (by simp only [oBuf]; omega_arith), h.out k hk q hq]
      refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
      omega_arith

/-- A block of each of the four states `S` of a group copied out, as block `n` of its output. -/
theorem ext_ok (hpa : p ≠ .rax) (hda : d ≠ .rax) (hp : s₀.gpr p = P)
    (hd : s₀.gpr d = P + BitVec.ofNat 64 (oBuf + 168 * n)) (hw : ⟨P, 4384⟩ ∈ s₀.wr) (hl : Lanes4 s₀.mem P S)
    (hn : n < 3) : WP isa (.block (ext p d)) s₀ (XI s₀ P S n 4 0) := by
  refine WP.mono (wp_range_flatMap (M := isa) (fun K s => XI s₀ P S n K 0 s) (fun K s hK h => ?_) 4 (Nat.le_refl _) s₀
    ⟨⟨fun _ _ => rfl, rfl, rfl⟩, Frame.refl _ _, fun k _ q _ => (ite_eq_right (by omega_arith)).symm⟩) fun _ h => h
  exact WP.mono (wp_range_flatMap (M := isa) (fun I s => XI s₀ P S n K I s)
    (fun I s hI h => ext_step hpa hda hp hd hw hl hn hK hI h) 21 (Nat.le_refl _) s h) fun _ h => h.congr (by omega_arith)

end

/-- Block `n` of each state's output in the buffers. -/
theorem SqX.ext {s₀ s : State} {P : Addr} {B : Nat → List Byte} (hB : ∀ k, (B k).length = 34) {n : Nat} (hn : n < 3)
    (h : SqX s₀.mem P B (n + 1) n) (x : XI s₀ P (fun k => iterF (n + 1) (A0 (B k))) n 4 0 s) : SqM s.mem P B (n + 1) := by
  refine ⟨fun r hr k hk => ?_, fun i hi k hk => ?_, fun k hk q hq => ?_⟩
  · rw [x.fr.readW (Region.contains_self _ _) (by
      simpa using Offset.disjoint P (d := 32 * (50 + r) + 8 * k) (n := 8) (e := oBuf) (k := 2016) (.inl (by simp only [oBuf]; omega_arith)) (by omega_arith)
        (by simp only [oBuf]; omega_arith)) (by decide)]
    exact h.rc r hr k hk
  · rw [x.fr.readW (Region.contains_self _ _) (by
      simpa using Offset.disjoint P (d := 32 * i + 8 * k) (n := 8) (e := oBuf) (k := 2016) (.inl (by simp only [oBuf]; omega_arith)) (by omega_arith)
        (by simp only [oBuf]; omega_arith)) (by decide)]
    exact h.lanes i hi k hk
  · rw [x.out k hk q (by omega_arith)]
    by_cases e : 168 * n ≤ q
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le e
      rw [ite_eq_left ⟨e, by omega_arith, .inl hk⟩, Nat.add_sub_cancel_left, xofByte_A0 (hB k) (by omega_arith)]
    · rw [ite_eq_right (by omega_arith)]
      exact h.buf k hk q (by omega_arith)

/-! ## The squeezes -/

/-- `squeeze8(p = rdi, q = rsi)`, for the seeds `BA` and `BB`. -/
def squeeze8K (BA BB : Nat → List Byte) : Contract isa where
  pre s :=
    s.rd = [] ∧ s.wr = [⟨s.gpr .rdi, 4384⟩, ⟨s.gpr .rsi, 4384⟩] ∧ Region.Disjoint ⟨s.gpr .rdi, 4384⟩ ⟨s.gpr .rsi, 4384⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rdi, 4384⟩ ∧ (retR s).Disjoint ⟨s.gpr .rsi, 4384⟩ ∧
    SqM s.mem (s.gpr .rdi) BA 0 ∧ SqM s.mem (s.gpr .rsi) BB 0
  post s s' := SqM s'.mem (s.gpr .rdi) BA 3 ∧ SqM s'.mem (s.gpr .rsi) BB 3
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rsp = s₂.gpr .rsp

section
variable {σ : State} {BA BB : Nat → List Byte}

theorem dis_sub {A B : Addr} (hd : Region.Disjoint ⟨A, 4384⟩ ⟨B, 4384⟩) (a n b m : Nat) (h : a + n ≤ 4384 := by decide)
    (h' : b + m ≤ 4384 := by decide) : Region.Disjoint ⟨A + BitVec.ofNat 64 a, n⟩ ⟨B + BitVec.ofNat 64 b, m⟩ :=
  (hd.sub_left (Offset.sub_base _ h)).sub_right (Offset.sub_base _ h')

theorem dis_sub0 {A B : Addr} (hd : Region.Disjoint ⟨A, 4384⟩ ⟨B, 4384⟩) (n b m : Nat) (h : n ≤ 4384 := by decide)
    (h' : b + m ≤ 4384 := by decide) : Region.Disjoint ⟨A, n⟩ ⟨B + BitVec.ofNat 64 b, m⟩ :=
  (hd.sub_left (Region.sub_prefix h)).sub_right (Offset.sub_base _ h')

theorem pre8 {s : State} {A B : Addr} {n : Nat} (hd : Region.Disjoint ⟨A, 4384⟩ ⟨B, 4384⟩) (mA : (⟨A, 4384⟩ : Region) ∈ s.wr)
    (mB : (⟨B, 4384⟩ : Region) ∈ s.wr) (a : SqM s.mem A BA n) : Pre4 s A B (A + BitVec.ofNat 64 oRc) := by
  refine ⟨fun i _ => ⟨_, mA, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩,
    fun i _ => ⟨_, mB, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩, fun r _ => ?_,
    (hd.sub_left (Region.sub_prefix (by decide))).sub_right (Region.sub_prefix (by decide)),
    Offset.base_disjoint _ (by decide) (by decide), (dis_sub0 hd.symm 800 oRc 768), fun r hr k hk => ?_⟩
  · rw [Offset.add_add]
    exact ⟨_, List.mem_append_right _ mA, Offset.contains_base _ (by simp only [oRc]; omega_arith) (by simp only [oRc]; omega_arith)⟩
  · rw [la, Offset.add_add, show oRc + (32 * r + 8 * k) = 32 * (50 + r) + 8 * k by simp only [oRc]; omega_arith]
    exact a.rc r hr k hk

theorem perm8_ok {s : State} {A B : Addr} {n : Nat} (hn : n < 3) (hdi : s.gpr .rdi = A) (hsi : s.gpr .rsi = B)
    (hdx : s.gpr .rdx = A + BitVec.ofNat 64 oRc) (hcx : s.gpr .rcx = A + BitVec.ofNat 64 oBuf)
    (hd : Region.Disjoint ⟨A, 4384⟩ ⟨B, 4384⟩) (mA : (⟨A, 4384⟩ : Region) ∈ s.wr) (mB : (⟨B, 4384⟩ : Region) ∈ s.wr)
    (a : SqM s.mem A BA n) (b : SqM s.mem B BB n) :
    WP isa Impl.Sha3.X86_64.X4R.permute8R s fun s' => Keep [.rax, .rdx] s s' ∧ Frame [⟨A, 4384⟩, ⟨B, 4384⟩] s.mem s'.mem ∧
      SqX s'.mem A BA (n + 1) n ∧ SqX s'.mem B BB (n + 1) n := by
  let S : Nat → Spec.Sha3.State := fun k => if k < 4 then iterF n (A0 (BA k)) else iterF n (A0 (BB (k - 4)))
  have eS : ∀ k < 4, S k = iterF n (A0 (BA k)) := fun k hk => ite_eq_left hk
  have eS' : ∀ k, S (k + 4) = iterF n (A0 (BB k)) := fun k => (ite_eq_right (by omega_arith)).trans (by rw [Nat.add_sub_cancel])
  refine WP.mono (VG.Proof.Sha3.X86_64.X4R.permute8R_ok (pre8 hd mA mB a) (A := S) hdi hsi hdx
    (by rw [hcx, Offset.add_add]; rfl) (fun i hi k hk => by rw [a.lanes i hi k hk, eS k hk])
    (fun i hi k hk => (b.lanes i hi k hk).trans (congrArg (·[i]!) (eS' k).symm)))
    fun s₃ ⟨la₃, lb₃, f₃, rd₃, wr₃, _, g₃⟩ => ⟨⟨fun r hr => ?_, rd₃, wr₃⟩, f₃.sub ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact g₃ r hr.1 hr.2
  · simpa using ⟨.inl (Region.sub_prefix (by decide)), .inr (Region.sub_prefix (by decide))⟩
  · refine a.perm (by omega_arith) f₃ ?_ fun i hi k hk =>
      (la₃ i hi k hk).trans (congrArg (·[i]!) ((congrArg keccakF (eS k hk)).trans (iterF_succ ..).symm))
    simpa using ⟨(Offset.base_disjoint A (by decide) (by decide)).symm, (dis_sub0 hd.symm 800 1600 2784).symm⟩
  · refine b.perm (by omega_arith) f₃ ?_ fun i hi k hk =>
      (lb₃ i hi k hk).trans (congrArg (·[i]!) ((congrArg keccakF (eS' k)).trans (iterF_succ ..).symm))
    simpa using ⟨(dis_sub0 hd 800 1600 2784).symm, (Offset.base_disjoint B (by decide) (by decide)).symm⟩

theorem exts_ok (hA : ∀ k, (BA k).length = 34) (hB : ∀ k, (BB k).length = 34) {s : State} {A B : Addr} {n : Nat} (hn : n < 3)
    (hdi : s.gpr .rdi = A) (hsi : s.gpr .rsi = B) (h8 : s.gpr .r8 = A + BitVec.ofNat 64 (oBuf + 168 * n))
    (h9 : s.gpr .r9 = B + BitVec.ofNat 64 (oBuf + 168 * n)) (hd : Region.Disjoint ⟨A, 4384⟩ ⟨B, 4384⟩)
    (mA : (⟨A, 4384⟩ : Region) ∈ s.wr) (mB : (⟨B, 4384⟩ : Region) ∈ s.wr)
    (a : SqX s.mem A BA (n + 1) n) (b : SqX s.mem B BB (n + 1) n) :
    WP isa (.block (ext .rdi .r8 ++ ext .rsi .r9)) s fun s' => Keep [.rax] s s' ∧ Frame [⟨A, 4384⟩, ⟨B, 4384⟩] s.mem s'.mem ∧
      SqM s'.mem A BA (n + 1) ∧ SqM s'.mem B BB (n + 1) := by
  rw [WP.block_append_iff]
  refine WP.mono (ext_ok (P := A) (n := n) (by decide) (by decide) hdi h8 mA a.lanes hn) fun s₄ x₄ => ?_
  have b₄ : SqX s₄.mem B BB (n + 1) n := b.frame (by omega_arith) x₄.fr (by simpa using dis_sub0 hd.symm oSave oBuf 2016)
  refine WP.mono (ext_ok (P := B) (n := n) (by decide) (by decide) (by rw [x₄.keep.gpr (by decide), hsi])
    (by rw [x₄.keep.gpr (by decide), h9]) (by rw [x₄.keep.2.2]; exact mB) b₄.lanes hn) fun s₅ x₅ => ?_
  refine ⟨(x₄.keep.trans x₅.keep).mono (by decide), (x₄.fr.sub ?_).trans (x₅.fr.sub ?_),
    (a.ext hA hn x₄).frame (by omega_arith) x₅.fr (by simpa using dis_sub0 hd oSave oBuf 2016), b₄.ext hB hn x₅⟩
  · simpa using .inl (Offset.sub_base A (by decide))
  · simpa using .inr (Offset.sub_base B (by decide))

/-- What the squeezes may change. -/
abbrev vol : List Reg := [.rax, .rcx, .rdx, .r8, .r9, .r10]

/-- After `n` squeezes. -/
structure I8 (σ : State) (BA BB : Nat → List Byte) (n : Nat) (s : State) : Prop where
  keep : Keep vol σ s
  fr : Frame σ.wr σ.mem s.mem
  rcx : s.gpr .rcx = σ.gpr .rdi + BitVec.ofNat 64 oBuf
  r8 : s.gpr .r8 = σ.gpr .rdi + BitVec.ofNat 64 (oBuf + 168 * n)
  r9 : s.gpr .r9 = σ.gpr .rsi + BitVec.ofNat 64 (oBuf + 168 * n)
  a : SqM s.mem (σ.gpr .rdi) BA n
  b : SqM s.mem (σ.gpr .rsi) BB n

theorem step8_ok (hA : ∀ k, (BA k).length = 34) (hB : ∀ k, (BB k).length = 34) (hp : (squeeze8K BA BB).pre σ) {n : Nat} (hn : n < 3)
    {s : State} (h : I8 σ BA BB n s) :
    WP isa step8 s fun s' => I8 σ BA BB (n + 1) s' ∧ s'.gpr .r10 = s.gpr .r10 - 1 ∧ s'.zf = some (s.gpr .r10 - 1 == 0) := by
  obtain ⟨_, hwr, hd, _⟩ := hp
  have mA : (⟨σ.gpr .rdi, 4384⟩ : Region) ∈ s.wr := by rw [h.keep.2.2, hwr]; exact List.mem_cons_self ..
  have mB : (⟨σ.gpr .rsi, 4384⟩ : Region) ∈ s.wr := by rw [h.keep.2.2, hwr]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  refine WP.seq (wp_mov fun s₁ u₁ => wp_addi fun s₂ u₂ => wp_nil ?_)
  have m₂ : s₂.mem = s.mem := u₂.mem.trans u₁.mem
  have k₂ : Keep [.rdx] s s₂ := ⟨fun r hr => by
    have hr : r ≠ .rdx := by simpa using hr
    rw [u₂.other r hr, u₁.other r hr], u₂.rd.trans u₁.rd, u₂.wr.trans u₁.wr⟩
  refine WP.seq (WP.mono (perm8_ok (BA := BA) (BB := BB) hn ((k₂.gpr (by decide)).trans (h.keep.gpr (by decide)))
    ((k₂.gpr (by decide)).trans (h.keep.gpr (by decide))) (by rw [u₂.gpr, u₁.gpr, h.keep.gpr (by decide)]; rfl)
    (by rw [k₂.gpr (by decide), h.rcx]) hd (by rw [k₂.2.2]; exact mA) (by rw [k₂.2.2]; exact mB) (by rw [m₂]; exact h.a) (by rw [m₂]; exact h.b))
    fun s₃ ⟨k₃, f₃, a₃, b₃⟩ => ?_)
  have k₃' : Keep [.rax, .rdx] s s₃ := (k₂.trans k₃).mono (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (exts_ok hA hB hn ((k₃'.gpr (by decide)).trans (h.keep.gpr (by decide))) ((k₃'.gpr (by decide)).trans (h.keep.gpr (by decide)))
    ((k₃'.gpr (by decide)).trans h.r8) ((k₃'.gpr (by decide)).trans h.r9) hd (by rw [k₃'.2.2]; exact mA) (by rw [k₃'.2.2]; exact mB) a₃ b₃)
    fun s₅ ⟨k₅, f₅, a₅, b₅⟩ => ?_
  have k₅' : Keep [.rax, .rdx] s s₅ := (k₃'.trans k₅).mono (by decide)
  refine wp_addi fun s₆ u₆ => wp_addi fun s₇ u₇ => wp_subi fun s₈ u₈ z₈ => wp_nil ?_
  have m₈ : s₈.mem = s₅.mem := u₈.mem.trans (u₇.mem.trans u₆.mem)
  have e10 : s₇.gpr .r10 = s.gpr .r10 := by rw [u₇.other _ (by decide), u₆.other _ (by decide), k₅'.gpr (by decide)]
  have k₈ : Keep vol s₅ s₈ := ⟨fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [u₈.other r hr.2.2.2.2.2, u₇.other r hr.2.2.2.2.1, u₆.other r hr.2.2.2.1], u₈.rd.trans (u₇.rd.trans u₆.rd), u₈.wr.trans (u₇.wr.trans u₆.wr)⟩
  refine ⟨⟨((h.keep.trans k₅').trans k₈).mono (by decide), ?_, ?_, ?_, ?_, by rw [m₈]; exact a₅, by rw [m₈]; exact b₅⟩,
    by rw [u₈.gpr, e10]; rfl, by rw [z₈, e10]; rfl⟩
  · rw [m₈, hwr]
    rw [m₂] at f₃
    exact ((hwr ▸ h.fr).trans f₃).trans f₅
  · rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), k₅'.gpr (by decide), h.rcx]
  · rw [u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr, k₅'.gpr (by decide), h.r8]
    exact (Offset.add_add _ _ 168).trans (congrArg (fun a => _ + BitVec.ofNat 64 a) (by omega_arith))
  · rw [u₈.other _ (by decide), u₇.gpr, u₆.other _ (by decide), k₅'.gpr (by decide), h.r9]
    exact (Offset.add_add _ _ 168).trans (congrArg (fun a => _ + BitVec.ofNat 64 a) (by omega_arith))

theorem init8_ok (hp : (squeeze8K BA BB).pre σ) :
    WP isa (.block [.mov .rcx (.reg .rdi), .alu .add .rcx (.imm (BitVec.ofNat 32 oBuf)), .mov .r8 (.reg .rcx),
      .mov .r9 (.reg .rsi), .alu .add .r9 (.imm (BitVec.ofNat 32 oBuf)), .mov32 .r10 (.imm 3)]) σ fun s =>
      I8 σ BA BB 0 s ∧ s.gpr .r10 = BitVec.ofNat 64 3 := by
  obtain ⟨_, _, _, _, _, ha, hb⟩ := hp
  refine wp_mov fun s₁ u₁ => wp_addi fun s₂ u₂ => wp_mov fun s₃ u₃ => wp_mov fun s₄ u₄ => wp_addi fun s₅ u₅ => wp_mov32i fun s₆ u₆ => wp_nil ?_
  have hm : s₆.mem = σ.mem := u₆.mem.trans (u₅.mem.trans (u₄.mem.trans (u₃.mem.trans (u₂.mem.trans u₁.mem))))
  have e2 : s₂.gpr .rcx = σ.gpr .rdi + BitVec.ofNat 64 oBuf := by rw [u₂.gpr, u₁.gpr]; rfl
  refine ⟨⟨⟨fun r hr => ?_, u₆.rd.trans (u₅.rd.trans (u₄.rd.trans (u₃.rd.trans (u₂.rd.trans u₁.rd)))),
    u₆.wr.trans (u₅.wr.trans (u₄.wr.trans (u₃.wr.trans (u₂.wr.trans u₁.wr))))⟩, by rw [hm]; exact Frame.refl _ _, ?_, ?_, ?_,
    by rw [hm]; exact ha, by rw [hm]; exact hb⟩, u₆.gpr⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [u₆.other r hr.2.2.2.2.2, u₅.other r hr.2.2.2.2.1, u₄.other r hr.2.2.2.2.1, u₃.other r hr.2.2.2.1, u₂.other r hr.2.1, u₁.other r hr.2.1]
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), e2]
  · rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.gpr, e2, Nat.mul_zero, Nat.add_zero]
  · rw [u₆.other _ (by decide), u₅.gpr, u₄.gpr, u₃.other _ (by decide), u₂.other _ (by decide), u₁.other _ (by decide), Nat.mul_zero, Nat.add_zero]
    rfl

end

theorem squeeze8_correct {BA BB : Nat → List Byte} (hA : ∀ k, (BA k).length = 34) (hB : ∀ k, (BB k).length = 34) (σ : State)
    (hp : (squeeze8K BA BB).pre σ) : ∃ t s', Exec isa squeeze8 σ t s' ∧ abiPreserved σ s' ∧ (squeeze8K BA BB).post σ s' := by
  obtain ⟨t, s', he, h⟩ := WP.seq (WP.mono (init8_ok hp) fun s₀ ⟨h₀, h10⟩ => wp_countdown (N := 3) (cnt := .r10) (by decide) (by decide)
    (I8 σ BA BB) (fun n hn s h _ => step8_ok hA hB hp hn h) (Q := I8 σ BA BB 3) (fun _ h => h) (s := s₀) h₀ h10)
  refine ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he (gprPreserved_of h.keep (by decide) h.fr ?_), h.a, h.b⟩
  obtain ⟨_, hw, _, r₁, r₂, _⟩ := hp
  rw [hw]
  simpa using ⟨r₁, r₂⟩

theorem squeeze8_ct {BA BB : Nat → List Byte} : ConstantTime isa (squeeze8K BA BB).pre (squeeze8K BA BB).pub squeeze8 :=
  VG.Taint.constantTime (A := X86_64.taint) (X86_64.Taint.ofRegs [.rdi, .rsi]) (fun s₁ s₂ _ _ hq => X86_64.Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [hq.1, hq.2.1]) (by taint_decide)

/-! ## The start -/

/-- `start(seeds = rdi, a = rsi, scratch = rdx)`. -/
def startK : Contract isa where
  pre := (sample4KW true).pre
  post s s' := SqM s'.mem (s.gpr .rdx) (seed4 s.mem (s.gpr .rdi)) 0
  pub := sample4K.pub

theorem start_eq : start = .block ((pro ++ Impl.Sha3.X86_64.X4.rcTable .rbx (Impl.MlKem.X86_64.Sample4.oRc / 32) ++ absorb4) ++ epi) := rfl

theorem start_correct (σ : State) (hp : startK.pre σ) : ∃ t s', Exec isa start σ t s' ∧ abiPreserved σ s' ∧ startK.post σ s' := by
  have hp' := S4.preW_of hp
  have h : WP isa start σ fun s' => startK.post σ s' ∧ gprPreserved σ s' := by
    rw [start_eq, WP.block_append_iff]
    refine WP.mono (S4.start_ok hp') fun s h => WP.mono (S4.epi_ok hp' h.env) fun s' ⟨hm, _, hg⟩ => ⟨?_, hg⟩
    refine ⟨fun r hr k hk => ?_, ?_, fun _ _ q hq => absurd hq (by omega_arith)⟩
    · rw [hm]; exact h.rc r hr k hk
    · rw [hm]; exact h.lanes
  obtain ⟨t, s', he, hF⟩ := h
  exact ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he hF.2, hF.1⟩

theorem start_ct : ConstantTime isa startK.pre startK.pub start :=
  VG.Taint.constantTime (A := X86_64.taint) (X86_64.Taint.ofRegs [.rdi, .rsi, .rdx]) (fun s₁ s₂ _ _ hq => X86_64.Taint.agree_ofRegs fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [hq.1, hq.2.1, hq.2.2.1]) (by taint_decide)

/-! ## The end -/

/-- `fin(seeds = rdi, a = rsi, scratch = rdx) -> eax`. -/
def finK : Contract isa where
  pre s := (sample4KW true).pre s ∧ SqM s.mem (s.gpr .rdx) (seed4 s.mem (s.gpr .rdi)) 3
  post := (sample4KW true).post
  pub := sample4K.pub

/-- `fin`, its calls inlined. -/
abbrev finI : Prog isa := .seq (.block pro) (fin4 true true)

theorem proT_ok {σ : State} (hp : finK.pre σ) : WP isa (.block pro) σ (S4.SqTW true σ 0 3) := by
  refine WP.mono (SH.proF_ok (S4.preW_of hp.1)) fun s ⟨h, f⟩ => ?_
  have q := hp.2.frame (by decide) f (by simpa using Offset.base_disjoint (σ.gpr .rdx) (by decide) (by decide))
  exact ⟨h.env, h.r14, q.rc, by rw [Nat.zero_add]; exact q.lanes, fun k hk p hp => by rw [Nat.mul_zero, Nat.zero_add]; exact q.buf k hk p hp⟩

theorem finI_correct (σ : State) (hp : finK.pre σ) : ∃ t s', Exec isa finI σ t s' ∧ abiPreserved σ s' ∧ finK.post σ s' := by
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (proT_ok hp) fun _ h => S4.fin4_ok (S4.preW_of hp.1) h)
  exact ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he hF.2, hF.1⟩

theorem finI_ct : ConstantTime isa finK.pre finK.pub finI := by
  have h : RelCT isa (Rel2 finK.pre finK.pub fun σ s => s = σ) (.block pro) (S4.R4W true fun σ s => S4.SqTW true σ 0 3 s) :=
    RelCT.mono (relInv (I' := fun σ s => S4.SqTW true σ 0 3 s) (fun σ s hp h => by subst h; exact proT_ok hp)
      (taintRel [.rdi, .rsi, .rdx] (fun x y ⟨σ₁, σ₂, _, _, hq, h₁, h₂⟩ r hr => by
        subst h₁ h₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        exacts [hq.1, hq.2.1, hq.2.2.1]) (by taint_decide))) (fun _ _ h => h)
      fun _ _ ⟨σ₁, σ₂, p₁, p₂, hq, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁.1, p₂.1, hq, h₁, h₂⟩
  exact relStart (Q := fun _ _ => True) (RelCT.seq h S4.fin4_ct)

/-! ## The functions, as emitted -/

/-- What a caller needs of a function: it meets `K`, in constant time,
never writes the stack pointer and calls at most three deep. -/
structure FnOk (K : Contract isa) (c : Prog isa) : Prop where
  ok : ∀ s, K.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ K.post s s'
  ct : ConstantTime isa K.pre K.pub c
  nosp : NoSp c
  depth_le : c.depth ≤ 3

/-- The checks of the three functions' instructions, at once. -/
theorem checks8 : Sample4Impl.codeChecks start = true ∧ Sample4Impl.codeChecks squeeze8 = true ∧ Sample4Impl.codeChecks fin = true ∧
    fin.InlineOkN 2 = true := by
  have h : (Sample4Impl.codeChecksB start && (Sample4Impl.codeChecksB squeeze8 && (Sample4Impl.codeChecksB fin && fin.InlineOkN 2))) = true := by
    decide +kernel
  simp only [Bool.and_eq_true] at h
  exact ⟨Sample4Impl.codeChecks_of_B h.1, Sample4Impl.codeChecks_of_B h.2.1, Sample4Impl.codeChecks_of_B h.2.2.1, h.2.2.2⟩

theorem FnOk.of {K : Contract isa} {c : Prog isa} (hc : Sample4Impl.codeChecks c = true)
    (ok : ∀ s, K.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ K.post s s') (ct : ConstantTime isa K.pre K.pub c) : FnOk K c :=
  ⟨ok, ct, (Sample4Impl.codeChecks_spec hc).1, (Sample4Impl.codeChecks_spec hc).2.1⟩

theorem start_fn : FnOk startK start := .of checks8.1 start_correct start_ct

theorem squeeze8_fn {BA BB : Nat → List Byte} (hA : ∀ k, (BA k).length = 34) (hB : ∀ k, (BB k).length = 34) :
    FnOk (squeeze8K BA BB) squeeze8 := .of checks8.2.1 (squeeze8_correct hA hB) squeeze8_ct

theorem fin_inline : fin.inlineAll = finI := by kernel_rfl

theorem finCtr : S4Ctr finK where
  pre _ h := h.1
  rsp _ _ h := h.2.2.2.1
  post s b b' hs := s4Ctr.post s b b' hs.1

theorem fin_fn : FnOk finK fin := by
  have h : ∀ s, finK.pre s → ∃ t s', Exec isa fin.inlineAll s t s' ∧ abiPreserved s s' ∧ finK.post s s' := by
    rw [fin_inline]; exact finI_correct
  exact .of checks8.2.2.1 (finCtr.ok checks8.2.2.2 h) (finCtr.ct checks8.2.2.2 h (by rw [fin_inline]; exact finI_ct))

end VG.Proof.MlKem.X86_64.S8
