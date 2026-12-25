module

public import VerifiedGarbage.Proof.MlKem.X86_64.DcMat16
public import VerifiedGarbage.Proof.MlKem.X86_64.Prf8
public import VerifiedGarbage.Impl.MlKem.X86_64.DecapsLanes
import VerifiedGarbage.Proof.MlKem.X86_64.S4Loop
import VerifiedGarbage.Proof.MlKem.X86_64.S4Squeeze
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.Sha3.Arith
meta import VerifiedGarbage.Impl.MlKem.X86_64.DecapsLanes
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Proof.MlKem.X86_64.FragCall

/-!
# ML-KEM on x86-64: decapsulation's hashes side by side

`kemDecapsMatL` (`Impl/MlKem/X86_64/DecapsLanes.lean`) meets `decapsKM`
(`DcMat16.lean`).
-/

-- separate module: only the decapsulation with the matrix given imports it

@[expose] public section

namespace VG.Proof.MlKem.X86_64.Lanes

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Lanes
open VG.Spec.MlKem
open VG.Spec.Sha3 (keccakF RC bytesAt stateAt xorBytes Repr)
open VG.Proof.Sha3 (byteOf byteOf_eq byteOf_xorBytes byteOf_stateAt ext_bytes)
open VG.Proof.Sha3.X86_64.X4 (q4 la Lanes4 Pre4 wp_vxor wp_vst readW_write256 q4_ymm)
open VG.Proof.Sha3.X86_64 (wp_movi64 wp_movm wp_store wp_xorm wp_mov wp_nil)
open VG.Proof.MlKem.X86_64.S4 (vz_ok)
open VG.Proof.MlKem.X86_64.Prf4 (P0)
open VG.Proof.MlKem.X86_64.Prf8 (Env Fl Fd Ou ofs)
open VG.Proof.MlKem.X86_64.SH (PV P0_lane)
open VG.Proof.Sha3.X86_64.X4 (wp_vmovq wp_vbcast)
open VG.Proof.Sha3.X86_64 (wp_addi)

/-! ## Lanes and bytes -/

/-- A lane, from its bytes. -/
theorem lane_ext {A : Spec.Sha3.State} {i : Nat} (hi : i < 25) {w : BitVec 64}
    (h : ∀ k < 8, byteOf A (8 * i + k) = w.extractLsb' (8 * k) 8) : A[i]! = w := by
  rw [VG.Proof.Sha3.getElem!_eq _ hi]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have e := congrArg (fun x : Byte => x.getLsbD (b % 8)) (h (b / 8) (by omega_arith))
  rw [byteOf_eq A hi (by omega_arith)] at e
  simpa only [BitVec.getLsbD_extractLsb', show b % 8 < 8 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and,
    show 8 * (b / 8) + b % 8 = b by omega_arith] using e

/-- A lane of a state with the `8 n` bytes at `c` XORed into it. -/
theorem xor_lane {A : Spec.Sha3.State} {m : Mem} {c : Addr} {n i : Nat} (hi : i < 25) :
    (xorBytes A (bytesAt m c (8 * n)))[i]! = A[i]! ^^^ (if i < n then m.readW (c + BitVec.ofNat 64 (8 * i)) 64 else 0) := by
  refine lane_ext hi fun k hk => ?_
  rw [byteOf_xorBytes _ _ (by omega_arith), byteOf_eq A hi hk, ← VG.Proof.Sha3.getElem!_eq _ hi]
  split
  · next h =>
    rw [BitVec.extractLsb'_xor, byte_readW _ _ (by omega_arith), Offset.add_add]
    exact congrArg (_ ^^^ ·) (VG.Proof.MlKem.bytesAt_getD _ _ (by omega_arith))
  · next h =>
    rw [show A[i]! ^^^ 0 = A[i]! from BitVec.xor_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [VG.Proof.MlKem.bytesAt_length]; omega_arith)]
    exact BitVec.xor_zero

/-- `stateAt`, by its lanes. -/
theorem stateAt_ext {m : Mem} {p : Addr} {A : Spec.Sha3.State}
    (h : ∀ i < 25, m.readW (p + BitVec.ofNat 64 (8 * i)) 64 = A[i]!) : stateAt m p = A := by
  apply Vector.ext
  intro i hi
  rw [← VG.Proof.Sha3.getElem!_eq A hi, ← h i hi]
  simp [stateAt]

theorem stateAt_lane (m : Mem) (p : Addr) {i : Nat} (hi : i < 25) :
    (stateAt m p)[i]! = m.readW (p + BitVec.ofNat 64 (8 * i)) 64 := by
  rw [VG.Proof.Sha3.getElem!_eq _ hi]; simp [stateAt]

/-! ## Copies of words -/

/-- `m` words from `b + f i` to `d + g i`, through `rax`. -/
def wcopy (b d : Reg) (f g : Nat → Nat) (m : Nat) : List Instr :=
  (List.range m).flatMap fun i => [.mov .rax (.mem (at_ b (f i))), .store (at_ d (g i)) .rax]

/-- What `wcopy` does: the words `V i` at `D + g i`, and every other word at `D + e` as it was. -/
structure Wc (s : State) (D : Addr) (l : Nat) (g : Nat → Nat) (V : Nat → BitVec 64) (m : Nat) (s' : State) : Prop where
  keep : Keep [.rax] s s'
  fr : Frame [⟨D, l⟩] s.mem s'.mem
  val : ∀ i < m, s'.mem.readW (D + BitVec.ofNat 64 (g i)) 64 = V i
  oth : ∀ e, e + 8 ≤ l → (∀ i < m, e + 8 ≤ g i ∨ g i + 8 ≤ e) →
    s'.mem.readW (D + BitVec.ofNat 64 e) 64 = s.mem.readW (D + BitVec.ofNat 64 e) 64

theorem wcopy_ok {s : State} {b d : Reg} {f g : Nat → Nat} {m l : Nat} {B D : Addr} {V : Nat → BitVec 64}
    (hb : b ≠ .rax) (hd : d ≠ .rax) (eb : s.gpr b = B) (ed : s.gpr d = D) (hl : l < 2 ^ 63)
    (hr : ∀ i < m, InRegions (s.rd ++ s.wr) (B + BitVec.ofNat 64 (f i)) 8) (hw : (⟨D, l⟩ : Region) ∈ s.wr)
    (hv : ∀ i < m, s.mem.readW (B + BitVec.ofNat 64 (f i)) 64 = V i)
    (hs : ∀ i < m, Region.Disjoint ⟨B + BitVec.ofNat 64 (f i), 8⟩ ⟨D, l⟩)
    (hg : ∀ i < m, g i + 8 ≤ l) (hgg : ∀ i < m, ∀ j < i, g j + 8 ≤ g i) :
    WP isa (.block (wcopy b d f g m)) s (Wc s D l g V m) := by
  refine wp_range_flatMap (M := isa) (Wc s D l g V) (fun i s₁ hi h => ?_) m (Nat.le_refl _) s
    ⟨Keep.refl _ _, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
  refine wp_movm (a := B + BitVec.ofNat 64 (f i)) (by rw [ea_at, h.keep.gpr (by simpa using hb), eb])
    (by rw [h.keep.2.1, h.keep.2.2]; exact hr i hi) fun s₂ u₂ => ?_
  have hgi := hg i hi
  refine wp_store (a := D + BitVec.ofNat 64 (g i)) (by rw [ea_at, u₂.other _ hd, h.keep.gpr (by simpa using hd), ed])
    ⟨_, by rw [u₂.wr, h.keep.2.2]; exact hw, Offset.contains_base _ hgi (by omega_using [hgi, hl])⟩ fun s₃ g₃ m₃ r₃ w₃ => wp_nil ?_
  have e₃ : s₃.mem = s₁.mem.writeW (D + BitVec.ofNat 64 (g i)) (V i) := by
    rw [m₃, u₂.mem, u₂.gpr, ← hv i hi]
    refine congrArg _ (h.fr.readW (r := ⟨B + BitVec.ofNat 64 (f i), 8⟩) (Region.contains_self _ _)
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact hs i hi) (by decide))
  refine ⟨(h.keep.trans (rs' := [.rax]) ⟨fun r hr => by rw [g₃]; exact u₂.other r (by simpa using hr), r₃.trans u₂.rd, w₃.trans u₂.wr⟩).mono (by decide),
    ?_, fun j hj => ?_, fun e he ho => ?_⟩
  · rw [e₃]
    exact h.fr.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ hgi (by omega_using [hgi, hl]))
  · rw [e₃]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · have := hgg i hi j hj'
      exact (readW_writeW_off s₁.mem D _ (n := 8) (by omega_using [this, hgi, hl]) (by omega_using [hgi, hl]) (.inl this)).trans (h.val j hj')
    · exact Mem.readW_writeW_self64 ..
  · rw [e₃]
    exact (readW_writeW_off s₁.mem D _ (n := 8) (by omega_using [he, hl]) (by omega_using [hgi, hl]) (ho i (Nat.lt_succ_self _))).trans
      (h.oth e he fun j hj => ho j (Nat.lt_succ_of_lt hj))

/-! ## `PRF₂` and another block of `J` -/

/-- `prf7j`, or `prf3j`, for `n` outputs, from index `N`. -/
def prfjK (N n : Nat) : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rsi, 32⟩, ⟨s.gpr .rcx, 136⟩] ∧
    s.wr = [⟨s.gpr .rdi, 2368⟩, ⟨s.gpr .r8, 128 * n⟩, ⟨s.gpr .rax, 200⟩] ∧
    (s.gpr .rdx = BitVec.ofNat 64 n ∧ s.gpr .r9 = BitVec.ofNat 64 (0x1f00 + N)) ∧
    (Region.Disjoint ⟨s.gpr .rdi, 2368⟩ ⟨s.gpr .r8, 128 * n⟩ ∧ Region.Disjoint ⟨s.gpr .rdi, 2368⟩ ⟨s.gpr .rsi, 32⟩ ∧
      Region.Disjoint ⟨s.gpr .rdi, 2368⟩ ⟨s.gpr .rcx, 136⟩ ∧ Region.Disjoint ⟨s.gpr .rdi, 2368⟩ ⟨s.gpr .rax, 200⟩ ∧
      Region.Disjoint ⟨s.gpr .r8, 128 * n⟩ ⟨s.gpr .rax, 200⟩) ∧
    (retR s).Disjoint ⟨s.gpr .rdi, 2368⟩ ∧ (retR s).Disjoint ⟨s.gpr .r8, 128 * n⟩ ∧ (retR s).Disjoint ⟨s.gpr .rax, 200⟩
  post s s' := (∀ i < n, bytesAt s'.mem (s.gpr .r8 + BitVec.ofNat 64 (128 * i)) 128 =
      prf 2 (bytesAt s.mem (s.gpr .rsi) 32) (BitVec.ofNat 8 (N + i))) ∧
    stateAt s'.mem (s.gpr .rax) = keccakF (xorBytes (stateAt s.mem (s.gpr .rax)) (bytesAt s.mem (s.gpr .rcx) 136))
  pub s₁ s₂ := (s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧
    s₁.gpr .rax = s₂.gpr .rax) ∧ s₁.gpr .rsp = s₂.gpr .rsp

/-- What `prf7j` and `prf3j` need beyond `prf8`. -/
structure EnvJ (σ : State) (n : Nat) : Prop extends Env σ n where
  rC : (⟨σ.gpr .rcx, 136⟩ : Region) ∈ σ.rd
  wJ : (⟨σ.gpr .r11, 200⟩ : Region) ∈ σ.wr
  dC : Region.Disjoint ⟨σ.gpr .rdi, 2368⟩ ⟨σ.gpr .rcx, 136⟩
  dJ : Region.Disjoint ⟨σ.gpr .rdi, 2368⟩ ⟨σ.gpr .r11, 200⟩
  dOJ : Region.Disjoint ⟨σ.gpr .r8, 128 * n⟩ ⟨σ.gpr .r11, 200⟩

/-- `J`'s state, with the block absorbed. -/
abbrev JX (σ : State) : Spec.Sha3.State := xorBytes (stateAt σ.mem (σ.gpr .r11)) (bytesAt σ.mem (σ.gpr .rcx) 136)

/-- The states of `prf7j`, before the permutation. -/
abbrev A7 (σ : State) (N i : Nat) : Spec.Sha3.State :=
  if i = 7 then JX σ else P0 (bytesAt σ.mem (σ.gpr .rsi) 32) (BitVec.ofNat 8 (N + i))

section
variable {σ : State} {N n : Nat} {s : State} (hp : EnvJ σ n)
include hp

/-- While the last state is written: its first `c` lanes. -/
structure La (σ : State) (N c : Nat) (s : State) : Prop where
  keep : Keep [.rax, .r9] σ s
  fr : Frame [⟨σ.gpr .rdi, 2368⟩] σ.mem s.mem
  st : ∀ i < 8, ∀ j < 25, (i = 7 → j < c) →
    s.mem.readW (σ.gpr .rdi + BitVec.ofNat 64 (ofs i + 32 * j)) 64 = (A7 σ N i)[j]!

/-- A lane of `J`'s state, with its word of the block absorbed, in `rax`. -/
theorem wp_laneAt {rs : List Reg} {o c : Nat} (hc : c < 25) (k : Keep rs σ s) (h11 : Reg.r11 ∉ rs) (hcx : Reg.rcx ∉ rs)
    (hf : Frame [⟨σ.gpr .rdi, 2368⟩] σ.mem s.mem) {Q : State → Prop}
    (st : ∀ s₁ : State, s₁.mem = s.mem → Keep [.rax] s s₁ → s₁.gpr .rax = (JX σ)[c]! → WP isa (.block [.store (at_ .rdi (o + 32 * c)) .rax]) s₁ Q) :
    WP isa (.block (laneAt o c)) s Q := by
  have eJ : s.mem.readW (σ.gpr .r11 + BitVec.ofNat 64 (8 * c)) 64 = σ.mem.readW (σ.gpr .r11 + BitVec.ofNat 64 (8 * c)) 64 :=
    hf.readW (r := ⟨σ.gpr .r11, 200⟩) (Offset.contains_base _ (by omega_arith) (by omega_arith))
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.dJ.symm) (by decide)
  refine wp_movm (a := σ.gpr .r11 + BitVec.ofNat 64 (8 * c)) (by rw [ea_at, k.gpr h11])
    ⟨_, List.mem_append_right _ (by rw [k.2.2]; exact hp.wJ), Offset.contains_base _ (by omega_arith) (by omega_arith)⟩ fun s₁ u₁ => ?_
  have k₁ : Keep [.rax] s s₁ := ⟨fun r hr => u₁.other r (by rintro rfl; exact hr (by decide)), u₁.rd, u₁.wr⟩
  have e := xor_lane (A := stateAt σ.mem (σ.gpr .r11)) (m := σ.mem) (c := σ.gpr .rcx) (n := 17) hc
  rw [stateAt_lane _ _ hc] at e
  by_cases h17 : c < 17
  · rw [ite_eq_left h17] at e ⊢
    refine wp_xorm (a := σ.gpr .rcx + BitVec.ofNat 64 (8 * c)) (by rw [ea_at, u₁.other _ (by decide), k.gpr hcx])
      ⟨⟨σ.gpr .rcx, 136⟩, List.mem_append_left _ (by rw [u₁.rd, k.2.1]; exact hp.rC), Offset.contains_base _ (by omega_arith) (by omega_arith)⟩
      fun s₂ u₂ => st s₂ (u₂.mem.trans u₁.mem)
        ((k₁.trans (rs' := [.rax]) ⟨fun r hr => u₂.other r (by rintro rfl; exact hr (by decide)), u₂.rd, u₂.wr⟩).mono (by decide)) ?_
    rw [u₂.gpr, u₁.gpr, eJ, u₁.mem, hf.readW (r := ⟨σ.gpr .rcx, 136⟩) (Offset.contains_base _ (by omega_arith) (by omega_arith))
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.dC.symm) (by decide)]
    exact e.symm
  · rw [ite_eq_right h17] at e ⊢
    refine st s₁ u₁.mem k₁ ?_
    rw [u₁.gpr, eJ]
    exact (e.trans BitVec.xor_zero).symm

theorem lane_ok {c : Nat} (hc : c < 25) (h : La σ N c s) : WP isa (.block (lane c)) s (La σ N (c + 1)) := by
  refine wp_laneAt hp hc h.keep (by decide) (by decide) h.fr fun s₁ m₁ k₁ e₁ => ?_
  refine wp_store (a := σ.gpr .rdi + BitVec.ofNat 64 (824 + 32 * c)) (by rw [ea_at, k₁.gpr (by decide), h.keep.gpr (by decide)])
    ⟨_, by rw [k₁.2.2, h.keep.2.2]; exact hp.wW, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩
    fun s₂ g₂ m₂ r₂ w₂ => wp_nil ⟨((h.keep.trans k₁).trans (rs' := []) ⟨fun r _ => by rw [g₂], r₂, w₂⟩).mono (by decide), ?_, fun i hi j hj hl => ?_⟩
  · rw [m₂, m₁]
    exact h.fr.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_arith) (by omega_arith))
  · rw [m₂, m₁, e₁]
    by_cases e : i = 7 ∧ j = c
    · obtain ⟨rfl, rfl⟩ := e
      exact Mem.readW_writeW_self64 ..
    · have : ofs i = 800 * (i % 2) + 8 * (i / 2) := rfl
      have h' := Prf8.ofs_le hi
      exact (readW_writeW_off s.mem (σ.gpr .rdi) _ (n := 8) (by omega_arith) (by omega_arith) (by omega_arith)).trans
        (h.st i hi j hj fun e7 => by have := hl e7; omega_arith)

theorem lanes_ok (hN : N + 8 ≤ 256) {v : BitVec 64} (f : Fl σ N v (fun _ _ => True) s) :
    WP isa (.block ((List.range 25).flatMap lane)) s (Fd σ (A7 σ N)) := by
  have d := f.fd hN
  refine WP.mono (wp_range_flatMap (M := isa) (La σ N) (fun c s hc h => lane_ok hp hc h) 25 (Nat.le_refl _) s
    ⟨d.keep, d.fr, fun i hi j hj h => ?_⟩) fun s h => ⟨h.keep, h.fr, fun i hi j hj => h.st i hi j hj fun _ => hj⟩
  have : i ≠ 7 := fun e => absurd (h e) (Nat.not_lt_zero _)
  rw [d.st i hi j hj, A7, ite_eq_right this]

/-- The last state to `J`'s, once the outputs are written. -/
theorem back_ok {S : Nat → Spec.Sha3.State} {i : Nat} (h : Ou σ S n i (16 * n) s) :
    WP isa (.block back) s fun s' => Keep [.rax, .rcx] s s' ∧ Frame [⟨σ.gpr .r11, 200⟩] s.mem s'.mem ∧ stateAt s'.mem (σ.gpr .r11) = S 7 := by
  have wsub : ∀ {is : List Instr} {Q : State → Prop}, (∀ s', VG.Proof.Sha3.X86_64.Upd s s' .rcx (s.gpr .rcx - (1544#32).signExtend 64) →
      WP isa (.block is) s' Q) → WP isa (.block (.alu .sub .rcx (.imm 1544) :: is)) s Q := fun k =>
    VG.Proof.Sha3.X86_64.WP.cons rfl (k _ (VG.Proof.Sha3.X86_64.Upd.flags _ _ _ _ _ _))
  refine wsub fun s₁ u₁ => ?_
  have k₁ : Keep [.rcx] s s₁ := ⟨fun r hr => u₁.other r (by simpa using hr), u₁.rd, u₁.wr⟩
  have e₁ : s₁.gpr .rcx = σ.gpr .rdi + BitVec.ofNat 64 824 := by
    rw [u₁.gpr, h.rcx, show (1544#32).signExtend 64 = BitVec.ofNat 64 1544 by decide]
    exact Offset.add_ofNat_sub _ (by decide)
  have mW : (⟨σ.gpr .rdi, 2368⟩ : Region) ∈ s₁.rd ++ s₁.wr := List.mem_append_right _ (by rw [u₁.wr, h.keep.2.2]; exact hp.wW)
  refine WP.mono (wcopy_ok (b := .rcx) (d := .r11) (f := fun i => 32 * i) (g := fun i => 8 * i) (m := 25) (l := 200) (V := fun i => (S 7)[i]!)
    (by decide) (by decide) e₁ (by rw [u₁.other _ (by decide), h.keep.gpr (by decide)]) (by decide)
    (fun i hi => ⟨_, mW, by rw [Offset.add_add]; exact Offset.contains_base _ (by omega_arith) (by omega_arith)⟩)
    (by rw [u₁.wr, h.keep.2.2]; exact hp.wJ)
    (fun i hi => by rw [Offset.add_add, u₁.mem]; exact h.st 7 (by decide) i hi)
    (fun i hi => by rw [Offset.add_add]; exact hp.dJ.sub_left (Offset.sub_base _ (by omega_arith)))
    (fun i hi => by omega_arith) fun i hi j hj => by omega_arith) fun s' w => ⟨(k₁.trans w.keep).mono (by decide), u₁.mem ▸ w.fr, stateAt_ext w.val⟩

end

/-- After `J`'s state's address is in `r11`. -/
theorem EnvJ.of {σ σ' : State} {N n : Nat} (hp : (prfjK N n).pre σ) (u : VG.Proof.Sha3.X86_64.Upd σ σ' .r11 (σ.gpr .rax)) : EnvJ σ' n := by
  obtain ⟨hr, hw, ⟨hdx, h9⟩, ⟨dO, dS, dC, dJ, dOJ⟩, -⟩ := hp
  have g (r : Reg) (h : r ≠ .r11) : σ'.gpr r = σ.gpr r := u.other r h
  constructor
  constructor
  all_goals simp only [g .rdi (by decide), g .rsi (by decide), g .r8 (by decide), g .rdx (by decide), g .rcx (by decide), u.gpr, u.rd, u.wr, hr, hw]
  exacts [List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..), List.mem_cons_self .., hdx, dO, dS,
    List.mem_cons_of_mem _ (List.mem_cons_self ..), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), dC, dJ, dOJ]

/-- The end of `prf7j` and `prf3j`: the outputs written, `J`'s state then, and the upper halves cleared. -/
theorem prfj_end {σ σ' s₄ s₅ s₆ : State} {N n m i J : Nat} {p : Nat → Nat} {S : Nat → Spec.Sha3.State} (hp : (prfjK N n).pre σ)
    (u : VG.Proof.Sha3.X86_64.Upd σ σ' .r11 (σ.gpr .rax)) (h₄ : Prf8.Oc σ' p m S n i (16 * n) s₄)
    (hS : ∀ i < n, S i = keccakF (P0 (bytesAt σ'.mem (σ'.gpr .rsi) 32) (BitVec.ofNat 8 (N + i)))) (hJ : S J = keccakF (JX σ'))
    (h₅ : Keep [.rax, .rcx] s₄ s₅ ∧ Frame [⟨σ'.gpr .r11, 200⟩] s₄.mem s₅.mem ∧ stateAt s₅.mem (σ'.gpr .r11) = S J)
    (h₆ : s₆.mem = s₅.mem ∧ Keep [] s₅ s₆) : gprPreserved σ s₆ ∧ (prfjK N n).post σ s₆ := by
  obtain ⟨-, -, -, ⟨-, -, -, -, dOJ⟩, hR, hR', hR''⟩ := hp
  obtain ⟨k₅, f₅, e₅⟩ := h₅
  obtain ⟨m, k⟩ := h₆
  have g (r : Reg) (h : r ≠ .r11) : σ'.gpr r = σ.gpr r := u.other r h
  have k' : Keep [.r11] σ σ' := ⟨fun r hr => u.other r (by simpa using hr), u.rd, u.wr⟩
  have fr : Frame [⟨σ.gpr .rdi, 2368⟩, ⟨σ.gpr .r8, 128 * n⟩, ⟨σ.gpr .rax, 200⟩] σ.mem s₆.mem := by
    have a := h₄.fr
    rw [g _ (by decide), g _ (by decide), u.mem] at a
    rw [u.gpr] at f₅
    rw [m]
    refine (a.sub fun r hr => ⟨r, ?_, fun _ h => h⟩).trans (f₅.sub fun r hr => ⟨r, ?_, fun _ h => h⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      exact hr.elim .inl fun h => .inr (.inl h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      exact .inr (.inr hr)
  refine ⟨gprPreserved_of (((k'.trans h₄.keep).trans k₅).trans k) (by decide) fr fun r hr => ?_, fun i hi => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    exacts [hR, hR', hR'']
  · have o := h₄.out hi (hS i hi)
    rw [g _ (by decide), g _ (by decide), u.mem] at o
    rw [m, ← o]
    refine VG.Proof.MlKem.bytesAt_frame f₅ (fun r hr => ?_) (by decide)
    rw [List.mem_singleton.mp hr, u.gpr]
    exact dOJ.sub_left (Offset.sub_base _ (by omega_using [hi]))
  · rw [m, ← u.gpr, e₅, hJ]
    simp only [JX, u.mem, g .rcx (by decide)]

theorem prf7jI_ok {N n : Nat} (hN : N + 8 ≤ 256) (hn0 : 0 < n) (hn : n ≤ 7) (σ : State) (hp : (prfjK N n).pre σ) :
    ∃ t s', Exec isa prf7jI σ t s' ∧ abiPreserved σ s' ∧ (prfjK N n).post σ s' := by
  have h : WP isa prf7jI σ fun s' => gprPreserved σ s' ∧ (prfjK N n).post σ s' := by
    refine WP.seq (wp_mov fun σ' u => ?_)
    have E := EnvJ.of hp u
    rw [WP.block_append_iff]
    refine WP.mono (Prf8.fill_ok E.toEnv (N := N) ((u.other _ (by decide)).trans hp.2.2.1.2)) fun s₀ ⟨v, f⟩ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (lanes_ok E hN f) fun s₁ f₁ => ?_
    have P := Prf8.perm_ok E.toEnv f₁
    rw [WP.seq_iff] at P
    refine WP.mono P fun s₂ P₂ => WP.seq (WP.mono P₂ fun s₃ ⟨h₃, e₃⟩ => WP.seq (WP.mono (Prf8.loop_ok E.toEnv hn0 (by omega_using [hn]) h₃ e₃) fun s₄ ⟨i₄, h₄⟩ => ?_))
    rw [WP.block_append_iff]
    exact WP.mono (back_ok E h₄) fun s₅ h₅ => WP.mono (vz_ok s₅) fun s₆ h₆ => prfj_end hp u h₄.toOc
      (fun i hi => by simp only [A7, ite_eq_right (show ¬ i = 7 by omega_using [hi, hn])]) (by simp only [A7, ite_true]) h₅ h₆
  obtain ⟨t, s', he, hq⟩ := h
  exact ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he hq.1, hq.2⟩

/-- The return address of a call, which `Clear` keeps apart from the buffers, is all that a call changes. -/
theorem patch_hole (H : Region) (b : State) (hv : Mem) (u : Nat → BitVec 64) : Frame [H] b.mem (b.patch H hv u).mem :=
  fun _ hx => State.patch_mem (u := u) (hx _ (List.mem_singleton_self _))

/-! ## `G` and `J`'s first block -/

/-- `jg`. -/
def jgK : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rsi, 32⟩, ⟨s.gpr .rdx, 64⟩, ⟨s.gpr .rcx, 104⟩] ∧
    s.wr = [⟨s.gpr .rdi, 2368⟩, ⟨s.gpr .r8, 64⟩, ⟨s.gpr .r9, 200⟩] ∧
    (Region.Disjoint ⟨s.gpr .rdi, 2368⟩ ⟨s.gpr .rsi, 32⟩ ∧ Region.Disjoint ⟨s.gpr .rdi, 2368⟩ ⟨s.gpr .rdx, 64⟩ ∧
      Region.Disjoint ⟨s.gpr .rdi, 2368⟩ ⟨s.gpr .rcx, 104⟩ ∧ Region.Disjoint ⟨s.gpr .rdi, 2368⟩ ⟨s.gpr .r8, 64⟩ ∧
      Region.Disjoint ⟨s.gpr .rdi, 2368⟩ ⟨s.gpr .r9, 200⟩ ∧ Region.Disjoint ⟨s.gpr .r8, 64⟩ ⟨s.gpr .r9, 200⟩) ∧
    (retR s).Disjoint ⟨s.gpr .rdi, 2368⟩ ∧ (retR s).Disjoint ⟨s.gpr .r8, 64⟩ ∧ (retR s).Disjoint ⟨s.gpr .r9, 200⟩
  post s s' := bytesAt s'.mem (s.gpr .r8) 64 =
      Spec.Sha3.sha3_512 (bytesAt s.mem (s.gpr .rsi) 32 ++ bytesAt s.mem (s.gpr .rdx) 32) ∧
    Repr s'.mem (s.gpr .r9) 136 (bytesAt s.mem (s.gpr .rdx + BitVec.ofNat 64 32) 32 ++ bytesAt s.mem (s.gpr .rcx) 104)
  pub s₁ s₂ := (s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧
    s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .r9 = s₂.gpr .r9) ∧ s₁.gpr .rsp = s₂.gpr .rsp

/-- The state whose permutation is the padded 64 bytes `Bs` (one block of SHA3-512). -/
def G0 (Bs : List Byte) : Spec.Sha3.State :=
  VG.Proof.Sha3.xorByte (VG.Proof.Sha3.xorByte (VG.Proof.Sha3.Rep 72 Bs) 64 0x06) 71 0x80

theorem padded_G0 {Bs : List Byte} (h : Bs.length = 64) :
    VG.Proof.MlKem.padded 72 Spec.Sha3.sha3Suffix Bs = keccakF (G0 Bs) := by
  rw [VG.Proof.MlKem.padded, VG.Proof.Sha3.absorb_pad (by decide) (by decide), h]; rfl

theorem byteOf_zero {q : Nat} (hq : q < 200) : byteOf Spec.Sha3.zero q = 0 := by
  simp only [byteOf, Spec.Sha3.zero, getElem!_pos (Vector.replicate 25 (0 : BitVec 64)) (q / 8) (by omega_arith),
    Vector.getElem_replicate]
  apply BitVec.eq_of_getLsbD_eq; intro j _; simp

theorem byteOf_G0 {Bs : List Byte} (h : Bs.length = 64) {q : Nat} (hq : q < 200) :
    byteOf (G0 Bs) q = if q < 64 then Bs.getD q 0 else if q = 64 then 0x06 else if q = 71 then 0x80 else 0 := by
  have ha : Spec.Sha3.absorb 72 Bs = Spec.Sha3.zero := by simp [Spec.Sha3.absorb, h]
  have hr : byteOf (VG.Proof.Sha3.Rep 72 Bs) q = Bs.getD q 0 := by
    rw [VG.Proof.Sha3.Rep, ha, byteOf_xorBytes _ _ hq, byteOf_zero hq, h, show 72 * (64 / 72) = 0 from rfl, List.drop_zero]
    exact BitVec.zero_xor
  have hd : ∀ q, 64 ≤ q → Bs.getD q 0 = 0 := fun q hq' => by
    rw [List.getD, List.getElem?_eq_none (by omega_using [h, hq'])]; rfl
  rw [G0, VG.Proof.Sha3.byteOf_xorByte _ _ _ hq, VG.Proof.Sha3.byteOf_xorByte _ _ _ hq, hr]
  by_cases e1 : q < 64
  · rw [ite_eq_right (show ¬ q = 71 by omega_using [e1]), ite_eq_right (show ¬ q = 64 by omega_using [e1]), ite_eq_left e1]
  · rw [ite_eq_right e1, hd q (by omega_using [e1])]
    by_cases e2 : q = 64
    · rw [ite_eq_right (show ¬ q = 71 by omega_using [e2]), ite_eq_left e2, ite_eq_left e2]; exact BitVec.zero_xor
    · rw [ite_eq_right e2, ite_eq_right e2]
      by_cases e3 : q = 71
      · rw [ite_eq_left e3, ite_eq_left e3]; exact BitVec.zero_xor
      · rw [ite_eq_right e3, ite_eq_right e3]

/-- Two pieces of memory, as one list of bytes. -/
theorem getD_two {m : Mem} {p q : Addr} {a b j : Nat} :
    (bytesAt m p a ++ bytesAt m q b).getD j 0 =
      if j < a then m (p + BitVec.ofNat 64 j) else if j < a + b then m (q + BitVec.ofNat 64 (j - a)) else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append, VG.Proof.MlKem.bytesAt_length]
  split
  · next h => rw [← List.getD_eq_getElem?_getD]; exact VG.Proof.MlKem.bytesAt_getD _ _ h
  · next h =>
    rw [← List.getD_eq_getElem?_getD]
    split
    · next h' => exact VG.Proof.MlKem.bytesAt_getD _ _ (by omega_arith)
    · next h' => rw [List.getD, List.getElem?_eq_none (by rw [VG.Proof.MlKem.bytesAt_length]; omega_arith)]; rfl

section
variable (σ : State)

/-- The two padded blocks. -/
abbrev gMsg : List Byte := bytesAt σ.mem (σ.gpr .rsi) 32 ++ bytesAt σ.mem (σ.gpr .rdx) 32
abbrev jMsg : List Byte := bytesAt σ.mem (σ.gpr .rdx + BitVec.ofNat 64 32) 32 ++ bytesAt σ.mem (σ.gpr .rcx) 104

/-- The states before the permutation. -/
def B4 (k : Nat) : Spec.Sha3.State :=
  if k = 0 then G0 (gMsg σ) else if k = 1 then xorBytes Spec.Sha3.zero (jMsg σ) else Spec.Sha3.zero

/-- A word of an input. -/
abbrev inW (r : Reg) (i : Nat) : BitVec 64 := σ.mem.readW (σ.gpr r + BitVec.ofNat 64 (8 * i)) 64

/-- The words of the states, as the pieces of `jgZero` and `jgFill` write them. -/
def F0 (r k : Nat) : BitVec 64 := if r = 8 ∧ k = 0 then 0x8000000000000006#64 else 0
def F1 (r k : Nat) : BitVec 64 := if k = 0 ∧ 0 ≤ r ∧ r < 0 + 4 then inW σ .rsi (0 + (r - 0)) else F0 r k
def F2 (r k : Nat) : BitVec 64 := if k = 0 ∧ 4 ≤ r ∧ r < 4 + 4 then inW σ .rdx (0 + (r - 4)) else F1 σ r k
def F3 (r k : Nat) : BitVec 64 := if k = 1 ∧ 0 ≤ r ∧ r < 0 + 4 then inW σ .rdx (4 + (r - 0)) else F2 σ r k
def F4 (r k : Nat) : BitVec 64 := if k = 1 ∧ 4 ≤ r ∧ r < 4 + 13 then inW σ .rcx (0 + (r - 4)) else F3 σ r k

theorem inW_byte (r : Reg) (i : Nat) {k : Nat} (hk : k < 8) :
    (inW σ r i).extractLsb' (8 * k) 8 = σ.mem (σ.gpr r + BitVec.ofNat 64 (8 * i + k)) := by
  rw [inW, byte_readW _ _ (by omega_arith), Offset.add_add]

theorem zero_byte {k : Nat} : (0 : BitVec 64).extractLsb' (8 * k) 8 = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro j _; simp

theorem b4_lane {r k : Nat} (hr : r < 25) : (B4 σ k)[r]! = F4 σ r k := by
  refine lane_ext hr fun j hj => ?_
  have hq : 8 * r + j < 200 := by omega_arith
  by_cases h0 : k = 0
  · subst h0
    have e4 : F4 σ r 0 = F2 σ r 0 := by simp only [F4, F3, Nat.zero_ne_one, false_and, ite_false]
    rw [B4, ite_eq_left rfl, byteOf_G0 (by rw [List.length_append, VG.Proof.MlKem.bytesAt_length, VG.Proof.MlKem.bytesAt_length]) hq, getD_two, e4]
    by_cases h1 : r < 4
    · rw [ite_eq_left (by omega_arith), ite_eq_left (by omega_arith), F2, ite_eq_right (by omega_arith), F1, ite_eq_left (by omega_arith), inW_byte σ _ _ hj]
      simp only [Nat.zero_add, Nat.sub_zero]
    · by_cases h2 : r < 8
      · rw [ite_eq_left (by omega_arith), ite_eq_right (by omega_arith), ite_eq_left (by omega_arith), F2, ite_eq_left (by omega_arith), inW_byte σ _ _ hj,
          show 8 * (0 + (r - 4)) + j = 8 * r + j - 32 by omega_arith]
      · have e2 : F2 σ r 0 = F0 r 0 := by
          rw [F2, ite_eq_right (by omega_arith), F1, ite_eq_right (by omega_arith)]
        rw [ite_eq_right (by omega_arith), e2]
        by_cases h3 : r = 8
        · subst h3
          rw [show F0 8 0 = 0x8000000000000006#64 from ite_eq_left ⟨rfl, rfl⟩]
          exact (by decide : ∀ j < 8, (if 8 * 8 + j = 64 then (0x06 : Byte) else if 8 * 8 + j = 71 then 0x80 else 0) =
            (0x8000000000000006#64).extractLsb' (8 * j) 8) j hj
        · rw [show F0 r 0 = 0 from ite_eq_right (fun h => h3 h.1), ite_eq_right (by omega_arith), ite_eq_right (by omega_arith)]
          exact zero_byte.symm
  · by_cases h1 : k = 1
    · subst h1
      rw [B4, ite_eq_right h0, ite_eq_left rfl, byteOf_xorBytes _ _ hq, byteOf_zero hq, getD_two, F4]
      refine BitVec.zero_xor.trans ?_
      by_cases h1 : r < 4
      · rw [ite_eq_left (by omega_arith), ite_eq_right (by omega_arith), F3, ite_eq_left (by omega_arith), inW_byte σ _ _ hj, Offset.add_add,
          show 8 * (4 + (r - 0)) + j = 32 + (8 * r + j) by omega_arith]
      · by_cases h2 : r < 17
        · rw [ite_eq_right (by omega_arith), ite_eq_left (by omega_arith), ite_eq_left (by omega_arith), inW_byte σ _ _ hj,
            show 8 * (0 + (r - 4)) + j = 8 * r + j - 32 by omega_arith]
        · rw [ite_eq_right (by omega_arith), ite_eq_right (by omega_arith), ite_eq_right (by omega_arith), F3, ite_eq_right (by omega_arith), F2,
            ite_eq_right (by omega_arith), F1, ite_eq_right (by omega_arith), F0, ite_eq_right (by omega_arith)]
          exact zero_byte.symm
    · rw [B4, ite_eq_right h0, ite_eq_right h1, byteOf_zero hq, F4, ite_eq_right (by omega_arith), F3, ite_eq_right (by omega_arith), F2,
        ite_eq_right (by omega_arith), F1, ite_eq_right (by omega_arith), F0, ite_eq_right (by omega_arith)]
      exact zero_byte.symm

end

/-- What `jg` needs of the state it starts in. -/
structure EnvG (σ : State) : Prop where
  wW : (⟨σ.gpr .rdi, 2368⟩ : Region) ∈ σ.wr
  wG : (⟨σ.gpr .r8, 64⟩ : Region) ∈ σ.wr
  wJ : (⟨σ.gpr .r9, 200⟩ : Region) ∈ σ.wr
  rM : (⟨σ.gpr .rsi, 32⟩ : Region) ∈ σ.rd
  rH : (⟨σ.gpr .rdx, 64⟩ : Region) ∈ σ.rd
  rC : (⟨σ.gpr .rcx, 104⟩ : Region) ∈ σ.rd
  dM : Region.Disjoint ⟨σ.gpr .rdi, 2368⟩ ⟨σ.gpr .rsi, 32⟩
  dH : Region.Disjoint ⟨σ.gpr .rdi, 2368⟩ ⟨σ.gpr .rdx, 64⟩
  dC : Region.Disjoint ⟨σ.gpr .rdi, 2368⟩ ⟨σ.gpr .rcx, 104⟩
  dG : Region.Disjoint ⟨σ.gpr .rdi, 2368⟩ ⟨σ.gpr .r8, 64⟩
  dJ : Region.Disjoint ⟨σ.gpr .rdi, 2368⟩ ⟨σ.gpr .r9, 200⟩
  dGJ : Region.Disjoint ⟨σ.gpr .r8, 64⟩ ⟨σ.gpr .r9, 200⟩

/-- While `jg`'s working space is filled: the words `F r k` of the states. -/
structure Jf (σ : State) (F : Nat → Nat → BitVec 64) (s : State) : Prop where
  keep : Keep [.rax] σ s
  fr : Frame [⟨σ.gpr .rdi, 2368⟩] σ.mem s.mem
  st : ∀ r < 25, ∀ k < 4, s.mem.readW (la (σ.gpr .rdi) r k) 64 = F r k

section
variable {σ s : State} (hp : EnvG σ)
include hp

/-- Words of an input copied to lanes of a state. -/
theorem piece_ok {F : Nat → Nat → BitVec 64} (h : Jf σ F s) {b : Reg} {R a r₀ k₀ m : Nat} {f g : Nat → Nat} (hb : b ≠ .rax)
    (rR : (⟨σ.gpr b, R⟩ : Region) ∈ σ.rd) (dR : Region.Disjoint ⟨σ.gpr .rdi, 2368⟩ ⟨σ.gpr b, R⟩) (hR : 8 * (a + m) ≤ R ∧ R < 2 ^ 32)
    (hm : r₀ + m ≤ 25) (hk : k₀ < 4) (hf : ∀ i, f i = 8 * (a + i)) (hg : ∀ i, g i = 32 * (r₀ + i) + 8 * k₀) :
    WP isa (.block (wcopy b .rdi f g m)) s
      (Jf σ fun r k => if k = k₀ ∧ r₀ ≤ r ∧ r < r₀ + m then inW σ b (a + (r - r₀)) else F r k) := by
  refine WP.mono (wcopy_ok (l := 2368) (V := fun i => inW σ b (a + i)) hb (by decide) (h.keep.gpr (by simpa using hb)) (h.keep.gpr (by decide)) (by decide)
    (fun i hi => ⟨_, List.mem_append_left _ (by rw [h.keep.2.1]; exact rR), Offset.contains_base _ (by rw [hf]; omega_arith) (by rw [hf]; omega_arith)⟩)
    (by rw [h.keep.2.2]; exact hp.wW)
    (fun i hi => by
      rw [hf]
      exact h.fr.readW (r := ⟨σ.gpr b, R⟩) (Offset.contains_base _ (by omega_arith) (by omega_arith))
        (fun r hr => by rw [List.mem_singleton.mp hr]; exact dR.symm) (by decide))
    (fun i hi => dR.symm.sub_left (Offset.sub_base _ (by rw [hf]; omega_arith)))
    (fun i hi => by rw [hg]; omega_arith) fun i hi j hj => by rw [hg, hg]; omega_arith)
    fun s' w => ⟨(h.keep.trans w.keep).mono (by decide), h.fr.trans w.fr, fun r hr k hk' => ?_⟩
  · by_cases e : k = k₀ ∧ r₀ ≤ r ∧ r < r₀ + m
    · rw [ite_eq_left e, ← w.val (r - r₀) (by omega_arith), hg, la, show 32 * (r₀ + (r - r₀)) + 8 * k₀ = 32 * r + 8 * k by omega_arith]
    · rw [ite_eq_right e, ← h.st r hr k hk']
      exact w.oth _ (by omega_arith) fun i hi => by rw [hg]; omega_arith

omit hp in
theorem zero4_ok (hW : (⟨σ.gpr .rdi, 2368⟩ : Region) ∈ σ.wr) (k : Keep [.rax] σ s) (f : Frame [⟨σ.gpr .rdi, 2368⟩] σ.mem s.mem) :
    WP isa (.block zero4) s (Jf σ fun _ _ => 0) := by
  refine wp_vxor fun s₁ u₁ => ?_
  have k₁ : Keep [.rax] σ s₁ := (k.trans (rs' := []) ⟨fun r _ => by rw [u₁.gpr], u₁.rd, u₁.wr⟩).mono (by decide)
  refine WP.mono (wp_range_flatMap (M := isa) (fun i s => (Keep [.rax] σ s ∧ Frame [⟨σ.gpr .rdi, 2368⟩] σ.mem s.mem ∧ ∀ k < 4, q4 s .xmm0 k = 0) ∧
      (∀ r < i, ∀ k < 4, s.mem.readW (la (σ.gpr .rdi) r k) 64 = 0)) (fun i s hi ⟨⟨k, fr, q⟩, z⟩ => ?_) 25 (Nat.le_refl _) s₁
    ⟨⟨k₁, u₁.mem ▸ f, fun k hk => by rw [u₁.val k hk, BitVec.xor_self]; rfl⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    fun s₂ ⟨⟨k₂, fr₂, _⟩, z₂⟩ => ⟨k₂, fr₂, z₂⟩
  · refine wp_vst (a := σ.gpr .rdi + BitVec.ofNat 64 (32 * i)) (by rw [VG.Proof.Sha3.X86_64.ea_at, k.gpr (by decide)])
      (by rw [k.2.2]; exact ⟨_, hW, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩)
      fun s' g q' m r w => wp_nil ⟨⟨(k.trans (rs' := []) ⟨fun r _ => by rw [g], r, w⟩).mono (by decide), ?_, fun k hk => (q' _ _).trans (q k hk)⟩,
        fun r hr j hj => ?_⟩
    · rw [m]
      exact fr.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_arith) (by omega_arith))
    · rw [m]
      by_cases e : r = i
      · subst e
        rw [la, ← Offset.add_add, readW_write256 _ _ _ hj, q4_ymm _ _ hj, q j hj]
      · exact (readW_writeW_off s.mem (σ.gpr .rdi) (s.ymm .xmm0) (d := 32 * r + 8 * j)
          (e := 32 * i) (n := 8) (by omega_arith) (by omega_arith) (by omega_arith)).trans (z r (by omega_arith) j hj)

theorem jgZero_ok (k : Keep [.rax] σ s) (f : Frame [⟨σ.gpr .rdi, 2368⟩] σ.mem s.mem) : WP isa (.block jgZero) s (Jf σ F0) := by
  unfold jgZero
  rw [WP.block_append_iff]
  refine WP.mono (zero4_ok hp.wW k f) fun s₂ ⟨k₂, fr₂, z₂⟩ => ?_
  · refine wp_movi64 fun s₃ u₃ => wp_store (a := la (σ.gpr .rdi) 8 0) (by rw [ea_at, u₃.other _ (by decide), k₂.gpr (by decide), la])
      (by rw [u₃.wr, k₂.2.2]; exact ⟨_, hp.wW, Offset.contains_base _ (by decide) (by decide)⟩)
      fun s₄ g m r w => wp_nil ⟨(k₂.trans (rs' := [.rax]) ⟨fun r hr => by rw [g]; exact u₃.other r (by simpa using hr), r.trans u₃.rd, w.trans u₃.wr⟩).mono (by decide),
        ?_, fun r hr j hj => ?_⟩
    · rw [m, u₃.mem]
      exact fr₂.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by decide) (by decide))
    · rw [m, u₃.mem, u₃.gpr, F0]
      by_cases e : r = 8 ∧ j = 0
      · obtain ⟨rfl, rfl⟩ := e
        exact Mem.readW_writeW_self64 ..
      · rw [ite_eq_right e]
        exact (readW_writeW_off s₂.mem (σ.gpr .rdi) _ (d := 32 * r + 8 * j)
          (e := 32 * 8 + 8 * 0) (n := 8) (by omega_arith) (by omega_arith) (by omega_arith)).trans (z₂ r hr j hj)

theorem jgFill_ok (h : Jf σ F0 s) : WP isa (.block jgFill) s (Jf σ (F4 σ)) := by
  unfold jgFill
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (piece_ok hp h (b := .rsi) (R := 32) (a := 0) (r₀ := 0) (k₀ := 0) (m := 4) (f := fun i => 8 * i) (g := fun i => 32 * i + 8 * 0)
    (by decide) hp.rM hp.dM (by decide) (by decide) (by decide) (fun i => by omega_arith) fun i => by omega_arith) fun s₁ h₁ => ?_
  refine WP.mono (piece_ok hp h₁ (b := .rdx) (R := 64) (a := 0) (r₀ := 4) (k₀ := 0) (m := 4) (f := fun i => 8 * i) (g := fun i => 32 * (4 + i) + 8 * 0)
    (by decide) hp.rH hp.dH (by decide) (by decide) (by decide) (fun i => by omega_arith) fun i => by omega_arith) fun s₂ h₂ => ?_
  refine WP.mono (piece_ok hp h₂ (b := .rdx) (R := 64) (a := 4) (r₀ := 0) (k₀ := 1) (m := 4) (f := fun i => 32 + 8 * i) (g := fun i => 32 * i + 8 * 1)
    (by decide) hp.rH hp.dH (by decide) (by decide) (by decide) (fun i => by omega_arith) fun i => by omega_arith) fun s₃ h₃ => ?_
  exact piece_ok hp h₃ (b := .rcx) (R := 104) (a := 0) (r₀ := 4) (k₀ := 1) (m := 13) (f := fun i => 8 * i) (g := fun i => 32 * (4 + i) + 8 * 1)
    (by decide) hp.rC hp.dC (by decide) (by decide) (by decide) (fun i => by omega_arith) fun i => by omega_arith

end

/-- One whole block absorbed. -/
theorem rep_block {B : List Byte} (h : B.length = 136) : VG.Proof.Sha3.Rep 136 B = keccakF (xorBytes Spec.Sha3.zero B) := by
  have e : Spec.Sha3.absorb 136 B = keccakF (xorBytes Spec.Sha3.zero (Spec.Sha3.block 136 B 0)) := by
    simp only [Spec.Sha3.absorb, h, show 136 / 136 = 1 from rfl, List.range_succ, List.range_zero, List.nil_append, List.foldl_cons, List.foldl_nil]
  rw [VG.Proof.Sha3.Rep, h, show 136 * (136 / 136) = 136 from rfl, List.drop_eq_nil_of_le (by omega_using [h]), VG.Proof.Sha3.xorBytes_nil, e,
    Spec.Sha3.block, show 136 * 0 = 0 from rfl, List.drop_zero, List.take_of_length_le (by omega_using [h])]

/-- The output of SHA3-512 of 64 bytes, as its words. -/
theorem bytes_g {m : Mem} {p : Addr} {Bs : List Byte} (h : Bs.length = 64)
    (hw : ∀ i < 8, m.readW (p + BitVec.ofNat 64 (8 * i)) 64 = (keccakF (G0 Bs))[i]!) : bytesAt m p 64 = Spec.Sha3.sha3_512 Bs := by
  rw [VG.Proof.MlKem.sha3_512_eq, padded_G0 h]
  apply List.ext_getElem (by rw [VG.Proof.MlKem.bytesAt_length, VG.Proof.Sha3.length_squeezeFrom (by decide) (by decide)])
  intro j h₁ _
  rw [VG.Proof.MlKem.bytesAt_length] at h₁
  rw [VG.Proof.Sha3.squeezeFrom_getElem (by decide) (by decide) _ h₁, Nat.zero_add, Nat.div_eq_of_lt (by omega_arith), Nat.mod_eq_of_lt (by omega_arith)]
  simp only [bytesAt, List.getElem_map, List.getElem_range]
  show _ = byteOf (keccakF (G0 Bs)) j
  rw [VG.Proof.Sha3.byteOf_eq' _ (by omega_arith), ← VG.Proof.Sha3.getElem!_eq _ (by omega_arith), ← hw (j / 8) (by omega_arith),
    byte_readW _ _ (by omega_arith), Offset.add_add, show 8 * (j / 8) + j % 8 = j by omega_arith]

/-- The arguments of the permutation of four states. -/
theorem jgArgs_ok (s : State) : WP isa (.block jgArgs) s fun s' =>
    (s'.mem = s.mem ∧ s'.gpr .rsi = s.gpr .rdi + BitVec.ofNat 64 800) ∧ Keep [.rsi] s s' :=
  WP.keep (rs := [.rsi]) (by unfold jgArgs; xrun; rfl) (by decide)

/-- `X4.permute4` of the four states at `rdi`, with its second buffer after them. -/
theorem perm4_ok {σ s : State} {rs : List Reg} {A : Nat → Spec.Sha3.State} (hW : (⟨σ.gpr .rdi, 2368⟩ : Region) ∈ σ.wr) (k : Keep rs σ s)
    (hd : Reg.rdi ∉ rs) (hf : Frame [⟨σ.gpr .rdi, 2368⟩] σ.mem s.mem) (hs : s.gpr .rsi = s.gpr .rdi + BitVec.ofNat 64 800)
    (hA : ∀ r < 25, ∀ k < 4, s.mem.readW (la (σ.gpr .rdi) r k) 64 = (A k)[r]!) (fast : Bool) :
    WP isa (Impl.Sha3.X86_64.X4.permute4 fast) s fun s' => (∀ r < 25, ∀ k < 4, s'.mem.readW (la (σ.gpr .rdi) r k) 64 = (keccakF (A k))[r]!) ∧
      Frame [⟨σ.gpr .rdi, 2368⟩] σ.mem s'.mem ∧ Keep [.rax, .rdx] s s' := by
  have edi : s.gpr .rdi = σ.gpr .rdi := k.gpr hd
  refine WP.mono (VG.Proof.Sha3.X86_64.X4.permute4_ok (Prf8.pre4_of (by rw [k.2.2]; exact hW)) (A := A) edi (by rw [hs, edi]) hA fast)
    fun s₅ ⟨l₅, fr₅, rd₅, wr₅, g₅⟩ => ⟨l₅, hf.trans (fr₅.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩), fun r hr => ?_, rd₅, wr₅⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [Region.sub_prefix (by decide), Offset.sub_base _ (by decide)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact g₅ r hr.1 hr.2

theorem jgI_ok (fast : Bool) (σ : State) (hp : jgK.pre σ) : ∃ t s', Exec isa (jgI fast) σ t s' ∧ abiPreserved σ s' ∧ jgK.post σ s' := by
  obtain ⟨hr, hw, ⟨dM, dH, dC, dG, dJ, dGJ⟩, hR, hR', hR''⟩ := hp
  have E : EnvG σ := by
    constructor
    all_goals try simp only [hr, hw]
    exacts [List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      dM, dH, dC, dG, dJ, dGJ]
  have h : WP isa (jgI fast) σ fun s' => gprPreserved σ s' ∧ jgK.post σ s' := by
    refine WP.seq ?_
    rw [WP.block_append_iff]
    refine WP.mono (jgZero_ok E (Keep.refl _ _) (Frame.refl _ _)) fun s₂ f₂ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (jgFill_ok E f₂) fun s₃ f₃ => WP.mono (jgArgs_ok s₃) fun s₄ ⟨⟨m₄, e₄⟩, k₄⟩ => ?_
    have K₄ := f₃.keep.trans k₄
    refine WP.seq (WP.mono (perm4_ok (A := B4 σ) E.wW K₄ (by decide) (by rw [m₄]; exact f₃.fr) (by rw [e₄, k₄.gpr (by decide)])
      (fun i hi k hk => by rw [m₄, f₃.st i hi k hk, b4_lane σ hi]) fast) fun s₅ ⟨l₅, F₅, k₅⟩ => ?_)
    have K₅ := K₄.trans k₅
    unfold jgOut
    rw [WP.block_append_iff, WP.block_append_iff]
    refine WP.mono (wcopy_ok (b := .rdi) (d := .r8) (f := fun i => 32 * i + 8 * 0) (g := fun i => 8 * i) (m := 8) (l := 64)
      (V := fun i => (keccakF (B4 σ 0))[i]!) (by decide) (by decide) (K₅.gpr (by decide)) (K₅.gpr (by decide)) (by decide)
      (fun i hi => ⟨_, List.mem_append_right _ (by rw [K₅.2.2]; exact E.wW), Offset.contains_base _ (by omega_arith) (by omega_arith)⟩)
      (by rw [K₅.2.2]; exact E.wG) (fun i hi => l₅ i (by omega_arith) 0 (by decide)) (fun i hi => dG.sub_left (Offset.sub_base _ (by omega_arith)))
      (fun i hi => by omega_arith) fun i hi j hj => by omega_arith) fun s₆ w₆ => ?_
    have K₆ := K₅.trans w₆.keep
    refine WP.mono (wcopy_ok (b := .rdi) (d := .r9) (f := fun i => 32 * i + 8 * 1) (g := fun i => 8 * i) (m := 25) (l := 200)
      (V := fun i => (keccakF (B4 σ 1))[i]!) (by decide) (by decide) (K₆.gpr (by decide)) (K₆.gpr (by decide)) (by decide)
      (fun i hi => ⟨_, List.mem_append_right _ (by rw [K₆.2.2]; exact E.wW), Offset.contains_base _ (by omega_arith) (by omega_arith)⟩)
      (by rw [K₆.2.2]; exact E.wJ) (fun i hi => by
        rw [w₆.fr.readW (r := ⟨σ.gpr .rdi, 2368⟩) (Offset.contains_base _ (by omega_arith) (by omega_arith))
          (fun r hr => by rw [List.mem_singleton.mp hr]; exact dG) (by decide)]
        exact l₅ i hi 1 (by decide)) (fun i hi => dJ.sub_left (Offset.sub_base _ (by omega_arith)))
      (fun i hi => by omega_arith) fun i hi j hj => by omega_arith) fun s₇ w₇ => WP.mono (vz_ok s₇) fun s₈ ⟨m, k⟩ => ?_
    refine ⟨gprPreserved_of ((K₆.trans w₇.keep).trans k) (by decide)
      (ws := [⟨σ.gpr .rdi, 2368⟩, ⟨σ.gpr .r8, 64⟩, ⟨σ.gpr .r9, 200⟩]) (by
        rw [m]
        exact ((F₅.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..).trans
          (w₆.fr.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))).trans
          (w₇.fr.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [hR, hR', hR'']
    · rw [m]
      refine bytes_g (Bs := gMsg σ) (by rw [List.length_append, VG.Proof.MlKem.bytesAt_length, VG.Proof.MlKem.bytesAt_length]) fun i hi => ?_
      rw [w₇.fr.readW (r := ⟨σ.gpr .r8, 64⟩) (Offset.contains_base _ (by omega_arith) (by omega_arith))
        (fun r hr => by rw [List.mem_singleton.mp hr]; exact dGJ) (by decide), w₆.val i hi]
      rfl
    · show stateAt s₈.mem _ = VG.Proof.Sha3.Rep 136 (jMsg σ)
      rw [m, rep_block (by rw [List.length_append, VG.Proof.MlKem.bytesAt_length, VG.Proof.MlKem.bytesAt_length])]
      exact stateAt_ext w₇.val
  obtain ⟨t, s', he, hq⟩ := h
  exact ⟨t, s', he, abiPreserved_of_exec (by cases fast <;> decide +kernel) he hq.1, hq.2⟩

theorem jgI_ct (fast : Bool) : ConstantTime isa jgK.pre jgK.pub (jgI fast) := by
  cases fast <;> exact VG.Taint.constantTime (A := X86_64.taint) (X86_64.Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .r9]) (fun s₁ s₂ p₁ p₂ hq => X86_64.Taint.agree_ofRegs fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hq.1.1, hq.1.2.1, hq.1.2.2.1, hq.1.2.2.2.1, hq.1.2.2.2.2.1, hq.1.2.2.2.2.2]) (by taint_decide)

theorem jg_inline (fast : Bool) : (jg fast).inline = jgI fast := by cases fast <;> rfl

theorem jg_inlineOk (fast : Bool) : (jg fast).InlineOk = true := by cases fast <;> decide +kernel

theorem jg_ok (fast : Bool) (σ : State) (hp : jgK.clear.pre σ) : ∃ t s', Exec isa (jg fast) σ t s' ∧ abiPreserved σ s' ∧ jgK.post σ s' := by
  refine ok_of_inline (jg_inlineOk fast) (fun s h => by rw [jg_inline]; exact jgI_ok fast s h) (fun s b hv u h hc q => ?_) σ hp
  obtain ⟨q₁, q₂⟩ := q
  have f := patch_hole (X86_64.hole (s.gpr .rsp)) b hv u
  have d₁ := hc ⟨s.gpr .r8, 64⟩ (by rw [h.1, h.2.1]; simp)
  have d₂ := hc ⟨s.gpr .r9, 200⟩ (by rw [h.1, h.2.1]; simp)
  exact ⟨(bytesAt_frame f (by simpa using d₁) (by decide)).trans q₁, (VG.Proof.Sha3.stateAt_congr fun _ hi => f.bytes (R := ⟨_, 200⟩) (by simpa using d₂) (by simp) hi).trans q₂⟩

theorem jg_ct (fast : Bool) : ConstantTime isa jgK.clear.pre jgK.pub (jg fast) :=
  ct_of_inline (jg_inlineOk fast) (fun s h => by
    rw [jg_inline]
    obtain ⟨t, s', he, -⟩ := jgI_ok fast s h
    exact ⟨t, s', he⟩) (fun _ _ h => h.2) (by rw [jg_inline]; exact jgI_ct fast)

theorem jg_checks (fast : Bool) : (jg fast).allInstrs (hasBits (bMx + bSp + bNs)) = true := by cases fast <;> decide +kernel

theorem jg_sp (fast : Bool) : (jg fast).all (fun i => !isa.writesSp i) = true := Code.all_of_allInstrs (Code.sp_of_bits rfl (jg_checks fast))

theorem jg_xd (fast : Bool) : (jg fast).x86_64Depth ≤ 8 := by cases fast <;> decide +kernel

/-! ## `PRF₂` and another block of `J`, in four states -/

/-- The states of `prf3j`, before the permutation. -/
abbrev A3 (σ : State) (N i : Nat) : Spec.Sha3.State :=
  if i = 3 then JX σ else P0 (bytesAt σ.mem (σ.gpr .rsi) 32) (BitVec.ofNat 8 (N + i))

/-- The elements of the working space before the last state is written: the blocks of `σ ‖ N + k`, but lane 4 of the last. -/
abbrev F3p (σ : State) (N r k : Nat) : BitVec 64 := PV σ.mem (σ.gpr .rsi) (if k < 3 then BitVec.ofNat 64 (0x1f00 + (N + k)) else 0) r

section
variable {σ : State} {N n : Nat} {F : Nat → Nat → BitVec 64} {s : State} (hp : EnvJ σ n)
include hp

/-- `rax`, whose value is `u`, in lane `j` of every state. -/
theorem lane4_ok (h : Jf σ F s) {j : Nat} (hj : j < 25) {u : BitVec 64} (hv : s.gpr .rax = u) :
    WP isa (.block (lane4 j)) s (Jf σ fun r k => if r = j then u else F r k) :=
  wp_vmovq fun s₁ u₁ => wp_vbcast fun s₂ u₂ => by
    have q (k : Nat) (hk : k < 4) : q4 s₂ .xmm0 k = u := by rw [u₂.val k hk, u₁.val 0 (by decide), ite_eq_left rfl, hv]
    have g : s₂.gpr = s.gpr := u₂.gpr.trans u₁.gpr
    have m : s₂.mem = s.mem := u₂.mem.trans u₁.mem
    refine wp_vst (a := σ.gpr .rdi + BitVec.ofNat 64 (32 * j)) (by rw [VG.Proof.Sha3.X86_64.ea_at, g, h.keep.gpr (by decide)])
      (by rw [u₂.wr, u₁.wr, h.keep.2.2]; exact ⟨_, hp.wW, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩)
      fun s' g' q' m' r w => wp_nil ⟨(h.keep.trans (rs' := []) ⟨fun r _ => by rw [g', g], r.trans (u₂.rd.trans u₁.rd), w.trans (u₂.wr.trans u₁.wr)⟩).mono (by decide),
        ?_, fun r hr k hk => ?_⟩
    · rw [m', m]
      exact h.fr.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_arith) (by omega_arith))
    · rw [m', m]
      by_cases e : r = j
      · subst e
        rw [ite_eq_left rfl, la, ← Offset.add_add, readW_write256 _ _ _ hk, q4_ymm _ _ hk, q k hk]
      · rw [ite_eq_right e]
        exact (readW_writeW_off s.mem (σ.gpr .rdi) (s₂.ymm .xmm0) (d := 32 * r + 8 * k)
          (e := 32 * j) (n := 8) (by omega_arith) (by omega_arith) (by omega_arith)).trans (h.st r hr k hk)

/-- `rax`, whose value is `u`, to element `k₀` of lane `r₀`. -/
theorem put_ok (h : Jf σ F s) {r₀ k₀ d : Nat} (hr₀ : r₀ < 25) (hk₀ : k₀ < 4) (hd : d = 32 * r₀ + 8 * k₀) {u : BitVec 64} (hv : s.gpr .rax = u)
    {is : List Instr} {Q : State → Prop}
    (k : ∀ s', Jf σ (fun r k => if r = r₀ ∧ k = k₀ then u else F r k) s' → s'.gpr = s.gpr → WP isa (.block is) s' Q) :
    WP isa (.block (.store (at_ .rdi d) .rax :: is)) s Q := by
  subst hd
  refine wp_store (a := la (σ.gpr .rdi) r₀ k₀) (by rw [ea_at, h.keep.gpr (by decide), la])
    (by rw [h.keep.2.2]; exact ⟨_, hp.wW, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩)
    fun s' g m r w => k s' ⟨(h.keep.trans (rs' := []) ⟨fun r _ => by rw [g], r, w⟩).mono (by decide), ?_, fun r hr j hj => ?_⟩ g
  · rw [m]
    exact h.fr.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_arith) (by omega_arith))
  · rw [m]
    by_cases e : r = r₀ ∧ j = k₀
    · obtain ⟨rfl, rfl⟩ := e
      rw [ite_eq_left ⟨rfl, rfl⟩]
      exact (Mem.readW_writeW_self64 ..).trans hv
    · rw [ite_eq_right e]
      exact (readW_writeW_off s.mem (σ.gpr .rdi) (s.gpr .rax) (d := 32 * r + 8 * j)
        (e := 32 * r₀ + 8 * k₀) (n := 8) (by omega_arith) (by omega_arith) (by omega_arith)).trans (h.st r hr j hj)

omit hp in
theorem Jf.mono {G : Nat → Nat → BitVec 64} (h : Jf σ F s) (e : ∀ r < 25, ∀ k < 4, F r k = G r k) : Jf σ G s :=
  ⟨h.keep, h.fr, fun r hr k hk => (h.st r hr k hk).trans (e r hr k hk)⟩

omit hp in
/-- `rax` written, and no memory. -/
theorem Jf.rax {s' : State} {u : BitVec 64} (h : Jf σ F s) (w : VG.Proof.Sha3.X86_64.Upd s s' .rax u) : Jf σ F s' :=
  ⟨(h.keep.trans (rs' := [.rax]) ⟨fun r hr => w.other r (by simpa using hr), w.rd, w.wr⟩).mono (by decide), by rw [w.mem]; exact h.fr, by rw [w.mem]; exact h.st⟩

theorem fill3_ok (h9 : σ.gpr .r9 = BitVec.ofNat 64 (0x1f00 + N)) : WP isa (.block fill3) σ (Jf σ (F3p σ N)) := by
  unfold fill3
  rw [WP.block_append_iff]
  refine WP.mono (zero4_ok hp.wW (Keep.refl _ _) (Frame.refl _ _)) fun s₁ f₁ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (fun i s => Jf σ (fun r _ => if r < i then σ.mem.readW (σ.gpr .rsi + BitVec.ofNat 64 (8 * r)) 64 else 0) s)
    (fun i s hi f => ?_) 4 (Nat.le_refl _) s₁ (f₁.mono fun r _ k _ => (ite_eq_right (Nat.not_lt_zero _)).symm)) fun s₂ f₂ => ?_
  · refine wp_movm (a := σ.gpr .rsi + BitVec.ofNat 64 (8 * i)) (by rw [ea_at, f.keep.gpr (by decide)])
      ⟨⟨σ.gpr .rsi, 32⟩, List.mem_append_left _ (by rw [f.keep.2.1]; exact hp.rS), Offset.contains_base _ (by omega_arith) (by omega_arith)⟩
      fun s₁ u₁ => ?_
    refine WP.mono (lane4_ok hp (f.rax u₁) (j := i) (by omega_arith) (u₁.gpr.trans (f.fr.readW (r := ⟨σ.gpr .rsi, 32⟩)
      (Offset.contains_base _ (by omega_arith) (by omega_arith)) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.dS.symm) (by decide))))
      fun s₂ f₂ => f₂.mono fun r _ k _ => ?_
    by_cases e : r = i
    · subst e; rw [ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self _)]
    · rw [ite_eq_right e]
      by_cases h : r < i
      · rw [ite_eq_left h, ite_eq_left (Nat.lt_succ_of_lt h)]
      · rw [ite_eq_right h, ite_eq_right (by omega_arith)]
  refine wp_movi64 fun s₃ u₃ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (lane4_ok hp (f₂.rax u₃) (j := 16) (by decide) u₃.gpr) fun s₄ f₄ => ?_
  refine wp_mov fun s₅ u₅ => ?_
  have e₅ : s₅.gpr .rax = BitVec.ofNat 64 (0x1f00 + (N + 0)) := by rw [u₅.gpr, f₄.keep.gpr (by decide), h9]; rfl
  refine WP.mono (wp_range_flatMap (M := isa) (fun i s => Jf σ (fun r k => if r = 4 ∧ k < i then BitVec.ofNat 64 (0x1f00 + (N + k)) else
      if r = 16 then 0x8000000000000000#64 else if r < 4 then σ.mem.readW (σ.gpr .rsi + BitVec.ofNat 64 (8 * r)) 64 else 0) s ∧
      s.gpr .rax = BitVec.ofNat 64 (0x1f00 + (N + i))) (fun i s hi ⟨f, e⟩ => ?_) 3 (Nat.le_refl _) s₅
    ⟨(f₄.rax u₅).mono fun r _ k _ => (ite_eq_right (by omega_arith)).symm, e₅⟩) fun s₆ ⟨f₆, _⟩ => f₆.mono fun r hr k hk => ?_
  · refine put_ok hp f (r₀ := 4) (k₀ := i) (by decide) (by omega_arith) (by omega_arith) e fun s₁ f₁ g₁ => wp_addi fun s₂ u₂ => wp_nil
      ⟨(f₁.rax u₂).mono fun r _ k _ => ?_, by rw [u₂.gpr, g₁, e]; exact (BitVec.ofNat_add (0x1f00 + (N + i)) 1).symm⟩
    by_cases e : r = 4 ∧ k = i
    · rw [ite_eq_left e, ite_eq_left (by omega_arith), e.2]
    · rw [ite_eq_right e]
      by_cases h : r = 4 ∧ k < i
      · rw [ite_eq_left h, ite_eq_left (by omega_arith)]
      · rw [ite_eq_right h, ite_eq_right (c := r = 4 ∧ k < i + 1) (by omega_arith)]
  · rw [F3p, PV]
    by_cases h4 : r = 4
    · subst h4
      by_cases h3 : k < 3
      · rw [ite_eq_left ⟨rfl, h3⟩, ite_eq_right (by decide), ite_eq_left rfl, ite_eq_left h3]
      · rw [ite_eq_right (fun h => h3 h.2), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, ite_eq_right h3]
    · rw [ite_eq_right (fun h => h4 h.1), ite_eq_right h4]
      by_cases h16 : r = 16
      · subst h16
        rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl]
      · rw [ite_eq_right h16, ite_eq_right h16]

/-- A lane of `J`'s state, with its word of the block absorbed, to the last state. -/
theorem lane3_ok {c : Nat} (hc : c < 25) (h : Jf σ F s) : WP isa (.block (laneAt 24 c)) s
    (Jf σ fun r k => if r = c ∧ k = 3 then (JX σ)[c]! else F r k) := by
  refine wp_laneAt hp hc h.keep (by decide) (by decide) h.fr fun s₁ m₁ k₁ e₁ => ?_
  exact put_ok hp ⟨(h.keep.trans k₁).mono (by decide), by rw [m₁]; exact h.fr, by rw [m₁]; exact h.st⟩ hc (by decide) (by omega_arith) e₁
    fun s₂ f₂ _ => wp_nil f₂

theorem lanes3_ok (hN : N + 8 ≤ 256) (f : Jf σ (F3p σ N) s) :
    WP isa (.block ((List.range 25).flatMap (laneAt 24))) s (Jf σ fun r k => (A3 σ N k)[r]!) := by
  refine WP.mono (wp_range_flatMap (M := isa) (fun c s => Jf σ (fun r k => if k = 3 ∧ r < c then (JX σ)[r]! else F3p σ N r k) s)
    (fun c s hc h => WP.mono (lane3_ok hp hc h) fun s' h' => h'.mono fun r _ k _ => ?_) 25 (Nat.le_refl _) s
    (f.mono fun r _ k _ => (ite_eq_right (by omega_arith)).symm)) fun s h => h.mono fun r hr k hk => ?_
  · by_cases e : r = c ∧ k = 3
    · rw [ite_eq_left e, ite_eq_left (by omega_arith), e.1]
    · rw [ite_eq_right e]
      by_cases h : k = 3 ∧ r < c
      · rw [ite_eq_left h, ite_eq_left (by omega_arith)]
      · rw [ite_eq_right h, ite_eq_right (by omega_arith)]
  · by_cases e : k = 3
    · rw [ite_eq_left ⟨e, hr⟩, A3, ite_eq_left e]
    · rw [ite_eq_right (fun h => e h.1), A3, ite_eq_right e, P0_lane (by omega_arith) hr, F3p, ite_eq_left (by omega_arith)]

omit hp in
theorem args3_ok (s : State) : WP isa (.block args3) s fun s' =>
    (s'.mem = s.mem ∧ s'.gpr .rsi = s.gpr .rdi + BitVec.ofNat 64 800 ∧ s'.gpr .r10 = s.gpr .rdx ∧ s'.gpr .rcx = s.gpr .rdi + BitVec.ofNat 64 24) ∧
      Keep [.rsi, .r10, .rcx] s s' :=
  WP.keep (rs := [.rsi, .r10, .rcx]) (by unfold args3 jgArgs; xrun [List.cons_append, List.nil_append]; exact ⟨rfl, rfl⟩) (by decide)

/-- While outputs are copied, with the place of the last state in `rcx`. -/
abbrev O3 (σ : State) (S : Nat → Spec.Sha3.State) (n i w : Nat) (s : State) : Prop :=
  Prf8.Oc σ (fun i => 8 * i) 4 S n i w s ∧ s.gpr .rcx = σ.gpr .rdi + BitVec.ofNat 64 24

theorem loop3_ok {S : Nat → Spec.Sha3.State} (hn0 : 0 < n) (hn : n ≤ 4) (h : O3 σ S n 0 0 s) (hc : s.gpr .r10 = BitVec.ofNat 64 n) :
    WP isa (.loop (.block (Impl.MlKem.X86_64.Prf8.out ++ next3)) .ne) s fun s => ∃ i, O3 σ S n i (16 * n) s := by
  refine wp_countdown (cnt := .r10) (by omega_arith) hn0 (fun i s => O3 σ S n i (16 * i) s) (fun i hi s h _ => ?_) (fun s h => ⟨_, h⟩) h hc
  rw [WP.block_append_iff]
  refine WP.mono (Prf8.out_ok hp.toEnv (by decide) (fun i hi => by omega_arith) hi hn h.1) fun s₁ ⟨h₁, k₁⟩ => ?_
  refine WP.mono (WP.keep (rs := [.rdi, .r8, .r10]) (Q := fun s' : State => s'.mem = s₁.mem ∧ s'.gpr .rdi = s₁.gpr .rdi + 8 ∧
      s'.gpr .r8 = s₁.gpr .r8 + 128 ∧ s'.gpr .r10 = s₁.gpr .r10 - 1 ∧ s'.zf = some (s₁.gpr .r10 - 1 == 0))
    (by unfold next3; xrun; rfl) (by decide)) fun s₂ ⟨⟨m, e1, e3, e4, z⟩, k₂⟩ => ?_
  have e10 : s₁.gpr .r10 = s.gpr .r10 := k₁.gpr (by decide)
  refine ⟨⟨h₁.next m (k₂.mono (by decide)) ?_ e3, (k₂.gpr (by decide)).trans ((k₁.gpr (by decide)).trans h.2)⟩, by rw [e4, e10], by rw [z, e10]⟩
  rw [e1, h₁.rdi]
  exact Offset.add_add _ (8 * i) 8

/-- The last state to `J`'s, once the outputs are written. -/
theorem back3_ok {S : Nat → Spec.Sha3.State} {i : Nat} (h : O3 σ S n i (16 * n) s) :
    WP isa (.block back3) s fun s' => Keep [.rax, .rcx] s s' ∧ Frame [⟨σ.gpr .r11, 200⟩] s.mem s'.mem ∧ stateAt s'.mem (σ.gpr .r11) = S 3 := by
  obtain ⟨h, hx⟩ := h
  refine WP.mono (wcopy_ok (b := .rcx) (d := .r11) (f := fun i => 32 * i) (g := fun i => 8 * i) (m := 25) (l := 200) (V := fun i => (S 3)[i]!)
    (by decide) (by decide) hx (h.keep.gpr (by decide)) (by decide)
    (fun i hi => ⟨_, List.mem_append_right _ (by rw [h.keep.2.2]; exact hp.wW), by rw [Offset.add_add]; exact Offset.contains_base _ (by omega_arith) (by omega_arith)⟩)
    (by rw [h.keep.2.2]; exact hp.wJ) (fun i hi => by rw [Offset.add_add]; exact h.st 3 (by decide) i hi)
    (fun i hi => by rw [Offset.add_add]; exact hp.dJ.sub_left (Offset.sub_base _ (by omega_arith)))
    (fun i hi => by omega_arith) fun i hi j hj => by omega_arith) fun s' w => ⟨w.keep.mono (by decide), w.fr, stateAt_ext w.val⟩

end

theorem prf3jI_ok {N n : Nat} (hN : N + 8 ≤ 256) (hn0 : 0 < n) (hn : n ≤ 3) (σ : State) (hp : (prfjK N n).pre σ) :
    ∃ t s', Exec isa prf3jI σ t s' ∧ abiPreserved σ s' ∧ (prfjK N n).post σ s' := by
  have h : WP isa prf3jI σ fun s' => gprPreserved σ s' ∧ (prfjK N n).post σ s' := by
    refine WP.seq (wp_mov fun σ' u => ?_)
    have E := EnvJ.of hp u
    rw [WP.block_append_iff]
    refine WP.mono (fill3_ok E (N := N) ((u.other _ (by decide)).trans hp.2.2.1.2)) fun s₀ f₀ => ?_
    rw [WP.block_append_iff]
    refine WP.mono (lanes3_ok E hN f₀) fun s₁ f₁ => WP.mono (args3_ok s₁) fun s₂ ⟨⟨m₂, esi, e10, ecx⟩, k₂⟩ => ?_
    have K₂ := f₁.keep.trans k₂
    refine WP.seq (WP.mono (perm4_ok (A := A3 σ' N) E.wW K₂ (by decide) (by rw [m₂]; exact f₁.fr) (by rw [esi, k₂.gpr (by decide)])
      (by rw [m₂]; exact f₁.st) false) fun s₃ ⟨l₃, F₃, k₃⟩ => WP.seq ?_)
    have K₃ := K₂.trans k₃
    refine WP.mono (loop3_ok E (S := fun i => keccakF (A3 σ' N i)) hn0 (by omega_using [hn])
      ⟨⟨K₃.mono (by decide), by rw [K₃.gpr (by decide)]; exact (BitVec.add_zero _).symm, by rw [K₃.gpr (by decide)]; exact (BitVec.add_zero _).symm,
        F₃.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self .., fun i hi j hj => by
          rw [Nat.add_comm]; exact l₃ j hj i hi, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
        by rw [k₃.gpr (by decide), ecx, f₁.keep.gpr (by decide)]⟩
      (by rw [k₃.gpr (by decide), e10, f₁.keep.gpr (by decide), E.rdx])) fun s₄ ⟨i₄, h₄⟩ => ?_
    rw [WP.block_append_iff]
    exact WP.mono (back3_ok E h₄) fun s₅ h₅ => WP.mono (vz_ok s₅) fun s₆ h₆ => prfj_end hp u h₄.1
      (fun i hi => by simp only [A3, ite_eq_right (show ¬ i = 3 by omega_using [hi, hn])]) (by simp only [A3, ite_true]) h₅ h₆
  obtain ⟨t, s', he, hq⟩ := h
  exact ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he hq.1, hq.2⟩

/-! ## `prf7j` or `prf3j` -/

/-- The function `prfjAt` calls, and with its permutation inlined. -/
abbrev prfj (fast : Bool) : Prog isa := bif fast then prf7j else prf3j
abbrev prfjI (fast : Bool) : Prog isa := bif fast then prf7jI else prf3jI

/-- How many outputs it writes at most. -/
abbrev lim (fast : Bool) : Nat := bif fast then 7 else 3

theorem lim_le (fast : Bool) : lim fast ≤ 7 := by cases fast <;> decide

theorem prfjI_ok (fast : Bool) {N n : Nat} (hN : N + 8 ≤ 256) (hn0 : 0 < n) (hn : n ≤ lim fast) (σ : State) (hp : (prfjK N n).pre σ) :
    ∃ t s', Exec isa (prfjI fast) σ t s' ∧ abiPreserved σ s' ∧ (prfjK N n).post σ s' := by
  cases fast
  exacts [prf3jI_ok hN hn0 hn σ hp, prf7jI_ok hN hn0 hn σ hp]

theorem prfjI_ct (fast : Bool) (N n : Nat) : ConstantTime isa (prfjK N n).pre (prfjK N n).pub (prfjI fast) := by
  cases fast <;> exact VG.Taint.constantTime (A := X86_64.taint) (X86_64.Taint.ofRegs [.rdi, .rsi, .rdx, .r8, .r9, .rcx, .rax]) (fun s₁ s₂ p₁ p₂ hq => X86_64.Taint.agree_ofRegs fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hq.1.1, hq.1.2.1, p₁.2.2.1.1.trans p₂.2.2.1.1.symm, hq.1.2.2.1, p₁.2.2.1.2.trans p₂.2.2.1.2.symm, hq.1.2.2.2.1, hq.1.2.2.2.2]) (by taint_decide)

theorem prfj_inline (fast : Bool) : (prfj fast).inline = prfjI fast := by cases fast <;> rfl

theorem prfj_inlineOk (fast : Bool) : (prfj fast).InlineOk = true := by cases fast <;> decide +kernel

theorem prfj_ok (fast : Bool) {N n : Nat} (hN : N + 8 ≤ 256) (hn0 : 0 < n) (hn : n ≤ lim fast) (σ : State) (hp : (prfjK N n).clear.pre σ) :
    ∃ t s', Exec isa (prfj fast) σ t s' ∧ abiPreserved σ s' ∧ (prfjK N n).post σ s' := by
  refine ok_of_inline (prfj_inlineOk fast) (fun s h => by rw [prfj_inline]; exact prfjI_ok fast hN hn0 hn s h) (fun s b hv u h hc q => ?_) σ hp
  obtain ⟨q₁, q₂⟩ := q
  have f := patch_hole (X86_64.hole (s.gpr .rsp)) b hv u
  have d₁ := hc ⟨s.gpr .r8, 128 * n⟩ (by rw [h.1, h.2.1]; simp)
  have d₂ := hc ⟨s.gpr .rax, 200⟩ (by rw [h.1, h.2.1]; simp)
  exact ⟨fun i hi => (bytesAt_frame f (by simpa using d₁.sub_left (Offset.sub_base _ (by omega_arith))) (by decide)).trans (q₁ i hi),
    (VG.Proof.Sha3.stateAt_congr fun _ hi => f.bytes (R := ⟨_, 200⟩) (by simpa using d₂) (by simp) hi).trans q₂⟩

theorem prfj_ct (fast : Bool) {N n : Nat} (hN : N + 8 ≤ 256) (hn0 : 0 < n) (hn : n ≤ lim fast) :
    ConstantTime isa (prfjK N n).clear.pre (prfjK N n).pub (prfj fast) :=
  ct_of_inline (prfj_inlineOk fast) (fun s h => by
    rw [prfj_inline]
    obtain ⟨t, s', he, -⟩ := prfjI_ok fast hN hn0 hn s h
    exact ⟨t, s', he⟩) (fun _ _ h => h.2) (by rw [prfj_inline]; exact prfjI_ct fast N n)

theorem prfj_checks (fast : Bool) : (prfj fast).allInstrs (hasBits (bMx + bSp + bNs)) = true := by cases fast <;> decide +kernel

theorem prfj_sp (fast : Bool) : (prfj fast).all (fun i => !isa.writesSp i) = true := Code.all_of_allInstrs (Code.sp_of_bits rfl (prfj_checks fast))

theorem prfj_xd (fast : Bool) : (prfj fast).x86_64Depth ≤ 8 := by cases fast <;> decide +kernel

/-! ## The calls -/

section
variable {rbs wbs : List (Reg × Nat)}

/-- What `jgAt` needs of the layout: the working space at `scratch + w`, `h ‖ z` at `r13 + e`. -/
def jgChk (bs wbs : List (Reg × Nat)) (w e : Nat) (W : List Reg := wRegs) : Bool :=
  wrOk bs wbs (sc w) 2368 && wrOk bs wbs (sc oG) 64 && wrOk bs wbs (sc 0) 200 && rdOk bs (sc oM) 32 &&
    rdOk bs (.r13, e) 64 && rdOk bs (.r14, 0) 104 && sepB bs (sc w) 2368 (sc oM) 32 W && sepB bs (sc w) 2368 (.r13, e) 64 W &&
    sepB bs (sc w) 2368 (.r14, 0) 104 W && sepB bs (sc w) 2368 (sc oG) 64 W && sepB bs (sc w) 2368 (sc 0) 200 W &&
    sepB bs (sc oG) 64 (sc 0) 200 W

/-- What `prfjAt` needs of the layout: `n` outputs at `scratch + o`, the block at `r14 + a`. -/
def pjChk (bs wbs : List (Reg × Nat)) (n o w a : Nat) : Bool :=
  wrOk bs wbs (sc w) 2368 && wrOk bs wbs (sc o) (128 * n) && wrOk bs wbs (sc 0) 200 && rdOk bs sigP 32 &&
    rdOk bs (.r14, a) 136 && sepB bs (sc w) 2368 (sc o) (128 * n) && sepB bs (sc w) 2368 sigP 32 &&
    sepB bs (sc w) 2368 (.r14, a) 136 && sepB bs (sc w) 2368 (sc 0) 200 && sepB bs (sc o) (128 * n) (sc 0) 200

theorem ce_stateAt (s : State) {p : Addr} (h : (below (s.gpr .rsp) 32).Disjoint ⟨p, 200⟩) :
    stateAt s.callEntry.mem p = stateAt s.mem p :=
  VG.Proof.Sha3.stateAt_congr fun _ hi => callEntry_bytes s (R := ⟨p, 200⟩) (k16 s h) (by show 200 ≤ 2 ^ 64; decide) hi

theorem jgGlue_ok {w e : Nat} (hw : w < 2 ^ 31) (he : e < 2 ^ 31) (s : State) :
    WP isa (.block (lea .rdi (sc w) ++ lea .rsi (sc oM) ++ lea .rdx (.r13, e) ++ lea .rcx (.r14, 0) ++
      lea .r8 (sc oG) ++ lea .r9 (sc 0))) s fun s1 =>
      ((s1.gpr .rdi = pa s (sc w) ∧ s1.gpr .rsi = pa s (sc oM) ∧ s1.gpr .rdx = pa s (.r13, e) ∧ s1.gpr .rcx = pa s (.r14, 0) ∧
        s1.gpr .r8 = pa s (sc oG) ∧ s1.gpr .r9 = pa s (sc 0)) ∧ s1.mem = s.mem) ∧ Keep argRegs s s1 := by
  refine WP.keep _ ?_ (by rfl)
  unfold lea
  xrun [sx_ofNat hw, sx_ofNat he, sx_ofNat (show oM < 2 ^ 31 by decide), sx_ofNat (show oG < 2 ^ 31 by decide),
    sx_ofNat (show 0 < 2 ^ 31 by decide), List.cons_append, List.nil_append]
  exact ⟨(add_ofNat_zero _).symm, (add_ofNat_zero _).symm⟩

theorem pjGlue_ok {N n o w a : Nat} (hw : w < 2 ^ 31) (ho : o < 2 ^ 31) (ha : a < 2 ^ 31) (hN : 0x1f00 + N < 2 ^ 32) (hn : n < 2 ^ 32) (s : State) :
    WP isa (.block (lea .rdi (sc w) ++ lea .rsi sigP ++ lea .r8 (sc o) ++ lea .rcx (.r14, a) ++ lea .rax (sc 0) ++
      ([.mov32 .rdx (.imm (BitVec.ofNat 32 n)), .mov32 .r9 (.imm (BitVec.ofNat 32 (0x1f00 + N)))] : List Instr))) s fun s1 =>
      ((s1.gpr .rdi = pa s (sc w) ∧ s1.gpr .rsi = pa s sigP ∧ s1.gpr .r8 = pa s (sc o) ∧ s1.gpr .rcx = pa s (.r14, a) ∧
        s1.gpr .rax = pa s (sc 0) ∧ s1.gpr .rdx = BitVec.ofNat 64 n ∧ s1.gpr .r9 = BitVec.ofNat 64 (0x1f00 + N)) ∧ s1.mem = s.mem) ∧ Keep argRegs s s1 := by
  refine WP.keep _ ?_ (by rfl)
  unfold lea
  xrun [sx_ofNat ho, sx_ofNat hw, sx_ofNat ha, sx_ofNat (show 0 < 2 ^ 31 by decide), sw_ofNat hN, sw_ofNat hn, List.cons_append, List.nil_append]
  exact ⟨rfl, (add_ofNat_zero _).symm⟩

/-- The regions `jgAt` reads and writes. -/
abbrev jgR (s : State) (e : Nat) : List Region := [⟨pa s (sc oM), 32⟩, ⟨pa s (.r13, e), 64⟩, ⟨pa s (.r14, 0), 104⟩]
abbrev jgW (w : Nat) : List (Ptr × Nat) := [(sc w, 2368), (sc oG, 64), (sc 0, 200)]
/-- The regions `prfjAt` reads and writes. -/
abbrev pjR (s : State) (a : Nat) : List Region := [⟨pa s sigP, 32⟩, ⟨pa s (.r14, a), 136⟩]
abbrev pjW (n o w : Nat) : List (Ptr × Nat) := [(sc w, 2368), (sc o, 128 * n), (sc 0, 200)]

theorem jg_args {w e : Nat} {s : State} {W : List Reg} (L : Lay rbs wbs s W) (hc : jgChk (rbs ++ wbs) wbs w e W = true) :
    (∀ s1 : State, (s1.gpr .rdi = pa s (sc w) ∧ s1.gpr .rsi = pa s (sc oM) ∧ s1.gpr .rdx = pa s (.r13, e) ∧ s1.gpr .rcx = pa s (.r14, 0) ∧
        s1.gpr .r8 = pa s (sc oG) ∧ s1.gpr .r9 = pa s (sc 0)) → Keep argRegs s s1 →
      jgK.clear.pre (s1.callEntry.withRegions (jgR s e) ((jgW w).map (toR s)))) ∧
    Covers (jgR s e ++ (jgW w).map (toR s)) (s.rd ++ s.wr) ∧ Covers ((jgW w).map (toR s)) s.wr := by
  simp only [jgChk, wrOk, rdOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, r1⟩, r2⟩, r3⟩, d1⟩, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩ := hc
  refine ⟨fun s1 hv k => ?_, covers_cons (L.cR r1.2) (covers_cons (L.cR r2.2) (covers_cons (L.cR r3.2) (covers_cons (L.cR w1.1.2)
    (covers_cons (L.cR w2.1.2) (covers_cons (L.cR w3.1.2) covers_nil))))), covers_cons (L.cW w1.2) (covers_cons (L.cW w2.2) (covers_cons (L.cW w3.2) covers_nil))⟩
  have hsp : s1.gpr .rsp = s.gpr .rsp := k.gpr (by decide)
  refine ⟨?_, clear_callee16 s1 (by
    rw [hsp]
    simpa [toR] using ⟨k16 s (L.stkD r1.2), k16 s (L.stkD r2.2), k16 s (L.stkD r3.2), k16 s (L.stkD w1.1.2), k16 s (L.stkD w2.1.2), k16 s (L.stkD w3.1.2)⟩)⟩
  simp only [jgK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, ce_gpr' s1 (by decide : Reg.rdi ≠ .rsp),
    ce_gpr' s1 (by decide : Reg.rsi ≠ .rsp), ce_gpr' s1 (by decide : Reg.rdx ≠ .rsp), ce_gpr' s1 (by decide : Reg.rcx ≠ .rsp),
    ce_gpr' s1 (by decide : Reg.r8 ≠ .rsp), ce_gpr' s1 (by decide : Reg.r9 ≠ .rsp), hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2]
  exact ⟨trivial, rfl, ⟨L.disj d1, L.disj d2, L.disj d3, L.disj d4, L.disj d5, L.disj d6⟩, ret_disj s1 (by rw [hsp]; exact L.stkD w1.1.2),
    ret_disj s1 (by rw [hsp]; exact L.stkD w2.1.2), ret_disj s1 (by rw [hsp]; exact L.stkD w3.1.2)⟩

theorem pj_args {N n o w a : Nat} {s : State} (L : Lay rbs wbs s) (hc : pjChk (rbs ++ wbs) wbs n o w a = true) :
    (∀ s1 : State, (s1.gpr .rdi = pa s (sc w) ∧ s1.gpr .rsi = pa s sigP ∧ s1.gpr .r8 = pa s (sc o) ∧ s1.gpr .rcx = pa s (.r14, a) ∧
        s1.gpr .rax = pa s (sc 0) ∧ s1.gpr .rdx = BitVec.ofNat 64 n ∧ s1.gpr .r9 = BitVec.ofNat 64 (0x1f00 + N)) → Keep argRegs s s1 →
      (prfjK N n).clear.pre (s1.callEntry.withRegions (pjR s a) ((pjW n o w).map (toR s)))) ∧
    Covers (pjR s a ++ (pjW n o w).map (toR s)) (s.rd ++ s.wr) ∧ Covers ((pjW n o w).map (toR s)) s.wr := by
  simp only [pjChk, wrOk, rdOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, r1⟩, r2⟩, d1⟩, d2⟩, d3⟩, d4⟩, d5⟩ := hc
  refine ⟨fun s1 hv k => ?_, covers_cons (L.cR r1.2) (covers_cons (L.cR r2.2) (covers_cons (L.cR w1.1.2)
    (covers_cons (L.cR w2.1.2) (covers_cons (L.cR w3.1.2) covers_nil)))), covers_cons (L.cW w1.2) (covers_cons (L.cW w2.2) (covers_cons (L.cW w3.2) covers_nil))⟩
  have hsp : s1.gpr .rsp = s.gpr .rsp := k.gpr (by decide)
  refine ⟨?_, clear_callee16 s1 (by
    rw [hsp]
    simpa [toR] using ⟨k16 s (L.stkD r1.2), k16 s (L.stkD r2.2), k16 s (L.stkD w1.1.2), k16 s (L.stkD w2.1.2), k16 s (L.stkD w3.1.2)⟩)⟩
  simp only [prfjK, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr, ce_gpr' s1 (by decide : Reg.rdi ≠ .rsp),
    ce_gpr' s1 (by decide : Reg.rsi ≠ .rsp), ce_gpr' s1 (by decide : Reg.rdx ≠ .rsp), ce_gpr' s1 (by decide : Reg.rcx ≠ .rsp),
    ce_gpr' s1 (by decide : Reg.r8 ≠ .rsp), ce_gpr' s1 (by decide : Reg.r9 ≠ .rsp), ce_gpr' s1 (by decide : Reg.rax ≠ .rsp),
    hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1]
  exact ⟨trivial, rfl, hv.2.2.2.2.2, ⟨L.disj d1, L.disj d2, L.disj d3, L.disj d4, L.disj d5⟩, ret_disj s1 (by rw [hsp]; exact L.stkD w1.1.2),
    ret_disj s1 (by rw [hsp]; exact L.stkD w2.1.2), ret_disj s1 (by rw [hsp]; exact L.stkD w3.1.2)⟩

theorem jgAt_ok {K : Kem16} (fast : Bool) {w : Nat} {s : State} {W : List Reg} (L : Lay rbs wbs s W)
    (hc : jgChk (rbs ++ wbs) wbs w (768 * K.L.k + 32) W = true) :
    WP isa (jgAt K fast w) s fun s' => PPost s s' (jgW w) ∧
      bytesAt s'.mem (pa s (sc oG)) 64 = Spec.Sha3.sha3_512 (bytesAt s.mem (pa s (sc oM)) 32 ++ bytesAt s.mem (pa s (.r13, 768 * K.L.k + 32)) 32) ∧
      Repr s'.mem (pa s (sc 0)) 136 (bytesAt s.mem (pa s (.r13, 768 * K.L.k + 64)) 32 ++ bytesAt s.mem (pa s (.r14, 0)) 104) := by
  obtain ⟨hp, cR, cW⟩ := jg_args L hc
  simp only [jgChk, wrOk, rdOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, r1⟩, r2⟩, r3⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
  refine WP.mono (glueCall_ok (k := jgK.clear) (jg_ok fast) (nosp_of (Code.noRsp_of_bits rfl (jg_checks fast))) (by cases fast <;> decide +kernel)
    (jgGlue_ok w1.1.1 r2.1 s) (fun s1 hv _ k => hp s1 hv k) cR cW) fun s' ⟨hP, s1, hv, hm, k1, s₂, hm₂, _, hq⟩ => ⟨hP, ?_⟩
  have hsp : s1.gpr .rsp = s.gpr .rsp := k1.gpr (by decide)
  have kH := L.stkD r2.2
  rw [← hsp] at kH
  obtain ⟨q₁, q₂⟩ := hq
  simp only [State.withRegions_gpr, State.withRegions_mem, ce_gpr' s1 (by decide : Reg.rsi ≠ .rsp), ce_gpr' s1 (by decide : Reg.rdx ≠ .rsp),
    ce_gpr' s1 (by decide : Reg.rcx ≠ .rsp), ce_gpr' s1 (by decide : Reg.r8 ≠ .rsp), ce_gpr' s1 (by decide : Reg.r9 ≠ .rsp),
    hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2, hm₂] at q₁ q₂
  rw [ce_bytesAt s1 (by decide) (by rw [hsp]; exact L.stkD r1.2), ce_bytesAt s1 (by decide) (kH.sub_right (Region.sub_prefix (by decide))), hm] at q₁
  rw [ce_bytesAt s1 (by decide) (kH.sub_right (Offset.sub_base _ (by decide))), ce_bytesAt s1 (by decide) (by rw [hsp]; exact L.stkD r3.2), hm,
    pa, Offset.add_add] at q₂
  exact ⟨q₁, q₂⟩

theorem prfjAt_ok (fast : Bool) {N n o w a : Nat} {s : State} (L : Lay rbs wbs s) (hc : pjChk (rbs ++ wbs) wbs n o w a = true)
    (hN : N + 8 ≤ 256) (hn0 : 0 < n) (hn : n ≤ lim fast) :
    WP isa (prfjAt fast N n o w a) s fun s' => PPost s s' (pjW n o w) ∧
      (∀ i < n, bytesAt s'.mem (pa s (sc (o + 128 * i))) 128 = prf 2 (bytesAt s.mem (pa s sigP) 32) (BitVec.ofNat 8 (N + i))) ∧
      stateAt s'.mem (pa s (sc 0)) = keccakF (xorBytes (stateAt s.mem (pa s (sc 0))) (bytesAt s.mem (pa s (.r14, a)) 136)) := by
  obtain ⟨hp, cR, cW⟩ := pj_args (N := N) L hc
  have hl := Nat.le_trans hn (lim_le fast)
  simp only [pjChk, wrOk, rdOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, r1⟩, r2⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc
  refine WP.mono (glueCall_ok (k := (prfjK N n).clear) (prfj_ok fast hN hn0 hn) (nosp_of (Code.noRsp_of_bits rfl (prfj_checks fast))) (by cases fast <;> decide +kernel)
    (pjGlue_ok w1.1.1 w2.1.1 r2.1 (by omega_using [hN]) (by omega_using [hl]) s) (fun s1 hv _ k => hp s1 hv k) cR cW)
    fun s' ⟨hP, s1, hv, hm, k1, s₂, hm₂, _, hq⟩ => ⟨hP, ?_⟩
  have hsp : s1.gpr .rsp = s.gpr .rsp := k1.gpr (by decide)
  obtain ⟨q₁, q₂⟩ := hq
  simp only [State.withRegions_gpr, State.withRegions_mem, ce_gpr' s1 (by decide : Reg.rsi ≠ .rsp), ce_gpr' s1 (by decide : Reg.rax ≠ .rsp),
    ce_gpr' s1 (by decide : Reg.rcx ≠ .rsp), ce_gpr' s1 (by decide : Reg.r8 ≠ .rsp),
    hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hm₂] at q₁ q₂
  refine ⟨fun i hi => ?_, ?_⟩
  · have e := q₁ i hi
    rw [ce_bytesAt s1 (by decide) (by rw [hsp]; exact L.stkD r1.2), hm] at e
    rw [← e]
    simp only [pa, Offset.add_add]
  · rw [q₂, ce_stateAt s1 (by rw [hsp]; exact L.stkD w3.1.2), ce_bytesAt s1 (by decide) (by rw [hsp]; exact L.stkD r2.2), hm]

theorem jgAt_tr {K : Kem16} (fast : Bool) {w : Nat} {W : List Reg} (hc : jgChk (rbs ++ wbs) wbs w (768 * K.L.k + 32) W = true) :
    RelCT isa (LRelW W rbs wbs) (jgAt K fast w) fun _ _ => True := by
  have hc' := hc
  simp only [jgChk, wrOk, rdOk, Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, r1⟩, r2⟩, r3⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc'
  refine glueCall_tr (k := jgK.clear) (jg_ok fast) (jg_ct fast)
    (block_nomem_tr (nomem_append (nomem_append (nomem_append (nomem_append (nomem_append (lea_nomem _ _) (lea_nomem _ _)) (lea_nomem _ _))
      (lea_nomem _ _)) (lea_nomem _ _)) (lea_nomem _ _)))
    (fun x y _ => ⟨jgGlue_ok w1.1.1 r2.1 x, jgGlue_ok w1.1.1 r2.1 y⟩) ?_
  rintro x y x1 y1 h ⟨⟨hv1, hm1⟩, k1⟩ ⟨⟨hv2, hm2⟩, k2⟩
  obtain ⟨p1, cR1, cW1⟩ := jg_args h.1 hc
  obtain ⟨p2, cR2, cW2⟩ := jg_args h.2.1 hc
  have hs1 : x1.gpr .rsp = x.gpr .rsp := k1.gpr (by decide)
  have hs2 : y1.gpr .rsp = y.gpr .rsp := k2.gpr (by decide)
  have e1 := h.eq w3.1.2
  have e2 := h.eq r2.2
  have e3 := h.eq r3.2
  refine ⟨_, _, _, _, p1 _ hv1 k1, p2 _ hv2 k2, ?_, by rw [k1.2.1, k1.2.2]; exact cR1, by rw [k1.2.2]; exact cW1,
    by rw [k2.2.1, k2.2.2]; exact cR2, by rw [k2.2.2]; exact cW2, by rw [hs1, hs2, h.2.2.2]⟩
  simp only [Contract.clear, jgK, State.withRegions_gpr, State.callEntry_rsp, ce_gpr' _ (by decide : Reg.rdi ≠ .rsp), ce_gpr' _ (by decide : Reg.r8 ≠ .rsp),
    ce_gpr' _ (by decide : Reg.rsi ≠ .rsp), ce_gpr' _ (by decide : Reg.rdx ≠ .rsp), ce_gpr' _ (by decide : Reg.rcx ≠ .rsp), ce_gpr' _ (by decide : Reg.r9 ≠ .rsp),
    hv1.1, hv1.2.1, hv1.2.2.1, hv1.2.2.2.1, hv1.2.2.2.2.1, hv1.2.2.2.2.2, hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2.1, hv2.2.2.2.2.1, hv2.2.2.2.2.2,
    pa, e1, e2, e3, hs1, hs2, h.2.2.2, and_self]

theorem prfjAt_tr (fast : Bool) {N n o w a : Nat} (hc : pjChk (rbs ++ wbs) wbs n o w a = true) (hN : N + 8 ≤ 256) (hn0 : 0 < n) (hn : n ≤ lim fast) :
    RelCT isa (LRel rbs wbs) (prfjAt fast N n o w a) fun _ _ => True := by
  have hl := Nat.le_trans hn (lim_le fast)
  have hc' := hc
  simp only [pjChk, wrOk, rdOk, Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, r1⟩, r2⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hc'
  refine glueCall_tr (k := (prfjK N n).clear) (prfj_ok fast hN hn0 hn) (prfj_ct fast hN hn0 hn)
    (block_nomem_tr (nomem_append (nomem_append (nomem_append (nomem_append (nomem_append (lea_nomem _ _) (lea_nomem _ _)) (lea_nomem _ _))
      (lea_nomem _ _)) (lea_nomem _ _)) (nomem_append (a := [_]) (mov32i_nomem _ _) (mov32i_nomem _ _))))
    (fun x y _ => ⟨pjGlue_ok w1.1.1 w2.1.1 r2.1 (by omega_using [hN]) (by omega_using [hl]) x, pjGlue_ok w1.1.1 w2.1.1 r2.1 (by omega_using [hN]) (by omega_using [hl]) y⟩) ?_
  rintro x y x1 y1 h ⟨⟨hv1, hm1⟩, k1⟩ ⟨⟨hv2, hm2⟩, k2⟩
  obtain ⟨p1, cR1, cW1⟩ := pj_args (N := N) h.1 hc
  obtain ⟨p2, cR2, cW2⟩ := pj_args (N := N) h.2.1 hc
  have hs1 : x1.gpr .rsp = x.gpr .rsp := k1.gpr (by decide)
  have hs2 : y1.gpr .rsp = y.gpr .rsp := k2.gpr (by decide)
  have e1 := h.eq w3.1.2
  have e3 := h.eq r2.2
  refine ⟨_, _, _, _, p1 _ hv1 k1, p2 _ hv2 k2, ?_, by rw [k1.2.1, k1.2.2]; exact cR1, by rw [k1.2.2]; exact cW1,
    by rw [k2.2.1, k2.2.2]; exact cR2, by rw [k2.2.2]; exact cW2, by rw [hs1, hs2, h.2.2.2]⟩
  simp only [Contract.clear, prfjK, State.withRegions_gpr, State.callEntry_rsp, ce_gpr' _ (by decide : Reg.rdi ≠ .rsp), ce_gpr' _ (by decide : Reg.r8 ≠ .rsp),
    ce_gpr' _ (by decide : Reg.rsi ≠ .rsp), ce_gpr' _ (by decide : Reg.rcx ≠ .rsp), ce_gpr' _ (by decide : Reg.rax ≠ .rsp),
    hv1.1, hv1.2.1, hv1.2.2.1, hv1.2.2.2.1, hv1.2.2.2.2.1, hv2.1, hv2.2.1, hv2.2.2.1, hv2.2.2.2.1, hv2.2.2.2.2.1,
    pa, e1, e3, hs1, hs2, h.2.2.2, and_self]

/-- One more whole block. -/
theorem rep_append_block {M B : List Byte} {q : Nat} (hM : M.length = 136 * q) (hB : B.length = 136) :
    VG.Proof.Sha3.Rep 136 (M ++ B) = keccakF (xorBytes (VG.Proof.Sha3.Rep 136 M) B) := by
  have e₁ : M.length / 136 = q := by rw [hM, Nat.mul_div_cancel_left _ (by decide)]
  have e₂ : (M ++ B).length / 136 = q + 1 := by rw [List.length_append, hM, hB]; omega_arith
  rw [VG.Proof.Sha3.Rep, VG.Proof.Sha3.Rep, e₁, e₂, List.drop_eq_nil_of_le (by rw [List.length_append, hM, hB]; omega_arith),
    List.drop_eq_nil_of_le (Nat.le_of_eq hM), VG.Proof.Sha3.xorBytes_nil, VG.Proof.Sha3.xorBytes_nil, VG.Proof.Sha3.absorb_eq, e₂,
    VG.Proof.Sha3.absorbN_succ, VG.Proof.Sha3.absorbN_append _ (Nat.le_of_eq hM.symm), VG.Proof.Sha3.absorb_eq, e₁, Spec.Sha3.block,
    List.drop_append_of_le_length (Nat.le_of_eq hM.symm), List.drop_eq_nil_of_le (Nat.le_of_eq hM), List.nil_append,
    List.take_of_length_le (Nat.le_of_eq hB)]

end

/-! ## The hashes -/

section
open VG.Proof.MlKem.X86_64.Decaps (DC DM dcDk dcC dcEk dcM' dcG dcKb dcR dcW dcB dcB_bases dcRC dcBC dcBC_bases dcRD dcBD dW dcChk DcWfB slice_of EncI hW₂ shakeSuffix31)
open VG.Proof.MlKem.X86_64.DjF16 (zcE zcE_length)
open VG.Impl.MlKem.X86_64.Top16 (prfO)

/-- What `prfjAt N n` needs of the layout, for the block at `a` of the ciphertext, to keep what is known. -/
def pjStep (K : Kem16) (fast : Bool) (N n a : Nat) : Bool :=
  pjChk (dcBC K.L) (dcW K.L) n (K.oPR + 128 * N) K.oW a && dcChk K.L (pjW n (K.oPR + 128 * N) K.oW) &&
    keepB (dcBC K.L) (pjW n (K.oPR + 128 * N) K.oW) (sc oG) 64 && keepB (dcBC K.L) (pjW n (K.oPR + 128 * N) K.oW) (sc oM) 32 &&
    (List.range N).all (fun i => keepB (dcBC K.L) (pjW n (K.oPR + 128 * N) K.oW) (prfO K i) 128) &&
    decide ((32 + a) % 136 = 0 ∧ a + 136 ≤ K.L.ctLen ∧ 0 < n ∧ n ≤ lim fast ∧ N + 8 ≤ 256)

/-- What `jRest a` needs of the layout. -/
def restChk (K : Kem16) (a : Nat) : Bool :=
  pieceChk (dcBC K.L) (dcW K.L) ((.r14, a), K.L.ctLen - a) && decide ((32 + a) % 136 = 0 ∧ a ≤ K.L.ctLen) &&
    (List.range (2 * K.L.k + 1)).all fun i => keepB (dcBC K.L) hW₂ (prfO K i) 128

/-- What `hashes` needs of the layout. -/
structure LnWf (K : Kem16) : Prop where
  jg : jgChk (dcBD K.L) (dcW K.L) K.oW (768 * K.L.k + 32) dW = true
  jgK : (dcChk K.L (jgW K.oW) && keepB (dcB K.L) (jgW K.oW) (sc oM) 32 && decide (104 ≤ K.L.ctLen)) = true
  p₀ : pjStep K true 0 7 104 = true
  p₁ : (decide (2 * K.L.k + 1 = 7) || (pjStep K true 7 (2 * K.L.k + 1 - 7) 240 && decide (7 < 2 * K.L.k + 1))) = true
  rest : restChk K (if 2 * K.L.k + 1 = 7 then 240 else 376) = true
  q₀ : pjStep K false 0 3 104 = true
  q₁ : pjStep K false 3 3 240 = true
  q₂ : (pjStep K false 6 (2 * K.L.k + 1 - 6) 376 && decide (6 < 2 * K.L.k + 1)) = true
  restL : restChk K 512 = true

variable {K : Kem16}

/-- Between the hashes: `J` has absorbed `z` and `a` bytes of `c`, and `N` outputs of `PRF₂` are written. -/
structure HI (K : Kem16) (N a : Nat) (σ s : State) : Prop where
  dc : DC K.L σ s
  r15 : s.gpr .r15 = 1
  m : bytesAt s.mem (pa s (sc oM)) 32 = dcM' K.L σ
  g : bytesAt s.mem (pa s (sc oG)) 64 = Spec.Sha3.sha3_512 (dcM' K.L σ ++ KPke.dkH K.L.p (dcDk K.L σ))
  j : Repr s.mem (pa s (sc 0)) 136 (KPke.dkZ K.L.p (dcDk K.L σ) ++ (dcC K.L σ).take a)
  prf : ∀ i < N, bytesAt s.mem (pa s (prfO K i)) 128 = prf 2 (dcG K.L σ).2 (BitVec.ofNat 8 i)

/-- `r'`, from the 64 bytes of `G`. -/
theorem sig_of {L : Kem} {σ s : State}
    (g : bytesAt s.mem (pa s (sc oG)) 64 = Spec.Sha3.sha3_512 (dcM' L σ ++ KPke.dkH L.p (dcDk L σ))) :
    bytesAt s.mem (pa s sigP) 32 = (dcG L σ).2 := by
  have e := VG.Proof.MlKem.bytesAt_drop s.mem (pa s (sc oG)) (k := 32) (len := 64) (by decide)
  have e' : (bytesAt s.mem (pa s (sc oG)) 64).drop 32 = bytesAt s.mem (pa s sigP) 32 := by
    rw [e, pa, pa, off_add]
  rw [← e', g]; rfl

theorem dkZ_length (L : Kem) (σ : State) : (KPke.dkZ L.p (dcDk L σ)).length = 32 := by
  have := zcE_length L σ
  have hc : (dcC L σ).length = L.ctLen := VG.Proof.MlKem.bytesAt_length _ _ _
  rw [List.length_append, hc] at this
  omega_using [this]

theorem jgAt_hi (fast : Bool) (W : DcWfB K.L K.oCT16) (F : LnWf K) {σ : State} (hp : (decapsK K.L).pre σ) {s : State} (h : DM K.L σ s) :
    WP isa (jgAt K fast K.oW) s (HI K 0 104 σ) := by
  have L₀ := h.dc.lay W hp
  have hdk : 768 * K.L.k + 96 = K.L.dkLen := rfl
  have hk := F.jgK
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  refine WP.mono (jgAt_ok fast (h.dc.layD W hp) F.jg) fun s₁ ⟨hP, g, j⟩ => ⟨h.dc.step W hp hP.b hk.1.1, by rw [hP.cs .r15 (by decide), h.r15],
    by rw [L₀.keepBytes hP.b hk.1.2]; exact h.m, ?_, ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · rw [hP.pa rbx_cs, g, h.m, slice_of h.dc.dk (show 768 * K.L.k + 32 + 32 ≤ K.L.dkLen by omega_using [hdk])]; rfl
  · rw [hP.pa rbx_cs, ← h.dc.c, VG.Proof.MlKem.bytesAt_take _ _ hk.2]
    rw [slice_of h.dc.dk (show 768 * K.L.k + 64 + 32 ≤ K.L.dkLen by omega_using [hdk])] at j
    exact j

theorem prfjAt_hi (fast : Bool) (W : DcWfB K.L K.oCT16) {σ : State} (hp : (decapsK K.L).pre σ) {N n a : Nat} (hc : pjStep K fast N n a = true) {s : State}
    (h : HI K N a σ s) : WP isa (prfjAt fast N n (K.oPR + 128 * N) K.oW a) s (HI K (N + n) (a + 136) σ) := by
  have L₀ := h.dc.layC W hp
  simp only [pjStep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨c, cK⟩, cG⟩, cM⟩, cP⟩, ha, hl, hn0, hn, hN⟩ := hc
  refine WP.mono (prfjAt_ok fast L₀ c hN hn0 hn) fun s₁ ⟨hP, o, j⟩ => ⟨h.dc.step W hp hP.b cK, by rw [hP.cs .r15 (by decide), h.r15],
    by rw [L₀.keepBytes hP.b cM]; exact h.m, by rw [L₀.keepBytes hP.b cG]; exact h.g, ?_, fun i hi => ?_⟩
  · have hz := dkZ_length K.L σ
    have hcl : (dcC K.L σ).length = K.L.ctLen := VG.Proof.MlKem.bytesAt_length _ _ _
    have hj : stateAt s.mem (pa s (sc 0)) = VG.Proof.Sha3.Rep 136 _ := h.j
    show stateAt _ _ = VG.Proof.Sha3.Rep 136 _
    rw [hP.pa rbx_cs, j, hj, slice_of h.dc.c hl, List.take_add, ← List.append_assoc,
      rep_append_block (M := KPke.dkZ K.L.p (dcDk K.L σ) ++ (dcC K.L σ).take a) (q := (32 + a) / 136) (by rw [List.length_append, List.length_take, hz, hcl]; omega_using [ha, hl])
        (by rw [List.length_take, List.length_drop, hcl]; omega_using [hl])]
  · rcases (by omega_using [] : i < N ∨ N ≤ i) with hi' | hi'
    · rw [L₀.keepBytes hP.b (cP i hi')]; exact h.prf i hi'
    · have e := o (i - N) (by omega_using [hi, hi'])
      rw [sig_of h.g, show K.oPR + 128 * N + 128 * (i - N) = K.oPR + 128 * i by omega_using [hi'], show N + (i - N) = i by omega_using [hi']] at e
      rw [hP.pa rbx_cs]; exact e

/-- After the hashes: the inputs of the re-encryption, and its outputs of `PRF₂`. -/
abbrev HO (W : DcWfB K.L K.oCT16) (σ s : State) : Prop :=
  EncI W σ s ∧ ∀ i < 2 * K.L.k + 1, bytesAt s.mem (pa s (prfO K i)) 128 = prf 2 (dcG K.L σ).2 (BitVec.ofNat 8 i)

theorem jRest_ok (P : Proof.Sha3.X86_64.Permutation) (W : DcWfB K.L K.oCT16) {σ : State} (hp : (decapsK K.L).pre σ) {a : Nat}
    (hc : restChk K a = true) {s : State} (h : HI K (2 * K.L.k + 1) a σ s) : WP isa (jRest K a P.callee) s (HO W σ) := by
  have L₀ := h.dc.layC W hp
  have LB := h.dc.lay W hp
  have hdk : 768 * K.L.k + 96 = K.L.dkLen := rfl
  simp only [restChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨c, ha, hl⟩, cP⟩ := hc
  obtain ⟨hrate, hk, -, hsq, hna, hocs⟩ := hashChk_spec W.h₂
  have hz := dkZ_length K.L σ
  have hcl : (dcC K.L σ).length = K.L.ctLen := VG.Proof.MlKem.bytesAt_length _ _ _
  unfold jRest
  refine WP.seq (WP.mono (absAllWith_ok P (dcBC_bases K.L) hrate [((.r14, a), K.L.ctLen - a)] L₀ 0 _
    (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact c) (by decide)
    (by rw [List.length_append, List.length_take, hz, hcl, Nat.min_eq_left hl, ha]) h.j) fun s₁ ⟨hP₁, hR₁⟩ => ?_)
  have L₁ := L₀.post hP₁.b (dcBC_bases K.L)
  have e₁ : pa s₁ (sc 0) = pa s (sc 0) := hP₁.pa rbx_cs
  have em : (KPke.dkZ K.L.p (dcDk K.L σ) ++ (dcC K.L σ).take a) ++ pieces s [((.r14, a), K.L.ctLen - a)] = zcE K.L σ := by
    simp only [pieces, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [slice_of h.dc.c (show a + (K.L.ctLen - a) ≤ K.L.ctLen by omega_using [hl]), List.take_of_length_le (l := (dcC K.L σ).drop a)
      (by rw [List.length_drop, hcl]), List.append_assoc, List.take_append_drop]
  rw [em] at hR₁
  refine WP.seq (WP.mono (kpadWith_ok P (show 0x1f < 256 by decide) (KPadH.of L₁ hk hrate (pos := (32 + K.L.ctLen) % 136) (Nat.mod_lt _ (by decide))))
    fun s₂ ⟨hP₂, hS₂⟩ => ?_)
  have hP₂' : PPost s₁ s₂ [(sc 0, 200), (sc 200, 640)] := hP₂
  have L₂ := L₁.post hP₂.b (dcBC_bases K.L)
  have e₂ : pa s₂ (sc 0) = pa s₁ (sc 0) := hP₂.pa rbx_cs
  have hS := hS₂ (zcE K.L σ) (by rw [e₁]; exact hR₁) (by rw [zcE_length])
  refine WP.mono (ksqzWith_ok P hna (KSqzH.of L₂ hsq hrate)) fun s₃ ⟨hP₃, ho⟩ => ?_
  have hP₃' : PPost s₂ s₃ [(sc 0, 200), (sc oKB, 32), (sc 200, 640)] := hP₃
  have eo : pa s₃ (sc oKB) = pa s₂ (sc oKB) := hP₃.pa rbx_cs
  have hP : PPost s s₃ hW₂ := PPost.trans (PPost.trans hP₁ hP₂' (by decide) (fun w hw => hw) (fun w hw => hw)) hP₃'
    (cs3 (by decide) hocs (by decide)) sub_ab sub_acb
  have hkb : bytesAt s₃.mem (pa s₃ (sc oKB)) 32 = dcKb K.L σ := by
    rw [eo, ho, e₂, hS, shakeSuffix31, dcKb, J_eq]
  have hG : bytesAt s₃.mem (pa s₃ (sc oG)) 64 = Spec.Sha3.sha3_512 (dcM' K.L σ ++ KPke.dkH K.L.p (dcDk K.L σ)) := by
    rw [LB.keepBytes hP.b W.h₂G]; exact h.g
  have hK : bytesAt s₃.mem (pa s₃ (sc oG)) 32 = (dcG K.L σ).1 := by
    rw [← VG.Proof.MlKem.bytesAt_take _ _ (show 32 ≤ 64 by decide), hG]; rfl
  have k₃ := h.dc.step W hp hP.b W.h₂K
  refine ⟨⟨⟨⟨hp, k₃, hK, hkb⟩, slice_of k₃.dk (show 384 * K.L.k + (384 * K.L.k + 32) ≤ K.L.dkLen by omega_using [hdk]), ?_, sig_of hG⟩, ?_⟩, fun i hi => ?_⟩
  · rw [LB.keepBytes hP.b W.h₂M]; exact h.m
  · rw [hP.cs .r15 (by decide), h.r15]
  · rw [L₀.keepBytes hP.b (cP i hi)]; exact h.prf i hi

theorem hashes_ok (P : Proof.Sha3.X86_64.Permutation) (W : DcWfB K.L K.oCT16) (F : LnWf K) (fast : Bool) {σ : State} (hp : (decapsK K.L).pre σ)
    {s : State} (h : DM K.L σ s) : WP isa (Lanes.hashes K fast P.callee) s (HO W σ) := by
  refine WP.seq (WP.mono (jgAt_hi fast W F hp h) fun s₁ h₁ => ?_)
  cases fast
  · have q₂ := F.q₂
    simp only [Bool.and_eq_true, decide_eq_true_eq] at q₂
    refine WP.seq (WP.mono (prfjAt_hi false W hp F.q₀ h₁) fun s₂ h₂ => WP.seq (WP.mono (prfjAt_hi false W hp F.q₁ h₂) fun s₃ h₃ =>
      WP.seq (WP.mono (prfjAt_hi false W hp q₂.1 h₃) fun s₄ h₄ => ?_)))
    rw [show 0 + 3 + 3 + (2 * K.L.k + 1 - 6) = 2 * K.L.k + 1 by have := q₂.2; omega_using [this]] at h₄
    exact jRest_ok P W hp F.restL h₄
  have p₁ := F.p₁
  have r := F.rest
  refine WP.seq (WP.mono (prfjAt_hi true W hp F.p₀ h₁) fun s₂ h₂ => ?_)
  by_cases e : 2 * K.L.k + 1 = 7
  · rw [ite_eq_left e] at r ⊢
    exact jRest_ok P W hp r (by rw [e]; exact h₂)
  · rw [ite_eq_right e] at r ⊢
    simp only [e, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at p₁
    refine WP.seq (WP.mono (prfjAt_hi true W hp p₁.1 h₂) fun s₃ h₃ => ?_)
    rw [show 0 + 7 + (2 * K.L.k + 1 - 7) = 2 * K.L.k + 1 by have := p₁.2; omega_using [this]] at h₃
    exact jRest_ok P W hp r h₃

/-! ## Constant time -/

theorem jRest_trL (P : Proof.Sha3.X86_64.Permutation) (W : DcWfB K.L K.oCT16) {a : Nat} (hc : restChk K a = true) :
    RelCT isa (LRel (dcRC K.L) (dcW K.L)) (jRest K a P.callee) fun _ _ => True := by
  simp only [restChk, Bool.and_eq_true] at hc
  obtain ⟨hrate, hk, -, hsq, hna, hocs⟩ := hashChk_spec W.h₂
  have hin : inB (dcBC K.L) (sc oKB) 32 = true := by
    simp only [ksqzChk, wrOk, rdOk, Bool.and_eq_true] at hsq; exact hsq.1.1.1.2.1.2
  unfold jRest
  refine RelCT.seq (absAllWith_tr P (dcBC_bases K.L) hrate hk [((.r14, a), K.L.ctLen - a)] 0
    (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact hc.1.1) (by decide)) (RelCT.seq (LRel.step (dcBC_bases K.L)
      (RelCT.mono (kpadWith_tr P (rate := 136) (pos := (32 + K.L.ctLen) % 136) (show 0x1f < 256 by decide))
      (fun x y h => ⟨KPadH.of h.1 hk hrate (Nat.mod_lt _ (by decide)), KPadH.of h.2.1 hk hrate (Nat.mod_lt _ (by decide)),
        h.eq (kChk_in hk), h.2.2.2⟩) fun _ _ _ => trivial)
      fun x Lx => WP.mono (kpadWith_ok P (show 0x1f < 256 by decide) (KPadH.of Lx hk hrate (Nat.mod_lt _ (by decide)))) fun _ h => ⟨_, h.1⟩)
      (RelCT.mono (ksqzWith_tr P hna) (fun x y h => ⟨KSqzH.of h.1 hsq hrate, KSqzH.of h.2.1 hsq hrate,
        h.eq (kChk_in hk), h.eq hin, h.2.2.2⟩) fun _ _ _ => trivial))

theorem prfjAt_trL {fast : Bool} {N n a : Nat} (hc : pjStep K fast N n a = true) : RelCT isa (LRel (dcRC K.L) (dcW K.L))
    (prfjAt fast N n (K.oPR + 128 * N) K.oW a) (LRel (dcRC K.L) (dcW K.L)) := by
  simp only [pjStep, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨c, -⟩, -⟩, -⟩, -⟩, -, -, hn0, hn, hN⟩ := hc
  exact LRel.step (dcBC_bases K.L) (prfjAt_tr fast c hN hn0 hn) fun x Lx => WP.mono (prfjAt_ok fast Lx c hN hn0 hn) fun _ h => ⟨_, h.1⟩

theorem hashes_trL (P : Proof.Sha3.X86_64.Permutation) (W : DcWfB K.L K.oCT16) (F : LnWf K) (fast : Bool) :
    RelCT isa (fun x y => LRelW dW (dcRD K.L) (dcW K.L) x y ∧ LRel (dcRC K.L) (dcW K.L) x y) (Lanes.hashes K fast P.callee)
      fun _ _ => True := by
  refine RelCT.seq (RelCT.postDep (RelCT.mono (jgAt_tr fast F.jg) (fun _ _ h => h.1) fun _ _ _ => trivial)
      (F := fun x x' => ∃ W, Post x x' W)
      (fun x y h => ⟨WP.mono (jgAt_ok fast h.1.1 F.jg) fun _ h => ⟨_, h.1⟩, WP.mono (jgAt_ok fast h.1.2.1 F.jg) fun _ h => ⟨_, h.1⟩⟩)
      fun _ _ _ _ h ⟨_, hx⟩ ⟨_, hy⟩ => h.2.post (dcBC_bases K.L) hx.b hy.b) ?_
  cases fast
  · have q₂ := F.q₂
    simp only [Bool.and_eq_true] at q₂
    exact RelCT.seq (prfjAt_trL F.q₀) (RelCT.seq (prfjAt_trL F.q₁) (RelCT.seq (prfjAt_trL q₂.1) (jRest_trL P W F.restL)))
  have p₁ := F.p₁
  have r := F.rest
  refine RelCT.seq (prfjAt_trL F.p₀) ?_
  by_cases e : 2 * K.L.k + 1 = 7
  · rw [ite_eq_left e] at r ⊢
    exact jRest_trL P W r
  · rw [ite_eq_right e] at r ⊢
    simp only [e, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at p₁
    exact RelCT.seq (prfjAt_trL p₁.1) (jRest_trL P W r)

end

/-! ## Decapsulation -/

section
open VG.Proof.MlKem.X86_64.Decaps VG.Proof.MlKem.X86_64.Decaps16 VG.Proof.MlKem.X86_64.DcMat
open VG.Impl.MlKem.X86_64.Top16 (cbdN)

variable {K : Kem16}

/-- The re-encryption, after its outputs of `PRF₂`. -/
abbrev encL (K : Kem16) (c : Callee4) : Prog isa :=
  .seq (seqR (cbdN K c.arith) 0 (2 * K.L.k + 1))
    (K.L.kpkeEncAt c.mul (sc K.oCT16) (.r13, K.L.dkLen) (.r13, 384 * K.L.k) (sc K.oR) (sc oM) (sc K.oZ))

theorem ea16_of (F : DmWf K) {σ : State} (hm : dcMat K.L σ) {s : State} (h : HO F.toDcWfB σ s) :
    ∃ iters a, AOf K.L σ iters a ∧ Enc16.EA16 K (dcX F.toDcWfB σ) (.r13, 384 * K.L.k) (.r13, K.L.dkLen) a
      (dcEk K.L σ) (dcM' K.L σ) (dcG K.L σ).2 0 s := by
  obtain ⟨iters, a, hs, h₀⟩ := ea0_of F hm h.1
  exact ⟨iters, a, hs, h₀.i, h₀.r15, h₀.mat, h.2, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem encL_ok (v : Sample4Impl) (hK : KpkeOk K.L v.callee.mul) (F : DmWf K) {σ : State} (hm : dcMat K.L σ) {s : State}
    (h : HO F.toDcWfB σ s) : WP isa (encL K v.callee) s (SelM K σ) := by
  obtain ⟨iters, a, hs, h₀⟩ := ea16_of F hm h
  refine WP.seq (WP.mono (seqR_ok (I := fun k => Enc16.EA16 K (dcX F.toDcWfB σ) (.r13, 384 * K.L.k) (.r13, K.L.dkLen) a
      (dcEk K.L σ) (dcM' K.L σ) (dcG K.L σ).2 k) (2 * K.L.k + 1) 0
    (fun k _ hk' s hs => WP.mono (Enc16.y_okA v.arith F.rest (by omega_using [hk']) hs) fun _ h => h.2) s h₀) fun s₁ h₁ => ?_)
  rw [Nat.zero_add] at h₁
  exact WP.mono (Enc16.tail_okA hK (show Reg.r13 ∉ argRegs by decide) (show Reg.r13 ∉ argRegs by decide) (show (sc K.oCT16).1 ∈ calleeSaved from (by decide : Reg.rbx ∈ calleeSaved)) F.tlA h₁.toT)
    fun _ ⟨_, ho, h15, hct⟩ => ⟨iters, a, hs, ho.1, ho.2, h15, hct⟩

theorem EA16.any {oc : Nat} {W : DcWfB K.L oc} {σ : State} {E Ap : Ptr} {a : Nat → Nat → Poly} {ek m r : List Byte} {n : Nat}
    {s : State} (h : Enc16.EA16 K (dcX W σ) E Ap a ek m r n s) : Enc16.EA16 K (dcXA W) E Ap a ek m r n s :=
  ⟨EIn.any h.i, h.r15, h.mat, h.prf, h.rr⟩

theorem encL_tr (v : Sample4Impl) (hK : KpkeOk K.L v.callee.mul) (F : DmWf K) :
    RelCT isa (RM K.L (HO F.toDcWfB)) (encL K v.callee) (RM K.L (SelM K)) := by
  refine relInv (fun σ s _ hs => WP.mono (encL_ok v hK F hs.2 hs.1) fun _ h => ⟨h, hs.2⟩) ?_
  have ht := F.tlA
  simp only [Enc16.tailChkA, Bool.and_eq_true] at ht
  have y := seqR_tr (R := fun k x y => LRel (dcR K.L) (dcW K.L) x y ∧ Enc16.EA16x K (dcXA F.toDcWfB) (.r13, 384 * K.L.k) (.r13, K.L.dkLen) k x ∧
      Enc16.EA16x K (dcXA F.toDcWfB) (.r13, 384 * K.L.k) (.r13, K.L.dkLen) k y) (2 * K.L.k + 1) 0
    fun k _ hk' => Enc16.y_trA v.arith (C := dcXA F.toDcWfB) F.rest (by omega_using [hk'])
  rw [Nat.zero_add] at y
  refine RelCT.seq (RelCT.mono y (fun _ _ ⟨_, _, p₁, p₂, pub, h₁, h₂⟩ => ?_) fun _ _ h => h) (RelCT.mono (kpkeEncAt_trL (M := v.callee.mul) hK
    (show Reg.r13 ∉ argRegs by decide) (show Reg.r13 ∉ argRegs by decide) rbx_na rbx_na rbx_na ht.1) ?_ fun _ _ _ => trivial)
  · obtain ⟨_, a₁, _, e₁⟩ := ea16_of F h₁.2 h₁.1
    obtain ⟨_, a₂, _, e₂⟩ := ea16_of F h₂.2 h₂.1
    exact ⟨dc_lrel F.toDcWfB p₁ p₂ pub h₁.1.1.1.out.2.dc h₂.1.1.1.out.2.dc, ⟨a₁, _, _, _, EA16.any e₁⟩, ⟨a₂, _, _, _, EA16.any e₂⟩⟩
  · rintro x y ⟨hl, ⟨_, _, _, _, h₁⟩, ⟨_, _, _, _, h₂⟩⟩
    have t₁ := h₁.toT
    have t₂ := h₂.toT
    exact ⟨hl, ⟨t₁.redA, t₁.redR⟩, ⟨t₂.redA, t₂.redR⟩⟩

end

end VG.Proof.MlKem.X86_64.Lanes

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64

open Decaps Decaps16 DcMat in
theorem kemDecapsMatL_correct {K : Kem16} (v : Sample4Impl) (hK : KpkeOk K.L v.callee.mul) (F : DmWf K) (F' : Lanes.LnWf K)
    (hctl : ctlOk (kemDecapsMatL K v.callee) = true) (σ : State) (hp : (decapsKM K.L).pre σ) :
    ∃ t s', Exec isa (kemDecapsMatL K v.callee) σ t s' ∧ abiPreserved σ s' ∧ (decapsKM K.L).post σ s' := by
  obtain ⟨hp, hm⟩ := hp
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (pro_ok F.toDcWfB hp) fun s₁ ⟨h₁, h15⟩ =>
    WP.seq (WP.mono (dec_ok hK F.toDc16Wf hp h₁ h15) fun s₂ h₂ =>
      WP.seq (WP.mono (v.hkeccak ▸ Lanes.hashes_ok v.keccak F.toDcWfB F' _ hp h₂) fun s₃ h₃ =>
        WP.seq (WP.mono (Lanes.encL_ok v hK F hm h₃) fun s₄ ⟨iters, a, hs, h₄⟩ =>
          WP.seq (WP.mono (select_okC F.toDcWfB h₄) fun s₅ h₅ =>
            WP.mono (topEpi_ok h₅.dc.top (h₅.hin F.toDcWfB hp)) fun s₆ ⟨hr, hg, hm'⟩ =>
              (⟨hg, post_ofM F.toDcWfB hs h₅ hr hm'⟩ : gprPreserved σ s₆ ∧ (decapsK K.L).post σ s₆))))))
  exact ⟨t, s', he, abiPreserved_of_ctl hctl he hF.1, hF.2⟩

open Decaps Decaps16 DcMat in
theorem kemDecapsMatL_ct {K : Kem16} (v : Sample4Impl) (hK : KpkeOk K.L v.callee.mul) (F : DmWf K) (F' : Lanes.LnWf K) :
    ConstantTime isa (decapsKM K.L).pre (decapsKM K.L).pub (kemDecapsMatL K v.callee) := by
  refine relStart (Q := fun _ _ => True) (RelCT.mono (P := RM K.L fun σ s => s = σ) ?_
    (fun _ _ ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁.1, p₂.1, pub, ⟨h₁, p₁.2⟩, ⟨h₂, p₂.2⟩⟩) fun _ _ h => h)
  unfold kemDecapsMatL
  refine RelCT.seq (relInvC (I' := fun σ s => DC K.L σ s ∧ s.gpr .r15 = 1)
    (fun σ s hp hs => by subst hs; exact pro_ok F.toDcWfB hp) pro_tr) ?_
  refine RelCT.seq (relInvC (I' := DM K.L) (fun σ s hp hs => dec_ok hK F.toDc16Wf hp hs.1 hs.2)
    (dec_tr hK F.toDc16Wf)) ?_
  refine RelCT.seq (relInvC (I' := Lanes.HO F.toDcWfB) (fun σ s hp hs => v.hkeccak ▸ Lanes.hashes_ok v.keccak F.toDcWfB F' _ hp hs)
    (rel2_of (v.hkeccak ▸ Lanes.hashes_trL v.keccak F.toDcWfB F' _) fun _ _ _ _ p₁ p₂ pub h₁ h₂ =>
      ⟨dc_lrelD F.toDcWfB p₁ p₂ pub h₁.dc h₂.dc, dc_lrelC F.toDcWfB p₁ p₂ pub h₁.dc h₂.dc⟩)) ?_
  refine RelCT.seq (Lanes.encL_tr v hK F) ?_
  refine RelCT.seq (relInvC (I' := DEndM K.L)
    (fun σ s _ ⟨iters, a, hs, h⟩ => WP.mono (select_okC F.toDcWfB h) fun _ h' => ⟨iters, a, hs, h'⟩)
    (select_trM F.toDcWfB)) ?_
  exact RelCT.mono epi_trM (fun _ _ ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩ => ⟨σ₁, σ₂, p₁, p₂, pub, h₁.1, h₂.1⟩)
    fun _ _ _ => trivial

end VG.Proof.MlKem.X86_64
