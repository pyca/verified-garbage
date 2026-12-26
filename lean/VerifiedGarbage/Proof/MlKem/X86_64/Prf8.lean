module

public import VerifiedGarbage.Proof.MlKem.X86_64.Prfs
public import VerifiedGarbage.Proof.MlKem.X86_64.FragCall
import VerifiedGarbage.Proof.MlKem.X86_64.S4Loop
public import VerifiedGarbage.Proof.MlKem.X86_64.S4Squeeze
import VerifiedGarbage.Proof.MlKem.X86_64.FragC
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.CallLay
import VerifiedGarbage.Proof.Framework.X86_64.Avx
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.Sha3.Arith
public import VerifiedGarbage.Proof.Sha3.X86_64.X4.Shake34
public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
import VerifiedGarbage.Proof.MlKem.X86_64.ArithOk
import VerifiedGarbage.Proof.Variants.Keccak.X86_64.Avx512
meta import VerifiedGarbage.Impl.MlKem.X86_64.Frag
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Proof.MlKem.X86_64.FragCall

/-!
# ML-KEM on x86-64: up to eight outputs of `PRF₂` at once

`prf8` (`Impl/MlKem/X86_64/Frag.lean`) meets `prf8K`, and the callers' `prfsAvx512` is
what `Callee4.prfs` has to be (`prfsAvx512_ok`, `prfsAvx512_tr`).
-/

-- separate module: its proofs cost more than their imports, and `Sample4Impl` changes often
@[expose] public section

namespace VG.Proof.MlKem.X86_64.Prf8

open VG VG.X86_64 VG.Impl.MlKem.X86_64 VG.Impl.MlKem.X86_64.Prf8
open VG.Spec.MlKem
open VG.Spec.Sha3 (keccakF RC bytesAt)
open VG.Proof.Sha3 (byteOf byteOf_eq)
open VG.Proof.Sha3.X86_64.X4 (q4 la Lanes4 Pre4 wp_vmovq wp_vbcast wp_vst wp_vxor readW_write256 q4_ymm)
open VG.Proof.MlKem.X86_64.S4 (vz_ok)
open VG.Proof.MlKem.X86_64.SH (PV P0_lane)
open VG.Proof.MlKem.X86_64.Prf4 (P0 bytes_prf)
open VG.Impl.Sha3.X86_64.X4R (lreg)
open VG.Proof.Sha3.X86_64.X4R (qz YUpd)
open VG.Proof.Sha3.X86_64.Shake34 (keep_upd lreg_tmp wp_ldK wp_unpK wp_shufK rowsK_ok OutOk XI blkR quad_wr wp_e5st)
open VG.Proof.Sha3.X86_64 (wp_movi64 wp_movm wp_store wp_addi wp_nil)

/-- `prf8` for `n` outputs, from index `N`. -/
def prf8K (N n : Nat) : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rsi, 32⟩] ∧ s.wr = [⟨s.gpr .rdi, 2368⟩, ⟨s.gpr .r8, 128 * n⟩] ∧
    (s.gpr .rdx = BitVec.ofNat 64 n ∧ s.gpr .r9 = BitVec.ofNat 64 (0x1f00 + N)) ∧
    Region.Disjoint ⟨s.gpr .rdi, 2368⟩ ⟨s.gpr .r8, 128 * n⟩ ∧ Region.Disjoint ⟨s.gpr .rdi, 2368⟩ ⟨s.gpr .rsi, 32⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rdi, 2368⟩ ∧ (retR s).Disjoint ⟨s.gpr .r8, 128 * n⟩
  post s s' := ∀ i < n, bytesAt s'.mem (s.gpr .r8 + BitVec.ofNat 64 (128 * i)) 128 =
    prf 2 (bytesAt s.mem (s.gpr .rsi) 32) (BitVec.ofNat 8 (N + i))
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .rsp = s₂.gpr .rsp

/-- What `prf8` needs of the state it starts in to write `n` outputs, whatever its last state is. -/
structure Env (σ : State) (n : Nat) : Prop where
  wW : (⟨σ.gpr .rdi, 2368⟩ : Region) ∈ σ.wr
  wO : (⟨σ.gpr .r8, 128 * n⟩ : Region) ∈ σ.wr
  rS : (⟨σ.gpr .rsi, 32⟩ : Region) ∈ σ.rd
  rdx : σ.gpr .rdx = BitVec.ofNat 64 n
  dO : Region.Disjoint ⟨σ.gpr .rdi, 2368⟩ ⟨σ.gpr .r8, 128 * n⟩
  dS : Region.Disjoint ⟨σ.gpr .rdi, 2368⟩ ⟨σ.gpr .rsi, 32⟩

theorem Env.of {σ : State} {N n : Nat} (hp : (prf8K N n).pre σ) : Env σ n := by
  obtain ⟨hr, hw, ⟨hdx, -⟩, hd, hS, -⟩ := hp
  exact ⟨hw ▸ List.mem_cons_self .., hw ▸ List.mem_cons_of_mem _ (List.mem_singleton_self _), hr ▸ List.mem_singleton_self _, hdx, hd, hS⟩

/-- Element `k` of row `r` of the working space before the permutation: of the two groups of states. -/
def G (σ : State) (N r k : Nat) : BitVec 64 :=
  if r < 25 then PV σ.mem (σ.gpr .rsi) (BitVec.ofNat 64 (0x1f00 + (N + 2 * k))) r
  else PV σ.mem (σ.gpr .rsi) (BitVec.ofNat 64 (0x1f00 + (N + (2 * k + 1)))) (r - 25)

/-- While the working space is filled: the elements `D` are written. -/
structure Fl (σ : State) (N : Nat) (v : BitVec 64) (D : Nat → Nat → Prop) (s : State) : Prop where
  keep : Keep [.rax, .r9] σ s
  r9 : s.gpr .r9 = v
  fr : Frame [⟨σ.gpr .rdi, 2368⟩] σ.mem s.mem
  done : ∀ r < 50, ∀ k < 4, D r k → s.mem.readW (la (σ.gpr .rdi) r k) 64 = G σ N r k

section
variable {σ : State} {N n : Nat} {v : BitVec 64} {D D' : Nat → Nat → Prop} {s : State}

theorem Fl.mono (h : Fl σ N v D s) (hD : ∀ r < 50, ∀ k < 4, D' r k → D r k) : Fl σ N v D' s :=
  ⟨h.keep, h.r9, h.fr, fun r hr k hk d => h.done r hr k hk (hD r hr k hk d)⟩

/-- A step that writes no memory. -/
theorem Fl.step' {s' : State} {v' : BitVec 64} (h : Fl σ N v D s) (hm : s'.mem = s.mem) (k : Keep [.rax, .r9] s s') (h9 : s'.gpr .r9 = v') :
    Fl σ N v' D s' :=
  ⟨(h.keep.trans k).mono (by decide), h9, by rw [hm]; exact h.fr, by rw [hm]; exact h.done⟩

theorem Fl.step {s' : State} (h : Fl σ N v D s) (hm : s'.mem = s.mem) (k : Keep [.rax] s s') : Fl σ N v D s' :=
  h.step' hm (k.mono (by decide)) ((k.gpr (by decide)).trans h.r9)

section
variable (hW : (⟨σ.gpr .rdi, 2368⟩ : Region) ∈ σ.wr)
include hW

/-- A row written. -/
theorem row_ok {R : Nat} (hR : R < 50) (h : Fl σ N v D s) (hv : ∀ k < 4, q4 s .xmm0 k = G σ N R k) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', Fl σ N v (fun r k => r = R ∨ D r k) s' → (∀ k < 4, q4 s' .xmm0 k = q4 s .xmm0 k) → s'.gpr = s.gpr → WP isa (.block is) s' Q) :
    WP isa (.block (Impl.Sha3.X86_64.X4.st .rdi R .xmm0 :: is)) s Q := by
  refine wp_vst (a := σ.gpr .rdi + BitVec.ofNat 64 (32 * R)) (by rw [VG.Proof.Sha3.X86_64.ea_at, h.keep.gpr (by decide)])
    (by rw [h.keep.2.2]; exact ⟨_, hW, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩)
    fun s' g q m r w => k s' ⟨⟨fun r hr => by rw [g]; exact h.keep.gpr hr, r.trans h.keep.2.1, w.trans h.keep.2.2⟩, (congrFun g _).trans h.r9, ?_, fun r hr j hk d => ?_⟩
      (fun _ _ => q _ _) g
  · rw [m]
    exact h.fr.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_arith) (by omega_arith))
  · rw [m]
    by_cases e : r = R
    · subst e
      rw [la, ← Offset.add_add, readW_write256 _ _ _ hk, q4_ymm _ _ hk, hv j hk]
    · exact (readW_writeW_off s.mem (σ.gpr .rdi) (s.ymm .xmm0) (d := 32 * r + 8 * j)
        (e := 32 * R) (n := 8) (by omega_arith) (by omega_arith) (by omega_arith)).trans (h.done r hr j hk (d.resolve_left e))

omit hW in
/-- `rax`, whose value is `u`, in every element of `xmm0`. -/
theorem spread_ok {u : BitVec 64} (h : Fl σ N v D s) (hv : s.gpr .rax = u) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', Fl σ N v D s' → (∀ k < 4, q4 s' .xmm0 k = u) → s'.gpr = s.gpr → WP isa (.block is) s' Q) :
    WP isa (.block (spread ++ is)) s Q :=
  wp_vmovq fun s₁ u₁ => wp_vbcast fun s₂ u₂ => k s₂
    (h.step (u₂.mem.trans u₁.mem) ⟨fun r _ => by rw [u₂.gpr, u₁.gpr], u₂.rd.trans u₁.rd, u₂.wr.trans u₁.wr⟩)
    (fun k hk => by rw [u₂.val k hk, u₁.val 0 (by decide), ite_eq_left rfl, hv]) (u₂.gpr.trans u₁.gpr)

end

variable (hp : Env σ n)
include hp

/-- Lane `j` of every state. -/
theorem lanes_ok {j : Nat} (hj : j < 25) (h : Fl σ N v D s) {u : BitVec 64} (hv : ∀ k < 4, q4 s .xmm0 k = u)
    (hP : ∀ w, PV σ.mem (σ.gpr .rsi) w j = u) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', Fl σ N v (fun r k => r = j ∨ r = 25 + j ∨ D r k) s' → (∀ k < 4, q4 s' .xmm0 k = u) → WP isa (.block is) s' Q) :
    WP isa (.block (lanes j ++ is)) s Q :=
  row_ok hp.wW (R := j) (by omega_arith) h (fun k hk => by rw [hv k hk, G, ite_eq_left hj, hP]) fun s₁ f₁ q₁ _ =>
    row_ok hp.wW (R := 25 + j) (by omega_arith) f₁ (fun k hk => by
      rw [q₁ k hk, hv k hk, G, ite_eq_right (by omega_arith), Nat.add_sub_cancel_left, hP])
      fun s₂ f₂ q₂ _ => k s₂ (f₂.mono fun r _ _ _ d => d.elim (fun h => .inr (.inl h)) fun d => d.elim .inl fun d => .inr (.inr d))
        fun k hk => by rw [q₂ k hk, q₁ k hk, hv k hk]

omit hp in
theorem zlane_lt {i : Nat} (hi : i < 19) : 4 < zlane i ∧ zlane i < 25 ∧ zlane i ≠ 16 := by
  unfold zlane; split <;> omega_arith

theorem zero_ok (h : Fl σ N v D s) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', Fl σ N v (fun r k => (∃ i < 19, r = zlane i ∨ r = 25 + zlane i) ∨ D r k) s' → WP isa (.block is) s' Q) :
    WP isa (.block ((Impl.Sha3.X86_64.X4.vb .vpxor .xmm0 .xmm0 .xmm0 :: ((List.range 19).flatMap fun i => lanes (zlane i))) ++ is)) s Q := by
  rw [WP.block_append_iff]
  refine wp_vxor fun s₁ u₁ => WP.mono (wp_range_flatMap (M := isa) (fun i s => Fl σ N v (fun r k => (∃ i' < i, r = zlane i' ∨ r = 25 + zlane i') ∨ D r k) s ∧
      ∀ k < 4, q4 s .xmm0 k = 0) (fun i s hi ⟨f, q⟩ => ?_) 19 (Nat.le_refl _) s₁
    ⟨(h.step u₁.mem ⟨fun r _ => by rw [u₁.gpr], u₁.rd, u₁.wr⟩).mono fun r _ k _ d => d.resolve_left fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _),
      fun k hk => by rw [u₁.val k hk, BitVec.xor_self]; rfl⟩) fun s h => k s h.1
  have z := zlane_lt hi
  refine List.append_nil (lanes _) ▸ lanes_ok hp z.2.1 f q (fun u => by
    rw [PV, ite_eq_right (by omega_arith), ite_eq_right (by omega_arith), ite_eq_right z.2.2]) fun s₁ f₁ q₁ =>
      wp_nil ⟨f₁.mono fun r _ k _ d => ?_, q₁⟩
  rcases d with ⟨i', hi', e⟩ | d
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | rfl
    · exact .inr (.inr (.inl ⟨i', h, e⟩))
    · exact e.elim .inl fun e => .inr (.inl e)
  · exact .inr (.inr (.inr d))

theorem sig_ok (h : Fl σ N v D s) :
    WP isa (.block ((List.range 4).flatMap fun j => .mov .rax (.mem (at_ .rsi (8 * j))) :: (spread ++ lanes j))) s
      (Fl σ N v fun r k => (r < 4 ∨ 25 ≤ r ∧ r < 29) ∨ D r k) := by
  refine WP.mono (wp_range_flatMap (M := isa) (fun i s => Fl σ N v (fun r k => (r < i ∨ 25 ≤ r ∧ r < 25 + i) ∨ D r k) s)
    (fun i s hi f => ?_) 4 (Nat.le_refl _) s (h.mono fun r _ k _ d => d.resolve_left (by omega_arith))) fun s h => h
  refine wp_movm (a := σ.gpr .rsi + BitVec.ofNat 64 (8 * i)) (by rw [ea_at, f.keep.gpr (by decide)])
    ⟨⟨σ.gpr .rsi, 32⟩, List.mem_append_left _ (by rw [f.keep.2.1]; exact hp.rS), Offset.contains_base _ (by omega_arith) (by omega_arith)⟩
    fun s₁ u₁ => ?_
  have e : s₁.gpr .rax = σ.mem.readW (σ.gpr .rsi + BitVec.ofNat 64 (8 * i)) 64 := by
    rw [u₁.gpr, f.fr.readW (r := ⟨σ.gpr .rsi, 32⟩) (Offset.contains_base _ (by omega_arith) (by omega_arith))
      (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.dS.symm) (by decide)]
  refine spread_ok (f.step u₁.mem ⟨fun r hr => u₁.other r (by rintro rfl; exact hr (by decide)), u₁.rd, u₁.wr⟩) e fun s₂ f₂ q₂ _ => ?_
  exact List.append_nil (lanes _) ▸ lanes_ok hp (by omega_arith) f₂ q₂ (fun u => by rw [PV, ite_eq_left hi]) fun s₃ f₃ _ =>
    wp_nil (f₃.mono fun r _ k _ d => d.elim (fun d => (by omega_arith : r = i ∨ r = 25 + i ∨ r < i ∨ 25 ≤ r ∧ r < 25 + i).elim .inl
      fun e => e.elim (fun e => .inr (.inl e)) fun e => .inr (.inr (.inl e))) fun d => .inr (.inr (.inr d)))

theorem last_ok (h : Fl σ N v D s) : WP isa (.block (.movImm64 .rax 0x8000000000000000#64 :: (spread ++ lanes 16))) s
    (Fl σ N v fun r k => r = 16 ∨ r = 41 ∨ D r k) :=
  wp_movi64 fun s₁ u₁ => spread_ok (h.step u₁.mem ⟨fun r hr => u₁.other r (by rintro rfl; exact hr (by decide)), u₁.rd, u₁.wr⟩) u₁.gpr fun s₂ f₂ q₂ _ =>
    List.append_nil (lanes _) ▸ lanes_ok hp (by decide) f₂ q₂ (fun u => rfl) fun s₃ f₃ _ => wp_nil f₃

/-- Element `k` of row `R` written. -/
theorem el_ok {R K : Nat} (hR : R < 50) (hK : K < 4) (h : Fl σ N v D s) (hv : s.gpr .r9 = G σ N R K) {is : List Instr} {Q : State → Prop}
    (k : ∀ s', Fl σ N v (fun r k => r = R ∧ k = K ∨ D r k) s' → s'.gpr = s.gpr → WP isa (.block is) s' Q) :
    WP isa (.block (.store (at_ .rdi (32 * R + 8 * K)) .r9 :: is)) s Q := by
  refine wp_store (a := la (σ.gpr .rdi) R K) (by rw [ea_at, h.keep.gpr (by decide), la])
    (by rw [h.keep.2.2]; exact ⟨_, hp.wW, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩)
    fun s' g m r w => k s' ⟨⟨fun r hr => by rw [g]; exact h.keep.gpr hr, r.trans h.keep.2.1, w.trans h.keep.2.2⟩, (congrFun g _).trans h.r9, ?_, fun r hr j hk d => ?_⟩ g
  · rw [m]
    exact h.fr.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_arith) (by omega_arith))
  · rw [m]
    by_cases e : r = R ∧ j = K
    · obtain ⟨rfl, rfl⟩ := e
      exact (Mem.readW_writeW_self64 ..).trans hv
    · exact (readW_writeW_off s.mem (σ.gpr .rdi) (s.gpr .r9) (d := 32 * r + 8 * j)
        (e := 32 * R + 8 * K) (n := 8) (by omega_arith) (by omega_arith) (by omega_arith)).trans (h.done r hr j hk (d.resolve_left e))

theorem idx_ok (h : Fl σ N v D s) (h9 : v = BitVec.ofNat 64 (0x1f00 + N)) :
    WP isa (.block ((List.range 4).flatMap fun k => [.store (at_ .rdi (128 + 8 * k)) .r9, .alu .add .r9 (.imm 1),
      .store (at_ .rdi (928 + 8 * k)) .r9, .alu .add .r9 (.imm 1)])) s (fun s => ∃ v, Fl σ N v (fun r k => r = 4 ∨ r = 29 ∨ D r k) s) := by
  refine WP.mono (wp_range_flatMap (M := isa) (fun i s => Fl σ N (BitVec.ofNat 64 (0x1f00 + (N + 2 * i))) (fun r k => (r = 4 ∨ r = 29) ∧ k < i ∨ D r k) s) (fun i s hi f => ?_) 4 (Nat.le_refl _) s
    (h9 ▸ h.mono fun r _ k _ d => d.resolve_left (by omega_arith))) fun s h => ⟨_, h.mono fun r _ k hk d => ?_⟩
  · have add {s s' : State} {v : Nat} (u : VG.Proof.Sha3.X86_64.Upd s s' .r9 (s.gpr .r9 + (1#32).signExtend 64))
        (e : s.gpr .r9 = BitVec.ofNat 64 v) : s'.gpr .r9 = BitVec.ofNat 64 (v + 1) := by
      rw [u.gpr, e, BitVec.ofNat_add]; rfl
    have kp {s s' : State} {v : BitVec 64} (u : VG.Proof.Sha3.X86_64.Upd s s' .r9 v) : Keep [.rax, .r9] s s' :=
      ⟨fun r hr => u.other r (by rintro rfl; exact hr (by decide)), u.rd, u.wr⟩
    refine el_ok hp (R := 4) (K := i) (by decide) hi f (by rw [f.r9]; rfl) fun s₁ f₁ g₁ => wp_addi fun s₂ u₂ => ?_
    have e₂ := add u₂ f₁.r9
    refine el_ok hp (R := 29) (K := i) (by decide) hi (f₁.step' u₂.mem (kp u₂) e₂) (by rw [e₂]; rfl) fun s₃ f₃ g₃ =>
      wp_addi fun s₄ u₄ => wp_nil ((f₃.step' u₄.mem (kp u₄) (add u₄ f₃.r9)).mono fun r _ k _ d => ?_)
    rcases d with ⟨h, hk⟩ | d
    · by_cases e : k = i
      · exact h.elim (fun h => .inr (.inl ⟨h, e⟩)) fun h => .inl ⟨h, e⟩
      · exact .inr (.inr (.inl ⟨h, by omega_arith⟩))
    · exact .inr (.inr (.inr d))
  · rcases d with h | h | d
    exacts [.inl ⟨.inl h, hk⟩, .inl ⟨.inr h, hk⟩, .inr d]

omit hp in
theorem all_rows : ∀ r < 50, (r = 4 ∨ r = 29 ∨ r = 16 ∨ r = 41) ∨ (r < 4 ∨ 25 ≤ r ∧ r < 29) ∨ ∃ i < 19, r = zlane i ∨ r = 25 + zlane i := by
  decide

theorem fill_ok (h9 : σ.gpr .r9 = BitVec.ofNat 64 (0x1f00 + N)) :
    WP isa (.block fill) σ fun s => ∃ v, Fl σ N v (fun _ _ => True) s := by
  have f₁ : Fl σ N (σ.gpr .r9) (fun _ _ => False) σ := ⟨Keep.refl _ _, rfl, Frame.refl _ _, fun _ _ _ _ h => h.elim⟩
  unfold fill
  rw [List.append_assoc, List.append_assoc]
  refine zero_ok hp f₁ fun s₂ f₂ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (sig_ok hp f₂) fun s₃ f₃ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (last_ok hp f₃) fun s₄ f₄ => ?_
  refine WP.mono (idx_ok hp f₄ h9) fun s₅ ⟨v, f₅⟩ => ⟨v, f₅.mono fun r hr k hk _ => ?_⟩
  rcases all_rows r hr with (e | e | e | e) | e | e
  exacts [.inl e, .inr (.inl e), .inr (.inr (.inl e)), .inr (.inr (.inr (.inl e))), .inr (.inr (.inr (.inr (.inl e)))),
    .inr (.inr (.inr (.inr (.inr (.inl e)))))]

omit hp in
theorem args_ok (k : Keep [.rax, .r9] σ s) : WP isa (.block args) s fun s' =>
    (s'.mem = s.mem ∧ s'.gpr .r10 = σ.gpr .rdx ∧ s'.gpr .rsi = σ.gpr .rdi + BitVec.ofNat 64 800 ∧
      s'.gpr .rcx = σ.gpr .rdi + BitVec.ofNat 64 2368) ∧ Keep [.r10, .rsi, .rcx] s s' := by
  have e := k.gpr (r := .rdi) (by decide)
  have e' := k.gpr (r := .rdx) (by decide)
  refine WP.keep (rs := [.r10, .rsi, .rcx]) (Q := fun s' => s'.mem = s.mem ∧ s'.gpr .r10 = σ.gpr .rdx ∧ s'.gpr .rsi = σ.gpr .rdi + BitVec.ofNat 64 800 ∧
      s'.gpr .rcx = σ.gpr .rdi + BitVec.ofNat 64 2368) ?_ (by decide)
  unfold args
  xrun [e, e']
  exact ⟨rfl, rfl⟩

end

/-- Where output `i` starts in the working space. -/
def ofs (i : Nat) : Nat := 800 * (i % 2) + 8 * (i / 2)

/-- The working space before the permutation: the states `A 0`, …, `A 7`. -/
structure Fd (σ : State) (A : Nat → Spec.Sha3.State) (s : State) : Prop where
  keep : Keep [.rax, .r9] σ s
  fr : Frame [⟨σ.gpr .rdi, 2368⟩] σ.mem s.mem
  st : ∀ i < 8, ∀ j < 25, s.mem.readW (σ.gpr .rdi + BitVec.ofNat 64 (ofs i + 32 * j)) 64 = (A i)[j]!

theorem ofs_le {i : Nat} (hi : i < 8) : ofs i ≤ 824 := by unfold ofs; omega_arith

theorem Fl.fd {σ s : State} {N : Nat} {v : BitVec 64} (hN : N + 8 ≤ 256) (f : Fl σ N v (fun _ _ => True) s) :
    Fd σ (fun i => P0 (bytesAt σ.mem (σ.gpr .rsi) 32) (BitVec.ofNat 8 (N + i))) s := by
  refine ⟨f.keep, f.fr, fun i hi j hj => ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have e := f.done j (by omega_arith) (i / 2) (by omega_arith) trivial
      rw [G, ite_eq_left hj, show 2 * (i / 2) = i by omega_arith, la] at e
      rw [ofs, h, show 800 * 0 + 8 * (i / 2) + 32 * j = 32 * j + 8 * (i / 2) by omega_arith]
      exact e.trans (P0_lane (by omega_arith) hj).symm
    · have e := f.done (25 + j) (by omega_arith) (i / 2) (by omega_arith) trivial
      rw [G, ite_eq_right (by omega_arith), Nat.add_sub_cancel_left, show 2 * (i / 2) + 1 = i by omega_arith, la] at e
      rw [ofs, h, show 800 * 1 + 8 * (i / 2) + 32 * j = 32 * (25 + j) + 8 * (i / 2) by omega_arith]
      exact e.trans (P0_lane (by omega_arith) hj).symm

/-- What the permutation needs. -/
theorem pre4_of {s : State} {w : Addr} (mW : (⟨w, 2368⟩ : Region) ∈ s.wr) : Pre4 s w (w + BitVec.ofNat 64 800) :=
  ⟨fun i _ => ⟨_, mW, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩,
    fun i _ => ⟨_, mW, by rw [Offset.add_add]; exact Offset.contains_base _ (by omega_arith) (by omega_arith)⟩,
    Offset.base_disjoint _ (by decide) (by decide)⟩

/-- While outputs, of the states `S 0`, …, `S (m - 1)` that start at `p 0`, …, are copied: the first `w` words are written. -/
structure Oc (σ : State) (p : Nat → Nat) (m : Nat) (S : Nat → Spec.Sha3.State) (n i w : Nat) (s : State) : Prop where
  keep : Keep [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10] σ s
  rdi : s.gpr .rdi = σ.gpr .rdi + BitVec.ofNat 64 (p i)
  r8 : s.gpr .r8 = σ.gpr .r8 + BitVec.ofNat 64 (128 * i)
  fr : Frame [⟨σ.gpr .rdi, 2368⟩, ⟨σ.gpr .r8, 128 * n⟩] σ.mem s.mem
  st : ∀ i < m, ∀ j < 25, s.mem.readW (σ.gpr .rdi + BitVec.ofNat 64 (p i + 32 * j)) 64 = (S i)[j]!
  done : ∀ k < w, s.mem.readW (σ.gpr .r8 + BitVec.ofNat 64 (8 * k)) 64 = (S (k / 16))[k % 16]!

/-- `Oc` of the eight states, with the next one in `rsi`. -/
structure Ou (σ : State) (S : Nat → Spec.Sha3.State) (n i w : Nat) (s : State) : Prop extends Oc σ ofs 8 S n i w s where
  rsi : s.gpr .rsi = σ.gpr .rdi + BitVec.ofNat 64 (ofs (i + 1))
  rcx : s.gpr .rcx = σ.gpr .rdi + BitVec.ofNat 64 2368

section
variable {σ : State} {n : Nat} {S : Nat → Spec.Sha3.State} {s : State} (hp : Env σ n)
include hp

omit hp in
/-- Output `i`, once written. -/
theorem Oc.out {p : Nat → Nat} {m i₀ : Nat} (h : Oc σ p m S n i₀ (16 * n) s) {i : Nat} (hi : i < n) {b : Byte}
    (e : S i = keccakF (P0 (bytesAt σ.mem (σ.gpr .rsi) 32) b)) :
    bytesAt s.mem (σ.gpr .r8 + BitVec.ofNat 64 (128 * i)) 128 = prf 2 (bytesAt σ.mem (σ.gpr .rsi) 32) b := by
  refine bytes_prf (VG.Proof.MlKem.bytesAt_length _ _ _) fun j hj => ?_
  have e' := h.done (16 * i + j / 8) (by omega_arith)
  rw [show (16 * i + j / 8) / 16 = i by omega_arith, show (16 * i + j / 8) % 16 = j / 8 by omega_arith, e] at e'
  rw [VG.Proof.Sha3.byteOf_eq' _ (by omega_arith), ← VG.Proof.Sha3.getElem!_eq _ (by omega_arith)]
  refine Eq.trans ?_ (congrArg (BitVec.extractLsb' (8 * (j % 8)) 8) e')
  rw [byte_readW _ _ (by omega_arith), Offset.add_add, Offset.add_add, show 8 * (16 * i + j / 8) + j % 8 = 128 * i + j by omega_arith]

theorem perm_ok {A : Nat → Spec.Sha3.State} (f : Fd σ A s) :
    WP isa (.seq (.block args) Impl.Sha3.X86_64.X4R.permute8R) s
      fun s => Ou σ (fun i => keccakF (A i)) n 0 0 s ∧ s.gpr .r10 = BitVec.ofNat 64 n := by
  refine WP.seq (WP.mono (args_ok f.keep) fun s₂ ⟨⟨m₂, e10, esi, ecx⟩, k₂⟩ => ?_)
  let B (k : Nat) : Spec.Sha3.State := A (if k < 4 then 2 * k else 2 * (k - 4) + 1)
  have mW : (⟨σ.gpr .rdi, 2368⟩ : Region) ∈ s₂.wr := by rw [k₂.2.2, f.keep.2.2]; exact hp.wW
  have hpre := pre4_of mW
  refine WP.mono (VG.Proof.Sha3.X86_64.X4R.permute8R_ok hpre (A := B) (by rw [k₂.gpr (by decide), f.keep.gpr (by decide)]) esi
    (fun i hi k hk => ?_) fun i hi k hk => ?_) fun s₃ ⟨la₃, lb₃, f₃, rd₃, wr₃, g₃⟩ => ?_
  · have e := f.st (2 * k) (by omega_arith) i hi
    rw [ofs, show 800 * (2 * k % 2) + 8 * (2 * k / 2) + 32 * i = 32 * i + 8 * k by omega_arith] at e
    rw [m₂, la, e]
    simp only [B, ite_eq_left hk]
  · have e := f.st (2 * k + 1) (by omega_arith) i hi
    rw [ofs, show 800 * ((2 * k + 1) % 2) + 8 * ((2 * k + 1) / 2) + 32 * i = 800 + (32 * i + 8 * k) by omega_arith] at e
    rw [la, Offset.add_add, m₂, e]
    simp only [B, ite_eq_right (show ¬ k + 4 < 4 by omega_arith), Nat.add_sub_cancel]
  · have g (r : Reg) (hr : r ∉ [Reg.rax, .rdx]) : s₃.gpr r = s₂.gpr r := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact g₃ r hr.1 hr.2
    refine ⟨⟨⟨((f.keep.trans k₂).trans ⟨g, rd₃, wr₃⟩).mono (by decide), ?_, ?_, ?_, fun i hi j hj => ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩, ?_, ?_⟩, ?_⟩
    · rw [g _ (by decide), k₂.gpr (by decide), f.keep.gpr (by decide)]; exact (BitVec.add_zero _).symm
    · rw [g _ (by decide), k₂.gpr (by decide), f.keep.gpr (by decide)]; exact (BitVec.add_zero _).symm
    · refine (f.fr.sub fun r hr => ?_).trans ((m₂ ▸ f₃).sub fun r hr => ?_)
      · exact ⟨_, List.mem_cons_self .., by rw [List.mem_singleton.mp hr]; exact fun _ h => h⟩
      · refine ⟨_, List.mem_cons_self .., ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        exacts [Region.sub_prefix (by decide), Offset.sub_base _ (by decide)]
    · rcases Nat.mod_two_eq_zero_or_one i with h | h
      · have e := la₃ j hj (i / 2) (by omega_arith)
        rw [la] at e
        rw [ofs, h, show 800 * 0 + 8 * (i / 2) + 32 * j = 32 * j + 8 * (i / 2) by omega_arith, e]
        simp only [B, ite_eq_left (show i / 2 < 4 by omega_arith), show 2 * (i / 2) = i by omega_arith]
      · have e := lb₃ j hj (i / 2) (by omega_arith)
        rw [la, Offset.add_add] at e
        rw [ofs, h, show 800 * 1 + 8 * (i / 2) + 32 * j = 800 + (32 * j + 8 * (i / 2)) by omega_arith, e]
        simp only [B, ite_eq_right (show ¬ i / 2 + 4 < 4 by omega_arith), Nat.add_sub_cancel, show 2 * (i / 2) + 1 = i by omega_arith]
    · rw [g _ (by decide), esi]; rfl
    · rw [g _ (by decide), ecx]
    · rw [g _ (by decide), e10, hp.rdx]

/-- A word of output `i`. -/
theorem word_ok {p : Nat → Nat} {m : Nat} (hm : m ≤ 8) (hp' : ∀ i < m, p i ≤ 824) {i k : Nat} (hi : i < n) (hn : n ≤ m) (hk : k < 16) (h : Oc σ p m S n i (16 * i + k) s) :
    WP isa (.block [.mov .rax (.mem (at_ .rdi (32 * k))), .store (at_ .r8 (8 * k)) .rax]) s (Oc σ p m S n i (16 * i + (k + 1))) := by
  have hd := hp.dO
  have mW : (⟨σ.gpr .rdi, 2368⟩ : Region) ∈ s.wr := by rw [h.keep.2.2]; exact hp.wW
  have mO : (⟨σ.gpr .r8, 128 * n⟩ : Region) ∈ s.wr := by rw [h.keep.2.2]; exact hp.wO
  have ho := hp' i (Nat.lt_of_lt_of_le hi hn)
  refine wp_movm (a := σ.gpr .rdi + BitVec.ofNat 64 (p i + 32 * k)) (by rw [ea_at, h.rdi, Offset.add_add])
    ⟨_, List.mem_append_right _ mW, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩ fun s₁ u₁ =>
    wp_store (a := σ.gpr .r8 + BitVec.ofNat 64 (8 * (16 * i + k))) (by
      rw [ea_at, u₁.other _ (by decide), h.r8, Offset.add_add, show 128 * i + 8 * k = 8 * (16 * i + k) by omega_arith])
      (by rw [u₁.wr]; exact ⟨_, mO, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩) fun s₂ g₂ m₂ r₂ w₂ => wp_nil ?_
  have g (r : Reg) (hr : r ≠ .rax) : s₂.gpr r = s.gpr r := by rw [g₂, u₁.other r hr]
  have hm : s₂.mem = s.mem.writeW (σ.gpr .r8 + BitVec.ofNat 64 (8 * (16 * i + k))) (S i)[k]! := by
    rw [m₂, u₁.mem, u₁.gpr, h.st i (by omega_arith) k (by omega_arith)]
  refine ⟨(h.keep.trans (rs' := [.rax]) ⟨fun r hr => g r fun e => hr (e ▸ List.mem_singleton_self _), r₂.trans u₁.rd, w₂.trans u₁.wr⟩).mono (by decide),
    (g _ (by decide)).trans h.rdi, (g _ (by decide)).trans h.r8, ?_, fun i' hi' j hj => ?_, fun w hw => ?_⟩
  · rw [hm]
    exact h.fr.writeW (List.mem_cons_of_mem _ (List.mem_singleton_self _)) _ (Offset.contains_base _ (by omega_arith) (by omega_arith))
  · have := hp' i' hi'
    rw [hm, Mem.readW_writeW_sep (((hd.sub_left (Offset.sub_base (σ.gpr .rdi) (d := p i' + 32 * j) (n := 8) (k := 2368) (by omega_arith))).sub_right
      (Offset.sub_base (σ.gpr .r8) (d := 8 * (16 * i + k)) (n := 8) (k := 128 * n) (by omega_arith))).sep (Region.contains_self _ _)
      (Region.contains_self _ _)) (by decide)]
    exact h.st i' hi' j hj
  · rw [hm]
    by_cases e : w = 16 * i + k
    · subst e
      rw [show (16 * i + k) / 16 = i by omega_arith, show (16 * i + k) % 16 = k by omega_arith]
      exact Mem.readW_writeW_self64 ..
    · exact (readW_writeW_off s.mem (σ.gpr .r8) (S i)[k]! (d := 8 * w) (e := 8 * (16 * i + k)) (n := 8)
        (by omega_arith) (by omega_arith) (by omega_arith)).trans (h.done w (by omega_arith))

/-- Output `i`. -/
theorem out_ok {p : Nat → Nat} {m : Nat} (hm : m ≤ 8) (hp' : ∀ i < m, p i ≤ 824) {i : Nat} (hi : i < n) (hn : n ≤ m) (h : Oc σ p m S n i (16 * i) s) :
    WP isa (.block out) s fun s' => Oc σ p m S n i (16 * i + 16) s' ∧ Keep [.rax] s s' :=
  WP.keep (rs := [.rax]) (wp_range_flatMap (M := isa) (fun k s => Oc σ p m S n i (16 * i + k) s)
    (fun k s hk h => word_ok hp hm hp' hi hn hk h) 16 (Nat.le_refl _) s h) (by decide)

omit hp in
/-- On to the next output. -/
theorem Oc.next {p : Nat → Nat} {m i : Nat} {s' : State} (h : Oc σ p m S n i (16 * i + 16) s) (hm : s'.mem = s.mem)
    (k : Keep [.rax, .rdi, .rsi, .r8, .r10] s s') (h7 : s'.gpr .rdi = σ.gpr .rdi + BitVec.ofNat 64 (p (i + 1)))
    (h8 : s'.gpr .r8 = s.gpr .r8 + 128) : Oc σ p m S n (i + 1) (16 * (i + 1)) s' :=
  ⟨(h.keep.trans k).mono (by decide), h7, by rw [h8, h.r8]; exact Offset.add_add _ (128 * i) 128, hm ▸ h.fr, hm ▸ h.st,
    by rw [hm, show 16 * (i + 1) = 16 * i + 16 by omega_arith]; exact h.done⟩

theorem loop_ok (hn0 : 0 < n) (hn : n ≤ 8) (h : Ou σ S n 0 0 s) (hc : s.gpr .r10 = BitVec.ofNat 64 n) :
    WP isa (.loop (.block (out ++ next)) .ne) s fun s => ∃ i, Ou σ S n i (16 * n) s := by
  refine wp_countdown (cnt := .r10) (by omega_arith) hn0 (fun i s => Ou σ S n i (16 * i) s) (fun i hi s h _ => ?_) (fun s h => ⟨_, h⟩) h hc
  rw [WP.block_append_iff]
  refine WP.mono (out_ok hp (Nat.le_refl 8) (fun _ => ofs_le) hi hn h.toOc) fun s₁ ⟨h₁, k₁⟩ => ?_
  refine WP.mono (WP.keep (rs := [.rax, .rdi, .rsi, .r8, .r10]) (Q := fun s' : State => s'.mem = s₁.mem ∧ s'.gpr .rdi = s₁.gpr .rsi ∧
      s'.gpr .rsi = s₁.gpr .rdi + 8 ∧ s'.gpr .r8 = s₁.gpr .r8 + 128 ∧ s'.gpr .r10 = s₁.gpr .r10 - 1 ∧ s'.zf = some (s₁.gpr .r10 - 1 == 0))
    (by unfold next; xrun; rfl) (by decide)) fun s₂ ⟨⟨m, e1, e2, e3, e4, z⟩, k₂⟩ => ?_
  have e10 : s₁.gpr .r10 = s.gpr .r10 := k₁.gpr (by decide)
  refine ⟨⟨h₁.next m k₂ (e1.trans ((k₁.gpr (by decide)).trans h.rsi)) e3, ?_, (k₂.gpr (by decide)).trans ((k₁.gpr (by decide)).trans h.rcx)⟩,
    by rw [e4, e10], by rw [z, e10]⟩
  rw [e2, h₁.rdi]
  refine (Offset.add_add _ (ofs i) 8).trans (congrArg (fun k => σ.gpr .rdi + BitVec.ofNat 64 k) ?_)
  unfold ofs; omega_arith

end

/-! ## The states in registers -/

section
variable {is : List Instr} {s : State} {Q : State → Prop}

theorem wp_vmovqZ {d : XReg} (k : ∀ s', YUpd true s s' (.lo d) (fun i => if i = 0 then s.gpr .rax else 0) → WP isa (.block is) s' Q) :
    WP isa (.block (.vop (.vmovq d .rax) :: is)) s Q := by
  have e : s.setV .l128 d ((0 : BitVec 64) ++ s.gpr .rax) 0 = s.setVz (.lo d) ((0 : BitVec 64) ++ s.gpr .rax) 0 0 0 := by
    simp only [State.setV, State.setVz, State.setZ, show (0 : BitVec 128) ++ (0 : BitVec 128) = (0 : BitVec 256) by decide]
  refine VG.Proof.Sha3.X86_64.WP.cons (s' := s.setV .l128 d ((0 : BitVec 64) ++ s.gpr .rax) 0) rfl (k _ ?_)
  rw [e]
  refine YUpd.setVz s (.lo d) (fun i => if i = 0 then (0 : BitVec 64) ++ s.gpr .rax else 0) fun i hi => ?_
  by_cases h0 : i / 2 = 0
  · rw [ifp h0]
    rcases (by omega_using [h0] : i = 0 ∨ i = 1) with rfl | rfl
    · exact VG.Proof.Sha3.X86_64.X4.qword_app0 _ _
    · exact VG.Proof.Sha3.X86_64.X4.qword_app1 _ _
  · rw [ifn h0, ifn (show ¬ i = 0 by omega_using [h0])]
    simp [qword]

theorem wp_bcZ {d a : XReg} (k : ∀ s', YUpd true s s' (.lo d) (fun _ => qz s (.lo a) 0) → WP isa (.block is) s' Q) :
    WP isa (.block (.zop (.vpbroadcastq d a) :: is)) s Q :=
  VG.Proof.Sha3.X86_64.WP.cons rfl (k _ (YUpd.setVz s (.lo d) (fun _ => qword (s.xmm a) 0 ++ qword (s.xmm a) 0) fun i _ => VG.Proof.Sha3.X86_64.X4.qword_same _ _ (Nat.mod_lt _ (by decide))))

theorem wp_addZ {d a b : VReg} (k : ∀ s', YUpd true s s' d (fun i => qz s a i + qz s b i) → WP isa (.block is) s' Q) :
    WP isa (.block (.e5op (.bin .vpaddq d a b) :: is)) s Q := by
  refine VG.Proof.Sha3.X86_64.WP.cons rfl (k _ (YUpd.setVz s d (fun i => XBinOp.eval .paddq (s.vz a i) (s.vz b i)) fun i _ => ?_))
  have e : ∀ x y : BitVec 128, ∀ c < 2, qword (XBinOp.eval .paddq x y) c = qword x c + qword y c := fun x y c hc => by
    rcases (by omega_using [hc] : c = 0 ∨ c = 1) with rfl | rfl
    · simp only [reduceXBinOpEval, VG.Proof.Sha3.X86_64.X4.qword_app0]
    · simp only [reduceXBinOpEval, VG.Proof.Sha3.X86_64.X4.qword_app1]
  exact e _ _ _ (Nat.mod_lt _ (by decide))

theorem wp_ldZ {d : XReg} {m : MemOp} {a : Addr} (ha : s.ea m = a) (hin : InRegions (s.rd ++ s.wr) a 64)
    (k : ∀ s', YUpd true s s' (.lo d) (fun i => s.mem.readW (a + BitVec.ofNat 64 (8 * i)) 64) → WP isa (.block is) s' Q) :
    WP isa (.block (.e5Load (.lo d) m :: is)) s Q := by
  refine VG.Proof.Sha3.X86_64.WP.cons (s' := s.setVz (.lo d) ((s.mem.readW a 512).extractLsb' (128 * 0) 128) ((s.mem.readW a 512).extractLsb' (128 * 1) 128)
    ((s.mem.readW a 512).extractLsb' (128 * 2) 128) ((s.mem.readW a 512).extractLsb' (128 * 3) 128))
    (by simp only [reduceExec, ha, State.load512, hin, ite_true, Option.map_some]) (k _ (YUpd.setVz s (.lo d) (fun i => (s.mem.readW a 512).extractLsb' (128 * i) 128) fun i hi => ?_))
  rw [← readW_extract s.mem a (k := 8 * i) (n := 8) (w := 512) (by omega_using [hi])]
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  simp only [qword, BitVec.getLsbD_extractLsb', hj, show 64 * (i % 2) + j < 128 by omega_using [hj], decide_true, Bool.true_and]
  exact congrArg _ (by omega_using [])

end

/-- What lane `r` of state `k` has before the rounds. -/
def VR (σ : State) (N k r : Nat) : BitVec 64 := PV σ.mem (σ.gpr .rsi) (BitVec.ofNat 64 (0x1f00 + (N + k))) r

/-- While the registers are filled: the lanes `D` are, and `zmm15` is 0. -/
structure Rf (σ : State) (N : Nat) (D : Nat → Prop) (s : State) : Prop where
  keep : Keep [.rax] σ s
  mem : s.mem = σ.mem
  z : ∀ k < 8, qz s (.lo .xmm15) k = 0
  done : ∀ r < 25, D r → ∀ k < 8, qz s (lreg r) k = VR σ N k r

section
variable {σ : State} {N n : Nat} {D D' : Nat → Prop} {s s' : State} {is : List Instr} {Q : State → Prop}

theorem Rf.mono (h : Rf σ N D s) (hD : ∀ r < 25, D' r → D r) : Rf σ N D' s := ⟨h.keep, h.mem, h.z, fun r hr d => h.done r hr (hD r hr d)⟩

theorem Rf.tmp (h : Rf σ N D s) {t : XReg} (ht : t ∈ [XReg.xmm10, .xmm11, .xmm12, .xmm13]) {v : Nat → BitVec 64} (u : YUpd true s s' (.lo t) v) : Rf σ N D s' :=
  ⟨(h.keep.trans (keep_upd u)).mono (by simp), u.mem.trans h.mem,
    fun k hk => (u.other _ (by rintro e; cases e; revert ht; decide) k hk).trans (h.z k hk),
    fun r hr d k hk => (u.other _ (lreg_tmp r hr t ((by decide : ∀ t ∈ [XReg.xmm10, .xmm11, .xmm12, .xmm13], t ∈ [XReg.xmm10, .xmm11, .xmm12, .xmm13, .xmm14, .xmm15]) t ht)) k hk).trans (h.done r hr d k hk)⟩

theorem Rf.lane (h : Rf σ N D s) {i : Nat} (hi : i < 25) {v : Nat → BitVec 64} (u : YUpd true s s' (lreg i) v) (hv : ∀ k < 8, v k = VR σ N k i) :
    Rf σ N (fun r => r = i ∨ D r) s' :=
  ⟨(h.keep.trans (keep_upd u)).mono (by simp), u.mem.trans h.mem, fun k hk => (u.other _ (Ne.symm (lreg_tmp i hi _ (by decide))) k hk).trans (h.z k hk),
    fun r hr d k hk => by
      by_cases e : r = i
      · subst e; exact (u.val k hk).trans (hv k hk)
      · exact (u.other _ (VG.Proof.Sha3.X86_64.X4R.lreg_ne hr hi e) k hk).trans (h.done r hr (d.resolve_left e) k hk)⟩

theorem Rf.rax (h : Rf σ N D s) (hm : s'.mem = s.mem) (k : Keep [.rax] s s') (hz : ∀ r k, qz s' r k = qz s r k) : Rf σ N D s' :=
  ⟨(h.keep.trans k).mono (by simp), hm.trans h.mem, fun k hk => (hz _ _).trans (h.z k hk), fun r hr d k hk => (hz _ _).trans (h.done r hr d k hk)⟩

/-- `rax` set by one instruction, which leaves the vector registers. -/
theorem wp_raxR {i : Instr} {v : BitVec 64} (hx : exec i s = some (s.setReg .rax v)) (h : Rf σ N D s)
    (k : ∀ s', Rf σ N D s' → s'.gpr .rax = v → (∀ r k, qz s' r k = qz s r k) → WP isa (.block is) s' Q) : WP isa (.block (i :: is)) s Q := by
  have u := VG.Proof.Sha3.X86_64.Upd.setReg s .rax v
  have z : ∀ r k, qz (s.setReg .rax v) r k = qz s r k := fun r _ => by cases r <;> rfl
  exact VG.Proof.Sha3.X86_64.WP.cons hx (k _ (h.rax u.mem ⟨fun r hr => u.other r (by rintro rfl; exact hr (by decide)), u.rd, u.wr⟩ z) u.gpr z)

theorem bcastR_ok {v : BitVec 64} (h : Rf σ N D s) (hv : s.gpr .rax = v) (k : ∀ s', Rf σ N D s' → (∀ k < 8, qz s' (.lo .xmm10) k = v) →
    (∀ r, r ≠ .lo .xmm10 → ∀ k < 8, qz s' r k = qz s r k) → WP isa (.block is) s' Q) : WP isa (.block (bcastR .xmm10 ++ is)) s Q :=
  wp_vmovqZ fun s₁ u₁ => wp_bcZ fun s₂ u₂ => k s₂ ((h.tmp (by decide) u₁).tmp (by decide) u₂)
    (fun k hk => by rw [u₂.val k hk, u₁.val 0 (by decide), ifp rfl, hv]) fun r hr k hk => (u₂.other r hr k hk).trans (u₁.other r hr k hk)

theorem zeroR_ok (k : Keep [.rax] σ s) (hm : s.mem = σ.mem) : WP isa (.block zeroR) s (Rf σ N fun r => ∃ i < 19, r = zlane i) := by
  refine VG.Proof.Sha3.X86_64.X4R.wp_exor (w := true) fun s₁ u₁ => ?_
  refine WP.mono (wp_range_flatMap (M := isa) (fun i s => Rf σ N (fun r => ∃ i' < i, r = zlane i') s) (fun i s hi f => ?_) 19 (Nat.le_refl _) s₁
    ⟨(k.trans (keep_upd u₁)).mono (by simp), u₁.mem.trans hm, fun k hk => (u₁.val k hk).trans BitVec.xor_self, fun _ _ ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩) fun s h => h
  have z := zlane_lt hi
  refine VG.Proof.Sha3.X86_64.X4R.wp_ecopy (w := true) fun s₂ u₂ => wp_nil ((f.lane z.2.1 u₂ fun k hk => ?_).mono fun r _ ⟨i', hi', e⟩ => ?_)
  · rw [f.z k hk, VR, PV, ifn (by omega_using [z]), ifn (by omega_using [z]), ifn z.2.2]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | rfl
    exacts [.inr ⟨i', h, e⟩, .inl e]

theorem sigR_ok (hr : (⟨σ.gpr .rsi, 32⟩ : Region) ∈ σ.rd) (h : Rf σ N D s) :
    WP isa (.block ((List.range 4).flatMap sigR)) s (Rf σ N fun r => r < 4 ∨ D r) := by
  refine WP.mono (wp_range_flatMap (M := isa) (fun i s => Rf σ N (fun r => r < i ∨ D r) s) (fun i s hi f => ?_) 4 (Nat.le_refl _) s
    (h.mono fun r _ d => d.resolve_left (Nat.not_lt_zero _))) fun s h => h
  refine wp_ldK (a := σ.gpr .rsi + BitVec.ofNat 64 (8 * i)) (by rw [ea_at, f.keep.gpr (by decide)])
    ⟨_, List.mem_append_left _ (by rw [f.keep.2.1]; exact hr), Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩ fun s₁ u₁ =>
    wp_bcZ fun s₂ u₂ => VG.Proof.Sha3.X86_64.X4R.wp_ecopy (w := true) fun s₃ u₃ => wp_nil (((((f.tmp (by decide) u₁).tmp (by decide) u₂).lane (by omega_using [hi]) u₃ fun k hk => ?_)).mono fun r _ d => ?_)
  · rw [u₂.val k hk, u₁.val 0 (by decide), ifp rfl, f.mem, VR, PV, ifp hi]
  · rcases d with d | d
    · exact (Nat.lt_succ_iff_lt_or_eq.mp d).elim (fun d => .inr (.inl d)) .inl
    · exact .inr (.inr d)

/-- `0, 1, …, 7` from its bits. -/
theorem idx_bits : ∀ k < 8, (if k % 2 = 0 then (0 : BitVec 64) else 1) +
    (((if 4 * (k / 2 % 2) + 2 * 0 + k % 2 < 4 then (0 : BitVec 64) else 1) + ((if k < 4 then (0 : BitVec 64) else 1) + (if k < 4 then (0 : BitVec 64) else 1))) +
      ((if 4 * (k / 2 % 2) + 2 * 0 + k % 2 < 4 then (0 : BitVec 64) else 1) + ((if k < 4 then (0 : BitVec 64) else 1) + (if k < 4 then (0 : BitVec 64) else 1)))) =
    BitVec.ofNat 64 k := by decide

theorem idxR_ok (h : Rf σ N D s) (h9 : σ.gpr .r9 = BitVec.ofNat 64 (0x1f00 + N)) : WP isa (.block idxR) s (Rf σ N fun r => r = 4 ∨ D r) := by
  refine wp_raxR (v := 1) rfl h fun s₁ h₁ e₁ _ => bcastR_ok h₁ e₁ fun s₂ h₂ v₂ _ => ?_
  refine wp_unpK (odd := false) fun s₃ u₃ => wp_shufK (odd := false) fun s₄ u₄ => wp_shufK (odd := false) fun s₅ u₅ => ?_
  have h₃ := h₂.tmp (by decide) u₃
  have h₄ := h₃.tmp (by decide) u₄
  have h₅ := h₄.tmp (by decide) u₅
  have x11 : ∀ k < 8, qz s₅ (.lo .xmm11) k = if k % 2 = 0 then 0 else 1 := fun k hk => by
    rw [u₅.other _ (by decide) k hk, u₄.other _ (by decide) k hk, u₃.val k hk]
    split
    · exact h₂.z _ (by simp only [Bool.toNat_false]; omega_using [hk])
    · exact v₂ _ (by simp only [Bool.toNat_false]; omega_using [hk])
  have x13' : ∀ k < 8, qz s₄ (.lo .xmm13) k = if k < 4 then 0 else 1 := fun k hk => by
    have hq : 4 * (k / 2 % 2) + 2 * false.toNat + k % 2 < 8 := by simp only [Bool.toNat_false]; omega_using []
    rw [u₄.val k hk]
    split
    · exact h₃.z _ hq
    · exact (u₃.other _ (by decide) _ hq).trans (v₂ _ hq)
  have x13 : ∀ k < 8, qz s₅ (.lo .xmm13) k = if k < 4 then 0 else 1 := fun k hk => (u₅.other _ (by decide) k hk).trans (x13' k hk)
  have x12 : ∀ k < 8, qz s₅ (.lo .xmm12) k = if 4 * (k / 2 % 2) + 2 * 0 + k % 2 < 4 then 0 else 1 := fun k hk => by
    rw [u₅.val k hk, ite_self, x13' _ (by simp only [Bool.toNat_false]; omega_using [])]; rfl
  refine wp_addZ fun s₆ u₆ => wp_addZ fun s₇ u₇ => wp_addZ fun s₈ u₈ => wp_addZ fun s₉ u₉ => ?_
  have h₉ := (((h₅.tmp (by decide) u₆).tmp (by decide) u₇).tmp (by decide) u₈).tmp (by decide) u₉
  have y11 : ∀ k < 8, qz s₉ (.lo .xmm11) k = BitVec.ofNat 64 k := fun k hk => by
    rw [u₉.val k hk, u₈.other _ (by decide) k hk, u₇.other _ (by decide) k hk, u₆.other _ (by decide) k hk, x11 k hk, u₈.val k hk,
      u₇.val k hk, u₆.other (.lo .xmm12) (by decide) k hk, x12 k hk, u₆.val k hk, x13 k hk]
    exact idx_bits k hk
  refine wp_raxR (v := BitVec.ofNat 64 (0x1f00 + N)) (by rw [← h9, ← h₉.keep.gpr (r := .r9) (by decide)]; rfl) h₉ fun sa ha ea za =>
    bcastR_ok ha ea fun sb hb vb ob => wp_addZ fun sc uc => wp_nil (hb.lane (by decide) uc fun k hk => ?_)
  rw [vb k hk, ob _ (by decide) k hk, za, y11 k hk, VR, PV, ifn (by decide), ifp rfl, ← BitVec.ofNat_add, Nat.add_assoc]

theorem all_lanes : ∀ r < 25, r = 4 ∨ r = 16 ∨ r < 4 ∨ ∃ i < 19, r = zlane i := by decide

theorem fillR_ok (hr : (⟨σ.gpr .rsi, 32⟩ : Region) ∈ σ.rd) (h9 : σ.gpr .r9 = BitVec.ofNat 64 (0x1f00 + N)) :
    WP isa (.block fillR) σ (Rf σ N fun _ => True) := by
  unfold fillR
  rw [WP.block_append_iff]
  refine WP.mono (zeroR_ok (N := N) (Keep.refl _ _) rfl) fun s₁ h₁ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (sigR_ok hr h₁) fun s₂ h₂ => ?_
  refine wp_raxR (v := 0x8000000000000000#64) rfl h₂ fun s₃ h₃ e₃ _ => ?_
  rw [List.append_eq, List.append_assoc]
  refine bcastR_ok h₃ e₃ fun s₄ h₄ v₄ _ => VG.Proof.Sha3.X86_64.X4R.wp_ecopy (w := true) fun s₅ u₅ => ?_
  exact WP.mono (idxR_ok (h₄.lane (by decide) u₅ fun k hk => (v₄ k hk).trans rfl) h9) fun s₆ h₆ => h₆.mono fun r hr _ => all_lanes r hr

end

/-- The registers that `prf8I` changes. -/
abbrev volR : List Reg := [.rax, .rdx, .rdi, .r8, .r10, .r11]

/-- While the outputs are copied from the working space, which `m₀` has: `q` rows of 64 bytes are, and the pointers are at output `i`. -/
structure Cp (σ : State) (n : Nat) (m₀ : Mem) (i q : Nat) (s : State) : Prop where
  keep : Keep volR σ s
  rdi : s.gpr .rdi = σ.gpr .rdi + BitVec.ofNat 64 (128 * i)
  r11 : s.gpr .r11 = σ.gpr .r8 + BitVec.ofNat 64 (128 * i)
  fr : Frame [⟨σ.gpr .r8, 128 * n⟩] m₀ s.mem
  done : ∀ j < 8 * q, s.mem.readW (σ.gpr .r8 + BitVec.ofNat 64 (8 * j)) 64 = m₀.readW (σ.gpr .rdi + BitVec.ofNat 64 (8 * j)) 64

section
variable {σ : State} {n : Nat} {m₀ : Mem} (hp : Env σ n)
include hp

theorem cp_ok (hn : n ≤ 8) {i b : Nat} (hi : i < n) (hb : b < 2) {s : State} (h : Cp σ n m₀ i (2 * i + b) s) :
    WP isa (.block [.e5Load (.lo .xmm10) (at_ .rdi (64 * b)), .e5Store (at_ .r11 (64 * b)) (.lo .xmm10)]) s fun s' =>
      Cp σ n m₀ i (2 * i + (b + 1)) s' ∧ s'.gpr = s.gpr := by
  have mW : (⟨σ.gpr .rdi, 2368⟩ : Region) ∈ s.wr := by rw [h.keep.2.2]; exact hp.wW
  have mO : (⟨σ.gpr .r8, 128 * n⟩ : Region) ∈ s.wr := by rw [h.keep.2.2]; exact hp.wO
  have hc : (⟨σ.gpr .r8, 128 * n⟩ : Region).Contains (σ.gpr .r8 + BitVec.ofNat 64 (64 * (2 * i + b))) 64 :=
    Offset.contains_base _ (by omega_using [hi, hb]) (by omega_using [hi, hb, hn])
  refine wp_ldZ (a := σ.gpr .rdi + BitVec.ofNat 64 (64 * (2 * i + b))) (by rw [ea_at, h.rdi, Offset.add_add, show 128 * i + 64 * b = 64 * (2 * i + b) by omega_using []])
    ⟨_, List.mem_append_right _ mW, Offset.contains_base _ (by omega_using [hi, hb, hn]) (by omega_using [hi, hb, hn])⟩ fun s₁ u₁ => ?_
  refine wp_e5st (a := σ.gpr .r8 + BitVec.ofNat 64 (64 * (2 * i + b))) (by rw [ea_at, u₁.gpr, h.r11, Offset.add_add, show 128 * i + 64 * b = 64 * (2 * i + b) by omega_using []])
    (by rw [u₁.wr]; exact ⟨_, mO, hc⟩) fun s₂ g m r w _ => wp_nil ⟨⟨(h.keep.trans (rs' := []) ⟨fun _ _ => by rw [g, u₁.gpr], r.trans u₁.rd, w.trans u₁.wr⟩).mono (by simp),
      by rw [g, u₁.gpr, h.rdi], by rw [g, u₁.gpr, h.r11], ?_, fun j hj => ?_⟩, g.trans u₁.gpr⟩
  · rw [m, u₁.mem]
    exact h.fr.writeW (List.mem_singleton_self _) _ hc
  · rw [m, u₁.mem]
    by_cases e : j < 8 * (2 * i + b)
    · rw [Mem.readW_writeW_sep (Offset.sep _ (n := 8) (k := 64) (.inl (by omega_using [e])) (by omega_using [hj, hi, hb, hn]) (by omega_using [hi, hb, hn])) (by decide)]
      exact h.done j e
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
      have hc' : c < 8 := by omega_using [hj]
      rw [show 8 * (8 * (2 * i + b) + c) = 64 * (2 * i + b) + 8 * c by omega_using [], ← Offset.add_add, quad_wr _ _ _ hc']
      refine (u₁.val c hc').trans ?_
      rw [Offset.add_add, ← Offset.add_add (σ.gpr .rdi) (64 * (2 * i + b)) (8 * c)]
      rw [Offset.add_add]
      exact h.fr.readW (r := ⟨σ.gpr .rdi, 2368⟩) (Offset.contains_base _ (by omega_using [hi, hb, hn, hc']) (by omega_using [hi, hb, hn, hc']))
        (fun r hr => by rw [List.mem_singleton.mp hr]; exact hp.dO) (by decide)

theorem copyR_ok (hn0 : 0 < n) (hn : n ≤ 8) {s : State} (h : Cp σ n m₀ 0 0 s) (hc : s.gpr .r10 = BitVec.ofNat 64 n) :
    WP isa (.loop (.block copyR) .ne) s (Cp σ n m₀ n (2 * n)) := by
  refine wp_countdown (cnt := .r10) (by omega_using [hn]) hn0 (fun i s => Cp σ n m₀ i (2 * i) s) (fun i hi s h _ => ?_) (fun s h => h) h hc
  unfold copyR
  rw [WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (fun b s' => Cp σ n m₀ i (2 * i + b) s' ∧ s'.gpr = s.gpr)
    (fun b s' hb h' => WP.mono (cp_ok hp hn hi hb h'.1) fun _ h'' => ⟨h''.1, h''.2.trans h'.2⟩) 2 (Nat.le_refl _) s ⟨h, rfl⟩) fun s₁ ⟨h₁, g₁⟩ => ?_
  refine WP.mono (WP.keep (rs := [.rdi, .r10, .r11]) (Q := fun s' : State => s'.mem = s₁.mem ∧ s'.gpr .rdi = s₁.gpr .rdi + 128 ∧
      s'.gpr .r11 = s₁.gpr .r11 + 128 ∧ s'.gpr .r10 = s₁.gpr .r10 - 1 ∧ s'.zf = some (s₁.gpr .r10 - 1 == 0))
    (by xrun; exact ⟨rfl, rfl⟩) (by decide)) fun s₂ ⟨⟨m, e1, e2, e3, z⟩, k₂⟩ => ?_
  refine ⟨⟨(h₁.keep.trans k₂).mono (by decide), by rw [e1, h₁.rdi]; exact Offset.add_add _ (128 * i) 128, by rw [e2, h₁.r11]; exact Offset.add_add _ (128 * i) 128,
    by rw [m]; exact h₁.fr, by rw [m]; exact h₁.done⟩, by rw [e3, g₁], by rw [z, g₁]⟩

end

open VG.Proof.Sha3.X86_64.Shake34 in
/-- The rounds and the first 128 bytes of each state to the working space. -/
theorem rowsR_ok {s : State} {F : Nat → Nat → BitVec 64} {w : Addr} (h8 : s.gpr .r8 = w) (hw : (⟨w, 2368⟩ : Region) ∈ s.wr)
    (h : ∀ i < 25, ∀ k < 8, qz s (lreg i) k = F k i) : WP isa (.block rowsR) s (XI w 128 16 F s fun _ _ => True) := by
  have hO : OutOk w 128 16 s := ⟨h8, fun a ha => ⟨_, hw, Offset.contains_base _ (by omega_using [ha]) (by omega_using [ha])⟩, by decide, by decide⟩
  unfold rowsR
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [WP.block_append_iff]
  refine WP.mono (rowsK_ok (G := fun _ _ => False) hO ⟨Keep.refl _ _, h, Frame.refl _ _, fun _ _ _ _ h => h.elim⟩ (by decide) (by decide)) fun s₁ h₁ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (rowsK_ok hO h₁ (by decide) (by decide)) fun s₂ h₂ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (rowsK_ok hO h₂ (by decide) (by decide)) fun s₃ h₃ => ?_
  refine WP.mono (rowsK_ok hO h₃ (by decide) (by decide)) fun s₄ h₄ => ⟨h₄.keep, h₄.regs, h₄.fr, fun k hk i hi _ => h₄.row k hk i hi ?_⟩
  simp only [Bool.toNat_false, Bool.toNat_true]
  omega_using [hi]

theorem prf8I_ok {σ : State} {N n : Nat} (hp : (prf8K N n).pre σ) (hN : N + 8 ≤ 256) (hn0 : 0 < n) (hn : n ≤ 8) : ∃ t s', Exec isa prf8I σ t s' ∧ abiPreserved σ s' ∧ (prf8K N n).post σ s' := by
  obtain ⟨hrd, -, ⟨-, h9⟩, -, -, hR, hR'⟩ := id hp
  have E := Env.of hp
  have h : WP isa prf8I σ fun s' => gprPreserved σ s' ∧ (prf8K N n).post σ s' := by
    refine WP.seq ?_
    rw [WP.block_append_iff]
    refine WP.mono (fillR_ok E.rS h9) fun s₀ f => ?_
    refine WP.mono (VG.Proof.Sha3.X86_64.Shake34.wp_scal (by rfl) (by rfl) (WP.keep (rs := [.r8, .r10, .r11]) (Q := fun t : State => t.mem = s₀.mem ∧ t.gpr .r10 = s₀.gpr .rdx ∧
      t.gpr .r11 = s₀.gpr .r8 ∧ t.gpr .r8 = s₀.gpr .rdi) (by unfold argsR; xrun) (by decide))) fun s₁ ⟨⟨⟨m₁, e10, e11, e8⟩, k₁⟩, z₁⟩ => ?_
    have K₁ := f.keep.trans k₁
    refine WP.seq (WP.mono (VG.Proof.Sha3.X86_64.X4R.rounds_ok (w := true) (A := fun k => P0 (bytesAt σ.mem (σ.gpr .rsi) 32) (BitVec.ofNat 8 (N + k)))
      (VG.Proof.Sha3.X86_64.X4R.Same.refl s₁) fun i hi k hk => ?_) fun s₂ h₂ => ?_)
    · rw [z₁, f.done i hi trivial k hk, VR]
      exact (P0_lane (by have := (show k < 8 from hk); omega_using [hN, this]) hi).symm
    have k₂ : Keep [.rax, .rdx] s₁ s₂ := ⟨fun g hg => h₂.st.rest g (fun e => hg (by simp [e])) (fun e => hg (by simp [e])), h₂.st.rd, h₂.st.wr⟩
    have K₂ := K₁.trans k₂
    refine WP.seq (WP.mono (rowsR_ok (F := fun k i => (keccakF (P0 (bytesAt σ.mem (σ.gpr .rsi) 32) (BitVec.ofNat 8 (N + k))))[i]!) (w := σ.gpr .rdi)
      (by rw [k₂.gpr (by decide), e8, f.keep.gpr (by decide)]) (by rw [K₂.2.2]; exact E.wW) fun i hi k hk => (h₂.regs i hi k hk).trans rfl) fun s₃ h₃ => ?_)
    have K₃ := K₂.trans h₃.keep
    refine WP.seq (WP.mono (copyR_ok (m₀ := s₃.mem) E hn0 hn ⟨K₃.mono (by decide), by rw [K₃.gpr (by decide)]; exact (BitVec.add_zero _).symm,
      by rw [h₃.keep.gpr (by decide), k₂.gpr (by decide), e11, f.keep.gpr (by decide)]; exact (BitVec.add_zero _).symm, Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      (by rw [h₃.keep.gpr (by decide), k₂.gpr (by decide), e10, f.keep.gpr (by decide), E.rdx])) fun s₄ h₄ => ?_)
    have hf : Frame [⟨σ.gpr .rdi, 2368⟩, ⟨σ.gpr .r8, 128 * n⟩] σ.mem s₄.mem := by
      refine Frame.trans (?_ : Frame _ σ.mem s₃.mem) (h₄.fr.sub fun r hr => ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by rw [List.mem_singleton.mp hr]; exact fun _ h => h⟩)
      rw [← f.mem, ← m₁, ← h₂.st.mem]
      refine h₃.fr.sub fun r hr => ⟨_, List.mem_cons_self .., ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
      have hk := List.mem_range.mp hk
      exact Offset.sub_base _ (by omega_using [hk])
    refine WP.mono (vz_ok s₄) fun s₅ ⟨m, k⟩ => ⟨gprPreserved_of (h₄.keep.trans k) (by decide) (by rw [m]; exact hf) fun r hr => ?_, fun i hi => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [hR, hR']
    · rw [m]
      refine bytes_prf (VG.Proof.MlKem.bytesAt_length _ _ _) fun j hj => ?_
      have hj8 : j / 8 < 16 := by omega_using [hj]
      have e' := h₄.done (16 * i + j / 8) (by omega_using [hi, hj])
      rw [show 8 * (16 * i + j / 8) = 128 * i + 8 * (j / 8) by omega_using [], h₃.row i (Nat.lt_of_lt_of_le hi hn) _ hj8 trivial] at e'
      rw [VG.Proof.Sha3.byteOf_eq' _ (by omega_using [hj]), ← VG.Proof.Sha3.getElem!_eq _ (by omega_using [hj])]
      refine Eq.trans ?_ (congrArg (BitVec.extractLsb' (8 * (j % 8)) 8) e')
      rw [byte_readW _ _ (by omega_using []), Offset.add_add, Offset.add_add, show 128 * i + 8 * (j / 8) + j % 8 = 128 * i + j by omega_using []]
  obtain ⟨t, s', he, hq⟩ := h
  exact ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he hq.1, hq.2⟩

theorem prf8I_ct (N n : Nat) : ConstantTime isa (prf8K N n).pre (prf8K N n).pub prf8I :=
  VG.Taint.constantTime (A := X86_64.taint) (X86_64.Taint.ofRegs [.rdi, .rsi, .rdx, .r8, .r9]) (fun s₁ s₂ p₁ p₂ hq => X86_64.Taint.agree_ofRegs fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    exacts [hq.1, hq.2.1, p₁.2.2.1.1.trans p₂.2.2.1.1.symm, hq.2.2.1, p₁.2.2.1.2.trans p₂.2.2.1.2.symm]) (by taint_decide)

theorem inline_eq : prf8.inline = prf8I := rfl

theorem inlineOk : prf8.InlineOk = true := by decide +kernel

/-- `prf8`, whose call stores its return address below the stack pointer, apart from the buffers. -/
theorem prf8_ok {σ : State} {N n : Nat} (hp : (prf8K N n).clear.pre σ) (hN : N + 8 ≤ 256) (hn0 : 0 < n) (hn : n ≤ 8) :
    ∃ t s', Exec isa prf8 σ t s' ∧ abiPreserved σ s' ∧ (prf8K N n).post σ s' := by
  refine ok_of_inline inlineOk (fun s h => by rw [inline_eq]; exact prf8I_ok h hN hn0 hn) (fun s b hv u h hc hq i hi => ?_) σ hp
  have f : Frame [X86_64.hole (s.gpr .rsp)] b.mem (b.patch (X86_64.hole (s.gpr .rsp)) hv u).mem := fun x hx =>
    State.patch_mem (u := u) (hx _ (List.mem_singleton_self _))
  have d := hc ⟨s.gpr .r8, 128 * n⟩ (by rw [h.1, h.2.1]; simp)
  exact (bytesAt_frame f (by simpa using d.sub_left (Offset.sub_base _ (by omega_arith))) (by decide)).trans (hq i hi)

theorem prf8_ct {N n : Nat} (hN : N + 8 ≤ 256) (hn0 : 0 < n) (hn : n ≤ 8) :
    ConstantTime isa (prf8K N n).clear.pre (prf8K N n).pub prf8 :=
  ct_of_inline inlineOk (fun s h => by
    rw [inline_eq]
    obtain ⟨t, s', he, -⟩ := prf8I_ok h hN hn0 hn
    exact ⟨t, s', he⟩) (fun _ _ h => h.2.2.2) (by rw [inline_eq]; exact prf8I_ct N n)

theorem checks : prf8.allInstrs (hasBits (bMx + bSp + bNs)) = true := by decide +kernel

theorem sp : prf8.all (fun i => !isa.writesSp i) = true := Code.all_of_allInstrs (Code.sp_of_bits rfl checks)

theorem xd : prf8.x86_64Depth ≤ 8 := by decide +kernel

/-! ## The call -/

/-- What `prf8At` needs where it runs. -/
structure At (s : State) (n o wl : Nat) : Prop where
  cW : Covers [⟨pa s (sc (32 * wl)), 2368⟩] s.wr
  cO : Covers [⟨pa s (sc o), 128 * n⟩] s.wr
  cS : Covers [⟨pa s sigP, 32⟩] (s.rd ++ s.wr)
  dO : Region.Disjoint ⟨pa s (sc (32 * wl)), 2368⟩ ⟨pa s (sc o), 128 * n⟩
  dS : Region.Disjoint ⟨pa s (sc (32 * wl)), 2368⟩ ⟨pa s sigP, 32⟩
  kW : (below (s.gpr .rsp) 32).Disjoint ⟨pa s (sc (32 * wl)), 2368⟩
  kO : (below (s.gpr .rsp) 32).Disjoint ⟨pa s (sc o), 128 * n⟩
  kS : (below (s.gpr .rsp) 32).Disjoint ⟨pa s sigP, 32⟩
  hw : 32 * wl < 2 ^ 31
  ho : o < 2 ^ 31

theorem At.covers {s : State} {n o wl : Nat} (h : At s n o wl) :
    Covers ([⟨pa s sigP, 32⟩] ++ [⟨pa s (sc (32 * wl)), 2368⟩, ⟨pa s (sc o), 128 * n⟩]) (s.rd ++ s.wr) :=
  covers_append h.cS fun a k hk => (covers_cons h.cW (covers_cons h.cO covers_nil) a k hk).imp fun _ h => ⟨List.mem_append_right _ h.1, h.2⟩

theorem glue_ok {N n o wl : Nat} (hw : 32 * wl < 2 ^ 31) (ho : o < 2 ^ 31) (hN : 0x1f00 + N < 2 ^ 32) (hn : n < 2 ^ 32) (s : State) :
    WP isa (.block (lea .rdi (sc (32 * wl)) ++ lea .rsi sigP ++ lea .r8 (sc o) ++
      ([.mov32 .rdx (.imm (BitVec.ofNat 32 n)), .mov32 .r9 (.imm (BitVec.ofNat 32 (0x1f00 + N)))] : List Instr))) s fun s1 =>
      ((s1.gpr .rdi = pa s (sc (32 * wl)) ∧ s1.gpr .rsi = pa s sigP ∧ s1.gpr .r8 = pa s (sc o) ∧
        s1.gpr .rdx = BitVec.ofNat 64 n ∧ s1.gpr .r9 = BitVec.ofNat 64 (0x1f00 + N)) ∧ s1.mem = s.mem) ∧ Keep argRegs s s1 := by
  refine WP.keep _ ?_ (by rfl)
  unfold lea
  xrun [sx_ofNat ho, sx_ofNat hw, sw_ofNat hN, sw_ofNat hn, List.cons_append, List.nil_append]
  rfl

theorem At.pre {s s1 : State} {N n o wl : Nat} (h : At s n o wl)
    (hv : s1.gpr .rdi = pa s (sc (32 * wl)) ∧ s1.gpr .rsi = pa s sigP ∧ s1.gpr .r8 = pa s (sc o) ∧
      s1.gpr .rdx = BitVec.ofNat 64 n ∧ s1.gpr .r9 = BitVec.ofNat 64 (0x1f00 + N)) (k : Keep argRegs s s1) :
    (prf8K N n).clear.pre (s1.callEntry.withRegions [⟨pa s sigP, 32⟩] [⟨pa s (sc (32 * wl)), 2368⟩, ⟨pa s (sc o), 128 * n⟩]) := by
  have hsp : s1.gpr .rsp = s.gpr .rsp := k.gpr (by decide)
  refine ⟨?_, clear_callee16 s1 (by rw [hsp]; simpa using ⟨k16 s h.kS, k16 s h.kW, k16 s h.kO⟩)⟩
  simp only [prf8K, State.withRegions_gpr, State.withRegions_rd, State.withRegions_wr,
    ce_gpr' s1 (by decide : Reg.rdi ≠ .rsp), ce_gpr' s1 (by decide : Reg.rsi ≠ .rsp), ce_gpr' s1 (by decide : Reg.rdx ≠ .rsp),
    ce_gpr' s1 (by decide : Reg.r8 ≠ .rsp), ce_gpr' s1 (by decide : Reg.r9 ≠ .rsp), hv.1, hv.2.1, hv.2.2.1]
  exact ⟨trivial, trivial, hv.2.2.2, h.dO, h.dS, ret_disj s1 (by rw [hsp]; exact h.kW), ret_disj s1 (by rw [hsp]; exact h.kO)⟩

theorem prf8At_ok {s : State} {N n o wl : Nat} (h : At s n o wl) (hN : N + 8 ≤ 256) (hn0 : 0 < n) (hn : n ≤ 8) :
    WP isa (prf8At N n o wl) s fun s' => PPost s s' [(sc (32 * wl), 2368), (sc o, 128 * n)] ∧
      ∀ i < n, bytesAt s'.mem (pa s (sc (o + 128 * i))) 128 = prf 2 (bytesAt s.mem (pa s sigP) 32) (BitVec.ofNat 8 (N + i)) := by
  refine WP.mono (glueCall_ok (k := (prf8K N n).clear) (fun s hp => prf8_ok hp hN hn0 hn) (nosp_of (Code.noRsp_of_bits rfl checks)) (by decide +kernel)
    (glue_ok h.hw h.ho (by omega_arith) (by omega_arith) s) (fun s1 hv _ k => h.pre hv k)
    h.covers
    (covers_cons h.cW (covers_cons h.cO covers_nil))) fun s' ⟨hP, s1, hV, hm, k1, s₂, hm₂, _, hq⟩ => ⟨hP, fun i hi => ?_⟩
  have e := hq i hi
  simp only [State.withRegions_gpr, State.withRegions_mem, ce_gpr' s1 (by decide : Reg.rsi ≠ .rsp), ce_gpr' s1 (by decide : Reg.r8 ≠ .rsp),
    hV.2.1, hV.2.2.1, hm₂, Offset.add_add] at e
  rw [e, ce_bytesAt s1 (by decide) (by rw [k1.gpr (by decide)]; exact h.kS), hm]

theorem prf8At_tr {N n o wl : Nat} {P : State → State → Prop} (hN : N + 8 ≤ 256) (hn0 : 0 < n) (hn : n ≤ 8)
    (h : ∀ x y, P x y → At x n o wl ∧ At y n o wl ∧ x.gpr .rbx = y.gpr .rbx ∧ x.gpr .rsp = y.gpr .rsp) :
    RelCT isa P (prf8At N n o wl) fun _ _ => True := by
  refine glueCall_tr (k := (prf8K N n).clear) (fun s hp => prf8_ok hp hN hn0 hn) (prf8_ct hN hn0 hn)
    (block_nomem_tr (nomem_append (nomem_append (nomem_append (lea_nomem _ _) (lea_nomem _ _)) (lea_nomem _ _))
      (nomem_append (a := [_]) (mov32i_nomem _ _) (mov32i_nomem _ _))))
    (fun x y hp => ⟨glue_ok (h x y hp).1.hw (h x y hp).1.ho (by omega_arith) (by omega_arith) x,
      glue_ok (h x y hp).1.hw (h x y hp).1.ho (by omega_arith) (by omega_arith) y⟩) ?_
  rintro x y x1 y1 hp ⟨⟨hv1, hm1⟩, k1⟩ ⟨⟨hv2, hm2⟩, k2⟩
  obtain ⟨hx, hy, e, e'⟩ := h x y hp
  have hs1 : x1.gpr .rsp = x.gpr .rsp := k1.gpr (by decide)
  have hs2 : y1.gpr .rsp = y.gpr .rsp := k2.gpr (by decide)
  refine ⟨_, _, _, _, hx.pre hv1 k1, hy.pre hv2 k2, ?_,
    by rw [k1.2.1, k1.2.2]; exact hx.covers,
    by rw [k1.2.2]; exact covers_cons hx.cW (covers_cons hx.cO covers_nil),
    by rw [k2.2.1, k2.2.2]; exact hy.covers,
    by rw [k2.2.2]; exact covers_cons hy.cW (covers_cons hy.cO covers_nil), by rw [hs1, hs2, e']⟩
  simp only [Contract.clear, prf8K, State.withRegions_gpr, State.callEntry_rsp, ce_gpr' _ (by decide : Reg.rdi ≠ .rsp), ce_gpr' _ (by decide : Reg.r8 ≠ .rsp),
    ce_gpr' _ (by decide : Reg.rsi ≠ .rsp), hv1.1, hv1.2.1, hv1.2.2.1, hv2.1, hv2.2.1, hv2.2.2.1, pa, e, hs1, hs2, e', and_self]

end VG.Proof.MlKem.X86_64.Prf8

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)

variable {rbs wbs : List (Reg × Nat)}

theorem outs_sub (s : State) {n o i k : Nat} (h : 128 * i + k ≤ 128 * n) :
    Region.Sub ⟨pa s (sc (o + 128 * i)), k⟩ ⟨pa s (sc o), 128 * n⟩ :=
  show Region.Sub ⟨s.gpr .rbx + BitVec.ofNat 64 (o + 128 * i), k⟩ ⟨s.gpr .rbx + BitVec.ofNat 64 o, 128 * n⟩ from
    Offset.sub _ (by omega_arith) (by omega_arith)

theorem Prf8.At.of {s : State} (L : Lay rbs wbs s) {n o wl : Nat} (hc : prfsChk (rbs ++ wbs) wbs n o wl = true) {r : Nat} (hr : r ≤ n) :
    Prf8.At s (n - r) (o + 128 * r) wl := by
  obtain ⟨-, hw, ho, hsg, dwo, dws, -, hsm, hso⟩ := prfsChk_spec hc
  have hsub : Region.Sub ⟨pa s (sc (o + 128 * r)), 128 * (n - r)⟩ ⟨pa s (sc o), 128 * n⟩ := outs_sub s (by omega_arith)
  refine ⟨L.cW ((Bool.and_eq_true _ _).mp hw).2, ?_, L.cR (rdOk_in hsg), (L.disj dwo).sub_right hsub, L.disj dws,
    L.stkD (wrOk_in hw), (L.stkD (wrOk_in ho)).sub_right hsub, L.stkD (rdOk_in hsg), by omega_arith, by omega_arith⟩
  have := inRegions_sub (cover_in (L.cW ((Bool.and_eq_true _ _).mp ho).2)) (off := 128 * r) (l := 128 * (n - r)) (by omega_arith) (by omega_arith)
  rw [Offset.add_add] at this
  exact covers_one this

theorem prfsAvx512_ok {s : State} (L : Lay rbs wbs s) (hcs : ∀ b ∈ rbs ++ wbs, b.1 ∈ bases) {N₀ n o wl : Nat}
    (hN : N₀ + n + 8 ≤ 256) (hc : prfsChk (rbs ++ wbs) wbs n o wl = true) : WP isa (prfsAvx512 N₀ n o wl) s (PrfsPost s N₀ n o wl) := by
  obtain ⟨hs, -, ho, -, -, -, -, -, hso⟩ := prfsChk_spec hc
  have hr : n - 8 ≤ n := Nat.sub_le ..
  have hm : n - (n - 8) ≤ 8 := by omega_arith
  have hm' : N₀ + (n - 8) + 8 ≤ 256 := by omega_arith
  by_cases h4 : n ≤ 4
  · rw [prfsAvx512, ite_eq_left h4]; exact prfsAvx2_ok L hcs hN hc
  have h0 : 0 < n - (n - 8) := by omega_arith
  rw [prfsAvx512, ite_eq_right h4]
  generalize n - 8 = r at hr hm hm' h0 ⊢
  refine WP.seq (WP.mono (prfsScalar_lead VG.Proof.Variants.Keccak.X86_64.Avx512.permutation L hcs (by omega_arith) hr fun i hi => hs i (by omega_arith)) fun s₁ h₁ => ?_)
  have L₁ := L.post h₁.post.b hcs
  have e {p : Nat} : pa s₁ (sc p) = pa s (sc p) := h₁.post.pa rbx_cs
  refine WP.mono (Prf8.prf8At_ok (Prf8.At.of L₁ hc hr) hm' h0 hm) fun s' ⟨hP, out⟩ =>
    ⟨PPost.trans h₁.post (hP.weaken fun w hw => ?_) (fun w hw => by
      simp only [prfsW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> exact rbx_cs) (fun w hw => hw) (fun w hw => hw), fun i hi => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), fun _ h => h⟩
    · exact ⟨(sc o, 128 * n), by simp, outs_sub s₁ (by omega_arith)⟩
  · rcases (by omega_arith : i < r ∨ r ≤ i) with hi' | hi'
    · have hk : Region.Sub ⟨pa s₁ (sc (o + 128 * i)), 128⟩ ⟨pa s₁ (sc o), 128 * n⟩ := outs_sub s₁ (by omega_arith)
      rw [← h₁.outs i hi', ← e]
      refine bytesAt_frame hP.frame ?_ (by decide)
      have A := Prf8.At.of L₁ hc (Nat.zero_le n)
      have d : Region.Disjoint ⟨pa s₁ (sc (o + 128 * i)), 128⟩ ⟨pa s₁ (sc (o + 128 * r)), 128 * (n - r)⟩ :=
        show Region.Disjoint ⟨s₁.gpr .rbx + BitVec.ofNat 64 (o + 128 * i), 128⟩ ⟨s₁.gpr .rbx + BitVec.ofNat 64 (o + 128 * r), 128 * (n - r)⟩ from
          Offset.disjoint _ (by omega_arith) (by omega_arith) (by omega_arith)
      simpa using ⟨(A.dO.sub_right hk).symm, d, ((L₁.stkD (wrOk_in ho)).sub_right hk).symm⟩
    · have := out (i - r) (by omega_arith)
      rw [h₁.sig] at this
      rwa [e, show o + 128 * r + 128 * (i - r) = o + 128 * i by omega_arith,
        show N₀ + r + (i - r) = N₀ + i by omega_arith] at this

theorem prfsAvx512_tr (hcs : ∀ b ∈ rbs ++ wbs, b.1 ∈ bases) {N₀ n o wl : Nat} (hN : N₀ + n + 8 ≤ 256)
    (hc : prfsChk (rbs ++ wbs) wbs n o wl = true) : RelCT isa (LRel rbs wbs) (prfsAvx512 N₀ n o wl) fun _ _ => True := by
  obtain ⟨hs, -, -, hsg, -⟩ := prfsChk_spec hc
  unfold prfsAvx512
  split
  · exact prfsAvx2_tr hcs hN hc
  · exact RelCT.seq (prfsScalar_trL VG.Proof.Variants.Keccak.X86_64.Avx512.permutation hcs (by omega_arith) fun i hi => (hs i (by omega_arith)).1) <| Prf8.prf8At_tr (by omega_arith) (by omega_arith) (by omega_arith) fun x y h =>
      ⟨.of h.1 hc (Nat.sub_le ..), .of h.2.1 hc (Nat.sub_le ..), h.eq (rdOk_in hsg), h.2.2.2⟩

theorem prfsAvx512_ctl (N₀ n o wl : Nat) : ctlOk (prfsAvx512 N₀ n o wl) = true := by
  unfold prfsAvx512
  split
  · exact prfsAvx2_ctl _ _ _ _ _
  · exact ctlOk_seq (prfsScalar_ctl (.inr rfl) _ _ _ _) <| ctlOk_seq rfl (ctlOk_call (ctlOk_of_noLoad (Code.noMx_of_bits rfl Prf8.checks)))

theorem prfsAvx512_sp (N₀ n o wl : Nat) : (prfsAvx512 N₀ n o wl).all (fun i => !isa.writesSp i) = true := by
  unfold prfsAvx512
  split
  · exact prfsAvx2_sp _ _ _ _ _
  · exact all_seq (prfsScalar_sp (.inr rfl) _ _ _ _) <| all_seq (by kernel_rfl) (all_call Prf8.sp)

theorem prfsAvx512_xd (N₀ n o wl : Nat) : (prfsAvx512 N₀ n o wl).x86_64Depth ≤ 16 := by
  unfold prfsAvx512
  split
  · exact prfsAvx2_xd _ _ _ _ _
  · refine xd_seq (prfsScalar_xd (.inr rfl) _ _ _ _) ?_
    simp only [prf8At, Code.x86_64Depth]
    exact Nat.max_le.2 ⟨Nat.zero_le _, Nat.add_le_add_right Prf8.xd 8⟩

end VG.Proof.MlKem.X86_64
