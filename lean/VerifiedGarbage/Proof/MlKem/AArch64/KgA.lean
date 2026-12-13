module

public import VerifiedGarbage.Proof.MlKem.AArch64.HashProof
public import VerifiedGarbage.Proof.MlKem.AArch64.Lay
public import VerifiedGarbage.Proof.MlKem.AArch64.Shared
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.WriteBytes
import VerifiedGarbage.Proof.Rc4.AArch64.Vec
public meta import VerifiedGarbage.Proof.Framework.TacticTemplate

/-!
# ML-KEM on AArch64: what the proof of `keygen` shares

For a well-formed parameter set `P` (ML-KEM-768 or ML-KEM-1024): the
per-target contract, the arguments as buffers (`kA`, `kL`: 0 `seed`, 1 `ek`,
2 `dk`, 3 `scratch`), and what holds from the prologue to the epilogue
(`KB`): `seed`, `ek` and `scratch` in `x25`–`x27`, our caller's registers and
`dk` saved in `scratch`, the other callee-saved registers, and the seed.
-/

@[expose] public section

namespace VG.Proof.MlKem

open VG VG.AArch64 VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.MlKem.AArch64 (KemLay)

/-- AArch64 contract for `keyGen(seed = x0, ek = x1, dk = x2, scratch = x3) ->
w0` of the parameter set `P`. -/
def keyGenAArch64 (P : KemLay) : Contract AArch64.isa where
  pre s :=
    let seed : Region := ⟨s.gpr .x0, 64⟩
    let ek : Region := ⟨s.gpr .x1, P.ekLen⟩
    let dk : Region := ⟨s.gpr .x2, P.dkLen⟩
    let scratch : Region := ⟨s.gpr .x3, P.scl⟩
    let stack : Region := ⟨s.sp - 48, 48⟩
    s.rd = [seed] ∧ s.wr = [ek, dk, scratch] ∧ seed.Disjoint ek ∧ seed.Disjoint dk ∧
    seed.Disjoint scratch ∧ ek.Disjoint dk ∧ ek.Disjoint scratch ∧ dk.Disjoint scratch ∧
    48 ≤ s.sp.toNat ∧ stack.Disjoint seed ∧ stack.Disjoint ek ∧ stack.Disjoint dk ∧
    stack.Disjoint scratch
  post s s' :=
    Outcome (fun iters => keyGenInternal P.params iters (bytesAt s.mem (s.gpr .x0) 32)
        (bytesAt s.mem (s.gpr .x0 + 32) 32)) ((s'.gpr .x0).setWidth 32)
      (bytesAt s'.mem (s.gpr .x1) P.ekLen, bytesAt s'.mem (s.gpr .x2) P.dkLen)
  pub s₁ s₂ :=
    s₁.gpr .x0 = s₂.gpr .x0 ∧ s₁.gpr .x1 = s₂.gpr .x1 ∧ s₁.gpr .x2 = s₂.gpr .x2 ∧
      s₁.gpr .x3 = s₂.gpr .x3 ∧ s₁.sp = s₂.sp ∧
      leakRho (keyGenRho P.params (bytesAt s₁.mem (s₁.gpr .x0) 32)) =
        leakRho (keyGenRho P.params (bytesAt s₂.mem (s₂.gpr .x0) 32))

end VG.Proof.MlKem

namespace VG.Proof.MlKem.AArch64.KeyGen

open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KG VG.Proof.MlKem.AArch64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt stateAt Repr)

variable {P : KemLay}

/-- The arguments: 0 `seed`, 1 `ek`, 2 `dk`, 3 `scratch`. -/
def kA (s₀ : State) : Nat → Addr
  | 0 => s₀.gpr .x0
  | 1 => s₀.gpr .x1
  | 2 => s₀.gpr .x2
  | _ => s₀.gpr .x3

/-- Their lengths. -/
def kL (P : KemLay) : Nat → Nat
  | 0 => 64
  | 1 => P.ekLen
  | 2 => P.dkLen
  | _ => P.scl

/-- The register we keep each in, but `dk` (2), which we keep in `scratch` (`DK`). -/
def breg : Nat → Reg
  | 0 => .x25
  | 1 => .x26
  | _ => .x27

/-- The arguments' regions `⟨A b, len b⟩` (for `b < nb`) are pairwise
disjoint, at most 64 KiB, and apart from the 16 bytes below `sp`. -/
structure Args (A : Nat → Addr) (ln : Nat → Nat) (nb : Nat) (sp : Addr) : Prop where
  disj : ∀ b < nb, ∀ c < nb, b ≠ c → Region.Disjoint ⟨A b, ln b⟩ ⟨A c, ln c⟩
  len : ∀ b < nb, ln b ≤ 65536
  stk : ∀ b < nb, Region.Disjoint ⟨sp - 48, 48⟩ ⟨A b, ln b⟩

theorem Args.rdisj {A : Nat → Addr} {ln : Nat → Nat} {nb : Nat} {sp : Addr} (h : Args A ln nb sp)
    {b₁ o₁ l₁ b₂ o₂ l₂ : Nat} (hb₁ : b₁ < nb) (hb₂ : b₂ < nb) (f₁ : o₁ + l₁ ≤ ln b₁)
    (f₂ : o₂ + l₂ ≤ ln b₂) (hs : b₁ ≠ b₂ ∨ o₁ + l₁ ≤ o₂ ∨ o₂ + l₂ ≤ o₁) :
    (R A b₁ o₁ l₁).Disjoint (R A b₂ o₂ l₂) := by
  by_cases hb : b₁ = b₂
  · subst hb
    have hl := h.len b₁ hb₁
    have hs' : o₁ + l₁ ≤ o₂ ∨ o₂ + l₂ ≤ o₁ := hs.resolve_left (fun h => h rfl)
    intro x h₁ h₂
    simp only [Region.Contains] at h₁ h₂
    exact sep_off (A b₁) hs' (by omega_using [f₁, hl]) (by omega_using [f₂, hl]) x (Nat.lt_of_succ_le h₁) (Nat.lt_of_succ_le h₂)
  · exact ((h.disj b₁ hb₁ b₂ hb₂ hb).sub_left (R.sub f₁)).sub_right (R.sub f₂)

theorem Args.rstk {A : Nat → Addr} {ln : Nat → Nat} {nb : Nat} {sp : Addr} (h : Args A ln nb sp)
    {b o l : Nat} (hb : b < nb) (f : o + l ≤ ln b) : Region.Disjoint ⟨sp - 48, 48⟩ (R A b o l) :=
  (h.stk b hb).sub_right (R.sub f)

structure Pre (P : KemLay) (s₀ : State) : Prop where
  rd : (⟨kA s₀ 0, kL P 0⟩ : Region) ∈ s₀.rd
  wr : s₀.wr = [⟨kA s₀ 1, kL P 1⟩, ⟨kA s₀ 2, kL P 2⟩, ⟨kA s₀ 3, kL P 3⟩]
  args : Args (kA s₀) (kL P) 4 s₀.sp
  sp48 : 48 ≤ s₀.sp.toNat
  wf : P.Wf

theorem kL_le (hP : P.Wf) : ∀ b, kL P b ≤ 65536
  | 0 => by simp only [kL]; decide
  | 1 => by simp only [kL]; lom
  | 2 => by simp only [kL]; lom
  | _ + 3 => by simp only [kL]; lom

/-- `scratch` holds the saved registers. -/
theorem Pre.sv {s₀ : State} (hp : Pre P s₀) : SV P + 48 ≤ kL P 3 := by
  have := hp.wf; simp only [kL]; lom

theorem pre_of (hP : P.Wf) {s₀ : State} (h : (keyGenAArch64 P).pre s₀) : Pre P s₀ := by
  obtain ⟨rd, wr, d01, d02, d03, d12, d13, d23, sp48, k0, k1, k2, k3⟩ := h
  refine ⟨by rw [rd]; exact List.mem_singleton_self _, wr, ⟨fun b hb c hc hbc => ?_, fun b hb => ?_, fun b hb => ?_⟩, sp48, hP⟩
  · have e : ∀ {x y : Region}, x.Disjoint y → y.Disjoint x := fun h => h.symm
    rcases (by omega_using [hb] : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega_using [hc] : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hbc | with_reducible assumption | exact e ‹_›
  · exact kL_le hP b
  · rcases (by omega_using [hb] : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl
    exacts [k0, k1, k2, k3]

/-! ## What holds throughout -/

/-- Our caller's `x24`–`x27` and `x30`, saved in `scratch`, and `dk` after them (`DK`). -/
def Saved (P : KemLay) (s₀ : State) (m : Mem) : Prop :=
  ∀ k < 6, m.readW (kA s₀ 3 + BitVec.ofNat 64 (SV P + 8 * k)) 64 =
    s₀.gpr (kgSaved.getD k .x0)

/-- The registers the function keeps for itself. -/
abbrev own : List Reg := [.x24, .x25, .x26, .x27, .x30]

/-- From the prologue on. -/
structure KB (P : KemLay) (s₀ s : State) : Prop where
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  sp : s.sp = s₀.sp
  x25 : s.gpr .x25 = kA s₀ 0
  x26 : s.gpr .x26 = kA s₀ 1
  x27 : s.gpr .x27 = kA s₀ 3
  cs : ∀ r ∈ preserved, r ∉ own → s.gpr r = s₀.gpr r
  sv : Saved P s₀ s.mem
  seed : bytesAt s.mem (kA s₀ 0 + BitVec.ofNat 64 0) 64 = bytesAt s₀.mem (kA s₀ 0 + BitVec.ofNat 64 0) 64
  vcs : ∀ r ∈ preservedV, (s.v r).extractLsb' 0 64 = (s₀.v r).extractLsb' 0 64

theorem KB.breg {s₀ s : State} (h : KB P s₀ s) : ∀ {b : Nat}, b < 4 → b ≠ 2 → s.gpr (breg b) = kA s₀ b
  | 0, _, _ => h.x25
  | 1, _, _ => h.x26
  | 3, _, _ => h.x27

/-- `dk`, kept in `scratch`. -/
theorem KB.dk {s₀ s : State} (h : KB P s₀ s) :
    s.mem.readW (s.gpr .x27 + BitVec.ofNat 64 (DK P)) 64 = kA s₀ 2 := by
  rw [h.x27]; exact h.sv 5 (by decide)

/-- The saved registers are bytes `[SV, SV P + 48)` of `scratch`. -/
abbrev svR (P : KemLay) (s₀ : State) : Region := R (kA s₀) 3 (SV P) 48

theorem Saved.frame {s₀ : State} {m m' : Mem} (h : Saved P s₀ m) {rs : List Region} (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, (svR P s₀).Disjoint r) : Saved P s₀ m' := fun k hk => by
  rw [← h k hk]
  refine hf.readW (r := svR P s₀) ?_ hd (by decide)
  rw [show kA s₀ 3 + BitVec.ofNat 64 (SV P + 8 * k) = kA s₀ 3 + BitVec.ofNat 64 (SV P) + BitVec.ofNat 64 (8 * k)
    by rw [ptr_add]]
  exact contains_off (by omega_using [hk]) (by decide)

/-- The callee-saved registers but `x24` and `x30`. -/
abbrev kept : List Reg := [.x19, .x20, .x21, .x22, .x23, .x25, .x26, .x27, .x28]

theorem pres_kept : ∀ r ∈ preserved, r ∉ own → r ∈ kept := by decide

/-- Memory changes only in `rs`, apart from the saved registers and the seed;
the function's own registers are kept. -/
theorem KB.frame {s₀ s s' : State} (h : KB P s₀ s) {rs : List Region} {regs : List Reg}
    (hk : Keep regs s s') (hf : Frame rs s.mem s'.mem) (hr : ∀ r ∈ kept, r ∉ regs)
    (hd : ∀ r ∈ rs, (svR P s₀).Disjoint r ∧ (R (kA s₀) 0 0 64).Disjoint r) : KB P s₀ s' :=
  ⟨by rw [hk.rd, h.rd], by rw [hk.wr, h.wr], by rw [hk.sp, h.sp],
    by rw [hk.get .x25 (hr _ (by decide)), h.x25], by rw [hk.get .x26 (hr _ (by decide)), h.x26],
    by rw [hk.get .x27 (hr _ (by decide)), h.x27],
    fun r hp ho => by rw [hk.get r (hr r (pres_kept r hp ho)), h.cs r hp ho],
    h.sv.frame hf fun r hr => (hd r hr).1,
    by rw [bytesAt_frame hf (fun r hr => (hd r hr).2) (by decide), h.seed], fun r hr => (hk.vcs r hr).trans (h.vcs r hr)⟩

theorem KB.block {s₀ s s' : State} (h : KB P s₀ s) {regs : List Reg} (hk : Keep regs s s')
    (hm : s'.mem = s.mem) (hr : ∀ r ∈ kept, r ∉ regs) : KB P s₀ s' :=
  h.frame (rs := []) hk (by rw [hm]; exact Frame.refl _ _) hr (fun _ h => by cases h)

/-- A call, which changes only memory in `rs` and registers that are not
callee-saved. -/
theorem KB.call {s₀ s s' : State} (h : KB P s₀ s) {rs : List Region} (hk : Kept rs s s')
    (hd : ∀ r ∈ rs, (svR P s₀).Disjoint r ∧ (R (kA s₀) 0 0 64).Disjoint r) : KB P s₀ s' :=
  ⟨by rw [hk.rd, h.rd], by rw [hk.wr, h.wr], by rw [hk.sp, h.sp],
    by rw [hk.cs _ (by decide) (by decide), h.x25], by rw [hk.cs _ (by decide) (by decide), h.x26],
    by rw [hk.cs _ (by decide) (by decide), h.x27],
    fun r hp ho => by
      rw [hk.cs r hp (fun e => ho (by rw [e]; decide)), h.cs r hp ho],
    h.sv.frame hk.frame fun r hr => (hd r hr).1,
    by rw [bytesAt_frame hk.frame (fun r hr => (hd r hr).2) (by decide), h.seed], fun r hr => (hk.vcs r hr).trans (h.vcs r hr)⟩

/-! ## Regions -/

/-- A bound on an offset into argument `b`. -/
tactic_template "kl" : tactic => `(tactic| first | decide |
  ((try have := (‹Pre _ _›).wf.facts); clear_non_arith; simp -failIfUnchanged only [kL] at *; lom))

theorem sv_disj {s₀ : State} (hp : Pre P s₀) {b o l : Nat} (hb : b < 4) (f : o + l ≤ kL P b)
    (hs : b ≠ 3 ∨ SV P + 48 ≤ o ∨ o + l ≤ SV P) : (svR P s₀).Disjoint (R (kA s₀) b o l) :=
  hp.args.rdisj (by decide) hb hp.sv f (by omega_using [hs])

theorem seed_disj {s₀ : State} (hp : Pre P s₀) {b o l : Nat} (hb : b < 4) (f : o + l ≤ kL P b)
    (hs : b ≠ 0) : (R (kA s₀) 0 0 64).Disjoint (R (kA s₀) b o l) :=
  hp.args.rdisj (by decide) hb (by kl) f (.inl (Ne.symm hs))

/-- Both, as `KB.call` needs them. -/
theorem kb_disj {s₀ : State} (hp : Pre P s₀) {b o l : Nat} (hb : b < 4) (f : o + l ≤ kL P b)
    (hs : b ≠ 3 ∨ SV P + 48 ≤ o ∨ o + l ≤ SV P) (h0 : b ≠ 0) :
    (svR P s₀).Disjoint (R (kA s₀) b o l) ∧ (R (kA s₀) 0 0 64).Disjoint (R (kA s₀) b o l) :=
  ⟨sv_disj hp hb f hs, seed_disj hp hb f h0⟩

/-- `kA s₀ b` as a region's base, for the regions the callees are given. -/
theorem stk_R {s₀ s : State} (hp : Pre P s₀) (h : KB P s₀ s) {b o l : Nat} (hb : b < 4) (f : o + l ≤ kL P b) :
    (stk s).Disjoint (R (kA s₀) b o l) := by
  rw [stk_sp h.sp]; exact hp.args.rstk hb f

theorem below_R {s₀ : State} (hp : Pre P s₀) {b o l : Nat} (hb : b < 4) (f : o + l ≤ kL P b) :
    (R (kA s₀) b o l).Disjoint (below s₀.sp 48) := by
  rw [below48]; exact (hp.args.rstk hb f).symm

theorem kb_below {s₀ : State} (hp : Pre P s₀) :
    (svR P s₀).Disjoint (below s₀.sp 48) ∧ (R (kA s₀) 0 0 64).Disjoint (below s₀.sp 48) :=
  ⟨below_R hp (by decide) hp.sv, below_R hp (by decide) (by kl)⟩

/-- Regions a callee may write: in `ek`, `dk` or `scratch`. -/
theorem cov_w {s₀ s : State} (hp : Pre P s₀) (h : KB P s₀ s) {b o l : Nat} (hb : 1 ≤ b ∧ b < 4)
    (f : o + l ≤ kL P b) : Covers [R (kA s₀) b o l] s.wr := by
  rw [h.wr, hp.wr]
  refine R.cov ?_ f
  rcases (by omega_using [hb] : b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl <;> simp

theorem cov_r {s₀ s : State} (hp : Pre P s₀) (h : KB P s₀ s) {b o l : Nat} (hb : b < 4)
    (f : o + l ≤ kL P b) : Covers [R (kA s₀) b o l] (s.rd ++ s.wr) := by
  rw [h.rd, h.wr, hp.wr]
  refine R.cov ?_ f
  rcases (by omega_using [hb] : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl
  · exact List.mem_append_left _ hp.rd
  all_goals simp

theorem hsetup {s₀ s : State} (hp : Pre P s₀) (h : KB P s₀ s) {rate : Nat} (hr : rate ∈ Spec.Sha3.rates) :
    HSetup .x27 ST WK rate s := by
  have e : ∀ o l, (⟨s.gpr .x27 + BitVec.ofNat 64 o, l⟩ : Region) = R (kA s₀) 3 o l := fun o l => by
    rw [h.x27]
  have f : ∀ {o l : Nat}, o + l ≤ 840 → o + l ≤ kL P 3 := fun h => by have := hp.wf; simp only [kL]; lom
  refine ⟨by decide, by decide, by decide, hr, ?_, by rw [h.sp]; exact hp.sp48, ?_, ?_, ?_⟩
  · rw [e, e]; exact hp.args.rdisj (by decide) (by decide) (f (by decide)) (f (by decide)) (by decide)
  · rw [e]; exact stk_R hp h (by decide) (f (by decide))
  · rw [e]; exact stk_R hp h (by decide) (f (by decide))
  · rw [e, e]; exact covers_cons (cov_w hp h (by decide) (f (by decide))) (cov_w hp h (by decide) (f (by decide)))

/-- `dk`, kept in `scratch` (`DK`), loaded into `t`. -/
theorem ldDK_ok {s₀ s : State} (hp : Pre P s₀) (h : KB P s₀ s) {t : Reg} (ht : t ∉ kept) {is : List Instr}
    {Q : State → Prop} (k : ∀ s', KB P s₀ s' → Only [t] s s' → s'.gpr t = kA s₀ 2 → WP isa (.block is) s' Q) :
    WP isa (.block (.ldr .x t .x27 (DK P) :: is)) s Q := by
  have hw := hp.wf
  have hsv : SV P % 8 = 0 ∧ SV P + 48 ≤ 32768 := by lom
  have cv := cov_r hp h (b := 3) (o := SV P) (l := 48) (by decide) hp.sv
  refine wp_ldrx (a := kA s₀ 3 + BitVec.ofNat 64 (SV P + 40)) (by simp only [DK]; omega) (by rw [h.x27]; rfl)
    (in_R cv (k := 40) (n := 8) (by decide) (by decide)) fun s' ho e => k s' (h.block ho.keep ho.mem
      (fun r hr h' => ht (by rw [List.mem_singleton.mp h'] at hr; exact hr))) ho ?_
  rw [e, show kA s₀ 3 + BitVec.ofNat 64 (SV P + 40) = s.gpr .x27 + BitVec.ofNat 64 (DK P) by rw [h.x27]; rfl]
  exact h.dk

/-- A piece at bytes `[o, o + l)` of argument `b`, apart from the Keccak
state and working space. -/
theorem pieceOk {s₀ s : State} (hp : Pre P s₀) (h : KB P s₀ s) {w : Bool} {b o l : Nat} (hb : b < 4) (h2 : b ≠ 2)
    (f : o + l ≤ kL P b) (hs : b ≠ 3 ∨ 840 ≤ o) (hl : l < 65536) (hw : w = true → 1 ≤ b) :
    PieceOk .x27 ST WK s w ⟨breg b, o, l⟩ := by
  have eb : preg s ⟨breg b, o, l⟩ = R (kA s₀) b o l := by simp only [preg, h.breg hb h2]
  have e : ∀ o l, (⟨s.gpr .x27 + BitVec.ofNat 64 o, l⟩ : Region) = R (kA s₀) 3 o l := fun o l => by
    rw [h.x27]
  have ho : o < 65536 := by
    have := hp.wf
    rcases (by omega_using [hb] : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;> simp only [kL] at f <;> lom
  refine ⟨?_, ho, hl, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rcases (by omega_using [hb, h2] : b = 0 ∨ b = 1 ∨ b = 3) with rfl | rfl | rfl <;> decide
  · rw [eb, VG.Proof.MlKem.AArch64.STr, e]
    exact hp.args.rdisj hb (by decide) f (by have := hp.wf; simp only [kL]; lom) (by simp only [KG.ST]; omega_using [hs])
  · rw [eb, VG.Proof.MlKem.AArch64.WKr, e]
    exact hp.args.rdisj hb (by decide) f (by have := hp.wf; simp only [kL]; lom) (by simp only [KG.WK]; omega_using [hs])
  · rw [eb]; exact stk_R hp h hb f
  · rw [eb]
    cases w
    · exact cov_r hp h hb f
    · exact cov_w hp h ⟨hw rfl, hb⟩ f

end VG.Proof.MlKem.AArch64.KeyGen

end

/-!
# ML-KEM on AArch64: `keygen`, the prologue and `G(d ‖ k)`
-/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.KeyGen

variable {keccak : VG.Proof.Sha3.AArch64.Permutation}

open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KG VG.Proof.MlKem.AArch64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt stateAt Repr)

variable {P : KemLay}

/-- `d`, bytes `[0, 32)` of the seed. -/
abbrev dB (s₀ : State) : List Byte := bytesAt s₀.mem (kA s₀ 0 + BitVec.ofNat 64 0) 32
/-- `z`, bytes `[32, 64)` of the seed. -/
abbrev zB (s₀ : State) : List Byte := bytesAt s₀.mem (kA s₀ 0 + BitVec.ofNat 64 32) 32

theorem KB.d {s₀ s : State} (h : KB P s₀ s) : bytesAt s.mem (kA s₀ 0 + BitVec.ofNat 64 0) 32 = dB s₀ := by
  rw [← bytesAt_take _ _ (show 32 ≤ 64 by decide), h.seed, bytesAt_take _ _ (by decide)]

theorem KB.z {s₀ s : State} (h : KB P s₀ s) : bytesAt s.mem (kA s₀ 0 + BitVec.ofNat 64 32) 32 = zB s₀ := by
  have e : ∀ m : Mem, bytesAt m (kA s₀ 0 + BitVec.ofNat 64 32) 32 =
      (bytesAt m (kA s₀ 0 + BitVec.ofNat 64 0) 64).drop 32 := fun m => by
    rw [bytesAt_drop _ _ (by decide), ptr_add]
  rw [e, h.seed, ← e]

theorem prologue_eq : P.kgPrologue =
    (List.range 6).map (fun k => .str .x (kgSaved.getD k .x0) .x3 (SV P + 8 * k)) ++
      ([mov .x25 .x0, mov .x26 .x1, mov .x27 .x3, .movz .x .x24 1 0,
        .movz .x .x9 (BitVec.ofNat 16 P.k) 0, .strb .x9 .x27 BK] : List Instr) := rfl

/-- What the prologue leaves. -/
structure AfterPro (P : KemLay) (s₀ s : State) : Prop where
  kb : KB P s₀ s
  x24 : s.gpr .x24 = 1
  bk : bytesAt s.mem (kA s₀ 3 + BitVec.ofNat 64 BK) 1 = [BitVec.ofNat 8 P.k]

theorem pres_pro : ∀ r ∈ preserved, r ∉ own → r ∉ [Reg.x25, .x26, .x27, .x24, .x9] := by decide

theorem prologue_ok {s₀ : State} (hp : Pre P s₀) : WP isa (.block P.kgPrologue) s₀ (AfterPro P s₀) := by
  have hw := hp.wf
  rw [prologue_eq, WP.block_append_iff]
  have hin : ∀ k < kgSaved.length, InRegions s₀.wr (kA s₀ 3 + BitVec.ofNat 64 (SV P + 8 * k)) 8 := fun k hk => by
    rw [hp.wr]
    exact in_regions (R := ⟨kA s₀ 3, kL P 3⟩) (by simp) (contains_off (by simp only [kgSaved, List.length_cons, List.length_nil] at hk; simp only [kL]; lom)
      (by have := kL_le hw 3; omega_using [this]))
  have hsv : SV P + 8 * kgSaved.length ≤ 32768 := by simp only [kgSaved, List.length_cons, List.length_nil]; lom
  have h8 : SV P % 8 = 0 := by lom
  refine WP.mono (WP.preservedV (saves_ok (kA s₀ 3) .x3 (SV P) kgSaved hsv h8 6 (by decide) rfl hin)
    (hc := rfl))
    fun s₁ ⟨⟨g₁, r₁, w₁, p₁, z₁, f₁⟩, vc₁⟩ => ?_
  refine wp_mov fun s₂ h₂ e₂ => wp_mov fun s₃ h₃ e₃ => wp_mov fun s₅ h₅ e₅ =>
    wp_movz fun s₆ h₆ e₆ => wp_movz fun s₇ h₇ e₇ => ?_
  have k₇ := ((((h₂.trans h₃).trans h₅).trans h₆).trans h₇).keep
  have c28 : s₇.gpr .x27 = kA s₀ 3 := by
    rw [h₇.get .x27, h₆.get .x27, e₅, h₃.get .x3, h₂.get .x3, g₁]; rfl
  refine wp_strb (a := kA s₀ 3 + BitVec.ofNat 64 BK) (by decide) (by rw [c28])
    (by rw [k₇.wr, w₁, hp.wr]
        exact in_regions (R := ⟨kA s₀ 3, kL P 3⟩) (by simp) (contains_off (by simp only [kL]; lom)
          (by have := kL_le hw 3; omega_using [this])))
    fun s₈ h₈ => wp_nil ?_
  have m₈ : s₈.mem = s₁.mem.writeW (kA s₀ 3 + BitVec.ofNat 64 BK) ((s₇.gpr .x9).setWidth 8) := by
    rw [h₈.mem, h₇.mem, h₆.mem, h₅.mem, h₃.mem, h₂.mem]
  have k₈ := k₇.trans h₈.keep
  have hf : Frame [R (kA s₀) 3 (SV P) 48, R (kA s₀) 3 BK 1] s₀.mem s₈.mem := by
    rw [m₈]
    refine Frame.writeW (r := R (kA s₀) 3 BK 1) (Frame.mono f₁ fun r hr => ?_)
      (List.mem_cons_of_mem _ (List.mem_singleton_self _)) _ (Region.contains_self _ _)
    rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..
  refine ⟨⟨by rw [k₈.rd, r₁], by rw [k₈.wr, w₁], by rw [k₈.sp, p₁], ?_, ?_, by rw [h₈.gpr]; exact c28,
    fun r hr ho => ?_, ?_, ?_, fun r hr => (k₈.vcs r hr).trans (vc₁ r hr)⟩, ?_, ?_⟩
  · rw [h₈.gpr, h₇.get .x25, h₆.get .x25, h₅.get .x25, h₃.get .x25, e₂, g₁]; rfl
  · rw [h₈.gpr, h₇.get .x26, h₆.get .x26, h₅.get .x26, e₃, h₂.get .x1, g₁]; rfl
  · rw [k₈.gpr r (pres_pro r hr ho), g₁]
  · intro k hk
    rw [← z₁ k hk, m₈]
    exact Mem.readW_writeW_sep (sep_off _ (by lom) (by lom) (by decide)) (by decide)
  · refine bytesAt_frame hf (fun r hr => ?_) (by decide)
    rcases mem2' hr with rfl | rfl
    · exact hp.args.rdisj (by decide) (by decide) (by kl) hp.sv (.inl (by decide))
    · exact hp.args.rdisj (by decide) (by decide) (by kl) (by kl) (by decide)
  · rw [h₈.gpr, h₇.get .x24, e₆]; rfl
  · rw [m₈]
    refine bytesAt_eq (by rfl) fun i hi => ?_
    have : i = 0 := by omega_using [hi]
    subst this
    rw [ptr_zero, writeW8_apply, ite_eq_left rfl, e₇]
    exact sfx8 (by lom)

/-! ## Hashes -/

/-- An output of a hash: bytes `[o, o + l)` of `ek`, `dk` or `scratch`, apart
from the saved registers. -/
def OutOk (P : KemLay) (p : Piece) : Prop :=
  ∃ b o l, p = ⟨breg b, o, l⟩ ∧ 1 ≤ b ∧ b < 4 ∧ b ≠ 2 ∧ o + l ≤ kL P b ∧ (b ≠ 3 ∨ SV P + 48 ≤ o ∨ o + l ≤ SV P)

/-- A hash keeps what holds throughout. -/
theorem KB.hash {s₀ s s' : State} (hp : Pre P s₀) (h : KB P s₀ s) {outs : List Piece}
    (hk : Kept (STr .x27 ST s :: WKr .x27 WK s :: below s.sp 48 :: outs.map (preg s)) s s')
    (ho : ∀ p ∈ outs, OutOk P p) : KB P s₀ s' := by
  have hw := hp.wf
  refine h.call hk fun r hr => ?_
  have e : ∀ o l, (⟨s.gpr .x27 + BitVec.ofNat 64 o, l⟩ : Region) = R (kA s₀) 3 o l := fun o l => by
    rw [h.x27]
  rcases List.mem_cons.mp hr with rfl | hr
  · rw [VG.Proof.MlKem.AArch64.STr, e]
    exact ⟨hp.args.rdisj (by decide) (by decide) hp.sv (by kl) (by lom),
      hp.args.rdisj (by decide) (by decide) (by kl) (by kl) (by decide)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · rw [VG.Proof.MlKem.AArch64.WKr, e]
    exact ⟨hp.args.rdisj (by decide) (by decide) hp.sv (by kl) (by lom),
      hp.args.rdisj (by decide) (by decide) (by kl) (by kl) (by decide)⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · rw [h.sp]
    exact kb_below hp
  obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hr
  obtain ⟨b, o, l, rfl, h1, h4, h2, f, hs⟩ := ho p hp'
  simp only [preg, h.breg h4 h2]
  exact ⟨hp.args.rdisj (by decide) h4 hp.sv f (by omega_using [hs]),
    hp.args.rdisj (by decide) h4 (by kl) f (by omega_using [h1])⟩

/-- After `G(d ‖ k)`. -/
structure AfterA (P : KemLay) (s₀ s : State) : Prop where
  kb : KB P s₀ s
  x24 : s.gpr .x24 = 1
  rho : bytesAt s.mem (kA s₀ 3 + BitVec.ofNat 64 SB) 32 = KPke.kgRho P.params (dB s₀)
  sig : bytesAt s.mem (kA s₀ 3 + BitVec.ofNat 64 SG) 32 = KPke.kgSigma P.params (dB s₀)

end VG.Proof.MlKem.AArch64.KeyGen
