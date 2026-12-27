module

public import VerifiedGarbage.Proof.MlDsa.RISCV64.KeyGen.Lay
public import VerifiedGarbage.Impl.MlDsa.RISCV64.Verify.Verify
public import VerifiedGarbage.Proof.MlDsa.RowsContract
public import VerifiedGarbage.Proof.MlDsa.Verify.Norm
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Spec.MlDsa
public import VerifiedGarbage.Proof.Framework.OmegaAll

/-!
# ML-DSA verification on RISC-V: its parameters, precondition and buffers

As on PPC64LE (`Proof/MlDsa/PPC64LE/Verify/Lay.lean`): the facts about the
parameter sets the proof uses (`VFacts`); the precondition of the shared
contract, evaluated (`VPre`, `vpre_of`); and the buffers of the function
(`vlay`): `scratch`, the stack, `pk`, `mu` and `sig`, of which only
`scratch` (and the stack) are written, and the inputs, only read, may overlap
each other. The prologue is key generation's, so `pk`, `mu` and `sig` are
kept in `s10`, `s9` and `s8`, the registers of buffers 2, 3 and 4 (`ix`).
`vsep` proves the facts about the offsets of pointers into them by `omega`,
for any parameter set.
-/

@[expose] public section

namespace VG.Proof.MlDsa.RISCV64.Verify

open VG VG.RISCV64 VG.Proof.MlKem.RISCV64
open VG.Proof.MlDsa.RISCV64.KeyGen (Site OkW ix tri lpa PtrIn inB reg)
open VG.Impl.MlDsa.RISCV64.Verify
open VG.Impl.MlDsa (KeyForm verifyWords)
open VG.Spec.MlDsa (Params mlDsa44 mlDsa65 mlDsa87)
open VG.Spec.Sha3 (bytesAt)

variable {kf : KeyForm}

/-! ## The parameter sets -/

/-- The size of `scratch`, in bytes, for a key of the form `kf`. -/
abbrev scrLen (p : Params) (kf : KeyForm) : Nat := verifyWords p kf * 8

/-- What the proof uses of a parameter set. -/
structure VFacts (p : Params) (kf : KeyForm) : Prop where
  k : 4 ≤ p.k ∧ p.k ≤ 8
  l : 4 ≤ p.ℓ ∧ p.ℓ ≤ 7
  kl : p.k * p.ℓ ≤ 56
  pk : p.pkLen = 32 + 320 * p.k
  sig : p.sigLen = oHint p + (p.ω + p.k)
  hint : oHint p = p.ctildeLen + lenZ p * p.ℓ
  ct : (p.ctildeLen = 32 ∨ p.ctildeLen = 48 ∨ p.ctildeLen = 64)
  lz : (lenZ p = 576 ∨ lenZ p = 640)
  om : 55 ≤ p.ω ∧ p.ω ≤ 80
  w1 : p.k * w1Len p ≤ 1024 ∧ 0 < p.k * w1Len p
  w1l : w1Len p = 128 ∨ (w1Len p = 192 ∧ p.k ≤ 5)
  scr : 8192 + 1024 * 19 ≤ scrLen p kf ∧ scrLen p kf < 2 ^ 31 - 2048
  scrE : kf = .encoded → 8192 + 1024 * (20 + p.ℓ) ≤ scrLen p kf
  hp : (p.ω, p.k) ∈ Proof.MlDsa.hintParams
  bu : (p.γ₁ - 1, p.γ₁) ∈ Proof.MlDsa.bitPackParams ∧ lenZ p = 32 * Spec.MlDsa.bitlen (p.γ₁ - 1 + p.γ₁) ∧
    p.γ₁ < 2 ^ 31 - 2048
  ball : (p.ctildeLen, p.τ) ∈ Proof.MlDsa.ballParams ∧ p.τ < 2 ^ 31 - 2048
  g2 : p.γ₂ ∈ Proof.MlDsa.gamma2s ∧ p.γ₂ < 2 ^ 31 - 2048
  sbp : w1Max p ∈ Proof.MlDsa.simpleBitPackBounds ∧ w1Len p = 32 * Spec.MlDsa.bitlen (w1Max p) ∧ w1Max p < 2 ^ 31 - 2048
  nb : p.γ₁ - p.β < 2 ^ 31 - 2048 ∧ 0 < p.γ₁ - p.β
  g1 : p.γ₁ ∈ Proof.MlDsa.Verify.gamma1s

theorem vfacts {p : Params} (hp : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) : VFacts p kf := by
  rcases hp with rfl | rfl | rfl <;> cases kf <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## The precondition -/

section
variable (σ : State)

abbrev vPk : Addr := σ.gpr .a0
abbrev vMu : Addr := σ.gpr .a1
abbrev vSg : Addr := σ.gpr .a2
abbrev vScr : Addr := σ.gpr .a3
abbrev vRows : Addr := σ.gpr .a4
abbrev vRLen : Nat := (σ.gpr .a5).toNat

/-- What verification keeps in `s3`: the rows' pointer if there are rows,
and 0 otherwise. -/
def vSel : Addr := if σ.gpr .a5 = 0 then 0 else σ.gpr .a4

end

/-- `verifyWithRowsContract`, whose rows, if there are any, are 8-byte aligned, as those of a
matrix key are, and not at address 0, which stands for none. -/
def rowsContract (p : Params) (stack : Nat := 0) (kf : KeyForm := .encoded) : Contract isa :=
  { Proof.MlDsa.verifyWithRowsContract p RISCV64.abi stack kf with
    pre := fun s => (Proof.MlDsa.verifyWithRowsContract p RISCV64.abi stack kf).pre s ∧
      (s.gpr .a5 = 0 ∨ (s.gpr .a4).toNat % 8 = 0) ∧ (kf = .matrix → s.gpr .a4 ≠ 0) }

/-- The precondition of `rowsContract` with `STK` bytes of stack. -/
structure VPre (p : Params) (kf : KeyForm) (STK : Nat) (σ : State) : Prop where
  al : σ.sp.toNat % 16 = 0
  stk : STK ≤ σ.sp.toNat
  rd : σ.rd = [reg (vPk σ) p.pkLen, reg (vMu σ) 64, reg (vSg σ) p.sigLen, reg (vRows σ) (vRLen σ)]
  wr : σ.wr = [reg (vScr σ) (scrLen p kf)]
  d_pc : (reg (vPk σ) p.pkLen).Disjoint (reg (vScr σ) (scrLen p kf))
  d_mc : (reg (vMu σ) 64).Disjoint (reg (vScr σ) (scrLen p kf))
  d_sc : (reg (vSg σ) p.sigLen).Disjoint (reg (vScr σ) (scrLen p kf))
  d_cx : (reg (vScr σ) (scrLen p kf)).Disjoint (reg (vRows σ) (vRLen σ))
  b_p : (below σ.sp STK).Disjoint (reg (vPk σ) p.pkLen)
  b_m : (below σ.sp STK).Disjoint (reg (vMu σ) 64)
  b_s : (below σ.sp STK).Disjoint (reg (vSg σ) p.sigLen)
  b_c : (below σ.sp STK).Disjoint (reg (vScr σ) (scrLen p kf))
  b_x : (below σ.sp STK).Disjoint (reg (vRows σ) (vRLen σ))
  f_p : (vPk σ).toNat + p.pkLen ≤ 2 ^ 64
  f_m : (vMu σ).toNat + 64 ≤ 2 ^ 64
  f_s : (vSg σ).toNat + p.sigLen ≤ 2 ^ 64
  f_c : (vScr σ).toNat + scrLen p kf ≤ 2 ^ 64
  f_x : (vRows σ).toNat + vRLen σ ≤ 2 ^ 64
  rows : σ.gpr .a5 = 0 ∨ (vRLen σ = 1024 * (p.k * (p.ℓ + 1)) ∧
    Proof.MlDsa.Rows p ((bytesAt σ.mem (vPk σ) p.pkLen).take 32) (Proof.MlDsa.Verify.t1Hat (bytesAt σ.mem (vPk σ) p.pkLen)) σ.mem (vRows σ))
  al_c : (vScr σ).toNat % 8 = 0
  al_x : σ.gpr .a5 = 0 ∨ (vRows σ).toNat % 8 = 0
  enc : vSel σ = 0 → kf = .encoded

theorem vpre_of {p : Params} {n : Nat} {σ : State}
    (h : (rowsContract p (n + 1) kf).pre σ) : VPre p kf (n + 1) σ := by
  obtain ⟨h, hx, ha4⟩ := h
  sig_pre [Proof.MlDsa.verifyWithRowsContract, Proof.MlDsa.verifyWithRowsSig, Spec.MlDsa.verifySig, RISCV64.abi,
    RISCV64.argRegs, Proof.MlDsa.RowsHeld] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  refine ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18.imp_right fun h => ⟨h.1, .public h.2⟩, h20, hx, fun h0 => ?_⟩
  cases kf with
  | encoded => rfl
  | matrix => rw [vSel, ite_eq_right_of_eq_false _ _ (eq_false (h19 rfl))] at h0; exact absurd h0 (ha4 rfl)

/-- `Verified`, but for a state that satisfies the precondition: the entries, which are verified, need none of the
kernel's. -/
def KernelOk (c : Prog isa) (k : Contract isa) : Prop :=
  (∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ RISCV64.target.abiPreserved s s' ∧ k.post s s') ∧
    ConstantTime isa k.pre k.pub c

/-! ## The buffers -/

/-- `scratch` (0), the stack (1), `pk` (2), `mu` (3) and `sig` (4). -/
def vlay (p : Params) (kf : KeyForm) (STK : Nat) (σ : State) : Lay :=
  ⟨fun i => [vScr σ, σ.sp - BitVec.ofNat 64 STK, vPk σ, vMu σ, vSg σ].getD i 0,
    [scrLen p kf, STK, p.pkLen, 64, p.sigLen]⟩

theorem vlay_sizes (p : Params) (kf : KeyForm) (STK : Nat) (σ : State) :
    (vlay p kf STK σ).sizes = [scrLen p kf, STK, p.pkLen, 64, p.sigLen] := rfl

theorem vlay_size0 (p : Params) (kf : KeyForm) (STK : Nat) (σ : State) : (vlay p kf STK σ).size 0 = scrLen p kf := rfl

/-- The buffers written: `scratch` and the stack. -/
abbrev vWb : List Nat := [0, 1]

theorem vlay_ok {p : Params} {STK : Nat} {σ : State} (hp : VPre p kf STK σ) : OkW (vlay p kf STK σ) vWb := by
  have es : (⟨σ.sp - BitVec.ofNat 64 STK, STK⟩ : Region) = below σ.sp STK := rfl
  refine ⟨fun i hi => ?_, fun i hi j hj hij hw => ?_⟩
  · simp only [vlay, List.length_cons, List.length_nil] at hi
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl
    · exact hp.f_c
    · show (σ.sp - BitVec.ofNat 64 STK).toNat + STK ≤ 2 ^ 64
      have := hp.stk; have := σ.sp.isLt; bv_omega
    · exact hp.f_p
    · exact hp.f_m
    · exact hp.f_s
  · simp only [vlay, List.length_cons, List.length_nil] at hi hj
    simp only [vWb, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega_using [hj] : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Lay.buf, vlay, Lay.size, List.getD_cons_zero, List.getD_cons_succ] <;>
    first | omega | skip
    · rw [es]; exact hp.b_c.symm
    · exact hp.d_pc.symm
    · exact hp.d_mc.symm
    · exact hp.d_sc.symm
    · rw [es]; exact hp.b_c
    · rw [es]; exact hp.b_p
    · rw [es]; exact hp.b_m
    · rw [es]; exact hp.b_s
    · exact hp.d_pc
    · rw [es]; exact hp.b_p.symm
    · exact hp.d_mc
    · rw [es]; exact hp.b_m.symm
    · exact hp.d_sc
    · rw [es]; exact hp.b_s.symm

/-- Decides a fact about offsets in the buffers, for any parameter set with
the facts `hF`. -/
syntax "vsep " term:max (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| vsep $hF) => `(tactic| vsep $hF [])
  | `(tactic| vsep $hF [$ls,*]) => `(tactic| plain_simp_names (
                       have := ($hF).k; have := ($hF).l; have := ($hF).kl; have := ($hF).scr; have := ($hF).pk
                       have := ($hF).sig; have := ($hF).hint; have := ($hF).ct; have := ($hF).lz; have := ($hF).om
                       have := ($hF).w1; have := ($hF).w1l
                       try have := ($hF).scrE (by with_reducible assumption)
                       try dsimp only [$ls,*]
                       try dsimp only [sepB, sepAll, inB, tri, ix, sc, pS, pH, pZ, pC, pT, pT2, pW, pW1, pA, pR, oP, oSS, oSB, oB, oCT]
                       set_option linter.unusedSimpArgs false in
                       simp (config := { decide := true }) only [sepB, sepAll, inB, vlay_sizes, List.getD_cons_zero,
                         List.getD_cons_succ, List.length_cons, List.length_nil, List.all_cons, List.all_nil, tri, ix,
                         Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.and_true, Bool.true_and,
                         true_and, and_true, true_or, or_true, Nat.zero_add, oP, oSS, oSB, oB, oCT, sc, pS, pH, pZ, pC, pT, pT2,
                         pW, pW1, pA, pR, false_or, or_false, decide_eq_true_iff, $ls,*]
                       focus (and_intros; all_omega_arith)))

/-- Decides that a pointer into `scratch` of the layout is 8-byte aligned
(`AlS`), for any parameter set. -/
syntax "valsep" : tactic
macro_rules
  | `(tactic| valsep) => `(tactic| (refine ⟨rfl, ?_⟩ <;>
      (try dsimp only [pS, pH, pZ, pC, pT, pT2, pW, pW1, pA, sc, oP, oSS, oSB, oB, oCT]) <;> omega))

end VG.Proof.MlDsa.RISCV64.Verify
