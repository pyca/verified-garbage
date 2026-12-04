module

public import VerifiedGarbage.Proof.MlKem.Scrubbed
public import VerifiedGarbage.Spec.MlKem.EncapsH
public import VerifiedGarbage.Proof.MlKem.X86_64.DjSel16
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.MlKem.X86_64.NttR.RunA16
import VerifiedGarbage.Proof.MlKem.X86_64.Lit
meta import VerifiedGarbage.Spec.MlKem.EncapsH
public meta import VerifiedGarbage.Proof.MlKem.X86_64.DjSel16
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.MlKem.X86_64.NttR.RunA16
public meta import VerifiedGarbage.Proof.MlKem.X86_64.KgH16CT
public import VerifiedGarbage.Proof.MlKem.X86_64.FragKpke
import VerifiedGarbage.Proof.MlKem.X86_64.KpkeKgV
import VerifiedGarbage.Proof.MlKem.X86_64.KpkeEncV
import VerifiedGarbage.Proof.MlKem.X86_64.KpkeDecV
import VerifiedGarbage.Proof.MlKem.X86_64.NttR.RunA
import VerifiedGarbage.Proof.MlKem.X86_64.NttR.StLit
public import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
meta import VerifiedGarbage.Proof.MlKem.X86_64.FragKpke
meta import VerifiedGarbage.Proof.MlKem.X86_64.KpkeKgV
meta import VerifiedGarbage.Proof.MlKem.X86_64.KpkeEncV
meta import VerifiedGarbage.Proof.MlKem.X86_64.KpkeDecV
meta import VerifiedGarbage.Proof.MlKem.X86_64.NttR.RunA
meta import VerifiedGarbage.Proof.MlKem.X86_64.NttR.StLit
meta import VerifiedGarbage.Proof.Framework.X86_64.InstrBits
public import VerifiedGarbage.Proof.MlKem.X86_64.KgH16CT
public import VerifiedGarbage.Impl.MlKem.X86_64.EncapsHP16
public meta import VerifiedGarbage.Impl.MlKem.X86_64.EncapsHP16
import VerifiedGarbage.Proof.MlKem.X86_64.EkFused16
import VerifiedGarbage.Proof.MlKem.X86_64.EncTop
meta import VerifiedGarbage.Proof.MlKem.X86_64.EkFused16
meta import VerifiedGarbage.Proof.MlKem.X86_64.EncTop
public import VerifiedGarbage.Proof.MlKem.X86_64.Kg16
meta import VerifiedGarbage.Proof.MlKem.X86_64.Kg16
import VerifiedGarbage.Proof.MlKem.X86_64.NttR.Lit
meta import VerifiedGarbage.Proof.MlKem.X86_64.NttR.Lit
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.MlKem.X86_64.DecMulV
meta import VerifiedGarbage.Proof.MlKem.X86_64.Contracts
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
public import VerifiedGarbage.Proof.MlKem.X86_64.KgRow
public import VerifiedGarbage.Proof.MlKem.X86_64.Kg512
meta import VerifiedGarbage.Proof.MlKem.X86_64.Kg512
import VerifiedGarbage.Proof.MlKem.X86_64.DecMulV
meta import VerifiedGarbage.Proof.MlKem.X86_64.KgRow

/-! ### `MlKem.X86_64.KgRowV`, which only this module used -/

section

/-!
# ML-KEM on x86-64: `vg_mlkem768_kpke_keygen_row`, verified

The proof of `KgRow.lean` with AVX2, its constant time (every address is
the entry's pointers plus constants), and its contract implying the shared
one of `Proof/MlKem/KpkeKgRowsContract.lean`.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem

/-- How `M`'s halves of K-PKE key generation keep `ŝ` and `ê`. -/
def kgRep : KMul → KgRep
  | .avx2 => .u32
  | .avx512 => Z.kgRep

theorem kgRow768_ct (M : KMul) :
    ConstantTime isa (kgRowK (kgRep M) 3).pre (kgRowK (kgRep M) 3).pub (M.kgRow kem768) := by
  cases M
  all_goals exact RelCT.constantTime (Q := fun _ _ => True) (RelCT.mono
    (RelCT.taintRegs (τ := X86_64.Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .rsp])
      (fun x y h => X86_64.Taint.agree_ofRegs fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2])
      [] (by taint_decide)) (fun _ _ h => h) fun _ _ _ => trivial)

theorem kgRow768_correct (M : KMul) (s : State) (hp : (kgRowK (kgRep M) 3).pre s) :
    ∃ t s', Exec isa (M.kgRow kem768) s t s' ∧ abiPreserved s s' ∧ (kgRowK (kgRep M) 3).post s s' := by
  have h : WP isa (M.kgRow kem768) s fun s' => gprPreserved s s' ∧ (kgRowK (kgRep M) 3).post s s' := by
    cases M with
    | avx2 => exact KgRow.kgRow_wp PrimsOk.avx2 (by lit_decide) (L := kem768) (.inl rfl) hp
    | avx512 => exact Z.wp_kgRow (by decide) (by decide) hp
  obtain ⟨t, s', he, hg, hq⟩ := h
  exact ⟨t, s', he, abiPreserved_of_ctl (by cases M <;> lit_decide) he hg, hq⟩

end VG.Proof.MlKem.X86_64

end

end

/-! ### `MlKem.X86_64.KgNttV`, which only this module used -/

section

/-!
# ML-KEM on x86-64: `vg_mlkem768_kpke_keygen_ntt`, verified

The proof of `KgNtt.lean` with AVX2, its constant time (every address is
the entry's pointers plus constants), and its contract implying the shared
one of `Proof/MlKem/KpkeKgRowsContract.lean`.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem

theorem kgNtt768_ct (M : KMul) :
    ConstantTime isa (kgNttK (kgRep M) 3).pre (kgNttK (kgRep M) 3).pub (M.kgNtt kem768) := by
  cases M
  all_goals exact RelCT.constantTime (Q := fun _ _ => True) (RelCT.mono
    (RelCT.taintRegs (τ := X86_64.Taint.ofRegs [.rdi, .rsi, .rdx, .rcx, .r8, .rsp])
      (fun x y h => X86_64.Taint.agree_ofRegs fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2])
      [] (by taint_decide)) (fun _ _ h => h) fun _ _ _ => trivial)

theorem kgNtt768_correct (M : KMul) (s : State) (hp : (kgNttK (kgRep M) 3).pre s) :
    ∃ t s', Exec isa (M.kgNtt kem768) s t s' ∧ abiPreserved s s' ∧ (kgNttK (kgRep M) 3).post s s' := by
  have h : WP isa (M.kgNtt kem768) s fun s' => gprPreserved s s' ∧ (kgNttK (kgRep M) 3).post s s' := by
    cases M with
    | avx2 => exact KgNtt.kgNtt_wp PrimsOk.avx2 (by lit_decide) (L := kem768) (.inl rfl) hp
    | avx512 => exact Z.wp_kgNtt (by decide) (by decide) hp
  obtain ⟨t, s', he, hg, hq⟩ := h
  exact ⟨t, s', he, abiPreserved_of_ctl (by cases M <;> lit_decide) he hg, hq⟩

end VG.Proof.MlKem.X86_64

end

end

/-! ### `MlKem.X86_64.KgH16Sel`, which this module and modules that import it used -/

section

/-!
# ML-KEM-768 on x86-64: key generation of each implementation

An implementation `v` with the fragments that absorb `m` blocks of `H`'s
sponge (`Callee4.batchHM16`) runs ML-KEM-768's key generation hashing `ek`
in the rows (`kemKeyGenH16`); any other, `kemKeyGenSel` (`Sel16.lean`).
`kgh_ctl` and `kgh_sp` take the control flow and the stack pointer of the
calls of `vg_mlkem768_kpke_keygen_ntt` and `vg_mlkem768_kpke_keygen_row` from
their proofs (`KgRowsOk`), and of the fragments from theirs (`BatchHMOk16`).
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64

open Lean Elab Tactic in
/-- Fails if the goal mentions the variable `v`, `b` or `p`, or a part that
calls the halves of K-PKE key generation: the kernel evaluates only the
parts that call neither the samplers nor those functions. -/
elab "closedH_in " v:ident b:ident p:ident : tactic => withMainContext do
  let g ← instantiateMVars (← getMainTarget)
  for x in [v, b, p] do
    let e ← elabTerm x none
    if g.containsFVar e.fvarId! then throwError "the goal mentions {e}"
  let calls := [``Impl.MlKem.X86_64.kemKeyGenH16, ``Impl.MlKem.X86_64.KeyGenH16.rows,
    ``Impl.MlKem.X86_64.KeyGenH16.nttAt, ``Impl.MlKem.X86_64.KeyGenH16.rowAt,
    ``Impl.MlKem.X86_64.Kem.kgNttAt, ``Impl.MlKem.X86_64.Kem.kgRowAt,
    ``Impl.MlKem.X86_64.KpkeKgRows.kgNtt, ``Impl.MlKem.X86_64.KpkeKgRows.kgRow,
    ``Impl.MlKem.X86_64.KMul.kgNtt, ``Impl.MlKem.X86_64.KMul.kgRow]
  if (g.find? fun e => e.isConst && calls.contains e.constName!).isSome then
    throwError "the goal calls the halves of K-PKE key generation"

/-- `ctlOk` of key generation hashing `ek` in the rows, of the implementation
`v` with the fragments `b` (`B`) and `p` (`P`), calling the halves of K-PKE
key generation (`hR : KgRowsOk L`). -/
tactic_template "kgh_ctl " v:ident b:ident p:ident B:ident P:ident hR:ident : tactic =>
  `(tactic| repeat' (first
    | with_reducible exact batchH_call_ctl (hashBlocks_batch $v $B (by decide))
    | with_reducible exact ($P).ctl
    | with_reducible exact ($hR).ntt.ctl | with_reducible exact ($hR).row.ctl
    | (closedH_in $v $b $p; decide +kernel) | (code_whnf; closedH_in $v $b $p; decide +kernel)
    | with_reducible exact ($v).prfs_ctl _ _ _ _ | with_reducible exact ($v).arith.cbd16.ctl
    | (code_whnf; with_reducible apply ctlOk_seq) | (code_whnf; with_reducible apply ctlOk_ite)
    | (code_whnf; with_reducible apply ctlOk_call)))

/-- That key generation hashing `ek` in the rows never writes the stack pointer. -/
tactic_template "kgh_sp " v:ident b:ident p:ident B:ident P:ident hR:ident : tactic =>
  `(tactic| repeat' (first
    | with_reducible exact batchH_call_sp (hashBlocks_batch $v $B (by decide))
    | with_reducible exact ($P).sp
    | with_reducible exact ($hR).ntt.sp | with_reducible exact ($hR).row.sp
    | (closedH_in $v $b $p; exact Code.all_of_spTest (by decide +kernel))
    | (code_whnf; closedH_in $v $b $p; exact Code.all_of_spTest (by decide +kernel))
    | with_reducible exact ($v).prfs_sp _ _ _ _ | with_reducible exact ($v).arith.cbd16.sp
    | (code_whnf; with_reducible apply all_seq) | (code_whnf; with_reducible apply all_ite)
    | (code_whnf; with_reducible apply all_call)))

open KeyGenH in
theorem keyGenHSel_verified (v : Sample4Impl) {V : KgRep} (hR : KgRowsOk V kem768w.L v.callee.mul) (WH : KgH16Wf kem768w) (T : KgH16T kem768w)
    (hK : KpkeOk kem768w.L) (W16 : KeyGen16.Kg16Wf kem768w) (W : KeyGen.KgWf kem768w.L) {k : Contract isa}
    (hk : (keyGenK kem768w.L).Implies k)
    (hctlH : ∀ (b : Nat → Prog isa) (p : Prog isa), (∀ m ≤ 3, BatchHMOk16 m (b m)) →
      BatchPOk16 p →
      ctlOk (kemKeyGenH16 kem768w v.callee b p) = true)
    (hctl16 : ∀ n c, S16Ok c → ctlOk (kemKeyGen16 kem768w v.callee (n, c)) = true)
    (hctl : ctlOk (kemKeyGen kem768w.L v.callee) = true) :
    Verified X86_64.target (kemKeyGenHSel v.callee) k := by
  unfold kemKeyGenHSel
  match hb : v.callee.batchHM16, hpb : v.callee.batchP16 with
  | some b, some p =>
    exact Verified.of_correct (kemKeyGenH16_correct v hR WH hb hpb (hctlH b p (v.batchHM16 b hb) (v.batchP16 p hpb)))
      (kemKeyGenH16_ct v hR WH T hb hpb) hk
  | none, _ => exact keyGenSel_verified (n := kem768w.L.scr) (Nat.le_refl _) hK v W16 W hk hctl16 hctl
  | some _, none => exact keyGenSel_verified (n := kem768w.L.scr) (Nat.le_refl _) hK v W16 W hk hctl16 hctl

/-- No instruction of `kemKeyGenHSel c` writes the stack pointer, if none of
the functions it may run does. -/
theorem keyGenHSel_sp (v : Sample4Impl) {q : Instr → Bool}
    (hH : ∀ (b : Nat → Prog isa) (p : Prog isa), (∀ m ≤ 3, BatchHMOk16 m (b m)) →
      BatchPOk16 p →
      (kemKeyGenH16 kem768w v.callee b p).all q = true)
    (h : (kemKeyGenSel kem768w v.callee).all q = true) : (kemKeyGenHSel v.callee).all q = true := by
  unfold kemKeyGenHSel
  match hb : v.callee.batchHM16, hpb : v.callee.batchP16 with
  | some b, some p => exact hH b p (v.batchHM16 b hb) (v.batchP16 p hpb)
  | none, _ => exact h
  | some _, none => exact h

end VG.Proof.MlKem.X86_64

end

end

/-! ### `MlKem.X86_64.EcP16`, which this module and modules that import it used -/

section

/-!
# ML-KEM-768 on x86-64: encapsulation with `H(ek)` given, `PRF₂` in the matrix's fragments

`kemEncapsHP16 K c p` (`Impl/MlKem/X86_64/EncapsHP16.lean`) is
`kemEncapsH16` but for K-PKE.Encrypt's matrix and noise
(`EncapsHP16.encrypt`): before the fragment of row `i` (`FP i`), `ρ` is at
`SB`, the first `3 i` entries of `Â` are sampled (`MatB16`), and the
polynomials `dnL i` of `y ‖ e₁ ‖ e₂`. The fragment copies `r` to the
samplers' working space, writes the seeds, and inlines `p (pf i) (pn i)`,
which meets `samplePK (pf i)` (`BatchPOk16`): three entries of `Â`,
and `PRF₂(r, pf i + j)` for `j < pn i` at `PO + 128 j`, from which `cbdP i j`
samples polynomial `pf i + j` (`FM`). The first two rows at once (`pair`) end
as the second's fragment does (`pair_ok`). After the three rows, every entry and
every polynomial is sampled, and K-PKE.Encrypt's tail runs as for
`kemEncapsH16` (`Enc16.tail_okT`) if every `SampleNTT` succeeded:
`kemEncapsHP16_correct`. The layout's checks (`EcP16Wf`) are evaluated for
ML-KEM-768.

Constant time (`kemEncapsHP16_ct`): every piece but the fragments and the
branch on their results leaks only the pointers; the fragments sample from
the seeds of `ρ` (`sampleHAtP16_tr`), and the branch tests `r15`, which only
`ρ` decides. `r` flows only to fixed addresses.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem
open VG.Spec.Sha3 (bytesAt)

namespace EncP16

open Encaps (ecR ecW ecB ecB_bases eckChk EcWfB ecC ecCA EC ECK ecEk ecMs ecG EIn.any)
open Enc (EIn inKeep rhoE)
open VG.Impl.MlKem.X86_64.Top16 (aP rP)
open VG.Impl.MlKem.X86_64.EncapsHP16 (pf pn cbdP frag)

variable (K : Kem16)

/-- `r` in the samplers' working space. -/
abbrev psP : Ptr := sc (K.oW + Sample4.oPS)
/-- Output `j` of `PRF₂` of the fragment. -/
abbrev poP (j : Nat) : Ptr := sc (K.oW + Sample4.oPO + 128 * j)

/-- The polynomials of `y ‖ e₁ ‖ e₂` the fragments before row `i ≤ 3` sampled:
1 to `3 i` before the last row, and all seven after it. -/
def dnL (i : Nat) : List Nat := if i < 3 then (List.range (3 * i)).map (· + 1) else List.range 7

/-- ... and the first `j` of row `i`. -/
def dl (i j : Nat) : List Nat := dnL i ++ (List.range j).map (pf i + ·)

/-! ## The checks of the layout -/

/-- A piece writing `ws` keeps the inputs, `ρ` at `SB`, the first `e` entries
of `Â` and the polynomials `ns` of `y ‖ e₁ ‖ e₂`. -/
def pkeep (ws : List (Ptr × Nat)) (e : Nat) (ns : List Nat) : Bool :=
  inKeep K.L (ecB K.L) (eckChk K.L) (.r14, 0) ws && keepB (ecB K.L) ws (sc oSB) 32 &&
    ((List.range e).all fun e' => keepB (ecB K.L) ws (aP K e') 512) &&
    ns.all fun N => keepB (ecB K.L) ws (rP K N) 512

/-- The copy of `r` of row `i`. -/
def psChk (i : Nat) : Bool :=
  copyChk (ecB K.L) (ecW K.L) (psP K) sigP 32 && pkeep K [(psP K, 32)] (3 * i) (dnL i)

/-- The seeds of row `i`. -/
def sdChk (i : Nat) : Bool :=
  (List.range 4).all fun J => seedsChk (ecB K.L) (ecW K.L) J && pkeep K (seedW J) (3 * i) (dnL i) &&
    keepB (ecB K.L) (seedW J) (psP K) 32

/-- The fragment of row `i`. -/
def smChk (i : Nat) : Bool :=
  s4_16Chk (ecB K.L) (ecW K.L) (K.oA + 512 * (3 * i)) K.oW &&
    pkeep K [(sc (K.oA + 512 * (3 * i)), 2048), (sc K.oW, 8192)] (3 * i) (dnL i)

/-- Polynomial `pf i + j`, from output `j`. -/
def cbChk (i j : Nat) : Bool :=
  twoChk (ecB K.L) (ecW K.L) (poP K j) 128 (rP K (pf i + j)) 512 &&
    pkeep K [(rP K (pf i + j), 512)] (3 * i + 3) (dl i j) &&
    (List.range 3).all fun j' => keepB (ecB K.L) [(rP K (pf i + j), 512)] (poP K j') 128

/-- The polynomials 1 to `c`. -/
def pl (c : Nat) : List Nat := (List.range c).map (1 + ·)

/-- A piece of the first two rows' samples at once, writing `ws`, keeps the inputs, the eight seeds, the first
`e` entries and the polynomials 1 to `c`. -/
def qkeep (ws : List (Ptr × Nat)) (e c : Nat) : Bool :=
  pkeep K ws e (pl c) && (List.range 8).all fun k => keepB (ecB K.L) ws (sc (34 * k)) 34

/-- The output of `PRF₂` that polynomial `1 + j` is sampled from. -/
abbrev pqP (j : Nat) : Ptr := sc (K.oW + 8192 * (j / 3) + (Sample4.oBuf + 504 * 3 + 168 * (j % 3)))

/-- The working spaces of the two groups of three seeds. -/
abbrev wA : Ptr := sc K.oW
abbrev wB : Ptr := sc (K.oW + 8192)

/-- Polynomial `1 + j` of the first two rows. -/
def cqChk (j : Nat) : Bool :=
  twoChk (ecB K.L) (ecW K.L) (pqP K j) 128 (rP K (1 + j)) 512 && qkeep K [(rP K (1 + j), 512)] 0 j &&
    (keepB (ecB K.L) [(rP K (1 + j), 512)] (wA K) 4384 && keepB (ecB K.L) [(rP K (1 + j), 512)] (wB K) 4384)

/-- The first two rows at once. -/
structure PairWf : Prop where
  sd : ∀ k < 8, seedsChk (ecB K.L) (ecW K.L) k = true
  sk : pkeep K [(sc 0, 272)] 0 [] = true
  a : s4_16Chk (ecB K.L) (ecW K.L) K.oA K.oW = true
  b : s4_16Chk (ecB K.L) (ecW K.L) (K.oA + 1536) (K.oW + 8192) 102 = true
  ak : qkeep K (halfW K.oA K.oW) 0 6 = true
  bk : qkeep K (halfW (K.oA + 1536) (K.oW + 8192)) 3 6 = true
  aB : keepB (ecB K.L) (halfW K.oA K.oW) (wB K) 4384 = true
  bA : keepB (ecB K.L) (halfW (K.oA + 1536) (K.oW + 8192)) (wA K) 4384 = true
  q : sqPChk (ecB K.L) (ecW K.L) K.oW (oG + 32) = true
  qk : qkeep K (sqW K.oW) 0 0 = true
  c : ∀ j < 6, cqChk K j = true

/-- What the matrix and the noise need of the layout, evaluated for ML-KEM-768. -/
structure EcP16Wf : Prop extends Encaps16.Ec16Wf K where
  k3 : K.L.k = 3
  ps : ∀ i < 3, psChk K i = true
  sd : ∀ i < 3, sdChk K i = true
  sm : ∀ i < 3, smChk K i = true
  cb : ∀ i < 3, ∀ j < pn i, cbChk K i j = true
  fK : pkeep K [] 9 (dnL 3) = true
  pr : PairWf K
  rT : ∃ h, (taint.check (X86_64.Taint.ofRegs [.rbx, .rbp, .r12, .r13, .r14]) (copy (sc oSB) (.r14, 0 + 384 * K.L.k) 32)
    h).isSome = true
  psT : ∃ h, (taint.check (X86_64.Taint.ofRegs [.rbx, .rbp, .r12, .r13, .r14]) (copy (psP K) sigP 32)
    h).isSome = true

variable {K}

theorem pn_spec : ∀ i < 3, pn i ≤ 3 ∧ pf i + 3 ≤ 256 ∧ pf i + pn i ≤ 7 ∧
    (∀ N ∈ dnL (i + 1), N ∈ dl i (pn i)) ∧ ∀ j < pn i, pf i + j ∉ dl i j := by
  decide

theorem dl_succ (i j : Nat) : dl i (j + 1) = dl i j ++ [pf i + j] := by
  simp only [dl, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.append_assoc]

theorem dnL_three : ∀ N < 7, N ∈ dnL 3 := by decide

theorem seed_idx {i J : Nat} (hJ : J < 4) :
    (if J = 3 then i + 1 else i) = (3 * i + J) / 3 ∧ (if J = 3 then 0 else J) = (3 * i + J) % 3 := by
  rcases (by omega_using [hJ] : J = 0 ∨ J = 1 ∨ J = 2 ∨ J = 3) with rfl | rfl | rfl | rfl <;> simp <;> omega_using []

/-! ## Before each row -/

section
variable (W : EcWfB K.L) (σ : State)

/-- The inputs, from a run from `σ`. -/
abbrev EI (s : State) : Prop := EIn K.L (ecC W σ) (.r14, 0) (ecEk K.L σ) (ecMs σ) (ecG K.L σ).2 s

/-- `ρ` of the key. -/
abbrev ρE (K : Kem16) (σ : State) : List Byte := rhoE K.L (ecEk K.L σ)

/-- Before the fragment of row `i`. -/
structure FP (i : Nat) (s : State) : Prop where
  ei : EI W σ s
  sb : bytesAt s.mem (pa s (sc oSB)) 32 = ρE K σ
  mat : MatB16 K.L.k K.oA (ρE K σ) (3 * i) s
  rr : ∀ N ∈ dnL i, PolyIsW 16 s.mem (pa s (rP K N)) (cbd (ecG K.L σ).2 N)

/-- After the copy of `r` and the first `J` seeds of row `i`. -/
structure FS (i J : Nat) (s : State) : Prop where
  fp : FP W σ i s
  ps : bytesAt s.mem (pa s (psP K)) 32 = (ecG K.L σ).2
  sd : SeedsIs (ρE K σ) K.L.k (3 * i) J s

/-- After the fragment of row `i` and the first `j` of its polynomials. -/
structure FM (i j : Nat) (s : State) : Prop where
  ei : EI W σ s
  sb : bytesAt s.mem (pa s (sc oSB)) 32 = ρE K σ
  mat : MatB16 K.L.k K.oA (ρE K σ) (3 * i + 3) s
  rr : ∀ N ∈ dl i j, PolyIsW 16 s.mem (pa s (rP K N)) (cbd (ecG K.L σ).2 N)
  po : ∀ j' < pn i, bytesAt s.mem (pa s (poP K j')) 128 = prf 2 (ecG K.L σ).2 (BitVec.ofNat 8 (pf i + j'))

end

section
variable {W : EcWfB K.L} {σ : State}

theorem pkeep_spec {ws : List (Ptr × Nat)} {e : Nat} {ns : List Nat} (hc : pkeep K ws e ns = true) :
    inKeep K.L (ecB K.L) (eckChk K.L) (.r14, 0) ws = true ∧ keepB (ecB K.L) ws (sc oSB) 32 = true ∧
      (∀ e' < e, keepB (ecB K.L) ws (aP K e') 512 = true) ∧ ∀ N ∈ ns, keepB (ecB K.L) ws (rP K N) 512 = true := by
  simp only [pkeep, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩

/-- A piece writing `ws` and keeping `r15` keeps `FP`. -/
theorem FP.keep {i : Nat} {s s' : State} (h : FP W σ i s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws)
    (h15 : s'.gpr .r15 = s.gpr .r15) (hc : pkeep K ws (3 * i) (dnL i) = true) : FP W σ i s' := by
  obtain ⟨hE, hS, hA, hR⟩ := pkeep_spec hc
  have L₀ := (ecC W σ).lay h.ei.out
  exact ⟨h.ei.keep hP hE, by rw [L₀.keepBytes hP hS]; exact h.sb,
    ⟨by rw [h15]; exact h.mat.r15, fun e he f hf => L₀.keepPoly16 hP (hA e he) (h.mat.mat e he f hf)⟩,
    fun N hN => L₀.keepPoly16 hP (hR N hN) (h.rr N hN)⟩

end

/-! ## The first two rows at once -/

open S8 (Sq3 PO) in
section

/-- With the eight seeds written, the first `e` entries and the polynomials 1 to `c`. -/
structure FQ (W : EcWfB K.L) (σ : State) (e c : Nat) (s : State) : Prop where
  ei : EI W σ s
  sd : SeedsIs (ρE K σ) 3 0 8 s
  mat : MatB16 K.L.k K.oA (ρE K σ) e s
  rr : ∀ N ∈ pl c, PolyIsW 16 s.mem (pa s (rP K N)) (cbd (ecG K.L σ).2 N)

/-- The seeds of the two groups. -/
abbrev sB (K : Kem16) (σ : State) (e k : Nat) : List Byte := sd4 (ρE K σ) 3 e k

theorem rhoE_length (W : EcWfB K.L) {σ s : State} {e c : Nat} (h : FQ W σ e c s) : (ρE K σ).length = 32 := by
  rw [← h.sd.sb]; simp only [bytesAt, List.length_map, List.length_range]

theorem sd4_length {ρ : List Byte} (h : ρ.length = 32) (n e k : Nat) : (sd4 ρ n e k).length = 34 := by
  simp only [matSeed, List.length_append, h, List.length_cons, List.length_nil]

variable {W : EcWfB K.L} {σ : State}

theorem FQ.lay {e c : Nat} {s : State} (h : FQ W σ e c s) : Lay (ecR K.L) (ecW K.L) s := (ecC W σ).lay h.ei.out

/-- A piece writing `ws` and keeping `r15` keeps `FQ`. -/
theorem FQ.keep {e c e' c' : Nat} {s s' : State} (h : FQ W σ e c s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws)
    (h15 : s'.gpr .r15 = s.gpr .r15) (hc : qkeep K ws e' c' = true) (he : e ≤ e') (hcc : c ≤ c') : FQ W σ e c s' := by
  simp only [qkeep, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨hE, hS, hA, hR⟩ := pkeep_spec hc.1
  have L₀ := h.lay
  exact ⟨h.ei.keep hP hE, ⟨by rw [L₀.keepBytes hP hS]; exact h.sd.sb, fun k hk => by
      rw [L₀.keepBytes hP (hc.2 k hk)]; exact h.sd.seeds k hk⟩,
    ⟨by rw [h15]; exact h.mat.r15, fun e he' f hf => L₀.keepPoly16 hP (hA e (Nat.lt_of_lt_of_le he' he)) (h.mat.mat e he' f hf)⟩,
    fun N hN => L₀.keepPoly16 hP (hR N (by
      simp only [pl, List.mem_map, List.mem_range] at hN ⊢
      obtain ⟨j, hj, e⟩ := hN; exact ⟨j, Nat.lt_of_lt_of_le hj hcc, e⟩)) (h.rr N hN)⟩

theorem FQ.seed {e c : Nat} {s : State} (h : FQ W σ e c s) {b : Nat} (hb : b + 4 ≤ 8) :
    ∀ k < 4, seed4 s.mem (pa s (sc (34 * b))) k = sB K σ b k := fun k hk => by
  unfold seed4
  rw [pa, off_add, show 34 * b + 34 * k = 34 * (b + k) by omega_using []]
  have := h.sd.seeds (b + k) (by omega_using [hb, hk])
  rwa [Nat.zero_add] at this

/-- With the two groups' states, after `n` squeezes. -/
structure FR (W : EcWfB K.L) (σ : State) (n c : Nat) (s : State) : Prop where
  q : FQ W σ 0 c s
  a : Sq3 s.mem (pa s (wA K)) (sB K σ 0) n
  b : Sq3 s.mem (pa s (wB K)) (sB K σ 3) n

/-- With the outputs of `PRF₂` too. -/
structure FT (W : EcWfB K.L) (σ : State) (c : Nat) (s : State) : Prop extends FR W σ 3 c s where
  pA : PO s.mem (pa s (wA K)) (ecG K.L σ).2 1 3
  pB : PO s.mem (pa s (wB K)) (ecG K.L σ).2 4 3

theorem Lay.keepPO {rbs wbs : List (Reg × Nat)} {s s' : State} (L : Lay rbs wbs s) {ws : List (Ptr × Nat)} (hP : PPostB s s' ws) {p : Ptr}
    (hc : keepB (rbs ++ wbs) ws p 4384 = true) {sg : List Byte} {N : Nat} (h : PO s.mem (pa s p) sg N 3) :
    PO s'.mem (pa s' p) sg N 3 := by
  rw [hP.pa (keepB_cs hc)]
  exact h.frame (Nat.le_refl _) hP.frame fun r hr => (L.fdisj hc r hr).sub_left (Offset.sub_base _ (by decide))

variable (V : EcP16Wf K)
include V

theorem seedsQ_ok {s : State} (h : FP V.toEcWfB σ 0 s) :
    WP isa (seqR (fun k => seedAt k (k / 3) (k % 3)) 0 8) s (FQ V.toEcWfB σ 0 0) := by
  have L₀ := (ecC V.toEcWfB σ).lay h.ei.out
  have := seeds_ok (n := 3) (e := 0) (ecB_bases K.L) V.pr.sd (by decide) L₀ h.sb
  simp only [Nat.zero_add] at this
  refine WP.mono this fun s' ⟨hP, hS⟩ => ?_
  have k := h.keep hP.b (hP.cs .r15 (by decide)) V.pr.sk
  exact ⟨k.ei, hS.sd, k.mat, fun _ h => absurd h (by simp [pl])⟩

theorem startQA_ok {s : State} (h : FQ V.toEcWfB σ 0 0 s) : WP isa (start16 0 K.oA K.oW) s fun s' =>
    FQ V.toEcWfB σ 0 0 s' ∧ Sq3 s'.mem (pa s' (wA K)) (sB K σ 0) 0 :=
  WP.mono (start16_ok (by decide) (S4H16.of h.lay V.pr.a) (h.seed (b := 0) (by decide))) fun _ ⟨hP, q⟩ =>
    ⟨h.keep hP.b (hP.cs .r15 (by decide)) V.pr.ak (Nat.le_refl _) (Nat.zero_le _), q.three⟩

theorem startQB_ok {s : State} (h : FQ V.toEcWfB σ 0 0 s) (q : Sq3 s.mem (pa s (wA K)) (sB K σ 0) 0) :
    WP isa (start16 102 (K.oA + 1536) (K.oW + 8192)) s (FR V.toEcWfB σ 0 0) :=
  WP.mono (start16_ok (by decide) (S4H16.of h.lay V.pr.b) (h.seed (b := 3) (by decide))) fun _ ⟨hP, q'⟩ =>
    ⟨h.keep hP.b (hP.cs .r15 (by decide)) V.pr.bk (Nat.zero_le _) (Nat.zero_le _),
      h.lay.keepSq hP.b V.pr.bA (by decide) (by decide) q, q'.three⟩

theorem squeezeQ_ok {s : State} (h : FR V.toEcWfB σ 0 0 s) : WP isa (squeezeP16 K.oW (oG + 32)) s (FT V.toEcWfB σ 0) :=
  have hl := sd4_length (rhoE_length V.toEcWfB h.q) 3
  WP.mono (squeezeP16_ok (.of h.q.lay V.pr.q) (hl 0) (hl 3) h.a h.b) fun _ ⟨hP, q, p⟩ => by
    rw [show bytesAt s.mem (pa s (sc (oG + 32))) 32 = _ from h.q.ei.r] at p
    exact ⟨⟨h.q.keep hP.b (hP.cs .r15 (by decide)) V.pr.qk (Nat.le_refl _) (Nat.le_refl _), q.1, q.2⟩, p.1, p.2⟩

theorem cbdQ_ok {A : Arith} (hA : ArithOk A) {j : Nat} (hj : j < 6) {s : State} (h : FT V.toEcWfB σ j s) :
    WP isa (EncapsHP16.cbd8 K A j) s (FT V.toEcWfB σ (j + 1)) := by
  have hc := V.pr.c j hj
  simp only [cqChk, Bool.and_eq_true] at hc
  obtain ⟨⟨hcb, hk⟩, kA, kB⟩ := hc
  have L₀ := h.q.lay
  refine WP.mono (cbd2_16At_okL hA L₀ rbx_na hcb) fun s' ⟨hP, hp⟩ => ?_
  have k := h.q.keep hP.b (hP.cs .r15 (by decide)) hk (Nat.le_refl _) (Nat.le_refl _)
  refine ⟨⟨⟨k.ei, k.sd, k.mat, fun N hN => ?_⟩, L₀.keepSq hP.b kA (by decide) (by decide) h.a,
    L₀.keepSq hP.b kB (by decide) (by decide) h.b⟩, Lay.keepPO L₀ hP.b kA h.pA, Lay.keepPO L₀ hP.b kB h.pB⟩
  rw [pl, List.range_succ, List.map_append, List.mem_append, List.map_singleton, List.mem_singleton] at hN
  rcases hN with hN' | rfl
  · exact k.rr N hN'
  · have e : bytesAt s.mem (pa s (pqP K j)) 128 = prf 2 (ecG K.L σ).2 (BitVec.ofNat 8 (1 + j)) := by
      rcases (by omega_using [hj] : j < 3 ∨ 3 ≤ j ∧ j - 3 < 3) with h3 | ⟨h3, h3'⟩
      · have := h.pA j h3
        rw [pa, off_add] at this
        rwa [pqP, Nat.div_eq_of_lt h3, Nat.mod_eq_of_lt h3, Nat.mul_zero, Nat.add_zero]
      · have := h.pB (j - 3) h3'
        rw [pa, off_add, show 4 + (j - 3) = 1 + j by omega_using [h3]] at this
        rwa [pqP, show j / 3 = 1 by omega_using [h3, hj], show j % 3 = j - 3 by omega_using [h3, hj], Nat.mul_one]
    rw [e, ← hP.pa rbx_cs] at hp; exact hp

theorem finQA_ok {s : State} (h : FT V.toEcWfB σ 6 s) : WP isa (fin3At 0 K.oA K.oW) s fun s' =>
    FQ V.toEcWfB σ 3 6 s' ∧ Sq3 s'.mem (pa s' (wB K)) (sB K σ 3) 3 := by
  have hB := h.q.seed (b := 0) (by decide)
  have hc := V.pr.ak
  simp only [qkeep, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨hE, hS, hA, hR⟩ := pkeep_spec hc.1
  have L₀ := h.q.lay
  refine WP.mono (fin3At_ok (by decide) (S4H16.of L₀ V.pr.a) hB h.a) fun s' hP => ⟨⟨h.q.ei.keep hP.b hE,
    ⟨by rw [L₀.keepBytes hP.b hS]; exact h.q.sd.sb, fun k hk => by rw [L₀.keepBytes hP.b (hc.2 k hk)]; exact h.q.sd.seeds k hk⟩,
    EkF16.MatB16.three (K := K) h.q.mat L₀ hP.b hA (by rw [V.k3]; exact hP.r15) (by rw [V.k3]; exact hP.res),
    fun N hN => L₀.keepPoly16 hP.b (hR N hN) (h.q.rr N hN)⟩, L₀.keepSq hP.b V.pr.aB (by decide) (by decide) h.b⟩

theorem finQB_ok {s : State} (h : FQ V.toEcWfB σ 3 6 s) (q : Sq3 s.mem (pa s (wB K)) (sB K σ 3) 3) :
    WP isa (fin3At 102 (K.oA + 1536) (K.oW + 8192)) s (FP V.toEcWfB σ 2) := by
  have hB := h.seed (b := 3) (by decide)
  have hc := V.pr.bk
  simp only [qkeep, Bool.and_eq_true] at hc
  obtain ⟨hE, hS, hA, hR⟩ := pkeep_spec hc.1
  have L₀ := h.lay
  exact WP.mono (fin3At_ok (by decide) (S4H16.of L₀ V.pr.b) hB q) fun s' hP => ⟨h.ei.keep hP.b hE,
    by rw [L₀.keepBytes hP.b hS]; exact h.sd.sb,
    EkF16.MatB16.three (K := K) h.mat L₀ hP.b hA (by rw [V.k3]; exact hP.r15) (by rw [V.k3]; exact hP.res),
    fun N hN => L₀.keepPoly16 hP.b (hR N hN) (h.rr N hN)⟩

theorem pair_ok {A : Arith} (hA : ArithOk A) {s : State} (h : FP V.toEcWfB σ 0 s) :
    WP isa (EncapsHP16.pair K A) s (FP V.toEcWfB σ 2) := by
  unfold EncapsHP16.pair
  refine WP.seq (WP.mono (seedsQ_ok V h) fun s₁ h₁ => WP.seq (WP.mono (startQA_ok V h₁) fun s₂ h₂ =>
    WP.seq (WP.mono (startQB_ok V h₂.1 h₂.2) fun s₃ h₃ => WP.seq (WP.mono (squeezeQ_ok V h₃) fun s₄ h₄ => WP.seq
      (WP.mono (seqR_ok (I := FT V.toEcWfB σ) 6 0 (fun j _ hj s hs => cbdQ_ok V hA (by omega_using [hj]) hs) s₄ h₄)
        fun s₅ h₅ => WP.seq (WP.mono (finQA_ok V h₅) fun s₆ h₆ => finQB_ok V h₆.1 h₆.2))))))

end

/-! ## A row -/

section
variable (V : EcP16Wf K) {σ : State}
include V

theorem ps_ok {i : Nat} (hi : i < 3) {s : State} (h : FP V.toEcWfB σ i s) :
    WP isa (copy (psP K) (sc (oG + 32)) 32) s (FS V.toEcWfB σ i 0) := by
  have hc := V.ps i hi
  simp only [psChk, Bool.and_eq_true] at hc
  have L₀ := (ecC V.toEcWfB σ).lay h.ei.out
  refine WP.mono (copy_okL L₀ (dst := psP K) (src := sigP) (n := 32) (by decide) hc.1) fun s' ⟨hP, hb⟩ => ?_
  have f := h.keep hP.b (hP.cs .r15 (by decide)) hc.2
  exact ⟨f, by rw [hP.pa rbx_cs, hb, h.ei.r], ⟨f.sb, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩

theorem seedP_ok {i : Nat} (hi : i < 3) {J : Nat} (hJ : J < 4) {s : State} (h : FS V.toEcWfB σ i J s) :
    WP isa (seedAt J ((3 * i + J) / K.L.k) ((3 * i + J) % K.L.k)) s (FS V.toEcWfB σ i (J + 1)) := by
  have hsd := V.sd i hi
  simp only [sdChk, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hsd
  obtain ⟨⟨hs, hk⟩, hB⟩ := hsd J hJ
  have L₀ := (ecC V.toEcWfB σ).lay h.fp.ei.out
  refine WP.mono (seed_step L₀ (ecB_bases K.L) (by omega_using [hi, hJ]) hs h.sd) fun s' ⟨hP, hS⟩ =>
    ⟨h.fp.keep hP.b (hP.cs .r15 (by decide)) hk, ?_, hS⟩
  rw [L₀.keepBytes hP.b hB]; exact h.ps

/-- Seed `J` of row `i`, as `frag` writes it. -/
theorem seedP_ok' {i : Nat} (hi : i < 3) {J : Nat} (hJ : J < 4) {s : State} (h : FS V.toEcWfB σ i J s) :
    WP isa (seedAt J (if J = 3 then i + 1 else i) (if J = 3 then 0 else J)) s (FS V.toEcWfB σ i (J + 1)) := by
  have := seedP_ok V hi hJ h
  rw [V.k3] at this
  rcases (by omega_using [hJ] : J = 0 ∨ J = 1 ∨ J = 2 ∨ J = 3) with rfl | rfl | rfl | rfl
  · rwa [show (3 * i + 0) / 3 = i by omega_using [], show (3 * i + 0) % 3 = 0 by omega_using []] at this
  · rwa [show (3 * i + 1) / 3 = i by omega_using [], show (3 * i + 1) % 3 = 1 by omega_using []] at this
  · rwa [show (3 * i + 2) / 3 = i by omega_using [], show (3 * i + 2) % 3 = 2 by omega_using []] at this
  · rwa [show (3 * i + 3) / 3 = i + 1 by omega_using [], show (3 * i + 3) % 3 = 0 by omega_using []] at this

theorem sampP_ok (v : Sample4Impl) {p : Prog isa} (hpb : v.callee.batchP16 = some p) {i : Nat}
    (hi : i < 3) {s : State} (h : FS V.toEcWfB σ i 4 s) :
    WP isa (Encaps.samplePAt v.callee.prfName p (pf i) (aP K (3 * i)) (sc K.oW)) s (FM V.toEcWfB σ i 0) := by
  obtain ⟨hp3, hU, _⟩ := pn_spec i hi
  have hsm := V.sm i hi
  simp only [smChk, Bool.and_eq_true] at hsm
  obtain ⟨hE, hS, hA, hR⟩ := pkeep_spec hsm.2
  have L₀ := (ecC V.toEcWfB σ).lay h.fp.ei.out
  refine WP.mono (samplePAt_ok (v.batchP16 p hpb) hU hp3 (SHH16.of L₀ hsm.1)) fun s' h' => ?_
  refine ⟨h.fp.ei.keep h'.b hE, by rw [L₀.keepBytes h'.b hS]; exact h.fp.sb, ?_, fun N hN => ?_, fun j hj => ?_⟩
  · refine EkF16.MatB16.three (K := K) h.fp.mat L₀ h'.b hA ?_ fun t ht f hf => ?_
    · rw [h'.r15, all3_16, range_all_congr fun k hk => congrArg (fun B => (sampleNTT minIterations B).isSome)
        (seed4_eq h.sd (k := k) (by omega_using [hk]))]
    · have := h'.res t ht f (by rw [seed4_eq h.sd (by omega_using [ht])]; exact hf)
      rwa [poly4W, pBytes_true, pa, off_add] at this
  · have hN' : N ∈ dnL i := by simpa [dl] using hN
    exact L₀.keepPoly16 h'.b (hR N hN') (h.fp.rr N hN')
  · have e := h'.pout j hj
    rw [KeyGenH.pa_off, KeyGenH.pa_off, h.ps] at e
    rw [h'.b.pa rbx_bases, poP, Nat.add_assoc]; exact e

theorem cbdP_ok {A : Arith} (hA : ArithOk A) {i : Nat} (hi : i < 3) {j : Nat} (hj : j < pn i) {s : State}
    (h : FM V.toEcWfB σ i j s) : WP isa (cbdP K A i j) s (FM V.toEcWfB σ i (j + 1)) := by
  obtain ⟨hp3, _⟩ := pn_spec i hi
  have hc := V.cb i hi j hj
  simp only [cbChk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨hcb, hk⟩, hkp⟩ := hc
  obtain ⟨hE, hS, hAk, hR⟩ := pkeep_spec hk
  have L₀ := (ecC V.toEcWfB σ).lay h.ei.out
  refine WP.mono (cbd2_16At_okL hA L₀ rbx_na hcb) fun s' ⟨hP, hp'⟩ => ?_
  refine ⟨h.ei.keep hP.b hE, by rw [L₀.keepBytes hP.b hS]; exact h.sb,
    ⟨by rw [hP.cs .r15 (by decide)]; exact h.mat.r15, fun e he f hf => L₀.keepPoly16 hP.b (hAk e he) (h.mat.mat e he f hf)⟩,
    fun N hN => ?_, fun j' hj' => by rw [L₀.keepBytes hP.b (hkp j' (by omega_using [hp3, hj']))]; exact h.po j' hj'⟩
  rw [dl_succ, List.mem_append, List.mem_singleton] at hN
  rcases hN with hN' | rfl
  · exact L₀.keepPoly16 hP.b (hR N hN') (h.rr N hN')
  · rw [h.po j hj, ← hP.pa rbx_cs] at hp'; exact hp'

theorem fragP_ok (v : Sample4Impl) {p : Prog isa} (hpb : v.callee.batchP16 = some p) {i : Nat}
    (hi : i < 3) {s : State} (h : FP V.toEcWfB σ i s) :
    WP isa (frag K v.callee.arith v.callee.prfName p i) s (FP V.toEcWfB σ (i + 1)) := by
  obtain ⟨_, _, _, hnN', _⟩ := pn_spec i hi
  unfold frag
  refine WP.seq (WP.mono (ps_ok V hi h) fun s₁ h₁ => ?_)
  refine WP.seq (WP.mono (seedP_ok' V hi (J := 0) (by decide) h₁) fun s₂ h₂ => ?_)
  refine WP.seq (WP.mono (seedP_ok' V hi (J := 1) (by decide) h₂) fun s₂ h₂ => ?_)
  refine WP.seq (WP.mono (seedP_ok' V hi (J := 2) (by decide) h₂) fun s₂ h₂ => ?_)
  refine WP.seq (WP.mono (seedP_ok' V hi (J := 3) (by decide) h₂) fun s₂ h₂ => ?_)
  refine WP.seq (WP.mono (sampP_ok V v hpb hi h₂) fun s₃ h₃ => ?_)
  refine WP.mono (seqR_ok (I := FM V.toEcWfB σ i) (pn i) 0
    (fun j _ hj s hs => cbdP_ok V v.arith hi (by omega_using [hj]) hs) s₃ h₃) fun s₄ h₄ => ?_
  rw [Nat.zero_add] at h₄
  exact ⟨h₄.ei, h₄.sb, by rw [show 3 * (i + 1) = 3 * i + 3 by omega_using []]; exact h₄.mat,
    fun N hN => h₄.rr N (hnN' N hN)⟩

theorem rowsP_ok (v : Sample4Impl) {p : Prog isa} (hpb : v.callee.batchP16 = some p) {s : State}
    (h : FP V.toEcWfB σ 0 s) :
    WP isa (EncapsHP16.rows K v.callee p) s (FP V.toEcWfB σ 3) := by
  unfold EncapsHP16.rows
  split
  · exact WP.seq (WP.mono (pair_ok V v.arith h) fun s₁ h₁ => fragP_ok V v hpb (by decide) h₁)
  have := seqR_ok (I := FP V.toEcWfB σ) K.L.k 0 (fun i _ hi s hs => fragP_ok V v hpb (by rw [V.k3] at hi; omega_using [hi]) hs) s h
  rw [Nat.zero_add] at this
  exact WP.mono this fun _ h => by rwa [V.k3] at h

/-- `ρ` to `SB`, from the inputs. -/
theorem rho_ok {s : State} (h : Encaps.EncI V.toEcWfB σ s) :
    WP isa (copy (sc oSB) (.r14, 0 + 384 * K.L.k) 32) s (FP V.toEcWfB σ 0) := by
  have hc := V.enc.mat
  simp only [Enc.matChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  have L₀ := (ecC V.toEcWfB σ).lay h.1.out
  refine WP.mono (copy_okL L₀ hc.1.2 hc.1.1) fun s' ⟨hP, hb⟩ => ?_
  exact ⟨h.1.keep hP.b hc.2, by rw [hP.pa rbx_cs, hb]; exact h.1.rho,
    MatB16.zero _ _ _ (by rw [hP.cs .r15 (by decide), h.2]), fun _ h => absurd h (by simp [dnL])⟩

/-- After the rows, the test of `r15`. -/
theorem FP.flag {s s' : State} (h : FP V.toEcWfB σ 3 s) (hP : PPost s s' []) : FP V.toEcWfB σ 3 s' := by
  exact h.keep hP.b (hP.cs .r15 (by decide)) V.fK

/-- K-PKE.Encrypt with the noise in the matrix's fragments, to `ct`. -/
theorem encryptP_ok (hK : KpkeOk K.L) (v : Sample4Impl) {p : Prog isa}
    (hpb : v.callee.batchP16 = some p) {s : State} (h : Encaps.EncI V.toEcWfB σ s) :
    WP isa (EncapsHP16.encrypt K v.callee p (.r14, 0) (.r13, 0)) s (Encaps16.EncO16 V.toEc16Wf σ) := by
  have e9 : 3 * 3 = K.L.k * K.L.k := by rw [V.k3]
  have e7 : ∀ N < 2 * K.L.k + 1, N ∈ dnL 3 := fun N hN => dnL_three N (by rw [V.k3] at hN; exact hN)
  unfold EncapsHP16.encrypt
  refine WP.seq (WP.mono (rho_ok V h) fun s₁ h₁ => ?_)
  refine WP.seq (WP.mono (rowsP_ok V v hpb h₁) fun s₂ h₂ => ?_)
  have m₂ : MatB16 K.L.k K.oA (ρE K σ) (K.L.k * K.L.k) s₂ := e9 ▸ h₂.mat
  refine ifOk_ok (fun s₃ hP hne => ?_) fun s₃ hP he => ?_
  · have h₃ := h₂.flag V hP
    have m₃ : MatB16 K.L.k K.oA (ρE K σ) (K.L.k * K.L.k) s₃ := e9 ▸ h₃.mat
    have ho := KeyGen.r15_ne m₂.r15 hne
    refine WP.mono (Enc16.tail_okT hK (C := ecC V.toEcWfB σ) (show Reg.r14 ∉ argRegs by decide) (by decide) V.tl
      (s := s₃) ⟨h₃.ei, by rw [m₃.r15, ifp ho], ho,
        fun e he => m₃.mat e he _ (aHat_eq ho (div_lt_k he) (mod_lt_k he)),
        fun N hN => h₃.rr N (e7 N hN)⟩) fun _ ⟨_, hout, h15, hct⟩ =>
      ⟨hout, by rw [h15, ifp ho], fun _ => hct⟩
  · have h₃ := h₂.flag V hP
    have m₃ : MatB16 K.L.k K.oA (ρE K σ) (K.L.k * K.L.k) s₃ := e9 ▸ h₃.mat
    exact ⟨h₃.ei.out, m₃.r15, fun ho => absurd ho (KeyGen.r15_eq m₂.r15 he)⟩

end

/-! ## Constant time -/

section
variable (V : EcP16Wf K)
include V

open Encaps (R ec_lrel rho_pub trL) in
/-- Two runs from `I`, each keeping `EC`, are in the layout. -/
theorem lrelP {I : State → State → Prop} (hI : ∀ σ s, I σ s → (encapsK K.L).pre σ ∧ EC K.L σ s) :
    ∀ σ₁ σ₂ x y, (encapsK K.L).pre σ₁ → (encapsK K.L).pre σ₂ → (encapsK K.L).pub σ₁ σ₂ → I σ₁ x → I σ₂ y →
      LRel (ecR K.L) (ecW K.L) x y :=
  fun _ _ _ _ p₁ p₂ pub h₁ h₂ => ec_lrel V.toEcWfB p₁ p₂ pub (hI _ _ h₁).2 (hI _ _ h₂).2

open Encaps (R rho_pub) in
theorem fragP_tr (v : Sample4Impl) {p : Prog isa} (hpb : v.callee.batchP16 = some p) {i : Nat}
    (hi : i < 3) : RelCT isa (R K.L (FP V.toEcWfB · i)) (frag K v.callee.arith v.callee.prfName p i) fun _ _ => True := by
  have Wb := V.toEcWfB
  obtain ⟨_, hU, _⟩ := pn_spec i hi
  have hB := v.batchP16 p hpb
  have hsd := V.sd i hi
  simp only [sdChk, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hsd
  have hsm := V.sm i hi
  simp only [smChk, Bool.and_eq_true] at hsm
  have c4 := hsm.1
  have k3 := V.k3
  have eI : ∀ {Q : State → State → Prop}, (∀ σ s, Q σ s → EI V.toEcWfB σ s) →
      ∀ σ s, Q σ s → (encapsK K.L).pre σ ∧ EC K.L σ s := fun hQ σ s h => ⟨(hQ σ s h).out.1, (hQ σ s h).out.2.ec⟩
  unfold frag
  -- `r` to the samplers' working space.
  obtain ⟨_, psT⟩ := V.psT
  refine RelCT.seq (relInv (I' := fun σ s => FS V.toEcWfB σ i 0 s) (fun σ s _ h => ps_ok V hi h)
    (rel2_of (Encaps.trL Wb psT) (lrelP V (eI fun _ _ (h : FP V.toEcWfB _ i _) => h.ei)))) ?_
  -- The seeds.
  have st : ∀ J < 4, RelCT isa (R K.L (FS V.toEcWfB · i J))
      (seedAt J (if J = 3 then i + 1 else i) (if J = 3 then 0 else J)) (R K.L (FS V.toEcWfB · i (J + 1))) := by
    intro J hJ
    refine relInv (fun σ s _ h => seedP_ok' V hi hJ h) ?_
    rw [(seed_idx hJ).1, (seed_idx hJ).2, show (3 * i + J) / 3 = (3 * i + J) / K.L.k by rw [k3],
      show (3 * i + J) % 3 = (3 * i + J) % K.L.k by rw [k3]]
    refine RelCT.mono (RelCT.exists_ (P := fun ρ x y => RQ (ecR K.L) (ecW K.L) ρ K.L.k (3 * i) J x y)
      (Q := fun _ _ => True) fun ρ => RelCT.mono (seed_tr (ecB_bases K.L) (ρ := ρ) (n := K.L.k) (e₀ := 3 * i)
        (K := J) (by omega_using [hi, hJ]) (Nat.lt_of_lt_of_le hJ (by decide)) (by rw [k3]; omega_using [hi, hJ]) (by rw [k3]; omega_using []) (hsd J hJ).1.1) (fun _ _ h => h)
        fun _ _ _ => trivial) ?_ fun _ _ h => h
    · intro x y ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩
      refine ⟨ρE K σ₁, lrelP V (eI fun _ _ (h : FS V.toEcWfB _ i J _) => h.fp.ei) σ₁ σ₂ x y p₁ p₂ pub h₁ h₂, h₁.sd, ?_⟩
      have := h₂.sd
      rwa [ρE, ← rho_pub pub] at this
  have s0 := st 0 (by decide)
  rw [ifn (by decide), ifn (by decide)] at s0
  have s1 := st 1 (by decide)
  rw [ifn (by decide), ifn (by decide)] at s1
  have s2 := st 2 (by decide)
  rw [ifn (by decide), ifn (by decide)] at s2
  have s3 := st 3 (by decide)
  rw [ifp rfl, ifp rfl] at s3
  refine RelCT.seq s0 (RelCT.seq s1 (RelCT.seq s2 (RelCT.seq s3 ?_)))
  -- The fragment.
  refine RelCT.seq (relInv (I' := fun σ s => FM V.toEcWfB σ i 0 s) (fun σ s _ h => sampP_ok V v hpb hi h) ?_) ?_
  · refine RelCT.mono (samplePAt_tr hB hU) (fun x y ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩ => ?_) fun _ _ h => h
    have l := lrelP V (eI fun _ _ (h : FS V.toEcWfB _ i 4 _) => h.fp.ei) σ₁ σ₂ x y p₁ p₂ pub h₁ h₂
    have sd₂ := h₂.sd
    rw [ρE, ← rho_pub pub] at sd₂
    refine ⟨SHH16.of l.1 c4, SHH16.of l.2.1 c4, l.eq Wb.inBs.1, l.2.2.2, ?_⟩
    rw [bytesAt136, bytesAt136, seed4_eq h₁.sd (k := 0) (by decide), seed4_eq h₁.sd (k := 1) (by decide),
      seed4_eq h₁.sd (k := 2) (by decide), seed4_eq h₁.sd (k := 3) (by decide), seed4_eq sd₂ (k := 0) (by decide),
      seed4_eq sd₂ (k := 1) (by decide), seed4_eq sd₂ (k := 2) (by decide), seed4_eq sd₂ (k := 3) (by decide)]
  -- The polynomials of its outputs.
  · have := seqR_tr (f := cbdP K v.callee.arith i) (R := fun j => R K.L (FM V.toEcWfB · i j)) (pn i) 0
      fun j _ hj => by
        have hc := V.cb i hi j (by omega_using [hj])
        simp only [cbChk, Bool.and_eq_true] at hc
        exact relInv (fun σ s _ h => cbdP_ok V v.arith hi (by omega_using [hj]) h)
          (rel2_of (cbd2_16At_trL v.arith rbx_na hc.1.1) (lrelP V (eI fun _ _ (h : FM V.toEcWfB _ i j _) => h.ei)))
    exact RelCT.mono this (fun _ _ h => h) fun _ _ _ => trivial

omit V in
/-- Two runs with the eight seeds have the same ones. -/
theorem FQ.sd_eq {σ₁ σ₂ : State} {W : EcWfB K.L} (pub : (encapsK K.L).pub σ₁ σ₂) {e c : Nat} {s : State} (h : FQ W σ₂ e c s) {b : Nat}
    (hb : b + 4 ≤ 8) : ∀ k < 4, seed4 s.mem (pa s (sc (34 * b))) k = sB K σ₁ b k := fun k hk => by
  rw [h.seed hb k hk, sB, sB, ρE, ρE, Encaps.rho_pub pub]

omit V in
theorem sB_pub {σ₁ σ₂ : State} (pub : (encapsK K.L).pub σ₁ σ₂) (e : Nat) : sB K σ₂ e = sB K σ₁ e := by
  funext k; rw [sB, sB, ρE, ρE, Encaps.rho_pub pub]

section

open Encaps (R)

theorem seedsQ_tr : RelCT isa (R K.L (FP V.toEcWfB · 0)) (seqR (fun k => seedAt k (k / 3) (k % 3)) 0 8) fun _ _ => True := by
  refine RelCT.mono (RelCT.exists_ (P := fun ρ x y => RQ (ecR K.L) (ecW K.L) ρ 3 0 0 x y) (Q := fun _ _ => True) fun ρ => ?_)
    (fun x y ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩ => ⟨ρE K σ₁,
      lrelP V (I := fun σ s => FP V.toEcWfB σ 0 s) (fun _ _ h => ⟨h.ei.out.1, h.ei.out.2.ec⟩) σ₁ σ₂ x y p₁ p₂ pub h₁ h₂,
      ⟨h₁.sb, fun _ h => absurd h (Nat.not_lt_zero _)⟩, ⟨by rw [h₂.sb, ρE, ρE, Encaps.rho_pub pub], fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩)
    fun _ _ h => h
  have := seqR_tr (f := fun k => seedAt k ((0 + k) / 3) ((0 + k) % 3)) (R := fun k => RQ (ecR K.L) (ecW K.L) ρ 3 0 k) 8 0 fun k _ hk =>
    seed_tr (ecB_bases K.L) (by omega_using [hk]) (by omega_using [hk]) (by omega_using [hk]) (by omega_using []) (V.pr.sd k (by omega_using [hk]))
  simp only [Nat.zero_add] at this
  exact RelCT.mono this (fun _ _ h => h) fun _ _ _ => trivial

theorem startQA_tr : RelCT isa (R K.L (FQ V.toEcWfB · 0 0)) (start16 0 K.oA K.oW) fun _ _ => True :=
  rel2_of (half_tr S8.start_fn rfl (by decide) (P := (S4H16 K.oA K.oW · 0)) (fun _ h => h) fun _ _ h hv _ k => s4_16Pre h hv k)
    fun σ₁ σ₂ x y p₁ p₂ pub h₁ h₂ => by
      have l := lrelP V (I := fun σ s => FQ V.toEcWfB σ 0 0 s) (fun _ _ h => ⟨h.ei.out.1, h.ei.out.2.ec⟩) σ₁ σ₂ x y p₁ p₂ pub h₁ h₂
      exact ⟨.of h₁.lay V.pr.a, .of h₂.lay V.pr.a, l.eq (inS V.pr.a), l.2.2.2,
        bytes136_eq (h₁.seed (b := 0) (by decide)) (h₂.sd_eq pub (b := 0) (by decide))⟩

theorem startQB_tr : RelCT isa (R K.L fun σ s => FQ V.toEcWfB σ 0 0 s ∧ S8.Sq3 s.mem (pa s (wA K)) (sB K σ 0) 0)
    (start16 102 (K.oA + 1536) (K.oW + 8192)) fun _ _ => True :=
  rel2_of (half_tr S8.start_fn rfl (by decide) (P := (S4H16 (K.oA + 1536) (K.oW + 8192) · 102)) (fun _ h => h)
      fun _ _ h hv _ k => s4_16Pre h hv k) fun σ₁ σ₂ x y p₁ p₂ pub h₁ h₂ => by
    have l := lrelP V (I := fun σ s => FQ V.toEcWfB σ 0 0 s) (fun _ _ h => ⟨h.ei.out.1, h.ei.out.2.ec⟩) σ₁ σ₂ x y p₁ p₂ pub h₁.1 h₂.1
    exact ⟨.of h₁.1.lay V.pr.b, .of h₂.1.lay V.pr.b, l.eq (inS V.pr.b), l.2.2.2,
      bytes136_eq (h₁.1.seed (b := 3) (by decide)) (h₂.1.sd_eq pub (b := 3) (by decide))⟩

theorem squeezeQ_tr : RelCT isa (R K.L (FR V.toEcWfB · 0 0)) (squeezeP16 K.oW (oG + 32)) fun _ _ => True := by
  refine RelCT.mono (RelCT.exists_ (P := fun (ρ : {ρ : List Byte // ρ.length = 32}) (x y : State) =>
      (SqP K.oW (oG + 32) x ∧ S8.Sq3 x.mem (pa x (wA K)) (sd4 ρ.1 3 0) 0 ∧ S8.Sq3 x.mem (pa x (wB K)) (sd4 ρ.1 3 3) 0) ∧
      (SqP K.oW (oG + 32) y ∧ S8.Sq3 y.mem (pa y (wA K)) (sd4 ρ.1 3 0) 0 ∧ S8.Sq3 y.mem (pa y (wB K)) (sd4 ρ.1 3 3) 0) ∧
      x.gpr .rbx = y.gpr .rbx ∧ x.gpr .rsp = y.gpr .rsp) (Q := fun _ _ => True) fun ρ =>
        squeezeP16_tr (sd4_length ρ.2 3 0) (sd4_length ρ.2 3 3)) ?_ fun _ _ h => h
  rintro x y ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩
  have l := lrelP V (I := fun σ s => FQ V.toEcWfB σ 0 0 s) (fun _ _ h => ⟨h.ei.out.1, h.ei.out.2.ec⟩) σ₁ σ₂ x y p₁ p₂ pub h₁.q h₂.q
  have a₂ := h₂.a
  have b₂ := h₂.b
  rw [sB_pub pub] at a₂ b₂
  exact ⟨⟨ρE K σ₁, rhoE_length _ h₁.q⟩, ⟨.of h₁.q.lay V.pr.q, h₁.a, h₁.b⟩, ⟨.of h₂.q.lay V.pr.q, a₂, b₂⟩, l.eq (inS V.pr.a), l.2.2.2⟩

theorem finQ_tr {I : State → State → Prop} {oa oz b : Nat} (ho : 34 * b < 2 ^ 31) (hb : b + 4 ≤ 8)
    (hc : s4_16Chk (ecB K.L) (ecW K.L) oa oz (34 * b) = true) {e c : Nat}
    (hI : ∀ σ s, I σ s → FQ V.toEcWfB σ e c s ∧ S8.Sq3 s.mem (pa s (sc oz)) (sB K σ b) 3) :
    RelCT isa (R K.L I) (fin3At (34 * b) oa oz) fun _ _ => True := by
  refine RelCT.mono (RelCT.exists_ (Q := fun _ _ => True) fun (B : Nat → List Byte) => fin3At_tr ho (B := B)) ?_ fun _ _ h => h
  rintro x y ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩
  obtain ⟨q₁, a₁⟩ := hI _ _ h₁
  obtain ⟨q₂, a₂⟩ := hI _ _ h₂
  have l := lrelP V (I := fun σ s => FQ V.toEcWfB σ e c s) (fun _ _ h => ⟨h.ei.out.1, h.ei.out.2.ec⟩) σ₁ σ₂ x y p₁ p₂ pub q₁ q₂
  rw [sB_pub pub] at a₂
  exact ⟨sB K σ₁ b, ⟨.of q₁.lay hc, q₁.seed hb, a₁⟩, ⟨.of q₂.lay hc, q₂.sd_eq pub hb, a₂⟩, l.eq (inS hc), l.2.2.2⟩

theorem pair_tr {A : Arith} (hA : ArithOk A) : RelCT isa (R K.L (FP V.toEcWfB · 0)) (EncapsHP16.pair K A) (R K.L (FP V.toEcWfB · 2)) := by
  unfold EncapsHP16.pair
  refine RelCT.seq (relInv (fun σ s _ h => seedsQ_ok V h) (seedsQ_tr V)) ?_
  refine RelCT.seq (relInv (fun σ s _ h => startQA_ok V h) (startQA_tr V)) ?_
  refine RelCT.seq (relInv (fun σ s _ h => startQB_ok V h.1 h.2) (startQB_tr V)) ?_
  refine RelCT.seq (relInv (fun σ s _ h => squeezeQ_ok V h) (squeezeQ_tr V)) ?_
  refine RelCT.seq (seqR_tr (f := EncapsHP16.cbd8 K A) (R := fun j => R K.L (FT V.toEcWfB · j)) 6 0 fun j _ hj => by
    have hc := V.pr.c j (by omega_using [hj])
    simp only [cqChk, Bool.and_eq_true] at hc
    exact relInv (fun σ s _ h => cbdQ_ok V hA (by omega_using [hj]) h) (rel2_of (cbd2_16At_trL hA rbx_na hc.1.1)
      (lrelP V (I := fun σ s => FT V.toEcWfB σ j s) fun _ _ h => ⟨h.q.ei.out.1, h.q.ei.out.2.ec⟩))) ?_
  refine RelCT.seq (relInv (fun σ s _ h => finQA_ok V h)
    (finQ_tr V (b := 0) (by decide) (by decide) V.pr.a (e := 0) (c := 6) fun _ _ h => ⟨h.q, h.a⟩)) ?_
  exact relInv (fun σ s _ h => finQB_ok V h.1 h.2) (finQ_tr V (b := 3) (by decide) (by decide) V.pr.b (e := 3) (c := 6) fun _ _ h => h)

end

open Encaps (R) in
theorem rowsP_tr (v : Sample4Impl) {p : Prog isa} (hpb : v.callee.batchP16 = some p) :
    RelCT isa (R K.L (FP V.toEcWfB · 0)) (EncapsHP16.rows K v.callee p) (R K.L (FP V.toEcWfB · 3)) := by
  unfold EncapsHP16.rows
  split
  · exact RelCT.seq (pair_tr V v.arith) (relInv (fun σ s _ h => fragP_ok V v hpb (by decide) h) (fragP_tr V v hpb (by decide)))
  have := seqR_tr (R := fun i => R K.L (FP V.toEcWfB · i)) K.L.k 0 fun i _ hi =>
    relInv (fun σ s _ h => fragP_ok V v hpb (by rw [V.k3] at hi; omega_using [hi]) h)
      (fragP_tr V v hpb (by rw [V.k3] at hi; omega_using [hi]))
  rw [Nat.zero_add] at this
  exact RelCT.mono this (fun _ _ h => h) fun _ _ h => by rwa [V.k3] at h

open Encaps (R ec_lrel rho_pub) in
theorem encryptP_tr (hK : KpkeOk K.L) (v : Sample4Impl) {p : Prog isa}
    (hpb : v.callee.batchP16 = some p) :
    RelCT isa (R K.L (Encaps.EncI V.toEcWfB)) (EncapsHP16.encrypt K v.callee p (.r14, 0) (.r13, 0)) fun _ _ => True := by
  have Wb := V.toEcWfB
  have e9 : 3 * 3 = K.L.k * K.L.k := by rw [V.k3]
  have e7 : ∀ N < 2 * K.L.k + 1, N ∈ dnL 3 := fun N hN => dnL_three N (by rw [V.k3] at hN; exact hN)
  unfold EncapsHP16.encrypt
  obtain ⟨_, rT⟩ := V.rT
  refine RelCT.seq (relInv (I' := fun σ s => FP V.toEcWfB σ 0 s) (fun σ s _ h => rho_ok V h)
    (rel2_of (Encaps.trL Wb rT) (lrelP V fun σ s (h : Encaps.EncI Wb σ s) => ⟨h.1.out.1, h.1.out.2.ec⟩))) ?_
  refine RelCT.seq (rowsP_tr V v hpb) ?_
  refine ifOk_tr (fun x y ⟨σ₁, σ₂, _, _, pub, h₁, h₂⟩ => by
      rw [h₁.mat.r15, h₂.mat.r15, ρE, ρE, rho_pub pub]) ?_ fun _ _ _ => trivial
  refine RelCT.mono (RelCT.exists_ (P := fun ρ x y => LRel (ecR K.L) (ecW K.L) x y ∧
      Enc16.ERT16ρ K (ecCA Wb) (.r14, 0) ρ x ∧ Enc16.ERT16ρ K (ecCA Wb) (.r14, 0) ρ y)
    (Q := fun _ _ => True) fun ρ => RelCT.mono (Enc16.tail_trT hK (C := ecCA Wb) (show Reg.r14 ∉ argRegs by decide)
      (by decide) V.tl (ρ := ρ)) (fun _ _ h => h) fun _ _ _ => trivial) ?_ fun _ _ h => h
  rintro x y ⟨x₀, y₀, ⟨σ₁, σ₂, p₁, p₂, pub, h₁, h₂⟩, hx, hy, hne⟩
  have m₁ : MatB16 K.L.k K.oA (ρE K σ₁) (K.L.k * K.L.k) x₀ := e9 ▸ h₁.mat
  have m₂ : MatB16 K.L.k K.oA (ρE K σ₂) (K.L.k * K.L.k) y₀ := e9 ▸ h₂.mat
  have o₁ := KeyGen.r15_ne m₁.r15 hne
  have o₂ : allOk K.L.k (ρE K σ₂) (K.L.k * K.L.k) := by rw [ρE, ← rho_pub pub]; exact o₁
  have k₁ := h₁.flag V hx
  have k₂ := h₂.flag V hy
  have n₁ : MatB16 K.L.k K.oA (ρE K σ₁) (K.L.k * K.L.k) x := e9 ▸ k₁.mat
  have n₂ : MatB16 K.L.k K.oA (ρE K σ₂) (K.L.k * K.L.k) y := e9 ▸ k₂.mat
  have l := (ec_lrel Wb p₁ p₂ pub h₁.ei.out.2.ec h₂.ei.out.2.ec).post (ecB_bases K.L) hx.b hy.b
  refine ⟨ρE K σ₁, l, ⟨_, _, _, rfl, ⟨EIn.any k₁.ei, by rw [n₁.r15, ifp o₁], o₁,
      fun e he => n₁.mat e he _ (aHat_eq o₁ (div_lt_k he) (mod_lt_k he)), fun N hN => k₁.rr N (e7 N hN)⟩⟩,
    ⟨_, _, _, (rho_pub pub).symm, ⟨EIn.any k₂.ei, by rw [n₂.r15, ifp o₂], o₂,
      fun e he => n₂.mat e he _ (aHat_eq o₂ (div_lt_k he) (mod_lt_k he)), fun N hN => k₂.rr N (e7 N hN)⟩⟩⟩

end

end EncP16

open Encaps Encaps16 in
theorem kemEncapsHP16_ct {K : Kem16} (hK : KpkeOk K.L) (v : Sample4Impl) (V : EncP16.EcP16Wf K)
    {p : Prog isa} (hpb : v.callee.batchP16 = some p) :
    ConstantTime isa (encapsK K.L).pre (encapsK K.L).pub (kemEncapsHP16 K v.callee p) := by
  have W := V.toEc16Wf
  refine relStart (Q := fun _ _ => True) ?_
  unfold kemEncapsHP16
  refine RelCT.seq (relInv (I' := ProOut K.L) (fun σ s hp hs => by subst hs; exact pro_ok W.toEcWfB hp) pro_tr) ?_
  refine RelCT.seq (relInv (I' := fun σ s => EC K.L σ s ∧ bytesAt s.mem (pa s (sc oH)) 32 = H (ecEk K.L σ) ∧
    s.gpr .r15 = 1) (fun σ s hp hs => hCopy_ok W.toEcWfB hp hs) hCopy_tr) ?_
  refine RelCT.seq (relInv (I' := EncI W.toEcWfB) (fun σ s hp hs => hashes_ok W.toEcWfB hp hs.1 hs.2.1 hs.2.2)
    (hashes_tr W.toEcWfB)) ?_
  refine RelCT.seq (relInv (I' := EncO16 W) (fun σ s _ hi => EncP16.encryptP_ok V hK v hpb hi)
    (EncP16.encryptP_tr V hK v hpb)) ?_
  refine RelCT.seq (relInv (I' := ECEnd K.L) (fun σ s _ hi => out_ok W hi) (out_tr W)) ?_
  exact RelCT.mono epi_tr (fun _ _ h => h) fun _ _ _ => trivial

open Encaps Encaps16 in
theorem kemEncapsHP16_correct {K : Kem16} (hK : KpkeOk K.L) (v : Sample4Impl) (V : EncP16.EcP16Wf K)
    {p : Prog isa} (hpb : v.callee.batchP16 = some p) (hctl : ctlOk (kemEncapsHP16 K v.callee p) = true)
    (σ : State) (hp : (encapsK K.L).pre σ) :
    ∃ t s', Exec isa (kemEncapsHP16 K v.callee p) σ t s' ∧ abiPreserved σ s' ∧ (encapsK K.L).post σ s' := by
  have W := V.toEc16Wf
  obtain ⟨t, s', he, hF⟩ := WP.seq (WP.mono (pro_ok W.toEcWfB hp) fun s₁ h₁ =>
    WP.seq (WP.mono (hCopy_ok W.toEcWfB hp h₁) fun s₂ ⟨h₂, hH, h15⟩ =>
      WP.seq (WP.mono (hashes_ok W.toEcWfB hp h₂ hH h15) fun s₃ h₃ =>
        WP.seq (WP.mono (EncP16.encryptP_ok V hK v hpb h₃) fun s₄ h₄ =>
          WP.seq (WP.mono (out_ok W h₄) fun s₅ h₅ =>
            WP.mono (topEpi_ok h₅.ec.top (h₅.hin W.toEcWfB hp)) fun s₆ ⟨hr, hg, hm⟩ =>
              (⟨hg, post_of W.toEcWfB h₅ hr hm⟩ : gprPreserved σ s₆ ∧ (encapsK K.L).post σ s₆))))))
  exact ⟨t, s', he, abiPreserved_of_ctl hctl he hF.1, hF.2⟩

/-! ## Each implementation -/

open Lean Elab Tactic in
/-- Fails if the goal mentions the variable `v` or `p`, or a part that calls
the K-PKE functions: the kernel evaluates only the parts that call neither
the fragments nor those functions. -/
elab "closedP_in " v:ident p:ident : tactic => withMainContext do
  let g ← instantiateMVars (← getMainTarget)
  for x in [v, p] do
    let e ← elabTerm x none
    if g.containsFVar e.fvarId! then throwError "the goal mentions {e}"
  let calls := [``Impl.MlKem.X86_64.kemEncapsHP16, ``Impl.MlKem.X86_64.EncapsHP16.encrypt,
    ``Impl.MlKem.X86_64.Kem.kpkeEncAt, ``Impl.MlKem.X86_64.kpkeEnc, ``Impl.MlKem.X86_64.KMul.enc]
  if (g.find? fun e => e.isConst && calls.contains e.constName!).isSome then
    throwError "the goal calls the K-PKE functions"

/-- What holds of both ways to sample the rows holds of the one taken. -/
theorem rows_of {K : Kem16} {c : Callee4} {p : Prog isa} {P : Prog isa → Prop}
    (h₁ : P (.seq (EncapsHP16.pair K c.arith) (EncapsHP16.frag K c.arith c.prfName p 2)))
    (h₂ : P (seqR (EncapsHP16.frag K c.arith c.prfName p) 0 K.L.k)) : P (EncapsHP16.rows K c p) := by
  unfold EncapsHP16.rows; split
  · exact h₁
  · exact h₂

/-- `ctlOk` of the encapsulation computing `PRF₂` in the fragments `p`
(`P`) of the implementation `v`, calling the K-PKE functions (`hK`). -/
tactic_template "ecp_ctl " v:ident p:ident P:ident hK:ident : tactic =>
  `(tactic| repeat' (first
    | with_reducible exact ($P).ctl | with_reducible exact ($hK).enc.ctl
    | with_reducible apply rows_of (P := fun c => ctlOk c = true)
    | (closedP_in $v $p; decide +kernel) | (code_whnf; closedP_in $v $p; decide +kernel)
    | with_reducible exact ($v).arith.cbd16.ctl
    | (code_whnf; with_reducible apply ctlOk_seq) | (code_whnf; with_reducible apply ctlOk_ite)
    | (code_whnf; with_reducible apply ctlOk_call)))

/-- That the encapsulation computing `PRF₂` in the fragments never writes the stack pointer. -/
tactic_template "ecp_sp " v:ident p:ident P:ident hK:ident : tactic =>
  `(tactic| repeat' (first
    | with_reducible exact ($P).sp | with_reducible exact ($hK).enc.sp
    | with_reducible apply rows_of (P := fun c : Prog isa => c.all _ = true)
    | (closedP_in $v $p; exact Code.all_of_spTest (by decide +kernel))
    | (code_whnf; closedP_in $v $p; exact Code.all_of_spTest (by decide +kernel))
    | with_reducible exact ($v).arith.cbd16.sp
    | (code_whnf; with_reducible apply all_seq) | (code_whnf; with_reducible apply all_ite)
    | (code_whnf; with_reducible apply all_call)))

theorem encapsHPSel_verified (hK : KpkeOk kem768w.L) (v : Sample4Impl) (V : EncP16.EcP16Wf kem768w)
    (W16 : Encaps16.Ec16Wf (narrowK kem768w kem768w.L.scr)) (W : Encaps.EcWf kem768w.L) {wc wd : List Nat}
    (C : KemCalls kem768w.L wc wd) {k : Contract isa} (hk : (encapsK kem768w.L).Implies k)
    (hctlP : ∀ p : Prog isa, BatchPOk16 p →
      ctlOk (kemEncapsHP16 kem768w v.callee p) = true)
    (hctl16 : ∀ n c, S16Ok c → ctlOk (kemEncapsH16 kem768w v.callee (n, c)) = true)
    (hctl : ctlOk (kemEncapsH kem768w.L v.callee) = true) :
    Verified X86_64.target (kemEncapsHPSel v.callee) k := by
  unfold kemEncapsHPSel
  match hs : v.callee.s16, hpb : v.callee.batchP16 with
  | some _, some p =>
    exact Verified.of_correct (kemEncapsHP16_correct hK v V hpb (hctlP p (v.batchP16 p hpb)))
      (kemEncapsHP16_ct hK v V hpb) hk
  | none, _ => exact encapsHSel_verified (n := kem768w.L.scr) (Nat.le_refl _) hK v W16 W C hk hctl16 hctl
  | some _, none => exact encapsHSel_verified (n := kem768w.L.scr) (Nat.le_refl _) hK v W16 W C hk hctl16 hctl

/-- No instruction of `kemEncapsHPSel c` writes the stack pointer, if none of
the functions it may run does. -/
theorem encapsHPSel_sp (v : Sample4Impl) {q : Instr → Bool}
    (hP : ∀ p : Prog isa, BatchPOk16 p →
      (kemEncapsHP16 kem768w v.callee p).all q = true)
    (h : (kemEncapsHSel kem768w v.callee).all q = true) : (kemEncapsHPSel v.callee).all q = true := by
  unfold kemEncapsHPSel
  match hs : v.callee.s16, hpb : v.callee.batchP16 with
  | some _, some p => exact hP p (v.batchP16 p hpb)
  | none, _ => exact h
  | some _, none => exact h

end VG.Proof.MlKem.X86_64

end

end

/-! ### `MlKem.X86_64.KpkeOk`, which only this module used -/

section

/-! # ML-KEM on x86-64: the K-PKE functions of ML-KEM-768, safe to call -/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64

/-- `CalleeOk` from its proofs and the checks of every instruction, which
the kernel evaluates in one walk of the code, with one match for each
instruction (`Proof/Framework/X86_64/InstrBits.lean`). -/
theorem calleeOk_of {k : Contract isa} {c : Prog isa}
    (ok : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (ct : ConstantTime isa k.pre k.pub c)
    (h : (c.allInstrs (hasBits (bSp + bNs)) && c.depth == 0 && ctlOk c) = true) : CalleeOk k c := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨ok, ct, nosp_of (Code.noRsp_of_bits (m := bSp + bNs) rfl h.1.1), h.1.2, h.2,
    Code.spSafe_of_bits (m := bSp + bNs) rfl h.1.1⟩

/-- The three functions' checks, in one declaration: the kernel evaluates the
code they share once. -/
theorem kpke768_checks :
    ((KMul.avx2.kg kem768).allInstrs (hasBits (bSp + bNs)) &&
      (KMul.avx2.kg kem768).depth == 0 && ctlOk (KMul.avx2.kg kem768)) = true ∧
    ((KMul.avx512.kg kem768).allInstrs (hasBits (bSp + bNs)) &&
      (KMul.avx512.kg kem768).depth == 0 && ctlOk (KMul.avx512.kg kem768)) = true ∧
    ((KMul.avx2.enc kem768).allInstrs (hasBits (bSp + bNs)) &&
      (KMul.avx2.enc kem768).depth == 0 && ctlOk (KMul.avx2.enc kem768)) = true ∧
    ((KMul.avx512.enc kem768).allInstrs (hasBits (bSp + bNs)) &&
      (KMul.avx512.enc kem768).depth == 0 && ctlOk (KMul.avx512.enc kem768)) = true ∧
    ((KMul.avx2.dec kem768).allInstrs (hasBits (bSp + bNs)) &&
      (KMul.avx2.dec kem768).depth == 0 && ctlOk (KMul.avx2.dec kem768)) = true ∧
    ((KMul.avx512.dec kem768).allInstrs (hasBits (bSp + bNs)) &&
      (KMul.avx512.dec kem768).depth == 0 && ctlOk (KMul.avx512.dec kem768)) = true := by
  lit_decide

theorem KpkeOk.k768 : KpkeOk kem768 where
  kg := fun {M} => calleeOk_of (kpkeKg768_correct M) (kpkeKg768_ct M) (match M with
    | .avx2 => kpke768_checks.1
    | .avx512 => kpke768_checks.2.1)
  enc := fun {M} => calleeOk_of (kpkeEnc768_correct M) (kpkeEnc768_ct M) (match M with
    | .avx2 => kpke768_checks.2.2.1
    | .avx512 => kpke768_checks.2.2.2.1)
  dec := fun {M} => calleeOk_of (kpkeDec768_correct M) (kpkeDec768_ct M) (match M with
    | .avx2 => kpke768_checks.2.2.2.2.1
    | .avx512 => kpke768_checks.2.2.2.2.2)

end VG.Proof.MlKem.X86_64

end

end

/-!
# ML-KEM-768 on x86-64: `vg_mlkem768_keygen`, `vg_mlkem768_encaps_h` and `vg_mlkem768_decaps`

The proofs for any parameter set (`KgTop.lean`, `EcTop.lean`, `DcTop.lean`)
for ML-KEM-768 (`kem768`): its layout passes their checks, evaluated here,
it calls `vg_mlkem_compress_encode` and `vg_mlkem_decode_decompress` for its
widths, and the shared contracts imply the contracts the proofs are written
against.
-/

@[expose] public section

namespace VG.Proof.MlKem.X86_64

open VG VG.X86_64 VG.Impl.MlKem.X86_64
open VG.Spec.MlKem

theorem kemWf768 : KemWf kem768 := by kem_wf

theorem kgWf768 : KeyGen.KgWf kem768 := by kem_wf kemWf768
theorem ecWf768 : Encaps.EcWf kem768 := by kem_wf kemWf768
theorem dcWf768 : Decaps.DcWf kem768 := by kem_wf kemWf768
theorem kpke768 : KpkeOk kem768w.L := KpkeOk.k768
theorem kg16Wf768 : KeyGen16.Kg16Wf kem768w := by kem_wf kemWf768
theorem ec16Wf768 : Encaps16.Ec16Wf kem768w := by kem_wf kemWf768
theorem ecP16Wf768 : EncP16.EcP16Wf kem768w := by kem_wf ec16Wf768
theorem dc16Wf768 : Decaps16.Dc16Wf kem768w := by kem_wf kemWf768
theorem ekWf768 : Ek.EkWf kem768 := by kem_wf ecWf768

theorem ek16FWf768 : EkF16.Ek16FWf kem768w := by kem_wf ec16Wf768.toEcWfB
theorem ek16HWf768 : EkF16.Ek16HWf kem768w := by kem_wf ek16FWf768
theorem djFWf768 : DjF16.DjFWf kem768w := by kem_wf dc16Wf768
theorem djHWf768 : DjF16.DjHWf kem768w := by kem_wf djFWf768

/-- The taint checks of the pieces of the decapsulation hashing `z ‖ c` in the fragments. -/
theorem djtWf768 : DjF16.DjTWf kem768w where
  rbpIn := by decide
  zT := ⟨_, by taint_decide⟩
  jT := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by rw [show Encaps.nb kem768w.L = 3 by decide] at hi; omega_using [hi]
    rcases this with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩
  kT := ⟨_, by taint_decide⟩
  ij := by decide +kernel

/-- The taint checks of the fused encapsulation's pieces, with 16-bit polynomials. -/
theorem ekt16Wf768 : EkF16.EkT16Wf kem768w where
  rT := ⟨_, by taint_decide⟩
  zT := ⟨_, by taint_decide⟩
  hT := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by rw [show Encaps.nb kem768w.L = 3 by decide] at hi; omega_using [hi]
    rcases this with rfl | rfl | rfl <;> exact ⟨_, by taint_decide⟩
  hcT := ⟨_, by taint_decide⟩
  ij := by decide +kernel

/-- The compressions it calls. -/
theorem calls768 : KemCalls kem768 compressWidths compressWidths := ⟨Codecs.ceI, Codecs.ddI, by decide, by decide⟩

/-- States satisfying the shared contracts' preconditions. -/
def keyGenSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x3000 | .rcx => 0x10000 | .rsp => 0x80000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 64⟩]
  wr := [⟨0x2000, 1184⟩, ⟨0x3000, 2400⟩, ⟨0x10000, 32768⟩]

def decapsSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 0x2000 | .rdx => 0x3000 | .rcx => 0x10000 | .rsp => 0x80000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 2400⟩, ⟨0x2000, 1088⟩]
  wr := [⟨0x3000, 32⟩, ⟨0x10000, 32768⟩]

/-- The shared contract of `keyGen`, from the contract its proofs are written against. -/
theorem keyGenImp768 : (keyGenK kem768).Implies (Proof.MlKem.Scrubbed.keyGenBodyContract X86_64.abi 32) :=
    { pre := by sig_implies_pre [Proof.MlKem.Scrubbed.keyGenBodyContract, Spec.MlKem.keyGenSig, keyGenK, X86_64.abi, VG.X86_64.argRegs, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem768]
      post := by sig_implies_post [Proof.MlKem.Scrubbed.keyGenBodyContract, Spec.MlKem.keyGenSig, keyGenK, X86_64.abi, VG.X86_64.argRegs, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem768]
      pub := by
        intro s₁ s₂ _ _ h
        sig_pub [Proof.MlKem.Scrubbed.keyGenBodyContract, Spec.MlKem.keyGenSig, keyGenK, X86_64.abi, VG.X86_64.argRegs] at h
        obtain ⟨hsp, hb, hdi, hsi, hdx, hcx⟩ := h
        exact ⟨hdi, hsi, hdx, hcx, hsp, map_toNat_inj hb⟩
      sat := by sig_implies_sat [Proof.MlKem.Scrubbed.keyGenBodyContract, Spec.MlKem.keyGenSig, keyGenK, X86_64.abi, VG.X86_64.argRegs, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem768] [keyGenSat]
        using keyGenSat }

/-- The halves of K-PKE key generation of ML-KEM-768, safe to call. -/
theorem kgRows768 {M : KMul} : KgRowsOk (kgRep M) kem768w.L M where
  ntt := calleeOk_of (kgNtt768_correct M) (kgNtt768_ct M) (by cases M <;> lit_decide)
  row := calleeOk_of (kgRow768_correct M) (kgRow768_ct M) (by cases M <;> lit_decide)

theorem kgH16Wf768 : KeyGenH.KgH16Wf kem768w :=
  { kgWf768.toKgWfB with
    k3 := by decide, ek := by decide, pr := by decide +kernel, se := by decide +kernel, nt := by decide +kernel,
    hz := by decide +kernel, c0 := by decide +kernel, sd0 := by decide +kernel, sm0 := by decide +kernel,
    cP := by decide +kernel, cp := by decide +kernel, sd := by decide +kernel, sm := by decide +kernel,
    rw := by decide +kernel, flg := by decide +kernel, tS := by decide +kernel, tC := by decide +kernel,
    tH := by decide +kernel }

/-- The taint checks of the pieces of key generation hashing `ek` in the rows. -/
theorem kgH16T768 : KeyGenH.KgH16T kem768w where
  zT := ⟨_, by taint_decide⟩
  cT := by
    intro i hi h0
    have : i = 1 ∨ i = 2 := by
      rcases (by omega_using [hi] : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact absurd rfl h0
      · exact .inl rfl
      · exact .inr rfl
    rcases this with rfl | rfl <;> exact ⟨_, by taint_decide⟩
  sT := ⟨_, by taint_decide⟩
  pT := ⟨_, by taint_decide⟩

theorem keyGen_verified (v : Sample4Impl) :
    Verified X86_64.target (Impl.MlKem.X86_64.keyGen v.callee) (Proof.MlKem.Scrubbed.keyGenBodyContract X86_64.abi 32) :=
  keyGenHSel_verified v kgRows768 kgH16Wf768 kgH16T768 kpke768 kg16Wf768 kgWf768 keyGenImp768
    (fun b p B P => by kgh_ctl v b p B P kgRows768) (fun _ c S => by s16_ctl v c S kpke768) (by s4_ctl v)

/-- The shared contract of `encapsH`, from the contract its proofs are written against. -/
theorem encapsHImp768 : (encapsK kem768).Implies (Proof.MlKem.Scrubbed.encapsHBodyContract X86_64.abi 32) :=
    { pre := by sig_implies_pre [Proof.MlKem.Scrubbed.encapsHBodyContract, Spec.MlKem.encapsHSig, Spec.MlKem.encapsHSigOf, encapsK, X86_64.abi, VG.X86_64.argRegs, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem768]
      post := by sig_implies_post [Proof.MlKem.Scrubbed.encapsHBodyContract, Spec.MlKem.encapsHSig, Spec.MlKem.encapsHSigOf, encapsK, X86_64.abi, VG.X86_64.argRegs, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem768]
      pub := by
        intro s₁ s₂ _ _ h
        sig_pub [Proof.MlKem.Scrubbed.encapsHBodyContract, Spec.MlKem.encapsHSig, Spec.MlKem.encapsHSigOf, encapsK, X86_64.abi, VG.X86_64.argRegs] at h
        obtain ⟨hsp, hb, hdi, hsi, hdx, hcx, h8, h9⟩ := h
        exact ⟨hdi, hsi, hdx, hcx, h8, h9, hsp, map_toNat_inj hb⟩
      sat := by
        refine ⟨encapsHSat 1184 1088 32768, ?_⟩
        sig_pre [Proof.MlKem.Scrubbed.encapsHBodyContract, Spec.MlKem.encapsHSig, Spec.MlKem.encapsHSigOf, encapsK, X86_64.abi, VG.X86_64.argRegs, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem768]
        sig_and_intros
        all_goals first
          | exact encapsHSat_h (ekLen := 1184) (ctLen := 1088) (scr := 32768) (by decide)
          | rfl
          | decide
          | exact Region.disjoint_of_sep (by decide) }

theorem encapsH_verified (v : Sample4Impl) :
    Verified X86_64.target (Impl.MlKem.X86_64.encapsH v.callee) (Proof.MlKem.Scrubbed.encapsHBodyContract X86_64.abi 32) :=
  encapsHPSel_verified kpke768 v ecP16Wf768 ec16Wf768 ecWf768 calls768 encapsHImp768
    (fun p P => by ecp_ctl v p P kpke768) (fun _ c S => by s16_ctl v c S kpke768) (by s4_ctl v)

theorem encaps_ctl (v : Sample4Impl) : ctlOk (kemEncaps kem768 v.callee) = true := by
  s4_ctl v

/-- The shared contract of `encaps`, from the contract its proofs are written against. -/
theorem encapsImp768 : (encK kem768).Implies (Proof.MlKem.Scrubbed.encapsBodyContract X86_64.abi 32) :=
    { pre := by sig_implies_pre [Proof.MlKem.Scrubbed.encapsBodyContract, Spec.MlKem.encapsSig, encK, X86_64.abi, VG.X86_64.argRegs, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem768]
      post := by sig_implies_post [Proof.MlKem.Scrubbed.encapsBodyContract, Spec.MlKem.encapsSig, encK, X86_64.abi, VG.X86_64.argRegs, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem768]
      pub := by
        intro s₁ s₂ _ _ h
        sig_pub [Proof.MlKem.Scrubbed.encapsBodyContract, Spec.MlKem.encapsSig, encK, X86_64.abi, VG.X86_64.argRegs] at h
        obtain ⟨hsp, hb, hdi, hsi, hdx, hcx, h8⟩ := h
        exact ⟨hdi, hsi, hdx, hcx, h8, hsp, map_toNat_inj hb⟩
      sat := by sig_implies_sat [Proof.MlKem.Scrubbed.encapsBodyContract, Spec.MlKem.encapsSig, encK, X86_64.abi, VG.X86_64.argRegs, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem768] [encapsSat]
        using encapsSat 1184 1088 32768 }

theorem encaps_verified (v : Sample4Impl) :
    Verified X86_64.target (Impl.MlKem.X86_64.encaps v.callee) (Proof.MlKem.Scrubbed.encapsBodyContract X86_64.abi 32) :=
  encapsSel_verified (n := kem768.scr) (Nat.le_refl _) kpke768 v ek16HWf768 ekt16Wf768 ekWf768 calls768 encapsImp768
    (fun _ c b S B => by ek16_ctl v c b S B kpke768) (encaps_ctl v)

/-- The shared contract of `decaps`, from the contract its proofs are written against. -/
theorem decapsImp768 : (decapsK kem768).Implies (Proof.MlKem.Scrubbed.decapsBodyContract X86_64.abi 32) :=
    { pre := by sig_implies_pre [Proof.MlKem.Scrubbed.decapsBodyContract, Spec.MlKem.decapsSig, decapsK, X86_64.abi, VG.X86_64.argRegs, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem768]
      post := by sig_implies_post [Proof.MlKem.Scrubbed.decapsBodyContract, Spec.MlKem.decapsSig, decapsK, X86_64.abi, VG.X86_64.argRegs, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem768]
      pub := by
        intro s₁ s₂ _ _ h
        sig_pub [Proof.MlKem.Scrubbed.decapsBodyContract, Spec.MlKem.decapsSig, decapsK, X86_64.abi, VG.X86_64.argRegs] at h
        obtain ⟨hsp, hb, hdi, hsi, hdx, hcx⟩ := h
        exact ⟨hdi, hsi, hdx, hcx, hsp, map_toNat_inj hb⟩
      sat := by sig_implies_sat [Proof.MlKem.Scrubbed.decapsBodyContract, Spec.MlKem.decapsSig, decapsK, X86_64.abi, VG.X86_64.argRegs, kem768, Kem.ekLen, Kem.dkLen, Kem.ctLen, Params.ekLen, Params.dkLen, Params.ctLen, mlKem768] [decapsSat]
        using decapsSat }

theorem decaps_verified (v : Sample4Impl) :
    Verified X86_64.target (Impl.MlKem.X86_64.decaps v.callee) (Proof.MlKem.Scrubbed.decapsBodyContract X86_64.abi 32) :=
  decapsSel_verified (n := kem768.scr) (Nat.le_refl _) kpke768 v djHWf768 djtWf768 dcWf768 calls768 decapsImp768
    (fun _ c b S B => by ek16_ctl v c b S B kpke768) (by s4_ctl v)

end VG.Proof.MlKem.X86_64
