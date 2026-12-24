module

import VerifiedGarbage.Proof.MlKem.Bits
public import VerifiedGarbage.Impl.MlKem1024.AArch64.KeyGen
public import VerifiedGarbage.Proof.MlKem.Scrubbed
public import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Hole
public import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.Verified
public import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.Top
import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.ShapesCorrect
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.TCB.Axioms
import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Lit
meta import VerifiedGarbage.Proof.Sha3.AArch64.Neon.X2Lit
meta import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Hole
meta import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.Verified
meta import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.Top
meta import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.ShapesCorrect
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.TCB.Axioms
public import VerifiedGarbage.Proof.MlKem.AArch64.KemCommon
meta import VerifiedGarbage.Proof.MlKem.AArch64.KemCommon
public import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.Consts
meta import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.Consts
public import VerifiedGarbage.Spec.MlKem.Contract1024
meta import VerifiedGarbage.Spec.MlKem.Contract1024
public import VerifiedGarbage.Proof.MlKem.AArch64.KgH.Correct
meta import VerifiedGarbage.Proof.MlKem.AArch64.KgH.Correct
public import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.TopTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.PairTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.KemMatrixTiming
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.BeginTiming
import VerifiedGarbage.Proof.Framework.AArch64.Syms
public import VerifiedGarbage.Proof.MlKem.AArch64.KgH.Pair
public import VerifiedGarbage.Impl.MlKem.AArch64.Hybrid
public import VerifiedGarbage.Proof.MlKem.AArch64.Lay
public import VerifiedGarbage.Proof.MlKem.AArch64.Paired.State
import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.PairTiming
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.MlKem.AArch64.Paired.PairTiming
import VerifiedGarbage.Proof.Framework.AArch64.VectorCaller
import VerifiedGarbage.Proof.Framework.AArch64.VectorCallerI
import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.KeyGenPrefix
public import VerifiedGarbage.Impl.MlKem.AArch64.Kem16P
public import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Interface
meta import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.TopTiming
meta import VerifiedGarbage.Proof.MlKem.AArch64.Hybrid.PairTiming
meta import VerifiedGarbage.Proof.MlKem.AArch64.Optimized.KemMatrixTiming
meta import VerifiedGarbage.Proof.MlKem.AArch64.Paired.BeginTiming
meta import VerifiedGarbage.Proof.Framework.AArch64.Syms
meta import VerifiedGarbage.Proof.MlKem.AArch64.KgH.Pair
meta import VerifiedGarbage.Impl.MlKem.AArch64.Hybrid
meta import VerifiedGarbage.Proof.MlKem.AArch64.Lay
meta import VerifiedGarbage.Proof.MlKem.AArch64.Paired.State
meta import VerifiedGarbage.Proof.MlKem.AArch64.Kem16P.PairTiming
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.MlKem.AArch64.Paired.PairTiming
meta import VerifiedGarbage.Proof.Framework.AArch64.VectorCaller
import VerifiedGarbage.Proof.Framework.AArch64.VectorCallerI
meta import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.KeyGenPrefix
meta import VerifiedGarbage.Impl.MlKem.AArch64.Kem16P
meta import VerifiedGarbage.Proof.MlKem.AArch64.FixedHash.Interface

/-! ### `MlKem.AArch64.KgH.Top`, which only this module used -/

section

/-! ### `MlKem.AArch64.KgH.Timing`, which only this module used -/

section

/-! # The matrix with the rows of `t̂` between its pairs leaks only public data

`matrixRows_relCT`: two runs with the same pointers, stack pointer, `ρ` and
constant tables, through `Kem16P.kgMatrixRows`, leak the same: each hashing pair
by `Hybrid.pairMCode_relCT` (its timing depends on `ρ` alone; the blocks of
`ek` it absorbs by the taint analysis, `habs`), the final entry by
`Paired.lastCode_relCT`, and each row of `t̂` by the taint analysis, from the
pointers and the symbols (`hrow`). `firstK_relCT`: so do the first two pairs,
computing PRF outputs, by `Kem16P.pairPCode_relCT`. -/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.KeyGen
variable {sha3 : Impl.Sha3.AArch64.PairKernel}

open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KG VG.Proof.MlKem.AArch64
open VG.Proof.MlKem.AArch64.Optimized
open VG.Impl.MlKem.AArch64.Kem16 (rowsBy hashedBy kgRows kgPair)
open VG.Spec.Sha3 (bytesAt stateAt)

variable {P : KemLay}

/-- What both runs share: pointers, the stack pointer and `ρ`. -/
structure SameK (P : KemLay) (σ τ : State) : Prop where
  ptr : ∀ i, kA σ i = kA τ i
  sp : σ.sp = τ.sp
  rho : rhoK P σ = rhoK P τ

/-- Two runs at states that keep the invariant agree on the pointers in registers. -/
theorem kb_regs {σ τ s u : State} (sm : SameK P σ τ) (ks : KB P σ s) (ku : KB P τ u) :
    ∀ q ∈ [Reg.x25, .x26, .x27], s.gpr q = u.gpr q := fun q hq => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · rw [ks.x25, ku.x25, sm.ptr 0]
  · rw [ks.x26, ku.x26, sm.ptr 1]
  · rw [ks.x27, ku.x27, sm.ptr 3]

/-- Code after a load of `dk`'s pointer, from states that keep the invariant, leaks the same in two
runs that agree on the pointers: both load the same pointer, `SameK.ptr`, from the same public
address, `x27 + DK`. -/
theorem dk_taint {σ τ s u : State} (sm : SameK P σ τ)
    (ks : KB P σ s) (ku : KB P τ u) {c : Prog isa} {t : Reg}
    (symbols : ∀ name ∈ restSymbols, s.syms name = u.syms name)
    (hc : ∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [t, .x25, .x26, .x27]) c h).isSome = true)
    {tr ur : List Leak} {s' u' : State} (et : Exec isa (.seq (.block [.ldr .x t .x27 (DK P)]) c) s tr s')
    (eu : Exec isa (.seq (.block [.ldr .x t .x27 (DK P)]) c) u ur u') : tr = ur :=
  ld_taint [.x25, .x26, .x27] (b := .x27) (by decide) (by rw [ks.sp, ku.sp, sm.sp]) (kb_regs sm ks ku) symbols
    (by rw [ks.dk, ku.dk, sm.ptr 2]) hc et eu

/-- `dk_taint` for code with indirect calls of one function. -/
theorem dk_taintI {σ τ s u : State} (sm : SameK P σ τ)
    (ks : KB P σ s) (ku : KB P τ u) {c : Prog isa} {t : Reg} {Q : String → Prop}
    (symbols : ∀ name ∈ restSymbols, s.syms name = u.syms name)
    (called : ∀ n, Q n → s.syms n = u.syms n) (hqc : Code.IcallsP Q c)
    (hc : ∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [t, .x25, .x26, .x27])
      (Code.eraseI c) h).isSome = true)
    {tr ur : List Leak} {s' u' : State} (et : Exec isa (.seq (.block [.ldr .x t .x27 (DK P)]) c) s tr s')
    (eu : Exec isa (.seq (.block [.ldr .x t .x27 (DK P)]) c) u ur u') : tr = ur :=
  ld_taintI [.x25, .x26, .x27] (b := .x27) (by decide) (by rw [ks.sp, ku.sp, sm.sp]) (kb_regs sm ks ku) symbols
    called hqc (by rw [ks.dk, ku.dk, sm.ptr 2]) hc et eu

/-- The taint checks of row `i` of `t̂`: up to its encoding into `dk`, from the pointers, and that
encoding, from the pointers and `dk`'s, loaded into `x1`. -/
def RowTaint (P : KemLay) (i : Nat) : Prop :=
  (∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [.x25, .x26, .x27])
    (Kem16.kgRowFront P i) h).isSome = true) ∧
  ∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [.x1, .x25, .x26, .x27])
    (.seq (.block (ptrTo .x0 .x27 (TP P) ++ ptrTo .x1 .x1 (384 * P.k + 384 * i))) (.call "vg_mlkem_encode12" Impl.MlKem.AArch64.VecCodec.encode12.code)) h).isSome = true

/-- Both runs, from `σ` and from `τ`, keep `I`, with the same symbols. -/
def Both (σ τ : State) (I : State → State → Prop) (s u : State) : Prop :=
  I σ s ∧ I τ u ∧ s.syms "VG_MLKEM_REJ_SHUFFLE" = u.syms "VG_MLKEM_REJ_SHUFFLE" ∧
    ∀ name ∈ restSymbols, s.syms name = u.syms name

theorem Both.syms {σ τ s u t v : State} {I J : State → State → Prop} (H : Both σ τ I s u)
    {tr ur : List Leak} {c : Prog isa} (et : Exec isa c s tr t) (eu : Exec isa c u ur v)
    (ht : J σ t) (hv : J τ v) : Both σ τ J t v :=
  ⟨ht, hv, by rw [Exec.syms et, Exec.syms eu]; exact H.2.2.1,
    fun name hn => by rw [Exec.syms et, Exec.syms eu]; exact H.2.2.2 name hn⟩

/-- Both runs with `c` polynomials of the error, `n` entries and `r` rows. -/
abbrev KC (P : KemLay) (σ τ : State) (L : Prop) (c n r : Nat) : State → State → Prop :=
  Both σ τ fun s₀ => IC P s₀ L c n r

/-- Both runs after `n` entries, `r` rows and `h` blocks. -/
abbrev KRL (P : KemLay) (σ τ : State) (L : Prop) (n r h : Nat) : State → State → Prop :=
  Both σ τ fun s₀ => ILG P s₀ L n r h

/-- `KRL` with nothing to keep in the final entry's place. -/
abbrev KR (P : KemLay) (σ τ : State) : Nat → Nat → Nat → State → State → Prop := KRL P σ τ False

/-- What a row of `t̂` leaks. -/
theorem row_leaks {σ τ : State} (hp : Pre P σ) (hq : Pre P τ) (hr : Noise.Room P) (sm : SameK P σ τ) {L : Prop}
    {c n r : Nat} (hrc : r < c) (hn : P.k * (r + 1) ≤ n) (hrow : RowTaint P r) {s u t v : State} {tr ur : List Leak}
    (hs : IC P σ L c n r s) (hu : IC P τ L c n r u) (sy : ∀ name ∈ restSymbols, s.syms name = u.syms name)
    (et : Exec isa (Kem16.kgRow P r) s tr t) (eu : Exec isa (Kem16.kgRow P r) u ur v) : tr = ur := by
  have ks := hs.b.kb
  have ku := hu.b.kb
  obtain ⟨m, ta, tb, rfl, ea, eb⟩ := Paired.seq_parts et
  obtain ⟨m', ua, ub, rfl, fa, fb⟩ := Paired.seq_parts eu
  have km := (Paired.exec_post (row_core hp hr hrc hn hs) ea).1
  have km' := (Paired.exec_post (row_core hq hr hrc hn hu) fa).1
  rw [symbol_taint [.x25, .x26, .x27] (by rw [ks.sp, ku.sp, sm.sp]) (kb_regs sm ks ku) sy hrow.1 ea fa,
    dk_taint sm km km' (fun n hn => by rw [Exec.syms ea, Exec.syms fa]; exact sy n hn) hrow.2 eb fb]

/-- **A row of `t̂`** leaks only the pointers. -/
theorem row_relCT {σ τ : State} (hp : Pre P σ) (hq : Pre P τ) (hr : Noise.Room P) (sm : SameK P σ τ) {L : Prop}
    {n r h : Nat} (hrk : r < P.k) (hn : P.k * (r + 1) ≤ n) (hrow : RowTaint P r) :
    RelCT isa (KRL P σ τ L n r h) (Kem16.kgRow P r) (KRL P σ τ L n (r + 1) h) :=
  fun _ _ _ _ _ _ H et eu =>
    ⟨row_leaks hp hq hr sm hrk hn hrow H.1.toIC H.2.1.toIC H.2.2.2 et eu,
      H.syms et eu (Paired.exec_post (row_step hp hr hrk hn H.1) et) (Paired.exec_post (row_step hq hr hrk hn H.2.1) eu)⟩

/-- **A row of `t̂`** before any block of `ek` is absorbed leaks only the pointers. -/
theorem rowC_relCT {σ τ : State} (hp : Pre P σ) (hq : Pre P τ) (hr : Noise.Room P) (sm : SameK P σ τ) {L : Prop}
    {c n r : Nat} (hrc : r < c) (hn : P.k * (r + 1) ≤ n) (hrow : RowTaint P r) :
    RelCT isa (KC P σ τ L c n r) (Kem16.kgRow P r) (KC P σ τ L c n (r + 1)) :=
  fun _ _ _ _ _ _ H et eu =>
    ⟨row_leaks hp hq hr sm hrc hn hrow H.1 H.2.1 H.2.2.2 et eu,
      H.syms et eu (Paired.exec_post (row_stepC hp hr hrc hn H.1) et) (Paired.exec_post (row_stepC hq hr hrc hn H.2.1) eu)⟩

theorem seedBytes_same {σ τ s u : State} (sm : SameK P σ τ) {n n' : Nat} (hs : BInvW P σ n s) (hu : BInvW P τ n' u)
    (i : Nat) : Paired.seedBytes s.mem (kA σ 3+BitVec.ofNat 64 SB) i P.k =
      Paired.seedBytes u.mem (kA σ 3+BitVec.ofNat 64 SB) i P.k := by
  unfold Paired.seedBytes
  rw [hs.rho, sm.ptr 3, hu.rho, sm.rho]

theorem seeds_eq {σ τ s u : State} (hw : P.Wf) (sm : SameK P σ τ) {n n' : Nat}
    (hs : BInvW P σ n s) (hu : BInvW P τ n' u) (i : Nat) :
    Paired.seedState s.mem (kA σ 3+BitVec.ofNat 64 SB) i P.k =
      Paired.seedState u.mem (kA σ 3+BitVec.ofNat 64 SB) i P.k := by
  rw [Paired.seedState_eq _ _ (by lom) (by lom), Paired.seedState_eq _ _ (by lom) (by lom), seedBytes_same sm hs hu]

/-- **A hashing pair** leaks only the pointers and `ρ`. -/
theorem pairH_relCT {σ τ : State} (hp : Pre P σ) (hq : Pre P τ) (hk : Stk128K P σ) (hk' : Stk128K P τ)
    (hr : Noise.Room P) (sm : SameK P σ τ) {L : Prop} {p r h m : Nat} (hL : L → 2*p+2 < P.k*P.k)
    (he : 2*p+1 < P.k*P.k) (hm : m ≤ 3) (hb : ∀ k < m, 136*(h+k) < P.ekLen) (hhr : 136*(h+m) ≤ 384*r)
    (habs : ∀ blk, 136 * blk < (Kem16.kgSrc P).len → ∃ h, (taint.check (Taint.ofRegs [(Kem16.kgSrc P).r, .x27])
      (.block (Hybrid.absorbBlock (Kem16.kgSrc P) blk)) h).isSome = true) :
    RelCT isa (KRL P σ τ L (2*p) r h) (Hybrid.pairM sha3 SB SS AH P (Kem16.kgSrc P) (2*p) h m)
      (KRL P σ τ L (2*p+2) r (h+m)) := by
  intro s u tr ur t v H et eu
  have hw := hp.wf
  have hf := hw.facts
  have hkk : P.k * P.k ≤ 16 := hf.2.2.1
  have hoa : AH+544*(2*p)<65536 := by simp only [KG.AH]; omega_arith
  have hob : AH+544*(2*p+1)<65536 := by simp only [KG.AH]; omega_arith
  have ks := H.1.b.kb
  have ku := H.2.1.b.kb
  have ms := matrixTable_of hp ks H.1.tables
  have mu := matrixTable_of hq ku H.2.1.tables
  have ps := pair_input hp he ks ms
  have pu := pair_input hq he ku mu
  have hs := hash_inputK hp hk he ks H.1.tstk ms
  have hu := hash_inputK hq hk' he ku H.2.1.tstk mu
  rw [← sm.ptr 3, ← H.2.2.1] at pu
  rw [← sm.ptr 3, ← sm.ptr 1, ← H.2.2.1] at hu
  have hash₂ := H.2.1.hash
  rw [← sm.ptr 3, ← sm.ptr 1] at hash₂
  have ct := Hybrid.pairMCode_relCT (sha3 := sha3) (a := 2*p) (j := h) (m := m) P (Kem16.kgSrc P) (srcOkK hw)
    (by decide) (by decide) hoa hob ps hs pu hu (fun k hk _ => hb k hk) H.1.hash rfl hash₂ rfl
    (by rw [ks.sp, ku.sp, sm.sp]) (seeds_eq hw sm H.1.b H.2.1.b (2*p)) (seeds_eq hw sm H.1.b H.2.1.b (2*p+1)) habs
  exact ⟨(ct _ _ _ _ _ _ ⟨rfl, rfl⟩ (Hybrid.pairM_exec (sha3 := sha3) et) (Hybrid.pairM_exec (sha3 := sha3) eu)).1,
    H.syms et eu (Paired.exec_post (pair_step (sha3 := sha3) hp hk hr hL he hm hb hhr H.1) et)
      (Paired.exec_post (pair_step (sha3 := sha3) hq hk' hr hL he hm hb hhr H.2.1) eu)⟩

/-- **The final entry** of an odd matrix leaks only the pointers and `ρ`. -/
theorem lastX_relCT {σ τ : State} (hp : Pre P σ) (hq : Pre P τ) (hr : Noise.Room P) (sm : SameK P σ τ)
    (h3 : P.k = 3) {r h : Nat} :
    RelCT isa (KRL P σ τ True (P.k*P.k-1) r h) (Impl.MlKem.AArch64.Kem16P.kgLast sha3 P) (KR P σ τ (P.k*P.k) r h) := by
  intro s u tr ur t v H et eu
  have hw := hp.wf
  obtain ⟨he, xs⟩ := H.1.last trivial
  have xu := (H.2.1.last trivial).2
  have ks := H.1.b.kb
  have ku := H.2.1.b.kb
  have ps := last_input hp he ks (matrixTable_of hp ks H.1.tables)
  have pu := last_input hq he ku (matrixTable_of hq ku H.2.1.tables)
  rw [← sm.ptr 3, ← H.2.2.1] at pu
  have c4 : 4096 ≤ AH + 544 * (P.k * P.k - 1) := by
    rw [h3]; decide
  have hx : ∀ i < 504, u.mem (kA σ 3 + BitVec.ofNat 64 (AH + 544 * (P.k * P.k - 1)) + BitVec.ofNat 64 i) =
      xofByte (Paired.seedBytes u.mem (kA σ 3 + BitVec.ofNat 64 SB) (P.k * P.k - 1) P.k) i := by
    rw [sm.ptr 3]; intro i hi
    simp only [Paired.seedBytes, H.2.1.b.rho]
    exact xu i hi
  have ct := Kem16P.kgLastCode_relCT (sha3 := sha3) (by decide) (by decide) (by decide) (by lom) c4 (by lom) (by lom)
    ps pu (hp.args.rdisj (b₁:=3) (b₂:=3) (o₁:=SB) (l₁:=32) (o₂:=AH+544*(P.k*P.k-1)) (l₂:=544)
      (by decide) (by decide) (by kl) (matrixEntry_fit hw he) (by lom))
    (by rw [ks.sp, ku.sp, sm.sp]) (by rw [ks.x27, ku.x27, sm.ptr 3]) (seedBytes_same sm H.1.b H.2.1.b _)
    (fun i hi => by simp only [Paired.seedBytes, H.1.b.rho]; exact xs i hi) hx
  have hsy := H.syms et eu (J := fun s₀ => IL P s₀ (P.k*P.k) r h)
    (Paired.exec_post (lastX_step (sha3 := sha3) hp hr H.1) et) (Paired.exec_post (lastX_step (sha3 := sha3) hq hr H.2.1) eu)
  rw [Kem16P.kgLast_eq] at et eu
  exact ⟨(ct _ _ _ _ _ _ ⟨rfl, rfl⟩ et eu).1, hsy⟩

/-- What both runs hold after the third pair of an odd matrix. -/
abbrev AfterMix (P : KemLay) (s₀ s : State) : Prop :=
  IC P s₀ True 2 6 1 s ∧ PrfK P s₀ s.mem 5 ∧
    stateAt s.mem (kA s₀ 3) = Hybrid.hstate (bytesAt s.mem (kA s₀ 1) P.ekLen) 2 (Hybrid.dB (Kem16.kgSrc P))

/-- **The third pair of an odd matrix** leaks only the pointers and `ρ`. -/
theorem mix_relCT {σ τ : State} (hp : Pre P σ) (hq : Pre P τ) (hk : Stk128K P σ) (hk' : Stk128K P τ)
    (hr : Noise.Room P) (sm : SameK P σ τ) (h3 : P.k = 3)
    (habs : ∀ blk, 136 * blk < (Kem16.kgSrc P).len → ∃ h, (taint.check (Taint.ofRegs [(Kem16.kgSrc P).r, .x27])
      (.block (Hybrid.absorbBlock (Kem16.kgSrc P) blk)) h).isSome = true) :
    RelCT isa (KC P σ τ True 2 4 1) (Impl.MlKem.AArch64.Kem16P.kgPairMix sha3 P) (Both σ τ (AfterMix P)) := by
  intro s u tr ur t v H et eu
  have hw := hp.wf
  obtain ⟨-, h9⟩ := lastIdx_facts h3
  have he : 4 + 1 < P.k * P.k := by omega_using [h9]
  have ks := H.1.b.kb
  have ku := H.2.1.b.kb
  have ms := matrixTable_of hp ks H.1.tables
  have mu := matrixTable_of hq ku H.2.1.tables
  have ps := pair_input hp he ks ms
  have pu := pair_input hq he ku mu
  have ls := mix_layK hp hk h3 ks H.1.tstk ms
  have lu := mix_layK hq hk' h3 ku H.2.1.tstk mu
  have hsv := hp.sv
  have sv : SV P = TP P + 1088 := rfl
  have tp : TP P = AH + 544 * 9 + 544 * 3 + 544 := by
    rw [show TP P = AH + 544 * (P.k * P.k) + 544 * P.k + 544 from rfl, h9, h3]
  have fx3 : TP P + 168 * 5 + 128 ≤ kL P 3 := by omega_using [sv, hsv]
  have hx : AH + 544 * (4 + 2) ≤ TP P + 168 * 5 := by omega_using [tp]
  have is := inputX_K hp hk he hx fx3 ks H.1.tstk ms
  have iu := inputX_K hq hk' he hx fx3 ku H.2.1.tstk mu
  have hbo : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) 5 < 65536 := by
    simp only [Impl.MlKem.AArch64.Kem16P.bufOff, tp]; decide
  have h4 : 4096 ≤ Impl.MlKem.AArch64.Kem16P.bufOff (TP P) 5 := by
    simp only [Impl.MlKem.AArch64.Kem16P.bufOff, tp]; decide
  have hlen : 136 * 1 < (Kem16.kgSrc P).len := by simp only [Kem16.kgSrc, KemLay.ekLen, h3]; decide
  rw [← sm.ptr 3, ← H.2.2.1] at pu
  simp only [← sm.ptr 3, ← sm.ptr 1] at lu
  have iu' : Kem16P.InputX (kA σ 3 + BitVec.ofNat 64 SS) (kA σ 3 + BitVec.ofNat 64 (AH + 544 * 4))
      (kA σ 3 + BitVec.ofNat 64 (AH + 544 * (4 + 1))) (s.syms "VG_MLKEM_REJ_SHUFFLE") (kA σ 3)
      [R (kA σ) 3 (TP P + 168 * 5) 128] u := by
    simp only [R, sm.ptr 3, H.2.2.1]; exact iu
  have sp : s.sp = u.sp := by rw [ks.sp, ku.sp, sm.sp]
  have e := Kem16P.pairOf_relCT (sha3 := sha3) P (a := 4) (sq := Kem16P.sqMix sha3 (Kem16.kgSrc P) (TP P) 5)
    (by decide) (by decide) (by decide) (by decide) ps is pu iu'
    (J₁ := Kem16P.MixJ (Kem16.kgSrc P) (kA σ 3) (kA σ 3 + BitVec.ofNat 64 SG)
      (kA σ 3 + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) 5)) 5 s.mem
      (bytesAt s.mem (kA σ 1) (Kem16.kgSrc P).len))
    (J₂ := Kem16P.MixJ (Kem16.kgSrc P) (kA σ 3) (kA σ 3 + BitVec.ofNat 64 SG)
      (kA σ 3 + BitVec.ofNat 64 (Impl.MlKem.AArch64.Kem16P.bufOff (TP P) 5)) 5 u.mem
      (bytesAt u.mem (kA σ 1) (Kem16.kgSrc P).len))
    (fun m _ => ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩)
    (fun m _ => ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩)
    (fun m m' hf hj => mixJ_frame hp h3 m m' (by rw [ks.sp] at hf; exact hf) hj)
    (by
      rw [sm.ptr 3]
      exact fun m m' hf hj => mixJ_frame hq h3 m m' (by rw [ku.sp] at hf; exact hf) hj)
    (fun k hk v hv => Kem16P.sqMix_ok (TP P) (by decide) hbo (srcOkK hw) hlen rfl ls hk hv)
    (fun k hk v hv => Kem16P.sqMix_ok (TP P) (by decide) hbo (srcOkK hw) hlen rfl lu hk hv)
    (fun k hk v₁ v₂ h₁ h₂ => Kem16P.sqMix_relCT (TP P) (by decide) h4 (srcOkK hw) hlen ls lu sp hk h₁ h₂
      fun b hb => habs b (by omega_using [hb, hlen]))
    sp (seeds_eq hw sm H.1.b H.2.1.b 4) (seeds_eq hw sm H.1.b H.2.1.b (4 + 1)) et eu
  exact ⟨e, H.syms et eu (Paired.exec_post (mix_step (sha3 := sha3) hp hk hr h3 H.1) et)
    (Paired.exec_post (mix_step (sha3 := sha3) hq hk' hr h3 H.2.1) eu)⟩

/-- The taint check of `e[2]`'s polynomial, of an odd matrix. -/
def Out5Taint (P : KemLay) : Prop :=
  ∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [.x25, .x26, .x27])
    (Impl.MlKem.AArch64.Kem16P.kgOut P 5) h).isSome = true

theorem out5_relCT {σ τ : State} (hp : Pre P σ) (hq : Pre P τ) (hr : Noise.Room P) (sm : SameK P σ τ) (h3 : P.k = 3)
    (ho : Out5Taint P) :
    RelCT isa (Both σ τ (AfterMix P)) (Impl.MlKem.AArch64.Kem16P.kgOut P 5) (KRL P σ τ True 6 1 2) := by
  intro s u tr ur t v H et eu
  have ks := H.1.1.b.kb
  have ku := H.2.1.1.b.kb
  exact ⟨symbol_taint [.x25, .x26, .x27] (by rw [ks.sp, ku.sp, sm.sp]) (kb_regs sm ks ku) H.2.2.2 ho et eu,
    H.syms et eu (Paired.exec_post (out5_step hp hr h3 H.1.1 H.1.2.1 H.1.2.2) et)
      (Paired.exec_post (out5_step hq hr h3 H.2.1.1 H.2.1.2.1 H.2.1.2.2) eu)⟩

/-- `n` steps, each a list of programs, by a relational invariant `I i` before step `i`. -/
theorem relcts_flatMap_range {f : Nat → List (Prog isa)} {I : Nat → State → State → Prop} :
    ∀ {n : Nat}, (∀ i < n, RelCTs (I i) (f i) (I (i + 1))) → RelCTs (I 0) ((List.range n).flatMap f) (I n)
  | 0, _ => fun _ _ h => h
  | n + 1, hf => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact RelCTs.append (relcts_flatMap_range fun i hi => hf i (by omega_arith)) (hf n (by omega_arith))

/-- Rows `a` to `b - 1` of `t̂` leak only the pointers. -/
theorem rows_relCT {σ τ : State} (hp : Pre P σ) (hq : Pre P τ) (hr : Noise.Room P) (sm : SameK P σ τ)
    (hrow : ∀ i < P.k, RowTaint P i) {n h : Nat} :
    ∀ (d a b : Nat), b - a = d → a ≤ b → b ≤ P.k → P.k * b ≤ n →
      RelCTs (KR P σ τ n a h) (kgRows P a b) (KR P σ τ n b h)
  | 0, a, b, hd, hab, _, _ => by
    have e : b = a := by omega_arith
    subst e
    simp only [kgRows, Nat.sub_self, List.range'_zero, List.map_nil, RelCTs]
    exact fun _ _ h => h
  | d + 1, a, b, hd, hab, hbk, hn => by
    have e : kgRows P a b = Kem16.kgRow P a :: kgRows P (a + 1) b := by
      simp only [kgRows, hd, show b - (a + 1) = d by omega_arith, List.range'_succ, List.map_cons]
    rw [e]
    exact ⟨_, row_relCT hp hq hr sm (r := a) (by omega_arith)
      (Nat.le_trans (Nat.mul_le_mul_left _ (by omega_arith)) hn) (hrow a (by omega_arith)),
      rows_relCT hp hq hr sm hrow d (a + 1) b (by omega_arith) (by omega_arith) hbk hn⟩

/-- Pair `p` of the matrix and the rows of `t̂` it completes leak only the pointers and `ρ`. -/
theorem pairRows_relCT {σ τ : State} (hp : Pre P σ) (hq : Pre P τ) (hk : Stk128K P σ) (hk' : Stk128K P τ)
    (hr : Noise.Room P) (sm : SameK P σ τ)
    (habs : ∀ blk, 136 * blk < (Kem16.kgSrc P).len → ∃ h, (taint.check (Taint.ofRegs [(Kem16.kgSrc P).r, .x27])
      (.block (Hybrid.absorbBlock (Kem16.kgSrc P) blk)) h).isSome = true)
    (hrow : ∀ i < P.k, RowTaint P i)
    {p : Nat} (hp' : p < P.k * P.k / 2) :
    RelCTs (KR P σ τ (2 * p) (rowsBy P p) (hashedBy P p)) (kgPair sha3 P p :: kgRows P (rowsBy P p) (rowsBy P (p + 1)))
      (KR P σ τ (2 * (p + 1)) (rowsBy P (p + 1)) (hashedBy P (p + 1))) := by
  have hw := hp.wf
  have hf := hw.facts
  have hek : 384 * P.k < P.ekLen := by simp only [KemLay.ekLen]; omega_arith
  have hmono := rowsBy_mono P p
  have hle := rowsBy_le P (p + 1)
  have hrk := rowsBy_le P p
  have pc := pairH_relCT (sha3 := sha3) hp hq hk hk' hr sm (p := p) (r := rowsBy P p) (h := hashedBy P p)
    (m := hashedBy P (p + 1) - hashedBy P p) False.elim (by omega_arith)
    (by simp only [hashedBy]; omega_arith) (fun k hk' => by
      have := Nat.mul_le_mul_left 384 hrk
      have h3 := hashed_le P (p + 1)
      simp only [hashedBy] at h3 hk' ⊢
      have : 136 * (384 * rowsBy P p / 136) ≤ 384 * rowsBy P p := Nat.mul_div_le _ _
      omega_arith) (by
      rw [← hashed_succ]
      have hA : hashedBy P p ≤ 384 * rowsBy P p / 136 :=
        (Nat.le_div_iff_mul_le (by decide)).2 (by have := hashed_le P p; omega_arith)
      have hB : 136 * (384 * rowsBy P p / 136) ≤ 384 * rowsBy P p := Nat.mul_div_le _ _
      simp only [hashedBy]
      have := Nat.min_le_right 3 (384 * rowsBy P p / 136 - hashedBy P p)
      omega_arith) habs
  rw [← hashed_succ] at pc
  exact ⟨_, pc, rows_relCT hp hq hr sm hrow (rowsBy P (p + 1) - rowsBy P p) (rowsBy P p) (rowsBy P (p + 1))
    rfl hmono hle (Nat.le_trans (rowsBy_mul P (p + 1)) (by omega_arith))⟩

/-- **The matrix after its first two pairs, and the rows of `t̂`,** leak only the pointers and `ρ`. -/
theorem matrixRows_relCT {σ τ : State} (hp : Pre P σ) (hq : Pre P τ) (hk : Stk128K P σ) (hk' : Stk128K P τ)
    (hr : Noise.Room P) (sm : SameK P σ τ) (hk3 : 3 ≤ P.k)
    (habs : ∀ blk, 136 * blk < (Kem16.kgSrc P).len → ∃ h, (taint.check (Taint.ofRegs [(Kem16.kgSrc P).r, .x27])
      (.block (Hybrid.absorbBlock (Kem16.kgSrc P) blk)) h).isSome = true)
    (hrow : ∀ i < P.k, RowTaint P i) (hs : Impl.MlKem.AArch64.Kem16P.single P = false) :
    RelCTs (KR P σ τ 4 0 0) (Impl.MlKem.AArch64.Kem16P.kgMatrixRows sha3 P)
      (KR P σ τ (P.k * P.k) P.k (hashedBy P (P.k * P.k / 2))) := by
  have hw := hp.wf
  have hf := hw.facts
  have hkk := Nat.mul_le_mul hk3 hk3
  have h2 := (rowsBy_two (P := P) hk3).2
  have first := rows_relCT hp hq hr sm hrow (n := 4) (h := 0) (rowsBy P 2) 0 (rowsBy P 2) (by omega_arith)
    (Nat.zero_le _) (rowsBy_le P 2) (rowsBy_mul P 2)
  have pairs := relcts_flatMap_range (n := P.k * P.k / 2 - 2)
    (I := fun q => KR P σ τ (2 * (q + 2)) (rowsBy P (q + 2)) (hashedBy P (q + 2)))
    (f := fun q => kgPair sha3 P (q + 2) :: kgRows P (rowsBy P (q + 2)) (rowsBy P (q + 3)))
    (fun q hq' => pairRows_relCT hp hq hk hk' hr sm habs hrow (p := q + 2) (by omega_arith))
  have e2 : P.k * P.k / 2 - 2 + 2 = P.k * P.k / 2 := by omega_arith
  simp only [e2] at pairs
  rw [show 2 * (0 + 2) = 4 from rfl, show (0 : Nat) + 2 = 2 from rfl, h2] at pairs
  unfold Impl.MlKem.AArch64.Kem16P.kgMatrixRows Impl.MlKem.AArch64.Kem16P.pairs
  rw [hs, ite_eq_right Bool.false_ne_true]
  have he : P.k * P.k % 2 ≠ 1 := of_decide_eq_false hs
  have e : 2 * (P.k * P.k / 2) = P.k * P.k := by omega_using [he]
  have er : rowsBy P (P.k * P.k / 2) = P.k := by
    simp only [rowsBy, e, Nat.mul_div_cancel_left _ (show 0 < P.k by omega_arith), Nat.min_self]
  rw [e, er] at pairs
  exact RelCTs.append first pairs

/-- **An odd matrix after its first two pairs, and the rows of `t̂`,** leak only the pointers and `ρ`. -/
theorem matrixRows_odd_relCT {σ τ : State} (hp : Pre P σ) (hq : Pre P τ) (hk : Stk128K P σ) (hk' : Stk128K P τ)
    (hr : Noise.Room P) (sm : SameK P σ τ) (h3 : P.k = 3)
    (habs : ∀ blk, 136 * blk < (Kem16.kgSrc P).len → ∃ h, (taint.check (Taint.ofRegs [(Kem16.kgSrc P).r, .x27])
      (.block (Hybrid.absorbBlock (Kem16.kgSrc P) blk)) h).isSome = true)
    (hrow : ∀ i < P.k, RowTaint P i) (ho : Out5Taint P) (hs : Impl.MlKem.AArch64.Kem16P.single P = true) :
    RelCTs (KC P σ τ True 2 4 0) (Impl.MlKem.AArch64.Kem16P.kgMatrixRows sha3 P)
      (KR P σ τ (P.k * P.k) P.k (hashedBy P (P.k * P.k / 2))) := by
  obtain ⟨-, h9⟩ := lastIdx_facts h3
  obtain ⟨b3, b4⟩ := hashed_odd h3
  obtain r0 := rowC_relCT hp hq hr sm (L := True) (c := 2) (n := 4) (r := 0) (by decide) (by omega_using [h3])
    (hrow 0 (by omega_using [h3]))
  obtain r1 := row_relCT hp hq hr sm (L := True) (n := 6) (r := 1) (h := 2) (by omega_using [h3]) (by omega_using [h3])
    (hrow 1 (by omega_using [h3]))
  obtain p3 := pairH_relCT (sha3 := sha3) hp hq hk hk' hr sm (L := True) (p := 3) (r := 2) (h := 2) (m := 3)
    (fun _ => by omega_using [h9]) (by omega_using [h9]) (by decide)
    (fun k hk' => by simp only [KemLay.ekLen, h3]; omega_using [hk']) (by decide) habs
  obtain l := lastX_relCT (sha3 := sha3) hp hq hr sm h3 (r := 2) (h := 5)
  obtain r2 := row_relCT hp hq hr sm (L := False) (n := P.k * P.k) (r := 2) (h := 5) (by omega_using [h3])
    (by rw [h3]) (hrow 2 (by omega_using [h3]))
  rw [show P.k * P.k - 1 = 2 * 3 + 2 by rw [h9]] at l
  rw [show (2 : Nat) + 1 = P.k by rw [h3]] at r2
  unfold Impl.MlKem.AArch64.Kem16P.kgMatrixRows kgPair
  rw [hs, ite_eq_left rfl, b3, b4, show P.k * P.k / 2 = 4 by rw [h9], b4]
  exact ⟨_, r0, _, mix_relCT (sha3 := sha3) hp hq hk hk' hr sm h3 habs, _, out5_relCT hp hq hr sm h3 ho,
    _, r1, _, p3, _, l, _, r2, fun _ _ h => h⟩

/-! ## The first two pairs -/

/-- Both runs after `G`, `n` entries of `Â` and the first `c` PRF outputs. -/
abbrev KF (P : KemLay) (σ τ : State) (n c : Nat) : State → State → Prop := Both σ τ fun s₀ => FInv P s₀ n c

/-- **Pair `p < 2`** computing PRF outputs leaks only the pointers and `ρ`. -/
theorem firstK_relCT {σ τ : State} (hp : Pre P σ) (hq : Pre P τ) (hk : Stk128K P σ) (hk' : Stk128K P τ)
    (sm : SameK P σ τ) (hk3 : 3 ≤ P.k) {p : Nat} (hp2 : p < 2) :
    RelCT isa (KF P σ τ (2 * p) (3 * p)) (Impl.MlKem.AArch64.Kem16P.kgPairP sha3 P p)
      (KF P σ τ (2 * p + 2) (3 * p + 3)) := by
  intro s u tr ur t v H et eu
  have hw := hp.wf
  have hf := hw.facts
  have hkk : P.k * P.k ≤ 16 := hf.2.2.1
  have he : 2 * p + 1 < P.k * P.k := by
    have := Nat.mul_le_mul hk3 hk3; omega_arith
  have hN : 3 * p + 3 ≤ 6 := by omega_arith
  have hoa : AH + 544 * (2 * p) < 65536 := by simp only [KG.AH]; omega_arith
  have hob : AH + 544 * (2 * p + 1) < 65536 := by simp only [KG.AH]; omega_arith
  have h3 := kL_le hw 3
  have hsv := hp.sv
  have sv : SV P = TP P + 1088 := rfl
  have tp : TP P = AH + 544 * (P.k * P.k) + 544 * P.k + 544 := rfl
  have cA : 3648 ≤ AH := by decide
  have hbo : Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (3 * p + 2) < 65536 := by
    simp only [Impl.MlKem.AArch64.Kem16P.bufOff]; omega_using [h3, hsv, sv, hp2]
  have h4 : 4096 ≤ Impl.MlKem.AArch64.Kem16P.bufOff (TP P) (3 * p) := by
    simp only [Impl.MlKem.AArch64.Kem16P.bufOff]; omega_using [tp, cA]
  have ks := H.1.b.kb
  have ku := H.2.1.b.kb
  have ms := matrixTable_of hp ks H.1.tables
  have mu := matrixTable_of hq ku H.2.1.tables
  have ps := pair_input hp he ks ms
  have pu := pair_input hq he ku mu
  have hs := prf_inputK hp hk he hN ks H.1.tstk ms
  have hu := prf_inputK hq hk' he hN ku H.2.1.tstk mu
  rw [← sm.ptr 3, ← H.2.2.1] at pu hu
  have ct := Kem16P.pairPCode_relCT (sha3 := sha3) P SG (TP P) (a := 2 * p) (N₀ := 3 * p) (m := 3) (by omega_arith)
    hbo h4 (by decide) (by decide) hoa hob ps hs pu hu rfl (by decide) rfl
    (by rw [ks.sp, ku.sp, sm.sp]) (seeds_eq hw sm H.1.b H.2.1.b _) (seeds_eq hw sm H.1.b H.2.1.b _)
  have ht := Paired.exec_post (first_step (sha3 := sha3) hp hk hp2 hk3 H.1) et
  have hv := Paired.exec_post (first_step (sha3 := sha3) hq hk' hp2 hk3 H.2.1) eu
  have hsy := H.syms et eu (J := fun s₀ => FInv P s₀ (2 * p + 2) (3 * p + 3)) ht hv
  unfold Impl.MlKem.AArch64.Kem16P.kgPairP at et eu
  exact ⟨(ct _ _ _ _ _ _ ⟨rfl, rfl⟩ (Kem16P.pairP_exec (sha3 := sha3) et) (Kem16P.pairP_exec (sha3 := sha3) eu)).1, hsy⟩

/-- **The second pair of an odd matrix**, squeezing the final entry's stream, leaks only the pointers and `ρ`. -/
theorem xof_relCT {σ τ : State} (hp : Pre P σ) (hq : Pre P τ) (hk : Stk128K P σ) (hk' : Stk128K P τ)
    (sm : SameK P σ τ) (h3 : P.k = 3) :
    RelCT isa (KF P σ τ 2 3) (Impl.MlKem.AArch64.Kem16P.kgPairXof sha3 P)
      (Both σ τ fun s₀ s => FInv P s₀ 4 3 s ∧ XofK P s₀ s.mem) := by
  intro s u tr ur t v H et eu
  have hw := hp.wf
  obtain ⟨hl, h9⟩ := lastIdx_facts h3
  have he : 2 + 1 < P.k * P.k := by omega_using [h9]
  have ks := H.1.b.kb
  have ku := H.2.1.b.kb
  have ms := matrixTable_of hp ks H.1.tables
  have mu := matrixTable_of hq ku H.2.1.tables
  have ps := pair_input hp he ks ms
  have pu := pair_input hq he ku mu
  have ls := xof_layK hp hk h3 ks H.1.tstk ms
  have lu := xof_layK hq hk' h3 ku H.2.1.tstk mu
  have fA : AH + 544 * Impl.MlKem.AArch64.Kem16P.lastIdx P + 544 ≤ kL P 3 := by
    rw [hl]; exact matrixEntry_fit (e := 8) hw (by omega_using [h9])
  have fx3 : AH + 544 * Impl.MlKem.AArch64.Kem16P.lastIdx P + 504 ≤ kL P 3 := by omega_using [fA]
  have hx : AH + 544 * (2 + 2) ≤ AH + 544 * Impl.MlKem.AArch64.Kem16P.lastIdx P := by rw [hl]; decide
  have is := inputX_K hp hk he hx fx3 ks H.1.tstk ms
  have iu := inputX_K hq hk' he hx fx3 ku H.2.1.tstk mu
  rw [← sm.ptr 3, ← H.2.2.1] at pu
  simp only [← sm.ptr 3, ← sm.ptr 1] at lu
  have iu' : Kem16P.InputX (kA σ 3 + BitVec.ofNat 64 SS) (kA σ 3 + BitVec.ofNat 64 (AH + 544 * 2))
      (kA σ 3 + BitVec.ofNat 64 (AH + 544 * (2 + 1))) (s.syms "VG_MLKEM_REJ_SHUFFLE") (kA σ 3)
      [R (kA σ) 3 (AH + 544 * Impl.MlKem.AArch64.Kem16P.lastIdx P) 504] u := by
    simp only [R, sm.ptr 3, H.2.2.1]; exact iu
  have sp : s.sp = u.sp := by rw [ks.sp, ku.sp, sm.sp]
  have e := Kem16P.pairOf_relCT (sha3 := sha3) P (a := 2) (sq := Kem16P.sqXof sha3 P)
    (by decide) (by decide) (by decide) (by decide) ps is pu iu'
    (J₁ := Kem16P.XofJ (kA σ 3) (kA σ 3 + BitVec.ofNat 64 (AH + 544 * Impl.MlKem.AArch64.Kem16P.lastIdx P))
      (Paired.seedState s.mem (kA σ 3 + BitVec.ofNat 64 SB) (Impl.MlKem.AArch64.Kem16P.lastIdx P) P.k))
    (J₂ := Kem16P.XofJ (kA σ 3) (kA σ 3 + BitVec.ofNat 64 (AH + 544 * Impl.MlKem.AArch64.Kem16P.lastIdx P))
      (Paired.seedState u.mem (kA σ 3 + BitVec.ofNat 64 SB) (Impl.MlKem.AArch64.Kem16P.lastIdx P) P.k))
    (fun m _ => ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun h => absurd h (by decide)⟩)
    (fun m _ => ⟨fun j hj => absurd hj (Nat.not_lt_zero j), fun h => absurd h (by decide)⟩)
    (fun m m' hf hj => xofJ_frame hp h3 m m' (by rw [ks.sp] at hf; exact hf) hj)
    (by
      rw [sm.ptr 3]
      exact fun m m' hf hj => xofJ_frame hq h3 m m' (by rw [ku.sp] at hf; exact hf) hj)
    (fun k hk v hv => Kem16P.sqXof_ok P (by rw [hl]; decide) rfl ls hk hv)
    (fun k hk v hv => Kem16P.sqXof_ok P (by rw [hl]; decide) rfl lu hk hv)
    (fun k hk v₁ v₂ h₁ h₂ => Kem16P.sqXof_relCT P (by rw [hl]; decide) ls lu sp hk h₁ h₂)
    sp (seeds_eq hw sm H.1.b H.2.1.b 2) (seeds_eq hw sm H.1.b H.2.1.b (2 + 1)) et eu
  exact ⟨e, H.syms et eu (Paired.exec_post (xof_step (sha3 := sha3) hp hk h3 H.1) et)
    (Paired.exec_post (xof_step (sha3 := sha3) hq hk' h3 H.2.1) eu)⟩

end VG.Proof.MlKem.AArch64.KeyGen

end

end


/-! # The key generation hashing `ek` during the matrix: constant time

What two runs with the same public inputs leak is the same, piece by piece, for
`KgH/Matrix.lean`: `G` by the taint analysis from the arguments (`ha`), the first two pairs
by `firstK_relCT`, the noise and the encodings of `ŝ` (`hpre`) and the tail
(`htail`) by the taint analysis from the pointers and the symbols, and the rest
of the matrix with the rows of `t̂` by `matrixRows_relCT`. -/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.KeyGen
variable {sha3 : Impl.Sha3.AArch64.PairKernel}

open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Impl.MlKem.AArch64.KG VG.Proof.MlKem.AArch64
open VG.Proof.MlKem.AArch64.Optimized
open VG.Proof.MlKem.AArch64.Hybrid (TStk entryContractS entryS_tables entryS_symbols frame)
open VG.Spec.Sha3 (bytesAt)
open VG.Proof.MlKem

variable {P : KemLay}

/-- `keyGenAArch64 P`, with 128 bytes of stack. -/
def keyGenAArch64S (P : KemLay) : Contract AArch64.isa where
  pre s :=
    let seed : Region := ⟨s.gpr .x0, 64⟩
    let ek : Region := ⟨s.gpr .x1, P.ekLen⟩
    let dk : Region := ⟨s.gpr .x2, P.dkLen⟩
    let scratch : Region := ⟨s.gpr .x3, P.scl⟩
    let stack : Region := ⟨s.sp - 128, 128⟩
    s.rd = [seed] ∧ s.wr = [ek, dk, scratch] ∧ seed.Disjoint ek ∧ seed.Disjoint dk ∧
    seed.Disjoint scratch ∧ ek.Disjoint dk ∧ ek.Disjoint scratch ∧ dk.Disjoint scratch ∧
    128 ≤ s.sp.toNat ∧ stack.Disjoint seed ∧ stack.Disjoint ek ∧ stack.Disjoint dk ∧
    stack.Disjoint scratch
  post := (keyGenAArch64 P).post
  pub := (keyGenAArch64 P).pub

theorem preKS {s : State} (h : (keyGenAArch64S P).pre s) :
    (keyGenAArch64 P).pre s ∧ 128 ≤ s.sp.toNat ∧ ∀ b < 4, (frame s.sp).Disjoint ⟨kA s b, kL P b⟩ := by
  obtain ⟨rd, wr, d01, d02, d03, d12, d13, d23, sp128, k0, k1, k2, k3⟩ := h
  have sub : Region.Sub ⟨s.sp - 64, 64⟩ (frame s.sp) := below_sub (by decide) (by decide)
  refine ⟨⟨rd, wr, d01, d02, d03, d12, d13, d23, by omega_using [sp128],
    k0.sub_left sub, k1.sub_left sub, k2.sub_left sub, k3.sub_left sub⟩, sp128, ?_⟩
  intro b hb
  rcases (by omega_using [hb] : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl
  · exact k0
  · exact k1
  · exact k2
  · exact k3

/-! ## The noise and `ŝ` -/

/-- The taint checks of `Kem16P.kgPre`: the noise, from the pointers; each encoding of `ŝ`, from
the pointers and `dk`'s, loaded into `x1`; the all-zero third state; and, of an odd matrix, the
polynomial of the noise computed later. -/
def PreTaint (sha3 : Impl.Sha3.AArch64.PairKernel) (P : KemLay) : Prop :=
  (∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [.x25, .x26, .x27])
    (seqs (Kem16P.kgNoise sha3 P)) h).isSome = true) ∧
  (∀ j < P.k, ∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [.x1, .x25, .x26, .x27])
    (.seq (.block (ptrTo .x0 .x27 (sOff P j) ++ ptrTo .x1 .x1 (384 * j))) (.call "vg_mlkem_encode12" Impl.MlKem.AArch64.VecCodec.encode12.code)) h).isSome = true) ∧
  (∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [.x25, .x26, .x27])
    (.block (zeroState .x27 ST)) h).isSome = true) ∧
  (Kem16P.single P = true → Out5Taint P)

/-- Both runs while `ŝ` is encoded, with the same symbols. -/
def KE (P : KemLay) (σ τ : State) (c j : Nat) (s u : State) : Prop :=
  (∃ mB mN w, EncodeInvW P σ c mB mN w 4 j s) ∧ (∃ mB mN w, EncodeInvW P τ c mB mN w 4 j u) ∧
    ∀ name ∈ restSymbols, s.syms name = u.syms name

/-- **The noise, `ŝ` into `dk` and the all-zero third state** leak only the pointers. -/
theorem pre_leaks {σ τ : State} (hp : Pre P σ) (hq : Pre P τ) (hr : Noise.Room P) (hk3 : 3 ≤ P.k)
    (sm : SameK P σ τ) (hpre : PreTaint sha3 P) {c : Nat} (hck : c ≤ P.k) {s u t v : State}
    (ks : KB P σ s) (ku : KB P τ u) (sy : ∀ name ∈ restSymbols, s.syms name = u.syms name)
    (ns : WPs (Kem16P.kgNoise sha3 P) s (NK P σ s (P.k + c))) (nu : WPs (Kem16P.kgNoise sha3 P) u (NK P τ u (P.k + c)))
    {tr ur : List Leak}
    (et : Exec isa (Kem16P.kgPre sha3 P) s tr t) (eu : Exec isa (Kem16P.kgPre sha3 P) u ur v) : tr = ur := by
  unfold Kem16P.kgPre at et eu
  rw [List.append_assoc] at et eu
  have hn : Kem16P.kgNoise sha3 P ≠ [] := by unfold Kem16P.kgNoise; split <;> simp
  have hn' : ((List.range P.k).map fun j => Kem16.enc12WArg (sOff P j) (DK P) (384 * j)) ++
      (if Kem16P.single P then [] else [.block (zeroState .x27 ST)]) ≠ [] := fun h => by
    have := List.range_eq_nil.mp (List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1)
    omega_using [this, hk3]
  obtain ⟨m, ta, tb, rfl, ea, eb⟩ := seqs_append_parts hn hn' et
  obtain ⟨m', ua, ub, rfl, fa, fb⟩ := seqs_append_parts hn hn' eu
  have nm := Paired.exec_post (WPs.seqs hn ns) ea
  have nm' := Paired.exec_post (WPs.seqs hn nu) fa
  have rel : RelCTs (KE P σ τ c 0) (((List.range P.k).map fun j => Kem16.enc12WArg (sOff P j) (DK P) (384 * j)) ++
      (if Kem16P.single P then [] else [.block (zeroState .x27 ST)])) fun _ _ => True := by
    refine RelCTs.append (R := KE P σ τ c P.k) (Q := fun _ _ => True) (RelCTs.range (n := P.k) (I := KE P σ τ c)
      (f := fun j => Kem16.enc12WArg (sOff P j) (DK P) (384 * j)) fun j hj => ?_) ?_
    · intro s u tr ur t v ⟨⟨_, _, _, hs⟩, ⟨_, _, _, hu⟩, sy⟩ et eu
      exact ⟨dk_taint sm hs.c.kb hu.c.kb (t := .x1) sy (hpre.2.1 j hj) et eu,
        ⟨_, _, _, Paired.exec_post (encode_stepW hp hr hck hj hs) et⟩,
        ⟨_, _, _, Paired.exec_post (encode_stepW hq hr hck hj hu) eu⟩,
        fun n hn => by rw [Exec.syms et, Exec.syms eu]; exact sy n hn⟩
    · split
      · exact fun _ _ _ => trivial
      · refine ⟨fun _ _ => True, ?_, fun _ _ _ => trivial⟩
        intro s u tr ur t v ⟨⟨_, _, _, hs⟩, ⟨_, _, _, hu⟩, sy⟩ et eu
        exact ⟨symbol_taint [.x25, .x26, .x27] (by rw [hs.c.kb.sp, hu.c.kb.sp, sm.sp])
          (kb_regs sm hs.c.kb hu.c.kb) sy hpre.2.2.1 et eu, trivial⟩
  rw [symbol_taint [.x25, .x26, .x27] (by rw [ks.sp, ku.sp, sm.sp]) (kb_regs sm ks ku) sy hpre.1 ea fa,
    ((RelCTs.seqs hn' rel) _ _ _ _ _ _ ⟨⟨_, _, _, nm.encode⟩, ⟨_, _, _, nm'.encode⟩,
      fun n hn => by rw [Exec.syms ea, Exec.syms fa]; exact sy n hn⟩ eb fb).1]

/-- **After `G` and the first pair**, up to the tail, the key generation leaks only the pointers and `ρ`. -/
theorem middle_relCT {σ τ : State} (hp : Pre P σ) (hq : Pre P τ) (hk : Stk128K P σ) (hk' : Stk128K P τ)
    (hr : Noise.Room P) (sm : SameK P σ τ) (hk3 : 3 ≤ P.k)
    (depthP : (Kem16P.kgPre sha3 P).aarch64Depth ≤ 4) (hpre : PreTaint sha3 P) (hrow : ∀ i < P.k, RowTaint P i)
    (habs : ∀ blk, 136 * blk < (Kem16.kgSrc P).len → ∃ h, (taint.check (Taint.ofRegs [(Kem16.kgSrc P).r, .x27])
      (.block (Hybrid.absorbBlock (Kem16.kgSrc P) blk)) h).isSome = true) :
    RelCTs (KF P σ τ 2 3) [Kem16P.kgPair1 sha3 P, Kem16P.kgPre sha3 P, seqs (Kem16P.kgMatrixRows sha3 P)]
      (KR P σ τ (P.k * P.k) P.k (Kem16.hashedBy P (P.k * P.k / 2))) := by
  unfold Kem16P.kgPair1
  cases hs : Kem16P.single P
  · rw [ite_eq_right Bool.false_ne_true]
    refine ⟨KF P σ τ 4 6, firstK_relCT (sha3 := sha3) hp hq hk hk' sm hk3 (p := 1) (by decide), KR P σ τ 4 0 0, ?_, _,
      RelCTs.seqs (matrixRows_ne_nil (sha3 := sha3) P hk3)
        (matrixRows_relCT (sha3 := sha3) hp hq hk hk' hr sm hk3 habs hrow hs), fun _ _ h => h⟩
    intro s u tr ur t v H et eu
    exact ⟨pre_leaks hp hq hr hk3 sm hpre (Nat.le_refl _) H.1.b.kb H.2.1.b.kb H.2.2.2
        (noiseK_ok hp hr hk3 hs H.1) (noiseK_ok hq hr hk3 hs H.2.1) et eu,
      H.syms et eu (Paired.exec_post (pre_ok (sha3 := sha3) hp hr hk3 hs H.1 depthP) et)
        (Paired.exec_post (pre_ok (sha3 := sha3) hq hr hk3 hs H.2.1 depthP) eu)⟩
  · have h3 := three_of_single hp.wf hk3 hs
    rw [ite_eq_left rfl]
    refine ⟨_, xof_relCT (sha3 := sha3) hp hq hk hk' sm h3, KC P σ τ True 2 4 0, ?_, _,
      RelCTs.seqs (matrixRows_ne_nil (sha3 := sha3) P hk3)
        (matrixRows_odd_relCT (sha3 := sha3) hp hq hk hk' hr sm h3 habs hrow (hpre.2.2.2 hs) hs), fun _ _ h => h⟩
    intro s u tr ur t v H et eu
    exact ⟨pre_leaks hp hq hr hk3 sm hpre (by omega_using [h3]) H.1.1.b.kb H.2.1.1.b.kb H.2.2.2
        (noiseK_odd hp hr h3 hs H.1.1) (noiseK_odd hq hr h3 hs H.2.1.1) et eu,
      H.syms et eu (Paired.exec_post (pre_odd (sha3 := sha3) hp hr h3 hs H.1.1 H.1.2 depthP) et)
        (Paired.exec_post (pre_odd (sha3 := sha3) hq hr h3 hs H.2.1.1 H.2.1.2 depthP) eu)⟩

/-! ## The tail -/

/-- Key generation's tail after `dk`'s pointer is loaded: `ρ` into both keys, then the blocks of
`pad(ek)` the matrix did not absorb, each followed by the permutation `c` (`Kem16.kgTailWith`). -/
abbrev tailMid (c : Impl.Sha3.AArch64.Callee) (P : KemLay) : List (Prog isa) :=
  .block (copy32 .x27 SB .x26 (384 * P.k) ++ copy32 .x27 SB .x10 (768 * P.k)) ::
    (List.range' (Kem16.hashedBy P (P.k * P.k / 2))
      (Hybrid.blocks (Kem16.kgSrc P) - Kem16.hashedBy P (P.k * P.k / 2))).map
      fun b => .seq (.block (Hybrid.absorbBlock (Kem16.kgSrc P) b)) (Kem16.kgPerm c)

/-- Both runs once `ek` is hashed, with the same symbols. -/
def KT (P : KemLay) (σ τ : State) (n : String) (s u : State) : Prop :=
  (∃ mB w, TT P σ mB w (Hybrid.blocks (Kem16.kgSrc P)) s) ∧ (∃ mB w, TT P τ mB w (Hybrid.blocks (Kem16.kgSrc P)) u) ∧
    (∀ name ∈ restSymbols, s.syms name = u.syms name) ∧ s.syms n = u.syms n

theorem tailMid_ok (v : Proof.Sha3.AArch64.Permutation) {s₀ s : State} (hp : Pre P s₀)
    (H : IL P s₀ (P.k * P.k) P.k (Kem16.hashedBy P (P.k * P.k / 2)) s) (hd : Proof.Sha3.AArch64.D8 v.callee.name s) :
    WP isa (seqs (Kem16.dkTo10 P :: tailMid v.callee P)) s
      (TT P s₀ s.mem (s.gpr .x24) (Hybrid.blocks (Kem16.kgSrc P))) := by
  have h := tail_okWith v hp H hd (fin := []) (Q := TT P s₀ s.mem (s.gpr .x24) (Hybrid.blocks (Kem16.kgSrc P)))
    fun _ hu => hu
  unfold Kem16.kgTailWith at h
  rw [List.append_nil] at h
  exact h

/-- **The tail**, followed by `fin`, leaks only the pointers. -/
theorem tail_leaks (v : Proof.Sha3.AArch64.Permutation) {σ τ : State} (hp : Pre P σ) (hq : Pre P τ)
    (sm : SameK P σ τ) {fin : List (Prog isa)} (hf : fin ≠ [])
    (qm : Code.IcallsP (· = v.callee.name) (seqs (tailMid v.callee P)))
    (hmid : ∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [.x10, .x25, .x26, .x27])
      (Code.eraseI (seqs (tailMid v.callee P))) h).isSome = true)
    (hfin : RelCT isa (KT P σ τ v.callee.name) (seqs fin) fun _ _ => True)
    {s u t w : State} (H : KR P σ τ (P.k * P.k) P.k (Kem16.hashedBy P (P.k * P.k / 2)) s u)
    (ds : Proof.Sha3.AArch64.D8 v.callee.name s) (du : Proof.Sha3.AArch64.D8 v.callee.name u)
    (called : s.syms v.callee.name = u.syms v.callee.name) {tr ur : List Leak}
    (et : Exec isa (Kem16.kgTailWith v.callee P fin) s tr t)
    (eu : Exec isa (Kem16.kgTailWith v.callee P fin) u ur w) : tr = ur := by
  have ks := H.1.b.kb
  have ku := H.2.1.b.kb
  have hA : Kem16.dkTo10 P :: tailMid v.callee P ≠ [] := List.cons_ne_nil _ _
  obtain ⟨m, ta, tb, rfl, ea, eb⟩ := seqs_append_parts hA hf et
  obtain ⟨m', ua, ub, rfl, fa, fb⟩ := seqs_append_parts hA hf eu
  have tm := Paired.exec_post (tailMid_ok v hp H.1 ds) ea
  have tm' := Paired.exec_post (tailMid_ok v hq H.2.1 du) fa
  rw [dk_taintI sm ks ku (t := .x10) (Q := (· = v.callee.name)) H.2.2.2
      (fun n hn => hn ▸ called) qm hmid ea fa,
    (hfin _ _ _ _ _ _ ⟨⟨_, _, tm⟩, ⟨_, _, tm'⟩, fun n hn => by rw [Exec.syms ea, Exec.syms fa]; exact H.2.2.2 n hn,
      by rw [Exec.syms ea, Exec.syms fa]; exact called⟩ eb fb).1]

/-- `dk`'s pointer into `x10`, then `c`, leak only the pointers once `ek` is hashed. -/
theorem fin_relCT {σ τ : State} (sm : SameK P σ τ) {n : String} {c : Prog isa}
    (hc : ∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [.x10, .x25, .x26, .x27]) c h).isSome = true) :
    RelCT isa (KT P σ τ n) (seqs [Kem16.dkTo10 P, c]) fun _ _ => True :=
  fun _ _ _ _ _ _ ⟨⟨_, _, hs⟩, ⟨_, _, hu⟩, sy, _⟩ et eu =>
    ⟨dk_taint sm hs.kb hu.kb (t := .x10) sy hc et eu, trivial⟩

theorem keyGenWith_relCT (v : Proof.Sha3.AArch64.Permutation) (hash : FixedHash.HashFn)
    (hG : FixedHash.HashCorrect hash v.callee.name .x27 ST WK 72 6
      [⟨.x25,0,32⟩,⟨.x27,BK,1⟩] [⟨.x27,SB,32⟩,⟨.x27,SG,32⟩])
    {σ τ : State} (hp : Pre P σ) (hq : Pre P τ) (hk : Stk128K P σ) (hk' : Stk128K P τ) (hr : Noise.Room P)
    (hk3 : 3 ≤ P.k) {tl : Prog isa}
    (taσ : Tables σ) (taτ : Tables τ) (tsσ : TStk σ) (tsτ : TStk τ) (sm : SameK P σ τ)
    (shuffle : σ.syms "VG_MLKEM_REJ_SHUFFLE" = τ.syms "VG_MLKEM_REJ_SHUFFLE")
    (symbols : ∀ name ∈ restSymbols, σ.syms name = τ.syms name)
    (dσ : Proof.Sha3.AArch64.D8 v.callee.name σ) (dτ : Proof.Sha3.AArch64.D8 v.callee.name τ) (called : σ.syms v.callee.name = τ.syms v.callee.name)
    (qa : Code.IcallsP (· = v.callee.name) (FixedHashCallers.kgAUsing hash P))
    (depthA : (FixedHashCallers.kgAUsing hash P).aarch64Depth ≤ 4)
    (depthP : (Kem16P.kgPre sha3 P).aarch64Depth ≤ 4)
    (ha : ∃ h, (VectorTaint.taint.check (VectorTaint.ofRegs [.x0,.x1,.x2,.x3])
      (Code.eraseI (FixedHashCallers.kgAUsing hash P)) h).isSome = true)
    (hpre : PreTaint sha3 P)
    (hrow : ∀ i < P.k, RowTaint P i)
    (habs : ∀ blk, 136 * blk < (Kem16.kgSrc P).len → ∃ h, (taint.check (Taint.ofRegs [(Kem16.kgSrc P).r, .x27])
      (.block (Hybrid.absorbBlock (Kem16.kgSrc P) blk)) h).isSome = true)
    (htl : ∀ s u tr ur t w, KR P σ τ (P.k * P.k) P.k (Kem16.hashedBy P (P.k * P.k / 2)) s u →
      Proof.Sha3.AArch64.D8 v.callee.name s → Proof.Sha3.AArch64.D8 v.callee.name u →
      s.syms v.callee.name = u.syms v.callee.name → Exec isa tl s tr t → Exec isa tl u ur w → tr = ur) :
    RelCT isa (fun s u => s = σ ∧ u = τ) (Kem16P.keyGenWith sha3 hash P tl) (fun _ _ => True) := by
  intro s u tr ur t w h et eu
  rcases h with ⟨hs, hu⟩; subst s; subst u
  have et' : Exec isa (.seq (FixedHashCallers.kgAUsing hash P) (.seq (Kem16P.kgPairP sha3 P 0)
      (.seq (Kem16P.kgPair1 sha3 P) (.seq (Kem16P.kgPre sha3 P)
      (.seq (seqs (Kem16P.kgMatrixRows sha3 P)) tl))))) σ tr t := et
  have eu' : Exec isa (.seq (FixedHashCallers.kgAUsing hash P) (.seq (Kem16P.kgPairP sha3 P 0)
      (.seq (Kem16P.kgPair1 sha3 P) (.seq (Kem16P.kgPre sha3 P)
      (.seq (seqs (Kem16P.kgMatrixRows sha3 P)) tl))))) τ ur w := eu
  obtain ⟨sA, ta, tb, rfl, ea, eb⟩ := Paired.seq_parts et'
  obtain ⟨uA, ua, ub, rfl, fa, fb⟩ := Paired.seq_parts eu'
  have aeq := (VectorTaint.relRegsI [.x0,.x1,.x2,.x3] (Q := (· = v.callee.name))
    (P := fun s u => s = σ ∧ u = τ) (fun s u ⟨hs, hu⟩ => by
      subst s; subst u
      refine ⟨⟨sm.sp, ?_⟩, fun n hn => hn ▸ called⟩
      intro r hr
      rcases mem4 hr with rfl | rfl | rfl | rfl
      · exact sm.ptr 0
      · exact sm.ptr 1
      · exact sm.ptr 2
      · exact sm.ptr 3) qa ha.choose_spec _ _ _ _ _ _ ⟨rfl, rfl⟩ ea fa).1
  have hsA := Paired.exec_post (WP.tablesDepth (a_using_ok hash hG hp dσ) taσ depthA) ea
  have huA := Paired.exec_post (WP.tablesDepth (a_using_ok hash hG hq dτ) taτ depthA) fa
  have k0 : KF P σ τ (2 * 0) (3 * 0) sA uA :=
    ⟨FInv.zero hsA.1 hsA.2 (tsσ.of (Exec.syms ea) hsA.1.kb.sp),
      FInv.zero huA.1 huA.2 (tsτ.of (Exec.syms fa) huA.1.kb.sp),
      by rw [Exec.syms ea, Exec.syms fa]; exact shuffle,
      fun name hn => by rw [Exec.syms ea, Exec.syms fa]; exact symbols name hn⟩
  obtain ⟨s₁, tc, td, rfl, ec, ed⟩ := Paired.seq_parts eb
  obtain ⟨u₁, uc, ud, rfl, fc, fd⟩ := Paired.seq_parts fb
  have r0 := firstK_relCT (sha3 := sha3) hp hq hk hk' sm hk3 (p := 0) (by decide) sA uA tc uc s₁ u₁ k0 ec fc
  obtain ⟨s₂, te, tf, rfl, ee, ef⟩ := Paired.seq_parts ed
  obtain ⟨u₂, ue, uf, rfl, fe, ff⟩ := Paired.seq_parts fd
  obtain ⟨sB, tg, th, rfl, eg, eh⟩ := Paired.seq_parts ef
  obtain ⟨uB, ug, uh, rfl, fg, fh⟩ := Paired.seq_parts ff
  obtain ⟨sC, ti, tj, rfl, ei, ej⟩ := Paired.seq_parts eh
  obtain ⟨uC, ui, uj, rfl, fi, fj⟩ := Paired.seq_parts fh
  obtain ⟨_, m1, _, m2, _, m3, m4⟩ := middle_relCT (sha3 := sha3) hp hq hk hk' hr sm hk3 depthP hpre hrow habs
  have r1 := m1 _ _ _ _ _ _ r0.2 ee fe
  have r2 := m2 _ _ _ _ _ _ r1.2 eg fg
  have r3 := m3 _ _ _ _ _ _ r2.2 ei fi
  have mr := m4 _ _ r3.2
  have ysC : sC.syms = σ.syms := by
    rw [Exec.syms ei, Exec.syms eg, Exec.syms ee, Exec.syms ec, Exec.syms ea]
  have yuC : uC.syms = τ.syms := by
    rw [Exec.syms fi, Exec.syms fg, Exec.syms fe, Exec.syms fc, Exec.syms fa]
  have deq := htl sC uC tj uj t w mr (dσ.of mr.1.b.kb.vcs ysC) (dτ.of mr.2.1.b.kb.vcs yuC)
    (by rw [ysC, yuC]; exact called) ej fj
  exact ⟨by rw [aeq, r0.1, r1.1, r2.1, r3.1, deq], trivial⟩

end VG.Proof.MlKem.AArch64.KeyGen

end

end

/-! # Key generation hashing `ek` during the matrix: the checks

The taint analyses and the depth of the pieces of `Kem16P.keyGen`, decided on
each parameter set, for `KgH/Matrix.lean`. -/

@[expose] public section

namespace VG.Proof.MlKem.AArch64.KeyGen
variable {sha3 : Impl.Sha3.AArch64.PairKernel}

open VG VG.AArch64 VG.Impl.MlKem.AArch64 VG.Proof.MlKem.AArch64
open VG.Proof.MlKem.AArch64.Optimized
open VG.Proof.MlKem.AArch64.Hybrid (entryContractS entryS_tables habs_of)
open VG.Proof.MlKem.AArch64.FixedHash (fixedHash hole symSums)
open VG.Proof.MlKem

/-! ## The pieces' taint analyses -/

theorem habsK768 : ∀ blk, 136 * blk < (Kem16.kgSrc lay768).len → ∃ h,
    (taint.check (Taint.ofRegs [(Kem16.kgSrc lay768).r, .x27])
      (.block (Hybrid.absorbBlock (Kem16.kgSrc lay768) blk)) h).isSome = true :=
  habs_of _ ⟨_, by taint_decide⟩ ⟨_, by taint_decide⟩

theorem habsK1024 : ∀ blk, 136 * blk < (Kem16.kgSrc Impl.MlKem1024.AArch64.lay1024).len → ∃ h,
    (taint.check (Taint.ofRegs [(Kem16.kgSrc Impl.MlKem1024.AArch64.lay1024).r, .x27])
      (.block (Hybrid.absorbBlock (Kem16.kgSrc Impl.MlKem1024.AArch64.lay1024) blk)) h).isSome = true :=
  habs_of _ ⟨_, by taint_decide⟩ ⟨_, by taint_decide⟩

theorem kgOut768_taint : Out5Taint lay768 := by
  unfold Out5Taint
  exact ⟨_, by taint_decide⟩

theorem kgPre768_taint : PreTaint sha3 lay768 := by
  unfold PreTaint
  refine ⟨?_, fun j hj => ?_, ⟨_, by taint_decide⟩, fun _ => kgOut768_taint⟩
  · cases sha3
    · exact ⟨_, by taint_decide⟩
    · exact ⟨_, by taint_decide⟩
  · rcases (show j = 0 ∨ j = 1 ∨ j = 2 by have : lay768.k = 3 := rfl; omega_using [hj, this]) with rfl | rfl | rfl
    · exact ⟨_, by taint_decide⟩
    · exact ⟨_, by taint_decide⟩
    · exact ⟨_, by taint_decide⟩

/-! The noise of ML-KEM-1024, whose pair of noise polynomials calls the paired Keccak, as
literals: the check of the code as its generator gives it reads no literal of the code it calls
(`rw_lit` looks for constants with a literal, and the paired Keccak's is of `X2.code .general`), so
the kernel built the function's two permutations before analysing them. -/
materialize_code kgNoise1024Scalar := seqs (Kem16P.kgNoise .general Impl.MlKem1024.AArch64.lay1024)
materialize_code kgNoise1024Sha3 := seqs (Kem16P.kgNoise .simd Impl.MlKem1024.AArch64.lay1024)

theorem kgPre1024_taint : PreTaint sha3 Impl.MlKem1024.AArch64.lay1024 := by
  unfold PreTaint
  refine ⟨?_, fun j hj => ?_, ⟨_, by taint_decide⟩, fun h => absurd h (by decide)⟩
  · cases sha3
    · exact ⟨_, by taint_decide⟩
    · exact ⟨_, by taint_decide⟩
  · rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by
      have : Impl.MlKem1024.AArch64.lay1024.k = 4 := rfl; omega_using [hj, this]) with rfl | rfl | rfl | rfl
    · exact ⟨_, by taint_decide⟩
    · exact ⟨_, by taint_decide⟩
    · exact ⟨_, by taint_decide⟩
    · exact ⟨_, by taint_decide⟩

theorem kgRow768_taint : ∀ i < lay768.k, RowTaint lay768 i := fun i hi => by
  unfold RowTaint
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by have : lay768.k = 3 := rfl; omega_using [hi, this]) with rfl | rfl | rfl
  · exact ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩
  · exact ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩
  · exact ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem kgRow1024_taint : ∀ i < Impl.MlKem1024.AArch64.lay1024.k, RowTaint Impl.MlKem1024.AArch64.lay1024 i :=
  fun i hi => by
  unfold RowTaint
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by
    have : Impl.MlKem1024.AArch64.lay1024.k = 4 := rfl; omega_using [hi, this]) with rfl | rfl | rfl | rfl
  · exact ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩
  · exact ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩
  · exact ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩
  · exact ⟨⟨_, by taint_decide⟩, ⟨_, by taint_decide⟩⟩

theorem kgTailMid768_icalls (c : Impl.Sha3.AArch64.Callee) :
    Code.IcallsP (· = c.name) (seqs (tailMid c lay768)) := by
  rw [show seqs (tailMid c lay768) = Code.fillHoles c.name c.code (seqs (tailMid hole lay768)) by kernel_rfl]
  exact Code.icallsP_fillHoles (by decide +kernel)

theorem kgTailMid1024_icalls (c : Impl.Sha3.AArch64.Callee) :
    Code.IcallsP (· = c.name) (seqs (tailMid c Impl.MlKem1024.AArch64.lay1024)) := by
  rw [show seqs (tailMid c Impl.MlKem1024.AArch64.lay1024) =
    Code.fillHoles c.name c.code (seqs (tailMid hole Impl.MlKem1024.AArch64.lay1024)) by kernel_rfl]
  exact Code.icallsP_fillHoles (by decide +kernel)

theorem kgTailMid768_taint (c : Impl.Sha3.AArch64.Callee)
    (hS : Taint.AllOk (VectorSymbols.analysis restSymbols) (Proof.Sha3.AArch64.Callers.sums c)) :
    ∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [.x10, .x25, .x26, .x27])
      (Code.eraseI (seqs (tailMid c lay768))) h).isSome = true := by
  taint_decide_generic c := hole using hS

theorem kgTailMid1024_taint (c : Impl.Sha3.AArch64.Callee)
    (hS : Taint.AllOk (VectorSymbols.analysis restSymbols) (Proof.Sha3.AArch64.Callers.sums c)) :
    ∃ h, ((VectorSymbols.analysis restSymbols).check (VectorTaint.ofRegs [.x10, .x25, .x26, .x27])
      (Code.eraseI (seqs (tailMid c Impl.MlKem1024.AArch64.lay1024))) h).isSome = true := by
  taint_decide_generic c := hole using hS

theorem kgPre768_depth : (Kem16P.kgPre sha3 lay768).aarch64Depth ≤ 4 := by
  cases sha3
  · decide
  · decide

theorem kgPre1024_depth : (Kem16P.kgPre sha3 Impl.MlKem1024.AArch64.lay1024).aarch64Depth ≤ 4 := by
  cases sha3
  · decide
  · decide

end VG.Proof.MlKem.AArch64.KeyGen
