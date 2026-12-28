module
-- separate module: the loops over words to a bound that is an operand, which build alongside `Q`

public import VerifiedGarbage.Impl.Dsa.X86.Generation
public import VerifiedGarbage.Proof.Dsa.X86.Generation.Geo
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.Mont.X86.WordOps
public import VerifiedGarbage.Proof.Rsa.X86.DivContext
public import VerifiedGarbage.Proof.Rsa.KeyMath
public import VerifiedGarbage.Proof.Mont.Words32
public import VerifiedGarbage.Proof.Mont.X86.Words
public import VerifiedGarbage.Proof.Bignum.X86.ReverseBytes
public import VerifiedGarbage.Spec.Rsa.Contract
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Rsa.X86.DivLoop
import VerifiedGarbage.Proof.Rsa.X86.DivCount
import VerifiedGarbage.Proof.Bignum.X86.LoadBE
import VerifiedGarbage.Proof.Bignum.ByteWords
import VerifiedGarbage.Proof.Bignum.ReverseEncoding
import VerifiedGarbage.Proof.Bignum.X86.ReverseRegion
import VerifiedGarbage.Proof.Dsa.Frame
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Mont.X86.Instr
import VerifiedGarbage.Proof.Mont.X86.Loop
import VerifiedGarbage.Proof.Mont.X86.Csub
import VerifiedGarbage.Proof.Mont.X86.WordConst
import VerifiedGarbage.Proof.Weierstrass.X86.Copy
import VerifiedGarbage.Proof.Framework.X86.Wp

/-!
# Parameter generation's loops over words, to an end that is an operand

`Impl.Dsa.X86.Generation`'s `wordLoopS` and the loops built on it, and RSA's division
by them (`divS`), proven as `Proof/Mont/X86/WordOps.lean` and
`Proof/Rsa/X86/DivLoop.lean` prove `wordLoop`'s and `Div.code`, for any end test `b` of a
loop over `k` words that does what `wordLoop`'s does (`EndOk`): `edx := edi + 4 k` and the
comparison, or one comparison with an argument that holds `edi + 4 k`. The states the end
test needs are those of a predicate `A` (the argument's word, in the shared body) that every
loop keeps: it holds whatever the registers but `esp` and `edi`, and the bytes of the working
space, are (`Stable`).
-/

@[expose] public section

namespace VG.Proof.Dsa.X86.Generation

open VG VG.X86 VG.X86.Wp VG.Proof.Mont VG.Proof.Mont.X86 VG.Impl.Mont.X86 VG.Impl.Mont.X86.Dynamic
open VG.Impl.Dsa.X86.Generation

/-- `A` holds whatever registers but `esp` and `edi`, and bytes of the working space at
`base`, change. -/
def Stable (A : State → Prop) (base : Addr) (size : Nat) : Prop :=
  ∀ t u, A t → u.gpr .esp = t.gpr .esp → u.gpr .edi = t.gpr .edi → u.rd = t.rd → u.wr = t.wr →
    Outside base 0 size t.mem u.mem → A u

/-- The end test `b` of a loop over `k` words: from a state of `A`, after `add ebx, 4`, ZF
is `ebx = edi + 4 k`, and only `ebx`, `edx` and the flags change. -/
def EndOk (b : List Instr) (k : Nat) (A : State → Prop) : Prop :=
  ∀ t (Q : State → Prop), A t →
    (∀ u, LoopRegsE t u → u.gpr .ebx = t.gpr .ebx + 4 →
      u.zf = some (t.gpr .ebx + 4 - (t.gpr .edi + BitVec.ofNat 32 (4 * k)) == 0) → Q u) →
    WP isa (.block (.alu .add .ebx (.imm 4) :: b)) t Q

/-- An immediate end, `edx := edi + 4 k`. -/
theorem endOk_imm {A : State → Prop} {i v k : Nat} (hv : v = 4 * k) : EndOk (loopEnd false i v) k A := by
  intro t Q _ hQ
  subst hv
  simp only [loopEnd, Bool.false_eq_true, ↓reduceIte]
  refine wp_addS rfl fun u₂ v₂ _ => ?_
  refine wp_movS rfl fun u₃ v₃ _ => ?_
  refine wp_addS rfl fun u₄ v₄ _ => ?_
  refine wp_cmpS rfl fun u₅ f₅ z₅ => WP.block_nil (hQ _ ?_ ?_ ?_)
  · exact (((LoopRegsE.of_upd_ebx v₂).trans (.of_upd_edx v₃)).trans (.of_upd_edx v₄)).trans (.of_fupd f₅)
  · rw [f₅.gpr, v₄.other _ (by decide), v₃.other _ (by decide), v₂.gpr]
  · rw [z₅, v₄.other _ (by decide), v₃.other _ (by decide), v₂.gpr, v₄.gpr, v₃.gpr, v₂.other _ (by decide)]

/-- An end that argument `i` holds. -/
theorem endOk_arg {A : State → Prop} {i v k : Nat}
    (h : ∀ t, A t → readSrc t (.mem (argOp i)) = some (t.gpr .edi + BitVec.ofNat 32 (4 * k))) :
    EndOk (loopEnd true i v) k A := by
  intro t Q ht hQ
  simp only [loopEnd, ↓reduceIte]
  refine wp_addS rfl fun u₂ v₂ _ => ?_
  have r₂ : readSrc u₂ (.mem (argOp i)) = some (t.gpr .edi + BitVec.ofNat 32 (4 * k)) := by
    rw [← h t ht]
    show u₂.load32 (u₂.ea _) = t.load32 (t.ea _)
    simp only [State.load32, State.ea, argOp, VG.Impl.Mont.X86.at_, v₂.other _ (show Reg.esp ≠ .ebx by decide),
      v₂.mem, v₂.rd, v₂.wr]
    rfl
  refine wp_cmpS r₂ fun u₅ f₅ z₅ => WP.block_nil (hQ _ ?_ ?_ ?_)
  · exact (LoopRegsE.of_upd_ebx v₂).trans (.of_fupd f₅)
  · rw [f₅.gpr, v₂.gpr]
  · rw [z₅, v₂.gpr]

/-- `wordLoop_ok`, for `wordLoopS b`. -/
theorem wordLoopS_ok {s : State} {k : Nat} {b body : List Instr} {A : State → Prop} (hE : EndOk b k A)
    (P : Nat → State → Prop) {Q : State → Prop} (hk : 0 < k) (hk32 : 4 * k < 2 ^ 32) (hst : LoopStableE P)
    (hA : ∀ j t, P j t → A t) (h0 : P 0 s)
    (hbody : ∀ j < k, ∀ t, P j t → t.gpr .ebx = t.gpr .edi + BitVec.ofNat 32 (4 * j) →
      WP isa (.block body) t fun u => P (j + 1) u ∧ u.gpr .ebx = t.gpr .ebx ∧ u.gpr .edi = t.gpr .edi)
    (hQ : ∀ u, P k u → Q u) :
    WP isa (wordLoopS b body) s Q := by
  unfold wordLoopS
  refine WP.seq (wp_movS rfl fun s₁ u₁ _ => WP.block_nil ?_)
  obtain p₁ : P 0 s₁ := hst _ _ _ h0 (.of_upd_ebx u₁)
  obtain e₁ : s₁.gpr .ebx = s₁.gpr .edi + BitVec.ofNat 32 (4 * 0) := by
    rw [u₁.gpr, u₁.other _ (by decide)]; exact (BitVec.add_zero _).symm
  refine WP.loop (M := isa) (fun m t => ∃ j, m = k - j ∧ j < k ∧ P j t ∧
      t.gpr .ebx = t.gpr .edi + BitVec.ofNat 32 (4 * j)) ?_ k s₁ ⟨0, rfl, hk, p₁, e₁⟩
  rintro m t ⟨j, rfl, hj, pj, ej⟩
  refine WP.block_append (WP.mono (hbody j hj t pj ej) fun u ⟨pu, eu, du⟩ => ?_)
  refine hE u _ (hA _ _ pu) fun u₅ R ebp₅' z₅ => ?_
  obtain p₅ : P (j + 1) u₅ := hst _ _ _ pu R
  obtain edi₅ : u₅.gpr .edi = t.gpr .edi := by rw [R.2.2.2 _ (by decide) (by decide), du]
  obtain ebp₅ : u₅.gpr .ebx = u₅.gpr .edi + BitVec.ofNat 32 (4 * (j + 1)) := by
    rw [edi₅, ebp₅', eu, ej, row_ebp]
  rw [eu, ej, du, row_zf _ hj hk32] at z₅
  by_cases hjk : j + 1 = k
  · exact .inl ⟨by simp only [eval, z₅, hjk, decide_true, Option.map_some, Bool.not_true],
      hQ _ (hjk ▸ p₅)⟩
  · exact .inr ⟨by simp only [eval, z₅, hjk, decide_false, Option.map_some, Bool.not_false],
      k - (j + 1), by omega_using [hj], j + 1, rfl, by omega_using [hj, hjk], p₅, ebp₅⟩

/-- A state that keeps `esp`, `edi`, the read permissions and the bytes outside a part of the
working space keeps `A`. -/
theorem Stable.of {A : State → Prop} {base : Addr} {size : Nat} (hA : Stable A base size) {s t : State}
    (h : A s) {rs : List Reg} (K : Keeps rs s t) {o n : Nat} (O : Outside base o n s.mem t.mem)
    (hn : o + n ≤ size) (hsp : .esp ∉ rs := by decide) (hdi : .edi ∉ rs := by decide) : A t :=
  hA s t h (K.1 _ hsp) (K.1 _ hdi) K.2.1 K.2.2 (O.mono (Nat.zero_le _) (by omega_using [hn]))

/-- `Stable.of`, for changes within several parts. -/
theorem Stable.ofOuts {A : State → Prop} {base : Addr} {size : Nat} (hA : Stable A base size) {s t : State}
    (h : A s) {rs : List Reg} (K : Keeps rs s t) {os : List (Nat × Nat)} (O : Outs base os s.mem t.mem)
    (hn : ∀ o ∈ os, o.1 + o.2 ≤ size) (hsp : .esp ∉ rs := by decide) (hdi : .edi ∉ rs := by decide) : A t :=
  hA s t h (K.1 _ hsp) (K.1 _ hdi) K.2.1 K.2.2 fun x hx => O x fun o ho => by
    have := hn o ho; rcases hx with hx | hx <;> omega_using [hx, this]

/-! ## Zeros, chains and selections -/

theorem zerosWS_ok {s : State} {base : Addr} {size : Nat} {dd : Nat} (hs : Scr s base size dd) {o k : Nat}
    {b : List Instr} {A : State → Prop} (hA : Stable A base size) (hE : EndOk b k A) (h0 : A s)
    (hk : 0 < k) (hsz : o + 4 * k ≤ size) :
    WP isa (zerosWS o b) s fun u =>
      Outside base o (4 * k) s.mem u.mem ∧ val32 u.mem base o k = 0 ∧ Keeps [.eax, .ebx, .edx] s u := by
  have hn := hs.nowrap
  unfold zerosWS
  refine WP.seq (wp_movS rfl fun s₁ u₁ _ => WP.block_nil ?_)
  refine wordLoopS_ok hE (fun j t => Keeps [.eax, .ebx, .edx] s t ∧ t.gpr .eax = 0 ∧
      Outside base o (4 * k) s.mem t.mem ∧ val32 t.mem base o j = 0) hk (by have := hs.size_lt; omega_arith)
    (fun j u u' ⟨K, e, O, V⟩ ⟨hm, hr, hw, hg⟩ =>
      ⟨⟨fun r h => (hg r (by simp_all) (by simp_all)).trans (K.1 r h), hr.trans K.2.1, hw.trans K.2.2⟩,
        by rw [hg _ (by decide) (by decide), e], hm ▸ O, hm ▸ V⟩)
    (fun j t ⟨K, _, O, _⟩ => hA.of h0 K O hsz)
    ⟨u₁.keeps.mono (by decide), u₁.gpr, u₁.mem ▸ VG.Proof.Mont.Outside.refl _ _ _ _, rfl⟩
    (fun j hj t ⟨K, e, O, V⟩ ej => ?_) (fun u ⟨K, _, O, V⟩ => ⟨O, V, K⟩)
  obtain ht := hs.of_keeps K (by decide)
  refine wp_storeS (ht.ea_at' ej (d := o) (by omega_arith)) (ht.write (d := o + 4 * j) (n := 4) (by omega_arith))
    fun u m => WP.block_nil ⟨⟨K.trans (m.keeps _), by rw [m.gpr, e], ?_, ?_⟩, by rw [m.gpr], by rw [m.gpr]⟩
  · rw [m.mem]
    exact O.trans ((writeW32_outside _ _ _ (by omega_arith)).mono (by omega_arith) (by omega_arith))
  · rw [m.mem, val32_store hn (by omega_arith), V, e]; rfl

theorem chainAddWS_ok {s : State} {base : Addr} {size : Nat} {dd : Nat} (hs : Scr s base size dd) {k o a c' : Nat}
    {b : List Instr} {A : State → Prop} (hA : Stable A base size) (hE : EndOk b k A) (h0 : A s)
    (hk : 0 < k) (ho : o + 4 * k ≤ size) (ha : a + 4 * k ≤ size) (hb : c' + 4 * k ≤ size)
    (hoa : o + 4 * k ≤ a ∨ a + 4 * k ≤ o) (hob : o + 4 * k ≤ c' ∨ c' + 4 * k ≤ o) :
    WP isa (chainWS .adc b o a c') s fun u =>
      Outside base o (4 * k) s.mem u.mem ∧
      (∃ c : Bool, u.gpr .ecx = cmask c ∧
        val32 u.mem base o k + 2 ^ (32 * k) * c.toNat = val32 s.mem base a k + val32 s.mem base c' k) ∧
      Keeps [.eax, .ecx, .edx, .ebx] s u := by
  have hn := hs.nowrap
  unfold chainWS
  refine WP.seq (wp_movS rfl fun s₁ u₁ _ => WP.block_nil ?_)
  refine wordLoopS_ok hE _ hk (by have := hs.size_lt; omega_arith) (chain_stableE (s := s) (o := o) (k := k) (base := base)
      fun j mem c => val32 mem base o j + 2 ^ (32 * j) * c = val32 s.mem base a j + val32 s.mem base c' j)
    (fun j t ⟨K, O, _⟩ => hA.of h0 K O ho)
    ⟨u₁.keeps.mono (by decide), u₁.mem ▸ VG.Proof.Mont.Outside.refl _ _ _ _, false, u₁.gpr, rfl⟩
    (fun j hj t ⟨K, O, c, e, V⟩ ej => ?_) (fun u ⟨K, O, c, e, V⟩ => ⟨O, ⟨c, e, V⟩, K⟩)
  obtain ht := hs.of_keeps K (by decide)
  refine WP.mono (chainStepE_ok ht (.inl rfl) ej e (o := o) (a := a) (b := c') (by omega_arith) (by omega_arith) (by omega_arith))
    fun u ⟨mu, eu, Ku⟩ => ⟨⟨K.trans (Ku.mono (by decide)), ?_, _, eu, ?_⟩, Ku.1 _ (by decide), Ku.1 _ (by decide)⟩
  · rw [mu]
    exact O.trans ((writeW32_outside _ _ _ (by omega_arith)).mono (by omega_arith) (by omega_arith))
  · simp only [ite_true] at mu ⊢
    obtain ea : w32 t.mem base (a + 4 * j) = w32 s.mem base (a + 4 * j) := O.w32 (by omega_arith) (by omega_arith)
    obtain eb : w32 t.mem base (c' + 4 * j) = w32 s.mem base (c' + 4 * j) := O.w32 (by omega_arith) (by omega_arith)
    rw [mu, val32_store hn (by omega_arith), val32_succ s.mem base a, val32_succ s.mem base c', pow32_succ]
    obtain h := adc_rel (t.mem.readW (off base (a + 4 * j)) 32) (t.mem.readW (off base (c' + 4 * j)) 32) c
    have ea' : (t.mem.readW (off base (a + 4 * j)) 32).toNat = w32 s.mem base (a + 4 * j) := ea
    have eb' : (t.mem.readW (off base (c' + 4 * j)) 32).toNat = w32 s.mem base (c' + 4 * j) := eb
    rw [ea', eb'] at h
    rw [ea, eb]
    exact chain_add_step V h

theorem chainSubWS_ok {s : State} {base : Addr} {size : Nat} {dd : Nat} (hs : Scr s base size dd) {k o a c' : Nat}
    {b : List Instr} {A : State → Prop} (hA : Stable A base size) (hE : EndOk b k A) (h0 : A s)
    (hk : 0 < k) (ho : o + 4 * k ≤ size) (ha : a + 4 * k ≤ size) (hb : c' + 4 * k ≤ size)
    (hoa : o + 4 * k ≤ a ∨ a + 4 * k ≤ o) (hob : o + 4 * k ≤ c' ∨ c' + 4 * k ≤ o) :
    WP isa (chainWS .sbb b o a c') s fun u =>
      Outside base o (4 * k) s.mem u.mem ∧
      (∃ c : Bool, u.gpr .ecx = cmask c ∧
        val32 u.mem base o k + val32 s.mem base c' k = val32 s.mem base a k + 2 ^ (32 * k) * c.toNat) ∧
      Keeps [.eax, .ecx, .edx, .ebx] s u := by
  have hn := hs.nowrap
  unfold chainWS
  refine WP.seq (wp_movS rfl fun s₁ u₁ _ => WP.block_nil ?_)
  refine wordLoopS_ok hE _ hk (by have := hs.size_lt; omega_arith) (chain_stableE (s := s) (o := o) (k := k) (base := base)
      fun j mem c => val32 mem base o j + val32 s.mem base c' j = val32 s.mem base a j + 2 ^ (32 * j) * c)
    (fun j t ⟨K, O, _⟩ => hA.of h0 K O ho)
    ⟨u₁.keeps.mono (by decide), u₁.mem ▸ VG.Proof.Mont.Outside.refl _ _ _ _, false, u₁.gpr, rfl⟩
    (fun j hj t ⟨K, O, c, e, V⟩ ej => ?_) (fun u ⟨K, O, c, e, V⟩ => ⟨O, ⟨c, e, V⟩, K⟩)
  obtain ht := hs.of_keeps K (by decide)
  refine WP.mono (chainStepE_ok ht (.inr rfl) ej e (o := o) (a := a) (b := c') (by omega_arith) (by omega_arith) (by omega_arith))
    fun u ⟨mu, eu, Ku⟩ => ⟨⟨K.trans (Ku.mono (by decide)), ?_, _, eu, ?_⟩, Ku.1 _ (by decide), Ku.1 _ (by decide)⟩
  · rw [mu]
    exact O.trans ((writeW32_outside _ _ _ (by omega_arith)).mono (by omega_arith) (by omega_arith))
  · simp only [reduceCtorEq, ite_false] at mu ⊢
    obtain ea : w32 t.mem base (a + 4 * j) = w32 s.mem base (a + 4 * j) := O.w32 (by omega_arith) (by omega_arith)
    obtain eb : w32 t.mem base (c' + 4 * j) = w32 s.mem base (c' + 4 * j) := O.w32 (by omega_arith) (by omega_arith)
    rw [mu, val32_store hn (by omega_arith), val32_succ s.mem base a, val32_succ s.mem base c', pow32_succ]
    obtain h := sbb_rel (t.mem.readW (off base (a + 4 * j)) 32) (t.mem.readW (off base (c' + 4 * j)) 32) c
    have ea' : (t.mem.readW (off base (a + 4 * j)) 32).toNat = w32 s.mem base (a + 4 * j) := ea
    have eb' : (t.mem.readW (off base (c' + 4 * j)) 32).toNat = w32 s.mem base (c' + 4 * j) := eb
    rw [ea', eb'] at h
    rw [ea, eb]
    exact chain_sub_step V h

theorem selectsWS_ok {s : State} {base : Addr} {size : Nat} {dd : Nat} (hs : Scr s base size dd) {src o tmp n : Nat}
    {b : List Instr} {A : State → Prop} (hA : Stable A base size) (hE : EndOk b n A) (h0 : A s)
    (k : Bool) (hm : s.gpr .ecx = if k then BitVec.allOnes 32 else 0) (hn0 : 0 < n)
    (hsrc : src + 4 * n ≤ size) (htmp : tmp + 4 * n ≤ size) (ho : o + 4 * n ≤ size)
    (hso : o = src ∨ o + 4 * n ≤ src ∨ src + 4 * n ≤ o) (hto : o = tmp ∨ o + 4 * n ≤ tmp ∨ tmp + 4 * n ≤ o) :
    WP isa (selectsWS b src tmp o) s fun u =>
      Outside base o (4 * n) s.mem u.mem ∧
      val32 u.mem base o n = val32 s.mem base (if k then tmp else src) n ∧
      Keeps [.eax, .edx, .ebx] s u := by
  have hn := hs.nowrap
  unfold selectsWS
  refine wordLoopS_ok hE (fun j t => Keeps [.eax, .edx, .ebx] s t ∧ Outside base o (4 * j) s.mem t.mem ∧
      val32 t.mem base o j = val32 s.mem base (if k then tmp else src) j ∧ j ≤ n) hn0
    (by have := hs.size_lt; omega_arith)
    (fun j u u' ⟨K, O, V, J⟩ ⟨hm', hr, hw, hg⟩ =>
      ⟨⟨fun r h => (hg r (by simp_all) (by simp_all)).trans (K.1 r h), hr.trans K.2.1, hw.trans K.2.2⟩,
        hm' ▸ O, hm' ▸ V, J⟩)
    (fun j t ⟨K, O, _, J⟩ => hA.of h0 K O (by omega_arith))
    ⟨Keeps.refl _ _, VG.Proof.Mont.Outside.refl _ _ _ _, rfl, Nat.zero_le _⟩
    (fun j hj t ⟨K, O, V, _⟩ ej => ?_) (fun u ⟨K, O, V, _⟩ => ⟨O, V, K⟩)
  obtain ht := hs.of_keeps K (by decide)
  refine wp_movS (readSrc_at' ht ej (d := src) (by omega_arith)) fun s₂ u₂ _ => ?_
  obtain hs₂ := ht.of_keeps u₂.keeps (by decide)
  obtain ej₂ : s₂.gpr .ebx = s₂.gpr .edi + BitVec.ofNat 32 (4 * j) := by
    rw [u₂.other _ (by decide), u₂.other _ (by decide)]; exact ej
  refine wp_movS (readSrc_at' hs₂ ej₂ (d := tmp) (by omega_arith)) fun s₃ u₃ _ => ?_
  refine wp_logicS (.inr rfl) rfl fun s₄ u₄ => ?_
  refine wp_logicS (.inl rfl) rfl fun s₅ u₅ => ?_
  refine wp_logicS (.inr rfl) rfl fun s₆ u₆ => ?_
  obtain k₆ : Keeps [.eax, .edx] t s₆ := (((u₂.keeps.mono (by decide)).widen u₃.keeps).widen u₄.keeps |>.widen
    u₅.keeps).widen u₆.keeps
  obtain hs₆ := ht.of_keeps k₆ (by decide)
  obtain ej₆ : s₆.gpr .ebx = s₆.gpr .edi + BitVec.ofNat 32 (4 * j) := by
    rw [k₆.1 _ (by decide), k₆.1 _ (by decide)]; exact ej
  refine wp_storeS (hs₆.ea_at' ej₆ (d := o) (by omega_arith)) (hs₆.write (d := o + 4 * j) (n := 4) (by omega_arith))
    fun s₇ m₇ => WP.block_nil ⟨⟨K.trans ((k₆.mono (by decide)).widen (m₇.keeps [])), ?_, ?_, by omega_arith⟩,
      by rw [m₇.gpr, k₆.1 _ (by decide)], by rw [m₇.gpr, k₆.1 _ (by decide)]⟩
  · have mem₆ : s₆.mem = t.mem := by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem]
    rw [m₇.mem, mem₆]
    exact (O.mono (Nat.le_refl _) (by omega_arith)).trans ((writeW32_outside _ _ _ (by omega_arith)).mono (by omega_arith) (by omega_arith))
  · have mem₆ : s₆.mem = t.mem := by rw [u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₂.mem]
    obtain ecx₄ : s₄.gpr .ecx = s.gpr .ecx := by
      rw [u₄.other _ (by decide), u₃.other _ (by decide), u₂.other _ (by decide), K.1 _ (by decide)]
    obtain eax₆ : s₆.gpr .eax = t.mem.readW (off base (src + 4 * j)) 32 ^^^
        ((t.mem.readW (off base (tmp + 4 * j)) 32 ^^^ t.mem.readW (off base (src + 4 * j)) 32) &&&
          (if k then BitVec.allOnes 32 else 0)) := by
      rw [u₆.gpr, u₅.other _ (by decide), u₅.gpr, u₄.other _ (by decide), u₄.gpr, ecx₄, hm,
        u₃.other _ (by decide), u₃.gpr, u₂.gpr, u₂.mem]
      rfl
    rw [select_val] at eax₆
    rw [m₇.mem, mem₆, val32_store hn (by omega_arith), V, eax₆, val32_succ]
    congr 1
    cases k
    · exact congrArg (2 ^ (32 * j) * ·) (O.w32 (d := src + 4 * j) (by omega_arith) (by omega_arith))
    · exact congrArg (2 ^ (32 * j) * ·) (O.w32 (d := tmp + 4 * j) (by omega_arith) (by omega_arith))

/-! ## The search's loops -/

theorem argsAt_stable {E : Env} (v : E.Valid) : Stable (ArgsAt E) E.base E.size := by
  intro t u ⟨sp, edi, a⟩ hsp hedi hrd hwr O
  refine ⟨hsp.trans sp, hedi ▸ edi, fun hd i hi => ⟨by rw [hrd, hwr]; exact (a hd i hi).1, ?_⟩⟩
  rw [← (a hd i hi).2]
  refine Mem.readW_congr fun j hj => (O _ (.inr ?_))
  have := arg_outside v hd hi (j := j) (by omega_arith)
  omega_arith

theorem ArgsAt.of_eq {E : Env} (v : E.Valid) {s t : State} (A : ArgsAt E s) (sp : t.gpr .esp = s.gpr .esp)
    (edi : t.gpr .edi = s.gpr .edi) (rd : t.rd = s.rd) (wr : t.wr = s.wr) (mem : t.mem = s.mem) : ArgsAt E t :=
  argsAt_stable v s t A sp edi rd wr (by rw [mem]; exact VG.Proof.Mont.Outside.refl _ _ _ _)

/-- A loop over `pLen / 4` words of the search ends at `edi + pLen`: an immediate, or argument
`iEnd`. -/
theorem endOk_p {E : Env} (v : E.Valid) {k : Nat} (hk : E.pLen = 4 * k) :
    EndOk (loopEnd E.dyn iEnd E.pLen) k (ArgsAt E) := by
  cases h : E.dyn
  · exact endOk_imm hk
  · refine endOk_arg fun t A => ?_
    have := v.room; have := v.scratchFit; have := v.pLen_ge
    rw [A.arg v h (by decide), edi_add A.2.1 (by omega_arith), ← hk]; rfl

/-- A loop over `pLen / 4 + 1` words ends at `edi + pLen + 4`. -/
theorem endOk_p4 {E : Env} (v : E.Valid) {k : Nat} (hk : E.pLen + 4 = 4 * k) :
    EndOk (loopEnd E.dyn iEnd4 (E.pLen + 4)) k (ArgsAt E) := by
  cases h : E.dyn
  · exact endOk_imm hk
  · refine endOk_arg fun t A => ?_
    have := v.room; have := v.scratchFit; have := v.pLen_ge
    rw [A.arg v h (by decide), edi_add A.2.1 (by omega_arith), ← hk]; rfl

/-- `[o] = 1`, `k` words: zeros to `b`, then the low word. -/
theorem setOneS_ok {s : State} {base : Addr} {size : Nat} {dd : Nat} (hs : Scr s base size dd) {o k : Nat}
    {b : List Instr} {A : State → Prop} (hA : Stable A base size) (hE : EndOk b k A) (h0 : A s)
    (hk0 : 0 < k) (hk : o + 4 * k ≤ size) :
    WP isa (.seq (zerosWS o b) (.block [.mov .eax (.imm 1), .store (sc o) .eax])) s fun u =>
      val32 u.mem base o k = 1 ∧ Keeps [.eax, .ebx, .edx] s u ∧ Outside base o (4 * k) s.mem u.mem := by
  have hn := hs.nowrap
  refine WP.seq (WP.mono (zerosWS_ok hs hA hE h0 hk0 hk) fun s₁ ⟨O₁, V₁, K₁⟩ => ?_)
  have hs₁ := hs.of_keeps K₁ (by decide)
  have hz : ∀ i < k, w32 s₁.mem base (o + 4 * i) = 0 := by
    intro i hi
    have := val32_append s₁.mem base o i (k - i)
    rw [show i + (k - i) = k by omega_using [hi], V₁, show k - i = (k - i - 1) + 1 by omega_using [hi], val32] at this
    have : 2 ^ (32 * i) * (w32 s₁.mem base (o + 4 * i) + 2 ^ 32 * val32 s₁.mem base (o + 4 * i + 4) (k - i - 1)) = 0 := by
      omega_using [this]
    rcases Nat.mul_eq_zero.mp this with h | h
    · exact absurd h (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))
    · omega_using [h]
  refine WP.mono (constWords_ok hs₁ (x := 1) hk hz 1 hk0) fun u ⟨e, K, O⟩ => ⟨?_, K₁.trans (K.mono (by decide)),
    O₁.trans O⟩
  refine VG.Proof.Weierstrass.X86.val32_of_shifts _ _ o k 1 (Nat.one_lt_two_pow (by omega_using [hk0])) fun j hj => ?_
  rw [e j hj]
  by_cases h : j < 1
  · rw [ite_of_pos h]
  · rw [ite_of_neg h, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega_using [h]))]

/-! ## Big-endian bytes into words -/

section LoadBE
open VG.Proof.Bignum VG.Proof.Bignum.X86 VG.Impl.Bignum.X86

theorem loadBES_ok {s : State} {base : Addr} {bytes n out len : Nat}
    (hs : Scr s base bytes) {b : List Instr} {A : State → Prop} (hA : Stable A base bytes)
    (hE : EndOk b (2 * n) A) (h0 : A s) (hn : 0 < n) (ho : out + 8 * n ≤ bytes)
    (hl : 0 < len) (hlen : len ≤ 8 * n)
    (hp : (s.gpr .esi).toNat + len ≤ 2 ^ 32)
    (hc : s.gpr .ecx = BitVec.ofNat 32 len)
    (hr : InRegions (s.rd ++ s.wr) (byteAddr (s.gpr .esi)) len)
    (hd : Region.Disjoint ⟨byteAddr (s.gpr .esi), len⟩ ⟨off base out, 8 * n⟩) :
    WP isa (loadBES b out) s fun t =>
      wordsVal t.mem base out n = Spec.Rsa.os2ip (Spec.Rsa.bytesAt s.mem (byteAddr (s.gpr .esi)) len) ∧
      Outside base out (8 * n) s.mem t.mem ∧ Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s t := by
  have nw := hs.nowrap
  have srcLen : len < 2 ^ 32 := by have := hs.size_lt; omega_using [ho, hlen, this]
  let dst := s.gpr .edi + BitVec.ofNat 32 out
  have dstAddr : byteAddr dst = off base out := hs.ea (by omega_using [hn, ho])
  have dstNat : dst.toNat = base.toNat + out := by
    dsimp only [dst]
    rw [BitVec.toNat_add, hs.edi_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show out < 2 ^ 32 by omega_using [hn, ho, nw]), Nat.mod_eq_of_lt (by omega_using [hn, ho, nw])]
  have dstFit : dst.toNat + 8 * n ≤ 2 ^ 32 := by omega_using [ho, nw, dstNat]
  unfold loadBES
  refine WP.seq (WP.mono (zerosWS_ok hs hA hE h0 (k := 2 * n) (by omega_using [hn]) (by omega_using [ho]))
    fun u ⟨O, Z, K⟩ => ?_)
  refine WP.seq (WP.mono (VG.Proof.Bignum.X86.loadBEArgs_ok u out hl (by rw [K.1 .ecx (by decide), hc]))
    fun v ⟨D, S, C, M, A⟩ => ?_)
  have keep : Keeps [.eax, .ebx, .ecx, .edx, .ebp, .esi] s v :=
    (K.mono (by decide)).trans (A.mono (by decide))
  have O' : Outside base out (8 * n) s.mem v.mem := by
    rw [M]
    simpa only [show 4 * (2 * n) = 8 * n by omega_using []] using O
  have vr : InRegions (v.rd ++ v.wr) (byteAddr (s.gpr .esi)) len := by
    rw [keep.2.1, keep.2.2]; exact hr
  have vw : InRegions v.wr (byteAddr dst) len := by
    rw [keep.2.2, dstAddr]
    exact hs.write (by omega_using [ho, hlen])
  have ctx := VG.Proof.Bignum.X86.reverseCtx_of_regions v (s.gpr .esi) dst srcLen hp (by omega_using [hlen, dstFit]) vr vw
    (by rw [dstAddr]; exact hd.sub_right (Region.sub_prefix hlen))
  refine WP.mono (VG.Proof.Bignum.X86.reverseBytes_ok v ctx hl
    (by rw [S, K.1 .esi (by decide)])
    (by rw [D, K.1 .edi (by decide)]) C) fun t I => ?_
  have Ot : Outside base out (8 * n) v.mem t.mem := by
    intro a ha
    apply I.outside a
    intro j hj he
    have ej : ofs base a = out + j := by
      rw [he, byteAddr_add (by omega_using [ho, hlen, nw, dstNat, hj]), dstAddr]
      exact ofs_off base (by omega_using [ho, hlen, nw, hj])
    omega_using [hn, ho, hl, hlen, hp, hc, nw, srcLen, dstNat, dstFit, Z, D, S, C, ha, hj, ej]
  have input : Spec.Rsa.bytesAt v.mem (byteAddr (s.gpr .esi)) len =
      Spec.Rsa.bytesAt s.mem (byteAddr (s.gpr .esi)) len := by
    apply VG.Proof.Dsa.outs_bytes (ranges := [(out, 8 * n)])
      (Outs.of_outside O' (by simp)) (by omega_using [hp])
    · intro r hr'
      obtain rfl := List.mem_singleton.mp hr'
      omega
    · intro r hr'
      obtain rfl := List.mem_singleton.mp hr'
      exact hd
  have padding : ∀ j, len ≤ j → j < 8 * n → t.mem (off base out + BitVec.ofNat 64 j) = 0 := by
    intro j hj hjn
    rw [I.outside _ ?_, M]
    · exact byte_zero_of_val32 Z (by omega_using [hjn])
    · intro k hk he
      rw [byteAddr_add (by omega_using [ho, hlen, nw, dstNat, hk]), dstAddr] at he
      have e := congrArg (fun a => (a - off base out).toNat) he
      rw [Mem.sub_ofNat_toNat _ (by omega_using [dstFit, hjn] : j < 2 ^ 64),
        Mem.sub_ofNat_toNat _ (by omega_using [hp, hk] : k < 2 ^ 64)] at e
      omega_using [hn, ho, hl, hlen, hp, hc, nw, srcLen, dstNat, dstFit, Z, D, S, C, hj, hjn, hk, e]
  refine ⟨?_, O'.trans Ot, keep.trans (I.rest.mono (by decide))⟩
  have value := VG.Proof.Bignum.X86.ReverseInv.os2ip I hp (by omega_using [hlen, dstFit] : dst.toNat + len ≤ 2 ^ 32)
  rw [dstAddr, input] at value
  rw [wordsVal_eq_val32, ← read_eq_val32]
  have ext := val32_zero_extension t.mem (off base out) (n := 2 * n) (by omega_using [hlen] : len ≤ 4 * (2 * n))
    (by intro j hj hjn; exact padding j hj (by omega_using [hjn]))
  rw [← read_eq_val32] at ext
  simpa only [off, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using ext.trans value

end LoadBE

/-! ## RSA's division -/

section Div
open VG.Proof.Rsa.X86.Div VG.Impl.Rsa.X86.Div

theorem copyWordsS_ok {s : State} {base : Addr} {size n src dst : Nat} (hs : Scr s base size)
    {k : List Instr} {A : State → Prop} (hA : Stable A base size) (hE : EndOk k n A) (h0 : A s)
    (hn : 0 < n) (hsrc : src + 4 * n ≤ size) (hdst : dst + 4 * n ≤ size)
    (sep : dst = src ∨ dst + 4 * n ≤ src ∨ src + 4 * n ≤ dst) :
    WP isa (copyWordsS k src dst) s fun t =>
      Outside base dst (4 * n) s.mem t.mem ∧
      val32 t.mem base dst n = val32 s.mem base src n ∧
      Keeps [.eax, .ecx, .edx, .ebx] s t := by
  unfold copyWordsS
  refine WP.seq (wp_movS rfl fun u U _ => WP.block_nil ?_)
  refine WP.mono (selectsWS_ok (hs.of_keeps U.keeps (by decide)) hA hE
    (hA.of h0 U.keeps (o := 0) (n := 0) (by rw [U.mem]; exact VG.Proof.Mont.Outside.refl _ 0 0 _)
      (Nat.zero_le _)) false U.gpr hn hsrc hsrc hdst sep sep) ?_
  rintro t ⟨frame, value, rest⟩
  refine ⟨?_, ?_, (U.keeps.mono (by decide)).trans (rest.mono (by decide))⟩
  · rw [U.mem] at frame; exact frame
  · rw [U.mem] at value; exact value

/-- The carry `c` of a chain, from its mask in `ecx` to `ebx`. -/
theorem saveBitS_ok (s : State) (c : Bool) (hc : s.gpr .ecx = cmask c) :
    WP isa (.block [.mov .ebx (.reg .ecx), .alu .and .ebx (.imm 1)]) s fun t =>
      t.gpr .ebx = (BitVec.ofBool c).setWidth 32 ∧ t.mem = s.mem ∧ Keeps [.ebx] s t := by
  refine wp_movS rfl fun u U _ => ?_
  refine wp_logicS (.inl rfl) rfl fun t T => WP.block_nil ?_
  refine ⟨?_, T.mem.trans U.mem, U.keeps.trans T.keeps⟩
  rw [T.gpr, U.gpr, hc]
  cases c <;> rfl

theorem shiftS_ok {s : State} {base : Addr} {size n dst tmp : Nat} (hs : Scr s base size)
    {k : List Instr} {A : State → Prop} (hA : Stable A base size) (hE : EndOk k n A) (h0 : A s)
    (hn : 0 < n) (hdst : dst + 4 * n ≤ size) (htmp : tmp + 4 * n ≤ size)
    (sep : tmp + 4 * n ≤ dst ∨ dst + 4 * n ≤ tmp) :
    WP isa (shiftS k dst tmp) s fun t =>
      Outs base [(dst, 4 * n), (tmp, 4 * n)] s.mem t.mem ∧
      (∃ c : Bool, val32 t.mem base dst n + 2 ^ (32 * n) * c.toNat =
          2 * val32 s.mem base dst n) ∧
      Keeps [.eax, .ecx, .edx, .ebx] s t := by
  unfold shiftS
  refine WP.seq (WP.mono (chainAddWS_ok hs hA hE h0 hn htmp hdst hdst sep sep) ?_)
  rintro u ⟨frameU, ⟨c, carry, value⟩, restU⟩
  have hu := hs.of_keeps restU (by decide)
  have au : A u := hA.of h0 restU frameU htmp
  refine WP.mono (copyWordsS_ok hu hA hE au hn htmp hdst (by omega)) ?_
  rintro t ⟨frameT, valueT, restT⟩
  refine ⟨(Outs.of_outside frameU (by simp)).trans (Outs.of_outside frameT (by simp)), ⟨c, ?_⟩,
    restU.trans restT⟩
  rw [valueT]
  omega

/-- The ends of the division's loops: over `g.n` words (`k`) and over `g.n + 1` (`k1`). -/
structure DivEnds (g : Geometry) (k k1 : List Instr) (A : State → Prop) : Prop where
  stable : Stable A g.base g.size
  k : EndOk k g.n A
  k1 : EndOk k1 (g.n + 1) A

theorem ctxRangesFit {g : Geometry} {s : State} (h : Context g s) : ∀ o ∈ g.ranges, o.1 + o.2 ≤ g.size := by
  intro o ho
  simp only [Geometry.ranges, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · exact h.fits 0
  · exact h.fits 1
  · exact h.fits 3

theorem shiftArraysS_ok {g : Geometry} {s : State} (h : Context g s) {k k1 : List Instr} {A : State → Prop}
    (hE : DivEnds g k k1 A) (h0 : A s) :
    WP isa (shiftArraysS k k1 (g.offsets 0) (g.offsets 1) (g.offsets 3)) s fun t =>
      g.value t.mem 0 = 2 * g.value s.mem 0 % 2 ^ (32 * g.n) ∧
      (g.value s.mem 1 < 2 ^ (32 * g.n) →
        g.value t.mem 1 = 2 * g.value s.mem 1 + g.value s.mem 0 / 2 ^ (32 * g.n - 1)) ∧
      Context g t ∧ Outs g.base g.ranges s.mem t.mem ∧
      Keeps [.eax, .ecx, .edx, .ebx] s t := by
  have f0 : g.offsets 0 + 4 * g.n ≤ g.size := h.fits 0
  have f1 : g.offsets 1 + 4 * (g.n + 1) ≤ g.size := h.fits 1
  have f3 : g.offsets 3 + 4 * (g.n + 1) ≤ g.size := h.fits 3
  have sep01 : g.offsets 0 + 4 * g.n ≤ g.offsets 1 ∨
      g.offsets 1 + 4 * (g.n + 1) ≤ g.offsets 0 := h.separate 0 1 (by decide)
  have sep03 : g.offsets 0 + 4 * g.n ≤ g.offsets 3 ∨
      g.offsets 3 + 4 * (g.n + 1) ≤ g.offsets 0 := h.separate 0 3 (by decide)
  have sep13 : g.offsets 1 + 4 * (g.n + 1) ≤ g.offsets 3 ∨
      g.offsets 3 + 4 * (g.n + 1) ≤ g.offsets 1 := h.separate 1 3 (by decide)
  have nowrap := h.workspace.nowrap
  have pos := h.positive
  unfold shiftArraysS
  -- The remainder doubled.
  refine WP.seq (WP.mono (shiftS_ok h.workspace hE.stable hE.k1 h0 (by omega_using []) f1 f3
    (by omega_using [sep13])) ?_)
  rintro u ⟨frameU, ⟨cr, rVal⟩, restU⟩
  have hu := h.after restU
  have au : A u := hE.stable.ofOuts h0 restU frameU (by
    intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> omega_arith)
  have quoU : g.value u.mem 0 = g.value s.mem 0 := by
    change val32 _ _ _ g.n = val32 _ _ _ g.n
    apply frameU.val32
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> omega_arith
    · omega_using [f0, nowrap]
  -- The quotient doubled, into the temporary.
  refine WP.seq (WP.mono (chainAddWS_ok hu.workspace hE.stable hE.k au pos (by omega_using [f3]) f0 f0
    (by omega_using [sep03]) (by omega_using [sep03])) ?_)
  rintro v ⟨frameV, ⟨c, carry, qVal⟩, restV⟩
  have hv := hu.after restV
  -- Its top bit into the remainder.
  have blk : WP isa (.block ([.mov .ebx (.reg .ecx), .alu .and .ebx (.imm 1)] ++
      VG.Impl.Rsa.X86.Div.insertBit (g.offsets 1))) v fun x =>
      Outs g.base [(g.offsets 1, 4 * (g.n + 1))] v.mem x.mem ∧ Keeps [.eax, .ebx] v x ∧
      (g.value v.mem 1 % 2 = 0 → g.value x.mem 1 = g.value v.mem 1 + c.toNat) :=
    WP.block_append (WP.mono (saveBitS_ok v c carry) fun w ⟨bitW, memW, restW⟩ =>
      WP.mono (insertBit_ok ((hv.after restW).workspace) (by omega_using []) f1
        (by rw [bitW]; cases c <;> decide)) fun t ⟨frameT, restT, remT⟩ => by
      refine ⟨?_, (restW.mono (by decide)).trans (restT.mono (by decide)), ?_⟩
      · rw [memW] at frameT
        exact Outs.of_outside frameT (by simp)
      · intro even
        rw [memW] at remT
        rw [show g.value t.mem 1 = val32 t.mem g.base (g.offsets 1) (g.n + 1) from rfl, remT even, bitW]
        cases c <;> rfl)
  refine WP.seq (WP.mono blk ?_)
  rintro w ⟨frameW, restW, remW⟩
  have hw := hv.after restW
  have aw : A w := hE.stable.ofOuts au (restV.trans (restW.mono (by decide)))
    ((Outs.of_outside frameV (by simp) : Outs g.base [(g.offsets 3, 4 * g.n), (g.offsets 1, 4 * (g.n + 1))] u.mem v.mem).trans
      (frameW.mono (by simp))) (by
        intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl <;> omega_arith)
  -- The temporary copied to the quotient.
  have tmpW : val32 w.mem g.base (g.offsets 3) g.n = val32 v.mem g.base (g.offsets 3) g.n := by
    apply frameW.val32
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl; omega_arith
    · omega_using [f3, nowrap]
  refine WP.mono (copyWordsS_ok hw.workspace hE.stable hE.k aw pos (by omega_using [f3]) f0 (by omega_using [sep03])) ?_
  rintro t ⟨frameT, valueT, restT⟩
  have remT : g.value t.mem 1 = g.value w.mem 1 := by
    change val32 _ _ _ (g.n + 1) = val32 _ _ _ (g.n + 1)
    exact frameT.val32 (by omega_using [sep01]) (by omega_using [f1, nowrap])
  have quoV : val32 v.mem g.base (g.offsets 0) g.n = g.value s.mem 0 := by
    rw [← quoU]
    exact frameV.val32 (by omega_using [sep03]) (by omega_using [f0, nowrap])
  have remV : g.value v.mem 1 = g.value u.mem 1 := by
    change val32 _ _ _ (g.n + 1) = val32 _ _ _ (g.n + 1)
    exact frameV.val32 (by omega_using [sep13]) (by omega_using [f1, nowrap])
  have quoBound : val32 t.mem g.base (g.offsets 0) g.n < 2 ^ (32 * g.n) := val32_lt _ _ _ _
  have quoOriginal : g.value s.mem 0 < 2 ^ (32 * g.n) := val32_lt _ _ _ _
  change val32 u.mem g.base (g.offsets 0) g.n = g.value s.mem 0 at quoU
  rw [quoU, ← Nat.two_mul] at qVal
  have radix : 2 ^ (32 * g.n) = 2 * 2 ^ (32 * g.n - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega_using [pos]
  have tmpBound : val32 v.mem g.base (g.offsets 3) g.n < 2 ^ (32 * g.n) := val32_lt _ _ _ _
  have quotient : val32 v.mem g.base (g.offsets 3) g.n = 2 * g.value s.mem 0 % 2 ^ (32 * g.n) := by
    have eq := congrArg (fun x => x % 2 ^ (32 * g.n)) qVal
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt tmpBound] at eq
    exact eq
  have high : c.toNat = g.value s.mem 0 / 2 ^ (32 * g.n - 1) := by
    rw [radix] at qVal quoOriginal tmpBound
    cases c with
    | false =>
      simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at qVal ⊢
      exact (Nat.div_eq_of_lt (by omega_using [tmpBound, qVal])).symm
    | true =>
      simp only [Bool.toNat_true, Nat.mul_one] at qVal ⊢
      exact (Nat.div_eq_of_lt_le (by omega_using [qVal]) (by omega_using [quoOriginal])).symm
  refine ⟨by change val32 _ _ _ g.n = _; rw [valueT, tmpW, quotient], ?_, hw.after restT, ?_,
    restU.trans (restV.trans ((restW.mono (by decide)).trans restT))⟩
  · intro remBound
    change g.value u.mem 1 + 2 ^ (32 * (g.n + 1)) * cr.toNat = 2 * g.value s.mem 1 at rVal
    have remWidth : g.value u.mem 1 < 2 ^ (32 * (g.n + 1)) := val32_lt _ _ _ _
    rw [pow32_succ] at rVal
    have remDouble : g.value u.mem 1 = 2 * g.value s.mem 1 := by
      cases cr <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at rVal <;>
        omega_arith
    have even : g.value v.mem 1 % 2 = 0 := by rw [remV, remDouble]; omega_using []
    rw [remT, remW even, remV, remDouble, high]
  · refine (frameU.mono (by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [Geometry.ranges])).trans ?_
    refine (quotientShift_frame (Outs.of_outside frameV (by simp))).trans ?_
    refine (frameW.mono (by
      intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl; simp [Geometry.ranges])).trans ?_
    exact quotientShift_frame (Outs.of_outside frameT (by simp))

theorem reduceS_ok {g : Geometry} {s : State} (h : Context g s) {k1 : List Instr} {A : State → Prop}
    (hA : Stable A g.base g.size) (hE : EndOk k1 (g.n + 1) A) (h0 : A s) :
    WP isa (reduceS k1 (g.offsets 0) (g.offsets 1) (g.offsets 2) (g.offsets 3)) s fun t =>
      Outs g.base g.ranges s.mem t.mem ∧
      g.value t.mem 1 =
        (if g.value s.mem 1 < g.value s.mem 2 then g.value s.mem 1 else g.value s.mem 1 - g.value s.mem 2) ∧
      (g.value s.mem 0 % 2 = 0 →
        g.value t.mem 0 = g.value s.mem 0 + (if g.value s.mem 1 < g.value s.mem 2 then 0 else 1)) ∧
      Context g t ∧ Keeps [.eax, .ecx, .edx, .ebx] s t := by
  have f0 : g.offsets 0 + 4 * g.n ≤ g.size := h.fits 0
  have f1 : g.offsets 1 + 4 * (g.n + 1) ≤ g.size := h.fits 1
  have f2 : g.offsets 2 + 4 * (g.n + 1) ≤ g.size := h.fits 2
  have f3 : g.offsets 3 + 4 * (g.n + 1) ≤ g.size := h.fits 3
  have sep01 : g.offsets 0 + 4 * g.n ≤ g.offsets 1 ∨
      g.offsets 1 + 4 * (g.n + 1) ≤ g.offsets 0 := h.separate 0 1 (by decide)
  have sep02 : g.offsets 0 + 4 * g.n ≤ g.offsets 2 ∨
      g.offsets 2 + 4 * (g.n + 1) ≤ g.offsets 0 := h.separate 0 2 (by decide)
  have sep03 : g.offsets 0 + 4 * g.n ≤ g.offsets 3 ∨
      g.offsets 3 + 4 * (g.n + 1) ≤ g.offsets 0 := h.separate 0 3 (by decide)
  have sr : g.offsets 3 + 4 * (g.n + 1) ≤ g.offsets 1 ∨ g.offsets 1 + 4 * (g.n + 1) ≤ g.offsets 3 :=
    h.separate 3 1 (by decide)
  have sd : g.offsets 3 + 4 * (g.n + 1) ≤ g.offsets 2 ∨ g.offsets 2 + 4 * (g.n + 1) ≤ g.offsets 3 :=
    h.separate 3 2 (by decide)
  have nowrap := h.workspace.nowrap
  unfold reduceS
  refine WP.seq (WP.mono (chainSubWS_ok h.workspace hA hE h0 (by omega_using []) f3 f1 f2 sr sd) ?_)
  rintro u ⟨frameU, ⟨c, carry, value⟩, restU⟩
  have hu := h.after restU
  have blk : WP isa (.block (VG.Impl.Rsa.X86.Div.selectMask ++ VG.Impl.Rsa.X86.Div.insertBit (g.offsets 0))) u
      fun x => x.gpr .ecx = cmask (!c) ∧ Outside g.base (g.offsets 0) (4 * g.n) u.mem x.mem ∧
        Keeps [.eax, .ebx, .ecx] u x ∧
        (g.value u.mem 0 % 2 = 0 → g.value x.mem 0 = g.value u.mem 0 + (!c).toNat) :=
    WP.block_append (WP.mono (selectMask_ok u c carry) fun w ⟨mask, bit, memW, restW⟩ =>
      WP.mono (insertBit_ok ((hu.after restW).workspace) h.positive f0
        (by rw [bit]; cases c <;> decide)) fun t ⟨frameT, restT, quoT⟩ => by
      refine ⟨by rw [restT.1 .ecx (by decide), mask], by rw [memW] at frameT; exact frameT,
        (restW.mono (by decide)).trans (restT.mono (by decide)), ?_⟩
      intro even
      rw [memW] at quoT
      rw [show g.value t.mem 0 = val32 t.mem g.base (g.offsets 0) g.n from rfl, quoT even, bit]
      cases c <;> rfl)
  refine WP.seq (WP.mono blk ?_)
  rintro w ⟨mask, frameW, restW, quoW⟩
  have hw := hu.after restW
  have aw : A w := hA.ofOuts h0 (restU.trans (restW.mono (by decide)))
    ((Outs.of_outside frameU (by simp) : Outs g.base [(g.offsets 3, 4 * (g.n + 1)), (g.offsets 0, 4 * g.n)] s.mem u.mem).trans
      (Outs.of_outside frameW (by simp))) (by
        intro o ho; simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl <;> omega_arith)
  refine WP.mono (selectsWS_ok hw.workspace hA hE aw (!c) mask (by omega_using []) f1 f3 f1 (.inl rfl)
    (by omega_using [sr])) ?_
  rintro t ⟨frameT, valueT, restT⟩
  have ub := val32_lt u.mem g.base (g.offsets 3) (g.n + 1)
  have remU : g.value u.mem 1 = g.value s.mem 1 := by
    change val32 _ _ _ (g.n + 1) = val32 _ _ _ (g.n + 1)
    exact frameU.val32 (by omega_using [sr]) (by omega_using [f1, nowrap])
  have divU : g.value u.mem 2 = g.value s.mem 2 := by
    change val32 _ _ _ (g.n + 1) = val32 _ _ _ (g.n + 1)
    exact frameU.val32 (by omega_using [sd]) (by omega_using [f2, nowrap])
  have quoU : g.value u.mem 0 = g.value s.mem 0 := by
    change val32 _ _ _ g.n = val32 _ _ _ g.n
    exact frameU.val32 (by omega_using [sep03]) (by omega_using [f0, nowrap])
  have tmpW : val32 w.mem g.base (g.offsets 3) (g.n + 1) = val32 u.mem g.base (g.offsets 3) (g.n + 1) :=
    frameW.val32 (by omega_using [sep03]) (by omega_using [f3, nowrap])
  have remW : val32 w.mem g.base (g.offsets 1) (g.n + 1) = g.value s.mem 1 := by
    rw [← remU]; exact frameW.val32 (by omega_using [sep01]) (by omega_using [f1, nowrap])
  have quoT : g.value t.mem 0 = g.value w.mem 0 := by
    change val32 _ _ _ g.n = val32 _ _ _ g.n
    exact frameT.val32 (by omega_using [sep01]) (by omega_using [f0, nowrap])
  have rb := val32_lt s.mem g.base (g.offsets 1) (g.n + 1)
  have db := val32_lt s.mem g.base (g.offsets 2) (g.n + 1)
  change val32 u.mem g.base (g.offsets 3) (g.n + 1) + g.value s.mem 2 = g.value s.mem 1 + 2 ^ (32 * (g.n + 1)) * c.toNat
    at value
  have lt : (g.value s.mem 1 < g.value s.mem 2) = (c = true) := by
    cases c <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at value <;>
      simp only [reduceCtorEq, eq_iff_iff, iff_false, iff_true, Nat.not_lt] <;> omega_arith
  refine ⟨?_, ?_, ?_, hw.after restT, restU.trans ((restW.mono (by decide)).trans (restT.mono (by decide)))⟩
  · refine (Outs.of_outside frameU (by simp [Geometry.ranges])).trans ?_
    refine (Outs.of_outside frameW (by simp [Geometry.ranges])).trans ?_
    exact Outs.of_outside frameT (by simp [Geometry.ranges])
  · change val32 _ _ _ (g.n + 1) = _
    rw [valueT]
    cases c with
    | false =>
      simp only [Bool.not_false, ite_true, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at value lt ⊢
      rw [tmpW, ite_eq_right (by simpa using lt)]
      omega_using [value]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false] at lt ⊢
      rw [remW, ite_eq_left (by simpa using lt)]
  · intro even
    rw [quoT, quoW (by rw [quoU]; exact even), quoU]
    congr 1
    cases c <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false] at lt ⊢
    · rw [ite_eq_right (by simpa using lt)]
    · rw [ite_eq_left (by simpa using lt)]

theorem stepS_ok {g : Geometry} {s : State} (h : Context g s) {k k1 : List Instr} {A : State → Prop}
    (hE : DivEnds g k k1 A) (h0 : A s) :
    WP isa (stepS k k1 (g.offsets 0) (g.offsets 1) (g.offsets 2) (g.offsets 3)) s fun t =>
      t.gpr .esi = s.gpr .esi - 1 ∧ t.zf = some (s.gpr .esi - 1 == 0) ∧ Context g t ∧
      Outs g.base g.ranges s.mem t.mem ∧ Keeps [.eax, .ecx, .edx, .ebp, .ebx, .esi] s t ∧
      (g.value s.mem 1 < g.value s.mem 2 → g.value s.mem 2 < 2 ^ (32 * g.n) →
        (g.value t.mem 1, g.value t.mem 0) =
          Rsa.divStep (g.value s.mem 2) (32 * g.n) (g.value s.mem 1, g.value s.mem 0)) := by
  have pos := h.positive
  unfold stepS
  refine WP.seq (WP.mono (shiftArraysS_ok h hE h0) ?_)
  rintro u ⟨qU, rU, hu, frameU, restU⟩
  have dU := h.divisor_frame frameU
  have au : A u := hE.stable.ofOuts h0 restU frameU (ctxRangesFit h)
  refine WP.seq (WP.mono (reduceS_ok hu hE.stable hE.k1 au) ?_)
  rintro v ⟨frameV, rV, qV, hv, restV⟩
  refine WP.mono (count_ok v) ?_
  rintro t ⟨count, zero, memT, restT⟩
  have countV : v.gpr .esi = s.gpr .esi :=
    (restV.1 .esi (by decide)).trans (restU.1 .esi (by decide))
  refine ⟨by rw [count, countV], by rw [zero, countV], hv.after restT,
    by rw [memT]; exact frameU.trans frameV,
    (restU.mono (by decide)).trans ((restV.mono (by decide)).trans (restT.mono (by decide))), ?_⟩
  intro remBound divBound
  have rValue := rU (Nat.lt_trans remBound divBound)
  have radix : 2 ^ (32 * g.n) = 2 * 2 ^ (32 * g.n - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega_using [pos]
  have even : g.value u.mem 0 % 2 = 0 := by
    rw [qU, Nat.mod_mod_of_dvd _ ⟨2 ^ (32 * g.n - 1), radix⟩]
    omega_using []
  rw [memT, rV, qV even, qU, rValue, dU]
  dsimp only [Rsa.divStep]
  split <;> simp

theorem loopS_ok {g : Geometry} {s0 s : State} {D N : Nat} {k k1 : List Instr} {A : State → Prop}
    (hE : DivEnds g k k1 A) (h00 : A s0)
    (h : Invariant g s0 D N 0 s) (boundN : N < 2 ^ (32 * g.n)) :
    WP isa (.loop (stepS k k1 (g.offsets 0) (g.offsets 1) (g.offsets 2) (g.offsets 3)) .ne) s
      (Invariant g s0 D N (32 * g.n)) := by
  have positive := h.ctx.positive
  have bound := h.ctx.bound
  let I := fun k t => ∃ i, i + k = 32 * g.n ∧ 0 < k ∧ Invariant g s0 D N i t
  refine WP.loop (M := isa) I ?_ (32 * g.n) s ⟨0, by omega_arith, by omega_arith, h⟩
  intro k' t pre
  obtain ⟨i, sum, hk, inv⟩ := pre
  refine WP.mono (stepS_ok inv.ctx hE (hE.stable.ofOuts h00 inv.rest inv.frame (ctxRangesFit inv.ctx))) ?_
  rintro u ⟨count, zero, ctxU, frameU, restU, valueU⟩
  have countU : u.gpr .esi = BitVec.ofNat 32 (32 * g.n - (i + 1)) := by
    rw [count, inv.count]
    change BitVec.ofNat 32 (32 * g.n - i) - BitVec.ofNat 32 1 = _
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega_arith)]
    congr 1
  have zeroU : u.zf = some (decide (i + 1 = 32 * g.n)) := by
    rw [zero, inv.count]
    change some (BitVec.ofNat 32 (32 * g.n - i) - BitVec.ofNat 32 1 == 0) = _
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega_arith), VG.X86.Wp.ofNat_beq_zero (by omega_arith)]
    simp only [show 32 * g.n - i - 1 = 0 ↔ i + 1 = 32 * g.n by omega_arith]
  have next : Invariant g s0 D N (i + 1) u := by
    refine ⟨ctxU, by omega_arith, countU, inv.frame.trans frameU, inv.rest.trans restU,
      (inv.ctx.divisor_frame frameU).trans inv.divisor, ?_⟩
    intro dPos dBound
    have previous := inv.value dPos dBound
    obtain ⟨q, less, _, _, _⟩ := VG.Proof.Rsa.divIter_inv dPos boundN i (by omega_arith)
    rw [← previous] at less
    rw [inv.divisor] at valueU
    exact (valueU less dBound).trans (by rw [previous]; rfl)
  by_cases done : i + 1 = 32 * g.n
  · left
    refine ⟨?_, done ▸ next⟩
    change u.zf.map not = some false
    simp only [zeroU, done, decide_true, Option.map_some, Bool.not_true]
  · right
    refine ⟨?_, k' - 1, by omega_arith, i + 1, by omega_arith, by omega_arith, next⟩
    change u.zf.map not = some true
    simp only [zeroU, done, decide_false, Option.map_some, Bool.not_false]

theorem initS_ok {g : Geometry} {s : State} (h : Context g s) {k k1 : List Instr} {bits : Src} {A : State → Prop}
    (hE : DivEnds g k k1 A) (h0 : A s)
    (hbits : ∀ t, A t → readSrc t bits = some (BitVec.ofNat 32 (32 * g.n))) :
    WP isa (.seq (zerosWS (g.offsets 1) k1) (.block [.mov .esi bits])) s fun t =>
      g.value t.mem 1 = 0 ∧ g.value t.mem 0 = g.value s.mem 0 ∧
      t.gpr .esi = BitVec.ofNat 32 (32 * g.n) ∧ Context g t ∧
      Outs g.base g.ranges s.mem t.mem ∧ Keeps [.eax, .ecx, .edx, .ebp, .ebx, .esi] s t := by
  have f1 : g.offsets 1 + 4 * (g.n + 1) ≤ g.size := h.fits 1
  have f0 : g.offsets 0 + 4 * g.n ≤ g.size := h.fits 0
  have sep : g.offsets 0 + 4 * g.n ≤ g.offsets 1 ∨
      g.offsets 1 + 4 * (g.n + 1) ≤ g.offsets 0 := h.separate 0 1 (by decide)
  have nowrap := h.workspace.nowrap
  refine WP.seq (WP.mono (zerosWS_ok h.workspace hE.stable hE.k1 h0 (by omega) f1) ?_)
  rintro u ⟨frameU, zero, restU⟩
  refine wp_movS (hbits u (hE.stable.of h0 restU frameU f1)) fun t T _ => WP.block_nil ?_
  refine ⟨?_, ?_, T.gpr, (h.after restU).after T.keeps, ?_,
    (restU.mono (by decide)).trans (T.keeps.mono (by decide))⟩
  · rw [T.mem]; exact zero
  · rw [T.mem]
    change val32 _ _ _ g.n = val32 _ _ _ g.n
    exact frameU.val32 sep (by omega)
  · rw [T.mem]
    exact Outs.of_outside frameU (by simp [Geometry.ranges])

/-- `Div.code_ok`, for `divS`: its count of steps `bits`, `32 n`, an operand too. -/
theorem divS_ok {g : Geometry} {s : State} (h : Context g s) {k k1 : List Instr} {bits : Src} {A : State → Prop}
    (hE : DivEnds g k k1 A) (h0 : A s)
    (hbits : ∀ t, A t → readSrc t bits = some (BitVec.ofNat 32 (32 * g.n))) :
    WP isa (divS k k1 bits (g.offsets 0) (g.offsets 1) (g.offsets 2) (g.offsets 3)) s fun t =>
      Context g t ∧ Outs g.base g.ranges s.mem t.mem ∧ Keeps [.eax, .ecx, .edx, .ebp, .ebx, .esi] s t ∧
      (0 < g.value s.mem 2 → g.value s.mem 2 < 2 ^ (32 * g.n) →
        g.value t.mem 1 = g.value s.mem 0 % g.value s.mem 2 ∧
        g.value t.mem 0 = g.value s.mem 0 / g.value s.mem 2) := by
  unfold divS
  refine WP.seq (WP.mono (initS_ok h hE h0 hbits) ?_)
  rintro u ⟨rU, qU, count, ctxU, frameU, restU⟩
  have boundN : g.value s.mem 0 < 2 ^ (32 * g.n) := val32_lt _ _ _ _
  have inv : Invariant g s (g.value s.mem 2) (g.value s.mem 0) 0 u :=
    ⟨ctxU, by omega_using [], by simpa only [Nat.sub_zero] using count, frameU, restU,
      h.divisor_frame frameU, fun _ _ => by rw [rU, qU]; rfl⟩
  refine WP.mono (loopS_ok hE h0 inv boundN) ?_
  intro t done
  refine ⟨done.ctx, done.frame, done.rest, fun dPos dBound => ?_⟩
  have value := done.value dPos dBound
  rw [VG.Proof.Rsa.divIter_done dPos boundN] at value
  exact Prod.mk.inj value

end Div

end VG.Proof.Dsa.X86.Generation
