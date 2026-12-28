module

public import VerifiedGarbage.Impl.Weierstrass.AArch64
public import VerifiedGarbage.Proof.Weierstrass.AArch64.MontFn
public import VerifiedGarbage.Proof.Mont.AArch64.Ops
import VerifiedGarbage.Proof.Mont.AArch64.P521
import VerifiedGarbage.Proof.Weierstrass.AArch64.MontCall
import VerifiedGarbage.Proof.Weierstrass.AArch64.MontModuli
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Block

/-!
# P-521's field square as a function, and calls of it and of the product, on AArch64

The square (`Impl/Weierstrass/AArch64/P521.lean`) is the body of
`Proof/Mont/AArch64/P521.lean` in the entry and exit of the other functions
(`mulFnOf_ok`); `fieldCall521_ok` is a call of it or of the product, as the inline product.
-/

-- separate module: the calls, apart from the field programs that make them
@[expose] public section

set_option exponentiation.threshold 1024

namespace VG.Proof.Weierstrass.AArch64.Mont

open VG VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass.AArch64 VG.Impl.Weierstrass.AArch64.Mont
open VG.Proof.Mont VG.Proof.Mont.AArch64
open VG.Impl.Mont.AArch64.P521 (prime)
open VG.Proof.Ed25519.AArch64 (Keeps)

private theorem code_novec (ra rb : Reg) (a b : Nat) (os : List Impl.Mont.AArch64.P521.Op) :
    ∀ i ∈ Impl.Mont.AArch64.P521.code ra rb a b os, vdstOf i = none := by
  intro i h
  obtain ⟨o, -, rfl⟩ := List.mem_map.mp h
  cases o <;> rfl

private theorem clob_bodyW : ∀ r ∈ clob 9, r ∈ bodyW 9 := by decide

private theorem sqrBody_ok {s : State} {base : Addr} {size : Nat} (_ : Scr s base size) {pa pb po : Addr}
    (hpa : Ptr s (raF 9) pa (8 * 9)) (_ : Ptr s .x3 pb (8 * 9)) (hpo : PtrW s (roF 9) po (8 * 9))
    (hA : wordsVal s.mem pa 0 9 < prime) :
    WP isa (.block P521.sqrBody) s fun s' =>
      (∀ r, r ∉ bodyW 9 → s'.gpr r = s.gpr r) ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧ s'.sp = s.sp ∧
      Outside po 0 (8 * 9) s.mem s'.mem ∧ wordsVal s'.mem po 0 9 < prime ∧
      wordsVal s'.mem po 0 9 * 2 ^ (64 * 9) % prime = wordsVal s.mem pa 0 9 * wordsVal s.mem pa 0 9 % prime :=
  WP.mono (Mont.AArch64.P521.sqrR_ok hpa hpo (by decide) (by decide) (o := 0) (a := 0) (by decide) (by decide) rfl rfl hA)
    fun _ ⟨K, hlt, he⟩ => ⟨fun r hr => K.gpr r fun h => hr (clob_bodyW r h), K.rd, K.wr, K.sp, K.mem, hlt, he⟩

private theorem fn_wp (body : List Instr) {s : State} {Q : State → Prop} : WP isa (P521.fn body) s Q ↔
    WP isa (.block (zextCode ++ (saveCode 9 ++ (ptrsCode 9 ++ (body ++ restoreCode 9))))) s Q := by
  rw [P521.fn, WP.seq_iff, ← WP.block_append_iff]
  simp only [ptrsCode, raF, roF, Nat.reduceLeDiff, ite_false, List.append_assoc]

/-- A call of P-521's product or square, as the inline product. -/
theorem fieldCall521_ok {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {M : Mod} {m : Nat}
    (hM : ModOkA M size m s.mem base) (hf : P521.isField M.n m = true) (htmp : M.tmp = moAt M.n) {o a b : Nat}
    (ho : o + 8 * M.n ≤ own M.n) (ha : a + 8 * M.n ≤ own M.n) (hb : b + 8 * M.n ≤ own M.n)
    (hA : wordsVal s.mem base a M.n < m) (hB : wordsVal s.mem base b M.n < m) :
    WP isa (fieldCall521 o a b) s fun s' => OpKeep M base o s s' ∧ wordsVal s'.mem base o M.n < m ∧
      wordsVal s'.mem base o M.n * 2 ^ (64 * M.n) % m =
        wordsVal s.mem base a M.n * wordsVal s.mem base b M.n % m := by
  simp only [P521.isField, Bool.and_eq_true, beq_iff_eq] at hf
  obtain ⟨hn, rfl⟩ := hf
  rw [fieldCall521]
  split
  · rename_i hab
    obtain rfl := beq_iff_eq.mp hab
    refine callProg_ok hs hM (.inr (.inr (.inr (.inr hn)))) htmp ho ha ha (code := P521.sqrFn) rfl (fun A _ => A < prime) (fun A _ => A * A) hA
      fun {W t} hp hA => ?_
    rw [hn] at hp hA ⊢
    rw [P521.sqrFn, fn_wp]
    exact mulFnOf_ok (n := 9) (.inr rfl) (fun A _ => A < prime) (fun A _ => A * A)
      (fun i hi => (List.mem_append.mp hi).elim (code_novec _ _ _ _ _ i) (storesR_novec _ _ _ i)) sqrBody_ok hp hA
  · have h := mulCall_ok (f := Impl.Weierstrass.Mont.p521p.fn "mul") hs hM (hn ▸ p521p_ok) htmp ho ha hb hB
    rw [hn] at h ⊢
    exact h

end VG.Proof.Weierstrass.AArch64.Mont
