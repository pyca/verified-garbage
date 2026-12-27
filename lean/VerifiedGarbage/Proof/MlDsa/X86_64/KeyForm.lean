module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sign.Frag
public import VerifiedGarbage.Proof.MlDsa.KeyForm
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
import VerifiedGarbage.Proof.MlDsa.X86_64.Sign.BlockTr
import VerifiedGarbage.Proof.MlKem.X86_64.Contracts
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.MlKem.X86_64.Rel
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Framework.Offset

/-!
# ML-DSA on x86-64: loading a key's flag

The instructions that load the flag of a key of a form (`Impl.MlDsa.KeyForm`,
`Proof/MlDsa/KeyForm.lean`): `flagAt_ok`, `flagAt_tr`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64

open VG VG.X86_64
open VG.Impl.MlDsa (KeyForm)
open VG.Impl.MlDsa.X86_64 (flagAt callFlag)
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- What a block that writes only `d ← v` leaves. -/
structure Moved (d : Reg) (v : BitVec 64) (σ s : State) : Prop where
  gpr : ∀ r, r ≠ d → s.gpr r = σ.gpr r
  val : s.gpr d = v
  mem : s.mem = σ.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
  mx : s.mxcsr = σ.mxcsr
  sy : s.syms = σ.syms

theorem flagAt_ok (d : Reg) {len : Nat} (k : KeyForm) (σ : State)
    (hin : k = .matrix → InRegions (σ.rd ++ σ.wr) (σ.gpr .rdi + BitVec.ofNat 64 len) 8) :
    WP isa (.block (flagAt d .rdi len k)) σ (Moved d (keyFlag len k σ.mem (σ.gpr .rdi)) σ) := by
  have fin : ∀ {is : List Instr} {v : BitVec 64}, WP isa (.block is) σ (fun s => (s.gpr d = v ∧ s.mem = σ.mem ∧
      s.mxcsr = σ.mxcsr) ∧ VG.Proof.MlKem.X86_64.Keep [d] σ s) → WP isa (.block is) σ (Moved d v σ) := fun h =>
    WP.mono_syms h fun s ⟨⟨h9, hm, hx⟩, k⟩ hy =>
      ⟨fun r hr => k.gpr (by simpa using hr), h9, hm, k.2.1, k.2.2, hx, hy⟩
  cases k
  · exact fin (VG.Proof.MlKem.X86_64.WP.keep [d] (Q := fun s => s.gpr d = 0 ∧ s.mem = σ.mem ∧ s.mxcsr = σ.mxcsr)
      (by unfold flagAt; xrun <;> rfl) (by cases d <;> rfl))
  · have h := hin rfl
    exact fin (VG.Proof.MlKem.X86_64.WP.keep [d] (Q := fun s => s.gpr d = σ.mem.readW (σ.gpr .rdi + BitVec.ofNat 64 len) 64 ∧
      s.mem = σ.mem ∧ s.mxcsr = σ.mxcsr) (by unfold flagAt; xrun [h]; rfl) (by cases d <;> rfl))

/-- Loading the flag leaks the key's address. -/
theorem flagAt_tr {d : Reg} (hd : d ≠ .rdi) {len : Nat} {k : KeyForm} {P : State → State → Prop}
    (hP : ∀ x y, P x y → x.gpr .rdi = y.gpr .rdi) :
    RelCT isa P (.block (flagAt d .rdi len k)) fun _ _ => True := by
  cases k
  · exact Sign.block_tr (rs := []) (by cases d <;> rfl) fun _ _ _ r hr => absurd hr List.not_mem_nil
  · exact Sign.block_tr (rs := [.rdi]) (by cases d <;> first | rfl | exact absurd rfl hd) fun x y h r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hP x y h

/-- What a block that writes none but the status flags leaves, seen as a write of `d`. -/
theorem Moved.trans {d : Reg} {v : BitVec 64} {σ s t : State} (h : Moved d v σ s) (h' : Moved d (s.gpr d) s t) :
    Moved d v σ t :=
  ⟨fun r hr => (h'.gpr r hr).trans (h.gpr r hr), h'.val.trans h.val, h'.mem.trans h.mem, h'.rd.trans h.rd,
    h'.wr.trans h.wr, h'.mx.trans h.mx, h'.sy.trans h.sy⟩

theorem testFlag_ok (s : State) :
    WP isa (.block [.alu .test .r9 (.reg .r9)]) s fun t => Moved .r9 (s.gpr .r9) s t ∧ t.zf = some (s.gpr .r9 == 0) :=
  WP.mono_syms (VG.Proof.MlKem.X86_64.WP.keep [.r9] (Q := fun t => t.gpr .r9 = s.gpr .r9 ∧ t.mem = s.mem ∧ t.mxcsr = s.mxcsr ∧
      t.zf = some ((s.gpr .r9 &&& s.gpr .r9) == 0)) (by xrun; rfl) (by decide))
    fun t ⟨⟨h9, hm, hx, hz⟩, k⟩ hy => ⟨⟨fun r hr => k.gpr (by simpa using hr), h9, hm, k.2.1, k.2.2, hx, hy⟩,
      by rw [hz, BitVec.and_self]⟩

/-- `callFlag` runs the call from the same state but for the status flags, unless the key is a matrix key with the
flag 0: then it only writes 0 to `rax`. -/
theorem callFlag_ok {k : KeyForm} {n : String} {c : Prog isa} {s : State} {Q : State → Prop}
    (h : ∀ t, Moved .r9 (s.gpr .r9) s t → (k = .matrix → s.gpr .r9 ≠ 0) → WP isa (.call n c) t Q)
    (h0 : k = .matrix → s.gpr .r9 = 0 → ∀ t, Moved .rax 0 s t → Q t) : WP isa (callFlag k n c) s Q := by
  cases k
  · exact h s ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ nofun
  · refine WP.seq (WP.mono (testFlag_ok s) fun t ⟨hm, hz⟩ => ?_)
    refine WP.ite (M := isa) (!(s.gpr .r9 == 0)) (show t.zf.map (!·) = _ by rw [hz]; rfl) (fun hb => ?_) fun hb => ?_
    · exact h t hm fun _ => by simpa using hb
    · refine WP.mono_syms (VG.Proof.MlKem.X86_64.WP.keep [.rax] (Q := fun u => u.gpr .rax = 0 ∧ u.mem = t.mem ∧
        u.mxcsr = t.mxcsr) (by xrun <;> rfl) rfl) fun u ⟨⟨ha, hu, hx⟩, k⟩ hy => ?_
      refine h0 rfl (by simpa using hb) u ⟨fun r hr => (k.gpr (by simpa using hr)).trans ?_, ha, hu.trans hm.mem,
        k.2.1.trans hm.rd, k.2.2.trans hm.wr, hx.trans hm.mx, hy.trans hm.sy⟩
      by_cases h9 : r = .r9
      · subst h9; exact hm.val
      · exact hm.gpr r h9

/-- `callFlag` is constant time if the call is: the flag is public. -/
theorem callFlag_tr {k : KeyForm} {n : String} {c : Prog isa} {P : State → State → Prop}
    (h9 : ∀ x y, P x y → x.gpr .r9 = y.gpr .r9)
    (h : RelCT isa (fun x y => ∃ a b, P a b ∧ Moved .r9 (a.gpr .r9) a x ∧ Moved .r9 (b.gpr .r9) b y ∧
      (k = .matrix → a.gpr .r9 ≠ 0 ∧ b.gpr .r9 ≠ 0)) (.call n c) fun _ _ => True) :
    RelCT isa P (callFlag k n c) fun _ _ => True := by
  cases k
  · exact RelCT.mono h (fun x y hp => ⟨x, y, hp, ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, nofun⟩) fun _ _ h => h
  · refine RelCT.seq (VG.Proof.MlKem.X86_64.RelCT.postDep
      (Sign.block_tr (rs := []) rfl fun _ _ _ r hr => absurd hr List.not_mem_nil)
      (fun x y _ => ⟨testFlag_ok x, testFlag_ok y⟩) (Q := fun x y => ∃ a b, P a b ∧
        (Moved .r9 (a.gpr .r9) a x ∧ x.zf = some (a.gpr .r9 == 0)) ∧ (Moved .r9 (b.gpr .r9) b y ∧ y.zf = some (b.gpr .r9 == 0)))
      fun a b x y hp hx hy => ⟨a, b, hp, hx, hy⟩) (RelCT.ite ?_ ?_ ?_)
    · rintro x y ⟨a, b, hp, ⟨-, hx⟩, ⟨-, hy⟩⟩
      show x.zf.map (!·) = y.zf.map (!·)
      rw [hx, hy, h9 _ _ hp]
    · refine RelCT.mono h (fun x y ⟨⟨a, b, hp, ⟨mx, hx⟩, ⟨my, hy⟩⟩, hc⟩ => ⟨a, b, hp, mx, my, fun _ => ?_⟩) fun _ _ h => h
      have hc' : x.zf.map (!·) = some true := hc
      rw [hx] at hc'
      have ha : a.gpr .r9 ≠ 0 := by simpa using hc'
      exact ⟨ha, by rw [← h9 _ _ hp]; exact ha⟩
    · exact Sign.block_tr (rs := []) rfl fun _ _ _ r hr => absurd hr List.not_mem_nil

end VG.Proof.MlDsa.X86_64
