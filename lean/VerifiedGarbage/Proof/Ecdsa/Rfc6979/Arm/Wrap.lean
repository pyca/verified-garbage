module

public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.Arm.Table
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Reduce
import VerifiedGarbage.Proof.Framework.Arm.RegUpd
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Arm.Frame
import VerifiedGarbage.Proof.Framework.Arm.CallF
import VerifiedGarbage.Proof.Framework.Arm.Call
import VerifiedGarbage.Proof.Framework.Arm.Inline
import VerifiedGarbage.Proof.Framework.Arm.Steps
import VerifiedGarbage.Proof.Framework.Arm.StackScratchConsts
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.OffsetBelow
import VerifiedGarbage.Proof.Pbkdf2.Whole.Arm.Calls

-- separate module: the wrapper's proof, whose stepping and frame lemmas TableSat's own proofs do not import

/-!
# Deterministic ECDSA on 32-bit ARM: the function, around its body

`vg_ecdsa_<curve>_sign` (`Cfg.sign`) pushes `{r12, lr}`, loads `scratch`
and the table and pushes them again, as the stack arguments of the body
(`Cfg.inner`, the same code for either `core`), puts `core`'s address in
`r3` and calls the body, whose contract is `tabK` (`innerT_ok`,
`innerT_ct`). Its own contract, `tabKW`, is `tabK` with 16 more bytes of
stack (`stackW`), `r3` unconstrained, and `core`'s address public.

The body's entry state (`bodyIn`) differs from ours only by the 16 bytes
below the stack pointer, which the contract reserves, in `r3`, `lr`, `r12`,
the flags and the permissions (`preW_body`); so the body's result, which
reads only `d` and `digest`, is ours (`tres_body`), and two runs whose
public data agree enter it with public data that agree (`pub_body`).
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.Arm

open VG VG.Arm VG.Arm.FrameStack VG.Impl.Ecdsa.Rfc6979.Arm
open VG.Proof.HmacTable.Arm (HVar fnsOf names tA)

/-- The stack the function's contract reserves: the body's, and the 16
bytes of the function's two frames, with the `x` bytes that `core` needs beyond
what it gives every curve's (`RfcCurve.coreExtra`). -/
def stackW (x : Nat) : Nat := 560 + x

/-- `tabFacts`, but for `r3`, which the function sets. -/
def tabFactsW (F : Impl.Pbkdf2.Whole.Arm.Fns) (f : Fns) (coN : String) (s : State) : Prop :=
  tabFacts F f coN (s.setReg .r3 (s.syms coN))

variable {R : RfcCurve} {T : Spec.Ecdsa.Rfc6979.TableInstance} {vs : List HVar}

/-- What the function's contract with the table of `w` says on entry. -/
def PreWW (R : RfcCurve) (T : Spec.Ecdsa.Rfc6979.TableInstance) (vs : List HVar) (w : HVar) (s : State) :
    Prop :=
  (rfcArm (instOf T w) (stackW R.coreExtra) R.coreConsts (tabFactsW w.F (fnsOf vs) R.coreN)
      (R.coreN :: (R.coreFns ++ names vs))).pre s ∧
    s.mem.readW (tA (stackArg s 1) 12) 32 = BitVec.ofNat 32 (Spec.HashTable.index w.G)

open Spec.Weierstrass Spec.Ecdsa in
/-- The function's contract with whichever of the tables of `vs` the table `hmac` is. -/
def tabKW (R : RfcCurve) (T : Spec.Ecdsa.Rfc6979.TableInstance) (vs : List HVar) : Contract isa where
  pre s := ∃ w ∈ vs, WOk w ∧ PreWW R T vs w s
  post s s' := ∀ w ∈ vs, WOk w → PreWW R T vs w s →
    match (T.result w.G w.ok.hH.SH.H s.mem (State.addr (s.gpr .r1)) (State.addr (s.gpr .r2))).1 with
    | some rs => BitVec.setWidth 32 (s'.gpr .r1 ++ s'.gpr .r0) = 1 ∧
        bytesAt s'.mem (State.addr (s.gpr .r0)) (2 * T.ecdsa.curve.len) = encode T.ecdsa.curve rs
    | none => BitVec.setWidth 32 (s'.gpr .r1 ++ s'.gpr .r0) = 0 ∧
        bytesAt s'.mem (State.addr (s.gpr .r0)) (2 * T.ecdsa.curve.len) = List.replicate (2 * T.ecdsa.curve.len) 0
  pub s₁ s₂ := ∃ w ∈ vs, WOk w ∧ PreWW R T vs w s₁ ∧ PreWW R T vs w s₂ ∧
    (rfcArm (instOf T w) (stackW R.coreExtra) R.coreConsts (tabFactsW w.F (fnsOf vs) R.coreN)
      (R.coreN :: (R.coreFns ++ names vs))).pub s₁ s₂

/-! ## The body's entry -/

/-- The state the function's first frame and the body's arguments leave:
`scratch` in `r12`, the table in `lr`, `core`'s address in `r3`. -/
def argsSt (n : String) (s : State) : State :=
  (((pushed [.r12, .lr] s).setReg .r12 (stackArg s 0)).setReg .lr (stackArg s 1)).setReg .r3 (s.syms n)

/-- The body's readable regions: `d`, `digest` of `D` bytes, the table, its
stack arguments and the curve's tables of constants. -/
def bodyRd (q D : Nat) (cs : List (String × List (BitVec 64))) (s : State) : List Region :=
  [⟨State.addr (s.gpr .r1), q⟩, ⟨State.addr (s.gpr .r2), D⟩, ⟨State.addr (stackArg s 1), 24⟩,
    ⟨State.addr (s.sp - BitVec.ofNat 32 16), 8⟩] ++ Abi.constRegions (fun n => State.addr (s.syms n)) cs

/-- The body's writable regions: `out` and `scratch`. -/
def bodyWr (q : Nat) (s : State) : List Region :=
  [⟨State.addr (s.gpr .r0), 2 * q⟩, ⟨State.addr (stackArg s 0), 8192⟩]

/-- The body's entry state. -/
def bodyIn (n : String) (q D : Nat) (cs : List (String × List (BitVec 64))) (s : State) : State :=
  (pushed [.r12, .lr] (argsSt n s)).callEntry.withRegions (bodyRd q D cs s) (bodyWr q s)

section Entry
variable {n : String} {q D : Nat} {cs : List (String × List (BitVec 64))} {s : State}

theorem argsSt_sp : (argsSt n s).sp = s.sp - BitVec.ofNat 32 8 := rfl
theorem argsSt_mem : (argsSt n s).mem = (pushed [.r12, .lr] s).mem := rfl
theorem argsSt_syms : (argsSt n s).syms = s.syms := rfl
theorem argsSt_rd : (argsSt n s).rd = s.rd := rfl
theorem argsSt_wr : (argsSt n s).wr = (pushed [.r12, .lr] s).wr := rfl

theorem bodyIn_sp : (bodyIn n q D cs s).sp = s.sp - BitVec.ofNat 32 16 := by
  simp only [bodyIn, State.withRegions_sp, State.callEntry_sp, pushed_sp, argsSt_sp, List.length_cons,
    List.length_nil, BitVec.sub_sub]
  rfl

theorem bodyIn_syms : (bodyIn n q D cs s).syms = s.syms := by
  simp only [bodyIn, State.withRegions_syms]; rfl

theorem bodyIn_rd : (bodyIn n q D cs s).rd = bodyRd q D cs s := rfl
theorem bodyIn_wr : (bodyIn n q D cs s).wr = bodyWr q s := rfl

theorem argsSt_gpr {r : Reg} (h0 : r ≠ .r12) (h1 : r ≠ .lr) (h2 : r ≠ .r3) : (argsSt n s).gpr r = s.gpr r := by
  simp only [argsSt, State.setReg, h0, h1, h2, ↓reduceIte, pushed_gpr]

theorem bodyIn_gpr {r : Reg} (h0 : r ≠ .r12) (h1 : r ≠ .lr) (h2 : r ≠ .r3) :
    (bodyIn n q D cs s).gpr r = s.gpr r := by
  simp only [bodyIn, State.withRegions_gpr]
  rw [State.callEntry_gpr _ (by revert h0 h1; cases r <;> decide), pushed_gpr, argsSt_gpr h0 h1 h2]

theorem bodyIn_r3 : (bodyIn n q D cs s).gpr .r3 = s.syms n := by
  simp only [bodyIn, State.withRegions_gpr]
  rw [State.callEntry_gpr _ (by decide), pushed_gpr]
  simp only [argsSt, State.setReg, ↓reduceIte]

/-- The function's frames change memory only in the 16 bytes below `sp`. -/
theorem bodyIn_frame (h : 16 ≤ s.sp.toNat) :
    Frame [⟨State.addr s.sp - BitVec.ofNat 64 16, 16⟩] s.mem (bodyIn n q D cs s).mem := by
  have h8 : 8 ≤ s.sp.toNat := by omega_using [h]
  have f₁ := pushed_frameA (rs := [.r12, .lr]) (s := s) (by simp only [List.length_cons, List.length_nil]; omega_using [h])
  have f₂ := pushed_frameA (rs := [.r12, .lr]) (s := argsSt n s) (by
    simp only [List.length_cons, List.length_nil, argsSt_sp, sub_toNat' h8]; omega_using [h])
  simp only [List.length_cons, List.length_nil] at f₁ f₂
  rw [argsSt_mem, argsSt_sp] at f₂
  have e : (bodyIn n q D cs s).mem = (pushed [.r12, .lr] (argsSt n s)).mem := rfl
  rw [e]
  refine (f₁.sub fun r hr => ?_).trans (f₂.sub fun r hr => ?_)
  · simp only [List.mem_singleton] at hr; subst hr
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    show Region.Sub ⟨State.addr (s.sp - BitVec.ofNat 32 8), 8⟩ _
    rw [addr_sub' (by omega_using [h])]
    exact Offset.sub_below _ (by decide) (by decide)
  · simp only [List.mem_singleton] at hr; subst hr
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    show Region.Sub ⟨State.addr (s.sp - 8#32 - BitVec.ofNat 32 8), 8⟩ _
    rw [BitVec.sub_sub, show (8#32 + BitVec.ofNat 32 8) = BitVec.ofNat 32 16 from rfl, addr_sub' (by omega_using [h])]
    exact Offset.sub_below _ (by decide) (by decide)

theorem bodyIn_arg0 (h : 16 ≤ s.sp.toNat) :
    stackArg (bodyIn n q D cs s) 0 = stackArg s 0 := by
  unfold bodyIn
  rw [Proof.Pbkdf2.Whole.Arm.p2_arg0 (by rw [argsSt_sp, sub_toNat' (by omega_using [h])]; omega_using [h])]
  simp only [argsSt, State.setReg, show Reg.r12 ≠ Reg.r3 by decide, show Reg.r12 ≠ Reg.lr by decide, ↓reduceIte]

theorem bodyIn_arg1 : stackArg (bodyIn n q D cs s) 1 = stackArg s 1 := by
  unfold bodyIn
  rw [Proof.Pbkdf2.Whole.Arm.p2_arg1]
  simp only [argsSt, State.setReg, show Reg.lr ≠ Reg.r3 by decide, ↓reduceIte]

/-- A word apart from the 16 bytes below `sp` is as on entry. -/
theorem bodyIn_readW (h : 16 ≤ s.sp.toNat) {a : Addr}
    (hd : Region.Disjoint ⟨a, 4⟩ ⟨State.addr s.sp - BitVec.ofNat 64 16, 16⟩) :
    (bodyIn n q D cs s).mem.readW a 32 = s.mem.readW a 32 :=
  (bodyIn_frame h).readW (r := ⟨a, 4⟩) (Region.contains_self _ _)
    (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hd) (by decide)

/-- Bytes of a region apart from a frame's regions. -/
theorem frame_bytesE {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {a : Addr} {k : Nat} (hk : k ≤ 2 ^ 64)
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, k⟩ r) : Spec.Ecdsa.bytesAt m' a k = Spec.Ecdsa.bytesAt m a k := by
  simp only [Spec.Ecdsa.bytesAt]
  exact List.map_congr_left fun i hi => hf.bytes (R := ⟨a, k⟩) hd hk (List.mem_range.mp hi)

/-- And so are the bytes of a region apart from them. -/
theorem bodyIn_bytes (h : 16 ≤ s.sp.toNat) {a : Addr} {k : Nat} (hk : k ≤ 2 ^ 64)
    (hd : Region.Disjoint ⟨a, k⟩ ⟨State.addr s.sp - BitVec.ofNat 64 16, 16⟩) :
    Spec.Ecdsa.bytesAt (bodyIn n q D cs s).mem a k = Spec.Ecdsa.bytesAt s.mem a k :=
  frame_bytesE (bodyIn_frame h) hk fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hd

end Entry

/-- The 16 bytes below `sp` are in the stack the contract reserves. -/
theorem below16_sub {sp : BitVec 32} {x : Nat} :
    Region.Sub ⟨State.addr sp - BitVec.ofNat 64 16, 16⟩ (stkR sp (560 + x)) :=
  Offset.sub_below _ (by omega_using []) (by omega_using [])

/-- A word of the table, apart from the 16 bytes below `sp`. -/
theorem tab_apart {sp p : BitVec 32} {o x : Nat} (ho : o + 4 ≤ 24) (hp : p.toNat + 24 ≤ 2 ^ 32)
    (hd : Region.Disjoint ⟨State.addr p, 24⟩ (stkR sp (560 + x))) :
    Region.Disjoint ⟨tA p o, 4⟩ ⟨State.addr sp - BitVec.ofNat 64 16, 16⟩ := by
  rw [tA, addr_add (by omega_using [ho, hp])]
  exact (hd.sub_right below16_sub).sub_left (Offset.sub_base _ ho)

/-- The body's precondition with the table of `w`, from the function's. -/
theorem preW_body {w : HVar} {s : State} (h : PreWW R T vs w s) :
    PreW R T vs w (bodyIn R.coreN T.ecdsa.curve.len w.F.H.D R.coreConsts s) := by
  obtain ⟨⟨hrd, hwr, od, og, oc, dc, gc, ko, kd, kg, kc, no, nd, ng, nc, nN, na, ao, ac, nt, to, tc, tk, tables, tf⟩,
    hix⟩ := h
  have hN : 560 + R.coreExtra ≤ s.sp.toNat := nN
  have h16 : 16 ≤ s.sp.toNat := by omega_using [hN]
  generalize hb : bodyIn R.coreN T.ecdsa.curve.len w.F.H.D R.coreConsts s = b
  have e0 : b.gpr .r0 = s.gpr .r0 := hb ▸ bodyIn_gpr (by decide) (by decide) (by decide)
  have e1 : b.gpr .r1 = s.gpr .r1 := hb ▸ bodyIn_gpr (by decide) (by decide) (by decide)
  have e2 : b.gpr .r2 = s.gpr .r2 := hb ▸ bodyIn_gpr (by decide) (by decide) (by decide)
  have e3 : b.gpr .r3 = s.syms R.coreN := hb ▸ bodyIn_r3
  have a0 : stackArg b 0 = stackArg s 0 := hb ▸ bodyIn_arg0 h16
  have a1 : stackArg b 1 = stackArg s 1 := hb ▸ bodyIn_arg1
  have esp : b.sp = s.sp - BitVec.ofNat 32 16 := hb ▸ bodyIn_sp
  have esy : b.syms = s.syms := hb ▸ bodyIn_syms
  have erd : b.rd = bodyRd T.ecdsa.curve.len w.F.H.D R.coreConsts s := hb ▸ bodyIn_rd
  have ewr : b.wr = bodyWr T.ecdsa.curve.len s := hb ▸ bodyIn_wr
  have rW : ∀ {a : Addr}, Region.Disjoint ⟨a, 4⟩ ⟨State.addr s.sp - BitVec.ofNat 64 16, 16⟩ →
      b.mem.readW a 32 = s.mem.readW a 32 := fun hd => hb ▸ bodyIn_readW h16 hd
  have hspA : State.addr (s.sp - BitVec.ofNat 32 16) = State.addr s.sp - BitVec.ofNat 64 16 := addr_sub' h16
  have hS : Region.Sub (stkR (s.sp - BitVec.ofNat 32 16) (544 + R.coreExtra)) (stkR s.sp (560 + R.coreExtra)) := by
    show Region.Sub ⟨State.addr (s.sp - BitVec.ofNat 32 16) - BitVec.ofNat 64 (544 + R.coreExtra), 544 + R.coreExtra⟩
      ⟨State.addr s.sp - BitVec.ofNat 64 (560 + R.coreExtra), 560 + R.coreExtra⟩
    rw [hspA, BitVec.sub_sub, ← BitVec.ofNat_add]
    exact Offset.sub_below _ (by omega_using []) (by omega_using [])
  have hA : Region.Sub ⟨State.addr (s.sp - BitVec.ofNat 32 16), 8⟩ (stkR s.sp (560 + R.coreExtra)) := by
    show Region.Sub _ ⟨State.addr s.sp - BitVec.ofNat 64 (560 + R.coreExtra), 560 + R.coreExtra⟩
    rw [hspA]; exact Offset.sub_below _ (by omega_using []) (by omega_using [])
  have tW : ∀ {o : Nat}, o + 4 ≤ 24 → b.mem.readW (tA (stackArg s 1) o) 32 = s.mem.readW (tA (stackArg s 1) o) 32 :=
    fun ho => rW (tab_apart ho nt (by exact tk))
  have spT : (s.sp - BitVec.ofNat 32 16).toNat = s.sp.toNat - 16 := sub_toNat' h16
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_⟩
  · rw [erd, e1, e2, a1, esp, esy]; rfl
  · rw [ewr, e0, a0]; rfl
  · rw [e0, e1]; exact od
  · rw [e0, e2]; exact og
  · rw [e0, a0]; exact oc
  · rw [e1, a0]; exact dc
  · rw [e2, a0]; exact gc
  · rw [esp, e0]; exact ko.sub_left hS
  · rw [esp, e1]; exact kd.sub_left hS
  · rw [esp, e2]; exact kg.sub_left hS
  · rw [esp, a0]; exact kc.sub_left hS
  · rw [e0]; exact no
  · rw [e1]; exact nd
  · rw [e2]; exact ng
  · rw [a0]; exact nc
  · rw [esp, spT]; exact (by omega_using [hN] : 544 + R.coreExtra ≤ s.sp.toNat - 16)
  · rw [esp, spT]; omega_using [na]
  · rw [esp, e0]; exact ko.sub_left hA
  · rw [esp, a0]; exact kc.sub_left hA
  · rw [a1]; exact nt
  · rw [a1, e0]; exact to
  · rw [a1, a0]; exact tc
  · rw [a1, esp]; exact (by exact tk : Region.Disjoint _ (stkR s.sp (560 + R.coreExtra))).sub_right hS
  · rw [esy, e0, a0, esp]
    intro c hc
    obtain ⟨th, tb, tw, tl⟩ := tables c hc
    refine ⟨fun i hi => ?_, tb, fun r hr => ?_, tl⟩
    · rw [← th i hi]
      exact (hb ▸ bodyIn_frame h16 : Frame _ s.mem b.mem).readW
        (r := ⟨State.addr (s.syms c.1), 8 * c.2.length⟩)
        (Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi, tb]))
        (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact (tw _ (.tail _ (.tail _ (.head _)))).sub_right below16_sub) (by decide)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact tw _ (.head _)
      · exact tw _ (.tail _ (.head _))
      · exact (tw _ (.tail _ (.tail _ (.head _)))).sub_right hS
  · obtain ⟨t₁, ⟨m₀, m₄, m₈⟩, tD', tB', -⟩ := tf
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [esy]; exact t₁
    · rw [esy, a1, tW (by decide)]; exact m₀
    · rw [esy, a1, tW (by decide)]; exact m₄
    · rw [esy, a1, tW (by decide)]; exact m₈
    · rw [a1, tW (by decide)]; exact tD'
    · rw [a1, tW (by decide)]; exact tB'
    · rw [esy, e3]
  · rw [a1, tW (by decide)]; exact hix

/-! ## The function -/

theorem signCodeT_eq (R : RfcCurve) (tries : Nat) (vs : List HVar) :
    signCodeT R tries vs = .frame (.push [.r12, .lr])
      (.seq (.block [.ldrSp .r12 8, .ldrSp .lr 12, .adrSym .r3 R.coreN])
        (.seq (.frame (.push [.r12, .lr]) (.call R.bodyN (innerCodeT R tries vs)) (.pop .r12 8))
          (.block [.ldrSp .lr 4])))
      (.pop .r12 8) := rfl

theorem exec_ldrSp {t : Reg} {off : Nat} (s : State) {a : Addr} (ho : off < 4096)
    (ha : State.addr (s.sp + BitVec.ofNat 32 off) = a) (hin : InRegions (s.rd ++ s.wr) a 4) :
    exec (.ldrSp t off) s = some (s.setReg t (s.mem.readW a 32)) := by
  subst ha; simp only [reduceExec, ho, ite_true, State.load32, hin, Option.map_some]

/-- The words of a region apart from a frame's regions. -/
theorem frame_readW {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {a : Addr}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, 4⟩ r) : m'.readW a 32 = m.readW a 32 :=
  hf.readW (r := ⟨a, 4⟩) (Region.contains_self _ _) hd (by decide)

theorem cover_body {x0 x1 x2 a b c : Region} {cs ws : List Region} :
    Covers (([x0, x1, x2, a] ++ cs) ++ ws) (([x0, x1, x2, b] ++ cs) ++ (a :: c :: ws)) := by
  refine Covers.of_mem fun r hr => ?_
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_append] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | hr | hr
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  · exact .inr (.inr (.inr (.inr (.inl hr))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr hr))))))

section Run
variable {s : State}

theorem argAddr (na : s.sp.toNat + 8 ≤ 2 ^ 32) {i : Nat} (hi : i < 2) :
    stackArgAddr s i = State.addr s.sp + BitVec.ofNat 64 (4 * i) :=
  addr_add (by omega_using [na, hi])

theorem pushArg (h8 : 8 ≤ s.sp.toNat) (na : s.sp.toNat + 8 ≤ 2 ^ 32) {i : Nat} (hi : i < 2) :
    (pushed [.r12, .lr] s).mem.readW (stackArgAddr s i) 32 = stackArg s i := by
  have f := pushed_frameA (rs := [.r12, .lr]) (s := s) (by simp only [List.length_cons, List.length_nil]; omega_using [h8])
  refine frame_readW f fun r hr => ?_
  simp only [List.mem_singleton] at hr; subst hr
  show Region.Disjoint _ ⟨State.addr (s.sp - BitVec.ofNat 32 8), 8⟩
  rw [argAddr na hi, addr_sub' h8]
  exact Offset.disjoint_below _ (by omega_using [hi])

theorem inArgs (hin : (⟨State.addr s.sp, 8⟩ : Region) ∈ s.rd) (na : s.sp.toNat + 8 ≤ 2 ^ 32) {i : Nat}
    (hi : i < 2) {wr : List Region} : InRegions (s.rd ++ wr) (stackArgAddr s i) 4 := by
  refine ⟨_, List.mem_append_left _ hin, ?_⟩
  rw [argAddr na hi]; exact Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])

theorem args_x0 (h8 : 8 ≤ s.sp.toNat) (na : s.sp.toNat + 8 ≤ 2 ^ 32)
    (hin : (⟨State.addr s.sp, 8⟩ : Region) ∈ s.rd) :
    exec (.ldrSp .r12 8) (pushed [.r12, .lr] s) = some ((pushed [.r12, .lr] s).setReg .r12 (stackArg s 0)) := by
  have e0 : State.addr ((pushed [.r12, .lr] s).sp + BitVec.ofNat 32 8) = stackArgAddr s 0 := by
    show State.addr (s.sp - BitVec.ofNat 32 8 + BitVec.ofNat 32 8) = State.addr (s.sp + BitVec.ofNat 32 0)
    rw [BitVec.sub_add_cancel]; exact congrArg State.addr (BitVec.add_zero _).symm
  rw [exec_ldrSp _ (by decide) e0 (inArgs hin na (by decide)), pushArg h8 na (by decide)]

theorem args_x1 (h8 : 8 ≤ s.sp.toNat) (na : s.sp.toNat + 8 ≤ 2 ^ 32)
    (hin : (⟨State.addr s.sp, 8⟩ : Region) ∈ s.rd) :
    exec (.ldrSp .lr 12) ((pushed [.r12, .lr] s).setReg .r12 (stackArg s 0)) =
      some (((pushed [.r12, .lr] s).setReg .r12 (stackArg s 0)).setReg .lr (stackArg s 1)) := by
  have e1 : State.addr (((pushed [.r12, .lr] s).setReg .r12 (stackArg s 0)).sp + BitVec.ofNat 32 12) =
      stackArgAddr s 1 := by
    show State.addr (s.sp - BitVec.ofNat 32 8 + BitVec.ofNat 32 12) = State.addr (s.sp + BitVec.ofNat 32 4)
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (fun x => State.addr (s.sp + x)) (by decide)
  rw [exec_ldrSp _ (by decide) e1 (inArgs hin na (by decide))]
  exact congrArg (fun v => some (State.setReg _ .lr v)) (pushArg h8 na (by decide))

/-- The body's arguments. -/
theorem args_wp (h8 : 8 ≤ s.sp.toNat) (na : s.sp.toNat + 8 ≤ 2 ^ 32)
    (hin : (⟨State.addr s.sp, 8⟩ : Region) ∈ s.rd) (n : String) {Q : State → Prop} (hq : Q (argsSt n s)) :
    WP isa (.block [.ldrSp .r12 8, .ldrSp .lr 12, .adrSym .r3 n]) (pushed [.r12, .lr] s) Q :=
  Steps.WP.cons (args_x0 h8 na hin) (Steps.WP.cons (args_x1 h8 na hin)
    (Steps.WP.cons (s' := argsSt n s) rfl (WP.block_nil hq)))

theorem pa_sp {n : String} : (pushed [.r12, .lr] (argsSt n s)).sp = s.sp - BitVec.ofNat 32 16 := by
  rw [pushed_sp, argsSt_sp, BitVec.sub_sub]; rfl

theorem pa_wr {n : String} : (pushed [.r12, .lr] (argsSt n s)).wr =
    ⟨State.addr (s.sp - BitVec.ofNat 32 16), 8⟩ :: ⟨State.addr (s.sp - BitVec.ofNat 32 8), 8⟩ :: s.wr := by
  rw [pushed_wr, argsSt_wr, pushed_wr, argsSt_sp, BitVec.sub_sub]; rfl

end Run

/-- The digest and the key, apart from the function's frames. -/
theorem tres_body {w : HVar} {s : State} {n : String} {q D : Nat} {cs : List (String × List (BitVec 64))}
    (h : PreWW R T vs w s) :
    T.result w.G w.ok.hH.SH.H (bodyIn n q D cs s).mem (State.addr (s.gpr .r1)) (State.addr (s.gpr .r2)) =
      T.result w.G w.ok.hH.SH.H s.mem (State.addr (s.gpr .r1)) (State.addr (s.gpr .r2)) := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, kd, kg, -, -, nd, ng, -, nN, -⟩, -⟩ := h
  have hN : 560 + R.coreExtra ≤ s.sp.toNat := nN
  have h16 : 16 ≤ s.sp.toNat := by omega_using [hN]
  rw [← tresult_eq, ← tresult_eq]
  simp only [Proof.Ecdsa.Rfc6979.Instance.result]
  rw [bodyIn_bytes h16 (by omega_using [nd]) ((by exact kd : Region.Disjoint (stkR s.sp (560 + R.coreExtra))
      _).symm.sub_right
      below16_sub),
    bodyIn_bytes h16 (by omega_using [ng]) ((by exact kg : Region.Disjoint (stkR s.sp (560 + R.coreExtra))
        _).symm.sub_right
      below16_sub)]

/-- The function's result, from the body's. -/
theorem post_wrap {w : HVar} {s s₂ F : State} (hp₀ : PreWW R T vs w s)
    (hpost : (tabK R T vs).post (bodyIn R.coreN T.ecdsa.curve.len w.F.H.D R.coreConsts s) s₂)
    (h0 : F.gpr .r0 = s₂.gpr .r0) (h1 : F.gpr .r1 = s₂.gpr .r1)
    (hb : Spec.Ecdsa.bytesAt F.mem (State.addr (s.gpr .r0)) (2 * T.ecdsa.curve.len) =
      Spec.Ecdsa.bytesAt s₂.mem (State.addr (s.gpr .r0)) (2 * T.ecdsa.curve.len)) :
    (tabKW R T vs).post s F := by
  intro w' hv' hw' hp'
  have hD : w'.F.H.D = w.F.H.D := by
    have e := hp'.1.1.symm.trans hp₀.1.1
    simp only [List.cons_append, List.cons.injEq, Region.mk.injEq] at e
    exact e.2.1.2
  have hq := hpost w' hv' hw' (hD ▸ preW_body hp')
  rw [bodyIn_gpr (r := .r1) (by decide) (by decide) (by decide), bodyIn_gpr (r := .r2) (by decide) (by decide)
    (by decide), bodyIn_gpr (r := .r0) (by decide) (by decide) (by decide), tres_body hp'] at hq
  rcases hres : (T.result w'.G w'.ok.hH.SH.H s.mem (State.addr (s.gpr .r1)) (State.addr (s.gpr .r2))).1 with
    _ | rs <;> simp only [hres] at hq ⊢ <;> exact ⟨by rw [h1, h0]; exact hq.1, by rw [hb]; exact hq.2⟩

/-- What the function's precondition says of the stack pointer. -/
theorem pre_sp {w : HVar} {s : State} (h : PreWW R T vs w s) :
    560 + R.coreExtra ≤ s.sp.toNat ∧ s.sp.toNat + 8 ≤ 2 ^ 32 ∧ (⟨State.addr s.sp, 8⟩ : Region) ∈ s.rd := by
  obtain ⟨⟨hrd, -, -, -, -, -, -, -, -, -, -, -, -, -, -, nN, na, -⟩, -⟩ := h
  exact ⟨nN, na, by rw [hrd]; exact List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _))))⟩

/-- The body's regions are within the function's. -/
theorem cov_body {w : HVar} {s : State} (h : PreWW R T vs w s) :
    Covers (bodyRd T.ecdsa.curve.len w.F.H.D R.coreConsts s ++ bodyWr T.ecdsa.curve.len s)
      ((pushed [.r12, .lr] (argsSt R.coreN s)).rd ++ (pushed [.r12, .lr] (argsSt R.coreN s)).wr) ∧
    Covers (bodyWr T.ecdsa.curve.len s) (pushed [.r12, .lr] (argsSt R.coreN s)).wr := by
  obtain ⟨⟨hrd, hwr, -⟩, -⟩ := h
  obtain ⟨x0, x1, x2, cs', eR, eS⟩ : ∃ x0 x1 x2 cs', bodyRd T.ecdsa.curve.len w.F.H.D R.coreConsts s =
      [x0, x1, x2, ⟨State.addr (s.sp - BitVec.ofNat 32 16), 8⟩] ++ cs' ∧
      s.rd = [x0, x1, x2, ⟨State.addr s.sp, 8⟩] ++ cs' := ⟨_, _, _, _, rfl, hrd⟩
  have eW : bodyWr T.ecdsa.curve.len s = s.wr := by rw [hwr]; rfl
  refine ⟨?_, ?_⟩
  · rw [eR, eW, pushed_rd, argsSt_rd, eS, pa_wr]; exact cover_body
  · rw [eW, pa_wr]; exact Covers.of_mem fun r hr => .tail _ (.tail _ hr)

theorem inner_exec (hC : CurveT R T) : ∀ t, (tabK R T vs).pre t → ∃ tr t',
    Exec isa (innerCodeT R T.tries vs) t tr t' ∧ abiPreserved t t' ∧ (tabK R T vs).post t t' := fun t ht => by
  obtain ⟨tr, t', he, hq⟩ := innerT_ok hC ht; exact ⟨tr, t', he, hq.1, hq.2⟩

/-- The function: its body, called with its arguments in the registers and
`core`'s address in `r3`, and the link register reloaded from the first
frame. -/
theorem signT_ok (hC : CurveT R T) (hst : armStack (innerCodeT R T.tries vs) ≤ 544 + R.coreExtra) {s : State}
    (h : (tabKW R T vs).pre s) :
    WP isa (signCodeT R T.tries vs) s fun s' => ((∀ r ∈ preserved, s'.gpr r = s.gpr r) ∧ s'.sp = s.sp) ∧
      (tabKW R T vs).post s s' := by
  obtain ⟨w, hv, hw, hp⟩ := h
  have hp₀ := hp
  obtain ⟨⟨hrd, hwr, -, -, -, -, -, ko, -, -, kc, no, -, -, -, nN, na, -⟩, -⟩ := hp
  have hN : 560 + R.coreExtra ≤ s.sp.toNat := nN
  have h8 : 8 ≤ s.sp.toNat := by omega_using [hN]
  have h16 : 16 ≤ s.sp.toNat := by omega_using [hN]
  have hin : (⟨State.addr s.sp, 8⟩ : Region) ∈ s.rd := by
    rw [hrd]; exact List.mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _))))
  have eW : bodyWr T.ecdsa.curve.len s = s.wr := by rw [hwr]; rfl
  -- The stack: the link register's word, the two frames, the body's.
  have kS : Region.Disjoint (stkR s.sp (560 + R.coreExtra)) ⟨State.addr (s.gpr .r0), 2 * T.ecdsa.curve.len⟩ := by exact ko
  have kC : Region.Disjoint (stkR s.sp (560 + R.coreExtra)) ⟨State.addr (stackArg s 0), 8192⟩ := by exact kc
  have eA : State.addr (s.sp - BitVec.ofNat 32 8 + 4) = State.addr s.sp - BitVec.ofNat 64 4 := by
    rw [show s.sp - BitVec.ofNat 32 8 + 4 = s.sp - BitVec.ofNat 32 4 by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; exact congrArg (s.sp + ·) (by decide),
      addr_sub' (by omega_using [h8])]
  have e16 : State.addr (s.sp - BitVec.ofNat 32 8 - BitVec.ofNat 32 8) = State.addr s.sp - BitVec.ofNat 64 16 := by
    rw [BitVec.sub_sub, show BitVec.ofNat 32 8 + BitVec.ofNat 32 8 = BitVec.ofNat 32 16 from rfl, addr_sub' h16]
  have dF : Region.Disjoint ⟨State.addr s.sp - BitVec.ofNat 64 4, 4⟩ ⟨State.addr s.sp - BitVec.ofNat 64 16, 8⟩ :=
    Proof.Pbkdf2.Whole.Arm.bdisj _ 16 (by decide) (by decide) (by omega_using []) (by omega_using []) (by omega_using [])
  have sL : Region.Sub ⟨State.addr s.sp - BitVec.ofNat 64 4, 4⟩ (stkR s.sp (560 + R.coreExtra)) :=
    Offset.sub_below _ (by omega_using []) (by omega_using [])
  have s8 : Region.Sub ⟨State.addr (s.sp - BitVec.ofNat 32 8), 8⟩ (stkR s.sp (560 + R.coreExtra)) := by
    rw [addr_sub' h8]; exact Offset.sub_below _ (by omega_using []) (by omega_using [])
  have s16 : Region.Sub ⟨State.addr (s.sp - BitVec.ofNat 32 8 - BitVec.ofNat 32 8), 8⟩ (stkR s.sp (560 +
      R.coreExtra)) := by
    rw [e16]; exact Offset.sub_below _ (by omega_using []) (by omega_using [])
  rw [signCodeT_eq]
  refine WP.frame (rs := [.r12, .lr]) (r := .r12) (by decide)
    (by simp only [List.length_cons, List.length_nil]; omega_using [h8]) (by decide) ?_
  refine WP.seq_iff.mpr (args_wp h8 na hin R.coreN ?_)
  refine WP.seq_iff.mpr ?_
  refine WP.frame (rs := [.r12, .lr]) (r := .r12) (by decide)
    (by simp only [List.length_cons, List.length_nil, argsSt_sp, sub_toNat' h8]; omega_using [hN]) (by decide) ?_
  refine WP.callF (rd := bodyRd T.ecdsa.curve.len w.F.H.D R.coreConsts s) (wr := bodyWr T.ecdsa.curve.len s)
    (inner_exec hC) ⟨w, hv, hw, preW_body hp₀⟩ (cov_body hp₀).1 (cov_body hp₀).2 ?_
    fun s₂ hrd₂ hwr₂ hsp₂ hf₂ hcs₂ hpost₂ => ?_
  · rw [pa_sp, sub_toNat' h16]; omega_using [hst, hN]
  intro m u hfm
  -- `lr`, which the first frame saved, is as it was.
  have vlr : m.readW (State.addr (s.sp - BitVec.ofNat 32 8 + 4)) 32 = s.gpr .lr := by
    have hk : armStack (innerCodeT R T.tries vs) + 16 ≤ 560 + R.coreExtra := by omega_using [hst]
    rw [frame_readW hfm fun r hr => ?_, frame_readW hf₂ fun r hr => ?_,
      frame_readW (pushed_frameA (rs := [.r12, .lr]) (s := argsSt R.coreN s) (by
        simp only [List.length_cons, List.length_nil, argsSt_sp, sub_toNat' h8]; omega_using [hN])) fun r hr => ?_,
      argsSt_mem, Proof.Pbkdf2.Whole.Arm.p2_mem, Mem.readW_writeW_self32]
    · simp only [List.mem_singleton] at hr; subst hr
      show Region.Disjoint _ ⟨State.addr (s.sp - BitVec.ofNat 32 8 - BitVec.ofNat 32 8), 8⟩
      rw [eA, e16]; exact dF
    · rw [eA]
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · rw [eW, hwr] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact kS.sub_left sL
        · exact kC.sub_left sL
      · show Region.Disjoint _ ⟨State.addr ((pushed [.r12, .lr] (argsSt R.coreN s)).sp -
          BitVec.ofNat 32 (armStack (innerCodeT R T.tries vs))), armStack (innerCodeT R T.tries vs)⟩
        rw [pa_sp, BitVec.sub_sub, ← BitVec.ofNat_add, addr_sub' (by omega_using [hk, hN])]
        have hx := R.coreExtra_le
        exact Proof.Pbkdf2.Whole.Arm.bdisj _ (560 + R.coreExtra) (by omega_using []) (by omega_using [hk])
          (by omega_using [hk]) (by omega_using [hx]) (by omega_using [hk, hx])
    · simp only [List.mem_singleton] at hr; subst hr
      show Region.Disjoint _ ⟨State.addr (s.sp - BitVec.ofNat 32 8 - BitVec.ofNat 32 8), 8⟩
      rw [eA, e16]; exact dF
  have sp₃ : s₂.sp + BitVec.ofNat 32 (4 * [Reg.r12, Reg.lr].length) = s.sp - BitVec.ofNat 32 8 := by
    rw [hsp₂, pa_sp, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (s.sp + ·) (by decide)
  have ha : State.addr (s₂.sp + BitVec.ofNat 32 (4 * [Reg.r12, Reg.lr].length) + BitVec.ofNat 32 4) =
      State.addr (s.sp - BitVec.ofNat 32 8 + 4) := by rw [sp₃]; rfl
  have hinL : InRegions (s₂.rd ++ s₂.wr.tail) (State.addr (s.sp - BitVec.ofNat 32 8 + 4)) 4 := by
    rw [hwr₂, pa_wr, List.tail_cons]
    refine ⟨_, List.mem_append_right _ (.head _), ?_⟩
    rw [Proof.Pbkdf2.Whole.Arm.a84 h8, addr_sub' h8]
    exact Offset.contains_base _ (by decide) (by decide)
  refine Steps.WP.cons (exec_ldrSp _ (t := .lr) (by decide) ha hinL) (WP.block_nil ?_)
  intro m' u' hfm'
  have nr12 : ∀ r ∈ preserved, r ≠ .r12 := fun r hr e => by subst e; exact absurd hr (by decide)
  have nr3 : ∀ r ∈ preserved, r ≠ .r3 := fun r hr e => by subst e; exact absurd hr (by decide)
  refine ⟨⟨fun r hr => ?_, ?_⟩, ?_⟩
  · dsimp only
    rw [popped_gpr (nr12 r hr)]
    by_cases hl : r = .lr
    · subst hl; rw [RegUpd.gpr_setReg_self]; exact vlr
    · rw [RegUpd.gpr_setReg_of_ne _ _ hl]
      show (popped .r12 (4 * [Reg.r12, Reg.lr].length) s₂).gpr r = _
      rw [popped_gpr (nr12 r hr), hcs₂ r hr hl, pushed_gpr, argsSt_gpr (nr12 r hr) hl (nr3 r hr)]
  · show s₂.sp + BitVec.ofNat 32 (4 * [Reg.r12, Reg.lr].length) + BitVec.ofNat 32 (4 * [Reg.r12, Reg.lr].length) = s.sp
    rw [sp₃]; exact BitVec.sub_add_cancel _ _
  · refine post_wrap hp₀ hpost₂ ?_ ?_ ?_
    · dsimp only
      rw [popped_gpr (by decide), RegUpd.gpr_setReg_of_ne _ _ (by decide)]
      show (popped .r12 (4 * [Reg.r12, Reg.lr].length) s₂).gpr .r0 = _
      rw [popped_gpr (by decide)]; rfl
    · dsimp only
      rw [popped_gpr (by decide), RegUpd.gpr_setReg_of_ne _ _ (by decide)]
      show (popped .r12 (4 * [Reg.r12, Reg.lr].length) s₂).gpr .r1 = _
      rw [popped_gpr (by decide)]; rfl
    · show Spec.Ecdsa.bytesAt m' _ _ = Spec.Ecdsa.bytesAt s₂.mem _ _
      have no' : (s.gpr .r0).toNat + 2 * T.ecdsa.curve.len ≤ 2 ^ 32 := no
      have hk : 2 * T.ecdsa.curve.len ≤ 2 ^ 64 := by omega_using [no']
      rw [frame_bytesE hfm' hk fun r hr => ?_]
      · exact frame_bytesE hfm hk fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact kS.symm.sub_right s16
      · simp only [List.mem_singleton] at hr; subst hr
        exact kS.symm.sub_right s8

/-! ## Constant time -/

/-- Two entries the function's public data relates, with the table of `w`. -/
def PubW (R : RfcCurve) (T : Spec.Ecdsa.Rfc6979.TableInstance) (vs : List HVar) (w : HVar) (s₁ s₂ : State) :
    Prop :=
  w ∈ vs ∧ WOk w ∧ PreWW R T vs w s₁ ∧ PreWW R T vs w s₂ ∧
    (rfcArm (instOf T w) (stackW R.coreExtra) R.coreConsts (tabFactsW w.F (fnsOf vs) R.coreN)
      (R.coreN :: (R.coreFns ++ names vs))).pub s₁ s₂

/-- The states `f` makes of two such entries. -/
def RelW (R : RfcCurve) (T : Spec.Ecdsa.Rfc6979.TableInstance) (vs : List HVar) (f : State → State)
    (a b : State) : Prop :=
  ∃ w σ₁ σ₂, PubW R T vs w σ₁ σ₂ ∧ a = f σ₁ ∧ b = f σ₂

theorem nil_ct {Q : State → State → Prop} : RelCT isa Q (.block []) Q := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  cases e₁ with
  | block e₁ =>
    cases e₂ with
    | block e₂ =>
      simp only [execBlock, Option.some.injEq, Prod.mk.injEq] at e₁ e₂
      obtain ⟨rfl, rfl⟩ := e₁
      obtain ⟨rfl, rfl⟩ := e₂
      exact ⟨rfl, hp⟩

/-- The body's arguments leak only addresses on the stack. -/
theorem args_ct : RelCT isa (RelW R T vs (pushed [.r12, .lr]))
    (.block [.ldrSp .r12 8, .ldrSp .lr 12, .adrSym .r3 R.coreN]) (RelW R T vs (argsSt R.coreN)) := by
  refine block_cons_ct (R := RelW R T vs fun σ => (pushed [.r12, .lr] σ).setReg .r12 (stackArg σ 0)) ?_ ?_
  · rintro a b a' b' ⟨w, σ₁, σ₂, hp, rfl, rfl⟩ ea eb
    obtain ⟨h₁, n₁, i₁⟩ := pre_sp hp.2.2.1
    obtain ⟨h₂, n₂, i₂⟩ := pre_sp hp.2.2.2.1
    have e₁ := Option.some.inj ((args_x0 (by omega_using [h₁]) n₁ i₁).symm.trans ea)
    have e₂ := Option.some.inj ((args_x0 (by omega_using [h₂]) n₂ i₂).symm.trans eb)
    exact ⟨by simp only [addrs, pushed_sp, hp.2.2.2.2.1], w, σ₁, σ₂, hp, e₁.symm, e₂.symm⟩
  refine block_cons_ct (R := RelW R T vs fun σ =>
    ((pushed [.r12, .lr] σ).setReg .r12 (stackArg σ 0)).setReg .lr (stackArg σ 1)) ?_ ?_
  · rintro a b a' b' ⟨w, σ₁, σ₂, hp, rfl, rfl⟩ ea eb
    obtain ⟨h₁, n₁, i₁⟩ := pre_sp hp.2.2.1
    obtain ⟨h₂, n₂, i₂⟩ := pre_sp hp.2.2.2.1
    have e₁ := Option.some.inj ((args_x1 (by omega_using [h₁]) n₁ i₁).symm.trans ea)
    have e₂ := Option.some.inj ((args_x1 (by omega_using [h₂]) n₂ i₂).symm.trans eb)
    exact ⟨by simp only [addrs, RegUpd.sp_setReg, pushed_sp, hp.2.2.2.2.1], w, σ₁, σ₂, hp, e₁.symm, e₂.symm⟩
  refine block_cons_ct (R := RelW R T vs (argsSt R.coreN)) ?_ nil_ct
  rintro a b a' b' ⟨w, σ₁, σ₂, hp, rfl, rfl⟩ ea eb
  exact ⟨rfl, w, σ₁, σ₂, hp, (Option.some.inj (ea : some (argsSt R.coreN σ₁) = some a')).symm,
    (Option.some.inj (eb : some (argsSt R.coreN σ₂) = some b')).symm⟩

section Pub
variable {w : HVar} {σ₁ σ₂ : State}

theorem bodyRd_eq (h : PubW R T vs w σ₁ σ₂) {q D : Nat} :
    bodyRd q D R.coreConsts σ₁ = bodyRd q D R.coreConsts σ₂ := by
  obtain ⟨hsp, -, h1, h2, -, ha1, -, hcs, -⟩ := h.2.2.2.2
  have ec : Abi.constRegions (fun n => State.addr (σ₁.syms n)) R.coreConsts =
      Abi.constRegions (fun n => State.addr (σ₂.syms n)) R.coreConsts :=
    List.map_congr_left fun c hc => congrArg (fun x => (⟨State.addr x, 8 * c.2.length⟩ : Region)) (hcs c hc)
  simp only [bodyRd, h1, h2, ha1, hsp, ec]

theorem bodyWr_eq (h : PubW R T vs w σ₁ σ₂) {q : Nat} : bodyWr q σ₁ = bodyWr q σ₂ := by
  obtain ⟨-, h0, -, -, ha0, -⟩ := h.2.2.2.2
  simp only [bodyWr, h0, ha0]

/-- The body's public data, from the function's. -/
theorem pub_body (h : PubW R T vs w σ₁ σ₂) :
    (tabK R T vs).pub (bodyIn R.coreN T.ecdsa.curve.len w.F.H.D R.coreConsts σ₁)
      (bodyIn R.coreN T.ecdsa.curve.len w.F.H.D R.coreConsts σ₂) := by
  obtain ⟨hv, hw, p₁, p₂, hsp, h0, h1, h2, ha0, ha1, hres, hcs, hns⟩ := h
  have h₁ : 16 ≤ σ₁.sp.toNat := by have := (pre_sp p₁).1; omega_using [this]
  have h₂ : 16 ≤ σ₂.sp.toNat := by have := (pre_sp p₂).1; omega_using [this]
  refine ⟨w, hv, hw, preW_body p₁, preW_body p₂, by rw [bodyIn_sp, bodyIn_sp, hsp], ?_, ?_, ?_,
    by rw [bodyIn_arg0 h₁, bodyIn_arg0 h₂, ha0], by rw [bodyIn_arg1, bodyIn_arg1, ha1], ?_,
    fun c hc => by rw [bodyIn_syms, bodyIn_syms]; exact hcs c hc,
    fun n hn => by rw [bodyIn_syms, bodyIn_syms]; exact hns n hn⟩
  · rw [bodyIn_gpr (by decide) (by decide) (by decide), bodyIn_gpr (by decide) (by decide) (by decide), h0]
  · rw [bodyIn_gpr (by decide) (by decide) (by decide), bodyIn_gpr (by decide) (by decide) (by decide), h1]
  · rw [bodyIn_gpr (by decide) (by decide) (by decide), bodyIn_gpr (by decide) (by decide) (by decide), h2]
  · simp only [bodyIn_gpr (r := .r1) (by decide) (by decide) (by decide),
      bodyIn_gpr (r := .r2) (by decide) (by decide) (by decide)]
    simp only [result, tresult_eq] at hres ⊢
    rw [tres_body p₁, tres_body p₂]; exact hres

end Pub

/-- The call of the body leaks the same in two runs, and keeps the stack pointers equal. -/
theorem frame_ct (hC : CurveT R T) : RelCT isa (RelW R T vs (argsSt R.coreN))
    (.frame (.push [.r12, .lr]) (.call R.bodyN (innerCodeT R T.tries vs)) (.pop .r12 8))
    (fun a b => a.sp = b.sp) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨w, σ₁, σ₂, hpw, rfl, rfl⟩ := hp
  have hsp : σ₁.sp = σ₂.sp := hpw.2.2.2.2.1
  have e₂' : (pushed [.r12, .lr] (argsSt R.coreN σ₂)).callEntry.withRegions
      (bodyRd T.ecdsa.curve.len w.F.H.D R.coreConsts σ₁) (bodyWr T.ecdsa.curve.len σ₁) =
      bodyIn R.coreN T.ecdsa.curve.len w.F.H.D R.coreConsts σ₂ := by
    rw [bodyRd_eq hpw, bodyWr_eq hpw]; rfl
  refine ⟨(Proof.Pbkdf2.Whole.Arm.frame2_rel (by decide) (inner_exec hC) (innerT_ct hC)
    (bodyRd T.ecdsa.curve.len w.F.H.D R.coreConsts σ₁) (bodyWr T.ecdsa.curve.len σ₁)
    (P := fun a b => a = argsSt R.coreN σ₁ ∧ b = argsSt R.coreN σ₂) ?_ _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1, ?_⟩
  · rintro a b ⟨rfl, rfl⟩
    refine ⟨by rw [argsSt_sp, argsSt_sp, hsp], ⟨w, hpw.1, hpw.2.1, preW_body hpw.2.2.1⟩, ?_, ?_,
      (cov_body hpw.2.2.1).1, (cov_body hpw.2.2.1).2, ?_, ?_⟩
    · rw [e₂']; exact ⟨w, hpw.1, hpw.2.1, preW_body hpw.2.2.2.1⟩
    · rw [e₂']; exact pub_body hpw
    · rw [bodyRd_eq hpw, bodyWr_eq hpw]; exact (cov_body hpw.2.2.2.1).1
    · rw [bodyWr_eq hpw]; exact (cov_body hpw.2.2.2.1).2
  · show s₁'.sp = s₂'.sp
    rw [(Exec.rdwr e₁).2.2, (Exec.rdwr e₂).2.2, argsSt_sp, argsSt_sp, hsp]

theorem ldr_ct : RelCT isa (fun a b => a.sp = b.sp) (.block [.ldrSp .lr 4]) fun _ _ => True :=
  block_cons_ct (R := fun _ _ => True) (fun a b _ _ hsp _ _ => ⟨by simp only [addrs, hsp], trivial⟩) nil_ct

/-- The function leaks what its body leaks, and addresses on the stack. -/
theorem signT_ct (hC : CurveT R T) :
    ConstantTime isa (tabKW R T vs).pre (tabKW R T vs).pub (signCodeT R T.tries vs) := by
  rw [signCodeT_eq]
  refine RelCT.constantTime (Q := fun _ _ => True)
    (RelCT.frame (fun s₁ s₂ ⟨_, _, _, _, _, _, _, hpub⟩ => hpub.1) ?_)
  refine RelCT.seq (RelCT.mono args_ct ?_ fun _ _ h => h) (RelCT.seq (frame_ct hC) ldr_ct)
  rintro a b ⟨s₁, s₂, ⟨-, -, w, hv, hw, p₁, p₂, hpub⟩, pa, pb⟩
  exact ⟨w, s₁, s₂, ⟨hv, hw, p₁, p₂, hpub⟩, Pbkdf2.Stream.Arm.push_eq (by decide) pa,
    Pbkdf2.Stream.Arm.push_eq (by decide) pb⟩

end VG.Proof.Ecdsa.Rfc6979.Arm
