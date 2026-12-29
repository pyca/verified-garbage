module

public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyPkXmssCTBase
public import VerifiedGarbage.Proof.SlhDsa.X86_64.VerifyPkChains4
public import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.KernelRfl

/-!
# SLH-DSA (SHAKE) on x86-64: `xmssPk` is constant time

Two runs of `xmssPk` from states of its precondition that agree on its
public data leak the same trace (`xmssPk_ct`). Its parts between calls
pass the taint analysis (`VerifyPkXmssCTBase.lean`) from registers and
variables that each run holds, by its correctness, at the same values: the
chain, step and height of the loop both runs are in, which their invariants
index (`Levels.relLoop`), and the digits of the message, which both runs have.
Each call of `thash4` has the same arguments in both runs (`t4ctG`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.XmssCT

open VG VG.X86_64
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86_64 (Layout)
open VG.Proof.SlhDsa.X86_64.Levels (sx_ofNat add_add toNat_at relSeq relLoop wpLoop in_scr in_scr')

/-! ## The WOTS⁺ public key and the path -/

/-- The invariant of the path's heights, at the measure `m = h′ - z`. -/
def PInv (p : Params) (S sig sp : Addr) (idx : Nat) (dg : Nat → Byte) (m : Nat) (t : State) : Prop :=
  ∃ z, m = p.hp - z ∧ z < p.hp ∧ XS p S sig sp idx dg t ∧
    t.mem.readW (at' S (Layout.oVar 1 3)) 64 = BitVec.ofNat 64 z

/-- Whether the heights go on after the one at the measure `m`. -/
def pCont (p : Params) (m : Nat) : Bool := !decide (p.hp - m + 1 = p.hp)

section
variable {p : Params} {f : Impl.SlhDsa.X86_64.Verify.VFns} {S sig sp : Addr} {idx : Nat} {dg : Nat → Byte}
  (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) (hl : p.len = 2 * p.n + 3) (hfam : FamOk p) {stack : Nat}
  (hS : S.toNat + 2 ^ 16 ≤ 2 ^ 64) (hstk : (below sp stack).Disjoint ⟨S, 2 ^ 16⟩)
  (hsfit : sig.toNat + p.xmssSigLen ≤ 2 ^ 64) (hss : Region.Disjoint ⟨sig, p.xmssSigLen⟩ ⟨S, 2 ^ 16⟩)
  (hsb : Region.Disjoint ⟨sig, p.xmssSigLen⟩ (below sp stack))
  (hidx : idx < 2 ^ 32) (hhp : p.hp ≤ 32)

include hn hl hfam hS hstk hidx in
/-- `wotsPk`, in one run. -/
theorem xs_wpk {K : Nat} (T : ThashImpl p.family p.n K) (hK : 0 < K) (ht : f.t1 = T.code) (hst : T.stack + 16 ≤ stack) (hs63 : stack < 2 ^ 63)
    {t : State} (h : XS p S sig sp idx dg t) :
    WP isa (Impl.SlhDsa.X86_64.Verify.wotsPk p f) t (XS p S sig sp idx dg) := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hlen : p.len ≤ 128 := by omega_using [hn, hl]
  have hlB : p.n + 32 + p.len * p.n ≤ Layout.strideB := by
    rw [hl, show Layout.strideB = 2208 from rfl]; rcases hn with h | h | h <;> rw [h] <;> decide
  obtain ⟨pk, a, henv⟩ := h.env
  refine wotsPk_ok T hK ht hn hfam hlB hst hs63 hidx h.bx h.r12 h.hw hS (by rw [h.sp]; exact hstk) henv
    fun s' g' r' w' _ F' => ?_
  rw [h.sp] at F'
  exact h.of_frame hn32 hlen hstk (fun r h => g' r (cs_sub r h)) r' w' (F'.sub (xFrame_sub p S sp stack)) F'
    (xFrame_disj hn32 hstk (by rw [oDigits_eq]; omega) (by rw [oDigits_eq]; omega))

include hn hl hS hstk hidx in
/-- Two runs of `wotsPk`. -/
theorem w_ct {K : Nat} (T : ThashImpl p.family p.n K) (hK : 0 < K) (ht : f.t1 = T.code) (hst : T.stack + 16 ≤ stack) (hs63 : stack < 2 ^ 63)
    (hlk : (famOf p).LenOk p.n (p.n + 32 + p.len * p.n)) :
    RelCT isa (fun a b => XS p S sig sp idx dg a ∧ XS p S sig sp idx dg b)
      (Impl.SlhDsa.X86_64.Verify.wotsPk p f) fun _ _ => True := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hlen : p.len ≤ 128 := by omega_using [hn, hl]
  have hlB : p.n + 32 + p.len * p.n ≤ Layout.strideB := by
    rw [hl, show Layout.strideB = 2208 from rfl]; rcases hn with h | h | h <;> rw [h] <;> decide
  have hm8 : (p.n + 32 + p.len * p.n) % 8 = 0 := by rw [hl]; rcases hn with h | h | h <;> rw [h]
  have eB : Layout.laneB 0 = 3808 := rfl
  have hrbx : ∀ a b, XS p S sig sp idx dg a ∧ XS p S sig sp idx dg b → ∀ r ∈ [Reg.rbx], a.gpr r = b.gpr r :=
    fun a b ⟨ha, hb⟩ r hr => by rw [List.mem_singleton] at hr; subst hr; rw [ha.bx, hb.bx]
  have hwf : ∀ a, XS p S sig sp idx dg a → WP isa (.block
      (Impl.SlhDsa.X86_64.setField .rbx (Layout.laneB 0 + (Impl.SlhDsa.X86_64.Shake.layout p).adrsOff + 16) 1 ++
        Impl.SlhDsa.X86_64.setFieldR .rbx (Layout.laneB 0 + (Impl.SlhDsa.X86_64.Shake.layout p).adrsOff + 20) .r12 ++
        Impl.SlhDsa.X86_64.setField .rbx (Layout.laneB 0 + (Impl.SlhDsa.X86_64.Shake.layout p).adrsOff + 24) 0 ++
        Impl.SlhDsa.X86_64.setField .rbx (Layout.laneB 0 + (Impl.SlhDsa.X86_64.Shake.layout p).adrsOff + 28) 0))
      a (XS p S sig sp idx dg) := fun a ha =>
    wfields_ok' hn hidx ha.bx ha.r12 ha.hw fun s' g' r' w' _ F' =>
      ha.of_frame hn32 hlen hstk (fun r hr => g' r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)) r' w'
        (F'.sub fun r hr => by
          rw [List.mem_singleton] at hr; subst hr
          exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by decide), List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩))),
            Offset.sub S (e := Layout.laneB 0 + p.n + 16) (k := Layout.strideB - p.n - 16) (by omega)
              (by simp only [Layout.strideB]; omega)⟩) F' fun r hr => by
          rw [List.mem_singleton] at hr; subst hr
          rw [oDigits_eq, eB]; exact Offset.disjoint S (by omega) (by omega) (by omega)
  unfold Impl.SlhDsa.X86_64.Verify.wotsPk
  refine relSeq (ct_wf hn hl hrbx) hwf hwf ?_
  rw [ht]
  have hcall : ∀ a, XS p S sig sp idx dg a → WP isa (Impl.SlhDsa.X86_64.thashCall ⟨p.n, p.len⟩ f.t1name T.code
      Layout.oB Layout.strideB (p.n + 32 + p.len * p.n)) a (XS p S sig sp idx dg) := fun a ha =>
    WP.mono (xs_call hn hl hS hstk T f.t1name hst hs63 (Or.inr ⟨rfl, rfl⟩) (by omega) hm8 hlB hlk ha)
      fun _ h => h.1
  refine relSeq (t4ctG T hn f.t1name hst hs63 (Or.inr ⟨rfl, rfl⟩) (by omega) hm8 hlB hlk hS hstk
      (fun a ha => ⟨ha.bx, ha.hw, ha.sp, ha.rc⟩) (ct_args hn hl (Or.inr ⟨rfl, rfl⟩) _ hrbx)) hcall hcall ?_
  exact ct_wcp hn hl hrbx

include hn hl hstk in
/-- Variable 3 ← 0, in one run. -/
theorem xs_b4 (hh : 0 < p.hp) {t : State} (h : XS p S sig sp idx dg t) :
    WP isa (.block [.mov32 .rax (.imm 0), .store (Impl.SlhDsa.X86_64.Verify.xv 3) .rax]) t
      (PInv p S sig sp idx dg (p.hp - 0)) := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hlen : p.len ≤ 128 := by omega_using [hn, hl]
  refine Proof.Sha3.X86_64.wp_mov32i fun s₅ u₅ => Proof.Sha3.X86_64.wp_store (a := at' S (Layout.oVar 1 3))
    (by rw [Impl.SlhDsa.X86_64.Verify.xv, Proof.Sha3.X86_64.ea_at, u₅.other _ (by decide), h.bx])
    (by rw [u₅.wr, oVar13]; exact in_scr h.hw (by omega)) fun s₆ g₆ m₆ r₆ w₆ => WP.block_nil ?_
  have hm₆ : s₆.mem = t.mem.writeW (at' S (Layout.oVar 1 3)) (BitVec.ofNat 64 0) := by
    rw [m₆, u₅.gpr, u₅.mem]; rfl
  have F : Frame [⟨at' S (Layout.oVar 1 3), 8⟩] t.mem s₆.mem := by rw [hm₆]; exact frame_writeW (w := 64) _ _ _
  have hg : ∀ r ∈ [Reg.rbx, .r12, .r13, .r14, .rsp], s₆.gpr r = t.gpr r := by
    intro r hr
    rw [g₆]; apply u₅.other
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨0, rfl, hh, h.of_frame hn32 hlen hstk hg (by rw [r₆, u₅.rd]) (by rw [w₆, u₅.wr])
    (F.sub fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      exact sub_changes hn32 S _ (Or.inr (Or.inr (Or.inr ⟨by rw [oVar13]; omega, by rw [oVar13]; omega⟩)))) F
    (fun r hr => by
      rw [List.mem_singleton] at hr; subst hr
      rw [oDigits_eq, oVar13]; exact Offset.disjoint S (by omega) (by omega) (by omega)), ?_⟩
  rw [hm₆]; exact Mem.readW_writeW_self64 _ _ _

end

/-- What a call of `thash4` needs of a run. -/
def PP (p : Params) (S sp : Addr) (u : State) : Prop :=
  u.gpr .rbx = S ∧ (⟨S, 2 ^ 16⟩ : Region) ∈ u.wr ∧ u.gpr .rsp = sp ∧ ∃ pk, (famOf p).Tab pk u.mem S

section
variable {p : Params} {f : Impl.SlhDsa.X86_64.Verify.VFns} {S sig sp : Addr} {idx : Nat} {dg : Nat → Byte}
  (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) (hl : p.len = 2 * p.n + 3) (hfam : FamOk p) {stack : Nat}
  (hS : S.toNat + 2 ^ 16 ≤ 2 ^ 64) (hstk : (below sp stack).Disjoint ⟨S, 2 ^ 16⟩)
  (hsfit : sig.toNat + p.xmssSigLen ≤ 2 ^ 64) (hss : Region.Disjoint ⟨sig, p.xmssSigLen⟩ ⟨S, 2 ^ 16⟩)
  (hsb : Region.Disjoint ⟨sig, p.xmssSigLen⟩ (below sp stack))
  (hidx : idx < 2 ^ 32) (hhp : p.hp ≤ 32)

include hn hl hstk hsfit hss hidx hhp in
/-- A height of the path up to its call, in one run. -/
theorem pp_ok {z : Nat} (hz : z < p.hp) {t : State} (h : XS p S sig sp idx dg t)
    (hv3 : t.mem.readW (at' S (Layout.oVar 1 3)) 64 = BitVec.ofNat 64 z) :
    WP isa (.seq (.seq (.block (([.mov .rcx (.mem (Impl.SlhDsa.X86_64.Verify.xv 3)), .mov .rax (.reg .r12),
        .shiftCl .shr .rax, .mov .rsi (.reg .rcx)] : List Instr) ++ Impl.SlhDsa.X86_64.Wots.mulN p.n .rsi .rdx ++
        ([.alu .add .rsi (.reg .r13), .alu .add .rsi (.imm (BitVec.ofNat 32 (p.len * p.n))), .alu .and .rax (.imm 1)] : List Instr)))
      (.ite .e
        (.block (Impl.SlhDsa.X86_64.copyWords .rbx (Layout.laneA 0 + (Impl.SlhDsa.X86_64.Shake.layout p).msgOff + p.n)
          .rsi 0 (p.n / 8)))
        (.block (Impl.SlhDsa.X86_64.copyWords .rbx (Layout.laneA 0 + (Impl.SlhDsa.X86_64.Shake.layout p).msgOff + p.n) .rbx
            (Layout.laneA 0 + (Impl.SlhDsa.X86_64.Shake.layout p).msgOff) (p.n / 8) ++
          Impl.SlhDsa.X86_64.copyWords .rbx (Layout.laneA 0 + (Impl.SlhDsa.X86_64.Shake.layout p).msgOff) .rsi 0 (p.n / 8)))))
      (.block (Impl.SlhDsa.X86_64.setField .rbx (Layout.laneA 0 + (Impl.SlhDsa.X86_64.Shake.layout p).adrsOff + 16) 2 ++
        Impl.SlhDsa.X86_64.setField .rbx (Layout.laneA 0 + (Impl.SlhDsa.X86_64.Shake.layout p).adrsOff + 20) 0 ++
        ([.mov .r10 (.mem (Impl.SlhDsa.X86_64.Verify.xv 3)), .alu .add .r10 (.imm 1)] : List Instr) ++
        Impl.SlhDsa.X86_64.setFieldR .rbx (Layout.laneA 0 + (Impl.SlhDsa.X86_64.Shake.layout p).adrsOff + 24) .r10 ++
        ([.mov .rcx (.reg .r10), .mov .r11 (.reg .r12), .shiftCl .shr .r11] : List Instr) ++
        Impl.SlhDsa.X86_64.setFieldR .rbx (Layout.laneA 0 + (Impl.SlhDsa.X86_64.Shake.layout p).adrsOff + 28) .r11)))
      t (PP p S sp) := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hlen31 : p.len * p.n < 2 ^ 31 := by rw [hl]; rcases hn with h | h | h <;> rw [h] <;> decide
  have hxs : p.xmssSigLen = (p.len + p.hp) * p.n := rfl
  have hzn : p.len * p.n + z * p.n + p.n ≤ p.xmssSigLen := by
    rw [hxs, Nat.add_mul, Nat.add_assoc, ← Nat.succ_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hz) _
  have ha0 : Layout.laneA 0 = 3296 := rfl
  obtain ⟨pk, a, henv⟩ := h.env
  refine WP.seq (order_ok hn hlen31 hidx (by omega) h.bx h.r12 h.r13 hv3 h.hw
    (fun j hj => ⟨_, List.mem_append_left _ h.hsr, by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact Offset.contains_base sig (by omega_using [hzn, hj, hn]) (by omega_using [hzn, hsfit, hj, hn])⟩)
    (hss.sub_left (Offset.sub_base sig hzn)) fun s₂ g₂ r₂ w₂ _ fr₂ => ?_)
  have hb₂ : s₂.gpr .rbx = S := by rw [g₂ _ (by decide) (by decide) (by decide) (by decide), h.bx]
  have h12₂ : s₂.gpr .r12 = BitVec.ofNat 64 idx := by
    rw [g₂ _ (by decide) (by decide) (by decide) (by decide), h.r12]
  have hv3₂ : s₂.mem.readW (at' S (Layout.oVar 1 3)) 64 = BitVec.ofNat 64 z := by
    rw [var_keep fr₂ fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [oVar13]
      exact Offset.disjoint S (by omega) (by omega) (by omega), hv3]
  refine adrs_ok' hn hidx (by omega) hb₂ h12₂ hv3₂ (by rw [w₂]; exact h.hw) fun s₃ g₃ r₃ w₃ _ fr₃ => ?_
  have F : Frame (changes p S ++ [below sp stack]) t.mem s₃.mem :=
    (fr₂.sub fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact sub_changes hn32 S _ (Or.inl ⟨0, by decide, by omega, by omega⟩)).trans
      (fr₃.sub fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact sub_changes hn32 S _ (Or.inl ⟨0, by decide, by omega, by omega⟩))
  refine ⟨by rw [g₃ _ (by decide) (by decide) (by decide) (by decide), hb₂], by rw [w₃, w₂]; exact h.hw,
    by rw [g₃ _ (by decide) (by decide) (by decide) (by decide), g₂ _ (by decide) (by decide) (by decide) (by decide),
      h.sp], _, (Env.of_frame hn32 henv F hstk).rc⟩

include hn hl hfam hS hstk hsfit hss hidx hhp in
/-- A height of the path, in one run. -/
theorem p_step {K : Nat} (T : ThashImpl p.family p.n K) (hK : 0 < K) (ht : f.t1 = T.code) (hst : T.stack + 16 ≤ stack) (hs63 : stack < 2 ^ 63)
    (m : Nat) (s : State) (hs : PInv p S sig sp idx dg m s) :
    WP isa (Impl.SlhDsa.X86_64.Verify.pathBody p f) s fun s' => isa.eval .ne s' = some (pCont p m) ∧
      (pCont p m = false → XS p S sig sp idx dg s') ∧
      (pCont p m = true → m - 1 < m ∧ PInv p S sig sp idx dg (m - 1) s') := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hlen : p.len ≤ 128 := by omega_using [hn, hl]
  have hlen31 : p.len * p.n < 2 ^ 31 := by rw [hl]; rcases hn with h | h | h <;> rw [h] <;> decide
  have hxs : p.xmssSigLen = (p.len + p.hp) * p.n := rfl
  obtain ⟨z, rfl, hz, hx, hv3⟩ := hs
  have hzn : p.len * p.n + z * p.n + p.n ≤ p.xmssSigLen := by
    rw [hxs, Nat.add_mul, Nat.add_assoc, ← Nat.succ_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hz) _
  obtain ⟨pk, a, henv⟩ := hx.env
  refine pathBody_ok T hK ht hn hfam hlen31 (by omega) hst hs63 hidx hz hx.bx hx.r12 hx.r13 hv3 hx.hw hS
    (by rw [hx.sp]; exact hstk) henv
    (fun j hj => ⟨_, List.mem_append_left _ hx.hsr, by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact Offset.contains_base sig (by omega_using [hzn, hj, hn]) (by omega_using [hzn, hsfit, hj, hn])⟩)
    (hss.sub_left (Offset.sub_base sig hzn)) fun s' g' r' w' v3' z' _ F' => ?_
  rw [hx.sp] at F'
  have hX : XS p S sig sp idx dg s' := hx.of_frame hn32 hlen hstk (fun r h => g' r (cs_sub r h)) r' w'
    (F'.sub (chFrame_sub p S sp stack)) F'
    (chFrame_disj hn32 hstk (by rw [oDigits_eq]; omega) (by rw [oDigits_eq]; omega))
  have e : pCont p (p.hp - z) = !decide (z + 1 = p.hp) := by
    simp only [pCont, show p.hp - (p.hp - z) = z by omega]
  refine ⟨by show s'.zf.map (!·) = _; rw [z', e]; rfl, fun _ => hX, fun hc => ⟨by omega, z + 1, by omega, ?_, hX, v3'⟩⟩
  rw [e] at hc
  have : ¬ z + 1 = p.hp := fun h => by simp [h] at hc
  omega

include hn hl hS hstk hsfit hss hidx hhp in
/-- Two runs of a height of the path. -/
theorem pb_ct {K : Nat} (T : ThashImpl p.family p.n K) (hK : 0 < K) (ht : f.t1 = T.code) (hst : T.stack + 16 ≤ stack) (hs63 : stack < 2 ^ 63)
    (hlk : (famOf p).LenOk p.n (3 * p.n + 32)) {z : Nat} (hz : z < p.hp) :
    RelCT isa (fun a b => (XS p S sig sp idx dg a ∧ a.mem.readW (at' S (Layout.oVar 1 3)) 64 = BitVec.ofNat 64 z) ∧
        (XS p S sig sp idx dg b ∧ b.mem.readW (at' S (Layout.oVar 1 3)) 64 = BitVec.ofNat 64 z))
      (Impl.SlhDsa.X86_64.Verify.pathBody p f) fun _ _ => True := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hm8 : (3 * p.n + 32) % 8 = 0 := by omega_using [hn]
  have hPP : ∀ a, XS p S sig sp idx dg a ∧ a.mem.readW (at' S (Layout.oVar 1 3)) 64 = BitVec.ofNat 64 z →
      WP isa _ a (PP p S sp) := fun a ha => pp_ok hn hl hstk hsfit hss hidx hhp hz ha.1 ha.2
  have hrbx : ∀ a b, PP p S sp a ∧ PP p S sp b → ∀ r ∈ [Reg.rbx], a.gpr r = b.gpr r :=
    fun a b ⟨ha, hb⟩ r hr => by rw [List.mem_singleton] at hr; subst hr; rw [ha.1, hb.1]
  have hcall : ∀ a, PP p S sp a → WP isa (Impl.SlhDsa.X86_64.thashCall ⟨p.n, p.len⟩ f.t1name T.code
      Layout.oA Layout.strideA (3 * p.n + 32)) a (fun u => u.gpr .rbx = S) := fun a ha =>
    by
      obtain ⟨_, hrc⟩ := ha.2.2.2
      exact lanes_ok T f.t1name hn hst hs63 (Or.inl ⟨rfl, rfl⟩) (by omega) hm8 (by simp only [Layout.strideA]; omega) ha.1
        ha.2.1 hS (by rw [ha.2.2.1]; exact hstk) hrc hlk fun t' _ _ g' _ _ _ => by rw [g' _ (by decide), ha.1]
  unfold Impl.SlhDsa.X86_64.Verify.pathBody
  refine RelCT.assoc (RelCT.assoc ?_)
  refine relSeq (B₁ := PP p S sp) (B₂ := PP p S sp) (ct_ppre hn hl fun a b ⟨ha, hb⟩ =>
    xT_agree ha.1.wr hb.1.wr ha.1.bx hb.1.bx (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [ha.1.r12, hb.1.r12]
      · rw [ha.1.r13, hb.1.r13]) (fun x hx => by rw [List.mem_singleton] at hx; subst hx; rw [oVar13]; omega)
      fun o ho => by rw [List.mem_singleton] at ho; subst ho; rw [ha.2, hb.2]) hPP hPP ?_
  rw [ht]
  refine relSeq (B₁ := fun u => u.gpr .rbx = S) (B₂ := fun u => u.gpr .rbx = S)
    (t4ctG T hn f.t1name hst hs63 (Or.inl ⟨rfl, rfl⟩) (by omega) hm8 (by simp only [Layout.strideA]; omega) hlk hS hstk
      (fun a ha => ha) (ct_args hn hl (Or.inl ⟨rfl, rfl⟩) _ hrbx)) hcall hcall ?_
  exact ct_pfin p.hp fun a b ⟨ha, hb⟩ r hr => by rw [List.mem_singleton] at hr; subst hr; rw [ha, hb]

include hn hl hfam hS hstk hsfit hss hidx hhp in
/-- Two runs of the path. -/
theorem pl_ct {K : Nat} (T : ThashImpl p.family p.n K) (hK : 0 < K) (ht : f.t1 = T.code) (hst : T.stack + 16 ≤ stack) (hs63 : stack < 2 ^ 63)
    (m : Nat) :
    RelCT isa (fun a b => PInv p S sig sp idx dg m a ∧ PInv p S sig sp idx dg m b)
      (.loop (Impl.SlhDsa.X86_64.Verify.pathBody p f) .ne)
      fun a b => XS p S sig sp idx dg a ∧ XS p S sig sp idx dg b := by
  refine relLoop (pCont p) (fun m => m - 1) (fun m => ?_)
    (p_step hn hl hfam hS hstk hsfit hss hidx hhp T hK ht hst hs63)
    (p_step hn hl hfam hS hstk hsfit hss hidx hhp T hK ht hst hs63) m
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨⟨z₁, e₁, hz₁, x₁, v₁⟩, ⟨z₂, e₂, _, x₂, v₂⟩⟩ c₁ c₂
  obtain rfl : z₂ = z₁ := by omega
  exact pb_ct hn hl hS hstk hsfit hss hidx hhp T hK ht hst hs63 hfam.lenH hz₁ _ _ _ _ _ _ ⟨⟨x₁, v₁⟩, ⟨x₂, v₂⟩⟩ c₁ c₂

end

/-! ## `xmssPk` -/

section
variable {p : Params}
  (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) (hl : p.len = 2 * p.n + 3) (hw4 : p.lgw = 4) {stack : Nat}

include hn hl hw4 in
/-- The prologue, in one run: the run after it, before the table. -/
theorem xs_pro {s : State} (hpre : (xmssPkContract p stack).pre s) :
    WP isa (.seq (.block Impl.SlhDsa.X86_64.Verify.xpro) (.seq (Impl.SlhDsa.X86_64.Xmss.digits (Impl.SlhDsa.X86_64.Shake.layout p))
      (.block [.mov32 .rax (.imm 0), .store (Impl.SlhDsa.X86_64.Verify.xv 0) .rax]))) s
      (XP p (s.gpr .rdi) (s.gpr .rdx) (s.gpr .rsp) (s.gpr .rsi).toNat
        (dgOf p (bytesAt s.mem (at' (s.gpr .rdi) Layout.oMsg) p.n))) := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have eD : Layout.oDigits = 30368 := rfl
  obtain ⟨R, ⟨pk, a, henv⟩, _⟩ := hpre
  have hw : (⟨s.gpr .rdi, 2 ^ 16⟩ : Region) ∈ s.wr := by rw [R.wr_eq]; exact List.mem_cons_self ..
  refine WP.mono (xpre_ok hn hw4 hw) fun u h₂ => ⟨⟨h₂.bx, ?_, h₂.r13, h₂.r14, ?_, ?_, ?_, ?_, ?_⟩, h₂.v0⟩
  · rw [h₂.r12, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · exact h₂.cs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [h₂.rd, R.rd_eq]
  · rw [h₂.wr, R.wr_eq]
  · intro c hc
    have h16 := wotsDigits_lt p hw4 hn (bytesAt s.mem (at' (s.gpr .rdi) Layout.oMsg) p.n) c
    apply BitVec.eq_of_toNat_eq
    rw [h₂.digits c hc, dgOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · refine ⟨pk, a, Env.of_frame hn32 henv (h₂.frame.sub fun r hr => ?_) R.stk_scr⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))),
        Offset.sub _ (by rw [oSave1]; simp only [Layout.oVars]; omega) (by rw [oSave1]; simp only [Layout.oVars]; omega)⟩
    · exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)), fun _ h => h⟩
    · exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))),
        Offset.sub _ (by rw [oVar10]; simp only [Layout.oVars]; omega) (by rw [oVar10]; simp only [Layout.oVars]; omega)⟩
    · exact sub_changes hn32 _ _ (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))

end

section
variable {p : Params} {g : Impl.SlhDsa.X86_64.Verify.VFns} {S sig sp : Addr} {idx : Nat} {M : List Byte}
  (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) (hl : p.len = 2 * p.n + 3) (hfam : FamOk p) (hw4 : p.lgw = 4)
  {stack : Nat}
  (hS : S.toNat + 2 ^ 16 ≤ 2 ^ 64) (hstk : (below sp stack).Disjoint ⟨S, 2 ^ 16⟩)
  (hsfit : sig.toNat + p.xmssSigLen ≤ 2 ^ 64) (hss : Region.Disjoint ⟨sig, p.xmssSigLen⟩ ⟨S, 2 ^ 16⟩)
  (hsb : Region.Disjoint ⟨sig, p.xmssSigLen⟩ (below sp stack))
  (hidx : idx < 2 ^ 32) (hhp : 0 < p.hp) (hhp' : p.hp ≤ 32)

/-- A run of `xmssPk` from its precondition, with the arguments `S`, `idx`,
`sig`, the stack pointer `sp` and the message `M` at `oMsg`. -/
def Init (p : Params) (stack : Nat) (S sig sp : Addr) (idx : Nat) (M : List Byte) (s : State) : Prop :=
  (xmssPkContract p stack).pre s ∧ s.gpr .rdi = S ∧ s.gpr .rdx = sig ∧ s.gpr .rsp = sp ∧
    (s.gpr .rsi).toNat = idx ∧ bytesAt s.mem (at' S Layout.oMsg) p.n = M

include hn hl hstk in
/-- What the chains keep of a run. -/
theorem xs_chains {dg : Nat → Byte} {pk a : List Byte} {t t' : State} (h : XS p S sig sp idx dg t)
    (hp : ChPost p stack S sig sp idx dg pk a t t') : XS p S sig sp idx dg t' := by
  have hn32 : p.n ≤ 32 := by omega_using [hn]
  have hlB : p.n + 32 + p.len * p.n ≤ 2208 := by rw [hl]; rcases hn with h | h | h <;> rw [h] <;> decide
  have eB : Layout.laneB 0 = 3808 := rfl
  refine h.of_frame hn32 (by omega) hstk (fun r hr => hp.gpr r (cs_sub r hr)) hp.rd hp.wr
    (hp.frame.sub fun r hr => ?_) hp.frame fun r hr => ?_
  · rcases List.mem_append.mp hr with hr | hr
    · exact chFrame_sub p S sp stack r hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨0, List.mem_range.mpr (by decide), List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩))),
          Offset.sub S (e := Layout.laneB 0 + p.n + 16) (k := Layout.strideB - p.n - 16) (by omega)
            (by simp only [Layout.strideB]; omega)⟩
      · exact sub_changes hn32 S _ (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
      · exact sub_changes hn32 S _ (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))
  · rcases List.mem_append.mp hr with hr | hr
    · exact chFrame_disj hn32 hstk (by rw [oDigits_eq]; omega) (by rw [oDigits_eq]; omega) r hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rw [oDigits_eq] <;> exact Offset.disjoint S (by omega) (by omega) (by omega)

include hn hl hfam hw4 hS hstk hsfit hss hsb hidx hhp hhp' in
/-- Two runs of `xmssPk` with the same arguments. -/
theorem xr_ct (V : PkFns p stack g) (hs63 : stack < 2 ^ 63) (hidx' : idx < 2 ^ p.hp) :
    RelCT isa (fun a b => Init p stack S sig sp idx M a ∧ Init p stack S sig sp idx M b)
      (Impl.SlhDsa.X86_64.Verify.xmssPk p g) fun _ _ => True := by
  have hxs : p.xmssSigLen = (p.len + p.hp) * p.n := rfl
  have hsL : p.len * p.n ≤ p.xmssSigLen := by rw [hxs, Nat.add_mul]; omega
  have hD : ∀ c < p.len, (dgOf p M c).toNat ≤ 15 := fun c _ => by
    have := wotsDigits_lt p hw4 hn M c
    rw [dgOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hpro : ∀ a, Init p stack S sig sp idx M a → WP isa _ a (XP p S sig sp idx (dgOf p M)) :=
    fun a ⟨hp, e1, e2, e3, e4, e5⟩ => by
      have h := xs_pro hn hl hw4 hp
      rw [e1, e2, e3, e4, e5] at h; exact h
  have E : ChEnv p stack S sig sp idx (dgOf p M) := ⟨hS, hstk, hsfit, hss, hsb, hidx, hidx', hD⟩
  have hch : ∀ a, XP p S sig sp idx (dgOf p M) a → WP isa g.chains a (XS p S sig sp idx (dgOf p M)) := fun a ha => by
    obtain ⟨_, _, henv⟩ := ha.1.env
    exact WP.mono (V.chains.wp E ha henv) fun t' h => xs_chains hn hl hstk ha.1 h
  have hpl : ∀ a, PInv p S sig sp idx (dgOf p M) (p.hp - 0) a →
      WP isa (.loop (Impl.SlhDsa.X86_64.Verify.pathBody p g) .ne) a (XS p S sig sp idx (dgOf p M)) := fun a ha =>
    wpLoop (pCont p) (fun m => m - 1) (p_step hn hl hfam hS hstk hsfit hss hidx hhp' V.T (by decide) V.ht V.hst hs63) _ ha
  have hwk : ∀ a, XS p S sig sp idx (dgOf p M) a → WP isa (Impl.SlhDsa.X86_64.Verify.wotsPk p g) a
      (XS p S sig sp idx (dgOf p M)) := fun a ha => xs_wpk hn hl hfam hS hstk hidx V.T (by decide) V.ht V.hst hs63 ha
  have hb4 : ∀ a, XS p S sig sp idx (dgOf p M) a → WP isa _ a (PInv p S sig sp idx (dgOf p M) (p.hp - 0)) :=
    fun a ha => xs_b4 hn hl hstk hhp ha
  have hrbx : ∀ a b, XS p S sig sp idx (dgOf p M) a ∧ XS p S sig sp idx (dgOf p M) b →
      ∀ r ∈ [Reg.rbx], a.gpr r = b.gpr r :=
    fun a b ⟨ha, hb⟩ r hr => by rw [List.mem_singleton] at hr; subst hr; rw [ha.bx, hb.bx]
  unfold Impl.SlhDsa.X86_64.Verify.xmssPk
  refine relSeq (ct_pro hn hl fun a b ⟨ha, hb⟩ r hr => by
    rw [List.mem_singleton] at hr; subst hr; rw [ha.2.1, hb.2.1]) hpro hpro ?_
  refine relSeq (V.chains.ct E) hch hch ?_
  refine relSeq (w_ct hn hl hS hstk hidx V.T (by decide) V.ht V.hst hs63 hfam.lenT) hwk hwk ?_
  refine relSeq (ct_b4 hrbx) hb4 hb4 ?_
  refine relSeq (RelCT.mono (pl_ct hn hl hfam hS hstk hsfit hss hidx hhp' V.T (by decide) V.ht V.hst hs63 _) (fun _ _ h => h)
    fun _ _ _ => trivial) hpl hpl ?_
  exact ct_epi hn hl fun a b ⟨ha, hb⟩ r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [ha.bx, hb.bx]
    · rw [ha.r14, hb.r14]

end

/-- `xmssPk` is constant time: two runs from states of its precondition
that agree on its public data leak the same trace. -/
theorem xmssPk_ct {p : Params} {g : Impl.SlhDsa.X86_64.Verify.VFns} {stack : Nat} (V : PkFns p stack g)
    (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) (hfam : FamOk p) (hw4 : p.lgw = 4)
    (hhp : 0 < p.hp) (hhp' : p.hp ≤ 32) (hs63 : stack < 2 ^ 63) :
    ConstantTime isa (xmssPkContract p stack).pre (xmssPkContract p stack).pub
      (Impl.SlhDsa.X86_64.Verify.xmssPk p g) := by
  refine RelCT.constantTime (Q := fun _ _ => True) ?_
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨h₁, h₂, e1, e2, e3, e4, _, e6⟩ x₁ x₂
  have R := h₁.1
  have hidx : (s₁.gpr .rsi).toNat < 2 ^ 32 :=
    Nat.lt_of_lt_of_le h₁.2.2 (Nat.pow_le_pow_right (by decide) hhp')
  have hsr : (⟨s₁.gpr .rdx, p.xmssSigLen⟩ : Region) ∈ s₁.rd := by rw [R.rd_eq]; exact List.mem_singleton_self _
  have e6' : bytesAt s₂.mem (at' (s₁.gpr .rdi) Layout.oMsg) p.n = bytesAt s₁.mem (at' (s₁.gpr .rdi) Layout.oMsg) p.n := by
    rw [e6, e1]
  exact xr_ct hn (len_eq p hw4 hn) hfam hw4 R.scr_fit R.stk_scr (R.rd_fit _ (by rw [← R.rd_eq]; exact hsr))
    (R.rd_scr _ (by rw [← R.rd_eq]; exact hsr)) (R.stk_rd _ (by rw [← R.rd_eq]; exact hsr)).symm hidx hhp hhp'
    (M := bytesAt s₁.mem (at' (s₁.gpr .rdi) Layout.oMsg) p.n) V hs63 h₁.2.2 s₁ s₂ t₁ t₂ s₁' s₂'
    ⟨⟨h₁, rfl, rfl, rfl, rfl, rfl⟩, ⟨h₂, e1.symm, e3.symm, e4.symm, by rw [e2], e6'⟩⟩ x₁ x₂

@[simp] theorem cp_hp (n hp : Nat) : (cp n hp).hp = hp := rfl

/-- `xmssPk`'s code depends on `p` only through `n`, `len` and `h′`. -/
theorem xcode {p : Params} (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) (hl : p.len = 2 * p.n + 3)
    (g : Impl.SlhDsa.X86_64.Verify.VFns) :
    Impl.SlhDsa.X86_64.Verify.xmssPk p g = Impl.SlhDsa.X86_64.Verify.xmssPk (cp p.n p.hp) g := by
  simp only [Impl.SlhDsa.X86_64.Verify.xmssPk, Impl.SlhDsa.X86_64.Verify.wotsPk,
    Impl.SlhDsa.X86_64.Verify.pathBody, Impl.SlhDsa.X86_64.Shake.layout, hl, cp_n, cp_hp, cp_len hn]

/-- No block of `xmssPk` loads MXCSR. -/
theorem xmssPk_own_nm {p : Params} {g : Impl.SlhDsa.X86_64.Verify.VFns} (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32)
    (hl : p.len = 2 * p.n + 3) :
    ∀ i ∈ instrs (Impl.SlhDsa.X86_64.Verify.xmssPk p { g with t1 := .block [], chains := .block [] }),
      (!loadsMxcsr i) = true := by
  rw [xcode hn hl]
  apply List.all_eq_true.mp
  simp only [Impl.SlhDsa.X86_64.Verify.xmssPk, Impl.SlhDsa.X86_64.Verify.wotsPk,
    Impl.SlhDsa.X86_64.Verify.pathBody, Impl.SlhDsa.X86_64.thashCall, Impl.SlhDsa.X86_64.thashArgs,
    Impl.SlhDsa.X86_64.Verify.xpro, Impl.SlhDsa.X86_64.Xmss.digits,
    Impl.SlhDsa.X86_64.saveRegs, Impl.SlhDsa.X86_64.restoreRegs, Impl.SlhDsa.X86_64.setField,
    Impl.SlhDsa.X86_64.setFieldR, instrs, List.all_append,
    Levels.mulN_nm, Levels.copyWords_nm, Bool.and_true, Bool.true_and]
  simp [loadsMxcsr, Impl.SlhDsa.X86_64.Xmss.digitByte, Impl.SlhDsa.X86_64.Xmss.digitsTail]

/-- No instruction of `xmssPk` loads MXCSR. -/
theorem xmssPk_nm {p : Params} {g : Impl.SlhDsa.X86_64.Verify.VFns} {stack : Nat} (V : PkFns p stack g)
    (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) (hl : p.len = 2 * p.n + 3) :
    (Impl.SlhDsa.X86_64.Verify.xmssPk p g).allInstrs (fun i => !loadsMxcsr i) = true := by
  have hT := V.T.nomx
  have hC := V.chains.nomx
  rw [← V.ht] at hT
  rw [Code.allInstrs_eq, List.all_eq_true] at hT hC ⊢
  exact xmssPk_all _ hT hC (xmssPk_own_nm hn hl)

/-- `xmssPk` meets its contract. -/
theorem xmssPk_verified {p : Params} {g : Impl.SlhDsa.X86_64.Verify.VFns} {stack : Nat} (V : PkFns p stack g)
    (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) (hfam : FamOk p) (hw4 : p.lgw = 4)
    (hhp : 0 < p.hp) (hhp' : p.hp ≤ 32) (hs63 : stack < 2 ^ 63) :
    Verified X86_64.target (Impl.SlhDsa.X86_64.Verify.xmssPk p g) (xmssPkContract p stack) :=
  ⟨xmssPk_correct V hn hfam hw4 hhp hhp' hs63 (xmssPk_nm V hn (len_eq p hw4 hn)),
    xmssPk_ct V hn hfam hw4 hhp hhp' hs63,
    ⟨xsat p, xsat_pre (by omega_using [hn]) (by rw [len_eq p hw4 hn]; omega_using [hn]) hhp' hs63⟩⟩

/-- No block of `xmssPk` writes `rsp`. -/
theorem xmssPk_own_nosp {p : Params} {g : Impl.SlhDsa.X86_64.Verify.VFns} (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32)
    (hl : p.len = 2 * p.n + 3) :
    ∀ i ∈ instrs (Impl.SlhDsa.X86_64.Verify.xmssPk p { g with t1 := .block [], chains := .block [] }), (!Taint.clobbers i .rsp) = true := by
  rw [xcode hn hl]
  apply List.all_eq_true.mp
  rcases hn with h | h | h <;> rw [h] <;> kernel_rfl

/-- A call of `xmssPk`, given its precondition at the call's entry
(narrowed to the regions `rd` and `wr`). -/
theorem xmssPkcall_ok {p : Params} {g : Impl.SlhDsa.X86_64.Verify.VFns} {stack : Nat} (V : PkFns p stack g)
    (hn : p.n = 16 ∨ p.n = 24 ∨ p.n = 32) (hfam : FamOk p) (hw4 : p.lgw = 4)
    (hhp : 0 < p.hp) (hhp' : p.hp ≤ 32) (hs63 : stack < 2 ^ 63)
    (name : String) {s : State}
    {rd wr : List Region} (hpre : (xmssPkContract p stack).pre (s.callEntry.withRegions rd wr))
    (hc : Covers (rd ++ wr) (s.rd ++ s.wr)) (hw : Covers wr s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) →
      (∃ s₂ : State, s₂.mem = s'.mem ∧ (∀ r, r ≠ .rsp → s₂.gpr r = s'.gpr r) ∧
        (xmssPkContract p stack).post (s.callEntry.withRegions rd wr) s₂) →
      s'.mxcsr.extractLsb' 6 10 = s.mxcsr.extractLsb' 6 10 → Q s') :
    WP isa (.call name (Impl.SlhDsa.X86_64.Verify.xmssPk p g)) s Q := by
  have hd := V.T.depth_le
  have hd' := V.chains.depth_le
  have hdep := xmssPk_depth p g
  rw [V.ht] at hdep
  exact WP.call_mx (xmssPk_verified V hn hfam hw4 hhp hhp' hs63).1
    (xmssPk_nosp (by rw [V.ht]; exact V.T.nosp) V.chains.nosp (xmssPk_own_nosp hn (len_eq p hw4 hn)))
    (by rw [hdep]; omega_using [hd, hd']) hpre hc hw fun s' h₁ h₂ h₃ _ _ h₆ h₇ => hQ s' h₁ h₂ h₃ h₆ h₇

end VG.Proof.SlhDsa.X86_64.XmssCT
