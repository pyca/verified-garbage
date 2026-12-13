module

public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLay
public import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.YBase
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.Ntt
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VLay21
import VerifiedGarbage.Proof.MlDsa.X86_64.Arith.VMem
import VerifiedGarbage.Proof.MlKem.X86_64.S4Vec
import VerifiedGarbage.Proof.MlKem.X86_64.YNttLay


/-!
# ML-DSA on x86-64: the zetas of the layers of the NTT and its inverse on AVX2 registers

What the layers on AVX2 registers (`LazyNtt.lean`, `YDot.lean`) take from
here: their prologue (`ylayPre_ok`), and that the code before each butterfly
loads its zetas from the static table `zetaYTab` (`ZLoad`): into the lanes of
`ymm13` (`ZLanes`), with the odd ones in the even doublewords of `ymm12`
(`ZOdd`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Arith

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith
open VG.Proof.MlDsa.Arith
open VG.Proof.MlKem.X86_64 (Keep XOnly XKeep YOnly ylanes yld_ok ifp ifn
  add_ofNat_zero GOnly addR_ok wp_rcxLoopY wp_countdown ybcast_ok yblend_ok yperm_ok perm20 perm31 q256lo q256hi lo4 hi4
  wp_cons_iff lane_setReg lane_setFlags State.setMem_ymm State.setMem_setMem sx32)
open VG.Proof.Sha3.X86_64 (WP.cons)
open VG.Impl.MlKem.X86_64 (xb xmov toY rcxLoop)
open VG.Spec.MlDsa (q n Poly Zq zetas)
open VG.Proof.MlDsa (coeffAt polyAt PolyIs)

/-! ## Coefficients in both lanes -/

/-- `YConsts` after code that changed the vector registers `rs` only, then
nothing in them. -/
theorem ylanes_gpr {s s' : State} (h : ∀ r l, s'.lane r l = s.lane r l) {rs : List XReg} {s₀ : State}
    (o : YOnly rs s₀ s) (hc : YConsts s₀) (h14 : XReg.xmm14 ∉ rs) (h15 : XReg.xmm15 ∉ rs) : YConsts s' :=
  fun l hl => ⟨by rw [State.proj_xmm, h]; exact (yonly_yconsts o hc h14 h15 l hl).q,
    by rw [State.proj_xmm, h]; exact (yonly_yconsts o hc h14 h15 l hl).qinv⟩

theorem ZLanes.congr {x : BitVec 128} {f g : Nat → Zq} (h : ZLanes x f) (e : ∀ i < 4, f i = g i) : ZLanes x g :=
  fun i hi => by rw [h i hi, e i hi]

theorem _root_.VG.Proof.MlKem.X86_64.GOnly.trans {rs rs' : List Reg} {s t u : State} (h : GOnly rs s t)
    (k : GOnly rs' t u) : GOnly (rs ++ rs') s u :=
  ⟨h.keep.trans k.keep, k.mem.trans h.mem, k.xmm.trans h.xmm, k.mxcsr.trans h.mxcsr⟩

/-- The prologue of a layer. -/
theorem ylayPre_ok {fP : Addr} {o : Nat} (ho : o < 2 ^ 31) {s : State} (hdi : s.gpr .rdi = fP) :
    WP isa (.block (ylayPre o)) s fun w =>
      w.gpr .rdx = fP ∧ w.gpr .r8 = BitVec.ofNat 64 o ∧ GOnly [.rdx, .r8] s w ∧ w.ymmHi = s.ymmHi := by
  simp only [ylayPre]
  vrund [hdi]
  refine ⟨?_, by gonlyd, rfl⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega_arith

/-- `wp_rcxLoopY`, where the statics' addresses stay as they were. -/
theorem wp_rcxLoopYS {body : List Instr} {N : Nat} (hN : 0 < N) (hN' : N < 2 ^ 31) (Inv : Nat → State → Prop)
    {s₀ : State} (h0 : ∀ s, s.syms = s₀.syms → GOnly [.rcx] s₀ s → s.ymmHi = s₀.ymmHi → Inv 0 s)
    (hbody : ∀ i < N, ∀ s, s.syms = s₀.syms → Inv i s →
      WP isa (.block (body ++ ([.alu .sub .rcx (.imm 1)] : List Instr))) s fun s' => Inv (i + 1) s' ∧
        s'.gpr .rcx = s.gpr .rcx - 1 ∧ s'.zf = some (s.gpr .rcx - 1 == 0)) :
    WP isa (rcxLoop N body) s₀ (Inv N) := by
  refine WP.seq (WP.mono_syms (Q := fun (s : State) => GOnly [.rcx] s₀ s ∧ s.ymmHi = s₀.ymmHi ∧
      s.gpr .rcx = BitVec.ofNat 64 N)
    (by vrunm [RegUpd.ymmHi_setReg]; exact ⟨by gonly, by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega_using [hN']⟩) fun s ⟨o, hy, hc⟩ hs => ?_)
  exact wp_countdown (by omega_using [hN']) hN (fun i s => s.syms = s₀.syms ∧ Inv i s)
    (fun i hi s hI _ => WP.mono_syms (hbody i hi s hI.1 hI.2) fun _ h e => ⟨⟨e.trans hI.1, h.1⟩, h.2⟩)
    (fun _ h => h.2) ⟨hs, h0 s hs o hy⟩ hc

/-! ## The zetas -/

theorem zodd_F5 (x : BitVec 128) : ZOdd x (shufDwords x 0xF5) := fun j hj => by
  rw [dword_shufDwords _ _ (by omega_arith)]
  rcases (by omega_arith : j = 0 ∨ j = 1) with rfl | rfl <;> rfl

theorem zsseF5_ok (t : State) :
    WP isa (.block [.xop (.pshufd .xmm12 .xmm13 0xF5)]) t fun t' =>
      t'.xmm .xmm12 = shufDwords (t.xmm .xmm13) 0xF5 ∧ XOnly [.xmm12] t t' := by
  vrun
  exact ⟨by first | trivial | simp, by xonly⟩

/-- The odd zetas of each lane of `ymm13` in the even doublewords of `ymm12`. -/
theorem yF5_ok (s : State) :
    WP isa (.block (toY [.xop (.pshufd .xmm12 .xmm13 0xF5)])) s fun s' =>
      (∀ l < 2, s'.lane .xmm12 l = shufDwords (s.lane .xmm13 l) 0xF5) ∧ YOnly [.xmm12] s s' :=
  ylanes (by decide) (P := fun l t => t.xmm .xmm12 = shufDwords (s.lane .xmm13 l) 0xF5)
    fun l _ => zsseF5_ok (s.proj l)

/-- Doubleword `e` of lane `l` of `x` is `t (4 l + e)`. -/
def TLanes (x : Nat → BitVec 128) (t : Nat → Nat) : Prop :=
  ∀ l < 2, ∀ e < 4, dword (x l) e = BitVec.ofNat 32 (t (4 * l + e))

theorem zetaYTab_lt (j : Nat) : zetaYTab j < 2 ^ 32 := Nat.lt_trans (zmTab_lt _) (by decide)

/-- `zld`: the eight doublewords of the table at word `w`. -/
theorem zld_ok {w : Nat} (hw : w + 4 ≤ 224) {s : State} (h8 : s.gpr .r8 = BitVec.ofNat 64 (8 * w))
    (h9 : s.gpr .r9 = s.syms zetaYTbl) :
    WP isa (.block [zld]) s fun s' => TLanes (s'.lane .xmm13) (fun j => zetaYTab (2 * w + j)) ∧ YOnly [.xmm13] s s' := by
  have hl : (tabWords zetaYTab 448).length = 224 := tabWords_length _ _
  have ho : (s.ea { base := .r9, index := some .r8 } - s.gpr .r9).toNat = 8 * w := by
    show (s.gpr .r9 + s.gpr .r8 * BitVec.ofNat 64 1 + BitVec.ofInt 64 0 - s.gpr .r9).toNat = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.mul_one, BitVec.add_comm,
      BitVec.add_sub_cancel, h8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hw])]
  rw [h9] at ho
  have h8' : 8 * w % 8 = 0 := by omega_using []
  have hd : 8 * w / 8 = w := by omega_using []
  let W := fun j => (tabWords zetaYTab 448).getD (w + j) 0
  have hW : ∀ j < 4, W j = BitVec.ofNat 64 (zetaYTab (2 * (w + j)) + 2 ^ 32 * zetaYTab (2 * (w + j) + 1)) :=
    fun j hj => tabWords_getD zetaYTab (by omega_using [hw, hj])
  refine WP.cons (s' := s.setV .l256 .xmm13 (W 1 ++ W 0) (W 3 ++ W 2)) ?_ (WP.block_nil ⟨fun l hlt e he => ?_, ?_⟩)
  · simp only [zld, exec, ho, h9, h8', hd, hl, hw, and_self, ite_true, W]
  · rw [State.lane_setV256, ifp rfl]
    rcases lane01 hlt with rfl | rfl
    · rw [ifp rfl, hW 0 (by decide), hW 1 (by decide)]
      exact (dword_words2 zetaYTab zetaYTab_lt w he).trans (congrArg _ (congrArg _ (by omega_using [])))
    · rw [ifn (by decide), hW 2 (by decide), hW 3 (by decide)]
      exact (dword_words2 zetaYTab zetaYTab_lt (w + 2) he).trans (congrArg _ (congrArg _ (by omega_using [])))
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun r' hr l _ => by rw [State.lane_setV256, ifn (by simpa using hr)]⟩

/-- Doubleword `e` of two quadwords. -/
theorem dword_qq (a b : BitVec 128) (i j : Nat) {e : Nat} (he : e < 4) :
    dword (qword b i ++ qword a j) e = if e < 2 then dword a (2 * j + e) else dword b (2 * i + (e - 2)) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  split <;> rename_i h
  · simp only [dword, qword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk, decide_true, Bool.true_and,
      show 32 * e + k < 64 by omega_using [h, hk], ite_true, show 64 * j + (32 * e + k) = 32 * (2 * j + e) + k by omega_using []]
  · simp only [dword, qword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk, decide_true, Bool.true_and,
      show ¬ 32 * e + k < 64 by omega_using [h], ite_false, show 32 * e + k - 64 < 64 by omega_using [he, hk],
      show 64 * i + (32 * e + k - 64) = 32 * (2 * i + (e - 2)) + k by omega_using [h]]

/-- `vpermq` with `0`: quadword 0 everywhere. -/
theorem yperm0_ok (s : State) {t : Nat → Nat} (h : TLanes (s.lane .xmm13) t) :
    WP isa (.block [.vop (.vpermq .xmm13 .xmm13 0)]) s fun s' =>
      TLanes (s'.lane .xmm13) (fun j => t (j % 2)) ∧ YOnly [.xmm13] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, VOp.exec, Option.some.injEq, exists_eq_left']
  refine ⟨fun l hl e he => ?_, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun r' hr l hl => by rw [State.lane_setV256, ifn (by simpa using hr)]⟩⟩
  have p : ∀ a b : BitVec 128, permQwords (b ++ a) 0 = qword256 (b ++ a) 0 ++ qword256 (b ++ a) 0 ++
      qword256 (b ++ a) 0 ++ qword256 (b ++ a) 0 := fun _ _ => rfl
  have g : dword (qword (s.lane .xmm13 0) 0 ++ qword (s.lane .xmm13 0) 0) e = BitVec.ofNat 32 (t ((4 * l + e) % 2)) := by
    rw [dword_qq _ _ _ _ he]
    split
    · exact (h 0 (by decide) _ (by omega_arith)).trans (congrArg _ (congrArg t (by omega_arith)))
    · exact (h 0 (by decide) _ (by omega_arith)).trans (congrArg _ (congrArg t (by omega_arith)))
  rw [State.lane_setV256, ifp rfl, State.ymm_eq, p, q256lo _ _ (by decide)]
  split
  · rw [lo4]; exact g
  · rw [hi4]; exact g

/-- `vpermq` with `0x1B`: the quadwords in reverse. -/
theorem yperm1B_ok (s : State) {t : Nat → Nat} (h : TLanes (s.lane .xmm13) t) :
    WP isa (.block [.vop (.vpermq .xmm13 .xmm13 0x1B)]) s fun s' =>
      TLanes (s'.lane .xmm13) (fun j => t (6 - 2 * (j / 2) + j % 2)) ∧ YOnly [.xmm13] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, VOp.exec, Option.some.injEq, exists_eq_left']
  refine ⟨fun l hl e he => ?_, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun r' hr l hl => by rw [State.lane_setV256, ifn (by simpa using hr)]⟩⟩
  have p : ∀ a b : BitVec 128, permQwords (b ++ a) 0x1B = qword256 (b ++ a) 0 ++ qword256 (b ++ a) 1 ++
      qword256 (b ++ a) (2 + 0) ++ qword256 (b ++ a) (2 + 1) := fun _ _ => rfl
  have g : ∀ l' < 2, l' = 1 - l → dword (qword (s.lane .xmm13 l') 0 ++ qword (s.lane .xmm13 l') 1) e =
      BitVec.ofNat 32 (t (6 - 2 * ((4 * l + e) / 2) + (4 * l + e) % 2)) := fun l' hl' el => by
    rw [dword_qq _ _ _ _ he]
    split
    · exact (h l' hl' _ (by omega_arith)).trans (congrArg _ (congrArg t (by omega_arith)))
    · exact (h l' hl' _ (by omega_arith)).trans (congrArg _ (congrArg t (by omega_arith)))
  rw [State.lane_setV256, ifp rfl, State.ymm_eq, p, q256lo _ _ (by decide), q256lo _ _ (by decide), q256hi, q256hi]
  rcases lane01 hl with rfl | rfl
  · rw [ifp rfl, lo4]; exact g 1 (by decide) rfl
  · rw [ifn (by decide), hi4]; exact g 0 (by decide) rfl

theorem zdup_ok (s : State) :
    WP isa (.block [zdup]) s fun s' => (∀ l < 2, s'.lane .xmm12 l = s.lane .xmm13 l) ∧ YOnly [.xmm12] s s' := by
  apply WP.of_runBlock
  simp only [zdup, runBlock_cons, runStep_some, runBlock_nil, exec, VOp.exec, Option.some.injEq, exists_eq_left']
  refine ⟨fun l hl => ?_, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun r' hr l hl => by rw [State.lane_setV256, ifn (by simpa using hr)]⟩⟩
  rw [State.lane_setV256, ifp rfl]
  rcases lane01 hl with rfl | rfl <;> rfl

/-- `zl` leaves the zetas `ζ l` in lane `l` of `ymm13`, and their odd
doublewords in the even ones of `ymm12`, where `r8` is at byte `o` of the table. -/
def ZLoad (zl : List Instr) (o : Nat) (ζ : Nat → Nat → Zq) : Prop :=
  ∀ s : State, s.gpr .r8 = BitVec.ofNat 64 o → s.gpr .r9 = s.syms zetaYTbl →
    WP isa (.block zl) s fun s' => (∀ l < 2, ZLanes (s'.lane .xmm13 l) (ζ l) ∧
      ZOdd (s'.lane .xmm13 l) (s'.lane .xmm12 l)) ∧ YOnly [.xmm13, .xmm12] s s'

theorem ZLoad.congr {zl : List Instr} {o o' : Nat} {ζ ζ' : Nat → Nat → Zq} (h : ZLoad zl o ζ) (ho : o' = o)
    (e : ∀ l < 2, ∀ i < 4, ζ l i = ζ' l i) : ZLoad zl o' ζ' := fun s h8 h9 =>
  WP.mono (h s (ho ▸ h8) h9) fun _ ⟨z, o⟩ => ⟨fun l hl => ⟨(z l hl).1.congr (e l hl), (z l hl).2⟩, o⟩

/-- The zetas at the indices `k` in each lane. -/
theorem TLanes.zetas {x : Nat → BitVec 128} {t : Nat → Nat} (h : TLanes x t) {k : Nat → Nat → Nat}
    (hk : ∀ l < 2, ∀ e < 4, t (4 * l + e) = zmTab (k l e)) {l : Nat} (hl : l < 2) :
    ZLanes (x l) (fun e => VG.Spec.MlDsa.zetas (k l e)) := fun e he => by
  rw [h l hl e he, hk l hl e he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (zmTab_lt _) (by decide)), zmTab_eq]

/-- `zdup`, where the zetas are the same in both doublewords of each quadword. -/
theorem zdup_zetas {s : State} {t : Nat → Nat} (h : TLanes (s.lane .xmm13) t) {k : Nat → Nat → Nat}
    (hk : ∀ l < 2, ∀ e < 4, t (4 * l + e) = zmTab (k l e)) (hd : ∀ l < 2, ∀ j < 2, k l (2 * j) = k l (2 * j + 1)) :
    WP isa (.block [zdup]) s fun s' => (∀ l < 2, ZLanes (s'.lane .xmm13 l) (fun e => zetas (k l e)) ∧
      ZOdd (s'.lane .xmm13 l) (s'.lane .xmm12 l)) ∧ YOnly [.xmm12] s s' :=
  WP.mono (zdup_ok s) fun s' ⟨e, o⟩ => ⟨fun l hl => by
    rw [e l hl, o.lane _ (by decide) l hl]
    exact ⟨h.zetas hk hl, fun j hj => by
      rw [h l hl _ (by omega_using [hj]), h l hl _ (by omega_using [hj]), hk l hl _ (by omega_using [hj]),
        hk l hl _ (by omega_using [hj]), hd l hl j hj]⟩, o⟩

theorem zetaYTab_8 {k j : Nat} (hk : k < 32) (hj : j < 2) : zetaYTab (2 * k + j) = zmTab k := by
  rw [zetaYTab, ifp (by omega_using [hk, hj]), show (2 * k + j) / 2 = k by omega_using [hj]]

theorem zetaYTab_4 {m l e : Nat} (hm : m < 16) (hl : l < 2) (he : e < 4) :
    zetaYTab (64 + 8 * m + (4 * l + e)) = zmTab (32 + 2 * m + l) := by
  rw [zetaYTab, ifn (by omega_using []), ifp (by omega_using [hm, hl, he])]
  exact congrArg zmTab (by omega_using [he])

theorem zetaYTab_2 {m l e : Nat} (hm : m < 16) (hl : l < 2) (he : e < 4) :
    zetaYTab (192 + 8 * m + (4 * l + e)) = zmTab (64 + 4 * m + l + 2 * (e / 2)) := by
  rw [zetaYTab, ifn (by omega_using []), ifn (by omega_using []), ifp (by omega_using [hm, hl, he])]
  exact congrArg zmTab (by omega_using [hl, he])

theorem zetaYTab_1 {m l e : Nat} (hl : l < 2) (he : e < 4) :
    zetaYTab (320 + 8 * m + (4 * l + e)) = zmTab (128 + 8 * m + 2 * l + e + 2 * (e / 2)) := by
  rw [zetaYTab, ifn (by omega_using []), ifn (by omega_using []), ifn (by omega_using [])]
  exact congrArg zmTab (by omega_using [hl, he])

theorem zeta8_ok {k : Nat} (hk : k < 32) : ZLoad zeta8 (8 * k) (fun _ _ => zetas k) := fun s h8 h9 => by
  rw [zeta8, wp_cons_iff]
  refine WP.mono (zld_ok (by omega_using [hk]) h8 h9) fun s1 ⟨t1, o1⟩ => ?_
  rw [wp_cons_iff]
  refine WP.mono (yperm0_ok s1 t1) fun s2 ⟨t2, o2⟩ => ?_
  exact WP.mono (zdup_zetas t2 (k := fun _ _ => k) (fun l _ e _ => zetaYTab_8 hk (Nat.mod_lt _ (by decide)))
    fun _ _ _ _ => rfl) fun s3 ⟨z, o3⟩ => ⟨z, ((o1.trans o2).trans o3).mono (by simp)⟩

theorem zeta2_ok {w : Nat} (hw : w + 4 ≤ 224) {k : Nat → Nat → Nat}
    (hk : ∀ l < 2, ∀ e < 4, zetaYTab (2 * w + (4 * l + e)) = zmTab (k l e))
    (hd : ∀ l < 2, ∀ j < 2, k l (2 * j) = k l (2 * j + 1)) :
    ZLoad zeta2 (8 * w) (fun l e => zetas (k l e)) := fun s h8 h9 => by
  rw [zeta2, wp_cons_iff]
  refine WP.mono (zld_ok hw h8 h9) fun s1 ⟨t1, o1⟩ => ?_
  exact WP.mono (zdup_zetas t1 hk hd) fun s3 ⟨z, o3⟩ => ⟨z, (o1.trans o3).mono (by simp)⟩

theorem zeta2R_ok {w : Nat} (hw : w + 4 ≤ 224) {k : Nat → Nat → Nat}
    (hk : ∀ l < 2, ∀ e < 4, zetaYTab (2 * w + (4 * l + e)) = zmTab (k l e))
    (hd : ∀ l < 2, ∀ j < 2, k l (2 * j) = k l (2 * j + 1)) :
    ZLoad zeta2R (8 * w) (fun l e => zetas (k (1 - l) (2 - 2 * (e / 2) + e % 2))) := fun s h8 h9 => by
  rw [zeta2R, wp_cons_iff]
  refine WP.mono (zld_ok hw h8 h9) fun s1 ⟨t1, o1⟩ => ?_
  rw [wp_cons_iff]
  refine WP.mono (yperm1B_ok s1 t1) fun s2 ⟨t2, o2⟩ => ?_
  refine WP.mono (zdup_zetas t2 (k := fun l e => k (1 - l) (2 - 2 * (e / 2) + e % 2)) (fun l hl e he => ?_)
    fun l hl j hj => ?_) fun s3 ⟨z, o3⟩ => ⟨z, ((o1.trans o2).trans o3).mono (by simp)⟩
  · rw [← hk (1 - l) (by omega_using []) _ (by omega_using [he])]
    exact congrArg zetaYTab (by omega_using [hl, he])
  · have := hd (1 - l) (by omega_using []) (1 - j) (by omega_using [])
    exact (congrArg _ (by omega_using [hj])).trans (this.trans (congrArg _ (by omega_using [hj])))

theorem zeta1_ok {m : Nat} (hm : m < 16) :
    ZLoad zeta1 (1280 + 32 * m) (fun l e => zetas (128 + 8 * m + 2 * l + e + 2 * (e / 2))) := fun s h8 h9 => by
  rw [zeta1, wp_cons_iff]
  refine WP.mono (zld_ok (w := 160 + 4 * m) (by omega_using [hm]) (h8.trans (congrArg _ (by omega_using []))) h9)
    fun s1 ⟨t1, o1⟩ => ?_
  refine WP.mono (yF5_ok s1) fun s3 ⟨f3, o3⟩ => ⟨fun l hl => ?_, (o1.trans o3).mono (by simp)⟩
  rw [f3 l hl, o3.lane _ (by decide) l hl]
  exact ⟨t1.zetas (fun l hl e he => (congrArg zetaYTab (by omega_using [])).trans (zetaYTab_1 hl he)) hl, zodd_F5 _⟩

theorem dword_b1 (x : BitVec 128) {e : Nat} (he : e < 4) :
    dword (shufDwords x 0xB1) e = dword x (if e % 2 = 0 then e + 1 else e - 1) := by
  rw [dword_shufDwords _ _ he]
  rcases cases4 he with rfl | rfl | rfl | rfl <;> rfl

theorem zsseR_ok (t : State) :
    WP isa (.block [.xop (.pshufd .xmm13 .xmm13 0xB1), .xop (.pshufd .xmm12 .xmm13 0xF5)]) t fun t' =>
      (t'.xmm .xmm13 = shufDwords (t.xmm .xmm13) 0xB1 ∧
        t'.xmm .xmm12 = shufDwords (shufDwords (t.xmm .xmm13) 0xB1) 0xF5) ∧ XOnly [.xmm13, .xmm12] t t' := by
  vrun
  exact ⟨by first | trivial | simp, by xonly⟩

theorem zeta1R_ok {m : Nat} (hm : m < 16) :
    ZLoad zeta1R (1280 + 32 * m) (fun l e => zetas (128 + 8 * m + 7 - (2 * l + e + 2 * (e / 2)))) := fun s h8 h9 => by
  rw [zeta1R, wp_cons_iff]
  refine WP.mono (zld_ok (w := 160 + 4 * m) (by omega_using [hm]) (h8.trans (congrArg _ (by omega_using []))) h9)
    fun s1 ⟨t1, o1⟩ => ?_
  rw [wp_cons_iff]
  refine WP.mono (yperm1B_ok s1 t1) fun s2 ⟨t2, o2⟩ => ?_
  refine WP.mono (ylanes (by decide) (P := fun l t => t.xmm .xmm13 = shufDwords (s2.lane .xmm13 l) 0xB1 ∧
      t.xmm .xmm12 = shufDwords (shufDwords (s2.lane .xmm13 l) 0xB1) 0xF5)
    fun l _ => zsseR_ok (s2.proj l)) fun s3 ⟨l3, o3⟩ => ⟨fun l hl => ?_, ((o1.trans o2).trans o3).mono (by simp)⟩
  have e13 : s3.lane .xmm13 l = _ := (l3 l hl).1
  have e12 : s3.lane .xmm12 l = _ := (l3 l hl).2
  rw [e12, e13]
  refine ⟨fun e he => ?_, zodd_F5 _⟩
  rw [dword_b1 _ he]
  have he' : (if e % 2 = 0 then e + 1 else e - 1) = e + 1 - 2 * (e % 2) := by split <;> omega_arith
  rw [he', t2 l hl _ (by omega_using [he]), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (zetaYTab_lt _), ← zmTab_eq]
  refine (congrArg zetaYTab ?_).trans ((zetaYTab_1 (m := m) (l := 1 - l) (e := 3 - e) (by omega_using []) (by omega_using [])).trans
    (congrArg zmTab ?_))
  · omega_using [hl, he]
  · omega_using [hl, he]

end VG.Proof.MlDsa.X86_64.Arith

end

/-!
# ML-DSA on x86-64: pieces of the layers of the NTT and its inverse with `len` = 2 and 1 on AVX2 registers

Each iteration of these layers (`ybody21`, `LazyLay21.lean`) loads sixteen
coefficients, from `j`, into `ymm0` and `ymm1` (or `ymm2`), and in each lane
`l` runs `vlay2`'s or `vlay1`'s gathering (`gath2_ok`, `gath1_ok`),
butterflies and interleaving back (`scat2_ok`, `scat1_ok`) on the four
coefficients from `j + 4l` and the four from `j + 8 + 4l`, with the zetas of
their blocks in lane `l` of `ymm13`.
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Arith

open VG VG.X86_64 VG.Impl.MlDsa.X86_64.Arith
open VG.Proof.MlDsa.Arith
open VG.Proof.MlKem.X86_64 (Keep XOnly XKeep YOnly ylanes yld_ok ifp ifn sel sel_lt add_ofNat_zero GOnly
  addR_ok wp_rcxLoopY wp_cons_iff lane_setReg lane_setFlags State.setMem_ymm State.setMem_setMem q256lo q256hi
  lo4 hi4)
open VG.Impl.MlKem.X86_64 (xb xmov toY rcxLoop)
open VG.Spec.MlDsa (q n Poly Zq zetas)
open VG.Proof.MlDsa (coeffAt polyAt PolyIs)

/-! ## An iteration -/

/-- The body of the loop of the layers with `len` = 2 and 1. -/
abbrev ybody21 (r2 : XReg) (zl core : List Instr) (dz : BitVec 32) : List Instr :=
  [.vmovdquLoad .l256 .xmm0 (at_ .rdx 0)] ++ ([.vmovdquLoad .l256 r2 (at_ .rdx 32)] ++ (zl ++
    ([.alu .add .r8 (.imm dz)] ++ (toY core ++
    [.vmovdquStore .l256 (at_ .rdx 0) .xmm0, .vmovdquStore .l256 (at_ .rdx 32) .xmm1, .alu .add .rdx (.imm 64),
      .alu .sub .rcx (.imm 1)]))))

/-! ## The gatherings, the butterflies and the interleavings back of a lane -/

theorem gath2_ok (t : State) :
    WP isa (.block gath2) t fun t' => (t'.xmm .xmm0 = XBinOp.eval .punpcklqdq (t.xmm .xmm0) (t.xmm .xmm1) ∧
      t'.xmm .xmm1 = XBinOp.eval .punpckhqdq (t.xmm .xmm0) (t.xmm .xmm1)) ∧ XOnly [.xmm2, .xmm0, .xmm1] t t' := by
  simp only [gath2, xmov, xb]
  vrun [eval_movdqa]
  exact ⟨by first | trivial | simp, by xonly⟩

theorem scat2_ok (t : State) :
    WP isa (.block scat2) t fun t' => (t'.xmm .xmm0 = XBinOp.eval .punpcklqdq (t.xmm .xmm0) (t.xmm .xmm3) ∧
      t'.xmm .xmm1 = XBinOp.eval .punpckhqdq (t.xmm .xmm0) (t.xmm .xmm3)) ∧ XOnly [.xmm1, .xmm0] t t' := by
  simp only [scat2, xmov, xb]
  vrun [eval_movdqa]
  exact ⟨by first | trivial | simp, by xonly⟩

theorem gath1_ok (t : State) :
    WP isa (.block gath1) t fun t' =>
      (t'.xmm .xmm0 = XBinOp.eval .punpcklqdq (shufDwords (t.xmm .xmm0) 0xD8) (shufDwords (t.xmm .xmm2) 0xD8) ∧
      t'.xmm .xmm1 = XBinOp.eval .punpckhqdq (shufDwords (t.xmm .xmm0) 0xD8) (shufDwords (t.xmm .xmm2) 0xD8)) ∧
        XOnly [.xmm0, .xmm2, .xmm1] t t' := by
  simp only [gath1, xmov, xb]
  vrun [eval_movdqa]
  exact ⟨by first | trivial | simp, by xonly⟩

theorem scat1_ok (t : State) :
    WP isa (.block scat1) t fun t' => (t'.xmm .xmm0 = XBinOp.eval .punpckldq (t.xmm .xmm0) (t.xmm .xmm3) ∧
      t'.xmm .xmm1 = XBinOp.eval .punpckhdq (t.xmm .xmm0) (t.xmm .xmm3)) ∧ XOnly [.xmm1, .xmm0] t t' := by
  simp only [scat1, xmov, xb]
  vrun [eval_movdqa]
  exact ⟨by first | trivial | simp, by xonly⟩

end VG.Proof.MlDsa.X86_64.Arith
