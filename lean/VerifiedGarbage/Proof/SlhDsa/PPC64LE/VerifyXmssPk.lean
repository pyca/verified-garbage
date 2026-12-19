module

-- separate module: the WOTS+ public key and the path, which the proof of the whole function does not change

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyXmssChains
import VerifiedGarbage.Proof.SlhDsa.PPC64LE.VerifyForsMain
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# SLH-DSA on PPC64LE, `xmssPk`: the WOTS⁺ public key and the path

As AArch64's (`Proof/SlhDsa/AArch64/VerifyXmssPk.lean`). `wotsPk_ok`: the
fields of lane 0 of `B`'s address (type `WOTS_PK`), `T_len` of the chains'
ends there, copied to lane 0 of `A`'s message; `path_ok`: the `h′` heights
of the authentication path in lane 0 of `A`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.XmssPk

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)
open VG.Proof.X25519.PPC64LE (Upd Mupd Rest)
open VG.Proof.SlhDsa (adrsOf)
open VG.Proof.SlhDsa.PPC64LE.TreeBase (in_scr in_scr' disj_scr bytesAt_frame regions_scr)
open VG.Proof.SlhDsa.PPC64LE.ForsPk (wo_add wo_sub wo_and wo_xor wo_li wo_addi wo_subi wo_lsl wo_lsr wo_mov wo_mulN
  copyW bytesAt_cat FieldPost.keep TCall1 tcall1_ok ACall1 acall1_ok)

variable {p : Params}

/-- A write of 4 bytes at `a` keeps the 4 bytes at `b`, apart from it. -/
theorem keep4 {m m' : Mem} {S : Addr} {a b : Nat} (hf : Frame [⟨at' S a, 4⟩] m m') (h : a + 4 ≤ b ∨ b + 4 ≤ a)
    (ha : a + 4 ≤ 65536) (hb : b + 4 ≤ 65536) : bytesAt m' (at' S b) 4 = bytesAt m (at' S b) 4 :=
  bytesAt_frame hf (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact Offset.disjoint S (by omega) (by omega) (by omega)) (by decide)

/-- The fields lane 0 of `B`'s address. -/
def bW (p : Params) (S : Addr) : List Region :=
  [⟨at' S (Layout.laneB 0 + p.n + 16), 4⟩, ⟨at' S (Layout.laneB 0 + p.n + 20), 4⟩,
    ⟨at' S (Layout.laneB 0 + p.n + 24), 4⟩, ⟨at' S (Layout.laneB 0 + p.n + 28), 4⟩]

theorem bW_safe (hz : Sz p) {S : Addr} : ∀ r ∈ bW p S, ∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l := by
  have hn32 := hz.n32
  intro r hr
  simp only [bW, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals exact ⟨_, _, rfl, .inr (.inr ⟨0, by decide, .inr ⟨by omega, by simp only [Layout.strideB]; omega⟩⟩)⟩

/-- The fields of lane 0 of `B`'s address: type `WOTS_PK`, key pair `r20`. -/
theorem fieldsB_ok (hz : Sz p) {t : State} {S : Addr} (h19 : t.gpr .r19 = S) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr)
    (h20 : (t.gpr .r20).toNat < 2 ^ 32) {is : List Instr} {Q : State → Prop}
    (K : ∀ t', Keep [.r9] t t' → Frame (bW p S) t.mem t'.mem →
      bytesAt t'.mem (at' S (Layout.laneB 0 + p.n + 16)) 16 =
        toByte 1 4 ++ toByte (t.gpr .r20).toNat 4 ++ toByte 0 4 ++ toByte 0 4 → WP isa (.block is) t' Q) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + p.n + 16) 1 ++
      Impl.SlhDsa.PPC64LE.setFieldR .r19 (Layout.laneB 0 + p.n + 20) .r20 ++
      Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + p.n + 24) 0 ++
      Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + p.n + 28) 0 ++ is)) t Q := by
  have hn32 := hz.n32
  have eB : Layout.laneB 0 = 3728 := rfl
  simp only [List.append_assoc]
  refine Blocks.setField_ok (b := .r19) ⟨by decide, by decide⟩ (by rw [eB]; omega) (by decide)
    (by rw [h19]; exact in_scr hw (by rw [eB]; omega)) fun t₁ P₁ => ?_
  have g₁ : t₁.gpr .r19 = S := by rw [P₁.gpr .r19 (by decide), h19]
  have x20₁ : t₁.gpr .r20 = t.gpr .r20 := P₁.gpr .r20 (by decide)
  refine Blocks.setFieldR_ok (b := .r19) (r := .r20) ⟨by decide, by decide⟩ (by decide) (by rw [eB]; omega)
    (by rw [x20₁]; exact h20) (by rw [g₁, P₁.wr]; exact in_scr hw (by rw [eB]; omega)) fun t₂ P₂ => ?_
  have g₂ : t₂.gpr .r19 = S := by rw [P₂.gpr .r19 (by decide), g₁]
  refine Blocks.setField_ok (b := .r19) ⟨by decide, by decide⟩ (by rw [eB]; omega) (by decide)
    (by rw [g₂, P₂.wr, P₁.wr]; exact in_scr hw (by rw [eB]; omega)) fun t₃ P₃ => ?_
  have g₃ : t₃.gpr .r19 = S := by rw [P₃.gpr .r19 (by decide), g₂]
  refine Blocks.setField_ok (b := .r19) ⟨by decide, by decide⟩ (by rw [eB]; omega) (by decide)
    (by rw [g₃, P₃.wr, P₂.wr, P₁.wr]; exact in_scr hw (by rw [eB]; omega)) fun t₄ P₄ => ?_
  have b₁ := P₁.bytes; have f₁ := P₁.frame
  have b₂ := P₂.bytes; have f₂ := P₂.frame
  have b₃ := P₃.bytes; have f₃ := P₃.frame
  have b₄ := P₄.bytes; have f₄ := P₄.frame
  rw [h19] at b₁ f₁
  rw [g₁, x20₁] at b₂
  rw [g₁] at f₂
  rw [g₂] at b₃ f₃
  rw [g₃] at b₄ f₄
  refine K t₄ (((FieldPost.keep P₁).trans (FieldPost.keep P₂)).trans
      ((FieldPost.keep P₃).trans (FieldPost.keep P₄)))
    (((f₁.mono (by simp [bW])).trans (f₂.mono (by simp [bW]))).trans ((f₃.mono (by simp [bW])).trans
      (f₄.mono (by simp [bW])))) ?_
  rw [show (16 : Nat) = 4 + (4 + (4 + 4)) from rfl]
  simp only [bytesAt_cat]
  rw [show Layout.laneB 0 + p.n + 16 + 4 = Layout.laneB 0 + p.n + 20 by omega,
    show Layout.laneB 0 + p.n + 20 + 4 = Layout.laneB 0 + p.n + 24 by omega,
    show Layout.laneB 0 + p.n + 24 + 4 = Layout.laneB 0 + p.n + 28 by omega]
  rw [keep4 (S := S) f₄ (by omega) (by rw [eB]; omega) (by rw [eB]; omega),
    keep4 (S := S) f₃ (by omega) (by rw [eB]; omega) (by rw [eB]; omega),
    keep4 (S := S) f₂ (by omega) (by rw [eB]; omega) (by rw [eB]; omega), b₁,
    keep4 (S := S) f₄ (by omega) (by rw [eB]; omega) (by rw [eB]; omega),
    keep4 (S := S) f₃ (by omega) (by rw [eB]; omega) (by rw [eB]; omega), b₂,
    keep4 (S := S) f₄ (by omega) (by rw [eB]; omega) (by rw [eB]; omega), b₃, b₄]
  simp only [List.append_assoc]

/-- A call of `thash1` on the lanes `B`, with messages of `n + 32 + len·n` bytes. -/
abbrev BCall (p : Params) (S : Addr) (t t' : State) : Prop :=
  TCall1 p S Layout.oB Layout.strideB (p.n + 32 + p.len * p.n) t t'

theorem bcall_ok (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String) {t : State} {S : Addr}
    (h19 : t.gpr .r19 = S) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr) (hfit : S.toNat + 65536 ≤ 2 ^ 64)
    (hsp : t4Stack ≤ t.sp.toNat) (hstk : (below t.sp t4Stack).Disjoint ⟨S, 65536⟩) {Q : State → Prop}
    (K : ∀ t', BCall p S t t' → Q t') :
    WP isa (Impl.SlhDsa.PPC64LE.thashCall ⟨p.n, p.len⟩ name T.t1 Layout.oB Layout.strideB
      (p.n + 32 + p.len * p.n)) t Q := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  have hL := hz.len
  have hln : p.len * p.n = 2 * p.n * p.n + 3 * p.n := by rw [hL, Nat.add_mul]
  have hnn : 2 * p.n * p.n + 3 * p.n ≤ 2 * 32 * 32 + 3 * 32 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn32) hn32; omega
  have hm8 : p.len * p.n % 8 = 0 := by rw [Nat.mul_mod, hn8, Nat.mul_zero, Nat.zero_mod]
  exact tcall1_ok hz T name (.inr ⟨rfl, rfl⟩) (by omega) (by omega) (by omega)
    hz.fok.lenT h19 hw hfit hsp hstk K

theorem BCall.out0 {S : Addr} {t t' : State} (h : BCall p S t t')
    (ht : (famOf p).Tab (bytesAt t.mem (at' S Layout.oB) p.n) t.mem S) :
    bytesAt t'.mem (at' S (Layout.laneB 0 + p.n + 32)) p.n =
      (famOf p).th (bytesAt t.mem (at' S (Layout.laneB 0)) p.n)
        (bytesAt t.mem (at' S (Layout.laneB 0)) (p.n + 32 + p.len * p.n)) p.n := by
  have := h.out ht
  rw [show Layout.oB = Layout.laneB 0 from rfl] at this
  exact this

theorem t4chB_safe (hz : Sz p) {S sp : Addr} : ∀ r ∈ Wots4.t4ch p.n S Layout.oB Layout.strideB sp,
    (∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l) ∨ r = below sp t4Stack := by
  have hn32 := hz.n32
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    have hk' := List.mem_range.mp hk
    exact .inl ⟨_, _, rfl, .inr (.inr ⟨k, hk', .inr ⟨by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega,
      by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega⟩⟩)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl ⟨0, workUsed, by simp [at'], .inl (by omega)⟩
    · exact .inr rfl

theorem flatMap_range_congr {f g : Nat → List Byte} : ∀ {K : Nat}, (∀ i < K, f i = g i) →
    (List.range K).flatMap f = (List.range K).flatMap g
  | 0, _ => rfl
  | K + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, flatMap_range_congr fun i hi => h i (by omega),
      List.flatMap_singleton, List.flatMap_singleton, h K (by omega)]

/-- The WOTS⁺ public key, from the chains' ends, in lane 0 of `A`'s message. -/
theorem wotsPk_ok (hz : Sz p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (ht1 : f.t1 = T.t1)
    {σ t : State} {S sig : Addr} {pk a : List Byte} {D : List Nat}
    (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) (hidx : (σ.gpr .r4).toNat < 2 ^ 32)
    (hx : XK p σ S sig pk a D t)
    (hE : ∀ c < p.len, bytesAt t.mem (at' S (endAt p c)) p.n = chainEnd p σ sig pk a D c) :
    WP isa (Impl.SlhDsa.PPC64LE.Verify.wotsPk p f) t fun t' => XK p σ S sig pk a D t' ∧
      bytesAt t'.mem (at' S (Layout.laneA 0 + p.n + 32)) p.n =
        (famOf p).th pk (pk ++ adrsOf a 1 (σ.gpr .r4).toNat 0 0 ++
          (List.range p.len).flatMap (chainEnd p σ sig pk a D)) p.n := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  have hL := hz.len
  have eB : Layout.laneB 0 = 3728 := rfl
  have eA : Layout.laneA 0 = 3216 := rfl
  have hfit : S.toNat + 65536 ≤ 2 ^ 64 := by have := hR.scr_fit; simpa [scratchLen] using this
  have hwS : (⟨S, 65536⟩ : Region) ∈ t.wr := by rw [hx.wr]; exact regions_scr hR
  have hln : p.len * p.n = 2 * p.n * p.n + 3 * p.n := by rw [hL, Nat.add_mul]
  have hnn : 2 * p.n * p.n + 3 * p.n ≤ 2 * 32 * 32 + 3 * 32 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn32) hn32; omega
  have h8n : 8 * (p.n / 8) = p.n := by omega
  unfold Impl.SlhDsa.PPC64LE.Verify.wotsPk
  simp only [Impl.SlhDsa.PPC64LE.Shake.layout, Layout.adrsOff, Layout.msgOff]
  refine WP.seq ?_
  rw [← List.append_nil (Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneB 0 + _ + 28) 0)]
  refine fieldsB_ok hz hx.r19 hwS (by rw [hx.r20]; exact hidx) fun t₁ k₁ f₁ b₁ => WP.block_nil ?_
  have X₁ : XK p σ S sig pk a D t₁ := XK.step hz hx (by decide) k₁ f₁ (bW_safe hz)
  rw [hx.r20] at b₁
  have hE₁ : bytesAt t₁.mem (at' S (Layout.laneB 0 + p.n + 32)) (p.len * p.n) =
      (List.range p.len).flatMap (chainEnd p σ sig pk a D) := by
    rw [bytesAt_frame f₁ (fun r hr => by
      simp only [bW, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      all_goals exact Offset.disjoint S (by omega) (by rw [eB]; omega) (by rw [eB]; omega)) (by omega),
      ForsPk.bytesAt_flat]
    exact flatMap_range_congr fun c hc => hE c hc
  rw [ht1]
  refine WP.seq (bcall_ok hz T f.t1name X₁.r19 (by rw [X₁.wr]; exact regions_scr hR) hfit
    X₁.spLe X₁.stkS fun t₂ hc => ?_)
  have X₂ : XK p σ S sig pk a D t₂ := XK.call hz X₁ hc.rd hc.wr hc.sp hc.cs hc.frame (t4chB_safe hz)
  rw [← List.append_nil (Impl.SlhDsa.PPC64LE.copyWords _ _ _ _ _)]
  have hw₂ : (⟨S, 65536⟩ : Region) ∈ t₂.wr := by rw [X₂.wr]; exact regions_scr hR
  refine copyW (t := .r19) (sr := .r19) (d₂ := Layout.laneA 0 + (p.n + 32)) (d₁ := Layout.laneB 0 + (p.n + 32))
    (w := p.n / 8) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by rw [eB]; omega) (by rw [eA]; omega)
    (by rw [X₂.r19, h8n]; exact in_scr' hw₂ (by rw [eB]; omega))
    (by rw [X₂.r19, h8n]; exact in_scr hw₂ (by rw [eA]; omega))
    (by rw [X₂.r19, h8n]; exact Offset.disjoint S (by rw [eA, eB]; omega) (by rw [eA]; omega) (by rw [eB]; omega))
    (by rw [eB]; omega) (by rw [eA]; omega)
    fun t₃ k₃ f₃ b₃ => WP.block_nil ⟨XK.step hz X₂ (by decide) k₃ f₃ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, _, by rw [X₂.r19], .inr (.inr ⟨0, by decide, .inl ⟨by omega, by
        simp only [Layout.strideA]; omega⟩⟩)⟩), ?_⟩
  rw [X₂.r19, h8n, show Layout.laneA 0 + (p.n + 32) = Layout.laneA 0 + p.n + 32 by omega,
    show Layout.laneB 0 + (p.n + 32) = Layout.laneB 0 + p.n + 32 by omega] at b₃
  rw [b₃, hc.out0 (X₁.env.tabAt (o := Layout.oB) (.inr rfl)), X₁.env.seedB 0 (by decide)]
  refine congrArg (fun x => (famOf p).th pk x p.n) ?_
  rw [show p.n + 32 + p.len * p.n = p.n + (16 + (16 + p.len * p.n)) by omega]
  simp only [bytesAt_cat]
  rw [X₁.env.seedB 0 (by decide), X₁.env.adrsB 0 (by decide), b₁,
    show Layout.laneB 0 + p.n + 16 + 16 = Layout.laneB 0 + p.n + 32 by omega, hE₁]
  simp only [adrsOf, List.append_assoc]

/-! ## The path -/

theorem bit_eq (q : Nat) : (BitVec.ofNat 64 (q % 2) == 0) = decide (q % 2 = 0) := by
  rcases Nat.mod_two_eq_zero_or_one q with h | h <;> rw [h] <;> decide

/-- Node `z` of the authentication path. -/
theorem chunk_auth (m : Mem) (sig : Addr) {z : Nat} (h : p.len * p.n + p.n * z + p.n ≤ p.xmssSigLen) :
    chunk ((bytesAt m sig p.xmssSigLen).drop (p.len * p.n)) p.n z =
      bytesAt m (sig + BitVec.ofNat 64 (p.len * p.n + p.n * z)) p.n := by
  simp only [chunk, List.drop_drop]
  exact ForsPk.drop_take_bytes m sig (by omega)

/-- The fields lane 0 of `A`'s address. -/
def aF (p : Params) (S : Addr) : List Region :=
  [⟨at' S (Layout.laneA 0 + p.n + 16), 4⟩, ⟨at' S (Layout.laneA 0 + p.n + 20), 4⟩,
    ⟨at' S (Layout.laneA 0 + p.n + 24), 4⟩, ⟨at' S (Layout.laneA 0 + p.n + 28), 4⟩]

theorem aF_safe (hz : Sz p) {S : Addr} : ∀ r ∈ aF p S, ∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l := by
  have hn32 := hz.n32
  intro r hr
  simp only [aF, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals exact ⟨_, _, rfl, .inr (.inr ⟨0, by decide, .inl ⟨by omega, by simp only [Layout.strideA]; omega⟩⟩)⟩

/-- The fields of lane 0 of `A`'s address for height `z + 1` (type `TREE`,
index `r26 / 2`). -/
theorem fieldsA_ok (hz : Sz p) {t : State} {S : Addr} (h19 : t.gpr .r19 = S) (hw : (⟨S, 65536⟩ : Region) ∈ t.wr)
    {z q : Nat} (h25 : t.gpr .r25 = BitVec.ofNat 64 z) (hz32 : z + 1 < 2 ^ 32) (h26 : t.gpr .r26 = BitVec.ofNat 64 q)
    (hq : q < 2 ^ 32) {is : List Instr} {Q : State → Prop}
    (K : ∀ t', Keep [.r9, .r10, .r26] t t' → Frame (aF p S) t.mem t'.mem → t'.gpr .r26 = BitVec.ofNat 64 (q / 2) →
      bytesAt t'.mem (at' S (Layout.laneA 0 + p.n + 16)) 16 =
        toByte 2 4 ++ toByte 0 4 ++ toByte (z + 1) 4 ++ toByte (q / 2) 4 → WP isa (.block is) t' Q) :
    WP isa (.block (Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneA 0 + p.n + 16) 2 ++
      Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneA 0 + p.n + 20) 0 ++
      ([.addi .r10 .r25 1] : List Instr) ++ Impl.SlhDsa.PPC64LE.setFieldR .r19 (Layout.laneA 0 + p.n + 24) .r10 ++
      ([.lsr .d .r26 .r26 1] : List Instr) ++
      Impl.SlhDsa.PPC64LE.setFieldR .r19 (Layout.laneA 0 + p.n + 28) .r26 ++ is)) t Q := by
  have hn32 := hz.n32
  have eA : Layout.laneA 0 = 3216 := rfl
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine Blocks.setField_ok (b := .r19) ⟨by decide, by decide⟩ (by rw [eA]; omega) (by decide)
    (by rw [h19]; exact in_scr hw (by rw [eA]; omega)) fun t₁ P₁ => ?_
  have g₁ : t₁.gpr .r19 = S := by rw [P₁.gpr .r19 (by decide), h19]
  refine Blocks.setField_ok (b := .r19) ⟨by decide, by decide⟩ (by rw [eA]; omega) (by decide)
    (by rw [g₁, P₁.wr]; exact in_scr hw (by rw [eA]; omega)) fun t₂ P₂ => ?_
  have g₂ : t₂.gpr .r19 = S := by rw [P₂.gpr .r19 (by decide), g₁]
  refine wo_addi (by decide) (by decide) fun t₃ o₃ e₃ => ?_
  have g₃ : t₃.gpr .r19 = S := by rw [o₃.vg .r19, g₂]
  have x10₃ : t₃.gpr .r10 = BitVec.ofNat 64 (z + 1) := by
    rw [e₃, P₂.gpr .r25 (by decide), P₁.gpr .r25 (by decide), h25, BitVec.ofNat_add]
  have hz1 : (t₃.gpr .r10).toNat = z + 1 := by rw [x10₃, BitVec.toNat_ofNat]; omega
  refine Blocks.setFieldR_ok (b := .r19) (r := .r10) ⟨by decide, by decide⟩ (by decide) (by rw [eA]; omega)
    (by rw [hz1]; exact hz32) (by rw [g₃, o₃.wr, P₂.wr, P₁.wr]; exact in_scr hw (by rw [eA]; omega))
    fun t₄ P₄ => ?_
  refine wo_lsr (by decide) fun t₅ o₅ e₅ => ?_
  have g₅ : t₅.gpr .r19 = S := by rw [o₅.vg .r19, P₄.gpr .r19 (by decide), g₃]
  have x26₅ : t₅.gpr .r26 = BitVec.ofNat 64 (q / 2) := by
    rw [e₅, P₄.gpr .r26 (by decide), o₃.vg .r26, P₂.gpr .r26 (by decide), P₁.gpr .r26 (by decide), h26,
      ForsPk.shr1 q (by omega)]
  have hq2 : (t₅.gpr .r26).toNat = q / 2 := by rw [x26₅, BitVec.toNat_ofNat]; omega
  refine Blocks.setFieldR_ok (b := .r19) (r := .r26) ⟨by decide, by decide⟩ (by decide) (by rw [eA]; omega)
    (by rw [hq2]; omega)
    (by rw [g₅, o₅.wr, P₄.wr, o₃.wr, P₂.wr, P₁.wr]; exact in_scr hw (by rw [eA]; omega))
    fun t₆ P₆ => ?_
  have b₁ := P₁.bytes; have f₁ := P₁.frame
  have b₂ := P₂.bytes; have f₂ := P₂.frame
  have b₄ := P₄.bytes; have f₄ := P₄.frame
  have b₆ := P₆.bytes; have f₆ := P₆.frame
  rw [h19] at b₁ f₁
  rw [g₁] at b₂ f₂
  rw [g₃, hz1] at b₄
  rw [g₃] at f₄
  rw [g₅, hq2] at b₆
  rw [g₅] at f₆
  rw [o₅.mem] at f₆
  rw [o₃.mem] at f₄
  refine K t₆ ((((FieldPost.keep P₁).vcat (FieldPost.keep P₂)).vcat ((o₃.keep.vcat (FieldPost.keep P₄)).vcat
      (o₅.keep.vcat (FieldPost.keep P₆)))).mono (by decide))
    (((f₁.mono (by simp [aF])).trans (f₂.mono (by simp [aF]))).trans ((f₄.mono (by simp [aF])).trans
      (f₆.mono (by simp [aF])))) (by rw [P₆.gpr .r26 (by decide), x26₅]) ?_
  rw [show (16 : Nat) = 4 + (4 + (4 + 4)) from rfl]
  simp only [bytesAt_cat]
  rw [show Layout.laneA 0 + p.n + 16 + 4 = Layout.laneA 0 + p.n + 20 by omega,
    show Layout.laneA 0 + p.n + 20 + 4 = Layout.laneA 0 + p.n + 24 by omega,
    show Layout.laneA 0 + p.n + 24 + 4 = Layout.laneA 0 + p.n + 28 by omega]
  rw [keep4 (S := S) f₆ (by omega) (by rw [eA]; omega) (by rw [eA]; omega),
    keep4 (S := S) f₄ (by omega) (by rw [eA]; omega) (by rw [eA]; omega),
    keep4 (S := S) f₂ (by omega) (by rw [eA]; omega) (by rw [eA]; omega), b₁,
    keep4 (S := S) f₆ (by omega) (by rw [eA]; omega) (by rw [eA]; omega),
    keep4 (S := S) f₄ (by omega) (by rw [eA]; omega) (by rw [eA]; omega), b₂,
    keep4 (S := S) f₆ (by omega) (by rw [eA]; omega) (by rw [eA]; omega), b₄, b₆]
  simp only [List.append_assoc]

/-- The authentication path of the signature at `sig`. -/
abbrev auth (p : Params) (σ : State) (sig : Addr) : List Byte := (bytesAt σ.mem sig p.xmssSigLen).drop (p.len * p.n)

/-- Before height `z` of the path, from the WOTS⁺ public key `node0`. -/
structure PI (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (node0 : List Byte) (z : Nat)
    (t : State) : Prop where
  xk : XK p σ S sig pk a D t
  r25 : t.gpr .r25 = BitVec.ofNat 64 z
  r26 : t.gpr .r26 = BitVec.ofNat 64 ((σ.gpr .r4).toNat / 2 ^ z)
  node : bytesAt t.mem (at' S (Layout.laneA 0 + p.n + 32)) p.n =
    path p pk a 2 0 (σ.gpr .r4).toNat (auth p σ sig) z node0

/-- After the first block of height `z`: `r12` the path's node `z`, `r9` bit `z` of `idx`. -/
structure P1 (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (node0 : List Byte) (z : Nat)
    (t : State) : Prop where
  xk : XK p σ S sig pk a D t
  r12 : t.gpr .r12 = sig + BitVec.ofNat 64 (p.len * p.n + p.n * z)
  r9 : t.gpr .r9 = BitVec.ofNat 64 ((σ.gpr .r4).toNat / 2 ^ z % 2)
  r25 : t.gpr .r25 = BitVec.ofNat 64 z
  r26 : t.gpr .r26 = BitVec.ofNat 64 ((σ.gpr .r4).toNat / 2 ^ z)
  node : bytesAt t.mem (at' S (Layout.laneA 0 + p.n + 32)) p.n =
    path p pk a 2 0 (σ.gpr .r4).toNat (auth p σ sig) z node0

/-- After the branch of height `z`: the message of lane 0 of `A`. -/
structure P2 (p : Params) (σ : State) (S sig : Addr) (pk a : List Byte) (D : List Nat) (node0 : List Byte) (z : Nat)
    (u : State) : Prop where
  xk : XK p σ S sig pk a D u
  r25 : u.gpr .r25 = BitVec.ofNat 64 z
  r26 : u.gpr .r26 = BitVec.ofNat 64 ((σ.gpr .r4).toNat / 2 ^ z)
  msg : bytesAt u.mem (at' S (Layout.laneA 0 + p.n + 32)) (p.n + p.n) =
    (if (σ.gpr .r4).toNat / 2 ^ z % 2 = 0 then
      path p pk a 2 0 (σ.gpr .r4).toNat (auth p σ sig) z node0 ++ chunk (auth p σ sig) p.n z
    else chunk (auth p σ sig) p.n z ++ path p pk a 2 0 (σ.gpr .r4).toNat (auth p σ sig) z node0)

theorem auth_le {z : Nat} (hzh : z < p.hp) : p.len * p.n + p.n * z + p.n ≤ p.xmssSigLen := by
  rw [xmssSigLen_eq', Nat.mul_comm p.n z]
  have := Nat.mul_le_mul_right p.n (show z + 1 ≤ p.hp by omega); rw [Nat.succ_mul] at this; omega

/-- The first block of height `z`. -/
theorem pathB1_ok (hz : Sz p)
    {σ : State} {S sig : Addr} {pk a : List Byte} {D : List Nat} {node0 : List Byte} {z : Nat} {t : State} (hI : PI p σ S sig pk a D node0 z t) :
    WP isa (.block ([Impl.SlhDsa.PPC64LE.Thash4.mov .r12 .r25] ++ Impl.SlhDsa.PPC64LE.mulN p.n .r12 .r8 ++
      ([.add .r12 .r12 .r21, .addi .r12 .r12 (p.len * p.n), .li .r9 1, .logic .and .r9 .r26 .r9] : List Instr)))
      t (P1 p σ S sig pk a D node0 z) := by
  have hn32 := hz.n32
  have hL := hz.len
  have hln : p.len * p.n = 2 * p.n * p.n + 3 * p.n := by rw [hL, Nat.add_mul]
  have hnn : 2 * p.n * p.n + 3 * p.n ≤ 2 * 32 * 32 + 3 * 32 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn32) hn32; omega
  obtain ⟨q, eq⟩ : ∃ q, (σ.gpr .r4).toNat / 2 ^ z = q := ⟨_, rfl⟩
  have x26 := hI.r26
  rw [eq] at x26
  simp only [List.cons_append, List.nil_append]
  refine wo_mov (by decide) fun t₁ o₁ e₁ => ?_
  rw [hI.r25] at e₁
  refine wo_mulN hz.nv (r := .r12) (tmp := .r8) (by decide) e₁ fun t₂ o₂ e₂ => wo_add fun t₃ o₃ e₃ =>
    wo_addi (by decide) (by omega) fun t₄ o₄ e₄ => wo_li (by decide) fun t₅ o₅ e₅ => wo_and fun t₆ o₆ e₆ =>
      WP.block_nil ?_
  have O6 : Only [.r12, .r8, .r9] t t₆ :=
    (o₁.vcat (o₂.vcat (o₃.vcat (o₄.vcat (o₅.vcat o₆))))).mono (by decide)
  have e12 : t₆.gpr .r12 = sig + BitVec.ofNat 64 (p.len * p.n + p.n * z) := by
    rw [o₆.vg .r12, o₅.vg .r12, e₄, e₃, e₂, o₂.vg .r21, o₁.vg .r21, hI.xk.r21, BitVec.add_comm _ sig,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_comm z, Nat.add_comm (p.n * z)]
  have e9 : t₆.gpr .r9 = BitVec.ofNat 64 (q % 2) := by
    rw [e₆, e₅, o₅.vg .r26, o₄.vg .r26, o₃.vg .r26, o₂.vg .r26, o₁.vg .r26, x26, ForsPk.and1]
  exact ⟨XK.regs hz hI.xk (by decide) O6.keep O6.mem, e12, by rw [e9, eq], by rw [O6.vg .r25, hI.r25],
    by rw [O6.vg .r26, x26, eq], by rw [O6.mem, hI.node]⟩

/-- The branch of height `z`: the node and the path's node `z`, in the order bit `z` says. -/
theorem pathIte_ok (hz : Sz p)
    {σ : State} {S sig : Addr} {pk a : List Byte} {D : List Nat} {node0 : List Byte}
    (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) (hidx : (σ.gpr .r4).toNat < 2 ^ 32) {z : Nat}
    (hzh : z < p.hp) {t₆ : State} (hP : P1 p σ S sig pk a D node0 z t₆) :
    WP isa (.ite (.zero .d .r9)
      (.block (Impl.SlhDsa.PPC64LE.copyWords .r19 (Layout.laneA 0 + (p.n + 32) + p.n) .r12 0 (p.n / 8)))
      (.block (Impl.SlhDsa.PPC64LE.copyWords .r19 (Layout.laneA 0 + (p.n + 32) + p.n) .r19
          (Layout.laneA 0 + (p.n + 32)) (p.n / 8) ++
        Impl.SlhDsa.PPC64LE.copyWords .r19 (Layout.laneA 0 + (p.n + 32)) .r12 0 (p.n / 8)))) t₆
      (P2 p σ S sig pk a D node0 z) := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  have hL := hz.len
  have eA : Layout.laneA 0 = 3216 := rfl
  have h8n : 8 * (p.n / 8) = p.n := by omega
  have hln : p.len * p.n = 2 * p.n * p.n + 3 * p.n := by rw [hL, Nat.add_mul]
  have hnn : 2 * p.n * p.n + 3 * p.n ≤ 2 * 32 * 32 + 3 * 32 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn32) hn32; omega
  have hzn := auth_le hzh
  have X₆ := hP.xk
  have hLI := X₆.laneIn hR hidx
  have hz64 : p.len * p.n + p.n * z < 2 ^ 64 := by have := hLI.slen; have := hz.n16; omega
  obtain ⟨q, eq⟩ : ∃ q, (σ.gpr .r4).toNat / 2 ^ z = q := ⟨_, rfl⟩
  have e12 := hP.r12
  have e9 : t₆.gpr .r9 = BitVec.ofNat 64 (q % 2) := by rw [hP.r9, eq]
  have hw₆ : (⟨S, 65536⟩ : Region) ∈ t₆.wr := by rw [X₆.wr]; exact regions_scr hR
  have dS : ∀ {o : Nat}, o + p.n ≤ 65536 →
      Region.Disjoint ⟨at' S o, p.n⟩ ⟨sig + BitVec.ofNat 64 (p.len * p.n + p.n * z), p.n⟩ := fun h =>
    (hLI.dsig.symm.sub_left (Offset.sub_base S h)).sub_right (Offset.sub_base sig hzn)
  obtain ⟨nd, end_⟩ : ∃ nd, path p pk a 2 0 (σ.gpr .r4).toNat (auth p σ sig) z node0 = nd := ⟨_, rfl⟩
  have hau : chunk (auth p σ sig) p.n z = bytesAt σ.mem (sig + BitVec.ofNat 64 (p.len * p.n + p.n * z)) p.n :=
    chunk_auth σ.mem sig hzn
  have hau₆ : bytesAt t₆.mem (sig + BitVec.ofNat 64 (p.len * p.n + p.n * z)) p.n = chunk (auth p σ sig) p.n z := by
    rw [X₆.sigB hz hR hzn, hau]
  have nd₆ : bytesAt t₆.mem (at' S (Layout.laneA 0 + p.n + 32)) p.n = nd := by rw [hP.node, end_]
  have hsafe : ∀ {o : Nat}, Layout.laneA 0 + p.n + 16 ≤ o → o + p.n ≤ Layout.laneA 0 + Layout.strideA →
      ∀ r ∈ [(⟨at' S o, p.n⟩ : Region)], ∃ o l, r = ⟨at' S o, l⟩ ∧ Safe p o l := fun h₁ h₂ r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, _, rfl, .inr (.inr ⟨0, by decide, .inl ⟨h₁, h₂⟩⟩)⟩
  refine WP.mono (Q := fun (u : State) => XK p σ S sig pk a D u ∧ u.gpr .r25 = BitVec.ofNat 64 z ∧
      u.gpr .r26 = BitVec.ofNat 64 q ∧ bytesAt u.mem (at' S (Layout.laneA 0 + p.n + 32)) (p.n + p.n) =
        (if q % 2 = 0 then nd ++ chunk (auth p σ sig) p.n z else chunk (auth p σ sig) p.n z ++ nd)) ?_
    fun u ⟨X, h25, h26, hm⟩ => ⟨X, h25, by rw [h26, eq], by rw [hm, eq, end_]⟩
  have k25 : t₆.gpr .r25 = BitVec.ofNat 64 z := hP.r25
  have k26 : t₆.gpr .r26 = BitVec.ofNat 64 q := by rw [hP.r26, eq]
  refine WP.ite _ (eval_zero _ _) (fun hb => ?_) (fun hb => ?_)
  · rw [e9, bit_eq] at hb
    have h0 : q % 2 = 0 := of_decide_eq_true hb
    rw [← List.append_nil (Impl.SlhDsa.PPC64LE.copyWords _ _ _ _ _)]
    refine copyW (t := .r19) (sr := .r12) (d₂ := Layout.laneA 0 + (p.n + 32) + p.n) (d₁ := 0) (w := p.n / 8)
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide) (by rw [eA]; omega)
      (by rw [e12, BitVec.add_zero, h8n]
          exact ⟨_, List.mem_append_left _ hLI.insig, Offset.contains_base sig hzn hz64⟩)
      (by rw [X₆.r19, h8n]; exact in_scr hw₆ (by rw [eA]; omega))
      (by rw [X₆.r19, e12, BitVec.add_zero, h8n]; exact dS (by rw [eA]; omega)) (by omega) (by rw [eA]; omega)
      fun t₇ k₇ f₇ b₇ => WP.block_nil ?_
    rw [X₆.r19, h8n] at f₇ b₇
    rw [e12, BitVec.add_zero, hau₆] at b₇
    refine ⟨XK.step hz X₆ (by decide) k₇ f₇ (hsafe (by omega) (by simp only [Layout.strideA]; omega)),
      by rw [k₇.vg .r25, k25], by rw [k₇.vg .r26, k26], ?_⟩
    simp only [h0, ↓reduceIte]
    rw [bytesAt_cat, show Layout.laneA 0 + p.n + 32 + p.n = Layout.laneA 0 + (p.n + 32) + p.n
      by omega, b₇, bytesAt_frame f₇ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint S (by omega) (by rw [eA]; omega) (by rw [eA]; omega)) (by omega), nd₆]
  · rw [e9, bit_eq] at hb
    have h1 : ¬ q % 2 = 0 := of_decide_eq_false hb
    refine copyW (t := .r19) (sr := .r19) (d₂ := Layout.laneA 0 + (p.n + 32) + p.n)
      (d₁ := Layout.laneA 0 + (p.n + 32)) (w := p.n / 8)
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by rw [eA]; omega) (by rw [eA]; omega)
      (by rw [X₆.r19, h8n]; exact in_scr' hw₆ (by rw [eA]; omega))
      (by rw [X₆.r19, h8n]; exact in_scr hw₆ (by rw [eA]; omega))
      (by rw [X₆.r19, h8n]; exact Offset.disjoint S (by omega) (by rw [eA]; omega) (by rw [eA]; omega))
      (by rw [eA]; omega) (by rw [eA]; omega) fun t₇ k₇ f₇ b₇ => ?_
    rw [X₆.r19, h8n] at f₇ b₇
    have X₇ : XK p σ S sig pk a D t₇ :=
      XK.step hz X₆ (by decide) k₇ f₇ (hsafe (by omega) (by simp only [Layout.strideA]; omega))
    have hw₇ : (⟨S, 65536⟩ : Region) ∈ t₇.wr := by rw [k₇.wr]; exact hw₆
    have e12₇ : t₇.gpr .r12 = sig + BitVec.ofNat 64 (p.len * p.n + p.n * z) := by rw [k₇.vg .r12, e12]
    have hau₇ : bytesAt t₇.mem (sig + BitVec.ofNat 64 (p.len * p.n + p.n * z)) p.n = chunk (auth p σ sig) p.n z := by
      rw [X₇.sigB hz hR hzn, hau]
    rw [← List.append_nil (Impl.SlhDsa.PPC64LE.copyWords .r19 _ .r12 _ _)]
    refine copyW (t := .r19) (sr := .r12) (d₂ := Layout.laneA 0 + (p.n + 32)) (d₁ := 0) (w := p.n / 8)
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ (by decide) (by rw [eA]; omega)
      (by rw [e12₇, BitVec.add_zero, h8n, k₇.rd]
          exact ⟨_, List.mem_append_left _ hLI.insig, Offset.contains_base sig hzn hz64⟩)
      (by rw [X₇.r19, h8n]; exact in_scr hw₇ (by rw [eA]; omega))
      (by rw [X₇.r19, e12₇, BitVec.add_zero, h8n]; exact dS (by rw [eA]; omega)) (by omega) (by rw [eA]; omega)
      fun t₈ k₈ f₈ b₈ => WP.block_nil ?_
    rw [X₇.r19, h8n] at f₈ b₈
    rw [e12₇, BitVec.add_zero, hau₇] at b₈
    refine ⟨XK.step hz X₇ (by decide) k₈ f₈ (hsafe (by omega) (by simp only [Layout.strideA]; omega)),
      by rw [k₈.vg .r25, k₇.vg .r25, k25], by rw [k₈.vg .r26, k₇.vg .r26, k26], ?_⟩
    simp only [h1, ↓reduceIte]
    rw [bytesAt_cat, show Layout.laneA 0 + p.n + 32 + p.n = Layout.laneA 0 + (p.n + 32) + p.n
      by omega, show Layout.laneA 0 + p.n + 32 = Layout.laneA 0 + (p.n + 32) by omega, b₈,
      bytesAt_frame f₈ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint S (by omega) (by rw [eA]; omega) (by rw [eA]; omega)) (by omega), b₇,
      show Layout.laneA 0 + (p.n + 32) = Layout.laneA 0 + p.n + 32 by omega, nd₆]

/-- The address, the hash and the counter of height `z`. -/
theorem pathTail_ok (hz : Sz p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (ht1 : f.t1 = T.t1)
    {σ : State} {S sig : Addr} {pk a : List Byte} {D : List Nat} {node0 : List Byte}
    (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) (hidx : (σ.gpr .r4).toNat < 2 ^ 32) {z : Nat}
    (hzh : z < p.hp) (hh : p.hp < 4096) (h6 : σ.gpr .r6 = BitVec.ofNat 64 p.hp) {u : State}
    (hP : P2 p σ S sig pk a D node0 z u) :
    WP isa (.seq (.block (Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneA 0 + p.n + 16) 2 ++
      Impl.SlhDsa.PPC64LE.setField .r19 (Layout.laneA 0 + p.n + 20) 0 ++
      ([.addi .r10 .r25 1] : List Instr) ++ Impl.SlhDsa.PPC64LE.setFieldR .r19 (Layout.laneA 0 + p.n + 24) .r10 ++
      ([.lsr .d .r26 .r26 1] : List Instr) ++ Impl.SlhDsa.PPC64LE.setFieldR .r19 (Layout.laneA 0 + p.n + 28) .r26))
      (.seq (Impl.SlhDsa.PPC64LE.thashCall ⟨p.n, p.len⟩ f.t1name f.t1 Layout.oA Layout.strideA (3 * p.n + 32))
        (.block [.addi .r25 .r25 1, .sub .r9 .r25 .r27]))) u fun t' =>
      PI p σ S sig pk a D node0 (z + 1) t' ∧ t'.gpr .r9 = BitVec.ofNat 64 (z + 1) - BitVec.ofNat 64 p.hp := by
  have hn32 := hz.n32
  have hn8 := hz.n8
  have eA : Layout.laneA 0 = 3216 := rfl
  have hfit : S.toNat + 65536 ≤ 2 ^ 64 := by have := hR.scr_fit; simpa [scratchLen] using this
  obtain ⟨q, eq⟩ : ∃ q, (σ.gpr .r4).toNat / 2 ^ z = q := ⟨_, rfl⟩
  have hq : q < 2 ^ 32 := eq ▸ Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hidx
  obtain ⟨nd, end_⟩ : ∃ nd, path p pk a 2 0 (σ.gpr .r4).toNat (auth p σ sig) z node0 = nd := ⟨_, rfl⟩
  have X := hP.xk
  have h25 := hP.r25
  have h26 : u.gpr .r26 = BitVec.ofNat 64 q := by rw [hP.r26, eq]
  have hm : bytesAt u.mem (at' S (Layout.laneA 0 + p.n + 32)) (p.n + p.n) =
      (if q % 2 = 0 then nd ++ chunk (auth p σ sig) p.n z else chunk (auth p σ sig) p.n z ++ nd) := by
    rw [hP.msg, eq, end_]
  have hw : (⟨S, 65536⟩ : Region) ∈ u.wr := by rw [X.wr]; exact regions_scr hR
  have hq2 : q / 2 = (σ.gpr .r4).toNat / 2 ^ (z + 1) := by rw [← eq, Nat.div_div_eq_div_mul, Nat.pow_succ]
  refine WP.seq ?_
  rw [← List.append_nil (Impl.SlhDsa.PPC64LE.setFieldR .r19 _ .r26)]
  refine fieldsA_ok hz X.r19 hw h25 (by omega) h26 hq fun t₈ k₈ f₈ x26₈ b₈ => WP.block_nil ?_
  have X₈ : XK p σ S sig pk a D t₈ := XK.step hz X (by decide) k₈ f₈ (aF_safe hz)
  have hm₈ : bytesAt t₈.mem (at' S (Layout.laneA 0 + p.n + 32)) (p.n + p.n) =
      (if q % 2 = 0 then nd ++ chunk (auth p σ sig) p.n z else chunk (auth p σ sig) p.n z ++ nd) := by
    rw [bytesAt_frame f₈ (fun r hr => by
      simp only [aF, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      all_goals exact Offset.disjoint S (by omega) (by rw [eA]; omega) (by rw [eA]; omega)) (by omega), hm]
  refine WP.seq ?_
  rw [ht1]
  refine acall1_ok hz T f.t1name (len := 3 * p.n + 32) (by omega) (by omega) (by omega) hz.fok.lenH X₈.r19
    (by rw [X₈.wr]; exact regions_scr hR) hfit X₈.spLe X₈.stkS fun t₉ hc => ?_
  have X₉ : XK p σ S sig pk a D t₉ := XK.call hz X₈ hc.rd hc.wr hc.sp hc.cs hc.frame (t4ch_safe hz)
  refine wo_addi (by decide) (by decide) fun t₁₀ o₁₀ e₁₀ => wo_sub fun t₁₁ o₁₁ e₁₁ =>
    WP.block_nil ?_
  have x25₉ : t₉.gpr .r25 = BitVec.ofNat 64 z := by rw [hc.cs _ (by decide), k₈.vg .r25, h25]
  have x27₉ : t₉.gpr .r27 = BitVec.ofNat 64 p.hp := by rw [hc.cs _ (by decide), k₈.vg .r27, X.r27, h6]
  have x26₉ : t₉.gpr .r26 = BitVec.ofNat 64 ((σ.gpr .r4).toNat / 2 ^ (z + 1)) := by
    rw [hc.cs _ (by decide), x26₈, hq2]
  refine ⟨⟨XK.regs hz X₉ (by decide) ((o₁₀.vcat o₁₁).keep) (by rw [o₁₁.mem, o₁₀.mem]),
    by rw [o₁₁.vg .r25, e₁₀, x25₉, BitVec.ofNat_add],
    by rw [o₁₁.vg .r26, o₁₀.vg .r26, x26₉], ?_⟩,
    by rw [e₁₁, e₁₀, o₁₀.vg .r27, x25₉, x27₉, BitVec.ofNat_add]⟩
  rw [o₁₁.mem, o₁₀.mem, ForsPk.ACall1.outA hc (X₈.env.tabAt (o := Layout.oA) (.inl rfl)), X₈.env.seedA 0 (by decide)]
  simp only [path]
  rw [end_, ← hz.fok.tw.H _ _ _ (TreeBase.env_pk X₈.env)
    (VG.Proof.SlhDsa.adrsOf_length (TreeBase.env_a16 X₈.env) _ _ _ _), eq, ← hq2]
  refine congrArg (fun x => (famOf p).th pk x p.n) ?_
  rw [show 3 * p.n + 32 = p.n + (16 + (16 + (p.n + p.n))) by omega]
  simp only [bytesAt_cat]
  rw [bytesAt_cat] at hm₈
  rw [X₈.env.seedA 0 (by decide), X₈.env.adrsA 0 (by decide), b₈,
    show Layout.laneA 0 + p.n + 16 + 16 = Layout.laneA 0 + p.n + 32 by omega, hm₈]
  simp only [adrsOf, List.append_assoc]

/-- Height `z` of the path. -/
theorem pathBody_ok (hz : Sz p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (ht1 : f.t1 = T.t1)
    {σ : State} {S sig : Addr} {pk a : List Byte} {D : List Nat} {node0 : List Byte}
    (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) (hidx : (σ.gpr .r4).toNat < 2 ^ 32) {z : Nat}
    (hzh : z < p.hp) (hh : p.hp < 4096) (h6 : σ.gpr .r6 = BitVec.ofNat 64 p.hp) {t : State}
    (hI : PI p σ S sig pk a D node0 z t) :
    WP isa (Impl.SlhDsa.PPC64LE.Verify.pathBody p f) t fun t' =>
      PI p σ S sig pk a D node0 (z + 1) t' ∧ t'.gpr .r9 = BitVec.ofNat 64 (z + 1) - BitVec.ofNat 64 p.hp := by
  unfold Impl.SlhDsa.PPC64LE.Verify.pathBody
  simp only [Impl.SlhDsa.PPC64LE.Shake.layout, Layout.adrsOff, Layout.msgOff]
  exact WP.seq (WP.mono (pathB1_ok hz hI) fun _ h₁ => WP.seq (WP.mono (pathIte_ok hz hR hidx hzh h₁)
    fun _ h₂ => pathTail_ok hz T ht1 hR hidx hzh hh h6 h₂))

theorem sub_tab : ∀ a < 11, ∀ b < 11, (BitVec.ofNat 64 a - BitVec.ofNat 64 b != 0) = decide (a ≠ b) := by decide

/-- A pass of the path's loop, at measure `m`, from height `h′ - m`. -/
theorem path_step (hz : Sz p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (ht1 : f.t1 = T.t1)
    {σ : State} {S sig : Addr} {pk a : List Byte} {D : List Nat} {node0 : List Byte}
    (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) (hidx : (σ.gpr .r4).toNat < 2 ^ 32) (hh : p.hp ≤ 9)
    (h6 : σ.gpr .r6 = BitVec.ofNat 64 p.hp) (m : Nat) (u : State) (hI : 1 ≤ m ∧ m ≤ p.hp ∧ PI p σ S sig pk a D node0 (p.hp - m) u) :
    WP isa (Impl.SlhDsa.PPC64LE.Verify.pathBody p f) u fun u' =>
      isa.eval (.nonzero .d .r9) u' = some (decide (m ≠ 1)) ∧
      (decide (m ≠ 1) = false → PI p σ S sig pk a D node0 p.hp u') ∧
      (decide (m ≠ 1) = true → m - 1 < m ∧ (1 ≤ m - 1 ∧ m - 1 ≤ p.hp ∧ PI p σ S sig pk a D node0 (p.hp - (m - 1)) u')) := by
  obtain ⟨h1, h2, hu⟩ := hI
  refine WP.mono (pathBody_ok hz T ht1 hR hidx (by omega : p.hp - m < p.hp) (by omega) h6 hu) fun u' ⟨hs, h9⟩ =>
    ⟨?_, fun hc => ?_, fun hc => ?_⟩
  · rw [eval_nonzero, h9, sub_tab _ (by omega) _ (by omega)]
    exact congrArg some (decide_eq_decide.mpr (by omega))
  · have : m = 1 := by simpa using hc
    subst this
    rwa [show p.hp - 1 + 1 = p.hp by omega] at hs
  · have : m ≠ 1 := by simpa using hc
    exact ⟨by omega, by omega, by omega, by rwa [show p.hp - (m - 1) = p.hp - m + 1 by omega]⟩

/-- The `h′` heights of the path. -/
theorem path_ok (hz : Sz p) (T : Thash4Impl p.family p.n) {f : Impl.SlhDsa.PPC64LE.Shake.Fns} (ht1 : f.t1 = T.t1)
    {σ t : State} {S sig : Addr} {pk a : List Byte} {D : List Nat} {node0 : List Byte}
    (hR : Regions σ S [⟨sig, p.xmssSigLen⟩] ⟨S, 0⟩) (hidx : (σ.gpr .r4).toNat < 2 ^ 32)
    (hh1 : 1 ≤ p.hp) (hh : p.hp ≤ 9) (h6 : σ.gpr .r6 = BitVec.ofNat 64 p.hp) (hI : PI p σ S sig pk a D node0 0 t) :
    WP isa (.loop (Impl.SlhDsa.PPC64LE.Verify.pathBody p f) (.nonzero .d .r9)) t (PI p σ S sig pk a D node0 p.hp) :=
  TreeBase.wpLoop _ _ (path_step hz T ht1 hR hidx hh h6) p.hp ⟨hh1, Nat.le_refl _, by rw [Nat.sub_self]; exact hI⟩

end VG.Proof.SlhDsa.PPC64LE.XmssPk
