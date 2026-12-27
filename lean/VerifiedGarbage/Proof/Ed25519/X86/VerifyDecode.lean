module

public import VerifiedGarbage.Impl.Ed25519.X86.Verify
public import VerifiedGarbage.Proof.Ed25519.X86.InputSlice
public import VerifiedGarbage.Proof.Ed25519.X86.PointDecode
public import VerifiedGarbage.Proof.Ed25519.X86.PowerEnv
public import VerifiedGarbage.Proof.Ed25519.X86.RecoverParity
public import VerifiedGarbage.Proof.Ed25519.X86.WindowLoop
import VerifiedGarbage.Proof.Ed25519.Decode
import VerifiedGarbage.Proof.Ed25519.Group.Decode
import VerifiedGarbage.Proof.Ed25519.Window
import VerifiedGarbage.Proof.Ed25519.X86.CommonMemory
import VerifiedGarbage.Proof.Ed25519.X86.PrepareAdd
import VerifiedGarbage.Proof.Ed25519.X86.ScalarBaseMain
import VerifiedGarbage.Proof.Ed25519.X86.ScalarCodec
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.X86.Syms


/-! ### `Ed25519.X86.PointEqual`, which this module and modules that import it used -/

section

@[expose] public section

namespace VG.Proof.Ed25519.X86
open VG VG.X86 VG.Impl.Ed25519.X86

private theorem eqOps_eval (e : Env) :
    evalOps pointEqualOps e 8 = e 0 * e 6 ∧ evalOps pointEqualOps e 9 = e 4 * e 2 ∧
    evalOps pointEqualOps e 10 = e 1 * e 6 ∧ evalOps pointEqualOps e 11 = e 5 * e 2 := ⟨rfl, rfl, rfl, rfl⟩

/-- `esi` kept in the word `WCNT` across `fieldEqual`. -/
theorem fieldEqualKeep_ok {x : BitVec 32} {s : State} (hc : Ctx x s) (a b : Slot) :
    WP isa (.block (fieldEqualKeep a b)) s fun t => IKeep x s t ∧ wd t.mem x WCNT = s.gpr .esi ∧
      (∀ i : Slot, i ≠ 21 → env t.mem x i = env s.mem x i) ∧
      t.zf = some (decide (env s.mem x a = env s.mem x b)) := by
  rw [fieldEqualKeep]
  refine Wp.wp_stm hc.edi (hc.inW (by decide) (by decide)) fun u uu => ?_
  obtain ku : IKeep x s u := IKeep.of_wcnt hc uu
  obtain cu : Ctx x u := ku.ctx hc
  obtain eu : env u.mem x = env s.mem x := by rw [uu.mem]; exact wcnt_env hc.fit _
  obtain wu : wd u.mem x WCNT = s.gpr .esi := by rw [uu.mem]; exact wd_write_self _ _ _ _
  refine WP.mono (fieldEqualS_ok cu a b) fun t ⟨kt, et, zt⟩ => ⟨ku.trans (IKeep.of_fieldE kt), ?_,
    fun i hi => by rw [et i hi, eu], by rw [zt, eu]⟩
  rw [wcnt_field cu kt, wu]

/-- One pass of `equalStep`, with `esi = n` for `n` of 1 or 2. -/
theorem equalStep_ok {x : BitVec 32} {s : State} (hc : Ctx x s) {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 2)
    (hn : s.gpr .esi = BitVec.ofNat 32 n) :
    WP isa equalStep s fun t => IKeep x s t ∧
      (env s.mem x 8 = env s.mem x 9 → t.gpr .eax = 1 ∧ t.gpr .esi = BitVec.ofNat 32 (n - 1) ∧
        isa.eval .ne t = some (decide (n - 1 ≠ 0)) ∧
        env t.mem x 8 = env s.mem x 10 ∧ env t.mem x 9 = env s.mem x 11) ∧
      (env s.mem x 8 ≠ env s.mem x 9 → t.gpr .eax = 0 ∧ isa.eval .ne t = some false) := by
  refine WP.seq (WP.mono (fieldEqualKeep_ok hc 8 9) fun a ⟨ka, wa, ea, za⟩ => ?_)
  apply WP.ite (decide (env s.mem x 8 = env s.mem x 9)) za
  · intro heq
    obtain ca : Ctx x a := ka.ctx hc
    refine Wp.wp_ldm ca.edi (ca.inRW (by decide) (by decide)) fun a' ua' => ?_
    obtain ka' : IKeep x a a' := IKeep.of_counter ua'
    obtain ea' : env a'.mem x = env a.mem x := by rw [ua'.mem]
    rw [WP.block_append_iff]
    refine WP.mono (fieldCode_ok [.copy 8 10, .copy 9 11] (ka'.ctx ca)) fun b ⟨kb, eb⟩ => ?_
    refine Wp.wp_movi fun c u₁ => Wp.wp_subi fun t u₂ _ z₂ => WP.block_nil ?_
    have kab := (ka.trans ka').trans (IKeep.of_field kb)
    have esi_b : b.gpr .esi = BitVec.ofNat 32 n := by
      rw [kb.keep.esi, ua'.gpr]; exact wa.trans hn
    refine ⟨kab.trans ((IKeep.of_field (FieldKeep.of_mem (updKeep u₁) u₁.mem)).trans (IKeep.of_counter u₂)),
      fun _ => ⟨by rw [u₂.other _ (by decide), u₁.gpr], ?_, ?_, ?_, ?_⟩,
      fun hne => absurd (of_decide_eq_true heq) hne⟩
    · rw [u₂.gpr, u₁.other _ (by decide), esi_b, Wp.ofNat_pred h1]
    · show t.zf.map (!·) = _
      rw [z₂, u₁.other _ (by decide), esi_b, Wp.ofNat_pred h1, Wp.ofNat_beq_zero (by omega_using [h2])]
      cases h : decide (n - 1 = 0) <;> simp_all
    · rw [u₂.mem, u₁.mem, eb, ea']; exact ea 10 (by decide)
    · rw [u₂.mem, u₁.mem, eb, ea']; exact ea 11 (by decide)
  · intro hne
    refine Wp.wp_movi fun c u₁ => Wp.wp_movi fun d u₂ => Wp.wp_test fun t ft zt => WP.block_nil ?_
    refine ⟨ka.trans ((IKeep.of_field (FieldKeep.of_mem (updKeep u₁) u₁.mem)).trans
        ((IKeep.of_counter u₂).trans (IKeep.of_field (FieldKeep.of_mem ⟨by rw [ft.gpr], by rw [ft.gpr],
          by rw [ft.gpr], ft.rd, ft.wr⟩ ft.mem)))),
      fun heq => absurd heq (of_decide_eq_false hne), fun _ => ⟨?_, ?_⟩⟩
    · rw [ft.gpr, u₂.other _ (by decide), u₁.gpr]
    · show t.zf.map (!·) = _
      rw [zt, u₂.gpr]; rfl

theorem pointEqual_ok {x : BitVec 32} {s : State} (hc : Ctx x s) :
    WP isa pointEqual s fun t => IKeep x s t ∧ t.gpr .eax = signWord
      (Spec.Ed25519.pointEqual (point (env s.mem x) 0 1 2 3) (point (env s.mem x) 4 5 6 7)) := by
  have ev := eqOps_eval (env s.mem x)
  refine WP.seq (WP.seq (WP.mono (fieldCalls_ok pointEqualOps (by decide) hc) fun a ⟨ka, ea⟩ =>
    Wp.wp_movi fun b u => WP.block_nil ?_))
  have kb := ka.trans (IKeep.of_counter u)
  have cb : Ctx x b := (IKeep.of_counter u).ctx (ka.ctx hc)
  have e8 : env b.mem x 8 = env s.mem x 0 * env s.mem x 6 := by rw [u.mem, ea 8 (by decide), ev.1]
  have e9 : env b.mem x 9 = env s.mem x 4 * env s.mem x 2 := by rw [u.mem, ea 9 (by decide), ev.2.1]
  have e10 : env b.mem x 10 = env s.mem x 1 * env s.mem x 6 := by rw [u.mem, ea 10 (by decide), ev.2.2.1]
  have e11 : env b.mem x 11 = env s.mem x 5 * env s.mem x 2 := by rw [u.mem, ea 11 (by decide), ev.2.2.2]
  -- Before the first pass (`n = 2`) and the second (`n = 1`).
  let I : Nat → State → Prop := fun n t => IKeep x s t ∧ Ctx x t ∧ t.gpr .esi = BitVec.ofNat 32 n ∧
    ((n = 2 ∧ env t.mem x 8 = env s.mem x 0 * env s.mem x 6 ∧ env t.mem x 9 = env s.mem x 4 * env s.mem x 2 ∧
        env t.mem x 10 = env s.mem x 1 * env s.mem x 6 ∧ env t.mem x 11 = env s.mem x 5 * env s.mem x 2) ∨
      (n = 1 ∧ env s.mem x 0 * env s.mem x 6 = env s.mem x 4 * env s.mem x 2 ∧
        env t.mem x 8 = env s.mem x 1 * env s.mem x 6 ∧ env t.mem x 9 = env s.mem x 5 * env s.mem x 2))
  refine WP.loop (M := isa) I (fun n t ⟨kt, ct, nt, ht⟩ => ?_) 2 b
    ⟨kb, cb, u.gpr, .inl ⟨rfl, e8, e9, e10, e11⟩⟩
  have hn : 1 ≤ n ∧ n ≤ 2 := by rcases ht with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  refine WP.mono (equalStep_ok ct hn.1 hn.2 nt) fun t ⟨k, yes, no⟩ => ?_
  have kst := kt.trans k
  simp only [Spec.Ed25519.pointEqual, point]
  rcases ht with ⟨rfl, h8, h9, h10, h11⟩ | ⟨rfl, hx, h8, h9⟩
  · by_cases e : env s.mem x 0 * env s.mem x 6 = env s.mem x 4 * env s.mem x 2
    · obtain ⟨_, ri, rz, r8, r9⟩ := yes (by rw [h8, h9, e])
      exact .inr ⟨rz.trans rfl, 1, by decide, kst, k.ctx ct, ri, .inr ⟨rfl, e, by rw [r8, h10],
        by rw [r9, h11]⟩⟩
    · obtain ⟨ra, rz⟩ := no (by rw [h8, h9]; exact e)
      refine .inl ⟨rz, kst, ?_⟩
      rw [ra, beq_eq_false_iff_ne.mpr e, Bool.false_and]; rfl
  · by_cases e : env s.mem x 1 * env s.mem x 6 = env s.mem x 5 * env s.mem x 2
    · obtain ⟨ra, _, rz, _, _⟩ := yes (by rw [h8, h9, e])
      refine .inl ⟨rz.trans rfl, kst, ?_⟩
      rw [ra]; simp only [hx, e, beq_self_eq_true, Bool.and_self]; rfl
    · obtain ⟨ra, rz⟩ := no (by rw [h8, h9]; exact e)
      refine .inl ⟨rz, kst, ?_⟩
      rw [ra, beq_eq_false_iff_ne.mpr e, Bool.and_false]; rfl

end VG.Proof.Ed25519.X86

end

end

/-!
# Verification's equation from the windows

The windows' `[k]A - [S]B` equals `-R` exactly when `[S]B = R + [k]A`
(`window_equation`), which the projective comparison checks.
-/

@[expose] public section

namespace VG.Proof.Ed25519.X86
open VG VG.X86 VG.Impl.Ed25519.X86 VG.Proof.Ed25519 Edwards

theorem negR_eval (e : Env) :
    point (evalOps [.const 8 0, .sub 4 8 4, .sub 7 8 7] e) 4 5 6 7 = negPoint (point e 4 5 6 7) := rfl

theorem negR_ok {x : BitVec 32} {s : State} (hc : Ctx x s) :
    WP isa (.block negR) s fun t => IKeep x s t ∧
      point (env t.mem x) 4 5 6 7 = negPoint (tablePoint s.mem x 7808) ∧
      point (env t.mem x) 0 1 2 3 = point (env s.mem x) 0 1 2 3 := by
  rw [negR, WP.block_append_iff]
  refine WP.mono (pointTableQ_ok hc 7808 (by decide) (by decide)) fun a ⟨ka, _, pa, ha⟩ => ?_
  refine WP.mono (fieldCode_ok _ (ka.ctx hc)) fun t ⟨kt, et⟩ => ⟨ka.trans (IKeep.of_field kt), ?_, ?_⟩
  · rw [et, negR_eval, pa]
  · rw [et]
    change point (env a.mem x) 0 1 2 3 = _
    simp only [point, ha 0 (Or.inl (by decide)), ha 1 (Or.inl (by decide)), ha 2 (Or.inl (by decide)),
      ha 3 (Or.inl (by decide))]

/-- The table of `-[1]B … -[15]B` copied from the static, the points at bytes 7680 and 7808 kept. -/
theorem bTable_stage {s₀ s : State} (hp : VerifyPre s₀) (hs : Saved s₀ (arg s₀ 3) s)
    (hy : s.syms = s₀.syms) :
    WP isa bTable s fun b => Saved s₀ (arg s₀ 3) b ∧
      tablePoint b.mem (arg s₀ 3) 7680 = tablePoint s.mem (arg s₀ 3) 7680 ∧
      tablePoint b.mem (arg s₀ 3) 7808 = tablePoint s.mem (arg s₀ 3) 7808 ∧
      ∀ j < 15, Rep (tablePoint b.mem (arg s₀ 3) (3072 + 128 * j)) ((j + 1) • (-baseAff)) := by
  have hfit := hp.scratch.fit
  have hc := hs.ctx hfit hp.scratch.wr hp.scratch.stk
  have Ts : BTblAt s (arg s₀ 3) (s₀.syms bSym) := hp.tbl.of_frame hs.frame (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    exacts [hp.tbl.sc, hp.tblStk]) (by rw [hs.rd, hs.wr])
  refine WP.mono (bTable_ok hc Ts (by rw [hy]) (by rw [callStk, hs.esp]; exact hp.tblStk))
    fun b ⟨kb, fb, tb, _, _⟩ => ?_
  have fb' : Frame [sub (arg s₀ 3) 3072 1920, sub (arg s₀ 3) 3072 1920, callStk s] s.mem b.mem :=
    fb.mono fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp
  exact ⟨hs.frame2s hfit kb fb' (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    tablePoint_frame2s hc fb' (by decide) (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)),
    tablePoint_frame2s hc fb' (by decide) (by decide) (by decide) (Or.inr (by decide)) (Or.inr (by decide)), tb⟩

theorem verifyEquationPoints_ok {s₀ s : State} (hp : VerifyPre s₀) (hs : Saved s₀ (arg s₀ 3) s)
    (hy : s.syms = s₀.syms) {Aa Ra : EPoint dZ} (hA : Rep (tablePoint s.mem (arg s₀ 3) 7680) Aa)
    (hR : Rep (tablePoint s.mem (arg s₀ 3) 7808) Ra) :
    WP isa verifyEquationPoints s fun t => Saved s₀ (arg s₀ 3) t ∧ t.gpr .eax = signWord
      (Spec.Ed25519.pointEqual (Spec.Ed25519.pointMul (verificationScalar s₀) Spec.Ed25519.basePoint)
        (Spec.Ed25519.pointAdd (tablePoint s.mem (arg s₀ 3) 7808)
          (Spec.Ed25519.pointMul (verificationChallenge s₀) (tablePoint s.mem (arg s₀ 3) 7680)))) := by
  refine WP.seq (WP.mono (bTable_stage hp hs hy) fun b ⟨sb, ab, rb, tb⟩ => ?_)
  refine WP.seq (WP.mono (windowMultiply_ok hp sb hA ab rb tb) fun u ⟨wu, ru⟩ => ?_)
  refine WP.seq (WP.mono (negR_ok wu.ctx) fun v ⟨kv, qv, pv⟩ => ?_)
  have sv := wu.saved.ikeep hp.scratch.fit kv
  refine WP.mono (pointEqual_ok (sv.ctx hp.scratch.fit hp.scratch.wr hp.scratch.stk)) fun t ⟨kt, et⟩ =>
    ⟨sv.ikeep hp.scratch.fit kt, ?_⟩
  rw [et, pv, qv, wu.r]
  congr 1
  exact window_equation hA hR ru.proj (hR.neg.proj)

end VG.Proof.Ed25519.X86

end

/-! ### `Ed25519.X86.VerifyDecodeInput`, which only this module used -/

section

@[expose] public section

namespace VG.Proof.Ed25519.X86
open VG VG.X86 VG.Impl.Ed25519.X86

theorem decodeNumber_spec (bs : List Byte) (hl : bs.length = 32) :
    decodeNumber (Spec.Ed25519.decodeLE bs) = Spec.Ed25519.decodePoint bs := by
  rw [decodePoint32 bs hl]
  by_cases hy : Spec.Ed25519.decodeLE bs % 2 ^ 255 < Spec.X25519.P
  · rw [decodeNumber, dite_eq_left hy, ite_eq_left hy, toFe_of_lt _ hy]
    rfl
  · rw [decodeNumber, dite_eq_right hy, ite_eq_right hy]

def inputPoint (s : State) (i : Nat) : Option Spec.Ed25519.Point :=
  Spec.Ed25519.decodePoint (Spec.Ed25519.bytesAt s.mem ((arg s i + BitVec.ofNat 32 0).setWidth 64) 32)

theorem inputPoint_number {s : State} {i : Nat} (hi : SlicePre s 3 (arg s i + BitVec.ofNat 32 0) 32) :
    decodeNumber (fe s.mem (arg s i + BitVec.ofNat 32 0) 0) = inputPoint s i := by
  obtain hv : fe s.mem (arg s i + BitVec.ofNat 32 0) 0 = Spec.Ed25519.decodeLE
      (Spec.Ed25519.bytesAt s.mem ((arg s i + BitVec.ofNat 32 0).setWidth 64) 32) := by
    rw [← addr_zero (arg s i + BitVec.ofNat 32 0)]
    exact (decode_words s.mem 8 (by have := hi.fit; omega_using [this])).symm
  exact (congrArg decodeNumber hv).trans (decodeNumber_spec _
    (by simp only [Spec.Ed25519.bytesAt, List.length_map, List.length_range]))

end VG.Proof.Ed25519.X86

end

end

/-!
# Ed25519 verification on x86: `A` and `R` decoded by one loop

`decodeBoth` decodes `A` (`pk`), then `R` (the signature's first half), with one copy of the
decoding: the encoding's pointer, `R`'s, the table entry's offset and the AND of the results
are words of the working space (`DPTR`, `DNEXT`, `DTAB`, `DOK`, `DecAt`). Each iteration
(`decodeBody_ok`) decodes the encoding at `[DPTR]`, ANDs its result into `DOK` and writes the
point to the table at `[DTAB]` (`A` at 7680, `R` at 7808); `verifyDecode` then runs the
equation if both are points (`verifyDecode_ok`).
-/

@[expose] public section

namespace VG.Proof.Ed25519.X86
open VG VG.X86 VG.Impl.Ed25519.X86

def equationResult (s : State) (a r : Spec.Ed25519.Point) : Bool :=
  Spec.Ed25519.pointEqual (Spec.Ed25519.pointMul (verificationScalar s) Spec.Ed25519.basePoint)
    (Spec.Ed25519.pointAdd r (Spec.Ed25519.pointMul (verificationChallenge s) a))

def decodeRResult (s : State) (a : Spec.Ed25519.Point) : Bool :=
  match inputPoint s 1 with | none => false | some r => equationResult s a r

def decodeResult (s : State) : Bool :=
  match inputPoint s 0 with | none => false | some a => decodeRResult s a

/-- The AND of the first `k` decodings' successes. -/
def decOk (s : State) : Nat → Bool
  | 0 => true
  | k + 1 => decOk s k && (inputPoint s k).isSome

/-- Before the decoding `k` (`A`'s, then `R`'s): the loop's words, and the points decoded so
far in the table. -/
structure DecAt (s₀ : State) (k : Nat) (s : State) : Prop where
  saved : Saved s₀ (arg s₀ 3) s
  ptr : k < 2 → wd s.mem (arg s₀ 3) DPTR = arg s₀ k
  next : wd s.mem (arg s₀ 3) DNEXT = arg s₀ 1
  tab : wd s.mem (arg s₀ 3) DTAB = BitVec.ofNat 32 (7680 + 128 * k)
  ok : wd s.mem (arg s₀ 3) DOK = signWord (decOk s₀ k)
  pts : ∀ j < k, ∀ p, inputPoint s₀ j = some p → tablePoint s.mem (arg s₀ 3) (7680 + 128 * j) = p

theorem decodeFlag {base : BitVec 32} {p : Option Spec.Ed25519.Point} {s : State}
    (h : DecodeResult base p s) : s.gpr .eax = signWord p.isSome := by
  cases p with
  | none => exact h
  | some p => exact h.1

theorem decodePt {base : BitVec 32} {p : Option Spec.Ed25519.Point} {s : State}
    (h : DecodeResult base p s) : ∀ q, p = some q → point (env s.mem base) 0 1 2 3 = q := by
  intro q hq
  subst hq
  exact h.2

theorem decodeFlag_eq {base : BitVec 32} {p p' : Option Spec.Ed25519.Point} {s : State}
    (h : DecodeResult base p s) (he : p = p') : s.gpr .eax = signWord p'.isSome := he ▸ decodeFlag h

theorem decodePt_eq {base : BitVec 32} {p p' : Option Spec.Ed25519.Point} {s : State}
    (h : DecodeResult base p s) (he : p = p') :
    ∀ q, p' = some q → point (env s.mem base) 0 1 2 3 = q := he ▸ decodePt h

theorem decOk_succ (s : State) (k : Nat) : decOk s (k + 1) = (decOk s k && (inputPoint s k).isSome) := rfl

theorem signWord_and (a b : Bool) : signWord a &&& signWord b = signWord (a && b) := by
  cases a <;> cases b <;> rfl

/-- A store of `r` to a word of the loop's (from `DPTR`), keeping what the code saved. -/
theorem storeLoop_ok {s₀ s : State} (hp : VerifyPre s₀) (hs : Saved s₀ (arg s₀ 3) s) {d : Nat}
    (hd : DPTR ≤ d) (hd' : d + 4 ≤ DPTR + 16) (r : Reg) {is : List Instr} {Q : State → Prop}
    (k : ∀ t, Saved s₀ (arg s₀ 3) t → t.mem = s.mem.writeW (addr (arg s₀ 3) d) (s.gpr r) →
      t.gpr = s.gpr → t.zf = s.zf → WP isa (.block is) t Q) :
    WP isa (.block (.store (Impl.X25519.X86.sc d) r :: is)) s Q := by
  obtain cs := hs.ctx hp.scratch.fit hp.scratch.wr hp.scratch.stk
  simp only [DPTR] at hd hd'
  refine Wp.wp_stm hs.edi (cs.inW (d := d) (n := 4) (by omega_arith) (by decide)) fun t ht => k t ?_ ht.mem ht.gpr ht.zf
  refine hs.of_offset hp.scratch.fit ⟨by rw [ht.gpr], by rw [ht.gpr], ht.rd, ht.wr⟩ (o := DPTR) (n := 16)
    ?_ (by decide) (by decide) (by decide)
  rw [ht.mem]
  exact frame_write1 (Frame.refl _ _) hp.scratch.fit (by decide) (by simp only [DPTR]; omega_arith)
    (by simp only [DPTR]; omega_arith) _

/-- A load of a word of the working space. -/
theorem loadWd_ok {s₀ s : State} (hp : VerifyPre s₀) (hs : Saved s₀ (arg s₀ 3) s) {d : Nat}
    (hd : d + 4 ≤ 8192) (r : Reg) (hr : r ≠ .edi ∧ r ≠ .esp) {is : List Instr} {Q : State → Prop}
    (k : ∀ t, Saved s₀ (arg s₀ 3) t → t.gpr r = wd s.mem (arg s₀ 3) d →
      (∀ r', r' ≠ r → t.gpr r' = s.gpr r') → t.mem = s.mem → WP isa (.block is) t Q) :
    WP isa (.block (.mov r (.mem (Impl.X25519.X86.sc d)) :: is)) s Q := by
  obtain cs := hs.ctx hp.scratch.fit hp.scratch.wr hp.scratch.stk
  refine Wp.wp_ldm hs.edi (cs.inRW (d := d) (n := 4) hd (by decide)) fun t ht => k t ?_ ht.gpr ht.other ht.mem
  exact ⟨(ht.other _ hr.1.symm).trans hs.edi, (ht.other _ hr.2.symm).trans hs.esp, ht.rd.trans hs.rd,
    ht.wr.trans hs.wr, by rw [ht.mem]; exact hs.frame, by rw [ht.mem]; exact hs.saved, hs.stk⟩

theorem Saved.upd {s₀ s t : State} {x : BitVec 32} (h : Saved s₀ x s) {r : Reg} {v : BitVec 32}
    (hu : Wp.Upd s t r v) (hr : r ≠ .edi ∧ r ≠ .esp := by decide) : Saved s₀ x t :=
  ⟨(hu.other _ hr.1.symm).trans h.edi, (hu.other _ hr.2.symm).trans h.esp, hu.rd.trans h.rd,
    hu.wr.trans h.wr, by rw [hu.mem]; exact h.frame, by rw [hu.mem]; exact h.saved, h.stk⟩

/-- A word of the working space after a store to another word (or the same one). -/
theorem wd_store {x : BitVec 32} (hx : x.toNat + 8192 ≤ 2 ^ 32) (m : Mem) (w : BitVec 32) {d e : Nat}
    (hd : d + 4 ≤ 8192) (he : e + 4 ≤ 8192) (h : d = e ∨ d + 4 ≤ e ∨ e + 4 ≤ d) :
    wd (m.writeW (addr x e) w) x d = if d = e then w else wd m x d := by
  rcases h with rfl | h
  · rw [ite_eq_left rfl]; exact wd_write_self m x w d
  · rw [ite_eq_right (by omega_arith)]
    exact wd_write_ne m w (by omega_arith) (by omega_arith) h

theorem decodeStart_ok {s₀ s : State} (hp : VerifyPre s₀) (hs : Saved s₀ (arg s₀ 3) s) :
    WP isa (.block decodeStart) s (DecAt s₀ 0) := by
  have hx := hp.scratch.fit
  rw [decodeStart]
  refine Wp.wp_ldm hs.esp (by rw [hs.rd, hs.wr]; exact hp.scratch.argIn (i := 0) (by decide)) fun s1 h1 => ?_
  obtain hs1 := hs.upd h1
  refine storeLoop_ok hp hs1 (d := DPTR) (Nat.le_refl _) (by decide) .eax fun s2 hs2 m2 g2 _ => ?_
  refine Wp.wp_ldm hs2.esp (by rw [hs2.rd, hs2.wr]; exact hp.scratch.argIn (i := 1) (by decide))
    fun s3 h3 => ?_
  obtain hs3 := hs2.upd h3
  refine storeLoop_ok hp hs3 (d := DNEXT) (by decide) (by decide) .eax fun s4 hs4 m4 g4 _ => ?_
  refine Wp.wp_movi fun s5 h5 => ?_
  obtain hs5 := hs4.upd h5
  refine storeLoop_ok hp hs5 (d := DTAB) (by decide) (by decide) .eax fun s6 hs6 m6 g6 _ => ?_
  refine Wp.wp_movi fun s7 h7 => ?_
  obtain hs7 := hs6.upd h7
  refine storeLoop_ok hp hs7 (d := DOK) (by decide) (by decide) .eax fun t ht mt gt _ => WP.block_nil ?_
  obtain a0 : s1.gpr .eax = arg s₀ 0 := by
    rw [h1.gpr]; exact hp.scratch.arg_same hs.frame (i := 0) (by decide)
  obtain a1 : s3.gpr .eax = arg s₀ 1 := by
    rw [h3.gpr]; exact hp.scratch.arg_same hs2.frame (i := 1) (by decide)
  obtain em : t.mem = (((s.mem.writeW (addr (arg s₀ 3) DPTR) (arg s₀ 0)).writeW (addr (arg s₀ 3) DNEXT) (arg s₀ 1)).writeW
      (addr (arg s₀ 3) DTAB) (7680 : BitVec 32)).writeW (addr (arg s₀ 3) DOK) (1 : BitVec 32) := by
    rw [mt, h7.gpr, h7.mem, m6, h5.gpr, h5.mem, m4, a1, h3.mem, m2, a0, h1.mem]
  refine ⟨ht, fun _ => ?_, ?_, ?_, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · rw [em, wd_store hx _ _ (by decide) (by decide) (by decide), wd_store hx _ _ (by decide) (by decide) (by decide),
      wd_store hx _ _ (by decide) (by decide) (by decide), wd_store hx _ _ (by decide) (by decide) (by decide)]
    rfl
  · rw [em, wd_store hx _ _ (by decide) (by decide) (by decide), wd_store hx _ _ (by decide) (by decide) (by decide),
      wd_store hx _ _ (by decide) (by decide) (by decide)]
    rfl
  · rw [em, wd_store hx _ _ (by decide) (by decide) (by decide), wd_store hx _ _ (by decide) (by decide) (by decide)]
    rfl
  · rw [em, wd_store hx _ _ (by decide) (by decide) (by decide)]
    rfl

/-- The encoding at `[DPTR]` (the input `k`) copied to slot 3. -/
theorem decodeLoad_ok {s₀ s : State} {k : Nat} (hp : VerifyPre s₀)
    (hi : SlicePre s₀ 3 (arg s₀ k + BitVec.ofNat 32 0) 32) (hs : Saved s₀ (arg s₀ 3) s)
    (hptr : wd s.mem (arg s₀ 3) DPTR = arg s₀ k) :
    WP isa (.block decodeLoad) s fun t => Saved s₀ (arg s₀ 3) t ∧
      (∀ j < 8, wd t.mem (arg s₀ 3) (96 + 4 * j) = wd s₀.mem (arg s₀ k + BitVec.ofNat 32 0) (4 * j)) ∧
      Frame [sub (arg s₀ 3) 96 (4 * 8)] s.mem t.mem := by
  rw [decodeLoad]
  refine loadWd_ok hp hs (d := DPTR) (by decide) .esi (by decide) fun u hu eu _ mu => ?_
  obtain cu := hu.ctx hp.scratch.fit hp.scratch.wr hp.scratch.stk
  obtain eu' : u.gpr .esi = arg s₀ k + BitVec.ofNat 32 0 := by rw [eu, hptr]; exact (BitVec.add_zero _).symm
  obtain hr : ∀ j < 8, InRegions (u.rd ++ u.wr) (addr (arg s₀ k + BitVec.ofNat 32 0) (4 * j)) 4 := by
    intro j hj; rw [hu.rd, hu.wr]
    exact slice_read hi (by omega_using [hj]) (by decide)
  obtain hsep : ∀ j < 8, (sub (arg s₀ k + BitVec.ofNat 32 0) (4 * j) 4).Disjoint (sub (arg s₀ 3) 96 (4 * 8)) := by
    intro j hj
    refine (hi.sep.sub_left (slice_sub hi (by omega_using [hj]) (by decide))).sub_right ?_
    rw [scR_eq]; exact sub_sub hp.scratch.fit (Nat.zero_le _) (by decide) (by decide)
  refine WP.mono (copyWords_ok cu eu' (by decide) hr hsep 8 (Nat.le_refl _)) fun t ht => ?_
  refine ⟨hu.of_offset hp.scratch.fit (Keep.scalar ht.keep) ht.frame (by decide) (by decide) (by decide), ?_,
    by rw [← mu]; exact ht.frame⟩
  intro j hj
  rw [ht.words j hj]
  exact hu.frame.readW (slice_contains hi (by omega_using [hj]) (by decide))
    (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hi.sep
      · exact hi.stk) (by decide)

/-- The input `k` decoded: its result in `eax`, and its point in slots 0–3. -/
theorem decodeOne_ok {s₀ s : State} {k : Nat} (hp : VerifyPre s₀)
    (hi : SlicePre s₀ 3 (arg s₀ k + BitVec.ofNat 32 0) 32) (hs : Saved s₀ (arg s₀ 3) s)
    (hptr : wd s.mem (arg s₀ 3) DPTR = arg s₀ k) :
    WP isa (.seq (.block decodeLoad) pointDecode) s fun t =>
      Saved s₀ (arg s₀ 3) t ∧ Frame [sub (arg s₀ 3) 24 7144, callStk s] s.mem t.mem ∧
      t.gpr .eax = signWord (inputPoint s₀ k).isSome ∧
      (∀ q, inputPoint s₀ k = some q → point (env t.mem (arg s₀ 3)) 0 1 2 3 = q) := by
  refine WP.seq (WP.mono (decodeLoad_ok hp hi hs hptr) fun a ⟨ha, wa, fa⟩ => ?_)
  refine WP.mono (pointDecode_ok (ha.ctx hp.scratch.fit hp.scratch.wr hp.scratch.stk)) fun t ht => ?_
  have kt := ht.1
  obtain e : callStk a = callStk s := by simp only [callStk, ha.esp, hs.esp]
  refine ⟨ha.mulkeep hp.scratch.fit kt,
    (Frame.withStk (s := s) (frameWiden (o' := 24) (n' := 7144) fa hp.scratch.fit (by decide) (by decide)
      (by decide))).trans (e ▸ kt.frame), ?_⟩
  obtain value : fe a.mem (arg s₀ 3) 96 = fe s₀.mem (arg s₀ k + BitVec.ofNat 32 0) 0 := by
    apply num_congr
    intro j hj
    simp only [Nat.zero_add]
    exact congrArg BitVec.toNat (wa j hj)
  obtain h2 := Eq.mp (congrArg (fun n => DecodeResult (arg s₀ 3) (decodeNumber n) t) value) ht.2
  exact ⟨decodeFlag_eq h2 (inputPoint_number hi), decodePt_eq h2 (inputPoint_number hi)⟩

theorem decodeNext_eq : decodeNext = ([.mov .ecx (.reg .eax), .mov .edx (.mem (Impl.X25519.X86.sc DTAB)),
    .alu .add .edx (.reg .edi)] : List Instr) ++ (pointToTable ++
    ([.mov .edx (.mem (Impl.X25519.X86.sc DOK)), .alu .and .edx (.reg .ecx), .store (Impl.X25519.X86.sc DOK) .edx,
      .mov .eax (.mem (Impl.X25519.X86.sc DNEXT)), .store (Impl.X25519.X86.sc DPTR) .eax,
      .mov .edx (.mem (Impl.X25519.X86.sc DTAB)), .alu .add .edx (.imm 128), .store (Impl.X25519.X86.sc DTAB) .edx,
      .alu .cmp .edx (.imm 7936)] : List Instr)) := by
  simp only [decodeNext, List.append_assoc]

/-- The table entry at `[DTAB]` (`o = 7680 + 128 k`), and the loop's words. -/
theorem decodeNext_ok {s₀ s : State} (hp : VerifyPre s₀) (hs : Saved s₀ (arg s₀ 3) s) {k : Nat}
    (hk : k < 2) {p : Option Spec.Ed25519.Point} (hflag : s.gpr .eax = signWord p.isSome)
    (hpt : ∀ q, p = some q → point (env s.mem (arg s₀ 3)) 0 1 2 3 = q)
    (htab : wd s.mem (arg s₀ 3) DTAB = BitVec.ofNat 32 (7680 + 128 * k)) :
    WP isa (.block decodeNext) s fun t => Saved s₀ (arg s₀ 3) t ∧
      wd t.mem (arg s₀ 3) DOK = (wd s.mem (arg s₀ 3) DOK &&& signWord p.isSome) ∧
      wd t.mem (arg s₀ 3) DPTR = wd s.mem (arg s₀ 3) DNEXT ∧
      wd t.mem (arg s₀ 3) DNEXT = wd s.mem (arg s₀ 3) DNEXT ∧
      wd t.mem (arg s₀ 3) DTAB = BitVec.ofNat 32 (7680 + 128 * (k + 1)) ∧
      (∀ q, p = some q → tablePoint t.mem (arg s₀ 3) (7680 + 128 * k) = q) ∧
      (∀ o, o + 128 ≤ 7680 + 128 * k → tablePoint t.mem (arg s₀ 3) o = tablePoint s.mem (arg s₀ 3) o) ∧
      t.zf = some (decide (k = 1)) := by
  have hx := hp.scratch.fit
  have eax0 : s.gpr .eax = signWord p.isSome := hflag
  rw [decodeNext_eq, WP.block_append_iff]
  refine Wp.wp_mov fun u1 h1 => ?_
  obtain hs1 := hs.upd h1
  refine loadWd_ok hp hs1 (d := DTAB) (by decide) .edx (by decide) fun u2 hs2 e2 g2 m2 => ?_
  refine Wp.wp_add fun u3 h3 _ => WP.block_nil ?_
  obtain hs3 := hs2.upd h3
  obtain m3 : u3.mem = s.mem := by rw [h3.mem, m2, h1.mem]
  obtain ed3 : u3.gpr .edx = arg s₀ 3 + BitVec.ofNat 32 (7680 + 128 * k) := by
    rw [h3.gpr, e2, h1.mem, htab, g2 _ (by decide), h1.other _ (by decide), hs.edi, BitVec.add_comm]
  obtain ec3 : u3.gpr .ecx = signWord p.isSome := by
    rw [h3.other _ (by decide), g2 _ (by decide), h1.gpr, eax0]
  rw [WP.block_append_iff]
  refine WP.mono (pointToTable_ok (hs3.ctx hx hp.scratch.wr hp.scratch.stk) ed3 (by omega_arith) (by omega_arith)) fun u4 ⟨k4, t4⟩ => ?_
  obtain hs4 : Saved s₀ (arg s₀ 3) u4 :=
    hs3.of_offset hx ⟨k4.gpr _ (by decide), k4.gpr _ (by decide), k4.rd, k4.wr⟩ k4.frame (by omega_arith) (by omega_arith)
      (by omega_arith)
  obtain w4 : ∀ d, 7936 ≤ d → d + 4 ≤ 8192 → wd u4.mem (arg s₀ 3) d = wd s.mem (arg s₀ 3) d := fun d h1 h2 => by
    rw [wd_frame1 k4.frame hx (by omega_arith) h2 (Or.inr (by omega_arith)), m3]
  obtain ec4 : u4.gpr .ecx = signWord p.isSome := (k4.gpr _ (by decide)).trans ec3
  refine loadWd_ok hp hs4 (d := DOK) (by decide) .edx (by decide) fun u5 hs5 e5 g5 m5 => ?_
  refine Wp.wp_and fun u6 h6 => ?_
  obtain hs6 := hs5.upd h6
  refine storeLoop_ok hp hs6 (d := DOK) (by decide) (by decide) .edx fun u7 hs7 m7 g7 _ => ?_
  refine loadWd_ok hp hs7 (d := DNEXT) (by decide) .eax (by decide) fun u8 hs8 e8 g8 m8 => ?_
  refine storeLoop_ok hp hs8 (d := DPTR) (Nat.le_refl _) (by decide) .eax fun u9 hs9 m9 g9 _ => ?_
  refine loadWd_ok hp hs9 (d := DTAB) (by decide) .edx (by decide) fun u10 hs10 e10 g10 m10 => ?_
  refine Wp.wp_addi fun u11 h11 => ?_
  obtain hs11 := hs10.upd h11
  refine storeLoop_ok hp hs11 (d := DTAB) (by decide) (by decide) .edx fun u12 hs12 m12 g12 _ => ?_
  refine Wp.wp_cmpi fun t ht _ zt => WP.block_nil ?_
  -- The memory: the table entry, then three stores.
  obtain dok : u7.gpr .edx = wd s.mem (arg s₀ 3) DOK &&& signWord p.isSome := by
    rw [g7, h6.gpr, e5, w4 DOK (by decide) (by decide), g5 _ (by decide), ec4]
  obtain dnx : u9.gpr .eax = wd s.mem (arg s₀ 3) DNEXT := by
    rw [g9, e8, m7, wd_store hx _ _ (by decide) (by decide) (by decide), ite_eq_right (by decide), h6.mem, m5,
      w4 DNEXT (by decide) (by decide)]
  obtain mt : t.mem = ((u4.mem.writeW (addr (arg s₀ 3) DOK) (u7.gpr .edx)).writeW (addr (arg s₀ 3) DPTR)
      (u9.gpr .eax)).writeW (addr (arg s₀ 3) DTAB) (u12.gpr .edx) := by
    rw [ht.mem, m12, h11.mem, m10, m9, m8, m7, h6.mem, m5, g7, g9, g12]
  obtain tab12 : u12.gpr .edx = BitVec.ofNat 32 (7680 + 128 * (k + 1)) := by
    rw [g12, h11.gpr, e10, m9, wd_store hx _ _ (by decide) (by decide) (by decide), ite_eq_right (by decide), m8,
      m7, wd_store hx _ _ (by decide) (by decide) (by decide), ite_eq_right (by decide), h6.mem, m5,
      w4 DTAB (by decide) (by decide), htab]
    rcases (by omega_arith : k = 0 ∨ k = 1) with rfl | rfl <;> decide
  obtain frm : Frame [sub (arg s₀ 3) DPTR 16] u4.mem t.mem := by
    rw [mt]
    exact frame_write1 (frame_write1 (frame_write1 (Frame.refl _ _) hx (by decide) (by decide) (by decide) _) hx
      (by decide) (by decide) (by decide) _) hx (by decide) (by decide) (by decide) _
  refine ⟨?_, ?_, ?_, ?_, ?_, fun q hq => ?_, fun o ho => ?_, ?_⟩
  · exact hs12.of_offset hx ⟨by rw [ht.gpr], by rw [ht.gpr], ht.rd, ht.wr⟩ (o := DPTR) (n := 16)
      (by rw [ht.mem]; exact Frame.refl _ _) (by decide) (by decide) (by decide)
  · rw [mt, wd_store hx _ _ (by decide) (by decide) (by decide), ite_eq_right (by decide),
      wd_store hx _ _ (by decide) (by decide) (by decide), ite_eq_right (by decide),
      wd_store hx _ _ (by decide) (by decide) (by decide), ite_eq_left rfl, dok]
  · rw [mt, wd_store hx _ _ (by decide) (by decide) (by decide), ite_eq_right (by decide),
      wd_store hx _ _ (by decide) (by decide) (by decide), ite_eq_left rfl, dnx]
  · rw [mt, wd_store hx _ _ (by decide) (by decide) (by decide), ite_eq_right (by decide),
      wd_store hx _ _ (by decide) (by decide) (by decide), ite_eq_right (by decide),
      wd_store hx _ _ (by decide) (by decide) (by decide), ite_eq_right (by decide), w4 DNEXT (by decide) (by decide)]
  · rw [mt, wd_store hx _ _ (by decide) (by decide) (by decide), ite_eq_left rfl, tab12]
  · rw [tablePoint_frame hx frm (by decide) (by omega_arith) (Or.inl (by simp only [DPTR]; omega_arith)), t4, m3]
    exact hpt q hq
  · rw [tablePoint_frame hx frm (by decide) (by omega_arith) (Or.inl (by simp only [DPTR]; omega_arith)),
      tablePoint_frame hx k4.frame (by omega_arith) (by omega_arith) (Or.inl ho), m3]
  · rw [zt, tab12]
    rcases (by omega_arith : k = 0 ∨ k = 1) with rfl | rfl <;> decide

/-- One iteration: the input `k` decoded, its result ANDed into `DOK`, and its point in the
table. -/
theorem decodeBody_ok {s₀ s : State} (hp : VerifyPre s₀) {k : Nat} (hk : k < 2) (hs : DecAt s₀ k s) :
    WP isa decodeBody s fun t => DecAt s₀ (k + 1) t ∧ t.zf = some (decide (k = 1)) := by
  have hx := hp.scratch.fit
  obtain hi : SlicePre s₀ 3 (arg s₀ k + BitVec.ofNat 32 0) 32 := by
    rcases (by omega_arith : k = 0 ∨ k = 1) with rfl | rfl
    exacts [hp.pk, hp.r]
  rw [decodeBody]
  apply WP.assoc
  refine WP.seq (WP.mono (decodeOne_ok hp hi hs.saved (hs.ptr hk)) fun a hd => ?_)
  have ha := hd.1
  have fa := hd.2.1
  obtain cs := hs.saved.ctx hx hp.scratch.wr hp.scratch.stk
  obtain wa : ∀ d, 7168 ≤ d → d + 4 ≤ 8192 → wd a.mem (arg s₀ 3) d = wd s.mem (arg s₀ 3) d :=
    fun d h1 h2 => wd_frame1s cs fa (by decide) h2 (Or.inr (by omega_arith))
  refine WP.mono (decodeNext_ok hp ha hk hd.2.2.1 hd.2.2.2 (by rw [wa DTAB (by decide) (by decide)]; exact hs.tab))
    fun t hn => ?_
  have ok := hn.2.1
  have ptr := hn.2.2.1
  have nx := hn.2.2.2.1
  have old := hn.2.2.2.2.2.2.1
  refine ⟨⟨hn.1, fun hk1 => ?_, ?_, hn.2.2.2.2.1, ?_, fun j hj q hq => ?_⟩, hn.2.2.2.2.2.2.2⟩
  · obtain rfl : k = 0 := by omega_arith
    rw [ptr, wa DNEXT (by decide) (by decide)]; exact hs.next
  · rw [nx, wa DNEXT (by decide) (by decide)]; exact hs.next
  · rw [ok, wa DOK (by decide) (by decide), hs.ok, signWord_and, decOk_succ]
  · rcases (by omega_arith : j = k ∨ j < k) with rfl | hj'
    · exact hn.2.2.2.2.2.1 q hq
    · rw [old _ (by omega_arith), table_point_of_words fun i hi =>
        wd_frame1s cs fa (by decide) (by omega_arith) (Or.inr (by omega_arith))]
      exact hs.pts j hj' q hq

/-- `A` and `R` decoded, by the loop. -/
theorem decodeBoth_ok {s₀ s : State} (hp : VerifyPre s₀) (hs : Saved s₀ (arg s₀ 3) s) :
    WP isa decodeBoth s (DecAt s₀ 2) := by
  rw [decodeBoth]
  refine WP.seq (WP.mono (decodeStart_ok hp hs) fun a ha => ?_)
  refine WP.loop (M := isa) (Inv := fun m t => ∃ k, k + m = 2 ∧ k < 2 ∧ DecAt s₀ k t) ?_ 2 a
    ⟨0, rfl, by decide, ha⟩
  intro m u ⟨k, hkm, hk, hu⟩
  refine WP.mono (decodeBody_ok hp hk hu) fun t ⟨ht, zt⟩ => ?_
  rcases (by omega_arith : k = 0 ∨ k = 1) with rfl | rfl
  · exact .inr ⟨by show t.zf.map (!·) = _; rw [zt]; rfl, 1, by omega_arith, 1, rfl, by decide, ht⟩
  · exact .inl ⟨by show t.zf.map (!·) = _; rw [zt]; rfl, ht⟩

theorem decOk_two (s : State) :
    decOk s 2 = ((inputPoint s 0).isSome && (inputPoint s 1).isSome) := by
  simp only [decOk, Bool.true_and]

/-- Both decoded, and the equation if both are points. -/
theorem verifyDecode_ok {s₀ s : State} (hp : VerifyPre s₀) (hs : Saved s₀ (arg s₀ 3) s)
    (hy : s.syms = s₀.syms) :
    WP isa verifyDecode s fun t => Saved s₀ (arg s₀ 3) t ∧ t.gpr .eax = signWord (decodeResult s₀) := by
  rw [verifyDecode]
  refine WP.seq (WP.mono_syms (decodeBoth_ok hp hs) fun a ha ya => ?_)
  refine WP.seq (WP.of_syms (loadWd_ok hp ha.saved (d := DOK) (by decide) .eax (by decide) fun b hb eb _ mb =>
    Wp.wp_test fun c hc zc => WP.block_nil fun yc => ?_))
  obtain hsc : Saved s₀ (arg s₀ 3) c := ⟨by rw [hc.gpr]; exact hb.edi, by rw [hc.gpr]; exact hb.esp,
    hc.rd.trans hb.rd, hc.wr.trans hb.wr, by rw [hc.mem]; exact hb.frame, by rw [hc.mem]; exact hb.saved, hb.stk⟩
  obtain mc : c.mem = a.mem := hc.mem.trans mb
  apply WP.ite (decOk s₀ 2) (by
    show c.zf.map (!·) = _
    rw [zc, eb, ha.ok, BitVec.and_self]
    cases decOk s₀ 2 <;> rfl)
  · intro hok
    rw [decOk_two, Bool.and_eq_true] at hok
    obtain ⟨a0, ha0⟩ := Option.isSome_iff_exists.mp hok.1
    obtain ⟨r0, hr0⟩ := Option.isSome_iff_exists.mp hok.2
    obtain tA : tablePoint c.mem (arg s₀ 3) 7680 = a0 := by rw [mc]; exact ha.pts 0 (by decide) a0 ha0
    obtain tR : tablePoint c.mem (arg s₀ 3) 7808 = r0 := by rw [mc]; exact ha.pts 1 (by decide) r0 hr0
    obtain ⟨Aa, hAa⟩ := VG.Proof.Ed25519.decodePoint_rep ha0
    obtain ⟨Ra, hRa⟩ := VG.Proof.Ed25519.decodePoint_rep hr0
    refine WP.mono (verifyEquationPoints_ok hp hsc (by rw [yc, ya, hy]) (by rw [tA]; exact hAa) (by rw [tR]; exact hRa))
      fun t ⟨ht, vt⟩ => ⟨ht, ?_⟩
    rw [vt, tA, tR]
    simp only [decodeResult, decodeRResult, ha0, hr0, equationResult]
  · intro hok
    refine WP.mono (recoverInvalid_ok c (arg s₀ 3)) fun t ⟨kt, rt⟩ => ?_
    refine ⟨hsc.ikeep hp.scratch.fit (IKeep.of_field kt), ?_⟩
    rw [decOk_two] at hok
    change t.gpr .eax = 0 at rt
    rw [rt]
    cases h0 : inputPoint s₀ 0 with
    | none => simp only [decodeResult, h0]; rfl
    | some a0 =>
      cases h1 : inputPoint s₀ 1 with
      | none => simp only [decodeResult, decodeRResult, h0, h1]; rfl
      | some r0 => rw [h0, h1] at hok; simp at hok

end VG.Proof.Ed25519.X86
