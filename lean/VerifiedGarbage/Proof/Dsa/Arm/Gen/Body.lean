module

public import VerifiedGarbage.Proof.Dsa.Arm.Gen.Entry
public import VerifiedGarbage.Proof.Dsa.Arm.Gen.Finish
public import VerifiedGarbage.Proof.Dsa.Arm.Gen.PArith
public import VerifiedGarbage.Proof.Dsa.Arm.Gen.Pre
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.TCB.Arm.Isa
import VerifiedGarbage.Proof.Bignum.Arm.Stack
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Arm.Taint
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.ReadHalves
import VerifiedGarbage.Proof.Framework.RelCTAssoc

/-! # DSA parameter generation on ARMv7: blocks that address the stack alone

The entry and the exit save and restore registers and frame words at `sp`
and `r12` = `sp`, which the taint analysis does not follow: such a block
(`SpInstr`) leaks only those addresses, the same in two runs with the same
`sp` and `r12` (`spBlock_ct`).
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Gen
open VG VG.Arm

/-- An instruction that addresses only `sp` and `r12`, and keeps `r12`. -/
def SpInstr : Instr → Bool
  | .str _ .r12 _ => true
  | .ldrSp t _ => t != .r12
  | .mov t (.imm _) => t != .r12
  | _ => false

/-- Both runs at the same `sp` and `r12`. -/
abbrev SpEq (s t : State) : Prop := s.sp = t.sp ∧ s.gpr .r12 = t.gpr .r12

theorem one_ct {i : Instr} {P Q : State → State → Prop}
    (h : ∀ s t s' t', P s t → exec i s = some s' → exec i t = some t' → addrs i s = addrs i t ∧ Q s' t') :
    RelCT isa P (.block [i]) Q := by
  intro s t tr1 tr2 u v hp e1 e2
  rw [Exec.block_iff] at e1 e2
  simp only [execBlock] at e1 e2
  split at e1
  · cases e1
  · rename_i a ha
    split at e2
    · cases e2
    · rename_i b hb
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.append_nil] at e1 e2
      obtain ⟨rfl, rfl⟩ := e1
      obtain ⟨rfl, rfl⟩ := e2
      obtain ⟨e, q⟩ := h s t a b hp ha hb
      exact ⟨by rw [e], q⟩

theorem exec_str_keeps {t n : Reg} {off : Nat} {s s' : State} (h : exec (.str t n off) s = some s') :
    s'.gpr = s.gpr ∧ s'.sp = s.sp := by
  simp only [exec, State.store32] at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
    · cases h
  · cases h

theorem SpInstr.cases {i : Instr} (h : SpInstr i = true) :
    (∃ x off, i = .str x .r12 off) ∨ (∃ x off, x ≠ .r12 ∧ i = .ldrSp x off) ∨
      (∃ x v, x ≠ .r12 ∧ i = .mov x (.imm v)) := by
  unfold SpInstr at h
  split at h <;> simp_all

theorem spInstr_ct {i : Instr} (hi : SpInstr i = true) : RelCT isa SpEq (.block [i]) SpEq := by
  refine one_ct fun s t s' t' ⟨hsp, h12⟩ e₁ e₂ => ?_
  rcases SpInstr.cases hi with ⟨x, off, rfl⟩ | ⟨x, off, hx, rfl⟩ | ⟨x, v, hx, rfl⟩
  · obtain ⟨g₁, p₁⟩ := exec_str_keeps e₁
    obtain ⟨g₂, p₂⟩ := exec_str_keeps e₂
    exact ⟨by simp only [addrs, h12], by rw [p₁, p₂, hsp], by rw [g₁, g₂, h12]⟩
  · obtain ⟨-, -, p₁, g₁⟩ := VG.Arm.Taint.exec_dst (d := x) rfl e₁
    obtain ⟨-, -, p₂, g₂⟩ := VG.Arm.Taint.exec_dst (d := x) rfl e₂
    exact ⟨by simp only [addrs, hsp], by rw [p₁, p₂, hsp], by rw [g₁ _ (Ne.symm hx), g₂ _ (Ne.symm hx), h12]⟩
  · obtain ⟨-, -, p₁, g₁⟩ := VG.Arm.Taint.exec_dst (d := x) rfl e₁
    obtain ⟨-, -, p₂, g₂⟩ := VG.Arm.Taint.exec_dst (d := x) rfl e₂
    exact ⟨rfl, by rw [p₁, p₂, hsp], by rw [g₁ _ (Ne.symm hx), g₂ _ (Ne.symm hx), h12]⟩

theorem spBlock_ct : ∀ (l : List Instr), l.all SpInstr = true → RelCT isa SpEq (.block l) SpEq
  | [], _ => RelCT.block_nil fun _ _ h => h
  | i :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact RelCT.block_append (M := isa) (l₁ := [i]) (l₂ := l) ((spInstr_ct h.1).seq (spBlock_ct l h.2))

/-- `add r12, sp, #d` sets `r12` the same in two runs with the same `sp`. -/
theorem addSp_ct (d : Nat) : RelCT isa (fun s t => s.sp = t.sp) (.block [.addSp .r12 d]) SpEq := by
  refine one_ct fun s t s' t' hsp e₁ e₂ => ?_
  simp only [exec] at e₁ e₂
  by_cases hd : d < 256
  · simp only [hd, ite_true, Option.some.injEq] at e₁ e₂; subst e₁ e₂
    exact ⟨rfl, hsp, by simp only [State.setReg, ite_true, hsp]⟩
  · simp only [hd, ite_false, reduceCtorEq] at e₁

end VG.Proof.Dsa.Arm.Gen

end

/-! ### `Dsa.Arm.Gen.Search`, which only this module used -/

section

/-! # DSA parameter generation on ARMv7: the search

`search_vp`: from the entry's frame words (the cursor at 0, `state[0]` seeds
left, `fStatus` = 0) to the controller's end (`sLoop_vp`).
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Gen
open VG VG.Arm
open VG.Impl.Dsa.Arm.Generation
open VG.Proof.Rsa.Arm.Recover (VP)

section
variable {G : GP} {X : State → Prop}

theorem search_vp {g : Geo} {HO : HashOk g.G} {n : Nat} (O : GenOk G g HO n)
    (hlb : HO.md.lenBytes G.qLen =
      [0, 0, 0, 0, 0, 0, BitVec.ofNat 8 (8 * G.qLen / 256), BitVec.ofNat 8 (8 * G.qLen % 256)])
    {V : Nat → BitVec 32} {LS : List Nat} (hL : fSeedLeft ∈ LS) (hLv : V fSeedLeft = BitVec.ofNat 32 G.k0)
    (hT : fStatus ∈ LS) (hTv : V fStatus = 0) (hC : fC ∈ LS) (hCv : V fC = 0) :
    VP (WithTrial G (fun σ s => GI G σ V LS s ∧ X σ)) g.search
      (fun σ s => St G (cFin G (cOut G (sCount G G.k0 0 0))) X σ s ∧
        cRes G (cOut G (sCount G G.k0 0 0)) = sW G ∧ cOk G (cOut G (sCount G G.k0 0 0))) := by
  unfold Geo.search
  refine seqTrial (Q := St G { V := V, LS := LS, cl := [(G.qLen, padTail HO.md G.qLen)] } X) ?_ ?_
  · rw [O.hp, O.hq]; exact pre_vp HO.md HO.hL O.hlq hlb
  refine (sLoop_vp (X := X) O).mono
    (fun σ s ⟨⟨h, x⟩, sy⟩ => ⟨⟨h.mono (fun o ho => ?_) (fun y hy => hy)
      (fun _ h' => absurd h' (by simp)) (fun _ h' => absurd h' (by simp)), x⟩, sy⟩) fun _ _ h => h
  change o ∈ [fStatus, fSeedLeft, fC] at ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · exact ⟨hT, by show V _ = _; rw [hTv]; simp [upd]⟩
  · exact ⟨hL, by show V _ = _; rw [hLv]; simp [upd, fStatus, fSeedLeft]⟩
  · exact ⟨hC, by show V _ = _; rw [hCv]; simp [upd, fStatus, fSeedLeft, fC]⟩

end

end VG.Proof.Dsa.Arm.Gen

end

end

/-! # DSA parameter generation on ARMv7: the body

`body_vp`: from the frame just allocated, the entry, `state[0]` and the
modulus's width `state[1]` read, the search and the exit of the geometry the
width selects (`dispatch_vp`, each geometry given by a `GeoOk`), and the
callee-saved registers restored (`restore_vp`): `Done`.
-/

@[expose] public section

namespace VG.Proof.Dsa.Arm.Gen
open VG VG.Arm
open VG.Impl.Dsa.Arm.Generation
open VG.Proof.X25519.Arm (Rest Upd Mupd Fupd wp_cmp op2_imm eval_eq)
open VG.Proof.Rsa.Arm.Recover (VP)

/-- A geometry's proofs, for every call with its `p_len` (and so its `q_len`). -/
structure GeoOk (g : Geo) (pL qL : Nat) where
  HO : HashOk g.G
  n : Nat
  ok : ∀ G : GP, (∃ σ, CIn σ ∧ mkG σ = G) → G.pLen = pL → G.qLen = qL → GenOk G g HO n
  hlb : HO.md.lenBytes qL =
    [0, 0, 0, 0, 0, 0, BitVec.ofNat 8 (8 * qL / 256), BitVec.ofNat 8 (8 * qL % 256)]

/-- How the search ends. -/
abbrev oOf (G : GP) : COut := cOut G (sCount G G.k0 0 0)

section
variable {G : GP}

theorem beq_toNat (x y : BitVec 32) : (x == y) = decide (x.toNat = y.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_inj]

/-- After the entry. -/
abbrev E1 (G : GP) (σ s : State) : Prop := GI G σ (eV G) eLS s

/-- After `state`'s words are read: the seeds left in the frame, the width in `r2`. -/
abbrev E2 (G : GP) (σ s : State) : Prop :=
  GI G σ (upd (eV G) fSeedLeft (BitVec.ofNat 32 G.k0)) (fSeedLeft :: eLS) s ∧ s.gpr .r2 = BitVec.ofNat 32 G.pLen

/-- A word of `state` whose 64 bits are below `2^32`, at its low half. -/
theorem lo_word {m : Mem} {a : Addr} {n : Nat} (h : (m.readW a 64).toNat = n) :
    m.readW a 32 = BitVec.ofNat 32 n := by
  rw [Mem.readW_lo32 rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, h, BitVec.toNat_ofNat]

/-- The pointer to `state`. -/
theorem stLoad_vp : VP (E1 G) (.block [ld .r1 (VG.Impl.Dsa.Arm.Generation.arg 3)])
    (fun σ s => E1 G σ s ∧ s.gpr .r1 = G.stP) :=
  VP.ld (G := G) (fun σ s h => h.sp) fun σ s h => h.ldV (o := VG.Impl.Dsa.Arm.Generation.arg 3) (by decide)
    (by decide) ((h.argW (i := 3) (by decide)).trans (by rw [← h.hG]; rfl)) fun t u => WP.block_nil
      ⟨h.of_rest (u.rest (ws := [.r1]) (by simp)) u.mem, u.gpr⟩

/-- `state[1]` and `state[0]`. -/
theorem stWords_vp : VP (fun σ s => E1 G σ s ∧ s.gpr .r1 = G.stP) (.block [.ldr .r2 .r1 8, .ldr .r1 .r1 0])
    (fun σ s => E1 G σ s ∧ s.gpr .r2 = BitVec.ofNat 32 G.pLen ∧ s.gpr .r1 = BitVec.ofNat 32 G.k0) := by
  refine VP.taint [.r1] ⟨VG.Taint.hintOfSize VG.Arm.taint 256 (Taint.ofRegs [.r1])
      (.block [.ldr .r2 .r1 8, .ldr .r1 .r1 0]), rfl⟩
    (fun σ₁ σ₂ s₁ s₂ h₁ h₂ r hr => by simp only [List.mem_singleton] at hr; subst hr; rw [h₁.2, h₂.2])
    fun σ s ⟨h, r1⟩ => ?_
  have pre := h.pre
  have fit : G.stP.toNat + 32 ≤ 2 ^ 32 := by rw [← h.hG]; exact pre.nS
  have inS : ∀ d, d + 4 ≤ 32 → InRegions (s.rd ++ s.wr) (State.addr G.stP + BitVec.ofNat 64 d) 4 := fun d hd =>
    ⟨G.rSt, List.mem_append_right _ (by rw [h.wr, pre.wr, h.hG]; simp), Offset.contains_base _ hd (by omega_using [hd])⟩
  have l := pre.lens
  have v8 : σ.mem.readW (State.addr G.stP + BitVec.ofNat 64 8) 32 = BitVec.ofNat 32 G.pLen :=
    lo_word (by rw [← h.hG]; rfl)
  have v0 : σ.mem.readW (State.addr G.stP + BitVec.ofNat 64 0) 32 = BitVec.ofNat 32 G.k0 :=
    lo_word (by rw [BitVec.add_zero, ← h.hG]; rfl)
  refine VG.Proof.X25519.Arm.wp_ldr (a := State.addr G.stP + BitVec.ofNat 64 8) (by decide)
    (by rw [r1]; exact addr_add (by omega_using [fit])) (inS 8 (by decide)) fun s₁ u₁ => ?_
  refine VG.Proof.X25519.Arm.wp_ldr (a := State.addr G.stP + BitVec.ofNat 64 0) (by decide)
    (by rw [u₁.other _ (by decide), r1]; exact addr_add (by omega_using []))
    (by rw [u₁.rd, u₁.wr]; exact inS 0 (by decide)) fun t u => WP.block_nil ⟨?_, ?_, ?_⟩
  · exact (h.of_rest (u₁.rest (ws := [.r2]) (by simp)) u₁.mem).of_rest (u.rest (ws := [.r1]) (by simp)) u.mem
  · rw [u.other _ (by decide), u₁.gpr, h.stWord (by decide), v8]
  · rw [u.gpr, u₁.mem, h.stWord (by decide), v0]

/-- `state[0]` into `fSeedLeft`. -/
theorem seedLeft_vp :
    VP (fun σ s => E1 G σ s ∧ s.gpr .r2 = BitVec.ofNat 32 G.pLen ∧ s.gpr .r1 = BitVec.ofNat 32 G.k0)
      (.block (st .r1 fSeedLeft)) (E2 G) :=
  VP.st (G := G) (fun σ s h => h.1.sp) fun σ s ⟨h, r2, r1⟩ => by
    rw [← List.append_nil (st .r1 fSeedLeft)]
    exact h.stF (varOk_of (by decide)) (by decide) fun t gi R _ => WP.block_nil
      ⟨by rw [r1] at gi; exact gi, by rw [R.gpr _ (by decide), r2]⟩

/-- `cmp r2, #x`: whether the modulus's width is `x`. -/
theorem cmp_vp {x : BitVec 32} (hx : ∀ s, (Op2.imm x).eval s = some x) :
    VP (E2 G) (.block [.cmp .r2 (.imm x)])
      (fun σ s => E2 G σ s ∧ isa.eval .eq s = some (decide (G.pLen = x.toNat))) := by
  refine VP.taint [.r2] ⟨VG.Taint.hintOfSize VG.Arm.taint 256 (Taint.ofRegs [.r2])
      (.block [.cmp .r2 (.imm x)]), rfl⟩ (fun σ₁ σ₂ s₁ s₂ h₁ h₂ r hr => ?_) fun σ s h => ?_
  · simp only [List.mem_singleton] at hr; subst hr; rw [h₁.2, h₂.2]
  have l := h.1.pre.lens; rw [h.1.hG] at l
  refine wp_cmp (hx s) fun s' f z => WP.block_nil ⟨⟨h.1.of_rest (f.rest []) f.mem, by rw [f.gpr]; exact h.2⟩, ?_⟩
  rw [eval_eq, z, beq_sub_zero, beq_toNat, h.2, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by rcases l with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> decide)]

/-- A geometry's search and exit. -/
theorem gen_vp {g : Geo} {pL qL : Nat} (K : GeoOk g pL qL) (hex : ∃ σ, CIn σ ∧ mkG σ = G)
    (hp : G.pLen = pL) (hq : G.qLen = qL) {F : State → State → Prop} (hF : ∀ σ s, F σ s → E2 G σ s) :
    VP (WithTrial G F) g.generate (fun σ t => FO G (oOf G) σ t ∧ cRes G (oOf G) = sW G ∧ cOk G (oOf G)) := by
  have O := K.ok G hex hp hq
  have search := (search_vp (X := fun _ => True) O (by rw [hq]; exact K.hlb) (by decide)
    (by simp [upd]) (by decide) (by simp [upd, eV, fStatus, fSeedLeft]) (by decide)
    (by simp [upd, eV, fC, fSeedLeft])).mono (F' := WithTrial G F) (fun σ s h => ⟨⟨(hF σ s h.1).1, trivial⟩, h.2⟩) fun σ s h => h
  by_cases hf : cRes G (oOf G) = sW G ∧ cOk G (oOf G)
  · exact VP.seq (search.mono (fun _ _ h => h) fun σ s h => h.1)
      ((finish_vp O.hp O.hq _ hf.2 O.h32).mono (fun _ _ h => h) fun σ t h => ⟨h.1, hf.1, hf.2⟩)
  · exact VP.seq search (VP.of_false fun σ s h => hf h.2)

/-- The geometry the modulus's width selects. -/
theorem dispatch_vp {g1 g2 g3 : Geo} (K1 : GeoOk g1 128 20) (K2 : GeoOk g2 256 32) (K3 : GeoOk g3 384 32) :
    VP (WithTrial G (E1 G)) (dispatch g1 g2 g3)
      (fun σ t => FO G (oOf G) σ t ∧ cRes G (oOf G) = sW G ∧ cOk G (oOf G)) := by
  refine (introTrial (P := ∃ σ, CIn σ ∧ mkG σ = G) fun hex => ?_).mono
    (fun σ s h => ⟨⟨⟨σ, h.1.pre, h.1.hG⟩, h.1⟩, h.2⟩) fun _ _ h => h
  obtain ⟨σ₀, pre₀, hG₀⟩ := hex
  have hl := pre₀.lens'
  rw [hG₀] at hl
  unfold dispatch
  refine seqTrial stLoad_vp (seqTrial stWords_vp (seqTrial seedLeft_vp ?_))
  refine seqTrial (cmp_vp (G := G) (x := 128) fun s => op2_imm (by decide)) ?_
  have hc : ∀ {F : State → State → Prop} {b : Prop} [Decidable b],
      (∀ σ s, F σ s → isa.eval .eq s = some (decide b)) →
      ∀ σ₁ σ₂ s₁ s₂, F σ₁ s₁ → F σ₂ s₂ → isa.eval .eq s₁ = isa.eval .eq s₂ :=
    fun hF _ _ _ _ h₁ h₂ => by rw [hF _ _ h₁, hF _ _ h₂]
  have no : ∀ {F : State → State → Prop} {c : Prog isa} {Q : State → State → Prop} {b : Bool} {p : Prop}
      [Decidable p], ¬ (decide p = b) →
      VP (fun σ s => (F σ s ∧ isa.eval .eq s = some (decide p)) ∧ isa.eval .eq s = some b) c Q :=
    fun hb => VP.of_false fun σ s ⟨⟨_, e⟩, z⟩ => hb (by rw [e] at z; exact Option.some.inj z)
  rcases hl with ⟨h1, h1'⟩ | ⟨h2, h2'⟩ | ⟨h3, h3'⟩
  · refine iteTrial (hc fun σ s h => h.2) (gen_vp K1 ⟨σ₀, pre₀, hG₀⟩ h1 h1' fun σ s h => h.1.1)
      (ignoreTrial (no (by simp [h1])))
  · refine iteTrial (hc fun σ s h => h.2) (ignoreTrial (no (by simp [h2])))
      (seqTrial ((cmp_vp (G := G) (x := 0x100) fun s => op2_imm (by decide)).mono (fun σ s h => h.1.1) fun _ _ h => h)
        (iteTrial (hc fun σ s h => h.2) (gen_vp K2 ⟨σ₀, pre₀, hG₀⟩ h2 h2' fun σ s h => h.1.1) (ignoreTrial (no (by simp [h2])))))
  · refine iteTrial (hc fun σ s h => h.2) (ignoreTrial (no (by simp [h3])))
      (seqTrial ((cmp_vp (G := G) (x := 0x100) fun s => op2_imm (by decide)).mono (fun σ s h => h.1.1) fun _ _ h => h)
        (iteTrial (hc fun σ s h => h.2) (ignoreTrial (no (by simp [h3]))) (gen_vp K3 ⟨σ₀, pre₀, hG₀⟩ h3 h3' fun σ s h => h.1.1)))

end

/-! ## Restoring the registers -/

theorem loads_ok {g : Reg → BitVec 32} {B : BitVec 32} : ∀ (l : List (Reg × Nat)) (s : State)
    {rest : List Instr} {Q : State → Prop}, (l.map Prod.fst).Nodup → s.sp = B →
    (∀ p ∈ l, p.2 < 4096 ∧ InRegions (s.rd ++ s.wr) (State.addr (B + BitVec.ofNat 32 p.2)) 4 ∧
      s.mem.readW (State.addr (B + BitVec.ofNat 32 p.2)) 32 = g p.1) →
    (∀ t, Rest (l.map Prod.fst) s t → t.mem = s.mem → (∀ p ∈ l, t.gpr p.1 = g p.1) → WP isa (.block rest) t Q) →
    WP isa (.block (l.map (fun p => Instr.ldrSp p.1 p.2) ++ rest)) s Q
  | [], s, _, _, _, _, _, k => k s (Rest.refl _ _) rfl fun _ h => nomatch h
  | p :: l, s, rest, Q, hn, hsp, hl, k => by
    obtain ⟨h1, h2, h3⟩ := hl p List.mem_cons_self
    have hn' := List.nodup_cons.mp hn
    simp only [List.map_cons, List.cons_append]
    refine VG.Proof.Bignum.Arm.wp_loadStack h1 (by rw [hsp]) h2 fun s₁ u => ?_
    rw [h3] at u
    refine loads_ok (g := g) l s₁ hn'.2 (u.sp.trans hsp) (fun q hq => ?_) fun t R m hq => k t ?_ (m.trans u.mem) ?_
    · obtain ⟨a, b, c⟩ := hl q (List.mem_cons_of_mem _ hq)
      exact ⟨a, by rw [u.rd, u.wr]; exact b, by rw [u.mem]; exact c⟩
    · exact (u.rest List.mem_cons_self).trans (R.mono fun r hr => List.mem_cons_of_mem _ hr)
    · intro q hq'
      rcases List.mem_cons.mp hq' with rfl | hq'
      · rw [R.gpr _ hn'.1, u.gpr]
      · exact hq q hq'

/-- Done, the frame still allocated: the registers restored, and the results of `FO`. -/
structure Done (G : GP) (σ t : State) : Prop where
  pre : CIn σ
  hG : mkG σ = G
  sp : t.sp = G.sp
  rd : t.rd = σ.rd
  wr : t.wr = G.rFrame :: σ.wr
  regs : ∀ p ∈ VG.Impl.Dsa.Arm.Generation.saved, t.gpr p.1 = σ.gpr p.1
  fo : ∃ u, FO G (oOf G) σ u ∧ t.mem = u.mem ∧ t.gpr .r0 = u.gpr .r0
  res : cRes G (oOf G) = sW G
  ok : cOk G (oOf G)

theorem restore_vp {G : GP} :
    VP (fun σ t => FO G (oOf G) σ t ∧ cRes G (oOf G) = sW G ∧ cOk G (oOf G)) (.block restore) (Done G) := by
  show VP _ (.block (VG.Impl.Dsa.Arm.Generation.saved.map fun p => Instr.ldrSp p.1 p.2)) _
  refine VP.ldrSp (fun σ₁ σ₂ s₁ s₂ h₁ h₂ => by rw [h₁.1.sp, h₂.1.sp]) fun σ s ⟨h, hr, hk⟩ => ?_
  have spN := h.pre.spN; have spLo := h.pre.spLo; rw [h.hG] at spN
  rw [← List.append_nil (List.map _ _)]
  refine loads_ok (g := σ.gpr) (B := G.sp) _ s (by decide) h.sp (fun p hp => ?_) fun t R m hg => WP.block_nil
    ⟨h.pre, h.hG, R.sp.trans h.sp, R.rd.trans h.rd, R.wr.trans h.wr, hg, ⟨s, h, m, R.gpr _ (by decide)⟩, hr, hk⟩
  have hb := saved_ok p hp
  have ea : State.addr (G.sp + BitVec.ofNat 32 p.2) = State.addr G.sp + BitVec.ofNat 64 p.2 :=
    addr_add (by simp only [F] at *; omega_using [spN, hb])
  refine ⟨by omega_using [hb], ?_, by rw [ea]; exact h.saved p hp⟩
  rw [ea]
  exact ⟨G.rFrame, List.mem_append_right _ (by rw [h.wr]; exact List.mem_cons_self),
    Offset.contains_base _ (by simp only [F]; omega_using [hb]) (by simp only [F] at *; omega_using [hb])⟩

/-! ## The body -/

/-- The frame just allocated, for a call with the public parameters `G`. -/
abbrev AE (G : GP) (σ u : State) : Prop := u = allocated F σ ∧ CIn σ ∧ mkG σ = G

theorem entry_vp {G : GP} : VP (AE G) (.block entry) (E1 G) := by
  refine VP.of_ct (fun σ₁ σ₂ => ?_) fun σ u ⟨hu, hpre, hG⟩ => by subst hu hG; exact entry_ok hpre
  unfold entry
  refine (RelCT.block_append (M := isa) (l₁ := [.addSp .r12 0])
    ((addSp_ct 0).seq (spBlock_ct _ (by decide)))).mono (fun s₁ s₂ ⟨⟨h₁, _, g₁⟩, ⟨h₂, _, g₂⟩⟩ => ?_)
      fun _ _ _ => trivial
  subst h₁ h₂
  show σ₁.sp - BitVec.ofNat 32 F = σ₂.sp - BitVec.ofNat 32 F
  have e₁ : σ₁.sp = G.sp0 := by rw [← g₁]; rfl
  have e₂ : σ₂.sp = G.sp0 := by rw [← g₂]; rfl
  rw [e₁, e₂]

theorem body_vp {G : GP} {g1 g2 g3 : Geo} (K1 : GeoOk g1 128 20) (K2 : GeoOk g2 256 32) (K3 : GeoOk g3 384 32) :
    VP (WithTrial G (AE G)) (.seq (.block entry) (.seq (dispatch g1 g2 g3) (.block restore))) (Done G) :=
  seqTrial entry_vp ((dispatch_vp K1 K2 K3).seq restore_vp)

end VG.Proof.Dsa.Arm.Gen
