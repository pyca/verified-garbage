module

-- separate module: the WOTS+ chains' constant time and `Verified`, apart from XMSS's leaves (`XmssLeaves`), which build in parallel with the chains' proofs.
public import VerifiedGarbage.Proof.SlhDsa.Arm.WotsMain
public import VerifiedGarbage.Proof.SlhDsa.Arm.WotsTaint
public import VerifiedGarbage.Proof.Framework.Arm.RelCT
public import VerifiedGarbage.Proof.Framework.Arm.Taint
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Block

/-!
# SLH-DSA on ARMv7: `wotsLeaves4`, verified

As on AArch64 (`Proof/SlhDsa/AArch64/WotsCT.lean`): two runs of
`wotsLeaves4` from states of its precondition that agree on its public data
(`scratch`, `kp`, `sig` and `sp`; not `idx`, the seeds or the digits) leak
the same trace (`wots4_ct`). Each run's state satisfies, at every point of
the code, the invariants its correctness proof uses, at the same chain `i`
and step `j`, so two runs agree on the registers that address memory
(`baseR`, and `r6` in the chains); the blocks are constant time by the taint
analysis from those registers (`WotsTaint`); the calls of `thash4` by its
contract (`RelCT.call`), whose precondition `Base` gives in each run
(`tcall_rel`); and the loops' conditions, the Z flag, agree since each run's
counter is the same. Then `Verified` (`wots4_verified`), a call of it
(`wots4call_ok`), and what the cleanup of its callers needs: it has no frames
(`wots4_noFrames`) and calls nothing indirectly (`wots4_codeOk`), given the
same of `thash4`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.Wots4

open VG VG.Arm
open VG.Spec.SlhDsa
open VG.Impl.SlhDsa.Arm
open VG.Spec.Sha3 (bytesAt)
open VG.Arm.Scrub (CodeOk)

/-! ## Two runs, each with its own invariants -/

theorem relSeq {A₁ A₂ B₁ B₂ : State → Prop} {c₁ c₂ : Prog isa} {Q : State → State → Prop}
    (hct : RelCT isa (fun a b => A₁ a ∧ A₂ b) c₁ fun _ _ => True)
    (h₁ : ∀ a, A₁ a → WP isa c₁ a B₁) (h₂ : ∀ b, A₂ b → WP isa c₁ b B₂)
    (hr : RelCT isa (fun a b => B₁ a ∧ B₂ b) c₂ Q) : RelCT isa (fun a b => A₁ a ∧ A₂ b) (.seq c₁ c₂) Q :=
  RelCT.seq (RelCT.mono (RelCT.wp hct fun a b h => ⟨h₁ a h.1, h₂ b h.2⟩) (fun _ _ h => h) fun _ _ h => h.2) hr

/-- Code the taint analysis proves constant time from the registers `rs`. -/
theorem taintR {P : State → State → Prop} {c : Prog isa} (rs : List Reg)
    (hr : ∀ x y, P x y → ∀ r ∈ rs, x.gpr r = y.gpr r) (h : Ck rs c) : RelCT isa P c fun _ _ => True := by
  obtain ⟨hc, h⟩ := h
  exact RelCT.taint (A := taint) (Taint.ofRegs rs) (fun x y hp => Taint.agree_ofRegs (hr x y hp)) h

theorem wp_skip {s : State} {Q : State → Prop} (h : WP isa (.block []) s Q) : Q s := WP.block_nil_iff.mp h

theorem lays_of {p : Params} (hz : Sz p) : Lays (L p) := by
  have hl := hz.len
  rcases hz.nv with e | e | e <;> simp [Lays, L, hl, e]

/-! ## Two runs of the same `kp`, `scratch` and `sig` -/

section
variable {p : Params} {σ₁ σ₂ : State} {S sig : BitVec 32} {kp idx₁ idx₂ : Nat}
  {pk₁ a₁ sk₁ pk₂ a₂ sk₂ : List Byte}

theorem base_eq {hE₁ : Entry p σ₁ S sig kp idx₁ pk₁ a₁ sk₁} {hE₂ : Entry p σ₂ S sig kp idx₂ pk₂ a₂ sk₂}
    {a b : State} (ha : Base hE₁ a) (hb : Base hE₂ b) : ∀ r ∈ baseR, a.gpr r = b.gpr r := by
  intro r hr
  simp only [baseR, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [ha.r4, hb.r4]
  · rw [ha.r5, hb.r5]
  · rw [ha.r9, hb.r9]

theorem chain_eq {hE₁ : Entry p σ₁ S sig kp idx₁ pk₁ a₁ sk₁} {hE₂ : Entry p σ₂ S sig kp idx₂ pk₂ a₂ sk₂}
    {a b : State} (ha : Base hE₁ a) (hb : Base hE₂ b) {i : Nat}
    (h₁ : a.gpr .r6 = BitVec.ofNat 32 i) (h₂ : b.gpr .r6 = BitVec.ofNat 32 i) :
    ∀ r ∈ chainR, a.gpr r = b.gpr r := by
  intro r hr
  simp only [chainR, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · rw [ha.r4, hb.r4]
  · rw [ha.r5, hb.r5]
  · rw [h₁, h₂]
  · rw [ha.r9, hb.r9]

/-- `thash4`'s precondition, at the entry of its call after its arguments. -/
theorem args_pre {hE : Entry p σ₁ S sig kp idx₁ pk₁ a₁ sk₁} (hz : Sz p)
    {o st len : Nat} (hl : Lanes o st) (hlp : 0 < len) (hlm : len % 8 = 0)
    (hll : len ≤ st) (hlo : (famOf p).LenOk p.n len) {t u : State} (h : ArgsPost hE t u o st len) :
    (thash4Contract (famOf p) p.n).pre (u.callEntry.withRegions [] (t4wr S o st)) ∧
      Covers ([] ++ t4wr S o st) (u.rd ++ u.wr) ∧ Covers (t4wr S o st) u.wr := by
  have hn := hz.n32
  have hol : o + 4 * st ≤ 65536 := by rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  exact ⟨t4pre hE.scr_fit (by rcases hl with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide) hol h.args
      hlp hlm hll (by rcases hl with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega_using [hn]) hlo,
    t4cov (hE.scr_mem h.base.wr) hol⟩

/-- A call of `thash4` on the lanes at `o`, in two runs each with `Base`. -/
theorem tcall_rel (hE₁ : Entry p σ₁ S sig kp idx₁ pk₁ a₁ sk₁) (hE₂ : Entry p σ₂ S sig kp idx₂ pk₂ a₂ sk₂)
    (hsp : σ₁.sp = σ₂.sp) (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String)
    {o st len : Nat} (hl : Lanes o st) (hlp : 0 < len) (hlm : len % 8 = 0) (hll : len ≤ st)
    (hlo : (famOf p).LenOk p.n len) (hct : Ck baseR (.block (thashArgs o st len 4)))
    {P : State → State → Prop} (hP : ∀ a b, P a b → Base hE₁ a ∧ Base hE₂ b) :
    RelCT isa P (thashCall name T.code o st len) fun _ _ => True := by
  refine RelCT.seq (RelCT.mono (RelCT.wp (F₁ := fun u => ∃ t, ArgsPost hE₁ t u o st len)
      (F₂ := fun u => ∃ t, ArgsPost hE₂ t u o st len)
      (taintR baseR (fun a b h => base_eq (hP a b h).1 (hP a b h).2) hct) fun a b h =>
        ⟨WP.mono (targs_ok hE₁ (hP a b h).1) fun u h' => ⟨a, h'⟩,
          WP.mono (targs_ok hE₂ (hP a b h).2) fun u h' => ⟨b, h'⟩⟩) (fun _ _ h => h)
      fun _ _ h => h.2) ?_
  refine RelCT.call T.verified.1 T.verified.2.1 [] (t4wr S o st) fun a b ⟨⟨_, u₁⟩, ⟨_, u₂⟩⟩ => ?_
  obtain ⟨p₁, c₁, w₁⟩ := args_pre hz hl hlp hlm hll hlo u₁
  obtain ⟨p₂, c₂, w₂⟩ := args_pre (hE := hE₂) hz hl hlp hlm hll hlo u₂
  refine ⟨p₁, p₂, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, c₁, w₁, c₂, w₂⟩
  · rw [ce_gpr _ _ (by decide), ce_gpr _ _ (by decide), u₁.args.r0, u₂.args.r0]
  · rw [ce_gpr _ _ (by decide), ce_gpr _ _ (by decide), u₁.args.r1, u₂.args.r1]
  · rw [ce_gpr _ _ (by decide), ce_gpr _ _ (by decide), u₁.args.r2, u₂.args.r2]
  · rw [ce_gpr _ _ (by decide), ce_gpr _ _ (by decide), u₁.args.r3, u₂.args.r3]
  · rw [ce_gpr _ _ (by decide), ce_gpr _ _ (by decide), u₁.args.r4, u₂.args.r4]
  · simp only [State.withRegions_sp, State.callEntry_sp]; rw [u₁.base.sp, u₂.base.sp, hsp]

/-! ## The steps -/

theorem tcallA_rel (hE₁ : Entry p σ₁ S sig kp idx₁ pk₁ a₁ sk₁) (hE₂ : Entry p σ₂ S sig kp idx₂ pk₂ a₂ sk₂)
    (hsp : σ₁.sp = σ₂.sp) (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String)
    {P : State → State → Prop} (hP : ∀ a b, P a b → Base hE₁ a ∧ Base hE₂ b) :
    RelCT isa P (thashCall name T.code Layout.oA Layout.strideA (2 * (L p).n + 32)) fun _ _ => True := by
  have hn := hz.n32
  exact tcall_rel hE₁ hE₂ hsp hz T name (o := Layout.oA) (st := Layout.strideA) (len := 2 * (L p).n + 32)
    (Or.inl ⟨rfl, rfl⟩) (by show 0 < 2 * p.n + 32; omega_using [])
    (by show (2 * p.n + 32) % 8 = 0; have := hz.n8; omega_using [this])
    (by show 2 * p.n + 32 ≤ 128; omega_using [hn]) hz.fok.lenF (ck_argsA (lays_of hz)) hP

/-- A call of `thash4` on `A`, from `Base` to `Base`. -/
theorem tcallA_base (hE : Entry p σ₁ S sig kp idx₁ pk₁ a₁ sk₁) (hz : Sz p) (T : Thash4Impl p.family p.n)
    (name : String) {t : State} (hb : Base hE t) :
    WP isa (thashCall name T.code Layout.oA Layout.strideA (2 * (L p).n + 32)) t (Base hE) := by
  have hn := hz.n32
  exact tcall_ok hE hz T name (o := 2752) (st := 128) (len := 2 * p.n + 32) (Or.inl ⟨rfl, rfl⟩)
    (by omega_using []) (by have := hz.n8; omega_using [this]) (by omega_using [hn]) hz.fok.lenF hb
    fun _ hb' _ _ _ => hb'

/-- The branch of a step: the hash addresses and `F` unless `j = 15`. -/
theorem iteStep_ok (hE : Entry p σ₁ S sig kp idx₁ pk₁ a₁ sk₁) (hz : Sz p) (T : Thash4Impl p.family p.n)
    (name : String) {i j : Nat} (hj : j < 16) {t : State} (h : CapInv hE i j t) :
    WP isa (.ite .ne (.seq (.block (Wots.hashAdrs (L p))) (thashCall name T.code Layout.oA Layout.strideA
      (2 * (L p).n + 32))) (.block [])) t (Base hE) := by
  by_cases hj15 : j < 15
  · exact WP.ite true (by show some (!t.z) = _; rw [h.z, decide_eq_false (by omega_using [hj15])]; rfl)
      (fun _ => WP.seq (WP.mono (hashAdrs_ok hE hz hj15 h) fun _ h' => tcallA_base hE hz T name h'.1))
      fun e => absurd e (by decide)
  · exact WP.ite false (by show some (!t.z) = _; rw [h.z, decide_eq_true (by omega_using [hj15, hj])]; rfl)
      (fun e => absurd e (by decide)) fun _ => WP.block_nil h.base

theorem step_rel (hE₁ : Entry p σ₁ S sig kp idx₁ pk₁ a₁ sk₁) (hE₂ : Entry p σ₂ S sig kp idx₂ pk₂ a₂ sk₂)
    (hsp : σ₁.sp = σ₂.sp) (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String)
    {i j : Nat} (hi : i < p.len) (hj : j < 16) :
    RelCT isa (fun a b => (∃ m, StepInv hE₁ m i j a) ∧ ∃ m, StepInv hE₂ m i j b)
      (Wots.stepBody (L p) name T.code) fun _ _ => True := by
  refine relSeq (B₁ := CapInv hE₁ i j) (B₂ := CapInv hE₂ i j)
    (taintR chainR (fun _ _ ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩ => chain_eq h₁.base h₂.base h₁.r6 h₂.r6) (ck_cap (lays_of hz)))
    (fun _ ⟨_, h⟩ => WP.mono (capCmp_ok hE₁ hz hi hj h) fun _ h' => h'.1)
    (fun _ ⟨_, h⟩ => WP.mono (capCmp_ok hE₂ hz hi hj h) fun _ h' => h'.1)
    (relSeq (B₁ := Base hE₁) (B₂ := Base hE₂) ?_ (fun _ h => iteStep_ok hE₁ hz T name hj h)
      (fun _ h => iteStep_ok hE₂ hz T name hj h)
      (taintR [] (fun _ _ _ _ h => absurd h List.not_mem_nil) ck_step2))
  refine RelCT.ite (fun a b ⟨ha, hb⟩ => by show some (!a.z) = some (!b.z); rw [ha.z, hb.z]) ?_
    (RelCT.mono (taintR [] (fun _ _ _ _ h => absurd h List.not_mem_nil) ck_nil) (fun _ _ h => h) fun _ _ h => h)
  by_cases hj15 : j < 15
  · exact RelCT.mono (relSeq (A₁ := CapInv hE₁ i j) (A₂ := CapInv hE₂ i j) (B₁ := Base hE₁) (B₂ := Base hE₂)
      (taintR chainR (fun _ _ ⟨ha, hb⟩ => chain_eq ha.base hb.base ha.r6 hb.r6) (ck_hashAdrs (lays_of hz)))
      (fun _ h => WP.mono (hashAdrs_ok hE₁ hz hj15 h) fun _ h' => h'.1)
      (fun _ h => WP.mono (hashAdrs_ok hE₂ hz hj15 h) fun _ h' => h'.1)
      (tcallA_rel hE₁ hE₂ hsp hz T name fun _ _ h => h)) (fun _ _ h => h.1) fun _ _ h => h
  · exact RelCT.of_false fun a _ ⟨⟨ha, _⟩, e⟩ => by
      rw [show isa.eval .ne a = some (!a.z) from rfl, ha.z, decide_eq_true (by omega_using [hj15, hj])] at e
      cases e

theorem eval_ne (s : State) : isa.eval .ne s = some (!s.z) := rfl

theorem EndInv.base {hE : Entry p σ₁ S sig kp idx₁ pk₁ a₁ sk₁} {m : Mem} {i : Nat} {t : State}
    (h : EndInv hE m i t) : Base hE t := by
  obtain ⟨_, _, hb, _⟩ := h; exact hb

theorem EndInv.r6 {hE : Entry p σ₁ S sig kp idx₁ pk₁ a₁ sk₁} {m : Mem} {i : Nat} {t : State}
    (h : EndInv hE m i t) : t.gpr .r6 = BitVec.ofNat 32 i := by
  obtain ⟨u, hu, _, hg, _⟩ := h
  rw [hg _ (by decide) (by decide), hu.r6]

/-- The 16 steps of chain `i`. -/
theorem steps_rel (hE₁ : Entry p σ₁ S sig kp idx₁ pk₁ a₁ sk₁) (hE₂ : Entry p σ₂ S sig kp idx₂ pk₂ a₂ sk₂)
    (hsp : σ₁.sp = σ₂.sp) (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String)
    {i : Nat} (hi : i < p.len) :
    RelCT isa (fun a b => (∃ m, StepInv hE₁ m i 0 a) ∧ ∃ m, StepInv hE₂ m i 0 b)
      (.loop (Wots.stepBody (L p) name T.code) .ne)
      (fun a b => (∃ m, EndInv hE₁ m i a) ∧ ∃ m, EndInv hE₂ m i b) := by
  refine RelCT.mono (RelCT.loop (fun n a b => 1 ≤ n ∧ n ≤ 16 ∧ (∃ m, StepInv hE₁ m i (16 - n) a) ∧
      ∃ m, StepInv hE₂ m i (16 - n) b) (fun n => ?_) 16) (fun _ _ h => ⟨by decide, by decide, h⟩) fun _ _ h => h
  by_cases h₁ : 1 ≤ n
  swap
  · exact RelCT.of_false fun _ _ h => h₁ h.1
  by_cases h₂ : n ≤ 16
  swap
  · exact RelCT.of_false fun _ _ h => h₂ h.2.1
  have hst := step_rel hE₁ hE₂ hsp hz T name (j := 16 - n) hi (by omega_using [h₁])
  by_cases e : 16 - n = 15
  · refine RelCT.mono (RelCT.wp (F₁ := fun (u : State) => (∃ m, EndInv hE₁ m i u) ∧ u.z = true)
        (F₂ := fun (u : State) => (∃ m, EndInv hE₂ m i u) ∧ u.z = true) hst
        fun a b ⟨⟨m, ha⟩, ⟨m', hb⟩⟩ => by
          rw [e] at ha hb
          exact ⟨WP.mono (stepLast_ok hE₁ hz T name hi ha) fun u ⟨hu, hz'⟩ => ⟨⟨m, hu⟩, hz'⟩,
            WP.mono (stepLast_ok hE₂ hz T name hi hb) fun u ⟨hu, hz'⟩ => ⟨⟨m', hu⟩, hz'⟩⟩)
      (fun _ _ ⟨_, _, h⟩ => h) fun a b ⟨_, ⟨ha, za⟩, ⟨hb, zb⟩⟩ => ?_
    refine ⟨by rw [eval_ne, eval_ne, za, zb], fun _ => ⟨ha, hb⟩, fun ht => ?_⟩
    rw [eval_ne, za] at ht; cases ht
  · refine RelCT.mono (RelCT.wp
        (F₁ := fun (u : State) => (∃ m, StepInv hE₁ m i (16 - n + 1) u) ∧ u.z = false)
        (F₂ := fun (u : State) => (∃ m, StepInv hE₂ m i (16 - n + 1) u) ∧ u.z = false) hst
        fun a b ⟨⟨m, ha⟩, ⟨m', hb⟩⟩ =>
          ⟨WP.mono (step_ok hE₁ hz T name hi (by omega_using [h₁, e]) ha) fun u ⟨hu, hz'⟩ =>
            ⟨⟨m, hu⟩, by rw [hz', decide_eq_false (by omega_using [h₁, e])]⟩,
          WP.mono (step_ok hE₂ hz T name hi (by omega_using [h₁, e]) hb) fun u ⟨hu, hz'⟩ =>
            ⟨⟨m', hu⟩, by rw [hz', decide_eq_false (by omega_using [h₁, e])]⟩⟩)
      (fun _ _ ⟨_, _, h⟩ => h) fun a b ⟨_, ⟨ha, za⟩, ⟨hb, zb⟩⟩ => ?_
    refine ⟨by rw [eval_ne, eval_ne, za, zb], fun hf => ?_, fun _ => ?_⟩
    · rw [eval_ne, za] at hf; cases hf
    · rw [show 16 - n + 1 = 16 - (n - 1) by omega_using [h₁, h₂, e]] at ha hb
      exact ⟨n - 1, by omega_using [h₁], by omega_using [h₁, h₂, e], by omega_using [h₂], ha, hb⟩

/-! ## The chains -/

/-- The rest of the head of chain `i`, after the private key values'
addresses: `PRF`, the type `WOTS_HASH`. -/
abbrev headRest (p : Params) (name : String) (T : Thash4Impl p.family p.n) : Prog isa :=
  .seq (thashCall name T.code Layout.oA Layout.strideA (2 * (L p).n + 32))
    (.seq (.block (Wots.hashType (L p))) (.block []))

/-- After the private key values' addresses. -/
def H1 (hE : Entry p σ₁ S sig kp idx₁ pk₁ a₁ sk₁) (name : String) (T : Thash4Impl p.family p.n) (i : Nat)
    (t : State) : Prop :=
  Base hE t ∧ t.gpr .r6 = BitVec.ofNat 32 i ∧ ∃ m, WP isa (headRest p name T) t (StepInv hE m i 0)

/-- After `PRF`. -/
def H2 (hE : Entry p σ₁ S sig kp idx₁ pk₁ a₁ sk₁) (i : Nat) (t : State) : Prop :=
  Base hE t ∧ t.gpr .r6 = BitVec.ofNat 32 i ∧
    ∃ m, WP isa (.seq (.block (Wots.hashType (L p))) (.block [])) t (StepInv hE m i 0)

theorem h1_ok (hE : Entry p σ₁ S sig kp idx₁ pk₁ a₁ sk₁) (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String)
    {i : Nat} (hi : i < p.len) {t : State} (h : ChainInv hE i t) :
    WP isa (Wots.prfLanes (L p)) t (H1 hE name T i) := by
  have W := chainHead_ok hE hz T name hi h.base h.r6 (fun k hk => (h.lanes k hk).a20)
    (X := .block []) (Q := StepInv hE t.mem i 0) fun u hu => WP.block_nil hu
  exact WP.mono (WP.and (prfs_ok hE hz hi h.base h.r6 fun k hk => (h.lanes k hk).a20) (WP.seq_iff.mp W))
    fun u ⟨⟨hb, hg, _⟩, hw⟩ => ⟨hb, by rw [hg _ (by decide), h.r6], t.mem, hw⟩

theorem h2_ok (hE : Entry p σ₁ S sig kp idx₁ pk₁ a₁ sk₁) (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String)
    {i : Nat} {t : State} (h : H1 hE name T i t) :
    WP isa (thashCall name T.code Layout.oA Layout.strideA (2 * (L p).n + 32)) t (H2 hE i) := by
  have hn := hz.n32
  obtain ⟨hb, hr, m, hw⟩ := h
  exact WP.mono (WP.and (tcall_ok hE hz T name (o := 2752) (st := 128) (len := 2 * p.n + 32) (Or.inl ⟨rfl, rfl⟩)
      (by omega_using []) (by have := hz.n8; omega_using [this]) (by omega_using [hn]) hz.fok.lenF hb
      (Q := fun t' => Base hE t' ∧ t'.gpr .r6 = t.gpr .r6) fun t' hb' hcs _ _ =>
        ⟨hb', hcs _ (by decide) (by decide)⟩) (WP.seq_iff.mp hw))
    fun u ⟨⟨hb', hcs⟩, hw'⟩ => ⟨hb', by rw [hcs, hr], m, hw'⟩

/-- Chain `i` of the four lanes. -/
theorem chain_rel (hE₁ : Entry p σ₁ S sig kp idx₁ pk₁ a₁ sk₁) (hE₂ : Entry p σ₂ S sig kp idx₂ pk₂ a₂ sk₂)
    (hsp : σ₁.sp = σ₂.sp) (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String)
    {i : Nat} (hi : i < p.len) :
    RelCT isa (fun a b => ChainInv hE₁ i a ∧ ChainInv hE₂ i b) (Wots.chainBody (L p) name T.code)
      fun _ _ => True :=
  relSeq (B₁ := H1 hE₁ name T i) (B₂ := H1 hE₂ name T i)
    (taintR chainR (fun _ _ h => chain_eq h.1.base h.2.base h.1.r6 h.2.r6) (ck_prf (lays_of hz)))
    (fun _ h => h1_ok hE₁ hz T name hi h) (fun _ h => h1_ok hE₂ hz T name hi h)
  (relSeq (B₁ := H2 hE₁ i) (B₂ := H2 hE₂ i) (tcallA_rel hE₁ hE₂ hsp hz T name fun _ _ h => ⟨h.1.1, h.2.1⟩)
    (fun _ h => h2_ok hE₁ hz T name h) (fun _ h => h2_ok hE₂ hz T name h)
  (relSeq (B₁ := fun t => ∃ m, StepInv hE₁ m i 0 t) (B₂ := fun t => ∃ m, StepInv hE₂ m i 0 t)
    (taintR baseR (fun _ _ h => base_eq h.1.1 h.2.1) (ck_hashType (lays_of hz)))
    (fun _ ⟨_, _, m, hw⟩ => WP.mono (WP.seq_iff.mp hw) fun _ hv => ⟨m, wp_skip hv⟩)
    (fun _ ⟨_, _, m, hw⟩ => WP.mono (WP.seq_iff.mp hw) fun _ hv => ⟨m, wp_skip hv⟩)
  (RelCT.seq (steps_rel hE₁ hE₂ hsp hz T name hi)
    (taintR chainR (fun _ _ ⟨⟨_, ha⟩, ⟨_, hb⟩⟩ => chain_eq ha.base hb.base ha.r6 hb.r6) (ck_end (lays_of hz))))))

/-- The `len` chains. -/
theorem chains_rel (hE₁ : Entry p σ₁ S sig kp idx₁ pk₁ a₁ sk₁) (hE₂ : Entry p σ₂ S sig kp idx₂ pk₂ a₂ sk₂)
    (hsp : σ₁.sp = σ₂.sp) (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String) :
    RelCT isa (fun a b => ChainInv hE₁ 0 a ∧ ChainInv hE₂ 0 b) (.loop (Wots.chainBody (L p) name T.code) .ne)
      (fun a b => ChainInv hE₁ p.len a ∧ ChainInv hE₂ p.len b) := by
  have hl : 1 ≤ p.len := by have := hz.len; omega_using [this]
  refine RelCT.mono (RelCT.loop (fun n a b => 1 ≤ n ∧ n ≤ p.len ∧ ChainInv hE₁ (p.len - n) a ∧
      ChainInv hE₂ (p.len - n) b) (fun n => ?_) p.len)
    (fun _ _ h => ⟨hl, Nat.le_refl _, by rw [Nat.sub_self]; exact h.1, by rw [Nat.sub_self]; exact h.2⟩) fun _ _ h => h
  by_cases h₁ : 1 ≤ n
  swap
  · exact RelCT.of_false fun _ _ h => h₁ h.1
  by_cases h₂ : n ≤ p.len
  swap
  · exact RelCT.of_false fun _ _ h => h₂ h.2.1
  have hi : p.len - n < p.len := by omega_using [h₁, h₂]
  let X := fun (u : State) => u.z = decide (p.len - n + 1 = p.len)
  refine RelCT.mono (RelCT.wp (F₁ := fun (u : State) => ChainInv hE₁ (p.len - n + 1) u ∧ X u)
      (F₂ := fun (u : State) => ChainInv hE₂ (p.len - n + 1) u ∧ X u)
      (chain_rel hE₁ hE₂ hsp hz T name hi)
      fun a b ⟨ha, hb⟩ => ⟨chainBody_ok hE₁ hz T name hi ha, chainBody_ok hE₂ hz T name hi hb⟩)
    (fun _ _ ⟨_, _, h⟩ => h) fun a b ⟨_, ⟨ha, za⟩, ⟨hb, zb⟩⟩ => ?_
  have ea : isa.eval .ne a = some (!decide (p.len - n + 1 = p.len)) := by rw [eval_ne, za]
  have eb : isa.eval .ne b = some (!decide (p.len - n + 1 = p.len)) := by rw [eval_ne, zb]
  refine ⟨by rw [ea, eb], fun hf => ?_, fun ht => ?_⟩
  · by_cases e : p.len - n + 1 = p.len
    · rw [e] at ha hb; exact ⟨ha, hb⟩
    · rw [ea, decide_eq_false e] at hf; cases hf
  · by_cases e : p.len - n + 1 = p.len
    · rw [ea, decide_eq_true e] at ht; cases ht
    · rw [show p.len - n + 1 = p.len - (n - 1) by omega_using [h₁, h₂, e]] at ha hb
      exact ⟨n - 1, by omega_using [h₁], by omega_using [h₁, h₂, e], by omega_using [h₂], ha, hb⟩

/-! ## The public keys, and the whole function -/

theorem leaves_rel (hE₁ : Entry p σ₁ S sig kp idx₁ pk₁ a₁ sk₁) (hE₂ : Entry p σ₂ S sig kp idx₂ pk₂ a₂ sk₂)
    (hsp : σ₁.sp = σ₂.sp) (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String) :
    RelCT isa (fun a b => ChainInv hE₁ p.len a ∧ ChainInv hE₂ p.len b) (Wots.leaves (L p) name T.code)
      fun _ _ => True := by
  have hl := hz.len
  have hlm : (p.n + 32 + p.len * p.n) % 8 = 0 := by rw [hl]; rcases hz.nv with e | e | e <;> rw [e]
  have hll : p.n + 32 + p.len * p.n ≤ 2208 := by rw [hl]; rcases hz.nv with e | e | e <;> rw [e] <;> decide
  have hc : ∀ {σ : State} {idx : Nat} {pk a sk : List Byte} (E : Entry p σ S sig kp idx pk a sk) {t : State},
      ChainInv E p.len t →
      WP isa (thashCall name T.code Layout.oB Layout.strideB ((L p).n + 32 + (L p).len * (L p).n)) t (Base E) := by
    intro _ _ _ _ _ E _ h
    exact tcall_ok E hz T name (o := 3264) (st := 2208) (len := p.n + 32 + p.len * p.n) (Or.inr ⟨rfl, rfl⟩)
      (by omega_using []) hlm hll hz.fok.lenT h.base fun _ hb _ _ _ => hb
  exact relSeq (B₁ := Base hE₁) (B₂ := Base hE₂)
    (tcall_rel hE₁ hE₂ hsp hz T name (o := Layout.oB) (st := Layout.strideB)
      (len := (L p).n + 32 + (L p).len * (L p).n) (Or.inr ⟨rfl, rfl⟩)
      (by show 0 < p.n + 32 + p.len * p.n; omega_using []) hlm hll hz.fok.lenT (ck_argsB (lays_of hz))
      fun _ _ h => ⟨h.1.base, h.2.base⟩)
    (fun _ h => hc hE₁ h) (fun _ h => hc hE₂ h)
    (taintR baseR (fun _ _ h => base_eq h.1 h.2) (ck_leaf (lays_of hz)))

theorem wots_rel (hE₁ : Entry p σ₁ S sig kp idx₁ pk₁ a₁ sk₁) (hE₂ : Entry p σ₂ S sig kp idx₂ pk₂ a₂ sk₂)
    (hsp : σ₁.sp = σ₂.sp) (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String) :
    RelCT isa (fun a b => a = σ₁ ∧ b = σ₂) (Wots.wotsLeaves4 (L p) name T.code) fun _ _ => True :=
  relSeq (B₁ := ChainInv hE₁ 0) (B₂ := ChainInv hE₂ 0)
    (taintR _ (fun _ _ ⟨e₁, e₂⟩ r hr => by
      rw [e₁, e₂]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [hE₁.r0, hE₂.r0]
      · rw [hE₁.r1, hE₂.r1]
      · rw [hE₁.r3, hE₂.r3]) (ck_start (lays_of hz)))
    (fun _ e => by rw [e]; exact start_ok hE₁ hz) (fun _ e => by rw [e]; exact start_ok hE₂ hz)
  (RelCT.seq (chains_rel hE₁ hE₂ hsp hz T name)
  (relSeq (B₁ := Base hE₁) (B₂ := Base hE₂) (leaves_rel hE₁ hE₂ hsp hz T name)
    (fun _ h => WP.mono (leaves_ok hE₁ hz T name h) fun _ h' => h'.1)
    (fun _ h => WP.mono (leaves_ok hE₂ hz T name h) fun _ h' => h'.1)
    (taintR baseR (fun _ _ h => base_eq h.1 h.2) ck_restore)))

end

/-- `wotsLeaves4` is constant time. -/
theorem wots4_ct {p : Params} (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String) :
    ConstantTime isa (wots4Contract p).pre (wots4Contract p).pub (Wots.wotsLeaves4 (L p) name T.code) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂
  obtain ⟨_, _, hE₁⟩ := entry_of h₁ rfl rfl rfl
  obtain ⟨_, _, hE₂⟩ := entry_of h₂ hp.1.symm hp.2.2.1.symm (congrArg BitVec.toNat hp.2.1.symm)
  exact (wots_rel hE₁ hE₂ hp.2.2.2 hz T name _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

/-! ## A state satisfying the precondition -/

/-- The witness: zeros everywhere; `scratch` at `0x100000`, `sig` at
`0x10000`, `kp` and `idx` 0. -/
def wsat (p : Params) : State where
  gpr r := match r with
    | .r0 => 0x100000 | .r3 => 0x10000 | _ => 0
  sp := 0x200000
  n := false
  z := false
  c := false
  v := false
  mem := satMem 0x100000 p.n
  rd := []
  wr := [⟨State.addr 0x100000, scratchLen⟩, ⟨State.addr 0x10000, p.len * p.n⟩]

theorem bytesAt_zero (a : Addr) (l : Nat) : bytesAt (fun _ => 0) a l = List.replicate l 0 := by
  refine List.eq_replicate_iff.mpr ⟨by simp [bytesAt], fun b hb => ?_⟩
  simp only [bytesAt, List.mem_map, List.mem_range] at hb
  obtain ⟨i, _, rfl⟩ := hb
  rfl

theorem wsat_pre {p : Params} (hz : Sz p) : (wots4Contract p).pre (wsat p) := by
  have hn := hz.n32
  have hl := hz.len
  have hln : p.len * p.n ≤ 2144 := by rw [hl]; rcases hz.nv with e | e | e <;> rw [e] <;> decide
  have hS : (State.addr (0x100000 : BitVec 32)).toNat = 0x100000 := rfl
  have hG : (State.addr (0x10000 : BitVec 32)).toNat = 0x10000 := rfl
  refine ⟨⟨rfl, rfl, by show (0x100000 : BitVec 32).toNat + scratchLen ≤ _; decide,
    by show (State.addr (0x10000 : BitVec 32)).toNat + p.len * p.n ≤ _; rw [hG]; omega_using [hln],
    Offset.disjoint_of_le (by show (State.addr (0x10000 : BitVec 32)).toNat + p.len * p.n ≤
        (State.addr (0x100000 : BitVec 32)).toNat; rw [hG, hS]; omega_using [hln])
      (by show (State.addr (0x100000 : BitVec 32)).toNat + Layout.oSigTmp ≤ _; rw [hS]; decide),
    fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩,
    ⟨List.replicate p.n 0, List.replicate 16 0,
      fun k hk => satLane (S := 0x100000) (o := Layout.laneA k) ⟨by simp only [Layout.laneA, Layout.oA, Layout.strideA, Layout.oMid]; omega, by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega⟩,
      fun k hk => satLane (S := 0x100000) (o := Layout.laneB k) ⟨by simp only [Layout.laneB, Layout.oB, Layout.strideB, Layout.oMid]; omega, by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega⟩,
      fun k hk => satLane (S := 0x100000) (o := Layout.laneA k + p.n) ⟨by simp only [Layout.laneA, Layout.oA, Layout.strideA, Layout.oMid]; omega, by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega⟩,
      fun k hk => satLane (S := 0x100000) (o := Layout.laneB k + p.n) ⟨by simp only [Layout.laneB, Layout.oB, Layout.strideB, Layout.oMid]; omega, by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega⟩,
      satMem_mid p 0x100000⟩,
    rfl, by show (0 + 4) * p.n ≤ 32 * Layout.nodeSlots; rw [nodeSlots_eq]; omega_using [hn],
    by show (0 : BitVec 32).toNat < 2 ^ 31; decide, fun i hi => ?_⟩
  show ((satMem (0x100000 : BitVec 32) p.n) (at' 0x100000 (Layout.oDigits + i))).toNat < 16
  rw [satMem_off (by simp only [Layout.oDigits, Layout.oMid]; omega) (by simp only [Layout.oDigits]; have := hz.n32; omega)]
  decide

/-! ## `Verified` -/

/-- `wotsLeaves4` meets `wots4Contract`, for every implementation of `thash4`. -/
theorem wots4_verified {p : Params} (hz : Sz p) (T : Thash4Impl p.family p.n) (name : String) :
    Verified Arm.target (Wots.wotsLeaves4 ⟨p.n, p.len⟩ name T.code) (wots4Contract p) :=
  ⟨wots4_correct hz T name, wots4_ct hz T name, ⟨wsat p, wsat_pre hz⟩⟩

/-! ## Frames, indirect calls, and calls of `wotsLeaves4` -/

/-- `wotsLeaves4` has no frames, as `thash4`. -/
theorem wots4_noFrames (L : Layout) (name : String) {t4 : Prog isa} (h : t4.noFrames = true) :
    (Wots.wotsLeaves4 L name t4).noFrames = true := by
  simp [Wots.wotsLeaves4, Wots.start, Wots.chainBody, Wots.stepBody, Wots.capture, Wots.prfLanes, Wots.toB, Wots.leaves, thashCall,
    Code.noFrames, h]

/-- What the cleanup of its callers needs of `wotsLeaves4`: no frame and no
indirect call, given the same of `thash4`. -/
theorem wots4_codeOk (L : Layout) (name : String) {t4 : Prog isa} (h : Arm.Scrub.CodeOk t4 0) :
    Arm.Scrub.CodeOk (Wots.wotsLeaves4 L name t4) 0 := by
  have hcl : ∀ o st len, CodeOk (thashCall name t4 o st len) 0 := fun _ _ _ =>
    CodeOk.seq (CodeOk.block _) (CodeOk.call h)
  have step : CodeOk (Wots.stepBody L name t4) 0 :=
    CodeOk.seq (CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.loop (CodeOk.block _))) (CodeOk.block _))
      (CodeOk.seq (CodeOk.ite (CodeOk.seq (CodeOk.block _) (hcl _ _ _)) (CodeOk.block _)) (CodeOk.block _))
  have chain : CodeOk (Wots.chainBody L name t4) 0 :=
    CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.loop (CodeOk.block _))) (CodeOk.seq (hcl _ _ _)
      (CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.loop step)
        (CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.loop (CodeOk.block _))) (CodeOk.block _)))))
  have leaves : CodeOk (Wots.leaves L name t4) 0 :=
    CodeOk.seq (hcl _ _ _) (CodeOk.seq (CodeOk.block _) (CodeOk.loop (CodeOk.block _)))
  exact CodeOk.seq (CodeOk.seq (CodeOk.block _) (CodeOk.seq (CodeOk.loop (CodeOk.block _)) (CodeOk.block _)))
    (CodeOk.seq (CodeOk.loop chain) (CodeOk.seq leaves (CodeOk.block _)))

/-- A call of `wotsLeaves4`, given its precondition at the call's entry
(narrowed to the regions `rd` and `wr`): it calls `thash4`, and has no
frames (`WP.callCalls`). -/
theorem wots4call_ok {p : Params} (hz : Sz p) (T : Thash4Impl p.family p.n) (name wn : String) {s : State}
    {rd wr : List Region} (hpre : (wots4Contract p).pre (s.callEntry.withRegions rd wr))
    (hc : Covers (rd ++ wr) (s.rd ++ s.wr)) (hw : Covers wr s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → Frame wr s.mem s'.mem →
      (∀ r ∈ preserved, r ≠ .lr → s'.gpr r = s.gpr r) →
      (wots4Contract p).post (s.callEntry.withRegions rd wr) (s'.withRegions rd wr) → Q s') :
    WP isa (.call wn (Wots.wotsLeaves4 ⟨p.n, p.len⟩ name T.code)) s Q :=
  WP.callCalls (wots4_correct hz T name) hpre hc hw (fun s' h₁ h₂ h₃ h₄ h₅ _ h₇ => hQ s' h₁ h₂ h₃ h₄ h₅ h₇)
    (wots4_noFrames _ name T.noFrames)

end VG.Proof.SlhDsa.Arm.Wots4
