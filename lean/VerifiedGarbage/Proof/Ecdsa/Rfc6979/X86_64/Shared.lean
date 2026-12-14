module

public import VerifiedGarbage.Impl.Ecdsa.Rfc6979.X86_64.Shared
public import VerifiedGarbage.Proof.Framework.X86_64.SlotData
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.TableSat
public import VerifiedGarbage.Proof.Framework.X86_64.TableFill
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubUp
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Scrub
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Generic
import VerifiedGarbage.Proof.Framework.X86_64.ScrubCall
import VerifiedGarbage.Proof.EcKey.X86_64.Scrub.Out
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.Frame
import VerifiedGarbage.Proof.Framework.X86_64.StackArgScratch
import VerifiedGarbage.Proof.Framework.X86_64.ForwardSlots
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Sig
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.TableSat

/-!
# Deterministic ECDSA on x86-64: the signing functions' wrappers

The internal function `vg_ecdsa_rfc6979_sign_q<Q>` (`Cfg.driver`) is
`vg_ecdsa_<curve>_sign`'s code (`signCode`) with `n`, the number of
candidates and `core` read from slots above its return address
(`driver_slotted`), which `vg_ecdsa_<curve>_sign` (`Cfg.wrapper`) fills.
`vg_ecdsa_rfc6979_sign` (`Cfg.driverG`, `Generic.lean`) reads `Q` from a slot
too, which `Cfg.wrapperG` fills. Both wrappers are `Cfg.wrapperX`, whose
proofs here take their driver's.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.X86_64.Shared

open VG VG.X86_64 VG.Impl.Ecdsa.Rfc6979.X86_64
open VG.Impl.Ecdsa.Rfc6979.X86_64.Shared (frameBytes slotCore slotTries slotN)

section
variable {ds : List (Nat × BitVec 64)} {off : Nat}

theorem fa_refl : ∀ l : List Instr, List.Forall₂ (InstrD ds off) l l
  | [] => .nil
  | i :: l => .cons (.refl i) (fa_refl l)

theorem fa_append {a a' b b' : List Instr} (ha : List.Forall₂ (InstrD ds off) a a')
    (hb : List.Forall₂ (InstrD ds off) b b') : List.Forall₂ (InstrD ds off) (a ++ b) (a' ++ b') := by
  induction ha with
  | nil => exact hb
  | cons h _ ih => exact .cons h ih

theorem fa_flatMap {f g : Nat → List Instr} (h : ∀ j, List.Forall₂ (InstrD ds off) (f j) (g j)) :
    ∀ l : List Nat, List.Forall₂ (InstrD ds off) (l.flatMap f) (l.flatMap g)
  | [] => .nil
  | j :: l => by simp only [List.flatMap_cons]; exact fa_append (h j) (fa_flatMap h l)

end

/-- The slots of the driver's functions: `core`'s. -/
abbrev fnSlots (c : Cfg) : List (Nat × String) := [(slotCore, c.coreN)]

theorem push_frameBytes : (Instr.push Cfg.pushRs).frameBytes = frameBytes := rfl

/-- The data slot of the `k`th word of `dataVals`. -/
theorem slot_mem (c : Cfg) {k : Nat} {v : BitVec 64} (h : c.dataVals[k]? = some v) :
    (8 * (k + 2), v) ∈ c.dataSlots :=
  List.mem_map.mpr ⟨(v, k), List.mem_zipIdx_iff_getElem?.mpr h, rfl⟩

theorem tries_mem (c : Cfg) (ht : c.tries < 2 ^ 32) :
    (slotTries, (BitVec.ofNat 32 c.tries).setWidth 64) ∈ c.dataSlots := by
  have e : (BitVec.ofNat 32 c.tries).setWidth 64 = BitVec.ofNat 64 c.tries := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := c.tries % 2 ^ 32) (by omega), Nat.mod_eq_of_lt ht,
      Nat.mod_eq_of_lt (by omega)]
  rw [e]; exact slot_mem c (k := 0) rfl

theorem n_mem (c : Cfg) (hb : c.big = false) {j : Nat} (hj : j < c.w) : (slotN j, c.nWord j) ∈ c.dataSlots := by
  have h := slot_mem c (k := j + 1) (v := c.nWord j) (by
    simp only [Cfg.dataVals, hb, Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_map,
      List.getElem?_range hj, Option.map_some])
  rwa [show 8 * (j + 1 + 2) = slotN j by simp only [slotN]; omega] at h

theorem subWord_fa (c : Cfg) (hb : c.big = false) {j : Nat} (hj : j < c.w) :
    List.Forall₂ (InstrD c.dataSlots frameBytes) (c.subWord j) (c.subWordS j) := by
  simp only [Cfg.subWord, Cfg.subWordS]
  refine fa_append (fa_refl _) (.cons (.refl _) (.cons (.imm64 (n_mem c hb hj) (by decide)) (fa_refl _)))

theorem reduce_fa (c : Cfg) (hb : c.big = false) :
    List.Forall₂ (InstrD c.dataSlots frameBytes) c.reduce c.reduceS := by
  simp only [Cfg.reduce, Cfg.reduceS]
  refine fa_append (fa_append (fa_append (fa_refl _) ?_) (fa_refl _)) (fa_refl _)
  have : ∀ l : List Nat, (∀ j ∈ l, j < c.w) →
      List.Forall₂ (InstrD c.dataSlots frameBytes) (l.flatMap c.subWord) (l.flatMap c.subWordS) := by
    intro l hl
    induction l with
    | nil => exact .nil
    | cons j l ih =>
      simp only [List.flatMap_cons]
      exact fa_append (subWord_fa c hb (hl j (List.mem_cons_self ..)))
        (ih fun k hk => hl k (List.mem_cons_of_mem _ hk))
  exact this _ fun j hj => List.mem_range.mp hj

/-- The frame's body, with the constants and `core` from the slots. -/
theorem body_slotted (c : Cfg) (ht : c.tries < 2 ^ 32) :
    SlottedD (fnSlots c) c.dataSlots frameBytes c.body c.bodyS := by
  have hprep : SlottedD (fnSlots c) c.dataSlots frameBytes c.prepH c.prepHS := by
    unfold Cfg.prepH Cfg.prepHS
    cases hb : c.big
    · exact .block (reduce_fa c hb)
    · exact .refl _
  have hcnt : SlottedD (fnSlots c) c.dataSlots frameBytes (.block c.initCnt) (.block Cfg.initCntS) :=
    .block (.cons (.imm32 (tries_mem c ht) (by decide)) (fa_refl _))
  have htry : SlottedD (fnSlots c) c.dataSlots frameBytes c.tryOne c.tryOneS :=
    .seq (.refl _) (.seq (.refl _) (.seq (.slot _ (List.mem_singleton_self _)) (.seq (.refl _) (.refl _))))
  exact .seq (.refl _) (.seq hprep (.seq (.refl _) (.seq (.refl _) (.seq (.refl _)
    (.seq hcnt (.seq (.loop _ htry) (.refl _)))))))

/-- `vg_ecdsa_rfc6979_sign_q<Q>` is `vg_ecdsa_<curve>_sign`'s code with the
constants and `core` from the slots. -/
theorem driver_slotted (c : Cfg) (ht : c.tries < 2 ^ 32) :
    SlottedD (fnSlots c) c.dataSlots 0 (signCode c) c.driver :=
  .seq (.refl _) (.frame _ _ (by rw [Nat.zero_add, push_frameBytes]; exact body_slotted c ht))

/-! ## The contract of `vg_ecdsa_<curve>_sign`, with the stack its call adds -/

section
open VG.Proof.Pbkdf2.Md.X86_64 (MdHash)
open VG.Proof.HmacTable.X86_64 (tables fnsOf names Coh tableOf mem_names tabOK_of held_tableOf hashAt_tableOf)
open VG.Proof.Ecdsa.Rfc6979.X86_64

variable {R : RfcCurve} {T : Spec.Ecdsa.Rfc6979.TableInstance} {vs : List MdHash}

/-- `TableInstance.signContract` with the tables of `vs`, `core`'s address
public and `S` bytes of stack. -/
abbrev specKW (T : Spec.Ecdsa.Rfc6979.TableInstance) (cs : List (String × List (BitVec 64))) (vs : List MdHash)
    (fn : String) (S : Nat) : Contract isa :=
  T.signContract (((X86_64.abi.withConsts cs).withFns [fn]).withTables T.signSig [("hmac", tables vs)]) S

/-- `PreW`, for `S` bytes of stack. -/
def PreWS (R : RfcCurve) (T : Spec.Ecdsa.Rfc6979.TableInstance) (vs : List MdHash) (S : Nat) (w : MdHash)
    (s : State) : Prop :=
  (rfcX86_64 R.E.combConsts (instOf T w) S (tabFacts w.H (fnsOf vs)) (names vs)).pre (entryOf w s) ∧
    s.mem.readW (s.gpr .r9 + BitVec.ofNat 64 24) 64 = BitVec.ofNat 64 (Spec.HashTable.index w.mgf.G) ∧
    s.mem.readW (s.gpr .r9 + BitVec.ofNat 64 32) 64 = BitVec.ofNat 64 w.H.D ∧
    s.mem.readW (s.gpr .r9 + BitVec.ofNat 64 40) 64 = BitVec.ofNat 64 w.H.P.B

theorem preWS_of {S : Nat} {w : MdHash} (hv : w ∈ vs) (hc : Coh vs) (hw : WOk w) {s : State}
    (hsp : S ≤ (s.gpr .rsp).toNat)
    (hrd : s.rd = [⟨s.gpr .rsi, T.ecdsa.curve.len⟩, ⟨s.gpr .rdx, w.H.D⟩, ⟨s.gpr .r9, 48⟩] ++
      Abi.constRegions (fun n => s.syms n) R.E.combConsts)
    (hwr : s.wr = [⟨s.gpr .rdi, 2 * T.ecdsa.curve.len⟩, ⟨s.gpr .r8, 8192⟩])
    (od : Region.Disjoint ⟨s.gpr .rdi, 2 * T.ecdsa.curve.len⟩ ⟨s.gpr .rsi, T.ecdsa.curve.len⟩)
    (og : Region.Disjoint ⟨s.gpr .rdi, 2 * T.ecdsa.curve.len⟩ ⟨s.gpr .rdx, w.H.D⟩)
    (oc : Region.Disjoint ⟨s.gpr .rdi, 2 * T.ecdsa.curve.len⟩ ⟨s.gpr .r8, 8192⟩)
    (dc : Region.Disjoint ⟨s.gpr .rsi, T.ecdsa.curve.len⟩ ⟨s.gpr .r8, 8192⟩)
    (gc : Region.Disjoint ⟨s.gpr .rdx, w.H.D⟩ ⟨s.gpr .r8, 8192⟩)
    (ro : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rdi, 2 * T.ecdsa.curve.len⟩)
    (rd : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rsi, T.ecdsa.curve.len⟩)
    (rg : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rdx, w.H.D⟩)
    (rc : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .r8, 8192⟩)
    (ko : Region.Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 S, S⟩ ⟨s.gpr .rdi, 2 * T.ecdsa.curve.len⟩)
    (kd : Region.Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 S, S⟩ ⟨s.gpr .rsi, T.ecdsa.curve.len⟩)
    (kg : Region.Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 S, S⟩ ⟨s.gpr .rdx, w.H.D⟩)
    (kc : Region.Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 S, S⟩ ⟨s.gpr .r8, 8192⟩)
    (no : (s.gpr .rdi).toNat + 2 * T.ecdsa.curve.len ≤ 2 ^ 64)
    (nd : (s.gpr .rsi).toNat + T.ecdsa.curve.len ≤ 2 ^ 64) (ng : (s.gpr .rdx).toNat + w.H.D ≤ 2 ^ 64)
    (nc : (s.gpr .r8).toNat + 8192 ≤ 2 ^ 64)
    (ht : TblsOk R.E.combConsts s [⟨s.gpr .rdi, 2 * T.ecdsa.curve.len⟩, ⟨s.gpr .r8, 8192⟩, ⟨s.gpr .rsp, 8⟩,
      ⟨s.gpr .rsp - BitVec.ofNat 64 S, S⟩])
    (n9 : (s.gpr .r9).toNat + 48 ≤ 2 ^ 64)
    (tout : Region.Disjoint ⟨s.gpr .rdi, 2 * T.ecdsa.curve.len⟩ ⟨s.gpr .r9, 48⟩)
    (tsc : Region.Disjoint ⟨s.gpr .r8, 8192⟩ ⟨s.gpr .r9, 48⟩)
    (tret : Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .r9, 48⟩)
    (tstk : Region.Disjoint ⟨s.gpr .rsp - BitVec.ofNat 64 S, S⟩ ⟨s.gpr .r9, 48⟩)
    (hheld : Abi.tableHeld 64 s.mem (s.gpr .r9) (FnTable.words isa s (tableOf w)))
    (hpw : (names vs).Pairwise fun f g => f ≠ g → s.syms f ≠ s.syms g) :
    PreWS R T vs S w s := by
  have hh := held_tableOf hheld
  rw [hw.blockSize] at hh
  exact ⟨⟨hsp, hrd, hwr, od, og, oc, dc, gc, ro, rd, rg, rc, ko, kd, kg, kc, no, nd, ng, nc, ht, n9, tout.symm,
    tsc.symm, tret.symm, tstk.symm, tabOK_of hc hpw hv, hh.1, rfl, rfl⟩, hh.2.1, hh.2.2.1, hh.2.2.2⟩

/-- What the precondition says, for `S` bytes of stack. -/
def PreFactsS (R : RfcCurve) (T : Spec.Ecdsa.Rfc6979.TableInstance) (vs : List MdHash) (S : Nat) (s : State) : Prop :=
  (∃ w ∈ vs, HeldW w s) ∧ ∀ w ∈ vs, HeldW w s → PreWS R T vs S w s

/-- The precondition, with tables of constants. -/
theorem pre_consW (hsw : T.scratchWords = 1024) (hO : OK vs) {c : String × List (BitVec 64)}
    {cs : List (String × List (BitVec 64))} (hcs : R.E.combConsts = c :: cs) {fn : String} {k : Nat} {s : State}
    (h : (specKW T (c :: cs) vs fn (k + 1)).pre s) : PreFactsS R T vs (k + 1) s := by
  sig_pre [Spec.Ecdsa.Rfc6979.TableInstance.signContract, Spec.Ecdsa.Rfc6979.TableInstance.signSig,
    Spec.HmacTable.param, Spec.HmacTable.wordCount, Spec.HmacTable.fns, Abi.withTables, Abi.withFns, Sig.wordIndex,
    X86_64.abi, X86_64.argRegs, Abi.withConsts, stackBelow, String.reduceEq, Option.map_some,
    List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq, exists_eq_left', hsw, tableRegion_eq,
    List.append_nil, names_eq] at h
  obtain ⟨hsp, hdrop, held, hfit, -, ⟨Tb, hTb, hheld⟩, hpw, htake, hwr, od, og, oc, ot, dc, gc, ct, ro, rd, rg, rc,
    rt, ko, kd, kg, kc, kt, no, nd, ng, nc, n9, hH⟩ := h
  obtain ⟨w₀, hv₀, rfl⟩ := List.mem_map.mp hTb
  refine ⟨⟨w₀, hv₀, hheld⟩, fun w hv hheld => ?_⟩
  have hh := held_tableOf hheld
  have hlen : (s.gpr .rcx).toNat = w.H.D := (hH _ (hashAt_tableOf hh.2.1)).1.trans w.mgf.len
  rw [hlen] at og gc rg kg ng htake
  rw [hsw] at hwr oc dc gc rc kc nc ct
  rw [List.append_eq, List.append_nil] at hpw
  refine preWS_of hv hO.1 (hO.2.2.2 w hv) hsp ?_ hwr od og oc dc gc ro rd rg rc ko kd kg kc no nd ng nc ?_ n9
    ot ct rt kt hheld hpw
  · rw [hcs, ← List.take_append_drop (s.rd.length - (cs.length + 1)) s.rd, htake, hdrop]
  · rw [hcs]
    refine ⟨held, fun t htm => ⟨(hfit t htm).1, fun r hr => ?_⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (hfit t htm).2.1 _ (by rw [hwr]; simp)
    · exact (hfit t htm).2.1 _ (by rw [hwr]; simp)
    · exact (hfit t htm).2.2.1
    · exact (hfit t htm).2.2.2

/-- The precondition, without tables of constants. -/
theorem pre_nilW (hsw : T.scratchWords = 1024) (hO : OK vs) (hcs : R.E.combConsts = []) {fn : String} {k : Nat}
    {s : State} (h : (specKW T [] vs fn (k + 1)).pre s) : PreFactsS R T vs (k + 1) s := by
  sig_pre [Spec.Ecdsa.Rfc6979.TableInstance.signContract, Spec.Ecdsa.Rfc6979.TableInstance.signSig,
    Spec.HmacTable.param, Spec.HmacTable.wordCount, Spec.HmacTable.fns, Abi.withTables, Abi.withFns, Sig.wordIndex,
    X86_64.abi, X86_64.argRegs, Abi.withConsts, stackBelow, String.reduceEq, Option.map_some,
    List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq, exists_eq_left', hsw, tableRegion_eq,
    List.append_nil, names_eq] at h
  obtain ⟨hsp, ⟨Tb, hTb, hheld⟩, hpw, hrd, hwr, od, og, oc, ot, dc, gc, ct, ro, rd, rg, rc,
    rt, ko, kd, kg, kc, kt, no, nd, ng, nc, n9, hH⟩ := h
  obtain ⟨w₀, hv₀, rfl⟩ := List.mem_map.mp hTb
  refine ⟨⟨w₀, hv₀, hheld⟩, fun w hv hheld => ?_⟩
  have hh := held_tableOf hheld
  have hlen : (s.gpr .rcx).toNat = w.H.D := (hH _ (hashAt_tableOf hh.2.1)).1.trans w.mgf.len
  rw [hlen] at og gc rg kg ng hrd
  rw [hsw] at hwr oc dc gc rc kc nc ct
  rw [List.append_eq, List.append_nil] at hpw
  refine preWS_of hv hO.1 (hO.2.2.2 w hv) hsp ?_ hwr od og oc dc gc ro rd rg rc ko kd kg kc no nd ng nc ?_ n9
    ot ct rt kt hheld hpw
  · rw [hcs, hrd]; rfl
  · rw [hcs]; exact ⟨fun _ h => absurd h (by simp), fun _ h => absurd h (by simp [Abi.constRegions])⟩

/-- The public data, with tables of constants. -/
theorem pub_consW {c : String × List (BitVec 64)} {cs : List (String × List (BitVec 64))}
    (hcs : R.E.combConsts = c :: cs) {fn : String} {k : Nat} {s₁ s₂ : State}
    (h : (specKW T (c :: cs) vs fn (k + 1)).pub s₁ s₂) : PubFacts R T vs s₁ s₂ ∧ s₁.syms fn = s₂.syms fn := by
  sig_pub [Spec.Ecdsa.Rfc6979.TableInstance.signContract, Spec.Ecdsa.Rfc6979.TableInstance.signSig,
    Spec.HmacTable.param, Spec.HmacTable.wordCount, Spec.HmacTable.fns, Abi.withTables, Abi.withFns, Sig.wordIndex,
    X86_64.abi, X86_64.argRegs, Abi.withConsts, stackBelow, String.reduceEq, Option.map_some,
    List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq, exists_eq_left', tableRegion_eq,
    List.append_nil, names_eq] at h
  obtain ⟨e₁, hc₀, hcs', hfn, hn, hT, htr, e₂, e₃, e₄, -, e₅, e₆⟩ := h
  rw [List.append_eq, List.append_nil] at hn
  refine ⟨⟨fun w hv => hT _ _ rfl rfl _ (List.mem_map_of_mem hv), fun r hr => ?_, (List.cons.inj htr).1,
    fun c' hc' => ?_, hn⟩, hfn⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption
  · rw [hcs] at hc'
    rcases List.mem_cons.mp hc' with rfl | h
    · exact hc₀
    · exact hcs' _ h

/-- The public data, without tables of constants. -/
theorem pub_nilW (hcs : R.E.combConsts = []) {fn : String} {k : Nat} {s₁ s₂ : State}
    (h : (specKW T [] vs fn (k + 1)).pub s₁ s₂) : PubFacts R T vs s₁ s₂ ∧ s₁.syms fn = s₂.syms fn := by
  sig_pub [Spec.Ecdsa.Rfc6979.TableInstance.signContract, Spec.Ecdsa.Rfc6979.TableInstance.signSig,
    Spec.HmacTable.param, Spec.HmacTable.wordCount, Spec.HmacTable.fns, Abi.withTables, Abi.withFns, Sig.wordIndex,
    X86_64.abi, X86_64.argRegs, Abi.withConsts, stackBelow, String.reduceEq, Option.map_some,
    List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq, exists_eq_left', tableRegion_eq,
    List.append_nil, names_eq] at h
  obtain ⟨e₁, hfn, hn, hT, htr, e₂, e₃, e₄, -, e₅, e₆⟩ := h
  rw [List.append_eq, List.append_nil] at hn
  refine ⟨⟨fun w hv => hT _ _ rfl rfl _ (List.mem_map_of_mem hv), fun r hr => ?_, (List.cons.inj htr).1,
    fun c' hc' => absurd hc' (by rw [hcs]; simp), hn⟩, hfn⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption

end

/-! ## The stores of the data -/

section
open VG.Impl.Ecdsa.Rfc6979.X86_64.Shared (valStores)

/-- The state after the store of `v` to word `j` of the frame from `u`. -/
def storeV (j : Nat) (v : BitVec 64) (u : State) : State :=
  { u.setReg .rax v with mem := u.mem.writeW (u.gpr .rsp + BitVec.ofNat 64 (8 * j)) v }

/-- The state after `valStores j vs` from `u`. -/
def storedV (u : State) : Nat → List (BitVec 64) → State
  | _, [] => u
  | j, v :: vs => storedV (storeV j v u) (j + 1) vs

/-- The addresses `valStores j vs` accesses, from `rsp = sp`. -/
def storeVTrace (sp : Addr) : Nat → List (BitVec 64) → List Leak
  | _, [] => []
  | j, _ :: vs => .addr (sp + BitVec.ofNat 64 (8 * j)) :: storeVTrace sp (j + 1) vs

@[simp] theorem storeV_rsp (j : Nat) (v : BitVec 64) (u : State) : (storeV j v u).gpr .rsp = u.gpr .rsp := by
  simp [storeV, State.setReg]
@[simp] theorem storeV_rd (j : Nat) (v : BitVec 64) (u : State) : (storeV j v u).rd = u.rd := rfl
@[simp] theorem storeV_wr (j : Nat) (v : BitVec 64) (u : State) : (storeV j v u).wr = u.wr := rfl
@[simp] theorem storeV_mxcsr (j : Nat) (v : BitVec 64) (u : State) : (storeV j v u).mxcsr = u.mxcsr := rfl
@[simp] theorem storeV_unknowns (j : Nat) (v : BitVec 64) (u : State) :
    (storeV j v u).unknowns = u.unknowns := rfl
@[simp] theorem storeV_syms (j : Nat) (v : BitVec 64) (u : State) : (storeV j v u).syms = u.syms := rfl
theorem storeV_gpr (j : Nat) (v : BitVec 64) (u : State) {q : Reg} (h : q ≠ .rax) :
    (storeV j v u).gpr q = u.gpr q := by
  simp [storeV, State.setReg, h]

theorem setWidth_ofNat_toNat {v : BitVec 64} (h : v.toNat < 2 ^ 32) :
    (BitVec.ofNat 32 v.toNat).setWidth 64 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]

theorem storeV_run {j : Nat} {v : BitVec 64} {u : State}
    (hw : InRegions u.wr (u.gpr .rsp + BitVec.ofNat 64 (8 * j)) 8) :
    execBlock isa (valStores j [v]) u = some (storeV j v u, [.addr (u.gpr .rsp + BitVec.ofNat 64 (8 * j))]) := by
  by_cases hv : v.toNat < 2 ^ 32
  · simp only [valStores, hv, ↓reduceIte, List.append_nil, execBlock, isa, reduceExec, readSrc32, Option.map_some,
      State.setReg32, setWidth_ofNat_toNat hv, stk, State.ea, ofInt_natCast, addrs, srcAddrs]
    simp [storeV, State.setReg, State.store64, hw]
  · simp only [valStores, hv, ↓reduceIte, List.append_nil, execBlock, isa, reduceExec, stk, State.ea,
      ofInt_natCast, addrs, Option.map_some]
    simp [storeV, State.setReg, State.store64, hw]

section
variable (u : State)

@[simp] theorem storedV_rsp : ∀ j vs, (storedV u j vs).gpr .rsp = u.gpr .rsp := by
  intro j vs
  induction vs generalizing u j with
  | nil => rfl
  | cons n ns ih => rw [storedV, ih, storeV_rsp]
@[simp] theorem storedV_rd : ∀ j vs, (storedV u j vs).rd = u.rd := by
  intro j vs
  induction vs generalizing u j with
  | nil => rfl
  | cons n ns ih => rw [storedV, ih, storeV_rd]
@[simp] theorem storedV_wr : ∀ j vs, (storedV u j vs).wr = u.wr := by
  intro j vs
  induction vs generalizing u j with
  | nil => rfl
  | cons n ns ih => rw [storedV, ih, storeV_wr]
@[simp] theorem storedV_mxcsr : ∀ j vs, (storedV u j vs).mxcsr = u.mxcsr := by
  intro j vs
  induction vs generalizing u j with
  | nil => rfl
  | cons n ns ih => rw [storedV, ih, storeV_mxcsr]
@[simp] theorem storedV_unknowns : ∀ j vs, (storedV u j vs).unknowns = u.unknowns := by
  intro j vs
  induction vs generalizing u j with
  | nil => rfl
  | cons n ns ih => rw [storedV, ih, storeV_unknowns]
@[simp] theorem storedV_syms : ∀ j vs, (storedV u j vs).syms = u.syms := by
  intro j vs
  induction vs generalizing u j with
  | nil => rfl
  | cons n ns ih => rw [storedV, ih, storeV_syms]
theorem storedV_gpr {q : Reg} (h : q ≠ .rax) : ∀ j vs, (storedV u j vs).gpr q = u.gpr q := by
  intro j vs
  induction vs generalizing u j with
  | nil => rfl
  | cons n ns ih => rw [storedV, ih, storeV_gpr _ _ _ h]
end

theorem valStores_cons (j : Nat) (v : BitVec 64) (vs : List (BitVec 64)) :
    valStores j (v :: vs) = valStores j [v] ++ valStores (j + 1) vs := by
  simp only [valStores, List.append_nil, List.cons_append, List.nil_append]

theorem valStores_run : ∀ {u : State} {j : Nat} {vs : List (BitVec 64)},
    (∀ i < vs.length, InRegions u.wr (u.gpr .rsp + BitVec.ofNat 64 (8 * (j + i))) 8) →
      execBlock isa (valStores j vs) u = some (storedV u j vs, storeVTrace (u.gpr .rsp) j vs)
  | _, _, [], _ => rfl
  | u, j, v :: vs, hw => by
    rw [valStores_cons, execBlock_append, storeV_run (by simpa using hw 0 (by simp))]
    simp only [Option.bind_some]
    rw [valStores_run (u := storeV j v u) (j := j + 1) (vs := vs) (fun i hi => by
      rw [storeV_rsp, storeV_wr, show j + 1 + i = j + (i + 1) by omega]
      exact hw (i + 1) (by simp only [List.length_cons]; omega))]
    simp [storedV, storeVTrace]

/-- The stores write only the words from `j` up, which then hold the values. -/
theorem storedV_mem : ∀ {u : State} {j : Nat} {vs : List (BitVec 64)}, 8 * (j + vs.length) < 2 ^ 64 →
      Frame [⟨u.gpr .rsp + BitVec.ofNat 64 (8 * j), 8 * vs.length⟩] u.mem (storedV u j vs).mem ∧
      ∀ i (h : i < vs.length), (storedV u j vs).mem.readW (u.gpr .rsp + BitVec.ofNat 64 (8 * (j + i))) 64 =
        vs[i]
  | _, _, [], _ => ⟨Frame.refl _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | u, j, n :: ns, hfit => by
    have hfit' : 8 * (j + 1 + ns.length) < 2 ^ 64 := by simp only [List.length_cons] at hfit; omega
    obtain ⟨f, hv⟩ := storedV_mem (u := storeV j n u) (j := j + 1) (vs := ns) hfit'
    rw [storeV_rsp] at hv
    rw [storeV_rsp] at f
    simp only [List.length_cons] at hfit
    have hbig : (⟨u.gpr .rsp + BitVec.ofNat 64 (8 * j), 8 * (ns.length + 1)⟩ : Region).Contains
        (u.gpr .rsp + BitVec.ofNat 64 (8 * j)) 8 :=
      Offset.contains (u.gpr .rsp) (d := 8 * j) (n := 8) (e := 8 * j) (k := 8 * (ns.length + 1))
        (Nat.le_refl _) (by omega) (by omega)
    have hsub : Region.Sub ⟨u.gpr .rsp + BitVec.ofNat 64 (8 * (j + 1)), 8 * ns.length⟩
        ⟨u.gpr .rsp + BitVec.ofNat 64 (8 * j), 8 * (ns.length + 1)⟩ :=
      Offset.sub (u.gpr .rsp) (by omega) (by omega)
    refine ⟨fun x hx => ?_, fun i hi => ?_⟩
    · rw [storedV, f x fun r hr hc => ?_]
      · show (u.mem.writeW _ _) x = _
        exact Mem.write_apply fun h' => hx _ (List.mem_singleton_self _) (hbig.byte h')
      · simp only [List.mem_singleton] at hr; subst hr
        exact hx _ (List.mem_singleton_self _) (hsub x hc)
    · rcases i with _ | i
      · rw [storedV]
        refine (f.readW (r := ⟨u.gpr .rsp + BitVec.ofNat 64 (8 * (j + 0)), 8⟩) (Region.contains_self _ _)
          (fun r hr => ?_) (by decide)).trans ?_
        · simp only [List.mem_singleton] at hr; subst hr
          exact Offset.disjoint (u.gpr .rsp) (d := 8 * (j + 0)) (n := 8) (e := 8 * (j + 1))
            (k := 8 * ns.length) (.inl (by omega)) (by omega) (by omega)
        · simp only [storeV, Nat.add_zero, List.getElem_cons_zero]
          exact Mem.readW_writeW_self64 _ _ _
      · rw [storedV, show j + (i + 1) = j + 1 + i by omega]
        exact hv i (by simp only [List.length_cons] at hi; omega)

end

/-! ## The contract the proof is written against, `e` bytes further down the stack -/

section
open VG.Proof.Ecdsa.Rfc6979.X86_64
open VG.Proof.HmacTable.X86_64 (TabMem)

/-- A table of `cs` at the symbols of `s` is unchanged by changes within a
region it is apart from. -/
theorem constsHeld_frame {cs : List (String × List (BitVec 64))} {sy : String → Addr} {m m' : Mem} {F : Region}
    (h : Abi.constsHeld m sy cs) (hf : Frame [F] m m')
    (hd : ∀ t ∈ Abi.constRegions sy cs, t.base.toNat + t.len ≤ 2 ^ 64 ∧ t.Disjoint F) :
    Abi.constsHeld m' sy cs := fun c hc i hi => by
  have ht := hd ⟨sy c.1, 8 * c.2.length⟩ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  have hl : 8 * c.2.length ≤ 2 ^ 64 := by have := ht.1; simp only at this; omega
  rw [← h c hc i hi]
  exact hf.readW (r := ⟨sy c.1, 8 * c.2.length⟩) (Offset.contains_base _ (by omega) (by omega))
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact ht.2) (by decide)

/-- A word of the table at `p` is unchanged by changes within a region it is
apart from. -/
theorem tabWord_frame {p : Addr} {m m' : Mem} {F : Region} (hf : Frame [F] m m')
    (hd : (⟨p, 48⟩ : Region).Disjoint F) {d : Nat} (h : d + 8 ≤ 48) :
    m'.readW (p + BitVec.ofNat 64 d) 64 = m.readW (p + BitVec.ofNat 64 d) 64 :=
  hf.readW (r := ⟨p, 48⟩) (Offset.contains_base _ h (by omega))
    (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd) (by decide)

/-- The contract the proof is written against holds `e` bytes further down
the stack, of a state with the same arguments, regions and symbols, whose
memory differs only in those `e` bytes. -/
theorem rfc_shift {cs : List (String × List (BitVec 64))} {I : Proof.Ecdsa.Rfc6979.Instance} {S e : Nat}
    {H : Impl.Pbkdf2.Md.X86_64.Hash} {f : Impl.Mgf1.X86_64.Table.Fns} {ns : List String} {a b : State}
    (h : (rfcX86_64 cs I (S + e) (tabFacts H f) ns).pre a) (he : 8 ≤ e)
    (hg : ∀ r ∈ [Reg.rdi, .rsi, .rdx, .rcx, .r9, .r10, .r11], b.gpr r = a.gpr r)
    (hsp : b.gpr .rsp = a.gpr .rsp - BitVec.ofNat 64 e) (hrd : b.rd = a.rd) (hwr : b.wr = a.wr)
    (hsy : b.syms = a.syms) (hm : Frame [⟨a.gpr .rsp - BitVec.ofNat 64 e, e⟩] a.mem b.mem) :
    (rfcX86_64 cs I S (tabFacts H f) ns).pre b := by
  have e₁ := hg .rdi (by simp); have e₂ := hg .rsi (by simp); have e₃ := hg .rdx (by simp)
  have e₄ := hg .rcx (by simp); have e₅ := hg .r9 (by simp)
  have e₇ := hg .r10 (by simp); have e₈ := hg .r11 (by simp)
  simp only [rfcX86_64, TblsOk, tabFacts] at h ⊢
  rw [e₁, e₂, e₃, e₄, e₅, e₇, e₈, hrd, hwr, hsy, hsp]
  obtain ⟨hS, hr, hw, od, og, oc, dc, gc, ro, rd, rg, rc, ko, kd, kg, kc, no, nd, ng, nc, ⟨hcH, hcR⟩, n9, to, ts,
    tr, tk, hok, hmem, h10, h11⟩ := h
  have hA : S + e ≤ (a.gpr .rsp).toNat := hS
  -- The return address and the stack, `e` bytes down, lie in the stack of `a`.
  have sR : Region.Sub ⟨a.gpr .rsp - BitVec.ofNat 64 e, 8⟩ ⟨a.gpr .rsp - BitVec.ofNat 64 (S + e), S + e⟩ :=
    Offset.sub_below _ (by omega) (by omega)
  have eK : a.gpr .rsp - BitVec.ofNat 64 e - BitVec.ofNat 64 S = a.gpr .rsp - BitVec.ofNat 64 (S + e) := by
    rw [BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm]
  have sK : Region.Sub ⟨a.gpr .rsp - BitVec.ofNat 64 e - BitVec.ofNat 64 S, S⟩
      ⟨a.gpr .rsp - BitVec.ofNat 64 (S + e), S + e⟩ := by
    rw [eK]; exact Offset.sub_below _ (Nat.le_refl _) (by omega)
  have sF : Region.Sub ⟨a.gpr .rsp - BitVec.ofNat 64 e, e⟩ ⟨a.gpr .rsp - BitVec.ofNat 64 (S + e), S + e⟩ :=
    Offset.sub_below _ (by omega) (by omega)
  have hS' : S ≤ (a.gpr .rsp - BitVec.ofNat 64 e).toNat := by
    rw [toNat_sub_ofNat (by omega)]; omega
  have hcR' : ∀ t ∈ Abi.constRegions (fun n => a.syms n) cs, t.base.toNat + t.len ≤ 2 ^ 64 ∧
      t.Disjoint ⟨a.gpr .rsp - BitVec.ofNat 64 e, e⟩ := fun t ht =>
    ⟨(hcR t ht).1, ((hcR t ht).2 _ (by simp)).sub_right sF⟩
  refine ⟨hS', hr, hw, od, og, oc, dc, gc, (ko.sub_left sR), (kd.sub_left sR), (kg.sub_left sR), (kc.sub_left sR),
    ko.sub_left sK, kd.sub_left sK, kg.sub_left sK, kc.sub_left sK, no, nd, ng, nc,
    ⟨constsHeld_frame hcH hm hcR', fun t ht => ⟨(hcR t ht).1, fun r hr => ?_⟩⟩, n9, to, ts,
    tk.sub_right sR, tk.sub_right sK, hok, ?_, h10, h11⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (hcR t ht).2 _ (by simp)
    · exact (hcR t ht).2 _ (by simp)
    · exact ((hcR t ht).2 _ (by simp)).sub_right sR
    · exact ((hcR t ht).2 _ (by simp)).sub_right sK
  · have hd : (⟨a.gpr .r9, 48⟩ : Region).Disjoint ⟨a.gpr .rsp - BitVec.ofNat 64 e, e⟩ := tk.sub_right sF
    obtain ⟨m₀, m₁, m₂⟩ := hmem
    exact ⟨(tabWord_frame hm hd (d := 0) (by decide)).trans m₀, (tabWord_frame hm hd (d := 8) (by decide)).trans m₁,
      (tabWord_frame hm hd (d := 16) (by decide)).trans m₂⟩

end

/-! ## The wrapper's entry: its frame and the stores of the slots

Either driver's caller (`Cfg.wrapperX`): `core`'s address and the words `dv`
into a frame of `wbytes dv` bytes, then the call. -/

section
open VG.Impl.Ecdsa.Rfc6979.X86_64.Shared (valStores wbytes)
open VG.Impl.ForwardCall.X86_64 (storeAddrs)

variable (c : Cfg) (dv : List (BitVec 64))

theorem wbytes_eq : wbytes dv = 8 * (1 + dv.length) := rfl

/-- The state after the wrapper's frame and its stores. -/
def wstate (s : State) : State :=
  storedV (storeState 0 c.coreN (allocState (wbytes dv) s)) 1 dv

/-- The frame's base, the slot of `core`'s address. -/
abbrev wbase (s : State) : Addr := s.gpr .rsp - BitVec.ofNat 64 (wbytes dv)

theorem wstate_rsp (s : State) : (wstate c dv s).gpr .rsp = wbase dv s := by
  simp [wstate, allocState_rsp']
theorem wstate_gpr (s : State) {q : Reg} (h₁ : q ≠ .rax) (h₂ : q ≠ .rsp) :
    (wstate c dv s).gpr q = s.gpr q := by
  rw [wstate, storedV_gpr _ h₁, storeState_gpr _ _ _ h₁, allocState_gpr' _ _ h₂]
@[simp] theorem wstate_rd (s : State) : (wstate c dv s).rd = s.rd := by
  simp [wstate, allocState, State.setReg, State.setFlags]
@[simp] theorem wstate_wr (s : State) : (wstate c dv s).wr = ⟨wbase dv s, wbytes dv⟩ :: s.wr := by
  simp [wstate, allocState]
@[simp] theorem wstate_syms (s : State) : (wstate c dv s).syms = s.syms := by
  simp [wstate, allocState, State.setReg, State.setFlags]
@[simp] theorem wstate_mxcsr (s : State) : (wstate c dv s).mxcsr = s.mxcsr := by
  simp [wstate, allocState, State.setReg, State.setFlags]
@[simp] theorem wstate_unknowns (s : State) : (wstate c dv s).unknowns = s.unknowns := by
  simp [wstate, allocState, State.setReg, State.setFlags]

/-- The trace of the stores. -/
def wtrace (s : State) : List Leak :=
  storeTrace (wbase dv s) 0 [c.coreN] ++ storeVTrace (wbase dv s) 1 dv

theorem wpush {s : State} (hs : wbytes dv + 8 ≤ (s.gpr .rsp).toNat) (hb : wbytes dv < 4096) :
    isa.push (.subRsp (wbytes dv)) s = some (allocState (wbytes dv) s) := by
  simp only [isa, push, allocState]
  exact ite_eq_left ⟨by rw [wbytes_eq]; omega, hb, by rw [wbytes_eq]; omega, by omega⟩

theorem wstores {s : State} (hs : wbytes dv + 8 ≤ (s.gpr .rsp).toNat) :
    execBlock isa (storeAddrs 0 [c.coreN] ++ valStores 1 dv) (allocState (wbytes dv) s) =
      some (wstate c dv s, wtrace c dv s) := by
  have hrsp : (allocState (wbytes dv) s).gpr .rsp = wbase dv s := allocState_rsp' _ _
  have hframe : ∀ d, d + 8 ≤ wbytes dv → InRegions (allocState (wbytes dv) s).wr (wbase dv s + BitVec.ofNat 64 d) 8 :=
    fun d hd => ⟨_, by simp [allocState], Offset.contains_base _ hd (by omega)⟩
  rw [execBlock_append, storesS_run (fun i hi => by
    rw [hrsp]; simp only [List.length_singleton] at hi
    exact hframe _ (by rw [wbytes_eq]; omega))]
  simp only [Option.bind_some]
  rw [valStores_run (fun i hi => by
    simp only [storedS, storeState_rsp, storeState_wr, hrsp]
    exact hframe _ (by rw [wbytes_eq]; omega))]
  simp only [storedS, storeState_rsp, hrsp, Option.map_some, wstate, wtrace]

/-- The stores change only the frame, whose words then hold `core`'s address and the data. -/
theorem wstate_mem {s : State} (hs : wbytes dv + 8 ≤ (s.gpr .rsp).toNat) :
    Frame [⟨wbase dv s, wbytes dv⟩] s.mem (wstate c dv s).mem ∧
      (wstate c dv s).mem.readW (wbase dv s) 64 = s.syms c.coreN ∧
      ∀ k (h : k < dv.length), (wstate c dv s).mem.readW (wbase dv s + BitVec.ofNat 64 (8 * (k + 1))) 64 =
        dv[k] := by
  have hB := wbytes_eq dv
  have hrsp : (allocState (wbytes dv) s).gpr .rsp = wbase dv s := allocState_rsp' _ _
  obtain ⟨f₁, v₁⟩ := storedS_mem (u := allocState (wbytes dv) s) (j := 0) (fns := [c.coreN]) (by simp)
  obtain ⟨f₂, v₂⟩ := storedV_mem (u := storeState 0 c.coreN (allocState (wbytes dv) s)) (j := 1) (vs := dv)
    (by omega)
  rw [storeState_rsp, hrsp] at f₂ v₂
  rw [hrsp] at f₁ v₁
  have hw1 := v₁ 0 (by simp)
  simp only [Nat.add_zero, Nat.mul_zero, BitVec.add_zero, List.getElem_singleton, storedS] at hw1
  refine ⟨fun x hx => ?_, ?_, fun k hk => ?_⟩
  · rw [wstate, f₂ x fun r hr hc => hx _ (List.mem_singleton_self _) ?_]
    · exact f₁ x fun r hr hc => hx _ (List.mem_singleton_self _) (by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.sub_base _ (by simp only [List.length_singleton]; omega) x hc)
    · simp only [List.mem_singleton] at hr; subst hr
      exact Offset.sub_base _ (by omega) x hc
  · rw [wstate, f₂.readW (r := ⟨wbase dv s, 8⟩) (Region.contains_self _ _) (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact Offset.base_disjoint _ (by decide) (by omega)) (by decide)]
    exact hw1
  · rw [wstate, show 8 * (k + 1) = 8 * (1 + k) by omega]
    exact v₂ k hk

end

/-! ## The callee's entry: the contract the proof is written against holds there -/

section
open VG.Proof.Pbkdf2.Md.X86_64 (MdHash)
open VG.Proof.HmacTable.X86_64 (tables fnsOf names)
open VG.Proof.Ecdsa.Rfc6979.X86_64
open VG.Impl.Ecdsa.Rfc6979.X86_64.Shared (wbytes)

variable {R : RfcCurve} {T : Spec.Ecdsa.Rfc6979.TableInstance} {vs : List MdHash}
variable (c : Cfg) (dv : List (BitVec 64))

theorem sub8 (x : Addr) (B : Nat) : x - BitVec.ofNat 64 B - 8 = x - BitVec.ofNat 64 (B + 8) := by
  rw [BitVec.sub_sub, BitVec.ofNat_add]; rfl

/-- The driver's entry, from `s`. -/
abbrev wentry (s : State) : State := (wstate c dv s).callEntry

/-- The driver's entry with the regions of `s`. -/
abbrev wnarrow (s : State) : State := (wentry c dv s).withRegions s.rd s.wr

theorem wentry_rsp (s : State) :
    (wentry c dv s).gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (wbytes dv + 8) := by
  rw [State.callEntry_rsp, wstate_rsp, sub8]

theorem wentry_gpr (s : State) {q : Reg} (h₁ : q ≠ .rax) (h₂ : q ≠ .rsp) :
    (wentry c dv s).gpr q = s.gpr q := by
  rw [State.callEntry_gpr _ h₂, wstate_gpr _ _ _ h₁ h₂]

/-- Above the return address, the frame's base. -/
theorem wentry_add8 (s : State) : (wentry c dv s).gpr .rsp + BitVec.ofNat 64 8 = wbase dv s := by
  rw [State.callEntry_rsp, wstate_rsp]; exact BitVec.sub_add_cancel _ _

theorem wnarrow_syms (s : State) : (wnarrow c dv s).syms = s.syms := by
  simp only [wnarrow, wentry, State.withRegions, State.callEntry, State.setReg]
  exact wstate_syms c dv s

theorem wnarrow_gpr (s : State) {q : Reg} (h₁ : q ≠ .rax) (h₂ : q ≠ .rsp) : (wnarrow c dv s).gpr q = s.gpr q := by
  rw [State.withRegions_gpr]; exact wentry_gpr c dv s h₁ h₂

/-- The driver's entry changes only the frame and the return address. -/
theorem wentry_mem {s : State} (hs : wbytes dv + 8 ≤ (s.gpr .rsp).toNat) :
    Frame [⟨s.gpr .rsp - BitVec.ofNat 64 (wbytes dv + 8), wbytes dv + 8⟩] s.mem (wentry c dv s).mem := by
  have hf := (wstate_mem c dv hs).1
  have hB := wbytes_eq dv
  have hsub : Region.Sub ⟨wbase dv s, wbytes dv⟩
      ⟨s.gpr .rsp - BitVec.ofNat 64 (wbytes dv + 8), wbytes dv + 8⟩ :=
    Offset.sub_below _ (by omega) (by omega)
  have h₁ : Frame [⟨s.gpr .rsp - BitVec.ofNat 64 (wbytes dv + 8), wbytes dv + 8⟩] s.mem (wstate c dv s).mem :=
    Frame.sub hf fun r hr => ⟨_, List.mem_singleton_self _, by rw [List.mem_singleton.mp hr]; exact hsub⟩
  refine Frame.writeW h₁ (List.mem_singleton_self _) _ ?_
  rw [wstate_rsp, sub8]
  simpa using Offset.contains_base (s.gpr .rsp - BitVec.ofNat 64 (wbytes dv + 8)) (d := 0) (n := 8)
    (k := wbytes dv + 8) (by omega) (by decide)

/-- The frame's words at the driver's entry: the stores', past the call's push below them. -/
theorem wentry_read {s : State} (hs : wbytes dv + 8 ≤ (s.gpr .rsp).toNat) {d : Nat} (hd : d + 8 ≤ wbytes dv) :
    (wentry c dv s).mem.readW (wbase dv s + BitVec.ofNat 64 d) 64 =
      (wstate c dv s).mem.readW (wbase dv s + BitVec.ofNat 64 d) 64 := by
  have hB := wbytes_eq dv
  have hf : Frame [⟨wbase dv s - BitVec.ofNat 64 8, 8⟩] (wstate c dv s).mem (wentry c dv s).mem := by
    show Frame _ (wstate c dv s).mem ((wstate c dv s).mem.writeW ((wstate c dv s).gpr .rsp - 8) _)
    rw [wstate_rsp]
    exact Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _ (Region.contains_self _ _)
  exact hf.readW (r := ⟨wbase dv s + BitVec.ofNat 64 d, 8⟩) (Region.contains_self _ _) (fun r hr => by
    rw [List.mem_singleton.mp hr]; exact Offset.disjoint_below _ (by omega)) (by decide)

/-- The contract the proof of `signCode` is written against, at the driver's
entry with the regions of `s`, from the wrapper's at `s`. -/
theorem preW_entry {S : Nat} {w : MdHash} {s : State}
    (h : PreWS R T vs (S + (wbytes dv + 8)) w s) : PreWS R T vs S w (wnarrow c dv s) := by
  obtain ⟨hS, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, tk, -⟩ := h.1
  simp only [entryOf, reduceCtorEq, ↓reduceIte] at hS tk
  have hs : wbytes dv + 8 ≤ (s.gpr .rsp).toNat := by omega
  have hm := wentry_mem c dv hs
  have hg : ∀ r ∈ [Reg.rdi, .rsi, .rdx, .rcx, .r9, .r10, .r11],
      (entryOf w (wnarrow c dv s)).gpr r = (entryOf w s).gpr r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [entryOf, State.withRegions_gpr, reduceCtorEq, ↓reduceIte] <;>
      first | rfl | exact wentry_gpr c dv s (by decide) (by decide)
  have hsp : (entryOf w (wnarrow c dv s)).gpr .rsp = (entryOf w s).gpr .rsp - BitVec.ofNat 64 (wbytes dv + 8) := by
    simp only [entryOf, reduceCtorEq, ↓reduceIte, State.withRegions_gpr, State.callEntry_rsp, wstate_rsp, sub8]
  have hd : (⟨s.gpr .r9, 48⟩ : Region).Disjoint
      ⟨s.gpr .rsp - BitVec.ofNat 64 (wbytes dv + 8), wbytes dv + 8⟩ := by
    exact tk.sub_right (Offset.sub_below _ (by omega) (by omega))
  have hm' : Frame [⟨(entryOf w s).gpr .rsp - BitVec.ofNat 64 (wbytes dv + 8), wbytes dv + 8⟩]
      (entryOf w s).mem (entryOf w (wnarrow c dv s)).mem := hm
  have hsy : (entryOf w (wnarrow c dv s)).syms = (entryOf w s).syms := by
    simp only [entryOf, State.withRegions, State.callEntry, State.setReg]
    exact wstate_syms c dv s
  have e9 : (wnarrow c dv s).gpr .r9 = s.gpr .r9 := wnarrow_gpr c dv s (by decide) (by decide)
  have em : (wnarrow c dv s).mem = (wentry c dv s).mem := rfl
  refine ⟨rfc_shift h.1 (by omega) hg hsp rfl rfl hsy hm', ?_, ?_, ?_⟩
  · rw [e9, em]; exact (tabWord_frame hm hd (d := 24) (by decide)).trans h.2.1
  · rw [e9, em]; exact (tabWord_frame hm hd (d := 32) (by decide)).trans h.2.2.1
  · rw [e9, em]; exact (tabWord_frame hm hd (d := 40) (by decide)).trans h.2.2.2

end

/-! ## The wrapper's run -/

section
open VG.Proof.Pbkdf2.Md.X86_64 (MdHash)
open VG.Proof.HmacTable.X86_64 (tables fnsOf names)
open VG.Proof.Ecdsa.Rfc6979.X86_64
open VG.Impl.ForwardCall.X86_64 (storeAddrs)
open VG.Impl.Ecdsa.Rfc6979.X86_64.Shared (valStores wbytes)

variable (c : Cfg) (dv : List (BitVec 64))

/-- The driver's entry, with the slots readable. -/
abbrev wslot (s : State) : State :=
  (wentry c dv s).withRegions (s.rd ++ [⟨wbase dv s, wbytes dv⟩]) s.wr

/-- A run from the driver's entry with the regions of `s` is one with the slots readable too. -/
theorem slot_widen {p : Prog isa} {s : State} {t : List Leak} {k' : State}
    (ek : Exec isa p (wnarrow c dv s) t k') :
    Exec isa p (wslot c dv s) t (k'.withRegions (s.rd ++ [⟨wbase dv s, wbytes dv⟩]) s.wr) := by
  have := Exec.widen ek (rd := s.rd ++ [⟨wbase dv s, wbytes dv⟩]) (wr := s.wr)
    (Covers.of_mem fun r hr => by
      simp only [State.withRegions_rd, State.withRegions_wr, List.mem_append] at hr ⊢
      rcases hr with h | h
      · exact .inl (.inl h)
      · exact .inr h)
    (Covers.of_mem fun r hr => by simpa using hr)
  simp only [State.withRegions_withRegions] at this
  exact this

/-- A run from the driver's entry with the slots readable is one from its entry, where they are writable. -/
theorem entry_of_slot {p : Prog isa} {s : State} {u : List Leak} {k' : State}
    (eu : Exec isa p (wslot c dv s) u (k'.withRegions (s.rd ++ [⟨wbase dv s, wbytes dv⟩]) s.wr)) :
    Exec isa p (wentry c dv s) u (k'.withRegions s.rd (⟨wbase dv s, wbytes dv⟩ :: s.wr)) := by
  have eu2 := Exec.widen eu (rd := s.rd) (wr := ⟨wbase dv s, wbytes dv⟩ :: s.wr)
    (Covers.of_mem fun r hr => by
      simp only [State.withRegions_rd, State.withRegions_wr, List.mem_append, List.mem_cons] at hr ⊢
      rcases hr with (h | h | h) | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact absurd h (List.not_mem_nil)
      · exact .inr (.inr h))
    (Covers.of_mem fun r hr => by simp only [State.withRegions_wr, List.mem_cons] at hr ⊢; exact .inr hr)
  simp only [State.withRegions_withRegions] at eu2
  have h₁ : (wentry c dv s).rd = s.rd := by simp
  have h₂ : (wentry c dv s).wr = ⟨wbase dv s, wbytes dv⟩ :: s.wr := by simp
  have hwe : (wentry c dv s).withRegions s.rd (⟨wbase dv s, wbytes dv⟩ :: s.wr) = wentry c dv s := by
    rw [← h₁, ← h₂]; rfl
  rw [hwe] at eu2
  exact eu2

/-- The wrapper's leakage, around the driver's `u`. -/
def wfull (s : State) (u : List Leak) : List Leak :=
  wtrace c dv s ++ ([.addr (wbase dv s - 8)] ++ u ++ [.addr (wbase dv s - 8)])

/-- A run of the driver from its entry is one of the wrapper. -/
theorem wrap_exec {name : String} {drv : Prog isa} {s : State} (hs : wbytes dv + 8 ≤ (s.gpr .rsp).toNat)
    (hb : wbytes dv < 4096) {u : List Leak} {k' : State}
    (he : Exec isa drv (wentry c dv s) u (k'.withRegions s.rd (⟨wbase dv s, wbytes dv⟩ :: s.wr)))
    (hrsp : k'.gpr .rsp = (wentry c dv s).gpr .rsp)
    (hret : k'.mem.readW (k'.gpr .rsp) 64 = (wentry c dv s).mem.readW ((wentry c dv s).gpr .rsp) 64) :
    Exec isa (c.wrapperX dv name drv) s (wfull c dv s u) (fwdFinal (wbytes dv) s k') := by
  have hB := wbytes_eq dv
  have hz : (wentry c dv s).gpr .rsp = wbase dv s - 8 := by rw [State.callEntry_rsp, wstate_rsp]
  have hr : isa.ret (wentry c dv s) (k'.withRegions s.rd (⟨wbase dv s, wbytes dv⟩ :: s.wr)) =
      some ((k'.withRegions s.rd (⟨wbase dv s, wbytes dv⟩ :: s.wr)).setReg .rsp (k'.gpr .rsp + 8)) := by
    simp only [isa, ret, State.withRegions_gpr, State.withRegions_mem]
    exact ite_eq_left ⟨hrsp, hret⟩
  have hpop : isa.pop (.addRsp (wbytes dv)) (allocState (wbytes dv) s)
      ((k'.withRegions s.rd (⟨wbase dv s, wbytes dv⟩ :: s.wr)).setReg .rsp (k'.gpr .rsp + 8)) =
        some (fwdFinal (wbytes dv) s k') := by
    have h4 : ((k'.withRegions s.rd (⟨wbase dv s, wbytes dv⟩ :: s.wr)).setReg .rsp (k'.gpr .rsp + 8)).gpr .rsp =
        (allocState (wbytes dv) s).gpr .rsp := by
      simp only [State.setReg, ite_true, hrsp, hz, allocState_rsp', BitVec.sub_add_cancel]
    have h5 : ((k'.withRegions s.rd (⟨wbase dv s, wbytes dv⟩ :: s.wr)).setReg .rsp (k'.gpr .rsp + 8)).wr =
        (allocState (wbytes dv) s).wr := by
      rfl
    have h6 : (allocState (wbytes dv) s).wr.head? = some ⟨(allocState (wbytes dv) s).gpr .rsp, wbytes dv⟩ := by
      simp [allocState, State.setReg, State.setFlags]
    simp only [isa, pop]
    rw [ite_eq_left ⟨by omega, hb, by omega, h4, h5, h6⟩]
    simp only [fwdFinal, State.setReg, State.setFlags, State.withRegions, ite_true]
    rfl
  have hx := Exec.frame (wpush dv hs hb) (Exec.seq (Exec.block (wstores c dv hs))
    (Exec.call (name := name) (call_callEntry (wstate c dv s)) he hr)) hpop
  have ht : (isa.addrs (.subRsp (wbytes dv)) s).map Leak.addr ++ (wtrace c dv s ++
      ((isa.callAddrs (wstate c dv s)).map Leak.addr ++ u ++
        (isa.retAddrs (k'.withRegions s.rd (⟨wbase dv s, wbytes dv⟩ :: s.wr))).map Leak.addr)) ++
      (isa.addrs (.addRsp (wbytes dv)) ((k'.withRegions s.rd (⟨wbase dv s, wbytes dv⟩ :: s.wr)).setReg .rsp
        (k'.gpr .rsp + 8))).map Leak.addr = wfull c dv s u := by
    have a₁ : isa.addrs (.subRsp (wbytes dv)) s = [] := rfl
    have a₂ : ∀ x, isa.addrs (.addRsp (wbytes dv)) x = [] := fun _ => rfl
    have a₃ : ∀ x : State, isa.callAddrs x = [x.gpr .rsp - 8] := fun _ => rfl
    have a₄ : ∀ x : State, isa.retAddrs x = [x.gpr .rsp] := fun _ => rfl
    rw [a₁, a₂, a₃, a₄, List.map_nil, List.nil_append, List.append_nil, State.withRegions_gpr, wstate_rsp, hrsp, hz]
    rfl
  exact ht ▸ hx

/-- A run of the driver from its entry with the slots readable, keeping the
callee-saved registers and its return address, is one of the wrapper. -/
theorem wrap_run {name : String} {drv : Prog isa} {s : State} (hs : wbytes dv + 8 ≤ (s.gpr .rsp).toNat)
    (hb : wbytes dv < 4096) {u : List Leak} {k' : State}
    (f : Exec isa drv (wslot c dv s) u (k'.withRegions (s.rd ++ [⟨wbase dv s, wbytes dv⟩]) s.wr))
    (hg : gprPreserved (wnarrow c dv s) k') :
    Exec isa (c.wrapperX dv name drv) s (wfull c dv s u) (fwdFinal (wbytes dv) s k') := by
  obtain ⟨hcs, hra⟩ := hg
  have ewr : (wnarrow c dv s).gpr .rsp = (wentry c dv s).gpr .rsp := congrFun (State.withRegions_gpr _ _ _) .rsp
  have ewm : (wnarrow c dv s).mem = (wentry c dv s).mem := rfl
  have hrsp : k'.gpr .rsp = (wentry c dv s).gpr .rsp := (hcs .rsp (by decide)).trans ewr
  exact wrap_exec c dv hs hb (entry_of_slot c dv f) hrsp (by rw [ewr, ewm] at hra; rw [hrsp]; exact hra)

/-- Two runs of a wrapper whose driver's runs leak the same `u` leak the same. -/
theorem wrap_det {name : String} {drv : Prog isa} {s₁ s₂ : State} (hs₁ : wbytes dv + 8 ≤ (s₁.gpr .rsp).toNat)
    (hs₂ : wbytes dv + 8 ≤ (s₂.gpr .rsp).toNat) (hb : wbytes dv < 4096) (hsp : s₁.gpr .rsp = s₂.gpr .rsp)
    {u : List Leak} {k₁ k₂ : State}
    (f₁ : Exec isa drv (wslot c dv s₁) u (k₁.withRegions (s₁.rd ++ [⟨wbase dv s₁, wbytes dv⟩]) s₁.wr))
    (f₂ : Exec isa drv (wslot c dv s₂) u (k₂.withRegions (s₂.rd ++ [⟨wbase dv s₂, wbytes dv⟩]) s₂.wr))
    (hg₁ : gprPreserved (wnarrow c dv s₁) k₁) (hg₂ : gprPreserved (wnarrow c dv s₂) k₂)
    {t₁ t₂ : List Leak} {s₁' s₂' : State}
    (e₁ : Exec isa (c.wrapperX dv name drv) s₁ t₁ s₁') (e₂ : Exec isa (c.wrapperX dv name drv) s₂ t₂ s₂') :
    t₁ = t₂ := by
  rw [(Exec.det e₁ (wrap_run c dv hs₁ hb f₁ hg₁)).1, (Exec.det e₂ (wrap_run c dv hs₂ hb f₂ hg₂)).1]
  simp only [wfull, wtrace, wbase, hsp]

/-- The slots hold their values at the driver's entry, from a state whose
writable regions and stack `D` bytes below the driver's entry are apart from
the wrapper's frame. -/
theorem wslot_inv {s : State} {D : Nat} (hs : wbytes c.dataVals + 8 ≤ (s.gpr .rsp).toNat)
    (hD : D + wbytes c.dataVals + 8 ≤ (s.gpr .rsp).toNat)
    (hw : ∀ r ∈ s.wr, (⟨wbase c.dataVals s, wbytes c.dataVals⟩ : Region).Disjoint r) :
    SlotInv (fnSlots c) ((wentry c c.dataVals s).gpr .rsp) D 0 (wslot c c.dataVals s) ∧
      DataInv c.dataSlots ((wentry c c.dataVals s).gpr .rsp) D 0 (wslot c c.dataVals s) := by
  have hB := wbytes_eq c.dataVals
  obtain ⟨-, m₀, mk⟩ := wstate_mem c c.dataVals hs
  have e8 := wentry_add8 c c.dataVals s
  have eK : ∀ k, (wentry c c.dataVals s).gpr .rsp + BitVec.ofNat 64 (8 * (k + 2)) =
      wbase c.dataVals s + BitVec.ofNat 64 (8 * (k + 1)) := fun k => by
    rw [show 8 * (k + 2) = 8 + 8 * (k + 1) by omega, BitVec.ofNat_add, ← BitVec.add_assoc, e8]
  have hsD : D + wbytes c.dataVals + 8 < 2 ^ 64 := by have := (s.gpr .rsp).isLt; omega
  have hread : ∀ d, d + 8 ≤ wbytes c.dataVals →
      (wslot c c.dataVals s).mem.readW (wbase c.dataVals s + BitVec.ofNat 64 d) 64 =
        (wstate c c.dataVals s).mem.readW (wbase c.dataVals s + BitVec.ofNat 64 d) 64 :=
    fun d hd => wentry_read c c.dataVals hs hd
  have hin : ∀ d, d + 8 ≤ wbytes c.dataVals →
      InRegions ((wslot c c.dataVals s).rd ++ (wslot c c.dataVals s).wr) (wbase c.dataVals s + BitVec.ofNat 64 d) 8 :=
    fun d hd => ⟨⟨wbase c.dataVals s, wbytes c.dataVals⟩, by simp, Offset.contains_base _ hd (by omega)⟩
  have hoff : ∀ d, d + 8 ≤ wbytes c.dataVals + 8 →
      (⟨(wentry c c.dataVals s).gpr .rsp + BitVec.ofNat 64 d, 8⟩ : Region).Disjoint
        (below ((wentry c c.dataVals s).gpr .rsp) D) :=
    fun d hd => Offset.disjoint_below _ (by omega)
  have hsub : ∀ d, d + 8 ≤ wbytes c.dataVals →
      Region.Sub ⟨wbase c.dataVals s + BitVec.ofNat 64 d, 8⟩ ⟨wbase c.dataVals s, wbytes c.dataVals⟩ := fun d hd =>
    Offset.sub_base _ hd
  have e8' : (wentry c c.dataVals s).gpr .rsp + BitVec.ofNat 64 slotCore = wbase c.dataVals s + BitVec.ofNat 64 0 := by
    rw [show slotCore = 8 from rfl, e8]; exact (BitVec.add_zero _).symm
  have hsyW : (wslot c c.dataVals s).syms = s.syms := by
    simp only [wslot, wentry, State.withRegions, State.callEntry, State.setReg]
    exact wstate_syms c c.dataVals s
  have hlen : ∀ k, k < c.dataVals.length → 8 * (k + 1) + 8 ≤ wbytes c.dataVals := fun k hk => by omega
  refine ⟨⟨by simp, fun p hp => ?_, fun p hp r hr => ?_, fun p hp => ?_⟩,
    ⟨by simp, fun p hp => ?_, fun p hp r hr => ?_, fun p hp => ?_⟩⟩
  · simp only [fnSlots, List.mem_singleton] at hp; subst hp
    show (wslot c c.dataVals s).load64 ((wentry c c.dataVals s).gpr .rsp + BitVec.ofNat 64 slotCore) =
      some ((wslot c c.dataVals s).syms c.coreN)
    rw [hsyW, e8']
    simp only [State.load64, hin 0 (by omega), ite_true]
    rw [hread 0 (by omega), BitVec.add_zero, m₀]
  · simp only [fnSlots, List.mem_singleton] at hp; subst hp
    show Region.Disjoint ⟨(wentry c c.dataVals s).gpr .rsp + BitVec.ofNat 64 slotCore, 8⟩ r
    rw [e8']
    exact (hw r (by simpa using hr)).sub_left (hsub 0 (by omega))
  · simp only [fnSlots, List.mem_singleton] at hp; subst hp
    exact hoff 8 (by omega)
  · obtain ⟨⟨v, k⟩, hk, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hk', hv⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hk)
    show (wslot c c.dataVals s).load64 _ = some v
    rw [eK]
    simp only [State.load64, hin _ (hlen k hk'), ite_true]
    rw [hread _ (hlen k hk'), mk k hk', hv]
  · obtain ⟨⟨v, k⟩, hk, rfl⟩ := List.mem_map.mp hp
    have hk' := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hk)).1
    show Region.Disjoint ⟨(wentry c c.dataVals s).gpr .rsp + BitVec.ofNat 64 (8 * (k + 2)), 8⟩ r
    rw [eK]
    exact (hw r (by simpa using hr)).sub_left (hsub _ (hlen k hk'))
  · obtain ⟨⟨v, k⟩, hk, rfl⟩ := List.mem_map.mp hp
    have hk' := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hk)).1
    exact hoff _ (by omega)

end

/-! ## The wrapper's run, from the code's -/

section
open VG.Proof.Pbkdf2.Md.X86_64 (MdHash)
open VG.Proof.HmacTable.X86_64 (tables fnsOf names)
open VG.Proof.Ecdsa.Rfc6979.X86_64
open VG.Impl.ForwardCall.X86_64 (storeAddrs)

variable {R : RfcCurve} {T : Spec.Ecdsa.Rfc6979.TableInstance} {vs : List MdHash}

/-- What `PreWS` says of the stack and the writable regions. -/
theorem PreWS.stk {S : Nat} {w : MdHash} {s : State} (h : PreWS R T vs S w s) :
    S ≤ (s.gpr .rsp).toNat ∧ s.wr = [⟨s.gpr .rdi, 2 * T.ecdsa.curve.len⟩, ⟨s.gpr .r8, 8192⟩] ∧
      (⟨s.gpr .rsp - BitVec.ofNat 64 S, S⟩ : Region).Disjoint ⟨s.gpr .rdi, 2 * T.ecdsa.curve.len⟩ ∧
      (⟨s.gpr .rsp - BitVec.ofNat 64 S, S⟩ : Region).Disjoint ⟨s.gpr .rsi, T.ecdsa.curve.len⟩ ∧
      (⟨s.gpr .rsp - BitVec.ofNat 64 S, S⟩ : Region).Disjoint ⟨s.gpr .rdx, w.H.D⟩ ∧
      (⟨s.gpr .rsp - BitVec.ofNat 64 S, S⟩ : Region).Disjoint ⟨s.gpr .r8, 8192⟩ ∧
      (⟨s.gpr .rsp, 8⟩ : Region).Disjoint ⟨s.gpr .rdi, 2 * T.ecdsa.curve.len⟩ ∧
      (s.gpr .rsi).toNat + T.ecdsa.curve.len ≤ 2 ^ 64 ∧ (s.gpr .rdx).toNat + w.H.D ≤ 2 ^ 64 ∧
      (s.gpr .rdi).toNat + 2 * T.ecdsa.curve.len ≤ 2 ^ 64 := by
  obtain ⟨⟨hS, -, hw, -, -, -, -, -, ro, -, -, -, ko, kd, kg, kc, no, nd, ng, -⟩, -⟩ := h
  simp only [entryOf, instOf] at hS hw ko kd kg kc ro nd ng no
  exact ⟨hS, hw, ko, kd, kg, kc, ro, nd, ng, no⟩

end

/-! ## The wrapper's correctness -/

section
open VG.Proof.Pbkdf2.Md.X86_64 (MdHash)
open VG.Proof.HmacTable.X86_64 (tables fnsOf names)
open VG.Proof.Ecdsa.Rfc6979.X86_64
open VG.Impl.Ecdsa.Rfc6979.X86_64.Shared (wbytes)

variable {R : RfcCurve} {T : Spec.Ecdsa.Rfc6979.TableInstance} {vs : List MdHash}

theorem bytesAt_frame {m m' : Mem} {F : Region} (hf : Frame [F] m m') {a : Addr} {n : Nat}
    (hd : (⟨a, n⟩ : Region).Disjoint F) (hn : n ≤ 2 ^ 64) :
    Spec.Ecdsa.bytesAt m' a n = Spec.Ecdsa.bytesAt m a n := by
  simp only [Spec.Ecdsa.bytesAt]
  exact List.map_congr_left fun i hi =>
    hf.bytes (R := ⟨a, n⟩) (fun r hr => by rw [List.mem_singleton.mp hr]; exact hd) hn (List.mem_range.mp hi)

/-- The wrapper's frame lies in the stack the contract gives, below its `rsp`. -/
theorem frame_sub (dv : List (BitVec 64)) {S : Nat} (s : State) :
    Region.Sub ⟨wbase dv s, wbytes dv⟩
      ⟨s.gpr .rsp - BitVec.ofNat 64 (S + (wbytes dv + 8)), S + (wbytes dv + 8)⟩ :=
  Offset.sub_below _ (by omega) (by omega)

theorem entry_sub (dv : List (BitVec 64)) {S : Nat} (s : State) :
    Region.Sub ⟨s.gpr .rsp - BitVec.ofNat 64 (wbytes dv + 8), wbytes dv + 8⟩
      ⟨s.gpr .rsp - BitVec.ofNat 64 (S + (wbytes dv + 8)), S + (wbytes dv + 8)⟩ :=
  Offset.sub_below _ (by omega) (by omega)

/-- The wrapper's frame lies apart from the writable regions. -/
theorem frame_wr (dv : List (BitVec 64)) {S : Nat} {w : MdHash} {s : State}
    (hp : PreWS R T vs (S + (wbytes dv + 8)) w s) : ∀ r ∈ s.wr, (⟨wbase dv s, wbytes dv⟩ : Region).Disjoint r := by
  obtain ⟨-, hwr, ko, -, -, kc, -, -, -, -⟩ := hp.stk
  intro r hr
  rw [hwr] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ko.sub_left (frame_sub dv s)
  · exact kc.sub_left (frame_sub dv s)

/-- What a run of the wrapper `c.wrapperX dv name drv` from `s` gives: at the
driver's entry, the contract's post and the callee-saved registers, and
memory changed only in the writable regions and the stack. -/
def WrapOk (R : RfcCurve) (T : Spec.Ecdsa.Rfc6979.TableInstance) (vs : List MdHash) (c : Cfg)
    (dv : List (BitVec 64)) (name : String) (drv : Prog isa) (s : State) : Prop :=
  ∃ t k', Exec isa (c.wrapperX dv name drv) s t (fwdFinal (wbytes dv) s k') ∧
    gprPreserved (wnarrow c dv s) k' ∧ (tabK R T vs).post (wnarrow c dv s) k' ∧
    Frame ((wnarrow c dv s).wr ++ [below ((wnarrow c dv s).gpr .rsp) (stackT R.xs)]) (wnarrow c dv s).mem k'.mem

/-- `WrapOk` from every state meeting the contract the proof is written
against, `wbytes dv + 8` bytes further up the stack. -/
def WrapCor (R : RfcCurve) (T : Spec.Ecdsa.Rfc6979.TableInstance) (vs : List MdHash) (c : Cfg)
    (dv : List (BitVec 64)) (name : String) (drv : Prog isa) : Prop :=
  ∀ {w : MdHash}, w ∈ vs → WOk w → ∀ {s : State}, PreWS R T vs (stackT R.xs + (wbytes dv + 8)) w s →
    WrapOk R T vs c dv name drv s

/-- The wrapper of `vg_ecdsa_rfc6979_sign_q<Q>`: from the run of `signCode`
at the driver's entry (`signT_ok`), with the slots (`SlottedD.run`). -/
theorem wrap_correct (hC : CurveT R T) (ht : T.tries < 2 ^ 32)
    (hd : (signCode (cfgT R T.tries vs)).x86_64Depth ≤ stackT R.xs)
    (hb : wbytes (cfgT R T.tries vs).dataVals < 4096) :
    WrapCor R T vs (cfgT R T.tries vs) (cfgT R T.tries vs).dataVals (cfgT R T.tries vs).driverName
      (cfgT R T.tries vs).driver := by
  intro w hv hw s hp
  obtain ⟨hS, -⟩ := hp.stk
  have hs : wbytes (cfgT R T.tries vs).dataVals + 8 ≤ (s.gpr .rsp).toNat := by omega
  obtain ⟨t, k', ek, hg, hpost⟩ := signT_ok hC (⟨w, hv, hw, preW_entry _ _ hp⟩ :
    (tabK R T vs).pre (wnarrow (cfgT R T.tries vs) (cfgT R T.tries vs).dataVals s))
  have hdT : (signCodeT R T.tries vs).x86_64Depth = (signCode (cfgT R T.tries vs)).x86_64Depth := rfl
  have hfr := Exec.stackFrame (SpSafe.of_all (signCode_sp R T.tries vs)) ek (by have := (s.gpr .rsp).isLt; omega)
  obtain ⟨inv, dinv⟩ := wslot_inv _ hs (D := stackT R.xs) (by omega) (frame_wr _ hp)
  obtain ⟨u, eu⟩ := (driver_slotted _ ht).run (SpSafe.of_all (signCode_sp R T.tries vs))
    (by omega) (by have := (s.gpr .rsp).isLt; omega) inv dinv
    (slot_widen (p := signCode (cfgT R T.tries vs)) _ _ ek)
  exact ⟨_, k', wrap_run _ _ hs hb eu hg, hg, hpost,
    Frame.below_mono hfr (hdT ▸ hd) (by have := (s.gpr .rsp).isLt; omega)⟩

end

/-! ## The wrapper's constant time -/

section
open VG.Proof.Pbkdf2.Md.X86_64 (MdHash)
open VG.Proof.HmacTable.X86_64 (tables fnsOf names)
open VG.Proof.Ecdsa.Rfc6979.X86_64
open VG.Impl.Ecdsa.Rfc6979.X86_64.Shared (wbytes)

variable {R : RfcCurve} {T : Spec.Ecdsa.Rfc6979.TableInstance} {vs : List MdHash}

/-- RFC 6979's result at the driver's entry is the one at the wrapper's. -/
theorem result_entry (c : Cfg) (dv : List (BitVec 64)) {S : Nat} {w : MdHash} {s : State}
    (hp : PreWS R T vs (S + (wbytes dv + 8)) w s) :
    (instOf T w).result (wnarrow c dv s).mem ((wnarrow c dv s).gpr .rsi) ((wnarrow c dv s).gpr .rdx) =
      (instOf T w).result s.mem (s.gpr .rsi) (s.gpr .rdx) := by
  obtain ⟨hS, -, -, kd, kg, -, -, nd, ng, -⟩ := hp.stk
  have hs : wbytes dv + 8 ≤ (s.gpr .rsp).toNat := by omega
  have hm := wentry_mem c dv hs
  have em : (wnarrow c dv s).mem = (wentry c dv s).mem := rfl
  rw [wnarrow_gpr c dv s (by decide) (by decide), wnarrow_gpr c dv s (by decide) (by decide), em]
  simp only [Proof.Ecdsa.Rfc6979.Instance.result, instOf]
  rw [bytesAt_frame hm ((kd.sub_left (entry_sub dv s)).symm) (by omega),
    bytesAt_frame hm ((kg.sub_left (entry_sub dv s)).symm) (by omega)]

/-- The public data at the driver's entries agree, from the wrapper's. -/
theorem pub_entry (c : Cfg) (dv : List (BitVec 64)) {w : MdHash} (hv : w ∈ vs) (hw : WOk w) {s₁ s₂ : State}
    (p₁ : PreWS R T vs (stackT R.xs + (wbytes dv + 8)) w s₁)
    (p₂ : PreWS R T vs (stackT R.xs + (wbytes dv + 8)) w s₂)
    (hpub : (rfcX86_64 R.E.combConsts (instOf T w) (stackT R.xs + (wbytes dv + 8)) (tabFacts w.H (fnsOf vs))
      (names vs)).pub (entryOf w s₁) (entryOf w s₂)) :
    (tabK R T vs).pub (wnarrow c dv s₁) (wnarrow c dv s₂) := by
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈, g₉⟩ := hpub
  simp only [entryOf, reduceCtorEq, ↓reduceIte] at g₁ g₂ g₃ g₄ g₅ g₆ g₇
  refine ⟨w, hv, hw, preW_entry c dv p₁, preW_entry c dv p₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [entryOf, reduceCtorEq, ↓reduceIte]
  · rw [State.withRegions_gpr, State.withRegions_gpr, wentry_rsp, wentry_rsp, g₁]
  · rw [wnarrow_gpr c dv _ (by decide) (by decide), wnarrow_gpr c dv _ (by decide) (by decide), g₂]
  · rw [wnarrow_gpr c dv _ (by decide) (by decide), wnarrow_gpr c dv _ (by decide) (by decide), g₃]
  · rw [wnarrow_gpr c dv _ (by decide) (by decide), wnarrow_gpr c dv _ (by decide) (by decide), g₄]
  · rw [wnarrow_gpr c dv _ (by decide) (by decide), wnarrow_gpr c dv _ (by decide) (by decide), g₅]
  · rw [wnarrow_gpr c dv _ (by decide) (by decide), wnarrow_gpr c dv _ (by decide) (by decide), g₆]
  · show ((instOf T w).result _ _ _).2 = ((instOf T w).result _ _ _).2
    rw [result_entry c dv p₁, result_entry c dv p₂]; exact g₇
  · intro c' hc'; rw [wnarrow_syms, wnarrow_syms]; exact g₈ c' hc'
  · intro n hn; rw [wnarrow_syms, wnarrow_syms]; exact g₉ n hn

/-- Two runs of the wrapper from states whose public data agree leak the same. -/
def WrapCT (R : RfcCurve) (T : Spec.Ecdsa.Rfc6979.TableInstance) (vs : List MdHash) (c : Cfg)
    (dv : List (BitVec 64)) (name : String) (drv : Prog isa) : Prop :=
  ∀ {w : MdHash}, w ∈ vs → WOk w → ∀ {s₁ s₂ : State},
    PreWS R T vs (stackT R.xs + (wbytes dv + 8)) w s₁ → PreWS R T vs (stackT R.xs + (wbytes dv + 8)) w s₂ →
    (rfcX86_64 R.E.combConsts (instOf T w) (stackT R.xs + (wbytes dv + 8)) (tabFacts w.H (fnsOf vs))
      (names vs)).pub (entryOf w s₁) (entryOf w s₂) → s₁.syms c.coreN = s₂.syms c.coreN →
    ∀ {t₁ t₂ : List Leak} {s₁' s₂' : State},
      Exec isa (c.wrapperX dv name drv) s₁ t₁ s₁' → Exec isa (c.wrapperX dv name drv) s₂ t₂ s₂' → t₁ = t₂

/-- The wrapper of `vg_ecdsa_rfc6979_sign_q<Q>`: the runs of `signCode` at the
driver's entries leak the same (`signT_ct`), and so do the driver's
(`SlottedD.run₂`), around which the wrapper leaks only addresses below `rsp`. -/
theorem wrap_ct (hC : CurveT R T) (ht : T.tries < 2 ^ 32)
    (hin : ∀ n ∈ UpperLock.inames (signCode (cfgT R T.tries vs)), n ∈ names vs)
    (hd : (signCode (cfgT R T.tries vs)).x86_64Depth ≤ stackT R.xs)
    (hb : wbytes (cfgT R T.tries vs).dataVals < 4096) :
    WrapCT R T vs (cfgT R T.tries vs) (cfgT R T.tries vs).dataVals (cfgT R T.tries vs).driverName
      (cfgT R T.tries vs).driver := by
  intro w hv hw s₁ s₂ p₁ p₂ hpub hfn t₁ t₂ s₁' s₂' e₁ e₂
  have hpk := pub_entry (cfgT R T.tries vs) (cfgT R T.tries vs).dataVals hv hw p₁ p₂ hpub
  obtain ⟨g₁, -, -, -, -, -, -, -, g₉⟩ := hpub
  simp only [entryOf, reduceCtorEq, ↓reduceIte] at g₁
  obtain ⟨hS₁, -⟩ := p₁.stk
  obtain ⟨hS₂, -⟩ := p₂.stk
  have hs₁ : wbytes (cfgT R T.tries vs).dataVals + 8 ≤ (s₁.gpr .rsp).toNat := by omega
  have hs₂ : wbytes (cfgT R T.tries vs).dataVals + 8 ≤ (s₂.gpr .rsp).toNat := by omega
  have hk₁ : (tabK R T vs).pre (wnarrow (cfgT R T.tries vs) (cfgT R T.tries vs).dataVals s₁) :=
    ⟨w, hv, hw, preW_entry _ _ p₁⟩
  have hk₂ : (tabK R T vs).pre (wnarrow (cfgT R T.tries vs) (cfgT R T.tries vs).dataVals s₂) :=
    ⟨w, hv, hw, preW_entry _ _ p₂⟩
  obtain ⟨t₁', k₁', ek₁, hg₁, -⟩ := signT_ok hC hk₁
  obtain ⟨t₂', k₂', ek₂, hg₂, -⟩ := signT_ok hC hk₂
  have htt := signT_ct hC _ _ _ _ _ _ hk₁ hk₂ hpk ek₁ ek₂
  have hsp := SpSafe.of_all (signCode_sp R T.tries vs)
  obtain ⟨inv₁, dinv₁⟩ := wslot_inv _ hs₁ (D := stackT R.xs) (by omega) (frame_wr _ p₁)
  obtain ⟨inv₂, dinv₂⟩ := wslot_inv _ hs₂ (D := stackT R.xs) (by omega) (frame_wr _ p₂)
  have hsp₂ : (wentry (cfgT R T.tries vs) (cfgT R T.tries vs).dataVals s₂).gpr .rsp =
      (wentry (cfgT R T.tries vs) (cfgT R T.tries vs).dataVals s₁).gpr .rsp := by
    rw [wentry_rsp, wentry_rsp, g₁]
  rw [hsp₂] at inv₂ dinv₂
  have hsyW : ∀ s, (wslot (cfgT R T.tries vs) (cfgT R T.tries vs).dataVals s).syms = s.syms := fun s =>
    wnarrow_syms _ _ s
  obtain ⟨-, u, f₁, f₂⟩ := (driver_slotted _ ht).run₂ hsp (by omega) (by have := (s₁.gpr .rsp).isLt; omega)
    inv₁ inv₂ dinv₁ dinv₂
    (fun p hp => by
      simp only [fnSlots, List.mem_singleton] at hp; subst hp
      rw [hsyW, hsyW]; exact hfn)
    (fun n hn => by rw [hsyW, hsyW]; exact g₉ n (hin n hn))
    (slot_widen (p := signCode (cfgT R T.tries vs)) _ _ ek₁)
    (slot_widen (p := signCode (cfgT R T.tries vs)) _ _ ek₂) (r₁ := []) (r₂ := []) (by rw [htt])
  exact wrap_det _ _ hs₁ hs₂ hb g₁ f₁ f₂ hg₁ hg₂ e₁ e₂

end

/-! ## The wrapper, verified -/

section
open VG.Proof.Pbkdf2.Md.X86_64 (MdHash)
open VG.Proof.HmacTable.X86_64 (tables fnsOf names Coh tableOf mem_names tabOK_of held_tableOf hashAt_tableOf)
open VG.Proof.Ecdsa.Rfc6979.X86_64
open VG.Impl.Ecdsa.Rfc6979.X86_64.Shared (wbytes)

variable {R : RfcCurve} {T : Spec.Ecdsa.Rfc6979.TableInstance} {vs : List MdHash}

open Spec.Weierstrass Spec.Ecdsa in
/-- `tabK`, for `e` bytes more of stack, with `fn`'s address public. -/
def tabKW (R : RfcCurve) (T : Spec.Ecdsa.Rfc6979.TableInstance) (vs : List MdHash) (fn : String) (e : Nat) :
    Contract isa where
  pre s := ∃ w ∈ vs, WOk w ∧ PreWS R T vs (stackT R.xs + e) w s
  post s s' := ∀ w ∈ vs, WOk w → PreWS R T vs (stackT R.xs + e) w s →
    match (T.result w.mgf.G w.ok.SH.H s.mem (s.gpr .rsi) (s.gpr .rdx)).1 with
    | some rs => (s'.gpr .rax).setWidth 32 = 1 ∧
        bytesAt s'.mem (s.gpr .rdi) (2 * T.ecdsa.curve.len) = encode T.ecdsa.curve rs
    | none => (s'.gpr .rax).setWidth 32 = 0 ∧
        bytesAt s'.mem (s.gpr .rdi) (2 * T.ecdsa.curve.len) = List.replicate (2 * T.ecdsa.curve.len) 0
  pub s₁ s₂ := ∃ w ∈ vs, WOk w ∧ PreWS R T vs (stackT R.xs + e) w s₁ ∧ PreWS R T vs (stackT R.xs + e) w s₂ ∧
    (rfcX86_64 R.E.combConsts (instOf T w) (stackT R.xs + e) (tabFacts w.H (fnsOf vs)) (names vs)).pub
      (entryOf w s₁) (entryOf w s₂) ∧ s₁.syms fn = s₂.syms fn

theorem fwdFinal_gpr (B : Nat) (s k' : State) {q : Reg} (h : q ≠ .rsp) : (fwdFinal B s k').gpr q = k'.gpr q := by
  simp [fwdFinal, State.setReg, State.setFlags, h]

theorem fwdFinal_rsp (B : Nat) (s k' : State) :
    (fwdFinal B s k').gpr .rsp = k'.gpr .rsp + 8 + BitVec.ofNat 64 B := by
  simp [fwdFinal, State.setReg, State.setFlags]

theorem fwdFinal_mem (B : Nat) (s k' : State) :
    (fwdFinal B s k').mem = lose k'.mem (k'.gpr .rsp + 8) B k'.unknowns := rfl

/-- The wrapper meets `tabKW`, and keeps the callee-saved registers and its return address. -/
theorem wrapX_ok {c : Cfg} {dv : List (BitVec 64)} {name : String} {drv : Prog isa}
    (hb : wbytes dv < 4096) (hcor : WrapCor R T vs c dv name drv) {s : State}
    (h : (tabKW R T vs c.coreN (wbytes dv + 8)).pre s) :
    ∃ t s', Exec isa (c.wrapperX dv name drv) s t s' ∧ gprPreserved s s' ∧
      (tabKW R T vs c.coreN (wbytes dv + 8)).post s s' := by
  obtain ⟨w, hv, hw, hp⟩ := h
  obtain ⟨t, k', he, ⟨hcs, -⟩, hpost, hfr⟩ := hcor hv hw hp
  obtain ⟨hS, hwr, ko, -, -, kc, ro, -, -, no⟩ := hp.stk
  have hs : wbytes dv + 8 ≤ (s.gpr .rsp).toNat := by omega
  have hst : stackT R.xs ≤ 648 := by have := R.hxs; unfold stackT; omega
  have hreg : ∀ q, q ≠ .rax → q ≠ .rsp → (wnarrow c dv s).gpr q = s.gpr q := fun q h₁ h₂ => by
    rw [State.withRegions_gpr]; exact wentry_gpr _ _ s h₁ h₂
  have hrsp : k'.gpr .rsp = s.gpr .rsp - BitVec.ofNat 64 (wbytes dv + 8) := by
    rw [hcs .rsp (by decide), State.withRegions_gpr, wentry_rsp]
  have h8 : k'.gpr .rsp + 8 = wbase dv s := by
    rw [hrsp, ← sub8]; exact BitVec.sub_add_cancel _ _
  -- The frame's release loses only the frame, which lies apart from `out` and the return address.
  have hlose : Frame [⟨wbase dv s, wbytes dv⟩] k'.mem
      (fwdFinal (wbytes dv) s k').mem := by
    rw [fwdFinal_mem, h8]; exact lose_frame _ _ _ _
  refine ⟨t, _, he, ⟨fun q hq => ?_, ?_⟩, fun w' hv' hw' hp' => ?_⟩
  · by_cases hq' : q = .rsp
    · subst hq'
      rw [fwdFinal_rsp, h8]
      simp only [wbase, BitVec.sub_add_cancel]
    · have hqa : q ≠ .rax := fun e => by subst e; simp [calleeSaved] at hq
      rw [fwdFinal_gpr _ _ _ hq', hcs q hq, hreg q hqa hq']
  · obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, rc, -⟩, -⟩ := hp
    simp only [entryOf, reduceCtorEq, ↓reduceIte] at rc
    have hret : (⟨s.gpr .rsp, 8⟩ : Region).Disjoint ⟨wbase dv s, wbytes dv⟩ :=
      Offset.base_disjoint_below _ (by have := (s.gpr .rsp).isLt; omega)
    rw [hlose.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (fun r hr => by
      rw [List.mem_singleton.mp hr]; exact hret) (by decide)]
    have hwn : (wnarrow c dv s).gpr .rsp =
        s.gpr .rsp - BitVec.ofNat 64 (wbytes dv + 8) := by
      rw [State.withRegions_gpr, wentry_rsp]
    rw [hfr.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · rw [State.withRegions_wr, hwr] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ro
        · exact rc
      · rw [List.mem_singleton.mp hr, hwn]
        exact (Offset.base_disjoint_below _ (n := stackT R.xs + (wbytes dv + 8)) (k := 8)
          (by have := (s.gpr .rsp).isLt; omega)).sub_right (below_below _ _ _)) (by decide)]
    exact (wentry_mem _ _ hs).readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact Offset.base_disjoint_below _ (by have := (s.gpr .rsp).isLt; omega)) (by decide)
  · have hres : T.result w'.mgf.G w'.ok.SH.H (wnarrow c dv s).mem
        ((wnarrow c dv s).gpr .rsi) ((wnarrow c dv s).gpr .rdx) =
          T.result w'.mgf.G w'.ok.SH.H s.mem (s.gpr .rsi) (s.gpr .rdx) := by
      rw [← tresult_eq, ← tresult_eq, result_entry _ _ hp']
    have hq := hpost w' hv' hw' (preW_entry _ _ hp')
    rw [hres, hreg .rdi (by decide) (by decide)] at hq
    have hax : (fwdFinal (wbytes dv) s k').gpr .rax = k'.gpr .rax := fwdFinal_gpr _ _ _ (by decide)
    have hby : Spec.Ecdsa.bytesAt (fwdFinal (wbytes dv) s k').mem (s.gpr .rdi)
        (2 * T.ecdsa.curve.len) = Spec.Ecdsa.bytesAt k'.mem (s.gpr .rdi) (2 * T.ecdsa.curve.len) :=
      bytesAt_frame hlose ((ko.sub_left (frame_sub dv s)).symm) (by omega)
    rw [hax, hby]; exact hq

end

/-! ## The wrapper's contract -/

section
open VG.Proof.Pbkdf2.Md.X86_64 (MdHash)
open VG.Proof.HmacTable.X86_64 (tables fnsOf names Coh tableOf mem_names tabOK_of held_tableOf hashAt_tableOf)
open VG.Proof.Ecdsa.Rfc6979.X86_64
open VG.Impl.Ecdsa.Rfc6979.X86_64.Shared (wbytes)

variable {R : RfcCurve} {T : Spec.Ecdsa.Rfc6979.TableInstance} {vs : List MdHash}

/-- Two runs of the wrapper whose public data agree leak the same. -/
theorem wrapX_ct {c : Cfg} {dv : List (BitVec 64)} {name : String} {drv : Prog isa}
    (hct : WrapCT R T vs c dv name drv) :
    ConstantTime isa (tabKW R T vs c.coreN (wbytes dv + 8)).pre (tabKW R T vs c.coreN (wbytes dv + 8)).pub
      (c.wrapperX dv name drv) :=
  fun _ _ _ _ _ _ _ _ ⟨_, hv, hw, p₁, p₂, hpub, hfn⟩ e₁ e₂ => hct hv hw p₁ p₂ hpub hfn e₁ e₂

theorem tried_eqW {S : Nat} {w : MdHash} (hw : WOk w) {s : State} (hp : PreWS R T vs S w s) :
    T.tried 64 s.mem (s.gpr .rsi) (s.gpr .rdx) (s.gpr .r9) =
      ((instOf T w).result s.mem (s.gpr .rsi) (s.gpr .rdx)).2 := by
  simp only [Spec.Ecdsa.Rfc6979.TableInstance.tried, hashAt_tableOf hp.2.1, hw.hmac, tresult_eq]

theorem post_ofW {fn : String} {e : Nat} {s s' : State} (hk : (tabKW R T vs fn e).pre s)
    (hp : (tabKW R T vs fn e).post s s') :
    ∀ (H : Spec.Mgf1.Hash) (F : Spec.Hmac.HashFunction),
      Spec.HmacTable.hashAt 64 s.mem (s.gpr .r9) = some H → Spec.HmacTable.hmacOf H = some F →
        match (T.result H F s.mem (s.gpr .rsi) (s.gpr .rdx)).fst with
        | some rs => BitVec.setWidth 32 (s'.gpr .rax) = 1 ∧
            Spec.Ecdsa.bytesAt s'.mem (s.gpr .rdi) (2 * T.ecdsa.curve.len) = Spec.Ecdsa.encode T.ecdsa.curve rs
        | none => BitVec.setWidth 32 (s'.gpr .rax) = 0 ∧
            Spec.Ecdsa.bytesAt s'.mem (s.gpr .rdi) (2 * T.ecdsa.curve.len) =
              List.replicate (2 * T.ecdsa.curve.len) 0 := by
  intro H F hH hF
  obtain ⟨w, hv, hw, hpre⟩ := hk
  obtain rfl := Option.some.inj (hH.symm.trans (hashAt_tableOf hpre.2.1))
  obtain rfl := Option.some.inj (hF.symm.trans hw.hmac)
  exact hp w hv hw hpre

theorem pub_ofW (hO : OK vs) {fn : String} {e : Nat} {s₁ s₂ : State}
    (h₁ : PreFactsS R T vs (stackT R.xs + e) s₁) (h₂ : PreFactsS R T vs (stackT R.xs + e) s₂)
    (hp : PubFacts R T vs s₁ s₂) (hfn : s₁.syms fn = s₂.syms fn) : (tabKW R T vs fn e).pub s₁ s₂ := by
  obtain ⟨⟨w, hv, hh⟩, f₁⟩ := h₁
  obtain ⟨hh', hg, ht, hc, hn⟩ := hp
  have p₁ := f₁ w hv hh
  have p₂ := h₂.2 w hv ((hh' w hv).mp hh)
  have hw := hO.2.2.2 w hv
  refine ⟨w, hv, hw, p₁, p₂, ⟨hg .rsp (by simp), hg .rdi (by simp), hg .rsi (by simp), hg .rdx (by simp),
    hg .r8 (by simp), hg .r9 (by simp), ?_, hc, hn⟩, hfn⟩
  show ((instOf T w).result s₁.mem (s₁.gpr .rsi) (s₁.gpr .rdx)).2 =
    ((instOf T w).result s₂.mem (s₂.gpr .rsi) (s₂.gpr .rdx)).2
  rw [← tried_eqW hw p₁, ← tried_eqW hw p₂, ht]

/-- The wrapper's contract, `TableInstance.signContract` with `fn`'s address
public and `e` bytes more of stack, implies `tabKW`. -/
theorem tab_impliesW (hsw : T.scratchWords = 1024) (hO : OK vs) {fn : String} {e : Nat} (he : 0 < e)
    (hsat : ∃ s, (specKW T R.E.combConsts vs fn (stackT R.xs + e)).pre s) :
    (tabKW R T vs fn e).Implies (specKW T R.E.combConsts vs fn (stackT R.xs + e)) := by
  obtain ⟨k, hk⟩ : ∃ k, stackT R.xs + e = k + 1 := ⟨stackT R.xs + e - 1, by omega⟩
  have facts : ∀ s, (specKW T R.E.combConsts vs fn (stackT R.xs + e)).pre s →
      PreFactsS R T vs (stackT R.xs + e) s := fun s h => by
    rw [hk] at h ⊢
    generalize hcs : R.E.combConsts = cs at h
    cases cs with
    | nil => exact pre_nilW hsw hO hcs h
    | cons c cs => exact pre_consW hsw hO hcs h
  have pubs : ∀ s₁ s₂, (specKW T R.E.combConsts vs fn (stackT R.xs + e)).pub s₁ s₂ →
      PubFacts R T vs s₁ s₂ ∧ s₁.syms fn = s₂.syms fn := fun s₁ s₂ h => by
    rw [hk] at h
    generalize hcs : R.E.combConsts = cs at h
    cases cs with
    | nil => exact pub_nilW hcs h
    | cons c cs => exact pub_consW hcs h
  refine ⟨fun s h => ?_, fun s s' h hp => ?_,
    fun s₁ s₂ h₁ h₂ hp => pub_ofW hO (facts _ h₁) (facts _ h₂) (pubs _ _ hp).1 (pubs _ _ hp).2, hsat⟩
  · obtain ⟨⟨w, hv, hh⟩, f⟩ := facts s h
    exact ⟨w, hv, hO.2.2.2 w hv, f w hv hh⟩
  · have hk' : (tabKW R T vs fn e).pre s := by
      obtain ⟨⟨w, hv, hh⟩, f⟩ := facts s h
      exact ⟨w, hv, hO.2.2.2 w hv, f w hv hh⟩
    rw [hk]
    generalize R.E.combConsts = cs
    cases cs
    all_goals
      sig_post [Spec.Ecdsa.Rfc6979.TableInstance.signContract, Spec.Ecdsa.Rfc6979.TableInstance.signSig,
        Spec.HmacTable.param, Spec.HmacTable.wordCount, Spec.HmacTable.fns, Abi.withTables, Abi.withFns,
        Sig.wordIndex, X86_64.abi, X86_64.argRegs, Abi.withConsts, stackBelow, String.reduceEq, Option.map_some,
        List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq, exists_eq_left', tableRegion_eq,
        List.append_nil, names_eq]
      exact post_ofW hk' hp

end

/-! ## The wrapper's instructions -/

section
open VG.Proof.Pbkdf2.Md.X86_64 (MdHash)
open VG.Proof.HmacTable.X86_64 (tables fnsOf names)
open VG.Proof.Ecdsa.Rfc6979.X86_64
open VG.Impl.Ecdsa.Rfc6979.X86_64.Shared (valStores wbytes)
open VG.Impl.ForwardCall.X86_64 (storeAddrs storeAddr)

variable {R : RfcCurve} {T : Spec.Ecdsa.Rfc6979.TableInstance} {vs : List MdHash}

/-- What the stores of the slots are. -/
theorem valStores_mem : ∀ {j : Nat} {vs : List (BitVec 64)} {i : Instr}, i ∈ valStores j vs →
    (∃ m, i = .store m .rax) ∨ (∃ v, i = .mov32 .rax (.imm v)) ∨ (∃ v, i = .movImm64 .rax v)
  | _, [], _, h => absurd h List.not_mem_nil
  | j, v :: vs, i, h => by
    rw [valStores_cons] at h
    rcases List.mem_append.mp h with h | h
    · simp only [valStores, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · split
        · exact .inr (.inl ⟨_, rfl⟩)
        · exact .inr (.inr ⟨_, rfl⟩)
      · exact .inl ⟨_, rfl⟩
    · exact valStores_mem h

theorem wstores_mem (c : Cfg) (dv : List (BitVec 64)) {i : Instr} (h : i ∈ storeAddrs 0 [c.coreN] ++ valStores 1 dv) :
    i = .leaSym .rax c.coreN ∨ (∃ m, i = .store m .rax) ∨ (∃ v, i = .mov32 .rax (.imm v)) ∨
      (∃ v, i = .movImm64 .rax v) := by
  rcases List.mem_append.mp h with h | h
  · simp only [storeAddrs, storeAddr, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl ⟨_, rfl⟩)
  · exact .inr (valStores_mem h)

/-- A property of every instruction of the wrapper, from the driver's and the stores'. -/
theorem wrapperX_instrs (c : Cfg) (dv : List (BitVec 64)) (name : String) (drv : Prog isa) {p : Instr → Bool}
    (hsub : p (.subRsp (wbytes dv)) = true) (hadd : p (.addRsp (wbytes dv)) = true)
    (hs : ∀ i ∈ storeAddrs 0 [c.coreN] ++ valStores 1 dv, p i = true)
    (hd : (instrs drv).all p = true) : (instrs (c.wrapperX dv name drv)).all p = true := by
  have e : instrs (c.wrapperX dv name drv) = .subRsp (wbytes dv) ::
      (storeAddrs 0 [c.coreN] ++ valStores 1 dv ++ instrs drv ++ [.addRsp (wbytes dv)]) := rfl
  rw [e, List.all_cons, List.all_append, List.all_append, List.all_cons, List.all_nil,
    List.all_eq_true.mpr hs, hd, hsub, hadd] <;> rfl

/-- A property of every instruction of the driver, from `signCode`'s and the slots' loads. -/
theorem driver_instrs (c : Cfg) (ht : c.tries < 2 ^ 32) {p : Instr → Bool} (hp : ∀ d, p (slotCall d) = true)
    (hpD : ∀ r d, r ≠ .rsp → p (.mov r (.mem (slotOp d))) = true) (h : (instrs (signCode c)).all p = true) :
    (instrs c.driver).all p = true := by
  rw [← Code.allInstrs_eq] at h ⊢
  exact (driver_slotted c ht).allInstrs hp hpD h

theorem wrapperX_mx (c : Cfg) (dv : List (BitVec 64)) (name : String) {drv : Prog isa}
    (h : drv.allInstrs (fun i => !loadsMxcsr i) = true) :
    (c.wrapperX dv name drv).allInstrs (fun i => !loadsMxcsr i) = true := by
  rw [Code.allInstrs_eq] at h ⊢
  refine wrapperX_instrs c dv name drv rfl rfl (fun i hi => ?_) h
  rcases wstores_mem c dv hi with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

theorem driver_mx (c : Cfg) (ht : c.tries < 2 ^ 32)
    (h : (signCode c).allInstrs (fun i => !loadsMxcsr i) = true) :
    c.driver.allInstrs (fun i => !loadsMxcsr i) = true := by
  rw [Code.allInstrs_eq] at h ⊢
  exact driver_instrs c ht (fun _ => rfl) (fun _ _ _ => rfl) h

theorem wrapperX_sp (c : Cfg) (dv : List (BitVec 64)) (name : String) {drv : Prog isa}
    (hdr : drv.all (fun i => !isa.writesSp i) = true) :
    (c.wrapperX dv name drv).all (fun i => !isa.writesSp i) = true := by
  have hs : (storeAddrs 0 [c.coreN] ++ valStores 1 dv).all (fun i => !isa.writesSp i) = true :=
    List.all_eq_true.mpr fun i hi => by
      rcases wstores_mem c dv hi with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have e : ∀ p : Instr → Bool, (c.wrapperX dv name drv).all p = (p (.subRsp (wbytes dv)) &&
      ((storeAddrs 0 [c.coreN] ++ valStores 1 dv).all p && drv.all p) && p (.addRsp (wbytes dv))) :=
    fun _ => rfl
  rw [e, hs, hdr] <;> rfl

theorem wrapper_sp (c : Cfg) (ht : c.tries < 2 ^ 32) (h : (signCode c).all (fun i => !isa.writesSp i) = true) :
    c.wrapper.all (fun i => !isa.writesSp i) = true :=
  wrapperX_sp c _ _ ((driver_slotted c ht).all (fun _ => rfl) (fun r d hr => by simp [hr]) h)

/-- A wrapper meets the wrapper's contract, given a state that meets it. -/
theorem wrapX_verified (hsw : T.scratchWords = 1024) (hO : OK vs) {c : Cfg} {dv : List (BitVec 64)} {name : String}
    {drv : Prog isa} (hb : wbytes dv < 4096) (hcor : WrapCor R T vs c dv name drv) (hct : WrapCT R T vs c dv name drv)
    (hmx : drv.allInstrs (fun i => !loadsMxcsr i) = true)
    (hsat : ∃ s, (specKW T R.E.combConsts vs c.coreN (stackT R.xs + (wbytes dv + 8))).pre s) :
    Verified X86_64.target (c.wrapperX dv name drv)
      (specKW T R.E.combConsts vs c.coreN (stackT R.xs + (wbytes dv + 8))) :=
  Verified.of_correct (fun _ h => let ⟨t, s', he, hg, hp⟩ := wrapX_ok hb hcor h
      ⟨t, s', he, abiPreserved_of_exec (wrapperX_mx c dv name hmx) he hg, hp⟩)
    (wrapX_ct hct) (tab_impliesW hsw hO (by omega) hsat)

/-- The wrapper of `vg_ecdsa_rfc6979_sign_q<Q>` meets the wrapper's contract. -/
theorem wrap_verified (hC : CurveT R T) (hsw : T.scratchWords = 1024) (hO : OK vs) (ht : T.tries < 2 ^ 32)
    (hin : ∀ n ∈ UpperLock.inames (signCode (cfgT R T.tries vs)), n ∈ names vs)
    (hd : (signCode (cfgT R T.tries vs)).x86_64Depth ≤ stackT R.xs) (hb : wbytes (cfgT R T.tries vs).dataVals < 4096)
    (hsat : ∃ s, (specKW T R.E.combConsts vs (cfgT R T.tries vs).coreN
      (stackT R.xs + (wbytes (cfgT R T.tries vs).dataVals + 8))).pre s) :
    Verified X86_64.target (cfgT R T.tries vs).wrapper
      (specKW T R.E.combConsts vs (cfgT R T.tries vs).coreN
        (stackT R.xs + (wbytes (cfgT R T.tries vs).dataVals + 8))) :=
  wrapX_verified hsw hO hb (wrap_correct hC ht hd hb) (wrap_ct hC ht hin hd hb)
    (driver_mx _ ht (signCode_mx R T.tries vs)) hsat

end

/-! ## The wrapper of `vg_ecdsa_rfc6979_sign`

`Cfg.wrapperG` is `Cfg.wrapperX` with the words `dataValsG`: its slots, at
the driver's entry, are those `driverG_ok` and `driverG_ct` (`Generic.lean`)
read (`SlotPreW`). -/

section
open VG.Proof.Pbkdf2.Md.X86_64 (MdHash)
open VG.Proof.HmacTable.X86_64 (tables fnsOf names)
open VG.Proof.Ecdsa.Rfc6979.X86_64
open VG.Impl.Ecdsa.Rfc6979.X86_64.Shared (wbytes)

variable {R : RfcCurve} {T : Spec.Ecdsa.Rfc6979.TableInstance} {vs : List MdHash}

theorem dataValsG_length (R : RfcCurve) (tries : Nat) (vs : List MdHash) :
    (cfgT R tries vs).dataValsG.length = R.E.n + 2 := by
  simp only [Cfg.dataValsG, List.length_cons, List.length_map, List.length_range]; rfl

theorem wbytesG_eq (R : RfcCurve) (tries : Nat) (vs : List MdHash) :
    wbytes (cfgT R tries vs).dataValsG = 24 + 8 * R.E.n := by
  rw [wbytes_eq, dataValsG_length]; omega

/-- The slots `driverG` reads, at its entry from the wrapper: the wrapper's frame. -/
theorem slotsAt_wnarrow (R : RfcCurve) (tries : Nat) (vs : List MdHash) (s : State) :
    slotsAt R (wnarrow (cfgT R tries vs) (cfgT R tries vs).dataValsG s) =
      ⟨wbase (cfgT R tries vs).dataValsG s, wbytes (cfgT R tries vs).dataValsG⟩ := by
  show (⟨(wnarrow (cfgT R tries vs) (cfgT R tries vs).dataValsG s).gpr .rsp + BitVec.ofNat 64 8,
    24 + 8 * R.E.n⟩ : Region) = _
  rw [State.withRegions_gpr, wentry_add8, wbytesG_eq]

theorem start_wslotG (R : RfcCurve) (tries : Nat) (vs : List MdHash) (s : State) :
    (wnarrow (cfgT R tries vs) (cfgT R tries vs).dataValsG s).withRegions
      ((wnarrow (cfgT R tries vs) (cfgT R tries vs).dataValsG s).rd ++
        [slotsAt R (wnarrow (cfgT R tries vs) (cfgT R tries vs).dataValsG s)])
      (wnarrow (cfgT R tries vs) (cfgT R tries vs).dataValsG s).wr =
      wslot (cfgT R tries vs) (cfgT R tries vs).dataValsG s := by
  rw [slotsAt_wnarrow]
  simp only [State.withRegions_withRegions, State.withRegions_rd, State.withRegions_wr]

/-- A run ends with the regions it started with. -/
theorem exec_regions {p : Prog isa} {a k : State} {u : List Leak} (h : Exec isa p a u k) :
    Exec isa p a u (k.withRegions a.rd a.wr) := by
  obtain ⟨hr, hw⟩ := Exec.rdwr h
  rw [← hr, ← hw]; exact h

/-- The slots hold what `vg_ecdsa_rfc6979_sign` reads, at its entry from the wrapper. -/
theorem slotPreW_entry (hC : CurveT R T) {S : Nat} {w : MdHash} {s : State}
    (hp : PreWS R T vs (S + (wbytes (cfgT R T.tries vs).dataValsG + 8)) w s) :
    SlotPreW R T.tries (wnarrow (cfgT R T.tries vs) (cfgT R T.tries vs).dataValsG s) := by
  obtain ⟨hS, -, ko, -, -, kc, -, -, -, -⟩ := hp.stk
  have hB := wbytesG_eq R T.tries vs
  have hL := dataValsG_length R T.tries vs
  have hs : wbytes (cfgT R T.tries vs).dataValsG + 8 ≤ (s.gpr .rsp).toNat := by omega
  obtain ⟨-, m₀, mk⟩ := wstate_mem (cfgT R T.tries vs) (cfgT R T.tries vs).dataValsG hs
  have e8 := wentry_add8 (cfgT R T.tries vs) (cfgT R T.tries vs).dataValsG s
  have ek : ∀ d, (wentry (cfgT R T.tries vs) (cfgT R T.tries vs).dataValsG s).gpr .rsp + BitVec.ofNat 64 (8 + d) =
      wbase (cfgT R T.tries vs).dataValsG s + BitVec.ofNat 64 d := fun d => by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, e8]
  have rd : ∀ k (h : k < (cfgT R T.tries vs).dataValsG.length),
      (wentry (cfgT R T.tries vs) (cfgT R T.tries vs).dataValsG s).mem.readW
        ((wentry (cfgT R T.tries vs) (cfgT R T.tries vs).dataValsG s).gpr .rsp + BitVec.ofNat 64 (8 + 8 * (k + 1)))
          64 = (cfgT R T.tries vs).dataValsG[k] := fun k h => by
    rw [ek]; exact (wentry_read _ _ hs (by omega)).trans (mk k h)
  have elen : T.ecdsa.curve.len = R.E.C.len := by rw [hC.ecdsa, R.curve]
  have hsl := slotsAt_wnarrow R T.tries vs s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_⟩
  · show ((wentry (cfgT R T.tries vs) (cfgT R T.tries vs).dataValsG s).gpr .rsp).toNat + 8 + (24 + 8 * R.E.n) ≤ _
    rw [wentry_rsp, VG.X86_64.toNat_sub_ofNat hs]
    omega
  · rw [hsl, wnarrow_gpr _ _ _ (by decide) (by decide), ← elen]
    exact ko.sub_left (frame_sub _ s)
  · rw [hsl, wnarrow_gpr _ _ _ (by decide) (by decide)]
    exact kc.sub_left (frame_sub _ s)
  · show (wentry (cfgT R T.tries vs) (cfgT R T.tries vs).dataValsG s).mem.readW
      ((wentry (cfgT R T.tries vs) (cfgT R T.tries vs).dataValsG s).gpr .rsp + BitVec.ofNat 64 8) 64 =
        (wnarrow (cfgT R T.tries vs) (cfgT R T.tries vs).dataValsG s).syms R.coreN
    have h0 := wentry_read (cfgT R T.tries vs) (cfgT R T.tries vs).dataValsG hs (d := 0) (by omega)
    rw [BitVec.add_zero] at h0
    rw [e8, h0, m₀, wnarrow_syms]; rfl
  · exact rd 0 (by omega)
  · exact rd 1 (by omega)
  · have h := rd (j + 2) (by omega)
    rw [show 8 + 8 * (j + 2 + 1) = 32 + 8 * j by omega] at h
    refine h.trans ?_
    simp only [Cfg.dataValsG, List.getElem_cons_succ, List.getElem_map, List.getElem_range]; rfl

/-- The wrapper of `vg_ecdsa_rfc6979_sign`: from the run of `driverG` at its
entry, with the slots readable (`driverG_ok`). -/
theorem wrap_correctG (hC : CurveT R T) (hA : R.big = false)
    (hd : (cfgT R T.tries vs).driverG.x86_64Depth ≤ stackT R.xs)
    (hb : wbytes (cfgT R T.tries vs).dataValsG < 4096) :
    WrapCor R T vs (cfgT R T.tries vs) (cfgT R T.tries vs).dataValsG Cfg.driverNameG (cfgT R T.tries vs).driverG := by
  intro w hv hw s hp
  obtain ⟨hS, -⟩ := hp.stk
  have hs : wbytes (cfgT R T.tries vs).dataValsG + 8 ≤ (s.gpr .rsp).toNat := by omega
  obtain ⟨u, k, ek, hg, hpost⟩ := driverG_ok hC hA ⟨w, hv, hw, preW_entry _ _ hp⟩ (slotPreW_entry hC hp)
  rw [start_wslotG] at ek
  have ek' := exec_regions ek
  have hfr := Exec.stackFrame (SpSafe.of_all (driverG_sp R T.tries vs)) ek' (by have := (s.gpr .rsp).isLt; omega)
  exact ⟨_, k, wrap_run _ _ hs hb ek' hg, hg, hpost,
    Frame.below_mono hfr hd (by have := (s.gpr .rsp).isLt; omega)⟩

/-- The wrapper of `vg_ecdsa_rfc6979_sign`: the runs of `driverG` at its
entries leak the same (`driverG_ct`), around which the wrapper leaks only
addresses below `rsp`. -/
theorem wrap_ctG (hC : CurveT R T) (hA : R.big = false) (hb : wbytes (cfgT R T.tries vs).dataValsG < 4096) :
    WrapCT R T vs (cfgT R T.tries vs) (cfgT R T.tries vs).dataValsG Cfg.driverNameG (cfgT R T.tries vs).driverG := by
  intro w hv hw s₁ s₂ p₁ p₂ hpub hfn t₁ t₂ s₁' s₂' e₁ e₂
  have hpk := pub_entry (cfgT R T.tries vs) (cfgT R T.tries vs).dataValsG hv hw p₁ p₂ hpub
  obtain ⟨g₁, -⟩ := hpub
  simp only [entryOf, reduceCtorEq, ↓reduceIte] at g₁
  obtain ⟨hS₁, -⟩ := p₁.stk
  obtain ⟨hS₂, -⟩ := p₂.stk
  have hs₁ : wbytes (cfgT R T.tries vs).dataValsG + 8 ≤ (s₁.gpr .rsp).toNat := by omega
  have hs₂ : wbytes (cfgT R T.tries vs).dataValsG + 8 ≤ (s₂.gpr .rsp).toNat := by omega
  have hk₁ : (tabK R T vs).pre (wnarrow (cfgT R T.tries vs) (cfgT R T.tries vs).dataValsG s₁) :=
    ⟨w, hv, hw, preW_entry _ _ p₁⟩
  have hk₂ : (tabK R T vs).pre (wnarrow (cfgT R T.tries vs) (cfgT R T.tries vs).dataValsG s₂) :=
    ⟨w, hv, hw, preW_entry _ _ p₂⟩
  have S₁ := slotPreW_entry hC p₁
  have S₂ := slotPreW_entry hC p₂
  obtain ⟨u₁, k₁, ek₁, hg₁, -⟩ := driverG_ok hC hA hk₁ S₁
  obtain ⟨u₂, k₂, ek₂, hg₂, -⟩ := driverG_ok hC hA hk₂ S₂
  obtain ⟨rfl, -⟩ := driverG_ct hC hA _ _ _ _ _ _ ⟨_, _, ⟨hk₁, hk₂, hpk, S₁, S₂, by
    rw [wnarrow_syms, wnarrow_syms]; exact hfn⟩, rfl, rfl⟩ ek₁ ek₂
  rw [start_wslotG] at ek₁ ek₂
  exact wrap_det _ _ hs₁ hs₂ hb g₁ (exec_regions ek₁) (exec_regions ek₂) hg₁ hg₂ e₁ e₂

/-- The wrapper of `vg_ecdsa_rfc6979_sign` meets the wrapper's contract. -/
theorem wrap_verifiedG (hC : CurveT R T) (hA : R.big = false) (hsw : T.scratchWords = 1024) (hO : OK vs)
    (hd : (cfgT R T.tries vs).driverG.x86_64Depth ≤ stackT R.xs) (hb : wbytes (cfgT R T.tries vs).dataValsG < 4096)
    (hsat : ∃ s, (specKW T R.E.combConsts vs (cfgT R T.tries vs).coreN
      (stackT R.xs + (wbytes (cfgT R T.tries vs).dataValsG + 8))).pre s) :
    Verified X86_64.target (cfgT R T.tries vs).wrapperG
      (specKW T R.E.combConsts vs (cfgT R T.tries vs).coreN
        (stackT R.xs + (wbytes (cfgT R T.tries vs).dataValsG + 8))) :=
  wrapX_verified hsw hO hb (wrap_correctG hC hA hd hb) (wrap_ctG hC hA hb) (driverG_mx R T.tries vs) hsat

end

/-! ## The cleanup, under a calling convention with a function of public address -/

namespace Scrub

open VG.X86_64.Scrub VG.Impl.Scrub.X86_64

/-- `Abi.withFns` changes only what is public. -/
theorem scrubAbi_withFns {A : Abi isa} (hA : ScrubAbi A) (x : String) (xs : List String) :
    ScrubAbi (A.withFns (x :: xs)) :=
  ⟨hA.ptrBits, hA.reserved, hA.wr, hA.wf, fun _ _ h => hA.pub _ _ h.1, hA.mem, hA.ret, hA.rdSub, hA.argsLen,
    hA.args, hA.argRo, hA.argArea, hA.wfAbi⟩

/-- The calling convention of a registration with tables of constants and of
functions and functions of public address. -/
theorem scrubAbi_all (cs : List (String × List (BitVec 64))) (x : String) (sig : Sig)
    (ts : List (String × List FnTable)) : ScrubAbi (((abi.withConsts cs).withFns [x]).withTables sig ts) :=
  (scrubAbi_withFns (ScrubAbi.consts cs) x []).tables sig ts

/-- Two runs whose public data agree agree on the addresses of the tables'
functions and of `x`. -/
theorem all_pub_syms {cs : List (String × List (BitVec 64))} {x : String} {sig : Sig}
    {ts : List (String × List FnTable)} {s₁ s₂ : State}
    (h : (((abi.withConsts cs).withFns [x]).withTables sig ts).pub s₁ s₂) :
    ∀ f ∈ tableFns ts ++ [x], s₁.syms f = s₂.syms f := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact tables_pub_syms h f hf
  · rw [List.mem_singleton.mp hf]
    cases ts with
    | nil => exact h.2 x (List.mem_singleton_self _)
    | cons t ts => exact h.1.2 x (List.mem_singleton_self _)

section
variable {sig : Sig} {cs : List (String × List (BitVec 64))} {x : String} {ts : List (String × List FnTable)}
  {pre : Curry (sig.words (((abi.withConsts cs).withFns [x]).withTables sig ts).ptrBits) (Mem → Prop)}
  {post : sig.Post (((abi.withConsts cs).withFns [x]).withTables sig ts).ptrBits} {wa : Bool} {stack : Nat}
  {leak : Option (Curry (sig.words (((abi.withConsts cs).withFns [x]).withTables sig ts).ptrBits) (Mem → List Nat))}

/-- `verifiedScrubbedAllUp`, for a contract with the function `x` of public address. -/
theorem verifiedScrubbedUpX {c : Prog isa} {rb : Nat}
    (h : Verified target c (sig.contract (((abi.withConsts cs).withFns [x]).withTables sig ts) pre post wa stack leak))
    (hpost : PostOut (sig.contract (((abi.withConsts cs).withFns [x]).withTables sig ts) pre post wa stack leak) rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true)
    (hd : c.x86_64Depth ≤ stack)
    (hl1 : c.allInstrs (fun i => decide (i.vecLevel ≤ 1)) = true)
    (hup : UpperLock.up c true = true) (hic : ∀ f ∈ UpperLock.inames c, f ∈ tableFns ts ++ [x])
    (hb : sig.retBits (((abi.withConsts cs).withFns [x]).withTables sig ts).ptrBits = rb := by rfl) (hl : litSide stack rb = true := by decide) :
    VerifiedScrubbed target (scrubAll .sse rb stack c)
      (sig.contract (((abi.withConsts cs).withFns [x]).withTables sig ts) pre post wa stack leak) rb := by
  subst hb
  simp only [litSide, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
  obtain ⟨⟨⟨hst, hcs⟩, hcv⟩, hrb⟩ := hl
  have hcv' : ∀ b ∈ chunksA stack, 0 < b ∧ b < 4096 ∧ b % 8 = 0 :=
    fun b hb => of_decide_eq_true (List.all_eq_true.mp hcv b hb)
  have hl1' : ∀ i ∈ instrs c, i.vecLevel ≤ 1 := fun i hi => by
    simpa using List.all_eq_true.mp ((Code.allInstrs_eq _ c).symm.trans hl1) i hi
  have ht : TailOk (sig.retBits (((abi.withConsts cs).withFns [x]).withTables sig ts).ptrBits) xregs (psOf (wipeKs (chunksA stack))) (gsAll (wipeKs (chunksA stack)))
      (wipeKs (chunksA stack)) :=
    { x0 := fun _ => mem_xregs _
      r11 := fun hk => by simp [psOf, hk]
      psOk := fun q hq => by unfold psOf at hq; split at hq <;> simp_all [scratchRegs]
      gsOk := fun q hq => by
        unfold gsAll at hq; split at hq
        · exact hq
        · exact List.mem_of_mem_erase hq
      gne := by unfold gsAll; split <;> simp [scratchRegs] }
  have hgk : ∀ q ∈ scratchRegs, q ∉ gsAll (wipeKs (chunksA stack)) → q ∉ psOf (wipeKs (chunksA stack)) →
      ∀ i ∈ instrs c, Taint.clobbers i q = false := fun q hq hg hp =>
    ((gsAll_cover _ q hq).elim (fun h => absurd h hg) (fun h => absurd h hp))
  have hres : ResOk c (sig.contract (((abi.withConsts cs).withFns [x]).withTables sig ts) pre post wa stack leak)
      stack (wipeKs (chunksA stack)) (chunksA stack) := by
    rw [wipeKs_eq]; exact RScrub.resOk_allC _ _ (fun b hb => (hcv' b hb).2.2) hcs
  have key := Verified.scrubU (lm := Impl.Scrub.X86_64.loopMin) (scrubAbi_all cs x sig ts) h (SpSafe.of_all hsp) hd
    hcs hst hcv' (fun _ => hl1')
    (upperOk_lock h.2.1 (fun s₁ s₂ h f hf => all_pub_syms h f (hic f hf)) hup)
    hrb hpost hres ht (.inl mem_xregs) (fun e => absurd e (by decide)) (fun _ _ e => absurd e (by decide)) hgk
    (fun s₁ s₂ h f hf => all_pub_syms (contract_pub h) f (hic f hf))
  exact VerifiedScrubbed.kSeq key.1 key.2 (fun ty _ h => by cases ty <;> cases h) hpost

/-- `verifiedScrubbedAllF`, for a contract with the function `x` of public address. -/
theorem verifiedScrubbedFX {c : Prog isa} (v : VecLevel) {rb : Nat}
    (h : Verified target c (sig.contract (((abi.withConsts cs).withFns [x]).withTables sig ts) pre post wa stack leak))
    (hpost : PostOut (sig.contract (((abi.withConsts cs).withFns [x]).withTables sig ts) pre post wa stack leak) rb)
    (hsp : c.all (fun i => !isa.writesSp i) = true)
    (hd : c.x86_64Depth ≤ stack)
    (hlv : c.allInstrs (fun i => decide (i.vecLevelR ≤ v.level)) = true)
    (hmx : MxSame c) (hic : ∀ f ∈ UpperLock.inames c, f ∈ tableFns ts ++ [x])
    (hb : sig.retBits (((abi.withConsts cs).withFns [x]).withTables sig ts).ptrBits = rb := by rfl) (hl : litSide stack rb = true := by decide) :
    VerifiedScrubbed target (scrubAll v rb stack c)
      (sig.contract (((abi.withConsts cs).withFns [x]).withTables sig ts) pre post wa stack leak) rb := by
  subst hb
  have hl' := hl
  simp only [litSide, Bool.and_eq_true, beq_iff_eq] at hl'
  simp only [litSide, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
  obtain ⟨⟨⟨hst, hcs⟩, hcv⟩, hrb⟩ := hl
  have hcv' : ∀ b ∈ chunksA stack, 0 < b ∧ b < 4096 ∧ b % 8 = 0 :=
    fun b hb => of_decide_eq_true (List.all_eq_true.mp hcv b hb)
  have hlv' : ∀ i ∈ instrs c, i.vecLevelR ≤ v.level := fun i hi => by
    simpa using List.all_eq_true.mp ((Code.allInstrs_eq _ c).symm.trans hlv) i hi
  have ht : TailOk (sig.retBits (((abi.withConsts cs).withFns [x]).withTables sig ts).ptrBits) xregs (psOf (wipeKs (chunksA stack))) (gsAll (wipeKs (chunksA stack)))
      (wipeKs (chunksA stack)) :=
    { x0 := fun _ => mem_xregs _
      r11 := fun hk => by simp [psOf, hk]
      psOk := fun q hq => by unfold psOf at hq; split at hq <;> simp_all [scratchRegs]
      gsOk := fun q hq => by
        unfold gsAll at hq; split at hq
        · exact hq
        · exact List.mem_of_mem_erase hq
      gne := by unfold gsAll; split <;> simp [scratchRegs] }
  have hgk : ∀ q ∈ scratchRegs, q ∉ gsAll (wipeKs (chunksA stack)) → q ∉ psOf (wipeKs (chunksA stack)) →
      ∀ i ∈ instrs c, Taint.clobbers i q = false := fun q hq hg hp =>
    ((gsAll_cover _ q hq).elim (fun h => absurd h hg) (fun h => absurd h hp))
  have hres : ResOk c (sig.contract (((abi.withConsts cs).withFns [x]).withTables sig ts) pre post wa stack leak)
      stack (wipeKs (chunksA stack)) (chunksA stack) := by
    rw [wipeKs_eq]
    exact RScrub.resOk_allC _ _ (fun b hb => (of_decide_eq_true (List.all_eq_true.mp hl'.1.2 b hb)).2.2) hl'.1.1.2
  have key := Verified.scrubM (f := .avx) (lm := Impl.Scrub.X86_64.loopMin) (scrubAbi_all cs x sig ts) h (SpSafe.of_all hsp) hd
    hcs hst hcv' hlv' (fun _ => hmx) hrb hpost hres ht (.inl mem_xregs) (fun _ => mem_xregs)
    (fun _ _ e => absurd e (by decide)) hgk
  exact VerifiedScrubbed.kSeq key.1 (key.2 fun s₁ s₂ h f hf => all_pub_syms (contract_pub h) f (hic f hf))
    (fun ty _ h => by cases ty <;> cases h) hpost

end

end Scrub

/-! ## `TFill`, with indirect calls both sides make alike

`TFill` (`TableFill.lean`) relates code with stubs of its tables' functions
to the code with their implementations. The wrapper's driver also calls
`core` indirectly, through its slot, on both sides alike: `TFillX` adds that
case (`icall`), with the function's name among `N`. -/

namespace Scrub

open VG.X86_64.Scrub

inductive TFillX (m : Nat) (N : List String) : Prog isa → Prog isa → Prop
  | block (is : List Instr) : TFillX m N (.block is) (.block is)
  | same (a : Prog isa) : UpperLock.inames a = [] → TFillX m N a a
  | tab (i : Instr) (ts : List (String × Prog isa)) : (∀ q ∈ ts, upCallee q.2 m = true ∧ q.1 ∈ N) →
      TFillX m N (Code.icalls i [("t", tableStub m)]) (Code.icalls i ts)
  | icall (i : Instr) (n : String) (b : Prog isa) : n ∈ N → UpperLock.inames b = [] →
      TFillX m N (.icall i n b (.block [])) (.icall i n b (.block []))
  | seq {a b a' b' : Prog isa} : TFillX m N a a' → TFillX m N b b' → TFillX m N (.seq a b) (.seq a' b')
  | ite {t e t' e' : Prog isa} (c : Cond) : TFillX m N t t' → TFillX m N e e' →
      TFillX m N (.ite c t e) (.ite c t' e')
  | loop {b b' : Prog isa} (c : Cond) : TFillX m N b b' → TFillX m N (.loop b c) (.loop b' c)
  | call {b b' : Prog isa} (f g : String) : TFillX m N b b' → TFillX m N (.call f b) (.call g b')
  | frame {b b' : Prog isa} (i j : Instr) : TFillX m N b b' → TFillX m N (.frame i b j) (.frame i b' j)

namespace TFillX

variable {m : Nat} {N : List String}

theorem depth_le {a b : Prog isa} (h : TFillX m N a b) : b.x86_64Depth ≤ a.x86_64Depth := by
  induction h with
  | block | same | icall => exact Nat.le_refl _
  | tab i ts hts =>
    have := TFill.icalls_depth (m := m) i ts fun q hq => (hts q hq).1
    simp only [Code.icalls, Code.x86_64Depth, tableStub, X86_64.Instr.frameBytes]; omega
  | seq _ _ iha ihb | ite _ _ _ iha ihb => simp only [Code.x86_64Depth, Nat.max_le]; omega
  | loop _ _ ih => simp only [Code.x86_64Depth]; exact ih
  | call _ _ _ ih | frame _ _ _ ih => simp only [Code.x86_64Depth]; omega

theorem all {a b : Prog isa} (h : TFillX m N a b) {p : Instr → Bool}
    (hp : ∀ c : Prog isa, upCallee c m = true → c.allInstrs p = true) (ha : a.allInstrs p = true) :
    b.allInstrs p = true := by
  induction h with
  | block | same | icall => exact ha
  | tab i ts hts =>
    simp only [Code.icalls, Code.allInstrs, Bool.and_eq_true] at ha
    exact TFill.icalls_all i ha.1.1 hp ts fun q hq => (hts q hq).1
  | seq _ _ iha ihb | ite _ _ _ iha ihb =>
    simp only [Code.allInstrs, Bool.and_eq_true] at ha ⊢; exact ⟨iha ha.1, ihb ha.2⟩
  | loop _ _ ih | call _ _ _ ih => simp only [Code.allInstrs] at ha ⊢; exact ih ha
  | frame _ _ _ ih =>
    simp only [Code.allInstrs, Bool.and_eq_true] at ha ⊢; exact ⟨⟨ha.1.1, ih ha.1.2⟩, ha.2⟩

theorem up {a b : Prog isa} (h : TFillX m N a b) : ∀ s, UpperLock.up a s = true → UpperLock.up b s = true := by
  induction h with
  | block | same | icall => exact fun _ h => h
  | tab i ts hts =>
    intro s hs
    simp only [Code.icalls, UpperLock.up, List.foldl, Bool.and_eq_true] at hs
    rw [hs.2]
    exact TFill.icalls_up i ts fun q hq => (hts q hq).1
  | @seq x y x' y' _ _ ihx ihy =>
    intro s hs
    simp only [UpperLock.up] at hs ⊢
    cases hx : UpperLock.up x s
    · rw [hx] at hs
      exact UpperLock.up_mono y' (a := false) (a' := UpperLock.up x' s) (fun h => absurd h (by decide))
        (ihy false hs)
    · rw [hx] at hs
      rw [ihx s hx]; exact ihy true hs
  | ite _ _ _ iht ihe =>
    intro s hs
    simp only [UpperLock.up, Bool.and_eq_true] at hs ⊢; exact ⟨iht s hs.1, ihe s hs.2⟩
  | loop _ _ ih | call _ _ _ ih | frame _ _ _ ih => intro s hs; simp only [UpperLock.up] at hs ⊢; exact ih s hs

theorem inames {a b : Prog isa} (h : TFillX m N a b) : ∀ f ∈ UpperLock.inames b, f ∈ N := by
  induction h with
  | block => simp [UpperLock.inames]
  | same _ he => simp [he]
  | tab i ts hts => exact TFill.icalls_inames i ts hts
  | icall i n b hn hb =>
    intro f hf
    simp [UpperLock.inames, hb] at hf
    subst hf; exact hn
  | seq _ _ iha ihb | ite _ _ _ iha ihb =>
    intro f hf; simp only [UpperLock.inames, List.mem_append] at hf
    exact hf.elim (iha f) (ihb f)
  | loop _ _ ih | call _ _ _ ih | frame _ _ _ ih => intro f hf; simp only [UpperLock.inames] at hf; exact ih f hf

theorem of_tfill {a b : Prog isa} (h : TFill m N a b) : TFillX m N a b := by
  induction h with
  | block is => exact .block is
  | same a he => exact .same a he
  | tab i ts hts => exact .tab i ts hts
  | seq _ _ iha ihb => exact .seq iha ihb
  | ite c _ _ iht ihe => exact .ite c iht ihe
  | loop c _ ih => exact .loop c ih
  | call f g _ ih => exact .call f g ih
  | frame i j _ ih => exact .frame i j ih

/-- `TFillX` into code that both sides choose by the same condition. -/
theorem ifp {p : Prop} [Decidable p] {a a' x y : Prog isa} (h : TFillX m N a x) (h' : TFillX m N a' y) :
    TFillX m N (if p then a else a') (if p then x else y) := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left hp]; exact h
  · rw [ite_eq_right hp, ite_eq_right hp]; exact h'

end TFillX

end Scrub

/-! ## States that meet the wrapper's contract

As `sat_two` (`TableSat.lean`), for `specKW`, with no table of constants,
one or two: at any stack up to 64 KiB, with `fn`'s address public. -/

section
open VG.Proof.Pbkdf2.Md.X86_64 (MdHash)
open VG.Proof.HmacTable.X86_64 (tables names tableOf held_tableOf hashAt_tableOf mem_names)
open VG.Proof.HmacTable.X86_64 (put6 put6_held put6_below symT symT_distinct)
open VG.Proof.Ecdsa.Rfc6979.X86_64

theorem sat_oneW {T : Spec.Ecdsa.Rfc6979.TableInstance} {vs : List MdHash} (hO : OK vs) {n : String}
    {W : List (BitVec 64)} (m₀ : Mem) (hna : n ∉ names vs) (hW : 8 * W.length ≤ 0x100000)
    (hheld : ∀ i < W.length, m₀.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = W.getD i 0)
    (hQ : T.ecdsa.curve.len ≤ 66) (hsw : T.scratchWords = 1024) (fn : String) (k : Nat) (hk : k < 65536) :
    ∃ s, (specKW T [(n, W)] vs fn (k + 1)).pre s := by
  obtain ⟨w, hv⟩ := List.exists_mem_of_ne_nil vs hO.2.2.1
  have hw := hO.2.2.2 w hv
  refine ⟨satT vs w m₀ T.ecdsa.curve.len [⟨0x100000, 8 * W.length⟩], ?_⟩
  sig_pre [Spec.Ecdsa.Rfc6979.TableInstance.signContract, Spec.Ecdsa.Rfc6979.TableInstance.signSig,
    Spec.HmacTable.param, Spec.HmacTable.wordCount, Spec.HmacTable.fns, Abi.withTables, Abi.withFns, Sig.wordIndex,
    X86_64.abi, X86_64.argRegs, Abi.withConsts, stackBelow, String.reduceEq, Option.map_some,
    List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq, exists_eq_left', hsw, tableRegion_eq,
    List.append_nil, names_eq]
  have hD : w.H.D ≤ 64 := by have := w.ok.hDN; have := w.ok.N_le; omega_arith
  have hDn : (BitVec.ofNat 64 w.H.D).toNat = w.H.D := by rw [BitVec.toNat_ofNat]; omega_using [hD]
  have hsym : symT vs n = 0x100000 := by simp only [symT, hna, ite_false]
  have hG : Spec.HmacTable.hashAt 64 (satT vs w m₀ T.ecdsa.curve.len [⟨0x100000, 8 * W.length⟩]).mem 0x300000 =
      some w.mgf.G := hashAt_tableOf (held_tableOf (satT_held vs w m₀ _ _)).2.1
  simp only [hsw, hDn, satT] at hG ⊢
  sig_and_intros
  all_goals try (intro c hc; simp only [List.mem_singleton] at hc; subst hc)
  all_goals try (intro t ht; rw [constRegions_symT vs n W hna, List.mem_singleton] at ht; subst ht)
  all_goals try (exact Region.disjoint_of_sep (by
    simp only [Region.sep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; bv_omega))
  all_goals try (show k + 1 ≤ _; bv_omega)
  all_goals first
    | rfl
    | exact ⟨tableOf w, List.mem_map_of_mem hv, satT_held vs w m₀ _ _⟩
    | (rw [List.append_eq, List.append_nil]; exact symT_distinct hO.2.1)
    | exact (constRegions_symT vs n W hna).symm
    | exact Region.disjoint_of_sep (by
        simp only [Region.sep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; bv_omega)
    | bv_omega
    | (intro H hH
       obtain rfl := Option.some.inj (hH.symm.trans hG)
       exact ⟨w.mgf.len.symm, by rw [hw.hmac]; rfl⟩)
    | (intro i hi
       show (put6 m₀ _ _ _ _ _ _ _).readW (symT vs n + BitVec.ofNat 64 (8 * i)) 64 = W.getD i 0
       rw [hsym, put6_below (by bv_omega)]
       exact hheld i hi)
    | (show (1048576 : BitVec 64).toNat % 64 = 0; decide)
    | (refine ⟨show (1048576 : BitVec 64).toNat + 8 * W.length ≤ 2 ^ 64 by bv_omega, ?_, ?_, ?_, ?_⟩ <;>
       exact Region.disjoint_of_sep (by
         simp only [Region.sep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; bv_omega))
    | decide

theorem sat_twoW {T : Spec.Ecdsa.Rfc6979.TableInstance} {vs : List MdHash} (hO : OK vs) {n n₂ : String}
    {W W₂ : List (BitVec 64)} (m₀ : Mem) (hna : n ∉ names vs) (hna₂ : n₂ ∉ names vs) (hn : n ≠ n₂)
    (hW : 8 * W.length ≤ 0x100000) (hW₂ : 8 * W₂.length ≤ 0x100000)
    (hheld : ∀ i < W.length, m₀.readW (0x100000 + BitVec.ofNat 64 (8 * i)) 64 = W.getD i 0)
    (hheld₂ : ∀ i < W₂.length, m₀.readW (0x200000 + BitVec.ofNat 64 (8 * i)) 64 = W₂.getD i 0)
    (hQ : T.ecdsa.curve.len ≤ 66) (hsw : T.scratchWords = 1024) (fn : String) (k : Nat) (hk : k < 65536) :
    ∃ s, (specKW T [(n, W), (n₂, W₂)] vs fn (k + 1)).pre s := by
  obtain ⟨w, hv⟩ := List.exists_mem_of_ne_nil vs hO.2.2.1
  have hw := hO.2.2.2 w hv
  refine ⟨satT2 vs w m₀ T.ecdsa.curve.len [⟨0x100000, 8 * W.length⟩, ⟨0x200000, 8 * W₂.length⟩] n₂, ?_⟩
  sig_pre [Spec.Ecdsa.Rfc6979.TableInstance.signContract, Spec.Ecdsa.Rfc6979.TableInstance.signSig,
    Spec.HmacTable.param, Spec.HmacTable.wordCount, Spec.HmacTable.fns, Abi.withTables, Abi.withFns, Sig.wordIndex,
    X86_64.abi, X86_64.argRegs, Abi.withConsts, stackBelow, String.reduceEq, Option.map_some,
    List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq, exists_eq_left', hsw, tableRegion_eq,
    List.append_nil, names_eq]
  have hD : w.H.D ≤ 64 := by have := w.ok.hDN; have := w.ok.N_le; omega_arith
  have hDn : (BitVec.ofNat 64 w.H.D).toNat = w.H.D := by rw [BitVec.toNat_ofNat]; omega_using [hD]
  have hsym : symT2 vs n₂ n = 0x100000 := by simp only [symT2, symT, hna, hn, ite_false]
  have hsym₂ : symT2 vs n₂ n₂ = 0x200000 := by simp only [symT2, ite_true]
  have hG : Spec.HmacTable.hashAt 64 (satT2 vs w m₀ T.ecdsa.curve.len
      [⟨0x100000, 8 * W.length⟩, ⟨0x200000, 8 * W₂.length⟩] n₂).mem 0x300000 =
      some w.mgf.G := hashAt_tableOf (held_tableOf (satT2_held vs w m₀ _ _ _)).2.1
  simp only [hsw, hDn, satT2] at hG ⊢
  sig_and_intros
  all_goals try (intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl)
  all_goals try (intro t ht
                 rw [constRegions_symT2 vs n n₂ W W₂ hna hn] at ht
                 simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
                 rcases ht with rfl | rfl)
  all_goals try (exact Region.disjoint_of_sep (by
    simp only [Region.sep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; bv_omega))
  all_goals try (show k + 1 ≤ _; bv_omega)
  all_goals first
    | (intro i hi
       dsimp only at hi ⊢
       rw [hsym, put6_below (by bv_omega)]
       exact hheld i hi)
    | (intro i hi
       dsimp only at hi ⊢
       rw [hsym₂, put6_below (by bv_omega)]
       exact hheld₂ i hi)
    | (show (1048576 : BitVec 64).toNat % 64 = 0; decide)
    | (show (2097152 : BitVec 64).toNat % 64 = 0; decide)
    | (refine ⟨show (1048576 : BitVec 64).toNat + 8 * W.length ≤ 2 ^ 64 by bv_omega, ?_, ?_, ?_, ?_⟩ <;>
       exact Region.disjoint_of_sep (by
         simp only [Region.sep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; bv_omega))
    | (refine ⟨show (2097152 : BitVec 64).toNat + 8 * W₂.length ≤ 2 ^ 64 by bv_omega, ?_, ?_, ?_, ?_⟩ <;>
       exact Region.disjoint_of_sep (by
         simp only [Region.sep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; bv_omega))
    | exact (constRegions_symT2 vs n n₂ W W₂ hna hn).symm
    | exact ⟨tableOf w, List.mem_map_of_mem hv, satT2_held vs w m₀ _ _ _⟩
    | (rw [List.append_eq, List.append_nil]; exact symT2_distinct hO.2.1 hna₂)
    | rfl
    | exact Region.disjoint_of_sep (by
        simp only [Region.sep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; bv_omega)
    | (intro H hH
       obtain rfl := Option.some.inj (hH.symm.trans hG)
       exact ⟨w.mgf.len.symm, by rw [hw.hmac]; rfl⟩)
    | bv_omega
    | decide

theorem sat_nilW {T : Spec.Ecdsa.Rfc6979.TableInstance} {vs : List MdHash} (hO : OK vs)
    (hQ : T.ecdsa.curve.len ≤ 66) (hsw : T.scratchWords = 1024) (fn : String) (k : Nat) (hk : k < 65536) :
    ∃ s, (specKW T [] vs fn (k + 1)).pre s := by
  obtain ⟨w, hv⟩ := List.exists_mem_of_ne_nil vs hO.2.2.1
  have hw := hO.2.2.2 w hv
  refine ⟨satT vs w (fun _ => 0) T.ecdsa.curve.len [], ?_⟩
  sig_pre [Spec.Ecdsa.Rfc6979.TableInstance.signContract, Spec.Ecdsa.Rfc6979.TableInstance.signSig,
    Spec.HmacTable.param, Spec.HmacTable.wordCount, Spec.HmacTable.fns, Abi.withTables, Abi.withFns, Sig.wordIndex,
    X86_64.abi, X86_64.argRegs, Abi.withConsts, stackBelow, String.reduceEq, Option.map_some,
    List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq, exists_eq_left', hsw, tableRegion_eq,
    List.append_nil, names_eq]
  have hD : w.H.D ≤ 64 := by have := w.ok.hDN; have := w.ok.N_le; omega_arith
  have hDn : (BitVec.ofNat 64 w.H.D).toNat = w.H.D := by rw [BitVec.toNat_ofNat]; omega_using [hD]
  have hG : Spec.HmacTable.hashAt 64 (satT vs w (fun _ => 0) T.ecdsa.curve.len []).mem 0x300000 =
      some w.mgf.G := hashAt_tableOf (held_tableOf (satT_held vs w _ _ _)).2.1
  simp only [hsw, hDn, satT] at hG ⊢
  sig_and_intros
  all_goals try (exact Region.disjoint_of_sep (by
    simp only [Region.sep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; bv_omega))
  all_goals try (show k + 1 ≤ _; bv_omega)
  all_goals first
    | rfl
    | exact ⟨tableOf w, List.mem_map_of_mem hv, satT_held vs w _ _ _⟩
    | (rw [List.append_eq, List.append_nil]; exact symT_distinct hO.2.1)
    | exact Region.disjoint_of_sep (by
        simp only [Region.sep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; bv_omega)
    | bv_omega
    | (intro H hH
       obtain rfl := Option.some.inj (hH.symm.trans hG)
       exact ⟨w.mgf.len.symm, by rw [hw.hmac]; rfl⟩)
    | decide

end

/-! ## `vg_ecdsa_<curve>_sign` as emitted, its cleanup included -/

namespace Scrub

open VG.X86_64.Scrub VG.Impl.Scrub.X86_64
open VG.Proof.Pbkdf2.Md.X86_64 (MdHash)
open VG.Proof.HmacTable.X86_64 (HmacUp names fnsOf mem_names tables)
open VG.Proof.Ecdsa.Rfc6979.X86_64
open VG.Impl.Ecdsa.Rfc6979.X86_64.Shared (wbytes)

/-- `signOut`, with `fn`'s address public. -/
theorem signOutW (T : Spec.Ecdsa.Rfc6979.TableInstance) (cs : List (String × List (BitVec 64))) (fn : String)
    (ts : List FnTable) (stack : Nat) :
    PostOut (T.signContract (((X86_64.abi.withConsts cs).withFns [fn]).withTables T.signSig [("hmac", ts)]) stack)
      (T.signSig.retBits (((X86_64.abi.withConsts cs).withFns [fn]).withTables T.signSig [("hmac", ts)]).ptrBits) :=
  postOut_of_local (leak := some _) ((scrubAbi_withFns (ScrubAbi.consts cs) fn []).tables _ _)
    fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨out, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 5) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨d, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dg, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨dl, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨sc, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨hm, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [Spec.Ecdsa.Rfc6979.TableInstance.signSig, Sig.bufs, List.mem_cons, forall_eq_or_imp] at hb
    have e := EcKey.X86_64.Scrub.bytesAt_congr (n := 2 * T.ecdsa.curve.len) (by simp only [Elem.size]; omega)
      hb.1
    intro H F hH hF
    have h := h H F hH hF
    revert h
    split <;> exact fun h => ⟨h.1, e.trans h.2⟩


/-- A wrapper's stack: its frame's, its call's and the driver's. -/
theorem wrapper_depthX (c : Cfg) (dv : List (BitVec 64)) (name : String) (drv : Prog isa) :
    (c.wrapperX dv name drv).x86_64Depth = drv.x86_64Depth + 8 + wbytes dv := by
  show max 0 (drv.x86_64Depth + 8) + wbytes dv = _
  rw [Nat.zero_max]

/-- The wrapper's stack: its frame's, its call's and the driver's. -/
theorem wrapper_depth (c : Cfg) (ht : c.tries < 2 ^ 32) :
    c.wrapper.x86_64Depth = (signCode c).x86_64Depth + 8 + c.wrapBytes := by
  rw [Cfg.wrapper, wrapper_depthX, (driver_slotted c ht).depth]; rfl

/-- The table's functions, implemented, are what `TFillX` needs of them. -/
theorem tfill_fns (R : RfcCurve) {vs : List MdHash} (hv : ∀ w ∈ vs, HmacUp w) :
    (∀ q ∈ (fnsOf vs).init, upCallee q.2 24 = true ∧ q.1 ∈ names vs ++ [R.coreN]) ∧
      (∀ q ∈ (fnsOf vs).upd, upCallee q.2 24 = true ∧ q.1 ∈ names vs ++ [R.coreN]) ∧
      (∀ q ∈ (fnsOf vs).fin, upCallee q.2 24 = true ∧ q.1 ∈ names vs ++ [R.coreN]) := by
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩ <;> obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hq
  · exact ⟨(hv w hw).1, List.mem_append_left _ (mem_names hw).1⟩
  · exact ⟨(hv w hw).2.1, List.mem_append_left _ (mem_names hw).2.1⟩
  · exact ⟨(hv w hw).2.2, List.mem_append_left _ (mem_names hw).2.2⟩

/-- The wrapper with stubs of the table's functions, and with their
implementations. -/
theorem wrap_tfill (R : RfcCurve) (tries : Nat) (vs : List MdHash) (hv : ∀ w ∈ vs, HmacUp w)
    (hcore : UpperLock.inames R.coreC = []) :
    TFillX 24 (names vs ++ [R.coreN]) (cfgS R tries).wrapper (cfgT R tries vs).wrapper := by
  obtain ⟨hI, hU, hF⟩ := tfill_fns R hv
  have hn : R.coreN ∈ names vs ++ [R.coreN] := List.mem_append_right _ (List.mem_singleton_self _)
  tfill_calls

/-- `wrap_tfill`, for the wrapper of `vg_ecdsa_rfc6979_sign`. -/
theorem wrap_tfillG (R : RfcCurve) (tries : Nat) (vs : List MdHash) (hv : ∀ w ∈ vs, HmacUp w)
    (hcore : UpperLock.inames R.coreC = []) :
    TFillX 24 (names vs ++ [R.coreN]) (cfgS R tries).wrapperG (cfgT R tries vs).wrapperG := by
  obtain ⟨hI, hU, hF⟩ := tfill_fns R hv
  have hn : R.coreN ∈ names vs ++ [R.coreN] := List.mem_append_right _ (List.mem_singleton_self _)
  tfill_calls

/-- What the cleanup at the level `sse` needs of a wrapper `w` with stubs of
the table's functions and its stack, which the kernel evaluates once for each
curve. -/
abbrev StubOk (R : RfcCurve) (w : Prog isa) (stack wb : Nat) : Prop :=
  stubUp w stack = true ∧ litSide stack 32 = true ∧ wb < 4096 ∧ UpperLock.inames R.coreC = []

/-- `StubOk` of the wrapper of `vg_ecdsa_rfc6979_sign_q<Q>`. -/
def WrapStub (R : RfcCurve) (tries : Nat) : Prop :=
  StubOk R (cfgS R tries).wrapper (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.stack (cfgS R tries)) (cfgS R tries).wrapBytes

/-- `StubOk` of the wrapper of `vg_ecdsa_rfc6979_sign`. -/
def WrapStubG (R : RfcCurve) (tries : Nat) : Prop :=
  StubOk R (cfgS R tries).wrapperG (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.stackG (cfgS R tries)) (cfgS R tries).wrapBytesG

/-- `WrapStub`, for a cleanup of the level `v`. -/
def WrapStubV (v : VecLevel) (R : RfcCurve) (tries : Nat) : Prop :=
  (Nat.ble (depthK (cfgS R tries).wrapper) (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.stack (cfgS R tries)) &&
    lvAll v.level (cfgS R tries).wrapper) = true ∧ litSide (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.stack (cfgS R tries)) 32 = true ∧
    (cfgS R tries).wrapBytes < 4096 ∧ UpperLock.inames R.coreC = []

section
variable {R : RfcCurve} {T : Spec.Ecdsa.Rfc6979.TableInstance} {vs : List MdHash}

theorem stack_eqX (R : RfcCurve) (tries : Nat) (vs : List MdHash) (dv : List (BitVec 64)) :
    stackT R.xs + (wbytes dv + 8) = (cfgT R tries vs).stack + 8 + wbytes dv := by
  show 256 + 8 * 48 + R.xs + _ = 256 + 8 * 48 + R.xs + 8 + _
  omega

/-- A state meeting the wrapper's contract, at its stack. -/
theorem satX {dv : List (BitVec 64)} (hb : wbytes dv < 4096) {fn : String}
    (hsat : ∀ k < 65536, ∃ s, (specKW T R.E.combConsts vs fn (k + 1)).pre s) :
    ∃ s, (specKW T R.E.combConsts vs fn (stackT R.xs + (wbytes dv + 8))).pre s := by
  have := R.hxs
  obtain ⟨k, hk⟩ : ∃ k, stackT R.xs + (wbytes dv + 8) = k + 1 := ⟨stackT R.xs + (wbytes dv + 7), by omega⟩
  have hle : stackT R.xs + (wbytes dv + 8) ≤ 65536 := by
    show 256 + 8 * 48 + R.xs + _ ≤ _
    omega
  rw [hk]; exact hsat k (by omega)

/-- A wrapper over a driver `b` (`a` with stubs of the table's functions), as
emitted, its cleanup included, meets its contract in constant time and returns
without secret residue: from its code's contract (`hV`), given its stack. -/
theorem wrapX_scrubbed {dv : List (BitVec 64)} {name : String} {a b : Prog isa}
    (hf : TFillX 24 (names vs ++ [R.coreN]) ((cfgS R T.tries).wrapperX dv name a)
      ((cfgT R T.tries vs).wrapperX dv name b))
    (hV : ((cfgS R T.tries).wrapperX dv name a).x86_64Depth ≤ (cfgT R T.tries vs).stack + 8 + wbytes dv →
      Verified target ((cfgT R T.tries vs).wrapperX dv name b)
        (specKW T R.E.combConsts vs R.coreN ((cfgT R T.tries vs).stack + 8 + wbytes dv)))
    (hsp : b.all (fun i => !isa.writesSp i) = true)
    (hup : stubUp ((cfgS R T.tries).wrapperX dv name a) ((cfgT R T.tries vs).stack + 8 + wbytes dv) = true)
    (hl : litSide ((cfgT R T.tries vs).stack + 8 + wbytes dv) 32 = true) :
    VerifiedScrubbed target
      (scrubAll .sse 32 ((cfgT R T.tries vs).stack + 8 + wbytes dv) ((cfgT R T.tries vs).wrapperX dv name b))
      (specKW T R.E.combConsts vs R.coreN ((cfgT R T.tries vs).stack + 8 + wbytes dv)) 32 := by
  simp only [stubUp, lvAll_one, Bool.and_eq_true, decide_eq_true_eq] at hup
  obtain ⟨⟨hd, hl1⟩, hup⟩ := hup
  rw [upF_eq] at hup
  exact verifiedScrubbedUpX (hV hd) (signOutW T R.E.combConsts R.coreN (tables vs) _)
    (wrapperX_sp _ _ _ hsp) (Nat.le_trans hf.depth_le hd) (hf.all (fun c h => (TFill.upCallee_parts h).2.1) hl1)
    (hf.up true hup) (fun f h => by
      rcases List.mem_append.mp (hf.inames f h) with h | h
      · exact List.mem_append_left _ (hmac_tables (ts := [("hmac", tables vs)]) rfl h)
      · exact List.mem_append_right _ h) rfl hl

/-- The wrapper of `vg_ecdsa_rfc6979_sign_q<Q>` meets its contract, given its depth. -/
theorem wrap_verifiedS (hC : CurveT R T) (hsw : T.scratchWords = 1024) (hO : OK vs) (ht : T.tries < 2 ^ 32)
    (hv : ∀ w ∈ vs, HmacUp w) (hcore : UpperLock.inames R.coreC = [])
    (hd : (cfgS R T.tries).wrapper.x86_64Depth ≤ Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.stack (cfgS R T.tries))
    (hb : (cfgS R T.tries).wrapBytes < 4096)
    (hsat : ∀ k < 65536, ∃ s, (specKW T R.E.combConsts vs R.coreN (k + 1)).pre s) :
    Verified X86_64.target (cfgT R T.tries vs).wrapper
      (specKW T R.E.combConsts vs R.coreN ((cfgT R T.tries vs).stack + 8 + wbytes (cfgT R T.tries vs).dataVals)) := by
  have hf0 := sign_tfill R T.tries vs hv hcore
  have e := wrapper_depth (cfgS R T.tries) ht
  have e2 : Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.stack (cfgS R T.tries) = stackT R.xs + 8 + (cfgS R T.tries).wrapBytes := rfl
  have hdT : (signCode (cfgT R T.tries vs)).x86_64Depth ≤ (signCode (cfgS R T.tries)).x86_64Depth :=
    hf0.depth_le
  have hdS : (signCode (cfgT R T.tries vs)).x86_64Depth ≤ stackT R.xs := by omega
  have h := wrap_verified hC hsw hO ht (fun n hn => hf0.inames n hn) hdS hb (satX hb hsat)
  rw [stack_eqX R T.tries vs] at h
  exact h

/-- The wrapper of `vg_ecdsa_rfc6979_sign` meets its contract, given its depth. -/
theorem wrap_verifiedSG (hC : CurveT R T) (hA : R.big = false) (hsw : T.scratchWords = 1024) (hO : OK vs)
    (hv : ∀ w ∈ vs, HmacUp w) (hcore : UpperLock.inames R.coreC = [])
    (hd : (cfgS R T.tries).wrapperG.x86_64Depth ≤ (cfgT R T.tries vs).stack + 8 + wbytes (cfgT R T.tries vs).dataValsG)
    (hb : wbytes (cfgT R T.tries vs).dataValsG < 4096)
    (hsat : ∀ k < 65536, ∃ s, (specKW T R.E.combConsts vs R.coreN (k + 1)).pre s) :
    Verified X86_64.target (cfgT R T.tries vs).wrapperG
      (specKW T R.E.combConsts vs R.coreN ((cfgT R T.tries vs).stack + 8 + wbytes (cfgT R T.tries vs).dataValsG)) := by
  have hdT : (cfgT R T.tries vs).wrapperG.x86_64Depth ≤ (cfgS R T.tries).wrapperG.x86_64Depth :=
    (wrap_tfillG R T.tries vs hv hcore).depth_le
  have e : (cfgT R T.tries vs).wrapperG.x86_64Depth =
      (cfgT R T.tries vs).driverG.x86_64Depth + 8 + wbytes (cfgT R T.tries vs).dataValsG := wrapper_depthX _ _ _ _
  have e2 : (cfgT R T.tries vs).stack = stackT R.xs := rfl
  have hdS : (cfgT R T.tries vs).driverG.x86_64Depth ≤ stackT R.xs := by omega
  have h := wrap_verifiedG hC hA hsw hO hdS hb (satX hb hsat)
  rw [stack_eqX R T.tries vs] at h
  exact h

/-- `vg_ecdsa_<curve>_sign` on the curve `R`, with the tables of `vs`, as
emitted (`Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.sign`), its cleanup included, meets its contract in constant
time and returns without secret residue. -/
theorem wrapT_scrubbed (hC : CurveT R T) (hsw : T.scratchWords = 1024) (hO : OK vs) (ht : T.tries < 2 ^ 32)
    (hsat : ∀ k < 65536, ∃ s, (specKW T R.E.combConsts vs R.coreN (k + 1)).pre s)
    (hv : ∀ w ∈ vs, HmacUp w) (hs : WrapStub R T.tries) :
    VerifiedScrubbed target (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.sign (cfgT R T.tries vs))
      (specKW T R.E.combConsts vs R.coreN (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.stack (cfgT R T.tries vs))) 32 := by
  obtain ⟨hup, hl, hb, hcore⟩ := hs
  exact wrapX_scrubbed (wrap_tfill R T.tries vs hv hcore) (fun hd => wrap_verifiedS hC hsw hO ht hv hcore hd hb hsat)
    ((driver_slotted _ ht).all (fun _ => rfl) (fun r d hr => by simp [hr]) (signCode_sp R T.tries vs)) hup hl

/-- `vg_ecdsa_<curve>_sign` on a curve `R` whose scalars are not `big`, with
the tables of `vs`, calling `vg_ecdsa_rfc6979_sign`, as emitted
(`Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.signG`), its cleanup included, meets its
contract in constant time and returns without secret residue. -/
theorem wrapTG_scrubbed (hC : CurveT R T) (hA : R.big = false) (hsw : T.scratchWords = 1024) (hO : OK vs)
    (hsat : ∀ k < 65536, ∃ s, (specKW T R.E.combConsts vs R.coreN (k + 1)).pre s)
    (hv : ∀ w ∈ vs, HmacUp w) (hs : WrapStubG R T.tries) :
    VerifiedScrubbed target (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.signG (cfgT R T.tries vs))
      (specKW T R.E.combConsts vs R.coreN (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.stackG (cfgT R T.tries vs))) 32 := by
  obtain ⟨hup, hl, hb, hcore⟩ := hs
  exact wrapX_scrubbed (wrap_tfillG R T.tries vs hv hcore)
    (fun hd => wrap_verifiedSG hC hA hsw hO hv hcore hd hb hsat) (driverG_sp R T.tries vs) hup hl

/-- `wrapT_scrubbed`, with a cleanup of the level `v`, at least `avx`'s. -/
theorem wrapTV_scrubbed (v : VecLevel) (hv1 : 1 ≤ v.level) (hC : CurveT R T) (hsw : T.scratchWords = 1024)
    (hO : OK vs) (ht : T.tries < 2 ^ 32) (hsat : ∀ k < 65536, ∃ s, (specKW T R.E.combConsts vs R.coreN (k + 1)).pre s)
    (hv : ∀ w ∈ vs, HmacUp w) (hs : WrapStubV v R T.tries) :
    VerifiedScrubbed target (scrubAll v 32 (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.stack (cfgT R T.tries vs)) (cfgT R T.tries vs).wrapper)
      (specKW T R.E.combConsts vs R.coreN (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.stack (cfgT R T.tries vs))) 32 := by
  obtain ⟨h1, hl, hb, hcore⟩ := hs
  have hf := wrap_tfill R T.tries vs hv hcore
  simp only [Bool.and_eq_true, Nat.ble_eq, depthK_eq, lvAll_eq] at h1
  obtain ⟨hlv, hmx⟩ := allInstrs_level (v := v) (Nat.le_refl _) (hf.all (fun c h => by
    simp only [upCallee, Bool.and_eq_true, lvAll_eq] at h
    exact side_mono hv1 h.1.1.2) h1.2)
  have e3 : Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.stack (cfgT R T.tries vs) = Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.stack (cfgS R T.tries) := rfl
  exact verifiedScrubbedFX v (wrap_verifiedS hC hsw hO ht hv hcore h1.1 hb hsat)
    (signOutW T R.E.combConsts R.coreN (tables vs) _) (wrapper_sp _ ht (signCode_sp R T.tries vs))
    (by rw [e3]; exact Nat.le_trans hf.depth_le h1.1) hlv (mxSame_of_noLoad hmx) (fun f h => by
      rcases List.mem_append.mp (hf.inames f h) with h | h
      · exact List.mem_append_left _ (hmac_tables (ts := [("hmac", tables vs)]) rfl h)
      · exact List.mem_append_right _ h) rfl (by rw [e3]; exact hl)

/-- `wrapTV_scrubbed` for `Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.signAvx`. -/
theorem wrapTA_scrubbed (hC : CurveT R T) (hsw : T.scratchWords = 1024) (hO : OK vs) (ht : T.tries < 2 ^ 32)
    (hsat : ∀ k < 65536, ∃ s, (specKW T R.E.combConsts vs R.coreN (k + 1)).pre s)
    (hv : ∀ w ∈ vs, HmacUp w) (hs : WrapStubV .avx R T.tries) :
    VerifiedScrubbed target (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.signAvx (cfgT R T.tries vs))
      (specKW T R.E.combConsts vs R.coreN (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.stack (cfgT R T.tries vs))) 32 :=
  wrapTV_scrubbed .avx (by decide) hC hsw hO ht hsat hv hs

/-- `wrapTV_scrubbed` for `Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.signEvex`. -/
theorem wrapTE_scrubbed (hC : CurveT R T) (hsw : T.scratchWords = 1024) (hO : OK vs) (ht : T.tries < 2 ^ 32)
    (hsat : ∀ k < 65536, ∃ s, (specKW T R.E.combConsts vs R.coreN (k + 1)).pre s)
    (hv : ∀ w ∈ vs, HmacUp w) (hs : WrapStubV .evex R T.tries) :
    VerifiedScrubbed target (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.signEvex (cfgT R T.tries vs))
      (specKW T R.E.combConsts vs R.coreN (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.stack (cfgT R T.tries vs))) 32 :=
  wrapTV_scrubbed .evex (by decide) hC hsw hO ht hsat hv hs

/-- The code as emitted, at any level, moves `rsp` only in its frames. -/
theorem wrapT_spSafe (R : RfcCurve) (tries : Nat) (vs : List MdHash) (ht : tries < 2 ^ 32) (v : VecLevel) :
    (scrubAll v 32 (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.stack (cfgT R tries vs)) (cfgT R tries vs).wrapper).all (fun i => !isa.writesSp i) = true :=
  X86_64.Scrub.scrubKs_spSafe (wrapper_sp _ ht (signCode_sp R tries vs))

/-- `Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.signG` moves `rsp` only in its frames. -/
theorem wrapTG_spSafe (R : RfcCurve) (tries : Nat) (vs : List MdHash) :
    (Impl.Ecdsa.Rfc6979.X86_64.Shared.Fn.signG (cfgT R tries vs)).all (fun i => !isa.writesSp i) = true :=
  X86_64.Scrub.scrubKs_spSafe (wrapperX_sp _ _ _ (driverG_sp R tries vs))

end

end Scrub

end VG.Proof.Ecdsa.Rfc6979.X86_64.Shared
