module

public import VerifiedGarbage.Proof.Weierstrass.X86.TCombS
public import VerifiedGarbage.Proof.Framework.X86.NoXmm
import VerifiedGarbage.Proof.Framework.X86.SseRegUpd
import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Weierstrass.X86.MontShared
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Weierstrass.X86.TCombJSelect
public import VerifiedGarbage.Proof.Framework.RelCT

-- separate module: the woven comb for any `TCombCfg`, as `TCombS.lean` is, not only the configuration of ECDSA's working space (`Proof/Ecdsa/X86/SComb.lean`)

/-!
# The signed comb with one XYZZ accumulator, its additions woven with the selection, on x86 (32-bit)

`TCombCfg.combSW` (`Impl/Weierstrass/X86/TCombS.lean`): `combS`'s comb, but
each full comb's addition runs the selection pass of the next comb's entry
between its field calls, and the two rounds are one loop. The calls keep the
selection's accumulators (they write no XMM register, `Proof/Framework/X86/NoXmm.lean`),
`ebx` and the tables (`wprog_ok`, `wsel_ok`), and the row's address at `tslot`
(`TSlot`), which the step stores, as the calls change `edx`. Comb `j`'s
entry, in `E`, is added while comb `j - 1`'s is selected (`wstep_ok`, the
invariant `WInv`); a round's top comb is read from the round's counter
(`ltop_ok`); `combSW_ok` ends as `combS_ok` does.
-/

@[expose] public section

namespace VG.Proof.Weierstrass.X86.TCombSW

open VG VG.X86 VG.X86.NoXmm

theorem WP.both {c : Prog isa} {s : State} {Q₁ Q₂ : State → Prop} (h₁ : WP isa c s Q₁) (h₂ : WP isa c s Q₂) :
    WP isa c s fun t => Q₁ t ∧ Q₂ t := by
  obtain ⟨t₁, s₁, e₁, q₁⟩ := h₁
  obtain ⟨t₂, s₂, e₂, q₂⟩ := h₂
  obtain ⟨-, rfl⟩ := Exec.det e₁ e₂
  exact ⟨t₁, s₁, e₁, q₁, q₂⟩

open VG.Impl.Mont.X86 VG.Impl.Mont VG.Impl.Weierstrass.X86 VG.Impl.Weierstrass VG.Proof.Mont.X86 VG.Proof.Mont
open VG.Proof.Weierstrass VG.Proof.Weierstrass.X86

/-- A field call keeps the registers but `eax`, `ecx` and `edx`. -/
theorem fopRegs_ok {F : Impl.Weierstrass.Mont.Modulus} {M : Mod} {base : Addr} {size m wk : Nat} [NeZero m]
    {Sl : Nat → Prop} (hW : WkOk F M m size wk Sl) {V : List Nat} {E : Nat → Fin m} {s : State}
    (hI : Inv M base size m Sl V E s (Mont.mulDepth F)) {op : FOp} (hS : ∀ x ∈ op.out :: op.ins, Sl x)
    (hR : ∀ x ∈ op.ins, x ∈ V) :
    WP isa (opCode F op) s fun t => ∀ r, r ∉ [Reg.eax, .ecx, .edx] → t.gpr r = s.gpr r := by
  have hk := hW.k; have hfm := hW.fm; have hwk := hW.own
  have hs : Scr s base 8192 _ := hW.size ▸ hI.scr
  cases op with
  | mul o a b =>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hS hR
    refine WP.mono (Mont.mulCall_ok hW.fn hs (by rw [hk, ← hwk]; exact hW.sl o hS.1)
      (by rw [hk, ← hwk]; exact hW.sl a hS.2.1) (by rw [hk, ← hwk]; exact hW.sl b hS.2.2)
      (by rw [hk, hfm]; exact hI.lt b hR.2)) fun _ h => h.1.gpr
  | add o a b =>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hS hR
    have hA := hI.lt a hR.1
    have hB := hI.lt b hR.2
    refine WP.mono (Mont.addCall_ok hW.fn (hs.mono (Nat.zero_le _)) (by rw [hk, ← hwk]; exact hW.sl o hS.1)
      (by rw [hk, ← hwk]; exact hW.sl a hS.2.1) (by rw [hk, ← hwk]; exact hW.sl b hS.2.2)
      (by rw [hk, hfm]; omega_using [hA, hB])) fun _ h => h.1.gpr
  | sub o a b =>
    simp only [FOp.out, FOp.ins, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hS hR
    refine WP.mono (Mont.subCall_ok hW.fn (hs.mono (Nat.zero_le _)) (by rw [hk, ← hwk]; exact hW.sl o hS.1)
      (by rw [hk, ← hwk]; exact hW.sl a hS.2.1) (by rw [hk, ← hwk]; exact hW.sl b hS.2.2)
      (by rw [hk, hfm]; exact hI.lt a hR.1) (by rw [hk, hfm]; exact hI.lt b hR.2)) fun _ h => h.1.gpr

/-- One field call, as `fop_ok` has it, keeping the registers but `eax`, `ecx` and `edx`, the XMM
registers, and the memory outside the writable regions and the stack it uses. -/
theorem fcall_ok {F : Impl.Weierstrass.Mont.Modulus} {M : Mod} {base : Addr} {size m wk : Nat} [NeZero m]
    {Sl : Nat → Prop} (hL : Lay M size Sl) (hW : WkOk F M m size wk Sl) (hm : UnitMod m (2 ^ (64 * M.n)))
    {V : List Nat} {E : Nat → Fin m} {s : State}
    (hI : Inv M base size m Sl V E s (Mont.mulDepth F)) {op : FOp} (hS : ∀ x ∈ op.out :: op.ins, Sl x)
    (hR : ∀ x ∈ op.ins, x ∈ V) (hsc : scalarP (opCode F op) = true) (hsp : SpOk (opCode F op) (20 + Mont.mulDepth F))
    (hlo : (20 + Mont.mulDepth F) ≤ (s.gpr .esp).toNat) :
    WP isa (opCode F op) s fun t =>
      (ProgKeep M base wk [op.out] s t ∧ Inv M base size m Sl (op.out :: V) (op.run E) t (Mont.mulDepth F)) ∧
      (∀ r, r ∉ [Reg.eax, .ecx, .edx] → t.gpr r = s.gpr r) ∧ t.xmm = s.xmm ∧
      Frame (s.wr ++ [below (s.gpr .esp) (20 + Mont.mulDepth F)]) s.mem t.mem :=
  WP.mono (WP.spFrame hsp hlo (WP.keepX hsc (WP.both (fop_ok hL hW hm hI hS hR) (fopRegs_ok hW hI hS hR))))
    fun _ ⟨⟨⟨a, b⟩, x⟩, f⟩ => ⟨a, b, x, f⟩

/-! ## The selection's pieces -/

theorem pieces_length {α : Type} (l : List α) (k : Nat) : (TCombCfg.pieces l k).length = k := by
  simp [TCombCfg.pieces]

theorem range_map_drop_take {α : Type} (g : Nat → α) {H lo h : Nat} (hh : lo + h ≤ H) :
    (((List.range H).map g).drop lo).take h = (List.range h).map fun k => g (lo + k) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_map, List.length_range]; omega_using [hh]
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]

/-- Chunk `i` of `L`: entries `i H / L + 1` to `(i + 1) H / L`, after `edx` is set from `tslot`
(the first chunk clears the accumulators first). -/
theorem selChunks_getElem (K : TCombCfg) (tslot L : Nat) {i : Nat} (hi : i < L) :
    (K.selChunks tslot L)[i]'(by simp [TCombCfg.selChunks, pieces_length]; exact hi) =
      (if i = 0 then (List.range K.M.n).map (fun c => .xop (.bin .pxor (selAcc c) (selAcc c))) else []) ++
      .mov .edx (.mem (sc tslot)) :: (List.range ((i + 1) * K.H / L - i * K.H / L)).flatMap
        (fun k => K.selEntryAt 0 K.M.n (i * K.H / L + k + 1)) := by
  have hle : (i + 1) * K.H / L ≤ K.H := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hi)
  have hmono : i * K.H / L ≤ (i + 1) * K.H / L := Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ i))
  simp only [TCombCfg.selChunks, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, TCombCfg.pieces,
    List.getElem_range, List.length_map, List.length_range]
  congr 2
  rw [range_map_drop_take (fun m => K.selEntryAt 0 K.M.n (m + 1)) (by omega_using [hle, hmono]),
    List.flatten_eq_flatMap, List.flatMap_map]
  rfl

theorem selChunks_length (K : TCombCfg) (tslot L : Nat) : (K.selChunks tslot L).length = L := by
  simp [TCombCfg.selChunks, pieces_length]

/-- The pieces of the entries `lo + 1 … lo + h` of the table at `edx = X` kept in the accumulators,
which hold those of the entries `1 … lo`, under the masks of `ebx = a`. -/
theorem selEntriesFrom_ok (K : TCombCfg) {X : Addr} {a lo : Nat} (hn : K.M.n ≤ 6) (ha : a < 2 ^ 31) :
    ∀ h, lo + h < 2 ^ 31 → ∀ (s : State), s.gpr .ebx = BitVec.ofNat 32 a → (s.gpr .edx).setWidth 64 = X →
    (∀ e < lo + h, ∀ c < K.M.n, InRegions (s.rd ++ s.wr) (X + BitVec.ofNat 64 (16 * K.M.n * e + 16 * c)) 16) →
    X.toNat + 16 * K.M.n * (lo + h) ≤ 2 ^ 32 →
    (∀ c < K.M.n, s.xmm (selAcc c) = accVal s.mem X K.M.n a lo c) →
    WP isa (.block ((List.range h).flatMap fun k => K.selEntryAt 0 K.M.n (lo + k + 1))) s fun t =>
      (∀ c < K.M.n, t.xmm (selAcc c) = accVal s.mem X K.M.n a (lo + h) c) ∧
      XKeep [.ecx] (fun r => (∃ c < K.M.n, r = selAcc c) ∨ r = .xmm6 ∨ r = .xmm7) s t
  | 0, _, s, _, _, _, _, h0 => WP.block_nil ⟨fun c hc => by rw [h0 c hc, Nat.add_zero], XKeep.refl _ _ _⟩
  | h + 1, hh, s, h8, hx, hr, hX, h0 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, WP.block_append_iff]
    have hX' := hX
    rw [Nat.mul_add] at hX'
    refine WP.mono (selEntriesFrom_ok K hn ha h (by omega_arith) s h8 hx (fun e he => hr e (by omega_arith))
      (by have := Nat.mul_le_mul_left (16 * K.M.n) (Nat.le_add_right h 1); rw [Nat.mul_add]; omega_using [hX', this])
      h0) fun s₁ ⟨a₁, k₁⟩ => ?_
    refine WP.mono (selEntryAt_ok K (X := X) (m := lo + h + 1) (c₀ := 0) hn (by omega_arith) (by omega_arith) ha
      (by rw [k₁.gpr _ (by decide), h8]) (by rw [k₁.gpr _ (by decide), hx])
      (fun c hc' => by
        rw [k₁.rd, k₁.wr, Nat.add_sub_cancel, Nat.zero_add]; exact hr (lo + h) (by omega_arith) c hc')
      (by
        have e1 : 16 * K.M.n * (h + 1) = 16 * K.M.n * h + 16 * K.M.n := by rw [Nat.mul_add, Nat.mul_one]
        have e2 := Nat.mul_add (16 * K.M.n) lo h
        rw [Nat.add_sub_cancel, Nat.zero_add]; omega_using [hX', e1, e2])
      (fun c hc' => by rw [a₁ c hc', k₁.mem, Nat.add_sub_cancel, Nat.zero_add])) fun t ⟨a₂, k₂⟩ =>
      ⟨fun c hc' => by rw [a₂ c hc', k₁.mem, Nat.zero_add, Nat.add_assoc], k₁.trans k₂⟩

/-- `edx = [tslot]`. -/
theorem movT_ok {s : State} {base : Addr} {size tslot : Nat} {dd : Nat} (hs : Scr s base size dd) (ht : tslot + 4 ≤ size) :
    WP isa (.block [.mov .edx (.mem (sc tslot))]) s fun t =>
      t.gpr .edx = s.mem.readW (off base tslot) 32 ∧ XKeep [.edx] (fun _ => False) s t := by
  have hea := hs.ea (d := tslot) (by omega_using [ht])
  have hread := hs.read ht
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, State.load32, hea, hread, ite_true,
    Option.map_some, Option.some.injEq, exists_eq_left']
  refine ⟨RegUpd.gpr_setReg_self .., fun r hr => ?_, rfl, rfl, rfl, fun _ _ => rfl⟩
  rw [RegUpd.gpr_setReg_of_ne _ _ (by simpa using hr)]

abbrev selX (K : TCombCfg) : XReg → Prop := fun r => (∃ c < K.M.n, r = selAcc c) ∨ r = .xmm6 ∨ r = .xmm7

/-- Chunk `i` of the selection: the accumulators then hold the pieces of the entries `1 …
(i + 1) H / L` of the table whose address is at `tslot`, for the magnitude `ebx = a`. -/
theorem chunk_ok (K : TCombCfg) (hn : K.M.n ≤ 6) {s : State} {dd : Nat} {base : Addr} {size tslot L i : Nat} {X : Addr}
    {a : Nat} (hs : Scr s base size dd) (ht : tslot + 4 ≤ size) (hi : i < L)
    (hT : (s.mem.readW (off base tslot) 32).setWidth 64 = X) (h8 : s.gpr .ebx = BitVec.ofNat 32 a)
    (ha : a < 2 ^ 31) (hH : K.H < 2 ^ 31)
    (hr : ∀ e < K.H, ∀ c < K.M.n, InRegions (s.rd ++ s.wr) (X + BitVec.ofNat 64 (16 * K.M.n * e + 16 * c)) 16)
    (hX : X.toNat + 16 * K.M.n * K.H ≤ 2 ^ 32)
    (hacc : i ≠ 0 → ∀ c < K.M.n, s.xmm (selAcc c) = accVal s.mem X K.M.n a (i * K.H / L) c) :
    WP isa (.block ((K.selChunks tslot L)[i]'(by rw [selChunks_length]; exact hi))) s fun t =>
      (∀ c < K.M.n, t.xmm (selAcc c) = accVal s.mem X K.M.n a ((i + 1) * K.H / L) c) ∧
      XKeep [.ecx, .edx] (selX K) s t := by
  have hle : (i + 1) * K.H / L ≤ K.H := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hi)
  have hmono : i * K.H / L ≤ (i + 1) * K.H / L := Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ i))
  have hHn : 16 * K.M.n * ((i + 1) * K.H / L) ≤ 16 * K.M.n * K.H := Nat.mul_le_mul_left _ hle
  rw [selChunks_getElem K tslot L hi]
  -- The entries, after `edx = [tslot]`.
  have rest : ∀ u : State, (∀ c < K.M.n, u.xmm (selAcc c) = accVal s.mem X K.M.n a (i * K.H / L) c) →
      XKeep [.ecx, .edx] (selX K) s u →
      WP isa (.block (.mov .edx (.mem (sc tslot)) :: (List.range ((i + 1) * K.H / L - i * K.H / L)).flatMap
        (fun k => K.selEntryAt 0 K.M.n (i * K.H / L + k + 1)))) u fun t =>
        (∀ c < K.M.n, t.xmm (selAcc c) = accVal s.mem X K.M.n a ((i + 1) * K.H / L) c) ∧
        XKeep [.ecx, .edx] (selX K) s t := fun u hu ku => by
    have hsu : Scr u base size _ := hs.of_eq (ku.gpr _ (by decide)) (ku.gpr _ (by decide)) ku.wr
    rw [← List.singleton_append, WP.block_append_iff]
    refine WP.mono (movT_ok hsu ht) fun v ⟨e₁, k₁⟩ => ?_
    have kv : XKeep [.ecx, .edx] (selX K) s v :=
      ku.trans ((k₁.mono (by simp) (fun _ h => h.elim)))
    refine WP.mono (selEntriesFrom_ok K (X := X) (lo := i * K.H / L) hn ha _ (by omega_using [hle, hmono, hH]) v
      (by rw [kv.gpr _ (by decide), h8]) (by rw [e₁, ku.mem, hT])
      (fun e he c hc => by rw [kv.rd, kv.wr]; exact hr e (by omega_using [he, hle, hmono]) c hc)
      (by rw [Nat.add_sub_cancel' hmono]; omega_using [hX, hHn])
      (fun c hc => by rw [k₁.xmm _ (fun h => h), k₁.mem, ku.mem]; exact hu c hc)) fun t ⟨a₂, k₂⟩ => ⟨fun c hc => ?_, ?_⟩
    · rw [a₂ c hc, kv.mem, Nat.add_sub_cancel' hmono]
    · exact kv.trans (k₂.mono (by simp) (fun _ h => h))
  split
  · rename_i h0
    subst h0
    rw [WP.block_append_iff]
    refine WP.mono (clearAcc_ok K.M.n hn s) fun u ⟨a₁, k₁⟩ => rest u (fun c hc => ?_) ?_
    · rw [a₁ c hc, Nat.zero_mul, Nat.zero_div, accVal, ite_eq_right_of_eq_false _ _ (eq_false (by omega_arith))]
    · exact k₁.mono (by simp) (fun r h => .inl h)
  · rename_i h0
    rw [List.nil_append]
    exact rest s (hacc h0) (XKeep.refl _ _ _)

/-! ## A field program woven with blocks -/

theorem Inv.of_xkeep {M : Mod} {base : Addr} {size m : Nat} [NeZero m] {Sl : Nat → Prop} {V : List Nat}
    {E : Nat → Fin m} {s t : State} {xs : XReg → Prop} {d : Nat} (hI : Inv M base size m Sl V E s d)
    (k : XKeep [.ecx, .edx] xs s t) : Inv M base size m Sl V E t d :=
  ⟨hI.scr.of_eq (k.gpr _ (by decide)) (k.gpr _ (by decide)) k.wr, by rw [k.mem]; exact hI.mod, hI.sl,
    fun x hx => by rw [k.mem]; exact hI.lt x hx, fun x hx => by rw [k.mem]; exact hI.val x hx⟩

theorem interleave_cons (p : Prog isa) (ps : List (Prog isa)) (c : List Instr) (cs : List (List Instr)) :
    TCombCfg.interleave (p :: ps) (c :: cs) = p :: .block c :: TCombCfg.interleave ps cs := rfl

/-- The field program `ops` woven with the blocks `cs` (`cs[k]` after the `k`-th operation from
`k₀`), then `fin`: the operations compute as `fprog_ok` has it, the blocks advance a side predicate
`S` that the calls keep. -/
theorem wprog_ok {F : Impl.Weierstrass.Mont.Modulus} {M : Mod} {base : Addr} {size m wk : Nat} [NeZero m]
    {Sl : Nat → Prop} (hL : Lay M size Sl) (hW : WkOk F M m size wk Sl) (hm : UnitMod m (2 ^ (64 * M.n)))
    (cs : List (List Instr)) (fin : List Instr) (xs : XReg → Prop) (S : Nat → State → Prop) (Wall : List Nat)
    (hS1 : ∀ k (s t : State), S k s → Scr s base size → (∀ r, r ∉ [Reg.eax, .ecx, .edx] → t.gpr r = s.gpr r) →
      t.xmm = s.xmm → t.rd = s.rd → t.wr = s.wr → Frame (s.wr ++ [below (s.gpr .esp) (20 + Mont.mulDepth F)]) s.mem t.mem →
      Outs base (progW M wk Wall) s.mem t.mem → S k t)
    (hS2 : ∀ k (hk : k < cs.length) (s : State), S k s → Scr s base size →
      WP isa (.block (cs[k]'hk)) s fun t => S (k + 1) t ∧ XKeep [.ecx, .edx] xs s t) :
    ∀ (ops : List FOp) (k : Nat) {V : List Nat} {E : Nat → Fin m} {s : State} {Q : State → Prop},
      k + ops.length = cs.length → Inv M base size m Sl V E s (Mont.mulDepth F) → S k s →
      (∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, Sl x) → (∀ op ∈ ops, op.out ∈ Wall) → readsOk ops V = true →
      (∀ op ∈ ops, scalarP (opCode F op) = true ∧ SpOk (opCode F op) (20 + Mont.mulDepth F)) → (20 + Mont.mulDepth F) ≤ (s.gpr .esp).toNat →
      (∀ t, Inv M base size m Sl (validAfter ops V) (runOps ops E) t (Mont.mulDepth F) → ProgKeep M base wk (ops.map FOp.out) s t →
        S cs.length t → (∀ r, r ∉ [Reg.eax, .ecx, .edx] → t.gpr r = s.gpr r) → WP isa (.block fin) t Q) →
      WP isa (progs (TCombCfg.interleave (ops.map fun op => opCode F op) (cs.drop k) ++ ([.block fin] : List (Prog isa)))) s Q
  | [], k, V, E, s, Q, hk, hI, hS, _, _, _, _, _, hQ => by
    simp only [List.length_nil, Nat.add_zero] at hk
    subst hk
    rw [List.drop_length]
    exact hQ s hI (ProgKeep.refl _ _ _ _ s) hS fun _ _ => rfl
  | op :: ops, k, V, E, s, Q, hk, hI, hS, hSl, hWa, hR, hsc, hlo, hQ => by
    have hk' : k < cs.length := by simp only [List.length_cons] at hk; omega_using [hk]
    simp only [readsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hR
    rw [List.drop_eq_getElem_cons hk', List.map_cons, interleave_cons, List.cons_append, List.cons_append]
    obtain ⟨sc₁, sp₁⟩ := hsc op (List.mem_cons_self ..)
    refine progs_wp _ _ (WP.mono (fcall_ok hL hW hm hI (hSl op (List.mem_cons_self ..)) hR.1 sc₁ sp₁ hlo)
      fun s₁ ⟨⟨k₁, I₁⟩, g₁, x₁, f₁⟩ => ?_)
    have S₁ := hS1 k s s₁ hS (hI.scr.mono (Nat.zero_le _)) g₁ x₁ k₁.rd k₁.wr f₁ (k₁.mem.mono (progW_mono fun w hw => by
      rw [List.mem_singleton.mp hw]; exact hWa op (List.mem_cons_self ..)))
    refine progs_wp _ _ (WP.mono (hS2 k hk' s₁ S₁ (I₁.scr.mono (Nat.zero_le _))) fun s₂ ⟨S₂, k₂⟩ => ?_)
    have I₂ := Inv.of_xkeep I₁ k₂
    have esp₂ : s₂.gpr .esp = s.gpr .esp := by rw [k₂.gpr _ (by decide), g₁ _ (by decide)]
    refine wprog_ok hL hW hm cs fin xs S Wall hS1 hS2 ops (k + 1)
      (by simp only [List.length_cons] at hk; omega_using [hk])
      I₂ S₂ (fun op' h => hSl op' (List.mem_cons_of_mem _ h)) (fun op' h => hWa op' (List.mem_cons_of_mem _ h)) hR.2
      (fun op' h => hsc op' (List.mem_cons_of_mem _ h)) (by rw [esp₂]; exact hlo) fun t It kt St gt => ?_
    refine hQ t It ?_ St fun r hr => by
      rw [gt r hr, k₂.gpr r (fun h => hr (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; rcases h with rfl | rfl <;> simp)), g₁ r hr]
    have K₁ : ProgKeep M base wk ((op :: ops).map FOp.out) s s₁ :=
      k₁.mono fun w hw => by simp only [List.mem_singleton] at hw; simp [hw]
    have K₂ : ProgKeep M base wk ((op :: ops).map FOp.out) s₁ s₂ :=
      ⟨fun r hr => k₂.gpr r (by
        intro h; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with rfl | rfl <;> simp [clob]), k₂.rd, k₂.wr, fun x _ => by rw [k₂.mem]⟩
    have K₃ : ProgKeep M base wk ((op :: ops).map FOp.out) s₂ t := kt.mono fun w hw => by simp [hw]
    exact K₁.trans (K₂.trans K₃)

/-! ## The selection's state across the calls -/

theorem byte_of_readW64 (m : Mem) (a : Addr) {i : Nat} (hi : i < 8) :
    m (a + BitVec.ofNat 64 i) = (m.readW a 64).extractLsb' (8 * i) 8 := by
  rw [← Mem.extractLsb'_read m a (n := 8) hi]
  simp only [Mem.readW]
  rfl

theorem tbl_byte {s s' : State} {T : Addr} {ws : List (BitVec 64)} (h : TblMem s T ws) (h' : TblMem s' T ws)
    {o : Nat} (ho : o < 8 * ws.length) : s.mem (T + BitVec.ofNat 64 o) = s'.mem (T + BitVec.ofNat 64 o) := by
  have e : T + BitVec.ofNat 64 o = T + BitVec.ofNat 64 (8 * (o / 8)) + BitVec.ofNat 64 (o % 8) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.div_add_mod]
  rw [e, byte_of_readW64 s.mem _ (Nat.mod_lt o (by decide)), byte_of_readW64 s'.mem _ (Nat.mod_lt o (by decide)),
    h.val _ (by omega_using [ho]), h'.val _ (by omega_using [ho])]

/-- The selection's accumulators from a row `R` bytes into the tables are the same in any two
states holding them. -/
theorem accVal_tbl {s s' : State} {T : Addr} {ws : List (BitVec 64)} (h : TblMem s T ws)
    (h' : TblMem s' T ws) {R n a m c : Nat} (hR : R + 16 * n * m ≤ 8 * ws.length) (hc : c < n) :
    accVal s.mem (T + BitVec.ofNat 64 R) n a m c = accVal s'.mem (T + BitVec.ofNat 64 R) n a m c := by
  unfold accVal
  split
  · rename_i ham
    refine Mem.readW_congr fun b hb => ?_
    have hle := Nat.mul_le_mul_left (16 * n) (show a - 1 + 1 ≤ m by omega_using [ham])
    rw [Nat.mul_add, Nat.mul_one] at hle
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
    exact tbl_byte h h' (by
      have : b < 16 := by omega_using [hb]
      omega_using [hR, hle, hc, this])
  · rfl


/-- The address `R` bytes into a table that does not wrap. -/
theorem tbl_toNat {s : State} {T : Addr} {ws : List (BitVec 64)} (h : TblMem s T ws) {R : Nat}
    (hR : R ≤ 8 * ws.length) : (T + BitVec.ofNat 64 R).toNat = T.toNat + R := by
  have hn := h.nowrap
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega_using [hn, hR] : R < 2 ^ 64), Nat.mod_eq_of_lt (by omega_using [hn, hR])]

/-- The pieces of a row `R` bytes into a table are in the regions. -/
theorem tbl_regions {s : State} {T : Addr} {ws : List (BitVec 64)} (h : TblMem s T ws) {R n H : Nat}
    (hR : R + 16 * n * H ≤ 8 * ws.length) :
    ∀ e < H, ∀ c < n, InRegions (s.rd ++ s.wr) (T + BitVec.ofNat 64 R + BitVec.ofNat 64 (16 * n * e + 16 * c)) 16 := by
  intro e he c hc
  have hn := h.nowrap
  have h1 := Nat.mul_le_mul_left (16 * n) (show e + 1 ≤ H from he)
  have h2 := Nat.mul_le_mul_left 16 (show c + 1 ≤ n from hc)
  rw [Nat.mul_add, Nat.mul_one] at h1
  rw [Nat.mul_add, Nat.mul_one] at h2
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact VG.CallLay.inRegions_sub h.rd (by omega_using [hR, h1, h2]) (by omega_using [hn])

/-- What the selection keeps across the woven calls and chunks from `s`: the registers but `eax`,
`ecx` and `edx`, the regions, the memory but `progW`, the tables, and after chunk `k - 1` the
accumulators of the entries `1 … k H / L` of the row `R` bytes into them. -/
def SelS (K : TCombCfg) (base : Addr) (M : Mod) (wk : Nat) (Wall : List Nat) (Tb : Addr) (wsb : List (BitVec 64))
    (R a L : Nat) (s : State) (k : Nat) (u : State) : Prop :=
  (∀ r, r ∉ [Reg.eax, .ecx, .edx] → u.gpr r = s.gpr r) ∧ u.rd = s.rd ∧ u.wr = s.wr ∧
    Outs base (progW M wk Wall) s.mem u.mem ∧ TblMem u Tb wsb ∧
    (k ≠ 0 → ∀ c < K.M.n, u.xmm (selAcc c) = accVal s.mem (Tb + BitVec.ofNat 64 R) K.M.n a (k * K.H / L) c)

theorem selS_call {K : TCombCfg} {base : Addr} {M : Mod} {wk : Nat} {Wall : List Nat} {Tb : Addr}
    {wsb : List (BitVec 64)} {R a L : Nat} {s : State} {k : Nat} {u t : State} {size n : Nat}
    (hap : ∀ r ∈ s.wr ++ [below (s.gpr .esp) n], Region.Disjoint ⟨Tb, 8 * wsb.length⟩ r)
    (h : SelS K base M wk Wall Tb wsb R a L s k u) (_ : Scr u base size)
    (g : ∀ r, r ∉ [Reg.eax, .ecx, .edx] → t.gpr r = u.gpr r) (x : t.xmm = u.xmm) (r : t.rd = u.rd)
    (w : t.wr = u.wr) (f : Frame (u.wr ++ [below (u.gpr .esp) n]) u.mem t.mem)
    (o : Outs base (progW M wk Wall) u.mem t.mem) : SelS K base M wk Wall Tb wsb R a L s k t := by
  obtain ⟨g₁, r₁, w₁, o₁, t₁, x₁⟩ := h
  refine ⟨fun q hq => by rw [g q hq, g₁ q hq], by rw [r, r₁], by rw [w, w₁], o₁.trans o,
    t₁.of_frame (by rw [r, w]) f (by rw [w₁, g₁ _ (by decide)]; exact hap), fun hk c hc => by rw [x]; exact x₁ hk c hc⟩

theorem selS_chunk {K : TCombCfg} {base : Addr} {M : Mod} {wk : Nat} {Wall : List Nat} {Tb : Addr}
    {wsb : List (BitVec 64)} {R a L : Nat} {s : State} {k : Nat} {u : State} {size tslot : Nat}
    (hn : K.M.n ≤ 6) (hH : K.H < 2 ^ 31) (ht : tslot + 4 ≤ size)
    (htW : ∀ w ∈ progW M wk Wall, tslot + 4 ≤ w.1 ∨ w.1 + w.2 ≤ tslot) (tb : TblMem s Tb wsb)
    (hRow : R + 16 * K.M.n * K.H ≤ 8 * wsb.length)
    (hT : (s.mem.readW (off base tslot) 32).setWidth 64 = Tb + BitVec.ofNat 64 R)
    (h8 : s.gpr .ebx = BitVec.ofNat 32 a) (ha : a < 2 ^ 31) (hk : k < (K.selChunks tslot L).length)
    (h : SelS K base M wk Wall Tb wsb R a L s k u) (hu : Scr u base size) :
    WP isa (.block ((K.selChunks tslot L)[k]'hk)) u fun t => SelS K base M wk Wall Tb wsb R a L s (k + 1) t ∧
      XKeep [.ecx, .edx] (selX K) u t := by
  obtain ⟨g₁, r₁, w₁, o₁, t₁, x₁⟩ := h
  have hnw := hu.nowrap
  have hHR : R ≤ 8 * wsb.length := by omega_using [hRow]
  have hk' := hk
  rw [selChunks_length] at hk'
  have hle : (k + 1) * K.H / L ≤ K.H := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hk')
  have hmono : k * K.H / L ≤ (k + 1) * K.H / L :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ k))
  have hHn : 16 * K.M.n * ((k + 1) * K.H / L) ≤ 16 * K.M.n * K.H := Nat.mul_le_mul_left _ hle
  have hHk : 16 * K.M.n * (k * K.H / L) ≤ 16 * K.M.n * K.H := Nat.mul_le_mul_left _ (Nat.le_trans hmono hle)
  have r₂ : u.mem.readW (off base tslot) 32 = s.mem.readW (off base tslot) 32 :=
    unch_read32 (Outs.unch o₁) (by omega_using [ht, hnw]) htW
  refine WP.mono (chunk_ok K hn hu ht hk' (by rw [r₂]; exact hT) (by rw [g₁ _ (by decide)]; exact h8) ha hH
    (tbl_regions t₁ hRow) (by rw [tbl_toNat tb hHR]; have := tb.nowrap; omega_using [this, hRow])
    (fun hk0 c hc => by rw [x₁ hk0 c hc]; exact accVal_tbl tb t₁ (by omega_using [hRow, hHk]) hc))
    fun t ⟨a₂, k₂⟩ => ⟨⟨fun q hq => by
        rw [k₂.gpr q (fun h' => hq (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h' ⊢; rcases h' with h' | h' <;> simp [h'])), g₁ q hq],
      by rw [k₂.rd, r₁], by rw [k₂.wr, w₁], by rw [k₂.mem]; exact o₁,
      t₁.unch (by rw [k₂.rd, k₂.wr]) (fun _ _ _ _ => by rw [k₂.mem]),
      fun _ c hc => by rw [a₂ c hc]; exact accVal_tbl t₁ tb (by omega_using [hRow, hHn]) hc⟩, k₂⟩

/-- The woven program of the operations `ops` and the selection's chunks, then its stores:
the operations compute as `fprog_ok` has it (at `u`, before the stores), and `E`'s `x` and `y`
then hold the entry of magnitude `ebx = a` from the row of the table whose address is at
`tslot`, which the calls keep. -/
theorem wsel_ok {F : Impl.Weierstrass.Mont.Modulus} {M : Mod} {base : Addr} {size m wk : Nat} [NeZero m]
    {Sl : Nat → Prop} (hL : Lay M size Sl) (hW : WkOk F M m size wk Sl) (hm : UnitMod m (2 ^ (64 * M.n)))
    (K : TCombCfg) (hn : K.M.n ≤ 6) (hH : K.H < 2 ^ 31) {tslot : Nat} (ht : tslot + 4 ≤ size)
    {ops : List FOp} (hL0 : 0 < ops.length) {Wall : List Nat} (hout : ∀ op ∈ ops, op.out ∈ Wall)
    (htW : ∀ w ∈ progW M wk Wall, tslot + 4 ≤ w.1 ∨ w.1 + w.2 ≤ tslot)
    {V : List Nat} {E : Nat → Fin m} {s : State} (hI : Inv M base size m Sl V E s (Mont.mulDepth F))
    (hSl : ∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, Sl x) (hR : readsOk ops V = true)
    (hops : ∀ op ∈ ops, scalarP (opCode F op) = true ∧ SpOk (opCode F op) (20 + Mont.mulDepth F)) (hlo : (20 + Mont.mulDepth F) ≤ (s.gpr .esp).toNat)
    {Tb : Addr} {wsb : List (BitVec 64)} (tb : TblMem s Tb wsb)
    (hap : ∀ r ∈ s.wr ++ [below (s.gpr .esp) (20 + Mont.mulDepth F)], Region.Disjoint ⟨Tb, 8 * wsb.length⟩ r)
    {R : Nat} (hRow : R + 16 * K.M.n * K.H ≤ 8 * wsb.length)
    (hT : (s.mem.readW (off base tslot) 32).setWidth 64 = Tb + BitVec.ofNat 64 R)
    {a : Nat} (h8 : s.gpr .ebx = BitVec.ofNat 32 a) (ha : a < 2 ^ 31) (hE : K.E.x + 16 * K.M.n ≤ size) :
    WP isa (progs (TCombCfg.interleave (ops.map fun op => opCode F op) (K.selChunks tslot ops.length) ++
      ([.block K.selStores] : List (Prog isa)))) s fun t => ∃ u : State,
      Inv M base size m Sl (validAfter ops V) (runOps ops E) u (Mont.mulDepth F) ∧ ProgKeep M base wk (ops.map FOp.out) s u ∧
      (∀ r, r ∉ [Reg.eax, .ecx, .edx] → u.gpr r = s.gpr r) ∧ TblMem u Tb wsb ∧
      (∀ c < K.M.n, t.mem.readW (off base (K.E.x + 16 * c)) 128 =
        accVal s.mem (Tb + BitVec.ofNat 64 R) K.M.n a K.H c) ∧
      Outside base K.E.x (16 * K.M.n) u.mem t.mem ∧ t.gpr = u.gpr ∧ t.rd = u.rd ∧ t.wr = u.wr := by
  have hnw := hI.scr.nowrap
  have hHR : R ≤ 8 * wsb.length := by omega_using [hRow]
  have hfun : (ops.map fun op => opCode F op) = ops.map fun op => opCode F op := rfl
  have e0 := wprog_ok hL hW hm (K.selChunks tslot ops.length) K.selStores (selX K)
    (SelS K base M wk Wall Tb wsb R a ops.length s) Wall (fun _ _ _ => selS_call hap)
    (fun _ hk _ => selS_chunk hn hH ht htW tb hRow hT h8 ha hk) ops 0
    (Q := fun t => ∃ u : State,
      Inv M base size m Sl (validAfter ops V) (runOps ops E) u (Mont.mulDepth F) ∧ ProgKeep M base wk (ops.map FOp.out) s u ∧
      (∀ r, r ∉ [Reg.eax, .ecx, .edx] → u.gpr r = s.gpr r) ∧ TblMem u Tb wsb ∧
      (∀ c < K.M.n, t.mem.readW (off base (K.E.x + 16 * c)) 128 =
        accVal s.mem (Tb + BitVec.ofNat 64 R) K.M.n a K.H c) ∧
      Outside base K.E.x (16 * K.M.n) u.mem t.mem ∧ t.gpr = u.gpr ∧ t.rd = u.rd ∧ t.wr = u.wr)
    (by rw [selChunks_length, Nat.zero_add]) hI ⟨fun _ _ => rfl, rfl, rfl, Outs.refl _ _ _, tb, fun h => absurd rfl h⟩
    hSl hout hR hops hlo
    (fun u Iu ku Su gu => ?_)
  · rw [List.drop_zero] at e0
    exact e0
  obtain ⟨_, _, _, _, tu, xu⟩ := Su
  rw [selChunks_length] at xu
  refine WP.mono (storeAcc_ok K.M.n u Iu.scr hE) fun t ⟨a₃, O₃, g₃, r₃, w₃, _⟩ =>
    ⟨u, Iu, ku, gu, tu, fun c hc => by
      rw [a₃ c hc, xu (Nat.pos_iff_ne_zero.mp hL0) c hc, Nat.mul_div_cancel_left _ hL0], O₃, g₃, r₃, w₃⟩


/-! ## The woven program in two runs -/

theorem progs_cons_ne (p : Prog isa) : ∀ {l : List (Prog isa)}, l ≠ [] → progs (p :: l) = .seq p (progs l)
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

/-- `wprog_ok` in two runs: the operations' and the blocks' pieces leak the same from the states
`A` relates, which the runs' invariants at each piece give (`hA`). -/
theorem wprog_rel {F : Impl.Weierstrass.Mont.Modulus} {M : Mod} {base : Addr} {size m wk : Nat} [NeZero m]
    {Sl : Nat → Prop} (hL : Lay M size Sl) (hW : WkOk F M m size wk Sl) (hm : UnitMod m (2 ^ (64 * M.n)))
    (cs : List (List Instr)) (fin : List Instr) (xs : XReg → Prop) (S₁ S₂ : Nat → State → Prop) (Wall : List Nat)
    (hS1 : ∀ S : Nat → State → Prop, (S = S₁ ∨ S = S₂) → ∀ k (s t : State), S k s → Scr s base size →
      (∀ r, r ∉ [Reg.eax, .ecx, .edx] → t.gpr r = s.gpr r) →
      t.xmm = s.xmm → t.rd = s.rd → t.wr = s.wr → Frame (s.wr ++ [below (s.gpr .esp) (20 + Mont.mulDepth F)]) s.mem t.mem →
      Outs base (progW M wk Wall) s.mem t.mem → S k t)
    (hS2 : ∀ S : Nat → State → Prop, (S = S₁ ∨ S = S₂) → ∀ k (hk : k < cs.length) (s : State), S k s →
      Scr s base size → WP isa (.block (cs[k]'hk)) s fun t => S (k + 1) t ∧ XKeep [.ecx, .edx] xs s t)
    (A : State → State → Prop)
    (hA : ∀ k (V : List Nat) (E₁ E₂ : Nat → Fin m) (u v : State), Inv M base size m Sl V E₁ u (Mont.mulDepth F) → S₁ k u →
      Inv M base size m Sl V E₂ v (Mont.mulDepth F) → S₂ k v → A u v)
    (hch : ∀ k (hk : k < cs.length), RelCT isa A (.block (cs[k]'hk)) (fun _ _ => True))
    (hfin : RelCT isa A (.block fin) (fun _ _ => True)) :
    ∀ (ops : List FOp) (k : Nat) {V : List Nat} {E₁ E₂ : Nat → Fin m} {s₁ s₂ : State},
      k + ops.length = cs.length → Inv M base size m Sl V E₁ s₁ (Mont.mulDepth F) → S₁ k s₁ → Inv M base size m Sl V E₂ s₂ (Mont.mulDepth F) →
      S₂ k s₂ → (∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, Sl x) → (∀ op ∈ ops, op.out ∈ Wall) →
      readsOk ops V = true →
      (∀ op ∈ ops, scalarP (opCode F op) = true ∧ SpOk (opCode F op) (20 + Mont.mulDepth F) ∧
        RelCT isa A (opCode F op) (fun _ _ => True)) →
      (20 + Mont.mulDepth F) ≤ (s₁.gpr .esp).toNat → (20 + Mont.mulDepth F) ≤ (s₂.gpr .esp).toNat →
      RelCT isa (fun u v => u = s₁ ∧ v = s₂)
        (progs (TCombCfg.interleave (ops.map fun op => opCode F op) (cs.drop k) ++ ([.block fin] : List (Prog isa)))) (fun _ _ => True)
  | [], k, V, E₁, E₂, s₁, s₂, hk, I₁, T₁, I₂, T₂, _, _, _, _, _, _ => by
    simp only [List.length_nil, Nat.add_zero] at hk
    subst hk
    rw [List.drop_length]
    exact hfin.mono (fun u v ⟨e₁, e₂⟩ => by subst e₁; subst e₂; exact hA _ V E₁ E₂ _ _ I₁ T₁ I₂ T₂) fun _ _ h => h
  | op :: ops, k, V, E₁, E₂, s₁, s₂, hk, I₁, T₁, I₂, T₂, hSl, hWa, hR, hops, hlo₁, hlo₂ => by
    have hk' : k < cs.length := by simp only [List.length_cons] at hk; omega_using [hk]
    simp only [readsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hR
    rw [List.drop_eq_getElem_cons hk', List.map_cons, interleave_cons, List.cons_append, List.cons_append,
      progs_cons_ne _ (List.cons_ne_nil _ _), progs_cons_ne _ (by simp)]
    obtain ⟨sc₁, sp₁, ct₁⟩ := hops op (List.mem_cons_self ..)
    refine RelCT.seq ((ct₁.mono (P' := fun u v => u = s₁ ∧ v = s₂) (fun u v ⟨e₁, e₂⟩ => by subst e₁; subst e₂; exact hA _ V E₁ E₂ _ _ I₁ T₁ I₂ T₂)
      fun _ _ h => h).wp fun u v ⟨e₁, e₂⟩ => by
        subst e₁; subst e₂
        exact ⟨fcall_ok hL hW hm I₁ (hSl op (List.mem_cons_self ..)) hR.1 sc₁ sp₁ hlo₁,
          fcall_ok hL hW hm I₂ (hSl op (List.mem_cons_self ..)) hR.1 sc₁ sp₁ hlo₂⟩) ?_
    intro u₀ v₀ tu tv u₁ v₁ h e₁ e₂
    obtain ⟨_, ⟨⟨k₁, J₁⟩, g₁, x₁, f₁⟩, ⟨⟨k₂, J₂⟩, g₂, x₂, f₂⟩⟩ := h
    have hm₁ := k₁.mem.mono (progW_mono fun w hw => by
      rw [List.mem_singleton.mp hw]; exact hWa op (List.mem_cons_self ..))
    have hm₂ := k₂.mem.mono (progW_mono fun w hw => by
      rw [List.mem_singleton.mp hw]; exact hWa op (List.mem_cons_self ..))
    have U₁ := hS1 S₁ (.inl rfl) k s₁ u₀ T₁ (I₁.scr.mono (Nat.zero_le _)) g₁ x₁ k₁.rd k₁.wr f₁ hm₁
    have U₂ := hS1 S₂ (.inr rfl) k s₂ v₀ T₂ (I₂.scr.mono (Nat.zero_le _)) g₂ x₂ k₂.rd k₂.wr f₂ hm₂
    refine (RelCT.seq (Q := fun _ _ => True) (((hch k hk').mono (P' := fun u v => u = u₀ ∧ v = v₀) (fun u v ⟨e₁, e₂⟩ => by
        subst e₁; subst e₂; exact hA _ _ _ _ _ _ J₁ U₁ J₂ U₂) fun _ _ h => h).wp fun u v ⟨e₁, e₂⟩ => by
        subst e₁; subst e₂
        exact ⟨hS2 S₁ (.inl rfl) k hk' _ U₁ (J₁.scr.mono (Nat.zero_le _)), hS2 S₂ (.inr rfl) k hk' _ U₂ (J₂.scr.mono (Nat.zero_le _))⟩) ?_) _ _ _ _ _ _
      ⟨rfl, rfl⟩ e₁ e₂
    intro u v tu' tv' u' v' h' e₁' e₂'
    obtain ⟨_, ⟨W₁, y₁⟩, ⟨W₂, y₂⟩⟩ := h'
    have esp₁ : u.gpr .esp = s₁.gpr .esp := by rw [y₁.gpr _ (by decide), g₁ _ (by decide)]
    have esp₂ : v.gpr .esp = s₂.gpr .esp := by rw [y₂.gpr _ (by decide), g₂ _ (by decide)]
    exact wprog_rel hL hW hm cs fin xs S₁ S₂ Wall hS1 hS2 A hA hch hfin ops (k + 1)
      (by simp only [List.length_cons] at hk; omega_using [hk])
      (Inv.of_xkeep J₁ y₁) W₁ (Inv.of_xkeep J₂ y₂) W₂ (fun op' h => hSl op' (List.mem_cons_of_mem _ h))
      (fun op' h => hWa op' (List.mem_cons_of_mem _ h)) hR.2 (fun op' h => hops op' (List.mem_cons_of_mem _ h))
      (by rw [esp₁]; exact hlo₁) (by rw [esp₂]; exact hlo₂) _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁' e₂'

/-- `wsel_ok` in two runs, from the states `A` relates wherever both runs keep what the selection
keeps (`hAg`). -/
theorem wsel_rel {F : Impl.Weierstrass.Mont.Modulus} {M : Mod} {base : Addr} {size m wk : Nat} [NeZero m]
    {Sl : Nat → Prop} (hL : Lay M size Sl) (hW : WkOk F M m size wk Sl) (hm : UnitMod m (2 ^ (64 * M.n)))
    (K : TCombCfg) (hn : K.M.n ≤ 6) (hH : K.H < 2 ^ 31) {tslot : Nat} (ht : tslot + 4 ≤ size)
    {ops : List FOp} {Wall : List Nat} (hout : ∀ op ∈ ops, op.out ∈ Wall)
    (htW : ∀ w ∈ progW M wk Wall, tslot + 4 ≤ w.1 ∨ w.1 + w.2 ≤ tslot)
    {V : List Nat} {E₁ E₂ : Nat → Fin m} {s₁ s₂ : State} (hI₁ : Inv M base size m Sl V E₁ s₁ (Mont.mulDepth F))
    (hI₂ : Inv M base size m Sl V E₂ s₂ (Mont.mulDepth F))
    (hSl : ∀ op ∈ ops, ∀ x ∈ op.out :: op.ins, Sl x) (hR : readsOk ops V = true)
    (A : State → State → Prop)
    (hops : ∀ op ∈ ops, scalarP (opCode F op) = true ∧ SpOk (opCode F op) (20 + Mont.mulDepth F) ∧
      RelCT isa A (opCode F op) (fun _ _ => True))
    (hlo₁ : (20 + Mont.mulDepth F) ≤ (s₁.gpr .esp).toNat) (hlo₂ : (20 + Mont.mulDepth F) ≤ (s₂.gpr .esp).toNat)
    {Tb : Addr} {wsb : List (BitVec 64)} (tb₁ : TblMem s₁ Tb wsb) (tb₂ : TblMem s₂ Tb wsb)
    (hap₁ : ∀ r ∈ s₁.wr ++ [below (s₁.gpr .esp) (20 + Mont.mulDepth F)], Region.Disjoint ⟨Tb, 8 * wsb.length⟩ r)
    (hap₂ : ∀ r ∈ s₂.wr ++ [below (s₂.gpr .esp) (20 + Mont.mulDepth F)], Region.Disjoint ⟨Tb, 8 * wsb.length⟩ r)
    {R : Nat} (hRow : R + 16 * K.M.n * K.H ≤ 8 * wsb.length)
    (hT₁ : (s₁.mem.readW (off base tslot) 32).setWidth 64 = Tb + BitVec.ofNat 64 R)
    (hT₂ : (s₂.mem.readW (off base tslot) 32).setWidth 64 = Tb + BitVec.ofNat 64 R)
    {a₁ a₂ : Nat} (h8₁ : s₁.gpr .ebx = BitVec.ofNat 32 a₁) (h8₂ : s₂.gpr .ebx = BitVec.ofNat 32 a₂)
    (ha₁ : a₁ < 2 ^ 31) (ha₂ : a₂ < 2 ^ 31)
    (hAg : ∀ k u v, SelS K base M wk Wall Tb wsb R a₁ ops.length s₁ k u → Scr u base size (Mont.mulDepth F) →
      SelS K base M wk Wall Tb wsb R a₂ ops.length s₂ k v → Scr v base size (Mont.mulDepth F) → A u v)
    (hch : ∀ k (hk : k < (K.selChunks tslot ops.length).length),
      RelCT isa A (.block ((K.selChunks tslot ops.length)[k]'hk)) (fun _ _ => True))
    (hfin : RelCT isa A (.block K.selStores) (fun _ _ => True)) :
    RelCT isa (fun u v => u = s₁ ∧ v = s₂)
      (progs (TCombCfg.interleave (ops.map fun op => opCode F op) (K.selChunks tslot ops.length) ++
        ([.block K.selStores] : List (Prog isa)))) (fun _ _ => True) := by
  have e := wprog_rel hL hW hm (K.selChunks tslot ops.length) K.selStores (selX K)
    (SelS K base M wk Wall Tb wsb R a₁ ops.length s₁) (SelS K base M wk Wall Tb wsb R a₂ ops.length s₂) Wall
    (fun S hS => by
      rcases hS with rfl | rfl
      · exact fun _ _ _ => selS_call hap₁
      · exact fun _ _ _ => selS_call hap₂)
    (fun S hS => by
      rcases hS with rfl | rfl
      · exact fun _ hk _ => selS_chunk hn hH ht htW tb₁ hRow hT₁ h8₁ ha₁ hk
      · exact fun _ hk _ => selS_chunk hn hH ht htW tb₂ hRow hT₂ h8₂ ha₂ hk)
    A (fun k _ _ _ u v Iu Su Iv Sv => hAg k u v Su Iu.scr Sv Iv.scr) hch hfin ops 0
    (by rw [selChunks_length, Nat.zero_add]) hI₁ ⟨fun _ _ => rfl, rfl, rfl, Outs.refl _ _ _, tb₁, fun h => absurd rfl h⟩
    hI₂ ⟨fun _ _ => rfl, rfl, rfl, Outs.refl _ _ _, tb₂, fun h => absurd rfl h⟩ hSl hout hR hops hlo₁ hlo₂
  rw [List.drop_zero] at e
  exact e

/-- The field's calls write no XMM register when its functions write none. -/
theorem scalarP_opCode {F : Impl.Weierstrass.Mont.Modulus} (hm : scalarP (Mont.mulFn F.k F.m) = true)
    (ha : scalarP (Mont.addFn F.k F.m) = true) (hs : scalarP (Mont.subFn F.k F.m) = true) :
    ∀ op, scalarP (opCode F op) = true
  | .mul .. => by simp [opCode, opCodeOf, Mont.callOp, scalarP, scalarI, hm]
  | .add .. => by simp [opCode, opCodeOf, Mont.callOp, scalarP, scalarI, ha]
  | .sub .. => by simp [opCode, opCodeOf, Mont.callOp, scalarP, scalarI, hs]

/-! ## The stack of the woven calls -/

theorem progs_spOk {n : Nat} : ∀ {l : List (Prog isa)}, SpOk (progs l) n → ∀ p ∈ l, SpOk p n
  | [], _, _, hp => absurd hp List.not_mem_nil
  | [q], h, p, hp => by rw [List.mem_singleton.mp hp]; exact h
  | q :: q' :: l, h, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact SpOk.left h
    · exact progs_spOk (l := q' :: l) (SpOk.right h) p hp

theorem mem_interleave {p : Prog isa} : ∀ {ps : List (Prog isa)} {cs : List (List Instr)}, p ∈ ps →
    p ∈ TCombCfg.interleave ps cs
  | _ :: _, [], hp => hp
  | q :: ps, c :: cs, hp => by
    rw [interleave_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_interleave hp))

/-- The calls of the woven addition use its stack. -/
theorem wMadd_spOk (K : TCombCfg) (tslot : Nat) {n : Nat} (h : SpOk (K.wMadd tslot) n) :
    ∀ op ∈ maddZIP K.S K.A K.E K.D.x, SpOk (opCode K.F op) n := fun _ hop =>
  progs_spOk h _ (List.mem_append_left _ (mem_interleave (List.mem_map_of_mem (f := fun op => fprog K.F [op]) hop)))

/-! ## The addition woven with the next selection -/

open VG.Proof.Weierstrass.X86.TCombH VG.Proof.Weierstrass.X86.TCombB VG.Proof.Weierstrass.X86.TCombS
open Spec.Weierstrass

section
variable {K : TCombCfg} {C : Curve} {base : Addr} {size : Nat}

/-- `zmadd_ok` for the addition woven with the selection pass of the entry of magnitude
`ebx = a` from the row `R` bytes into the tables, whose address is at `tslot`: the entry's `x`
and `y` then in `E`'s, the registers but `eax`, `ecx` and `edx` and the tables kept. -/
theorem wmadd_ok (hL : TCombLay K size) (hC : Law C) (hunit : UnitMod C.p (2 ^ (64 * K.M.n))) (hp1 : 0 < C.p)
    (hfn : K.F.k = K.M.n ∧ K.F.m = C.p ∧ Mont.FnOk K.F) {s₀ s : State} {j : Nat}
    (hM : ModOkW K.M size C.p s₀.mem base) (I : HPre K base size s₀ j s) {A : Point C} {Q : Prop}
    (hlt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x, K.E.x, K.E.y], wordsVal s.mem base x K.M.n < C.p)
    (hv : Q → ZA K C base s A ∧ onCurve C A = true ∧
      onCurve C (.affine (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y)) = true ∧
      A ≠ .infinity ∧ A ≠ .affine (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y))
    (hn6 : K.M.n ≤ 6)
    (hops : ∀ op ∈ maddZIP K.S K.A K.E K.D.x, scalarP (opCode K.F op) = true) {tslot : Nat}
    (hspm : SpOk (K.wMadd tslot) (20 + Mont.mulDepth K.F)) (hlo : (20 + Mont.mulDepth K.F) ≤ (s.gpr .esp).toNat) (ht : tslot + 4 ≤ size)
    (htW : ∀ w ∈ progW K.M K.wk (zW K.S K.A K.D.x), tslot + 4 ≤ w.1 ∨ w.1 + w.2 ≤ tslot)
    {Tb : Addr} {wsb : List (BitVec 64)} (tb : TblMem s Tb wsb)
    (hap : ∀ r ∈ s.wr ++ [below (s.gpr .esp) (20 + Mont.mulDepth K.F)], Region.Disjoint ⟨Tb, 8 * wsb.length⟩ r)
    {R : Nat} (hRow : R + 16 * K.M.n * K.H ≤ 8 * wsb.length)
    (hT : (s.mem.readW (off base tslot) 32).setWidth 64 = Tb + BitVec.ofNat 64 R)
    (htout : ∀ i < wsb.length, ∀ b < 8, size ≤ ofs base (Tb + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b))
    {a : Nat} (h8 : s.gpr .ebx = BitVec.ofNat 32 a) (ha : a < 2 ^ 31) :
    WP isa (K.wMadd tslot) s fun t => HPre K base size s₀ j t ∧
      (∀ r, r ∉ [Reg.eax, .ecx, .edx] → t.gpr r = s.gpr r) ∧ TblMem t Tb wsb ∧
      Unch base (progW K.M K.wk (zW K.S K.A K.D.x) ++ [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n)]) s.mem t.mem ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal t.mem base x K.M.n < C.p) ∧
      (Q → ZA K C base t
        (Spec.Weierstrass.add A (.affine (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y)))) ∧
      (∀ c < K.M.n, t.mem.readW (off base (K.E.x + 16 * c)) 128 =
        accVal s.mem (Tb + BitVec.ofNat 64 R) K.M.n a K.H c) := by
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp1]⟩
  have hw := hL.w
  have hsz := hL.sz
  have hnw := I.scr.nowrap
  have hexy := hL.exy
  have hHle : K.H ≤ 128 := by
    unfold TCombCfg.H; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show K.w - 1 ≤ 7 by omega_using [hw]))
      (by decide)
  have hEy : K.E.y + 8 * K.M.n ≤ size := hL.comb.lay.le _ (by tcomb_mem)
  obtain hV : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x, K.E.x, K.E.y], x ∈ combSlots K.toComb := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem
  obtain I₀ : Inv K.M base size C.p (· ∈ combSlots K.toComb) [K.A.x, K.A.y, K.A.z, K.D.x, K.E.x, K.E.y]
      (tmv C K.M.n base s) s (Mont.mulDepth K.F) := ⟨I.scr, I.mod hL hM, hV, hlt, fun _ _ => rfl⟩
  have hsl := maddZIP_slots K.S K.A K.E K.D.x
  show WP isa (progs (TCombCfg.interleave ((maddZIP K.S K.A K.E K.D.x).map fun op => opCode K.F op)
    (K.selChunks tslot (maddZIP K.S K.A K.E K.D.x).length) ++ [.block K.selStores])) s _
  refine WP.mono (wsel_ok hL.comb.lay (hL.wkOk hfn) hunit K hn6 (by omega_using [hHle]) ht (ops := maddZIP K.S K.A K.E K.D.x) (Nat.zero_lt_succ _)
    (maddZIP_out K.S K.A K.E K.D.x) htW I₀ (fun op hop x hx => by
      rcases hsl op hop x hx with h | h
      · exact combWs_slots _ x (zW_ws x h)
      · exact hV x (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
          rcases h with h | h | h | h | h | h <;> simp [h]))
    (maddZIP_reads K.S K.A K.E K.D.x) (fun op hop => ⟨hops op hop, wMadd_spOk K tslot hspm op hop⟩) hlo tb hap hRow hT h8 ha (by omega_using [hexy, hEy]))
    fun t ⟨u, Iu, ku, gu, tu, au, Ou, gt, rt, wt⟩ => ?_
  obtain k' : ProgKeep K.M base K.wk (zW K.S K.A K.D.x) s u := ku.mono fun w hw => by
    obtain ⟨op, hop, rfl⟩ := List.mem_map.mp hw
    exact maddZIP_out K.S K.A K.E K.D.x op hop
  obtain Uu : Unch base [(K.E.x, 8 * K.M.n), (K.E.y, 8 * K.M.n)] u.mem t.mem := by
    rw [hexy]; exact Unch.split (by rw [show 2 * (8 * K.M.n) = 16 * K.M.n by omega_using []]; exact Ou.unch)
  obtain Pu : HPre K base size s₀ j u := ⟨k'.scr I.scr, by rw [k'.gpr _ esi_not_clob]; exact I.esi,
    I.keep.trans (Keeps.mono ⟨k'.gpr, k'.rd, k'.wr⟩ clob_powClob),
    (I.unch.trans (k'.unch.mono (progW_combWx' zW_ws))).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw <;> exact hw⟩
  obtain Pt : HPre K base size s₀ j t := ⟨Pu.scr.of_eq (by rw [gt]) (by rw [gt]) wt, by rw [gt]; exact Pu.esi,
    Pu.keep.trans ⟨fun r _ => by rw [gt], rt, wt⟩,
    (Pu.unch.trans Uu).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact hw
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨_, by tcomb_mem, rfl⟩))⟩
  obtain ev : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal t.mem base x K.M.n = wordsVal u.mem base x K.M.n :=
    fun x hx => by
      obtain ⟨hxw, hxn⟩ := en_apart hL hx
      have hxl : x + 8 * K.M.n ≤ size := hL.comb.lay.le x (combWs_slots _ x hxw)
      refine Uu.wordsVal (fun w hw => ?_) (by omega_using [hxl, hsz])
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hL.comb.apart₂ hxw (by tcomb_mem) (hxn _ (by simp))
      · exact hL.comb.apart₂ hxw (by tcomb_mem) (hxn _ (by simp))
  obtain hva : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x],
      x ∈ validAfter (maddZIP K.S K.A K.E K.D.x) [K.A.x, K.A.y, K.A.z, K.D.x, K.E.x, K.E.y] := by
    intro x hx
    rw [mem_validAfter]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    exact .inl (by rcases hx with rfl | rfl | rfl | rfl <;> simp)
  obtain vt : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal t.mem base x K.M.n < C.p ∧
      tmv C K.M.n base t x = runOps (maddZIP K.S K.A K.E K.D.x) (tmv C K.M.n base s) x := fun x hx =>
    ⟨by rw [ev x hx]; exact Iu.lt x (hva x hx),
      by show toM _ _ _ = _; rw [ev x hx]; exact Iu.val x (hva x hx)⟩
  obtain ⟨l0, e0⟩ := vt K.A.x (by simp)
  obtain ⟨l1, e1⟩ := vt K.A.y (by simp)
  obtain ⟨l2, e2⟩ := vt K.A.z (by simp)
  obtain ⟨l3, e3⟩ := vt K.D.x (by simp)
  obtain bnd : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal t.mem base x K.M.n < C.p := fun x hx => (vt x hx).1
  refine ⟨Pt, fun r hr => by rw [gt, gu r hr], tu.of_unch (by rw [rt, wt]) Uu (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact Nat.le_trans (by omega_using [hexy]) hEy
      · exact hEy) htout, k'.unch.trans Uu, bnd, fun hq => ⟨bnd, ?_⟩, au⟩
  obtain ⟨za, hA, hE, hA0, hne⟩ := hv hq
  have hd := (zNodup hL).1
  have hr := maddZIP_run K.S K.A K.E K.D.x (tmv C K.M.n base s) (by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      and_true] at hd ⊢
    nd_ne hd)
  rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hr
  obtain ⟨vx, vy, vz, vzz⟩ := hr
  rw [e0, e1, e2, e3, vx, vy, vz, vzz]
  exact InvZ.maddAny hC hA hE za.2 hA0 hne

/-- The woven addition in two runs (`wsel_rel`), from the states `A` relates wherever both runs
keep what the selection keeps. -/
theorem wmadd_rel (hL : TCombLay K size) (hunit : UnitMod C.p (2 ^ (64 * K.M.n)))
    (hfn : K.F.k = K.M.n ∧ K.F.m = C.p ∧ Mont.FnOk K.F) {s₀₁ s₀₂ s₁ s₂ : State} {j : Nat}
    (hM₁ : ModOkW K.M size C.p s₀₁.mem base) (hM₂ : ModOkW K.M size C.p s₀₂.mem base)
    (I₁ : HPre K base size s₀₁ j s₁) (I₂ : HPre K base size s₀₂ j s₂)
    (hlt₁ : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x, K.E.x, K.E.y], wordsVal s₁.mem base x K.M.n < C.p)
    (hlt₂ : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x, K.E.x, K.E.y], wordsVal s₂.mem base x K.M.n < C.p)
    (hn6 : K.M.n ≤ 6) (hops : ∀ op ∈ maddZIP K.S K.A K.E K.D.x, scalarP (opCode K.F op) = true) {tslot : Nat}
    (hspm : SpOk (K.wMadd tslot) (20 + Mont.mulDepth K.F)) (hlo₁ : (20 + Mont.mulDepth K.F) ≤ (s₁.gpr .esp).toNat) (hlo₂ : (20 + Mont.mulDepth K.F) ≤ (s₂.gpr .esp).toNat)
    (ht : tslot + 4 ≤ size) (htW : ∀ w ∈ progW K.M K.wk (zW K.S K.A K.D.x), tslot + 4 ≤ w.1 ∨ w.1 + w.2 ≤ tslot)
    {Tb : Addr} {wsb : List (BitVec 64)} (tb₁ : TblMem s₁ Tb wsb) (tb₂ : TblMem s₂ Tb wsb)
    (hap₁ : ∀ r ∈ s₁.wr ++ [below (s₁.gpr .esp) (20 + Mont.mulDepth K.F)], Region.Disjoint ⟨Tb, 8 * wsb.length⟩ r)
    (hap₂ : ∀ r ∈ s₂.wr ++ [below (s₂.gpr .esp) (20 + Mont.mulDepth K.F)], Region.Disjoint ⟨Tb, 8 * wsb.length⟩ r)
    {R : Nat} (hRow : R + 16 * K.M.n * K.H ≤ 8 * wsb.length)
    (hT₁ : (s₁.mem.readW (off base tslot) 32).setWidth 64 = Tb + BitVec.ofNat 64 R)
    (hT₂ : (s₂.mem.readW (off base tslot) 32).setWidth 64 = Tb + BitVec.ofNat 64 R)
    {a₁ a₂ : Nat} (h8₁ : s₁.gpr .ebx = BitVec.ofNat 32 a₁) (h8₂ : s₂.gpr .ebx = BitVec.ofNat 32 a₂)
    (ha₁ : a₁ < 2 ^ 31) (ha₂ : a₂ < 2 ^ 31) (A : State → State → Prop)
    (hAg : ∀ k u v, SelS K base K.M K.wk (zW K.S K.A K.D.x) Tb wsb R a₁ 17 s₁ k u → Scr u base size (Mont.mulDepth K.F) →
      SelS K base K.M K.wk (zW K.S K.A K.D.x) Tb wsb R a₂ 17 s₂ k v → Scr v base size (Mont.mulDepth K.F) → A u v)
    (hrel : ∀ op ∈ maddZIP K.S K.A K.E K.D.x, RelCT isa A (opCode K.F op) (fun _ _ => True))
    (hch : ∀ k (hk : k < (K.selChunks tslot 17).length),
      RelCT isa A (.block ((K.selChunks tslot 17)[k]'hk)) (fun _ _ => True))
    (hfin : RelCT isa A (.block K.selStores) (fun _ _ => True)) :
    RelCT isa (fun u v => u = s₁ ∧ v = s₂) (K.wMadd tslot) (fun _ _ => True) := by
  have hw := hL.w
  have hHle : K.H ≤ 128 := by
    unfold TCombCfg.H; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show K.w - 1 ≤ 7 by omega_using [hw]))
      (by decide)
  obtain hV : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x, K.E.x, K.E.y], x ∈ combSlots K.toComb := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> tcomb_mem
  have hsl := maddZIP_slots K.S K.A K.E K.D.x
  show RelCT isa _ (progs (TCombCfg.interleave ((maddZIP K.S K.A K.E K.D.x).map fun op => opCode K.F op)
    (K.selChunks tslot (maddZIP K.S K.A K.E K.D.x).length) ++ [.block K.selStores])) _
  exact wsel_rel hL.comb.lay (hL.wkOk hfn) hunit K hn6 (by omega_using [hHle]) ht
    (maddZIP_out K.S K.A K.E K.D.x) htW
    (E₁ := tmv C K.M.n base s₁) (E₂ := tmv C K.M.n base s₂)
    ⟨I₁.scr, I₁.mod hL hM₁, hV, hlt₁, fun _ _ => rfl⟩ ⟨I₂.scr, I₂.mod hL hM₂, hV, hlt₂, fun _ _ => rfl⟩
    (fun op hop x hx => by
      rcases hsl op hop x hx with h | h
      · exact combWs_slots _ x (zW_ws x h)
      · exact hV x (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
          rcases h with h | h | h | h | h | h <;> simp [h]))
    (maddZIP_reads K.S K.A K.E K.D.x) A
    (fun op hop => ⟨hops op hop, wMadd_spOk K tslot hspm op hop, hrel op hop⟩) hlo₁ hlo₂ tb₁ tb₂ hap₁ hap₂ hRow
    hT₁ hT₂ h8₁ h8₂ ha₁ ha₂ hAg hch hfin

end


/-! ## The rest of a woven entry -/

/-- The signed entry of comb `c` in round `i` (`esi = c + 2²² i`) after the selection pass
stored its pieces in `E`'s `x` and `y` (the woven step's selection, `hacc`): `y = R` and `Z`
(`selOne`), then `y = -y` for a clear top tooth, which gives `EPost`, then `rest`. -/
theorem wtail_ok {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size B st nc i c : Nat} {T : Addr}
    {tbl : List (List (Nat × Nat))} (hH : HLay K size st nc) (hC : Law C)
    (hV : HVals K C P st nc tbl) (hpn : C.p < 2 ^ (64 * K.M.n)) {s : State} (hs : Scr s base size (Mont.mulDepth K.F))
    (hM : ModOkW K.M size C.p s.mem base) (hi : i < st) (hc : c < nc)
    (hx : s.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr c i))
    (hbits : ∀ t < K.kbytes, s.mem (off base (K.bits + t)) = if B.testBit t then 1 else 0)
    (hz : wordsVal s.mem base K.zero K.M.n = 0)
    (hTM : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p tbl))
    (h8 : s.gpr .ebx = BitVec.ofNat 32 (hIdx B K.w st c i + 1))
    (hacc : ∀ d < K.M.n, s.mem.readW (off base (K.E.x + 16 * d)) 128 =
      accVal s.mem (T + BitVec.ofNat 64 (c * K.tblBytes)) K.M.n (hIdx B K.w st c i + 1) K.H d)
    {rest : Prog isa} {Q : State → Prop}
    (hrest : ∀ t, EPost K C P base size (hDig B K.w st c i) s t → tmv C K.M.n base t K.E.z = 1 →
      WP isa rest t Q) :
    WP isa (.seq (.block K.selOne) <| .seq (Mont.subCall K.F K.neg K.zero K.E.y) <|
      .seq (.block (K.hsignMask st)) <| .seq (.block (sel (2 * K.M.n) K.E.y K.E.y K.neg)) rest) s Q := by
  have hL := hH.lay.elay
  have hw2 := hH.w2
  have hkb : K.w * st * nc ≤ K.kbytes := Nat.le_of_eq hH.kbytes.symm
  have hnc8 := hH.nc8
  have htlen := hV.hamb.len
  have hlenH := hV.hamb.lenH
  have hunit := hV.unit
  have hone_lt := hV.one_lt
  have hone := hV.one
  have hfn := hV.fn
  have hQ := hDig_pt hV.hamb (by omega_arith) hc B i
  have hn := hs.nowrap
  have hsz := hL.sz
  have hw := hL.w
  have hnn := hL.n
  have hbits' := hL.bits
  have hc8 : c < 256 := by omega_arith
  have hi10 : i < 1024 := by have := hH.st10; omega_arith
  have hHle : K.H ≤ 128 := by
    unfold TCombCfg.H; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show K.w - 1 ≤ 7 by omega_using [hw]))
      (by decide)
  have hle : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have htmp : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ K.M.tmp ∨ K.M.tmp + 8 * K.M.n ≤ x :=
    fun x hx => hL.comb.lay.tmp x hx
  have hmo : ∀ x, x ∈ combSlots K.toComb → x + 8 * K.M.n ≤ K.M.mo ∨ K.M.mo + 8 * K.M.n ≤ x :=
    fun x hx => hL.comb.lay.mo x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  have ap : ∀ {x y : Nat}, x ∈ combWs K.toComb → y ∈ combWs K.toComb → x ≠ y →
      x + 8 * K.M.n ≤ y ∨ y + 8 * K.M.n ≤ x := fun hx hy h => hL.comb.apart₂ hx hy h
  have hexy := hL.exy
  have hEx := hle K.E.x (by tcomb_mem)
  have hEy := hle K.E.y (by tcomb_mem)
  have hEz := hle K.E.z (by tcomb_mem)
  have hneg := hle K.neg (by tcomb_mem)
  have hzl := hle K.zero (by tcomb_mem)
  have hbN : K.bits + K.w * st * nc ≤ size := by omega_using [hbits', hkb]
  have hws : K.w * st < 2 ^ 32 := by
    have := Nat.mul_le_mul (show K.w ≤ 8 by omega_arith) (show st ≤ 1023 from hH.st10); omega_arith
  have hidx := hIdx_lt B K.w st c i
  have hmag : hIdx B K.w st c i + 1 ≤ K.H := hidx
  have h0x := combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb])
    (K.E.x, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb])
  have h0y := combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb])
    (K.E.y, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb])
  have h0z := combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb])
    (K.E.z, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb])
  dsimp only [TCombCfg.toComb] at h0x h0y h0z
  have hxz : K.E.x + 16 * K.M.n ≤ K.E.z ∨ K.E.z + 8 * K.M.n ≤ K.E.x := by
    have := ap (x := K.E.x) (y := K.E.z) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)
    have := ap (x := K.E.y) (y := K.E.z) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); omega_arith
  -- `selOne`.
  refine WP.seq (WP.mono (selOne_ok K hs (a := hIdx B K.w st c i + 1) (by omega_using [hHle, hmag]) h8 hEy hEz hzl
    (by omega_using [hexy, hxz]) (by omega_using [hexy, h0x, h0y]) h0z (Nat.lt_trans hone_lt hpn) hz)
    fun s₂ ⟨ey, ez, k₂, U₂⟩ => ?_)
  have W := accVal_word hacc
  have hxw : ∀ d < K.M.n, word s₂.mem base (K.E.x + 8 * d) = word s.mem base (K.E.x + 8 * d) := fun d hd =>
    U₂.word (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> dsimp only <;> omega_arith) (by omega_using [hexy, hEy, hn, hd])
  have h1 : 1 ≤ hIdx B K.w st c i + 1 := Nat.le_add_left 1 _
  have hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hone_lt
  have hlt := hV.hamb.lt c hc (hIdx B K.w st c i) hidx
  have hent := tbl_entry hTM htlen hlenH hc hidx
    (Nat.lt_trans (Nat.mod_lt _ hp0) hpn) (Nat.lt_trans (Nat.mod_lt _ hp0) hpn)
  rw [← TCombCfg.H, ← TCombCfg.tblBytes] at hent
  have ex₂ : wordsVal s₂.mem base K.E.x K.M.n = (combAt tbl c (hIdx B K.w st c i)).1 * 2 ^ (64 * K.M.n) % C.p := by
    rw [← hent.1]
    exact wordsVal_congr₂ _ _ _ fun d hd => by
      rw [hxw d hd, W d (by omega_using [hd]), ite_eq_left ⟨h1, hmag⟩, Nat.add_sub_cancel]
  have ey₂ : wordsVal s₂.mem base K.E.y K.M.n = (combAt tbl c (hIdx B K.w st c i)).2 * 2 ^ (64 * K.M.n) % C.p := by
    rw [ey, ite_eq_right (by omega_using []), ← hent.2]
    exact wordsVal_congr₂ _ _ _ fun d hd => by
      rw [hexy, show K.E.x + 8 * K.M.n + 8 * d = K.E.x + 8 * (K.M.n + d) by omega_using [],
        W _ (by omega_using [hd]), ite_eq_left ⟨h1, hmag⟩, Nat.add_sub_cancel]
      rw [show 16 * K.M.n * hIdx B K.w st c i + 8 * (K.M.n + d) =
        16 * K.M.n * hIdx B K.w st c i + 8 * K.M.n + 8 * d by omega_using []]
  have ez₂ : wordsVal s₂.mem base K.E.z K.M.n = K.one := by rw [ez, ite_eq_right (by omega_using [])]
  have hs₂ := hs.of_keeps k₂ (by decide)
  have hmoE : ∀ w ∈ [(K.E.y, 8 * K.M.n), (K.E.z, 8 * K.M.n)],
      K.M.mo + 8 * K.M.n ≤ w.1 ∨ w.1 + w.2 ≤ K.M.mo := fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · have := hmo K.E.y (by tcomb_mem); dsimp only; omega_using [this]
    · have := hmo K.E.z (by tcomb_mem); dsimp only; omega_using [this]
  have hM₂ : ModOkW K.M size C.p s₂.mem base := hM.unch U₂ hmoE (by omega_using [hn])
  have hz₂ : wordsVal s₂.mem base K.zero K.M.n = 0 := by
    have hzW := combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb])
    rw [U₂.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;>
        exact hzW _ (by simp [combW, combWs, TCombCfg.toComb])) (by omega_using [hsz, hzl]), hz]
  have hEy₂ : wordsVal s₂.mem base K.E.y K.M.n < C.p := by rw [ey₂]; exact Nat.mod_lt _ hp0
  refine WP.seq (WP.mono (subC_ok (hL.wkOk hfn).toCallCfg hs₂ (o := K.neg) (a := K.zero) (b := K.E.y)
    (hL.wsl _ (by tcomb_mem)) (hL.wsl _ (by tcomb_mem)) (hL.wsl _ (by tcomb_mem))
    (by rw [hz₂]; exact hp0) hEy₂) fun s₃ ⟨k₃, e₃⟩ => ?_)
  have hs₃ : Scr s₃ base size _ := k₃.scr hs₂
  have U₃ := k₃.unch
  have hwkx := hL.wsl K.E.x (by tcomb_mem)
  have hwky := hL.wsl K.E.y (by tcomb_mem)
  have hwkz := hL.wsl K.E.z (by tcomb_mem)
  have hwkbits := hL.wk_bits
  have hx₃ : s₃.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr c i) := by
    rw [k₃.gpr _ esi_not_clob, k₂.1 _ (by decide), hx]
  have hbits₃ : ∀ t < K.w * st * nc, s₃.mem (off base (K.bits + t)) = if B.testBit t then 1 else 0 := by
    intro t ht
    have ht' : t < K.kbytes := by omega_using [ht, hkb]
    have hbw := hL.bits_w
    rw [U₃.byte (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · have := hbw (K.neg, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [ht', this]
        · have := hbw (K.M.tmp, 8 * K.M.n) (by simp [combW, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [ht', this]
        · dsimp only; omega_using [hwkbits, ht']
        · dsimp only [Mont.outW]; omega_using [hsz, hbits', ht']) (by omega_using [hsz, hbits', ht']),
      U₂.byte (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · have := hbw (K.E.y, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [ht', this]
        · have := hbw (K.E.z, 8 * K.M.n) (by simp [combW, combWs, TCombCfg.toComb]); dsimp only at this ⊢
          omega_using [ht', this]) (by omega_using [hsz, hbits', ht'])]
    exact hbits t ht'
  refine WP.seq (WP.mono (hsignMask_ok K hs₃ (B := B) (by omega_arith) hws hi hc hbN hc8 hi10 hx₃ hbits₃)
    fun s₄ ⟨x₄, k₄⟩ => ?_)
  have hs₄ := hs₃.of_keeps k₄.keeps (by decide)
  refine WP.seq (WP.mono (selWords_ok hs₄ (!hTop B K.w st c i) x₄ (o := K.E.y)
    (a := K.E.y) (b := K.neg) hEy hEy hneg (Or.inl (Nat.le_refl _))
      (by have := ap (x := K.E.y) (y := K.neg) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); omega_using [this]))
    fun s₅ ⟨e₅, k₅, O₅⟩ => ?_)
  -- The values.
  have m₄ : s₄.mem = s₃.mem := k₄.2.1
  have vz : wordsVal s₅.mem base K.E.z K.M.n = wordsVal s₂.mem base K.E.z K.M.n := by
    rw [O₅.wordsVal (ap (x := K.E.z) (y := K.E.y) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)) (by omega_using [hsz, hEz]), m₄, U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · have := ap (x := K.E.z) (y := K.neg) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); dsimp only; omega_using [this]
      · have := htmp K.E.z (by tcomb_mem); dsimp only; omega_using [this]
      · dsimp only; omega_using [hwkz]
      · dsimp only [Mont.outW]; omega_using [hsz, hEz]) (by omega_using [hsz, hEz])]
  have vx : wordsVal s₅.mem base K.E.x K.M.n = wordsVal s₂.mem base K.E.x K.M.n := by
    rw [O₅.wordsVal (ap (x := K.E.x) (y := K.E.y) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)) (by omega_using [hsz, hEx]), m₄, U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · have := ap (x := K.E.x) (y := K.neg) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); dsimp only; omega_using [this]
      · have := htmp K.E.x (by tcomb_mem); dsimp only; omega_using [this]
      · dsimp only; omega_using [hwkx]
      · dsimp only [Mont.outW]; omega_using [hsz, hEx]) (by omega_using [hsz, hEx])]
  have vy₃ : wordsVal s₃.mem base K.E.y K.M.n = wordsVal s₂.mem base K.E.y K.M.n :=
    U₃.wordsVal (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · have := ap (x := K.E.y) (y := K.neg) (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd); dsimp only; omega_using [this]
      · have := htmp K.E.y (by tcomb_mem); dsimp only; omega_using [this]
      · dsimp only; omega_using [hwky]
      · dsimp only [Mont.outW]; omega_using [hsz, hEy]) (by omega_using [hsz, hEy])
  have vy : wordsVal s₅.mem base K.E.y K.M.n = if (!hTop B K.w st c i) then
      (0 + C.p - wordsVal s₂.mem base K.E.y K.M.n) % C.p else wordsVal s₂.mem base K.E.y K.M.n := by
    rw [e₅, m₄, e₃, hz₂, vy₃]
  -- The point the selected entry represents.
  have hR : Rep C (tmv C K.M.n base s₂ K.E.x) (tmv C K.M.n base s₂ K.E.y) (tmv C K.M.n base s₂ K.E.z)
      (ptN C (combAt tbl c (hIdx B K.w st c i))) := by
    show Rep C (toM _ _ _) (toM _ _ _) (toM _ _ _) _
    rw [ex₂, ey₂, ez₂, toM_mont hunit, toM_mont hunit, hone]
    exact rep_affine' hC _ _
  have hcl : ∀ r ∈ [Reg.eax, .ecx, .edx, .ebx], r ∈ clob := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp [clob]
    · simp [clob]
    · simp [clob]
    · simp [clob]
  refine hrest s₅ ⟨hs₄.of_keeps k₅ (by decide), ?_, ?_, ?_, ?_⟩ (by show toM _ _ _ = 1; rw [vz, ez₂, hone])
  · exact (((k₂.mono fun r hr => hcl r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h | h <;> simp [h])).trans
      ⟨k₃.gpr, k₃.rd, k₃.wr⟩).trans ((CKeeps.regs k₄).mono fun r hr => hcl r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h | h <;> simp [h]))).trans
      (k₅.mono fun r hr => hcl r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h <;> simp [h]))
  · refine ((U₂.trans (U₃.trans (m₄ ▸ O₅.unch))).mono ?_)
    intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hw ⊢
    (repeat' (obtain rfl | hw := hw)) <;> simp only [true_or, or_true]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [vx, ex₂]; exact Nat.mod_lt _ hp0
    · rw [vy]; split
      · exact Nat.mod_lt _ hp0
      · exact hEy₂
    · rw [vz, ez₂]; exact hone_lt
  · have ex : tmv C K.M.n base s₅ K.E.x = tmv C K.M.n base s₂ K.E.x := by
      show toM _ _ _ = toM _ _ _; rw [vx]
    have ez : tmv C K.M.n base s₅ K.E.z = tmv C K.M.n base s₂ K.E.z := by
      show toM _ _ _ = toM _ _ _; rw [vz]
    rw [ex, ez, hQ]
    cases ht : hTop B K.w st c i
    · have hy : tmv C K.M.n base s₅ K.E.y = -tmv C K.M.n base s₂ K.E.y := by
        show toM _ _ _ = -toM _ _ _
        rw [vy, ht]
        simp only [Bool.not_false, ↓reduceIte]
        rw [toM_sub (by omega_using [hEy₂]), toM_zero]
        grind
      rw [hy]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Rep.negY hR
    · have hy : tmv C K.M.n base s₅ K.E.y = tmv C K.M.n base s₂ K.E.y := by
        show toM _ _ _ = toM _ _ _
        rw [vy, ht]; rfl
      rw [hy]
      simp only [↓reduceIte]
      exact hR


/-! ## The step's slot -/

/-- The slot `tslot` of the row's address, in the working space and apart from what the comb
writes, the modulus, the constants, the table pointer and the `nb` bytes of bits. -/
structure TSlot (K : TCombCfg) (size tslot nb : Nat) : Prop where
  le : tslot + 4 ≤ size
  wx : ∀ w ∈ combWx K, tslot + 4 ≤ w.1 ∨ w.1 + w.2 ≤ tslot
  ro : ∀ x ∈ K.M.mo :: combRo K.toComb, tslot + 4 ≤ x ∨ x + 8 * K.M.n ≤ tslot
  ptr : K.ptr + 4 ≤ tslot ∨ tslot + 4 ≤ K.ptr
  bits : K.bits + nb ≤ tslot ∨ tslot + 4 ≤ K.bits

/-- `HPre`, with `tslot` written too. -/
structure HPreT (K : TCombCfg) (base : Addr) (size tslot : Nat) (s₀ : State) (j : Nat) (s : State) : Prop where
  scr : Scr s base size (Mont.mulDepth K.F)
  esi : s.gpr .esi = BitVec.ofNat 32 j
  keep : KeepRegs (powClob) s₀ s
  unch : Unch base (combWx K ++ [(tslot, 4)]) s₀.mem s.mem

section Derived
variable {K : TCombCfg} {C : Curve} {base : Addr} {size tslot nb B : Nat} {T : Addr} {ws : List (BitVec 64)}
  {s₀ s : State} {j : Nat}

theorem HPreT.here (I : HPreT K base size tslot s₀ j s) : HPre K base size s j s :=
  ⟨I.scr, I.esi, Keeps.refl _ _, Unch.refl _ _ _⟩

theorem HPreT.of_hpre (I : HPreT K base size tslot s₀ j s) {j' : Nat} {t : State} (h : HPre K base size s j' t) :
    HPreT K base size tslot s₀ j' t :=
  ⟨h.scr, h.esi, I.keep.trans h.keep, (I.unch.trans h.unch).mono fun w hw => by
    simp only [List.mem_append] at hw ⊢
    rcases hw with (h | h) | h
    · exact .inl h
    · exact .inr h
    · exact .inl h⟩

theorem HPreT.mod (hL : TCombLay K size) (hT : TSlot K size tslot nb) (hM : ModOkW K.M size C.p s₀.mem base)
    (I : HPreT K base size tslot s₀ j s) : ModOkW K.M size C.p s.mem base := by
  have hn := I.scr.nowrap
  refine hM.unch I.unch (fun w hw => ?_) (by omega_using [hn])
  rcases List.mem_append.mp hw with hw | hw
  · exact tcombW_mo hL hM w (List.mem_append_left _ hw)
  · rw [List.mem_singleton.mp hw]; dsimp only
    rcases hT.ro K.M.mo (List.mem_cons_self ..) with h | h
    · exact .inr h
    · exact .inl h

theorem HPreT.bits (hL : TCombLay K size) (hkJ : K.kbytes = K.w * K.J) (hT : TSlot K size tslot nb)
    (hnb : K.kbytes ≤ nb) (hF : TCombFixed K C base size s₀ B T ws) (I : HPreT K base size tslot s₀ j s) :
    ∀ t < K.kbytes, s.mem (off base (K.bits + t)) = if B.testBit t then 1 else 0 := fun t ht => by
  have hn := I.scr.nowrap
  have hb := hT.bits
  rw [I.unch.byte (fun w hw => by
    rcases List.mem_append.mp hw with hw | hw
    · exact combW_bits hL (by omega_using [ht, hkJ]) w hw
    · rw [List.mem_singleton.mp hw]; dsimp only; omega_using [hb, ht, hnb])
    (by have := hL.bits; omega_using [this, ht, hn])]
  exact hF.bits t ht

theorem HPreT.tsym (hL : TCombLay K size) (hT : TSlot K size tslot nb) (hF : TCombFixed K C base size s₀ B T ws)
    (I : HPreT K base size tslot s₀ j s) : (s.mem.readW (off base K.ptr) 32).setWidth 64 = T := by
  have hn := I.scr.nowrap
  have hp := hT.ptr
  rw [unch_read32 I.unch (by have := hL.ptr_le; omega_using [hn, this]) (fun w hw => by
    rcases List.mem_append.mp hw with hw | hw
    · exact combW_ptr hL w hw
    · rw [List.mem_singleton.mp hw]; dsimp only; omega_using [hp])]
  exact hF.tsym

theorem HPreT.ro (hL : TCombLay K size) (hT : TSlot K size tslot nb) (I : HPreT K base size tslot s₀ j s) :
    ∀ x ∈ combRo K.toComb, wordsVal s.mem base x K.M.n = wordsVal s₀.mem base x K.M.n := fun x hx => by
  have hn := I.scr.nowrap
  exact I.unch.wordsVal (fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · exact tcombW_ro hL hx w (List.mem_append_left _ hw)
      · rw [List.mem_singleton.mp hw]; dsimp only
        rcases hT.ro x (List.mem_cons_of_mem _ hx) with h | h
        · exact .inr h
        · exact .inl h)
    (by have := hL.comb.lay.le x (combRo_slots x hx); dsimp only [TCombCfg.toComb] at this; omega_using [hn, this])

theorem HPreT.zero (hL : TCombLay K size) (hT : TSlot K size tslot nb) (hF : TCombFixed K C base size s₀ B T ws)
    (I : HPreT K base size tslot s₀ j s) : wordsVal s.mem base K.zero K.M.n = 0 := by
  rw [I.ro hL hT K.zero (by simp [combRo, TCombCfg.toComb]), hF.zero]

end Derived

/-- The head of a woven step from comb `j` of round `i`: `esi -= 1`, comb `j - 1`'s digit in
`ebx`, its row's address to `tslot`. -/
theorem whead_ok {K : TCombCfg} {base : Addr} {size J nb tslot : Nat} (hH : HLay K size 2 J)
    (hT : TSlot K size tslot nb) {s : State} {dd : Nat} (hs : Scr s base size dd) {B i j : Nat} {Tt : Addr} (hi : i < 2)
    (h1 : 1 ≤ j) (hj : j ≤ J) (hx : s.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr j i))
    (hbits : ∀ t < K.kbytes, s.mem (off base (K.bits + t)) = if B.testBit t then 1 else 0)
    (hTs : (s.mem.readW (off base K.ptr) 32).setWidth 64 = Tt) (hbound : Tt.toNat + J * K.tblBytes ≤ 2 ^ 32) :
    WP isa (.block (([decCounter] : List Instr) ++ K.hdigit 2 ++ K.selSetupR ++ ([.store (sc tslot) .edx] : List Instr))) s fun t =>
      t.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr (j - 1) i) ∧
      t.gpr .ebx = BitVec.ofNat 32 (hIdx B K.w 2 (j - 1) i + 1) ∧
      (t.mem.readW (off base tslot) 32).setWidth 64 = Tt + BitVec.ofNat 64 ((j - 1) * K.tblBytes) ∧
      Keeps [.esi, .eax, .ecx, .edx, .ebx] s t ∧ Outside base tslot 4 s.mem t.mem := by
  have hL := hH.lay
  have hn := hs.nowrap
  have hw := hL.w
  have hnc8 := hH.nc8
  have hle := hT.le
  have hkb := hH.kbytes
  rw [List.append_assoc, List.append_assoc, List.singleton_append]
  refine wp_decCounter (j := TCombCfg.hctr j i) (by unfold TCombCfg.hctr; omega_arith) hx fun s₁ e₁ k₁ m₁ => ?_
  rw [show TCombCfg.hctr j i - 1 = TCombCfg.hctr (j - 1) i by unfold TCombCfg.hctr; omega_arith] at e₁
  have hs₁ := hs.of_keeps k₁ (by decide) (by decide)
  have hws : K.w * 2 < 2 ^ 32 := by omega_arith
  rw [WP.block_append_iff]
  refine WP.mono (hdigit_ok K hs₁ (B := B) (st := 2) (nc := J) (c := j - 1) hH.w2 hw.2 hws hi (by omega_arith)
    (by have := hL.bits; omega_using [this, hkb]) (by omega_arith) (by omega_arith) e₁
    (fun q hq => by rw [m₁]; exact hbits q (by omega_using [hq, hkb]))) fun s₂ ⟨b₂, k₂⟩ => ?_
  have hs₂ := hs₁.of_keeps k₂.keeps (by decide) (by decide)
  rw [WP.block_append_iff]
  refine WP.mono (selSetupR_ok K hs₂ hL.ptr_le (v := TCombCfg.hctr (j - 1) i) (j := j - 1)
    (T := s.mem.readW (off base K.ptr) 32)
    (by rw [k₂.1 _ (by decide), e₁]) (hctr_rowR (by omega_arith) hH.rowWrap) (by rw [k₂.2.1, m₁])
    (by have := hL.tbl; omega_using [this])) fun s₃ ⟨d₃, k₃⟩ => ?_
  have hs₃ := hs₂.of_keeps k₃.keeps (by decide) (by decide)
  refine wp_storeS (hs₃.ea (d := tslot) (by omega_using [hle])) (hs₃.write (d := tslot) (n := 4) hle)
    fun t m => WP.block_nil ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [m.gpr, k₃.1 _ (by decide), k₂.1 _ (by decide), e₁]
  · rw [m.gpr, k₃.1 _ (by decide), b₂]
  · have hptrnat : (s.mem.readW (off base K.ptr) 32).toNat = Tt.toNat := by
      rw [← hTs, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
        have := (s.mem.readW (off base K.ptr) 32).isLt; omega_using [])]
    have hpos : 0 < K.tblBytes := by
      unfold TCombCfg.tblBytes TCombCfg.H
      exact Nat.mul_pos (by omega_using [hL.n.1]) (Nat.two_pow_pos _)
    have hjb := Nat.mul_le_mul_right K.tblBytes (show j - 1 + 1 ≤ J by omega_arith)
    rw [Nat.add_mul, Nat.one_mul] at hjb
    rw [m.mem, Mem.readW_writeW_self32, d₃]
    change addr _ _ = _
    rw [addr_eq (by omega_using [hbound, hptrnat, hpos, hjb]), hTs]
  · exact (((k₁.mono (by decide)).trans (k₂.keeps.mono (by decide))).trans (k₃.keeps.mono (by decide))).trans (m.keeps _)
  · rw [m.mem, k₃.2.1, k₂.2.1, m₁]; exact writeW32_outside _ _ _ (by omega_using [hle, hn])


/-! ## The woven steps -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size J B nb tslot : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))} {ws : List (BitVec 64)}

theorem TSlot.slot (hT : TSlot K size tslot nb) {x : Nat} (hx : x ∈ combWs K.toComb) :
    x + 8 * K.M.n ≤ tslot ∨ tslot + 4 ≤ x := by
  rcases hT.wx (x, 8 * K.M.n) (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩)))
    with h | h
  · exact .inr h
  · exact .inl h

/-- At the head of the woven steps (`esi = hctr j i`): what the rounds keep since `s₀`, the
tables, the accumulator (`[z]P` where `Q` holds), reduced, and comb `j`'s entry in `E`, affine. -/
structure WInv (K : TCombCfg) (C : Curve) (P : Point C) (base : Addr) (size tslot B : Nat) (T : Addr)
    (ws : List (BitVec 64)) (s₀ : State) (i : Nat) (Q : Prop) (z : Int) (j : Nat) (s : State) : Prop where
  pre : HPreT K base size tslot s₀ (TCombCfg.hctr j i) s
  tab : TblMem s T ws
  bnd : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal s.mem base x K.M.n < C.p
  acc : Q → ZA K C base s (zmul z P)
  elt : ∀ x ∈ [K.E.x, K.E.y], wordsVal s.mem base x K.M.n < C.p
  ept : zmul (hDig B K.w 2 j i) P = .affine (tmv C K.M.n base s K.E.x) (tmv C K.M.n base s K.E.y)

/-- The words of the full combs' rows. -/
theorem fullBytes (hV : HVals K C P 2 J (tbl.take J)) :
    8 * (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J)).length = J * K.tblBytes := by
  rw [tcombWords_length hV.hamb.len hV.hamb.lenH]
  unfold TCombCfg.tblBytes TCombCfg.H
  show 8 * (J * (2 ^ (K.w - 1) * (2 * K.M.n))) = J * (8 * 2 * K.M.n * 2 ^ (K.w - 1))
  ac_rfl

/-- A woven step from comb `j` of round `i`: comb `j`'s entry, in `E`, added to `[z]P`, neither
`O` nor it (where `Q'` holds), while comb `j - 1`'s is selected, then in `E`; `ZF` for the
round's last. -/
theorem wstep_ok (hH : HLay K size 2 J) (hC : Law C) (hV : HVals K C P 2 J (tbl.take J))
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hM : ModOkW K.M size C.p s₀.mem base)
    (hws : ws = tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J) ++
      tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p [tbl.getD J []])
    (hF : TCombFixed K C base size s₀ (B % 2 ^ K.kbytes) T ws) (hT : TSlot K size tslot nb)
    (hnb : K.kbytes ≤ nb) (hn6 : K.M.n ≤ 6)
    (hops : ∀ op ∈ maddZIP K.S K.A K.E K.D.x, scalarP (opCode K.F op) = true)
    (hsp : SpOk (K.wStep tslot) (20 + Mont.mulDepth K.F)) {i : Nat} (hi : i < 2) {j : Nat} (h1 : 1 ≤ j) (hj : j < J)
    {z : Int} {Q Q' : Prop} {s : State} (I : WInv K C P base size tslot B T ws s₀ i Q z j s) (hQ : Q' → Q)
    (hs : Q' → zmul z P ≠ .infinity ∧ zmul z P ≠ zmul (hDig B K.w 2 j i) P) :
    WP isa (K.wStep tslot) s fun t =>
      WInv K C P base size tslot B T ws s₀ i Q' (z + hDig B K.w 2 j i) (j - 1) t ∧
        t.zf = some (decide (j - 1 = 0)) := by
  have hL := hH.lay
  have hnc8 := hH.nc8
  have hsz := hL.sz
  have hw := hL.w
  have hn := I.pre.scr.nowrap
  obtain hP := hV.hamb.onP
  obtain hp1 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hsp₀ : s.gpr .esp = s₀.gpr .esp := I.pre.keep.1 _ (by decide)
  have hwr₀ : s.wr = s₀.wr := I.pre.keep.2.2
  have hkJ := hH.kJ
  have hbits := I.pre.bits hL hkJ hT hnb hF
  have hTs := I.pre.tsym hL hT hF
  have hFB := fullBytes hV
  obtain tbF : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J)) := by
    have := I.tab; rw [hws] at this; exact TblMem.left this
  obtain hwsl : 8 * (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J)).length ≤ 8 * ws.length := by
    rw [hws, List.length_append]; omega_using []
  obtain hbound : T.toNat + J * K.tblBytes ≤ 2 ^ 32 := by have := tbF.nowrap; omega_using [this, hFB]
  have hHle : K.H ≤ 128 := by
    unfold TCombCfg.H; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show K.w - 1 ≤ 7 by omega_using [hw]))
      (by decide)
  obtain hRow : (j - 1) * K.tblBytes + 16 * K.M.n * K.H ≤ 8 * ws.length := by
    have hjb := Nat.mul_le_mul_right K.tblBytes (show j - 1 + 1 ≤ J by omega_arith)
    rw [Nat.add_mul, Nat.one_mul] at hjb
    have e : 16 * K.M.n * K.H = K.tblBytes := rfl
    omega_using [hjb, e, hFB, hwsl]
  refine WP.withSp hsp (by rw [hsp₀]; exact hF.sp_lo) ?_
  unfold TCombCfg.wStep
  refine WP.seq (WP.mono (whead_ok hH hT I.pre.scr hi h1 (Nat.le_of_lt hj) I.pre.esi hbits hTs hbound)
    fun s₃ ⟨e₃, b₃, t₃, k₃, O₃⟩ => ?_)
  have hs₃ := I.pre.scr.of_keeps k₃ (by decide) (by decide)
  obtain U₃ : Unch base [(tslot, 4)] s.mem s₃.mem := O₃.unch
  obtain P₃ : HPreT K base size tslot s₀ (TCombCfg.hctr (j - 1) i) s₃ :=
    ⟨hs₃, e₃, I.pre.keep.trans (k₃.mono (by decide)), (I.pre.unch.trans U₃).mono fun w hw => by
      simp only [List.mem_append] at hw ⊢
      rcases hw with (h | h) | h
      · exact .inl h
      · exact .inr h
      · exact .inr h⟩
  obtain mv : ∀ x ∈ combWs K.toComb, wordsVal s₃.mem base x K.M.n = wordsVal s.mem base x K.M.n := fun x hx => by
    have hxl : x + 8 * K.M.n ≤ size := hL.comb.lay.le x (combWs_slots _ x hx)
    have ht := hT.slot hx
    exact U₃.wordsVal (fun w hw => by rw [List.mem_singleton.mp hw]; dsimp only; omega_using [ht])
      (by omega_using [hxl, hsz])
  obtain tv : ∀ x ∈ combWs K.toComb, tmv C K.M.n base s₃ x = tmv C K.M.n base s x := fun x hx => by
    show toM _ _ _ = toM _ _ _; rw [mv x hx]
  obtain tb₃ : TblMem s₃ T ws := I.tab.of_unch (by rw [k₃.2.1, k₃.2.2]) U₃
    (fun w hw => by rw [List.mem_singleton.mp hw]; exact hT.le) hF.out
  obtain esp₃ : s₃.gpr .esp = s₀.gpr .esp := by rw [k₃.1 _ (by decide), hsp₀]
  obtain wr₃ : s₃.wr = s₀.wr := by rw [k₃.2.2, hwr₀]
  have hidx := hIdx_lt (B % 2 ^ K.kbytes) K.w 2 (j - 1) i
  have hmag : hIdx (B % 2 ^ K.kbytes) K.w 2 (j - 1) i + 1 ≤ K.H := hidx
  obtain hM₃ := P₃.mod hL hT hM
  obtain eE : Point.affine (tmv C K.M.n base s₃ K.E.x) (tmv C K.M.n base s₃ K.E.y) = zmul (hDig B K.w 2 j i) P := by
    rw [tv _ (by tcomb_mem), tv _ (by tcomb_mem), I.ept]
  refine WP.seq (WP.mono (wmadd_ok hL hC hV.unit hp1 hV.fn hM₃ P₃.here (A := zmul z P) (Q := Q') (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [mv _ (by tcomb_mem)]; exact I.bnd _ (by simp)
      · rw [mv _ (by tcomb_mem)]; exact I.bnd _ (by simp)
      · rw [mv _ (by tcomb_mem)]; exact I.bnd _ (by simp)
      · rw [mv _ (by tcomb_mem)]; exact I.bnd _ (by simp)
      · rw [mv _ (by tcomb_mem)]; exact I.elt _ (by simp)
      · rw [mv _ (by tcomb_mem)]; exact I.elt _ (by simp))
    (fun hq => ⟨(I.acc (hQ hq)).congr fun x hx => mv x (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> tcomb_mem),
      hC.onCurve_zmul hP _, by rw [eE]; exact hC.onCurve_zmul hP _, (hs hq).1, by rw [eE]; exact (hs hq).2⟩)
    hn6 hops hsp.right.left (by rw [esp₃]; exact hF.sp_lo) hT.le (fun w hw => hT.wx w (progW_combWx' zW_ws w hw)) tb₃
    (by rw [wr₃, esp₃]; exact hF.apart) hRow t₃ hF.out b₃ (by omega_using [hmag, hHle]))
    fun s₄ ⟨P₄, g₄, tb₄, U₄, bnd₄, za₄, acc₄⟩ => ?_)
  obtain Q₄ : HPreT K base size tslot s₀ (TCombCfg.hctr (j - 1) i) s₄ := P₃.of_hpre P₄
  obtain tbF₄ : TblMem s₄ T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J)) := by
    have := tb₄; rw [hws] at this; exact TblMem.left this
  refine wtail_ok (B := B % 2 ^ K.kbytes) (c := j - 1) (T := T) hH hC hV hpn Q₄.scr (Q₄.mod hL hT hM) hi
    (by omega_arith) Q₄.esi (Q₄.bits hL hkJ hT hnb hF) (Q₄.zero hL hT hF) tbF₄
    (by rw [g₄ _ (by decide), b₃])
    (fun d hd => by rw [acc₄ d hd]; exact accVal_tbl tb₃ tb₄ hRow hd) fun s₅ E₅ zE₅ => ?_
  -- `ZF` for the round's last comb.
  refine WP.mono (hlast_ok s₅ (c := j - 1) (by omega_arith) (by rw [E₅.keep.1 _ esi_not_clob]; exact Q₄.esi))
    fun t ⟨zt, kt⟩ fr => ?_
  obtain mt : t.mem = s₅.mem := kt.2.1
  obtain e₅ : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal t.mem base x K.M.n = wordsVal s₄.mem base x K.M.n :=
    fun x hx => by
      obtain ⟨hxw, hxn⟩ := en_apart hL hx
      rw [mt, keep_of hL en_ws E₅.unch hxw hxn]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, zt⟩
  · obtain P₅ : HPre K base size s₄ (TCombCfg.hctr (j - 1) i) s₅ :=
      ⟨E₅.scr, by rw [E₅.keep.1 _ esi_not_clob]; exact Q₄.esi, E₅.keep.mono clob_powClob,
        (E₅.unch.mono (progW_combWx' en_ws))⟩
    exact (Q₄.of_hpre P₅).of_hpre ⟨P₅.scr.of_keeps kt.keeps (by decide) (by decide),
      by rw [kt.1 _ (by decide)]; exact P₅.esi,
      kt.keeps.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact clob_powClob _ (by simp [clob]),
      by rw [mt]; exact Unch.refl _ _ _⟩
  · exact hF.tblAt hwr₀ hsp₀ I.tab (by
      rw [kt.2.2.1, kt.2.2.2, E₅.keep.2.1, E₅.keep.2.2, P₄.keep.2.1, P₄.keep.2.2, k₃.2.1, k₃.2.2]) fr
  · intro x hx; rw [e₅ x hx]; exact bnd₄ x hx
  · intro hq
    have z4 := za₄ hq
    rw [eE, hC.add_zmul hP] at z4
    exact z4.congr e₅
  · intro x hx
    rw [mt]
    exact E₅.lt x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with h | h <;> simp [h])
  · have hEpt := entry_affine hC E₅.rep zE₅
    rw [hH.kbytes, hDig_mod (by omega_arith) hi] at hEpt
    rw [hEpt]
    show Point.affine (toM _ _ _) (toM _ _ _) = Point.affine (toM _ _ _) (toM _ _ _)
    rw [mt]

/-- The row of comb `j - 1` lies in the tables. -/
theorem wrow (hV : HVals K C P 2 J (tbl.take J))
    (hws : ws = tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J) ++
      tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p [tbl.getD J []]) {j : Nat} (h1 : 1 ≤ j) (hj : j < J) :
    (j - 1) * K.tblBytes + 16 * K.M.n * K.H ≤ 8 * ws.length := by
  have hFB := fullBytes hV
  have hwsl : 8 * (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J)).length ≤ 8 * ws.length := by
    rw [hws, List.length_append]; omega_using []
  have hjb := Nat.mul_le_mul_right K.tblBytes (show j - 1 + 1 ≤ J by omega_arith)
  rw [Nat.add_mul, Nat.one_mul] at hjb
  have e : 16 * K.M.n * K.H = K.tblBytes := rfl
  omega_using [hjb, e, hFB, hwsl]

/-- What the head of a woven step leaves, for the addition and the selection. -/
theorem whead_mid (hH : HLay K size 2 J) (hV : HVals K C P 2 J (tbl.take J)) {s₀ : State}
    (hM : ModOkW K.M size C.p s₀.mem base)
    (hws : ws = tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J) ++
      tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p [tbl.getD J []])
    (hF : TCombFixed K C base size s₀ (B % 2 ^ K.kbytes) T ws) (hT : TSlot K size tslot nb)
    (hnb : K.kbytes ≤ nb) {i : Nat} (hi : i < 2) {j : Nat} (h1 : 1 ≤ j) (hj : j < J)
    {z : Int} {Q : Prop} {s : State} (I : WInv K C P base size tslot B T ws s₀ i Q z j s) :
    WP isa (.block (([decCounter] : List Instr) ++ K.hdigit 2 ++ K.selSetupR ++ ([.store (sc tslot) .edx] : List Instr))) s fun s₃ =>
      HPreT K base size tslot s₀ (TCombCfg.hctr (j - 1) i) s₃ ∧ TblMem s₃ T ws ∧
      ModOkW K.M size C.p s₃.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x, K.E.x, K.E.y], wordsVal s₃.mem base x K.M.n < C.p) ∧
      (s₃.mem.readW (off base tslot) 32).setWidth 64 = T + BitVec.ofNat 64 ((j - 1) * K.tblBytes) ∧
      s₃.gpr .ebx = BitVec.ofNat 32 (hIdx (B % 2 ^ K.kbytes) K.w 2 (j - 1) i + 1) := by
  have hL := hH.lay
  have hsz := hL.sz
  have hkJ := hH.kJ
  have hFB := fullBytes hV
  obtain tbF : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J)) := by
    have := I.tab; rw [hws] at this; exact TblMem.left this
  obtain hbound : T.toNat + J * K.tblBytes ≤ 2 ^ 32 := by have := tbF.nowrap; omega_using [this, hFB]
  refine WP.mono (whead_ok hH hT I.pre.scr hi h1 (Nat.le_of_lt hj) I.pre.esi (I.pre.bits hL hkJ hT hnb hF)
    (I.pre.tsym hL hT hF) hbound) fun s₃ ⟨e₃, b₃, t₃, k₃, O₃⟩ => ?_
  have hs₃ := I.pre.scr.of_keeps k₃ (by decide) (by decide)
  obtain U₃ : Unch base [(tslot, 4)] s.mem s₃.mem := O₃.unch
  obtain P₃ : HPreT K base size tslot s₀ (TCombCfg.hctr (j - 1) i) s₃ :=
    ⟨hs₃, e₃, I.pre.keep.trans (k₃.mono (by decide)), (I.pre.unch.trans U₃).mono fun w hw => by
      simp only [List.mem_append] at hw ⊢
      rcases hw with (h | h) | h
      · exact .inl h
      · exact .inr h
      · exact .inr h⟩
  obtain mv : ∀ x ∈ combWs K.toComb, wordsVal s₃.mem base x K.M.n = wordsVal s.mem base x K.M.n := fun x hx => by
    have hxl : x + 8 * K.M.n ≤ size := hL.comb.lay.le x (combWs_slots _ x hx)
    have ht := hT.slot hx
    exact U₃.wordsVal (fun w hw => by rw [List.mem_singleton.mp hw]; dsimp only; omega_using [ht])
      (by omega_using [hxl, hsz])
  refine ⟨P₃, I.tab.of_unch (by rw [k₃.2.1, k₃.2.2]) U₃ (fun w hw => by rw [List.mem_singleton.mp hw]; exact hT.le)
    hF.out, P₃.mod hL hT hM, fun x hx => ?_, t₃, b₃⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [mv _ (by tcomb_mem)]; exact I.bnd _ (by simp)
  · rw [mv _ (by tcomb_mem)]; exact I.bnd _ (by simp)
  · rw [mv _ (by tcomb_mem)]; exact I.bnd _ (by simp)
  · rw [mv _ (by tcomb_mem)]; exact I.bnd _ (by simp)
  · rw [mv _ (by tcomb_mem)]; exact I.elt _ (by simp)
  · rw [mv _ (by tcomb_mem)]; exact I.elt _ (by simp)

/-- A woven step in two runs: its pieces leak the same from the states `A₀` relates (the head
and the rest, wherever both runs keep what the rounds keep, `hag₀`) or `A₁` relates (the calls,
the chunks and the stores of the addition and the selection, wherever both runs keep what the
selection keeps from the head, `hag₁`). -/
theorem wstep_rel (hH : HLay K size 2 J) (hC : Law C) (hV : HVals K C P 2 J (tbl.take J))
    {s₀₁ s₀₂ : State} (hM₁ : ModOkW K.M size C.p s₀₁.mem base) (hM₂ : ModOkW K.M size C.p s₀₂.mem base)
    (hws : ws = tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J) ++
      tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p [tbl.getD J []]) {B₁ B₂ : Nat}
    (hF₁ : TCombFixed K C base size s₀₁ (B₁ % 2 ^ K.kbytes) T ws)
    (hF₂ : TCombFixed K C base size s₀₂ (B₂ % 2 ^ K.kbytes) T ws) (hT : TSlot K size tslot nb)
    (hnb : K.kbytes ≤ nb) (hn6 : K.M.n ≤ 6)
    (hops : ∀ op ∈ maddZIP K.S K.A K.E K.D.x, scalarP (opCode K.F op) = true)
    (hsp : SpOk (K.wStep tslot) (20 + Mont.mulDepth K.F)) {i : Nat} (hi : i < 2) {j : Nat} (h1 : 1 ≤ j) (hj : j < J)
    (A₀ A₁ : State → State → Prop)
    (hag₀ : ∀ j' u v, HPreT K base size tslot s₀₁ j' u → HPreT K base size tslot s₀₂ j' v → A₀ u v)
    (hag₁ : ∀ u₃ v₃ k a₁ a₂ u v, HPreT K base size tslot s₀₁ (TCombCfg.hctr (j - 1) i) u₃ →
      HPreT K base size tslot s₀₂ (TCombCfg.hctr (j - 1) i) v₃ →
      (u₃.mem.readW (off base tslot) 32).setWidth 64 = T + BitVec.ofNat 64 ((j - 1) * K.tblBytes) →
      (v₃.mem.readW (off base tslot) 32).setWidth 64 = T + BitVec.ofNat 64 ((j - 1) * K.tblBytes) →
      SelS K base K.M K.wk (zW K.S K.A K.D.x) T ws ((j - 1) * K.tblBytes) a₁ 17 u₃ k u → Scr u base size (Mont.mulDepth K.F) →
      SelS K base K.M K.wk (zW K.S K.A K.D.x) T ws ((j - 1) * K.tblBytes) a₂ 17 v₃ k v → Scr v base size (Mont.mulDepth K.F) →
      A₁ u v)
    (chead : RelCT isa A₀ (.block (([decCounter] : List Instr) ++ K.hdigit 2 ++ K.selSetupR ++ ([.store (sc tslot) .edx] : List Instr)))
      (fun _ _ => True))
    (cops : ∀ op ∈ maddZIP K.S K.A K.E K.D.x, RelCT isa A₁ (opCode K.F op) (fun _ _ => True))
    (cch : ∀ k (hk : k < (K.selChunks tslot 17).length),
      RelCT isa A₁ (.block ((K.selChunks tslot 17)[k]'hk)) (fun _ _ => True))
    (cst : RelCT isa A₁ (.block K.selStores) (fun _ _ => True))
    (crest : RelCT isa A₀ (.seq (.block K.selOne) <| .seq (Mont.subCall K.F K.neg K.zero K.E.y) <|
      .seq (.block (K.hsignMask 2)) <| .seq (.block (sel (2 * K.M.n) K.E.y K.E.y K.neg)) (.block TCombCfg.hlast))
      (fun _ _ => True)) :
    RelCT isa (fun u v => (∃ z, WInv K C P base size tslot B₁ T ws s₀₁ i False z j u) ∧
      (∃ z, WInv K C P base size tslot B₂ T ws s₀₂ i False z j v)) (K.wStep tslot) (fun _ _ => True) := by
  have hL := hH.lay
  have hw := hL.w
  obtain hp1 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  have hRow := wrow hV hws h1 hj
  have hHle : K.H ≤ 128 := by
    unfold TCombCfg.H; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show K.w - 1 ≤ 7 by omega_using [hw]))
      (by decide)
  have hidx₁ := hIdx_lt (B₁ % 2 ^ K.kbytes) K.w 2 (j - 1) i
  have hidx₂ := hIdx_lt (B₂ % 2 ^ K.kbytes) K.w 2 (j - 1) i
  have hmag₁ : hIdx (B₁ % 2 ^ K.kbytes) K.w 2 (j - 1) i + 1 ≤ K.H := hidx₁
  have hmag₂ : hIdx (B₂ % 2 ^ K.kbytes) K.w 2 (j - 1) i + 1 ≤ K.H := hidx₂
  unfold TCombCfg.wStep
  refine RelCT.seq ((chead.mono (P' := fun u v => (∃ z, WInv K C P base size tslot B₁ T ws s₀₁ i False z j u) ∧
      (∃ z, WInv K C P base size tslot B₂ T ws s₀₂ i False z j v))
    (fun u v ⟨⟨_, W₁⟩, ⟨_, W₂⟩⟩ => hag₀ _ u v W₁.pre W₂.pre) fun _ _ h => h).wp
    (fun u v ⟨⟨_, W₁⟩, ⟨_, W₂⟩⟩ => ⟨whead_mid hH hV hM₁ hws hF₁ hT hnb hi h1 hj W₁,
      whead_mid hH hV hM₂ hws hF₂ hT hnb hi h1 hj W₂⟩)) ?_
  refine RelCT.seq (R := fun u v => HPreT K base size tslot s₀₁ (TCombCfg.hctr (j - 1) i) u ∧
    HPreT K base size tslot s₀₂ (TCombCfg.hctr (j - 1) i) v) ?_
    (crest.mono (fun u v h => hag₀ _ u v h.1 h.2) fun _ _ h => h)
  intro u₃ v₃ tu tv u₄ v₄ h e₁ e₂
  obtain ⟨_, ⟨P₁, tb₁, M₁, L₁, t₁, b₁⟩, ⟨P₂, tb₂, M₂, L₂, t₂, b₂⟩⟩ := h
  have esp₁ : u₃.gpr .esp = s₀₁.gpr .esp := P₁.keep.1 _ (by decide)
  have esp₂ : v₃.gpr .esp = s₀₂.gpr .esp := P₂.keep.1 _ (by decide)
  have R := (wmadd_rel hL hV.unit hV.fn M₁ M₂ P₁.here P₂.here L₁ L₂ hn6 hops hsp.right.left
    (by rw [esp₁]; exact hF₁.sp_lo) (by rw [esp₂]; exact hF₂.sp_lo) hT.le
    (fun w hw => hT.wx w (progW_combWx' zW_ws w hw)) tb₁ tb₂
    (by rw [P₁.keep.2.2, esp₁]; exact hF₁.apart) (by rw [P₂.keep.2.2, esp₂]; exact hF₂.apart) hRow t₁ t₂ b₁ b₂
    (by omega_using [hmag₁, hHle]) (by omega_using [hmag₂, hHle]) A₁
    (fun k u v Su hu Sv hv => hag₁ u₃ v₃ k _ _ u v P₁ P₂ t₁ t₂ Su hu Sv hv) cops cch cst).wp
    (fun u v ⟨e₁, e₂⟩ => by
      subst e₁; subst e₂
      exact ⟨wmadd_ok (A := zmul 0 P) (Q := False) hL hC hV.unit hp1 hV.fn M₁ P₁.here L₁ False.elim hn6 hops
          hsp.right.left (by rw [esp₁]; exact hF₁.sp_lo) hT.le (fun w hw => hT.wx w (progW_combWx' zW_ws w hw))
          tb₁ (by rw [P₁.keep.2.2, esp₁]; exact hF₁.apart) hRow t₁ hF₁.out b₁ (by omega_using [hmag₁, hHle]),
        wmadd_ok (A := zmul 0 P) (Q := False) hL hC hV.unit hp1 hV.fn M₂ P₂.here L₂ False.elim hn6 hops
          hsp.right.left (by rw [esp₂]; exact hF₂.sp_lo) hT.le (fun w hw => hT.wx w (progW_combWx' zW_ws w hw))
          tb₂ (by rw [P₂.keep.2.2, esp₂]; exact hF₂.apart) hRow t₂ hF₂.out b₂ (by omega_using [hmag₂, hHle])⟩)
  obtain ⟨ht, -, F₁, F₂⟩ := R _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂
  exact ⟨ht, P₁.of_hpre F₁.1, P₂.of_hpre F₂.1⟩

end


/-! ## A round's top comb, from the round's counter -/

/-- `esi = 2²² i` from `esi = c + 2²² i`. -/
theorem hctr_floor {c i : Nat} (hc : c < 256) (hi : i < 1024) :
    BitVec.ofNat 32 (TCombCfg.hctr c i) &&& BitVec.ofInt 32 (-256) = BitVec.ofNat 32 (TCombCfg.hctr 0 i) := by
  rw [show BitVec.ofInt 32 (-256) = BitVec.ofNat 32 ((2 ^ 24 - 1) <<< 8) by decide]
  apply BitVec.eq_of_toNat_eq
  have hy : TCombCfg.hctr c i < 2 ^ 32 := by unfold TCombCfg.hctr; omega_using [hc, hi]
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy,
    Nat.mod_eq_of_lt (by decide : (2 ^ 24 - 1) <<< 8 < 2 ^ 32),
    Nat.mod_eq_of_lt (by unfold TCombCfg.hctr; omega_using [hi] : TCombCfg.hctr 0 i < 2 ^ 32)]
  have e : TCombCfg.hctr 0 i = (TCombCfg.hctr c i >>> 8) <<< 8 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; unfold TCombCfg.hctr; omega_using [hc]
  rw [e]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one]
  by_cases h₁ : 8 ≤ k
  · by_cases h₂ : k - 8 < 24
    · simp [h₁, h₂, Nat.add_sub_cancel' h₁]
    · have : (TCombCfg.hctr c i).testBit k = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega_using [h₂])))
      simp [h₁, h₂, Nat.add_sub_cancel' h₁, this]
  · simp [h₁]

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size J w' B ptrT nb tslot : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))} {ws : List (BitVec 64)}

/-- `ELay` does not depend on where the row comes from. -/
theorem ELay.rowR {K : TCombCfg} {size : Nat} (h : ELay K size) (r : Bool) : ELay { K with rowR := r } size :=
  ⟨h.comb, h.sz, h.wsl, h.wmo, h.wtmp, h.wk_bits, h.ptr_le, h.w, h.bits, h.bits_w, h.n, h.exy, h.tbl⟩

/-- An entry's `EPost` as `HPre`. -/
theorem EPost.hpre {z' : Int} {s₀ s t : State} {j : Nat} (I : HPre K base size s₀ j s)
    (E : EPost K C P base size z' s t) : HPre K base size s₀ j t :=
  ⟨E.scr, by rw [E.keep.1 _ esi_not_clob]; exact I.esi, I.keep.trans (E.keep.mono clob_powClob),
    (I.unch.trans (E.unch.mono (progW_combWx' en_ws))).mono fun w hw => by
      rcases List.mem_append.mp hw with hw | hw <;> exact hw⟩

/-- Round `i`'s top comb, from `esi = J + 2²² i`: `esi = 2²² i`, its entry (`topK`, its row from
`esi`'s low byte), loaded into the accumulator in round `1`, else added to `[z]P`, neither `O` nor
the entry. -/
theorem ltop_ok (hH : HLay K size 2 J) (hEt : ELay (K.topK J w' 0 ptrT) size) (hC : Law C)
    (hR : GRows C P (sSpec K.w J w') tbl) (hV : HVals K C P 2 J (tbl.take J)) (hw' : 2 ≤ w')
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hM : ModOkW K.M size C.p s₀.mem base)
    (hws : ws = tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J) ++
      tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p [tbl.getD J []])
    (hF : TCombFixed K C base size s₀ (B % 2 ^ K.kbytes) T ws)
    (hB : ∀ t < 2 * (K.w * J + w') + 1, s₀.mem (off base (K.bits + t)) = if B.testBit t then 1 else 0)
    (hBw : ∀ w ∈ combWx K, K.bits + (2 * (K.w * J + w') + 1) ≤ w.1 ∨ w.1 + w.2 ≤ K.bits)
    (hBs : K.bits + (2 * (K.w * J + w') + 1) ≤ size)
    (hpT : (s₀.mem.readW (off base ptrT) 32).setWidth 64 =
      T + BitVec.ofNat 64 (8 * (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J)).length))
    (hpW : ∀ w ∈ combWx K, ptrT + 4 ≤ w.1 ∨ w.1 + w.2 ≤ ptrT)
    (hT : TSlot K size tslot nb) (hnbB : 2 * (K.w * J + w') + 1 ≤ nb) (hpt : ptrT + 4 ≤ tslot ∨ tslot + 4 ≤ ptrT)
    {i : Nat} (hi : i < 2) (hsp : SpOk (K.lTop J w' ptrT) (20 + Mont.mulDepth K.F))
    {s : State} {z : Int} {Qt : Prop} (I : HPreT K base size tslot s₀ (TCombCfg.hctr J i) s) (tb : TblMem s T ws)
    (hacc : i = 0 → (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal s.mem base x K.M.n < C.p) ∧
      (Qt → ZA K C base s (zmul z P) ∧ zmul z P ≠ .infinity ∧ zmul z P ≠ zmul (gDig B (J * K.w) w' i) P)) :
    WP isa (K.lTop J w' ptrT) s fun t =>
      HPreT K base size tslot s₀ (TCombCfg.hctr 0 i) t ∧ TblMem t T ws ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal t.mem base x K.M.n < C.p) ∧
      (Qt → ZA K C base t (zmul ((if i = 1 then 0 else z) + gDig B (J * K.w) w' i) P)) := by
  have hL := hH.lay
  have hn := I.scr.nowrap
  have hsz := hL.sz
  have hnc8 := hH.nc8
  obtain hP := hR.onP
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hsp₀ : s.gpr .esp = s₀.gpr .esp := I.keep.1 _ (by decide)
  have hwr₀ : s.wr = s₀.wr := I.keep.2.2
  refine WP.withSp hsp (by rw [hsp₀]; exact hF.sp_lo) ?_
  unfold TCombCfg.lTop
  refine WP.seq (wp_logicS (.inl rfl) (src := .imm _) rfl fun s₁ u₁ => WP.block_nil ?_)
  simp only [↓reduceIte] at u₁
  obtain e₁ : s₁.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr 0 i) := by
    rw [u₁.gpr, I.esi, hctr_floor (by omega_arith) (by omega_arith)]
  obtain P₁ : HPreT K base size tslot s₀ (TCombCfg.hctr 0 i) s₁ :=
    ⟨I.scr.of_keeps u₁.keeps (by decide) (by decide), e₁,
      I.keep.trans (u₁.keeps.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..),
      by rw [u₁.mem]; exact I.unch⟩
  obtain tb₁ : TblMem s₁ T ws := tb.unch (by rw [u₁.rd, u₁.wr]) (fun _ _ _ _ => by rw [u₁.mem])
  rw [hws] at tb₁
  obtain hout := hF.out
  rw [hws] at hout
  have hJl : J < (sSpec K.w J w').length := by rw [sSpec_length]; omega_using []
  obtain hlenT : (tbl.getD J []).length = 2 ^ (w' - 1) := by
    have := hR.lenR J hJl; rwa [sSpec_top] at this
  obtain hle6 : ∀ x, x < 2 * (K.w * J + w') + 1 → K.bits + x < 2 ^ 64 := fun x hx => by
    omega_using [hBs, hsz, hx]
  have hTb := hT.bits
  refine WP.seq (WP.mono (hentryT_ok (K := { K.topK J w' 0 ptrT with rowR := true }) (P := P)
    (B := B >>> (2 * (J * K.w))) (st := 2) (nc := 1) (i := i) (c := 0) (tbl := [tbl.getD J []])
    (z' := gDig B (J * K.w) w' i) (ELay.rowR hEt true) hw' (by show w' * 2 * 1 ≤ 2 * w'; omega_using []) (by decide)
    (by decide) hC rfl (fun c hc => by obtain rfl : c = 0 := (by omega_using [hc]); exact hlenT)
    (fun c hc m hm => by
      obtain rfl : c = 0 := by omega_using [hc]
      have := hR.lt J hJl m (by rw [sSpec_top]; exact hm)
      exact this) hV.unit hV.one_lt hV.one hV.fn hpn P₁.scr
    (show ModOkW K.M size C.p s₁.mem base from P₁.mod hL hT hM) hi (by decide) e₁
    (by
      show (TCombCfg.hctr 0 i % 256) * _ % 2 ^ 32 = 0 * _ % 2 ^ 32
      rw [show TCombCfg.hctr 0 i % 256 = 0 by unfold TCombCfg.hctr; omega_using []])
    (fun t ht => by
      change t < 2 * w' at ht
      change s₁.mem (off base (K.bits + 2 * K.w * J + 0 + t)) = _
      have e : K.bits + 2 * K.w * J + 0 + t = K.bits + (2 * (J * K.w) + t) := by
        rw [Nat.mul_assoc, Nat.mul_comm K.w J]; omega_using []
      have hx : 2 * (J * K.w) + t < 2 * (K.w * J + w') + 1 := by
        rw [Nat.mul_comm J K.w]; omega_using [ht]
      rw [e, Nat.testBit_shiftRight, P₁.unch.byte (fun w hw => by
          rcases List.mem_append.mp hw with hw | hw
          · have := hBw w hw; omega_arith
          · rw [List.mem_singleton.mp hw]; dsimp only; omega_using [hTb, hnbB, hx])
        (hle6 _ hx)]
      exact hB _ hx)
    (show wordsVal s₁.mem base K.zero K.M.n = 0 from P₁.zero hL hT hF)
    (by
      change (s₁.mem.readW (off base ptrT) 32).setWidth 64 = _
      rw [unch_read32 P₁.unch (by have h4 : ptrT + 4 ≤ size := hEt.ptr_le; omega_using [hn, h4]) (fun w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · exact hpW w hw
        · rw [List.mem_singleton.mp hw]; dsimp only; omega_using [hpt])]
      exact hpT)
    (TblMem.right tb₁) (out_right hout)
    (by rw [top_entryD hR B i]; rfl)
    fun _ => disj_right (by have := tb₁.nowrap; rw [List.length_append] at this; omega)
      (by have := hF.apart4 (P₁.keep.1 _ (by decide)); rw [hws] at this; exact this))
    fun s₃ ⟨E₃, zE₃⟩ => ?_)
  obtain E₃ : EPost K C P base size (gDig B (J * K.w) w' i) s₁ s₃ := ⟨E₃.scr, E₃.keep, E₃.unch, E₃.lt, E₃.rep⟩
  obtain zE₃ : tmv C K.M.n base s₃ K.E.z = 1 := zE₃
  obtain P₃ : HPreT K base size tslot s₀ (TCombCfg.hctr 0 i) s₃ := P₁.of_hpre (EPost.hpre P₁.here E₃)
  obtain e₃ : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal s₃.mem base x K.M.n = wordsVal s.mem base x K.M.n :=
    fun x hx => by
      obtain ⟨hxw, hxn⟩ := en_apart hL hx
      rw [keep_of hL en_ws E₃.unch hxw hxn, u₁.mem]
  obtain hEpt : zmul (gDig B (J * K.w) w' i) P =
      .affine (tmv C K.M.n base s₃ K.E.x) (tmv C K.M.n base s₃ K.E.y) := entry_affine hC E₃.rep zE₃
  -- `ZF` for round `1`.
  refine WP.seq (wp_cmpS (src := .imm _) rfl fun s₄ f₄ z₄ => WP.block_nil ?_)
  rw [P₃.esi, ofNat_sub_beq (by unfold TCombCfg.hctr; omega_arith) (by decide)] at z₄
  obtain P₄ : HPreT K base size tslot s₀ (TCombCfg.hctr 0 i) s₄ :=
    P₃.of_hpre ⟨P₃.scr.of_keeps (f₄.keeps []) (by decide) (by decide), by rw [f₄.gpr]; exact P₃.esi,
      f₄.keeps _, by rw [f₄.mem]; exact Unch.refl _ _ _⟩
  obtain m₄ : s₄.mem = s₃.mem := f₄.mem
  obtain fin : ∀ {t : State}, HPreT K base size tslot s₀ (TCombCfg.hctr 0 i) t →
      Frame (s.wr ++ [below (s.gpr .esp) (20 + Mont.mulDepth K.F)]) s.mem t.mem → TblMem t T ws := fun {t} It fr =>
    hF.tblAt hwr₀ hsp₀ tb (by rw [It.keep.2.1, It.keep.2.2, I.keep.2.1, I.keep.2.2]) fr
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  refine WP.ite _ z₄ (fun h => ?_) (fun h => ?_)
  · obtain rfl : i = 1 := by
      have := of_decide_eq_true h; unfold TCombCfg.hctr at this; omega_arith
    simp only [↓reduceIte, Int.zero_add]
    rw [WP.block_append_iff]
    refine WP.mono (copyC_ok hH P₄.here a_ws e_ws (fun x hx y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> nd_ne hnd) (by nd_ne hnd))
      fun a ⟨Ia, ea, ua⟩ => ?_
    obtain hDx : K.D.x + 8 * K.M.n ≤ size := hL.comb.lay.le _ (by tcomb_mem)
    refine WP.mono (setConst_ok Ia.scr (n := K.M.n) (o := K.D.x) (x := K.one) hDx
      (Nat.lt_trans hV.one_lt hpn)) fun t ⟨ev, kv, Ov⟩ fr => ?_
    obtain It : HPreT K base size tslot s₀ (TCombCfg.hctr 0 1) t :=
      P₄.of_hpre ⟨Ia.scr.of_keeps kv (by decide) (by decide), by rw [kv.1 _ (by decide)]; exact Ia.esi,
        Ia.keep.trans (kv.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact clob_powClob _ (by simp [clob])),
        (Ia.unch.trans Ov.unch).mono fun w hw => by
          rcases List.mem_append.mp hw with hw | hw
          · exact hw
          · rw [List.mem_singleton.mp hw]
            exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, by tcomb_mem, rfl⟩))⟩
    obtain ap : ∀ x ∈ [K.A.x, K.A.y, K.A.z], x + 8 * K.M.n ≤ K.D.x ∨ K.D.x + 8 * K.M.n ≤ x := fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> exact hL.comb.apart₂ (by tcomb_mem) (by tcomb_mem) (by nd_ne hnd)
    obtain va : ∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal t.mem base x K.M.n = wordsVal a.mem base x K.M.n :=
      fun x hx => Ov.unch.wordsVal (fun w hw => by
        rw [List.mem_singleton.mp hw]
        rcases ap x hx with h | h
        · exact .inl h
        · exact .inr h) (by
          have h8 : x + 8 * K.M.n ≤ size := hL.comb.lay.le x (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> tcomb_mem)
          omega_using [h8, hsz])
    obtain ⟨ex, ey, ez⟩ := ea
    rw [m₄] at ex ey ez
    obtain vx : wordsVal t.mem base K.A.x K.M.n = wordsVal s₃.mem base K.E.x K.M.n := by
      rw [va _ (by simp), ex]
    obtain vy : wordsVal t.mem base K.A.y K.M.n = wordsVal s₃.mem base K.E.y K.M.n := by
      rw [va _ (by simp), ey]
    obtain vz : wordsVal t.mem base K.A.z K.M.n = wordsVal s₃.mem base K.E.z K.M.n := by
      rw [va _ (by simp), ez]
    obtain bnd : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal t.mem base x K.M.n < C.p := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [vx]; exact E₃.lt _ (by simp)
      · rw [vy]; exact E₃.lt _ (by simp)
      · rw [vz]; exact E₃.lt _ (by simp)
      · rw [ev]; exact hV.one_lt
    refine ⟨It, fin It fr, bnd, fun _ => ⟨bnd, ?_⟩⟩
    have hr := E₃.rep
    rw [zE₃] at hr
    have h1 : tmv C K.M.n base t K.A.z = 1 := by show toM _ _ _ = 1; rw [vz]; exact zE₃
    have h2 : tmv C K.M.n base t K.D.x = 1 := by show toM _ _ _ = 1; rw [ev]; exact hV.one
    have hx' : tmv C K.M.n base t K.A.x = tmv C K.M.n base s₃ K.E.x := by show toM _ _ _ = toM _ _ _; rw [vx]
    have hy' : tmv C K.M.n base t K.A.y = tmv C K.M.n base s₃ K.E.y := by show toM _ _ _ = toM _ _ _; rw [vy]
    rw [h1, h2, hx', hy']
    exact InvZ.of_rep1 hr
  · obtain rfl : i = 0 := by
      have := of_decide_eq_false h; unfold TCombCfg.hctr at this; omega_arith
    simp only [show ¬ (0 = 1) from by decide, ↓reduceIte]
    obtain ⟨hbnd, hq⟩ := hacc rfl
    obtain v₄ : ∀ x ∈ combWs K.toComb, tmv C K.M.n base s₄ x = tmv C K.M.n base s₃ x := fun x _ => by
      show toM _ _ _ = toM _ _ _; rw [m₄]
    refine WP.mono (zmadd_ok hL hC hV.unit hp0 hV.fn (P₄.mod hL hT hM) P₄.here (A := zmul z P) (Q := Qt)
      (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [m₄, e₃ _ (by simp)]; exact hbnd _ (by simp)
        · rw [m₄, e₃ _ (by simp)]; exact hbnd _ (by simp)
        · rw [m₄, e₃ _ (by simp)]; exact hbnd _ (by simp)
        · rw [m₄, e₃ _ (by simp)]; exact hbnd _ (by simp)
        · rw [m₄]; exact E₃.lt _ (by simp)
        · rw [m₄]; exact E₃.lt _ (by simp))
      (fun q => ⟨(hq q).1.congr fun x hx => by rw [m₄, e₃ x hx], hC.onCurve_zmul hP _,
        by rw [v₄ _ (by tcomb_mem), v₄ _ (by tcomb_mem), ← hEpt]; exact hC.onCurve_zmul hP _,
        (hq q).2.1, by rw [v₄ _ (by tcomb_mem), v₄ _ (by tcomb_mem), ← hEpt]; exact (hq q).2.2⟩))
      fun t ⟨It, _, bnd, zt⟩ fr => ?_
    refine ⟨P₄.of_hpre It, fin (P₄.of_hpre It) fr, bnd, fun q => ?_⟩
    have z4 := zt q
    rw [v₄ _ (by tcomb_mem), v₄ _ (by tcomb_mem), ← hEpt, hC.add_zmul hP] at z4
    exact z4

end


/-! ## A round -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size J w' B ptrT nb tslot : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))} {ws : List (BitVec 64)}

/-- Round `i`, from `esi = J + 2²² i`: its top comb (`ltop_ok`), comb `J - 1`'s entry, the
woven steps (`wstep_ok`) and comb `0`'s addition, for the sums neither `O` nor the entry added
(`hs`, where `Q` holds); then after round `1`, the doubling and `esi = J` (`ZF` clear), and after
round `0`, `ZF` set. -/
theorem lround_ok (hH : HLay K size 2 J) (hEt : ELay (K.topK J w' 0 ptrT) size) (hC : Law C)
    (hR : GRows C P (sSpec K.w J w') tbl) (hV : HVals K C P 2 J (tbl.take J)) (hw' : 2 ≤ w')
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hM : ModOkW K.M size C.p s₀.mem base)
    (hws : ws = tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J) ++
      tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p [tbl.getD J []])
    (hF : TCombFixed K C base size s₀ (B % 2 ^ K.kbytes) T ws)
    (hB : ∀ t < 2 * (K.w * J + w') + 1, s₀.mem (off base (K.bits + t)) = if B.testBit t then 1 else 0)
    (hBw : ∀ w ∈ combWx K, K.bits + (2 * (K.w * J + w') + 1) ≤ w.1 ∨ w.1 + w.2 ≤ K.bits)
    (hBs : K.bits + (2 * (K.w * J + w') + 1) ≤ size)
    (hpT : (s₀.mem.readW (off base ptrT) 32).setWidth 64 =
      T + BitVec.ofNat 64 (8 * (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J)).length))
    (hpW : ∀ w ∈ combWx K, ptrT + 4 ≤ w.1 ∨ w.1 + w.2 ≤ ptrT)
    (hT : TSlot K size tslot nb) (hnb : K.kbytes ≤ nb) (hnbB : 2 * (K.w * J + w') + 1 ≤ nb)
    (hpt : ptrT + 4 ≤ tslot ∨ tslot + 4 ≤ ptrT) (hn6 : K.M.n ≤ 6)
    (hops : ∀ op ∈ maddZIP K.S K.A K.E K.D.x, scalarP (opCode K.F op) = true)
    (hJ2 : 2 ≤ J) {i : Nat} (hi : i < 2) (hsp : SpOk (K.lRound J w' ptrT tslot) (20 + Mont.mulDepth K.F))
    {s : State} {z : Int} (I : HPreT K base size tslot s₀ (TCombCfg.hctr J i) s) (tb : TblMem s T ws)
    (Q : Nat → Prop)
    (hacc : i = 0 → (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal s.mem base x K.M.n < C.p) ∧
      (Q J → ZA K C base s (zmul z P) ∧ zmul z P ≠ .infinity ∧ zmul z P ≠ zmul (gDig B (J * K.w) w' i) P)) (hQ : ∀ j, 1 ≤ j → j ≤ J → Q (j - 1) → Q j)
    (hs : ∀ j, 1 ≤ j → j ≤ J → Q (j - 1) →
      zmul ((if i = 1 then 0 else z) + gPart B (sTs K.w J w') i j) P ≠ .infinity ∧
      zmul ((if i = 1 then 0 else z) + gPart B (sTs K.w J w') i j) P ≠ zmul (hDig B K.w 2 (j - 1) i) P) :
    WP isa (K.lRound J w' ptrT tslot) s fun t =>
      HPreT K base size tslot s₀ (if i = 1 then TCombCfg.hctr J 0 else TCombCfg.hctr 0 0) t ∧ TblMem t T ws ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal t.mem base x K.M.n < C.p) ∧
      (Q 0 → ZA K C base t (zmul (if i = 1 then 2 * gPart B (sTs K.w J w') 1 0
        else z + gPart B (sTs K.w J w') 0 0) P)) ∧ t.zf = some (decide (i = 0)) := by
  have hL := hH.lay
  have hnc8 := hH.nc8
  have hsz := hL.sz
  obtain hP := hR.onP
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  have hkJ := hH.kJ
  generalize hb : (if i = 1 then (0 : Int) else z) = b at hs
  unfold TCombCfg.lRound at hsp ⊢
  -- The top comb.
  refine WP.seq (WP.mono (ltop_ok (Qt := Q J) hH hEt hC hR hV hw' hpn hM hws hF hB hBw hBs hpT hpW hT hnbB hpt hi
    hsp.left I tb hacc) fun s₁ ⟨P₁, tb₁, bnd₁, za₁⟩ => ?_)
  rw [hb] at za₁
  -- `esi = J - 1 + 2²² i`.
  refine WP.seq (wp_addS (src := .imm _) rfl fun s₂ u₂ _ => ?_)
  obtain e₂ : s₂.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr J i) := by
    rw [u₂.gpr, P₁.esi]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, TCombCfg.hctr]
    omega_arith
  refine wp_decCounter (j := TCombCfg.hctr J i) (by unfold TCombCfg.hctr; omega_arith) e₂ fun s₃ e₃ k₃ m₃ => WP.block_nil ?_
  rw [show TCombCfg.hctr J i - 1 = TCombCfg.hctr (J - 1) i by unfold TCombCfg.hctr; omega_arith] at e₃
  obtain P₃ : HPreT K base size tslot s₀ (TCombCfg.hctr (J - 1) i) s₃ :=
    P₁.of_hpre ⟨P₁.scr.of_keeps (u₂.keeps.trans k₃) (by decide) (by decide), e₃,
      (u₂.keeps.trans k₃).mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..,
      by rw [m₃, u₂.mem]; exact Unch.refl _ _ _⟩
  obtain mv₃ : s₃.mem = s₁.mem := by rw [m₃, u₂.mem]
  obtain tb₃ : TblMem s₃ T ws := tb₁.unch (by rw [k₃.2.1, k₃.2.2, u₂.rd, u₂.wr]) (fun _ _ _ _ => by rw [mv₃])
  obtain hsp₀₃ : s₃.gpr .esp = s₀.gpr .esp := P₃.keep.1 _ (by decide)
  obtain tbF₃ : TblMem s₃ T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J)) := by
    have := tb₃; rw [hws] at this; exact TblMem.left this
  obtain hout := hF.out
  rw [hws] at hout
  -- Comb `J - 1`'s entry.
  obtain hsp₄ := hsp.right.right.left
  refine WP.seq (WP.withSp hsp₄ (by rw [hsp₀₃]; exact hF.sp_lo) (WP.mono (hentry_ok (B := B % 2 ^ K.kbytes)
    (c := J - 1) hH hC hV hpn P₃.scr (P₃.mod hL hT hM) hi (by omega_arith) e₃ (P₃.bits hL hkJ hT hnb hF)
    (P₃.zero hL hT hF) (P₃.tsym hL hT hF) tbF₃ (out_left hout) (fun _ => disj_left (by have := hF.apart4 (P₃.keep.1 _ (by decide)); rw [hws] at this; exact this))) fun s₄ ⟨E₄, zE₄⟩ fr₄ => ?_))
  rw [hH.kbytes, hDig_mod (by omega_arith) hi] at E₄
  obtain P₄ : HPreT K base size tslot s₀ (TCombCfg.hctr (J - 1) i) s₄ := P₃.of_hpre (EPost.hpre P₃.here E₄)
  obtain e₄ : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal s₄.mem base x K.M.n = wordsVal s₁.mem base x K.M.n :=
    fun x hx => by
      obtain ⟨hxw, hxn⟩ := en_apart hL hx
      rw [keep_of hL en_ws E₄.unch hxw hxn, mv₃]
  obtain W₄ : WInv K C P base size tslot B T ws s₀ i (Q J) (b + gPart B (sTs K.w J w') i J) (J - 1) s₄ :=
    ⟨P₄, hF.tblAt (by rw [P₃.keep.2.2]) hsp₀₃ tb₃ (by rw [E₄.keep.2.1, E₄.keep.2.2]) fr₄,
      fun x hx => by rw [e₄ x hx]; exact bnd₁ x hx,
      fun q => by rw [gPart_topS]; exact (za₁ q).congr e₄,
      fun x hx => E₄.lt x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with h | h <;> simp [h]),
      entry_affine hC E₄.rep zE₄⟩
  -- The woven steps.
  obtain hsp₅ := hsp.right.right.right.left
  refine WP.seq (WP.mono (countLoop_ok (n := J - 1)
    (Inv := fun j t => WInv K C P base size tslot B T ws s₀ i (Q (j + 1)) (b + gPart B (sTs K.w J w') i (j + 1)) j t)
    (fun j t h1 h2 It => WP.mono (wstep_ok (Q' := Q j) hH hC hV hpn hM hws hF hT hnb hn6 hops (spOk_ofLoop hsp₅) hi h1
      (by omega_arith) It (fun q => hQ (j + 1) (by omega_arith) (by omega_arith) (by rw [Nat.add_sub_cancel]; exact q))
      (fun q => by
        have := hs (j + 1) (by omega_arith) (by omega_arith) (by rw [Nat.add_sub_cancel]; exact q)
        rwa [Nat.add_sub_cancel] at this)) fun u ⟨Wu, zu⟩ => ⟨by
        rw [Nat.sub_add_cancel h1]
        have e := gPart_stepS (B := B) (w := K.w) (J := J) (w' := w') (i := i) (j := j + 1) (by omega_arith)
          (by omega_arith)
        rw [Nat.add_sub_cancel] at e
        rw [e, ← Int.add_assoc]; exact Wu, zu⟩)
    (fun t It => It) (by omega_arith) (by rw [Nat.sub_add_cancel (by omega_arith : 1 ≤ J)]; exact W₄))
    fun s₅ W₅ => ?_)
  simp only [Nat.zero_add] at W₅
  -- Comb `0`'s addition.
  obtain hsp₆ := hsp.right.right.right.right.left
  obtain hsp₀₅ : s₅.gpr .esp = s₀.gpr .esp := W₅.pre.keep.1 _ (by decide)
  refine WP.seq (WP.withSp hsp₆ (by rw [hsp₀₅]; exact hF.sp_lo) (WP.mono (zmadd_ok hL hC hV.unit hp0 hV.fn
    (W₅.pre.mod hL hT hM) W₅.pre.here (A := zmul (b + gPart B (sTs K.w J w') i 1) P) (Q := Q 0) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact W₅.bnd _ (by simp)
      · exact W₅.bnd _ (by simp)
      · exact W₅.bnd _ (by simp)
      · exact W₅.bnd _ (by simp)
      · exact W₅.elt _ (by simp)
      · exact W₅.elt _ (by simp))
    (fun q => ⟨W₅.acc (hQ 1 (Nat.le_refl _) (by omega_arith) q), hC.onCurve_zmul hP _,
      by rw [← W₅.ept]; exact hC.onCurve_zmul hP _, (hs 1 (Nat.le_refl _) (by omega_arith) q).1,
      by rw [← W₅.ept]; exact (hs 1 (Nat.le_refl _) (by omega_arith) q).2⟩))
    fun s₆ ⟨P₆, k₆, bnd₆, za₆⟩ fr₆ => ?_))
  rw [← W₅.ept, hC.add_zmul hP, Int.add_assoc, ← gPart_stepS (Nat.le_refl _) (by omega_arith)] at za₆
  obtain Q₆ : HPreT K base size tslot s₀ (TCombCfg.hctr 0 i) s₆ := W₅.pre.of_hpre P₆
  obtain tb₆ : TblMem s₆ T ws := hF.tblAt W₅.pre.keep.2.2 hsp₀₅ W₅.tab (by rw [k₆.rd, k₆.wr]) fr₆
  -- `ZF` for round `0`.
  refine WP.seq (wp_testCounter (by unfold TCombCfg.hctr; omega_arith) Q₆.esi fun s₇ f₇ z₇ => WP.block_nil ?_)
  obtain Q₇ : HPreT K base size tslot s₀ (TCombCfg.hctr 0 i) s₇ :=
    Q₆.of_hpre ⟨Q₆.scr.of_keeps (f₇.keeps []) (by decide) (by decide), by rw [f₇.gpr]; exact Q₆.esi,
      f₇.keeps _, by rw [f₇.mem]; exact Unch.refl _ _ _⟩
  obtain tb₇ : TblMem s₇ T ws := tb₆.unch (by rw [f₇.rd, f₇.wr]) (fun _ _ _ _ => by rw [f₇.mem])
  obtain m₇ : s₇.mem = s₆.mem := f₇.mem
  refine WP.ite _ z₇ (fun h => ?_) (fun h => ?_)
  · obtain rfl : i = 0 := by have := of_decide_eq_true h; unfold TCombCfg.hctr at this; omega_arith
    simp only [show ¬ (0 = 1) from by decide, ↓reduceIte] at hb ⊢
    refine WP.block_nil ⟨Q₇, tb₇, fun x hx => by rw [m₇]; exact bnd₆ x hx,
      fun q => by rw [hb]; exact (za₆ q).congr fun x _ => by rw [m₇], by rw [z₇, h]; rfl⟩
  · obtain rfl : i = 1 := by have := of_decide_eq_false h; unfold TCombCfg.hctr at this; omega_arith
    simp only [↓reduceIte] at hb ⊢
    subst hb
    rw [Int.zero_add] at za₆
    -- The doubling.
    obtain hroS : ∀ x ∈ combRo K.toComb, wordsVal s₇.mem base x K.M.n = wordsVal s₀.mem base x K.M.n :=
      Q₇.ro hL hT
    obtain ha₇ : tmv C K.M.n base s₇ K.S.a = Fin.ofNat C.p C.a := by
      show toM _ _ _ = _; rw [hroS _ (by simp [combRo, TCombCfg.toComb])]; exact hF.a
    obtain hal₇ : wordsVal s₇.mem base K.S.a K.M.n < C.p := by
      rw [hroS _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    obtain hsp₈ := (spOk_ofIteE hsp.right.right.right.right.right.right).left
    obtain hsp₀₇ : s₇.gpr .esp = s₀.gpr .esp := Q₇.keep.1 _ (by decide)
    refine WP.seq (WP.withSp hsp₈ (by rw [hsp₀₇]; exact hF.sp_lo) (WP.mono (zdbl_ok hL hC hV.unit hp0 hV.fn
      (Q₇.mod hL hT hM) Q₇.here (A := zmul (gPart B (sTs K.w J w') 1 0) P) (Q := Q 0)
      (fun x hx => by rw [m₇]; exact bnd₆ x hx) hal₇ ha₇
      (fun q => ⟨(za₆ q).congr fun x _ => by rw [m₇], hC.onCurve_zmul hP _⟩)) fun s₈ ⟨P₈, k₈, bnd₈, za₈⟩ fr₈ => ?_))
    rw [hC.add_zmul hP, show gPart B (sTs K.w J w') 1 0 + gPart B (sTs K.w J w') 1 0 =
      2 * gPart B (sTs K.w J w') 1 0 by omega_using []] at za₈
    obtain Q₈ : HPreT K base size tslot s₀ (TCombCfg.hctr 0 1) s₈ := Q₇.of_hpre P₈
    obtain tb₈ : TblMem s₈ T ws := hF.tblAt Q₇.keep.2.2 hsp₀₇ tb₇ (by rw [k₈.rd, k₈.wr]) fr₈
    refine WP.mono (nextRound_ok s₈ (i := 1) (by decide) (by decide) hnc8 hH.nc1 Q₈.esi)
      fun t ⟨gt, zt, kt⟩ => ⟨Q₈.of_hpre ⟨Q₈.scr.of_keeps kt.keeps (by decide) (by decide), gt,
        kt.keeps.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..,
        by rw [kt.2.1]; exact Unch.refl _ _ _⟩,
      tb₈.unch (by rw [kt.2.2.1, kt.2.2.2]) (fun _ _ _ _ => by rw [kt.2.1]),
      fun x hx => by rw [kt.2.1]; exact bnd₈ x hx,
      fun q => (za₈ q).congr fun x _ => by rw [kt.2.1], by rw [zt]; rfl⟩

/-! ## A round's pieces, for the runs of the constant time -/

/-- `esi = J - 1 + 2²² i`, from `esi = 2²² i`. -/
theorem ladv_ok {s₀ s : State} {J i : Nat} (hJ : 1 ≤ J ∧ J < 256) (hi : i < 2)
    (I : HPreT K base size tslot s₀ (TCombCfg.hctr 0 i) s) (tb : TblMem s T ws)
    (bnd : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal s.mem base x K.M.n < C.p) :
    WP isa (.block [.alu .add .esi (.imm (BitVec.ofNat 32 J)), decCounter]) s fun t =>
      HPreT K base size tslot s₀ (TCombCfg.hctr (J - 1) i) t ∧ TblMem t T ws ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal t.mem base x K.M.n < C.p) := by
  refine wp_addS (src := .imm _) rfl fun s₂ u₂ _ => ?_
  obtain e₂ : s₂.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr J i) := by
    rw [u₂.gpr, I.esi]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, TCombCfg.hctr]
    omega_arith
  refine wp_decCounter (j := TCombCfg.hctr J i) (by unfold TCombCfg.hctr; omega_arith) e₂ fun s₃ e₃ k₃ m₃ =>
    WP.block_nil ?_
  rw [show TCombCfg.hctr J i - 1 = TCombCfg.hctr (J - 1) i by unfold TCombCfg.hctr; omega_arith] at e₃
  exact ⟨I.of_hpre ⟨I.scr.of_keeps (u₂.keeps.trans k₃) (by decide) (by decide), e₃,
      (u₂.keeps.trans k₃).mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..,
      by rw [m₃, u₂.mem]; exact Unch.refl _ _ _⟩,
    tb.unch (by rw [k₃.2.1, u₂.rd, k₃.2.2, u₂.wr]) (fun _ _ _ _ => by rw [m₃, u₂.mem]),
    fun x hx => by rw [m₃, u₂.mem]; exact bnd x hx⟩

/-- Comb `J - 1`'s entry, the woven steps' start. -/
theorem lent_ok (hH : HLay K size 2 J) (hC : Law C) (hV : HVals K C P 2 J (tbl.take J))
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hM : ModOkW K.M size C.p s₀.mem base)
    (hws : ws = tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J) ++
      tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p [tbl.getD J []])
    (hF : TCombFixed K C base size s₀ (B % 2 ^ K.kbytes) T ws) (hT : TSlot K size tslot nb)
    (hnb : K.kbytes ≤ nb) (hJ2 : 2 ≤ J) {i : Nat} (hi : i < 2) (hsp : SpOk (K.hentry 2) (20 + Mont.mulDepth K.F)) {s : State}
    (I : HPreT K base size tslot s₀ (TCombCfg.hctr (J - 1) i) s) (tb : TblMem s T ws)
    (bnd : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal s.mem base x K.M.n < C.p) :
    WP isa (K.hentry 2) s (WInv K C P base size tslot B T ws s₀ i False 0 (J - 1)) := by
  have hL := hH.lay
  have hkJ := hH.kJ
  obtain hsp₀ : s.gpr .esp = s₀.gpr .esp := I.keep.1 _ (by decide)
  obtain tbF : TblMem s T (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J)) := by
    have := tb; rw [hws] at this; exact TblMem.left this
  obtain hout := hF.out
  rw [hws] at hout
  refine WP.withSp hsp (by rw [hsp₀]; exact hF.sp_lo) (WP.mono (hentry_ok (B := B % 2 ^ K.kbytes)
    (c := J - 1) hH hC hV hpn I.scr (I.mod hL hT hM) hi (by omega_arith) I.esi (I.bits hL hkJ hT hnb hF)
    (I.zero hL hT hF) (I.tsym hL hT hF) tbF (out_left hout) (fun _ => disj_left (by have := hF.apart4 (I.keep.1 _ (by decide)); rw [hws] at this; exact this))) fun t ⟨E, zE⟩ fr => ?_)
  rw [hH.kbytes, hDig_mod (by omega_arith) hi] at E
  obtain e : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal t.mem base x K.M.n = wordsVal s.mem base x K.M.n :=
    fun x hx => by
      obtain ⟨hxw, hxn⟩ := en_apart hL hx
      rw [keep_of hL en_ws E.unch hxw hxn]
  exact ⟨I.of_hpre (EPost.hpre I.here E), hF.tblAt I.keep.2.2 hsp₀ tb (by rw [E.keep.2.1, E.keep.2.2]) fr,
    fun x hx => by rw [e x hx]; exact bnd x hx, False.elim,
    fun x hx => E.lt x (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with h | h <;> simp [h]),
    entry_affine hC E.rep zE⟩

/-- Comb `0`'s addition, after the woven steps. -/
theorem lmadd_ok (hH : HLay K size 2 J) (hC : Law C) (hV : HVals K C P 2 J (tbl.take J)) {s₀ : State}
    (hM : ModOkW K.M size C.p s₀.mem base) (hF : TCombFixed K C base size s₀ (B % 2 ^ K.kbytes) T ws)
    (hT : TSlot K size tslot nb) {i : Nat} (hsp : SpOk K.maddS (20 + Mont.mulDepth K.F)) {z : Int} {s : State}
    (W : WInv K C P base size tslot B T ws s₀ i False z 0 s) :
    WP isa K.maddS s fun t => HPreT K base size tslot s₀ (TCombCfg.hctr 0 i) t ∧ TblMem t T ws ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal t.mem base x K.M.n < C.p) := by
  have hL := hH.lay
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hsp₀ : s.gpr .esp = s₀.gpr .esp := W.pre.keep.1 _ (by decide)
  refine WP.withSp hsp (by rw [hsp₀]; exact hF.sp_lo) (WP.mono (zmadd_ok hL hC hV.unit hp0 hV.fn
    (W.pre.mod hL hT hM) W.pre.here (A := zmul z P) (Q := False) (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact W.bnd _ (by simp)
      · exact W.bnd _ (by simp)
      · exact W.bnd _ (by simp)
      · exact W.bnd _ (by simp)
      · exact W.elt _ (by simp)
      · exact W.elt _ (by simp)) False.elim) fun t ⟨P₆, k₆, bnd₆, _⟩ fr => ?_)
  exact ⟨W.pre.of_hpre P₆, hF.tblAt W.pre.keep.2.2 hsp₀ W.tab (by rw [k₆.rd, k₆.wr]) fr, bnd₆⟩

/-- A round's end: `ZF` for round `0`, else the doubling and the counter of round `0`. -/
theorem lrtail_ok (hH : HLay K size 2 J) (hC : Law C) (hV : HVals K C P 2 J (tbl.take J)) {s₀ : State}
    (hM : ModOkW K.M size C.p s₀.mem base) (hF : TCombFixed K C base size s₀ (B % 2 ^ K.kbytes) T ws)
    (hT : TSlot K size tslot nb) {i : Nat} (hi : i < 2)
    (hsp : SpOk (.seq (.block [testCounter]) <| .ite .e (.block []) <| .seq (fprog K.F (dblZAIP K.S K.A K.D.x)) <|
      .block [.alu .sub .esi (.imm (BitVec.ofNat 32 4194304)), .alu .add .esi (.imm (BitVec.ofNat 32 J)),
        testCounter]) (20 + Mont.mulDepth K.F)) {s : State}
    (I : HPreT K base size tslot s₀ (TCombCfg.hctr 0 i) s) (tb : TblMem s T ws)
    (bnd : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal s.mem base x K.M.n < C.p) :
    WP isa (.seq (.block [testCounter]) <| .ite .e (.block []) <| .seq (fprog K.F (dblZAIP K.S K.A K.D.x)) <|
      .block [.alu .sub .esi (.imm (BitVec.ofNat 32 4194304)), .alu .add .esi (.imm (BitVec.ofNat 32 J)),
        testCounter]) s fun t =>
      HPreT K base size tslot s₀ (if i = 1 then TCombCfg.hctr J 0 else TCombCfg.hctr 0 0) t ∧ TblMem t T ws ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal t.mem base x K.M.n < C.p) ∧
      t.zf = some (decide (i = 0)) := by
  have hL := hH.lay
  have hnc8 := hH.nc8
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  refine WP.seq (wp_testCounter (by unfold TCombCfg.hctr; omega_arith) I.esi fun s₇ f₇ z₇ => WP.block_nil ?_)
  obtain Q₇ : HPreT K base size tslot s₀ (TCombCfg.hctr 0 i) s₇ :=
    I.of_hpre ⟨I.scr.of_keeps (f₇.keeps []) (by decide) (by decide), by rw [f₇.gpr]; exact I.esi,
      f₇.keeps _, by rw [f₇.mem]; exact Unch.refl _ _ _⟩
  obtain tb₇ : TblMem s₇ T ws := tb.unch (by rw [f₇.rd, f₇.wr]) (fun _ _ _ _ => by rw [f₇.mem])
  obtain m₇ : s₇.mem = s.mem := f₇.mem
  refine WP.ite _ z₇ (fun h => ?_) (fun h => ?_)
  · obtain rfl : i = 0 := by have := of_decide_eq_true h; unfold TCombCfg.hctr at this; omega_arith
    simp only [show ¬ (0 = 1) from by decide, ↓reduceIte]
    exact WP.block_nil ⟨Q₇, tb₇, fun x hx => by rw [m₇]; exact bnd x hx, by rw [z₇, h]; rfl⟩
  · obtain rfl : i = 1 := by have := of_decide_eq_false h; unfold TCombCfg.hctr at this; omega_arith
    simp only [↓reduceIte]
    obtain hroS : ∀ x ∈ combRo K.toComb, wordsVal s₇.mem base x K.M.n = wordsVal s₀.mem base x K.M.n :=
      Q₇.ro hL hT
    obtain ha₇ : tmv C K.M.n base s₇ K.S.a = Fin.ofNat C.p C.a := by
      show toM _ _ _ = _; rw [hroS _ (by simp [combRo, TCombCfg.toComb])]; exact hF.a
    obtain hal₇ : wordsVal s₇.mem base K.S.a K.M.n < C.p := by
      rw [hroS _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    obtain hsp₈ := (spOk_ofIteE hsp.right).left
    obtain hsp₀₇ : s₇.gpr .esp = s₀.gpr .esp := Q₇.keep.1 _ (by decide)
    refine WP.seq (WP.withSp hsp₈ (by rw [hsp₀₇]; exact hF.sp_lo) (WP.mono (zdbl_ok hL hC hV.unit hp0 hV.fn
      (Q₇.mod hL hT hM) Q₇.here (A := zmul 0 P) (Q := False)
      (fun x hx => by rw [m₇]; exact bnd x hx) hal₇ ha₇ False.elim) fun s₈ ⟨P₈, k₈, bnd₈, _⟩ fr₈ => ?_))
    obtain Q₈ : HPreT K base size tslot s₀ (TCombCfg.hctr 0 1) s₈ := Q₇.of_hpre P₈
    obtain tb₈ : TblMem s₈ T ws := hF.tblAt Q₇.keep.2.2 hsp₀₇ tb₇ (by rw [k₈.rd, k₈.wr]) fr₈
    refine WP.mono (nextRound_ok s₈ (i := 1) (by decide) (by decide) hnc8 hH.nc1 Q₈.esi)
      fun t ⟨gt, zt, kt⟩ => ⟨Q₈.of_hpre ⟨Q₈.scr.of_keeps kt.keeps (by decide) (by decide), gt,
        kt.keeps.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..,
        by rw [kt.2.1]; exact Unch.refl _ _ _⟩,
      tb₈.unch (by rw [kt.2.2.1, kt.2.2.2]) (fun _ _ _ _ => by rw [kt.2.1]),
      fun x hx => by rw [kt.2.1]; exact bnd₈ x hx, by rw [zt]; rfl⟩

end


/-! ## The rounds one loop, without weaving (`TCombCfg.combSL`) -/

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size J w' B ptrT nb tslot : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))} {ws : List (BitVec 64)}

/-- At counter `esi = hctr j i` of round `i`: `TCombS.SInv`, but what the rounds keep since `s₀`
is `HPreT`'s, as the top comb (`ltop_ok`) leaves it. -/
structure LInv (K : TCombCfg) (C : Curve) (P : Point C) (base : Addr) (size tslot : Nat) (T : Addr)
    (ws : List (BitVec 64)) (s₀ : State) (i : Nat) (Q : Prop) (z : Int) (j : Nat) (s : State) : Prop where
  pre : HPreT K base size tslot s₀ (TCombCfg.hctr j i) s
  tab : TblMem s T ws
  bnd : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal s.mem base x K.M.n < C.p
  acc : Q → ZA K C base s (zmul z P)

/-- `esi = J + 2²² i`, from `esi = 2²² i`: `LInv` at comb `J`. -/
theorem ladvL_ok {s₀ s : State} {J i : Nat} (hJ : 1 ≤ J ∧ J < 256) (hi : i < 2)
    (I : HPreT K base size tslot s₀ (TCombCfg.hctr 0 i) s) (tb : TblMem s T ws)
    (bnd : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal s.mem base x K.M.n < C.p) {Q : Prop} {z : Int}
    (hz : Q → ZA K C base s (zmul z P)) :
    WP isa (.block [.alu .add .esi (.imm (BitVec.ofNat 32 J))]) s fun t =>
      LInv K C P base size tslot T ws s₀ i Q z J t := by
  refine wp_addS (src := .imm _) rfl fun s₂ u₂ _ => WP.block_nil ?_
  obtain e₂ : s₂.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr J i) := by
    rw [u₂.gpr, I.esi]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, TCombCfg.hctr]
    omega_arith
  exact ⟨I.of_hpre ⟨I.scr.of_keeps u₂.keeps (by decide) (by decide), e₂,
      u₂.keeps.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..,
      by rw [u₂.mem]; exact Unch.refl _ _ _⟩,
    tb.unch (by rw [u₂.rd, u₂.wr]) (fun _ _ _ _ => by rw [u₂.mem]),
    fun x hx => by rw [u₂.mem]; exact bnd x hx, fun q => (hz q).congr fun x _ => by rw [u₂.mem]⟩

/-- Comb `j - 1` of round `i`: `TCombS.stepS_ok`, from `LInv`. -/
theorem lstep_ok (hH : HLay K size 2 J) (hC : Law C) (hV : HVals K C P 2 J (tbl.take J))
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hM : ModOkW K.M size C.p s₀.mem base)
    (hws : ws = tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J) ++
      tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p [tbl.getD J []])
    (hF : TCombFixed K C base size s₀ (B % 2 ^ K.kbytes) T ws) (hT : TSlot K size tslot nb)
    (hnb : K.kbytes ≤ nb) (hsp : SpOk K.stepS (20 + Mont.mulDepth K.F))
    {i : Nat} (hi : i < 2) {j : Nat} (h1 : 1 ≤ j) (hj : j ≤ J) {z : Int} {Q Q' : Prop} {s : State}
    (I : LInv K C P base size tslot T ws s₀ i Q z j s) (hQ : Q' → Q)
    (hs : Q' → zmul z P ≠ .infinity ∧ zmul z P ≠ zmul (hDig B K.w 2 (j - 1) i) P) :
    WP isa K.stepS s fun t =>
      LInv K C P base size tslot T ws s₀ i Q' (z + hDig B K.w 2 (j - 1) i) (j - 1) t ∧
        t.zf = some (decide (j - 1 = 0)) := by
  have hL := hH.lay
  have hnc8 := hH.nc8
  have hkJ := hH.kJ
  obtain hP := hV.hamb.onP
  obtain hp1 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hsp₀ : s.gpr .esp = s₀.gpr .esp := I.pre.keep.1 _ (by decide)
  have hwr₀ : s.wr = s₀.wr := I.pre.keep.2.2
  refine WP.withSp hsp (by rw [hsp₀]; exact hF.sp_lo) ?_
  unfold TCombCfg.stepS
  refine WP.seq (wp_decCounter (j := TCombCfg.hctr j i) (by unfold TCombCfg.hctr; omega_arith) I.pre.esi
    fun s₁ e₁ k₁ m₁ => WP.block_nil ?_)
  rw [show TCombCfg.hctr j i - 1 = TCombCfg.hctr (j - 1) i by unfold TCombCfg.hctr; omega_arith] at e₁
  obtain I₁ : HPreT K base size tslot s₀ (TCombCfg.hctr (j - 1) i) s₁ :=
    I.pre.of_hpre ⟨I.pre.scr.of_keeps k₁ (by decide), e₁, k₁.mono fun r hr => by
      rw [List.mem_singleton.mp hr]; exact List.mem_cons_self .., by rw [m₁]; exact Unch.refl _ _ _⟩
  obtain tb₁ : TblMem s₁ T ws := I.tab.unch (by rw [k₁.2.1, k₁.2.2]) (fun _ _ _ _ => by rw [m₁])
  rw [hws] at tb₁
  obtain hout := hF.out
  rw [hws] at hout
  refine WP.seq (WP.mono (hentry_ok hH hC hV hpn I₁.scr (I₁.mod hL hT hM) hi (by omega_arith) e₁
    (I₁.bits hL hkJ hT hnb hF) (I₁.zero hL hT hF) (I₁.tsym hL hT hF) (TblMem.left tb₁) (out_left hout)
    (fun _ => disj_left (by have := hF.apart4 (I₁.keep.1 _ (by decide)); rw [hws] at this; exact this)))
    fun s₃ ⟨E₃, zE₃⟩ => ?_)
  rw [hH.kbytes, hDig_mod (by omega_arith) hi] at E₃
  obtain P₃ : HPreT K base size tslot s₀ (TCombCfg.hctr (j - 1) i) s₃ := I₁.of_hpre (EPost.hpre I₁.here E₃)
  obtain e₃ : ∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal s₃.mem base x K.M.n = wordsVal s.mem base x K.M.n :=
    fun x hx => by
      obtain ⟨hxw, hxn⟩ := en_apart hL hx
      rw [keep_of hL en_ws E₃.unch hxw hxn, m₁]
  obtain hEpt : zmul (hDig B K.w 2 (j - 1) i) P =
      .affine (tmv C K.M.n base s₃ K.E.x) (tmv C K.M.n base s₃ K.E.y) := entry_affine hC E₃.rep zE₃
  refine WP.seq (WP.mono (zmadd_ok hL hC hV.unit hp1 hV.fn (P₃.mod hL hT hM) P₃.here (A := zmul z P) (Q := Q')
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [e₃ _ (by simp)]; exact I.bnd _ (by simp)
      · rw [e₃ _ (by simp)]; exact I.bnd _ (by simp)
      · rw [e₃ _ (by simp)]; exact I.bnd _ (by simp)
      · rw [e₃ _ (by simp)]; exact I.bnd _ (by simp)
      · exact E₃.lt _ (by simp)
      · exact E₃.lt _ (by simp))
    (fun hq => ⟨(I.acc (hQ hq)).congr e₃, hC.onCurve_zmul hP _, by rw [← hEpt]; exact hC.onCurve_zmul hP _,
      (hs hq).1, by rw [← hEpt]; exact (hs hq).2⟩)) fun s₄ ⟨P₄, _, bnd₄, za₄⟩ => ?_)
  obtain Q₄ : HPreT K base size tslot s₀ (TCombCfg.hctr (j - 1) i) s₄ := P₃.of_hpre P₄
  refine WP.mono (hlast_ok s₄ (c := j - 1) (by omega_arith) Q₄.esi) fun t ⟨zt, kt⟩ fr => ⟨⟨?_, ?_, ?_, ?_⟩, zt⟩
  · exact Q₄.of_hpre ⟨Q₄.scr.of_keeps kt.keeps (by decide) (by decide), by rw [kt.1 _ (by decide)]; exact Q₄.esi,
      kt.keeps.mono fun r hr => by
        rw [List.mem_singleton.mp hr]; exact clob_powClob _ (by simp [clob]), by rw [kt.2.1]; exact Unch.refl _ _ _⟩
  · exact hF.tblAt hwr₀ hsp₀ I.tab (by rw [kt.2.2.1, kt.2.2.2, Q₄.keep.2.1, Q₄.keep.2.2, I.pre.keep.2.1,
      I.pre.keep.2.2]) fr
  · intro x hx; rw [kt.2.1]; exact bnd₄ x hx
  · intro hq
    have z4 := za₄ hq
    rw [← hEpt, hC.add_zmul hP] at z4
    exact z4.congr fun x _ => by rw [kt.2.1]

/-- A round of `combSL`, from `esi = J + 2²² i`: `lround_ok`'s, its full combs `stepS` (`lstep_ok`). -/
theorem lroundL_ok (hH : HLay K size 2 J) (hEt : ELay (K.topK J w' 0 ptrT) size) (hC : Law C)
    (hR : GRows C P (sSpec K.w J w') tbl) (hV : HVals K C P 2 J (tbl.take J)) (hw' : 2 ≤ w')
    (hpn : C.p < 2 ^ (64 * K.M.n)) {s₀ : State} (hM : ModOkW K.M size C.p s₀.mem base)
    (hws : ws = tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J) ++
      tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p [tbl.getD J []])
    (hF : TCombFixed K C base size s₀ (B % 2 ^ K.kbytes) T ws)
    (hB : ∀ t < 2 * (K.w * J + w') + 1, s₀.mem (off base (K.bits + t)) = if B.testBit t then 1 else 0)
    (hBw : ∀ w ∈ combWx K, K.bits + (2 * (K.w * J + w') + 1) ≤ w.1 ∨ w.1 + w.2 ≤ K.bits)
    (hBs : K.bits + (2 * (K.w * J + w') + 1) ≤ size)
    (hpT : (s₀.mem.readW (off base ptrT) 32).setWidth 64 =
      T + BitVec.ofNat 64 (8 * (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J)).length))
    (hpW : ∀ w ∈ combWx K, ptrT + 4 ≤ w.1 ∨ w.1 + w.2 ≤ ptrT)
    (hT : TSlot K size tslot nb) (hnb : K.kbytes ≤ nb) (hnbB : 2 * (K.w * J + w') + 1 ≤ nb)
    (hpt : ptrT + 4 ≤ tslot ∨ tslot + 4 ≤ ptrT) {i : Nat} (hi : i < 2) (hsp : SpOk (K.lRoundL J w' ptrT) (20 + Mont.mulDepth K.F))
    {s : State} {z : Int} (I : HPreT K base size tslot s₀ (TCombCfg.hctr J i) s) (tb : TblMem s T ws)
    (Q : Nat → Prop)
    (hacc : i = 0 → (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal s.mem base x K.M.n < C.p) ∧
      (Q J → ZA K C base s (zmul z P) ∧ zmul z P ≠ .infinity ∧ zmul z P ≠ zmul (gDig B (J * K.w) w' i) P))
    (hQ : ∀ j, 1 ≤ j → j ≤ J → Q (j - 1) → Q j)
    (hs : ∀ j, 1 ≤ j → j ≤ J → Q (j - 1) →
      zmul ((if i = 1 then 0 else z) + gPart B (sTs K.w J w') i j) P ≠ .infinity ∧
      zmul ((if i = 1 then 0 else z) + gPart B (sTs K.w J w') i j) P ≠ zmul (hDig B K.w 2 (j - 1) i) P) :
    WP isa (K.lRoundL J w' ptrT) s fun t =>
      HPreT K base size tslot s₀ (if i = 1 then TCombCfg.hctr J 0 else TCombCfg.hctr 0 0) t ∧ TblMem t T ws ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal t.mem base x K.M.n < C.p) ∧
      (Q 0 → ZA K C base t (zmul (if i = 1 then 2 * gPart B (sTs K.w J w') 1 0
        else z + gPart B (sTs K.w J w') 0 0) P)) ∧ t.zf = some (decide (i = 0)) := by
  have hL := hH.lay
  have hnc8 := hH.nc8
  have hJ1 := hH.nc1
  obtain hP := hR.onP
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  generalize hb : (if i = 1 then (0 : Int) else z) = b at hs
  unfold TCombCfg.lRoundL at hsp ⊢
  -- The top comb.
  refine WP.seq (WP.mono (ltop_ok (Qt := Q J) hH hEt hC hR hV hw' hpn hM hws hF hB hBw hBs hpT hpW hT hnbB hpt hi
    hsp.left I tb hacc) fun s₁ ⟨P₁, tb₁, bnd₁, za₁⟩ => ?_)
  rw [hb] at za₁
  -- `esi = J + 2²² i`.
  refine WP.seq (wp_addS (src := .imm _) rfl fun s₂ u₂ _ => WP.block_nil ?_)
  obtain e₂ : s₂.gpr .esi = BitVec.ofNat 32 (TCombCfg.hctr J i) := by
    rw [u₂.gpr, P₁.esi]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, TCombCfg.hctr]
    omega_arith
  obtain L₂ : LInv K C P base size tslot T ws s₀ i (Q J) (b + gPart B (sTs K.w J w') i J) J s₂ :=
    ⟨P₁.of_hpre ⟨P₁.scr.of_keeps u₂.keeps (by decide) (by decide), e₂,
        u₂.keeps.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..,
        by rw [u₂.mem]; exact Unch.refl _ _ _⟩,
      tb₁.unch (by rw [u₂.rd, u₂.wr]) (fun _ _ _ _ => by rw [u₂.mem]), fun x hx => by rw [u₂.mem]; exact bnd₁ x hx,
      fun q => by rw [gPart_topS]; exact (za₁ q).congr fun x _ => by rw [u₂.mem]⟩
  -- Combs `J - 1` down to `0`.
  refine WP.seq (WP.mono (countLoop_ok (n := J)
    (Inv := fun j t => LInv K C P base size tslot T ws s₀ i (Q j) (b + gPart B (sTs K.w J w') i j) j t)
    (fun j t h1 h2 It => WP.mono (lstep_ok hH hC hV hpn hM hws hF hT hnb (spOk_ofLoop hsp.right.right.left) hi h1 h2
      It (hQ j h1 h2) (hs j h1 h2)) fun u ⟨Lu, zu⟩ => ⟨by rw [gPart_stepS h1 h2, ← Int.add_assoc]; exact Lu, zu⟩)
    (fun t It => It) hJ1 L₂) fun s₆ L₆ => ?_)
  obtain Q₆ : HPreT K base size tslot s₀ (TCombCfg.hctr 0 i) s₆ := L₆.pre
  obtain tb₆ : TblMem s₆ T ws := L₆.tab
  obtain bnd₆ := L₆.bnd
  obtain za₆ : Q 0 → ZA K C base s₆ (zmul (b + gPart B (sTs K.w J w') i 0) P) := L₆.acc
  -- `ZF` for round `0`.
  refine WP.seq (wp_testCounter (by unfold TCombCfg.hctr; omega_arith) Q₆.esi fun s₇ f₇ z₇ => WP.block_nil ?_)
  obtain Q₇ : HPreT K base size tslot s₀ (TCombCfg.hctr 0 i) s₇ :=
    Q₆.of_hpre ⟨Q₆.scr.of_keeps (f₇.keeps []) (by decide) (by decide), by rw [f₇.gpr]; exact Q₆.esi,
      f₇.keeps _, by rw [f₇.mem]; exact Unch.refl _ _ _⟩
  obtain tb₇ : TblMem s₇ T ws := tb₆.unch (by rw [f₇.rd, f₇.wr]) (fun _ _ _ _ => by rw [f₇.mem])
  obtain m₇ : s₇.mem = s₆.mem := f₇.mem
  refine WP.ite _ z₇ (fun h => ?_) (fun h => ?_)
  · obtain rfl : i = 0 := by have := of_decide_eq_true h; unfold TCombCfg.hctr at this; omega_arith
    simp only [show ¬ (0 = 1) from by decide, ↓reduceIte] at hb ⊢
    refine WP.block_nil ⟨Q₇, tb₇, fun x hx => by rw [m₇]; exact bnd₆ x hx,
      fun q => by rw [hb]; exact (za₆ q).congr fun x _ => by rw [m₇], by rw [z₇, h]; rfl⟩
  · obtain rfl : i = 1 := by have := of_decide_eq_false h; unfold TCombCfg.hctr at this; omega_arith
    simp only [↓reduceIte] at hb ⊢
    subst hb
    rw [Int.zero_add] at za₆
    -- The doubling.
    obtain hroS : ∀ x ∈ combRo K.toComb, wordsVal s₇.mem base x K.M.n = wordsVal s₀.mem base x K.M.n :=
      Q₇.ro hL hT
    obtain ha₇ : tmv C K.M.n base s₇ K.S.a = Fin.ofNat C.p C.a := by
      show toM _ _ _ = _; rw [hroS _ (by simp [combRo, TCombCfg.toComb])]; exact hF.a
    obtain hal₇ : wordsVal s₇.mem base K.S.a K.M.n < C.p := by
      rw [hroS _ (by simp [combRo, TCombCfg.toComb])]; exact hF.ro_lt _ (by simp [combRo, TCombCfg.toComb])
    obtain hsp₈ := (spOk_ofIteE hsp.right.right.right.right).left
    obtain hsp₀₇ : s₇.gpr .esp = s₀.gpr .esp := Q₇.keep.1 _ (by decide)
    refine WP.seq (WP.withSp hsp₈ (by rw [hsp₀₇]; exact hF.sp_lo) (WP.mono (zdbl_ok hL hC hV.unit hp0 hV.fn
      (Q₇.mod hL hT hM) Q₇.here (A := zmul (gPart B (sTs K.w J w') 1 0) P) (Q := Q 0)
      (fun x hx => by rw [m₇]; exact bnd₆ x hx) hal₇ ha₇
      (fun q => ⟨(za₆ q).congr fun x _ => by rw [m₇], hC.onCurve_zmul hP _⟩)) fun s₈ ⟨P₈, k₈, bnd₈, za₈⟩ fr₈ => ?_))
    rw [hC.add_zmul hP, show gPart B (sTs K.w J w') 1 0 + gPart B (sTs K.w J w') 1 0 =
      2 * gPart B (sTs K.w J w') 1 0 by omega_using []] at za₈
    obtain Q₈ : HPreT K base size tslot s₀ (TCombCfg.hctr 0 1) s₈ := Q₇.of_hpre P₈
    obtain tb₈ : TblMem s₈ T ws := hF.tblAt Q₇.keep.2.2 hsp₀₇ tb₇ (by rw [k₈.rd, k₈.wr]) fr₈
    refine WP.mono (nextRound_ok s₈ (i := 1) (by decide) (by decide) hnc8 hH.nc1 Q₈.esi)
      fun t ⟨gt, zt, kt⟩ => ⟨Q₈.of_hpre ⟨Q₈.scr.of_keeps kt.keeps (by decide) (by decide), gt,
        kt.keeps.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..,
        by rw [kt.2.1]; exact Unch.refl _ _ _⟩,
      tb₈.unch (by rw [kt.2.2.1, kt.2.2.2]) (fun _ _ _ _ => by rw [kt.2.1]),
      fun x hx => by rw [kt.2.1]; exact bnd₈ x hx,
      fun q => (za₈ q).congr fun x _ => by rw [kt.2.1], by rw [zt]; rfl⟩

end


/-! ## The comb -/

/-- Before round `k - 1` (`esi = J + 2²² (k - 1)`): the tables, and after round `1`, the doubled
accumulator; after the rounds (`k = 0`), the sum where `lastOk` holds. -/
def WRounds (K : TCombCfg) (C : Curve) (P : Point C) (base : Addr) (size tslot B J w' : Nat) (T : Addr)
    (ws : List (BitVec 64)) (s₀ : State) (lastOk : Prop) : Nat → State → Prop
  | 0, s => HPreT K base size tslot s₀ (TCombCfg.hctr 0 0) s ∧ TblMem s T ws ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal s.mem base x K.M.n < C.p) ∧
      (lastOk → ZA K C base s (zmul (2 * gPart B (sTs K.w J w') 1 0 + gPart B (sTs K.w J w') 0 0) P))
  | 1, s => HPreT K base size tslot s₀ (TCombCfg.hctr J 0) s ∧ TblMem s T ws ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z, K.D.x], wordsVal s.mem base x K.M.n < C.p) ∧
      ZA K C base s (zmul (2 * gPart B (sTs K.w J w') 1 0) P)
  | _, s => HPreT K base size tslot s₀ (TCombCfg.hctr J 1) s ∧ TblMem s T ws

section
variable {K : TCombCfg} {C : Curve} {P : Point C} {base : Addr} {size J w' B ptrT nb tslot : Nat} {T : Addr}
  {tbl : List (List (Nat × Nat))} {ws : List (BitVec 64)}

/-- The comb of `TCombCfg.combSW`: `combS_ok`'s, with the row's address at `tslot` too. -/
theorem combSW_ok (hH : HLay K size 2 J) (hEt : ELay (K.topK J w' 0 ptrT) size) (hC : Law C)
    (hR : GRows C P (sSpec K.w J w') tbl) (hV : HVals K C P 2 J (tbl.take J)) (hw' : 2 ≤ w')
    (hpn : C.p < 2 ^ (64 * K.M.n)) (hS : SSafe C (2 * (K.w * J + w'))) {s : State} (hs : Scr s base size (Mont.mulDepth K.F))
    (hM : ModOkW K.M size C.p s.mem base)
    (hws : ws = tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J) ++
      tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p [tbl.getD J []])
    (hF : TCombFixed K C base size s (B % 2 ^ K.kbytes) T ws)
    (hB : ∀ t < 2 * (K.w * J + w') + 1, s.mem (off base (K.bits + t)) = if B.testBit t then 1 else 0)
    (hBw : ∀ w ∈ combWx K, K.bits + (2 * (K.w * J + w') + 1) ≤ w.1 ∨ w.1 + w.2 ≤ K.bits)
    (hBs : K.bits + (2 * (K.w * J + w') + 1) ≤ ptrT)
    (hpW : ∀ w ∈ combWx K, ptrT + 4 ≤ w.1 ∨ w.1 + w.2 ≤ ptrT)
    (hpr : ∀ x ∈ K.M.mo :: combRo K.toComb, ptrT + 4 ≤ x ∨ x + 8 * K.M.n ≤ ptrT)
    (hpp : K.ptr + 4 ≤ ptrT) (hq : ptrT + 4 ≤ size)
    (hT : TSlot K size tslot nb) (hnb : K.kbytes ≤ nb) (hnbB : 2 * (K.w * J + w') + 1 ≤ nb)
    (hpt : ptrT + 4 ≤ tslot ∨ tslot + 4 ≤ ptrT) (hn6 : K.M.n ≤ 6)
    (hops : ∀ op ∈ maddZIP K.S K.A K.E K.D.x, scalarP (opCode K.F op) = true)
    (hJ2 : 2 ≤ J) (hsp : SpOk (K.combSW J w' ptrT tslot) (20 + Mont.mulDepth K.F)) :
    WP isa (K.combSW J w' ptrT tslot) s fun s' => KeepRegs (powClob) s s' ∧
      Unch base (combWx K ++ [(ptrT, 4), (tslot, 4)]) s.mem s'.mem ∧ ModOkW K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      (¬ (C.n : Int) ∣ (2 * gPart B (sTs K.w J w') 1 0 + gPart B (sTs K.w J w') 0 1 - gDig B 0 K.w 0) →
        Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
          (zmul (2 * gPart B (sTs K.w J w') 1 0 + gPart B (sTs K.w J w') 0 0) P)) := by
  have hL := hH.lay
  have hn := hs.nowrap
  have hsz := hL.sz
  have hJ1 := hH.nc1
  have hw := hL.w
  have hnn := hL.n
  obtain hP := hR.onP
  obtain h2P := hR.dbl
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hsl : ∀ x ∈ combSlots K.toComb, x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  unfold TCombCfg.combSW at hsp ⊢
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (afterPtr_ok hH hR hV hs hM hws hF hB hBs hpr hpp hq)
    fun s₁ ⟨k₁, U₁, hs₁, hF₁, hM₁, hB₁, hpT⟩ => ?_
  refine VG.X86.Wp.wp_movi fun s₂ u₂ => WP.block_nil ?_
  obtain hF₂ : TCombFixed K C base size s₂ (B % 2 ^ K.kbytes) T ws :=
    ⟨by show toM _ _ _ = _; rw [u₂.mem]; exact hF₁.a, fun x hx => by rw [u₂.mem]; exact hF₁.ro_lt x hx,
      by rw [u₂.mem]; exact hF₁.zero, fun t ht => by rw [u₂.mem]; exact hF₁.bits t ht, hF₁.k_lt,
      by rw [u₂.mem]; exact hF₁.tsym, hF₁.tbl.unch (by rw [u₂.rd, u₂.wr]) (fun _ _ _ _ => by rw [u₂.mem]),
      hF₁.out, by rw [u₂.wr, u₂.other _ (by decide)]; exact hF₁.apart, by rw [u₂.other _ (by decide)]; exact hF₁.sp_lo⟩
  obtain hM₂ : ModOkW K.M size C.p s₂.mem base := by rw [u₂.mem]; exact hM₁
  obtain hB₂ : ∀ t < 2 * (K.w * J + w') + 1, s₂.mem (off base (K.bits + t)) = if B.testBit t then 1 else 0 := by
    rw [u₂.mem]; exact hB₁
  obtain hpT₂ : (s₂.mem.readW (off base ptrT) 32).setWidth 64 =
      T + BitVec.ofNat 64 (8 * (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J)).length) := by
    rw [u₂.mem]; exact hpT
  obtain hs₂ : Scr s₂ base size _ := hs₁.of_keeps u₂.keeps (by decide) (by decide)
  obtain I₀ : HPreT K base size tslot s₂ (TCombCfg.hctr J 1) s₂ :=
    ⟨hs₂, u₂.gpr, Keeps.refl _ _, Unch.refl _ _ _⟩
  -- The rounds' facts.
  obtain hteeth := sTs_teeth (J := J) (w := K.w) (w' := w') hw.1 (by omega_using [hw'])
  obtain hn2 : 2 ^ ((sTs K.w J w').sum + (sTs K.w J w').sum) < 2 * C.n := by
    rw [sTs_sum, show K.w * J + w' + (K.w * J + w') = 2 * (K.w * J + w') by omega_using []]
    exact hS.bound
  obtain hlen : 1 ≤ (sTs K.w J w').length := by rw [sTs_length]; omega_using []
  obtain hBs' : K.bits + (2 * (K.w * J + w') + 1) ≤ size := by omega_using [hBs, hq]
  obtain r0 := fun j (h1 : 1 ≤ j) (h2 : j ≤ (sTs K.w J w').length) =>
    gamb_r0 (B := B) hteeth hteeth hlen (.inl rfl) hn2 hS.odd h1 h2
  generalize hl : (¬ (C.n : Int) ∣ (2 * gPart B (sTs K.w J w') 1 0 + gPart B (sTs K.w J w') 0 1 -
    gDig B 0 K.w 0)) = lastOk
  -- The rounds.
  refine WP.seq (WP.mono (countLoop_ok (n := 2) (Inv := WRounds K C P base size tslot B J w' T ws s₂ lastOk)
    (fun k t h1 h2 It => ?_) (fun t It => It) (by decide) (show WRounds K C P base size tslot B J w' T ws s₂ lastOk 2 s₂ from ⟨I₀, hF₂.tbl⟩))
    fun s₃ I₃ => ?_)
  · obtain rfl | rfl : k = 1 ∨ k = 2 := by omega_using [h1, h2]
    · -- Round `0`.
      obtain ⟨It, tbt, bt, zt⟩ := It
      refine WP.mono (lround_ok hH hEt hC hR hV hw' hpn hM₂ hws hF₂ hB₂ hBw hBs' hpT₂ hpW hT hnb hnbB hpt hn6
        hops hJ2 (i := 0) (by decide) (spOk_ofLoop hsp.right.left) (z := 2 * gPart B (sTs K.w J w') 1 0) It tbt
        (fun j => j = 0 → lastOk) (fun _ => ⟨bt, fun _ => ⟨zt, ?_, ?_⟩⟩) (fun j h1 _ _ h0 => absurd h0 (by omega_using [h1]))
        (fun j h1 h2 hq => ?_)) fun u ⟨Iu, tu, bu, zu, fu⟩ => ⟨⟨Iu, tu, bu, fun q => zu fun _ => q⟩, fu⟩
      · obtain ⟨n1, -⟩ := r0 (J + 1) (by omega_using []) (by rw [sTs_length])
        rw [show J + 1 = (sTs K.w J w').length by rw [sTs_length], gPart_top, Int.add_zero] at n1
        exact zmul_ne_inf_of_ndvd hC hP h2P hS n1
      · obtain ⟨-, n2⟩ := r0 (J + 1) (by omega_using []) (by rw [sTs_length])
        obtain n2 := n2 (by omega_using [hJ1])
        rw [Nat.add_sub_cancel, show J + 1 = (sTs K.w J w').length by rw [sTs_length], gPart_top,
          Int.add_zero, sTs_start (Nat.le_refl _), sTs_top] at n2
        exact zmul_ne_of_ndvd hC hP h2P hS n2
      · simp only [show ¬ (0 = 1) from by decide, ↓reduceIte]
        obtain ⟨n1, n2⟩ := r0 j h1 (by rw [sTs_length]; omega_using [h2])
        refine ⟨zmul_ne_inf_of_ndvd hC hP h2P hS n1, zmul_ne_of_ndvd hC hP h2P hS ?_⟩
        by_cases hj : 2 ≤ j
        · obtain n2 := n2 hj
          rwa [sTs_start (by omega_using [h2]), sTs_lo (by omega_using [h1, h2]), ← hDig_g] at n2
        · obtain rfl : j = 1 := by omega_using [hj, h1]
          rw [hDig_g, Nat.sub_self, Nat.zero_mul, hl]
          exact hq rfl
    · -- Round `1`.
      obtain ⟨It, tbt⟩ := It
      refine WP.mono (lround_ok hH hEt hC hR hV hw' hpn hM₂ hws hF₂ hB₂ hBw hBs' hpT₂ hpW hT hnb hnbB hpt hn6
        hops hJ2 (i := 1) (by decide) (spOk_ofLoop hsp.right.left) (z := 0) It tbt
        (fun _ => True) (fun e => absurd e (by decide)) (fun _ _ _ _ => trivial) (fun j h1 h2 _ => ?_))
        fun u ⟨Iu, tu, bu, zu, fu⟩ => ⟨⟨Iu, tu, bu, zu trivial⟩, fu⟩
      obtain ⟨n1, n2⟩ := gamb_r1 (B := B) hteeth (Nat.le_refl _) hn2 h1 (by rw [sTs_length]; omega_using [h2])
      simp only [↓reduceIte, Int.zero_add]
      refine ⟨zmul_ne_inf_of_ndvd hC hP h2P hS n1, zmul_ne_of_ndvd hC hP h2P hS ?_⟩
      rwa [sTs_start (by omega_using [h2]), sTs_lo (by omega_using [h1, h2]), ← hDig_g] at n2
  obtain ⟨I₃, -, bnd₃, za₃⟩ := I₃
  -- Homogeneous coordinates.
  obtain hsp4 := hsp.right.right.left
  obtain hsp₀₃ : s₃.gpr .esp = s₂.gpr .esp := I₃.keep.1 _ (by decide)
  refine WP.seq (WP.withSp hsp4 (by rw [hsp₀₃]; exact hF₂.sp_lo) (WP.mono (ztoh_ok hL hV.unit hp0 hV.fn
    (I₃.mod hL hT hM₂) I₃.here bnd₃ za₃) fun s₅ ⟨P₅, k₅, lt₅, R₅⟩ _ => ?_))
  obtain Q₅ := I₃.of_hpre P₅
  -- `Y = 1` where `Z = 0`.
  obtain hz₅ : wordsVal s₅.mem base K.zero K.M.n = 0 := Q₅.zero hL hT hF₂
  obtain ayz : K.A.y + 8 * K.M.n ≤ K.zero ∨ K.zero + 8 * K.M.n ≤ K.A.y := by
    have := combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb]) (K.A.y, 8 * K.M.n)
      (by simp [combW, combWs, TCombCfg.toComb])
    dsimp only [TCombCfg.toComb] at this; omega_arith
  refine WP.mono (outFix_ok K P₅.scr hnn.1 (Nat.lt_trans hV.one_lt hpn) (hsl _ (by tcomb_mem))
    (hsl _ (by tcomb_mem)) (hsl _ (by tcomb_mem)) ayz hz₅) fun s₆ ⟨ey₆, k₆, O₆⟩ => ?_
  obtain b64 : ∀ x ∈ combSlots K.toComb, x + 8 * K.M.n ≤ 2 ^ 64 := fun x hx => by
    have := hsl x hx; omega_using [this, hsz]
  obtain ex₆ : wordsVal s₆.mem base K.A.x K.M.n = wordsVal s₅.mem base K.A.x K.M.n :=
    O₆.wordsVal (hL.comb.apart₂ (by tcomb_mem) (by tcomb_mem) (by nd_find hnd)) (b64 _ (by tcomb_mem))
  obtain ez₆ : wordsVal s₆.mem base K.A.z K.M.n = wordsVal s₅.mem base K.A.z K.M.n :=
    O₆.wordsVal (hL.comb.apart₂ (by tcomb_mem) (by tcomb_mem) (by nd_find hnd)) (b64 _ (by tcomb_mem))
  obtain hAyW : (K.A.y, 8 * K.M.n) ∈ combWx K := List.mem_append_left _ (by
    simp only [combW, combWs, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
      TCombCfg.toComb]; simp)
  obtain U₆ : Unch base (combWx K ++ [(tslot, 4)]) s₂.mem s₆.mem := (Q₅.unch.trans O₆.unch).mono fun w hw => by
    rcases List.mem_append.mp hw with h | h
    · exact h
    · rw [List.mem_singleton.mp h]; exact List.mem_append_left _ hAyW
  obtain U : Unch base (combWx K ++ [(ptrT, 4), (tslot, 4)]) s.mem s₆.mem :=
    (U₁.trans (by rw [← u₂.mem]; exact U₆)).mono fun w hw => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with h | h | h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
  refine ⟨(((k₁.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact clob_powClob _ (by simp [clob])).trans
      (u₂.keeps.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..)).trans
      Q₅.keep).trans (k₆.mono fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> simp [powClob, clob]), U,
    hM₂.unch U₆ (fun w hw => by
      rcases List.mem_append.mp hw with h | h
      · exact tcombW_mo hL hM₂ w (List.mem_append_left _ h)
      · rw [List.mem_singleton.mp h]; dsimp only
        rcases hT.ro K.M.mo (List.mem_cons_self ..) with h' | h'
        · exact .inr h'
        · exact .inl h') (by omega_using [hn]),
    fun x hx => ?_, fun hq => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [ex₆]; exact lt₅ _ (by simp)
    · rw [ey₆]; split
      · exact hV.one_lt
      · exact lt₅ _ (by simp)
    · rw [ez₆]; exact lt₅ _ (by simp)
  · obtain ⟨X, Y, ZZ, ZZZ, hI, vx, vy, vz⟩ := R₅ hq
    have out := InvZ.out hC hI
    have tx : tmv C K.M.n base s₆ K.A.x = X * ZZZ := by show toM _ _ _ = _; rw [ex₆]; exact vx
    have tz : tmv C K.M.n base s₆ K.A.z = ZZ * ZZZ := by show toM _ _ _ = _; rw [ez₆]; exact vz
    have ty : tmv C K.M.n base s₆ K.A.y = if ZZ * ZZZ = 0 then 1 else Y * ZZ := by
      show toM _ _ _ = _
      rw [ey₆]
      have hz0 : wordsVal s₅.mem base K.A.z K.M.n = 0 ↔ ZZ * ZZZ = 0 := by
        rw [← vz]; exact (toM_eq_zero_iff hV.unit (lt₅ _ (by simp))).symm
      by_cases h : ZZ * ZZZ = 0
      · rw [ite_eq_left (hz0.mpr h), ite_eq_left h]; exact hV.one
      · rw [ite_eq_right (fun e => h (hz0.mp e)), ite_eq_right h]; exact vy
    rw [tx, ty, tz, Int.add_comm (2 * gPart B (sTs K.w J w') 1 0)] at *
    exact out


/-- The comb of `TCombCfg.combSL`: `combSW_ok`'s, its rounds `lroundL_ok`. -/
theorem combSL_ok (hH : HLay K size 2 J) (hEt : ELay (K.topK J w' 0 ptrT) size) (hC : Law C)
    (hR : GRows C P (sSpec K.w J w') tbl) (hV : HVals K C P 2 J (tbl.take J)) (hw' : 2 ≤ w')
    (hpn : C.p < 2 ^ (64 * K.M.n)) (hS : SSafe C (2 * (K.w * J + w'))) {s : State} (hs : Scr s base size (Mont.mulDepth K.F))
    (hM : ModOkW K.M size C.p s.mem base)
    (hws : ws = tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J) ++
      tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p [tbl.getD J []])
    (hF : TCombFixed K C base size s (B % 2 ^ K.kbytes) T ws)
    (hB : ∀ t < 2 * (K.w * J + w') + 1, s.mem (off base (K.bits + t)) = if B.testBit t then 1 else 0)
    (hBw : ∀ w ∈ combWx K, K.bits + (2 * (K.w * J + w') + 1) ≤ w.1 ∨ w.1 + w.2 ≤ K.bits)
    (hBs : K.bits + (2 * (K.w * J + w') + 1) ≤ ptrT)
    (hpW : ∀ w ∈ combWx K, ptrT + 4 ≤ w.1 ∨ w.1 + w.2 ≤ ptrT)
    (hpr : ∀ x ∈ K.M.mo :: combRo K.toComb, ptrT + 4 ≤ x ∨ x + 8 * K.M.n ≤ ptrT)
    (hpp : K.ptr + 4 ≤ ptrT) (hq : ptrT + 4 ≤ size)
    (hT : TSlot K size tslot nb) (hnb : K.kbytes ≤ nb) (hnbB : 2 * (K.w * J + w') + 1 ≤ nb)
    (hpt : ptrT + 4 ≤ tslot ∨ tslot + 4 ≤ ptrT) (hsp : SpOk (K.combSL J w' ptrT) (20 + Mont.mulDepth K.F)) :
    WP isa (K.combSL J w' ptrT) s fun s' => KeepRegs (powClob) s s' ∧
      Unch base (combWx K ++ [(ptrT, 4), (tslot, 4)]) s.mem s'.mem ∧ ModOkW K.M size C.p s'.mem base ∧
      (∀ x ∈ [K.A.x, K.A.y, K.A.z], wordsVal s'.mem base x K.M.n < C.p) ∧
      (¬ (C.n : Int) ∣ (2 * gPart B (sTs K.w J w') 1 0 + gPart B (sTs K.w J w') 0 1 - gDig B 0 K.w 0) →
        Rep C (tmv C K.M.n base s' K.A.x) (tmv C K.M.n base s' K.A.y) (tmv C K.M.n base s' K.A.z)
          (zmul (2 * gPart B (sTs K.w J w') 1 0 + gPart B (sTs K.w J w') 0 0) P)) := by
  have hL := hH.lay
  have hn := hs.nowrap
  have hsz := hL.sz
  have hJ1 := hH.nc1
  have hw := hL.w
  have hnn := hL.n
  obtain hP := hR.onP
  obtain h2P := hR.dbl
  obtain hp0 : 0 < C.p := Nat.lt_of_le_of_lt (Nat.zero_le _) hV.one_lt
  obtain hNZ : NeZero C.p := ⟨by omega_using [hp0]⟩
  obtain hsl : ∀ x ∈ combSlots K.toComb, x + 8 * K.M.n ≤ size := fun x hx => hL.comb.lay.le x hx
  have hnd := hL.comb.nodup
  dsimp only [TCombCfg.toComb] at hnd
  simp only [combWs, rcbW, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or] at hnd
  unfold TCombCfg.combSL at hsp ⊢
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (afterPtr_ok hH hR hV hs hM hws hF hB hBs hpr hpp hq)
    fun s₁ ⟨k₁, U₁, hs₁, hF₁, hM₁, hB₁, hpT⟩ => ?_
  refine VG.X86.Wp.wp_movi fun s₂ u₂ => WP.block_nil ?_
  obtain hF₂ : TCombFixed K C base size s₂ (B % 2 ^ K.kbytes) T ws :=
    ⟨by show toM _ _ _ = _; rw [u₂.mem]; exact hF₁.a, fun x hx => by rw [u₂.mem]; exact hF₁.ro_lt x hx,
      by rw [u₂.mem]; exact hF₁.zero, fun t ht => by rw [u₂.mem]; exact hF₁.bits t ht, hF₁.k_lt,
      by rw [u₂.mem]; exact hF₁.tsym, hF₁.tbl.unch (by rw [u₂.rd, u₂.wr]) (fun _ _ _ _ => by rw [u₂.mem]),
      hF₁.out, by rw [u₂.wr, u₂.other _ (by decide)]; exact hF₁.apart, by rw [u₂.other _ (by decide)]; exact hF₁.sp_lo⟩
  obtain hM₂ : ModOkW K.M size C.p s₂.mem base := by rw [u₂.mem]; exact hM₁
  obtain hB₂ : ∀ t < 2 * (K.w * J + w') + 1, s₂.mem (off base (K.bits + t)) = if B.testBit t then 1 else 0 := by
    rw [u₂.mem]; exact hB₁
  obtain hpT₂ : (s₂.mem.readW (off base ptrT) 32).setWidth 64 =
      T + BitVec.ofNat 64 (8 * (tcombWords K.M.n (2 ^ (64 * K.M.n)) C.p (tbl.take J)).length) := by
    rw [u₂.mem]; exact hpT
  obtain hs₂ : Scr s₂ base size _ := hs₁.of_keeps u₂.keeps (by decide) (by decide)
  obtain I₀ : HPreT K base size tslot s₂ (TCombCfg.hctr J 1) s₂ :=
    ⟨hs₂, u₂.gpr, Keeps.refl _ _, Unch.refl _ _ _⟩
  -- The rounds' facts.
  obtain hteeth := sTs_teeth (J := J) (w := K.w) (w' := w') hw.1 (by omega_using [hw'])
  obtain hn2 : 2 ^ ((sTs K.w J w').sum + (sTs K.w J w').sum) < 2 * C.n := by
    rw [sTs_sum, show K.w * J + w' + (K.w * J + w') = 2 * (K.w * J + w') by omega_using []]
    exact hS.bound
  obtain hlen : 1 ≤ (sTs K.w J w').length := by rw [sTs_length]; omega_using []
  obtain hBs' : K.bits + (2 * (K.w * J + w') + 1) ≤ size := by omega_using [hBs, hq]
  obtain r0 := fun j (h1 : 1 ≤ j) (h2 : j ≤ (sTs K.w J w').length) =>
    gamb_r0 (B := B) hteeth hteeth hlen (.inl rfl) hn2 hS.odd h1 h2
  generalize hl : (¬ (C.n : Int) ∣ (2 * gPart B (sTs K.w J w') 1 0 + gPart B (sTs K.w J w') 0 1 -
    gDig B 0 K.w 0)) = lastOk
  -- The rounds.
  refine WP.seq (WP.mono (countLoop_ok (n := 2) (Inv := WRounds K C P base size tslot B J w' T ws s₂ lastOk)
    (fun k t h1 h2 It => ?_) (fun t It => It) (by decide) (show WRounds K C P base size tslot B J w' T ws s₂ lastOk 2 s₂ from ⟨I₀, hF₂.tbl⟩))
    fun s₃ I₃ => ?_)
  · obtain rfl | rfl : k = 1 ∨ k = 2 := by omega_using [h1, h2]
    · -- Round `0`.
      obtain ⟨It, tbt, bt, zt⟩ := It
      refine WP.mono (lroundL_ok hH hEt hC hR hV hw' hpn hM₂ hws hF₂ hB₂ hBw hBs' hpT₂ hpW hT hnb hnbB hpt
        (i := 0) (by decide) (spOk_ofLoop hsp.right.left) (z := 2 * gPart B (sTs K.w J w') 1 0) It tbt
        (fun j => j = 0 → lastOk) (fun _ => ⟨bt, fun _ => ⟨zt, ?_, ?_⟩⟩) (fun j h1 _ _ h0 => absurd h0 (by omega_using [h1]))
        (fun j h1 h2 hq => ?_)) fun u ⟨Iu, tu, bu, zu, fu⟩ => ⟨⟨Iu, tu, bu, fun q => zu fun _ => q⟩, fu⟩
      · obtain ⟨n1, -⟩ := r0 (J + 1) (by omega_using []) (by rw [sTs_length])
        rw [show J + 1 = (sTs K.w J w').length by rw [sTs_length], gPart_top, Int.add_zero] at n1
        exact zmul_ne_inf_of_ndvd hC hP h2P hS n1
      · obtain ⟨-, n2⟩ := r0 (J + 1) (by omega_using []) (by rw [sTs_length])
        obtain n2 := n2 (by omega_using [hJ1])
        rw [Nat.add_sub_cancel, show J + 1 = (sTs K.w J w').length by rw [sTs_length], gPart_top,
          Int.add_zero, sTs_start (Nat.le_refl _), sTs_top] at n2
        exact zmul_ne_of_ndvd hC hP h2P hS n2
      · simp only [show ¬ (0 = 1) from by decide, ↓reduceIte]
        obtain ⟨n1, n2⟩ := r0 j h1 (by rw [sTs_length]; omega_using [h2])
        refine ⟨zmul_ne_inf_of_ndvd hC hP h2P hS n1, zmul_ne_of_ndvd hC hP h2P hS ?_⟩
        by_cases hj : 2 ≤ j
        · obtain n2 := n2 hj
          rwa [sTs_start (by omega_using [h2]), sTs_lo (by omega_using [h1, h2]), ← hDig_g] at n2
        · obtain rfl : j = 1 := by omega_using [hj, h1]
          rw [hDig_g, Nat.sub_self, Nat.zero_mul, hl]
          exact hq rfl
    · -- Round `1`.
      obtain ⟨It, tbt⟩ := It
      refine WP.mono (lroundL_ok hH hEt hC hR hV hw' hpn hM₂ hws hF₂ hB₂ hBw hBs' hpT₂ hpW hT hnb hnbB hpt
        (i := 1) (by decide) (spOk_ofLoop hsp.right.left) (z := 0) It tbt
        (fun _ => True) (fun e => absurd e (by decide)) (fun _ _ _ _ => trivial) (fun j h1 h2 _ => ?_))
        fun u ⟨Iu, tu, bu, zu, fu⟩ => ⟨⟨Iu, tu, bu, zu trivial⟩, fu⟩
      obtain ⟨n1, n2⟩ := gamb_r1 (B := B) hteeth (Nat.le_refl _) hn2 h1 (by rw [sTs_length]; omega_using [h2])
      simp only [↓reduceIte, Int.zero_add]
      refine ⟨zmul_ne_inf_of_ndvd hC hP h2P hS n1, zmul_ne_of_ndvd hC hP h2P hS ?_⟩
      rwa [sTs_start (by omega_using [h2]), sTs_lo (by omega_using [h1, h2]), ← hDig_g] at n2
  obtain ⟨I₃, -, bnd₃, za₃⟩ := I₃
  -- Homogeneous coordinates.
  obtain hsp4 := hsp.right.right.left
  obtain hsp₀₃ : s₃.gpr .esp = s₂.gpr .esp := I₃.keep.1 _ (by decide)
  refine WP.seq (WP.withSp hsp4 (by rw [hsp₀₃]; exact hF₂.sp_lo) (WP.mono (ztoh_ok hL hV.unit hp0 hV.fn
    (I₃.mod hL hT hM₂) I₃.here bnd₃ za₃) fun s₅ ⟨P₅, k₅, lt₅, R₅⟩ _ => ?_))
  obtain Q₅ := I₃.of_hpre P₅
  -- `Y = 1` where `Z = 0`.
  obtain hz₅ : wordsVal s₅.mem base K.zero K.M.n = 0 := Q₅.zero hL hT hF₂
  obtain ayz : K.A.y + 8 * K.M.n ≤ K.zero ∨ K.zero + 8 * K.M.n ≤ K.A.y := by
    have := combW_ro hL.comb (x := K.zero) (by simp [combRo, TCombCfg.toComb]) (K.A.y, 8 * K.M.n)
      (by simp [combW, combWs, TCombCfg.toComb])
    dsimp only [TCombCfg.toComb] at this; omega_arith
  refine WP.mono (outFix_ok K P₅.scr hnn.1 (Nat.lt_trans hV.one_lt hpn) (hsl _ (by tcomb_mem))
    (hsl _ (by tcomb_mem)) (hsl _ (by tcomb_mem)) ayz hz₅) fun s₆ ⟨ey₆, k₆, O₆⟩ => ?_
  obtain b64 : ∀ x ∈ combSlots K.toComb, x + 8 * K.M.n ≤ 2 ^ 64 := fun x hx => by
    have := hsl x hx; omega_using [this, hsz]
  obtain ex₆ : wordsVal s₆.mem base K.A.x K.M.n = wordsVal s₅.mem base K.A.x K.M.n :=
    O₆.wordsVal (hL.comb.apart₂ (by tcomb_mem) (by tcomb_mem) (by nd_find hnd)) (b64 _ (by tcomb_mem))
  obtain ez₆ : wordsVal s₆.mem base K.A.z K.M.n = wordsVal s₅.mem base K.A.z K.M.n :=
    O₆.wordsVal (hL.comb.apart₂ (by tcomb_mem) (by tcomb_mem) (by nd_find hnd)) (b64 _ (by tcomb_mem))
  obtain hAyW : (K.A.y, 8 * K.M.n) ∈ combWx K := List.mem_append_left _ (by
    simp only [combW, combWs, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
      TCombCfg.toComb]; simp)
  obtain U₆ : Unch base (combWx K ++ [(tslot, 4)]) s₂.mem s₆.mem := (Q₅.unch.trans O₆.unch).mono fun w hw => by
    rcases List.mem_append.mp hw with h | h
    · exact h
    · rw [List.mem_singleton.mp h]; exact List.mem_append_left _ hAyW
  obtain U : Unch base (combWx K ++ [(ptrT, 4), (tslot, 4)]) s.mem s₆.mem :=
    (U₁.trans (by rw [← u₂.mem]; exact U₆)).mono fun w hw => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with h | h | h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
  refine ⟨(((k₁.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact clob_powClob _ (by simp [clob])).trans
      (u₂.keeps.mono fun r hr => by rw [List.mem_singleton.mp hr]; exact List.mem_cons_self ..)).trans
      Q₅.keep).trans (k₆.mono fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> simp [powClob, clob]), U,
    hM₂.unch U₆ (fun w hw => by
      rcases List.mem_append.mp hw with h | h
      · exact tcombW_mo hL hM₂ w (List.mem_append_left _ h)
      · rw [List.mem_singleton.mp h]; dsimp only
        rcases hT.ro K.M.mo (List.mem_cons_self ..) with h' | h'
        · exact .inr h'
        · exact .inl h') (by omega_using [hn]),
    fun x hx => ?_, fun hq => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · rw [ex₆]; exact lt₅ _ (by simp)
    · rw [ey₆]; split
      · exact hV.one_lt
      · exact lt₅ _ (by simp)
    · rw [ez₆]; exact lt₅ _ (by simp)
  · obtain ⟨X, Y, ZZ, ZZZ, hI, vx, vy, vz⟩ := R₅ hq
    have out := InvZ.out hC hI
    have tx : tmv C K.M.n base s₆ K.A.x = X * ZZZ := by show toM _ _ _ = _; rw [ex₆]; exact vx
    have tz : tmv C K.M.n base s₆ K.A.z = ZZ * ZZZ := by show toM _ _ _ = _; rw [ez₆]; exact vz
    have ty : tmv C K.M.n base s₆ K.A.y = if ZZ * ZZZ = 0 then 1 else Y * ZZ := by
      show toM _ _ _ = _
      rw [ey₆]
      have hz0 : wordsVal s₅.mem base K.A.z K.M.n = 0 ↔ ZZ * ZZZ = 0 := by
        rw [← vz]; exact (toM_eq_zero_iff hV.unit (lt₅ _ (by simp))).symm
      by_cases h : ZZ * ZZZ = 0
      · rw [ite_eq_left (hz0.mpr h), ite_eq_left h]; exact hV.one
      · rw [ite_eq_right (fun e => h (hz0.mp e)), ite_eq_right h]; exact vy
    rw [tx, ty, tz, Int.add_comm (2 * gPart B (sTs K.w J w') 1 0)] at *
    exact out

end

end VG.Proof.Weierstrass.X86.TCombSW
