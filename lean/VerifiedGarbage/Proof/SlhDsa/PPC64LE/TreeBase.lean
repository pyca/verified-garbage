module

-- separate module: the helpers every proof of the trees (xmssTree, forsSign, the verification functions) shares

public import VerifiedGarbage.Proof.SlhDsa.PPC64LE.Contracts
public import VerifiedGarbage.Proof.Framework.PPC64LE.Taint
public import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.SlhDsa.Lemmas

/-!
# SLH-DSA (SHAKE) on PPC64LE: what the proofs of the trees share

Generic facts the proofs of `xmssTree` and `forsSign` (and of the other
internal functions, which may import them) use:

* two runs, each with its own invariants (`relSeq`, `relLoop`), and a loop
  of one run (`wpLoop`); a block the taint analysis proves constant time
  from the registers `rs` (`taintR`);
* parts of `scratch`, 64 KiB at `S` (`in_scr`, `disj_scr`, `sub_scr`, …),
  and bytes a frame keeps (`bytesAt_frame`, `readW_frame`);
* `Env` across a frame that keeps the lanes' `PK.seed` and `a16` and
  `thash4`'s table (`env_frame`), and that it fixes them (`env_unique`);
* what the functions the Rust code calls compute before the trees,
  `thash4`'s table (`PrepOk`, `PrepCT`; nothing for SHAKE,
  `prepOk_shake`).

The instructions' steps are `Proof/X25519/PPC64LE/Instr.lean`'s and
`Blocks.lean`'s.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.PPC64LE.TreeBase

open VG VG.PPC64LE
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.PPC64LE (Layout)

/-! ## Two runs, each with its own invariants -/

/-- `c₁` then `c₂`, from states each satisfying a predicate of its own. -/
theorem relSeq {A₁ A₂ B₁ B₂ : State → Prop} {c₁ c₂ : Prog isa} {Q : State → State → Prop}
    (hct : RelCT isa (fun a b => A₁ a ∧ A₂ b) c₁ fun _ _ => True)
    (h₁ : ∀ a, A₁ a → WP isa c₁ a B₁) (h₂ : ∀ b, A₂ b → WP isa c₁ b B₂)
    (hr : RelCT isa (fun a b => B₁ a ∧ B₂ b) c₂ Q) : RelCT isa (fun a b => A₁ a ∧ A₂ b) (.seq c₁ c₂) Q :=
  RelCT.seq (RelCT.mono (RelCT.wp hct fun a b h => ⟨h₁ a h.1, h₂ b h.2⟩) (fun _ _ h => h) fun _ _ h => h.2) hr

/-- A loop whose runs each keep an invariant of their own, at the same
measure, the condition after each pass being a function `cont` of it. -/
theorem relLoop {body : Prog isa} {c : Cond} {I₁ I₂ : Nat → State → Prop} {Q₁ Q₂ : State → Prop}
    (cont : Nat → Bool) (g : Nat → Nat)
    (hct : ∀ m, RelCT isa (fun a b => I₁ m a ∧ I₂ m b) body fun _ _ => True)
    (h₁ : ∀ m s, I₁ m s → WP isa body s fun s' => isa.eval c s' = some (cont m) ∧
      (cont m = false → Q₁ s') ∧ (cont m = true → g m < m ∧ I₁ (g m) s'))
    (h₂ : ∀ m s, I₂ m s → WP isa body s fun s' => isa.eval c s' = some (cont m) ∧
      (cont m = false → Q₂ s') ∧ (cont m = true → g m < m ∧ I₂ (g m) s'))
    (n : Nat) : RelCT isa (fun a b => I₁ n a ∧ I₂ n b) (.loop body c) fun a b => Q₁ a ∧ Q₂ b :=
  RelCT.loop (fun m a b => I₁ m a ∧ I₂ m b) (fun m => RelCT.mono
    (RelCT.wp (hct m) fun a b h => ⟨h₁ m a h.1, h₂ m b h.2⟩) (fun _ _ h => h)
    fun a b ⟨_, ha, hb⟩ => ⟨by rw [ha.1, hb.1], fun hf => by
      rw [ha.1, Option.some.injEq] at hf; exact ⟨ha.2.1 hf, hb.2.1 hf⟩, fun ht => by
      rw [ha.1, Option.some.injEq] at ht; exact ⟨g m, (ha.2.2 ht).1, (ha.2.2 ht).2, (hb.2.2 ht).2⟩⟩) n

/-- The loop of such a run. -/
theorem wpLoop {body : Prog isa} {c : Cond} {I : Nat → State → Prop} {Q : State → Prop}
    (cont : Nat → Bool) (g : Nat → Nat)
    (h : ∀ m s, I m s → WP isa body s fun s' => isa.eval c s' = some (cont m) ∧
      (cont m = false → Q s') ∧ (cont m = true → g m < m ∧ I (g m) s'))
    (n : Nat) {s : State} (hs : I n s) : WP isa (.loop body c) s Q :=
  WP.loop (M := isa) I (fun m s hI => WP.mono (h m s hI) fun s' ⟨he, hq, hi⟩ => by
    cases hc : cont m
    · exact .inl ⟨by rw [he, hc], hq hc⟩
    · exact .inr ⟨by rw [he, hc], g m, (hi hc).1, (hi hc).2⟩) n s hs

/-- Code the taint analysis proves constant time from the stack pointer and
the registers `rs`. -/
theorem taintR {P : State → State → Prop} {c : Prog isa} (rs : List Reg)
    (hr : ∀ x y, P x y → x.sp = y.sp ∧ ∀ r ∈ rs, x.gpr r = y.gpr r) {hc : VG.Taint.Hint VG.PPC64LE.taint.T}
    (h : (VG.PPC64LE.taint.check (Taint.ofRegs rs) c hc).isSome = true) : RelCT isa P c fun _ _ => True :=
  RelCT.taint (A := VG.PPC64LE.taint) (Taint.ofRegs rs)
    (fun x y hp => ⟨(hr x y hp).1, fun r hm => (hr x y hp).2 r (Taint.mem_ofRegs.mp hm)⟩) h

/-! ## `scratch` -/

theorem scr0 (S : Addr) : S = S + BitVec.ofNat 64 0 := (BitVec.add_zero S).symm

theorem at_add (S : Addr) (a i : Nat) : at' S a + BitVec.ofNat 64 i = at' S (a + i) := by
  rw [at', at', BitVec.add_assoc, ← BitVec.ofNat_add]

/-- `(S + o).toNat`, with no wrap. -/
theorem toNat_at {S : Addr} {o : Nat} (h : S.toNat + o < 2 ^ 64) : (at' S o).toNat = S.toNat + o := by
  rw [at', BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [h]),
    Nat.mod_eq_of_lt (by omega_using [h])]

/-- A part of `scratch` is in it. -/
theorem sub_scr (S : Addr) {o l : Nat} (h : o + l ≤ 65536) : Region.Sub ⟨at' S o, l⟩ ⟨S, 65536⟩ :=
  Offset.sub_base S h

/-- Parts of `scratch` that do not overlap. -/
theorem disj_scr (S : Addr) {o l o' l' : Nat} (h : o + l ≤ o' ∨ o' + l' ≤ o) (h₁ : o + l ≤ 65536)
    (h₂ : o' + l' ≤ 65536) : Region.Disjoint ⟨at' S o, l⟩ ⟨at' S o', l'⟩ :=
  Offset.disjoint S h (by omega_using [h₁]) (by omega_using [h₂])

/-- `scratch` as a writable region. -/
theorem in_scr {wr : List Region} {S : Addr} (h : ⟨S, 65536⟩ ∈ wr) {o n : Nat} (ho : o + n ≤ 65536) :
    InRegions wr (S + BitVec.ofNat 64 o) n :=
  ⟨_, h, Offset.contains_base _ ho (by omega_using [ho])⟩

/-- `scratch` as a readable region. -/
theorem in_scr' {rd wr : List Region} {S : Addr} (h : ⟨S, 65536⟩ ∈ wr) {o n : Nat} (ho : o + n ≤ 65536) :
    InRegions (rd ++ wr) (S + BitVec.ofNat 64 o) n := by
  obtain ⟨r, hr, hc⟩ := in_scr (wr := wr) h ho
  exact ⟨r, List.mem_append_right _ hr, hc⟩

/-- `scratch` is writable under the regions of a contract. -/
theorem regions_scr {s : State} {S : Addr} {rd : List Region} {out : Region} (h : Regions s S rd out) :
    (⟨S, 65536⟩ : Region) ∈ s.wr := by
  rw [h.wr_eq]; exact List.mem_cons_self

theorem regions_out {s : State} {S : Addr} {rd : List Region} {out : Region} (h : Regions s S rd out) :
    out ∈ s.wr := by
  rw [h.wr_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self

/-! ## Bytes a frame keeps -/

theorem bytesAt_ext {m m' : Mem} {a a' : Addr} {n : Nat}
    (h : ∀ i < n, m' (a' + BitVec.ofNat 64 i) = m (a + BitVec.ofNat 64 i)) : bytesAt m' a' n = bytesAt m a n := by
  simp only [bytesAt]
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

/-- Bytes a frame does not meet are unchanged. -/
theorem bytesAt_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {a : Addr} {n : Nat}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, n⟩ r) (hn : n ≤ 2 ^ 64) : bytesAt m' a n = bytesAt m a n :=
  bytesAt_ext fun _ hi => hf.bytes (R := ⟨a, n⟩) hd hn hi

/-- A word a frame does not meet is unchanged. -/
theorem readW_frame {m m' : Mem} {rs : List Region} (hf : Frame rs m m') {a : Addr}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, 8⟩ r) : m'.readW a 64 = m.readW a 64 := by
  simp only [Mem.readW]
  rw [hf.read (r := ⟨a, 8⟩) (by simp [Region.Contains]) hd (by decide)]

/-- A byte a frame does not meet is unchanged. -/
theorem byte_frame {m m' : Mem} {rs : List Region} (hf : Frame rs m m') {a : Addr}
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, 1⟩ r) : m' a = m a :=
  hf _ fun r hr => hd r hr _ (by simp [Region.Contains])

/-- Byte `i` of `bytesAt`. -/
theorem getD_bytesAt (m : Mem) (a : Addr) {L i : Nat} (hi : i < L) :
    (bytesAt m a L).getD i 0 = m (a + BitVec.ofNat 64 i) := by
  simp [bytesAt, List.getD_eq_getElem?_getD, hi]

/-- The `L` bytes at `a` are `l` if each is. -/
theorem bytesAt_eq {m : Mem} {a : Addr} {L : Nat} {l : List Byte} (hl : l.length = L)
    (h : ∀ i < L, m (a + BitVec.ofNat 64 i) = l.getD i 0) : bytesAt m a L = l :=
  Proof.SlhDsa.ext_getD (by simp [bytesAt, hl]) fun i hi => by
    simp only [bytesAt, List.length_map, List.length_range] at hi
    rw [getD_bytesAt _ _ hi, h i hi]

theorem bytesAt_length (m : Mem) (a : Addr) (n : Nat) : (bytesAt m a n).length = n := by
  simp [bytesAt]

/-! ## `Env` -/

theorem laneA_eq (k : Nat) : Layout.laneA k = 3216 + 128 * k := rfl
theorem laneB_eq (k : Nat) : Layout.laneB k = 3728 + 2208 * k := rfl

variable {p : Params}

/-- `Env` across a frame whose regions keep the lanes' `PK.seed` and `a16`,
and the table, from `tabOff` on. -/
theorem env_frame (hn32 : p.n ≤ 32) {m m' : Mem} {S : Addr} {pk a : List Byte} {rs : List Region}
    (he : Env p m S pk a) (hf : Frame rs m m')
    (hd : ∀ {o l : Nat}, tabOff ≤ o → o + l ≤ Layout.oN → ∀ r ∈ rs, Region.Disjoint ⟨at' S o, l⟩ r) :
    Env p m' S pk a := by
  have hA : ∀ k < 4, ∀ o l, o + l ≤ p.n + 16 →
      bytesAt m' (at' S (Layout.laneA k + o)) l = bytesAt m (at' S (Layout.laneA k + o)) l :=
    fun k hk o l h => bytesAt_frame hf (hd (by rw [laneA_eq]; simp only [tabOff]; omega)
      (by rw [laneA_eq]; simp only [Layout.oN]; omega)) (by omega)
  have hB : ∀ k < 4, ∀ o l, o + l ≤ p.n + 16 →
      bytesAt m' (at' S (Layout.laneB k + o)) l = bytesAt m (at' S (Layout.laneB k + o)) l :=
    fun k hk o l h => bytesAt_frame hf (hd (by rw [laneB_eq]; simp only [tabOff]; omega)
      (by rw [laneB_eq]; simp only [Layout.oN]; omega)) (by omega)
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    (famOf p).tab_frame he.tab hf (hd (Nat.le_refl _) (by simp only [tabOff, tabLen, Layout.oN]; omega))⟩
  · rw [← he.seedA k hk, ← Nat.add_zero (Layout.laneA k), hA k hk 0 p.n (by omega)]
  · rw [← he.seedB k hk, ← Nat.add_zero (Layout.laneB k), hB k hk 0 p.n (by omega)]
  · rw [← he.adrsA k hk, hA k hk p.n 16 (by omega)]
  · rw [← he.adrsB k hk, hB k hk p.n 16 (by omega)]

/-- The table `thash4` reads, for the key at `S + o`, across a frame apart
from both. -/
theorem tabKey_frame {m m' : Mem} {S : Addr} {o : Nat} {rs : List Region}
    (h : (famOf p).Tab (bytesAt m (at' S o) p.n) m S) (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, Region.Disjoint (tabR S) r ∧ Region.Disjoint ⟨at' S o, p.n⟩ r) (hn : p.n ≤ 2 ^ 64) :
    (famOf p).Tab (bytesAt m' (at' S o) p.n) m' S := by
  rw [bytesAt_frame hf (fun r hr => (hd r hr).2) hn]
  exact (famOf p).tab_frame h hf fun r hr => (hd r hr).1

/-- `Env` fixes `PK.seed` and `a16`. -/
theorem env_unique {m : Mem} {S : Addr} {pk pk' a a' : List Byte} (h : Env p m S pk a)
    (h' : Env p m S pk' a') : pk = pk' ∧ a = a' :=
  ⟨(h.seedA 0 (by decide)).symm.trans (h'.seedA 0 (by decide)),
    (h.adrsA 0 (by decide)).symm.trans (h'.adrsA 0 (by decide))⟩

theorem env_a16 {m : Mem} {S : Addr} {pk a : List Byte} (h : Env p m S pk a) : a.length = 16 := by
  rw [← h.adrsA 0 (by decide), bytesAt_length]

theorem env_pk {m : Mem} {S : Addr} {pk a : List Byte} (h : Env p m S pk a) : pk.length = p.n := by
  rw [← h.seedA 0 (by decide), bytesAt_length]

/-! ## What the functions the Rust code calls compute before the trees -/

/-- What `Fns.prep` does, from a state with `scratch` at `r19`: `thash4`'s
table of `PK.seed` (at `oPkSeed`), keeping the registers the calling
convention preserves and `r3`–`r5`, and changing memory only in `work` and
the 64 bytes from `tabOff`. -/
def PrepOk (p : Params) (prep : Prog isa) : Prop :=
  ∀ (u : State) (S : Addr), u.gpr .r19 = S → (⟨S, 65536⟩ : Region) ∈ u.wr → S.toNat + 65536 ≤ 2 ^ 64 →
    WP isa prep u fun t => t.rd = u.rd ∧ t.wr = u.wr ∧ t.sp = u.sp ∧
      (∀ r ∈ preserved, t.gpr r = u.gpr r) ∧ (∀ r ∈ [Reg.r3, .r4, .r5], t.gpr r = u.gpr r) ∧
      (famOf p).Tab (bytesAt u.mem (at' S Layout.oPkSeed) p.n) t.mem S ∧
      Frame [⟨S, 1024⟩, ⟨at' S tabOff, 64⟩] u.mem t.mem

/-- `Fns.prep` in two runs with `scratch` at `r19` and the same stack pointer. -/
def PrepCT (prep : Prog isa) : Prop :=
  ∀ {A₁ A₂ : State → Prop} {S : Addr} {sp : BitVec 64}, S.toNat + 65536 ≤ 2 ^ 64 →
    (∀ a, A₁ a → a.gpr .r19 = S ∧ a.sp = sp ∧ (⟨S, 65536⟩ : Region) ∈ a.wr) →
    (∀ b, A₂ b → b.gpr .r19 = S ∧ b.sp = sp ∧ (⟨S, 65536⟩ : Region) ∈ b.wr) →
    RelCT isa (fun a b => A₁ a ∧ A₂ b) prep fun _ _ => True

/-- SHAKE's: nothing. -/
theorem prepOk_shake {p : Params} (hs : p.family = .shake) : PrepOk p (.block []) := fun u _ _ _ _ =>
  WP.block_nil ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
    by rw [famOf_shake hs]; trivial, Frame.refl _ _⟩

end VG.Proof.SlhDsa.PPC64LE.TreeBase
