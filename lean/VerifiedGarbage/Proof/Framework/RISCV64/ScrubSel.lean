module

public import VerifiedGarbage.Proof.Framework.RISCV64.ResidueTaintSound
public import VerifiedGarbage.Proof.Framework.RISCV64.ScrubProved
public import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.RISCV64.RegUpd
import VerifiedGarbage.Proof.Framework.Semantics
import VerifiedGarbage.Proof.Framework.Omega

/-!
# Clearing only the stack the residue analysis finds secret (64-bit RISC-V)

`Impl.Scrub.RISCV64.scrubSel rb fs c` is `c`, then the clearing of `scrubAll` with frames that
zero only the doublewords of their runs (`fs`), then `retFix rb`. Its run after `c` but
`retFix` (`scrubSelBody`) leaves the registers as `scrubAll`'s does but `a0`, which it leaves
as `c` did, and the memory as it was but within the frames (`tailSel_run`), so it is
verified against `c`'s contract (`Verified.scrubSelBody`), with `scrubAll`'s proof, and so is
all of it (`Verified.withRetFix`). It returns without secret residue when the residue
analysis (`rtaint`) of all of it but `retFix`, from where the contract starts it, ends in
`RTaint.done 64` (`RTaint.noResidue_of_verified`): that analysis sees the clearing's stores,
and that they leave no byte of the window secret, and every register but `a0` public.
`retFix` then leaves `a0` as the result requires (`retFix_outside`): its bits above the
result cleared, or, for a 32-bit result, its bit 31 sign-extended, as the psABI requires,
which depends on nothing but the result.

`verifiedScrubbedSel` states it of a registration's code, as `verifiedScrubbedAll`
(`ScrubProved.lean`) does of `scrubAll`, with what the cleanup needs of its frames
as one Boolean (`selSide`), by default `lit_decide`.
-/

@[expose] public section

namespace VG.RISCV64.Scrub

open VG.Impl.Scrub.RISCV64

/-! ## The clearing's run -/

/-- The trace of `storesRuns rs` from `t1 = q`. -/
def runsTr (q : Addr) : List (Nat × Nat) → List Leak
  | [] => []
  | (k, n) :: rs => storesTr q k n ++ runsTr q rs

/-- The memory `storesRuns rs` leaves from `t1 = q`. -/
def zeroRuns (q : Addr) : List (Nat × Nat) → Mem → Mem
  | [], m => m
  | (k, n) :: rs, m => zeroRuns q rs (zeroOn q (8 * k) (8 * (k + n)) m)

theorem storesRuns_run (q : Addr) (b : Nat) (hq : q.toNat % 8 = 0) (hb : b ≤ 2048)
    (hqb : q.toNat + b ≤ 2 ^ 64) :
    ∀ (rs : List (Nat × Nat)) (u : State), (∀ p ∈ rs, 8 * (p.1 + p.2) ≤ b) → u.gpr .t0 = 0 →
      u.gpr .t1 = q → ⟨q, b⟩ ∈ u.wr →
      execBlock isa (storesRuns rs) u = some ({ u with mem := zeroRuns q rs u.mem }, runsTr q rs)
  | [], u, _, _, _, _ => by
    simp only [storesRuns, execBlock, zeroRuns, runsTr]
  | (k, n) :: rs, u, h, h0, h1, hw => by
    simp only [storesRuns]
    rw [execBlock_append, stores_run q b hq hb hqb n k u (h _ List.mem_cons_self) h0 h1 hw,
      Option.bind_some,
      storesRuns_run q b hq hb hqb rs { u with mem := zeroOn q (8 * k) (8 * (k + n)) u.mem }
        (fun p hp => h p (List.mem_cons_of_mem _ hp)) h0 h1 hw]
    rfl

theorem zeroRuns_out (q : Addr) {b : Nat} : ∀ (rs : List (Nat × Nat)) (m : Mem) (x : Addr),
    (∀ p ∈ rs, 8 * (p.1 + p.2) ≤ b) → ¬ (x - q).toNat < b → zeroRuns q rs m x = m x
  | [], _, _, _, _ => rfl
  | (k, n) :: rs, m, x, h, hx => by
    simp only [zeroRuns]
    rw [zeroRuns_out q rs _ x (fun p hp => h p (List.mem_cons_of_mem _ hp)) hx]
    have := h _ List.mem_cons_self
    simp only [zeroOn]
    split
    · next hc => exfalso; simp only at this; omega_using [hc, hx, this]
    · rfl

/-- The trace of `runL k n` from `t1 = q`. -/
def runTrL (q : Addr) (k n : Nat) : List Leak :=
  if 16 ≤ n then loopTr (q + BitVec.ofNat 64 (8 * k)) (n / 8) ++
    storesTr (q + BitVec.ofNat 64 (8 * k + 64 * (n / 8))) 0 (n % 8)
  else storesTr q k n

/-- The trace of `runsL rs` from `t1 = q`. -/
def runsTrL (q : Addr) : List (Nat × Nat) → List Leak
  | [] => []
  | (k, n) :: rs => runTrL q k n ++ runsTrL q rs

/-- `runL k n`, in a writable frame `⟨q, b⟩` at `sp` from `t1 = q`, zeroes what `stores k n`
does, and changes no register but `t2`. -/
theorem runL_run (q : Addr) (b k n : Nat) (hq : q.toNat % 8 = 0) (hb : b ≤ 2048)
    (hqb : q.toNat + b < 2 ^ 64) (hkn : 8 * (k + n) ≤ b) (u : State) (h0 : u.gpr .t0 = 0)
    (h1 : u.gpr .t1 = q) (hsp : u.sp = q) (hw : ⟨q, b⟩ ∈ u.wr) :
    ∃ g : Reg → BitVec 64, Exec isa (runL k n) u (runTrL q k n)
        { u with gpr := g, mem := zeroOn q (8 * k) (8 * (k + n)) u.mem } ∧ g .t1 = q ∧
      ∀ r, r ≠ .t1 → r ≠ .t2 → g r = u.gpr r := by
  unfold runL runTrL
  by_cases h16 : 16 ≤ n
  · simp only [h16, ↓reduceIte]
    have hset : execBlock isa [.addSp .t1 (8 * k), .li .t2 ((n / 8 : Nat) : Int)] u =
        some ((u.write .t1 (u.sp + BitVec.ofNat 64 (8 * k))).write .t2 (BitVec.ofNat 64 (n / 8)), []) := by
      simp only [execBlock, isa, exec_addSp (show 8 * k < 2048 by omega_using [hkn, hb, h16]),
        exec_li (show imm12 ((n / 8 : Nat) : Int) by unfold imm12; omega_using [hkn, hb]),
        BitVec.ofInt_natCast, Option.map_some, addrs, List.map_nil, List.append_nil]
    generalize hs₁ : (u.write .t1 (u.sp + BitVec.ofNat 64 (8 * k))).write .t2 (BitVec.ofNat 64 (n / 8)) = s₁
      at hset
    have s₁g : ∀ r, r ≠ .t1 → r ≠ .t2 → s₁.gpr r = u.gpr r := fun r h₁ h₂ => by
      rw [← hs₁, RegUpd.gpr_write_of_ne _ _ h₂, RegUpd.gpr_write_of_ne _ _ h₁]
    have s₁sp : s₁.sp = u.sp := by rw [← hs₁]; rfl
    have s₁mem : s₁.mem = u.mem := by rw [← hs₁]; rfl
    have s₁wr : s₁.wr = u.wr := by rw [← hs₁]; rfl
    obtain ⟨g, hl, g1, gr⟩ := loop_run q b hq hqb (n / 8) (8 * k) s₁ (by omega_using [h16])
      (by omega_using [hkn]) (by omega_using []) ((s₁g .t0 (by decide) (by decide)).trans h0)
      (by rw [← hs₁, RegUpd.gpr_write_of_ne _ _ (by decide), RegUpd.gpr_write_self, hsp])
      (by rw [← hs₁, RegUpd.gpr_write_self]) (s₁wr ▸ hw)
    rw [s₁mem] at hl
    have hp := toNat_add_of_lt q (8 * k + 64 * (n / 8)) (by omega_using [hqb, hkn])
    have hst := stores_run' (q + BitVec.ofNat 64 (8 * k + 64 * (n / 8))) ⟨q, b⟩
      (by rw [hp]; omega_using [hq]) (n % 8) 0
      { s₁ with gpr := g, mem := zeroOn q (8 * k) (8 * k + 64 * (n / 8)) u.mem } (by omega_using [])
      (by rw [hp]; omega_using [hqb, hkn])
      ((gr .t0 (by decide) (by decide)).trans ((s₁g .t0 (by decide) (by decide)).trans h0))
      g1 (s₁wr ▸ hw) fun o _ ho => by
        rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
        exact contains_off q b (8 * k + 64 * (n / 8) + o) (Nat.le_of_lt hqb) (by omega_using [ho, hkn])
    rw [show 8 * 0 = 0 from rfl, Nat.zero_add, zeroOn_shift q _ _ _ (by omega_using [hqb, hkn]),
      zeroOn_trans _ _ _ _ _ (by omega_using []) (by omega_using []),
      show 8 * k + 64 * (n / 8) + 8 * (n % 8) = 8 * (k + n) by omega_using []] at hst
    have htail : execBlock isa (stores 0 (n % 8) ++ [.addSp .t1 0])
        { s₁ with gpr := g, mem := zeroOn q (8 * k) (8 * k + 64 * (n / 8)) u.mem } =
        some ((({ s₁ with gpr := g, mem := zeroOn q (8 * k) (8 * (k + n)) u.mem } : State).write .t1
          (s₁.sp + BitVec.ofNat 64 0)), storesTr (q + BitVec.ofNat 64 (8 * k + 64 * (n / 8))) 0 (n % 8)) := by
      rw [execBlock_append, hst, Option.bind_some]
      simp only [execBlock, isa, exec_addSp (show 0 < 2048 by decide), Option.map_some, addrs, List.map_nil,
        List.append_nil]
    refine ⟨((({ s₁ with gpr := g, mem := zeroOn q (8 * k) (8 * (k + n)) u.mem } : State).write .t1
      (s₁.sp + BitVec.ofNat 64 0))).gpr, ?_, ?_, fun r h₁ h₂ => ?_⟩
    · have e := Exec.seq (.block hset) (.seq hl (.block htail))
      rw [List.nil_append] at e
      subst hs₁
      exact e
    · rw [RegUpd.gpr_write_self, s₁sp, hsp, BitVec.add_zero]
    · rw [RegUpd.gpr_write_of_ne _ _ h₁]; exact (gr r h₁ h₂).trans (s₁g r h₁ h₂)
  · simp only [h16, ↓reduceIte]
    exact ⟨u.gpr, .block (stores_run q b hq hb (Nat.le_of_lt hqb) n k u hkn h0 h1 hw), h1, fun _ _ _ => rfl⟩

/-- `runsL rs`, in a writable frame `⟨q, b⟩` at `sp` from `t1 = q`, zeroes what
`storesRuns rs` does, and changes no register but `t2`. -/
theorem runsL_run (q : Addr) (b : Nat) (hq : q.toNat % 8 = 0) (hb : b ≤ 2048)
    (hqb : q.toNat + b < 2 ^ 64) :
    ∀ (rs : List (Nat × Nat)) (u : State), (∀ p ∈ rs, 8 * (p.1 + p.2) ≤ b) → u.gpr .t0 = 0 →
      u.gpr .t1 = q → u.sp = q → ⟨q, b⟩ ∈ u.wr →
      ∃ g : Reg → BitVec 64, Exec isa (runsL rs) u (runsTrL q rs)
          { u with gpr := g, mem := zeroRuns q rs u.mem } ∧ g .t1 = q ∧
        ∀ r, r ≠ .t1 → r ≠ .t2 → g r = u.gpr r
  | [], u, _, _, h1, _, _ => ⟨u.gpr, .block rfl, h1, fun _ _ _ => rfl⟩
  | (k, n) :: rs, u, h, h0, h1, hsp, hw => by
    obtain ⟨g, e, g1, gr⟩ := runL_run q b k n hq hb hqb (h _ List.mem_cons_self) u h0 h1 hsp hw
    obtain ⟨g', e', g1', gr'⟩ := runsL_run q b hq hb hqb rs
      { u with gpr := g, mem := zeroOn q (8 * k) (8 * (k + n)) u.mem }
      (fun p hp => h p (List.mem_cons_of_mem _ hp)) ((gr .t0 (by decide) (by decide)).trans h0) g1 hsp hw
    exact ⟨g', .seq e e', g1', fun r h₁ h₂ => (gr' r h₁ h₂).trans (gr r h₁ h₂)⟩

/-- The trace of `wipeSelL fs` from `sp = p`. -/
def wipeSelTrL : List (Nat × List (Nat × Nat)) → Addr → List Leak
  | [], _ => []
  | (b, rs) :: bs, p => runsTrL (p - BitVec.ofNat 64 b) rs ++ wipeSelTrL bs (p - BitVec.ofNat 64 b)

/-- The trace of `wipeSel fs` from `sp = p`. -/
def wipeSelTr : List (Nat × List (Nat × Nat)) → Addr → List Leak
  | [], _ => []
  | (b, rs) :: bs, p => runsTr (p - BitVec.ofNat 64 b) rs ++ wipeSelTr bs (p - BitVec.ofNat 64 b)

/-- The frames of `fs`: each of a size `alloc` takes, and its runs within it. -/
def FramesOk (fs : List (Nat × List (Nat × Nat))) : Prop :=
  ∀ f ∈ fs, 0 < f.1 ∧ f.1 ≤ 2048 ∧ f.1 % 16 = 0 ∧ ∀ p ∈ f.2, 8 * (p.1 + p.2) ≤ f.1

/-- The bytes of the frames of `fs`. -/
def sizeOf (fs : List (Nat × List (Nat × Nat))) : Nat := (fs.map (·.1)).sum

/-- `wipeSel fs` leaves the memory as it was outside its frames' `sizeOf fs` bytes below
`sp`, and changes no register but `t1`; `wipeSelL fs`, from the same state but its
registers `G`, leaves the same memory and unknowns, and changes no register but `t1` and
`t2`. -/
theorem wipeSel_run : ∀ (fs : List (Nat × List (Nat × Nat))) (u : State) (G : Reg → BitVec 64),
    FramesOk fs → sizeOf fs ≤ u.sp.toNat → u.sp.toNat % 16 = 0 → u.gpr .t0 = 0 → G .t0 = 0 →
    ∃ g g' m U, (∀ r, r ≠ .t1 → g r = u.gpr r) ∧ (∀ r, r ≠ .t1 → r ≠ .t2 → g' r = G r) ∧
      (∀ x, ¬ (x - (u.sp - BitVec.ofNat 64 (sizeOf fs))).toNat < sizeOf fs → m x = u.mem x) ∧
      Exec isa (wipeSel fs) u (wipeSelTr fs u.sp) { u with gpr := g, mem := m, unknowns := U } ∧
      Exec isa (wipeSelL fs) { u with gpr := G } (wipeSelTrL fs u.sp)
        { u with gpr := g', mem := m, unknowns := U }
  | [], u, G, _, _, _, _, _ => by
    refine ⟨u.gpr, G, u.mem, u.unknowns, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
    · simp only [wipeSel, wipeSelTr]
      exact .block rfl
    · simp only [wipeSelL, wipeSelTrL]
      exact .block rfl
  | (b, rs) :: bs, u, G, hv, hs, h16, h0, hG0 => by
    obtain ⟨hb0, hb, hb16, hrs⟩ := hv _ List.mem_cons_self
    have hbs : FramesOk bs := fun f h => hv f (List.mem_cons_of_mem _ h)
    simp only [sizeOf, List.map_cons, List.sum_cons] at hs
    have hS : sizeOf bs = (bs.map (·.1)).sum := rfl
    have hp := u.sp.isLt
    have hq : (u.sp - BitVec.ofNat 64 b).toNat = u.sp.toNat - b := toNat_sub_ofNat _ _ (by omega_using [hs])
    have hpush : isa.push (.alloc b) u =
        some { u with sp := u.sp - BitVec.ofNat 64 b, wr := ⟨u.sp - BitVec.ofNat 64 b, b⟩ :: u.wr } := by
      have h1 : b ≤ frameMax := by unfold frameMax; omega_using [hb]
      have h2 : b ≤ u.sp.toNat := by omega_using [hs]
      simp only [isa, push, hb0, h1, hb16, h2, and_self, ite_true]
    generalize hs₁ : ({ u with sp := u.sp - BitVec.ofNat 64 b, wr := ⟨u.sp - BitVec.ofNat 64 b, b⟩ :: u.wr } :
      State) = s₁ at hpush
    have hs₁sp : s₁.sp = u.sp - BitVec.ofNat 64 b := by rw [← hs₁]
    have hs₁wr : s₁.wr = ⟨u.sp - BitVec.ofNat 64 b, b⟩ :: u.wr := by rw [← hs₁]
    have hs₁g : s₁.gpr = u.gpr := by rw [← hs₁]
    have hs₁m : s₁.mem = u.mem := by rw [← hs₁]
    have hst := storesRuns_run (u.sp - BitVec.ofNat 64 b) b (by omega_using [hq, h16, hb16, hs]) hb
      (by omega_using [hq, hs, hp]) rs (s₁.write .t1 (s₁.sp + BitVec.ofNat 64 0)) hrs
      (by rw [RegUpd.gpr_write_of_ne _ _ (by decide), hs₁g, h0])
      (by rw [RegUpd.gpr_write_self, hs₁sp]; simp)
      (by rw [RegUpd.wr_write, hs₁wr]; exact List.mem_cons_self)
    have hblk : execBlock isa (.addSp .t1 0 :: storesRuns rs) s₁ =
        some ({ s₁.write .t1 (s₁.sp + BitVec.ofNat 64 0) with
          mem := zeroRuns (u.sp - BitVec.ofNat 64 b) rs s₁.mem },
          runsTr (u.sp - BitVec.ofNat 64 b) rs) := by
      simp only [execBlock, isa, exec_addSp (show 0 < 2048 by decide), hst, Option.map_some, addrs,
        List.map_nil, List.nil_append, RegUpd.mem_write]
    generalize hs₂ : ({ s₁.write .t1 (s₁.sp + BitVec.ofNat 64 0) with
      mem := zeroRuns (u.sp - BitVec.ofNat 64 b) rs s₁.mem } : State) = s₂ at hblk
    have hs₂sp : s₂.sp = u.sp - BitVec.ofNat 64 b := by rw [← hs₂]; exact hs₁sp
    have hs₂g0 : s₂.gpr .t0 = 0 := by rw [← hs₂]; simp [State.write, hs₁g, h0]
    have hs₂m : s₂.mem = zeroRuns (u.sp - BitVec.ofNat 64 b) rs u.mem := by rw [← hs₂, hs₁m]
    -- The looped frame, from the registers `G`.
    have hpushG : isa.push (.alloc b) { u with gpr := G } = some { s₁ with gpr := G } := by
      have h1 : b ≤ frameMax := by unfold frameMax; omega_using [hb]
      have h2 : b ≤ u.sp.toNat := by omega_using [hs]
      rw [← hs₁]
      simp only [isa, push, hb0, h1, hb16, h2, and_self, ite_true]
    have hsetG : execBlock isa [.addSp .t1 0] { s₁ with gpr := G } =
        some (({ s₁ with gpr := G } : State).write .t1 (s₁.sp + BitVec.ofNat 64 0), []) := by
      simp only [execBlock, isa, exec_addSp (show 0 < 2048 by decide), Option.map_some, addrs,
        List.map_nil, List.append_nil]
    generalize hX : ({ s₁ with gpr := G } : State).write .t1 (s₁.sp + BitVec.ofNat 64 0) = X at hsetG
    obtain ⟨gG, eG, -, grG⟩ := runsL_run (u.sp - BitVec.ofNat 64 b) b
      (by omega_using [hq, h16, hb16, hs]) hb (by omega_using [hq, hs, hp]) rs X hrs
      (by rw [← hX, RegUpd.gpr_write_of_ne _ _ (by decide)]; exact hG0)
      (by rw [← hX, RegUpd.gpr_write_self, hs₁sp]; simp)
      (by rw [← hX, RegUpd.sp_write]; exact hs₁sp)
      (by rw [← hX, RegUpd.wr_write]; show _ ∈ s₁.wr; rw [hs₁wr]; exact List.mem_cons_self)
    have grG' : ∀ r, r ≠ .t1 → r ≠ .t2 → gG r = G r := fun r h₁ h₂ => by
      rw [grG r h₁ h₂, ← hX, RegUpd.gpr_write_of_ne _ _ h₁]
    have hs₂G : ({ X with gpr := gG, mem := zeroRuns (u.sp - BitVec.ofNat 64 b) rs X.mem } : State) =
        { s₂ with gpr := gG } := by
      rw [← hs₂, ← hX, ← hs₁]; rfl
    rw [hs₂G] at eG
    obtain ⟨g, g', m, U, hg, hg', hm, he, heG⟩ := wipeSel_run bs s₂ gG hbs
      (by rw [hs₂sp, hq]; omega_using [hs, hS])
      (by rw [hs₂sp, hq]; omega_using [h16, hb16, hs]) hs₂g0
      ((grG' .t0 (by decide) (by decide)).trans hG0)
    generalize hs₃ : ({ s₂ with gpr := g, mem := m, unknowns := U } : State) = s₃ at he
    have hpop : isa.pop (.free b) s₁ s₃ = some { s₃ with
        sp := s₃.sp + BitVec.ofNat 64 b, wr := s₃.wr.tail,
        mem := lose s₃.mem s₃.sp b s₃.unknowns, unknowns := fun n => s₃.unknowns (n + b / 4) } := by
      have h1 : b ≤ frameMax := by unfold frameMax; omega_using [hb]
      have hw : s₃.wr = s₁.wr := by rw [← hs₃, ← hs₂]; rfl
      have hsp : s₃.sp = s₁.sp := by rw [← hs₃]; exact hs₂sp.trans hs₁sp.symm
      simp only [isa, pop, hb0, h1, hb16, hsp, hw, hs₁wr, hs₁sp, List.head?_cons, and_self, ite_true]
    have hpopG : isa.pop (.free b) { s₁ with gpr := G } { s₂ with gpr := g', mem := m, unknowns := U } =
        some { s₂ with
          gpr := g', sp := s₂.sp + BitVec.ofNat 64 b, wr := s₂.wr.tail,
          mem := lose m s₂.sp b U, unknowns := fun n => U (n + b / 4) } := by
      have h1 : b ≤ frameMax := by unfold frameMax; omega_using [hb]
      have hw : s₂.wr = s₁.wr := by rw [← hs₂]; rfl
      simp only [isa, pop, hb0, h1, hb16, hs₂sp, hw, hs₁wr, hs₁sp, List.head?_cons, and_self, ite_true]
    have efG := Exec.frame (M := isa) (i := Instr.alloc b) (j := Instr.free b) hpushG
      (.seq (.block hsetG) (.seq eG heG)) hpopG
    have ef := Exec.frame (M := isa) (i := Instr.alloc b) (j := Instr.free b) hpush (.seq (.block hblk) he) hpop
    have hs₃sp : s₃.sp = u.sp - BitVec.ofNat 64 b := by rw [← hs₃]; exact hs₂sp
    refine ⟨g, g', lose m (u.sp - BitVec.ofNat 64 b) b U, fun n => U (n + b / 4), fun r hr => ?_,
      fun r hr hr' => ?_, fun x hx => ?_, ?_, ?_⟩
    · rw [hg r hr, ← hs₂]
      exact (RegUpd.gpr_write_of_ne _ _ hr).trans (by rw [hs₁g])
    · rw [hg' r hr hr', grG' r hr hr']
    · have hx' : ¬ (x - (u.sp - BitVec.ofNat 64 (b + sizeOf bs))).toNat < b + sizeOf bs := hx
      have e1 : u.sp - BitVec.ofNat 64 b - BitVec.ofNat 64 (sizeOf bs) =
          u.sp - BitVec.ofNat 64 (b + sizeOf bs) := by
        rw [BitVec.ofNat_add, BitVec.sub_sub]
      have e2 : u.sp - BitVec.ofNat 64 b = u.sp - BitVec.ofNat 64 (b + sizeOf bs) +
          BitVec.ofNat 64 (sizeOf bs) := by
        rw [← e1, BitVec.sub_add_cancel]
      have ho := off_lt x (u.sp - BitVec.ofNat 64 (b + sizeOf bs)) (sizeOf bs) b
        (by omega_using [hs, hp, hS])
      have hin : ¬ (x - (u.sp - BitVec.ofNat 64 b)).toNat < b := by
        rw [e2]; intro h; exact hx' (by have := ho.mp h; omega_using [this])
      have hout : ¬ (x - (s₂.sp - BitVec.ofNat 64 (sizeOf bs))).toNat < sizeOf bs := by
        rw [hs₂sp, e1]; exact fun h => hx' (by omega_using [h])
      simp only [lose, hin, ite_false]
      rw [hm x hout, hs₂m, zeroRuns_out _ rs u.mem x hrs hin]
    · have et : (List.map Leak.addr (isa.addrs (.alloc b) u) ++
          (runsTr (u.sp - BitVec.ofNat 64 b) rs ++ wipeSelTr bs s₂.sp) ++
          List.map Leak.addr (isa.addrs (.free b) s₃)) = wipeSelTr ((b, rs) :: bs) u.sp := by
        simp only [addrs, List.map_nil, List.nil_append, List.append_nil, wipeSelTr, hs₂sp]
      rw [et] at ef
      have es : ({ s₃ with
          sp := s₃.sp + BitVec.ofNat 64 b, wr := s₃.wr.tail,
          mem := lose s₃.mem s₃.sp b s₃.unknowns, unknowns := fun n => s₃.unknowns (n + b / 4) } : State) =
          { u with gpr := g, mem := lose m (u.sp - BitVec.ofNat 64 b) b U, unknowns := fun n => U (n + b / 4) } := by
        subst hs₃ hs₂ hs₁
        cases u
        simp only [State.write, List.tail_cons, BitVec.sub_add_cancel]
      rw [es] at ef
      exact ef
    · have et : (List.map Leak.addr (isa.addrs (.alloc b) { u with gpr := G }) ++
          ([] ++ (runsTrL (u.sp - BitVec.ofNat 64 b) rs ++ wipeSelTrL bs s₂.sp)) ++
          List.map Leak.addr (isa.addrs (.free b) { s₂ with gpr := g', mem := m, unknowns := U })) =
          wipeSelTrL ((b, rs) :: bs) u.sp := by
        simp only [addrs, List.map_nil, List.nil_append, List.append_nil, wipeSelTrL, hs₂sp]
      rw [et] at efG
      have es : ({ s₂ with
          gpr := g', sp := s₂.sp + BitVec.ofNat 64 b, wr := s₂.wr.tail,
          mem := lose m s₂.sp b U, unknowns := fun n => U (n + b / 4) } : State) =
          { u with gpr := g', mem := lose m (u.sp - BitVec.ofNat 64 b) b U, unknowns := fun n => U (n + b / 4) } := by
        subst hs₃ hs₂ hs₁
        cases u
        simp only [State.write, List.tail_cons, BitVec.sub_add_cancel]
      rw [es] at efG
      exact efG

/-- The trace of `scrubTailSel rb fs` from `sp = p`: a function of `p`. -/
def tailSelTr (fs : List (Nat × List (Nat × Nat))) (p : Addr) : List Leak := [] ++ (wipeSelTr fs p ++ [])

/-- The trace of `scrubTailSelL rb fs` from `sp = p`: a function of `p`. -/
def tailSelTrL (fs : List (Nat × List (Nat × Nat))) (p : Addr) : List Leak := [] ++ (wipeSelTrL fs p ++ [])

/-- The clearing's run: it leaves the registers as `scrubAll`'s does (`finG`), and the memory
as it was outside its frames; the looped clearing (`scrubTailSelL`) ends in the same
state. -/
theorem tailSel_run {fs : List (Nat × List (Nat × Nat))} (hv : FramesOk fs)
    (u : State) (hs : sizeOf fs ≤ u.sp.toNat) (h16 : u.sp.toNat % 16 = 0) :
    ∃ m U, (∀ x, ¬ (x - (u.sp - BitVec.ofNat 64 (sizeOf fs))).toNat < sizeOf fs → m x = u.mem x) ∧
      Exec isa (scrubTailSel fs) u (tailSelTr fs u.sp)
        { u with gpr := finG 64 u.gpr, mem := m, unknowns := U } ∧
      Exec isa (scrubTailSelL fs) u (tailSelTrL fs u.sp)
        { u with gpr := finG 64 u.gpr, mem := m, unknowns := U } := by
  have h₀ : execBlock isa [zeroR .t0] u =
      some ({ u with gpr := fun r => if r ∈ [Reg.t0] then 0 else u.gpr r }, []) := zeroRs_run [.t0] u
  generalize hu₁ : ({ u with gpr := fun r => if r ∈ [Reg.t0] then 0 else u.gpr r } : State) = u₁ at h₀
  have hsp : u₁.sp = u.sp := by rw [← hu₁]
  have hmem : u₁.mem = u.mem := by rw [← hu₁]
  have hg₁ : ∀ r, r ≠ .t0 → u₁.gpr r = u.gpr r := fun r hr => by rw [← hu₁]; simp [hr]
  have ht0 : u₁.gpr .t0 = 0 := by rw [← hu₁]; simp
  obtain ⟨g, g', m, U, hg, hg', hm, hw, hwL⟩ := wipeSel_run fs u₁ u₁.gpr hv (hsp ▸ hs) (hsp ▸ h16) ht0 ht0
  have hc := zeroRs_run scratchRegs { u₁ with gpr := g, mem := m, unknowns := U }
  have hcL := zeroRs_run scratchRegs { u₁ with gpr := g', mem := m, unknowns := U }
  have e := Exec.seq (.block h₀) (.seq hw (.block hc))
  have eL := Exec.seq (.block h₀) (.seq hwL (.block hcL))
  have eg : (fun r => if r ∈ scratchRegs then 0 else g r) = finG 64 u.gpr := by
    funext r
    simp only [finG, fixA, show (64 : Nat) ≠ 0 by decide, show (64 : Nat) ≠ 32 by decide,
      show ¬ (64 : Nat) < 64 by decide, ite_false]
    by_cases h : r ∈ scratchRegs
    · simp [h]
    · have h0 : r ≠ .t0 := fun e => h (e ▸ by decide)
      have h1 : r ≠ .t1 := fun e => h (e ▸ by decide)
      simp only [h, ite_false, hg r h1, hg₁ r h0]
      by_cases ha : r = .a0
      · subst ha; simp
      · simp [ha]
  have egL : (fun r => if r ∈ scratchRegs then 0 else g' r) = finG 64 u.gpr := by
    rw [← eg]
    funext r
    by_cases h : r ∈ scratchRegs
    · simp [h]
    · have h1 : r ≠ .t1 := fun e => h (e ▸ by decide)
      have h2 : r ≠ .t2 := fun e => h (e ▸ by decide)
      simp only [h, ite_false, hg r h1, hg' r h1 h2]
  have et : ([] ++ (wipeSelTr fs u₁.sp ++ [])) = tailSelTr fs u.sp := by
    simp only [hsp, tailSelTr, List.nil_append]
  have etL : ([] ++ (wipeSelTrL fs u₁.sp ++ [])) = tailSelTrL fs u.sp := by
    simp only [hsp, tailSelTrL, List.nil_append]
  refine ⟨m, U, fun x hx => by rw [hm x (by rw [hsp]; exact hx), hmem], ?_, ?_⟩
  · simp only at e
    rw [eg, et] at e
    subst hu₁
    exact e
  · simp only at eL
    rw [egL, etL] at eL
    subst hu₁
    exact eL

/-! ## Verified -/

section

variable {A : Abi isa} {sig : Sig} {pre : Curry (sig.words A.ptrBits) (Mem → Prop)}
  {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
  {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))}

/-- A byte in the `S` bytes below `sp` is in the `stack` bytes below it, for `S ≤ stack`. -/
theorem below_le {sp x : Addr} {S stack : Nat} (hS : S ≤ stack) (hst : stack ≤ sp.toNat)
    (h : (x - (sp - BitVec.ofNat 64 S)).toNat < S) : (x - (sp - BitVec.ofNat 64 stack)).toNat < stack := by
  have hp := sp.isLt
  have e : x - (sp - BitVec.ofNat 64 stack) = (x - (sp - BitVec.ofNat 64 S)) + BitVec.ofNat 64 (stack - S) := by
    rw [← BitVec.ofNat_sub_ofNat_of_le (w := 64) stack S (by omega_using [hS, hst, hp]) hS]; bv_omega
  rw [e, toNat_add_of_lt _ _ (by omega_using [h, hS, hst, hp])]
  omega_using [h, hS]

/-- The window of `stack` bytes below the stack pointer is apart from every region. -/
theorem regions_out (hA : ScrubAbi A) {s : State} (h : (sig.contract A pre post wa stack leak).pre s) :
    ∀ g ∈ s.rd ++ s.wr, ∀ x, g.Contains x 1 → ¬ (x - (s.sp - BitVec.ofNat 64 stack)).toNat < stack := by
  intro g hg x hx hb
  by_cases h0 : stack = 0
  · subst h0; omega_using [hb]
  · exact (contract_pre_scrub hA h).2.2 g hg h0 x ((below_contains_iff _ _ _).mpr hb) hx

theorem finG_64_a0 (g : Reg → BitVec 64) : finG 64 g .a0 = g .a0 := by
  simp only [finG, fixA, show Reg.a0 ∉ scratchRegs by decide, show (64 : Nat) ≠ 0 by decide,
    show (64 : Nat) ≠ 32 by decide, show ¬ (64 : Nat) < 64 by decide, ite_false, ite_true]

/-- `c` followed by a clearing `T` that leaves the registers as `scrubAll`'s does and the
memory as it was outside the `sizeOf fs` bytes below `sp`, with a trace `trf sp`, is verified
against `c`'s contract. -/
theorem Verified.selTail {c T : Prog isa} {fs : List (Nat × List (Nat × Nat))} {trf : Addr → List Leak}
    (hA : ScrubAbi A) (h : Verified target c (sig.contract A pre post wa stack leak))
    (htail : ∀ u : State, sizeOf fs ≤ u.sp.toNat → u.sp.toNat % 16 = 0 →
      ∃ m U, (∀ x, ¬ (x - (u.sp - BitVec.ofNat 64 (sizeOf fs))).toNat < sizeOf fs → m x = u.mem x) ∧
        Exec isa T u (trf u.sp) { u with gpr := finG 64 u.gpr, mem := m, unknowns := U })
    (hsz : sizeOf fs ≤ stack)
    (hpost : PostOut (sig.contract A pre post wa stack leak) (sig.retBits A.ptrBits)) :
    Verified target (.seq c T) (sig.contract A pre post wa stack leak) := by
  obtain ⟨hcor, hct, hsat⟩ := h
  have run : ∀ s t u, (sig.contract A pre post wa stack leak).pre s → Exec isa c s t u →
      abiPreserved s u ∧ (sig.contract A pre post wa stack leak).post s u ∧ u.sp = s.sp := by
    intro s t u hs he
    obtain ⟨t', u', he', ha, hp⟩ := hcor s hs
    obtain ⟨-, rfl⟩ := Exec.det he he'
    exact ⟨ha, hp, ha.2.1⟩
  have tail : ∀ s t u, (sig.contract A pre post wa stack leak).pre s → Exec isa c s t u →
      ∃ m U, (∀ x, ¬ (x - (s.sp - BitVec.ofNat 64 (sizeOf fs))).toNat < sizeOf fs → m x = u.mem x) ∧
        Exec isa T u (trf s.sp)
          { u with gpr := finG 64 u.gpr, mem := m, unknowns := U } := by
    intro s t u hs he
    obtain ⟨h16s, hsts, -⟩ := contract_pre_scrub hA hs
    obtain ⟨-, -, hsp⟩ := run s t u hs he
    obtain ⟨m, U, hm, e⟩ := htail u
      (by rw [hsp]; rcases hsts with h0 | h0 <;> omega_using [h0, hsz]) (by rw [hsp]; exact h16s)
    refine ⟨m, U, fun x hx => hm x (by rw [hsp]; exact hx), ?_⟩
    rw [← hsp]; exact e
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, u, he, -⟩ := hcor s hs
    obtain ⟨ha, hq, hsp⟩ := run s t u hs he
    obtain ⟨m, U, hm, et⟩ := tail s t u hs he
    refine ⟨_, _, .seq he et, ⟨fun r hr => ?_, hsp, ?_⟩, ?_⟩
    · obtain ⟨h1, h2⟩ := not_scratch_preserved r hr
      simp only [finG, h1, h2, ite_false]
      exact ha.1 r hr
    · show finG 64 u.gpr .ra = _
      simp only [finG, show Reg.ra ∉ scratchRegs by decide, ite_false, show Reg.ra ≠ .a0 by decide]
      exact ha.2.2
    · refine hpost s u _ hs hq (fun x ⟨g, hg, hx⟩ => hm x fun hb => ?_) ?_
      · obtain ⟨-, hsts, -⟩ := contract_pre_scrub hA hs
        have hS : sizeOf fs ≤ s.sp.toNat := by rcases hsts with h0 | h0 <;> omega_using [h0, hsz]
        by_cases h0 : stack = 0
        · subst h0; omega_using [hsz, hb]
        · exact regions_out hA hs g hg x hx (below_le hsz (by omega_using [hsts, h0, hS]) hb)
      · show (finG 64 u.gpr .a0).setWidth _ = _
        rw [finG_64_a0]
  · cases e₁ with | seq a₁ b₁ =>
    cases e₂ with | seq a₂ b₂ =>
    obtain ⟨_, _, -, et₁⟩ := tail s₁ _ _ h₁ a₁
    obtain ⟨_, _, -, et₂⟩ := tail s₂ _ _ h₂ a₂
    obtain ⟨rfl, -⟩ := Exec.det b₁ et₁
    obtain ⟨rfl, -⟩ := Exec.det b₂ et₂
    rw [hct _ _ _ _ _ _ h₁ h₂ hp a₁ a₂, contract_pub_sp hA hp]

/-- `c` followed by `scrubSel`'s clearing but the result's (`scrubSelBody`) is verified
against `c`'s contract. -/
theorem Verified.scrubSelBody {c : Prog isa} {fs : List (Nat × List (Nat × Nat))}
    (hA : ScrubAbi A) (h : Verified target c (sig.contract A pre post wa stack leak))
    (hfs : FramesOk fs) (hsz : sizeOf fs ≤ stack)
    (hpost : PostOut (sig.contract A pre post wa stack leak) (sig.retBits A.ptrBits)) :
    Verified target (Impl.Scrub.RISCV64.scrubSelBody fs c)
      (sig.contract A pre post wa stack leak) :=
  Verified.selTail (T := scrubTailSel fs) (trf := tailSelTr fs) hA h
    (fun u hs h16 => let ⟨m, U, hm, e, _⟩ := tailSel_run hfs u hs h16; ⟨m, U, hm, e⟩) hsz hpost

/-- The same, of the looped clearing (`scrubSelBodyL`). -/
theorem Verified.scrubSelBodyL {c : Prog isa} {fs : List (Nat × List (Nat × Nat))}
    (hA : ScrubAbi A) (h : Verified target c (sig.contract A pre post wa stack leak))
    (hfs : FramesOk fs) (hsz : sizeOf fs ≤ stack)
    (hpost : PostOut (sig.contract A pre post wa stack leak) (sig.retBits A.ptrBits)) :
    Verified target (Impl.Scrub.RISCV64.scrubSelBodyL fs c)
      (sig.contract A pre post wa stack leak) :=
  Verified.selTail (T := scrubTailSelL fs) (trf := tailSelTrL fs) hA h
    (fun u hs h16 => let ⟨m, U, hm, _, e⟩ := tailSel_run hfs u hs h16; ⟨m, U, hm, e⟩) hsz hpost

/-- A run of `c` then the looped clearing, from where `c`'s contract starts, ends where `c`
then the unrolled clearing that the residue analysis sees ends. -/
theorem selL_to_sel {c : Prog isa} {fs : List (Nat × List (Nat × Nat))}
    (hA : ScrubAbi A) (h : Verified target c (sig.contract A pre post wa stack leak))
    (hfs : FramesOk fs) (hsz : sizeOf fs ≤ stack) {s X : State} {t : List Leak}
    (hs : (sig.contract A pre post wa stack leak).pre s)
    (e : Exec isa (Impl.Scrub.RISCV64.scrubSelBodyL fs c) s t X) :
    ∃ t', Exec isa (Impl.Scrub.RISCV64.scrubSelBody fs c) s t' X := by
  obtain ⟨hcor, -, -⟩ := h
  cases e with | seq a b =>
  obtain ⟨t₀, u₀, he', ha, -⟩ := hcor s hs
  obtain ⟨-, rfl⟩ := Exec.det he' a
  have hsp : u₀.sp = s.sp := ha.2.1
  obtain ⟨h16s, hsts, -⟩ := contract_pre_scrub hA hs
  obtain ⟨m, U, -, eU, eL⟩ := tailSel_run hfs u₀
    (by rw [hsp]; rcases hsts with h0 | h0 <;> omega_using [h0, hsz]) (by rw [hsp]; exact h16s)
  obtain ⟨-, rfl⟩ := Exec.det b eL
  exact ⟨_, .seq a eU⟩

/-- The state after `retFix rb` from `u`. -/
def fixState (rb : Nat) (u : State) : State :=
  { u with gpr := fun r => if r = .a0 then fixA rb (u.gpr .a0) else u.gpr r }

/-- Code verified against a contract, then `retFix rb` for its result of `rb` bits: verified
against the same contract, whose postcondition reads only the result's bits of `a0`. -/
theorem Verified.withRetFix {c : Prog isa}
    (h : Verified target c (sig.contract A pre post wa stack leak)) (hrb : sig.retBits A.ptrBits ≤ 64)
    (hpost : PostOut (sig.contract A pre post wa stack leak) (sig.retBits A.ptrBits)) :
    Verified target (.seq c (.block (Impl.Scrub.RISCV64.retFix (sig.retBits A.ptrBits))))
      (sig.contract A pre post wa stack leak) := by
  obtain ⟨hcor, hct, hsat⟩ := h
  have fx : ∀ u, Exec isa (.block (Impl.Scrub.RISCV64.retFix (sig.retBits A.ptrBits))) u []
      (fixState (sig.retBits A.ptrBits) u) := fun u => .block (retFix_run hrb u)
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, u, he, ha, hq⟩ := hcor s hs
    refine ⟨_, _, .seq he (fx u), ⟨fun r hr => ?_, ha.2.1, ?_⟩, ?_⟩
    · simp only [fixState, (not_scratch_preserved r hr).2, ite_false]; exact ha.1 r hr
    · simp only [fixState, show Reg.ra ≠ .a0 by decide, ite_false]; exact ha.2.2
    · refine hpost s u _ hs hq (fun _ _ => rfl) ?_
      simp only [fixState, ite_true]
      exact fixA_low hrb _
  · cases e₁ with | seq a₁ b₁ =>
    cases e₂ with | seq a₂ b₂ =>
    rw [(Exec.det b₁ (fx _)).1, (Exec.det b₂ (fx _)).1, hct _ _ _ _ _ _ h₁ h₂ hp a₁ a₂]

/-- Two runs that agree on everything but `a0` (`Outside 64`), then `retFix rb`, agree on
everything but the result (`RetOutside`). -/
theorem retFix_outside (hA : ScrubAbi A) {rb : Nat} (hrb : rb ≤ 64) (hr : sig.retBits A.ptrBits = rb)
    {X Y : State} (O : Outside 64 X Y) :
    RetOutside (sig.contract A pre post wa stack leak) rb (fixState rb X) (fixState rb Y) := by
  obtain ⟨h₁, h₂, h₃, -, h₅, h₆⟩ := O
  refine retOutside_of ⟨h₁, h₂, fun r hr => ?_, by rw [ushiftRight_64, ushiftRight_64], h₅, h₆⟩
    (fun h32 => ?_) (fun h32 => ⟨contract_retExt32 hA (hr.trans h32), ?_, ?_⟩)
  · simp only [fixState, hr, ite_false]; exact h₃ r hr
  · simp only [fixState, ite_true]; rw [fixA_hi hrb h32, fixA_hi hrb h32]
  all_goals simp only [fixState, ite_true]; subst h32; exact fixA_sext _

end

/-! ## A registration's code, scrubbed -/

/-- `FramesOk`, decided. -/
def framesOkB (fs : List (Nat × List (Nat × Nat))) : Bool :=
  fs.all fun f => decide (0 < f.1) && decide (f.1 ≤ 2048) && decide (f.1 % 16 = 0) &&
    f.2.all fun p => decide (8 * (p.1 + p.2) ≤ f.1)

theorem framesOk_of {fs : List (Nat × List (Nat × Nat))} (h : framesOkB fs = true) : FramesOk fs := by
  intro f hf
  simp only [framesOkB, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h f hf
  exact ⟨h1, h2, h3, h4⟩

theorem scrubSelBody_verified {api : Api} (r : Unscrubbed api target) (fs : List (Nat × List (Nat × Nat)))
    (hfs : FramesOk fs) (hsz : sizeOf fs ≤ r.stack) (hpost : PostOut r.contract (retBitsOf r)) :
    Verified target (scrubSelBody fs r.code) r.contract := by
  obtain ⟨pre, post, leak, e⟩ := r.ofSig
  have hv := r.verified
  have hp := hpost
  unfold retBitsOf at hp
  rw [e] at hv hp ⊢
  exact Verified.scrubSelBody (ScrubAbi.of r.consts api.sig r.tables) hv hfs hsz hp

theorem scrubSelBodyL_verified {api : Api} (r : Unscrubbed api target) (fs : List (Nat × List (Nat × Nat)))
    (hfs : FramesOk fs) (hsz : sizeOf fs ≤ r.stack) (hpost : PostOut r.contract (retBitsOf r)) :
    Verified target (scrubSelBodyL fs r.code) r.contract := by
  obtain ⟨pre, post, leak, e⟩ := r.ofSig
  have hv := r.verified
  have hp := hpost
  unfold retBitsOf at hp
  rw [e] at hv hp ⊢
  exact Verified.scrubSelBodyL (ScrubAbi.of r.consts api.sig r.tables) hv hfs hsz hp

/-- `selL_to_sel` of `r`'s code. -/
theorem scrubSelL_to_sel {api : Api} (r : Unscrubbed api target) {fs : List (Nat × List (Nat × Nat))}
    (hfs : FramesOk fs) (hsz : sizeOf fs ≤ r.stack) {s X : State} {t : List Leak}
    (hs : r.contract.pre s) (e : Exec isa (scrubSelBodyL fs r.code) s t X) :
    ∃ t', Exec isa (scrubSelBody fs r.code) s t' X := by
  obtain ⟨pre, post, leak, er⟩ := r.ofSig
  have hv := r.verified
  rw [er] at hv hs
  exact selL_to_sel (ScrubAbi.of r.consts api.sig r.tables) hv hfs hsz hs e

theorem scrubSelCode_verified {api : Api} (r : Unscrubbed api target) (fs : List (Nat × List (Nat × Nat)))
    (hfs : FramesOk fs) (hsz : sizeOf fs ≤ r.stack) (hrb : retBitsOf r ≤ 64)
    (hpost : PostOut r.contract (retBitsOf r)) :
    Verified target (scrubSel (retBitsOf r) fs r.code) r.contract := by
  have hb := scrubSelBodyL_verified r fs hfs hsz hpost
  obtain ⟨pre, post, leak, e⟩ := r.ofSig
  have hp := hpost
  unfold retBitsOf at hrb hp ⊢
  rw [e] at hb hp ⊢
  exact Verified.withRetFix hb hrb hp

/-- Where the residue analysis of `r`'s function starts holds of the states its contract
starts from, if the `e.2` bytes from what each register `e.1` of `bp0` holds are in its
regions. -/
theorem scrubSel_pre {api : Api} (r : Unscrubbed api target) (bp0 : List (Reg × Nat))
    (hbp : ∀ s, r.contract.pre s → ∀ e ∈ bp0, ∀ i < e.2, ∃ g ∈ s.rd ++ s.wr,
      g.Contains (s.gpr e.1 + BitVec.ofNat 64 i) 1) :
    ∀ s, r.contract.pre s → r.stack ≤ s.sp.toNat ∧
      (∀ g ∈ s.rd ++ s.wr, ∀ x, g.Contains x 1 → ¬ (x - (s.sp - BitVec.ofNat 64 r.stack)).toNat < r.stack) ∧
      ∀ e ∈ bp0, ∀ i < e.2, ¬ (s.gpr e.1 + BitVec.ofNat 64 i - (s.sp - BitVec.ofNat 64 r.stack)).toNat < r.stack := by
  intro s hs
  obtain ⟨pre, post, leak, e⟩ := r.ofSig
  have hs' := hs
  rw [e] at hs'
  have hA := ScrubAbi.of r.consts api.sig r.tables
  have hout := regions_out hA hs'
  obtain ⟨-, hsts, -⟩ := contract_pre_scrub hA hs'
  refine ⟨?_, hout, fun e he i hi => ?_⟩
  · rcases hsts with h0 | h0
    · rw [h0]; exact Nat.zero_le _
    · exact h0
  obtain ⟨g, hg, hc⟩ := hbp s hs e he i hi
  exact hout g hg _ hc

/-- `r`'s code followed by the clearing of only the runs of `fs` returns without secret
residue if the residue analysis of all of it but `retFix` (`scrubSelBody`), stated of `code`
and `W`, which are `r`'s code and stack (so that the kernel evaluates it without the
registration, whose proofs mention the code), ends in `done 64`: every register but `a0` as
in the other run, which `retFix` then leaves as the result requires (`retFix_outside`). -/
theorem scrubSel_noResidue {api : Api} (r : Unscrubbed api target) (fs : List (Nat × List (Nat × Nat)))
    (bp0 : List (Reg × Nat)) (hfs : FramesOk fs) (hsz : sizeOf fs ≤ r.stack) (hrb : retBitsOf r ≤ 64)
    (hpost : PostOut r.contract (retBitsOf r))
    (hbp : ∀ s, r.contract.pre s → ∀ e ∈ bp0, ∀ i < e.2, ∃ g ∈ s.rd ++ s.wr,
      g.Contains (s.gpr e.1 + BitVec.ofNat 64 i) 1)
    (code : Prog isa) (W : Nat) (hc : r.code = code) (hW : r.stack = W)
    (hres : ∃ hc, (rtaint.check (RTaint.init W bp0) (scrubSelBody fs code) hc).any (RTaint.done 64) = true) :
    NoResidue (scrubSel (retBitsOf r) fs r.code) r.contract (retBitsOf r) := by
  have hb := RTaint.noResidue_of_verified (scrubSelBody_verified r fs hfs hsz hpost) (scrubSel_pre r bp0 hbp)
    (by subst hc hW; exact hres)
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ho hu e₁ e₂
  cases e₁ with | seq a₁ b₁ =>
  cases e₂ with | seq a₂ b₂ =>
  obtain ⟨-, rfl⟩ := Exec.det b₁ (.block (retFix_run hrb _))
  obtain ⟨-, rfl⟩ := Exec.det b₂ (.block (retFix_run hrb _))
  obtain ⟨_, a₁'⟩ := scrubSelL_to_sel r hfs hsz h₁ a₁
  obtain ⟨_, a₂'⟩ := scrubSelL_to_sel r hfs hsz h₂ a₂
  have O : Outside 64 _ _ := (hb _ _ _ _ _ _ h₁ h₂ hp ho hu a₁' a₂').elim id (·.1)
  obtain ⟨pre, post, leak, e⟩ := r.ofSig
  rw [e]
  exact retFix_outside (ScrubAbi.of r.consts api.sig r.tables) hrb rfl O

/-! ## A buffer the first argument points to -/

theorem args_of (cs : List (String × List (BitVec 64))) (sig : Sig) (ts : List (String × List FnTable))
 :
    ((abi.withConsts cs).withTables sig ts).args = abi.args := by
  unfold Abi.withTables; split <;> unfold Abi.withConsts <;> split <;> rfl

theorem abi_args_head {ws : List Nat} {f : State → List (BitVec 64)} (h : abi.args ws = some f)
    (hne : ws ≠ []) (s : State) : ∃ vs, f s = s.gpr .a0 :: vs := by
  simp only [abi] at h
  split at h
  · cases h
    obtain ⟨w, ws', rfl⟩ := List.exists_cons_of_ne_nil hne
    exact ⟨((argRegs.take (w :: ws').length).map s.gpr).tail, by simp [argRegs, List.take_succ_cons]⟩
  · split at h
    · cases h
      exact ⟨(argRegs.map s.gpr ++ (List.range (ws.length - argRegs.length)).map (stackArg s)).tail,
        by simp [argRegs]⟩
    · cases h

/-- The array the first parameter of `sig` is, at `a0`, is among the regions of a state
the contract starts from. -/
theorem firstArray_mem {A : Abi isa} (hA : ScrubAbi A) (hargs : A.args = abi.args) {sig : Sig}
    {pre : Curry (sig.words A.ptrBits) (Mem → Prop)} {post : sig.Post A.ptrBits} {wa : Bool} {stack : Nat}
    {leak : Option (Curry (sig.words A.ptrBits) (Mem → List Nat))} {nm : String} {m : Bool} {e : Elem}
    {n : Nat} {rest : List (String × Param)} (hp : sig.params = (nm, .array m e n) :: rest) {s : State}
    (h : (sig.contract A pre post wa stack leak).pre s) :
    ⟨s.gpr .a0, n * e.size⟩ ∈ s.rd ++ s.wr := by
  simp only [Sig.contract] at h
  split at h
  · exact h.elim
  rename_i vals hv
  obtain ⟨-, hrd, hwr, -⟩ := h
  rw [hargs] at hv
  have hne : (sig.words A.ptrBits).map (·.bits A.ptrBits) ≠ [] := by
    simp only [Sig.words, hp, List.flatMap_cons, Param.words, List.cons_append, List.map_cons, ne_eq,
      reduceCtorEq, not_false_eq_true]
  obtain ⟨vs, hvs⟩ := abi_args_head hv hne s
  have hb : (⟨s.gpr .a0, n * e.size⟩, m) ∈ Sig.bufs sig.params (vals s) := by
    rw [hp, hvs]; exact List.mem_cons_self
  cases m with
  | false =>
    apply List.mem_append_left; apply hA.rdSub; rw [hrd]
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ hb),
      by simp⟩, rfl⟩
  | true =>
    apply List.mem_append_right; rw [← hA.wr, hwr]
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ hb),
      rfl⟩, rfl⟩

/-- `scrubSel_noResidue`'s `hbp` for no buffer (`bp0 = []`). -/
theorem hbp_nil {api : Api} (r : Unscrubbed api target) :
    ∀ s, r.contract.pre s → ∀ q ∈ ([] : List (Reg × Nat)), ∀ i < q.2, ∃ g ∈ s.rd ++ s.wr,
      g.Contains (s.gpr q.1 + BitVec.ofNat 64 i) 1 :=
  fun _ _ _ hq => nomatch hq

/-- `scrubSel_noResidue`'s `hbp` for `bp0 = [(a0, n * e.size)]`, of a function whose first
parameter is an array of `n` elements of `e`. -/
theorem hbp_firstArray {api : Api} (r : Unscrubbed api target) {nm : String} {m : Bool} {e : Elem}
    {n : Nat} {rest : List (String × Param)} (hp : api.sig.params = (nm, .array m e n) :: rest) :
    ∀ s, r.contract.pre s → ∀ q ∈ [(Reg.a0, n * e.size)], ∀ i < q.2, ∃ g ∈ s.rd ++ s.wr,
      g.Contains (s.gpr q.1 + BitVec.ofNat 64 i) 1 := by
  intro s hs q hq i hi
  simp only [List.mem_singleton] at hq
  subst hq
  obtain ⟨pre, post, leak, eq⟩ := r.ofSig
  rw [eq] at hs
  refine ⟨_, firstArray_mem (ScrubAbi.of r.consts api.sig r.tables)
    (args_of r.consts api.sig r.tables) hp hs, ?_⟩
  have e' : s.gpr .a0 + BitVec.ofNat 64 i - s.gpr .a0 = BitVec.ofNat 64 i := by bv_omega
  simp only [Region.Contains, e', BitVec.toNat_ofNat]
  have := Nat.mod_le i (2 ^ 64)
  omega_using [this, hi]

/-! ## The theorem a registration binds -/

/-- What `verifiedScrubbedSel` needs of the frames `fs` it clears runs of,
within a stack of `stack` bytes, with a result of `rb` bits: each frame a
nonzero multiple of 16 bytes, at most 2048, that holds its runs
(`FramesOk`); all of them within the stack; a result of at most 64 bits. -/
def selSide (fs : List (Nat × List (Nat × Nat))) (stack rb : Nat) : Bool :=
  framesOkB fs && decide (sizeOf fs ≤ stack) && decide (rb ≤ 64)

theorem of_selSide {fs : List (Nat × List (Nat × Nat))} {stack rb : Nat} (h : selSide fs stack rb = true) :
    FramesOk fs ∧ sizeOf fs ≤ stack ∧ rb ≤ 64 := by
  simp only [selSide, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨framesOk_of h.1.1, h.1.2, h.2⟩

/-- `r`'s code `code` with its cleanup of only the runs of `fs`
(`scrubSel`, with a result of `rb` bits) meets `r`'s contract in constant
time and returns without secret residue: the theorem about the code that a
registration binds. The residue analysis of the code with its cleanup but
`retFix` (`scrubSelBody`; `RISCV64.rtaint`, from a state where the `e.2` bytes
from what each register `e.1` of `bp0` holds are buffers of the contract's:
`hbp`) ends in `done 64`: `hres`, which the kernel evaluates where the theorem
is used (`taint_decide_ct`), stated of `code` and `W`. -/
theorem verifiedScrubbedSel {api : Api} (r : Unscrubbed api target)
    (fs : List (Nat × List (Nat × Nat))) (bp0 : List (Reg × Nat)) {code : Prog isa} {W rb : Nat}
    (hpost : PostOut r.contract rb) (hs : selSide fs W rb = true)
    (hbp : ∀ s, r.contract.pre s → ∀ e ∈ bp0, ∀ i < e.2, ∃ g ∈ s.rd ++ s.wr,
      g.Contains (s.gpr e.1 + BitVec.ofNat 64 i) 1)
    (hres : ∃ hc, (rtaint.check (RTaint.init W bp0) (scrubSelBody fs code) hc).any
      (RTaint.done 64) = true)
    (hfp : noFp code = true := by lit_decide)
    (hc : r.code = code := by rfl) (hW : r.stack = W := by rfl)
    (hb : retBitsOf r = rb := by rfl) :
    VerifiedScrubbed target (scrubSel rb fs code) r.contract rb := by
  subst hc hW hb
  have h := of_selSide hs
  refine ⟨scrubSelCode_verified r fs h.1 h.2.1 h.2.2 hpost,
    scrubSel_noResidue r fs bp0 h.1 h.2.1 h.2.2 hpost hbp _ _ rfl rfl hres,
    retAbi_of_fixA (retBits32 r) (fun _ _ _ _ he => ?_), fpSafe_of_noFp (scrubSel_noFp hfp)⟩
  cases he with | seq _ hb =>
  obtain ⟨-, rfl⟩ := Exec.det hb (.block (retFix_run h.2.2 _))
  simp only [ite_true]
  exact ⟨_, rfl⟩

end VG.RISCV64.Scrub
