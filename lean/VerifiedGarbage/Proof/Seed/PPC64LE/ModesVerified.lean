module

public import VerifiedGarbage.Impl.Modes.Ops
public import VerifiedGarbage.Impl.Seed.PPC64LE.Modes
public import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.Framework.Covers
public import VerifiedGarbage.Proof.Framework.PPC64LE.Call
public import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
public import VerifiedGarbage.Proof.Framework.PPC64LE.SlotTaint
public import VerifiedGarbage.Proof.Framework.PPC64LE.VectorBytes
public import VerifiedGarbage.Proof.Framework.PowLit
public import VerifiedGarbage.Proof.Modes.PPC64LE.Core
public import VerifiedGarbage.Proof.Modes.PPC64LE.Seq
public import VerifiedGarbage.Proof.Modes.PPC64LE.Wide
public import VerifiedGarbage.Proof.Seed.CbcScratch
public import VerifiedGarbage.Proof.Seed.FbScratch
public import VerifiedGarbage.Proof.Seed.G
public import VerifiedGarbage.Proof.Seed.ModeBytes
public import VerifiedGarbage.Proof.Seed.PPC64LE.SerialSbox
public import VerifiedGarbage.Proof.Seed.PPC64LE.Verified
public import VerifiedGarbage.Proof.Seed.Rounds
public import VerifiedGarbage.Spec.Cfb
public import VerifiedGarbage.Spec.Ofb
public import VerifiedGarbage.TCB.PPC64LE.Isa
import VerifiedGarbage.Proof.Aes.Vector
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Bswap
import VerifiedGarbage.Proof.Framework.Interleave
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.CallOf
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
import VerifiedGarbage.Proof.Framework.Taint
import VerifiedGarbage.Proof.Modes.PPC64LE.Modes
import VerifiedGarbage.Proof.Modes.Steps
import VerifiedGarbage.Proof.Seed.Memory
import VerifiedGarbage.Proof.Seed.PPC64LE.CallSum
import VerifiedGarbage.Proof.Seed.PPC64LE.Lit
import VerifiedGarbage.Proof.Seed.PPC64LE.ModesLit
meta import VerifiedGarbage.Impl.Seed.PPC64LE.Modes
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.PPC64LE.SlotTaint
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Vector
meta import VerifiedGarbage.Proof.Framework.RegSet
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Seed.PPC64LE.CallSum
meta import VerifiedGarbage.Proof.Seed.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Seed.PPC64LE.ModesLit

/-!
# Constant-time SEED modes on PPC64LE

Only the pointers and the count (`r3`–`r7`) are public. The analysis is
`VG.PPC64LE.slotTaint`: the modes keep their state (the IV's address, the
steps left and the data pointer) in `r29`–`r31`, which no core writes.
The core takes `sb` back from `r8`, which the analysis knows to point at the
scratch buffer. The blocks functions are analysed once, as summaries of their
calls (`CallSum.lean`). The serial modes (CBC and CFB encryption, OFB) run
the single-block core (`Impl/Seed/PPC64LE/Serial.lean`), a call of a
function that calls nothing, so the vector analysis (`vectorTaint`) proves
them, from the public arguments (`modes_agreeV`).

`modeContract post` is the modes' contract with the working space as the
fifth argument: its precondition gives the writable regions and the
registers that point at them (`modes_agree`).
-/

@[expose] public section

namespace VG.Proof.Seed.PPC64LE

open VG VG.PPC64LE VG.Impl.Seed.PPC64LE

/-- The modes' public arguments: the stack pointer and `r3`–`r7`. -/
def modePub (s₁ s₂ : State) : Prop :=
  s₁.sp = s₂.sp ∧ ∀ r ∈ [Reg.r3, .r4, .r5, .r6, .r7], s₁.gpr r = s₂.gpr r

/-- A mode's function on PPC64LE with its working space of `w` words as the
fifth argument, and the postcondition `post`. -/
def modeContract (w : Nat) (post : State → State → Prop) : Contract isa where
  pre s :=
    let key : Region := ⟨s.gpr .r3, 128⟩
    let iv : Region := ⟨s.gpr .r4, 16⟩
    let data : Region := ⟨s.gpr .r5, 16 * (s.gpr .r6).toNat⟩
    let scratch : Region := ⟨s.gpr .r7, 8 * w⟩
    s.rd = [key] ∧ s.wr = [iv, data, scratch] ∧
      key.Disjoint iv ∧ key.Disjoint data ∧ key.Disjoint scratch ∧ iv.Disjoint data ∧
      iv.Disjoint scratch ∧ data.Disjoint scratch ∧
      (s.gpr .r4).toNat + 16 ≤ 2 ^ 64 ∧ (s.gpr .r5).toNat + 16 * (s.gpr .r6).toNat ≤ 2 ^ 64 ∧
      (s.gpr .r7).toNat + 8 * w ≤ 2 ^ 64
  post := post
  pub := modePub

/-- The taint on entry: the arguments public, the IV, the data and the
scratch buffer the writable regions at `r4`, `r5` and `r7`, the scratch
buffer's whole length known. -/
def modeTaint (w : Nat) : SlotTaint.T := SlotTaint.mk' [.r3, .r4, .r5, .r6, .r7] [16, 0, 8 * w]
  [(.r4, 0), (.r5, 1), (.r7, 2)]

theorem modes_agree {w : Nat} {post : State → State → Prop} (s₁ s₂ : State)
    (h₁ : (modeContract w post).pre s₁) (h₂ : (modeContract w post).pre s₂) (hp : modePub s₁ s₂) :
    SlotTaint.Agree (modeTaint w) s₁ s₂ := by
  obtain ⟨-, hw₁, -, -, -, dVD, dVS, dDS, fV, fD, fS⟩ := h₁
  obtain ⟨-, hw₂, -⟩ := h₂
  obtain ⟨hsp, hr⟩ := hp
  have r4 := hr .r4 (by simp)
  have r5 := hr .r5 (by simp)
  have r6 := hr .r6 (by simp)
  have r7 := hr .r7 (by simp)
  refine SlotTaint.agree_mk' hsp (fun r h => hr r (by simpa using h)) (by rw [hw₁, hw₂, r4, r5, r6, r7])
    ?_ ?_ ?_ ?_ ?_
  · rw [hw₁]
    exact .cons (Nat.le_refl _) (.cons (Nat.zero_le _) (.cons (Nat.le_refl _) .nil))
  · rw [hw₁]
    refine .cons (fun r hr => ?_) (.cons (fun r hr => ?_) (.cons (fun r hr => absurd hr List.not_mem_nil) .nil))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact dVD
      · exact dVS
    · simp only [List.mem_singleton] at hr; subst hr; exact dDS
  · rw [hw₁]
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> dsimp only <;> omega_arith
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [SlotTaint.region, hw₁]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [SlotTaint.region, hw₂]

/-- The public arguments agree: the vector analysis's taint on entry, for
the modes over the single-block core, which call only its function. -/
theorem modes_agreeV {w : Nat} {post : State → State → Prop} (s₁ s₂ : State)
    (_ : (modeContract w post).pre s₁) (_ : (modeContract w post).pre s₂) (hp : modePub s₁ s₂) :
    VG.PPC64LE.Taint.Agree (VG.PPC64LE.Taint.ofRegs [.r3, .r4, .r5, .r6, .r7]) s₁ s₂ := by
  obtain ⟨hsp, hr⟩ := hp
  refine ⟨hsp, fun r h => hr r ?_⟩
  simpa only [VG.PPC64LE.Taint.mem_ofRegs] using h

theorem cbcEncryptChained_constantTime {post : State → State → Prop} :
    ConstantTime isa (modeContract 40 post).pre modePub cbcEncryptChained :=
  VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4, .r5, .r6, .r7]) modes_agreeV
    (by taint_decide)

theorem cbcDecryptChained_constantTime {post : State → State → Prop} :
    ConstantTime isa (modeContract 70 post).pre modePub cbcDecryptChained :=
  VG.Taint.constantTime_of_exists (A := slotTaint) (modeTaint 70) modes_agree (by taint_decide_sum [decryptSumW])

theorem ofb_constantTime {post : State → State → Prop} : ConstantTime isa (modeContract 40 post).pre modePub ofb :=
  VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4, .r5, .r6, .r7]) modes_agreeV
    (by taint_decide)

theorem cfbEncrypt_constantTime {post : State → State → Prop} :
    ConstantTime isa (modeContract 40 post).pre modePub cfbEncrypt :=
  VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4, .r5, .r6, .r7]) modes_agreeV
    (by taint_decide)

theorem cfbDecrypt_constantTime {post : State → State → Prop} :
    ConstantTime isa (modeContract 70 post).pre modePub cfbDecrypt :=
  VG.Taint.constantTime_of_exists (A := slotTaint) (modeTaint 70) modes_agree (by taint_decide_sum [encryptSumW])

end VG.Proof.Seed.PPC64LE

end

/-! ### `Seed.PPC64LE.SerialCore`, which this module and modules that import it used -/

section

/-! ### `Seed.PPC64LE.ModeCore`, which this module and modules that import it used -/

section

/-!
# SEED's core for the modes on PPC64LE

`coreSpec d g`: SEED's core for the direction `d` on `g ≤ 16` blocks
(`Impl.Seed.PPC64LE.core d g`) meets what the modes need of a core
(`Proof.Modes.PPC64LE.CoreSpec`), with the key a schedule, read in place
through `r3`, its cipher `Proof.Seed.dirCipher d`. The schedule is
readable and apart from the regions the mode writes (`KeyArgs`), and from
the scratch buffer (`Ready`), so nothing the mode or the core writes changes
it.

The core (`crypt_ok`) calls the blocks function on the buffer's blocks
(`WP.call`, with ECB's code, `blocks_correct`), which writes no
callee-saved register, and leaves the working space's address in `r8` and
the key pointer at the first round's key (`EcbPost`), from which the core
takes `sb` and `r3` back.

`dirCoreSpec d` and `wideCoreSpec d` are those of `dirCore d` and
`wideCore d`, of one and sixteen blocks.
-/

@[expose] public section

namespace VG.Proof.Seed.PPC64LE.Mode

open VG VG.PPC64LE VG.Impl.Seed.PPC64LE VG.Proof.Seed.PPC64LE VG.PPC64LE.RegUpd
open VG.Proof.Modes.PPC64LE (coreRegion blkRegion blkAddr slotA CoreSpec Layout ScrIn kept)
open VG.Spec.Seed (Direction)
open VG.Spec.Aes (bytesAt)

/-- The schedule. -/
abbrev keyR (s : State) : Region := ⟨s.gpr .r3, 128⟩

/-- The schedule at `r3` is `k`, readable, and apart from the regions `rs`. -/
def KeyArgs (s : State) (rs : List Region) (k : Spec.Seed.Schedule) : Prop :=
  Spec.Seed.scheduleAt s.mem (s.gpr .r3) = k ∧ keyR s ∈ s.rd ∧ ∀ r ∈ rs, (keyR s).Disjoint r

/-- The key's arguments, apart from the scratch buffer at `B`, of a core on
`g` blocks, too. -/
def Ready (g : Nat) (s : State) (B : Addr) (ws : List Region) (k : Spec.Seed.Schedule) : Prop :=
  KeyArgs s ws k ∧ (keyR s).Disjoint ⟨B, 8 * (bufSlot + 2 * g + 6)⟩

theorem keyArgs_congr {s s' : State} {rs : List Region} {k : Spec.Seed.Schedule} (h : KeyArgs s rs k)
    (e : s'.gpr .r3 = s.gpr .r3) (hrd : s'.rd = s.rd) (hf : Frame rs s.mem s'.mem) :
    KeyArgs s' rs k := by
  obtain ⟨hk, hin, hd⟩ := h
  refine ⟨?_, by rw [hrd, keyR, e]; exact hin, by rw [keyR, e]; exact hd⟩
  rw [e, Proof.Seed.scheduleAt_frame hf hd, hk]

theorem ready_frame {g : Nat} {s s' : State} {B : Addr} {ws : List Region} {k : Spec.Seed.Schedule}
    {rs : List Region} (h : Ready g s B ws k) (e : s'.gpr .r3 = s.gpr .r3) (hrd : s'.rd = s.rd)
    (hf : Frame rs s.mem s'.mem) (hs : ∀ r ∈ rs, ∃ r' ∈ ws, Region.Sub r r') :
    Ready g s' B ws k := by
  obtain ⟨⟨hk, hin, hd⟩, hB⟩ := h
  have hd' : ∀ r ∈ rs, (keyR s).Disjoint r := fun r hr => by
    obtain ⟨r', hr', hsub⟩ := hs r hr
    exact (hd r' hr').sub_right hsub
  refine ⟨⟨?_, by rw [hrd, keyR, e]; exact hin, by rw [keyR, e]; exact hd⟩, by rw [keyR, e]; exact hB⟩
  rw [e, Proof.Seed.scheduleAt_frame hf hd', hk]

/-- The key stays ready through what the core writes, its slots. -/
theorem ready_core {g : Nat} {s s' : State} {B : Addr} {ws : List Region} {k : Spec.Seed.Schedule}
    (h : Ready g s B ws k) (e : s'.gpr .r3 = s.gpr .r3) (hrd : s'.rd = s.rd)
    (hf : Frame [⟨B, 8 * (bufSlot + 2 * g)⟩] s.mem s'.mem) : Ready g s' B ws k := by
  obtain ⟨⟨hk, hin, hd⟩, hB⟩ := h
  refine ⟨⟨?_, by rw [hrd, keyR, e]; exact hin, by rw [keyR, e]; exact hd⟩, by rw [keyR, e]; exact hB⟩
  rw [e, Proof.Seed.scheduleAt_frame hf fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact hB.sub_right (Region.sub_prefix (by omega_arith)), hk]

theorem layout (d : Direction) {g : Nat} (hg : 0 < g ∧ g ≤ 16) : Layout (core d g) :=
  ⟨hg.1, .inr rfl, by simp only [core]; omega_using [], by simp only [core]; omega_using [],
    by simp only [core, bufSlot]; omega_using [hg]⟩

theorem prepare_wp (d : Direction) {g : Nat} {s : State} {B : Addr} {rs : List Region} {k : Spec.Seed.Schedule}
    (hB : s.gpr .r5 = B) (_hS : ScrIn s B (core d g).total)
    (hm : (⟨B, 8 * (core d g).total⟩ : Region) ∈ rs) (hk : KeyArgs s rs k) :
    WP isa (core d g).prepare s fun s' => Ready g s' B rs k ∧ s'.gpr .r5 = B ∧
      (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧ Frame [coreRegion (core d g) B] s.mem s'.mem ∧
      s'.rd = s.rd ∧ s'.wr = s.wr :=
  wp_nil ⟨⟨hk, hk.2.2 _ hm⟩, hB, fun _ _ => rfl, Frame.refl _ _, rfl, rfl⟩

/-! ## The block -/

/-- The buffer's address. -/
abbrev bufA (B : Addr) : Addr := B + BitVec.ofNat 64 (8 * bufSlot)

/-- The block function in the direction `d`, on the modes' blocks. -/
theorem dirCipher_bytes (d : Direction) (k : Spec.Seed.Schedule) (m : Mem) (p : Addr) :
    Proof.Seed.dirCipher d k (bytesAt m p 16) = (cipher d k (Spec.Seed.blockAt m p)).toList := by
  have e : (Vector.ofFn fun i : Fin 16 => (Spec.Seed.blockAt m p).toList.getD i.val 0) =
      Spec.Seed.blockAt m p := by
    apply Vector.ext; intro i hi; simp
  cases d <;> simp only [Proof.Seed.dirCipher, Spec.Seed.cipher, Spec.Seed.invCipher, cipher,
    Proof.Seed.bytesAt_eq, e]

/-- What the core's call of the blocks function gives: ECB's code, with what
its proof gives beyond the blocks functions' contract (`EcbPost`). -/
def blocksCall (d : Direction) : Contract isa where
  pre := (contract d 256).pre
  post := EcbPost d
  pub := (contract d 256).pub

theorem blocks_correct (d : Direction) (s : State) (hs : (blocksCall d).pre s) :
    ∃ t s', Exec isa blocks s t s' ∧ abiPreserved s s' ∧ (blocksCall d).post s s' := by
  obtain ⟨t, s', he, ha, -, hp⟩ := ecb_correct' d (n := 256) (by decide) s hs
  exact ⟨t, s', he, ha, hp⟩

/-- The state of the call: `keyStart d` in `r7`. -/
abbrev withStart (d : Direction) (s : State) : State := s.write .r7 (BitVec.ofNat 64 (keyStart d))

theorem preserved_ne_r7 : ∀ r ∈ preserved, r ≠ .r7 := by decide

/-- A call of the blocks function in the direction `d`. -/
theorem blockCall_wp (d : Direction) {s : State} {rd wr : List Region}
    (hpre : (blocksCall d).pre ((withStart d s).callEntry.withRegions rd wr))
    (hc : Covers (rd ++ wr) (s.rd ++ s.wr)) (hw : Covers wr s.wr) {Q : State → Prop}
    (hQ : ∀ s', s'.rd = s.rd → s'.wr = s.wr → s'.sp = s.sp → Frame wr s.mem s'.mem →
      (∀ r ∈ preserved, s'.gpr r = s.gpr r) →
      (blocksCall d).post ((withStart d s).callEntry.withRegions rd wr) (s'.withRegions rd wr) → Q s') :
    WP isa (blockCall d) s Q := by
  refine WP.seq (WP.of_runBlock ⟨withStart d s, by
    rw [runBlock_cons, exec_li (by cases d <;> decide), runStep_some, runBlock_nil], ?_⟩)
  exact WP.call (blocks_correct d) hpre hc hw
    (fun s' a b c e f _ g => hQ s' a b c e
      (fun r hr => (f r hr).trans (gpr_write_of_ne _ _ (preserved_ne_r7 r hr))) g)
    (by lit_decide)

theorem not_head : ∀ r ∈ kept, r ≠ .r3 → r ≠ .r4 ∧ r ≠ .r5 ∧ r ≠ .r6 ∧ r ∈ preserved := by decide

/-- What the core does to its blocks, and keeps. -/
theorem crypt_ok (d : Direction) {g : Nat} (hg : 0 < g ∧ g ≤ 16) {s : State} {B : Addr} (hB : s.gpr .r5 = B)
    (hS : ScrIn s B (bufSlot + 2 * g + 6)) (hk : (keyR s).Disjoint ⟨B, 8 * (bufSlot + 2 * g + 6)⟩)
    (hkin : keyR s ∈ s.rd) :
    WP isa (core d g).crypt s fun s' => s'.gpr .r5 = B ∧ (∀ r ∈ kept, s'.gpr r = s.gpr r) ∧
      Frame [⟨B, 8 * (bufSlot + 2 * g)⟩] s.mem s'.mem ∧
      (∀ j < g, bytesAt s'.mem (bufA B + BitVec.ofNat 64 (16 * j)) 16 =
        Proof.Seed.dirCipher d (Spec.Seed.scheduleAt s.mem (s.gpr .r3))
          (bytesAt s.mem (bufA B + BitVec.ofNat 64 (16 * j)) 16)) ∧
      s'.rd = s.rd ∧ s'.wr = s.wr := by
  have hbs : bufSlot = 32 := rfl
  have hfit : B.toNat + 8 * (bufSlot + 2 * g + 6) ≤ 2 ^ 64 := hS.fit
  have hW : (⟨B, 8 * (bufSlot + 2 * g + 6)⟩ : Region) ∈ s.wr := hS.wr
  have hB' : s.gpr Impl.Modes.PPC64LE.sb = B := hB
  show WP isa (.seq (.block (cryptHead g)) (.seq (blockCall d) (.block (cryptTail d)))) s _
  -- The arguments.
  refine WP.seq (wp_addi (by decide) (by decide) fun s₁ u₁ => wp_mr fun s₂ u₂ =>
    wp_li (by omega_using [hg]) fun s₃ u₃ => wp_nil ?_)
  have g₃ : ∀ r, r ≠ .r4 → r ≠ .r5 → r ≠ .r6 → s₃.gpr r = s.gpr r := fun r a b c => by
    rw [u₃.other r b, u₂.other r c, u₁.other r a]
  have r3₃ : s₃.gpr .r3 = s.gpr .r3 := g₃ _ (by decide) (by decide) (by decide)
  have r4₃ : s₃.gpr .r4 = bufA B := by
    rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, hB']
  have r6₃ : s₃.gpr .r6 = B := by
    rw [u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), hB']
  have r5₃ : s₃.gpr .r5 = BitVec.ofNat 64 g := u₃.gpr
  have m₃ : s₃.mem = s.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  have rd₃ : s₃.rd = s.rd := by rw [u₃.rd, u₂.rd, u₁.rd]
  have wr₃ : s₃.wr = s.wr := by rw [u₃.wr, u₂.wr, u₁.wr]
  -- The call, on the buffer's blocks, with the working space in the first 32 slots.
  let wr : List Region := [⟨bufA B, 16 * g⟩, ⟨B, 256⟩]
  let E := (withStart d s₃).callEntry.withRegions [keyR s] wr
  have c3 : E.gpr .r3 = s.gpr .r3 := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), gpr_write_of_ne _ _ (by decide), r3₃]
  have c4 : E.gpr .r4 = bufA B := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), gpr_write_of_ne _ _ (by decide), r4₃]
  have c5 : (E.gpr .r5).toNat = g := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), gpr_write_of_ne _ _ (by decide), r5₃,
      BitVec.toNat_ofNat]; omega_using [hg]
  have c6 : E.gpr .r6 = B := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), gpr_write_of_ne _ _ (by decide), r6₃]
  have c7 : E.gpr .r7 = BitVec.ofNat 64 (keyStart d) := by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by decide), gpr_write_self]
  have cm : E.mem = s.mem := by rw [State.withRegions_mem, State.callEntry_mem, mem_write, m₃]
  have hP : (bufA B).toNat = B.toNat + 8 * bufSlot := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [hfit]
  have hcov : Covers wr s.wr := Covers.of_sub fun r hr => by
    simp only [wr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, hW, 8 * bufSlot, rfl, by simp only; omega_using []⟩
    · exact ⟨_, hW, 0, (BitVec.add_zero _).symm, by simp only; omega_using [hbs]⟩
  refine WP.seq (blockCall_wp d (rd := [keyR s]) (wr := wr) ?_
    (Covers.append_left (Covers.left (Covers.of_mem fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; rw [rd₃]; exact hkin))
      (Covers.right (by rw [wr₃]; exact hcov))) (by rw [wr₃]; exact hcov)
    (fun s' rd' wr' _ hf hp hpost => ?_))
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, c7⟩
    · simp only [State.withRegions_rd]; rw [c3]
    · simp only [State.withRegions_wr]; rw [c4, c5, c6]
    · rw [c3, c4, c5]
      exact hk.sub_right (Offset.sub_base _ (by omega_using []))
    · rw [c3, c6]
      exact hk.sub_right (Region.sub_prefix (by omega_using [hbs]))
    · rw [c4, c5, c6]
      exact Offset.disjoint_base B (by omega_using [hbs]) (by omega_using [hg, hbs])
    · rw [c4, c5, hP]; omega_using [hfit]
  -- `sb` and `r3` back.
  have hm' : (s'.withRegions [keyR s] wr).mem = s'.mem := rfl
  have r8' : s'.gpr .r8 = B := by
    have := hpost.r8
    rwa [State.withRegions_gpr, c6] at this
  have r3' : s'.gpr .r3 = s.gpr .r3 + BitVec.ofNat 64 (keyStart d) := by
    have := hpost.r3
    rwa [State.withRegions_gpr, c3] at this
  refine wp_mr fun s₄ u₄ => wp_subi (by decide) (Nat.le_of_lt (keyStart_lt d)) fun s₅ u₅ => wp_nil ?_
  have rd₅ : s₅.rd = s.rd := by rw [u₅.rd, u₄.rd, rd', rd₃]
  have wr₅ : s₅.wr = s.wr := by rw [u₅.wr, u₄.wr, wr', wr₃]
  have m₅ : s₅.mem = s'.mem := by rw [u₅.mem, u₄.mem]
  refine ⟨?_, fun r hr => ?_, ?_, ?_, rd₅, wr₅⟩
  · rw [u₅.other _ (by decide)]; exact u₄.gpr.trans r8'
  · by_cases e3 : r = .r3
    · subst e3
      rw [u₅.gpr, u₄.other _ (show Reg.r3 ≠ Impl.Modes.PPC64LE.sb by decide), r3', BitVec.add_sub_cancel]
    obtain ⟨h4, h5, h6, hp'⟩ := not_head r hr e3
    rw [u₅.other r e3, u₄.other r (show r ≠ Impl.Modes.PPC64LE.sb from h5), hp r hp', g₃ r h4 h5 h6]
  · rw [m₅, ← m₃]
    refine hf.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩
    simp only [wr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact Offset.sub_base _ (by omega_using [])
    · exact Region.sub_prefix (by omega_using [hbs])
  · intro j hj
    have e := hpost.done j (by rw [c5]; exact hj)
    rw [hm', cm, c3, c4] at e
    rw [m₅, dirCipher_bytes, Proof.Seed.bytesAt_eq, e]

/-- SEED's core on `g` blocks meets what the modes need. -/
def coreSpec (d : Direction) (g : Nat) (hg : 0 < g ∧ g ≤ 16) : CoreSpec (core d g) where
  Key := Spec.Seed.Schedule
  cipher := Proof.Seed.dirCipher d
  KeyArgs := KeyArgs
  Ready := Ready g
  cipher_len _ _ := by cases d <;> simp [Proof.Seed.dirCipher, Spec.Seed.cipher, Spec.Seed.invCipher, core]
  layout := layout d hg
  keyArgs_congr h e r _ _ f := keyArgs_congr h e.r3 r f
  ready_frame h e r _ _ f hs _ := ready_frame h e.r3 r f hs
  prepare_wp := prepare_wp d
  crypt_wp {s B ws k} hB hS hR := by
    refine WP.mono (crypt_ok d hg hB hS hR.2 hR.1.2.1) fun s' ⟨h5, hk, hf, hb, hrd, hwr⟩ => ?_
    refine ⟨h5, hk, ready_core hR (hk .r3 (by decide)) hrd hf, hf, fun j hj => ?_, hrd, hwr⟩
    have e : blkAddr (core d g) B j = bufA B + BitVec.ofNat 64 (16 * j) := rfl
    rw [show 4 * (core d g).bw = 16 from rfl, e, hb j hj, hR.1.1]

/-- The core on one block, of the serial modes. -/
abbrev dirCoreSpec (d : Direction) : CoreSpec (dirCore d) := coreSpec d 1 (by decide)

/-- The core on sixteen blocks, of CBC and CFB decryption. -/
abbrev wideCoreSpec (d : Direction) : CoreSpec (wideCore d) := coreSpec d 16 (by decide)

end VG.Proof.Seed.PPC64LE.Mode

end

end

/-!
# The single-block SEED core on PPC64LE

`body_ok`: `Serial.body`, sixteen rounds (`crypt_wp`) on a group whose four
blocks are copies of the buffer's, enciphers the block.
-/

@[expose] public section

namespace VG.Proof.Seed.PPC64LE.Serial

open VG VG.PPC64LE VG.PPC64LE.RegUpd
open VG.Impl.Seed.PPC64LE.Serial
open VG.Impl.Seed.PPC64LE (bufSlot keyStart outWord)
open VG.Impl.VBlocks.PPC64LE VG.Proof.VBlocks.PPC64LE
open VG.Impl.Modes.PPC64LE (sb)
open VG.Proof.Modes.PPC64LE (blkAddr CoreSpec ScrIn kept)
open VG.Spec.Seed (Direction)
open VG.Spec.Aes (bytesAt)
open VG.Proof.Seed.PPC64LE.Mode (KeyArgs Ready keyR)

theorem bufSlot_eq : bufSlot = 32 := rfl

theorem kept_ne : ∀ r ∈ kept, r ∉ cryptGs ∨ r = .r3 := by decide

theorem kept_ne' : ∀ r ∈ kept, r ≠ .r9 ∧ r ∉ linkRegs := by decide

/-- The core's code in the direction `dir`, on the first block of the buffer
at `B`, from the key pointer at the first round's key of the schedule `k` at
`K` and the step in `r9`: it leaves the key pointer there. -/
theorem body_ok (dir : Direction) {g : Nat} {s : State} {B K : Addr} {k : Spec.Seed.Schedule}
    (hB : s.gpr sb = B) (hs : ScrIn s B (bufSlot + 2 * g + 6)) (hsched : Spec.Seed.scheduleAt s.mem K = k)
    (hin : (⟨K, 128⟩ : Region) ∈ s.rd) (h3 : s.gpr .r3 = K + BitVec.ofNat 64 (keyStart dir))
    (h9 : s.gpr .r9 = stepW dir) :
    WP isa body s fun t => t.lr = s.lr ∧ (t.gpr sb = B ∧ (∀ r ∈ kept, r ≠ .r3 → t.gpr r = s.gpr r) ∧
      t.gpr .r3 = K + BitVec.ofNat 64 (keyStart dir) ∧ Frame [⟨B, 8 * (bufSlot + 2)⟩] s.mem t.mem ∧
      bytesAt t.mem (B + BitVec.ofNat 64 (8 * bufSlot)) 16 =
        Proof.Seed.dirCipher dir k (bytesAt s.mem (B + BitVec.ofNat 64 (8 * bufSlot)) 16) ∧
      t.rd = s.rd ∧ t.wr = s.wr) := by
  have hwr : (⟨B, 8 * (bufSlot + 2 * g + 6)⟩ : Region) ∈ s.wr := hs.wr
  let A := B + BitVec.ofNat 64 (8 * bufSlot)
  have hA : Region.Contains ⟨B, 8 * (bufSlot + 2 * g + 6)⟩ A 16 := VG.Offset.contains_base B
    (by rw [bufSlot_eq]; omega_using []) (by rw [bufSlot_eq]; omega_using [])
  refine crypt_wp (d := dir) (n := 1) (by decide) (by decide) (by
      rw [h3]; intro j hj; rw [kp_start _ _ hj]
      have := keyOff_le dir hj
      exact ⟨_, List.mem_append_left _ hin, VG.Offset.contains_base _ (by omega_using [this]) (by omega_using [this])⟩) h9
    (q := fun _ _ => Proof.Seed.decodeQ (Spec.Seed.blockAt s.mem A)) (fun a sa ma ca => ?_) (fun c sc mc cc c3 qc => ?_)
  · have ab : a.gpr sb = B := (sa.gpr _ (by decide)).trans hB
    obtain ⟨b, eb, sb', mb, lb⟩ := loadGroup_run (base := sb) (by decide) (fun _ => 8 * bufSlot) (j := 0) (by decide) a ca
      (fun _ _ => by decide) (fun _ _ => by rw [ab, sa.rd, sa.wr]; exact ⟨_, List.mem_append_right _ hwr, hA⟩)
    refine ⟨b, eb, sb', mb, fun j hj e he => ?_⟩
    obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    refine words_quad fun w hw => ?_
    rw [lb e he w hw, ab, ma]
  · let u := c.write .r10 (c.gpr .r9 <<< 4)
    let v := u.write .r3 (u.gpr .r3 - u.gpr .r10)
    have vx : ∀ y, v.readX y = c.readX y := fun y => (readX_write u _ _ y).trans (readX_write c _ _ y)
    have cv : Ctls v.readX := cc.congr fun y _ => vx y
    obtain ⟨w, ew, sw, mw, tw⟩ := (turnGroup_run cv (j := 0) (by decide) (w := outWord) (by decide)).same
    have cw : Ctls w.readX := cv.congr fun y hy => sw.vec y (ctl_bch y hy)
    have wg : ∀ r, r ∉ cryptGs → w.gpr r = s.gpr r := fun r hb => by
      rw [sw.gpr _ List.not_mem_nil, gpr_write_of_ne u _ fun e => hb (by rw [e]; decide),
        gpr_write_of_ne c _ fun e => hb (by rw [e]; decide), sc.gpr r hb]
    have wb : w.gpr sb = B := (wg _ (by decide)).trans hB
    have w3 : w.gpr .r3 = s.gpr .r3 := by
      rw [sw.gpr _ List.not_mem_nil, gpr_write_self, gpr_write_of_ne c _ (by decide), gpr_write_self, c3,
        sc.gpr _ (by decide), h9, stepW_shl, kp_back]
    obtain ⟨y, ey, sy, fy, by'⟩ := storeBlock_run (base := sb) (by decide) (off := 8 * bufSlot) (k := 0) (by decide) cw tw
      (by decide) (by rw [wb, sw.wr]; show InRegions c.wr _ _; rw [sc.wr]; exact ⟨_, hwr, hA⟩)
    have wm : w.mem = s.mem := mw.trans mc
    rw [wb, wm] at fy
    rw [wb] at by'
    refine ⟨y, run_append (run_append (by
        rw [runBlock_cons, exec_lsl (by decide), runStep_some, runBlock_cons, exec_sub, runStep_some, runBlock_nil]) ew) ey,
      sy.lr.trans (sw.lr.trans sc.lr), (sy.gpr _ (by decide)).trans wb, fun r hr h3' => ?_, ?_, fy.sub fun r hr => ?_, ?_,
      sy.rd.trans (sw.rd.trans sc.rd), sy.wr.trans (sw.wr.trans sc.wr)⟩
    · have n := (kept_ne r hr).resolve_right h3'
      rw [sy.gpr r fun h => n ((by decide : ∀ r ∈ [Reg.r11], r ∈ cryptGs) r h), wg r n]
    · rw [sy.gpr _ (by decide), w3, h3]
    · rw [List.mem_singleton.mp hr]
      exact ⟨_, List.mem_cons_self, VG.Offset.sub_base B (by decide)⟩
    · have q : Spec.Seed.blockAt y.mem A = Proof.Seed.encodeSwapped (quadOf c.readX 0 0) :=
        stored_block (f := c.readX) (j := 0) (e := 0) fun i hi => by
          rw [by' i hi, lane, vx]; rfl
      rw [Mode.dirCipher_bytes, Proof.Seed.bytesAt_eq, q, qc 0 (by decide) 0 (by decide), ← crypt_eq, h3, crypt_keysAt, hsched]

/-- Before the call: the key pointer at the first round's key, the step in `r9`. -/
theorem head_run (dir : Direction) (s : State) : ∃ s1, runBlock isa (stepHead dir) s = some s1 ∧
    s1.gpr .r3 = s.gpr .r3 + BitVec.ofNat 64 (keyStart dir) ∧ s1.gpr .r9 = stepW dir ∧
    (∀ r, r ≠ .r3 → r ≠ .r9 → s1.gpr r = s.gpr r) ∧ s1.mem = s.mem ∧ s1.rd = s.rd ∧ s1.wr = s.wr := by
  cases dir
  · refine ⟨s.write .r9 (BitVec.ofNat 64 8), ?_, ?_, gpr_write_self _ _ _, fun r _ h => gpr_write_of_ne _ _ h,
      rfl, rfl, rfl⟩
    · rw [stepHead, runBlock_cons, exec_li (by decide), runStep_some, runBlock_nil]
    · exact (gpr_write_of_ne _ _ (by decide)).trans (BitVec.add_zero _).symm
  · let a := s.write .r3 (s.gpr .r3 + BitVec.ofNat 64 120)
    let b := a.write .r9 (BitVec.ofNat 64 0)
    let c := b.write .r9 (b.gpr .r9 - BitVec.ofNat 64 8)
    refine ⟨c, ?_, ?_, ?_, fun r h3 h11 => ?_, rfl, rfl, rfl⟩
    · rw [stepHead, runBlock_cons, exec_addi (by decide) (by decide), runStep_some, runBlock_cons,
        exec_li (by decide), runStep_some, runBlock_cons, exec_subi (by decide) (by decide), runStep_some, runBlock_nil]
    · exact (gpr_write_of_ne _ _ (by decide)).trans ((gpr_write_of_ne _ _ (by decide)).trans (gpr_write_self _ _ _))
    · show c.gpr .r9 = BitVec.ofNat 64 0 - BitVec.ofNat 64 8
      rw [gpr_write_self, gpr_write_self]
    · rw [gpr_write_of_ne _ _ h11, gpr_write_of_ne _ _ h11, gpr_write_of_ne _ _ h3]

/-- After the call: the schedule back to `r3` from the first round's key. -/
theorem tail_wp (dir : Direction) {t : State} {K : Addr} (h3 : t.gpr .r3 = K + BitVec.ofNat 64 (keyStart dir))
    {Q : State → Prop} (hQ : ∀ u, u.gpr .r3 = K → (∀ r, r ≠ .r3 → u.gpr r = t.gpr r) → u.mem = t.mem →
      u.rd = t.rd → u.wr = t.wr → Q u) :
    WP isa (.block (stepTail dir)) t Q := by
  cases dir
  · exact wp_nil (hQ t (by rw [h3]; exact BitVec.add_zero _) (fun _ _ => rfl) rfl rfl rfl)
  · exact wp_subi (by decide) (by decide) fun u hu =>
      wp_nil (hQ u (by rw [hu.gpr, h3]; exact BitVec.add_sub_cancel _ _) hu.other hu.mem hu.rd hu.wr)

/-- The core in the direction `dir` on the first block of the buffer of the
blocks function's core on `g ≥ 1` blocks, whose key it keeps ready: the key
pointer and the step, a call of its code, and the schedule back. -/
theorem crypt_ok (dir : Direction) {g : Nat} (hg : 1 ≤ g) {s : State} {B : Addr} {ws : List Region}
    {k : Spec.Seed.Schedule} (hB : s.gpr sb = B) (hs : ScrIn s B (bufSlot + 2 * g + 6)) (hk : Ready g s B ws k) :
    WP isa (core dir).crypt s fun t => t.gpr sb = B ∧ (∀ r ∈ kept, t.gpr r = s.gpr r) ∧ Ready g t B ws k ∧
      Frame [⟨B, 8 * (bufSlot + 2)⟩] s.mem t.mem ∧
      bytesAt t.mem (B + BitVec.ofNat 64 (8 * bufSlot)) 16 =
        Proof.Seed.dirCipher dir k (bytesAt s.mem (B + BitVec.ofNat 64 (8 * bufSlot)) 16) ∧
      t.rd = s.rd ∧ t.wr = s.wr := by
  obtain ⟨⟨hsched, hin, _⟩, _⟩ := id hk
  obtain ⟨s1, e1, s13, s111, s1g, s1m, s1rd, s1wr⟩ := head_run dir s
  obtain g' : ∀ r, r ∉ linkRegs → s1.callEntry.gpr r = s1.gpr r := fun r h => State.callEntry_gpr s1 h
  obtain hw := body_ok dir (g := g) (s := s1.callEntry) (B := B) (K := s.gpr .r3) (k := k)
    (by rw [g' _ (by decide), s1g _ (by decide) (by decide)]; exact hB)
    ⟨by show _ ∈ s1.wr; rw [s1wr]; exact hs.wr, hs.fit⟩
    (by rw [State.callEntry_mem, s1m]; exact hsched) (by show _ ∈ s1.rd; rw [s1rd]; exact hin)
    (by rw [g' _ (by decide)]; exact s13) (by rw [g' _ (by decide)]; exact s111)
  show WP isa (cryptCall dir) s _
  refine WP.seq (WP.of_runBlock ⟨s1, e1, WP.seq (WP.callOf (WP.mono hw
    fun t ⟨tl, tb, tk, t3, tf, to, trd, twr⟩ => ⟨tl, tail_wp dir t3 fun u u3 ug um urd uwr => ?_⟩))⟩)
  obtain m1 : s1.callEntry.mem = s.mem := by rw [State.callEntry_mem, s1m]
  obtain frame : Frame [⟨B, 8 * (bufSlot + 2)⟩] s.mem u.mem := by rw [um, ← m1]; exact tf
  obtain rd' : u.rd = s.rd := by rw [urd, trd]; show s1.rd = s.rd; exact s1rd
  obtain wr' : u.wr = s.wr := by rw [uwr, twr]; show s1.wr = s.wr; exact s1wr
  obtain keptU : ∀ r ∈ kept, u.gpr r = s.gpr r := fun r hr => by
    by_cases e3 : r = .r3
    · subst e3; exact u3
    · obtain ⟨h11, hl⟩ := kept_ne' r hr
      rw [ug r e3, tk r hr e3, g' r hl, s1g r e3 h11]
  refine ⟨by rw [ug _ (by decide)]; exact tb, keptU,
    VG.Proof.Seed.PPC64LE.Mode.ready_core hk (keptU .r3 (by decide)) rd'
      (frame.sub fun r hr => ⟨_, List.mem_cons_self, by
        simp only [List.mem_singleton] at hr; subst r; exact Region.sub_prefix (by omega_using [hg])⟩),
    frame, ?_, rd', wr'⟩
  rw [um, to, m1]

theorem blkAddr_zero (c : Impl.Modes.PPC64LE.Core) (hb : c.buf = bufSlot) (B : Addr) :
    blkAddr c B 0 = B + BitVec.ofNat 64 (8 * bufSlot) := by
  show B + BitVec.ofNat 64 (8 * c.buf) + BitVec.ofNat 64 (4 * c.bw * 0) = _
  rw [hb, VG.Offset.add_add, Nat.mul_zero, Nat.add_zero]

/-- The single-block core meets what the modes need. -/
def coreSpec (dir : Direction) : CoreSpec (core dir) where
  Key := Spec.Seed.Schedule
  cipher := Proof.Seed.dirCipher dir
  KeyArgs := KeyArgs
  Ready := Ready 1
  cipher_len _ _ := by cases dir <;> simp [Proof.Seed.dirCipher, Spec.Seed.cipher, Spec.Seed.invCipher, core]
  layout := ⟨Nat.one_pos, .inr rfl, by simp only [core]; omega_using [], by simp only [core]; omega_using [],
    by simp only [core, bufSlot]; omega_using []⟩
  keyArgs_congr h e r _ _ f := VG.Proof.Seed.PPC64LE.Mode.keyArgs_congr h e.r3 r f
  ready_frame h e r _ _ f hs _ := VG.Proof.Seed.PPC64LE.Mode.ready_frame h e.r3 r f hs
  prepare_wp {s B rs k} hB _ hm hk :=
    WP.of_runBlock ⟨s, rfl, ⟨hk, hk.2.2 _ hm⟩, hB, fun _ _ => rfl, Frame.refl _ _, rfl, rfl⟩
  crypt_wp {s B ws k} hB hs hR := WP.mono (crypt_ok dir (g := 1) (Nat.le_refl 1) hB hs hR)
    fun _ ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, fun j hj => by
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      rw [blkAddr_zero _ rfl]; exact h5, h6, h7⟩

/-- The core enciphers the first block of the buffer of the blocks function's
core on sixteen blocks, for the blocks CBC and CFB decryption leave after
their groups (`Core.seq2With`). -/
theorem oneOk (dir : Direction) :
    Proof.Modes.PPC64LE.OneOk (VG.Proof.Seed.PPC64LE.Mode.wideCoreSpec dir) (core dir).crypt :=
  fun hB hS hR => WP.mono (crypt_ok dir (g := 16) (by decide) hB hS hR)
    fun _ ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3,
      h4.sub fun r hr => ⟨_, List.mem_cons_self, by
        simp only [List.mem_singleton] at hr; subst r; exact Region.sub_prefix (by show _ ≤ 8 * (bufSlot + 2 * 16); omega_using [])⟩,
      by rw [blkAddr_zero _ rfl]; exact h5, h6, h7⟩

end VG.Proof.Seed.PPC64LE.Serial

end

end

/-!
# SEED's modes on PPC64LE meet their contracts

`cbcEncryptChained_verified`, `ofb_verified`, … : the modes of
`Proof/Modes/PPC64LE/` over SEED's cores (`Mode.wideCoreSpec` for CBC and CFB
decryption's groups of sixteen, the single-block `Serial.coreSpec` for the
serial modes and, by `Serial.oneOk`, for the blocks left after the groups),
with the
working space as the fifth argument (`modeContract`), meet the contracts
with a scratch buffer of 40 words (70 for CBC and CFB decryption) (`Proof.Seed.cbcEncChainedScratchContract`,
`fbScratchContract`).
-/

@[expose] public section

namespace VG.Proof.Seed.PPC64LE.Modes

open VG VG.PPC64LE VG.Impl.Seed.PPC64LE VG.Impl.Modes
open VG.Proof.Modes.PPC64LE (SeqPre ivR scrRegion S)
open VG.Proof.Seed.PPC64LE (modePub modeContract)
open VG.Proof.Seed.PPC64LE.Mode (coreSpec dirCoreSpec wideCoreSpec KeyArgs)

/-- SEED under the schedule at `r3`, and its inverse. -/
abbrev ciph (s : State) : Spec.Cbc.Cipher := Spec.Seed.cipher (Spec.Seed.scheduleAt s.mem (s.gpr .r3))
abbrev invCiph (s : State) : Spec.Cbc.Cipher :=
  Spec.Seed.invCipher (Spec.Seed.scheduleAt s.mem (s.gpr .r3))
/-- The chaining value. -/
abbrev ivAt (m : Mem) (s : State) : List Byte := Spec.Aes.bytesAt m (s.gpr .r4) 16
/-- The data, in blocks. -/
abbrev dataAt (m : Mem) (s : State) : List (List Byte) := Spec.Cbc.blocksAt m (s.gpr .r5) (s.gpr .r6).toNat

/-- The functions' postconditions. -/
def cbcEncPost (s s' : State) : Prop :=
  dataAt s'.mem s = Spec.Cbc.encrypt (ciph s) (ivAt s.mem s) (dataAt s.mem s) ∧
    ivAt s'.mem s = Spec.Cbc.next (ivAt s.mem s) (Spec.Cbc.encrypt (ciph s) (ivAt s.mem s) (dataAt s.mem s))
def cbcDecPost (s s' : State) : Prop :=
  dataAt s'.mem s = Spec.Cbc.decrypt (invCiph s) (ivAt s.mem s) (dataAt s.mem s) ∧
    ivAt s'.mem s = Spec.Cbc.next (ivAt s.mem s) (dataAt s.mem s)
def ofbPost (s s' : State) : Prop :=
  dataAt s'.mem s = Spec.Ofb.crypt (ciph s) (ivAt s.mem s) (dataAt s.mem s) ∧
    ivAt s'.mem s = Spec.Ofb.next (ciph s) (ivAt s.mem s) (s.gpr .r6).toNat
def cfbEncPost (s s' : State) : Prop :=
  dataAt s'.mem s = Spec.Cfb.encrypt (ciph s) (ivAt s.mem s) (dataAt s.mem s) ∧
    ivAt s'.mem s = Spec.Cbc.next (ivAt s.mem s) (Spec.Cfb.encrypt (ciph s) (ivAt s.mem s) (dataAt s.mem s))
def cfbDecPost (s s' : State) : Prop :=
  dataAt s'.mem s = Spec.Cfb.decrypt (ciph s) (ivAt s.mem s) (dataAt s.mem s) ∧
    ivAt s'.mem s = Spec.Cbc.next (ivAt s.mem s) (dataAt s.mem s)

/-- `modeContract`'s precondition, with a working space of `w` words, gives
the modes' over a core of `w` slots in all. -/
theorem seqPre_of {post : State → State → Prop} {M : Mode} (c : Impl.Modes.PPC64LE.Core) {w : Nat}
    (hT : c.total = w) (hb : c.bw = 4) (hL : Proof.Modes.PPC64LE.Layout c)
    (hstep : M.step = 16) {s : State} (h : (modeContract w post).pre s) :
    SeqPre c M s := by
  obtain ⟨hrd, hwr, -, -, -, dVD, dVS, dDS, fV, fD, fS⟩ := h
  have e16 : 4 * c.bw = 16 := by rw [hb]
  have eS : scrRegion c (S s) = ⟨s.gpr .r7, 8 * w⟩ := by rw [← hT]
  have eV : ivR s c = ⟨s.gpr .r4, 16⟩ := by rw [← e16]
  refine ⟨⟨by rw [hwr, hT]; simp, by rw [hT]; exact fS⟩, by rw [eV, hwr]; simp, fun _ => by rw [eV, hwr]; simp,
    by rw [e16]; exact fV, by rw [hwr, hstep]; simp, by rw [hstep]; exact fD, by rw [hstep, eS]; exact dDS,
    by rw [eV, eS]; exact dVS, fun _ => by rw [eV, hstep]; exact dVD, ⟨by omega_using [hstep], by rw [e16]; omega_using [hstep]⟩, hL⟩

theorem keyArgs_of {post : State → State → Prop} {M : Mode} (c : Impl.Modes.PPC64LE.Core) {w : Nat}
    (hT : c.total = w) (hstep : M.step = 16) {s : State} (h : (modeContract w post).pre s) :
    KeyArgs s (Proof.Modes.PPC64LE.wrs0 c M s) (Spec.Seed.scheduleAt s.mem (s.gpr .r3)) := by
  obtain ⟨hrd, -, -, dKD, dKS, -, -, -, -, -, -⟩ := h
  refine ⟨rfl, by rw [hrd]; exact List.mem_singleton_self _, fun r hr => ?_⟩
  simp only [Proof.Modes.PPC64LE.wrs0, Proof.Modes.PPC64LE.wrs, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with rfl | rfl
  · show (Region.mk (s.gpr .r3) 128).Disjoint ⟨s.gpr .r5, M.step * (s.gpr .r6).toNat⟩
    rw [hstep]; exact dKD
  · show (Region.mk (s.gpr .r3) 128).Disjoint ⟨s.gpr .r7, 8 * c.total⟩
    rw [hT]; exact dKS

/-! ## Correctness -/

theorem cipher_enc {g : Nat} {hg : 0 < g ∧ g ≤ 16} (k : Spec.Seed.Schedule) :
    (coreSpec .encrypt g hg).cipher k = Spec.Seed.cipher k := by
  simp only [coreSpec, Proof.Seed.dirCipher]
theorem cipher_ser (k : Spec.Seed.Schedule) : (Serial.coreSpec .encrypt).cipher k = Spec.Seed.cipher k := by
  simp only [Serial.coreSpec, Proof.Seed.dirCipher]
theorem cipher_dec {g : Nat} {hg : 0 < g ∧ g ≤ 16} (k : Spec.Seed.Schedule) :
    (coreSpec .decrypt g hg).cipher k = Spec.Seed.invCipher k := by
  simp only [coreSpec, Proof.Seed.dirCipher]

theorem cbcEncryptChained_correct (s : State) (hs : (modeContract 40 cbcEncPost).pre s) :
    ∃ t s', Exec isa cbcEncryptChained s t s' ∧ abiPreserved s s' ∧ (modeContract 40 cbcEncPost).post s s' :=
  WP.mono (Proof.Modes.PPC64LE.cbcEncChained_wp (Serial.coreSpec .encrypt)
    (seqPre_of (Serial.core .encrypt) rfl rfl (Serial.coreSpec .encrypt).layout (M := Mode.cbcEncChained 4) rfl hs)
    (keyArgs_of (Serial.core .encrypt) rfl (M := Mode.cbcEncChained 4) rfl hs))
    fun _ ⟨h1, h2, h3⟩ => by simp only [cipher_ser] at h2 h3; exact ⟨h1, h2, h3⟩

theorem cbcDecryptChained_correct (s : State) (hs : (modeContract 70 cbcDecPost).pre s) :
    ∃ t s', Exec isa cbcDecryptChained s t s' ∧ abiPreserved s s' ∧ (modeContract 70 cbcDecPost).post s s' :=
  WP.mono (Proof.Modes.PPC64LE.cbcDecWideWith_wp (wideCoreSpec .decrypt) (Serial.oneOk .decrypt) (lg := 4)
    (by decide) (by decide) (by decide)
    (seqPre_of (core .decrypt 16) rfl rfl (wideCoreSpec .decrypt).layout (M := Mode.cbcDecChained 4) rfl hs)
    (keyArgs_of (core .decrypt 16) rfl (M := Mode.cbcDecChained 4) rfl hs))
    fun _ ⟨h1, h2, h3, _⟩ => by simp only [cipher_dec] at h2 h3; exact ⟨h1, h2, h3⟩

theorem ofb_correct (s : State) (hs : (modeContract 40 ofbPost).pre s) :
    ∃ t s', Exec isa ofb s t s' ∧ abiPreserved s s' ∧ (modeContract 40 ofbPost).post s s' :=
  WP.mono (Proof.Modes.PPC64LE.ofb_wp (Serial.coreSpec .encrypt)
    (seqPre_of (Serial.core .encrypt) rfl rfl (Serial.coreSpec .encrypt).layout (M := Mode.ofb 4) rfl hs)
    (keyArgs_of (Serial.core .encrypt) rfl (M := Mode.ofb 4) rfl hs))
    fun _ ⟨h1, h2, h3⟩ => by simp only [cipher_ser] at h2 h3; exact ⟨h1, h2, h3⟩

theorem cfbEncrypt_correct (s : State) (hs : (modeContract 40 cfbEncPost).pre s) :
    ∃ t s', Exec isa cfbEncrypt s t s' ∧ abiPreserved s s' ∧ (modeContract 40 cfbEncPost).post s s' :=
  WP.mono (Proof.Modes.PPC64LE.cfbEnc_wp (Serial.coreSpec .encrypt)
    (seqPre_of (Serial.core .encrypt) rfl rfl (Serial.coreSpec .encrypt).layout (M := Mode.cfbEnc 4) rfl hs)
    (keyArgs_of (Serial.core .encrypt) rfl (M := Mode.cfbEnc 4) rfl hs))
    fun _ ⟨h1, h2, h3⟩ => by simp only [cipher_ser] at h2 h3; exact ⟨h1, h2, h3⟩

theorem cfbDecrypt_correct (s : State) (hs : (modeContract 70 cfbDecPost).pre s) :
    ∃ t s', Exec isa cfbDecrypt s t s' ∧ abiPreserved s s' ∧ (modeContract 70 cfbDecPost).post s s' :=
  WP.mono (Proof.Modes.PPC64LE.cfbDecWideWith_wp (wideCoreSpec .encrypt) (Serial.oneOk .encrypt) (lg := 4)
    (by decide) (by decide) (by decide)
    (seqPre_of (core .encrypt 16) rfl rfl (wideCoreSpec .encrypt).layout (M := Mode.cfbDecEarly 4) rfl hs)
    (keyArgs_of (core .encrypt 16) rfl (M := Mode.cfbDecEarly 4) rfl hs))
    fun _ ⟨h1, h2, h3, _⟩ => by simp only [cipher_enc] at h2 h3; exact ⟨h1, h2, h3⟩

/-! ## The contracts -/

/-- A state satisfying the modes' precondition: the schedule at `0x1000`,
the IV at `0x2000`, no data at `0x3000`, and the scratch buffer at `0x4000`. -/
def modeSat : State where
  gpr r := match r with
    | .r3 => 0x1000 | .r4 => 0x2000 | .r5 => 0x3000 | .r7 => 0x4000 | _ => 0
  lr := 0
  sp := 0x8000
  mem _ := 0
  rd := [⟨0x1000, 128⟩]
  wr := [⟨0x2000, 16⟩, ⟨0x3000, 0⟩, ⟨0x4000, 320⟩]

/-- `modeSat`, with the working space of sixteen blocks' core. -/
def modeSatW : State := { modeSat with wr := [⟨0x2000, 16⟩, ⟨0x3000, 0⟩, ⟨0x4000, 560⟩] }

theorem modePub_iff (s₁ s₂ : State) : modePub s₁ s₂ ↔
    s₁.sp = s₂.sp ∧ s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.gpr .r5 = s₂.gpr .r5 ∧
      s₁.gpr .r6 = s₂.gpr .r6 ∧ s₁.gpr .r7 = s₂.gpr .r7 := by
  simp [modePub]

theorem cbcEncryptChained_verified :
    Verified target cbcEncryptChained (Proof.Seed.cbcEncChainedScratchContract abi 40) := by
  refine Verified.of_correct cbcEncryptChained_correct cbcEncryptChained_constantTime ?_
  sig_implies [Proof.Seed.cbcEncChainedScratchContract, Proof.Seed.cbcChainedScratchSig,
    Spec.Seed.cbcChainedSig, Proof.Seed.cbcEncChainedPost, abi, argRegs, modeContract, cbcEncPost,
    modePub_iff] [modeSat] using modeSat

theorem cbcDecryptChained_verified :
    Verified target cbcDecryptChained (Proof.Seed.cbcDecChainedScratchContract abi 70) := by
  refine Verified.of_correct cbcDecryptChained_correct cbcDecryptChained_constantTime ?_
  sig_implies [Proof.Seed.cbcDecChainedScratchContract, Proof.Seed.cbcChainedScratchSig,
    Spec.Seed.cbcChainedSig, Proof.Seed.cbcDecChainedPost, abi, argRegs, modeContract, cbcDecPost,
    modePub_iff] [modeSatW, modeSat] using modeSatW

theorem ofb_verified :
    Verified target ofb (Proof.Seed.fbScratchContract abi 40 Proof.Seed.ofbPost) := by
  refine Verified.of_correct ofb_correct ofb_constantTime ?_
  sig_implies [Proof.Seed.fbScratchContract, Proof.Seed.fbScratchSig, Spec.Seed.ofbSig,
    Proof.Seed.ofbPost, abi, argRegs, modeContract, ofbPost, modePub_iff] [modeSat] using modeSat

theorem cfbEncrypt_verified :
    Verified target cfbEncrypt (Proof.Seed.fbScratchContract abi 40 Proof.Seed.cfbEncPost) := by
  refine Verified.of_correct cfbEncrypt_correct cfbEncrypt_constantTime ?_
  sig_implies [Proof.Seed.fbScratchContract, Proof.Seed.fbScratchSig, Spec.Seed.ofbSig,
    Proof.Seed.cfbEncPost, abi, argRegs, modeContract, cfbEncPost, modePub_iff] [modeSat] using modeSat

theorem cfbDecrypt_verified :
    Verified target cfbDecrypt (Proof.Seed.fbScratchContract abi 70 Proof.Seed.cfbDecPost) := by
  refine Verified.of_correct cfbDecrypt_correct cfbDecrypt_constantTime ?_
  sig_implies [Proof.Seed.fbScratchContract, Proof.Seed.fbScratchSig, Spec.Seed.ofbSig,
    Proof.Seed.cfbDecPost, abi, argRegs, modeContract, cfbDecPost, modePub_iff] [modeSatW, modeSat] using modeSatW

end VG.Proof.Seed.PPC64LE.Modes
