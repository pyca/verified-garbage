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
steps left and the data pointer) in `r29`–`r31`, which the blocks function
saves in its working space (the scratch buffer, the third writable region)
around each batch's rounds and restores from there; between the two it
stores only at known offsets of the working space, so the analysis knows
that those slots survive, and finds them as public after the call as before.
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
    ConstantTime isa (modeContract 144 post).pre modePub cbcEncryptChained :=
  VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4, .r5, .r6, .r7]) modes_agreeV
    (by taint_decide)

theorem cbcDecryptChained_constantTime {post : State → State → Prop} :
    ConstantTime isa (modeContract 174 post).pre modePub cbcDecryptChained :=
  VG.Taint.constantTime_of_exists (A := slotTaint) (modeTaint 174) modes_agree (by taint_decide_sum [decryptSumW])

theorem ofb_constantTime {post : State → State → Prop} : ConstantTime isa (modeContract 144 post).pre modePub ofb :=
  VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4, .r5, .r6, .r7]) modes_agreeV
    (by taint_decide)

theorem cfbEncrypt_constantTime {post : State → State → Prop} :
    ConstantTime isa (modeContract 144 post).pre modePub cfbEncrypt :=
  VG.Taint.constantTime (A := vectorTaint) (Taint.ofRegs [.r3, .r4, .r5, .r6, .r7]) modes_agreeV
    (by taint_decide)

theorem cfbDecrypt_constantTime {post : State → State → Prop} :
    ConstantTime isa (modeContract 174 post).pre modePub cfbDecrypt :=
  VG.Taint.constantTime_of_exists (A := slotTaint) (modeTaint 174) modes_agree (by taint_decide_sum [encryptSumW])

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
(`WP.call`, with ECB's code, `blocks_correct`), which restores the
callee-saved registers, and leaves the working space's address in `r8` and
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
private theorem dirCipher_bytes (d : Direction) (k : Spec.Seed.Schedule) (m : Mem) (p : Addr) :
    Proof.Seed.dirCipher d k (bytesAt m p 16) = (cipher d k (Spec.Seed.blockAt m p)).toList := by
  have e : (Vector.ofFn fun i : Fin 16 => (Spec.Seed.blockAt m p).toList.getD i.val 0) =
      Spec.Seed.blockAt m p := by
    apply Vector.ext; intro i hi; simp
  cases d <;> simp only [Proof.Seed.dirCipher, Spec.Seed.cipher, Spec.Seed.invCipher, cipher,
    Proof.Seed.bytesAt_eq, e]

/-- What the core's call of the blocks function gives: ECB's code, with what
its proof gives beyond the blocks functions' contract (`EcbPost`). -/
def blocksCall (d : Direction) : Contract isa where
  pre := (contract d 1088).pre
  post := EcbPost d
  pub := (contract d 1088).pub

theorem blocks_correct (d : Direction) (s : State) (hs : (blocksCall d).pre s) :
    ∃ t s', Exec isa blocks s t s' ∧ abiPreserved s s' ∧ (blocksCall d).post s s' := by
  obtain ⟨t, s', he, ha, -, hp⟩ := ecb_correct' d (n := 1088) (by decide) s hs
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
  have hbs : bufSlot = 136 := rfl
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
  -- The call, on the buffer's blocks, with the working space in the first 136 slots.
  let wr : List Region := [⟨bufA B, 16 * g⟩, ⟨B, 1088⟩]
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

* `gA_run`, `gB_run`, `gFn_run`: `G` (`Serial.gFn`): the S-boxes of the
  word's bytes through the AES S-box (`s0_affine`, `s1_affine`), then the
  masks and the XOR of each byte's images (`Proof.Seed.getLsbD_g`).
-/

@[expose] public section

namespace VG.Proof.Seed.PPC64LE.Serial

open VG VG.PPC64LE VG.PPC64LE.RegUpd VG.PPC64LE.Bytes
open VG.Impl.Seed.PPC64LE.Serial
open VG.Spec.Seed (Direction)

/-! ## Bytes -/

theorem gbyte_mask {k : Nat} (hk : k < 4) : gbyte 0x0f0f0f0f k = 0x0f := by
  rcases k with _ | _ | _ | _ | k
  all_goals first | decide | omega

/-- The high nibble of each byte of the low word, by the word's shift right
by 4, masked. -/
theorem gbyte_lsr4 (x : BitVec 64) {k : Nat} (hk : k < 4) :
    gbyte ((x.setWidth 32 >>> 4).setWidth 64 &&& 0x0f0f0f0f) k = gbyte x k >>> 4 := by
  rw [gbyte_and, gbyte_mask hk]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  rcases k with _ | _ | _ | _ | k <;> rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    first | omega | simp

theorem vbyte_and' (a b : BitVec 128) (i : Nat) : vbyte (a &&& b) i = vbyte a i &&& vbyte b i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [vbyte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, hj, decide_true, Bool.true_and]

/-- `vsldoi` of a register with itself rotates its bytes. -/
theorem vbyte_sldoi (v : BitVec 128) {sh i : Nat} (hsh : sh < 16) (hi : i < 16) :
    vbyte (((v ++ v) <<< (8 * sh)).extractLsb' 128 128) i = vbyte v ((i + sh) % 16) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [vbyte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, hj,
    decide_true, Bool.true_and]
  by_cases h : i + sh < 16
  · rw [Nat.mod_eq_of_lt h]
    simp only [show 128 + (8 * (15 - i) + j) < 128 + 128 by omega_using [hj], show ¬ 128 + (8 * (15 - i) + j) < 8 * sh by omega_using [hsh],
      show ¬ 128 + (8 * (15 - i) + j) - 8 * sh < 128 by omega_using [h], decide_true, decide_false, Bool.not_false,
      Bool.true_and, ite_false, show 8 * (15 - i) + j < 128 by omega_using [hj]]
    exact congrArg v.getLsbD (by omega_using [h])
  · rw [show (i + sh) % 16 = i + sh - 16 by omega_using [hsh, hi, h]]
    simp only [show 128 + (8 * (15 - i) + j) < 128 + 128 by omega_using [hj], show ¬ 128 + (8 * (15 - i) + j) < 8 * sh by omega_using [hsh],
      show 128 + (8 * (15 - i) + j) - 8 * sh < 128 by omega_using [hi, hj, h], decide_true, decide_false, Bool.not_false,
      Bool.true_and, ite_true, show 8 * (15 - i) + j < 128 by omega_using [hj]]
    exact congrArg v.getLsbD (by omega_using [hsh, hi, h])

theorem exec_vsldoi8 {s : State} {d n m : VReg} :
    exec (.vop (.sldoi d n m 8)) s = some (s.writeV d (((s.vpr n ++ s.vpr m) <<< (8 * 8)).extractLsb' 128 128)) :=
  rfl

theorem exec_vsldoi4 {s : State} {d n m : VReg} :
    exec (.vop (.sldoi d n m 4)) s = some (s.writeV d (((s.vpr n ++ s.vpr m) <<< (8 * 4)).extractLsb' 128 128)) :=
  rfl

theorem exec_vand {s : State} {d n m : VReg} :
    exec (.vop (.logic .and d n m)) s = some (s.writeV d (s.vpr n &&& s.vpr m)) := rfl

theorem exec_and {s : State} {d n m : Reg} :
    exec (.logic .and d n m) s = some (s.write d (s.gpr n &&& s.gpr m)) := rfl

/-- A lookup by `vperm` in one of two tables, the choice in bit 4 of the
index (`sel`, `0` or `0x10`), its low bits a nibble. -/
theorem lookup_sel {T U c : BitVec 128} {t u : Vector Byte 16} (hT : TabOk T t) (hU : TabOk U u)
    {i : Nat} (hi : i < 16) {y sel : Byte} (hy : y.toNat < 16) (hc : vbyte c i = y ||| sel)
    (hs : sel = 0 ∨ sel = 0x10) :
    vbyte (ofVBytes fun i =>
      let j := (vbyte c i).toNat % 32
      if j < 16 then vbyte T j else vbyte U (j - 16)) i =
      if sel = 0x10 then u.getD y.toNat 0 else t.getD y.toNat 0 := by
  rcases hs with rfl | rfl
  · have e : (vbyte c i).toNat = y.toNat := by rw [hc]; simp
    rw [vperm_byte2 hT hU hi (by omega_using [hy, e]), e]; simp [hy]
  · have e : (vbyte c i).toNat = y.toNat + 16 := by rw [hc, toNat_or_16 hy]
    rw [vperm_byte2 hT hU hi (by omega_using [hy, e]), e]
    simp only [show ¬(y.toNat + 16 < 16) by omega_using [], ite_false, Nat.add_sub_cancel, ite_true]

/-! ## The constants -/

/-- What the core keeps in registers: the tables in `treg 0 … 8` and the
mask in `r12`. -/
structure Consts (s : State) : Prop where
  tab : ∀ k < 9, TabOk (s.vpr (treg k)) (tables.getD k inLo)
  nib : s.gpr .r12 = 0x0f0f0f0f

theorem treg_ne : ∀ k < 9, treg k ≠ .v0 ∧ treg k ≠ .v1 := by decide

theorem Consts.of_eq {s t : State} (h : Consts s) (hv : ∀ v, v ≠ .v0 → v ≠ .v1 → t.vpr v = s.vpr v)
    (hg : t.gpr .r12 = s.gpr .r12) : Consts t :=
  ⟨fun k hk => by rw [hv _ (treg_ne k hk).1 (treg_ne k hk).2]; exact h.tab k hk, by rw [hg]; exact h.nib⟩

/-- The tables, by register. -/
theorem Consts.t {s : State} (h : Consts s) :
    TabOk (s.vpr .v8) inLo ∧ TabOk (s.vpr .v9) inHi ∧ TabOk (s.vpr .v10) out0Lo ∧ TabOk (s.vpr .v11) out1Lo ∧
    TabOk (s.vpr .v12) out0Hi ∧ TabOk (s.vpr .v13) out1Hi ∧ TabOk (s.vpr .v14) selOut ∧
    TabOk (s.vpr .v15) bidx ∧ TabOk (s.vpr .v16) mask :=
  ⟨h.tab 0 (by decide), h.tab 1 (by decide), h.tab 2 (by decide), h.tab 3 (by decide), h.tab 4 (by decide),
    h.tab 5 (by decide), h.tab 6 (by decide), h.tab 7 (by decide), h.tab 8 (by decide)⟩

theorem selOut_eq {k : Nat} (hk : k < 4) : selOut.getD (7 - k) 0 = if k = 1 ∨ k = 3 then 0x10 else 0 := by
  rcases k with _ | _ | _ | _ | k
  all_goals first | decide | omega

theorem sel_cases (p : Prop) [Decidable p] : ((if p then 0x10 else 0 : Byte) = 0 ∨ (if p then 0x10 else 0 : Byte) = 0x10) := by
  by_cases h : p <;> simp [h]

theorem sel_iff (p : Prop) [Decidable p] : ((if p then 0x10 else 0 : Byte) = 0x10) ↔ p := by
  by_cases h : p <;> simp [h]

theorem bidx_eq : ∀ i < 16, (bidx.getD i 0).toNat = 7 - i / 4 := by decide

/-! ## G -/

/-- `G`'s first half: the AES S-box of `A_in` of the bytes of `x`'s low word. -/
def gA (x : Reg) : List Instr :=
  nibbles x ++
  [.mtvsrd .v0 .r0, .mtvsrd .v1 x,
   .vop (.perm .v0 .v8 .v8 .v0), .vop (.perm .v1 .v9 .v9 .v1), .vop (.logic .xor .v0 .v0 .v1),
   .vop (.sbox .v0 .v0), .mfvsrd x .v0]

/-- `G`'s second half: the output maps, the masks and the sums. -/
def gB (x : Reg) : List Instr :=
  nibbles x ++
  [.mtvsrd .v0 .r0, .mtvsrd .v1 x,
   .vop (.logic .or .v0 .v0 .v14), .vop (.logic .or .v1 .v1 .v14),
   .vop (.perm .v0 .v10 .v11 .v0), .vop (.perm .v1 .v12 .v13 .v1), .vop (.logic .xor .v0 .v0 .v1),
   .vop (.perm .v0 .v0 .v0 .v15), .vop (.logic .and .v0 .v0 .v16),
   .vop (.sldoi .v1 .v0 .v0 8), .vop (.logic .xor .v0 .v0 .v1),
   .vop (.sldoi .v1 .v0 .v0 4), .vop (.logic .xor .v0 .v0 .v1), .mfvsrd x .v0]

theorem gFn_eq (x : Reg) : gFn x = gA x ++ gB x := by
  simp only [gFn, gA, gB, List.append_assoc, List.cons_append, List.nil_append]

/-- The nibbles of `x`'s low word (`nibbles x`), the high ones in `x`. -/
theorem nibbles_regs (s : State) {x : Reg} (hx : x ≠ .r0 ∧ x ≠ .r9 ∧ x ≠ .r12) :
    let a := s.write .r0 (s.gpr x &&& s.gpr .r12)
    let b := a.write x (((a.gpr x).setWidth 32 >>> 4).setWidth 64)
    let c := b.write x (b.gpr x &&& b.gpr .r12)
    c.gpr .r0 = s.gpr x &&& s.gpr .r12 ∧ c.gpr x = ((s.gpr x).setWidth 32 >>> 4).setWidth 64 &&& s.gpr .r12 := by
  intro a b c
  obtain ax : a.gpr x = s.gpr x := gpr_write_of_ne _ _ hx.1
  obtain a12 : a.gpr .r12 = s.gpr .r12 := gpr_write_of_ne _ _ (by decide)
  obtain b12 : b.gpr .r12 = s.gpr .r12 := (gpr_write_of_ne _ _ fun h => hx.2.2 h.symm).trans a12
  obtain bx : b.gpr x = ((s.gpr x).setWidth 32 >>> 4).setWidth 64 := by
    rw [show b.gpr x = ((a.gpr x).setWidth 32 >>> 4).setWidth 64 from gpr_write_self _ _ _, ax]
  refine ⟨?_, ?_⟩
  · rw [show c.gpr .r0 = b.gpr .r0 from gpr_write_of_ne _ _ fun h => hx.1 h.symm,
      show b.gpr .r0 = a.gpr .r0 from gpr_write_of_ne _ _ fun h => hx.1 h.symm]
    exact gpr_write_self _ _ _
  · rw [show c.gpr x = b.gpr x &&& b.gpr .r12 from gpr_write_self _ _ _, bx, b12]

theorem gA_run (s : State) (hc : Consts s) {x : Reg} (hx : x ≠ .r0 ∧ x ≠ .r9 ∧ x ≠ .r12) :
    ∃ t, runBlock isa (gA x) s = some t ∧
      (∀ k < 4, gbyte (t.gpr x) k = Spec.Aes.sbox (aff inLo inHi (gbyte (s.gpr x) k))) ∧
      (∀ r, r ≠ x → r ≠ .r0 → t.gpr r = s.gpr r) ∧
      (∀ v, v ≠ .v0 → v ≠ .v1 → t.vpr v = s.vpr v) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.syms = s.syms := by
  have T := hc.t
  let a := s.write .r0 (s.gpr x &&& s.gpr .r12)
  let b := a.write x (((a.gpr x).setWidth 32 >>> 4).setWidth 64)
  let c := b.write x (b.gpr x &&& b.gpr .r12)
  let d : State := { c.writeV .v0 (c.gpr .r0 ++ c.undef (c.unknowns 0) (c.gpr .r0) (c.vpr .v0)) with unknowns := fun i => c.unknowns (i + 1) }
  let e : State := { d.writeV .v1 (d.gpr x ++ d.undef (d.unknowns 0) (d.gpr x) (d.vpr .v1)) with unknowns := fun i => d.unknowns (i + 1) }
  let f := e.writeV .v0 (ofVBytes fun i =>
      let j := (vbyte (e.vpr .v0) i).toNat % 32
      if j < 16 then vbyte (e.vpr .v8) j else vbyte (e.vpr .v8) (j - 16))
  let g := f.writeV .v1 (ofVBytes fun i =>
      let j := (vbyte (f.vpr .v1) i).toNat % 32
      if j < 16 then vbyte (f.vpr .v9) j else vbyte (f.vpr .v9) (j - 16))
  let h := g.writeV .v0 (g.vpr .v0 ^^^ g.vpr .v1)
  let l := h.writeV .v0 (ofVBytes fun i => VectorCrypto.aesSbox (vbyte (h.vpr .v0) i))
  let t := l.write x (vdword (l.vpr .v0) 0)
  obtain ⟨c0, cx⟩ : c.gpr .r0 = s.gpr x &&& s.gpr .r12 ∧
      c.gpr x = ((s.gpr x).setWidth 32 >>> 4).setWidth 64 &&& s.gpr .r12 := nibbles_regs s hx
  refine ⟨t, ?_, fun k hk => ?_, fun r hrx h0 => ?_, fun v h0 h1 => ?_, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [gA, nibbles, List.cons_append, List.nil_append, runBlock_cons, exec_and,
      exec_lsr_w (by decide : 4 < 32), exec_mtvsrd, exec_vperm, exec_vxor, exec_vsbox, exec_mfvsrd,
      runStep_some, runBlock_nil]
    rfl
  · rw [hc.nib] at c0 cx
    obtain e0 : vbyte (e.vpr .v0) (7 - k) = gbyte (s.gpr x) k &&& 0x0f := by
      show vbyte (c.gpr .r0 ++ _) (7 - k) = _
      rw [vbyte_append _ _ (by omega_using [hk]), c0, gbyte_and, gbyte_mask hk]
    obtain f1 : vbyte (f.vpr .v1) (7 - k) = gbyte (s.gpr x) k >>> 4 := by
      show vbyte (c.gpr x ++ _) (7 - k) = _
      rw [vbyte_append _ _ (by omega_using [hk]), cx, gbyte_lsr4 _ hk]
    have e8 : TabOk (e.vpr .v8) inLo := T.1
    have f9 : TabOk (f.vpr .v9) inHi := T.2.1
    obtain gv0 : g.vpr .v0 = ofVBytes fun i =>
        let j := (vbyte (e.vpr .v0) i).toNat % 32
        if j < 16 then vbyte (e.vpr .v8) j else vbyte (e.vpr .v8) (j - 16) := rfl
    obtain gv1 : g.vpr .v1 = ofVBytes fun i =>
        let j := (vbyte (f.vpr .v1) i).toNat % 32
        if j < 16 then vbyte (f.vpr .v9) j else vbyte (f.vpr .v9) (j - 16) := vpr_writeV_self _ _ _
    obtain hv : vbyte (h.vpr .v0) (7 - k) = aff inLo inHi (gbyte (s.gpr x) k) := by
      rw [show h.vpr .v0 = g.vpr .v0 ^^^ g.vpr .v1 from vpr_writeV_self _ _ _, vbyte_xor', gv0, gv1,
        vperm_byte e8 (by omega_using []) (by rw [e0]; exact toNat_and_0f _),
        vperm_byte f9 (by omega_using []) (by rw [f1]; exact toNat_shr4 _), e0, f1]
      rfl
    obtain lv0 : l.vpr .v0 = ofVBytes fun i => VectorCrypto.aesSbox (vbyte (h.vpr .v0) i) := vpr_writeV_self _ _ _
    rw [show t.gpr x = vdword (l.vpr .v0) 0 from gpr_write_self _ _ _, gbyte_vdword _ (by omega_using [hk]), lv0,
      vbyte_packed _ (by omega_using []), hv, Proof.Aes.Vector.sbox_eq]
  · rw [gpr_write_of_ne _ _ hrx, show l.gpr r = c.gpr r from rfl, gpr_write_of_ne _ _ hrx,
      gpr_write_of_ne _ _ hrx, gpr_write_of_ne _ _ h0]
  · change (h.writeV .v0 _).vpr v = s.vpr v
    rw [vpr_writeV_of_ne _ _ h0]
    change (g.writeV .v0 _).vpr v = s.vpr v
    rw [vpr_writeV_of_ne _ _ h0]
    change (f.writeV .v1 _).vpr v = s.vpr v
    rw [vpr_writeV_of_ne _ _ h1]
    change (e.writeV .v0 _).vpr v = s.vpr v
    rw [vpr_writeV_of_ne _ _ h0]
    change (d.writeV .v1 _).vpr v = s.vpr v
    rw [vpr_writeV_of_ne _ _ h1]
    change (c.writeV .v0 _).vpr v = s.vpr v
    rw [vpr_writeV_of_ne _ _ h0]
    rfl

/-- The output map of byte `a`: `S2`'s for `X1` and `X3`, `S1`'s otherwise. -/
def outB (y : BitVec 64) (a : Nat) : Byte :=
  if a = 1 ∨ a = 3 then aff out1Lo out1Hi (gbyte y a) else aff out0Lo out0Hi (gbyte y a)

theorem gB_run (s : State) (hc : Consts s) {x : Reg} (hx : x ≠ .r0 ∧ x ≠ .r9 ∧ x ≠ .r12) :
    ∃ t, runBlock isa (gB x) s = some t ∧
      (∀ k < 4, gbyte (t.gpr x) k =
        ((outB (s.gpr x) 1 &&& mask.getD (7 - k) 0) ^^^ (outB (s.gpr x) 3 &&& mask.getD (15 - k) 0)) ^^^
          ((outB (s.gpr x) 2 &&& mask.getD (11 - k) 0) ^^^ (outB (s.gpr x) 0 &&& mask.getD (3 - k) 0))) ∧
      (∀ r, r ≠ x → r ≠ .r0 → t.gpr r = s.gpr r) ∧
      (∀ v, v ≠ .v0 → v ≠ .v1 → t.vpr v = s.vpr v) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.syms = s.syms := by
  have T := hc.t
  let y := s.gpr x
  let a := s.write .r0 (s.gpr x &&& s.gpr .r12)
  let b := a.write x (((a.gpr x).setWidth 32 >>> 4).setWidth 64)
  let c := b.write x (b.gpr x &&& b.gpr .r12)
  let d : State := { c.writeV .v0 (c.gpr .r0 ++ c.undef (c.unknowns 0) (c.gpr .r0) (c.vpr .v0)) with unknowns := fun i => c.unknowns (i + 1) }
  let e : State := { d.writeV .v1 (d.gpr x ++ d.undef (d.unknowns 0) (d.gpr x) (d.vpr .v1)) with unknowns := fun i => d.unknowns (i + 1) }
  let f := e.writeV .v0 (e.vpr .v0 ||| e.vpr .v14)
  let g := f.writeV .v1 (f.vpr .v1 ||| f.vpr .v14)
  let h := g.writeV .v0 (ofVBytes fun i =>
      let j := (vbyte (g.vpr .v0) i).toNat % 32
      if j < 16 then vbyte (g.vpr .v10) j else vbyte (g.vpr .v11) (j - 16))
  let i := h.writeV .v1 (ofVBytes fun i =>
      let j := (vbyte (h.vpr .v1) i).toNat % 32
      if j < 16 then vbyte (h.vpr .v12) j else vbyte (h.vpr .v13) (j - 16))
  let j := i.writeV .v0 (i.vpr .v0 ^^^ i.vpr .v1)
  let l := j.writeV .v0 (ofVBytes fun i =>
      let j' := (vbyte (j.vpr .v15) i).toNat % 32
      if j' < 16 then vbyte (j.vpr .v0) j' else vbyte (j.vpr .v0) (j' - 16))
  let n := l.writeV .v0 (l.vpr .v0 &&& l.vpr .v16)
  let o := n.writeV .v1 (((n.vpr .v0 ++ n.vpr .v0) <<< (8 * 8)).extractLsb' 128 128)
  let q := o.writeV .v0 (o.vpr .v0 ^^^ o.vpr .v1)
  let u := q.writeV .v1 (((q.vpr .v0 ++ q.vpr .v0) <<< (8 * 4)).extractLsb' 128 128)
  let w := u.writeV .v0 (u.vpr .v0 ^^^ u.vpr .v1)
  let t := w.write x (vdword (w.vpr .v0) 0)
  obtain ⟨c0, cx⟩ : c.gpr .r0 = s.gpr x &&& s.gpr .r12 ∧
      c.gpr x = ((s.gpr x).setWidth 32 >>> 4).setWidth 64 &&& s.gpr .r12 := nibbles_regs s hx
  refine ⟨t, ?_, fun k hk => ?_, fun r hrx h0 => ?_, fun v h0 h1 => ?_, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [gB, nibbles, List.cons_append, List.nil_append, runBlock_cons, exec_and,
      exec_lsr_w (by decide : 4 < 32), exec_mtvsrd, exec_vor, exec_vperm, exec_vxor, exec_vand, exec_vsldoi8,
      exec_vsldoi4, exec_mfvsrd, runStep_some, runBlock_nil]
    rfl
  · rw [hc.nib] at c0 cx
    obtain hJ : ∀ a < 4, vbyte (j.vpr .v0) (7 - a) = outB y a := fun a ha => by
      obtain hsel := selOut_eq ha
      obtain hL : vbyte (g.vpr .v0) (7 - a) = (gbyte y a &&& 0x0f) ||| selOut.getD (7 - a) 0 := by
        show vbyte ((c.gpr .r0 ++ _) ||| s.vpr .v14) (7 - a) = _
        rw [vbyte_or', vbyte_append _ _ (by omega_using [ha]), c0, gbyte_and, gbyte_mask ha, T.2.2.2.2.2.2.1 (7 - a) (by omega_using [])]
      obtain hH : vbyte (h.vpr .v1) (7 - a) = (gbyte y a >>> 4) ||| selOut.getD (7 - a) 0 := by
        show vbyte ((c.gpr x ++ _) ||| s.vpr .v14) (7 - a) = _
        rw [vbyte_or', vbyte_append _ _ (by omega_using [ha]), cx, gbyte_lsr4 _ ha, T.2.2.2.2.2.2.1 (7 - a) (by omega_using [])]
      rw [hsel] at hL hH
      obtain hv0 : h.vpr .v0 = ofVBytes fun i =>
          let j := (vbyte (g.vpr .v0) i).toNat % 32
          if j < 16 then vbyte (s.vpr .v10) j else vbyte (s.vpr .v11) (j - 16) := vpr_writeV_self _ _ _
      obtain iv1 : i.vpr .v1 = ofVBytes fun i =>
          let j := (vbyte (h.vpr .v1) i).toNat % 32
          if j < 16 then vbyte (s.vpr .v12) j else vbyte (s.vpr .v13) (j - 16) := vpr_writeV_self _ _ _
      obtain l0 := lookup_sel T.2.2.1 T.2.2.2.1 (by omega_using [] : 7 - a < 16) (toNat_and_0f _) hL (sel_cases _)
      obtain l1 := lookup_sel T.2.2.2.2.1 T.2.2.2.2.2.1 (by omega_using [] : 7 - a < 16) (toNat_shr4 _) hH (sel_cases _)
      rw [show j.vpr .v0 = i.vpr .v0 ^^^ i.vpr .v1 from vpr_writeV_self _ _ _, vbyte_xor',
        show i.vpr .v0 = h.vpr .v0 from vpr_writeV_of_ne _ _ (by decide), hv0, iv1, l0, l1]
      simp only [sel_iff, outB, aff]
      split <;> rfl
    obtain hl : ∀ p < 16, vbyte (l.vpr .v0) p = vbyte (j.vpr .v0) (7 - p / 4) := fun p hp => by
      obtain hb : (vbyte (j.vpr .v15) p).toNat % 32 = 7 - p / 4 := by
        rw [show j.vpr .v15 = s.vpr .v15 from rfl, T.2.2.2.2.2.2.2.1 p hp, bidx_eq p hp]; omega_using []
      rw [show l.vpr .v0 = _ from vpr_writeV_self _ _ _, vbyte_packed _ hp]
      simp only [hb, show 7 - p / 4 < 16 by omega_using [], ite_true]
    obtain hn : ∀ p < 16, vbyte (n.vpr .v0) p = vbyte (j.vpr .v0) (7 - p / 4) &&& mask.getD p 0 := fun p hp => by
      rw [show n.vpr .v0 = l.vpr .v0 &&& l.vpr .v16 from vpr_writeV_self _ _ _, vbyte_and', hl p hp,
        show l.vpr .v16 = s.vpr .v16 from rfl, T.2.2.2.2.2.2.2.2 p hp]
    obtain hq : ∀ p < 16, vbyte (q.vpr .v0) p = vbyte (n.vpr .v0) p ^^^ vbyte (n.vpr .v0) ((p + 8) % 16) :=
      fun p hp => by
        rw [show q.vpr .v0 = o.vpr .v0 ^^^ o.vpr .v1 from vpr_writeV_self _ _ _, vbyte_xor',
          show o.vpr .v0 = n.vpr .v0 from vpr_writeV_of_ne _ _ (by decide),
          show o.vpr .v1 = _ from vpr_writeV_self _ _ _, vbyte_sldoi _ (by decide) hp]
    obtain hw : vbyte (w.vpr .v0) (7 - k) = vbyte (q.vpr .v0) (7 - k) ^^^ vbyte (q.vpr .v0) (11 - k) := by
      rw [show w.vpr .v0 = u.vpr .v0 ^^^ u.vpr .v1 from vpr_writeV_self _ _ _, vbyte_xor',
        show u.vpr .v0 = q.vpr .v0 from vpr_writeV_of_ne _ _ (by decide),
        show u.vpr .v1 = _ from vpr_writeV_self _ _ _, vbyte_sldoi _ (by decide) (by omega_using []),
        show (7 - k + 4) % 16 = 11 - k by omega_using [hk]]
    rw [show t.gpr x = vdword (w.vpr .v0) 0 from gpr_write_self _ _ _, gbyte_vdword _ (by omega_using [hk]), hw,
      hq _ (by omega_using []), hq _ (by omega_using []), show (7 - k + 8) % 16 = 15 - k by omega_using [hk],
      show (11 - k + 8) % 16 = 3 - k by omega_using [hk], hn _ (by omega_using []), hn _ (by omega_using []), hn _ (by omega_using []),
      hn _ (by omega_using []), show (7 - k) / 4 = 1 by omega_using [hk], show (15 - k) / 4 = 3 by omega_using [hk],
      show (11 - k) / 4 = 2 by omega_using [hk], show (3 - k) / 4 = 0 by omega_using [], hJ 1 (by decide), hJ 3 (by decide),
      hJ 2 (by decide), hJ 0 (by decide)]
  · rw [gpr_write_of_ne _ _ hrx, show w.gpr r = c.gpr r from rfl, gpr_write_of_ne _ _ hrx,
      gpr_write_of_ne _ _ hrx, gpr_write_of_ne _ _ h0]
  · change (u.writeV .v0 _).vpr v = s.vpr v
    rw [vpr_writeV_of_ne _ _ h0]
    change (q.writeV .v1 _).vpr v = s.vpr v
    rw [vpr_writeV_of_ne _ _ h1]
    change (o.writeV .v0 _).vpr v = s.vpr v
    rw [vpr_writeV_of_ne _ _ h0]
    change (n.writeV .v1 _).vpr v = s.vpr v
    rw [vpr_writeV_of_ne _ _ h1]
    change (l.writeV .v0 _).vpr v = s.vpr v
    rw [vpr_writeV_of_ne _ _ h0]
    change (j.writeV .v0 _).vpr v = s.vpr v
    rw [vpr_writeV_of_ne _ _ h0]
    change (i.writeV .v0 _).vpr v = s.vpr v
    rw [vpr_writeV_of_ne _ _ h0]
    change (h.writeV .v1 _).vpr v = s.vpr v
    rw [vpr_writeV_of_ne _ _ h1]
    change (g.writeV .v0 _).vpr v = s.vpr v
    rw [vpr_writeV_of_ne _ _ h0]
    change (f.writeV .v1 _).vpr v = s.vpr v
    rw [vpr_writeV_of_ne _ _ h1]
    change (e.writeV .v0 _).vpr v = s.vpr v
    rw [vpr_writeV_of_ne _ _ h0]
    change (d.writeV .v1 _).vpr v = s.vpr v
    rw [vpr_writeV_of_ne _ _ h1]
    change (c.writeV .v0 _).vpr v = s.vpr v
    rw [vpr_writeV_of_ne _ _ h0]
    rfl

theorem byteOf_gbyte (X : BitVec 64) {a : Nat} (ha : a < 4) : Proof.Seed.byteOf (X.setWidth 32) a = gbyte X a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [Proof.Seed.getLsbD_byteOf _ hi]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    show 8 * a + i < 32 by omega_using [ha, hi]]

theorem outB_eq {X y : BitVec 64} (hy : ∀ k < 4, gbyte y k = Spec.Aes.sbox (aff inLo inHi (gbyte X k)))
    {a : Nat} (ha : a < 4) : outB y a = Proof.Seed.sOf a (Proof.Seed.byteOf (X.setWidth 32) a) := by
  rw [byteOf_gbyte _ ha, outB, hy a ha]
  rcases a with _ | _ | _ | _ | a
  · simp only [Proof.Seed.sOf, Proof.Seed.sTable, s0_affine]; rfl
  · simp only [Proof.Seed.sOf, Proof.Seed.sTable, s1_affine]; rfl
  · simp only [Proof.Seed.sOf, Proof.Seed.sTable, s0_affine]; rfl
  · simp only [Proof.Seed.sOf, Proof.Seed.sTable, s1_affine]; rfl
  · omega

theorem mask_eqs : ∀ k < 4, mask.getD (7 - k) 0 = Proof.Seed.maskOf ((1 + k) % 4) ∧
    mask.getD (15 - k) 0 = Proof.Seed.maskOf ((3 + k) % 4) ∧ mask.getD (11 - k) 0 = Proof.Seed.maskOf ((2 + k) % 4) ∧
    mask.getD (3 - k) 0 = Proof.Seed.maskOf ((0 + k) % 4) := by decide

theorem xor_shuffle (b0 b1 b2 b3 : Bool) : ((b1 ^^ b3) ^^ (b2 ^^ b0)) = (b0 ^^ b1 ^^ b2 ^^ b3) := by
  revert b0 b1 b2 b3; decide

/-- `x := G(x)`, on `x`'s low word. -/
theorem gFn_run (s : State) (hc : Consts s) {x : Reg} (hx : x ≠ .r0 ∧ x ≠ .r9 ∧ x ≠ .r12) :
    ∃ t, runBlock isa (gFn x) s = some t ∧
      (t.gpr x).setWidth 32 = Spec.Seed.g ((s.gpr x).setWidth 32) ∧
      (∀ r, r ≠ x → r ≠ .r0 → t.gpr r = s.gpr r) ∧
      (∀ v, v ≠ .v0 → v ≠ .v1 → t.vpr v = s.vpr v) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.syms = s.syms := by
  obtain ⟨a, ae, ab, ag, av, am, ard, awr, asp, asy⟩ := gA_run s hc hx
  obtain ac : Consts a := hc.of_eq av (ag _ (fun h => hx.2.2 h.symm) (by decide))
  obtain ⟨b, be, bb, bg, bv, bm, brd, bwr, bsp, bsy⟩ := gB_run a ac hx
  refine ⟨b, ?_, ?_, fun r hrx h0 => (bg r hrx h0).trans (ag r hrx h0),
    fun v h0 h1 => (bv v h0 h1).trans (av v h0 h1), bm.trans am, brd.trans ard, bwr.trans awr, bsp.trans asp,
    bsy.trans asy⟩
  · rw [gFn_eq, VG.Interleave.runBlock_append, ae, Option.bind_some, be]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    obtain ⟨k, tb, hk, htb, rfl⟩ : ∃ k tb, k < 4 ∧ tb < 8 ∧ i = 8 * k + tb :=
      ⟨i / 8, i % 8, by omega_using [hi], by omega_using [], by omega_using []⟩
    rw [Proof.Seed.getLsbD_g _ hk htb]
    obtain e : ((b.gpr x).setWidth 32).getLsbD (8 * k + tb) = (gbyte (b.gpr x) k).getLsbD tb := by
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, htb, decide_true, Bool.true_and]
    obtain m := mask_eqs k hk
    rw [e, bb k hk, m.1, m.2.1, m.2.2.1, m.2.2.2, outB_eq ab (by decide : 0 < 4), outB_eq ab (by decide : 1 < 4),
      outB_eq ab (by decide : 2 < 4), outB_eq ab (by decide : 3 < 4)]
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, Proof.Seed.xor4]
    exact xor_shuffle _ _ _ _

/-! ## A round -/

/-- A register's low word. -/
abbrev lo (s : State) (r : Reg) : BitVec 32 := (s.gpr r).setWidth 32

/-- What the round's steps keep: the tables, memory and regions. -/
structure Keeps (s t : State) : Prop where
  v : ∀ v, v ≠ .v0 → v ≠ .v1 → t.vpr v = s.vpr v
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp
  syms : t.syms = s.syms

theorem Keeps.trans {s t u : State} (h : Keeps s t) (h' : Keeps t u) : Keeps s u :=
  ⟨fun v h0 h1 => (h'.v v h0 h1).trans (h.v v h0 h1), h'.mem.trans h.mem, h'.rd.trans h.rd, h'.wr.trans h.wr,
    h'.sp.trans h.sp, h'.syms.trans h.syms⟩

theorem Keeps.write (s : State) (r : Reg) (x : BitVec 64) : Keeps s (s.write r x) :=
  ⟨fun _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Keeps.consts {s t : State} (h : Keeps s t) (hc : Consts s) (h12 : t.gpr .r12 = s.gpr .r12) : Consts t :=
  hc.of_eq h.v h12

theorem gFn_run' (s : State) (hc : Consts s) {x : Reg} (hx : x ≠ .r0 ∧ x ≠ .r9 ∧ x ≠ .r12) :
    ∃ t, runBlock isa (gFn x) s = some t ∧ lo t x = Spec.Seed.g (lo s x) ∧
      (∀ r, r ≠ x → r ≠ .r0 → t.gpr r = s.gpr r) ∧ Keeps s t := by
  obtain ⟨t, e, h, g, v, m, rd, wr, sp, sy⟩ := gFn_run s hc hx
  exact ⟨t, e, h, g, ⟨v, m, rd, wr, sp, sy⟩⟩

theorem step_add {s : State} {d n m : Reg} :
    runBlock isa ([.add d n m] : List Instr) s = some (s.write d (s.gpr n + s.gpr m)) := by
  rw [runBlock_cons, exec_add, runStep_some, runBlock_nil]

/-- The state after `advance adv`. -/
def advS (adv : Bool) (s : State) : State := if adv then s.write .r3 (s.gpr .r3 + s.gpr .r9) else s

theorem advance_run (adv : Bool) (s : State) : runBlock isa (advance adv) s = some (advS adv s) := by
  cases adv
  · rfl
  · simp only [advance, advS, ↓reduceIte]
    exact step_add

theorem advS_gpr (adv : Bool) (s : State) {r : Reg} (h : r ≠ .r3) : (advS adv s).gpr r = s.gpr r := by
  cases adv
  · rfl
  · exact gpr_write_of_ne _ _ h

theorem advS_r3 (adv : Bool) (s : State) :
    (advS adv s).gpr .r3 = s.gpr .r3 + (if adv then s.gpr .r9 else 0) := by
  cases adv
  · exact (BitVec.add_zero _).symm
  · exact gpr_write_self _ _ _

theorem advS_keeps (adv : Bool) (s : State) : Keeps s (advS adv s) := by
  cases adv
  · exact ⟨fun _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact Keeps.write _ _ _

/-- The registers of a round's halves. -/
def Halves (p0 p1 q0 q1 : Reg) : Prop :=
  (p0, p1, q0, q1) = (.r4, .r6, .r7, .r8) ∨ (p0, p1, q0, q1) = (.r7, .r8, .r4, .r6)

theorem Halves.ne {p0 p1 q0 q1 : Reg} (h : Halves p0 p1 q0 q1) :
    (∀ r ∈ [p0, p1, q0, q1], r ≠ .r0 ∧ r ≠ .r3 ∧ r ≠ .r11 ∧ r ≠ .r10 ∧ r ≠ .r9 ∧ r ≠ .r12) ∧
      p0 ≠ p1 ∧ q0 ≠ p0 ∧ q0 ≠ p1 ∧ q1 ≠ p0 ∧ q1 ≠ p1 := by
  rcases h with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := h <;> decide

/-- `L ^= F(K, R)`, the round key `K` at `r3`, which then advances by `r9` if `adv`. -/
theorem fRound_run {s : State} (hc : Consts s) {p0 p1 q0 q1 : Reg} (hh : Halves p0 p1 q0 q1) (adv : Bool)
    (hk0 : InRegions (s.rd ++ s.wr) (s.gpr .r3 + BitVec.ofNat 64 0) 4)
    (hk1 : InRegions (s.rd ++ s.wr) (s.gpr .r3 + BitVec.ofNat 64 4) 4) :
    ∃ t, runBlock isa (fRound p0 p1 q0 q1 adv) s = some t ∧
      lo t p0 = lo s p0 ^^^ (Spec.Seed.f (s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 0) 32)
        (s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 4) 32) (lo s q0) (lo s q1)).1 ∧
      lo t p1 = lo s p1 ^^^ (Spec.Seed.f (s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 0) 32)
        (s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 4) 32) (lo s q0) (lo s q1)).2 ∧
      (∀ r, r ≠ p0 → r ≠ p1 → r ≠ .r0 → r ≠ .r3 → r ≠ .r11 → r ≠ .r10 → t.gpr r = s.gpr r) ∧
      t.gpr .r3 = s.gpr .r3 + (if adv then s.gpr .r9 else 0) ∧
      Keeps s t := by
  obtain ⟨hne, h01, hq00, hq01, hq10, hq11⟩ := hh.ne
  obtain nq0 := hne q0 (by simp)
  obtain nq1 := hne q1 (by simp)
  obtain np0 := hne p0 (by simp)
  obtain np1 := hne p1 (by simp)
  let K0 := s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 0) 32
  let K1 := s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 4) 32
  let Q0 := lo s q0
  let Q1 := lo s q1
  -- The round key, the key pointer's step, and `R`.
  let a1 := s.write .r11 (K0.setWidth 64)
  let a2 := a1.write .r10 (K1.setWidth 64)
  let a2' := advS adv a2
  let a3 := a2'.write .r11 (a2'.gpr .r11 ^^^ a2'.gpr q0)
  let a4 := a3.write .r10 (a3.gpr .r10 ^^^ a3.gpr q1)
  let s1 := a4.write .r10 (a4.gpr .r11 ^^^ a4.gpr .r10)
  obtain a13 : a1.gpr .r3 = s.gpr .r3 := gpr_write_of_ne _ _ (by decide)
  obtain eL : runBlock isa ([.load .w .r11 .r3 0, .load .w .r10 .r3 4] : List Instr) s = some a2 := by
    rw [runBlock_cons, exec_load_w (by decide) (by decide) hk0, runStep_some, runBlock_cons,
      exec_load_w (by decide) (by decide) (by rw [a13]; exact hk1), runStep_some, runBlock_nil]
    rfl
  obtain eX : runBlock isa ([.logic .xor .r11 .r11 q0, .logic .xor .r10 .r10 q1, .logic .xor .r10 .r11 .r10] :
      List Instr) a2' = some s1 := by
    rw [runBlock_cons, exec_logic, runStep_some, runBlock_cons, exec_logic, runStep_some, runBlock_cons, exec_logic,
      runStep_some, runBlock_nil]
  obtain p' : ∀ r, r ≠ .r3 → a2'.gpr r = a2.gpr r := fun r h => advS_gpr _ _ h
  obtain s1g : ∀ r, r ≠ .r11 → r ≠ .r10 → r ≠ .r3 → s1.gpr r = s.gpr r := fun r h9 h10 h3 => by
    rw [gpr_write_of_ne _ _ h10, gpr_write_of_ne _ _ h10, gpr_write_of_ne _ _ h9, p' r h3, gpr_write_of_ne _ _ h10,
      gpr_write_of_ne _ _ h9]
  obtain s1r3 : s1.gpr .r3 = s.gpr .r3 + (if adv then s.gpr .r9 else 0) := by
    rw [gpr_write_of_ne _ _ (by decide), gpr_write_of_ne _ _ (by decide), gpr_write_of_ne _ _ (by decide), advS_r3,
      show a2.gpr .r3 = s.gpr .r3 from (gpr_write_of_ne _ _ (by decide)).trans a13,
      show a2.gpr .r9 = s.gpr .r9 from (gpr_write_of_ne _ _ (by decide)).trans (gpr_write_of_ne _ _ (by decide))]
  obtain hA : lo s1 .r11 = K0 ^^^ Q0 := by
    show ((a2'.gpr .r11 ^^^ a2'.gpr q0)).setWidth 32 = _
    rw [BitVec.setWidth_xor, p' _ (by decide), p' _ nq0.2.1, gpr_write_of_ne _ _ (by decide), gpr_write_self, lo32_ext,
      gpr_write_of_ne _ _ nq0.2.2.2.1, gpr_write_of_ne _ _ nq0.2.2.1]
  obtain hB : lo s1 .r10 = (K0 ^^^ Q0) ^^^ (K1 ^^^ Q1) := by
    show ((a4.gpr .r11 ^^^ (a3.gpr .r10 ^^^ a3.gpr q1))).setWidth 32 = _
    rw [BitVec.setWidth_xor, BitVec.setWidth_xor, show a4.gpr .r11 = a3.gpr .r11 from gpr_write_of_ne _ _ (by decide),
      show (a3.gpr .r11).setWidth 32 = lo s1 .r11 from rfl, hA,
      show a3.gpr .r10 = a2'.gpr .r10 from gpr_write_of_ne _ _ (by decide), p' _ (by decide), gpr_write_self, lo32_ext,
      gpr_write_of_ne _ _ nq1.2.2.1, p' _ nq1.2.1, gpr_write_of_ne _ _ nq1.2.2.2.1, gpr_write_of_ne _ _ nq1.2.2.1]
  obtain k1 : Keeps s s1 := (Keeps.write _ _ _).trans ((Keeps.write _ _ _).trans ((advS_keeps adv a2).trans
    ⟨fun _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩))
  obtain c1 : Consts s1 := k1.consts hc (s1g _ (by decide) (by decide) (by decide))
  -- `C = G(A ^ B)`, `D = G(C + A)`, `E = G(D + C)`.
  obtain ⟨t1, et1, ht1, gt1, kt1⟩ := gFn_run' s1 c1 (x := .r10) (by decide)
  let s2 := t1.write .r11 (t1.gpr .r10 + t1.gpr .r11)
  obtain c2 : Consts s2 := (kt1.trans (Keeps.write _ _ _)).consts c1
    ((gpr_write_of_ne _ _ (by decide)).trans (gt1 _ (by decide) (by decide)))
  obtain ⟨t2, et2, ht2, gt2, kt2⟩ := gFn_run' s2 c2 (x := .r11) (by decide)
  let s3 := t2.write .r10 (t2.gpr .r11 + t2.gpr .r10)
  obtain c3 : Consts s3 := (kt2.trans (Keeps.write _ _ _)).consts c2
    ((gpr_write_of_ne _ _ (by decide)).trans (gt2 _ (by decide) (by decide)))
  obtain ⟨t3, et3, ht3, gt3, kt3⟩ := gFn_run' s3 c3 (x := .r10) (by decide)
  let s4 := t3.write .r11 (t3.gpr .r10 + t3.gpr .r11)
  let s5 := s4.write p0 (s4.gpr p0 ^^^ s4.gpr .r11)
  let t := s5.write p1 (s5.gpr p1 ^^^ s5.gpr .r10)
  obtain keep1 : ∀ r, r ≠ .r0 → r ≠ .r11 → r ≠ .r10 → s4.gpr r = s1.gpr r := fun r h0 h9 h10 => by
    rw [gpr_write_of_ne _ _ h9, gt3 r h10 h0, gpr_write_of_ne _ _ h10, gt2 r h9 h0, gpr_write_of_ne _ _ h9,
      gt1 r h10 h0]
  obtain keep : ∀ r, r ≠ .r0 → r ≠ .r3 → r ≠ .r11 → r ≠ .r10 → s4.gpr r = s.gpr r := fun r h0 h3 h9 h10 => by
    rw [keep1 r h0 h9 h10, s1g r h9 h10 h3]
  obtain hC : lo t1 .r10 = Spec.Seed.g ((K0 ^^^ Q0) ^^^ (K1 ^^^ Q1)) := by rw [ht1, hB]
  obtain hA1 : lo t1 .r11 = K0 ^^^ Q0 := by
    simp only [lo] at *
    rw [show t1.gpr .r11 = s1.gpr .r11 from gt1 _ (by decide) (by decide)]; exact hA
  obtain hD : lo t2 .r11 = Spec.Seed.g (lo t1 .r10 + (K0 ^^^ Q0)) := by
    simp only [lo] at *
    rw [ht2, show s2.gpr .r11 = t1.gpr .r10 + t1.gpr .r11 from gpr_write_self _ _ _, lo32_add, hA1]
  obtain hC2 : lo t2 .r10 = lo t1 .r10 := by
    simp only [lo] at *
    rw [show t2.gpr .r10 = s2.gpr .r10 from gt2 _ (by decide) (by decide),
      show s2.gpr .r10 = t1.gpr .r10 from gpr_write_of_ne _ _ (by decide)]
  obtain hE : lo t3 .r10 = Spec.Seed.g (lo t2 .r11 + lo t1 .r10) := by
    simp only [lo] at *
    rw [ht3, show s3.gpr .r10 = t2.gpr .r11 + t2.gpr .r10 from gpr_write_self _ _ _, lo32_add]
    exact congrArg (fun z => Spec.Seed.g (lo t2 .r11 + z)) hC2
  obtain hD3 : lo t3 .r11 = lo t2 .r11 := by
    simp only [lo] at *
    rw [show t3.gpr .r11 = s3.gpr .r11 from gt3 _ (by decide) (by decide),
      show s3.gpr .r11 = t2.gpr .r11 from gpr_write_of_ne _ _ (by decide)]
  obtain h4 : lo s4 .r11 = lo t3 .r10 + lo t2 .r11 := by
    simp only [lo] at *
    rw [show s4.gpr .r11 = t3.gpr .r10 + t3.gpr .r11 from gpr_write_self _ _ _, lo32_add]
    exact congrArg (lo t3 .r10 + ·) hD3
  obtain h4' : lo s4 .r10 = lo t3 .r10 := by
    simp only [lo] at *
    rw [show s4.gpr .r10 = t3.gpr .r10 from gpr_write_of_ne _ _ (by decide)]
  obtain hf : Spec.Seed.f K0 K1 Q0 Q1 = (lo t3 .r10 + lo t2 .r11, lo t3 .r10) := by
    rw [hE, hD, hC, BitVec.xor_comm K0 Q0, BitVec.xor_comm K1 Q1]
    rfl
  refine ⟨t, ?_, ?_, ?_, fun r hr0 hr1 h0 h3 h9 h10 => ?_, ?_, ?_⟩
  · rw [fRound, VG.Interleave.runBlock_append, VG.Interleave.runBlock_append, VG.Interleave.runBlock_append,
      VG.Interleave.runBlock_append, VG.Interleave.runBlock_append, VG.Interleave.runBlock_append,
      VG.Interleave.runBlock_append, VG.Interleave.runBlock_append]
    rw [eL, Option.bind_some, advance_run, Option.bind_some, eX, Option.bind_some, et1, Option.bind_some, step_add,
      Option.bind_some, et2, Option.bind_some, step_add, Option.bind_some, et3, Option.bind_some, runBlock_cons, exec_add,
      runStep_some, runBlock_cons, exec_logic, runStep_some, runBlock_cons, exec_logic, runStep_some, runBlock_nil]
  · rw [hf]
    show ((t.gpr p0)).setWidth 32 = _
    rw [gpr_write_of_ne _ _ h01, gpr_write_self, BitVec.setWidth_xor, keep _ np0.1 np0.2.1 np0.2.2.1 np0.2.2.2.1]
    exact congrArg (lo s p0 ^^^ ·) h4
  · rw [hf]
    show ((t.gpr p1)).setWidth 32 = _
    rw [gpr_write_self, BitVec.setWidth_xor, gpr_write_of_ne _ _ (Ne.symm h01),
      keep _ np1.1 np1.2.1 np1.2.2.1 np1.2.2.2.1, gpr_write_of_ne _ _ (Ne.symm np0.2.2.2.1)]
    exact congrArg (lo s p1 ^^^ ·) h4'
  · rw [gpr_write_of_ne _ _ hr1, gpr_write_of_ne _ _ hr0, keep r h0 h3 h9 h10]
  · rw [gpr_write_of_ne _ _ (Ne.symm np1.2.1), gpr_write_of_ne _ _ (Ne.symm np0.2.1),
      keep1 _ (by decide) (by decide) (by decide), s1r3]
  · exact k1.trans (kt1.trans ((Keeps.write _ _ _).trans (kt2.trans ((Keeps.write _ _ _).trans
      (kt3.trans ((Keeps.write _ _ _).trans ((Keeps.write _ _ _).trans (Keeps.write _ _ _))))))))

/-- The halves `(L0, L1, R0, R1)` before round `j`: in `r4`, `r6` and `r7`,
`r8` before an even round, the other way before an odd one. -/
def regQ (s : State) (j : Nat) : Proof.Seed.Quad :=
  if j % 2 = 0 then (lo s .r4, lo s .r6, lo s .r7, lo s .r8) else (lo s .r7, lo s .r8, lo s .r4, lo s .r6)

/-- The round key `j` of the schedule at `K`. -/
def keyAt (m : Mem) (K : Addr) (j : Nat) : BitVec 32 × BitVec 32 :=
  (m.readW (K + BitVec.ofNat 64 (8 * j)) 32, m.readW (K + BitVec.ofNat 64 (8 * j + 4)) 32)

/-- The registers the rounds write, but the key pointer `r3`. -/
def written : List Reg := [.r0, .r4, .r6, .r7, .r8, .r11, .r10]

/-- The schedule at `K` is readable. -/
def KeyIn (K : Addr) (s : State) : Prop := ∀ i < 32, InRegions (s.rd ++ s.wr) (K + BitVec.ofNat 64 (4 * i)) 4

/-- The key pointer's step in the direction `d` (`stepHead`). -/
def stepV : Direction → BitVec 64
  | .encrypt => BitVec.ofNat 64 8
  | .decrypt => BitVec.ofNat 64 0 - BitVec.ofNat 64 8

theorem keyIdx_lt (dir : Direction) {j : Nat} (hj : j < 16) : keyIdx dir j < 16 := by
  cases dir <;> simp only [keyIdx] <;> omega_arith

/-- The key pointer's step goes from a round's key to the next round's. -/
theorem step_ok (dir : Direction) : ∀ n < 15,
    BitVec.ofNat 64 (8 * keyIdx dir n) + stepV dir = BitVec.ofNat 64 (8 * keyIdx dir (n + 1)) := by
  cases dir <;> decide

/-- Round `j`, its key at `r3`. -/
theorem round_run {s : State} (hc : Consts s) {j : Nat}
    (hk0 : InRegions (s.rd ++ s.wr) (s.gpr .r3 + BitVec.ofNat 64 0) 4)
    (hk1 : InRegions (s.rd ++ s.wr) (s.gpr .r3 + BitVec.ofNat 64 4) 4) :
    ∃ t, runBlock isa (round j) s = some t ∧
      regQ t (j + 1) = Spec.Seed.round (s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 0) 32,
        s.mem.readW (s.gpr .r3 + BitVec.ofNat 64 4) 32) (regQ s j) ∧
      (∀ r, r ∉ written → r ≠ .r3 → t.gpr r = s.gpr r) ∧
      t.gpr .r3 = s.gpr .r3 + (if decide (j < 15) then s.gpr .r9 else 0) ∧ Keeps s t := by
  unfold round
  split
  · rename_i he
    obtain ⟨t, e, h0, h1, g, g3, k⟩ := fRound_run hc (.inl rfl) (decide (j < 15)) hk0 hk1
    refine ⟨t, e, ?_, fun r hr h3 => g r (fun h => hr (by simp [written, h])) (fun h => hr (by simp [written, h]))
      (fun h => hr (by simp [written, h])) h3 (fun h => hr (by simp [written, h])) (fun h => hr (by simp [written, h])),
      g3, k⟩
    obtain h7 : t.gpr .r7 = s.gpr .r7 := g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain h8 : t.gpr .r8 = s.gpr .r8 := g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [regQ, he, show ¬ (j + 1) % 2 = 0 by omega_using [he], ite_true, ite_false, Spec.Seed.round, h0, h1]
    simp only [lo, h7, h8]
  · rename_i he
    obtain ⟨t, e, h0, h1, g, g3, k⟩ := fRound_run hc (.inr rfl) (decide (j < 15)) hk0 hk1
    refine ⟨t, e, ?_, fun r hr h3 => g r (fun h => hr (by simp [written, h])) (fun h => hr (by simp [written, h]))
      (fun h => hr (by simp [written, h])) h3 (fun h => hr (by simp [written, h])) (fun h => hr (by simp [written, h])),
      g3, k⟩
    obtain h4 : t.gpr .r4 = s.gpr .r4 := g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    obtain h6 : t.gpr .r6 = s.gpr .r6 := g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [regQ, he, show (j + 1) % 2 = 0 by omega_using [he], ite_true, ite_false, Spec.Seed.round, h0, h1]
    simp only [lo, h4, h6]

theorem KeyIn.of_eq {K : Addr} {s t : State} (h : KeyIn K s) (hrd : t.rd = s.rd) (hwr : t.wr = s.wr) : KeyIn K t :=
  fun i hi => by rw [hrd, hwr]; exact h i hi

/-- The first `n` rounds in the direction `dir`, the schedule at `K`, the key
pointer at its first round's key and the step in `r9`. -/
theorem rounds_run (dir : Direction) {K : Addr} (s : State) (n : Nat) (hn : n ≤ 16) (hc : Consts s) (hk : KeyIn K s)
    (h3 : s.gpr .r3 = K + BitVec.ofNat 64 (8 * keyIdx dir 0)) (h11 : s.gpr .r9 = stepV dir) :
    ∃ t, runBlock isa ((List.range n).flatMap round) s = some t ∧
      regQ t n = Proof.Seed.roundsN (fun j => keyAt s.mem K (keyIdx dir j)) n (regQ s 0) ∧ Consts t ∧
      t.gpr .r3 = K + BitVec.ofNat 64 (8 * keyIdx dir (min n 15)) ∧
      (∀ r, r ∉ written → r ≠ .r3 → t.gpr r = s.gpr r) ∧ Keeps s t := by
  induction n with
  | zero => exact ⟨s, rfl, rfl, hc, h3, fun _ _ _ => rfl, ⟨fun _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | succ n ih =>
    obtain ⟨a, ae, aq, ac, a3, ag, ak⟩ := ih (by omega_using [hn])
    obtain a3' : a.gpr .r3 = K + BitVec.ofNat 64 (8 * keyIdx dir n) := by
      rw [a3, Nat.min_eq_left (by omega_using [hn])]
    obtain a11 : a.gpr .r9 = stepV dir := (ag _ (by decide) (by decide)).trans h11
    obtain hkj := keyIdx_lt dir (j := n) (by omega_using [hn])
    obtain hka := hk.of_eq ak.rd ak.wr
    obtain hk0 : InRegions (a.rd ++ a.wr) (a.gpr .r3 + BitVec.ofNat 64 0) 4 := by
      rw [BitVec.add_zero, a3', show 8 * keyIdx dir n = 4 * (2 * keyIdx dir n) by omega_using []]
      exact hka _ (by omega_using [hkj])
    obtain hk1 : InRegions (a.rd ++ a.wr) (a.gpr .r3 + BitVec.ofNat 64 4) 4 := by
      rw [a3', VG.Offset.add_add, show 8 * keyIdx dir n + 4 = 4 * (2 * keyIdx dir n + 1) by omega_using []]
      exact hka _ (by omega_using [hkj])
    obtain ⟨b, be, bq, bg, b3, bk⟩ := round_run ac (j := n) hk0 hk1
    refine ⟨b, ?_, ?_, bk.consts ac (bg _ (by decide) (by decide)), ?_,
      fun r hr h3 => (bg r hr h3).trans (ag r hr h3), ak.trans bk⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        VG.Interleave.runBlock_append, ae, Option.bind_some, be]
    · rw [bq, Proof.Seed.roundsN_succ, aq, BitVec.add_zero, a3', VG.Offset.add_add, ak.mem]
      rfl
    · rw [b3, a11, a3']
      by_cases hn15 : n < 15
      · simp only [decide_eq_true hn15, ↓reduceIte]
        rw [BitVec.add_assoc, step_ok dir n hn15, Nat.min_eq_left (by omega_using [hn15])]
      · simp only [decide_eq_false hn15, Bool.false_eq_true, ↓reduceIte]
        rw [show (0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero, show min (n + 1) 15 = n by omega_using [hn, hn15]]

open VG.Impl.Modes.PPC64LE (sb)
open VG.Impl.Seed.PPC64LE (bufSlot)
open VG.Proof.Modes.PPC64LE (ScrIn coreRegion blkRegion blkAddr Layout CoreSpec kept KeptBut)
open VG.Spec.Aes (bytesAt)

/-! ## The tables -/

/-- Table `k` as `lxvd2xTbl` loads it. -/
abbrev tval (k : Nat) : BitVec 128 := tableWords.getD (2 * k) 0 ++ tableWords.getD (2 * k + 1) 0

theorem tval_ok : ∀ k < 9, TabOk (tval k) (tables.getD k inLo) := by
  intro k hk; intro j hj; revert j; revert k; decide

theorem tableWords_length : tableWords.length = 18 := rfl

theorem treg_inj : ∀ a < 9, ∀ b < 9, treg a = treg b → a = b := by decide

/-- After loading the tables `0 … n - 1`. -/
theorem loadT_run (s : State) (n : Nat) (hn : n ≤ 9) (h10 : s.gpr .r10 = s.syms tableSym) :
    ∃ t, runBlock isa ((List.range n).flatMap fun k =>
        [.li .r11 (16 * k), .lxvd2xTbl (treg k) .r10 .r11 tableSym tableWords]) s = some t ∧
      (∀ k < n, t.vpr (treg k) = tval k) ∧
      (∀ v, (∀ k < n, v ≠ treg k) → t.vpr v = s.vpr v) ∧
      (∀ r, r ≠ .r11 → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.syms = s.syms := by
  induction n with
  | zero => exact ⟨s, rfl, fun _ h => absurd h (by omega_using []), fun _ _ => rfl, fun _ _ => rfl,
      rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨a, ae, av, avo, ag, am, ard, awr, asp, asy⟩ := ih (by omega_using [hn])
    let b := a.write .r11 (BitVec.ofNat 64 (16 * n))
    let c := b.writeV (treg n) (tval n)
    obtain hb10 : b.gpr .r10 = b.syms tableSym := by
      rw [show b.syms = s.syms from asy, gpr_write_of_ne _ _ (by decide), ag _ (by decide), h10]
    obtain hb9 : (b.gpr .r11).toNat = 16 * n := by
      rw [gpr_write_self, BitVec.toNat_ofNat]; omega_using [hn]
    obtain hc : exec (.lxvd2xTbl (treg n) .r10 .r11 tableSym tableWords) b = some c := by
      obtain e1 : 16 * n / 8 = 2 * n := by omega_using []
      obtain e2 : 16 * n % 8 = 0 := by omega_using []
      obtain e3 : 2 * n + 2 ≤ 18 := by omega_using [hn]
      obtain e4 : (Reg.r10 ≠ .r0) := by decide
      simp only [exec, hb10, hb9, e1, e2, e3, e4, tableWords_length, ne_eq, not_false_eq_true, and_self,
        ↓reduceIte]
      rfl
    refine ⟨c, ?_, fun k hk => ?_, fun v hv => ?_, fun r hr => ?_, am, ard, awr, asp, asy⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        VG.Interleave.runBlock_append, ae, Option.bind_some, runBlock_cons, exec_li (by omega_using [hn]), runStep_some,
        runBlock_cons, hc, runStep_some, runBlock_nil]
    · rw [vpr_writeV]
      by_cases e : k = n
      · subst e; simp
      · rw [ite_eq_right_iff.mpr (fun h => absurd (treg_inj k (by omega_using [hn, hk]) n (by omega_using [hn]) h) e)]
        exact av k (by omega_using [hk, e])
    · rw [vpr_writeV, ite_eq_right_iff.mpr (fun h => absurd h (hv n (by omega_using [])))]
      exact avo v fun k hk => hv k (by omega_using [hk])
    · exact (gpr_write_of_ne _ _ hr).trans (ag r hr)

theorem mask_eq : ((0x0f0f : BitVec 16) ++ (0 : BitVec 16)).signExtend 64 ||| (0x0f0f : BitVec 16).setWidth 64 =
    (0x0f0f0f0f : BitVec 64) := by decide

theorem loadTables_run (s : State) (h10 : s.gpr .r10 = s.syms tableSym) :
    ∃ t, runBlock isa loadTables s = some t ∧ Consts t ∧
      (∀ r, r ≠ .r11 → r ≠ .r12 → t.gpr r = s.gpr r) ∧
      t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.syms = s.syms := by
  obtain ⟨b, be, bv, _, bg, bm, brd, bwr, bsp, bsy⟩ := loadT_run s 9 (by decide) h10
  let c := b.write .r12 (((0x0f0f : BitVec 16) ++ (0 : BitVec 16)).signExtend 64)
  let d := c.write .r12 (c.gpr .r12 ||| (0x0f0f : BitVec 16).setWidth 64)
  refine ⟨d, ?_, ⟨fun k hk => ?_, ?_⟩, fun r h9 h12 => ?_, bm, brd, bwr, bsp, bsy⟩
  · rw [loadTables, VG.Interleave.runBlock_append, be, Option.bind_some, runBlock_cons, exec_lis, runStep_some,
      runBlock_cons, exec_ori, runStep_some, runBlock_nil]
  · rw [show d.vpr (treg k) = b.vpr (treg k) from rfl, bv k (by omega_using [hk])]; exact tval_ok k hk
  · rw [gpr_write_self, gpr_write_self, mask_eq]
  · rw [gpr_write_of_ne _ _ h12, gpr_write_of_ne _ _ h12, bg r h9]

/-! ## The block -/

/-- The registers of the block's words, as loaded. -/
def inReg (i : Nat) : Reg := [Reg.r4, .r6, .r7, .r8].getD i .r4

/-- The registers of the output's words, as stored. -/
def outReg (i : Nat) : Reg := [Reg.r7, .r8, .r4, .r6].getD i .r7

/-- The offset of word `i` of the block. -/
abbrev woff (i : Nat) : Nat := 8 * bufSlot + 4 * i

theorem inReg_ne : ∀ j < 4, inReg j ≠ sb ∧ inReg j ≠ .r0 ∧ inReg j ∈ written := by decide

theorem inReg_inj : ∀ a < 4, ∀ b < 4, inReg a = inReg b → a = b := by decide

theorem outReg_ne : ∀ j < 4, outReg j ≠ sb ∧ outReg j ≠ .r0 := by decide

theorem bufSlot_eq : bufSlot = 136 := rfl

theorem loadBlock_eq : loadBlock = (List.range 4).flatMap fun i =>
    [.li .r0 (woff i), .loadRev .w (inReg i) sb .r0] := by
  simp only [loadBlock, woff, inReg, List.range_succ, List.range_zero, List.flatMap_cons,
    List.flatMap_nil, List.nil_append, List.append_nil, List.cons_append, List.getD_cons_zero, List.getD_cons_succ]
  rfl

theorem storeBlock_eq : storeBlock = (List.range 4).flatMap fun i =>
    [.li .r0 (woff i), .storeRev .w (outReg i) sb .r0] := by
  simp only [storeBlock, woff, outReg, List.range_succ, List.range_zero, List.flatMap_cons,
    List.flatMap_nil, List.nil_append, List.append_nil, List.cons_append, List.getD_cons_zero, List.getD_cons_succ]
  rfl

theorem loads_run (s : State) (n : Nat) (hn : n ≤ 4)
    (hr : ∀ i < 4, InRegions (s.rd ++ s.wr) (s.gpr sb + BitVec.ofNat 64 (woff i)) 4) :
    ∃ t, runBlock isa ((List.range n).flatMap fun i =>
        [.li .r0 (woff i), .loadRev .w (inReg i) sb .r0]) s = some t ∧
      (∀ j < n, lo t (inReg j) = rev32 (s.mem.readW (s.gpr sb + BitVec.ofNat 64 (woff j)) 32)) ∧
      (∀ r, r ≠ .r0 → (∀ j < n, r ≠ inReg j) → t.gpr r = s.gpr r) ∧
      t.vpr = s.vpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.syms = s.syms := by
  induction n with
  | zero => exact ⟨s, rfl, fun _ h => absurd h (by omega_using []), fun _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨a, ae, aw, ag, av, am, ard, awr, asp, asy⟩ := ih (by omega_using [hn])
    obtain ab : a.gpr sb = s.gpr sb := ag _ (by decide) (fun j hj => (inReg_ne j (by omega_using [hn, hj])).1.symm)
    let b := a.write .r0 (BitVec.ofNat 64 (woff n))
    obtain bb : b.gpr sb + b.gpr .r0 = s.gpr sb + BitVec.ofNat 64 (woff n) := by
      rw [gpr_write_of_ne _ _ (by decide), gpr_write_self, ab]
    obtain br : InRegions (b.rd ++ b.wr) (b.gpr sb + b.gpr .r0) 4 := by
      rw [bb]; show InRegions (a.rd ++ a.wr) _ 4; rw [ard, awr]; exact hr n (by omega_using [hn])
    let c := b.write (inReg n) ((rev32 (b.mem.readW (b.gpr sb + b.gpr .r0) 32)).setWidth 64)
    obtain hw := inReg_ne n (by omega_using [hn])
    refine ⟨c, ?_, fun j hj => ?_, fun r h0 hr' => ?_, av, am, ard, awr, asp, asy⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        VG.Interleave.runBlock_append, ae, Option.bind_some, runBlock_cons,
        exec_li (by rw [woff, bufSlot_eq]; omega_using [hn]), runStep_some, runBlock_cons,
        exec_loadRev_w (by decide) br, runStep_some, runBlock_nil]
    · by_cases h : j = n
      · subst j
        rw [lo, show c.gpr (inReg n) = _ from gpr_write_self _ _ _, bb, lo32_ext]
        show rev32 (a.mem.readW _ 32) = _
        rw [am]
      · rw [lo, gpr_write_of_ne _ _ (fun e => h (inReg_inj j (by omega_using [hn, hj]) n (by omega_using [hn]) e)),
          gpr_write_of_ne _ _ (inReg_ne j (by omega_using [hn, hj])).2.1]
        exact aw j (by omega_using [hj, h])
    · rw [gpr_write_of_ne _ _ (hr' n (by omega_using [])), gpr_write_of_ne _ _ h0]
      exact ag r h0 fun j hj => hr' j (by omega_using [hj])

theorem frame_write_word (m : Mem) (p : Addr) (v : BitVec 32) : Frame [⟨p, 4⟩] m (m.writeW p v) := by
  intro x hx
  simp only [Mem.writeW, Mem.write]
  exact ite_eq_right (fun h => hx _ List.mem_cons_self h)

theorem stores_run (s : State) (n : Nat) (hn : n ≤ 4)
    (hw : ∀ i < 4, InRegions s.wr (s.gpr sb + BitVec.ofNat 64 (woff i)) 4) :
    ∃ t, runBlock isa ((List.range n).flatMap fun i =>
        [.li .r0 (woff i), .storeRev .w (outReg i) sb .r0]) s = some t ∧
      (∀ j < n, t.mem.readW (s.gpr sb + BitVec.ofNat 64 (woff j)) 32 = rev32 (lo s (outReg j))) ∧
      (∀ r, r ≠ .r0 → t.gpr r = s.gpr r) ∧
      Frame [⟨s.gpr sb + BitVec.ofNat 64 (8 * bufSlot), 16⟩] s.mem t.mem ∧
      t.vpr = s.vpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.sp = s.sp ∧ t.syms = s.syms := by
  induction n with
  | zero => exact ⟨s, rfl, fun _ h => absurd h (by omega_using []), fun _ _ => rfl, Frame.refl _ _, rfl, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨a, ae, aw, ag, af, av, ard, awr, asp, asy⟩ := ih (by omega_using [hn])
    obtain ab : a.gpr sb = s.gpr sb := ag _ (by decide)
    let b := a.write .r0 (BitVec.ofNat 64 (woff n))
    obtain bb : b.gpr sb + b.gpr .r0 = s.gpr sb + BitVec.ofNat 64 (woff n) := by
      rw [gpr_write_of_ne _ _ (by decide), gpr_write_self, ab]
    obtain br : InRegions b.wr (b.gpr sb + b.gpr .r0) 4 := by
      rw [bb]; show InRegions a.wr _ 4; rw [awr]; exact hw n (by omega_using [hn])
    obtain bv : b.gpr (outReg n) = s.gpr (outReg n) :=
      (gpr_write_of_ne _ _ (outReg_ne n (by omega_using [hn])).2).trans (ag _ (outReg_ne n (by omega_using [hn])).2)
    let m' := b.mem.writeW (s.gpr sb + BitVec.ofNat 64 (woff n)) (rev32 (lo s (outReg n)))
    let c : State := { b with mem := m' }
    obtain bf : Frame [⟨s.gpr sb + BitVec.ofNat 64 (woff n), 4⟩] a.mem c.mem := frame_write_word _ _ _
    refine ⟨c, ?_, fun j hj => ?_, fun r h0 => (gpr_write_of_ne _ _ h0).trans (ag r h0), ?_, av, ard, awr,
      asp, asy⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        VG.Interleave.runBlock_append, ae, Option.bind_some, runBlock_cons,
        exec_li (by rw [woff, bufSlot_eq]; omega_using [hn]), runStep_some, runBlock_cons,
        exec_storeRev_w (by decide) br, runStep_some, runBlock_nil, bb, bv]
    · by_cases h : j = n
      · subst j; exact Mem.readW_writeW_self32 _ _ _
      · rw [bf.readW (w := 32) (Region.contains_self _ _) (fun r hr => by
          simp only [List.mem_singleton] at hr; subst r
          exact VG.Offset.disjoint (s.gpr sb) (by rw [woff, woff, bufSlot_eq]; omega_using [h])
            (by rw [woff, bufSlot_eq]; omega_using [hn, hj]) (by rw [woff, bufSlot_eq]; omega_using [hn])) (by decide)]
        exact aw j (by omega_using [hj, h])
    · refine af.trans (bf.sub (fun r hr => ?_))
      simp only [List.mem_singleton] at hr; subst r
      refine ⟨_, List.mem_cons_self, ?_⟩
      rw [woff, ← VG.Offset.add_add (s.gpr sb) (8 * bufSlot) (4 * n)]
      exact VG.Offset.sub_base _ (by omega_using [hn] : 4 * n + 4 ≤ 16)

/-- The block of the stored words `z 0 … z 3`, big-endian. -/
theorem stored_bytes {m : Mem} {p : Addr} {z : Nat → BitVec 32}
    (h : ∀ i < 4, m.readW (p + BitVec.ofNat 64 (4 * i)) 32 = rev32 (z i)) :
    bytesAt m p 16 = (Vector.ofFn fun i : Fin 16 => (z (i.val / 4) >>> (8 * (3 - i.val % 4))).setWidth 8).toList := by
  apply List.ext_getElem (by simp [bytesAt])
  intro i hi _
  obtain hi16 : i < 16 := by simpa [bytesAt] using hi
  simp only [bytesAt, List.getElem_map, List.getElem_range, Vector.getElem_toList, Vector.getElem_ofFn]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain b := Mem.readW_byte m (p + BitVec.ofNat 64 (4 * (i / 4))) (i := i % 4) (by omega_using [])
  rw [VG.Offset.add_add, show 4 * (i / 4) + i % 4 = i by omega_using [], h (i / 4) (by omega_using [hi16])] at b
  rw [b, BitVec.getLsbD_extractLsb']
  simp only [hj, decide_true, Bool.true_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  change (byteRev32 (z (i / 4))).getLsbD (8 * (i % 4) + j) = _
  rw [byteRev32_getLsbD _ (by omega_using [hj])]
  congr 1; omega_using [hj]

/-! ## The core -/

open VG.Proof.Seed.PPC64LE.Mode (KeyArgs Ready keyR)

theorem kept_ne : ∀ r ∈ kept, r ∉ written ∧ r ≠ .r11 ∧ r ≠ .r10 ∧ r ≠ .r12 ∧ r ≠ .r0 ∧ r ≠ sb := by decide

theorem kept_ne' : ∀ r ∈ kept, r ≠ .r9 ∧ r ∉ linkRegs := by decide

theorem dirCipher_bytes (dir : Direction) (k : Spec.Seed.Schedule) (m : Mem) (p : Addr) :
    Proof.Seed.dirCipher dir k (bytesAt m p 16) =
      (Spec.Seed.crypt (fun j => Spec.Seed.roundKey k (keyIdx dir j)) (Spec.Seed.blockAt m p)).toList := by
  obtain e : (Vector.ofFn fun i : Fin 16 => (Spec.Seed.blockAt m p).toList.getD i.val 0) = Spec.Seed.blockAt m p := by
    apply Vector.ext; intro i hi; simp
  cases dir <;> simp only [Proof.Seed.dirCipher, Spec.Seed.cipher, Spec.Seed.invCipher, Proof.Seed.bytesAt_eq, e,
    Spec.Seed.encryptBlock, Spec.Seed.decryptBlock, keyIdx]

/-- The core's code after its tables' address, in the direction `dir`, on the
first block of the buffer at `B`, from the key pointer at the first round's
key of the schedule `k` at `K` and the step in `r9`: it leaves the key pointer
at the last round's key. -/
theorem cryptRest_ok (dir : Direction) {g : Nat} {s : State} {B K : Addr} {k : Spec.Seed.Schedule}
    (hB : s.gpr sb = B) (hs : ScrIn s B (bufSlot + 2 * g + 6)) (hsched : Spec.Seed.scheduleAt s.mem K = k)
    (hin : (⟨K, 128⟩ : Region) ∈ s.rd) (h3 : s.gpr .r3 = K + BitVec.ofNat 64 (8 * keyIdx dir 0))
    (h11 : s.gpr .r9 = stepV dir) (h10 : s.gpr .r10 = s.syms tableSym) :
    WP isa (.block (loadTables ++ loadBlock ++ rounds ++ storeBlock)) s fun t => t.gpr sb = B ∧
      (∀ r ∈ kept, r ≠ .r3 → t.gpr r = s.gpr r) ∧ t.gpr .r3 = K + BitVec.ofNat 64 (8 * keyIdx dir 15) ∧
      Frame [⟨B, 8 * (bufSlot + 2)⟩] s.mem t.mem ∧
      bytesAt t.mem (B + BitVec.ofNat 64 (8 * bufSlot)) 16 =
        Proof.Seed.dirCipher dir k (bytesAt s.mem (B + BitVec.ofNat 64 (8 * bufSlot)) 16) ∧
      t.rd = s.rd ∧ t.wr = s.wr := by
  have hwr : (⟨B, 8 * (bufSlot + 2 * g + 6)⟩ : Region) ∈ s.wr := hs.wr
  rw [WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  obtain ⟨a, ae, ac, ag, am, ard, awr, _, _⟩ := loadTables_run s h10
  refine WP.of_runBlock ⟨a, ae, ?_⟩
  obtain ab : a.gpr sb = B := (ag _ (by decide) (by decide)).trans hB
  obtain ar : ∀ i < 4, InRegions (a.rd ++ a.wr) (a.gpr sb + BitVec.ofNat 64 (woff i)) 4 := fun i hi => by
    rw [ard, awr, ab]
    exact ⟨_, List.mem_append_right _ hwr, VG.Offset.contains_base B
      (by rw [woff, bufSlot_eq]; omega_using [hi]) (by rw [woff, bufSlot_eq]; omega_using [hi])⟩
  obtain ⟨b, be, bw, bg, bv, bm, brd, bwr, _, _⟩ := loads_run a 4 (by decide) ar
  obtain be' : runBlock isa loadBlock a = some b := by rw [loadBlock_eq]; exact be
  refine WP.of_runBlock ⟨b, be', ?_⟩
  obtain bnot : ∀ r, r ≠ .r0 → r ∉ written → b.gpr r = a.gpr r := fun r h0 hw =>
    bg r h0 fun j hj he => hw (he ▸ (inReg_ne j hj).2.2)
  obtain bc : Consts b := ac.of_eq (fun v _ _ => by rw [bv]) (bnot _ (by decide) (by decide))
  obtain b3 : b.gpr .r3 = s.gpr .r3 := by
    rw [bnot _ (by decide) (by decide), ag _ (by decide) (by decide)]
  obtain b11 : b.gpr .r9 = s.gpr .r9 := by
    rw [bnot _ (by decide) (by decide), ag _ (by decide) (by decide)]
  obtain bmem : b.mem = s.mem := bm.trans am
  obtain bk : KeyIn K b := fun i hi => by
    rw [brd, ard]
    exact ⟨_, List.mem_append_left _ hin, VG.Offset.contains_base _ (by omega_using [hi]) (by omega_using [hi])⟩
  obtain ⟨d, de, dq, _, d3, dg, dk⟩ := rounds_run dir b 16 (by decide) bc bk (b3.trans h3) (b11.trans h11)
  refine WP.of_runBlock ⟨d, de, ?_⟩
  obtain dbase : d.gpr sb = B := by
    rw [dg _ (by decide) (by decide), bnot _ (by decide) (by decide), ab]
  obtain dmem : d.mem = s.mem := dk.mem.trans bmem
  let A := B + BitVec.ofNat 64 (8 * bufSlot)
  obtain initial : regQ b 0 = Proof.Seed.decodeQ (Spec.Seed.blockAt s.mem A) := by
    rw [Proof.Seed.decodeQ_blockAt]
    obtain w : ∀ i < 4, lo b (inReg i) = byteRev32 (s.mem.readW (A + BitVec.ofNat 64 (4 * i)) 32) := fun i hi => by
      rw [bw i hi, am, ab, woff, ← VG.Offset.add_add B (8 * bufSlot) (4 * i)]; rfl
    simp only [regQ, Nat.zero_mod, ite_true]
    rw [show lo b .r4 = lo b (inReg 0) from rfl, show lo b .r6 = lo b (inReg 1) from rfl,
      show lo b .r7 = lo b (inReg 2) from rfl, show lo b .r8 = lo b (inReg 3) from rfl, w 0 (by decide),
      w 1 (by decide), w 2 (by decide), w 3 (by decide)]
  obtain hkey : ∀ j < 16, keyAt b.mem K (keyIdx dir j) = Spec.Seed.roundKey k (keyIdx dir j) := fun j hj => by
    rw [keyAt, ← hsched, Proof.Seed.roundKey_readW _ _ (keyIdx_lt dir hj), bmem,
      show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, VG.Offset.add_add]
  let q := Proof.Seed.roundsN (fun j => Spec.Seed.roundKey k (keyIdx dir j)) 16
    (Proof.Seed.decodeQ (Spec.Seed.blockAt s.mem A))
  obtain dq' : regQ d 16 = q := by
    rw [dq, initial]; exact Proof.Seed.roundsN_congr 16 _ hkey
  obtain dr : ∀ i < 4, InRegions d.wr (d.gpr sb + BitVec.ofNat 64 (woff i)) 4 := fun i hi => by
    rw [dk.wr, bwr, awr, dbase]
    exact ⟨_, hwr, VG.Offset.contains_base B
      (by rw [woff, bufSlot_eq]; omega_using [hi]) (by rw [woff, bufSlot_eq]; omega_using [hi])⟩
  obtain ⟨e, ee, ew, eg, ef, _, erd, ewr, _, _⟩ := stores_run d 4 (by decide) dr
  obtain ee' : runBlock isa storeBlock d = some e := by rw [storeBlock_eq]; exact ee
  refine WP.of_runBlock ⟨e, ee', ?_⟩
  obtain keptE : ∀ r ∈ kept, r ≠ .r3 → e.gpr r = s.gpr r := fun r hr h3' => by
    obtain h := kept_ne r hr
    rw [eg r h.2.2.2.2.1, dg r h.1 h3', bnot r h.2.2.2.2.1 h.1, ag r h.2.1 h.2.2.2.1]
  obtain frame : Frame [⟨B, 8 * (bufSlot + 2)⟩] s.mem e.mem := by
    rw [← dmem]
    refine ef.sub fun r hr => ?_
    simp only [List.mem_singleton] at hr; subst r
    refine ⟨_, List.mem_cons_self, ?_⟩
    rw [dbase]
    exact VG.Offset.sub_base B (by show 8 * bufSlot + 16 ≤ 8 * (bufSlot + 2); omega_using [])
  obtain hq : q = (lo d .r4, lo d .r6, lo d .r7, lo d .r8) := by rw [← dq']; rfl
  obtain output : bytesAt e.mem A 16 = (Proof.Seed.encodeSwapped q).toList := by
    rw [stored_bytes (z := fun i => lo d (outReg i)) fun i hi => by
      rw [VG.Offset.add_add, ← dbase, show 8 * bufSlot + 4 * i = woff i from rfl, ew i hi], hq]
    congr 1
  refine ⟨(eg _ (by decide)).trans dbase, keptE, (eg _ (by decide)).trans d3, frame, ?_, ?_, ?_⟩
  · rw [output, dirCipher_bytes, Proof.Seed.crypt_eq]
  · rw [erd, dk.rd, brd, ard]
  · rw [ewr, dk.wr, bwr, awr]

/-- The core's code writes the link register only around `adrSym`. -/
theorem body_lrSafe : lrSafe body = true := by
  have hg : ∀ x, ((gFn x).all fun i => !i.writesLr) = true := fun x => by
    simp [gFn, nibbles, Instr.writesLr]
  have ha : ∀ adv, ((advance adv).all fun i => !i.writesLr) = true := fun adv => by
    cases adv <;> simp [advance, Instr.writesLr]
  have hr : ∀ j, ((round j).all fun i => !i.writesLr) = true := fun j => by
    unfold round fRound; split <;> simp only [List.all_append, List.all_cons, List.all_nil, hg, ha] <;>
      simp [Instr.writesLr]
  have ht : lrSafeBlock tableAddr = true := by decide
  unfold body
  simp only [lrSafe, ht, Bool.true_and]
  refine lrSafeBlock_of_all ?_
  simp only [rounds, List.all_append, List.all_flatMap, hr]
  simp [loadTables, loadBlock, storeBlock, Instr.writesLr]

/-- The core's code, from any state: its tables' address, then the rest; it
keeps the link register. -/
theorem body_ok (dir : Direction) {g : Nat} {s : State} {B K : Addr} {k : Spec.Seed.Schedule}
    (hB : s.gpr sb = B) (hs : ScrIn s B (bufSlot + 2 * g + 6)) (hsched : Spec.Seed.scheduleAt s.mem K = k)
    (hin : (⟨K, 128⟩ : Region) ∈ s.rd) (h3 : s.gpr .r3 = K + BitVec.ofNat 64 (8 * keyIdx dir 0))
    (h11 : s.gpr .r9 = stepV dir) :
    WP isa body s fun t => t.lr = s.lr ∧ (t.gpr sb = B ∧ (∀ r ∈ kept, r ≠ .r3 → t.gpr r = s.gpr r) ∧
      t.gpr .r3 = K + BitVec.ofNat 64 (8 * keyIdx dir 15) ∧ Frame [⟨B, 8 * (bufSlot + 2)⟩] s.mem t.mem ∧
      bytesAt t.mem (B + BitVec.ofNat 64 (8 * bufSlot)) 16 =
        Proof.Seed.dirCipher dir k (bytesAt s.mem (B + BitVec.ofNat 64 (8 * bufSlot)) 16) ∧
      t.rd = s.rd ∧ t.wr = s.wr) := by
  refine WP.keepLr body_lrSafe ?_
  let a₁ := s.write .r0 s.lr
  let a₂ : State := { a₁.write .r10 (a₁.syms tableSym) with lr := a₁.unknowns 0, unknowns := fun n => a₁.unknowns (n + 1) }
  let a : State := { a₂ with lr := a₂.gpr .r0 }
  refine WP.seq (WP.of_runBlock ⟨a, by
    rw [tableAddr, runBlock_cons, exec_mflr, runStep_some, runBlock_cons]
    simp only [exec, ne_eq, show ¬(Reg.r10 = .r0) by decide, not_false_eq_true, ↓reduceIte]
    rw [runStep_some, runBlock_cons, exec_mtlr, runStep_some, runBlock_nil], ?_⟩)
  obtain ag : ∀ r, r ≠ .r0 → r ≠ .r10 → a.gpr r = s.gpr r := fun r h0 h10 => by
    show (a₁.write .r10 _).gpr r = _
    rw [gpr_write_of_ne _ _ h10]; exact gpr_write_of_ne _ _ h0
  obtain a10 : a.gpr .r10 = a.syms tableSym := by
    show (a₁.write .r10 (a₁.syms tableSym)).gpr .r10 = s.syms tableSym; exact gpr_write_self _ _ _
  obtain am : a.mem = s.mem := rfl
  refine WP.mono (cryptRest_ok dir (K := K) (k := k) (by rw [ag _ (by decide) (by decide)]; exact hB) ⟨hs.wr, hs.fit⟩
      (by rw [am]; exact hsched) hin (by rw [ag _ (by decide) (by decide)]; exact h3)
      (by rw [ag _ (by decide) (by decide)]; exact h11) a10)
    fun t ⟨tb, tk, t3, tf, to, trd, twr⟩ => ⟨tb, fun r hr h3' => ?_, t3, by rw [← am]; exact tf,
      by rw [← am]; exact to, trd, twr⟩
  obtain h := kept_ne r hr
  rw [tk r hr h3', ag r h.2.2.2.2.1 h.2.2.1]

/-- Before the call: the key pointer at the first round's key, the step in `r9`. -/
theorem head_run (dir : Direction) (s : State) : ∃ s1, runBlock isa (stepHead dir) s = some s1 ∧
    s1.gpr .r3 = s.gpr .r3 + BitVec.ofNat 64 (8 * keyIdx dir 0) ∧ s1.gpr .r9 = stepV dir ∧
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

/-- After the call: the schedule back to `r3` from the last round's key. -/
theorem tail_wp (dir : Direction) {t : State} {K : Addr} (h3 : t.gpr .r3 = K + BitVec.ofNat 64 (8 * keyIdx dir 15))
    {Q : State → Prop} (hQ : ∀ u, u.gpr .r3 = K → (∀ r, r ≠ .r3 → u.gpr r = t.gpr r) → u.mem = t.mem →
      u.rd = t.rd → u.wr = t.wr → Q u) :
    WP isa (.block (stepTail dir)) t Q := by
  cases dir
  · exact wp_subi (by decide) (by decide) fun u hu =>
      wp_nil (hQ u (by rw [hu.gpr, h3]; exact BitVec.add_sub_cancel _ _) hu.other hu.mem hu.rd hu.wr)
  · exact wp_nil (hQ t (by rw [h3]; exact BitVec.add_zero _) (fun _ _ => rfl) rfl rfl rfl)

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
with a scratch buffer of 144 words (174 for CBC and CFB decryption) (`Proof.Seed.cbcEncChainedScratchContract`,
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

theorem cbcEncryptChained_correct (s : State) (hs : (modeContract 144 cbcEncPost).pre s) :
    ∃ t s', Exec isa cbcEncryptChained s t s' ∧ abiPreserved s s' ∧ (modeContract 144 cbcEncPost).post s s' :=
  WP.mono (Proof.Modes.PPC64LE.cbcEncChained_wp (Serial.coreSpec .encrypt)
    (seqPre_of (Serial.core .encrypt) rfl rfl (Serial.coreSpec .encrypt).layout (M := Mode.cbcEncChained 4) rfl hs)
    (keyArgs_of (Serial.core .encrypt) rfl (M := Mode.cbcEncChained 4) rfl hs))
    fun _ ⟨h1, h2, h3⟩ => by simp only [cipher_ser] at h2 h3; exact ⟨h1, h2, h3⟩

theorem cbcDecryptChained_correct (s : State) (hs : (modeContract 174 cbcDecPost).pre s) :
    ∃ t s', Exec isa cbcDecryptChained s t s' ∧ abiPreserved s s' ∧ (modeContract 174 cbcDecPost).post s s' :=
  WP.mono (Proof.Modes.PPC64LE.cbcDecWideWith_wp (wideCoreSpec .decrypt) (Serial.oneOk .decrypt) (lg := 4)
    (by decide) (by decide) (by decide)
    (seqPre_of (core .decrypt 16) rfl rfl (wideCoreSpec .decrypt).layout (M := Mode.cbcDecChained 4) rfl hs)
    (keyArgs_of (core .decrypt 16) rfl (M := Mode.cbcDecChained 4) rfl hs))
    fun _ ⟨h1, h2, h3, _⟩ => by simp only [cipher_dec] at h2 h3; exact ⟨h1, h2, h3⟩

theorem ofb_correct (s : State) (hs : (modeContract 144 ofbPost).pre s) :
    ∃ t s', Exec isa ofb s t s' ∧ abiPreserved s s' ∧ (modeContract 144 ofbPost).post s s' :=
  WP.mono (Proof.Modes.PPC64LE.ofb_wp (Serial.coreSpec .encrypt)
    (seqPre_of (Serial.core .encrypt) rfl rfl (Serial.coreSpec .encrypt).layout (M := Mode.ofb 4) rfl hs)
    (keyArgs_of (Serial.core .encrypt) rfl (M := Mode.ofb 4) rfl hs))
    fun _ ⟨h1, h2, h3⟩ => by simp only [cipher_ser] at h2 h3; exact ⟨h1, h2, h3⟩

theorem cfbEncrypt_correct (s : State) (hs : (modeContract 144 cfbEncPost).pre s) :
    ∃ t s', Exec isa cfbEncrypt s t s' ∧ abiPreserved s s' ∧ (modeContract 144 cfbEncPost).post s s' :=
  WP.mono (Proof.Modes.PPC64LE.cfbEnc_wp (Serial.coreSpec .encrypt)
    (seqPre_of (Serial.core .encrypt) rfl rfl (Serial.coreSpec .encrypt).layout (M := Mode.cfbEnc 4) rfl hs)
    (keyArgs_of (Serial.core .encrypt) rfl (M := Mode.cfbEnc 4) rfl hs))
    fun _ ⟨h1, h2, h3⟩ => by simp only [cipher_ser] at h2 h3; exact ⟨h1, h2, h3⟩

theorem cfbDecrypt_correct (s : State) (hs : (modeContract 174 cfbDecPost).pre s) :
    ∃ t s', Exec isa cfbDecrypt s t s' ∧ abiPreserved s s' ∧ (modeContract 174 cfbDecPost).post s s' :=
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
  wr := [⟨0x2000, 16⟩, ⟨0x3000, 0⟩, ⟨0x4000, 1152⟩]

/-- `modeSat`, with the working space of sixteen blocks' core. -/
def modeSatW : State := { modeSat with wr := [⟨0x2000, 16⟩, ⟨0x3000, 0⟩, ⟨0x4000, 1392⟩] }

theorem modePub_iff (s₁ s₂ : State) : modePub s₁ s₂ ↔
    s₁.sp = s₂.sp ∧ s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.gpr .r4 = s₂.gpr .r4 ∧ s₁.gpr .r5 = s₂.gpr .r5 ∧
      s₁.gpr .r6 = s₂.gpr .r6 ∧ s₁.gpr .r7 = s₂.gpr .r7 := by
  simp [modePub]

theorem cbcEncryptChained_verified :
    Verified target cbcEncryptChained (Proof.Seed.cbcEncChainedScratchContract abi 144) := by
  refine Verified.of_correct cbcEncryptChained_correct cbcEncryptChained_constantTime ?_
  sig_implies [Proof.Seed.cbcEncChainedScratchContract, Proof.Seed.cbcChainedScratchSig,
    Spec.Seed.cbcChainedSig, Proof.Seed.cbcEncChainedPost, abi, argRegs, modeContract, cbcEncPost,
    modePub_iff] [modeSat] using modeSat

theorem cbcDecryptChained_verified :
    Verified target cbcDecryptChained (Proof.Seed.cbcDecChainedScratchContract abi 174) := by
  refine Verified.of_correct cbcDecryptChained_correct cbcDecryptChained_constantTime ?_
  sig_implies [Proof.Seed.cbcDecChainedScratchContract, Proof.Seed.cbcChainedScratchSig,
    Spec.Seed.cbcChainedSig, Proof.Seed.cbcDecChainedPost, abi, argRegs, modeContract, cbcDecPost,
    modePub_iff] [modeSatW, modeSat] using modeSatW

theorem ofb_verified :
    Verified target ofb (Proof.Seed.fbScratchContract abi 144 Proof.Seed.ofbPost) := by
  refine Verified.of_correct ofb_correct ofb_constantTime ?_
  sig_implies [Proof.Seed.fbScratchContract, Proof.Seed.fbScratchSig, Spec.Seed.ofbSig,
    Proof.Seed.ofbPost, abi, argRegs, modeContract, ofbPost, modePub_iff] [modeSat] using modeSat

theorem cfbEncrypt_verified :
    Verified target cfbEncrypt (Proof.Seed.fbScratchContract abi 144 Proof.Seed.cfbEncPost) := by
  refine Verified.of_correct cfbEncrypt_correct cfbEncrypt_constantTime ?_
  sig_implies [Proof.Seed.fbScratchContract, Proof.Seed.fbScratchSig, Spec.Seed.ofbSig,
    Proof.Seed.cfbEncPost, abi, argRegs, modeContract, cfbEncPost, modePub_iff] [modeSat] using modeSat

theorem cfbDecrypt_verified :
    Verified target cfbDecrypt (Proof.Seed.fbScratchContract abi 174 Proof.Seed.cfbDecPost) := by
  refine Verified.of_correct cfbDecrypt_correct cfbDecrypt_constantTime ?_
  sig_implies [Proof.Seed.fbScratchContract, Proof.Seed.fbScratchSig, Spec.Seed.ofbSig,
    Proof.Seed.cfbDecPost, abi, argRegs, modeContract, cfbDecPost, modePub_iff] [modeSatW, modeSat] using modeSatW

end VG.Proof.Seed.PPC64LE.Modes
