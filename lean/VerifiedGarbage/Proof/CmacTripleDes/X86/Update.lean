module

public import VerifiedGarbage.Proof.MdStream.X86.Common
public import VerifiedGarbage.Proof.Framework.X86.Spill
public import VerifiedGarbage.Impl.CmacTripleDes.X86
import VerifiedGarbage.Proof.Framework.X86.KeepFp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.CmacTripleDes.X86.RoundLit
import VerifiedGarbage.Proof.TripleDes.SboxTables
import VerifiedGarbage.Proof.Cmac.Frame
public import VerifiedGarbage.Proof.CmacTripleDes.X86.Block
public import VerifiedGarbage.Proof.CmacTripleDes.X86.Contract
public import VerifiedGarbage.Proof.Framework.Bswap
import VerifiedGarbage.Proof.CmacTripleDes.Words
import VerifiedGarbage.Proof.Cmac.Spec
public import VerifiedGarbage.Proof.Framework.X86.CallWith
import VerifiedGarbage.Proof.Rc2.X86.Cbc.CallFrame
import VerifiedGarbage.Proof.TripleDes.X86.RestoredOutput
import VerifiedGarbage.Proof.TripleDes.Schedule
import VerifiedGarbage.Proof.TripleDes.Bytes
import VerifiedGarbage.Proof.TripleDes.X86.FunctionsLit
import VerifiedGarbage.Proof.Framework.X86.Wp
import VerifiedGarbage.Proof.Framework.X86.Inline
import VerifiedGarbage.Proof.Framework.Covers

/-! ### `CmacTripleDes.X86.Save`, which only this module used -/

section

/-!
# TDEA-CMAC on x86: saving and restoring the registers, and the arguments

Untrusted: everything here is checked by Lean. Each function saves our
caller's `ebx`, `esi`, `edi` and `ebp` to bytes `[84, 100)` of the scratch
buffer through `eax` (`save`, a `Spill.saveCode`), and restores them from
there through `eax`, reloaded from the scratch buffer's stack argument
(`restore`). It loads its arguments from the stack (`wp_arg`).
-/

@[expose] public section

namespace VG.Proof.CmacTripleDes.X86

open VG VG.X86 VG.Impl.CmacTripleDes.X86
open VG.Proof.MdStream.X86 (Upd wp_movm)

theorem ea_at' (s : State) (b : Reg) (d : Nat) : s.ea (at_ b d) = addr (s.gpr b) d := rfl

section
variable {is : List Instr} {s : State} {Q : State → Prop}

/-- `xor d, [b + o]`. -/
theorem wp_xorma {d b : Reg} {o : Nat} {a : Addr} (ha : addr (s.gpr b) o = a) (hin : InRegions (s.rd ++ s.wr) a 4)
    (k : ∀ s', Upd s s' d (s.gpr d ^^^ s.mem.readW a 32) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .xor d (.mem (at_ b o)) :: is)) s Q := by
  subst ha
  exact Wp.wp_xorm rfl hin fun s' u => k s' ⟨u.gpr, u.other, u.mem, u.rd, u.wr⟩

/-- `mov d, [esp + 4 + 4 i]`, the stack argument `i` of the entry state `s₀`. -/
theorem wp_arg {d : Reg} {o : Nat} {s₀ : State} (i : Nat) (ho : o = 4 + 4 * i) (hesp : s.gpr .esp = s₀.gpr .esp)
    (hin : InRegions (s.rd ++ s.wr) (argAddr s₀ i) 4) (hv : s.mem.readW (argAddr s₀ i) 32 = arg s₀ i)
    (k : ∀ s', Upd s s' d (arg s₀ i) → WP isa (.block is) s' Q) :
    WP isa (.block (.mov d (.mem (at_ .esp o)) :: is)) s Q :=
  wp_movm (by rw [ea_at', hesp, ho]; rfl) hin fun s' u => k s' (hv ▸ u)

end

/-! ## Saving -/

theorem saved_fits : Spill.Fits 100 saved := by decide

theorem saved_bound : ∀ p ∈ saved, 84 ≤ p.2 ∧ p.2 + 4 ≤ 100 := by decide

theorem saved_ne_eax : ∀ p ∈ saved, p.1 ≠ .eax := by decide

/-- A scratch buffer of at least 100 bytes holds the slots. -/
theorem fits_of {S : BitVec 32} {n : Nat} (h : S.toNat + n ≤ 2 ^ 32) (hn : 100 ≤ n) : S.toNat + 100 ≤ 2 ^ 32 := by
  omega_using [h, hn]

/-- The memory after saving the registers to the scratch buffer at `S`. -/
def savedMem (s₀ : State) (S : BitVec 32) : Mem :=
  Spill.saveMem s₀.mem (S.setWidth 64 + BitVec.ofNat 64 ·) s₀.gpr saved

theorem savedMem_frame (s₀ : State) (S : BitVec 32) :
    Frame [⟨S.setWidth 64 + BitVec.ofNat 64 84, 16⟩] s₀.mem (savedMem s₀ S) :=
  Spill.saveMem_frame List.mem_cons_self _ _ _ _ fun p hp => by
    obtain h := saved_bound p hp
    rw [show S.setWidth 64 + BitVec.ofNat 64 p.2 = S.setWidth 64 + BitVec.ofNat 64 84 + BitVec.ofNat 64 (p.2 - 84)
      from (Offset.add_add_eq _ (by omega_using [h])).symm]
    exact Offset.contains_base _ (by omega_using [h]) (by omega_using [h])

/-- Slots unchanged since the registers were saved hold the registers of `s₀`. -/
theorem saved_of {s₀ : State} {S : BitVec 32} {m : Mem}
    (hm : ∀ d, 84 ≤ d → d + 4 ≤ 100 →
      m.readW (S.setWidth 64 + BitVec.ofNat 64 d) 32 = (savedMem s₀ S).readW (S.setWidth 64 + BitVec.ofNat 64 d) 32) :
    Spill.Saved m (S.setWidth 64 + BitVec.ofNat 64 ·) s₀.gpr saved := fun p hp =>
  have h := saved_bound p hp
  (hm _ h.1 h.2).trans (Spill.saveMem_saved_ofNat _ _ _ saved_fits (by decide) p hp)

/-! ## Restoring -/

/-- What `restore` leaves: the registers of `saved` as `g` gives them, the
stack pointer and the memory kept. -/
def Reloaded (s s' : State) (g : Reg → BitVec 32) : Prop :=
  ∃ s₁, s₁.gpr .esp = s.gpr .esp ∧ s₁.mem = s.mem ∧ Spill.Restored s₁ s' g saved

theorem Reloaded.mem {s s' : State} {g : Reg → BitVec 32} (h : Reloaded s s' g) : s'.mem = s.mem :=
  let ⟨_, _, m, r⟩ := h; r.mem.trans m

theorem restore_eq (d : Nat) : restore d = .mov .eax (stk d) :: (Spill.restoreCode .eax saved ++ []) := rfl

/-- `restore` from the scratch buffer, the stack argument `i` of the entry
state `s₀`, whose slots hold `g`. -/
theorem restore_ok {s₀ s : State} {i : Nat} {g : Reg → BitVec 32}
    (hesp : s.gpr .esp = s₀.gpr .esp) (hin : InRegions (s.rd ++ s.wr) (argAddr s₀ i) 4)
    (hv : s.mem.readW (argAddr s₀ i) 32 = arg s₀ i) (hS : (arg s₀ i).toNat + 100 ≤ 2 ^ 32)
    (hr : ∀ d, 84 ≤ d → d + 4 ≤ 100 → InRegions (s.rd ++ s.wr) ((arg s₀ i).setWidth 64 + BitVec.ofNat 64 d) 4)
    (hs : Spill.Saved s.mem ((arg s₀ i).setWidth 64 + BitVec.ofNat 64 ·) g saved) :
    WP isa (.block (restore (4 + 4 * i))) s fun s' => Reloaded s s' g := by
  rw [restore_eq]
  refine wp_arg (s₀ := s₀) i rfl hesp hin hv fun s₁ u₁ => ?_
  refine Spill.restore_ofNat_ok saved saved_fits (by rw [u₁.gpr]; exact hS) saved_ne_eax (fun p hp => ?_)
    (by rw [u₁.gpr, u₁.mem]; exact hs) fun s₂ r₂ =>
      WP.block_nil ⟨s₁, by rw [u₁.other _ (by decide)], u₁.mem, r₂⟩
  obtain h := saved_bound p hp
  rw [u₁.gpr, u₁.rd, u₁.wr]; exact hr _ h.1 h.2

/-- The registers restored from slots holding those of `s₀`, with the stack
pointer and the return address kept. -/
theorem restored {s₀ s s' : State} (h : Reloaded s s' s₀.gpr) (hsp : s.gpr .esp = s₀.gpr .esp)
    (hret : s'.mem.readW ((s₀.gpr .esp).setWidth 64) 32 = s₀.mem.readW ((s₀.gpr .esp).setWidth 64) 32)
    (hbp : s'.gpr .ebp = s₀.gpr .ebp) : abiPreserved s₀ s' :=
  let ⟨_, e, _, r⟩ := h
  ⟨r.abiFp (by decide) (by decide) (e.trans hsp) hbp, hret⟩

end VG.Proof.CmacTripleDes.X86

end

end


/-! ### The block function's call -/

section

/-!
# TDEA-CMAC on x86: the call of `vg_triple_des_encrypt_block`

`blockCall` calls Triple DES's encryption block function
(`Impl.TripleDes.X86.encryptBlock`) on 8 bytes in place. That function
writes only bytes `[0, 84)` (CMAC's block's words, `Proof.CmacTripleDes.X86.block_ok`)
and `[128, 144)` (our caller's registers) of its working space: `blockContractS`
is its contract with those two regions alone writable, so that what the
functions keep in their scratch buffer between them (their caller's registers)
survives the call.
-/

@[expose] public section

namespace VG.Proof.CmacTripleDes.X86

open VG VG.X86 VG.X86.Wp VG.Impl.TripleDes.X86
open VG.Proof.TripleDes.X86 (decodeBlock_readW blockAt_writeW bswapPair writeW_pair)

/-- The 8 bytes at `p`, as a Triple DES block. -/
theorem bytesAt8 (m : Mem) (p : Addr) : Spec.Aes.bytesAt m p 8 = (Spec.TripleDes.blockAt m p).toList := by
  apply List.ext_getElem (by simp [Spec.Aes.bytesAt])
  intro i h₁ h₂
  simp [Spec.Aes.bytesAt, Spec.TripleDes.blockAt]

/-- The working space's words the block function writes: its first 84
bytes, and the 16 at 128. -/
abbrev wLo (w : BitVec 32) : Region := ⟨w.setWidth 64, 84⟩
abbrev wHi (w : BitVec 32) : Region := ⟨w.setWidth 64 + BitVec.ofNat 64 128, 16⟩

/-- The encryption block function's contract with only the parts of its
working space it writes writable: the schedule, the block and the working
space as stack arguments. -/
def blockContractS : Contract isa where
  pre s :=
    let key : Region := ⟨(arg s 0).setWidth 64, 384⟩
    let data : Region := ⟨(arg s 1).setWidth 64, 8⟩
    let args : Region := ⟨argAddr s 0, 12⟩
    let ret : Region := ⟨(s.gpr .esp).setWidth 64, 4⟩
    s.rd = [key, args] ∧ s.wr = [data, wLo (arg s 2), wHi (arg s 2)] ∧ key.Disjoint (wLo (arg s 2)) ∧
      key.Disjoint (wHi (arg s 2)) ∧ data.Disjoint (wLo (arg s 2)) ∧ data.Disjoint (wHi (arg s 2)) ∧ args.Disjoint data ∧
      args.Disjoint (wLo (arg s 2)) ∧ args.Disjoint (wHi (arg s 2)) ∧ ret.Disjoint data ∧
      ret.Disjoint (wLo (arg s 2)) ∧ ret.Disjoint (wHi (arg s 2)) ∧
      (arg s 0).toNat + 384 ≤ 2 ^ 32 ∧ (arg s 1).toNat + 8 ≤ 2 ^ 32 ∧
      (arg s 2).toNat + 144 ≤ 2 ^ 32 ∧ (s.gpr .esp).toNat + 16 ≤ 2 ^ 32
  post s s' := Spec.TripleDes.blockAt s'.mem ((arg s 1).setWidth 64) =
    Spec.TripleDes.encryptBlock (Spec.TripleDes.scheduleAt s.mem ((arg s 0).setWidth 64))
      (Spec.TripleDes.blockAt s.mem ((arg s 1).setWidth 64))
  pub s₁ s₂ := s₁.gpr .esp = s₂.gpr .esp ∧ ∀ i < 3, arg s₁ i = arg s₂ i

private theorem encHead_eqS : encSave ++ encLoad =
    ([.mov .eax (.mem ⟨.esp, 12⟩), .store ⟨.eax, 132⟩ .ebx,
      .store ⟨.eax, 136⟩ .esi, .store ⟨.eax, 140⟩ .edi, .mov .esi (.reg .eax),
      .mov .ecx (.mem ⟨.esp, 8⟩), .mov .eax (.mem ⟨.ecx, 0⟩), .mov .edx (.mem ⟨.ecx, 4⟩),
      .bswap .eax, .bswap .edx, .mov .edi (.mem ⟨.esp, 4⟩)] : List Instr) := rfl

private theorem encStore_eqS : encStore =
    ([.bswap .eax, .bswap .edx, .mov .ecx (.reg .esi), .mov .ebx (.mem ⟨.ecx, 132⟩),
      .mov .esi (.mem ⟨.ecx, 136⟩), .mov .edi (.mem ⟨.ecx, 140⟩),
      .mov .ecx (.mem ⟨.esp, 8⟩), .store ⟨.ecx, 0⟩ .eax, .store ⟨.ecx, 4⟩ .edx] : List Instr) := rfl

/-- `vg_triple_des_encrypt_block` meets `blockContractS`. -/
theorem encBlockS_correct (s : State) (hs : blockContractS.pre s) :
    WP isa encryptBlock s (fun s' => abiPreserved s s' ∧ blockContractS.post s s') := by
  obtain ⟨hrd, hwr, keySep, keyHi, dataLo, dataHi, argsData, argsLo, argsHi, retData, retLo, retHi, keyFit,
    dataFit, scratchFit, spFit⟩ := hs
  -- The arguments' words, the working space's and the block's.
  obtain argC : ∀ i < 3, (⟨argAddr s 0, 12⟩ : Region).Contains (addr (s.gpr .esp) (4 + 4 * i)) 4 := fun i hi => by
    rw [show argAddr s 0 = addr (s.gpr .esp) (4 + 4 * 0) from rfl, addr_eq (by omega_using [spFit]),
      addr_eq (by omega_using [spFit, hi])]
    exact Offset.contains _ (by omega_using []) (by omega_using [hi]) (by omega_using [])
  obtain argIn : ∀ i < 3, InRegions (s.rd ++ s.wr) (addr (s.gpr .esp) (4 + 4 * i)) 4 := fun i hi => by
    rw [hrd]; exact ⟨_, by simp, argC i hi⟩
  obtain hiC : ∀ k, 128 ≤ k → k + 4 ≤ 144 → (wHi (arg s 2)).Contains (addr (arg s 2) k) 4 := fun k h₁ h₂ => by
    rw [addr_eq (by omega_using [scratchFit, h₂]),
      show (arg s 2).setWidth 64 + BitVec.ofNat 64 k =
        (arg s 2).setWidth 64 + BitVec.ofNat 64 128 + BitVec.ofNat 64 (k - 128) from
        (Offset.add_add_eq _ (by omega_using [h₁])).symm]
    exact Offset.contains_base _ (by omega_using [h₂]) (by omega_using [h₂])
  obtain hiW : ∀ k, 128 ≤ k → k + 4 ≤ 144 → InRegions s.wr (addr (arg s 2) k) 4 := fun k h₁ h₂ => by
    rw [hwr]; exact ⟨_, by simp, hiC k h₁ h₂⟩
  obtain datC : ∀ k, k + 4 ≤ 8 → (⟨(arg s 1).setWidth 64, 8⟩ : Region).Contains (addr (arg s 1) k) 4 := fun k hk => by
    rw [addr_eq (by omega_using [dataFit, hk])]
    exact Offset.contains_base _ (by omega_using [hk]) (by omega_using [hk])
  obtain datW : ∀ k, k + 4 ≤ 8 → InRegions s.wr (addr (arg s 1) k) 4 := fun k hk => by
    rw [hwr]; exact ⟨_, by simp, datC k hk⟩
  -- What the working space's writes leave.
  obtain argRd : ∀ {m : Mem}, Frame [wLo (arg s 2), wHi (arg s 2)] s.mem m → ∀ i < 3,
      m.readW (addr (s.gpr .esp) (4 + 4 * i)) 32 = arg s i := fun fr i hi =>
    fr.readW (argC i hi) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact argsLo
      · exact argsHi) (by decide)
  obtain datRd : ∀ {m : Mem}, Frame [wLo (arg s 2), wHi (arg s 2)] s.mem m → ∀ k, k + 4 ≤ 8 →
      m.readW (addr (arg s 1) k) 32 = s.mem.readW (addr (arg s 1) k) 32 := fun fr k hk =>
    fr.readW (datC k hk) (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact dataLo
      · exact dataHi) (by decide)
  unfold encryptBlock
  refine WP.seq ?_
  rw [encHead_eqS]
  -- The working space's address, and the registers saved in it.
  refine wp_ldm (B := s.gpr .esp) rfl (argIn 2 (by decide)) fun s₁ u₁ => ?_
  obtain a₁ : s₁.gpr .eax = arg s 2 := u₁.gpr
  refine wp_stm (B := arg s 2) a₁ (by rw [u₁.wr]; exact hiW 132 (by decide) (by decide)) fun s₃ u₃ => ?_
  refine wp_stm (B := arg s 2) (by rw [u₃.gpr]; exact a₁) (by rw [u₃.wr, u₁.wr]; exact hiW 136 (by decide) (by decide))
    fun s₄ u₄ => ?_
  refine wp_stm (B := arg s 2) (by rw [u₄.gpr, u₃.gpr]; exact a₁)
    (by rw [u₄.wr, u₃.wr, u₁.wr]; exact hiW 140 (by decide) (by decide)) fun s₅ u₅ => ?_
  obtain g₅ : ∀ r, r ≠ .eax → s₅.gpr r = s.gpr r := fun r hr => by
    rw [u₅.gpr, u₄.gpr, u₃.gpr, u₁.other r hr]
  obtain m₅ : s₅.mem = ((s.mem.writeW (addr (arg s 2) 132) (s.gpr .ebx)).writeW (addr (arg s 2) 136)
      (s.gpr .esi)).writeW (addr (arg s 2) 140) (s.gpr .edi) := by
    rw [u₅.mem, u₄.mem, u₃.mem, u₁.mem, u₄.gpr, u₃.gpr, u₁.other .ebx (by decide), u₁.other .esi (by decide),
      u₁.other .edi (by decide)]
  obtain f₅ : Frame [wLo (arg s 2), wHi (arg s 2)] s.mem s₅.mem := by
    rw [m₅]
    exact (((Frame.refl _ _).writeW (List.mem_cons_of_mem _ List.mem_cons_self) _ (hiC 132 (by decide) (by decide))).writeW (List.mem_cons_of_mem _ List.mem_cons_self) _
      (hiC 136 (by decide) (by decide))).writeW (List.mem_cons_of_mem _ List.mem_cons_self) _ (hiC 140 (by decide) (by decide))
  obtain rd₅ : s₅.rd = s.rd := by rw [u₅.rd, u₄.rd, u₃.rd, u₁.rd]
  obtain wr₅ : s₅.wr = s.wr := by rw [u₅.wr, u₄.wr, u₃.wr, u₁.wr]
  refine wp_mov fun s₆ u₆ => ?_
  -- The block's words and the schedule's address.
  refine wp_ldm (B := s.gpr .esp) (by rw [u₆.other _ (by decide), g₅ _ (by decide)])
    (by rw [u₆.rd, u₆.wr, rd₅, wr₅]; exact argIn 1 (by decide)) fun s₇ u₇ => ?_
  obtain c₇ : s₇.gpr .ecx = arg s 1 := by rw [u₇.gpr, u₆.mem]; exact argRd f₅ 1 (by decide)
  obtain datIn : ∀ k, k + 4 ≤ 8 → InRegions (s.rd ++ s.wr) (addr (arg s 1) k) 4 := fun k hk => by
    obtain ⟨r, hr, hc⟩ := datW k hk
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  refine wp_ldm (B := arg s 1) c₇ (by rw [u₇.rd, u₇.wr, u₆.rd, u₆.wr, rd₅, wr₅]; exact datIn 0 (by decide))
    fun s₈ u₈ => ?_
  refine wp_ldm (B := arg s 1) (by rw [u₈.other _ (by decide)]; exact c₇)
    (by rw [u₈.rd, u₈.wr, u₇.rd, u₇.wr, u₆.rd, u₆.wr, rd₅, wr₅]; exact datIn 4 (by decide)) fun s₉ u₉ => ?_
  refine wp_bswap fun s₁₀ u₁₀ => wp_bswap fun s₁₁ u₁₁ => ?_
  obtain m₁₁ : s₁₁.mem = s₅.mem := by rw [u₁₁.mem, u₁₀.mem, u₉.mem, u₈.mem, u₇.mem, u₆.mem]
  obtain rd₁₁ : s₁₁.rd = s.rd := by rw [u₁₁.rd, u₁₀.rd, u₉.rd, u₈.rd, u₇.rd, u₆.rd, rd₅]
  obtain wr₁₁ : s₁₁.wr = s.wr := by rw [u₁₁.wr, u₁₀.wr, u₉.wr, u₈.wr, u₇.wr, u₆.wr, wr₅]
  obtain sp₁₁ : s₁₁.gpr .esp = s.gpr .esp := by
    rw [u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide),
      u₇.other _ (by decide), u₆.other _ (by decide), g₅ _ (by decide)]
  refine wp_ldm (B := s.gpr .esp) sp₁₁ (by rw [rd₁₁, wr₁₁]; exact argIn 0 (by decide)) fun t ut => WP.block_nil ?_
  -- The state CMAC's block starts from.
  obtain tm : t.mem = s₅.mem := by rw [ut.mem, m₁₁]
  obtain trd : t.rd = s.rd := by rw [ut.rd, rd₁₁]
  obtain twr : t.wr = s.wr := by rw [ut.wr, wr₁₁]
  obtain tsp : t.gpr .esp = s.gpr .esp := by rw [ut.other _ (by decide), sp₁₁]
  obtain tdi : t.gpr .edi = arg s 0 := by rw [ut.gpr, m₁₁]; exact argRd f₅ 0 (by decide)
  obtain tsi : t.gpr .esi = arg s 2 := by
    rw [ut.other _ (by decide), u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide),
      u₈.other _ (by decide), u₇.other _ (by decide), u₆.gpr, u₅.gpr, u₄.gpr, u₃.gpr, a₁]
  obtain tbp : t.gpr .ebp = s.gpr .ebp := by
    rw [ut.other _ (by decide), u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide),
      u₈.other _ (by decide), u₇.other _ (by decide), u₆.other _ (by decide), g₅ _ (by decide)]
  obtain tax : t.gpr .eax = bswap (s.mem.readW (addr (arg s 1) 0) 32) := by
    rw [ut.other _ (by decide), u₁₁.other _ (by decide), u₁₀.gpr, u₉.other _ (by decide), u₈.gpr, u₇.mem,
      u₆.mem]
    exact congrArg bswap (datRd f₅ 0 (by decide))
  obtain tdx : t.gpr .edx = bswap (s.mem.readW (addr (arg s 1) 4) 32) := by
    rw [ut.other _ (by decide), u₁₁.gpr, u₁₀.other _ (by decide), u₉.gpr, u₈.mem, u₇.mem, u₆.mem]
    exact congrArg bswap (datRd f₅ 4 (by decide))
  obtain hp : BlockPre t :=
    ⟨⟨384, by rw [trd, twr, hrd, tdi]; exact List.mem_append_left _ List.mem_cons_self, Nat.le_refl _,
        by rw [tdi]; exact keyFit⟩,
      ⟨84, by rw [twr, hwr, tsi]; exact List.mem_cons_of_mem _ List.mem_cons_self, by decide,
        by rw [tsi]; omega_using [scratchFit]⟩,
      by rw [twr, tsi]; exact hiW 128 (by decide) (by decide),
      by rw [tsi]; show (arg s 2).toNat + 4 * 32 + 4 ≤ 2 ^ 32; omega_using [scratchFit],
      by rw [tsi, tdi]; exact keySep.symm,
      by rw [kR, tsi, tdi]; exact keyHi.symm.sub_left (Region.sub_prefix (by decide))⟩
  refine WP.seq (WP.mono (block_ok hp) fun u ⟨same, uval⟩ => ?_)
  -- The schedule and the block it was run on.
  obtain ksch : sch t = Spec.TripleDes.scheduleAt s.mem ((arg s 0).setWidth 64) := by
    rw [sch, tdi, tm]
    exact VG.Proof.TripleDes.scheduleAt_eq_of_frame _ f₅ (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact keySep
      · exact keyHi)
  obtain a0 : addr (arg s 1) 0 = (arg s 1).setWidth 64 := by
    rw [addr_eq (by omega_using [dataFit])]; exact BitVec.add_zero _
  obtain a4 : addr (arg s 1) 4 = (arg s 1).setWidth 64 + 4 := addr_eq (by omega_using [dataFit])
  obtain xin : t.gpr .eax ++ t.gpr .edx =
      Spec.TripleDes.decodeBlock (Spec.TripleDes.blockAt s.mem ((arg s 1).setWidth 64)) := by
    rw [tax, tdx, a0, a4, decodeBlock_readW]
  -- The frame so far: the two parts of the working space.
  obtain fu : Frame [wLo (arg s 2), wHi (arg s 2)] s.mem u.mem := by
    refine f₅.trans (by
      rw [← tm]
      exact same.frame.sub fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨_, List.mem_cons_self, by rw [xR, tsi]; exact fun _ h => h⟩
        · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by
            rw [kR, tsi]; exact Region.sub_prefix (by decide)⟩)
  obtain usi : u.gpr .esi = arg s 2 := same.esi.trans tsi
  obtain uebp : u.gpr .ebp = s.gpr .ebp := same.ebp.trans tbp
  obtain usp : u.gpr .esp = s.gpr .esp := same.esp.trans tsp
  obtain urd : u.rd = s.rd := same.rd.trans trd
  obtain uwr : u.wr = s.wr := same.wr.trans twr
  -- The saved registers' words, which CMAC's block does not write.
  obtain svd : ∀ k v, (k = 132 ∨ k = 136 ∨ k = 140) → s₅.mem.readW (addr (arg s 2) k) 32 = v →
      u.mem.readW (addr (arg s 2) k) 32 = v := fun k v hk hv => by
    rw [← hv, ← tm]
    refine same.frame.readW (r := ⟨addr (arg s 2) k, 4⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [addr_eq (by omega_using [scratchFit, hk])]
    rcases hr with rfl | rfl
    · rw [xR, tsi]; exact Offset.disjoint_base _ (by omega_using [hk]) (by omega_using [hk])
    · rw [kR, tsi, show 4 * Impl.CmacTripleDes.X86.slotKey = 128 from rfl]
      exact Offset.disjoint _ (Or.inr (by omega_using [hk])) (by omega_using [hk]) (by decide)
  -- Reading a word of the working space after a write of another.
  obtain rdw : ∀ (m : Mem) (j k : Nat) (v : BitVec 32), j + 4 ≤ k ∨ k + 4 ≤ j → j + 4 ≤ 144 → k + 4 ≤ 144 →
      (m.writeW (addr (arg s 2) k) v).readW (addr (arg s 2) j) 32 = m.readW (addr (arg s 2) j) 32 :=
    fun m j k v h hj hk => by
      rw [addr_eq (k := j) (by omega_using [scratchFit, hj]), addr_eq (k := k) (by omega_using [scratchFit, hk])]
      exact Mem.readW_writeW_sep (Offset.sep _ h (by omega_using [hj]) (by omega_using [hk])) (by decide)
  obtain sv1 : u.mem.readW (addr (arg s 2) 132) 32 = s.gpr .ebx := svd 132 _ (by decide) (by
    rw [m₅, rdw _ _ _ _ (by decide) (by decide) (by decide), rdw _ _ _ _ (by decide) (by decide) (by decide),
      Mem.readW_writeW_self32])
  obtain sv2 : u.mem.readW (addr (arg s 2) 136) 32 = s.gpr .esi := svd 136 _ (by decide) (by
    rw [m₅, rdw _ _ _ _ (by decide) (by decide) (by decide), Mem.readW_writeW_self32])
  obtain sv3 : u.mem.readW (addr (arg s 2) 140) 32 = s.gpr .edi := svd 140 _ (by decide) (by
    rw [m₅, Mem.readW_writeW_self32])
  obtain scrIn : ∀ k, 128 ≤ k → k + 4 ≤ 144 → InRegions (s.rd ++ s.wr) (addr (arg s 2) k) 4 := fun k h₁ h₂ => by
    obtain ⟨r, hr, hc⟩ := hiW k h₁ h₂
    exact ⟨r, List.mem_append_right _ hr, hc⟩
  rw [encStore_eqS]
  refine wp_bswap fun v₁ w₁ => wp_bswap fun v₂ w₂ => wp_mov fun v₃ w₃ => ?_
  obtain c₃ : v₃.gpr .ecx = arg s 2 := by
    rw [w₃.gpr, w₂.other _ (by decide), w₁.other _ (by decide), usi]
  obtain m₃ : v₃.mem = u.mem := by rw [w₃.mem, w₂.mem, w₁.mem]
  obtain rd₃ : v₃.rd = s.rd := by rw [w₃.rd, w₂.rd, w₁.rd, urd]
  obtain wr₃ : v₃.wr = s.wr := by rw [w₃.wr, w₂.wr, w₁.wr, uwr]
  refine wp_ldm (B := arg s 2) c₃ (by rw [rd₃, wr₃]; exact scrIn 132 (by decide) (by decide)) fun v₄ w₄ => ?_
  refine wp_ldm (B := arg s 2) (by rw [w₄.other _ (by decide)]; exact c₃)
    (by rw [w₄.rd, w₄.wr, rd₃, wr₃]; exact scrIn 136 (by decide) (by decide)) fun v₅ w₅ => ?_
  refine wp_ldm (B := arg s 2) (by rw [w₅.other _ (by decide), w₄.other _ (by decide)]; exact c₃)
    (by rw [w₅.rd, w₅.wr, w₄.rd, w₄.wr, rd₃, wr₃]; exact scrIn 140 (by decide) (by decide)) fun v₇ w₇ => ?_
  obtain m₇ : v₇.mem = u.mem := by rw [w₇.mem, w₅.mem, w₄.mem, m₃]
  obtain rd₇ : v₇.rd = s.rd := by rw [w₇.rd, w₅.rd, w₄.rd, rd₃]
  obtain wr₇ : v₇.wr = s.wr := by rw [w₇.wr, w₅.wr, w₄.wr, wr₃]
  obtain sp₇ : v₇.gpr .esp = s.gpr .esp := by
    rw [w₇.other _ (by decide), w₅.other _ (by decide), w₄.other _ (by decide),
      w₃.other _ (by decide), w₂.other _ (by decide), w₁.other _ (by decide), usp]
  refine wp_ldm (B := s.gpr .esp) sp₇ (by rw [rd₇, wr₇]; exact argIn 1 (by decide)) fun v₈ w₈ => ?_
  obtain c₈ : v₈.gpr .ecx = arg s 1 := by rw [w₈.gpr, m₇]; exact argRd fu 1 (by decide)
  refine wp_stm (B := arg s 1) c₈ (by rw [w₈.wr, wr₇]; exact datW 0 (by decide)) fun v₉ w₉ => ?_
  refine wp_stm (B := arg s 1) (by rw [w₉.gpr]; exact c₈) (by rw [w₉.wr, w₈.wr, wr₇]; exact datW 4 (by decide))
    fun v₁₀ w₁₀ => WP.block_nil ?_
  -- The registers on return.
  obtain g : ∀ r, v₁₀.gpr r = v₈.gpr r := fun r => by rw [w₁₀.gpr, w₉.gpr]
  obtain ebx : v₁₀.gpr .ebx = s.gpr .ebx := by
    rw [g, w₈.other _ (by decide), w₇.other _ (by decide), w₅.other _ (by decide), w₄.gpr, m₃, sv1]
  obtain esi : v₁₀.gpr .esi = s.gpr .esi := by
    rw [g, w₈.other _ (by decide), w₇.other _ (by decide), w₅.gpr, w₄.mem, m₃, sv2]
  obtain edi : v₁₀.gpr .edi = s.gpr .edi := by
    rw [g, w₈.other _ (by decide), w₇.gpr, w₅.mem, w₄.mem, m₃, sv3]
  obtain ebp : v₁₀.gpr .ebp = s.gpr .ebp := by
    rw [g, w₈.other _ (by decide), w₇.other _ (by decide), w₅.other _ (by decide), w₄.other _ (by decide),
      w₃.other _ (by decide), w₂.other _ (by decide), w₁.other _ (by decide), uebp]
  obtain esp : v₁₀.gpr .esp = s.gpr .esp := by rw [g, w₈.other _ (by decide), sp₇]
  -- The memory on return: the result over the block.
  obtain eax₈ : v₈.gpr .eax = bswap (u.gpr .eax) := by
    rw [w₈.other _ (by decide), w₇.other _ (by decide), w₅.other _ (by decide),
      w₄.other _ (by decide), w₃.other _ (by decide), w₂.other _ (by decide), w₁.gpr]
  obtain edx₈ : v₈.gpr .edx = bswap (u.gpr .edx) := by
    rw [w₈.other _ (by decide), w₇.other _ (by decide), w₅.other _ (by decide),
      w₄.other _ (by decide), w₃.other _ (by decide), w₂.gpr, w₁.other _ (by decide)]
  obtain mem : v₁₀.mem = u.mem.writeW ((arg s 1).setWidth 64) (byteRev64 (u.gpr .eax ++ u.gpr .edx)) := by
    rw [w₁₀.mem, w₉.mem, w₉.gpr, w₈.mem, m₇, eax₈, edx₈, a0, a4, writeW_pair, bswapPair]
  refine ⟨⟨fun r hr => ?_, ?_⟩, ?_⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    exacts [ebx, esi, edi, ebp, esp]
  · rw [mem]
    refine (Mem.readW_writeW_sep ?_ (by decide)).trans (fu.readW (r := ⟨(s.gpr .esp).setWidth 64, 4⟩)
      (Region.contains_self _ _) (fun r hr => ?_) (by decide))
    · exact retData.sep (Region.contains_self _ _) (Region.contains_self _ _)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact retLo
      · exact retHi
  · change Spec.TripleDes.blockAt v₁₀.mem ((arg s 1).setWidth 64) = Spec.TripleDes.encryptBlock _ _
    rw [mem, blockAt_writeW, uval, ksch, xin]
    rfl

theorem encBlockS_nosp : NoSp encryptBlock := NoSp.of_all (by lit_decide)

theorem encBlockS_stack : stackUse encryptBlock = 0 := by lit_decide

/-- `blockCall`'s arguments: the schedule at `edx`, the block at `ecx` and
the working space at `eax`. -/
structure BCallPre (s : State) : Prop where
  reads : Covers [⟨(s.gpr .edx).setWidth 64, 384⟩, ⟨(s.gpr .ecx).setWidth 64, 8⟩, wLo (s.gpr .eax),
    wHi (s.gpr .eax)] (s.rd ++ s.wr)
  writes : Covers [⟨(s.gpr .ecx).setWidth 64, 8⟩, wLo (s.gpr .eax), wHi (s.gpr .eax)] s.wr
  keyLo : (Region.mk ((s.gpr .edx).setWidth 64) 384).Disjoint (wLo (s.gpr .eax))
  keyHi : (Region.mk ((s.gpr .edx).setWidth 64) 384).Disjoint (wHi (s.gpr .eax))
  dataLo : (Region.mk ((s.gpr .ecx).setWidth 64) 8).Disjoint (wLo (s.gpr .eax))
  dataHi : (Region.mk ((s.gpr .ecx).setWidth 64) 8).Disjoint (wHi (s.gpr .eax))
  keyFit : (s.gpr .edx).toNat + 384 ≤ 2 ^ 32
  dataFit : (s.gpr .ecx).toNat + 8 ≤ 2 ^ 32
  bufFit : (s.gpr .eax).toNat + 144 ≤ 2 ^ 32
  stackLo : 16 ≤ (s.gpr .esp).toNat
  stackKey : (below (s.gpr .esp) 16).Disjoint ⟨(s.gpr .edx).setWidth 64, 384⟩
  stackData : (below (s.gpr .esp) 16).Disjoint ⟨(s.gpr .ecx).setWidth 64, 8⟩
  stackLo' : (below (s.gpr .esp) 16).Disjoint (wLo (s.gpr .eax))
  stackHi : (below (s.gpr .esp) 16).Disjoint (wHi (s.gpr .eax))

/-- What `blockCall` leaves. -/
structure BCallPost (s s' : State) : Prop where
  callee : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  mem : Frame [⟨(s.gpr .ecx).setWidth 64, 8⟩, wLo (s.gpr .eax), wHi (s.gpr .eax), below (s.gpr .esp) 16]
    s.mem s'.mem
  output : Spec.TripleDes.blockAt s'.mem ((s.gpr .ecx).setWidth 64) =
    Spec.TripleDes.encryptBlock (Spec.TripleDes.scheduleAt s.mem ((s.gpr .edx).setWidth 64))
      (Spec.TripleDes.blockAt s.mem ((s.gpr .ecx).setWidth 64))

theorem blockCall_ok (s : State) (hp : BCallPre s) : WP isa Impl.CmacTripleDes.X86.blockCall s (BCallPost s) := by
  let rs : List Reg := [.eax, .ecx, .edx]
  obtain hrs : .esp ∉ rs := by decide
  have fit : 4 * rs.length + 4 ≤ (s.gpr .esp).toNat := hp.stackLo
  let sE := (pushed rs s).callEntry
  obtain a0 : arg sE 0 = s.gpr .edx := by rw [callEntry_arg fit hrs (by decide)]; rfl
  obtain a1 : arg sE 1 = s.gpr .ecx := by rw [callEntry_arg fit hrs (by decide)]; rfl
  obtain a2 : arg sE 2 = s.gpr .eax := by rw [callEntry_arg fit hrs (by decide)]; rfl
  obtain eA : argAddr sE 0 = ((s.gpr .esp) - BitVec.ofNat 32 12).setWidth 64 := by rw [callEntry_argAddr0]; rfl
  obtain eSp : sE.gpr .esp = s.gpr .esp - BitVec.ofNat 32 16 := by rw [callEntry_esp']; rfl
  obtain b12 : Region.Sub (below (s.gpr .esp) 12) (below (s.gpr .esp) 16) := below_sub (by decide) hp.stackLo
  obtain r4 : Region.Sub ⟨((s.gpr .esp) - BitVec.ofNat 32 16).setWidth 64, 4⟩ (below (s.gpr .esp) 16) :=
    Region.sub_prefix (by decide)
  refine VG.Proof.Rc2.X86.Cbc.callWithGpr (c := encryptBlock) (k := blockContractS)
    encBlockS_correct encBlockS_nosp (by decide) hrs
    (by rw [encBlockS_stack]; exact hp.stackLo) (rd := [⟨(s.gpr .edx).setWidth 64, 384⟩, ⟨argAddr sE 0, 12⟩])
    (wr := [⟨(s.gpr .ecx).setWidth 64, 8⟩, wLo (s.gpr .eax), wHi (s.gpr .eax)]) ⟨?_, ?_, ?_⟩ ?_
  · change blockContractS.pre (sE.withRegions _ _)
    simp only [blockContractS, State.withRegions_rd, State.withRegions_wr, State.withRegions_gpr,
      arg_withRegions, argAddr_withRegions, a0, a1, a2, eA, eSp]
    refine ⟨trivial, trivial, hp.keyLo, hp.keyHi, hp.dataLo, hp.dataHi, hp.stackData.sub_left b12,
      hp.stackLo'.sub_left b12, hp.stackHi.sub_left b12, hp.stackData.sub_left r4, hp.stackLo'.sub_left r4,
      hp.stackHi.sub_left r4, hp.keyFit, hp.dataFit, hp.bufFit, ?_⟩
    rw [sub_toNat hp.stackLo]
    have := (s.gpr .esp).isLt
    omega_arith
  · intro a n ⟨r, hr, hc⟩
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact InRegions_append_cons.mpr (.inr (hp.reads a n ⟨_, by simp, hc⟩))
    · apply InRegions_append_cons.mpr
      left
      rw [eA] at hc
      exact hc
    · exact InRegions_append_cons.mpr (.inr (hp.reads a n ⟨_, by simp, hc⟩))
    · exact InRegions_append_cons.mpr (.inr (hp.reads a n ⟨_, by simp, hc⟩))
    · exact InRegions_append_cons.mpr (.inr (hp.reads a n ⟨_, by simp, hc⟩))
  · intro a n h
    obtain ⟨r, hr, hc⟩ := hp.writes a n h
    exact ⟨r, List.mem_cons_of_mem _ hr, hc⟩
  · intro s' rd wr cs frame ⟨s₂, mem₂, gpr₂, post⟩
    rw [encBlockS_stack] at frame
    change blockContractS.post (sE.withRegions _ _) s₂ at post
    simp only [blockContractS, State.withRegions_mem, arg_withRegions, a0, a1] at post
    obtain stackFrame := callEntry_frame fit hrs
    change Frame [below (s.gpr .esp) 16] s.mem sE.mem at stackFrame
    obtain m16 : Frame [below (s.gpr .esp) 16] s₂.mem s'.mem :=
      Frame.below_mono (wr := []) mem₂ (by decide) hp.stackLo
    refine ⟨cs, rd, wr, frame, ?_⟩
    rw [VG.Proof.TripleDes.blockAt_eq_of_frame (p := (s.gpr .ecx).setWidth 64) m16
        (by intro r hr; obtain rfl := List.mem_singleton.mp hr; exact hp.stackData.symm), post,
      VG.Proof.TripleDes.scheduleAt_eq_of_frame (p := (s.gpr .edx).setWidth 64) stackFrame
        (by intro r hr; obtain rfl := List.mem_singleton.mp hr; exact hp.stackKey.symm),
      VG.Proof.TripleDes.blockAt_eq_of_frame (p := (s.gpr .ecx).setWidth 64) stackFrame
        (by intro r hr; obtain rfl := List.mem_singleton.mp hr; exact hp.stackData.symm)]

end VG.Proof.CmacTripleDes.X86

end

/-!
# TDEA-CMAC on x86: `vg_cmac_triple_des_update`

Untrusted: everything here is checked by Lean. The invariant after `k`
blocks (`LInv`): `edi` and `ebx` hold the next block and the blocks left,
only the state, the block function's words of the scratch buffer and the
stack its call uses have changed since the registers were saved, and the
state is the chaining value after the first `k` blocks.
-/

@[expose] public section

namespace VG.Proof.CmacTripleDes.X86

open VG VG.X86 VG.Impl.CmacTripleDes.X86 VG.Proof.CmacTripleDes VG.Proof.Cmac
open VG.Proof.MdStream.X86 (Upd Mupd Fupd wp_mov wp_movi wp_movm wp_store wp_addi wp_subi wp_cmpi wp_bswap)

theorem bswap_eq (x : BitVec 32) : bswap x = byteRev32 x := rfl

/-- The key schedule is unchanged outside a frame. -/
theorem scheduleAt_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr}
    (hd : ∀ r ∈ rs, (⟨p, 384⟩ : Region).Disjoint r) :
    Spec.TripleDes.scheduleAt m' p = Spec.TripleDes.scheduleAt m p := by
  apply Vector.ext
  intro n hn
  rw [← vgetD _ hn 0, ← vgetD _ hn 0, scheduleAt_getD _ _ hn, scheduleAt_getD _ _ hn]
  exact hf.readW (r := ⟨p + BitVec.ofNat 64 (8 * n), 8⟩) (Region.contains_self _ _)
    (fun r hr => (hd r hr).sub_left (Offset.sub_base _ (by omega_arith))) (by decide)

theorem in_rw {rs : List Region} {r : Region} (hr : r ∈ rs) {a : Addr} {n : Nat} (hc : r.Contains a n) :
    InRegions rs a n := ⟨r, hr, hc⟩

/-- An access within a region's first `len` bytes is within its first `k ≥ len`. -/
theorem contains_prefix {p a : Addr} {len k n : Nat} (hc : (⟨p, len⟩ : Region).Contains a n) (hl : len ≤ k) :
    (⟨p, k⟩ : Region).Contains a n := by
  simp only [Region.Contains] at hc ⊢; omega_arith

/-- An access within `len` bytes at offset `off` of `p` is within the `k ≥ off + len` at `p`. -/
theorem contains_off {p a : Addr} {off len k n : Nat} (hc : (⟨p + BitVec.ofNat 64 off, len⟩ : Region).Contains a n)
    (hl : off + len ≤ k) : (⟨p, k⟩ : Region).Contains a n := by
  obtain ⟨r, hr, hc'⟩ := Covers.of_sub (rs := [⟨p + BitVec.ofNat 64 off, len⟩]) (rs' := [⟨p, k⟩]) (fun r hr =>
    ⟨⟨p, k⟩, List.mem_singleton_self _, off, by rw [List.mem_singleton.mp hr], by rw [List.mem_singleton.mp hr]; exact hl⟩)
    a n ⟨_, List.mem_singleton_self _, hc⟩
  rw [List.mem_singleton.mp hr] at hc'; exact hc'

theorem addr_zero (x : BitVec 32) : addr x 0 = x.setWidth 64 := by
  simp only [addr]; rw [show BitVec.ofNat 32 0 = 0#32 from rfl, BitVec.add_zero]

theorem addr_off2 {x : BitVec 32} {a b : Nat} (h : x.toNat + a + b < 2 ^ 32) :
    addr (x + BitVec.ofNat 32 a) b = x.setWidth 64 + BitVec.ofNat 64 a + BitVec.ofNat 64 b := by
  rw [Straight.addr_add_ofNat, addr_eq (by omega_arith), Offset.add_add]

theorem add0 (a : Addr) : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a

section
variable (s₀ : State)

abbrev W : BitVec 32 := arg s₀ 0
abbrev St : BitVec 32 := arg s₀ 1
abbrev Dp : BitVec 32 := arg s₀ 2
abbrev N : Nat := (arg s₀ 3).toNat
abbrev S : BitVec 32 := arg s₀ 4

abbrev schR : Region := ⟨(W s₀).setWidth 64, 384⟩
abbrev stR : Region := ⟨(St s₀).setWidth 64, 8⟩
abbrev dataR : Region := ⟨(Dp s₀).setWidth 64, 8 * N s₀⟩
abbrev scrR : Region := ⟨(S s₀).setWidth 64, 640⟩
abbrev argsR : Region := ⟨argAddr s₀ 0, 20⟩
abbrev retR : Region := ⟨(s₀.gpr .esp).setWidth 64, 4⟩

/-- The cipher. -/
abbrev ciph : Spec.Cmac.Cipher := ciphAt s₀.mem ((W s₀).setWidth 64)

/-- The message blocks. -/
abbrev blks : List (List Byte) := Spec.Cmac.blocksAt s₀.mem ((Dp s₀).setWidth 64) 8 (N s₀)

/-- What changes after the registers are saved: the state, the block's words
and those the block function keeps registers in, and the stack its call uses. -/
abbrev chg : List Region :=
  [stR s₀, ⟨(S s₀).setWidth 64, 84⟩, wHi (S s₀), below (s₀.gpr .esp) 16]

end

/-- The precondition, by name. -/
structure UPre (s₀ : State) : Prop where
  rd : s₀.rd = [schR s₀, dataR s₀, argsR s₀]
  wr : s₀.wr = [stR s₀, scrR s₀]
  sch_st : (schR s₀).Disjoint (stR s₀)
  sch_scr : (schR s₀).Disjoint (scrR s₀)
  data_st : (dataR s₀).Disjoint (stR s₀)
  data_scr : (dataR s₀).Disjoint (scrR s₀)
  st_scr : (stR s₀).Disjoint (scrR s₀)
  args_st : (argsR s₀).Disjoint (stR s₀)
  args_scr : (argsR s₀).Disjoint (scrR s₀)
  ret_st : (retR s₀).Disjoint (stR s₀)
  ret_scr : (retR s₀).Disjoint (scrR s₀)
  sch_fit : (W s₀).toNat + 384 ≤ 2 ^ 32
  st_fit : (St s₀).toNat + 8 ≤ 2 ^ 32
  data_fit : (Dp s₀).toNat + 8 * N s₀ ≤ 2 ^ 32
  scr_fit : (S s₀).toNat + 640 ≤ 2 ^ 32
  esp_fit : (s₀.gpr .esp).toNat + 24 ≤ 2 ^ 32
  b_fit : 16 ≤ (s₀.gpr .esp).toNat
  b_sch : (below (s₀.gpr .esp) 16).Disjoint (schR s₀)
  b_data : (below (s₀.gpr .esp) 16).Disjoint (dataR s₀)
  b_st : (below (s₀.gpr .esp) 16).Disjoint (stR s₀)
  b_scr : (below (s₀.gpr .esp) 16).Disjoint (scrR s₀)

theorem UPre.of {s₀ : State} (h : updateX86.pre s₀) : UPre s₀ :=
  let ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, t, u, v⟩ := h
  ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, t, u, v⟩

/-- The loop invariant, after `k` blocks: the next block's address in `edi`
and the number left in `ebx`. -/
structure LInv (s₀ : State) (k : Nat) (s : State) : Prop where
  esi : s.gpr .esi = W s₀
  esp : s.gpr .esp = s₀.gpr .esp
  edi : s.gpr .edi = Dp s₀ + BitVec.ofNat 32 (8 * k)
  ebx : s.gpr .ebx = BitVec.ofNat 32 (N s₀ - k)
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  frame : Frame (chg s₀) (savedMem s₀ (S s₀)) s.mem
  state : Spec.Aes.bytesAt s.mem ((St s₀).setWidth 64) 8 =
    Spec.Cmac.chain (ciph s₀) (Spec.Aes.bytesAt s₀.mem ((St s₀).setWidth 64) 8) ((blks s₀).take k)

/-- The stack below `E` is apart from what lies above it. -/
theorem below_above {E : BitVec 32} {m a n : Nat} (hm : m ≤ E.toNat) (hn : E.toNat + a + n ≤ 2 ^ 32) :
    (below E m).Disjoint ⟨E.setWidth 64 + BitVec.ofNat 64 a, n⟩ := by
  have e : (E - BitVec.ofNat 32 m).setWidth 64 = E.setWidth 64 - BitVec.ofNat 64 m := by
    apply BitVec.eq_of_toNat_eq
    have := E.isLt
    simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := m) (by omega_using [hm]), Nat.mod_eq_of_lt (a := m) (by omega_using [hm]),
      Nat.mod_eq_of_lt (a := E.toNat) (by omega_using [])]
    omega_using [hm]
  show Region.Disjoint ⟨(E - BitVec.ofNat 32 m).setWidth 64, m⟩ _
  rw [e]
  exact Offset.disjoint_below_above _ (by omega_using [hm, hn])

/-! ## Regions -/

section
variable {s₀ : State} (hp : UPre s₀)
include hp

theorem UPre.inScr {d n : Nat} (h : d + n ≤ 640) (_hn : 0 < n) :
    InRegions s₀.wr ((S s₀).setWidth 64 + BitVec.ofNat 64 d) n := by
  rw [hp.wr]; exact in_rw (r := scrR s₀) (by simp) (Offset.contains_base _ h (by omega_arith))

theorem UPre.scrEa {s : State} (h : s.gpr .ebp = S s₀) {d : Nat} (hd : d < 640) :
    s.ea (at_ .ebp d) = (S s₀).setWidth 64 + BitVec.ofNat 64 d := by
  rw [ea_at', h]; exact addr_eq (by have := hp.scr_fit; omega_arith)

/-- Argument `i`'s address, in the arguments' region. -/
theorem UPre.argAddr_eq {i : Nat} (hi : i < 5) : argAddr s₀ i = argAddr s₀ 0 + BitVec.ofNat 64 (4 * i) := by
  have := hp.esp_fit
  show addr (s₀.gpr .esp) (4 + 4 * i) = addr (s₀.gpr .esp) (4 + 4 * 0) + _
  rw [addr_eq (by omega_arith), addr_eq (by omega_arith), Offset.add_add, show 4 + 4 * 0 + 4 * i = 4 + 4 * i by omega_arith]

/-- The arguments and the return address are apart from the stack below them. -/
theorem UPre.b_args : (below (s₀.gpr .esp) 16).Disjoint (argsR s₀) := by
  have := hp.esp_fit
  show Region.Disjoint _ ⟨addr (s₀.gpr .esp) 4, 20⟩
  rw [addr_eq (by omega_arith)]
  exact below_above hp.b_fit (by omega_arith)

theorem UPre.b_ret : (below (s₀.gpr .esp) 16).Disjoint (retR s₀) := by
  have := hp.esp_fit
  have h := below_above (E := s₀.gpr .esp) (a := 0) (n := 4) hp.b_fit (by omega_arith)
  rwa [add0] at h

/-- The arguments are unchanged while only `chg` changes after the registers are saved. -/
theorem UPre.arg_eq {m : Mem} (hf : Frame (chg s₀) (savedMem s₀ (S s₀)) m) {i : Nat} (hi : i < 5) :
    m.readW (argAddr s₀ i) 32 = arg s₀ i := by
  obtain hsub : Region.Sub ⟨argAddr s₀ i, 4⟩ (argsR s₀) := by
    rw [hp.argAddr_eq hi]; exact Offset.sub_base _ (by omega_arith)
  rw [hf.readW (r := ⟨argAddr s₀ i, 4⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide)]
  · exact (savedMem_frame s₀ (S s₀)).readW (r := ⟨argAddr s₀ i, 4⟩) (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (hp.args_scr.sub_left hsub).sub_right (Offset.sub_base _ (by decide))) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hp.args_st.sub_left hsub
    · exact (hp.args_scr.sub_left hsub).sub_right (Region.sub_prefix (by decide))
    · exact (hp.args_scr.sub_left hsub).sub_right (Offset.sub_base _ (by decide))
    · exact (hp.b_args.sub_right hsub).symm

theorem UPre.argIn {s : State} (hrd : s.rd = s₀.rd) (hwr : s.wr = s₀.wr) {i : Nat} (hi : i < 5) :
    InRegions (s.rd ++ s.wr) (argAddr s₀ i) 4 := by
  rw [hrd, hwr, hp.rd, hp.argAddr_eq hi]
  exact in_rw (r := argsR s₀) (by simp) (Offset.contains_base _ (by omega_arith) (by omega_arith))

theorem UPre.sched {m : Mem} (hf : Frame (chg s₀) (savedMem s₀ (S s₀)) m) :
    Spec.TripleDes.scheduleAt m ((W s₀).setWidth 64) = Spec.TripleDes.scheduleAt s₀.mem ((W s₀).setWidth 64) := by
  rw [scheduleAt_frame hf fun r hr => ?_]
  · exact scheduleAt_frame (savedMem_frame s₀ (S s₀)) fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact hp.sch_scr.sub_right (Offset.sub_base _ (by decide))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hp.sch_st
    · exact hp.sch_scr.sub_right (Region.sub_prefix (by decide))
    · exact hp.sch_scr.sub_right (Offset.sub_base _ (by decide))
    · exact hp.b_sch.symm

theorem UPre.data {m : Mem} (hf : Frame (chg s₀) (savedMem s₀ (S s₀)) m) {k : Nat} (hk : k < N s₀) :
    Spec.Aes.bytesAt m ((Dp s₀).setWidth 64 + BitVec.ofNat 64 (8 * k)) 8 =
      Spec.Aes.bytesAt s₀.mem ((Dp s₀).setWidth 64 + BitVec.ofNat 64 (8 * k)) 8 := by
  obtain hsub : Region.Sub ⟨(Dp s₀).setWidth 64 + BitVec.ofNat 64 (8 * k), 8⟩ (dataR s₀) :=
    Offset.sub_base _ (by omega_arith)
  rw [bytesAt_frame hf (fun r hr => ?_) (by decide)]
  · exact bytesAt_frame (savedMem_frame s₀ (S s₀)) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact (hp.data_scr.sub_left hsub).sub_right (Offset.sub_base _ (by decide))) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hp.data_st.sub_left hsub
    · exact (hp.data_scr.sub_left hsub).sub_right (Region.sub_prefix (by decide))
    · exact (hp.data_scr.sub_left hsub).sub_right (Offset.sub_base _ (by decide))
    · exact (hp.b_data.sub_right hsub).symm

/-- The block function's arguments, with the registers and regions of the
function: the key schedule in `edx`, the state in `ecx` and the scratch
buffer in `eax`. -/
theorem UPre.call {s : State} (hdx : s.gpr .edx = W s₀) (hcx : s.gpr .ecx = St s₀) (hax : s.gpr .eax = S s₀)
    (hsp : s.gpr .esp = s₀.gpr .esp) (hrd : s.rd = s₀.rd) (hwr : s.wr = s₀.wr) : BCallPre s := by
  have hsf := hp.scr_fit
  obtain lo : Region.Sub (wLo (S s₀)) (scrR s₀) := Region.sub_prefix (by decide)
  obtain hi : Region.Sub (wHi (S s₀)) (scrR s₀) := Offset.sub_base _ (by decide)
  obtain loC : ∀ a n, (wLo (S s₀)).Contains a n → (scrR s₀).Contains a n := fun a n hc => by
    obtain ⟨r, hr, hc'⟩ := Covers.of_sub (rs := [wLo (S s₀)]) (rs' := [scrR s₀]) (fun r hr =>
      ⟨scrR s₀, List.mem_singleton_self _, 0, by rw [List.mem_singleton.mp hr]; exact (BitVec.add_zero _).symm,
        by rw [List.mem_singleton.mp hr]; show 0 + 84 ≤ 640; decide⟩) a n ⟨_, List.mem_singleton_self _, hc⟩
    rw [List.mem_singleton.mp hr] at hc'; exact hc'
  obtain hiC : ∀ a n, (wHi (S s₀)).Contains a n → (scrR s₀).Contains a n := fun a n hc => by
    obtain ⟨r, hr, hc'⟩ := Covers.of_sub (rs := [wHi (S s₀)]) (rs' := [scrR s₀]) (fun r hr =>
      ⟨scrR s₀, List.mem_singleton_self _, 128, by rw [List.mem_singleton.mp hr],
        by rw [List.mem_singleton.mp hr]; show 128 + 16 ≤ 640; decide⟩) a n ⟨_, List.mem_singleton_self _, hc⟩
    rw [List.mem_singleton.mp hr] at hc'; exact hc'
  refine
    { reads := by
        rw [hdx, hcx, hax]
        intro a n ⟨r, hr, hc⟩
        rw [hrd, hwr, hp.rd, hp.wr]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact in_rw (r := schR s₀) (by simp) hc
        · exact in_rw (r := stR s₀) (by simp) hc
        · exact in_rw (r := scrR s₀) (by simp) (loC a n hc)
        · exact in_rw (r := scrR s₀) (by simp) (hiC a n hc)
      writes := by
        rw [hcx, hax]
        intro a n ⟨r, hr, hc⟩
        rw [hwr, hp.wr]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact in_rw (r := stR s₀) (by simp) hc
        · exact in_rw (r := scrR s₀) (by simp) (loC a n hc)
        · exact in_rw (r := scrR s₀) (by simp) (hiC a n hc)
      keyLo := by rw [hdx, hax]; exact hp.sch_scr.sub_right lo
      keyHi := by rw [hdx, hax]; exact hp.sch_scr.sub_right hi
      dataLo := by rw [hcx, hax]; exact hp.st_scr.sub_right lo
      dataHi := by rw [hcx, hax]; exact hp.st_scr.sub_right hi
      keyFit := by rw [hdx]; exact hp.sch_fit
      dataFit := by rw [hcx]; exact hp.st_fit
      bufFit := by rw [hax]; omega_arith
      stackLo := by rw [hsp]; exact hp.b_fit
      stackKey := by rw [hsp, hdx]; exact hp.b_sch
      stackData := by rw [hsp, hcx]; exact hp.b_st
      stackLo' := by rw [hsp, hax]; exact hp.b_scr.sub_right lo
      stackHi := by rw [hsp, hax]; exact hp.b_scr.sub_right hi }

end

/-! ## One block -/

theorem take_succ_blks (s₀ : State) {k : Nat} (hk : k < N s₀) :
    (blks s₀).take (k + 1) =
      (blks s₀).take k ++ [Spec.Aes.bytesAt s₀.mem ((Dp s₀).setWidth 64 + BitVec.ofNat 64 (8 * k)) 8] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp [Spec.Cmac.blocksAt]; omega_arith)]
  simp [Spec.Cmac.blocksAt]

theorem readW_writeW_far (m : Mem) (B : Addr) (v : BitVec 32) {d e : Nat} (hd : d < 2 ^ 32)
    (he : e < 2 ^ 32) (h : d + 4 ≤ e ∨ e + 4 ≤ d) :
    (m.writeW (B + BitVec.ofNat 64 e) v).readW (B + BitVec.ofNat 64 d) 32 = m.readW (B + BitVec.ofNat 64 d) 32 :=
  Mem.readW_writeW_sep (Offset.sep _ h (by omega_arith) (by omega_arith)) (by decide)

theorem readW_lo_of_hi (m : Mem) (a : Addr) (v w : BitVec 32) :
    ((m.writeW a v).writeW (a + BitVec.ofNat 64 4) w).readW a 32 = v := by
  have := readW_writeW_far (m.writeW a v) a w (d := 0) (e := 4) (by decide) (by decide) (by decide)
  rw [add0] at this
  rw [this, Mem.readW_writeW_self32]

/-- TDEA on the 8 bytes at `p`, as the block function computes it. -/
theorem tdesWith_blockAt (k : Spec.TripleDes.Schedule) (m : Mem) (p : Addr) :
    Spec.Cmac.tdesWith k (Spec.Aes.bytesAt m p 8) =
      (Spec.TripleDes.encryptBlock k (Spec.TripleDes.blockAt m p)).toList := by
  rw [Spec.Cmac.tdesWith]
  congr 2

theorem body_ok {s₀ : State} (hp : UPre s₀) {k : Nat} (hk : k < N s₀) {s : State} (h : LInv s₀ k s) :
    WP isa updBody s fun s' => LInv s₀ (k + 1) s' ∧ s'.zf = some (decide (N s₀ - (k + 1) = 0)) := by
  obtain hN : N s₀ < 2 ^ 32 := (arg s₀ 3).isLt
  have hsf := hp.scr_fit
  have hdf := hp.data_fit
  have htf := hp.st_fit
  obtain rdwr : s.rd ++ s.wr = [schR s₀, dataR s₀, argsR s₀, stR s₀, scrR s₀] := by
    rw [h.rd, h.wr, hp.rd, hp.wr]; rfl
  obtain stIn : ∀ d, d + 4 ≤ 8 → InRegions (s.rd ++ s.wr) ((St s₀).setWidth 64 + BitVec.ofNat 64 d) 4 :=
    fun d hd => by rw [rdwr]; exact in_rw (r := stR s₀) (by simp) (Offset.contains_base _ hd (by omega_arith))
  obtain stW : ∀ d, d + 4 ≤ 8 → InRegions s.wr ((St s₀).setWidth 64 + BitVec.ofNat 64 d) 4 :=
    fun d hd => by rw [h.wr, hp.wr]; exact in_rw (r := stR s₀) (by simp) (Offset.contains_base _ hd (by omega_arith))
  obtain dIn : ∀ d, d + 4 ≤ 8 →
      InRegions (s.rd ++ s.wr) ((Dp s₀).setWidth 64 + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 d) 4 :=
    fun d hd => by
      rw [rdwr, Offset.add_add]
      exact in_rw (r := dataR s₀) (by simp) (Offset.contains_base _ (by omega_arith) (by omega_arith))
  -- `chainIn`.
  refine WP.seq (?_ : WP isa (.block chainIn) s _)
  simp only [chainIn, stk]
  refine wp_arg (s₀ := s₀) 1 rfl h.esp (hp.argIn h.rd h.wr (by decide)) (hp.arg_eq h.frame (by decide))
    fun s₁ u₁ => ?_
  obtain r1₁ : s₁.gpr .ecx = St s₀ := u₁.gpr
  refine wp_movm (a := (St s₀).setWidth 64) (by rw [ea_at', r1₁, addr_zero])
    (by rw [u₁.rd, u₁.wr]; simpa [add0] using stIn 0 (by decide)) fun s₃ u₃ => ?_
  refine wp_movm (a := (St s₀).setWidth 64 + BitVec.ofNat 64 4)
    (by rw [ea_at', u₃.other _ (by decide), r1₁]; exact addr_eq (by omega_arith))
    (by rw [u₃.rd, u₃.wr, u₁.rd, u₁.wr]; exact stIn 4 (by decide)) fun s₄ u₄ => ?_
  obtain r7₄ : s₄.gpr .edi = Dp s₀ + BitVec.ofNat 32 (8 * k) := by
    rw [u₄.other _ (by decide), u₃.other _ (by decide), u₁.other _ (by decide), h.edi]
  refine wp_xorma (a := (Dp s₀).setWidth 64 + BitVec.ofNat 64 (8 * k))
    (by rw [r7₄, addr_off2 (by omega_arith), add0])
    (by rw [u₄.rd, u₄.wr, u₃.rd, u₃.wr, u₁.rd, u₁.wr]; simpa [add0] using dIn 0 (by decide))
    fun s₅ u₅ => ?_
  refine wp_xorma (a := (Dp s₀).setWidth 64 + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 4)
    (by rw [u₅.other _ (by decide), r7₄, addr_off2 (by omega_arith)])
    (by rw [u₅.rd, u₅.wr, u₄.rd, u₄.wr, u₃.rd, u₃.wr, u₁.rd, u₁.wr]; exact dIn 4 (by decide))
    fun s₆ u₆ => ?_
  obtain r1₆ : s₆.gpr .ecx = St s₀ := by
    rw [u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), r1₁]
  refine wp_store (a := (St s₀).setWidth 64) (by rw [ea_at', r1₆, addr_zero])
    (by rw [u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₁.wr]; simpa [add0] using stW 0 (by decide)) fun s₇ w₇ => ?_
  refine wp_store (a := (St s₀).setWidth 64 + BitVec.ofNat 64 4)
    (by rw [ea_at', w₇.gpr, r1₆]; exact addr_eq (by omega_arith))
    (by rw [w₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₁.wr]; exact stW 4 (by decide)) fun s₈ w₈ => ?_
  refine wp_mov fun s₉ u₉ => ?_
  obtain m₉ : s₉.mem = (s.mem.writeW ((St s₀).setWidth 64) (s₆.gpr .eax)).writeW
      ((St s₀).setWidth 64 + BitVec.ofNat 64 4) (s₆.gpr .edx) := by
    rw [u₉.mem, w₈.mem, w₇.gpr, w₇.mem, u₆.mem, u₅.mem, u₄.mem, u₃.mem, u₁.mem]
  obtain c4 : (stR s₀).Contains ((St s₀).setWidth 64 + BitVec.ofNat 64 4) (32 / 8) :=
    Offset.contains_base _ (by decide) (by omega_arith)
  obtain c0 : (stR s₀).Contains ((St s₀).setWidth 64) (32 / 8) := by
    simpa [add0] using Offset.contains_base ((St s₀).setWidth 64) (d := 0) (n := 4) (k := 8) (by decide) (by decide)
  obtain f₉ : Frame (chg s₀) (savedMem s₀ (S s₀)) s₉.mem := by
    rw [m₉]; exact (h.frame.writeW (r := stR s₀) (by simp) _ c0).writeW (r := stR s₀) (by simp) _ c4
  refine wp_arg (s₀ := s₀) 4 rfl (by rw [u₉.other _ (by decide), w₈.gpr, w₇.gpr, u₆.other _ (by decide),
      u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide), u₁.other _ (by decide), h.esp])
    (hp.argIn (by rw [u₉.rd, w₈.rd, w₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₁.rd, h.rd])
      (by rw [u₉.wr, w₈.wr, w₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₁.wr, h.wr]) (by decide))
    (hp.arg_eq f₉ (by decide)) fun s₁₀ u₁₀ => WP.block_nil ?_
  -- What `chainIn` leaves.
  obtain g₁₀ : ∀ r, r ∉ [Reg.eax, .ecx, .edx] → s₁₀.gpr r = s.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [u₁₀.other _ hr.1, u₉.other _ hr.2.2, w₈.gpr, w₇.gpr, u₆.other _ hr.2.2, u₅.other _ hr.1,
      u₄.other _ hr.2.2, u₃.other _ hr.1, u₁.other _ hr.2.1]
  obtain rd₁₀ : s₁₀.rd = s.rd := by rw [u₁₀.rd, u₉.rd, w₈.rd, w₇.rd, u₆.rd, u₅.rd, u₄.rd, u₃.rd, u₁.rd]
  obtain wr₁₀ : s₁₀.wr = s.wr := by rw [u₁₀.wr, u₉.wr, w₈.wr, w₇.wr, u₆.wr, u₅.wr, u₄.wr, u₃.wr, u₁.wr]
  obtain c₀ : s₆.gpr .eax = s.mem.readW ((St s₀).setWidth 64) 32 ^^^
      s.mem.readW ((Dp s₀).setWidth 64 + BitVec.ofNat 64 (8 * k)) 32 := by
    rw [u₆.other _ (by decide), u₅.gpr, u₄.other _ (by decide), u₃.gpr, u₄.mem, u₃.mem, u₁.mem]
  obtain c₁ : s₆.gpr .edx = s.mem.readW ((St s₀).setWidth 64 + BitVec.ofNat 64 4) 32 ^^^
      s.mem.readW ((Dp s₀).setWidth 64 + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 4) 32 := by
    rw [u₆.gpr, u₅.other _ (by decide), u₄.gpr, u₅.mem, u₄.mem, u₃.mem, u₁.mem]
  obtain m₁₀ : s₁₀.mem = (s.mem.writeW ((St s₀).setWidth 64) (s₆.gpr .eax)).writeW
      ((St s₀).setWidth 64 + BitVec.ofNat 64 4) (s₆.gpr .edx) := by
    rw [u₁₀.mem, m₉]
  obtain f₁₀ : Frame (chg s₀) (savedMem s₀ (S s₀)) s₁₀.mem := by rw [u₁₀.mem]; exact f₉
  -- The block function's call.
  refine WP.seq (WP.mono (blockCall_ok s₁₀ (UPre.call hp (by rw [u₁₀.other _ (by decide), u₉.gpr, w₈.gpr, w₇.gpr,
      u₆.other _ (by decide), u₅.other _ (by decide), u₄.other _ (by decide), u₃.other _ (by decide),
      u₁.other _ (by decide), h.esi])
    (by rw [u₁₀.other _ (by decide), u₉.other _ (by decide), w₈.gpr, w₇.gpr, r1₆])
    u₁₀.gpr
    (by rw [g₁₀ _ (by decide), h.esp]) (by rw [rd₁₀, h.rd]) (by rw [wr₁₀, h.wr]))) fun t ht => ?_)
  obtain ecx₁₀ : s₁₀.gpr .ecx = St s₀ := by rw [u₁₀.other _ (by decide), u₉.other _ (by decide), w₈.gpr, w₇.gpr, r1₆]
  obtain eax₁₀ : s₁₀.gpr .eax = S s₀ := u₁₀.gpr
  obtain edx₁₀ : s₁₀.gpr .edx = W s₀ := by
    rw [u₁₀.other _ (by decide), u₉.gpr, w₈.gpr, w₇.gpr, u₆.other _ (by decide), u₅.other _ (by decide),
      u₄.other _ (by decide), u₃.other _ (by decide), u₁.other _ (by decide), h.esi]
  obtain esp₁₀ : s₁₀.gpr .esp = s₀.gpr .esp := by rw [g₁₀ _ (by decide), h.esp]
  obtain tg : ∀ r ∈ calleeSaved, t.gpr r = s.gpr r := fun r hr => by
    obtain hr' : r ∉ [Reg.eax, .ecx, .edx] := by
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [ht.callee r hr, g₁₀ r hr']
  obtain ft : Frame (chg s₀) (savedMem s₀ (S s₀)) t.mem := by
    refine f₁₀.trans (ht.mem.mono fun r hr => ?_)
    rw [ecx₁₀, eax₁₀, esp₁₀] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp
  simp only [chainOut]
  refine wp_addi fun t₁ v₁ => wp_subi fun t₂ v₂ z₂ => WP.block_nil ?_
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [v₂.other _ (by decide), v₁.other _ (by decide), tg _ (by simp [calleeSaved]), h.esi]
  · rw [v₂.other _ (by decide), v₁.other _ (by decide), tg _ (by simp [calleeSaved]), h.esp]
  · rw [v₂.other _ (by decide), v₁.gpr, tg _ (by simp [calleeSaved]), h.edi,
      show (8 : BitVec 32) = BitVec.ofNat 32 8 from rfl, Offset.add_add, show 8 * k + 8 = 8 * (k + 1) by omega_arith]
  · rw [v₂.gpr, v₁.other _ (by decide), tg _ (by simp [calleeSaved]), h.ebx,
      ofNat_sub_one (by omega_arith) (by omega_arith), Nat.sub_sub]
  · rw [v₂.rd, v₁.rd, ht.rd, rd₁₀, h.rd]
  · rw [v₂.wr, v₁.wr, ht.wr, wr₁₀, h.wr]
  · rw [v₂.mem, v₁.mem]; exact ft
  · rw [v₂.mem, v₁.mem, bytesAt8, ← ecx₁₀, ht.output, ← tdesWith_blockAt, edx₁₀, ecx₁₀,
      UPre.sched hp f₁₀, ← le8_readW, m₁₀, readW64_split, Mem.readW_writeW_self32, readW_lo_of_hi, c₀, c₁,
      ← BitVec.xor_append, ← readW64_split, ← readW64_split, le8_xor, le8_readW, le8_readW, h.state,
      UPre.data hp h.frame hk, take_succ_blks s₀ hk, chain_append, chain_single]
  · rw [z₂, v₁.other _ (by decide), tg _ (by simp [calleeSaved]), h.ebx,
      ofNat_sub_one (by omega_arith) (by omega_arith), Nat.sub_sub, Wp.ofNat_beq_zero (by omega_arith)]

theorem eval_ne' (s : State) : isa.eval .ne s = s.zf.map (!·) := rfl
theorem eval_e' (s : State) : isa.eval .e s = s.zf := rfl

theorem loop_ok {s₀ : State} (hp : UPre s₀) {k : Nat} (hk : k < N s₀) {s : State}
    (h : LInv s₀ k s) : WP isa (.loop updBody .ne) s (LInv s₀ (N s₀)) := by
  refine WP.loop (M := isa) (body := updBody) (c := .ne) (Q := LInv s₀ (N s₀))
    (fun (n : Nat) (t : State) => ∃ j, n = N s₀ - j ∧ j < N s₀ ∧ LInv s₀ j t) ?_ (N s₀ - k) s
    ⟨k, rfl, hk, h⟩
  rintro n s ⟨k, rfl, hk, h⟩
  refine WP.mono (body_ok hp hk h) fun s' ⟨h', z'⟩ => ?_
  by_cases hz : N s₀ - (k + 1) = 0
  · left
    refine ⟨by rw [eval_ne', z']; simp [hz], ?_⟩
    rwa [show N s₀ = k + 1 by omega_arith]
  · right
    refine ⟨by rw [eval_ne', z']; simp [hz], N s₀ - (k + 1), by omega_arith, k + 1, rfl, by omega_arith, h'⟩

/-! ## The whole function -/

/-- The arguments of the entry state, unchanged by saving the registers. -/
theorem UPre.arg_saved {s₀ : State} (hp : UPre s₀) {i : Nat} (hi : i < 5) :
    (savedMem s₀ (S s₀)).readW (argAddr s₀ i) 32 = arg s₀ i :=
  hp.arg_eq (Frame.refl _ _) hi

theorem prologue_wp {s₀ : State} (hp : UPre s₀) :
    WP isa (.block updPre) s₀ fun s => LInv s₀ 0 s ∧ s.zf = some (decide (N s₀ = 0)) := by
  have hsc := hp.scr_fit
  obtain hN : N s₀ < 2 ^ 32 := (arg s₀ 3).isLt
  rw [show updPre = .mov .eax (stk 20) :: (Spill.saveCode .eax saved ++
    ([.mov .esi (stk 4), .mov .edi (stk 12), .mov .ebx (stk 16),
      .alu .cmp .ebx (.imm 0)] : List Instr)) from rfl]
  simp only [stk]
  refine wp_arg (s₀ := s₀) 4 rfl rfl (hp.argIn rfl rfl (by decide)) rfl fun s₁ u₁ => ?_
  refine Spill.save_ofNat_ok saved saved_fits (by rw [u₁.gpr]; exact fits_of hp.scr_fit (by decide))
    (fun p hp' => ?_) fun s₂ u₂ => ?_
  · have hb := saved_bound p hp'
    have hsc' : (arg s₀ 4).toNat + 640 ≤ 2 ^ 32 := hp.scr_fit
    rw [u₁.gpr, u₁.wr]
    exact hp.inScr (by omega_arith) (by decide)
  obtain hm₂ : s₂.mem = savedMem s₀ (S s₀) := by
    rw [u₂.mem, u₁.mem, u₁.gpr, savedMem]
    exact Spill.saveMem_congr _ _ (fun _ _ => rfl) fun p hp' => u₁.other _ (saved_ne_eax p hp')
  obtain rd₃ : s₂.rd = s₀.rd := by rw [u₂.rd, u₁.rd]
  obtain wr₃ : s₂.wr = s₀.wr := by rw [u₂.wr, u₁.wr]
  obtain esp₃ : s₂.gpr .esp = s₀.gpr .esp := by rw [u₂.gpr, u₁.other _ (by decide)]
  refine wp_arg (s₀ := s₀) 0 rfl esp₃ (hp.argIn rd₃ wr₃ (by decide))
    (by rw [hm₂]; exact hp.arg_saved (by decide)) fun s₄ u₄ => ?_
  refine wp_arg (s₀ := s₀) 2 rfl (by rw [u₄.other _ (by decide), esp₃])
    (hp.argIn (by rw [u₄.rd, rd₃]) (by rw [u₄.wr, wr₃]) (by decide))
    (by rw [u₄.mem, hm₂]; exact hp.arg_saved (by decide)) fun s₅ u₅ => ?_
  refine wp_arg (s₀ := s₀) 3 rfl (by rw [u₅.other _ (by decide), u₄.other _ (by decide), esp₃])
    (hp.argIn (by rw [u₅.rd, u₄.rd, rd₃]) (by rw [u₅.wr, u₄.wr, wr₃]) (by decide))
    (by rw [u₅.mem, u₄.mem, hm₂]; exact hp.arg_saved (by decide)) fun s₆ u₆ =>
    wp_cmpi fun s₇ f₇ _ z₇ => WP.block_nil ?_
  obtain g₇ : ∀ r, r ≠ .eax → r ≠ .esi → r ≠ .edi → r ≠ .ebx → s₇.gpr r = s₀.gpr r :=
    fun r ha hs hd hx => by
      rw [f₇.gpr, u₆.other _ hx, u₅.other _ hd, u₄.other _ hs, u₂.gpr, u₁.other _ ha]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [f₇.gpr, u₆.other _ (by decide), u₅.other _ (by decide), u₄.gpr]
  · rw [g₇ _ (by decide) (by decide) (by decide) (by decide)]
  · rw [f₇.gpr, u₆.other _ (by decide), u₅.gpr]
    show Dp s₀ = Dp s₀ + BitVec.ofNat 32 (8 * 0); rw [show BitVec.ofNat 32 (8 * 0) = 0#32 from rfl, BitVec.add_zero]
  · rw [f₇.gpr, u₆.gpr, Nat.sub_zero]; simp [N]
  · rw [f₇.rd, u₆.rd, u₅.rd, u₄.rd, rd₃]
  · rw [f₇.wr, u₆.wr, u₅.wr, u₄.wr, wr₃]
  · rw [f₇.mem, u₆.mem, u₅.mem, u₄.mem, hm₂]; exact Frame.refl _ _
  · rw [List.take_zero, show Spec.Cmac.chain (ciph s₀) (Spec.Aes.bytesAt s₀.mem ((St s₀).setWidth 64) 8) [] =
      Spec.Aes.bytesAt s₀.mem ((St s₀).setWidth 64) 8 from rfl]
    rw [f₇.mem, u₆.mem, u₅.mem, u₄.mem, hm₂]
    exact bytesAt_frame (savedMem_frame s₀ (S s₀)) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact hp.st_scr.sub_right (Offset.sub_base _ (by decide))) (by decide)
  · rw [z₇, show s₆.gpr .ebx = arg s₀ 3 by rw [u₆.gpr],
      show ∀ x : BitVec 32, x - 0 = x from fun x => by simp,
      show arg s₀ 3 = BitVec.ofNat 32 (N s₀) by simp [N], Wp.ofNat_beq_zero hN]

theorem mid_wp {s₀ : State} (hp : UPre s₀) {s₁ : State} (h : LInv s₀ 0 s₁) (hz : s₁.zf = some (decide (N s₀ = 0))) :
    WP isa (.ite .e (.block []) (.loop updBody .ne)) s₁ (LInv s₀ (N s₀)) := by
  obtain ev : isa.eval .e s₁ = some (decide (N s₀ = 0)) := by rw [eval_e', hz]
  by_cases hn : N s₀ = 0
  · refine WP.ite true (by rw [ev, hn]; rfl) (fun _ => WP.block_nil ?_) (fun h => by cases h)
    rw [hn]; exact h
  · refine WP.ite false (by rw [ev]; simp [hn]) (fun h => by cases h) fun _ => ?_
    exact loop_ok hp (by omega_arith) h

/-- What changes is apart from the return address and the saved registers. -/
theorem UPre.ret_kept {s₀ : State} (hp : UPre s₀) {m : Mem} (hf : Frame (chg s₀) (savedMem s₀ (S s₀)) m) :
    m.readW ((s₀.gpr .esp).setWidth 64) 32 = s₀.mem.readW ((s₀.gpr .esp).setWidth 64) 32 := by
  rw [hf.readW (r := retR s₀) (Region.contains_self _ _) (fun r hr => ?_) (by decide)]
  · exact (savedMem_frame s₀ (S s₀)).readW (r := retR s₀) (Region.contains_self _ _) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact hp.ret_scr.sub_right (Offset.sub_base _ (by decide))) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hp.ret_st
    · exact hp.ret_scr.sub_right (Region.sub_prefix (by decide))
    · exact hp.ret_scr.sub_right (Offset.sub_base _ (by decide))
    · exact hp.b_ret.symm

theorem epilogue_wp {s₀ : State} (hp : UPre s₀) {s₂ : State} (h₂ : LInv s₀ (N s₀) s₂) :
    WP isa (.block (restore 20)) s₂ fun s' => s'.gpr .ebp = s₀.gpr .ebp → abiPreserved s₀ s' ∧ updateX86.post s₀ s' := by
  have hsc := hp.scr_fit
  refine WP.mono (restore_ok (i := 4) (g := s₀.gpr) h₂.esp (hp.argIn h₂.rd h₂.wr (by decide))
    (hp.arg_eq h₂.frame (by decide)) (show (S s₀).toNat + 100 ≤ 2 ^ 32 by omega_arith) (fun d h₁ h₂' => ?_)
    (saved_of (s₀ := s₀) fun d h₁ h₂' => ?_)) fun s' r' hbp =>
      ⟨restored r' h₂.esp (by rw [r'.mem]; exact hp.ret_kept h₂.frame) hbp, ?_⟩
  · rw [h₂.rd, h₂.wr, hp.rd, hp.wr]
    exact in_rw (r := scrR s₀) (by simp) (Offset.contains_base _ (by omega_arith) (by omega_arith))
  · refine h₂.frame.readW (r := ⟨(S s₀).setWidth 64 + BitVec.ofNat 64 d, 4⟩) (Region.contains_self _ _)
      (fun r hr => ?_) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (hp.st_scr.sub_right (Offset.sub_base _ (by omega_arith))).symm
    · exact Offset.disjoint_base _ (by omega_arith) (by omega_arith)
    · exact Offset.disjoint _ (d := d) (e := 128) (by omega_arith) (by omega_arith) (by omega_arith)
    · exact (hp.b_scr.sub_right (Offset.sub_base _ (by omega_arith))).symm
  · show Spec.Aes.bytesAt s'.mem ((St s₀).setWidth 64) 8 = Spec.Cmac.chain (ciph s₀) _ (blks s₀)
    rw [r'.mem, h₂.state, List.take_of_length_le (by simp [Spec.Cmac.blocksAt])]

theorem update_wp {s₀ : State} (h0 : updateX86.pre s₀) :
    WP isa update s₀ fun s' => abiPreserved s₀ s' ∧ updateX86.post s₀ s' := by
  obtain hp := UPre.of h0
  refine WP.of_fp (show noFp update = true by lit_decide) ?_
  exact WP.seq (WP.mono (prologue_wp hp) fun s₁ ⟨h₁, z₁⟩ =>
    WP.seq (WP.mono (mid_wp hp h₁ z₁) fun _ h₂ => epilogue_wp hp h₂))

end VG.Proof.CmacTripleDes.X86
