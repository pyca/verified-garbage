module

public import VerifiedGarbage.Impl.RsaKeyGen.Arm.Candidate
public import VerifiedGarbage.Proof.Framework.Arm.StackScratchConsts
public import VerifiedGarbage.Proof.Framework.Arm.TaintSym
public import VerifiedGarbage.Proof.Rsa.Arm.Stage.VP
import VerifiedGarbage.Proof.Framework.Arm.Syms
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.Proof.X25519.Arm.Instr
import VerifiedGarbage.Proof.RsaKeyGen.Arm.Cand.Instr
import VerifiedGarbage.Proof.Framework.GetElem

/-! # The ARM trial-division table -/

@[expose] public section

namespace VG.Proof.RsaKeyGen.Arm.TrialTable

open VG VG.Arm VG.Impl.RsaKeyGen.Arm.Candidate VG.Impl.Rsa.Arm.Keys

theorem words_length : trialWords.length = 256 := by
  simp only [trialWords, List.length_map, List.length_range]

theorem read32_extract (m : Mem) (a : Addr) {k : Nat} (hk : k < 2) :
    m.readW (a + BitVec.ofNat 64 (4 * k)) 32 = (m.readW a 64).extractLsb' (32 * k) 32 := by
  change m.read (a + BitVec.ofNat 64 (4 * k)) 4 = (m.read a 8).extractLsb' (32 * k) 32
  apply Mem.read_eq_of_bytes
  intro i hi
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, ← Mem.extractLsb'_read m a (n := 8) (j := 4 * k + i)
    (by omega_using [hk, hi])]
  ext d hd
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [show 8 * i + d < 32 by omega_using [hi, hd], decide_true, Bool.true_and]
  congr 1
  omega_using []

/-- Each little-endian word read by the trial loop is the corresponding
pair of primes. -/
theorem read_word {s : State} {st j : Nat} (h : ConstsOk trialConsts st s) (hj : j < 512) :
    s.mem.readW (State.addr (s.syms trialSym + BitVec.ofNat 32 (4 * j))) 32 =
      BitVec.ofNat 32 (tabWord32 j) := by
  have hmem : (trialSym, trialWords) ∈ trialConsts := List.mem_cons_self
  have k : j / 2 < 256 := by omega_using [hj]
  have hFit : (s.syms trialSym).toNat + 2048 ≤ 2 ^ 32 := by
    simpa only [words_length, Nat.reduceMul] using h.fit hmem
  have h64 := h.readW hmem (i := j / 2) (by rwa [words_length])
  have index : trialWords.getD (j / 2) 0 =
      BitVec.ofNat 32 (tabWord32 (2 * (j / 2) + 1)) ++ BitVec.ofNat 32 (tabWord32 (2 * (j / 2))) := by
    simp only [trialWords, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range k,
      Option.map_some, Option.getD_some]
  rw [index] at h64
  have haddr : State.addr (s.syms trialSym + BitVec.ofNat 32 (4 * j)) =
      State.addr (s.syms trialSym + BitVec.ofNat 32 (8 * (j / 2))) +
        BitVec.ofNat 64 (4 * (j % 2)) := by
    rw [symAddr_add (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 4 * j < 2 ^ 32 by omega_using [hj])]; omega_using [hFit, hj]),
      symAddr_add (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * (j / 2) < 2 ^ 32 by omega_using [k])]; omega_using [hFit, k])]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 4 * j < 2 ^ 32 by omega_using [hj]),
      Nat.mod_eq_of_lt (show 8 * (j / 2) < 2 ^ 32 by omega_using [k]), BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    congr 2
    omega_using []
  rw [haddr, read32_extract _ _ (by omega_using []), h64]
  have alt : j % 2 = 0 ∨ j % 2 = 1 := by omega_using []
  rcases alt with h0 | h1
  · rw [h0, Nat.mul_zero, BitVec.extractLsb'_append_eq_right, show 2 * (j / 2) = j by omega_using [h0]]
  · rw [h1, Nat.mul_one, BitVec.extractLsb'_append_eq_left, show 2 * (j / 2) + 1 = j by omega_using [h1]]

/-- The table's bounds, read permission, and words in a trial state. -/
structure Ready (base : BitVec 32) (read : List Region) (m : Mem) : Prop where
  fits : base.toNat + 2048 ≤ 2 ^ 32
  region : (⟨State.addr base, 2048⟩ : Region) ∈ read
  value : ∀ j < 512, m.readW (State.addr (base + BitVec.ofNat 32 (4 * j))) 32 =
    BitVec.ofNat 32 (tabWord32 j)

theorem ready_consts {s : State} {stack : Nat} (h : ConstsOk trialConsts stack s) :
    Ready (s.syms trialSym) s.rd s.mem := by
  have hm : (trialSym, trialWords) ∈ trialConsts := List.mem_cons_self
  have hr : (⟨State.addr (s.syms trialSym), 2048⟩ : Region) ∈ s.rd.drop (s.rd.length - trialConsts.length) := by
    rw [h.1]
    show (⟨_, 2048⟩ : Region) ∈ Abi.constRegions (symAddr s) trialConsts
    rw [trialConsts, Abi.constRegions_cons, words_length]
    exact List.mem_cons_self
  exact ⟨by simpa only [words_length, Nat.reduceMul] using h.fit hm, List.mem_of_mem_drop hr, fun _ hj => read_word h hj⟩

theorem Ready.read {base : BitVec 32} {rd wr : List Region} {m : Mem} (h : Ready base rd m)
    {j : Nat} (hj : j < 512) : InRegions (rd ++ wr) (State.addr (base + BitVec.ofNat 32 (4 * j))) 4 := by
  have fit := h.fits
  refine ⟨_, List.mem_append_left _ h.region, ?_⟩
  rw [addr_add (by omega_using [fit, hj])]
  exact Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj])

theorem Ready.frame {base : BitVec 32} {rd : List Region} {m m' : Mem} (h : Ready base rd m)
    {rs : List Region} (f : Frame rs m m') (d : ∀ r ∈ rs, (⟨State.addr base, 2048⟩ : Region).Disjoint r) :
    Ready base rd m' := by
  refine ⟨h.fits, h.region, fun j hj => ?_⟩
  have fit := h.fits
  refine (f.readW (r := ⟨State.addr base, 2048⟩) ?_ d (by decide)).trans (h.value j hj)
  rw [addr_add (by omega_using [fit, hj])]
  exact Offset.contains_base _ (by omega_using [hj]) (by omega_using [hj])

/-- Read-only table memory for contract witnesses, at 0x100000. -/
@[irreducible] def witnessTable : Mem := constMem 0x100000 trialWords

def witnessMem (fallback : Mem) : Mem := fun a =>
  if 0x100000 ≤ a.toNat ∧ a.toNat < 0x100800 then witnessTable a else fallback a

theorem witness_word (fallback : Mem) {j : Nat} (hj : j < trialWords.length) :
    (witnessMem fallback).readW (0x100000 + BitVec.ofNat 64 (8 * j)) 64 = trialWords.getD j 0 := by
  have held : witnessTable.readW (0x100000 + BitVec.ofNat 64 (8 * j)) 64 = trialWords.getD j 0 := by
    unfold witnessTable
    exact constMem_held 0x100000 trialWords (by rw [words_length]; decide) j hj
  rw [← held]
  refine Mem.readW_congr fun i hi => ?_
  rw [words_length] at hj
  change i < 8 at hi
  have e : (0x100000 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i).toNat = 0x100000 + 8 * j + i := by
    rw [Offset.add_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [show (1048576 : Addr).toNat = 1048576 from rfl]
    rw [Nat.mod_eq_of_lt (by omega_using [hj, hi]), Nat.mod_eq_of_lt (by omega_using [hj, hi])]
    omega_arith
  rw [witnessMem, ite_eq_left (by rw [e]; omega_using [hj, hi])]

theorem witness_regions {s : State} (h : s.syms trialSym = 0x100000) :
    constRegs trialConsts s = [⟨0x100000, 2048⟩] := by
  rw [show constRegs trialConsts s = Abi.constRegions (symAddr s) trialConsts from rfl,
    trialConsts, Abi.constRegions_cons, words_length, show symAddr s trialSym = 0x100000 from congrArg State.addr h]
  rfl

theorem witness_consts {s : State} {stack : Nat} (hsy : s.syms trialSym = 0x100000) {fallback : Mem}
    (hm : s.mem = witnessMem fallback)
    (rd : s.rd.drop (s.rd.length - trialConsts.length) = [⟨0x100000, 2048⟩])
    (wr : ∀ r ∈ s.wr, (⟨0x100000, 2048⟩ : Region).Disjoint r)
    (st : ∀ r ∈ abi.reserved stack s, (⟨0x100000, 2048⟩ : Region).Disjoint r) :
    ConstsOk trialConsts stack s := by
  have tbl := witness_regions hsy
  refine ⟨rd.trans tbl.symm, ?_, ?_, ?_⟩
  · intro c hc j hj
    obtain rfl := List.mem_singleton.mp hc
    change s.mem.readW (symAddr s trialSym + BitVec.ofNat 64 (8 * j)) 64 = trialWords.getD j 0
    rw [hm, show symAddr s trialSym = 0x100000 from congrArg State.addr hsy]
    exact witness_word fallback hj
  · rw [tbl]
    rintro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨by decide, wr, st⟩
  · rw [tbl]
    rintro r hr
    obtain rfl := List.mem_singleton.mp hr
    decide

open VG.Proof.X25519.Arm VG.Proof.RsaKeyGen.Arm.Cand in
/-- The loop starts with exactly the public word count for its width. -/
theorem init_ok {W : Nat} {s : State} (hw : W < 2 ^ 32) (r9 : s.gpr .r9 = BitVec.ofNat 32 W) :
    WP isa (.block trialInit) s fun t => VG.Proof.X25519.Arm.Rest [.r1, .r11, .lr] s t ∧
      t.mem = s.mem ∧ t.gpr .lr = BitVec.ofNat 32 (if 35 ≤ W then 512 else 256) ∧ t.gpr .r11 = 0 := by
  simp only [trialInit, bigW, List.cons_append, List.nil_append]
  refine wp_subsC (op2_imm (by decide)) fun s3 u3 c3 => wp_movC (op2_imm (by decide)) fun s4 u4 c4 =>
    wp_adc (op2_imm (by decide)) fun s5 u5 => wp_mov (op2_lsl (by decide)) fun s6 u6 =>
      wp_dp (op2_imm (by decide)) fun s7 u7 => wp_mov (op2_imm (by decide)) fun s8 u8 => WP.block_nil ?_
  refine ⟨(u3.rest (by simp)).trans ((u4.rest (by simp)).trans ((u5.rest (by simp)).trans
    ((u6.rest (by simp)).trans ((u7.rest (by simp)).trans (u8.rest (by simp)))))), ?_, ?_, u8.gpr⟩
  · rw [u8.mem, u7.mem, u6.mem, u5.mem, u4.mem, u3.mem]
  · rw [u8.other _ (by decide), u7.gpr, dpVal, u6.gpr, u5.gpr, u4.gpr, c4, c3, r9]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, ofNat_toNat_lt hw]
    by_cases h35 : 35 ≤ W <;> simp [h35] <;> omega_arith

end VG.Proof.RsaKeyGen.Arm.TrialTable

namespace VG.Proof.Rsa.Arm.Recover.VP

open VG VG.Arm VG.Impl.RsaKeyGen.Arm.Candidate

/-- An arithmetic stage preserves the address of the prime table. -/
theorem keepTrialSym {F G : State → State → Prop} {code : Prog isa} {base : BitVec 32}
    (h : VP F code G) :
    VP (fun σ s => F σ s ∧ s.syms trialSym = base) code (fun σ s => G σ s ∧ s.syms trialSym = base) :=
  ⟨fun σ s hs => VG.Arm.WP.mono_syms (h.wp σ s hs.1) (fun t ht hs' => ⟨ht, (congrFun hs' _).trans hs.2⟩),
    fun s t tr u s' t' ⟨σ, τ, hs, ht⟩ e₁ e₂ => by
      obtain ⟨he, σ', τ', hs', ht'⟩ := h.ct s t tr u s' t' ⟨σ, τ, hs.1, ht.1⟩ e₁ e₂
      exact ⟨he, σ', τ', ⟨hs', (congrFun (VG.Arm.Exec.syms e₁) _).trans hs.2⟩,
        ⟨ht', (congrFun (VG.Arm.Exec.syms e₂) _).trans ht.2⟩⟩⟩

end VG.Proof.Rsa.Arm.Recover.VP
