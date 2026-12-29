module

public import VerifiedGarbage.Proof.Framework.MatchLen
public import VerifiedGarbage.Proof.Framework.Arm.KeepFp
public import VerifiedGarbage.Impl.Hkdf.Arm.Fn
public import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
public import VerifiedGarbage.Proof.Framework.Arm.Scrub
public import VerifiedGarbage.Proof.Framework.Arm.ScrubProved
public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.HashTable.Basic
public import VerifiedGarbage.Proof.Hkdf.Arm.Expand
public import VerifiedGarbage.Proof.Hkdf.Arm.Extract
public import VerifiedGarbage.Proof.Hkdf.Arm.Key
public import VerifiedGarbage.Proof.Hkdf.Common
public import VerifiedGarbage.Proof.Hkdf.Local
public import VerifiedGarbage.Proof.Rsa.Arm.ScrubTab
import VerifiedGarbage.Proof.Framework.Arm.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Sha256.Stream
meta import VerifiedGarbage.Proof.Framework.Arm.FramedScrub
meta import VerifiedGarbage.Proof.Framework.Sig

/-!
# HKDF on 32-bit ARM: the contracts with the hash function as a table

As on AArch64 (`Proof/Hkdf/AArch64/Table.lean`): each function is one body,
which loads `D` and `B` from the table `hmac` and calls the table's
functions. For the variants `vs` whose tables it takes (`OK`: their
functions of the same name have the same code, their sizes fit the frames
(`HOk`), and each's streaming states are the specification's for its hash
function, `Streams`), the table of each `w` makes the body meet the
contract with `w` fixed (`keyR`, `key_correct`, `key_ct`). `keyTab` states
that contract for whichever of the tables `hmac` holds, on entry, which the
specification's contract with the tables of `vs` implies (`key_implies`).
A state meets it (`key_sat`): the buffers at fixed addresses, the stack
arguments at `0x9000`, the table of a variant at `0x300000`, the functions
of `vs` at distinct addresses (`symT`).
-/

@[expose] public section

namespace VG.Proof.Hkdf.Arm

open VG VG.Arm
open VG.Impl.Hkdf.Arm
open VG.Proof.HmacTable.Arm (HVar tables fnsOf names Coh tableOf mem_names tabOK_of held_tableOf
  hashAt_tableOf readW_sepW put6w put6w_held put6w_below put2w symT symT_distinct tA)

/-- What the registrations check of the variants whose tables the functions
take: the functions of the same name have the same code, there are fewer
than `2 ^ 24` names, there is one, and each's sizes fit the frames. -/
def OK (vs : List HVar) : Prop := Coh vs ∧ (names vs).length < 2 ^ 24 ∧ vs ≠ [] ∧ ∀ w ∈ vs, HOk w

/-- Each variant's streaming states are those the specification gives its
hash function (`Spec.Hkdf.streamingOf`). -/
def Streams (vs : List HVar) : Prop := ∀ w ∈ vs, Spec.Hkdf.streamingOf w.G = some w.ok.hH.SH

theorem tableRegion_eq (p : Addr) : Sig.tableRegion 32 p 6 = ⟨p, 24⟩ := rfl

theorem names_eq (vs : List HVar) : (List.map (fun x => x.fns) (tables vs)).flatten = names vs := rfl

theorem argAddr0 (s : State) : stackArgAddr s 0 = State.addr s.sp := by
  simp only [stackArgAddr, Nat.mul_zero, BitVec.add_zero]

/-- The table at `p` holds `w`'s. -/
abbrev HeldW (p : BitVec 32) (w : HVar) (s : State) : Prop :=
  Abi.tableHeld 32 s.mem (State.addr p) (FnTable.words isa s (tableOf w))

/-- The table's index, as the table of `w` holds it. -/
abbrev IdxW (p : BitVec 32) (w : HVar) (s : State) : Prop :=
  s.mem.readW (tA p 12) 32 = BitVec.ofNat 32 (Spec.HashTable.index w.G)

/-- The hash function a table of `w` names, and its streaming states. -/
theorem streams_of {vs : List HVar} (hS : Streams vs) {w : HVar} (hv : w ∈ vs) {m : Mem} {p : BitVec 32}
    (hp : p.toNat + 24 ≤ 2 ^ 32) (h : m.readW (tA p 12) 32 = BitVec.ofNat 32 (Spec.HashTable.index w.G))
    {H : Spec.Mgf1.Hash} {S : Spec.Hmac.StreamingHash} (hH : Spec.HmacTable.hashAt 32 m (State.addr p) = some H)
    (hSt : Spec.Hkdf.streamingOf H = some S) : S = w.ok.hH.SH := by
  obtain rfl := Option.some.inj (hH.symm.trans (hashAt_tableOf hp h))
  exact Option.some.inj (hSt.symm.trans (hS w hv))

/-! ## States that meet the contracts -/

/-- The words of `w`'s table. -/
def tw6 (vs : List HVar) (w : HVar) : List (BitVec 64) :=
  [(symT vs w.F.hiAnyN).setWidth 64, (symT vs w.F.H.updN).setWidth 64, (symT vs w.F.hfN).setWidth 64,
    BitVec.ofNat 64 (Spec.HashTable.index w.G), BitVec.ofNat 64 w.G.len,
    BitVec.ofNat 64 (Spec.HmacTable.blockSize w.G)]

/-- The memory `m` with the table of `w` at `0x300000`. -/
def tabMem (vs : List HVar) (w : HVar) (m : Mem) : Mem :=
  put6w m 0x300000 (((tw6 vs w).getD 0 0).setWidth 32) (((tw6 vs w).getD 1 0).setWidth 32)
    (((tw6 vs w).getD 2 0).setWidth 32) (((tw6 vs w).getD 3 0).setWidth 32) (((tw6 vs w).getD 4 0).setWidth 32)
    (((tw6 vs w).getD 5 0).setWidth 32)

/-- A state with the table of `w` at `0x300000`, the stack pointer at
`0x9000` and the memory below the table `m`. -/
def satS (vs : List HVar) (w : HVar) (g : Reg → BitVec 32) (m : Mem) (rd wr : List Region) : State where
  gpr := g
  sp := 0x9000
  n := false
  z := false
  c := false
  v := false
  mem := tabMem vs w m
  rd := rd
  wr := wr
  syms := symT vs

theorem satS_held (vs : List HVar) (w : HVar) (g : Reg → BitVec 32) (m : Mem) (rd wr : List Region) :
    HeldW 0x300000 w (satS vs w g m rd wr) := by
  rw [HeldW, show State.addr (0x300000 : BitVec 32) = 0x300000 by decide]
  exact put6w_held (ws := tw6 vs w) rfl

theorem satS_hash (vs : List HVar) (w : HVar) (g : Reg → BitVec 32) (m : Mem) (rd wr : List Region) :
    Spec.HmacTable.hashAt 32 (satS vs w g m rd wr).mem (State.addr (0x300000 : BitVec 32)) = some w.G :=
  hashAt_tableOf (by decide) (held_tableOf (by decide) (satS_held vs w g m rd wr)).2.1

/-- The stack arguments `w₀`, `w₁`, `w₂` at `0x9000`. -/
def put3w (m : Mem) (w₀ w₁ w₂ : BitVec 32) : Mem := (put2w m w₀ w₁).writeW 0x9008 w₂

theorem satS_arg (vs : List HVar) (w : HVar) (g : Reg → BitVec 32) (m : Mem) (rd wr : List Region) {i : Nat}
    (hi : i < 3) : stackArg (satS vs w g m rd wr) i = m.readW (State.addr (0x9000 + BitVec.ofNat 32 (4 * i))) 32 := by
  show (put6w m _ _ _ _ _ _ _).readW (State.addr (0x9000 + BitVec.ofNat 32 (4 * i))) 32 = _
  have : (State.addr (0x9000 + BitVec.ofNat 32 (4 * i))).toNat + 32 / 8 ≤ 0x300000 := by
    match i, hi with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
  rw [put6w_below (by decide) this]

theorem put3w_0 (m : Mem) (w₀ w₁ w₂ : BitVec 32) :
    (put3w m w₀ w₁ w₂).readW (State.addr (0x9000 + BitVec.ofNat 32 (4 * 0))) 32 = w₀ := by
  rw [show State.addr (0x9000 + BitVec.ofNat 32 (4 * 0)) = 0x9000 by decide]
  simp only [put3w, put2w]
  rw [readW_sepW (.inl (by decide)) (by decide) (by decide) (by decide),
    readW_sepW (.inl (by decide)) (by decide) (by decide) (by decide)]
  exact Mem.readW_writeW_self32 _ _ _

theorem put3w_1 (m : Mem) (w₀ w₁ w₂ : BitVec 32) :
    (put3w m w₀ w₁ w₂).readW (State.addr (0x9000 + BitVec.ofNat 32 (4 * 1))) 32 = w₁ := by
  rw [show State.addr (0x9000 + BitVec.ofNat 32 (4 * 1)) = 0x9004 by decide]
  simp only [put3w, put2w]
  rw [readW_sepW (.inl (by decide)) (by decide) (by decide) (by decide)]
  exact Mem.readW_writeW_self32 _ _ _

theorem put3w_2 (m : Mem) (w₀ w₁ w₂ : BitVec 32) :
    (put3w m w₀ w₁ w₂).readW (State.addr (0x9000 + BitVec.ofNat 32 (4 * 2))) 32 = w₂ := by
  rw [show State.addr (0x9000 + BitVec.ofNat 32 (4 * 2)) = 0x9008 by decide]
  exact Mem.readW_writeW_self32 _ _ _

theorem put2w_0 (m : Mem) (w₀ w₁ : BitVec 32) :
    (put2w m w₀ w₁).readW (State.addr (0x9000 + BitVec.ofNat 32 (4 * 0))) 32 = w₀ := by
  rw [show State.addr (0x9000 + BitVec.ofNat 32 (4 * 0)) = 0x9000 by decide]
  simp only [put2w]
  rw [readW_sepW (.inl (by decide)) (by decide) (by decide) (by decide)]
  exact Mem.readW_writeW_self32 _ _ _

theorem put2w_1 (m : Mem) (w₀ w₁ : BitVec 32) :
    (put2w m w₀ w₁).readW (State.addr (0x9000 + BitVec.ofNat 32 (4 * 1))) 32 = w₁ := by
  rw [show State.addr (0x9000 + BitVec.ofNat 32 (4 * 1)) = 0x9004 by decide]
  exact Mem.readW_writeW_self32 _ _ _

/-! ## `vg_hkdf_key` -/

/-- The contract on the arguments, with the tables of `vs`. -/
abbrev specKey (vs : List HVar) (W : Nat := kStack) : Contract isa :=
  Spec.Hkdf.keyContract (Arm.abi.withTables Spec.Hkdf.keySig [("hmac", tables vs)]) W

/-- The contract with the table of `w`, and its index. -/
def KeyW (vs : List HVar) (w : HVar) (s : State) : Prop :=
  (keyR w (fnsOf vs) (names vs) kStack).pre s ∧ IdxW (s.gpr .r3) w s

/-- The contract with whichever of the tables of `vs` the table at `r3` is. -/
def keyTab (vs : List HVar) : Contract isa where
  pre s := ∃ w ∈ vs, KeyW vs w s
  post s s' := ∀ H S, Spec.HmacTable.hashAt 32 s.mem (State.addr (s.gpr .r3)) = some H →
    Spec.Hkdf.streamingOf H = some S →
    Spec.Hkdf.Keyed S s'.mem (State.addr (s.gpr .r2))
      (Spec.Sha256.bytesAt s.mem (State.addr (s.gpr .r0)) (s.gpr .r1).toNat)
  pub s₁ s₂ := ∃ w ∈ vs, KeyW vs w s₁ ∧ KeyW vs w s₂ ∧ (keyR w (fnsOf vs) (names vs) kStack).pub s₁ s₂

section
variable {vs : List HVar}

theorem keyT_ok (hO : OK vs) (hS : Streams vs) {s : State} (h : (keyTab vs).pre s) :
    ∃ t s', Exec isa (key (fnsOf vs)) s t s' ∧ abiPreserved s s' ∧ (keyTab vs).post s s' := by
  obtain ⟨w, hv, hp, hix⟩ := h
  have p := kp_of hp
  obtain ⟨t, s', he, hg, hpost⟩ := key_correct p (hO.2.2.2 w hv)
  refine ⟨t, s', he, hg, fun H S hH hSt => ?_⟩
  rw [streams_of hS hv p.nt hix hH hSt]
  exact hpost

theorem keyT_ct (hO : OK vs) : ConstantTime isa (keyTab vs).pre (keyTab vs).pub (key (fnsOf vs)) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' _ _ ⟨w, hv, p₁, p₂, hpub⟩ e₁ e₂
  exact key_ct (hO.2.2.2 w hv) (mem_names hv).1 s₁ s₂ t₁ t₂ s₁' s₂' p₁.1 p₂.1 hpub e₁ e₂

/-- What the precondition says: the table is of one of `vs`, and with any
of them it holds, the contract on entry. -/
def KeyFacts (vs : List HVar) (s : State) : Prop :=
  (∃ w ∈ vs, HeldW (s.gpr .r3) w s) ∧ ∀ w ∈ vs, HeldW (s.gpr .r3) w s → KeyW vs w s

theorem key_pre (hO : OK vs) {s : State} (h : (specKey vs).pre s) : KeyFacts vs s := by
  sig_pre [Spec.Hkdf.keyContract, Spec.Hkdf.keySig, Spec.Hkdf.keyPre,
    Spec.HmacTable.param, Spec.HmacTable.wordCount, Spec.HmacTable.fns, Abi.withTables, Sig.wordIndex,
    Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, stackBelow, kStack, kFr, String.reduceEq,
    Option.map_some, List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq, exists_eq_left',
    List.append_nil, tableRegion_eq, names_eq] at h
  obtain ⟨hsp, -, ⟨Tb, hTb, hheld⟩, hpw, hrd, hwr, d1, d2, k1, k2, k3, n1, n2, n3, -⟩ := h
  obtain ⟨w₀, hv₀, rfl⟩ := List.mem_map.mp hTb
  refine ⟨⟨w₀, hv₀, hheld⟩, fun w hv hheld => ?_⟩
  have hh := held_tableOf n3 hheld
  rw [List.append_eq, List.append_nil] at hpw
  exact ⟨⟨hsp, hrd, hwr, d1, d2, k1, k2, k3, n1, n2, n3, hh.1, tabOK_of hO.1 hpw hv⟩, hh.2.1⟩

theorem key_pub {s₁ s₂ : State} (h₁ : KeyFacts vs s₁) (h₂ : KeyFacts vs s₂) (h : (specKey vs).pub s₁ s₂) :
    (keyTab vs).pub s₁ s₂ := by
  sig_pub [Spec.Hkdf.keyContract, Spec.Hkdf.keySig,
    Spec.HmacTable.param, Spec.HmacTable.wordCount, Spec.HmacTable.fns, Abi.withTables, Sig.wordIndex,
    Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, stackBelow, kStack, kFr, String.reduceEq,
    Option.map_some, List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq, exists_eq_left',
    List.append_nil, tableRegion_eq, names_eq] at h
  obtain ⟨hsp, hn, hT, e0, e1, e2, e3⟩ := h
  rw [List.append_eq, List.append_nil] at hn
  obtain ⟨⟨w, hv, hh⟩, f₁⟩ := h₁
  exact ⟨w, hv, f₁ w hv hh, h₂.2 w hv ((hT _ _ rfl rfl _ (List.mem_map_of_mem hv)).mp hh),
    hsp, e0, e1, e2, e3, hn⟩

/-- The contract with the tables of `vs`, given a state that meets it. -/
theorem key_implies (hO : OK vs) (hsat : ∃ s, (specKey vs).pre s) : (keyTab vs).Implies (specKey vs) := by
  refine ⟨fun s h => ?_, fun s s' h hp => ?_, fun s₁ s₂ h₁ h₂ hp => key_pub (key_pre hO h₁) (key_pre hO h₂) hp,
    hsat⟩
  · obtain ⟨⟨w, hv, hh⟩, f⟩ := key_pre hO h
    exact ⟨w, hv, f w hv hh⟩
  · sig_post [Spec.Hkdf.keyContract, Spec.Hkdf.keySig, Spec.Hkdf.keyPost,
      Spec.HmacTable.param, Spec.HmacTable.wordCount, Spec.HmacTable.fns, Abi.withTables, Sig.wordIndex,
      Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, stackBelow, kStack, kFr, String.reduceEq,
      Option.map_some, List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq, exists_eq_left',
      List.append_nil, tableRegion_eq, names_eq]
    exact fun H S a b => hp H S a b

/-- `key`'s arguments: `PRK` (32 bytes) at `0x1000`, `key` at `0x2000`, the
table at `0x300000`. -/
def keyG : Reg → BitVec 32
  | .r0 => 0x1000
  | .r1 => 32
  | .r2 => 0x2000
  | .r3 => 0x300000
  | _ => 0

/-- A state meeting the contract, with the table of a variant of `vs`. -/
def keySat (vs : List HVar) (w : HVar) : State :=
  satS vs w keyG (fun _ => 0) [⟨0x1000, 32⟩, ⟨0x300000, 24⟩] [⟨0x2000, 384⟩]

theorem key_sat (hO : OK vs) (hS : Streams vs) {W : Nat} (hW : W = kStack ∨ W = kStack + 8) :
    ∃ s, (specKey vs W).pre s := by
  obtain ⟨w, hv⟩ := List.exists_mem_of_ne_nil vs hO.2.2.1
  refine ⟨keySat vs w, ?_⟩
  have hG := satS_hash vs w keyG (fun _ => 0) [⟨0x1000, 32⟩, ⟨0x300000, 24⟩] [⟨0x2000, 384⟩]
  have hh := satS_held vs w keyG (fun _ => 0) [⟨0x1000, 32⟩, ⟨0x300000, 24⟩] [⟨0x2000, 384⟩]
  rcases hW with rfl | rfl
  all_goals
    sig_pre [Spec.Hkdf.keyContract, Spec.Hkdf.keySig, Spec.Hkdf.keyPre,
      Spec.HmacTable.param, Spec.HmacTable.wordCount, Spec.HmacTable.fns, Abi.withTables, Sig.wordIndex,
      Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, stackBelow, kStack, kFr, String.reduceEq,
      Option.map_some, List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq, exists_eq_left',
      List.append_nil, tableRegion_eq, names_eq]
    have hA : State.addr (0x9000 : BitVec 32) = 0x9000 := by decide
    simp only [keySat, satS, keyG, hA] at hG hh ⊢
    sig_and_intros
    all_goals first
      | decide
      | rfl
      | exact ⟨tableOf w, List.mem_map_of_mem hv, hh⟩
      | (rw [List.append_eq, List.append_nil]; exact symT_distinct hO.2.1)
      | exact Region.disjoint_of_sep (by
          simp only [Region.sep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; bv_omega)
      | bv_omega
      | (intro H hH
         obtain rfl := Option.some.inj (hH.symm.trans hG)
         rw [hS w hv]; rfl)

/-- `vg_hkdf_key`, with the tables of `vs`, meets `Spec.Hkdf.keyContract`. -/
theorem key_spec (hO : OK vs) (hS : Streams vs) : Verified Arm.target (key (fnsOf vs)) (specKey vs) :=
  Verified.of_correct (fun _ h => keyT_ok hO hS h) (keyT_ct hO) (key_implies hO (key_sat hO hS (.inl rfl)))

end

/-! ## `vg_hkdf_extract` -/

open Extract (extractR xStack xp_of)

/-- The contract on the arguments, with the tables of `vs`. -/
abbrev specExtract (vs : List HVar) (W : Nat := xStack) : Contract isa :=
  Spec.Hkdf.extractContract (Arm.abi.withTables Spec.Hkdf.extractSig [("hmac", tables vs)]) W

/-- The contract with the table of `w`, and its index. -/
def ExtractW (vs : List HVar) (w : HVar) (s : State) : Prop :=
  (extractR w (fnsOf vs) (names vs) xStack).pre s ∧ IdxW (stackArg s 2) w s

/-- The contract with whichever of the tables of `vs` the table, the third
stack argument, is. -/
def extractTab (vs : List HVar) : Contract isa where
  pre s := ∃ w ∈ vs, ExtractW vs w s
  post s s' := ∀ H F, Spec.HmacTable.hashAt 32 s.mem (State.addr (stackArg s 2)) = some H →
    Spec.HmacTable.hmacOf H = some F →
    Spec.Sha256.bytesAt s'.mem (State.addr (stackArg s 0)) H.len = Spec.Hkdf.extract F
      (Spec.Sha256.bytesAt s.mem (State.addr (s.gpr .r0)) (s.gpr .r1).toNat)
      (Spec.Sha256.bytesAt s.mem (State.addr (s.gpr .r2)) (s.gpr .r3).toNat)
  pub s₁ s₂ := ∃ w ∈ vs, ExtractW vs w s₁ ∧ ExtractW vs w s₂ ∧ (extractR w (fnsOf vs) (names vs) xStack).pub s₁ s₂

section
variable {vs : List HVar}

theorem extractT_ok (hO : OK vs) {s : State} (h : (extractTab vs).pre s) :
    ∃ t s', Exec isa (extract (fnsOf vs)) s t s' ∧ abiPreserved s s' ∧ (extractTab vs).post s s' := by
  obtain ⟨w, hv, hp, hix⟩ := h
  obtain ⟨t, s', he, hg, hpost⟩ := Extract.extract_correct (hO.2.2.2 w hv) hp
  refine ⟨t, s', he, hg, fun H F hH hF => ?_⟩
  obtain rfl := Option.some.inj (hH.symm.trans (hashAt_tableOf (xp_of hp).nt hix))
  obtain rfl := Option.some.inj (hF.symm.trans w.hmac)
  rw [w.glen]
  exact hpost

theorem extractT_ct (hO : OK vs) :
    ConstantTime isa (extractTab vs).pre (extractTab vs).pub (extract (fnsOf vs)) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' _ _ ⟨w, hv, p₁, p₂, hpub⟩ e₁ e₂
  have hn := mem_names hv
  exact Extract.extract_ct (hO.2.2.2 w hv) (fun n h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      exacts [hn.1, hn.2.1, hn.2.2])
    s₁ s₂ t₁ t₂ s₁' s₂' p₁.1 p₂.1 hpub e₁ e₂

/-- What the precondition says: the table is of one of `vs`, and with any
of them it holds, the contract on entry. -/
def ExtractFacts (vs : List HVar) (s : State) : Prop :=
  (∃ w ∈ vs, HeldW (stackArg s 2) w s) ∧ ∀ w ∈ vs, HeldW (stackArg s 2) w s → ExtractW vs w s

theorem extract_pre (hO : OK vs) {s : State} (h : (specExtract vs).pre s) : ExtractFacts vs s := by
  sig_pre [Spec.Hkdf.extractContract, Spec.Hkdf.extractSig, Spec.Hkdf.extractPre,
    Spec.HmacTable.param, Spec.HmacTable.wordCount, Spec.HmacTable.fns, Abi.withTables, Sig.wordIndex,
    Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, stackBelow, xStack, String.reduceEq,
    Option.map_some, List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq, exists_eq_left',
    List.append_nil, tableRegion_eq, names_eq, argAddr0] at h
  obtain ⟨hsp, h12, ⟨Tb, hTb, hheld⟩, hpw, hrd, hwr, d1, d2, d3, d4, k1, k2, k3, k4, k5, n1, n2, n3, n4, hP⟩ := h
  obtain ⟨w₀, hv₀, rfl⟩ := List.mem_map.mp hTb
  refine ⟨⟨w₀, hv₀, hheld⟩, fun w hv hheld => ?_⟩
  have hh := held_tableOf n4 hheld
  have hG : Spec.HmacTable.hashAt 32 s.mem (State.addr (stackArg s 2)) = some w.G := hashAt_tableOf n4 hh.2.1
  rw [List.append_eq, List.append_nil] at hpw
  exact ⟨⟨hsp, h12, hrd, hwr, d1, d2, d3, d4, k1, k2, k3, k4, k5, n1, n2, n3, n4,
    by rw [(hP _ hG).1, w.glen], hh.1, hh.2.2.2, tabOK_of hO.1 hpw hv⟩, hh.2.1⟩

theorem extract_pub {s₁ s₂ : State} (h₁ : ExtractFacts vs s₁) (h₂ : ExtractFacts vs s₂)
    (h : (specExtract vs).pub s₁ s₂) : (extractTab vs).pub s₁ s₂ := by
  sig_pub [Spec.Hkdf.extractContract, Spec.Hkdf.extractSig, Spec.Hkdf.extractPre,
    Spec.HmacTable.param, Spec.HmacTable.wordCount, Spec.HmacTable.fns, Abi.withTables, Sig.wordIndex,
    Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, stackBelow, xStack, String.reduceEq,
    Option.map_some, List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq, exists_eq_left',
    List.append_nil, tableRegion_eq, names_eq, argAddr0] at h
  obtain ⟨hsp, hn, hT, e0, e1, e2, e3, e4, e5, e6⟩ := h
  rw [List.append_eq, List.append_nil] at hn
  obtain ⟨⟨w, hv, hh⟩, f₁⟩ := h₁
  exact ⟨w, hv, f₁ w hv hh, h₂.2 w hv ((hT _ _ rfl rfl _ (List.mem_map_of_mem hv)).mp hh),
    hsp, e0, e1, e2, e3, e4, e5, e6, hn⟩

/-- The contract with the tables of `vs`, given a state that meets it. -/
theorem extract_implies (hO : OK vs) (hsat : ∃ s, (specExtract vs).pre s) :
    (extractTab vs).Implies (specExtract vs) := by
  refine ⟨fun s h => ?_, fun s s' h hp => ?_, fun s₁ s₂ h₁ h₂ hp =>
    extract_pub (extract_pre hO h₁) (extract_pre hO h₂) hp, hsat⟩
  · obtain ⟨⟨w, hv, hh⟩, f⟩ := extract_pre hO h
    exact ⟨w, hv, f w hv hh⟩
  · sig_post [Spec.Hkdf.extractContract, Spec.Hkdf.extractSig, Spec.Hkdf.extractPost,
      Spec.HmacTable.param, Spec.HmacTable.wordCount, Spec.HmacTable.fns, Abi.withTables, Sig.wordIndex,
      Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, stackBelow, xStack, String.reduceEq,
      Option.map_some, List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq, exists_eq_left',
      List.append_nil, tableRegion_eq, names_eq, argAddr0]
    exact fun H F a b => hp H F a b

/-- `extract`'s arguments: the salt and the input keying material (16 bytes
each) at `0x1000` and `0x2000`. -/
def extractG : Reg → BitVec 32
  | .r0 => 0x1000
  | .r1 => 16
  | .r2 => 0x2000
  | .r3 => 16
  | _ => 0

/-- A state meeting the contract, with the table of a variant `w` of `vs`:
`PRK` at `0x3000`. -/
def extractSat (vs : List HVar) (w : HVar) : State :=
  satS vs w extractG (put3w (fun _ => 0) 0x3000 (BitVec.ofNat 32 w.F.H.D) 0x300000)
    [⟨0x1000, 16⟩, ⟨0x2000, 16⟩, ⟨0x300000, 24⟩, ⟨0x9000, 12⟩] [⟨0x3000, w.F.H.D⟩]

theorem extract_sat (hO : OK vs) {W : Nat} (hW : W = xStack ∨ W = xStack + 24) :
    ∃ s, (specExtract vs W).pre s := by
  obtain ⟨w, hv⟩ := List.exists_mem_of_ne_nil vs hO.2.2.1
  have hD := Expand.D_le w
  refine ⟨extractSat vs w, ?_⟩
  have hG := satS_hash vs w extractG (put3w (fun _ => 0) 0x3000 (BitVec.ofNat 32 w.F.H.D) 0x300000)
    [⟨0x1000, 16⟩, ⟨0x2000, 16⟩, ⟨0x300000, 24⟩, ⟨0x9000, 12⟩] [⟨0x3000, w.F.H.D⟩]
  have hh := satS_held vs w extractG (put3w (fun _ => 0) 0x3000 (BitVec.ofNat 32 w.F.H.D) 0x300000)
    [⟨0x1000, 16⟩, ⟨0x2000, 16⟩, ⟨0x300000, 24⟩, ⟨0x9000, 12⟩] [⟨0x3000, w.F.H.D⟩]
  have a0 : stackArg (extractSat vs w) 0 = 0x3000 := by
    rw [extractSat, satS_arg _ _ _ _ _ _ (by decide), put3w_0]
  have a1 : stackArg (extractSat vs w) 1 = BitVec.ofNat 32 w.F.H.D := by
    rw [extractSat, satS_arg _ _ _ _ _ _ (by decide), put3w_1]
  have a2 : stackArg (extractSat vs w) 2 = 0x300000 := by
    rw [extractSat, satS_arg _ _ _ _ _ _ (by decide), put3w_2]
  have hDn : (BitVec.ofNat 32 w.F.H.D).toNat = w.F.H.D := by rw [BitVec.toNat_ofNat]; omega_using [hD]
  have hsp : (extractSat vs w).sp = 0x9000 := rfl
  have hsy : (extractSat vs w).syms = symT vs := rfl
  have hm : (extractSat vs w).mem = tabMem vs w (put3w (fun _ => 0) 0x3000 (BitVec.ofNat 32 w.F.H.D) 0x300000) :=
    rfl
  rcases hW with rfl | rfl
  all_goals
    sig_pre [Spec.Hkdf.extractContract, Spec.Hkdf.extractSig, Spec.Hkdf.extractPre,
      Spec.HmacTable.param, Spec.HmacTable.wordCount, Spec.HmacTable.fns, Abi.withTables, Sig.wordIndex,
      Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, stackBelow, xStack, String.reduceEq,
      Option.map_some, List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq, exists_eq_left',
      List.append_nil, tableRegion_eq, names_eq, argAddr0, a0, a1, a2, hsp, hsy]
    have hA : State.addr (0x9000 : BitVec 32) = 0x9000 := by decide
    simp only [extractSat, satS, extractG, hA] at hG hh a0 a1 a2 ⊢
    simp only [a0, a1, a2, hDn]
    sig_and_intros
    all_goals first
      | decide
      | rfl
      | exact ⟨tableOf w, List.mem_map_of_mem hv, hh⟩
      | (rw [List.append_eq, List.append_nil]; exact symT_distinct hO.2.1)
      | exact Region.disjoint_of_sep (by
          simp only [Region.sep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.reduceSetWidth,
            BitVec.reduceSub, BitVec.reduceToNat]
          omega_using [hD])
      | bv_omega
      | (intro H hH
         obtain rfl := Option.some.inj (hH.symm.trans hG)
         exact ⟨w.glen.symm, by rw [w.hmac]; rfl⟩)

/-- `vg_hkdf_extract`, with the tables of `vs`, meets `Spec.Hkdf.extractContract`. -/
theorem extract_spec (hO : OK vs) : Verified Arm.target (extract (fnsOf vs)) (specExtract vs) :=
  Verified.of_correct (fun _ h => extractT_ok hO h) (extractT_ct hO) (extract_implies hO (extract_sat hO (.inl rfl)))

end

/-! ## `vg_hkdf_expand` -/

open Expand (expandR eStack ep_of)

/-- The contract on the arguments, with the tables of `vs`. -/
abbrev specExpand (vs : List HVar) (W : Nat := eStack) : Contract isa :=
  Spec.Hkdf.expandContract (Arm.abi.withTables Spec.Hkdf.expandSig [("hmac", tables vs)]) W

/-- The contract with the table of `w`, and its index. -/
def ExpandW (vs : List HVar) (w : HVar) (s : State) : Prop :=
  (expandR w (fnsOf vs) (names vs) eStack).pre s ∧ IdxW (stackArg s 1) w s

/-- The contract with whichever of the tables of `vs` the table, the second
stack argument, is. -/
def expandTab (vs : List HVar) : Contract isa where
  pre s := ∃ w ∈ vs, ExpandW vs w s
  post s s' := Spec.Hkdf.expandPost 32 (State.addr (s.gpr .r0)) (State.addr (s.gpr .r1)) (s.gpr .r2)
    (State.addr (s.gpr .r3)) (stackArg s 0) (State.addr (stackArg s 1))
    s.mem s'.mem 0
  pub s₁ s₂ := ∃ w ∈ vs, ExpandW vs w s₁ ∧ ExpandW vs w s₂ ∧ (expandR w (fnsOf vs) (names vs) eStack).pub s₁ s₂

section
variable {vs : List HVar}

theorem expandT_ok (hO : OK vs) (hS : Streams vs) (hfp : noFp (expand (fnsOf vs)) = true) {s : State} (h : (expandTab vs).pre s) :
    ∃ t s', Exec isa (expand (fnsOf vs)) s t s' ∧ abiPreserved s s' ∧ (expandTab vs).post s s' := by
  obtain ⟨w, hv, hp, hix⟩ := h
  have nt := (ep_of hp).nt
  obtain ⟨t, s', he, hg, hpost⟩ := Expand.expand_correct (hO.2.2.2 w hv) hfp hp
  refine ⟨t, s', he, hg, _, _, hashAt_tableOf nt hix, hS w hv, fun prk hK => ?_⟩
  rw [w.glen]
  exact hpost prk hK

theorem expandT_ct (hO : OK vs) :
    ConstantTime isa (expandTab vs).pre (expandTab vs).pub (expand (fnsOf vs)) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' _ _ ⟨w, hv, p₁, p₂, hpub⟩ e₁ e₂
  have hn := mem_names hv
  exact Expand.expand_ct (hO.2.2.2 w hv) (fun n h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      exacts [hn.2.1, hn.2.2])
    s₁ s₂ t₁ t₂ s₁' s₂' p₁.1 p₂.1 hpub e₁ e₂

/-- What the precondition says: the table is of one of `vs`, and with any
of them it holds, the contract on entry. -/
def ExpandFacts (vs : List HVar) (s : State) : Prop :=
  (∃ w ∈ vs, HeldW (stackArg s 1) w s) ∧ ∀ w ∈ vs, HeldW (stackArg s 1) w s → ExpandW vs w s

theorem expand_pre (hO : OK vs) {s : State} (h : (specExpand vs).pre s) : ExpandFacts vs s := by
  sig_pre [Spec.Hkdf.expandContract, Spec.Hkdf.expandSig, Spec.Hkdf.expandPre,
    Spec.HmacTable.param, Spec.HmacTable.wordCount, Spec.HmacTable.fns, Abi.withTables, Sig.wordIndex,
    Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, stackBelow, eStack, String.reduceEq,
    Option.map_some, List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq, exists_eq_left',
    List.append_nil, tableRegion_eq, names_eq, argAddr0] at h
  obtain ⟨hsp, h8, ⟨Tb, hTb, hheld⟩, hpw, hrd, hwr, d1, d2, d3, d4, k1, k2, k3, k4, k5, n1, n2, n3, n4, hP⟩ := h
  obtain ⟨w₀, hv₀, rfl⟩ := List.mem_map.mp hTb
  refine ⟨⟨w₀, hv₀, hheld⟩, fun w hv hheld => ?_⟩
  have hh := held_tableOf n4 hheld
  have hG : Spec.HmacTable.hashAt 32 s.mem (State.addr (stackArg s 1)) = some w.G := hashAt_tableOf n4 hh.2.1
  rw [List.append_eq, List.append_nil] at hpw
  exact ⟨⟨hsp, h8, hrd, hwr, d1, d2, d3, d4, k1, k2, k3, k4, k5, n1, n2, n3, n4,
    by rw [← w.glen]; exact hP _ hG, hh.1, hh.2.2.1, hh.2.2.2, tabOK_of hO.1 hpw hv⟩, hh.2.1⟩

theorem expand_pub {s₁ s₂ : State} (h₁ : ExpandFacts vs s₁) (h₂ : ExpandFacts vs s₂)
    (h : (specExpand vs).pub s₁ s₂) : (expandTab vs).pub s₁ s₂ := by
  sig_pub [Spec.Hkdf.expandContract, Spec.Hkdf.expandSig, Spec.Hkdf.expandPre,
    Spec.HmacTable.param, Spec.HmacTable.wordCount, Spec.HmacTable.fns, Abi.withTables, Sig.wordIndex,
    Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, stackBelow, eStack, String.reduceEq,
    Option.map_some, List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq, exists_eq_left',
    List.append_nil, tableRegion_eq, names_eq, argAddr0] at h
  obtain ⟨hsp, hn, hT, e0, e1, e2, e3, e4, e5⟩ := h
  rw [List.append_eq, List.append_nil] at hn
  obtain ⟨⟨w, hv, hh⟩, f₁⟩ := h₁
  exact ⟨w, hv, f₁ w hv hh, h₂.2 w hv ((hT _ _ rfl rfl _ (List.mem_map_of_mem hv)).mp hh),
    hsp, e0, e1, e2, e3, e4, e5, hn⟩

/-- The contract with the tables of `vs`, given a state that meets it. -/
theorem expand_implies (hO : OK vs) (hsat : ∃ s, (specExpand vs).pre s) :
    (expandTab vs).Implies (specExpand vs) := by
  refine ⟨fun s h => ?_, fun s s' h hp => ?_, fun s₁ s₂ h₁ h₂ hp =>
    expand_pub (expand_pre hO h₁) (expand_pre hO h₂) hp, hsat⟩
  · obtain ⟨⟨w, hv, hh⟩, f⟩ := expand_pre hO h
    exact ⟨w, hv, f w hv hh⟩
  · sig_post [Spec.Hkdf.expandContract, Spec.Hkdf.expandSig, Spec.Hkdf.expandPost,
      Spec.HmacTable.param, Spec.HmacTable.wordCount, Spec.HmacTable.fns, Abi.withTables, Sig.wordIndex,
      Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, stackBelow, eStack, String.reduceEq,
      Option.map_some, List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq, exists_eq_left',
      List.append_nil, tableRegion_eq, names_eq, argAddr0]
    exact hp

/-- `expand`'s arguments: the states at `0x1000`, `info` (16 bytes) at
`0x2000`, `out` at `0x3000`. -/
def expandG : Reg → BitVec 32
  | .r0 => 0x1000
  | .r1 => 0x2000
  | .r2 => 16
  | .r3 => 0x3000
  | _ => 0

/-- A state meeting the contract, with the table of a variant `w` of `vs`:
16 bytes of `out`. -/
def expandSat (vs : List HVar) (w : HVar) : State :=
  satS vs w expandG (put2w (fun _ => 0) 16 0x300000)
    [⟨0x1000, 384⟩, ⟨0x2000, 16⟩, ⟨0x300000, 24⟩, ⟨0x9000, 8⟩] [⟨0x3000, 16⟩]

theorem expand_sat (hO : OK vs) {W : Nat} (hW : W = eStack ∨ W = eStack + 16) :
    ∃ s, (specExpand vs W).pre s := by
  obtain ⟨w, hv⟩ := List.exists_mem_of_ne_nil vs hO.2.2.1
  have hD0 := w.ok.hH.hD0
  refine ⟨expandSat vs w, ?_⟩
  have hG := satS_hash vs w expandG (put2w (fun _ => 0) 16 0x300000)
    [⟨0x1000, 384⟩, ⟨0x2000, 16⟩, ⟨0x300000, 24⟩, ⟨0x9000, 8⟩] [⟨0x3000, 16⟩]
  have hh := satS_held vs w expandG (put2w (fun _ => 0) 16 0x300000)
    [⟨0x1000, 384⟩, ⟨0x2000, 16⟩, ⟨0x300000, 24⟩, ⟨0x9000, 8⟩] [⟨0x3000, 16⟩]
  have a0 : stackArg (expandSat vs w) 0 = 16 := by
    rw [expandSat, satS_arg _ _ _ _ _ _ (by decide), put2w_0]
  have a1 : stackArg (expandSat vs w) 1 = 0x300000 := by
    rw [expandSat, satS_arg _ _ _ _ _ _ (by decide), put2w_1]
  have hsp : (expandSat vs w).sp = 0x9000 := rfl
  have hsy : (expandSat vs w).syms = symT vs := rfl
  rcases hW with rfl | rfl
  all_goals
    sig_pre [Spec.Hkdf.expandContract, Spec.Hkdf.expandSig, Spec.Hkdf.expandPre,
      Spec.HmacTable.param, Spec.HmacTable.wordCount, Spec.HmacTable.fns, Abi.withTables, Sig.wordIndex,
      Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, stackBelow, eStack, String.reduceEq,
      Option.map_some, List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq, exists_eq_left',
      List.append_nil, tableRegion_eq, names_eq, argAddr0, a0, a1, hsp, hsy]
    have hA : State.addr (0x9000 : BitVec 32) = 0x9000 := by decide
    simp only [expandSat, satS, expandG, hA] at hG hh a0 a1 ⊢
    simp only [a0, a1]
    sig_and_intros
    all_goals first
      | decide
      | rfl
      | exact ⟨tableOf w, List.mem_map_of_mem hv, hh⟩
      | (rw [List.append_eq, List.append_nil]; exact symT_distinct hO.2.1)
      | exact Region.disjoint_of_sep (by
          simp only [Region.sep, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, BitVec.reduceSetWidth,
            BitVec.reduceSub, BitVec.reduceToNat]
          omega_using [])
      | bv_omega
      | (intro H hH
         obtain rfl := Option.some.inj (hH.symm.trans hG)
         have h16 : (16 : BitVec 32).toNat = 16 := rfl
         rw [h16, w.glen]
         omega_using [hD0])

/-- `vg_hkdf_expand`, with the tables of `vs`, meets `Spec.Hkdf.expandContract`. -/
theorem expand_spec (hO : OK vs) (hS : Streams vs)
    (hfp : noFp (expand (fnsOf vs)) = true := by lit_decide) :
    Verified Arm.target (expand (fnsOf vs)) (specExpand vs) :=
  Verified.of_correct (fun _ h => expandT_ok hO hS hfp h) (expandT_ct hO) (expand_implies hO (expand_sat hO (.inl rfl)))

end

end VG.Proof.Hkdf.Arm

end

/-!
# HKDF on 32-bit ARM, without secret residue

As for deterministic ECDSA's signing (`Proof/Ecdsa/Rfc6979/Arm/Scrub.lean`):
each function, generic over the HMAC implementations its table holds, which
it calls indirectly, is emitted followed by a wipe of the stack its contract
reserves and instructions that set the registers a callee may change and the
flags to constants (`Impl.Hkdf.Arm.Fn`), and proven so by
`Arm.Scrub.verifiedScrubbedAll`. Its postcondition reads the memory on return
only within the buffers it writes (`keyOut`, `extractOut`, `expandOut`):
`key`'s through the streaming states' `Repr`, which depends on their bytes
alone (`Proof.Hkdf.streamingOf_local`), and `extract`'s `PRK` of the digest's
length, `prk_len` by the precondition. What the cleanup needs of the code
(`Arm.Scrub.scrubSideF`: its frames within the stack its contract reserves,
and indirect calls only of functions of its table) follows from the code's
shape (`CodeOkT`) and from what each HMAC implementation of the table states
of its own (`HVar.scrub`, `fnsOf_init`): no HMAC function's code is
evaluated.
-/

@[expose] public section

namespace VG.Proof.Hkdf.Arm.Scrub

open VG VG.Arm VG.Arm.Scrub
open VG.Impl.Hkdf.Arm
open VG.Impl.Ecdsa.Rfc6979.Arm (Fns)
open VG.Proof.HmacTable.Arm (HVar vars tables fnsOf CodeOkT.icallsK fnsOf_init fnsOf_upd fnsOf_fin)
open VG.Proof.Rsa.Arm.Scrub (CodeOkT CodeOkT.block CodeOkT.seq CodeOkT.ite CodeOkT.loop CodeOkT.alloc
  CodeOkT.push scrubSideF_ofT)
open VG.Proof.Hkdf.Arm (OK Streams specKey specExtract specExpand tableRegion_eq names_eq argAddr0)

/-! ## The postconditions read only the buffers -/

/-- `key`'s postcondition reads the memory on return only within `key`. -/
theorem keyOut (vs : List HVar) : PostOut (specKey vs) 0 :=
  postOut_of_local (ScrubAbi.plain.tables _ _) fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [prk, pl, key, hm], _ =>
      simp only [Spec.Hkdf.keySig, Sig.bufs, List.mem_cons, forall_eq_or_imp, Elem.size, Nat.mul_one] at hb
      intro H S hH hSt
      have hl : Proof.Hmac.ReprLocal S := Proof.Hkdf.streamingOf_local hSt
      have hS := Spec.Hkdf.streamingOf_stateBytes H S hSt
      obtain ⟨hi, ho⟩ := h H S hH hSt
      have keep : ∀ o, o + S.stateBytes ≤ 384 → ∀ i < S.stateBytes,
          m₂ (key + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = m₁ (key + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
        fun o ho i hi => (hb.2.1 _ (by
          rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
          exact Offset.contains_base _ (by omega_using [ho, hi]) (by omega_using [ho, hi]))).symm
      have k0 := keep 0 (by omega_using [hS])
      rw [BitVec.add_zero] at k0
      exact ⟨hl k0 hi, hl (keep 192 (by omega_using [hS])) ho⟩

/-- `extract`'s postcondition reads the memory on return only within `prk`,
of `prk_len` bytes, the digest's length by the precondition. -/
theorem extractOut (vs : List HVar) : PostOut (specExtract vs) 0 := by
  intro s u u' hs hp hm _
  sig_pre [Spec.Hkdf.extractContract, Spec.Hkdf.extractSig, Spec.Hkdf.extractPre,
    Spec.HmacTable.param, Spec.HmacTable.wordCount, Spec.HmacTable.fns, Abi.withTables, Sig.wordIndex,
    Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, stackBelow, Extract.xStack, String.reduceEq,
    Option.map_some, List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq, exists_eq_left',
    List.append_nil, tableRegion_eq, names_eq, argAddr0] at hs
  obtain ⟨-, -, -, -, -, hwr, -, -, -, -, -, -, -, -, -, -, -, n3, -, hP⟩ := hs
  sig_post [Spec.Hkdf.extractContract, Spec.Hkdf.extractSig, Spec.Hkdf.extractPost,
    Spec.HmacTable.param, Spec.HmacTable.wordCount, Spec.HmacTable.fns, Abi.withTables, Sig.wordIndex,
    Arm.abi, Arm.argRegs, Arm.reduceClassify, Arm.Loc.val, stackBelow, Extract.xStack, String.reduceEq,
    Option.map_some, List.getD_cons_succ, List.getD_cons_zero, Option.some.injEq, exists_eq_left',
    List.append_nil, tableRegion_eq, names_eq, argAddr0] at hp ⊢
  intro H F hH hF
  rw [← hp H F hH hF]
  have hl := (hP H hH).1
  refine Proof.Sha256.Stream.bytesAt_congr fun i hi => hm _ ⟨_, List.mem_append_right _ (by
    rw [hwr]; exact List.mem_singleton_self _), Offset.contains_base _ (by omega_using [hl, hi]) (by
      have := (stackArg s 0).isLt; omega_using [n3, hl, hi, this])⟩

/-- `expand`'s postcondition reads the memory on return only within `out`. -/
theorem expandOut (vs : List HVar) : PostOut (specExpand vs) 0 :=
  postOut_of_local (ScrubAbi.plain.tables _ _) fun vs m m₁ m₂ r hlen hb h => by
    match_len vs, hlen with
    | [key, info, il, out, ol, hm], _ =>
      simp only [Spec.Hkdf.expandSig, Sig.bufs, List.mem_cons, forall_eq_or_imp, Elem.size, Nat.mul_one] at hb
      obtain ⟨H, S, hH, hSt, result⟩ := h
      refine ⟨H, S, hH, hSt, fun prk hK => ?_⟩
      rw [result prk hK]
      exact congrArg some (Proof.Sha256.Stream.bytesAt_congr fun i hi => by
        have hi' : i < (ol.setWidth 32).toNat := hi
        have hw : (ol.setWidth 32).toNat ≤ ol.toNat := by rw [BitVec.toNat_setWidth]; exact Nat.mod_le _ _
        exact hb.2.2.1 _ (Offset.contains_base _ (by omega_using [hi', hw])
          (by have := (ol.setWidth 32).isLt; omega_using [hi', this])))

/-! ## What the cleanup needs of the code -/

section
variable {T : List String}

/-- A call through the table, whose frame leaves 16 bytes for the function
it calls. -/
theorem tcall_okT {t : Reg} {j : Nat} {ts : List (String × Prog isa)} {rs : List Reg} {r : Reg} {k n : Nat}
    (hk : 4 * rs.length ≤ n) (h16 : 16 ≤ n - 4 * rs.length) (h : ∀ p ∈ ts, CodeOk p.2 16 ∧ p.1 ∈ T)
    (hi : ((Instr.push rs).leavesFpK && (Instr.pop r k).leavesFpK) = true := by rfl) :
    CodeOkT (tcall t j ts rs r k) n T :=
  CodeOkT.seq CodeOkT.block (CodeOkT.push hk (CodeOkT.icallsK rfl h16 h) hi)

theorem key_okT {f : Fns} (hi : ∀ p ∈ f.init, CodeOk p.2 16 ∧ p.1 ∈ T) : CodeOkT (key f) (kFr + 32) T :=
  CodeOkT.alloc (by decide) (CodeOkT.seq CodeOkT.block
    (CodeOkT.seq (CodeOkT.push (by decide) (CodeOkT.icallsK rfl (by decide) hi)) CodeOkT.block))

theorem extract_okT {f : Fns} (hi : ∀ p ∈ f.init, CodeOk p.2 16 ∧ p.1 ∈ T)
    (hu : ∀ p ∈ f.upd, CodeOk p.2 16 ∧ p.1 ∈ T) (hf : ∀ p ∈ f.fin, CodeOk p.2 16 ∧ p.1 ∈ T) :
    CodeOkT (extract f) (xFr + 32) T :=
  CodeOkT.alloc (by decide) (CodeOkT.seq CodeOkT.block
    (CodeOkT.seq (tcall_okT (by decide) (by decide) hi) (CodeOkT.seq CodeOkT.block
    (CodeOkT.seq (tcall_okT (by decide) (by decide) hu) (CodeOkT.seq CodeOkT.block
    (CodeOkT.seq (tcall_okT (by decide) (by decide) hf) CodeOkT.block))))))

theorem block_okT {f : Fns} (hu : ∀ p ∈ f.upd, CodeOk p.2 16 ∧ p.1 ∈ T)
    (hf : ∀ p ∈ f.fin, CodeOk p.2 16 ∧ p.1 ∈ T) : CodeOkT (block f) 32 T :=
  CodeOkT.seq CodeOkT.block (CodeOkT.seq (CodeOkT.loop CodeOkT.block)
  (CodeOkT.seq CodeOkT.block (CodeOkT.seq (tcall_okT (by decide) (by decide) hu)
  (CodeOkT.seq CodeOkT.block (CodeOkT.seq (tcall_okT (by decide) (by decide) hu)
  (CodeOkT.seq CodeOkT.block (CodeOkT.seq (tcall_okT (by decide) (by decide) hu)
  (CodeOkT.seq CodeOkT.block (CodeOkT.seq (tcall_okT (by decide) (by decide) hf)
  (CodeOkT.seq CodeOkT.block (CodeOkT.seq (CodeOkT.loop CodeOkT.block) CodeOkT.block)))))))))))

theorem expand_okT {f : Fns} (hu : ∀ p ∈ f.upd, CodeOk p.2 16 ∧ p.1 ∈ T)
    (hf : ∀ p ∈ f.fin, CodeOk p.2 16 ∧ p.1 ∈ T) : CodeOkT (expand f) (eFr + 32) T :=
  CodeOkT.alloc (by decide) (CodeOkT.seq CodeOkT.block
    (CodeOkT.seq (CodeOkT.ite CodeOkT.block (CodeOkT.loop (block_okT hu hf))) CodeOkT.block))

end

/-! ## The registrations' variants -/

/-- The hash functions the registrations give meet what the functions need
of them. -/
theorem vars_ok : OK vars := by
  refine ⟨HmacTable.Arm.vars_coh, by decide, List.cons_ne_nil _ _, fun w hw => ?_⟩
  have hl := HmacTable.Arm.vars_macLen w hw
  simp only [vars, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl,
    Nat.le_of_ble_eq_true rfl, hl⟩

/-- Each variant's streaming states are the specification's. -/
theorem vars_streams : Streams vars := by
  intro w hw
  simp only [vars, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

/-- `vg_hkdf_key` as emitted, cleanup included (`Impl.Hkdf.Arm.Fn.key`),
with the tables of the registrations' variants: it meets its contract in
constant time and returns without secret residue. -/
theorem key_scrubbedV :
    VerifiedScrubbed target (Impl.Hkdf.Arm.Fn.key (fnsOf vars)) (specKey vars (kStack + 8)) 0 :=
  VG.Arm.Rec.framedAll (api := Spec.Hkdf.keyApi)
    { tables := [("hmac", tables vars)]
      code := key (fnsOf vars)
      verified := Proof.Hkdf.Arm.key_spec vars_ok vars_streams }
    (keyOut vars) (scrubSideF_ofT (key_okT (fnsOf_init vars)) (by decide))
    (Proof.Hkdf.key_local _) (key_sat vars_ok vars_streams (.inr rfl))

/-- `vg_hkdf_extract` as emitted, with the tables of the registrations'
variants. -/
theorem extract_scrubbedV :
    VerifiedScrubbed target (Impl.Hkdf.Arm.Fn.extract (fnsOf vars)) (specExtract vars (Extract.xStack + 24)) 0 :=
  VG.Arm.Rec.framedAll (api := Spec.Hkdf.extractApi)
    { tables := [("hmac", tables vars)]
      code := extract (fnsOf vars)
      verified := Proof.Hkdf.Arm.extract_spec vars_ok }
    (extractOut vars)
    (scrubSideF_ofT (extract_okT (fnsOf_init vars) (fnsOf_upd vars) (fnsOf_fin vars)) (by decide))
    (Proof.Hkdf.extract_local _) (extract_sat vars_ok (.inr rfl))

/-- `vg_hkdf_expand` as emitted, with the tables of the registrations'
variants. -/
theorem expand_scrubbedV :
    VerifiedScrubbed target (Impl.Hkdf.Arm.Fn.expand (fnsOf vars)) (specExpand vars (Expand.eStack + 16)) 0 :=
  VG.Arm.Rec.framedAll (api := Spec.Hkdf.expandApi)
    { tables := [("hmac", tables vars)]
      code := expand (fnsOf vars)
      verified := Proof.Hkdf.Arm.expand_spec vars_ok vars_streams }
    (expandOut vars) (scrubSideF_ofT (expand_okT (fnsOf_upd vars) (fnsOf_fin vars)) (by decide))
    (Proof.Hkdf.expand_local _) (expand_sat vars_ok (.inr rfl))

end VG.Proof.Hkdf.Arm.Scrub
