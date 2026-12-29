module

public import VerifiedGarbage.Proof.SlhDsa.X86.Sha2HashCall
public import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Contract
public import VerifiedGarbage.Proof.Sha256.X86.Contract
public import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Sha2Build
import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Sha2Verified
import VerifiedGarbage.Proof.MlKem.X86.Common
import VerifiedGarbage.Proof.Sha256.Stream
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.NativeTaint
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Proof.SlhDsa.X86.NoSp
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.SlhDsa.X86.NoSp
meta import VerifiedGarbage.Proof.SlhDsa.X86.Sha2HashCall
meta import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Contract
meta import VerifiedGarbage.Proof.Sha256.X86.Contract
meta import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Sha2Build
meta import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Sha2Verified
meta import VerifiedGarbage.Proof.MlKem.X86.Common
meta import VerifiedGarbage.Proof.Sha256.Stream
meta import VerifiedGarbage.Proof.Framework.Covers
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.Framework.NativeTaint
meta import VerifiedGarbage.Impl.SlhDsa.X86.Sha2
import VerifiedGarbage.Proof.SlhDsa.X86.Copy
public import VerifiedGarbage.Proof.Framework.X86.SseTaint
meta import VerifiedGarbage.Proof.SlhDsa.X86.Copy
meta import VerifiedGarbage.Proof.Framework.X86.SseTaint

/-!
# SLH-DSA (SHA2) on x86 (32-bit): the hash value after `PK.seed`'s block

Untrusted: everything here is checked by Lean. `midState`
(`Impl/SlhDsa/X86/Sha2.lean`) stores SHA-256's initial hash value at
`work + 1600`, the block `PK.seed ‖ toByte(0, 48)` at `oBlk` (`midPrep`), and
calls the compression function on them, with its scratch space after the
block: afterwards `work + 1600` holds the hash value after the block
(`MidTable`), which SHA2's `thash4` reads.

It runs in the body of a leaf (key generation's, signing's or
verification's), which `MEnv` describes as `Sha2Hash.HEnv` does for the
hashes of the message, with only what this needs (`MEnv.ofHEnv` makes one
of an `HEnv`): the entry state's facts (`Pre`), its public data (`Pub`), a
context `C` that holds in the body, where `ebx` is `scratch` and `esp` the
body's, kept by register moves and by writes to `Free` regions, among them
the hash value's 32 bytes, the block and the compression function's
scratch space (`oBlk`, 176 bytes), and the 48 bytes below `esp`.
`midState_piece` is the whole as a piece, over any compression function
verified against `Proof.Sha256.compressX86` that uses no stack: the prologue
(`prep_wp`, its constant time by the taint analysis from `esp` and `ebx`),
then the call in a frame of its arguments (`Piece.callWith`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Sha2Mid

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (Piece)
open VG.Spec.Sha256 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)
open VG.Impl.SlhDsa.X86.Sha2 (oMid oBlk oCScr midPrep)
open VG.Proof.SlhDsa.X86.Thash4Sha2 (Cont cont_writeW32)
open VG.Proof.Sha256 (md)

/-- See the module documentation. -/
structure MEnv where
  Pre : State → Prop
  Pub : State → State → Prop
  C : State → State → Prop
  Free : State → Region → Prop
  /-- `scratch`, and `esp` in the body. -/
  S : State → BitVec 32
  E : State → BitVec 32
  ebx : ∀ {s₀ t}, Pre s₀ → C s₀ t → t.gpr .ebx = S s₀
  esp : ∀ {s₀ t}, Pre s₀ → C s₀ t → t.gpr .esp = E s₀
  keep : ∀ {s₀ t t'} {rs : List Region}, Pre s₀ → C s₀ t → t'.rd = t.rd → t'.wr = t.wr →
    t'.gpr .ebx = t.gpr .ebx → t'.gpr .esp = t.gpr .esp → Frame rs t.mem t'.mem → (∀ r ∈ rs, Free s₀ r) → C s₀ t'
  scrW : ∀ {s₀ t}, Pre s₀ → C s₀ t → (⟨(S s₀).setWidth 64, 65536⟩ : Region) ∈ t.wr
  nS : ∀ {s₀}, Pre s₀ → (S s₀).toNat + 65536 ≤ 2 ^ 32
  sp : ∀ {s₀}, Pre s₀ → 48 ≤ (E s₀).toNat
  stkFree : ∀ {s₀}, Pre s₀ → Free s₀ (below (E s₀) 48)
  stkScr : ∀ {s₀}, Pre s₀ → (below (E s₀) 48).Disjoint ⟨(S s₀).setWidth 64, 65536⟩
  midFree : ∀ {s₀}, Pre s₀ → Free s₀ ⟨(S s₀).setWidth 64 + BitVec.ofNat 64 oMid, 32⟩
  blkFree : ∀ {s₀}, Pre s₀ → Free s₀ ⟨(S s₀).setWidth 64 + BitVec.ofNat 64 oBlk, 176⟩
  pub : ∀ {s₀ s₀'}, Pre s₀ → Pre s₀' → Pub s₀ s₀' → S s₀ = S s₀' ∧ E s₀ = E s₀'

/-- The environment of the hashes of the message, where the hash value's and
the block's bytes are free. -/
def MEnv.ofHEnv (H : Sha2Hash.HEnv)
    (hm : ∀ {s₀}, H.Pre s₀ → H.Free s₀ ⟨(H.S s₀).setWidth 64 + BitVec.ofNat 64 oMid, 32⟩)
    (hb : ∀ {s₀}, H.Pre s₀ → H.Free s₀ ⟨(H.S s₀).setWidth 64 + BitVec.ofNat 64 oBlk, 176⟩) : MEnv where
  Pre := H.Pre
  Pub := H.Pub
  C := H.C
  Free := H.Free
  S := H.S
  E := H.E
  ebx := H.ebx
  esp := H.esp
  keep := H.keep
  scrW := H.scrW
  nS := H.nS
  sp := H.sp
  stkFree := H.stkFree
  stkScr := H.stkScr
  midFree := hm
  blkFree := hb
  pub h₀ h₀' hq := ⟨(H.pub h₀ h₀' hq).1, (H.pub h₀ h₀' hq).2.1⟩

/-! ## The bytes -/

/-- Byte `j` of SHA-256's initial hash value as `[u32; 8]`. -/
def h0Byte (j : Nat) : Byte := (Spec.Sha256.H0[j / 4]!).extractLsb' (8 * (j % 4)) 8

/-- SHA-256's initial hash value, from its bytes. -/
theorem stateAt_h0 {m : Mem} {p : Addr} (h : Cont m p h0Byte 32) : Spec.Sha256.stateAt m p = Spec.Sha256.H0 := by
  apply Vector.ext; intro j hj
  simp only [Spec.Sha256.stateAt, Vector.getElem_ofFn, Mem.readW]
  have e : (m.read (p + BitVec.ofNat 64 (4 * j)) (32 / 8)) = Spec.Sha256.H0[j]! := by
    refine Mem.read_eq_of_bytes fun i hi => ?_
    rw [Thash4Sha2.add_ofNat, h _ (by omega_using [hi, hj]), h0Byte, show (4 * j + i) / 4 = j by omega_using [hi],
      show (4 * j + i) % 4 = i by omega_using [hi]]
  rw [e, BitVec.setWidth_eq, getElem!_pos Spec.Sha256.H0 j hj]

/-- The block `pk ‖ toByte(0, 48)`, byte `j`. -/
abbrev blkByte (pk : List Byte) (j : Nat) : Byte := (pk ++ Spec.SlhDsa.toByte 0 48).getD j 0

theorem cont_frame {m m' : Mem} {B : Addr} {f : Nat → Byte} {k : Nat} {rs : List Region} (h : Cont m B f k)
    (hf : Frame rs m m') (hd : ∀ j < k, ∀ r ∈ rs, ¬ r.Contains (B + BitVec.ofNat 64 j) 1) : Cont m' B f k :=
  fun j hj => (hf _ (hd j hj)).trans (h j hj)

/-! ## The code -/

/-- `midPrep` for `n = 16` is SHA2-128s's. -/
theorem midPrep_eq {p : Spec.SlhDsa.Params} (h16 : p.n = 16) : midPrep p = midPrep Spec.SlhDsa.sha2_128s := by
  unfold midPrep; rw [h16]; rfl

/-- The prologue's taint check. -/
theorem midPrep_taint : ∃ ht, (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (midPrep Spec.SlhDsa.sha2_128s)) ht).isSome = true :=
  ⟨_, by taint_decide⟩

/-- `midState` writes `esp` only in its call's frame. -/
theorem midState_nosp {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {f : Impl.SlhDsa.X86.Sha2.Fns} (hsp : NoSp f.cCode) :
    NoSp (Impl.SlhDsa.X86.Sha2.midState p f) := by
  unfold Impl.SlhDsa.X86.Sha2.midState
  rw [midPrep_eq h16]
  exact NoSp.seq (NoSp.of_all (by kernel_rfl)) (NoSp.callWith hsp)

/-- `midState` writes `esp` only in its call's frame. -/
theorem midState_fp {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {f : Impl.SlhDsa.X86.Sha2.Fns} (hsp : noFp f.cCode = true) :
    noFp (Impl.SlhDsa.X86.Sha2.midState p f) = true := by
  unfold Impl.SlhDsa.X86.Sha2.midState
  rw [midPrep_eq h16]
  exact noFp_seq (by kernel_rfl) (Fp.callWith hsp)

/-- Its call takes 20 bytes of stack and the compression function's: its
arguments (16) and return address (4). -/
theorem midState_stack (p : Spec.SlhDsa.Params) (f : Impl.SlhDsa.X86.Sha2.Fns) :
    stackUse (Impl.SlhDsa.X86.Sha2.midState p f) = 20 + stackUse f.cCode := by
  simp only [Impl.SlhDsa.X86.Sha2.midState, Impl.MlKem.X86.callWith, stackUse, frameBytes, List.length_cons,
    List.length_nil, Nat.zero_max, Nat.reduceAdd, Nat.reduceMul]
  rw [Nat.add_assoc, Nat.add_comm]

namespace MEnv

variable (M : MEnv)

/-- `scratch` as an address, and the address at `o` in it. -/
abbrev SA (s₀ : State) : Addr := (M.S s₀).setWidth 64
abbrev sat (s₀ : State) (o : Nat) : Addr := M.SA s₀ + BitVec.ofNat 64 o

/-- The hash value, the block with the compression function's scratch space,
and the stack the call uses. -/
abbrev midR (s₀ : State) : Region := ⟨M.sat s₀ oMid, 32⟩
abbrev blkR (s₀ : State) : Region := ⟨M.sat s₀ oBlk, 176⟩
abbrev KB (s₀ : State) : Region := below (M.E s₀) 48

/-- What `midState` may change. -/
abbrev MF (s₀ : State) : List Region := [M.midR s₀, M.blkR s₀, M.KB s₀]

theorem sat_eq {s₀ : State} (h₀ : M.Pre s₀) {o : Nat} (ho : o < 65536) :
    (M.S s₀ + BitVec.ofNat 32 o).setWidth 64 = M.sat s₀ o :=
  Proof.MlKem.X86.ea_off (by have := M.nS h₀; omega_arith)

theorem sat_toNat {s₀ : State} (h₀ : M.Pre s₀) {o : Nat} (ho : o < 65536) :
    (M.S s₀ + BitVec.ofNat 32 o).toNat = (M.S s₀).toNat + o := by
  have := M.nS h₀
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega_arith),
    Nat.mod_eq_of_lt (by omega_arith)]

theorem sat_add (s₀ : State) (a b : Nat) : M.sat s₀ (a + b) = M.sat s₀ a + BitVec.ofNat 64 b := by
  simp only [sat, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem addr_sat {s₀ : State} (h₀ : M.Pre s₀) {o : Nat} (ho : o < 65536) : addr (M.S s₀) o = M.sat s₀ o :=
  M.sat_eq h₀ ho

theorem inScr {s₀ t : State} (h₀ : M.Pre s₀) (hc : M.C s₀ t) {o n : Nat} (h : o + n ≤ 65536) :
    InRegions t.wr (M.sat s₀ o) n :=
  ⟨_, M.scrW h₀ hc, Offset.contains_base _ h (by omega_arith)⟩

theorem inScr' {s₀ t : State} (h₀ : M.Pre s₀) (hc : M.C s₀ t) {o n : Nat} (h : o + n ≤ 65536) :
    InRegions (t.rd ++ t.wr) (M.sat s₀ o) n :=
  let ⟨r, hr, hc'⟩ := M.inScr h₀ hc h
  ⟨r, List.mem_append_right _ hr, hc'⟩

theorem ctx_upd {s₀ t t' : State} (h₀ : M.Pre s₀) (hc : M.C s₀ t) {d : Reg} {v : BitVec 32}
    (h1 : d ≠ .ebx) (h2 : d ≠ .esp) (u : Upd t t' d v) : M.C s₀ t' :=
  M.keep (rs := []) h₀ hc u.rd u.wr (u.other _ (Ne.symm h1)) (u.other _ (Ne.symm h2))
    (fun x _ => by rw [u.mem]) (fun _ h => absurd h List.not_mem_nil)

/-- A store of a word at `o`, within the free region `⟨sat s₀ b, l⟩` of
`scratch`. -/
theorem store_ok {s₀ u u' : State} (h₀ : M.Pre s₀) (hc : M.C s₀ u) {b l o : Nat}
    (hfree : M.Free s₀ ⟨M.sat s₀ b, l⟩) (h₁ : b ≤ o) (h₂ : o + 4 ≤ b + l) (h₃ : b + l ≤ 65536) {v : BitVec 32}
    (m : Mupd u u' (u.mem.writeW (addr (M.S s₀) o) v)) :
    M.C s₀ u' ∧ Frame [⟨M.sat s₀ b, l⟩] u.mem u'.mem ∧ addr (M.S s₀) o = M.sat s₀ b + BitVec.ofNat 64 (o - b) := by
  have ea : addr (M.S s₀) o = M.sat s₀ b + BitVec.ofNat 64 (o - b) := by
    rw [show addr (M.S s₀) o = M.sat s₀ o from M.sat_eq h₀ (by omega_arith), ← M.sat_add,
      Nat.add_sub_cancel' h₁]
  have fr : Frame [⟨M.sat s₀ b, l⟩] u.mem u'.mem := by
    rw [m.mem, ea]
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _
      (Offset.contains_base _ (by omega_arith) (by omega_arith))
  refine ⟨M.keep h₀ hc m.rd m.wr (by rw [m.gpr]) (by rw [m.gpr]) fr fun r hr => ?_, fr, ea⟩
  simp only [List.mem_singleton] at hr; subst hr; exact hfree

/-! ## The prologue -/

section
variable {M} {s₀ t : State} (h₀ : M.Pre s₀) (hc : M.C s₀ t)
include h₀ hc

/-- SHA-256's initial hash value, a word at a time. -/
theorem h0_wp :
    WP isa (.block ((List.range 8).flatMap fun k =>
        [.mov .eax (.imm Spec.Sha256.H0[k]!), .store (Impl.SlhDsa.X86.at_ .ebx (oMid + 4 * k)) .eax])) t
      (fun u => M.C s₀ u ∧ Cont u.mem (M.sat s₀ oMid) h0Byte 32 ∧ Frame [M.midR s₀] t.mem u.mem) := by
  have o : oMid = 1600 := rfl
  refine wp_range_flatMap (M := isa) (fun k u => M.C s₀ u ∧ Cont u.mem (M.sat s₀ oMid) h0Byte (4 * k) ∧
      Frame [M.midR s₀] t.mem u.mem) (fun k u hk ⟨c, ct, fr⟩ => ?_) 8 (Nat.le_refl _) t
    ⟨hc, fun j hj => absurd hj (Nat.not_lt_zero j), Frame.refl _ _⟩
  refine wp_movi fun u₁ v₁ => ?_
  have c₁ := M.ctx_upd h₀ c (by decide) (by decide) v₁
  refine wp_stm (B := M.S s₀) (o := oMid + 4 * k) (by rw [v₁.other _ (by decide), M.ebx h₀ c])
    (by rw [v₁.wr, M.addr_sat h₀ (by omega_arith)]; exact M.inScr h₀ c (by omega_arith)) fun u₂ m₂ => WP.block_nil ?_
  obtain ⟨c₂, f₂, ea⟩ := M.store_ok h₀ c₁ (M.midFree h₀) (Nat.le_add_right _ _) (by omega_arith) (by omega_arith) m₂
  refine ⟨c₂, ?_, fr.trans (by rw [v₁.mem] at f₂; exact f₂)⟩
  rw [m₂.mem, ea, v₁.mem, v₁.gpr, Nat.add_sub_cancel_left, show 4 * (k + 1) = 4 * k + 4 by omega_arith]
  refine cont_writeW32 ct (by omega_arith) fun i hi => ?_
  rw [h0Byte, show (4 * k + i) / 4 = k by omega_arith, show (4 * k + i) % 4 = i by omega_arith]

/-- `PK.seed` to the block. -/
theorem copy_wp {pk : List Byte} (hl : pk.length = 16)
    (hkey : ∀ u, M.C s₀ u → bytesAt u.mem (M.sat s₀ Layout.oPkSeed) 16 = pk) :
    WP isa (.block (Impl.SlhDsa.X86.copyWords .ebx oBlk .ebx Layout.oPkSeed 4)) t
      (fun u => M.C s₀ u ∧ Cont u.mem (M.sat s₀ oBlk) (blkByte pk) 16 ∧ Frame [M.blkR s₀] t.mem u.mem) := by
  have o : oBlk = 30560 := rfl
  have eP : Layout.oPkSeed = 3232 := rfl
  refine (Copy.copyWords_wp (D := M.sat s₀ oBlk) (S := M.sat s₀ Layout.oPkSeed) (by decide) (by decide)
    (fun j hj => by rw [M.ebx h₀ hc, M.addr_sat h₀ (by omega_arith), M.sat_add])
    (fun j hj => by rw [M.ebx h₀ hc, M.addr_sat h₀ (by omega_arith), M.sat_add])
    (M.inScr h₀ hc (by omega_arith)) (M.inScr' h₀ hc (by omega_arith))
    (Offset.disjoint _ (.inr (by omega_arith)) (by omega_arith) (by omega_arith)) (by decide)).mono fun u c => ?_
  have fr : Frame [M.blkR s₀] t.mem u.mem := c.frame.sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, Region.sub_prefix (by decide)⟩
  refine ⟨M.keep h₀ hc c.rd c.wr (c.gpr _ (by decide)) (c.gpr _ (by decide)) fr (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact M.blkFree h₀), fun i hi => ?_, fr⟩
  rw [c.bytes i hi, blkByte, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hl]; omega_arith)]
  have hk' := congrArg (fun l => l.getD i 0) (hkey t hc)
  simp only [Spec.Sha256.bytesAt, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show i < 16 by omega_arith), Option.map_some, Option.getD_some] at hk'
  rw [← hk']

/-- The block's zeros (`zeroWords`). -/
theorem zeros_wp {pk : List Byte} (hl : pk.length = 16)
    (hct : Cont t.mem (M.sat s₀ oBlk) (blkByte pk) 16) :
    WP isa (.block (Impl.SlhDsa.X86.zeroWords .ebx (oBlk + 16) 12)) t
      (fun u => M.C s₀ u ∧ Cont u.mem (M.sat s₀ oBlk) (blkByte pk) 64 ∧ Frame [M.blkR s₀] t.mem u.mem) := by
  have o : oBlk = 30560 := rfl
  refine (Copy.zeroWords_wp (D := M.sat s₀ (oBlk + 16)) (by decide)
    (fun j hj => by rw [M.ebx h₀ hc, M.addr_sat h₀ (by omega_arith), M.sat_add])
    (M.inScr h₀ hc (by omega_arith)) (by decide)).mono fun u c => ?_
  have fr : Frame [M.blkR s₀] t.mem u.mem := c.frame.sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, by rw [M.sat_add]; exact Offset.sub_base _ (by decide)⟩
  refine ⟨M.keep h₀ hc c.rd c.wr (c.gpr _ (by decide)) (c.gpr _ (by decide)) fr (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact M.blkFree h₀), fun i hi => ?_, fr⟩
  by_cases h16 : i < 16
  · rw [← hct i h16]
    have e := c.frame.bytes (R := ⟨M.sat s₀ oBlk + BitVec.ofNat 64 i, 1⟩) (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      rw [M.sat_add]; exact Offset.disjoint _ (.inl (by omega_arith)) (by omega_arith) (by omega_arith))
      (show 1 ≤ 2 ^ 64 by decide) (show 0 < 1 by decide)
    simpa using e
  · have e := c.bytes (i - 16) (by omega_arith)
    rw [M.sat_add, BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 16 + (i - 16) = i by omega_arith] at e
    rw [e]
    simp only [blkByte, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega_arith), hl]
    simp only [Spec.SlhDsa.toByte, List.getElem?_map, List.getElem?_range (show i - 16 < 48 by omega_arith)]
    simp

end

/-- What the prologue leaves: `C` and `K`, the initial hash value and the
block, and the compression function's arguments. -/
structure PA (K : State → State → Prop) (PK : State → List Byte) (s₀ s : State) : Prop where
  ctx : M.C s₀ s
  k : K s₀ s
  h0 : Cont s.mem (M.sat s₀ oMid) h0Byte 32
  blk : Cont s.mem (M.sat s₀ oBlk) (blkByte (PK s₀)) 64
  eax : s.gpr .eax = M.S s₀ + BitVec.ofNat 32 oMid
  ecx : s.gpr .ecx = M.S s₀ + BitVec.ofNat 32 oBlk
  edx : s.gpr .edx = 1
  edi : s.gpr .edi = M.S s₀ + BitVec.ofNat 32 oCScr

/-- `midPrep`, from any state of `C` where `PK.seed` is `PK s₀`. -/
theorem prep_wp {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {K : State → State → Prop}
    (hK : ∀ s₀ s s', M.Pre s₀ → K s₀ s → M.C s₀ s' → Frame (M.MF s₀) s.mem s'.mem → K s₀ s')
    {PK : State → List Byte} (hPl : ∀ s₀, M.Pre s₀ → (PK s₀).length = 16)
    (hkey : ∀ s₀ s, M.Pre s₀ → M.C s₀ s → bytesAt s.mem (M.sat s₀ Layout.oPkSeed) 16 = PK s₀)
    {s₀ t : State} (h₀ : M.Pre s₀) (hc : M.C s₀ t) (hk : K s₀ t) :
    WP isa (.block (midPrep p)) t (M.PA K PK s₀) := by
  have o : oBlk = 30560 := rfl
  have o' : oMid = 1600 := rfl
  have oc : oCScr = 30624 := rfl
  simp only [midPrep, h16, Nat.reduceDiv, Nat.reduceSub]
  rw [WP.block_append_iff]
  refine WP.mono (h0_wp h₀ hc) fun t₁ ⟨c₁, ct₁, f₁⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (copy_wp h₀ c₁ (hPl s₀ h₀) (hkey s₀ · h₀)) fun t₂ ⟨c₂, ct₂, f₂⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (zeros_wp h₀ c₂ (hPl s₀ h₀) ct₂) fun t₄ ⟨c₄, ct₄, f₄⟩ => ?_
  have hb₄ : t₄.gpr .ebx = M.S s₀ := M.ebx h₀ c₄
  refine wp_mov fun t₅ u₅ => wp_addi fun t₆ u₆ => wp_mov fun t₇ u₇ => wp_addi fun t₈ u₈ => wp_movi fun t₉ u₉ =>
    wp_mov fun t₁₀ u₁₀ => wp_addi fun t₁₁ u₁₁ => WP.block_nil ?_
  have c₁₁ := M.ctx_upd h₀ (M.ctx_upd h₀ (M.ctx_upd h₀ (M.ctx_upd h₀ (M.ctx_upd h₀ (M.ctx_upd h₀ (M.ctx_upd h₀ c₄
    (by decide) (by decide) u₅) (by decide) (by decide) u₆) (by decide) (by decide) u₇) (by decide) (by decide) u₈)
    (by decide) (by decide) u₉) (by decide) (by decide) u₁₀) (by decide) (by decide) u₁₁
  have hm : t₁₁.mem = t₄.mem := by
    rw [u₁₁.mem, u₁₀.mem, u₉.mem, u₈.mem, u₇.mem, u₆.mem, u₅.mem]
  have dj : Region.Disjoint (M.midR s₀) (M.blkR s₀) :=
    Offset.disjoint (M.SA s₀) (.inl (by omega_arith)) (by omega_arith) (by omega_arith)
  have dmb : ∀ j < 32, ∀ r ∈ [M.blkR s₀], ¬ r.Contains (M.sat s₀ oMid + BitVec.ofNat 64 j) 1 := fun j hj r hr hc' => by
    simp only [List.mem_singleton] at hr; subst hr
    exact dj _ (Offset.contains_base _ (by omega_arith) (by omega_arith)) hc'
  have mB : ∀ r ∈ [M.blkR s₀], r ∈ M.MF s₀ := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have F : Frame (M.MF s₀) t.mem t₁₁.mem := by
    rw [hm]
    exact (f₁.mono fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact List.mem_cons_self ..).trans
      ((f₂.mono mB).trans (f₄.mono mB))
  refine ⟨c₁₁, hK s₀ t t₁₁ h₀ hk c₁₁ F, ?_, by rw [hm]; exact ct₄, ?_, ?_, ?_, ?_⟩
  · rw [hm]
    exact cont_frame (cont_frame ct₁ f₂ dmb) f₄ dmb
  · rw [u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.other _ (by decide),
      u₇.other _ (by decide), u₆.gpr, u₅.gpr, hb₄]
  · rw [u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.other _ (by decide), u₈.gpr, u₇.gpr,
      u₆.other _ (by decide), u₅.other _ (by decide), hb₄]
  · rw [u₁₁.other _ (by decide), u₁₀.other _ (by decide), u₉.gpr]
  · rw [u₁₁.gpr, u₁₀.gpr, u₉.other _ (by decide), u₈.other _ (by decide), u₇.other _ (by decide),
      u₆.other _ (by decide), u₅.other _ (by decide), hb₄]

/-! ## The call -/

/-- The compression function's readable regions, the block and its
arguments, and its writable ones, the hash value and its scratch space. -/
abbrev rdC (s₀ : State) : List Region := [⟨M.sat s₀ oBlk, 64⟩, below (M.E s₀) 16]
abbrev wrC (s₀ : State) : List Region := [M.midR s₀, ⟨M.sat s₀ oCScr, 112⟩]

/-- The registers pushed as its arguments, the last first. -/
abbrev cargs : List Reg := [.edi, .edx, .ecx, .eax]

section
variable {M} {K : State → State → Prop} {PK : State → List Byte} {s₀ s : State} (h₀ : M.Pre s₀)
  (h : M.PA K PK s₀ s)
include h₀ h

theorem call_fit : 4 * cargs.length + 4 ≤ (s.gpr .esp).toNat := by
  rw [M.esp h₀ h.ctx]; have := M.sp h₀; simp only [cargs, List.length_cons, List.length_nil]; omega_arith

/-- The callee's arguments, and its entry's memory. -/
theorem call_args :
    arg (pushed cargs s).callEntry 0 = M.S s₀ + BitVec.ofNat 32 oMid ∧
    arg (pushed cargs s).callEntry 1 = M.S s₀ + BitVec.ofNat 32 oBlk ∧
    arg (pushed cargs s).callEntry 2 = 1 ∧
    arg (pushed cargs s).callEntry 3 = M.S s₀ + BitVec.ofNat 32 oCScr ∧
    Frame [below (M.E s₀) 20] s.mem (pushed cargs s).callEntry.mem := by
  have hfit := call_fit h₀ h
  have a0 := callEntry_arg (i := 0) hfit (by decide) (by decide)
  have a1 := callEntry_arg (i := 1) hfit (by decide) (by decide)
  have a2 := callEntry_arg (i := 2) hfit (by decide) (by decide)
  have a3 := callEntry_arg (i := 3) hfit (by decide) (by decide)
  simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ, Nat.reduceSub,
    Nat.reduceAdd] at a0 a1 a2 a3
  have fc := callEntry_frame hfit (by decide : Reg.esp ∉ cargs)
  rw [M.esp h₀ h.ctx] at fc
  exact ⟨a0.trans h.eax, a1.trans h.ecx, a2.trans h.edx, a3.trans h.edi, fc⟩

/-- The callee's precondition. -/
theorem call_pre : CallPre Proof.Sha256.compressX86 cargs (M.rdC s₀) (M.wrC s₀) s := by
  have o : oBlk = 30560 := rfl
  have o' : oMid = 1600 := rfl
  have oc : oCScr = 30624 := rfl
  have hn := M.nS h₀
  have h48 := M.sp h₀
  have hesp : s.gpr .esp = M.E s₀ := M.esp h₀ h.ctx
  obtain ⟨a0, a1, a2, a3, _⟩ := call_args h₀ h
  have e0 : argAddr (pushed cargs s).callEntry 0 = (M.E s₀ - BitVec.ofNat 32 16).setWidth 64 := by
    rw [callEntry_argAddr0, hesp]; rfl
  have cesp : (pushed cargs s).callEntry.gpr .esp = M.E s₀ - BitVec.ofNat 32 20 := by
    rw [callEntry_esp', hesp]; rfl
  have eM := M.sat_eq h₀ (o := oMid) (by decide)
  have eB := M.sat_eq h₀ (o := oBlk) (by decide)
  have eC := M.sat_eq h₀ (o := oCScr) (by decide)
  have tM := M.sat_toNat h₀ (o := oMid) (by decide)
  have tB := M.sat_toNat h₀ (o := oBlk) (by decide)
  have tC := M.sat_toNat h₀ (o := oCScr) (by decide)
  have one : (1 : BitVec 32).toNat = 1 := rfl
  have s20 : Region.Sub (below (M.E s₀) 20) (M.KB s₀) := below_sub (by decide) h48
  have stk16 : Region.Sub (below (M.E s₀) 16) (M.KB s₀) := fun a ha => s20 a (below_sub (by decide) (by omega_arith) a ha)
  have retS : Region.Sub ⟨(M.E s₀ - BitVec.ofNat 32 20).setWidth 64, 4⟩ (M.KB s₀) :=
    fun a ha => s20 a (Region.sub_prefix (by decide) a ha)
  have dSt : ∀ R : Region, Region.Sub R (M.KB s₀) → ∀ {d n : Nat}, d + n ≤ 65536 →
      R.Disjoint ⟨M.sat s₀ d, n⟩ := fun R hR _ _ hd =>
    ((M.stkScr h₀).sub_left hR).sub_right (Offset.sub_base _ hd)
  have hw : (⟨M.SA s₀, 65536⟩ : Region) ∈ s.wr := M.scrW h₀ h.ctx
  refine ⟨?_, ?_, ?_⟩
  · simp only [Proof.Sha256.compressX86, arg_withRegions, argAddr_withRegions, State.withRegions_gpr, a0, a1, a2, a3,
      e0, cesp, eM, eB, eC, one, Nat.mul_one]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [State.withRegions_rd]
    · rw [State.withRegions_wr]
    · exact Offset.disjoint _ (.inl (by decide)) (by decide) (by decide)
    · exact Offset.disjoint _ (.inr (by decide)) (by decide) (by decide)
    · exact Offset.disjoint _ (.inl (by decide)) (by decide) (by decide)
    · exact dSt _ stk16 (by decide)
    · exact dSt _ stk16 (by decide)
    · exact dSt _ retS (by decide)
    · exact dSt _ retS (by decide)
    · rw [tM]; omega_arith
    · rw [tB]; omega_arith
    · rw [tC]; omega_arith
    · rw [sub_toNat (by omega_arith)]; have := (M.E s₀).isLt; omega_arith
  · refine Covers.of_sub fun r hr => ?_
    simp only [rdC, wrC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ hw), oBlk, rfl, show oBlk + 64 ≤ 65536 by decide⟩
    · exact ⟨below (s.gpr .esp) (4 * cargs.length), List.mem_append_right _ (List.mem_cons_self ..), 0,
        by rw [hesp]; simp, by simp⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ hw), oMid, rfl, show oMid + 32 ≤ 65536 by decide⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ hw), oCScr, rfl, show oCScr + 112 ≤ 65536 by decide⟩
  · refine Covers.of_sub fun r hr => ?_
    simp only [wrC, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, List.mem_cons_of_mem _ hw, oMid, rfl, show oMid + 32 ≤ 65536 by decide⟩
    · exact ⟨_, List.mem_cons_of_mem _ hw, oCScr, rfl, show oCScr + 112 ≤ 65536 by decide⟩

end

/-- What `midState` leaves: `C`, `K`, and the hash value after the block of
`PK s₀` at `work + 1600`. -/
abbrev MB (K : State → State → Prop) (PK : State → List Byte) (s₀ s : State) : Prop :=
  M.C s₀ s ∧ K s₀ s ∧ MidTable (PK s₀) s.mem (M.SA s₀)

/-- The state after the call, from the callee's postcondition. -/
theorem call_post {K : State → State → Prop}
    (hK : ∀ s₀ s s', M.Pre s₀ → K s₀ s → M.C s₀ s' → Frame (M.MF s₀) s.mem s'.mem → K s₀ s')
    {PK : State → List Byte} (hPl : ∀ s₀, M.Pre s₀ → (PK s₀).length = 16) {c : Prog isa} (hst : stackUse c = 0)
    {s₀ s s' : State} (h₀ : M.Pre s₀) (h : M.PA K PK s₀ s) (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr)
    (hcs : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r)
    (hf : Frame (M.wrC s₀ ++ [below (s.gpr .esp) (4 * cargs.length + stackUse c + 4)]) s.mem s'.mem)
    (hpost : ∃ s₂ : State, Frame [below (s.gpr .esp) (4 * cargs.length)] s₂.mem s'.mem ∧
      Proof.Sha256.compressX86.post ((pushed cargs s).callEntry.withRegions (M.rdC s₀) (M.wrC s₀)) s₂) :
    M.MB K PK s₀ s' := by
  have o : oBlk = 30560 := rfl
  have o' : oMid = 1600 := rfl
  have oc : oCScr = 30624 := rfl
  have h48 := M.sp h₀
  have hesp : s.gpr .esp = M.E s₀ := M.esp h₀ h.ctx
  obtain ⟨a0, a1, a2, _, fc⟩ := call_args h₀ h
  obtain ⟨s₂, f₂, post⟩ := hpost
  have s20 : Region.Sub (below (M.E s₀) 20) (M.KB s₀) := below_sub (by decide) h48
  have s16 : Region.Sub (below (M.E s₀) 16) (M.KB s₀) := fun a ha => s20 a (below_sub (by decide) (by omega_arith) a ha)
  have dK : ∀ {d n : Nat}, d + n ≤ 65536 → Region.Disjoint ⟨M.sat s₀ d, n⟩ (M.KB s₀) := fun hd =>
    (M.stkScr h₀).symm.sub_left (Offset.sub_base _ hd)
  have F : Frame (M.MF s₀) s.mem s'.mem := hf.sub fun r hr => by
    simp only [wrC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨_, List.mem_cons_self .., fun _ h => h⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), Offset.sub _ (by decide) (by decide)⟩
    · rw [hst, hesp]; exact ⟨_, by simp, s20⟩
  have c' : M.C s₀ s' := M.keep h₀ h.ctx hrd hwr (hcs _ (by decide)) (hcs _ (by decide)) F fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact M.midFree h₀
    · exact M.blkFree h₀
    · exact M.stkFree h₀
  refine ⟨c', hK s₀ s s' h₀ h.k c' F, ?_⟩
  -- the hash value
  have f₂' : Frame [M.KB s₀] s₂.mem s'.mem := f₂.sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; rw [hesp]
    exact ⟨_, List.mem_singleton_self _, s16⟩
  have fc' : Frame [M.KB s₀] s.mem (pushed cargs s).callEntry.mem := fc.sub fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ⟨_, List.mem_singleton_self _, s20⟩
  have dS : ∀ {d n : Nat}, d + n ≤ 65536 → ∀ r ∈ [M.KB s₀], Region.Disjoint ⟨M.sat s₀ d, n⟩ r := fun hd r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact dK hd
  have p₁ : Spec.Sha256.stateAt s'.mem (M.sat s₀ oMid) = Spec.Sha256.stateAt s₂.mem (M.sat s₀ oMid) :=
    Proof.Sha256.Stream.stateAt_congr fun i hi =>
      f₂'.bytes (R := ⟨M.sat s₀ oMid, 32⟩) (dS (by decide)) (show 32 ≤ 2 ^ 64 by decide) hi
  replace post : Spec.Sha256.stateAt s₂.mem ((arg (pushed cargs s).callEntry 0).setWidth 64) =
      Spec.Sha256.compressBlocks (Spec.Sha256.stateAt (pushed cargs s).callEntry.mem
        ((arg (pushed cargs s).callEntry 0).setWidth 64)) (pushed cargs s).callEntry.mem
        ((arg (pushed cargs s).callEntry 1).setWidth 64) (arg (pushed cargs s).callEntry 2).toNat := post
  rw [a0, a1, a2, M.sat_eq h₀ (by decide), M.sat_eq h₀ (by decide), show (1 : BitVec 32).toNat = 1 from rfl] at post
  have p₂ : Spec.Sha256.stateAt (pushed cargs s).callEntry.mem (M.sat s₀ oMid) = Spec.Sha256.H0 :=
    stateAt_h0 (cont_frame h.h0 fc' fun j hj r hr hc => dS (d := oMid) (n := 32) (by decide) r hr _
      (Offset.contains_base _ (by omega_arith) (by omega_arith)) hc)
  have hl := hPl s₀ h₀
  have p₃ : md.compressBlocks Spec.Sha256.H0 (pushed cargs s).callEntry.mem (M.sat s₀ oBlk) 1 =
      md.compressList Spec.Sha256.H0 (PK s₀ ++ Spec.SlhDsa.toByte 0 (64 - (PK s₀).length)) 1 :=
    md.compressBlocks_eq fun j hj => by
      have hj' : j < 64 := hj
      rw [fc'.bytes (R := ⟨M.sat s₀ oBlk, 64⟩) (dS (by decide)) (show 64 ≤ 2 ^ 64 by decide) hj', h.blk j hj', hl]
  show md.stateAt s'.mem (M.sat s₀ oMid) = _
  rw [show md.stateAt s'.mem (M.sat s₀ oMid) = Spec.Sha256.stateAt s'.mem (M.sat s₀ oMid) from rfl, p₁, post, p₂,
    Thash4Sha2.compressBlocks_md, p₃]

/-- The registers that two runs of the prologue agree on, and the callee's
arguments. -/
theorem pa_regs {K : State → State → Prop} {PK : State → List Byte} {s₀ s₀' s s' : State} (h₀ : M.Pre s₀)
    (h₀' : M.Pre s₀') (hq : M.Pub s₀ s₀') (h : M.PA K PK s₀ s) (h' : M.PA K PK s₀' s') :
    s.gpr .esp = s'.gpr .esp ∧ ∀ r ∈ cargs, s.gpr r = s'.gpr r := by
  obtain ⟨eS, eE⟩ := M.pub h₀ h₀' hq
  refine ⟨by rw [M.esp h₀ h.ctx, M.esp h₀' h'.ctx, eE], fun r hr => ?_⟩
  simp only [cargs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · rw [h.edi, h'.edi, eS]
  · rw [h.edx, h'.edx]
  · rw [h.ecx, h'.ecx, eS]
  · rw [h.eax, h'.eax, eS]

/-- `midState` for `n = 16`, as a piece: from `C` and `K`, with `PK.seed`
the `PK s₀` at `oPkSeed` in every state of `C` and `K` kept by writes to the
hash value, the block and the stack, to `work + 1600` holding the hash value
after `PK s₀`'s block. Its constant time: the prologue's from the taint
analysis (`tt`), the call's from the compression function's. -/
theorem midState_piece {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {f : Impl.SlhDsa.X86.Sha2.Fns}
    (hv : Verified X86.target f.cCode Proof.Sha256.compressX86) (hsp : NoSp f.cCode) (hst : stackUse f.cCode = 0)
    {K : State → State → Prop}
    (hK : ∀ s₀ s s', M.Pre s₀ → K s₀ s → M.C s₀ s' → Frame (M.MF s₀) s.mem s'.mem → K s₀ s')
    {PK : State → List Byte} (hPl : ∀ s₀, M.Pre s₀ → (PK s₀).length = 16)
    (hkey : ∀ s₀ s, M.Pre s₀ → M.C s₀ s → bytesAt s.mem (M.sat s₀ Layout.oPkSeed) 16 = PK s₀)
    {ht : Taint.Hint VG.X86.Taint.T}
    (tt : (VG.X86.sseTaint.check (τr [.esp, .ebx]) (.block (midPrep p)) ht).isSome = true) :
    Piece M.Pre M.Pub (fun s₀ s => M.C s₀ s ∧ K s₀ s) (M.MB K PK) (Impl.SlhDsa.X86.Sha2.midState p f) := by
  refine Piece.seq (B := M.PA K PK) (pieceSse [.esp, .ebx] (fun s₀ t h₀ ⟨hc, hk⟩ =>
      M.prep_wp h16 hK hPl hkey h₀ hc hk) (fun s₀ s₀' s s' h₀ h₀' hq ⟨hc, _⟩ ⟨hc', _⟩ => ?_) tt) ?_
  · obtain ⟨eS, eE⟩ := M.pub h₀ h₀' hq
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [M.esp h₀ hc, M.esp h₀' hc', eE]
    · rw [M.ebx h₀ hc, M.ebx h₀' hc', eS]
  refine Piece.callWith (k := Proof.Sha256.compressX86) (rs := cargs) hv.1 hv.2.1 hsp (by simp) (by decide) M.rdC M.wrC
    (fun s₀ s h₀ h => ?_) (fun _ _ h₀ h => call_pre h₀ h) (fun s₀ s₀' s s' h₀ h₀' hq h h' => ?_)
    (fun _ _ _ h₀ h hrd hwr hcs hf hpost => M.call_post hK hPl hst h₀ h hrd hwr hcs hf hpost)
  · rw [M.esp h₀ h.ctx, hst]; have := M.sp h₀; simp only [cargs, List.length_cons, List.length_nil]; omega_arith
  · obtain ⟨eS, eE⟩ := M.pub h₀ h₀' hq
    obtain ⟨hesp, hr⟩ := M.pa_regs h₀ h₀' hq h h'
    have hfit := call_fit h₀ h
    have ha := fun i (hi : i < 4) => callEntry_arg_eq (rs := cargs) (by decide) hfit hesp hr (i := i) hi
    refine ⟨by simp only [rdC, sat, SA, eS, eE], by simp only [wrC, midR, sat, SA, eS], hesp, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show (pushed cargs s).callEntry.gpr .esp = (pushed cargs s').callEntry.gpr .esp
      rw [callEntry_esp', callEntry_esp', hesp]
    · exact ha 0 (by decide)
    · exact ha 1 (by decide)
    · exact ha 2 (by decide)
    · exact ha 3 (by decide)

/-- `midState_piece`, with its prologue's taint check. -/
theorem midState_piece16 {p : Spec.SlhDsa.Params} (h16 : p.n = 16) {f : Impl.SlhDsa.X86.Sha2.Fns}
    (hv : Verified X86.target f.cCode Proof.Sha256.compressX86) (hsp : NoSp f.cCode) (hst : stackUse f.cCode = 0)
    {K : State → State → Prop}
    (hK : ∀ s₀ s s', M.Pre s₀ → K s₀ s → M.C s₀ s' → Frame (M.MF s₀) s.mem s'.mem → K s₀ s')
    {PK : State → List Byte} (hPl : ∀ s₀, M.Pre s₀ → (PK s₀).length = 16)
    (hkey : ∀ s₀ s, M.Pre s₀ → M.C s₀ s → bytesAt s.mem (M.sat s₀ Layout.oPkSeed) 16 = PK s₀) :
    Piece M.Pre M.Pub (fun s₀ s => M.C s₀ s ∧ K s₀ s) (M.MB K PK) (Impl.SlhDsa.X86.Sha2.midState p f) := by
  obtain ⟨ht, tt⟩ := midPrep_taint
  exact M.midState_piece h16 hv hsp hst hK hPl hkey (ht := ht) (by rw [midPrep_eq h16]; exact tt)

end MEnv

end VG.Proof.SlhDsa.X86.Sha2Mid
