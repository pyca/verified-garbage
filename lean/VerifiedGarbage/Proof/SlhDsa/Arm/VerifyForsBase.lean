module

-- separate module: a stage of forsPk's proof, rebuilt only when it changes

public import VerifiedGarbage.Proof.SlhDsa.Arm.VerifyBase
public import VerifiedGarbage.Impl.SlhDsa.Arm.Verify
import VerifiedGarbage.Proof.SlhDsa.ForsSpec
import VerifiedGarbage.Proof.SlhDsa.Lemmas
import VerifiedGarbage.Proof.Framework.Arm.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Arm.ZeroLoop
import VerifiedGarbage.Proof.Framework.Range

/-!
# SLH-DSA on ARMv7, `forsPk`: the values, and the prologue

`forsPk(scratch = r0, sig = r1, kp = r2)` (`Impl/SlhDsa/Arm/Verify.lean`)
computes the FORS public key of the signature at `sig` one tree at a time.
Here: the values it computes, in terms of the entry state `σ` (the indices
`Ix`, the nodes of each tree's path `node`), what every state after its
prologue keeps (`FB`), and its prologue: the saves and the indices
(`entry_ok`), whose values are `base_2b(md, a, k)`'s (`index_val`). The
indices' loop (`indices_ok`, also `forsSign`'s): `grp a` indices a step
(`index_ok`, `idxStep_ok`), each from three bytes at an offset of the step's
first byte, which moves by `grp a · a / 8` bytes a step (`idx_split`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm.VerifyFors

open VG VG.Arm VG.Arm.Steps
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)
open VG.Proof.SlhDsa (adrsOf path)
open VG.Proof.SlhDsa.Arm.Blocks
open VG.Proof.SlhDsa.Arm.VerifyBase

variable {p : Params}

/-! ## The values -/

/-- The FORS indices of the digest at `oDigest` (`base_2b(md, a, k)`). -/
def Ix (p : Params) (m : Mem) (S : BitVec 32) (i : Nat) : Nat := (base2b (mdAt p m S) p.a p.k).getD i 0

theorem ix_lt (p : Params) (m : Mem) (S : BitVec 32) (i : Nat) : Ix p m S i < 2 ^ p.a :=
  Proof.SlhDsa.base2b_getD_lt _ _ _ _

/-- The leaf number of tree `i`'s index. -/
def leafNum (p : Params) (I : Nat → Nat) (i : Nat) : Nat := i * 2 ^ p.a + I i

/-- Piece `j` of tree `i` of the signature at `r1`: its private key value
(`j = 0`), then its authentication path. -/
def sigAt (p : Params) (σ : State) (i j : Nat) : Addr := at' (σ.gpr .r1) ((i * (p.a + 1) + j) * p.n)

/-- Node `z` of tree `i`'s path, from its leaf: the root at `z = a`. -/
def node (p : Params) (σ : State) (pk a : List Byte) (I : Nat → Nat) (i z : Nat) : List Byte :=
  path p pk a 3 (σ.gpr .r2).toNat (leafNum p I i) (bytesAt σ.mem (sigAt p σ i 1) (p.a * p.n)) z
    (F p pk (adrsOf a 3 (σ.gpr .r2).toNat 0 (leafNum p I i)) (bytesAt σ.mem (sigAt p σ i 0) p.n))

/-! ## Addresses -/

/-- Field `d` of lane 0 of `A`'s address, and its message. -/
abbrev fA (p : Params) (d : Nat) : Nat := Layout.laneA 0 + p.n + d
abbrev mA (p : Params) : Nat := Layout.laneA 0 + p.n + 32
/-- Where root `i` goes, in lane 0 of `B`. -/
abbrev rB (p : Params) (i : Nat) : Nat := Layout.laneB 0 + p.n + 32 + i * p.n

/-- Arithmetic on the layout's offsets. -/
macro "lay" : tactic => `(tactic| ((try simp only [fA, mA, rB, Layout.laneA, Layout.laneB, Layout.oA, Layout.oB,
  Layout.strideA, Layout.strideB, Layout.oFidx, Layout.oMsg, Layout.oDigest, Layout.oSave, Layout.oFrame,
  Layout.oVars, Layout.frameLen, Layout.oN, Layout.workLen, workUsed, scratchLen]) <;> omega))

theorem adrsA_eq (d : Nat) : Impl.SlhDsa.Arm.Verify.adrsA p d = fA p d := rfl
theorem msgA_eq : Impl.SlhDsa.Arm.Verify.msgA p = mA p := rfl

/-- `[x + o]`, for `x + o` that does not wrap. -/
theorem at'_shift {x : BitVec 32} {o d : Nat} (h : x.toNat + o < 2 ^ 32) :
    at' (x + BitVec.ofNat 32 o) d = at' x (o + d) := by
  rw [show at' (x + BitVec.ofNat 32 o) d = State.addr (x + BitVec.ofNat 32 o) + BitVec.ofNat 64 d from rfl,
    addr_at' h, ofNat_add']

theorem toNat_add32 {x : BitVec 32} {o : Nat} (h : x.toNat + o < 2 ^ 32) :
    (x + BitVec.ofNat 32 o).toNat = x.toNat + o := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega_using [h]), Nat.mod_eq_of_lt h]

/-! ## What every state after the prologue keeps -/

/-- The registers `forsPk` saves, in frame 2. -/
abbrev fsaved : List Reg := Impl.SlhDsa.Arm.Verify.fsaved

/-- What `forsPk`'s states keep, from the entry state `σ`, for `PK.seed`
`pk`, the tree's `a16` `a`, and the indices `I`. -/
structure FB (p : Params) (σ : State) (pk a : List Byte) (I : Nat → Nat) (u : State) : Prop where
  r4 : u.gpr .r4 = σ.gpr .r0
  r5 : u.gpr .r5 = σ.gpr .r2
  r11 : u.gpr .r11 = σ.gpr .r11
  sp : u.sp = σ.sp
  rd : u.rd = σ.rd
  wr : u.wr = σ.wr
  env : Env p u.mem (σ.gpr .r0) pk a
  saved : ∀ i (h : i < fsaved.length),
    u.mem.readW (at' (σ.gpr .r0) (Layout.oSave 2 0) + BitVec.ofNat 64 (4 * i)) 32 = σ.gpr fsaved[i]
  fidx : ∀ i < p.k, u.mem.readW (at' (σ.gpr .r0) (Layout.oFidx + 4 * i)) 32 = BitVec.ofNat 32 (I i)
  frame : Frame (changes p (σ.gpr .r0)) σ.mem u.mem

/-- What the precondition gives, with the scratch at `S`. -/
structure Ctx (p : Params) (σ : State) : Prop where
  reg : Regions σ (σ.gpr .r0) [⟨State.addr (σ.gpr .r1), p.forsSigLen⟩] ⟨State.addr (σ.gpr .r0), 0⟩

theorem Ctx.fit {σ : State} (c : Ctx p σ) : (σ.gpr .r0).toNat + 65536 ≤ 2 ^ 32 := c.reg.scr_fit

theorem Ctx.scr {σ : State} (c : Ctx p σ) : (⟨State.addr (σ.gpr .r0), 65536⟩ : Region) ∈ σ.wr := by
  rw [c.reg.wr_eq]; exact List.mem_cons_self

theorem Ctx.sig_fit {σ : State} (c : Ctx p σ) : (σ.gpr .r1).toNat + p.forsSigLen ≤ 2 ^ 32 := by
  have := c.reg.rd_fit _ List.mem_cons_self
  simp only at this
  rwa [addr_toNat] at this

theorem Ctx.sig_rd {σ : State} (c : Ctx p σ) : (⟨State.addr (σ.gpr .r1), p.forsSigLen⟩ : Region) ∈ σ.rd := by
  rw [c.reg.rd_eq]; exact List.mem_cons_self

/-- Every part of the changes is in `scratch`. -/
theorem changes_sub (hP : VP p) (S : BitVec 32) : ∀ r ∈ changes p S, Region.Sub r ⟨State.addr S, 65536⟩ := by
  have hn := hP.n32
  intro r hr
  rw [← at0]
  simp only [changes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (((rfl | rfl) | hr) | (rfl | rfl | rfl | rfl | rfl))
  · rw [← at0]; exact sub_scr S (Nat.le_refl _) (by simp only [workUsed]; omega)
  · exact sub_scr S (Nat.zero_le _) (by simp only [Layout.oVars, Layout.frameLen]; omega)
  · obtain ⟨k, hk, rfl | rfl⟩ := laneTails_mem hr
    · exact sub_scr S (Nat.zero_le _) (by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega)
    · exact sub_scr S (Nat.zero_le _) (by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega)
  · exact sub_scr S (Nat.zero_le _) (by simp only [Layout.oDigits]; omega)
  · exact sub_scr S (Nat.zero_le _) (by simp only [Layout.oN, Layout.nodeSlots]; omega)
  · exact sub_scr S (Nat.zero_le _) (by simp only [Layout.oRoots, Layout.oN, Layout.nodeSlots]; omega)
  · exact sub_scr S (Nat.zero_le _) (by simp only [Layout.oMsg]; omega)
  · exact sub_scr S (Nat.zero_le _) (by simp only [Layout.oFidx]; omega)

/-- The signature's bytes are outside the changes. -/
theorem sig_keep (hP : VP p) {σ : State} (c : Ctx p σ) {m : Mem} (hf : Frame (changes p (σ.gpr .r0)) σ.mem m)
    {x l : Nat} (h : x + l ≤ p.forsSigLen) :
    bytesAt m (at' (σ.gpr .r1) x) l = bytesAt σ.mem (at' (σ.gpr .r1) x) l := by
  have hd := c.reg.rd_scr _ List.mem_cons_self
  have hsl : p.forsSigLen ≤ 65536 := by
    have := hP.n32; have := hP.k; have := hP.a
    simp only [Params.forsSigLen]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (show p.k ≤ 33 by omega) (show 1 + p.a ≤ 15 by omega))
      (show p.n ≤ 32 by omega)) (by decide)
  refine bytesAt_frame hf (fun r hr => ?_) (by omega)
  exact (hd.sub_left (Offset.sub_base _ h)).sub_right (changes_sub hP _ r hr)

theorem laneA_tail_mem (S : BitVec 32) {k : Nat} (hk : k < 4) :
    (⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩ : Region) ∈ changes p S :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_cons_self⟩))

theorem laneB_tail_mem (S : BitVec 32) {k : Nat} (hk : k < 4) :
    (⟨at' S (Layout.laneB k + p.n + 16), Layout.strideB - p.n - 16⟩ : Region) ∈ changes p S :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_cons_of_mem _ List.mem_cons_self⟩))

theorem work_mem (S : BitVec 32) : (⟨State.addr S, workUsed⟩ : Region) ∈ changes p S :=
  List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)

/-- A region within `changes`, for the frames of the steps. -/
abbrev InCh (p : Params) (S : BitVec 32) (r : Region) : Prop := ∃ R ∈ changes p S, Region.Sub r R

theorem inCh_laneA0 (hP : VP p) (S : BitVec 32) {x l : Nat} (h₁ : Layout.laneA 0 + p.n + 16 ≤ x)
    (h₂ : x + l ≤ Layout.laneA 0 + Layout.strideA) : InCh p S ⟨at' S x, l⟩ := by
  have hn := hP.n32
  exact ⟨_, laneA_tail_mem S (k := 0) (by decide), sub_scr S h₁ (by
    simp only [Layout.laneA, Layout.oA, Layout.strideA] at h₂ ⊢; omega)⟩

theorem inCh_laneB0 (hP : VP p) (S : BitVec 32) {x l : Nat} (h₁ : Layout.laneB 0 + p.n + 16 ≤ x)
    (h₂ : x + l ≤ Layout.laneB 0 + Layout.strideB) : InCh p S ⟨at' S x, l⟩ := by
  have hn := hP.n32
  exact ⟨_, laneB_tail_mem S (k := 0) (by decide), sub_scr S h₁ (by
    simp only [Layout.laneB, Layout.oB, Layout.strideB] at h₂ ⊢; omega)⟩

theorem inCh_tchA (hP : VP p) (S : BitVec 32) :
    ∀ r ∈ tch p.n S Layout.oA Layout.strideA, InCh p S r := by
  have hn := hP.n32
  intro r hr
  rcases tch_mem hr with ⟨k, hk, rfl⟩ | rfl
  · exact ⟨_, laneA_tail_mem S hk, sub_scr S (by
      simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega) (by
      simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega)⟩
  · exact ⟨_, work_mem S, by rw [at0]; exact fun _ h => h⟩

theorem inCh_tchB (hP : VP p) (S : BitVec 32) :
    ∀ r ∈ tch p.n S Layout.oB Layout.strideB, InCh p S r := by
  have hn := hP.n32
  intro r hr
  rcases tch_mem hr with ⟨k, hk, rfl⟩ | rfl
  · exact ⟨_, laneB_tail_mem S hk, sub_scr S (by
      simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega) (by
      simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega)⟩
  · exact ⟨_, work_mem S, by rw [at0]; exact fun _ h => h⟩

/-- A frame within the changes. -/
theorem frame_ch {S : BitVec 32} {rs : List Region} {m m' : Mem} (h : Frame rs m m') (hs : ∀ r ∈ rs, InCh p S r) :
    Frame (changes p S) m m' :=
  h.sub hs

/-! ## The index of a tree -/

theorem toNat_byte32 (x : BitVec 8) : (x.setWidth 32).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; omega_using [this])]

/-- What `Fors.index` computes, from the three bytes: bits `q` to `q + a - 1`
of them, most significant first. -/
theorem index_val (x₀ x₁ x₂ : BitVec 8) {q a : Nat} (hq : q < 8) (ha : a ≤ 14) :
    (((x₀.setWidth 32 <<< 16 ||| x₁.setWidth 32 <<< 8) ||| x₂.setWidth 32) <<< (8 + q)) >>> (32 - a) =
      BitVec.ofNat 32 ((x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat) / 2 ^ (24 - q - a) % 2 ^ a) := by
  have h₀ := x₀.isLt
  have h₁ := x₁.isLt
  have h₂ := x₂.isLt
  have e₁ : (x₀.setWidth 32 <<< 16 ||| x₁.setWidth 32 <<< 8).toNat = x₀.toNat * 65536 + x₁.toNat * 256 := by
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, toNat_byte32, toNat_byte32,
      Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega_using [h₀]),
      Nat.mod_eq_of_lt (by omega_using [h₁]), show x₀.toNat * 2 ^ 16 = (x₀.toNat * 2 ^ 16 / 2 ^ 16) <<< 16 by
        rw [Nat.shiftLeft_eq, Nat.mul_div_cancel _ (Nat.two_pow_pos 16)],
      ← Nat.shiftLeft_add_eq_or_of_lt (by omega_using [h₁]), Nat.shiftLeft_eq, Nat.mul_div_cancel _ (Nat.two_pow_pos 16)]
  have e₂ : ((x₀.setWidth 32 <<< 16 ||| x₁.setWidth 32 <<< 8) ||| x₂.setWidth 32).toNat =
      x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat := by
    rw [BitVec.toNat_or, e₁, toNat_byte32, show x₀.toNat * 65536 + x₁.toNat * 256 =
      (x₀.toNat * 256 + x₁.toNat) <<< 8 by rw [Nat.shiftLeft_eq]; omega_using [],
      ← Nat.shiftLeft_add_eq_or_of_lt (by omega_using [h₂]), Nat.shiftLeft_eq]
  apply BitVec.eq_of_toNat_eq
  generalize hy : x₀.toNat * 65536 + x₁.toNat * 256 + x₂.toNat = y at e₂
  have hy24 : y < 2 ^ 24 := by rw [← hy]; omega_using [h₀, h₁, h₂]
  have hlt : y / 2 ^ (24 - q - a) % 2 ^ a < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos a)) (Nat.pow_le_pow_right (by decide) (by omega_using [ha]))
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, e₂, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    toNat32 hlt,
    show (2 : Nat) ^ 32 = 2 ^ (32 - a) * 2 ^ a by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega_using [ha])],
    Nat.mod_mul_right_div_self,
    show (2 : Nat) ^ (32 - a) = 2 ^ (8 + q) * 2 ^ (24 - q - a) by rw [← Nat.pow_add]; congr 1; omega_using [hq, ha],
    Nat.mul_comm y, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _)]

/-- A byte of the digest, in `md` or one of the two after it. -/
theorem getD_bytesAt (m : Mem) (b : Addr) {L j : Nat} (h : j < L) :
    (bytesAt m b L).getD j 0 = m (b + BitVec.ofNat 64 j) := by
  simp only [bytesAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h, Option.map_some,
    Option.getD_some]

/-- Index `t` from the bytes of the digest in memory `m`, which hold `σ`'s. -/
theorem ix_eq (hP : VP p) {m : Mem} {S : BitVec 32} {t : Nat} (ht : t < p.k) {y₀ y₁ y₂ : BitVec 8}
    (e₀ : y₀ = m (at' S (Layout.oDigest + t * p.a / 8)))
    (e₁ : t * p.a / 8 + 1 < p.mdLen → y₁ = m (at' S (Layout.oDigest + (t * p.a / 8 + 1))))
    (e₂ : t * p.a / 8 + 2 < p.mdLen → y₂ = m (at' S (Layout.oDigest + (t * p.a / 8 + 2)))) :
    Ix p m S t = (y₀.toNat * 65536 + y₁.toNat * 256 + y₂.toNat) / 2 ^ (24 - t * p.a % 8 - p.a) % 2 ^ p.a := by
  have hl : (mdAt p m S).length = (p.k * p.a + 7) / 8 := by rw [mdAt, bytesAt_length, hP.md]
  have hb : t * p.a / 8 < p.mdLen := by
    rw [hP.md]; have := Nat.mul_le_mul_right p.a (show t + 1 ≤ p.k by omega); rw [Nat.succ_mul] at this
    have := hP.a1; omega
  have gd : ∀ j, j < p.mdLen → ((mdAt p m S).getD j 0).toNat = (m (at' S (Layout.oDigest + j))).toNat :=
    fun j hj => by rw [mdAt, getD_bytesAt _ _ hj, at'_add]
  refine X86_64.Fors.index_eq hl hP.a ht (by rw [e₀, gd _ hb])
    (fun h => by rw [e₁ (by rw [hl, ← hP.md] at h; exact h), gd _ (by rw [hl, ← hP.md] at h; exact h)])
    (fun h => by rw [e₂ (by rw [hl, ← hP.md] at h; exact h), gd _ (by rw [hl, ← hP.md] at h; exact h)])
    y₁.isLt y₂.isLt

/-! ## The trees' loop -/

/-- Before tree `t`: the trees below it computed, their roots in lane 0 of
`B`; `r7` the tree, `r6` its signature, `r10` `t·2^a`. -/
structure TI (p : Params) (σ : State) (pk a : List Byte) (I : Nat → Nat) (t : Nat) (u : State) : Prop where
  fb : FB p σ pk a I u
  tk : t ≤ p.k
  r7 : u.gpr .r7 = BitVec.ofNat 32 t
  r6 : u.gpr .r6 = σ.gpr .r1 + BitVec.ofNat 32 (t * (p.a + 1) * p.n)
  r10 : u.gpr .r10 = BitVec.ofNat 32 (t * 2 ^ p.a)
  roots : ∀ i < t, bytesAt u.mem (at' (σ.gpr .r0) (rB p i)) p.n = node p σ pk a (I) i p.a

/-! ## The prologue -/

/-! ## The indices -/

section Indices

open VG.Impl.SlhDsa.Arm.Fors (grp)

/-- The number of steps of `indices`. -/
abbrev nG (p : Params) : Nat := (p.k + grp p.a - 1) / grp p.a

/-- `grp a` and `a`, for the parameter sets. -/
theorem grp_cases (hP : VP p) :
    (p.a = 12 ∧ grp p.a = 2) ∨ (p.a = 6 ∧ grp p.a = 4) ∨ (p.a = 14 ∧ grp p.a = 4) := by
  rcases hP.ah with e | e | e <;> rw [e] <;> decide

/-- A step's `grp a · a` bits are whole bytes. -/
theorem grp_mul (hP : VP p) : grp p.a * p.a = 8 * (grp p.a * p.a / 8) := by
  rcases grp_cases hP with ⟨e, g⟩ | ⟨e, g⟩ | ⟨e, g⟩ <;> rw [g, e]

/-- What the steps' counts and offsets need. -/
theorem grp_le (hP : VP p) : 1 ≤ grp p.a ∧ grp p.a ≤ 4 ∧ 1 ≤ nG p ∧ nG p < 256 ∧ p.k ≤ grp p.a * nG p ∧
    grp p.a * nG p ≤ 36 ∧ grp p.a * p.a / 8 ≤ 7 := by
  have hk := hP.k
  have hk1 := hP.k1
  rcases grp_cases hP with ⟨e, g⟩ | ⟨e, g⟩ | ⟨e, g⟩ <;> simp only [nG] <;> rw [g, e] <;> omega

/-- The bytes index `t` of a step reads are in the digest's 64 bytes. -/
theorem idx_bytes (hP : VP p) {t : Nat} (ht : t < grp p.a * nG p) : t * p.a / 8 + 2 < 64 := by
  have hk := hP.k
  rcases grp_cases hP with ⟨e, g⟩ | ⟨e, g⟩ | ⟨e, g⟩ <;> simp only [nG] at ht <;> rw [g] at ht <;> rw [e] <;>
    omega

/-- Index `G·g + j`'s bits: from the step's first byte `G·(g·a/8)`. -/
theorem idx_split (hP : VP p) (G j : Nat) :
    (grp p.a * G + j) * p.a / 8 = G * (grp p.a * p.a / 8) + j * p.a / 8 ∧
      (grp p.a * G + j) * p.a % 8 = j * p.a % 8 := by
  have hm := grp_mul hP
  generalize grp p.a * p.a / 8 = q at hm ⊢
  have e : (grp p.a * G + j) * p.a = j * p.a + 8 * (G * q) := by
    rw [Nat.add_mul, Nat.mul_comm (grp p.a) G, Nat.mul_assoc, hm, Nat.mul_left_comm, Nat.add_comm]
  rw [e, Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_mod_self_left, Nat.add_comm]
  exact ⟨rfl, rfl⟩

theorem enc_small {v : Nat} (h : v < 256) : encodable (BitVec.ofNat 32 v) = true :=
  List.any_eq_true.2 ⟨0, by simp, by
    have h0 : (BitVec.ofNat 32 v).rotateLeft (2 * 0) = BitVec.ofNat 32 v := by ext i; simp
    rw [h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact decide_eq_true h⟩

/-- After `G` steps of `indices` entered in `s`, with the digest's bytes
`m₀`'s and `scratch` at `S`. -/
structure LI (p : Params) (m₀ : Mem) (S : BitVec 32) (s : State) (G : Nat) (u : State) : Prop where
  r2 : u.gpr .r2 = S + BitVec.ofNat 32 (Layout.oDigest + G * (grp p.a * p.a / 8))
  r3 : u.gpr .r3 = S + BitVec.ofNat 32 (Layout.oFidx + 4 * (grp p.a * G))
  r12 : u.gpr .r12 = BitVec.ofNat 32 (nG p - G)
  gpr : ∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r2 → r ≠ .r3 → r ≠ .r12 → u.gpr r = s.gpr r
  sp : u.sp = s.sp
  rd : u.rd = s.rd
  wr : u.wr = s.wr
  syms : u.syms = s.syms
  fidx : ∀ i < grp p.a * G, i < p.k →
    u.mem.readW (at' S (Layout.oFidx + 4 * i)) 32 = BitVec.ofNat 32 (Ix p m₀ S i)
  frame : Frame [⟨at' S Layout.oFidx, 160⟩] s.mem u.mem

/-- Within step `G`, entered in `x`, after `j` of its indices. -/
structure JI (p : Params) (m₀ : Mem) (S : BitVec 32) (s : State) (G : Nat) (x : State) (j : Nat) (u : State) :
    Prop where
  gpr : ∀ r, r ≠ .r0 → r ≠ .r1 → u.gpr r = x.gpr r
  sp : u.sp = x.sp
  rd : u.rd = x.rd
  wr : u.wr = x.wr
  syms : u.syms = x.syms
  fidx : ∀ i < grp p.a * G + j, i < p.k →
    u.mem.readW (at' S (Layout.oFidx + 4 * i)) 32 = BitVec.ofNat 32 (Ix p m₀ S i)
  frame : Frame [⟨at' S Layout.oFidx, 160⟩] s.mem u.mem

/-- What `indices` leaves, entered in `s`. -/
structure IR (p : Params) (m₀ : Mem) (S : BitVec 32) (s u : State) : Prop where
  gpr : ∀ r, r ≠ .r0 → r ≠ .r1 → r ≠ .r2 → r ≠ .r3 → r ≠ .r12 → u.gpr r = s.gpr r
  sp : u.sp = s.sp
  rd : u.rd = s.rd
  wr : u.wr = s.wr
  syms : u.syms = s.syms
  fidx : ∀ i < p.k, u.mem.readW (at' S (Layout.oFidx + 4 * i)) 32 = BitVec.ofNat 32 (Ix p m₀ S i)
  frame : Frame [⟨at' S Layout.oFidx, 160⟩] s.mem u.mem

section
variable (hP : VP p) {m₀ : Mem} {S : BitVec 32} {s : State} (hfit : S.toNat + 65536 ≤ 2 ^ 32)
  (hwr : (⟨State.addr S, 65536⟩ : Region) ∈ s.wr)
  (hdg : ∀ j < 64, s.mem (at' S (Layout.oDigest + j)) = m₀ (at' S (Layout.oDigest + j)))
include hP hfit hwr hdg

/-- Index `j` of step `G`. -/
theorem index_ok {G : Nat} (hG : G < nG p) {x : State} (hx : LI p m₀ S s G x) {j : Nat} (hj : j < grp p.a)
    {u : State} (hu : JI p m₀ S s G x j u) :
    WP isa (.block (Impl.SlhDsa.Arm.Fors.index p.a j)) u (JI p m₀ S s G x (j + 1)) := by
  have ha := hP.a
  have ha1 := hP.a1
  obtain ⟨_, hg4, _, _, _, hg36, hga⟩ := grp_le hP
  obtain ⟨ed, em⟩ := idx_split hP G j
  have htn : grp p.a * G + j < grp p.a * nG p := by
    have := Nat.mul_le_mul_left (grp p.a) (show G + 1 ≤ nG p by omega); rw [Nat.mul_succ] at this; omega
  have hb := idx_bytes hP htn
  rw [ed] at hb
  have hja : j * p.a ≤ 3 * 14 := Nat.mul_le_mul (by omega) ha
  have hwu : (⟨State.addr S, 65536⟩ : Region) ∈ u.wr := by rw [hu.wr, hx.wr]; exact hwr
  have hr2 : u.gpr .r2 = S + BitVec.ofNat 32 (Layout.oDigest + G * (grp p.a * p.a / 8)) := by
    rw [hu.gpr _ (by decide) (by decide), hx.r2]
  have hr3 : u.gpr .r3 = S + BitVec.ofNat 32 (Layout.oFidx + 4 * (grp p.a * G)) := by
    rw [hu.gpr _ (by decide) (by decide), hx.r3]
  -- the digest's bytes are `m₀`'s
  have hm : ∀ d < 64, u.mem (at' S (Layout.oDigest + d)) = m₀ (at' S (Layout.oDigest + d)) := fun d hd => by
    rw [← hdg d hd]
    exact frame_byte hu.frame fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact disj_scr S (.inl (by simp only [Layout.oDigest, Layout.oFidx]; omega))
        (by simp only [Layout.oDigest]; omega) (by simp only [Layout.oFidx]; omega)
  have ea : ∀ {v : BitVec 32} {c : Nat}, v = S + BitVec.ofNat 32 (Layout.oDigest + G * (grp p.a * p.a / 8)) →
      c ≤ 2 → State.addr (v + BitVec.ofNat 32 (j * p.a / 8 + c)) =
        at' S (Layout.oDigest + (G * (grp p.a * p.a / 8) + j * p.a / 8 + c)) := fun hv hc => by
    rw [hv, BitVec.add_assoc, ← BitVec.ofNat_add, addr_at' (by simp only [Layout.oDigest]; omega)]
    simp only [Nat.add_assoc]
  simp only [Impl.SlhDsa.Arm.Fors.index]
  have hq : j * p.a % 8 < 8 := Nat.mod_lt _ (by decide)
  refine wp_ldrb (by omega) (ea (c := 0) hr2 (by decide))
    (in_scr' hwu (by simp only [Layout.oDigest]; omega)) fun u₁ v₁ => ?_
  rw [← v₁.other _ (by decide)] at hr2 hr3
  refine wp_ldrb (by omega) (ea (c := 1) hr2 (by decide))
    (in_scr' (by rw [v₁.wr]; exact hwu) (by simp only [Layout.oDigest]; omega)) fun u₂ v₂ => ?_
  rw [← v₂.other _ (by decide)] at hr2 hr3
  refine wp_mov (eval_lsl (by decide)) fun u₃ v₃ => ?_
  rw [← v₃.other _ (by decide)] at hr2 hr3
  refine wp_dp (op := .orr) (eval_lsl (by decide)) fun u₄ v₄ => ?_
  rw [← v₄.other _ (by decide)] at hr2 hr3
  refine wp_ldrb (by omega) (ea (c := 2) hr2 (by decide))
    (in_scr' (by rw [v₄.wr, v₃.wr, v₂.wr, v₁.wr]; exact hwu) (by simp only [Layout.oDigest]; omega)) fun u₅ v₅ => ?_
  rw [← v₅.other _ (by decide)] at hr2 hr3
  refine wp_dp (op := .orr) (eval_reg _ _) fun u₆ v₆ => ?_
  rw [← v₆.other _ (by decide)] at hr2 hr3
  refine wp_mov (eval_lsl (by omega)) fun u₇ v₇ => ?_
  rw [← v₇.other _ (by decide)] at hr2 hr3
  refine wp_mov (eval_lsr (by omega)) fun u₈ v₈ => ?_
  rw [← v₈.other _ (by decide)] at hr2 hr3
  have hs3 : (u₈.gpr .r3).toNat + 4 * j < 2 ^ 32 := by
    rw [hr3, toNat_add32 (by simp only [Layout.oFidx]; omega)]; simp only [Layout.oFidx]; omega
  have es : at' (u₈.gpr .r3) (4 * j) = at' S (Layout.oFidx + 4 * (grp p.a * G + j)) := by
    rw [hr3, at'_shift (by simp only [Layout.oFidx]; omega)]; congr 1; omega
  have hw8 : InRegions u₈.wr (at' (u₈.gpr .r3) (4 * j)) 4 := by
    rw [es, v₈.wr, v₇.wr, v₆.wr, v₅.wr, v₄.wr, v₃.wr, v₂.wr, v₁.wr]
    exact in_scr hwu (by simp only [Layout.oFidx]; omega)
  refine wp_str' (by omega) hs3 hw8 fun u₉ v₉ => WP.block_nil ?_
  have hm8 : u₈.mem = u.mem := by rw [v₈.mem, v₇.mem, v₆.mem, v₅.mem, v₄.mem, v₃.mem, v₂.mem, v₁.mem]
  have hfw : Frame [⟨at' S (Layout.oFidx + 4 * (grp p.a * G + j)), 4⟩] u.mem u₉.mem := by
    rw [v₉.mem, es, hm8]; exact frame_writeW32 _ _ _
  refine ⟨fun r h0 h1 => ?_, ?_, ?_, ?_, ?_, fun i hi hik => ?_, ?_⟩
  · rw [v₉.gpr, v₈.other _ h0, v₇.other _ h0, v₆.other _ h0, v₅.other _ h1, v₄.other _ h0, v₃.other _ h0,
      v₂.other _ h1, v₁.other _ h0, hu.gpr r h0 h1]
  · rw [v₉.sp, v₈.sp, v₇.sp, v₆.sp, v₅.sp, v₄.sp, v₃.sp, v₂.sp, v₁.sp, hu.sp]
  · rw [v₉.rd, v₈.rd, v₇.rd, v₆.rd, v₅.rd, v₄.rd, v₃.rd, v₂.rd, v₁.rd, hu.rd]
  · rw [v₉.wr, v₈.wr, v₇.wr, v₆.wr, v₅.wr, v₄.wr, v₃.wr, v₂.wr, v₁.wr, hu.wr]
  · rw [v₉.syms, v₈.syms, v₇.syms, v₆.syms, v₅.syms, v₄.syms, v₃.syms, v₂.syms, v₁.syms, hu.syms]
  · by_cases hit : i = grp p.a * G + j
    · subst hit
      have e6 : u₆.gpr .r0 =
          ((u.mem (at' S (Layout.oDigest + (G * (grp p.a * p.a / 8) + j * p.a / 8 + 0)))).setWidth 32 <<< 16 |||
            (u.mem (at' S (Layout.oDigest + (G * (grp p.a * p.a / 8) + j * p.a / 8 + 1)))).setWidth 32 <<< 8) |||
          (u.mem (at' S (Layout.oDigest + (G * (grp p.a * p.a / 8) + j * p.a / 8 + 2)))).setWidth 32 := by
        rw [v₆.gpr, v₅.gpr, v₄.mem, v₃.mem, v₂.mem, v₁.mem, v₅.other _ (by decide), v₄.gpr, v₃.gpr,
          v₃.other _ (by decide), v₂.gpr, v₂.other _ (by decide), v₁.gpr, v₁.mem]
        rfl
      have hix := ix_eq hP hik (m := m₀) (S := S)
        (y₀ := u.mem (at' S (Layout.oDigest + (G * (grp p.a * p.a / 8) + j * p.a / 8 + 0))))
        (y₁ := u.mem (at' S (Layout.oDigest + (G * (grp p.a * p.a / 8) + j * p.a / 8 + 1))))
        (y₂ := u.mem (at' S (Layout.oDigest + (G * (grp p.a * p.a / 8) + j * p.a / 8 + 2))))
        (by rw [ed, hm _ (by omega), Nat.add_zero]) (fun _ => by rw [ed, hm _ (by omega)])
        (fun _ => by rw [ed, hm _ (by omega)])
      rw [em] at hix
      rw [v₉.mem, es, Mem.readW_writeW_self32, v₈.gpr, v₇.gpr, e6, index_val _ _ _ hq ha, hix]
    · rw [readW_keep hfw fun r hr => by
        rw [List.mem_singleton.mp hr]
        exact disj_scr _ (by omega) (by simp only [Layout.oFidx]; omega) (by simp only [Layout.oFidx]; omega)]
      exact hu.fidx i (by omega) hik
  · refine hu.frame.trans (hfw.sub fun r hr => ?_)
    rw [List.mem_singleton.mp hr]
    exact ⟨_, List.mem_singleton_self _, sub_scr _ (by omega) (by omega)⟩

/-- Step `G`: its indices, then the next step's pointers and count, with Z set
after the last. -/
theorem idxStep_ok {G : Nat} (hG : G < nG p) {x : State} (hx : LI p m₀ S s G x) :
    WP isa (.block (Impl.SlhDsa.Arm.Fors.idxStep p.a)) x
      (fun u => LI p m₀ S s (G + 1) u ∧ u.z = decide (G + 1 = nG p)) := by
  obtain ⟨_, hg4, _, hn256, _, hg36, hga⟩ := grp_le hP
  rw [Impl.SlhDsa.Arm.Fors.idxStep, WP.block_append_iff]
  refine WP.mono (wp_range_flatMap (M := isa) (JI p m₀ S s G x) (fun j u hj hu => index_ok hP hfit hwr hdg hG hx hj hu)
    (grp p.a) (Nat.le_refl _) x ⟨fun _ _ _ => rfl, rfl, rfl, rfl, rfl, hx.fidx, hx.frame⟩) fun u hu => ?_
  refine wp_dp (op := .add) (eval_imm (enc_small (by omega))) fun u₁ v₁ =>
    wp_dp (op := .add) (eval_imm (enc_small (by omega))) fun u₂ v₂ =>
    wp_subs (eval_imm (by decide)) fun u₃ v₃ => WP.block_nil ?_
  have hn : nG p < 2 ^ 32 := by omega
  refine ⟨⟨?_, ?_, ?_, fun r h0 h1 h2 h3 h12 => ?_, ?_, ?_, ?_, ?_, fun i hi hik => ?_, ?_⟩, ?_⟩
  · rw [v₃.other _ (by decide), v₂.other _ (by decide), v₁.gpr, hu.gpr _ (by decide) (by decide), hx.r2]
    simp only [dpAp]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  · rw [v₃.other _ (by decide), v₂.gpr, v₁.other _ (by decide), hu.gpr _ (by decide) (by decide), hx.r3]
    simp only [dpAp]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
  · rw [v₃.gpr, v₂.other _ (by decide), v₁.other _ (by decide), hu.gpr _ (by decide) (by decide), hx.r12]
    exact VG.Arm.ZeroLoop.count_pred hG
  · rw [v₃.other _ h12, v₂.other _ h3, v₁.other _ h2, hu.gpr _ h0 h1, hx.gpr _ h0 h1 h2 h3 h12]
  · rw [v₃.fl.sp, v₂.sp, v₁.sp, hu.sp, hx.sp]
  · rw [v₃.fl.rd, v₂.rd, v₁.rd, hu.rd, hx.rd]
  · rw [v₃.fl.wr, v₂.wr, v₁.wr, hu.wr, hx.wr]
  · rw [v₃.fl.syms, v₂.syms, v₁.syms, hu.syms, hx.syms]
  · rw [v₃.fl.mem, v₂.mem, v₁.mem]; exact hu.fidx i (by rw [Nat.mul_succ] at hi; exact hi) hik
  · rw [v₃.fl.mem, v₂.mem, v₁.mem]; exact hu.frame
  · rw [v₃.fl.z, v₂.other _ (by decide), v₁.other _ (by decide), hu.gpr _ (by decide) (by decide), hx.r12,
      VG.Arm.ZeroLoop.count_pred hG]
    exact VG.Arm.ZeroLoop.count_z hn hG

/-- `indices`, entered in `s` with `scratch` (at `S`) in `r4`: index `i` of
the digest whose bytes are `m₀`'s to slot `i` at `oFidx`, for each `i < k`. -/
theorem indices_ok (h4 : s.gpr .r4 = S) :
    WP isa (Impl.SlhDsa.Arm.Fors.indices p.a p.k) s (IR p m₀ S s) := by
  obtain ⟨_, _, hn1, hn256, hkn, _, _⟩ := grp_le hP
  unfold Impl.SlhDsa.Arm.Fors.indices
  refine WP.seq ?_
  rw [List.append_assoc]
  refine lea_ok (d := .r2) (b := .r4) (.inl (by decide)) fun y₁ u₁ => lea_ok (d := .r3) (b := .r4) (.inl (by decide)) fun y₂ u₂ =>
    wp_mov (eval_imm (enc_small hn256)) fun y₃ u₃ => WP.block_nil ?_
  let I : Nat → State → Prop := fun m t => ∃ G, G < nG p ∧ m = nG p - G ∧ LI p m₀ S s G t
  refine WP.loop (M := isa) I ?_ (nG p) _ ⟨0, hn1, (Nat.sub_zero _).symm, ?_⟩
  · rintro m t ⟨G, hG, rfl, ht⟩
    refine WP.mono (idxStep_ok hP hfit hwr hdg hG ht) fun t' ⟨ht', hz⟩ => ?_
    by_cases e : G + 1 = nG p
    · refine .inl ⟨?_, ?_⟩
      · show some (!t'.z) = some false
        rw [hz, decide_eq_true e]; rfl
      · rw [e] at ht'
        exact ⟨ht'.gpr, ht'.sp, ht'.rd, ht'.wr, ht'.syms, fun i hi => ht'.fidx i (by omega) hi, ht'.frame⟩
    · refine .inr ⟨?_, nG p - (G + 1), by omega, G + 1, by omega, rfl, ht'⟩
      show some (!t'.z) = some true
      rw [hz, decide_eq_false e]; rfl
  · refine ⟨?_, ?_, ?_, fun r h0 h1 h2 h3 h12 => ?_, ?_, ?_, ?_, ?_, fun i hi => absurd hi (by omega), ?_⟩
    · rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, h4, Nat.zero_mul, Nat.add_zero]
    · rw [u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), h4, Nat.mul_zero, Nat.mul_zero, Nat.add_zero]
    · rw [u₃.gpr, Nat.sub_zero]
    · rw [u₃.other _ h12, u₂.other _ h3, u₁.other _ h2]
    · rw [u₃.sp, u₂.sp, u₁.sp]
    · rw [u₃.rd, u₂.rd, u₁.rd]
    · rw [u₃.wr, u₂.wr, u₁.wr]
    · rw [u₃.syms, u₂.syms, u₁.syms]
    · rw [u₃.mem, u₂.mem, u₁.mem]; exact Frame.refl _ _

end

end Indices

/-- The prologue: the saves, the arguments to `r4`–`r6`, the indices, and
the first tree. -/
theorem entry_ok (hP : VP p) {σ : State} (c : Ctx p σ) {pk a : List Byte} (hE : Env p σ.mem (σ.gpr .r0) pk a) :
    WP isa (.seq (.block Impl.SlhDsa.Arm.Verify.fpro) (.seq (Impl.SlhDsa.Arm.Fors.indices p.a p.k)
      (.block ([.mov .r7 (.imm 0), .mov .r10 (.imm 0)] : List Instr)))) σ (TI p σ pk a (Ix p σ.mem (σ.gpr .r0)) 0) := by
  have hfit := c.fit
  have hk := hP.k
  refine WP.seq ?_
  unfold Impl.SlhDsa.Arm.Verify.fpro Impl.SlhDsa.Arm.saveRegs
  refine WP.block_append (WP.mono (saveRegsAt_ok (b := .r0) (o := Layout.oSave 2 0) (rs := fsaved) (by decide)
    (by rw [show fsaved.length = 8 from rfl]; simp only [Layout.oSave, Layout.oFrame, Layout.oVars, Layout.frameLen]
        omega)
    (in_scr c.scr (by decide))) fun s₀ h₀ => ?_)
  refine wp_movr fun s₁ u₁ => wp_movr fun s₂ u₂ => wp_movr fun s₃ u₃ => WP.block_nil ?_
  have k3 : Keep σ s₃ := h₀.keep.trans ((upd_keep u₁).trans ((upd_keep u₂).trans (upd_keep u₃)))
  have m3 : s₃.mem = s₀.mem := by rw [u₃.mem, u₂.mem, u₁.mem]
  have g3 : ∀ r, r ≠ .r4 → r ≠ .r6 → r ≠ .r5 → s₃.gpr r = σ.gpr r := fun r h4 h6 h5 => by
    rw [u₃.other _ h5, u₂.other _ h6, u₁.other _ h4, h₀.gpr]
  have r4 : s₃.gpr .r4 = σ.gpr .r0 := by
    rw [u₃.other _ (by decide), u₂.other _ (by decide), u₁.gpr, h₀.gpr]
  have r5 : s₃.gpr .r5 = σ.gpr .r2 := by rw [u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide), h₀.gpr]
  have r6 : s₃.gpr .r6 = σ.gpr .r1 := by rw [u₃.other _ (by decide), u₂.gpr, u₁.other _ (by decide), h₀.gpr]
  have hdg : ∀ j < 64, s₃.mem (at' (σ.gpr .r0) (Layout.oDigest + j)) =
      σ.mem (at' (σ.gpr .r0) (Layout.oDigest + j)) := fun j hj => by
    rw [m3]
    exact frame_byte h₀.frame fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact disj_scr _ (.inr (by rw [show 4 * fsaved.length = 32 from rfl]; simp only [Layout.oSave, Layout.oFrame,
        Layout.oVars, Layout.frameLen, Layout.oDigest]; omega)) (by simp only [Layout.oDigest]; omega) (by decide)
  refine WP.seq (WP.mono (indices_ok hP c.fit (by rw [k3.wr]; exact c.scr) hdg r4) fun u hu => ?_)
  refine wp_mov (eval_imm (by decide)) fun u₁ v₁ => wp_mov (eval_imm (by decide)) fun u₂ v₂ => WP.block_nil ?_
  have sp2 : u₂.sp = σ.sp := by rw [v₂.sp, v₁.sp, hu.sp, k3.sp]
  have rd2 : u₂.rd = σ.rd := by rw [v₂.rd, v₁.rd, hu.rd, k3.rd]
  have wr2 : u₂.wr = σ.wr := by rw [v₂.wr, v₁.wr, hu.wr, k3.wr]
  have m2 : u₂.mem = u.mem := by rw [v₂.mem, v₁.mem]
  have g2 : ∀ r, r ≠ .r7 → r ≠ .r10 → r ≠ .r0 → r ≠ .r1 → r ≠ .r2 → r ≠ .r3 → r ≠ .r12 → u₂.gpr r = s₃.gpr r :=
    fun r h7 h10 h0 h1 h2 h3 h12 => by rw [v₂.other _ h10, v₁.other _ h7, hu.gpr _ h0 h1 h2 h3 h12]
  have f1 : Frame (changes p (σ.gpr .r0)) σ.mem s₀.mem := frame_ch h₀.frame fun r hr => by
    rw [List.mem_singleton.mp hr]
    refine ⟨⟨at' (σ.gpr .r0) Layout.oVars, 4 * Layout.frameLen⟩,
      List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)), ?_⟩
    exact sub_scr _ (by decide) (by decide)
  have f2 : Frame (changes p (σ.gpr .r0)) s₃.mem u.mem := frame_ch hu.frame fun r hr => by
    rw [List.mem_singleton.mp hr]
    refine ⟨⟨at' (σ.gpr .r0) Layout.oFidx, 160⟩, List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))), ?_⟩
    exact sub_scr _ (Nat.le_refl _) (by omega)
  rw [m3] at f2
  have fr : Frame (changes p (σ.gpr .r0)) σ.mem u₂.mem := by rw [m2]; exact f1.trans f2
  have e7 : u₂.gpr .r7 = 0 := by rw [v₂.other _ (by decide), v₁.gpr]
  refine ⟨⟨by rw [g2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r4],
    by rw [g2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r5],
    by rw [g2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g3 _ (by decide) (by decide) (by decide)],
    sp2, rd2, wr2, env_changes hP hE fr, fun i hi => ?_, fun i hi => by rw [m2]; exact hu.fidx i hi, fr⟩,
    Nat.zero_le _, e7, ?_, ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · have hi8 : i < 8 := hi
    have hd : ∀ r ∈ [(⟨at' (σ.gpr .r0) Layout.oFidx, 160⟩ : Region)],
        Region.Disjoint ⟨at' (σ.gpr .r0) (Layout.oSave 2 0) + BitVec.ofNat 64 (4 * i), 4⟩ r := fun r hr => by
      have e1 : Layout.oSave 2 0 = 1152 := rfl
      have e2 : Layout.oFidx = 1728 := rfl
      rw [List.mem_singleton.mp hr, ← at'_add, e1, e2]
      exact disj_scr _ (.inl (by omega)) (by omega) (by omega)
    rw [m2, readW_keep hu.frame hd, m3]
    exact h₀.words i hi
  · rw [g2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r6, Nat.zero_mul, Nat.zero_mul, BitVec.add_zero]
  · rw [v₂.gpr, Nat.zero_mul]; rfl


/-! ## Steps that keep the invariants -/

/-- The part of `scratch` between `work` and the lanes: the frames, the keys,
the digest and the indices. -/
abbrev low (S : BitVec 32) : Region := ⟨at' S 1024, 1728⟩

theorem low_sub (S : BitVec 32) {x l : Nat} (h₁ : 1024 ≤ x) (h₂ : x + l ≤ 2752) : Region.Sub ⟨at' S x, l⟩ (low S) :=
  sub_scr S h₁ (by omega)

/-- A part of `scratch` from the lanes on, or in `work`, is outside `low`. -/
theorem low_disj (S : BitVec 32) {x l : Nat} (h : 2752 ≤ x ∨ x + l ≤ 1024) (hx : x + l ≤ 65536) :
    Region.Disjoint (low S) ⟨at' S x, l⟩ :=
  disj_scr S (by omega) (by omega) hx

theorem tch_low {n : Nat} (S : BitVec 32) {o st : Nat} (ho : 2752 ≤ o) (hol : o + 4 * st ≤ 65536)
    (hno : n + 32 + n ≤ st) : ∀ r ∈ tch n S o st, Region.Disjoint (low S) r := by
  intro r hr
  rcases tch_mem hr with ⟨k, hk, rfl⟩ | rfl
  · have hks : k * st + st ≤ 4 * st := by
      have := Nat.mul_le_mul_right st (show k + 1 ≤ 4 by omega); rw [Nat.succ_mul] at this; exact this
    exact low_disj S (.inl (by omega)) (by omega)
  · exact low_disj S (.inr (by simp only [workUsed]; omega)) (by simp only [workUsed]; omega)

theorem FB.mono (hP : VP p) {σ u u' : State} {pk a : List Byte} {I : Nat → Nat} (h : FB p σ pk a I u)
    (hsp : u'.sp = u.sp) (hrd : u'.rd = u.rd) (hwr : u'.wr = u.wr) (g4 : u'.gpr .r4 = u.gpr .r4) (g5 : u'.gpr .r5 = u.gpr .r5) (g11 : u'.gpr .r11 = u.gpr .r11)
    {W : List Region} (hf : Frame W u.mem u'.mem) (hin : ∀ r ∈ W, InCh p (σ.gpr .r0) r)
    (hd : ∀ r ∈ W, Region.Disjoint (low (σ.gpr .r0)) r) : FB p σ pk a I u' := by
  have hk := hP.k
  have fc := frame_ch hf hin
  refine ⟨by rw [g4, h.r4], by rw [g5, h.r5], by rw [g11, h.r11], by rw [hsp, h.sp], by rw [hrd, h.rd],
    by rw [hwr, h.wr], env_changes hP h.env fc, fun i hi => ?_, fun i hi => ?_, h.frame.trans fc⟩
  · have hi8 : i < 8 := hi
    rw [readW_keep hf fun r hr => (hd r hr).sub_left (by
      rw [← at'_add]; exact low_sub _ (by simp only [Layout.oSave, Layout.oFrame, Layout.oVars]; omega)
        (by simp only [Layout.oSave, Layout.oFrame, Layout.oVars, Layout.frameLen]; omega))]
    exact h.saved i hi
  · rw [readW_keep hf fun r hr => (hd r hr).sub_left (low_sub _ (by simp only [Layout.oFidx]; omega)
      (by simp only [Layout.oFidx]; omega))]
    exact h.fidx i hi

/-- `FB` across a write of the public key's place, `oMsg`. -/
theorem FB.monoMsg (hP : VP p) {σ u u' : State} {pk a : List Byte} {I : Nat → Nat} (h : FB p σ pk a I u)
    (hsp : u'.sp = u.sp) (hrd : u'.rd = u.rd) (hwr : u'.wr = u.wr) (g4 : u'.gpr .r4 = u.gpr .r4)
    (g5 : u'.gpr .r5 = u.gpr .r5) (g11 : u'.gpr .r11 = u.gpr .r11)
    (hf : Frame [⟨at' (σ.gpr .r0) Layout.oMsg, p.n⟩] u.mem u'.mem) : FB p σ pk a I u' := by
  have hk := hP.k
  have hn := hP.n32
  have fc : Frame (changes p (σ.gpr .r0)) u.mem u'.mem := frame_ch hf fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact ⟨⟨at' (σ.gpr .r0) Layout.oMsg, 64⟩, List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), sub_scr _ (Nat.le_refl _) (by omega)⟩
  refine ⟨by rw [g4, h.r4], by rw [g5, h.r5], by rw [g11, h.r11], by rw [hsp, h.sp], by rw [hrd, h.rd],
    by rw [hwr, h.wr], env_changes hP h.env fc, fun i hi => ?_, fun i hi => ?_, h.frame.trans fc⟩
  · have hi8 : i < 8 := hi
    rw [readW_keep hf fun r hr => by
      rw [List.mem_singleton.mp hr, ← at'_add]
      exact disj_scr _ (.inl (by lay)) (by lay) (by lay)]
    exact h.saved i hi
  · rw [readW_keep hf fun r hr => by
      rw [List.mem_singleton.mp hr]
      exact disj_scr _ (.inr (by lay)) (by lay) (by lay)]
    exact h.fidx i hi

/-- The roots so far, in lane 0 of `B`. -/
abbrev rootsR (p : Params) (S : BitVec 32) : Region := ⟨at' S (rB p 0), p.k * p.n⟩

theorem TI.mono (hP : VP p) {σ u u' : State} {pk a : List Byte} {I : Nat → Nat} {t : Nat}
    (h : TI p σ pk a I t u) (hsp : u'.sp = u.sp) (hrd : u'.rd = u.rd) (hwr : u'.wr = u.wr)
    (g : ∀ r, r = .r4 ∨ r = .r5 ∨ r = .r6 ∨ r = .r7 ∨ r = .r10 ∨ r = .r11 → u'.gpr r = u.gpr r)
    {W : List Region} (hf : Frame W u.mem u'.mem) (hin : ∀ r ∈ W, InCh p (σ.gpr .r0) r)
    (hd : ∀ r ∈ W, Region.Disjoint (low (σ.gpr .r0)) r)
    (hr : ∀ r ∈ W, Region.Disjoint (rootsR p (σ.gpr .r0)) r) : TI p σ pk a I t u' := by
  have hn := hP.n32
  have hk := hP.k
  refine ⟨h.fb.mono hP hsp hrd hwr (g _ (by simp)) (g _ (by simp)) (g _ (by simp)) hf hin hd, h.tk,
    by rw [g _ (by simp), h.r7], by rw [g _ (by simp), h.r6], by rw [g _ (by simp), h.r10], fun i hi => ?_⟩
  have hik : i < p.k := Nat.lt_of_lt_of_le hi h.tk
  have hsub : Region.Sub ⟨at' (σ.gpr .r0) (rB p i), p.n⟩ (rootsR p (σ.gpr .r0)) := by
    have : i * p.n + p.n ≤ p.k * p.n := by
      have := Nat.mul_le_mul_right p.n (show i + 1 ≤ p.k by omega); rw [Nat.succ_mul] at this; exact this
    exact sub_scr _ (by simp only [rB, Nat.zero_mul]; omega) (by simp only [rB, Nat.zero_mul]; omega)
  rw [bytesAt_keep hf (fun r hr' => (hr r hr').sub_left hsub) (by omega)]
  exact h.roots i hi

end VG.Proof.SlhDsa.Arm.VerifyFors
