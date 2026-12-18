module

public import VerifiedGarbage.Proof.SlhDsa.Internal
public import VerifiedGarbage.Proof.SlhDsa.Arm.Thash4Contract
public import VerifiedGarbage.Impl.SlhDsa.Arm.Layout

/-!
# SLH-DSA on ARMv7: the contracts of the internal functions

Untrusted: only verified code calls these functions (`Impl/SlhDsa/Arm/`),
so their contracts are the callers' proofs' business. They are AArch64's
(`Proof/SlhDsa/AArch64/Contracts.lean`) in AAPCS's registers: each function
takes the working space `scratch` in `r0` (`S`), 64 KiB laid out as
`Impl/SlhDsa/Arm/Layout.lean` says, and the caller has set up in it what
`Env` says: `SK.seed` (but for verification), in every lane `PK.seed`
and the layer and tree addresses `a16` of the tree, and for SHA2 the hash
value after `PK.seed`'s block at `oMid`, which `thash4` reads and no
internal function changes. Each may change the
parts of `scratch` that its changes list, and its output buffer, and keeps
the rest, `Env` with it, as it was. None uses the stack: their calls (`bl`)
store nothing there, and each keeps its return address in its frame in
`scratch` (`Layout.oFrame`).

What a function keeps across its calls is outside their changes: its saved
registers in its own frame (frame 0 is `wotsLeaves4`'s, 1 `xmssTree`'s and
`xmssPk`'s, 2 `forsSign`'s and `forsPk`'s, 3 `levels`'), its public values in
callee-saved registers (`r4`–`r11`, which every callee restores), and what
the functions the Rust code calls keep at `oTop`, the keys, the digest and
the sponge's state, which no internal function changes.

The values are the specification's (`Spec/SlhDsa.lean`), through the
definitions of `Proof/SlhDsa/Internal.lean`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.Arm

open VG VG.Arm
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.Arm (Layout)

variable (p : Params)

/-- The size of `scratch`. -/
def scratchLen : Nat := 65536

/-- What the caller has set up in `scratch` at `S`, in the memory `m`: in
each of the eight lanes `PK.seed` then the tree's 16 bytes `a16`, and what
the family's `thash4` needs at `oMid` with `PK.seed` (`Thash4Fam.Mid`: for
SHA2, the hash value after `PK.seed`'s block). -/
structure Env (m : Mem) (S : BitVec 32) (pkSeed a16 : List Byte) : Prop where
  seedA : ∀ k < 4, bytesAt m (at' S (Layout.laneA k)) p.n = pkSeed
  seedB : ∀ k < 4, bytesAt m (at' S (Layout.laneB k)) p.n = pkSeed
  adrsA : ∀ k < 4, bytesAt m (at' S (Layout.laneA k + p.n)) 16 = a16
  adrsB : ∀ k < 4, bytesAt m (at' S (Layout.laneB k + p.n)) 16 = a16
  mid : (famOf p).Mid (bytesAt m (at' S Layout.oMid) 32) pkSeed

/-- What `thash4` needs at `oMid` is kept by a frame apart from it. -/
theorem mid_frame {p : Params} {m m' : Mem} {S : BitVec 32} {pk : List Byte} {rs : List Region}
    (h : (famOf p).Mid (bytesAt m (at' S Layout.oMid) 32) pk) (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨at' S Layout.oMid, 32⟩ r) :
    (famOf p).Mid (bytesAt m' (at' S Layout.oMid) 32) pk := by
  have e : bytesAt m' (at' S Layout.oMid) 32 = bytesAt m (at' S Layout.oMid) 32 := by
    simp only [bytesAt]
    exact List.map_congr_left fun i hi => hf.bytes (R := ⟨_, 32⟩) hd (show 32 ≤ 2 ^ 64 by decide) (List.mem_range.mp hi)
  rw [e]; exact h

/-- What `thash4` needs at `oMid`, with the key at `o`, which is `PK.seed`. -/
theorem Env.midAt {p : Params} {m : Mem} {S : BitVec 32} {pk a16 : List Byte} (h : Env p m S pk a16) {o : Nat}
    (ho : bytesAt m (at' S o) p.n = pk) :
    (famOf p).Mid (bytesAt m (at' S Layout.oMid) 32) (bytesAt m (at' S o) p.n) := by
  rw [ho]; exact h.mid

/-! ### A memory for the contracts' witnesses -/

/-- Zeros, but at `S + oMid` the hash value after the block of a key of `n`
zeros (`sha2Mid`). -/
@[irreducible] def satMem (S : BitVec 32) (n : Nat) : Mem := fun a =>
  if S.toNat + Layout.oMid ≤ a.toNat ∧ a.toNat < S.toNat + Layout.oMid + 32 then
    (sha2Mid (List.replicate n 0)).getD (a.toNat - (S.toNat + Layout.oMid)) 0
  else 0

theorem at'_toNat (S : BitVec 32) {o : Nat} (h : o < 2 ^ 32) : (at' S o).toNat = S.toNat + o := by
  have := S.isLt
  simp only [at', State.addr, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := S.toNat) (by omega), Nat.mod_eq_of_lt (a := o) (by omega), Nat.mod_eq_of_lt (by omega)]

theorem at'_add_ofNat (S : BitVec 32) (o i : Nat) : at' S o + BitVec.ofNat 64 i = at' S (o + i) := by
  simp only [at']; rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem satMem_off {S : BitVec 32} {n o : Nat} (h : o < Layout.oMid ∨ Layout.oMid + 32 ≤ o) (ho : o < 2 ^ 32) :
    satMem S n (at' S o) = 0 := by
  simp only [satMem, at'_toNat S ho]
  rw [ite_eq_right (by omega)]

theorem bytesAt_satMem {S : BitVec 32} {n o l : Nat} (h : o + l ≤ Layout.oMid ∨ Layout.oMid + 32 ≤ o)
    (ho : o + l < 2 ^ 32) : bytesAt (satMem S n) (at' S o) l = List.replicate l 0 := by
  refine List.ext_getElem (by simp [bytesAt]) fun i h₁ _ => ?_
  simp only [bytesAt, List.length_map, List.length_range] at h₁
  simp only [bytesAt, List.getElem_map, List.getElem_range, List.getElem_replicate, at'_add_ofNat]
  exact satMem_off (by omega) (by omega)

/-- Bytes of the witnesses' memory past `oMid`. -/
theorem satLane {S : BitVec 32} {n o l : Nat} (h : Layout.oMid + 32 ≤ o ∧ o + l ≤ 65536) :
    bytesAt (satMem S n) (at' S o) l = List.replicate l 0 :=
  bytesAt_satMem (.inr h.1) (by have := h.2; omega)

/-- A word of the witnesses' memory apart from `oMid`. -/
theorem satMem_readW {S : BitVec 32} {n o : Nat} (h : o + 4 ≤ Layout.oMid ∨ Layout.oMid + 32 ≤ o)
    (ho : o + 4 < 2 ^ 32) : (satMem S n).readW (at' S o) 32 = 0 := by
  simp only [Mem.readW]
  rw [Mem.read_eq_of_bytes (v := 0) fun j hj => by
    rw [at'_add_ofNat, satMem_off (by omega) (by omega)]; exact (BitVec.eq_of_toNat_eq (by simp)).symm]
  rfl

theorem satMem_mid (p : Params) (S : BitVec 32) :
    (famOf p).Mid (bytesAt (satMem S p.n) (at' S Layout.oMid) 32) (List.replicate p.n 0) := by
  cases hf : p.family
  · rw [famOf_sha2 hf]
    show bytesAt (satMem S p.n) (at' S Layout.oMid) 32 = sha2Mid (List.replicate p.n 0)
    have hl : (sha2Mid (List.replicate p.n 0)).length = 32 := by simp only [sha2Mid, List.length_map, List.length_range]
    refine List.ext_getElem (by rw [hl]; simp [bytesAt]) fun i h₁ _ => ?_
    simp only [bytesAt, List.length_map, List.length_range] at h₁
    simp only [bytesAt, List.getElem_map, List.getElem_range, at'_add_ofNat, satMem,
      at'_toNat S (show Layout.oMid + i < 2 ^ 32 by simp only [Layout.oMid]; omega)]
    rw [ite_eq_left ⟨by omega, by omega⟩, show S.toNat + (Layout.oMid + i) - (S.toNat + Layout.oMid) = i by omega,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  · rw [famOf_shake hf]; trivial

/-- The witnesses' memory sets up `Env`, with zeros for `PK.seed` and `a16`. -/
theorem satEnv (p : Params) (hn : p.n ≤ 32) (S : BitVec 32) :
    Env p (satMem S p.n) S (List.replicate p.n 0) (List.replicate 16 0) :=
  ⟨fun k hk => satLane ⟨by simp only [Layout.laneA, Layout.oA, Layout.strideA, Layout.oMid]; omega,
      by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega⟩,
    fun k hk => satLane ⟨by simp only [Layout.laneB, Layout.oB, Layout.strideB, Layout.oMid]; omega,
      by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega⟩,
    fun k hk => satLane ⟨by simp only [Layout.laneA, Layout.oA, Layout.strideA, Layout.oMid]; omega,
      by simp only [Layout.laneA, Layout.oA, Layout.strideA]; omega⟩,
    fun k hk => satLane ⟨by simp only [Layout.laneB, Layout.oB, Layout.strideB, Layout.oMid]; omega,
      by simp only [Layout.laneB, Layout.oB, Layout.strideB]; omega⟩, satMem_mid p S⟩

/-- `SK.seed` at its place. -/
def SkAt (m : Mem) (S : BitVec 32) (skSeed : List Byte) : Prop := bytesAt m (at' S Layout.oSkSeed) p.n = skSeed

/-- The lanes but their `PK.seed` and `a16`: from byte `n + 16` of each. -/
def laneTails (S : BitVec 32) : List Region :=
  (List.range 4).flatMap (fun k =>
    [⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩,
      ⟨at' S (Layout.laneB k + p.n + 16), Layout.strideB - p.n - 16⟩])

/-- The parts of `scratch` the internal functions may change: what
`thash4` writes of its work, the frames, the lanes but their `PK.seed` and
`a16`, the digits, the nodes, the subtree roots, the message, the FORS
indices. Not `oTop`, the keys, the digest or the sponge's state. -/
def changes (S : BitVec 32) : List Region :=
  [⟨State.addr S, workUsed⟩, ⟨at' S Layout.oVars, 4 * Layout.frameLen⟩] ++ laneTails p S ++
  [⟨at' S Layout.oDigits, 128⟩, ⟨at' S Layout.oN, 32 * Layout.nodeSlots⟩, ⟨at' S Layout.oRoots, 1024⟩,
    ⟨at' S Layout.oMsg, 64⟩, ⟨at' S Layout.oFidx, 160⟩]

/-- The regions of a function with `scratch` at `S`, the writable buffer
`out` (outside the part of `scratch` below `oSigTmp`, which it may be
after) and the read-only `rd`, at the state `s`. -/
structure Regions (s : State) (S : BitVec 32) (rd : List Region) (out : Region) : Prop where
  rd_eq : s.rd = rd
  wr_eq : s.wr = [⟨State.addr S, scratchLen⟩, out]
  scr_fit : S.toNat + scratchLen ≤ 2 ^ 32
  out_fit : out.base.toNat + out.len ≤ 2 ^ 32
  out_scr : out.Disjoint ⟨State.addr S, Layout.oSigTmp⟩
  rd_fit : ∀ r ∈ rd, r.base.toNat + r.len ≤ 2 ^ 32
  rd_scr : ∀ r ∈ rd, r.Disjoint ⟨State.addr S, scratchLen⟩

/-! ## `wotsLeaves4(scratch = r0, kp = r1, idx = r2, sig = r3)` -/

/-- The digit `i` at `oDigits`. -/
def digitAt (m : Mem) (S : BitVec 32) (i : Nat) : Nat := (m (at' S (Layout.oDigits + i))).toNat

/-- What `wotsLeaves4` may change in `scratch`, for the key pairs from `kp`:
what `thash4` writes of its work, frame 0, the lanes but their `PK.seed` and
`a16`, and the four nodes. -/
def wotsChanges (S : BitVec 32) (kp : Nat) : List Region :=
  [⟨State.addr S, workUsed⟩, ⟨at' S (Layout.oFrame 0), Layout.frameLen⟩] ++ laneTails p S ++
  [⟨at' S (Layout.oN + kp * p.n), 4 * p.n⟩]

def wots4Contract : Contract isa where
  pre s :=
    let S := s.gpr .r0
    Regions s S [] ⟨State.addr (s.gpr .r3), p.len * p.n⟩ ∧
      (∃ pkSeed a16, Env p s.mem S pkSeed a16) ∧
      (s.gpr .r1).toNat % 4 = 0 ∧ ((s.gpr .r1).toNat + 4) * p.n ≤ 32 * Layout.nodeSlots ∧
      (s.gpr .r2).toNat < 2 ^ 31 ∧ ∀ i < p.len, digitAt s.mem S i < 16
  post s s' :=
    let S := s.gpr .r0
    let kp := (s.gpr .r1).toNat
    let idx := (s.gpr .r2).toNat
    ∀ pkSeed a16 skSeed, Env p s.mem S pkSeed a16 → SkAt p s.mem S skSeed →
      Env p s'.mem S pkSeed a16 ∧
      (∀ k < 4, bytesAt s'.mem (at' S (Layout.oN + (kp + k) * p.n)) p.n =
        wotsPkGen p skSeed pkSeed (wotsAdrs a16 (kp + k))) ∧
      (kp ≤ idx ∧ idx < kp + 4 → ∀ i < p.len,
        bytesAt s'.mem (at' (s.gpr .r3) (i * p.n)) p.n =
          wotsChainAt p skSeed pkSeed a16 idx i (digitAt s.mem S i)) ∧
      (¬ (kp ≤ idx ∧ idx < kp + 4) →
        bytesAt s'.mem (State.addr (s.gpr .r3)) (p.len * p.n) = bytesAt s.mem (State.addr (s.gpr .r3)) (p.len * p.n)) ∧
      Frame (wotsChanges p S kp ++ [⟨State.addr (s.gpr .r3), p.len * p.n⟩]) s.mem s'.mem
  pub s₁ s₂ := s₁.gpr .r0 = s₂.gpr .r0 ∧ s₁.gpr .r1 = s₂.gpr .r1 ∧ s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.sp = s₂.sp

/-! ## `levels(scratch = r0, count = r1, z₀ = r2, auth = r3)`

With frame 3's variables 0 to 4 `capBase`, `adrsBase`, `type`, `kp` and
`idx` (`Tree.setParams`); `count = 2^h` for the number `h` of heights. The
nodes are at `oN` (FORS copies its subtrees' roots there first). -/

/-- Variable `i` of frame `f`, as the caller stored it. -/
def varAt (m : Mem) (S : BitVec 32) (f i : Nat) : BitVec 32 := m.readW (at' S (Layout.oVar f i)) 32

/-- The `c` nodes at `a`. -/
def nodesAt (m : Mem) (a : Addr) (c : Nat) : List (List Byte) :=
  (List.range c).map fun i => bytesAt m (a + BitVec.ofNat 64 (i * p.n)) p.n

/-- The number of heights `levels` computes, `h` for `count = 2^h`. -/
def heightsOf (s : State) : Nat := (s.gpr .r1).toNat.log2

/-- What `levels` may change in `scratch`, for `count` nodes at `oN`: what
`thash4` writes of its work, frame 3, the fields and messages of the lanes
`A`, and the nodes, with the 8 after them. -/
def levelsChanges (S : BitVec 32) (count : Nat) : List Region :=
  (List.range 4).map (fun k => (⟨at' S (Layout.laneA k + p.n + 16), 16 + 2 * p.n⟩ : Region)) ++
  [⟨State.addr S, workUsed⟩, ⟨at' S (Layout.oFrame 3), Layout.frameLen⟩,
    ⟨at' S Layout.oN, (count + 8) * p.n⟩]

def levelsContract : Contract isa where
  pre s :=
    let S := s.gpr .r0
    let h := heightsOf s
    Regions s S [] ⟨State.addr (s.gpr .r3), h * p.n⟩ ∧
      (∃ pkSeed a16, Env p s.mem S pkSeed a16) ∧
      1 ≤ h ∧ (s.gpr .r2).toNat + h ≤ 14 ∧ (s.gpr .r1).toNat = 2 ^ h ∧
      ((s.gpr .r1).toNat + 8) * p.n ≤ 32 * Layout.nodeSlots ∧
      (varAt s.mem S 3 0).toNat < 2 ^ 24 ∧ (varAt s.mem S 3 1).toNat < 2 ^ 24 ∧
      (varAt s.mem S 3 4).toNat < 2 ^ 31
  post s s' :=
    let S := s.gpr .r0
    let z₀ := (s.gpr .r2).toNat
    let h := heightsOf s
    let auth := State.addr (s.gpr .r3)
    let L := nodesAt p s.mem (at' S Layout.oN) (s.gpr .r1).toNat
    let up := upNodes p
    ∀ pkSeed a16, Env p s.mem S pkSeed a16 →
      let ty := (varAt s.mem S 3 2).toNat
      let kp := (varAt s.mem S 3 3).toNat
      let base := (varAt s.mem S 3 1).toNat
      Env p s'.mem S pkSeed a16 ∧
      bytesAt s'.mem (at' S Layout.oN) p.n = (up pkSeed a16 ty kp base z₀ L h).getD 0 [] ∧
      (∀ r < h, bytesAt s'.mem (auth + BitVec.ofNat 64 (r * p.n)) p.n =
        xorB (bytesAt s.mem (auth + BitVec.ofNat 64 (r * p.n)) p.n)
          (pick p.n (up pkSeed a16 ty kp base z₀ L r) ((varAt s.mem S 3 0).toNat / 2 ^ (z₀ + r))
            (varAt s.mem S 3 4).toNat (z₀ + r))) ∧
      Frame (levelsChanges p S (s.gpr .r1).toNat ++ [⟨auth, h * p.n⟩]) s.mem s'.mem
  pub s₁ s₂ := s₁.gpr .r0 = s₂.gpr .r0 ∧ s₁.gpr .r1 = s₂.gpr .r1 ∧ s₁.gpr .r2 = s₂.gpr .r2 ∧
    s₁.gpr .r3 = s₂.gpr .r3 ∧ s₁.sp = s₂.sp

/-! ## `xmssTree(scratch = r0, idx = r1, sig = r2)` -/

def xmssContract : Contract isa where
  pre s :=
    let S := s.gpr .r0
    Regions s S [] ⟨State.addr (s.gpr .r2), p.xmssSigLen⟩ ∧ (∃ pkSeed a16, Env p s.mem S pkSeed a16) ∧
      (s.gpr .r1).toNat < 2 ^ 31
  post s s' :=
    let S := s.gpr .r0
    let idx := (s.gpr .r1).toNat
    let M := bytesAt s.mem (at' S Layout.oMsg) p.n
    ∀ pkSeed a16 skSeed, Env p s.mem S pkSeed a16 → SkAt p s.mem S skSeed →
      Env p s'.mem S pkSeed a16 ∧
      bytesAt s'.mem (at' S Layout.oMsg) p.n = xmssNode p skSeed 0 p.hp pkSeed (treeAdrs a16) ∧
      (idx < 2 ^ p.hp →
        bytesAt s'.mem (State.addr (s.gpr .r2)) p.xmssSigLen = xmssSign p M skSeed idx pkSeed (treeAdrs a16)) ∧
      Frame (changes p S ++ [⟨State.addr (s.gpr .r2), p.xmssSigLen⟩]) s.mem s'.mem
  pub s₁ s₂ := s₁.gpr .r0 = s₂.gpr .r0 ∧ s₁.gpr .r2 = s₂.gpr .r2 ∧ s₁.sp = s₂.sp

/-! ## `forsSign(scratch = r0, sig = r1, kp = r2)` -/

/-- The message digest `md` at `oDigest`. -/
def mdAt (m : Mem) (S : BitVec 32) : List Byte := bytesAt m (at' S Layout.oDigest) p.mdLen

def forsContract : Contract isa where
  pre s :=
    let S := s.gpr .r0
    Regions s S [] ⟨State.addr (s.gpr .r1), p.forsSigLen⟩ ∧ (∃ pkSeed a16, Env p s.mem S pkSeed a16)
  post s s' :=
    let S := s.gpr .r0
    let kp := (s.gpr .r2).toNat
    ∀ pkSeed a16 skSeed, Env p s.mem S pkSeed a16 → SkAt p s.mem S skSeed →
      let sigF := forsSign p (mdAt p s.mem S) skSeed pkSeed (forsAdrs a16 kp)
      Env p s'.mem S pkSeed a16 ∧
      bytesAt s'.mem (State.addr (s.gpr .r1)) p.forsSigLen = sigF ∧
      bytesAt s'.mem (at' S Layout.oMsg) p.n = forsPkFromSig p sigF (mdAt p s.mem S) pkSeed (forsAdrs a16 kp) ∧
      Frame (changes p S ++ [⟨State.addr (s.gpr .r1), p.forsSigLen⟩]) s.mem s'.mem
  pub s₁ s₂ := s₁.gpr .r0 = s₂.gpr .r0 ∧ s₁.gpr .r1 = s₂.gpr .r1 ∧ s₁.sp = s₂.sp

/-! ## Verification: `xmssPk(scratch = r0, idx = r1, sig = r2)` and
`forsPk(scratch = r0, sig = r1, kp = r2)`, with the signature read-only

Every input of verification is public, and the code branches on the
signature, the message at `oMsg` and the digest: the contracts say they are
public. -/

def xmssPkContract : Contract isa where
  pre s :=
    let S := s.gpr .r0
    Regions s S [⟨State.addr (s.gpr .r2), p.xmssSigLen⟩] ⟨State.addr S, 0⟩ ∧
      (∃ pkSeed a16, Env p s.mem S pkSeed a16) ∧ (s.gpr .r1).toNat < 2 ^ p.hp
  post s s' :=
    let S := s.gpr .r0
    ∀ pkSeed a16, Env p s.mem S pkSeed a16 →
      Env p s'.mem S pkSeed a16 ∧
      bytesAt s'.mem (at' S Layout.oMsg) p.n =
        xmssPkFromSig p (s.gpr .r1).toNat (bytesAt s.mem (State.addr (s.gpr .r2)) p.xmssSigLen)
          (bytesAt s.mem (at' S Layout.oMsg) p.n) pkSeed (treeAdrs a16) ∧
      Frame (changes p S) s.mem s'.mem
  pub s₁ s₂ := s₁.gpr .r0 = s₂.gpr .r0 ∧ s₁.gpr .r1 = s₂.gpr .r1 ∧ s₁.gpr .r2 = s₂.gpr .r2 ∧
    s₁.sp = s₂.sp ∧
    bytesAt s₁.mem (State.addr (s₁.gpr .r2)) p.xmssSigLen = bytesAt s₂.mem (State.addr (s₂.gpr .r2)) p.xmssSigLen ∧
    bytesAt s₁.mem (at' (s₁.gpr .r0) Layout.oMsg) p.n = bytesAt s₂.mem (at' (s₂.gpr .r0) Layout.oMsg) p.n

def forsPkContract : Contract isa where
  pre s :=
    let S := s.gpr .r0
    Regions s S [⟨State.addr (s.gpr .r1), p.forsSigLen⟩] ⟨State.addr S, 0⟩ ∧
      (∃ pkSeed a16, Env p s.mem S pkSeed a16)
  post s s' :=
    let S := s.gpr .r0
    ∀ pkSeed a16, Env p s.mem S pkSeed a16 →
      Env p s'.mem S pkSeed a16 ∧
      bytesAt s'.mem (at' S Layout.oMsg) p.n =
        forsPkFromSig p (bytesAt s.mem (State.addr (s.gpr .r1)) p.forsSigLen) (mdAt p s.mem S) pkSeed
          (forsAdrs a16 (s.gpr .r2).toNat) ∧
      Frame (changes p S) s.mem s'.mem
  pub s₁ s₂ := s₁.gpr .r0 = s₂.gpr .r0 ∧ s₁.gpr .r1 = s₂.gpr .r1 ∧ s₁.gpr .r2 = s₂.gpr .r2 ∧
    s₁.sp = s₂.sp ∧
    bytesAt s₁.mem (State.addr (s₁.gpr .r1)) p.forsSigLen = bytesAt s₂.mem (State.addr (s₂.gpr .r1)) p.forsSigLen ∧
    bytesAt s₁.mem (at' (s₁.gpr .r0) Layout.oDigest) (p.mdLen + 2) =
      bytesAt s₂.mem (at' (s₂.gpr .r0) Layout.oDigest) (p.mdLen + 2)

end VG.Proof.SlhDsa.Arm
