module

public import VerifiedGarbage.Proof.SlhDsa.Internal
public import VerifiedGarbage.Proof.SlhDsa.X86.ThashCall
public import VerifiedGarbage.Impl.SlhDsa.X86.Layout

/-!
# SLH-DSA (SHAKE) on x86 (32-bit): the contracts of the internal functions

Untrusted: only verified code calls these functions (`Impl/SlhDsa/X86/`),
so their contracts are the callers' proofs' business. Each function is
cdecl, takes the working space `scratch` in `ebx` (`S`), 64 KiB laid out as
`Impl/SlhDsa/X86/Layout.lean` says, and the caller has set up in it what
`Env` says: the table `thash4` needs, `SK.seed` (but for verification), and
in every lane `PK.seed` and the layer and tree addresses `a16` of the tree.
Each may change the parts of `scratch` that `changes` lists, and its output
buffer, and keeps the rest, `Env` with it, as it was. Its arguments are the
`4·nargs` bytes above the return address, which it only reads. Its calls
take at most `stack` bytes below the stack pointer. As on x86-64
(`Proof/SlhDsa/X86_64/Contracts.lean`), with the arguments on the stack.

The values are the specification's (`Spec/SlhDsa.lean`), through the
definitions of `Proof/SlhDsa/Internal.lean`.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86

open VG VG.X86
open VG.Spec.SlhDsa
open VG.Spec.Sha3 (bytesAt)
open VG.Impl.SlhDsa.X86 (Layout)

variable (p : Params)

/-- `S + o`. -/
abbrev at' (S : Addr) (o : Nat) : Addr := S + BitVec.ofNat 64 o

/-- `scratch`, as an address. -/
abbrev scrA (s : State) : Addr := (s.gpr .ebx).setWidth 64

/-- What the caller has set up in `scratch` at `S`, in the memory `m`: the
table `thash4` of `p`'s family needs for the key `PK.seed` (`pkSeed`), and
in each of the eight lanes `PK.seed` then the tree's 16 bytes `a16`. -/
structure Env (m : Mem) (S : Addr) (pkSeed a16 : List Byte) : Prop where
  rc : (famOf p).Tab pkSeed m S
  seedA : ∀ k < 4, bytesAt m (at' S (Layout.laneA k)) p.n = pkSeed
  seedB : ∀ k < 4, bytesAt m (at' S (Layout.laneB k)) p.n = pkSeed
  adrsA : ∀ k < 4, bytesAt m (at' S (Layout.laneA k + p.n)) 16 = a16
  adrsB : ∀ k < 4, bytesAt m (at' S (Layout.laneB k + p.n)) 16 = a16

/-- `SK.seed` at its place. -/
def SkAt (m : Mem) (S : Addr) (skSeed : List Byte) : Prop := bytesAt m (at' S Layout.oSkSeed) p.n = skSeed

/-- The parts of `scratch` the internal functions may change: `thash4`'s
work but its table, the frames, the lanes but their `PK.seed` and `a16`,
the digits, the nodes, the subtree roots, the message, the FORS indices,
the permutation's working space. Not frame 3, which holds the variables of
the functions the Rust code calls (`idx_tree`, `idx_leaf`), across their
calls. -/
def changes (S : Addr) : List Region :=
  [⟨S, 1600⟩, ⟨at' S 2368, 32⟩, ⟨at' S Layout.oVars, 384⟩, ⟨at' S (Layout.oFrame 4), 256⟩] ++
  (List.range 4).flatMap (fun k =>
    [⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩,
      ⟨at' S (Layout.laneB k + p.n + 16), Layout.strideB - p.n - 16⟩]) ++
  [⟨at' S Layout.oDigits, 128⟩, ⟨at' S Layout.oN, 32 * Layout.nodeSlots⟩, ⟨at' S Layout.oRoots, 1024⟩,
    ⟨at' S Layout.oMsg, 64⟩, ⟨at' S Layout.oFidx, 320⟩, ⟨at' S Layout.oKeccak, 512⟩]

/-- `scratch`'s region. -/
abbrev scrR (s : State) : Region := ⟨scrA s, scratchLen⟩

/-- The regions of a function of `nargs` arguments with `scratch` in `ebx`,
the writable buffer `out` (outside the part of `scratch` below `oSigTmp`,
which it may be after) and the read-only `rd`, from a state whose stack
pointer has `stack` bytes below it for its calls. -/
structure Regions (nargs stack : Nat) (s : State) (rd : List Region) (out : Region) : Prop where
  rd_eq : s.rd = argsR s nargs :: rd
  wr_eq : s.wr = [scrR s, out]
  sp : stack ≤ (s.gpr .esp).toNat
  sp' : (s.gpr .esp).toNat + 4 + 4 * nargs ≤ 2 ^ 32
  scr_fit : (s.gpr .ebx).toNat + scratchLen ≤ 2 ^ 32
  out_fit : out.base.toNat + out.len ≤ 2 ^ 32
  out_scr : out.Disjoint ⟨scrA s, Layout.oSigTmp⟩
  rd_fit : ∀ r ∈ rd, r.base.toNat + r.len ≤ 2 ^ 32
  rd_scr : ∀ r ∈ rd, r.Disjoint (scrR s)
  args_scr : (argsR s nargs).Disjoint (scrR s)
  args_out : (argsR s nargs).Disjoint out
  ret_scr : (retR s).Disjoint (scrR s)
  ret_out : (retR s).Disjoint out
  ret_rd : ∀ r ∈ rd, (retR s).Disjoint r
  stk_scr : (below (s.gpr .esp) stack).Disjoint (scrR s)
  stk_out : (below (s.gpr .esp) stack).Disjoint out
  stk_rd : ∀ r ∈ rd, (below (s.gpr .esp) stack).Disjoint r
  stk_args : (below (s.gpr .esp) stack).Disjoint (argsR s nargs)

/-! ## `wotsLeaves4(kp, sig, idx)` -/

/-- The digit `i` at `oDigits`. -/
def digitAt (m : Mem) (S : Addr) (i : Nat) : Nat := (m (at' S (Layout.oDigits + i))).toNat

/-- What `wotsLeaves4` may change in `scratch`, for the key pairs from `kp`:
`thash4`'s work but its table, frame 0, the lanes but their `PK.seed` and
`a16`, the four nodes, and the permutation's working space. -/
def wotsChanges (S : Addr) (kp : Nat) : List Region :=
  [⟨S, 1600⟩, ⟨at' S 2368, 32⟩, ⟨at' S Layout.oVars, 128⟩] ++
  (List.range 4).flatMap (fun k =>
    [⟨at' S (Layout.laneA k + p.n + 16), Layout.strideA - p.n - 16⟩,
      ⟨at' S (Layout.laneB k + p.n + 16), Layout.strideB - p.n - 16⟩]) ++
  [⟨at' S (Layout.oN + kp * p.n), 4 * p.n⟩, ⟨at' S Layout.oKeccak, 512⟩]

/-- `wotsLeaves4(kp, sig, idx)`: `idx` is at most `2^30`, the key pair that
signs nothing. -/
def wots4Contract (stack : Nat) : Contract isa where
  pre s :=
    let S := scrA s
    Regions 3 stack s [] ⟨(arg s 1).setWidth 64, p.len * p.n⟩ ∧
      (∃ pkSeed a16, Env p s.mem S pkSeed a16) ∧
      (arg s 0).toNat % 4 = 0 ∧ ((arg s 0).toNat + 4) * p.n ≤ 32 * Layout.nodeSlots ∧
      (arg s 2).toNat ≤ 2 ^ 30 ∧ ∀ i < p.len, digitAt s.mem S i < 16
  post s s' :=
    let S := scrA s
    let kp := (arg s 0).toNat
    let sig := (arg s 1).setWidth 64
    let idx := (arg s 2).toNat
    ∀ pkSeed a16 skSeed, Env p s.mem S pkSeed a16 → SkAt p s.mem S skSeed →
      Env p s'.mem S pkSeed a16 ∧
      (∀ k < 4, bytesAt s'.mem (at' S (Layout.oN + (kp + k) * p.n)) p.n =
        wotsPkGen p skSeed pkSeed (wotsAdrs a16 (kp + k))) ∧
      (kp ≤ idx ∧ idx < kp + 4 → ∀ i < p.len,
        bytesAt s'.mem (sig + BitVec.ofNat 64 (i * p.n)) p.n =
          wotsChainAt p skSeed pkSeed a16 idx i (digitAt s.mem S i)) ∧
      (¬ (kp ≤ idx ∧ idx < kp + 4) → bytesAt s'.mem sig (p.len * p.n) = bytesAt s.mem sig (p.len * p.n)) ∧
      Frame (wotsChanges p S kp ++ [⟨sig, p.len * p.n⟩, below (s.gpr .esp) stack]) s.mem s'.mem
  pub s₁ s₂ := s₁.gpr .ebx = s₂.gpr .ebx ∧ s₁.gpr .esp = s₂.gpr .esp ∧ arg s₁ 0 = arg s₂ 0 ∧ arg s₁ 1 = arg s₂ 1

/-! ## `levels(nodes, count, z₀, auth)`

With frame 4's variables 0 `⌊idx / 2^z₀⌋`, 5 `⌊capBase / 2^z₀⌋`, 6
`⌊adrsBase / 2^(z₀+1)⌋`, 7 `type` and 8 `kp`; `count = 2^h` for the number
`h` of heights. The masks test a difference's sign bit (`shr 31`), so the
indices the scan compares stay below `2^31`. -/

/-- Variable `i` of frame `f`, as the caller stored it. -/
def varAt (m : Mem) (S : Addr) (f i : Nat) : Nat := (m.readW (at' S (Layout.oVar f i)) 32).toNat

/-- The `c` nodes at `a`. -/
def nodesAt (m : Mem) (a : Addr) (c : Nat) : List (List Byte) :=
  (List.range c).map fun i => bytesAt m (a + BitVec.ofNat 64 (i * p.n)) p.n

/-- The number of heights `levels` computes, `h` for `count = 2^h`. -/
def heightsOf (s : State) : Nat := (arg s 1).toNat.log2

/-- What `levels` may change in `scratch`, for `count` nodes at `nodes`:
`thash4`'s work but its table, frame 4, the fields and messages of the lanes
`A`, the nodes, with the 8 after them, and the permutation's working
space. -/
def levelsChanges (S nodes : Addr) (count : Nat) : List Region :=
  (List.range 4).map (fun k => (⟨at' S (Layout.laneA k + p.n + 16), 16 + 2 * p.n⟩ : Region)) ++
  [⟨S, 1600⟩, ⟨at' S 2368, 32⟩, ⟨at' S (Layout.oFrame 4), 128⟩, ⟨nodes, (count + 8) * p.n⟩,
    ⟨at' S Layout.oKeccak, 512⟩]

def levelsContract (stack : Nat) : Contract isa where
  pre s :=
    let S := scrA s
    let nodes := (arg s 0).setWidth 64
    let h := heightsOf s
    Regions 4 stack s [] ⟨(arg s 3).setWidth 64, h * p.n⟩ ∧
      (∃ pkSeed a16, Env p s.mem S pkSeed a16) ∧
      (nodes = at' S Layout.oN ∨ nodes = at' S Layout.oRoots) ∧
      1 ≤ h ∧ (arg s 2).toNat + h ≤ 14 ∧ (arg s 1).toNat = 2 ^ h ∧
      varAt s.mem S 4 0 < 2 ^ 31 ∧ varAt s.mem S 4 5 + (arg s 1).toNat ≤ 2 ^ 31 ∧
      (nodes = at' S Layout.oN → ((arg s 1).toNat + 8) * p.n ≤ 32 * Layout.nodeSlots) ∧
      (nodes = at' S Layout.oRoots → ((arg s 1).toNat + 8) * p.n ≤ 1024)
  post s s' :=
    let S := scrA s
    let nodes := (arg s 0).setWidth 64
    let z₀ := (arg s 2).toNat
    let h := heightsOf s
    let auth := (arg s 3).setWidth 64
    let L := nodesAt p s.mem nodes (arg s 1).toNat
    let up := upNodes p
    ∀ pkSeed a16, Env p s.mem S pkSeed a16 →
      let ty := varAt s.mem S 4 7
      let kp := varAt s.mem S 4 8
      ∀ base cap idx, varAt s.mem S 4 6 = base / 2 ^ (z₀ + 1) → varAt s.mem S 4 5 = cap / 2 ^ z₀ →
        varAt s.mem S 4 0 = idx / 2 ^ z₀ →
      Env p s'.mem S pkSeed a16 ∧
      bytesAt s'.mem nodes p.n = (up pkSeed a16 ty kp base z₀ L h).getD 0 [] ∧
      (∀ r < h, bytesAt s'.mem (auth + BitVec.ofNat 64 (r * p.n)) p.n =
        xorB (bytesAt s.mem (auth + BitVec.ofNat 64 (r * p.n)) p.n)
          (pick p.n (up pkSeed a16 ty kp base z₀ L r) (cap / 2 ^ (z₀ + r)) idx (z₀ + r))) ∧
      Frame (levelsChanges p S nodes (arg s 1).toNat ++ [⟨auth, h * p.n⟩, below (s.gpr .esp) stack])
        s.mem s'.mem
  pub s₁ s₂ := s₁.gpr .ebx = s₂.gpr .ebx ∧ s₁.gpr .esp = s₂.gpr .esp ∧ arg s₁ 0 = arg s₂ 0 ∧
    arg s₁ 1 = arg s₂ 1 ∧ arg s₁ 2 = arg s₂ 2 ∧ arg s₁ 3 = arg s₂ 3

/-! ## `xmssTree(sig, idx)` -/

def xmssContract (stack : Nat) : Contract isa where
  pre s :=
    let S := scrA s
    Regions 2 stack s [] ⟨(arg s 0).setWidth 64, p.xmssSigLen⟩ ∧ (∃ pkSeed a16, Env p s.mem S pkSeed a16) ∧
      (arg s 1).toNat ≤ 2 ^ 30
  post s s' :=
    let S := scrA s
    let sig := (arg s 0).setWidth 64
    let idx := (arg s 1).toNat
    let M := bytesAt s.mem (at' S Layout.oMsg) p.n
    ∀ pkSeed a16 skSeed, Env p s.mem S pkSeed a16 → SkAt p s.mem S skSeed →
      Env p s'.mem S pkSeed a16 ∧
      bytesAt s'.mem (at' S Layout.oMsg) p.n = xmssNode p skSeed 0 p.hp pkSeed (treeAdrs a16) ∧
      (idx < 2 ^ p.hp → bytesAt s'.mem sig p.xmssSigLen = xmssSign p M skSeed idx pkSeed (treeAdrs a16)) ∧
      Frame (changes p S ++ [⟨sig, p.xmssSigLen⟩, below (s.gpr .esp) stack]) s.mem s'.mem
  pub s₁ s₂ := s₁.gpr .ebx = s₂.gpr .ebx ∧ s₁.gpr .esp = s₂.gpr .esp ∧ arg s₁ 0 = arg s₂ 0

/-! ## `forsSign(sig, kp)` -/

/-- The message digest `md` at `oDigest`. -/
def mdAt (m : Mem) (S : Addr) : List Byte := bytesAt m (at' S Layout.oDigest) p.mdLen

def forsContract (stack : Nat) : Contract isa where
  pre s :=
    let S := scrA s
    Regions 2 stack s [] ⟨(arg s 0).setWidth 64, p.forsSigLen⟩ ∧ (∃ pkSeed a16, Env p s.mem S pkSeed a16)
  post s s' :=
    let S := scrA s
    let sig := (arg s 0).setWidth 64
    let kp := (arg s 1).toNat
    ∀ pkSeed a16 skSeed, Env p s.mem S pkSeed a16 → SkAt p s.mem S skSeed →
      let sigF := forsSign p (mdAt p s.mem S) skSeed pkSeed (forsAdrs a16 kp)
      Env p s'.mem S pkSeed a16 ∧
      bytesAt s'.mem sig p.forsSigLen = sigF ∧
      bytesAt s'.mem (at' S Layout.oMsg) p.n = forsPkFromSig p sigF (mdAt p s.mem S) pkSeed (forsAdrs a16 kp) ∧
      Frame (changes p S ++ [⟨sig, p.forsSigLen⟩, below (s.gpr .esp) stack]) s.mem s'.mem
  pub s₁ s₂ := s₁.gpr .ebx = s₂.gpr .ebx ∧ s₁.gpr .esp = s₂.gpr .esp ∧ arg s₁ 0 = arg s₂ 0

/-! ## Verification: `xmssPk(sig, idx)` and `forsPk(sig, kp)`, with the
signature read-only -/

def xmssPkContract (stack : Nat) : Contract isa where
  pre s :=
    let S := scrA s
    Regions 2 stack s [⟨(arg s 0).setWidth 64, p.xmssSigLen⟩] ⟨S, 0⟩ ∧ (∃ pkSeed a16, Env p s.mem S pkSeed a16) ∧
      (arg s 1).toNat < 2 ^ p.hp
  post s s' :=
    let S := scrA s
    ∀ pkSeed a16, Env p s.mem S pkSeed a16 →
      Env p s'.mem S pkSeed a16 ∧
      bytesAt s'.mem (at' S Layout.oMsg) p.n =
        xmssPkFromSig p (arg s 1).toNat (bytesAt s.mem ((arg s 0).setWidth 64) p.xmssSigLen)
          (bytesAt s.mem (at' S Layout.oMsg) p.n) pkSeed (treeAdrs a16) ∧
      Frame (changes p S ++ [below (s.gpr .esp) stack]) s.mem s'.mem
  pub s₁ s₂ := s₁.gpr .ebx = s₂.gpr .ebx ∧ s₁.gpr .esp = s₂.gpr .esp ∧ arg s₁ 0 = arg s₂ 0 ∧
    arg s₁ 1 = arg s₂ 1 ∧
    bytesAt s₁.mem ((arg s₁ 0).setWidth 64) p.xmssSigLen = bytesAt s₂.mem ((arg s₂ 0).setWidth 64) p.xmssSigLen ∧
    bytesAt s₁.mem (at' (scrA s₁) Layout.oMsg) p.n = bytesAt s₂.mem (at' (scrA s₂) Layout.oMsg) p.n

def forsPkContract (stack : Nat) : Contract isa where
  pre s :=
    let S := scrA s
    Regions 2 stack s [⟨(arg s 0).setWidth 64, p.forsSigLen⟩] ⟨S, 0⟩ ∧ (∃ pkSeed a16, Env p s.mem S pkSeed a16)
  post s s' :=
    let S := scrA s
    ∀ pkSeed a16, Env p s.mem S pkSeed a16 →
      Env p s'.mem S pkSeed a16 ∧
      bytesAt s'.mem (at' S Layout.oMsg) p.n =
        forsPkFromSig p (bytesAt s.mem ((arg s 0).setWidth 64) p.forsSigLen) (mdAt p s.mem S) pkSeed
          (forsAdrs a16 (arg s 1).toNat) ∧
      Frame (changes p S ++ [below (s.gpr .esp) stack]) s.mem s'.mem
  pub s₁ s₂ := s₁.gpr .ebx = s₂.gpr .ebx ∧ s₁.gpr .esp = s₂.gpr .esp ∧ arg s₁ 0 = arg s₂ 0 ∧
    arg s₁ 1 = arg s₂ 1 ∧
    bytesAt s₁.mem ((arg s₁ 0).setWidth 64) p.forsSigLen = bytesAt s₂.mem ((arg s₂ 0).setWidth 64) p.forsSigLen ∧
    bytesAt s₁.mem (at' (scrA s₁) Layout.oDigest) (p.mdLen + 2) =
      bytesAt s₂.mem (at' (scrA s₂) Layout.oDigest) (p.mdLen + 2)

end VG.Proof.SlhDsa.X86
