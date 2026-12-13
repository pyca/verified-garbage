module

public import VerifiedGarbage.Impl.RsaOaep.X86
public import VerifiedGarbage.Proof.RsaPss.X86.Hash
public import VerifiedGarbage.Proof.Pbkdf2.Stream.X86.Hash
public import VerifiedGarbage.Proof.Mgf1.Basic
public import VerifiedGarbage.Proof.RsaPss.X86.CtMgf
import VerifiedGarbage.Proof.Mgf1.Bytes

/-!
# RSAES-OAEP on x86: what the proofs need of the hash functions

`OHash`: a hash function as RSAES-OAEP on x86 uses it, its streaming
functions verified (`Pbkdf2.Stream.X86.HashOK`), the hash function as RSA's
padding takes it, and the taint checks of the blocks that read
its digest's length from a register (`OCerts`), the same for every hash
function; from the RSASSA-PSS one (`OHash.ofPss`).
-/

@[expose] public section

namespace VG.Proof.RsaOaep.X86

open VG VG.X86 VG.Impl.RsaOaep.X86
open VG.Impl.RsaPss.X86 (seqs)
open VG.Impl.Pbkdf2.Stream.X86 (Hash)
open VG.Proof.RsaPss.X86 (TaintOk PssHash)

/-- A streaming hash function with digests of `D` bytes, and nothing else:
what the blocks `OCerts` checks read of one. -/
def dShape (D : Nat) : Hash := ⟨0, 0, D, 0, 0, "", .block [], "", .block [], "", .block []⟩

/-- The blocks that use the digest length: none writes `esp` (`OCerts.sp`). -/
def spBlocks : Prog isa :=
  seqs [.block (dbArgs 3), .block (dbArgs 4), .block (seedArgs 3),
    .block (seedArgs 4), .block encChk, .block seedSet, .block lhSet, .block decChk,
    .block cmpSet, .block scanSet, .block tSet, .block mlSet]

/-- The taint checks of the blocks that use the digest length, which they
read from a register (`dLoad`): the same for every hash function, whose
parameter it keeps for the proofs that take a hash function's. -/
structure OCerts (_H : Hash) : Prop where
  dbArgs3 : TaintOk [.esp, .ebp] (.block (dbArgs 3))
  dbArgs4 : TaintOk [.esp, .ebp] (.block (dbArgs 4))
  seedArgs3 : TaintOk [.esp, .ebp] (.block (seedArgs 3))
  seedArgs4 : TaintOk [.esp, .ebp] (.block (seedArgs 4))
  encChk : TaintOk [.esp, .ecx] (.block encChk)
  seedSet : TaintOk [.esp, .ebp] (.block seedSet)
  lhSet : TaintOk [.esp, .ebp] (.block lhSet)
  decChk : TaintOk [.esp, .edx] (.block decChk)
  cmpSet : TaintOk [.esp, .ebp] (.block cmpSet)
  scanSet : TaintOk [.esp, .ebp] (.block scanSet)
  tSet : TaintOk [.esp, .ebp] (.block tSet)
  mlHead : TaintOk [.esp] (.block (mlSet.take 7))
  sp : NoSp spBlocks

theorem OCerts.of_shape {H : Hash} (h : OCerts (dShape H.D)) : OCerts H :=
  ⟨h.dbArgs3, h.dbArgs4, h.seedArgs3, h.seedArgs4, h.encChk, h.seedSet, h.lhSet, h.decChk,
    h.cmpSet, h.scanSet, h.tSet, h.mlHead, h.sp⟩

theorem noSp_seq_inv' {a b : Prog isa} (h : NoSp (.seq a b)) : NoSp a ∧ NoSp b :=
  ⟨fun i hi => h i (List.mem_append_left _ hi), fun i hi => h i (List.mem_append_right _ hi)⟩

/-- The blocks `OCerts.sp` checks, one by one. -/
theorem OCerts.parts {H : Hash} (c : OCerts H) :
    NoSp (.block (VG.Impl.RsaOaep.X86.dbArgs 3) : Prog isa) ∧ NoSp (.block (VG.Impl.RsaOaep.X86.dbArgs 4) : Prog isa) ∧
    NoSp (.block (VG.Impl.RsaOaep.X86.seedArgs 3) : Prog isa) ∧ NoSp (.block (VG.Impl.RsaOaep.X86.seedArgs 4) : Prog isa) ∧
    NoSp (.block VG.Impl.RsaOaep.X86.encChk : Prog isa) ∧ NoSp (.block VG.Impl.RsaOaep.X86.seedSet : Prog isa) ∧
    NoSp (.block VG.Impl.RsaOaep.X86.lhSet : Prog isa) ∧ NoSp (.block VG.Impl.RsaOaep.X86.decChk : Prog isa) ∧
    NoSp (.block VG.Impl.RsaOaep.X86.cmpSet : Prog isa) ∧ NoSp (.block VG.Impl.RsaOaep.X86.scanSet : Prog isa) ∧
    NoSp (.block VG.Impl.RsaOaep.X86.tSet : Prog isa) ∧ NoSp (.block VG.Impl.RsaOaep.X86.mlSet : Prog isa) := by
  have s := c.sp
  simp only [spBlocks, seqs] at s
  obtain ⟨a1, s⟩ := noSp_seq_inv' s
  obtain ⟨a2, s⟩ := noSp_seq_inv' s
  obtain ⟨a3, s⟩ := noSp_seq_inv' s
  obtain ⟨a4, s⟩ := noSp_seq_inv' s
  obtain ⟨a5, s⟩ := noSp_seq_inv' s
  obtain ⟨a6, s⟩ := noSp_seq_inv' s
  obtain ⟨a7, s⟩ := noSp_seq_inv' s
  obtain ⟨a8, s⟩ := noSp_seq_inv' s
  obtain ⟨a9, s⟩ := noSp_seq_inv' s
  obtain ⟨a10, s⟩ := noSp_seq_inv' s
  obtain ⟨a11, a12⟩ := noSp_seq_inv' s
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩

/-- A hash function, as RSAES-OAEP on x86 uses it. -/
structure OHash where
  H : Hash
  ok : Proof.Pbkdf2.Stream.X86.HashOK H
  G : Spec.Mgf1.Hash
  hash : ∀ x, G.hash x = ok.SH.H.hash x
  glen : G.len = H.D
  valid : Proof.Mgf1.Valid G
  certs : OCerts H
  /-- Its digest length is one the functions taking a table branch on. -/
  lens : H.D ∈ Impl.RsaOaep.X86.lens

namespace OHash

variable (g : OHash)

theorem D_pos : 0 < g.H.D := g.ok.hD0
theorem D_le : g.H.D ≤ 64 := by have := g.ok.hDF; have := g.ok.hF; omega_arith
theorem DF : g.H.D ≤ g.H.F := g.ok.hDF
theorem F_le : g.H.F ≤ 64 := g.ok.hF
theorem S_le : g.H.S ≤ 256 := g.ok.hSB
theorem Wb_le : g.ok.Wb ≤ 512 := by have := g.ok.hWb; have := g.ok.hW; omega_arith

/-- A byte of the mask, in the digest of `src ‖ C` for the counter `c`. -/
theorem mask_byte {seed : List Byte} {dl c i : Nat} (hi : i < dl) (h₁ : c * g.H.D ≤ i) (h₂ : i < c * g.H.D + g.H.D) :
    (Spec.Mgf1.mgf1 g.G seed dl).getD i 0 = (g.ok.SH.H.hash (seed ++ Spec.Rsa.i2osp c 4)).getD (i - c * g.H.D) 0 := by
  have hD0 := g.D_pos
  rw [Proof.Mgf1.mgf1_getD g.valid _ hi, g.glen, ← g.hash]
  have e1 : i / g.H.D = c := Nat.div_eq_of_lt_le h₁ (by rw [Nat.succ_mul]; omega_using [h₂])
  have e2 : i % g.H.D = i - c * g.H.D := by
    have := Nat.mod_add_div i g.H.D
    rw [e1, Nat.mul_comm] at this
    omega_using [this]
  rw [e1, e2]

end OHash

theorem offsO : Impl.RsaPss.X86.oCW = 0 ∧ Impl.RsaPss.X86.oSt = 512 ∧ oCtr = 768 ∧ Impl.RsaPss.X86.oDig = 832 ∧
    oLh = 896 ∧ Impl.RsaPss.X86.oEm = 1024 ∧ oBuf = 2048 ∧ Impl.RsaPss.X86.oRsa = 8192 ∧
    Impl.RsaPss.X86.frameBytes = 144 ∧ sSrc = 80 ∧ sSrcLen = 84 ∧ sDst = 88 ∧ sDstLen = 92 ∧ sRes = 96 ∧
    sOk = 100 ∧ Impl.RsaPss.X86.sCtr = 104 ∧ Impl.RsaPss.X86.sDone = 108 ∧ Impl.RsaPss.X86.sAcc = 112 ∧
    Impl.RsaPss.X86.sPos = 116 ∧ Impl.RsaPss.X86.sA = 120 ∧ Impl.RsaPss.X86.sD = 124 ∧
    Impl.RsaPss.X86.sPc = 128 ∧ Impl.RsaPss.X86.sVal = 140 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩

/-- `hLen + 1`, `2 hLen + 1` and `2 hLen + 2`, as the blocks compute them from
`hLen` in a register. -/
theorem oneD (D : Nat) : BitVec.ofNat 32 D + 1 = BitVec.ofNat 32 (D + 1) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; simp

theorem twoD1 (D : Nat) : BitVec.ofNat 32 D + BitVec.ofNat 32 D + 1 = BitVec.ofNat 32 (2 * D + 1) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega

theorem twoD2 (D : Nat) : BitVec.ofNat 32 D + BitVec.ofNat 32 D + 2 = BitVec.ofNat 32 (2 * D + 2) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega

/-- `x - D - 1`, as two subtractions. -/
theorem subD1 (x : BitVec 32) (D : Nat) : x - BitVec.ofNat 32 D - 1 = x - BitVec.ofNat 32 (D + 1) := by
  rw [BitVec.sub_sub, oneD]

/-- An address `D` and `2 D` past `a`. -/
theorem add1D {w : Nat} (p : BitVec w) (a D : Nat) :
    p + BitVec.ofNat w a + BitVec.ofNat w D = p + BitVec.ofNat w (a + D) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem add2D {w : Nat} (p : BitVec w) (a D : Nat) :
    p + BitVec.ofNat w a + BitVec.ofNat w D + BitVec.ofNat w D = p + BitVec.ofNat w (a + 2 * D) := by
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat,
    show a + (D + D) = a + 2 * D by omega]

/-- `sub d, r`, and the borrow. -/
theorem wp_sub_cf {is : List Instr} {s : State} {Q : State → Prop} {d r : Reg}
    (k : ∀ s', VG.X86.Wp.Upd s s' d (s.gpr d - s.gpr r) →
      s'.cf = some (decide ((s.gpr d).toNat < (s.gpr r).toNat)) → WP isa (.block is) s' Q) :
    WP isa (.block (.alu .sub d (.reg r) :: is)) s Q :=
  VG.X86.Wp.cons rfl (k _ (VG.X86.Wp.Upd.flags _ _ _ _ _ _) rfl)

/-- `omega`, with the offsets of our part of `scratch` and of the frame as
numbers. -/
macro "oomega" : tactic => `(tactic| (have := offsO; omega_arith))

end VG.Proof.RsaOaep.X86
