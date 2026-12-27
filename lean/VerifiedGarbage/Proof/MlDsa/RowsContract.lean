module

public import VerifiedGarbage.Impl.MlDsa.KeyForm
public import VerifiedGarbage.Proof.MlDsa.Contract
public import VerifiedGarbage.Proof.MlDsa.Sign.Setup
public import VerifiedGarbage.Proof.MlDsa.Verify.Spec
public import VerifiedGarbage.Spec.MlDsa.MatrixKey
public import VerifiedGarbage.Proof.Framework.WidenArg
import VerifiedGarbage.Proof.MlDsa.MatrixKey
import VerifiedGarbage.Proof.MlDsa.PreparedKey.Values
import VerifiedGarbage.Proof.MlDsa.Verify.Final
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Omega

/-!
# ML-DSA: the kernels that take the rows of a matrix key

Untrusted: everything here is checked by Lean. The contracts of
`vg_mldsa*_sign_with_rows` and `vg_mldsa*_verify_with_rows`, internal functions
of several targets: `signContract` and `verifyContract`, with the rows of a
matrix key (`Spec.MlDsa.MatrixRows`) as a slice, empty where the key has none.
The rows are not among what they may leak, but follow from the key, whose
public part is (`Rows.of`, of the polynomials signing and verification use).
-/

@[expose] public section

namespace VG.Proof.MlDsa

open VG.Spec VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- `size` bytes at `rows`: none, or the rows of a matrix key. -/
def RowsHeld (p : Params) (ρ : List Byte) (ts : List Poly) (m : Mem) (rows : Addr) {w : Nat} (size : BitVec w) : Prop :=
  size = 0 ∨ size.toNat = 1024 * (p.k * (p.ℓ + 1)) ∧ MatrixRows p ρ ts m rows

def signWithRowsSig (p : Params) (key : Impl.MlDsa.KeyForm) : Sig where
  params := [("sk", .array false .u8 p.skLen), ("mu", .array false .u8 64), ("rnd", .array false .u8 32),
    ("sig", .array true .u8 p.sigLen), ("scratch", .array true .u64 (Impl.MlDsa.signWords p key)),
    ("rows", .slice false .u8 "rows_len")]
  ret := some .u32

/-- `signContract`, with the rows of `sk`, or without: for a matrix key, with them. -/
def signWithRowsContract {M : ISA} (p : Params) (A : Abi M) (stack : Nat := 0) (key : Impl.MlDsa.KeyForm := .encoded) :
    Contract M :=
  (signWithRowsSig p key).contract A
    (pre := fun sk _mu _rnd _sig _scratch rows rowsLen m =>
      let k := bytesAt m sk p.skLen
      RowsHeld p (skDecode p k).1 (secretT0Polys p k) m rows rowsLen ∧ (key = .matrix → rowsLen ≠ 0))
    (post := fun sk mu rnd sig _scratch _rows _rowsLen m m' r =>
      Outcome (fun b => signMu p b (bytesAt m sk p.skLen) (bytesAt m mu 64) (bytesAt m rnd 32)) r
        (bytesAt m' sig p.sigLen))
    (writeArgs := true) (stack := stack)
    (leak := some fun sk mu rnd _sig _scratch _rows _rowsLen m =>
      signLeak p (bytesAt m sk p.skLen) (bytesAt m mu 64) (bytesAt m rnd 32))

def verifyWithRowsSig (p : Params) (key : Impl.MlDsa.KeyForm) : Sig where
  params := [("pk", .array false .u8 p.pkLen), ("mu", .array false .u8 64), ("sig", .array false .u8 p.sigLen),
    ("scratch", .array true .u64 (Impl.MlDsa.verifyWords p key)), ("rows", .slice false .u8 "rows_len")]
  ret := some .u32

/-- 27 KiB fit in the working space of verification with a matrix key. -/
theorem verifyWords_ge (p : Params) : 128 * 27 ≤ Impl.MlDsa.verifyWords p .matrix := by
  simp only [Impl.MlDsa.verifyWords, verifyScratchWords]; omega

/-- `verifyContract`, with the rows of `pk`, or without: for a matrix key, with them. -/
def verifyWithRowsContract {M : ISA} (p : Params) (A : Abi M) (stack : Nat := 0) (key : Impl.MlDsa.KeyForm := .encoded) :
    Contract M :=
  (verifyWithRowsSig p key).contract A
    (pre := fun pk _mu _sig _scratch rows rowsLen m =>
      let k := bytesAt m pk p.pkLen
      RowsHeld p (pkDecode p k).1 (preparedPublicPolys p k) m rows rowsLen ∧ (key = .matrix → rowsLen ≠ 0))
    (post := fun pk mu sig _scratch _rows _rowsLen m _m' r =>
      let v := fun b => verifyMu p b (bytesAt m pk p.pkLen) (bytesAt m mu 64) (bytesAt m sig p.sigLen)
      (r = 1 ∧ ∃ b, v b = some true) ∨ (r = 0 ∧ v minBounds ≠ some true))
    (writeArgs := true) (stack := stack)
    (leak := some fun pk mu sig _scratch _rows _rowsLen m =>
      leakBytes (bytesAt m pk p.pkLen ++ bytesAt m mu 64 ++ bytesAt m sig p.sigLen))

/-! ## Signing with a matrix key and less working space -/

/-- The parameters before `scratch`. -/
abbrev matrixSignParams (p : Params) : List (String × Param) :=
  [("sk", .array false .u64 (matrixSecretKeyWords p)), ("mu", .array false .u8 64),
    ("rnd", .array false .u8 32), ("sig", .array true .u8 p.sigLen)]

/-- `matrixSignSig` with `W` words of `scratch`. -/
def matrixSignSigW (p : Params) (W : Nat) : Sig where
  params := [("sk", .array false .u64 (matrixSecretKeyWords p)), ("mu", .array false .u8 64),
    ("rnd", .array false .u8 32), ("sig", .array true .u8 p.sigLen), ("scratch", .array true .u64 W)]
  ret := some .u32

/-- `matrixSignContract` with `W` words of `scratch`. -/
def matrixSignContractW (p : Params) (W : Nat) {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  (matrixSignSigW p W).contract A
    (pre := fun sk _mu _rnd _sig _scratch m => MatrixSecretKey p m sk)
    (post := fun sk mu rnd sig _scratch m m' r =>
      Outcome (fun b => signMu p b (bytesAt m sk p.skLen) (bytesAt m mu 64) (bytesAt m rnd 32)) r
        (bytesAt m' sig p.sigLen))
    (writeArgs := true) (stack := stack)
    (leak := some fun sk mu rnd _sig _scratch m =>
      matrixKeyLeak p.skLen m sk ++ signLeak p (bytesAt m sk p.skLen) (bytesAt m mu 64) (bytesAt m rnd 32))

/-- Signing that needs less working space than its caller gives. -/
theorem matrixSign_widen {T : Target} {A : Abi T.isa} (G : ArgRegions T A) {p : Params} {W stack : Nat} {c : Prog T.isa}
    (hW : W ≤ matrixScratchWords p) (h : Verified T c (matrixSignContractW p W A stack))
    (hsat : ∃ s, (matrixSignContract p A stack).pre s) : Verified T c (matrixSignContract p A stack) :=
  G.verified_widenArg (ps₁ := matrixSignParams p) (nm := "scratch") (w := true) (e := .u64)
    (n := W) (n' := matrixScratchWords p) (ps₂ := []) (ret := some .u32) hW
    (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, rfl⟩)
    h (fun _ _ hp => hp) (fun _ _ _ _ hl => hl)
    (fun _ _ _ hs _ hq => G.post_narrowArg (ps₁ := matrixSignParams p) (ps₂ := []) (n := W) (n' := matrixScratchWords p) hs (fun _ _ hp => hp) hq) hsat

/-! ## The rows, entry by entry -/

/-- What the rows at `rows` hold: `T r`, then row `r` of the matrix of `ρ`, which is sampled within `maxBounds`. -/
structure Rows (p : Params) (ρ : List Byte) (T : Nat → Poly) (m : Mem) (rows : Addr) : Prop where
  some : ∀ r < p.k, ∀ s < p.ℓ,
    rejNTTPoly maxBounds.rejNTT (Sign.aSeed ρ r s) = Option.some (Sign.aF maxBounds.rejNTT ρ r s)
  key : ∀ r < p.k, PolyIs m (rows + BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * r))) (T r)
  mat : ∀ r < p.k, ∀ s < p.ℓ,
    PolyIs m (rows + BitVec.ofNat 64 (1024 * ((p.ℓ + 1) * r + 1 + s))) (Sign.aF maxBounds.rejNTT ρ r s)

theorem Rows.of {p : Params} {ρ : List Byte} {ts : List Poly} {T : Nat → Poly} {m : Mem} {rows : Addr}
    (h : MatrixRows p ρ ts m rows) (hT : ∀ r < p.k, ts[r]! = T r) : Rows p ρ T m rows := by
  obtain ⟨A, hA, hR⟩ := MatrixKey.rows_of h
  have e : ∀ r < p.k, ∀ s < p.ℓ, Sign.aF maxBounds.rejNTT ρ r s = A r s := fun r hr s hs => by
    have := hA r hr s hs
    change rejNTTPoly maxBounds.rejNTT (Sign.aSeed ρ r s) = _ at this
    rw [Sign.aF, this, Option.getD_some]
  refine ⟨fun r hr s hs => ?_, fun r hr => ?_, fun r hr s hs => ?_⟩
  · rw [e r hr s hs]; exact hA r hr s hs
  · rw [← hT r hr]; exact (hR r hr).1
  · rw [e r hr s hs]; exact (hR r hr).2 s hs

/-- The rows of a private key's matrix key. -/
theorem Rows.secret {p : Params} {sk : List Byte} {m : Mem} {rows : Addr}
    (h : MatrixRows p (skDecode p sk).1 (secretT0Polys p sk) m rows) : Rows p (sk.take 32) (Sign.t0F p sk) m rows :=
  .of h fun _ hr => MatrixKey.secret_poly p sk hr

/-- The rows of a public key's matrix key. -/
theorem Rows.public {p : Params} {pk : List Byte} {m : Mem} {rows : Addr}
    (h : MatrixRows p (pkDecode p pk).1 (preparedPublicPolys p pk) m rows) :
    Rows p (pk.take 32) (Verify.t1Hat pk) m rows := by
  rw [MatrixKey.rho_public] at h
  exact .of h fun _ hr => MatrixKey.public_poly p pk hr

/-- A piece of a row: the polynomials `i, …, i + n - 1` of row `r` are within the rows. -/
theorem row_le {p : Params} {r i n : Nat} (hr : r < p.k) (hi : i + n ≤ p.ℓ + 1) :
    1024 * ((p.ℓ + 1) * r + i) + 1024 * n ≤ 1024 * (p.k * (p.ℓ + 1)) := by
  have h : (p.ℓ + 1) * (r + 1) ≤ (p.ℓ + 1) * p.k := Nat.mul_le_mul_left _ hr
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (p.ℓ + 1) p.k] at h
  omega_using [h, hi]

/-- The polynomial that row `r` begins with is within the rows. -/
theorem row0_le {p : Params} {r : Nat} (hr : r < p.k) :
    1024 * ((p.ℓ + 1) * r) + 1024 ≤ 1024 * (p.k * (p.ℓ + 1)) :=
  row_le (p := p) hr (i := 0) (n := 1) (by omega_using [])

/-! ## Keys without rows -/

/-- A matrix key without rows can't sign: its matrix can't be sampled within `minBounds`. -/
theorem Sign.signMu_none_flag {p : Params} {μ rnd : List Byte} {m : Mem} {key : Addr}
    (h : MatrixSecretKey p m key) (h0 : matrixKeyFlag p.skLen m key = 0) :
    signMu p minBounds (bytesAt m key p.skLen) μ rnd = none := by
  rcases h with h | ⟨h, -⟩
  · exact signMu_none_A h.2
  · rw [h] at h0; exact absurd h0 (by decide)

/-- A matrix key without rows verifies no signature: its matrix can't be sampled within `minBounds`. -/
theorem Verify.verifyMu_ne_flag {p : Params} {μ σ : List Byte} {m : Mem} {key : Addr}
    (h : MatrixPublicKey p m key) (h0 : matrixKeyFlag p.pkLen m key = 0) :
    verifyMu p minBounds (bytesAt m key p.pkLen) μ σ ≠ some true := by
  rcases h with h | ⟨h, -⟩
  · cases hh : vHint p σ with
    | none => rw [verifyMu_hint_none _ _ _ hh]; nofun
    | some _ =>
      obtain ⟨_, e⟩ := verifyMu_eq minBounds (bytesAt m key p.pkLen) μ hh
      have hA := h.2
      rw [MatrixKey.rho_public] at hA
      rw [e, show expandA p minBounds (vRho (bytesAt m key p.pkLen)) = none from hA]
      nofun
  · rw [h] at h0; exact absurd h0 (by decide)

/-! ## Copies of the rows -/

/-- Two memories that agree on `N` bytes agree on a part of them. -/
theorem bytes_part {m m' : Mem} {a : Addr} {N off len : Nat} (h : bytesAt m' a N = bytesAt m a N) (ho : off + len ≤ N) :
    bytesAt m' (a + BitVec.ofNat 64 off) len = bytesAt m (a + BitVec.ofNat 64 off) len := by
  rw [← Proof.MlKem.bytesAt_slice _ _ ho, h, Proof.MlKem.bytesAt_slice _ _ ho]

/-- A polynomial of bytes that were copied. -/
theorem poly_of_copy {m m' : Mem} {src dst : Addr} {len j : Nat} {f : Poly}
    (hb : bytesAt m' dst len = bytesAt m src len) (hj : 1024 * j + 1024 ≤ len)
    (h : PolyIs m (src + BitVec.ofNat 64 (1024 * j)) f) : PolyIs m' (dst + BitVec.ofNat 64 (1024 * j)) f :=
  PreparedKey.polyIs_of_copy
    (by rw [← Proof.MlKem.bytesAt_slice m' dst hj, ← Proof.MlKem.bytesAt_slice m src hj, hb]) h

/-- The rows depend on their bytes alone. -/
theorem Rows.congr {p : Params} {ρ : List Byte} {T : Nat → Poly} {m m' : Mem} {rows : Addr}
    (hb : bytesAt m' rows (1024 * (p.k * (p.ℓ + 1))) = bytesAt m rows (1024 * (p.k * (p.ℓ + 1))))
    (h : Rows p ρ T m rows) : Rows p ρ T m' rows :=
  ⟨h.some, fun _ hr => poly_of_copy hb (row0_le hr) (h.key _ hr), fun _ hr _ hs =>
    poly_of_copy hb (by rw [Nat.add_assoc]; exact row_le hr (n := 1) (by omega_using [hs])) (h.mat _ hr _ hs)⟩

end VG.Proof.MlDsa
