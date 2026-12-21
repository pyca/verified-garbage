module

public import VerifiedGarbage.Impl.RsaOaep.AArch64

/-! # Hash a DSA seed with the shared streaming hash implementation

Use OAEP's label pointer, length and hash workspace slots. The 20-byte
seed selects SHA-1; the 32-byte seed selects SHA-256. The digest is left
at the existing hash workspace's oDig offset.
-/

@[expose] public section
namespace VG.Impl.Dsa.AArch64.Generation
open VG VG.AArch64 VG.Impl.RsaOaep.AArch64
open VG.Impl.Pbkdf2.Md.AArch64 (Hash)

def hashTest : List Instr := [.ldrSp .x0 sLabLen, .subImm .x .x0 .x0 20]

/-- Where the addresses of SHA-1's functions and of SHA-256's are, above the search's frame and its frame
record, in the
form that calls them by their addresses. -/
def addr1 : Nat := 496
def addr256 : Nat := 520

/-- The seed's hash, by name, or by the addresses at `sp + a` if `via`. -/
def hashAt (H : Hash) (via : Bool) (a : Nat) : Prog isa :=
  match via with
  | false => hashLabel H oDig
  | true => hashLabel H oDig true a

def seedHash (sha1 sha256 : Hash) (via : Bool := false) : Prog isa :=
  .seq (.block hashTest)
    (.ite (.zero .x .x0) (hashAt sha1 via addr1) (hashAt sha256 via addr256))

end VG.Impl.Dsa.AArch64.Generation
