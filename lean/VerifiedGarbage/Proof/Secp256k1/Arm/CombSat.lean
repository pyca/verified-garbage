module

public import VerifiedGarbage.Impl.Weierstrass.Arm.TCombSecp256k1
public import VerifiedGarbage.Proof.Framework.ConstMem
public import VerifiedGarbage.TCB.Arm.Target
import VerifiedGarbage.Proof.Weierstrass.TCombWords
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PlainSimp

/-! Shared memory for satisfiable ARM comb contracts: tables at 1 MiB, scratch at zero. -/

@[expose] public section
namespace VG.Proof.Secp256k1.Arm
open VG VG.Arm VG.Impl.Weierstrass VG.Impl.Weierstrass.Arm

theorem comb_words_length : secp256k1CombWords.length = 5392 := by
  unfold secp256k1CombWords
  rw [← List.take_append_drop 21 VG.Impl.Secp256k1.hcomb2, tcombWords, List.flatMap_append, List.length_append]
  rw [← tcombWords, ← tcombWords, VG.Proof.Weierstrass.tcombWords_length (H := 32) (J := 21) (by rfl) (by decide),
    VG.Proof.Weierstrass.tcombWords_length (H := 2) (J := 1) (by rfl) (by decide)]

@[irreducible] def combSatMem : Mem := constMem 0x100000 secp256k1CombWords

def combSatState : State where
  gpr r := match r with
    | .r0 => 0x10000 | .r1 => 0x12000 | .r2 => 0x14000 | .r3 => 0x16000 | _ => 0
  sp := 0x20000
  n := false
  z := false
  c := false
  v := false
  mem := combSatMem
  rd := [⟨0x12000,32⟩,⟨0x14000,32⟩,⟨0x16000,32⟩,⟨0x20000,4⟩,⟨0x100000,43136⟩]
  wr := [⟨0x10000,64⟩,⟨0,8192⟩]
  syms _ := 0x100000

end VG.Proof.Secp256k1.Arm
