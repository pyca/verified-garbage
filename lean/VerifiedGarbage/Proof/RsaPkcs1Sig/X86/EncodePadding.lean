module

public import VerifiedGarbage.Impl.RsaPkcs1Sig.X86.Encode
public import VerifiedGarbage.Proof.Framework.Semantics
public import VerifiedGarbage.Proof.Mont.X86.Words
public import VerifiedGarbage.Proof.RsaPkcs1Sig.X86.EncodeBytes
import VerifiedGarbage.Proof.Bignum.X86.ByteOps
import VerifiedGarbage.Proof.Bignum.X86.ReverseRegion
import VerifiedGarbage.Proof.Cast5.X86.Run
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.PlainSimp
import VerifiedGarbage.Proof.Mont.X86.Instr
import all Init.Data.Nat.Bitwise.Basic


/-! # Exact memory and register effects of one byte-copy step -/

@[expose] public section
namespace VG.Proof.RsaPkcs1Sig.X86
open VG VG.X86 VG.X86.Wp VG.Impl.RsaPkcs1Sig.X86 VG.Proof.Mont.X86 VG.Proof.Bignum.X86

theorem copyStep_ok (s : State) (src dst : Addr)
    (ps : s.ea ⟨.esi, 0⟩ = src) (pd : s.ea ⟨.edi, 0⟩ = dst)
    (hr : InRegions (s.rd ++ s.wr) src 1) (hw : InRegions s.wr dst 1) :
    WP isa (.block copyStep) s fun t =>
      t.mem = s.mem.writeW dst (s.mem src) ∧
      t.gpr .edi = s.gpr .edi + 1 ∧ t.gpr .esi = s.gpr .esi + 1 ∧
      t.gpr .ebp = s.gpr .ebp - 1 ∧ t.zf = some (s.gpr .ebp - 1 == 0) ∧
      Keeps [.eax, .edi, .esi, .ebp] s t := by
  unfold copyStep
  refine wp_loadByte ps hr fun s₁ u₁ => ?_
  refine wp_storeByte (a := dst)
    (by change (s₁.gpr .edi + BitVec.ofNat 32 0).setWidth 64 = dst
        rw [u₁.other .edi (by decide)]; exact pd)
    (by rw [u₁.wr]; exact hw) fun s₂ u₂ => ?_
  refine wp_addS rfl fun s₃ u₃ _ => ?_
  refine wp_addS rfl fun s₄ u₄ _ => ?_
  refine wp_subi fun t u₅ _ zt => WP.block_nil ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [u₅.mem, u₄.mem, u₃.mem, u₂.mem, u₁.mem]
    change s.mem.writeW dst ((s₁.gpr .eax).setWidth 8) = _
    rw [u₁.gpr, BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32), BitVec.setWidth_eq]
  · rw [u₅.other .edi (by decide), u₄.gpr, u₃.other .edi (by decide),
      u₂.gpr, u₁.other .edi (by decide)]
  · rw [u₅.other .esi (by decide), u₄.other .esi (by decide), u₃.gpr,
      u₂.gpr, u₁.other .esi (by decide)]
  · rw [u₅.gpr, u₄.other .ebp (by decide), u₃.other .ebp (by decide),
      u₂.gpr, u₁.other .ebp (by decide)]
  · rw [zt, u₄.other .ebp (by decide), u₃.other .ebp (by decide),
      u₂.gpr, u₁.other .ebp (by decide)]
  · exact ((((u₁.keeps.mono (by decide)).trans (u₂.keeps _)).widen u₃.keeps).widen
      u₄.keeps).widen u₅.keeps

end VG.Proof.RsaPkcs1Sig.X86

end

/-! # Start the encoding and derive the padding-string count -/

@[expose] public section
namespace VG.Proof.RsaPkcs1Sig.X86
open VG VG.X86 VG.X86.Wp VG.Proof.Mont.X86
open VG.Impl.RsaPkcs1Sig.X86

theorem ofNat_sub3 {k n : Nat} (bound : n + 11 ≤ k) (hk : k ≤ 1024) :
    BitVec.ofNat 32 k - BitVec.ofNat 32 n - 3 = BitVec.ofNat 32 (k - n - 3) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have : (3 : BitVec 32).toNat = 3 := rfl
  rw [this]
  omega

theorem head_ok {s0 s : State} {k n : Nat} (buf : Buf s0 k) (hk : k ≤ 1024)
    (bound : n + 11 ≤ k) (h : W s0 [] s)
    (length : s.gpr .ecx = BitVec.ofNat 32 k) (info : s.gpr .ebx = BitVec.ofNat 32 n) :
    WP isa (.block head) s fun t => W s0 [0x00, 0x01] t ∧ t.gpr .eax = 0xff ∧
      t.gpr .ebx = BitVec.ofNat 32 (k - n - 3) ∧ Keeps [.eax, .edi, .ebx] s t := by
  unfold head
  refine WP.block_append (WP.mono (putBytes_ok buf [0x00, 0x01] (by simp; omega_using [bound]) h)
    fun u ⟨hu, ku⟩ => ?_)
  unfold headTail
  refine wp_movS rfl fun v V _ => ?_
  refine wp_subS rfl fun w U _ => ?_
  refine wp_subS rfl fun x X _ => ?_
  refine wp_movS rfl fun y Y _ => ?_
  refine wp_movS rfl fun t T _ => WP.block_nil ?_
  have rest : Keeps [.eax, .ebx] u t :=
    ((((V.keeps.mono (by decide)).widen U.keeps).widen X.keeps).widen Y.keeps).widen T.keeps
  have mem : t.mem = u.mem := T.mem.trans (Y.mem.trans (X.mem.trans (U.mem.trans V.mem)))
  have cursor : t.gpr .edi = u.gpr .edi := rest.1 _ (by decide)
  refine ⟨hu.after rest (by decide) mem cursor, T.gpr, ?_,
    (ku.mono (by decide)).trans (rest.mono (by decide))⟩
  rw [T.other .ebx (by decide), Y.gpr, X.gpr, U.gpr, V.gpr,
    V.other .ebx (by decide), ku.1 .ecx (by decide), ku.1 .ebx (by decide), length, info]
  exact ofNat_sub3 bound hk

end VG.Proof.RsaPkcs1Sig.X86

end

/-! # The padding string has the requested public length -/

@[expose] public section
namespace VG.Proof.RsaPkcs1Sig.X86
open VG VG.X86 VG.X86.Wp VG.Proof.Mont.X86 VG.Proof.Bignum.X86 VG.WriteBytes
open VG.Impl.RsaPkcs1Sig.X86
open VG.Proof.Cast5.X86 (wp_countdown)

theorem psStep_ok {s0 s : State} {k : Nat} {acc : List Byte}
    (buf : Buf s0 k) (hl : acc.length < k) (b : Byte) (h : W s0 acc s)
    (value : s.gpr .eax = b.setWidth 32) :
    WP isa (.block psStep) s fun t => W s0 (acc ++ [b]) t ∧ t.gpr .eax = b.setWidth 32 ∧
      t.gpr .ebx = s.gpr .ebx - 1 ∧ t.zf = some (s.gpr .ebx - 1 == 0) ∧
      Keeps [.edi, .ebx] s t := by
  unfold psStep
  have writable : InRegions s.wr (byteAddr (s.gpr .edi)) 1 := by
    rw [h.rest.2.2, h.cursor]
    exact buf.writable acc.length hl
  refine wp_storeByte (a := byteAddr (s.gpr .edi))
    (by change (s.gpr .edi + BitVec.ofNat 32 0).setWidth 64 = _
        simp only [BitVec.add_zero]; rfl) writable fun u U => ?_
  refine wp_addS rfl fun v V _ => ?_
  refine wp_subi fun t T _ zt => WP.block_nil ?_
  have rest : Keeps [.edi, .ebx] s t :=
    (U.keeps _).trans ((V.keeps.mono (by decide)).trans (T.keeps.mono (by decide)))
  refine ⟨⟨h.rest.trans (rest.mono (by decide)), ?_, ?_⟩, ?_, ?_, ?_, rest⟩
  · rw [T.mem, V.mem, U.mem]
    change s.mem.writeW (byteAddr (s.gpr .edi)) ((s.gpr .eax).setWidth 8) = _
    rw [value, BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32), BitVec.setWidth_eq]
    rw [h.mem, h.cursor, byteAddr_add (by have := buf.fit; omega_using [hl, this])]
    exact (writeBytes_snoc _ _ _ _ (by have := buf.fit; omega_using [hl, this])).symm
  · rw [T.other .edi (by decide), V.gpr, U.gpr, h.cursor]
    simp only [List.length_append, List.length_singleton]
    rw [BitVec.add_assoc]
    change s0.gpr .edi + (BitVec.ofNat 32 acc.length + BitVec.ofNat 32 1) = _
    rw [← BitVec.ofNat_add]
  · rw [T.other .eax (by decide), V.other .eax (by decide), U.gpr, value]
  · rw [T.gpr, V.other .ebx (by decide), U.gpr]
  · rw [zt, V.other .ebx (by decide), U.gpr]

theorem psLoop_ok {s0 s : State} {k n : Nat} {acc : List Byte}
    (buf : Buf s0 k) (hk : k ≤ 1024) (positive : 0 < n) (bound : acc.length + n ≤ k)
    (b : Byte) (h : W s0 acc s) (value : s.gpr .eax = b.setWidth 32)
    (count : s.gpr .ebx = BitVec.ofNat 32 n) :
    WP isa psLoop s fun t => W s0 (acc ++ List.replicate n b) t ∧ Keeps [.edi, .ebx] s t := by
  refine wp_countdown (cnt := .ebx) (by omega_using [hk, bound]) positive
    (fun i t => W s0 (acc ++ List.replicate i b) t ∧ t.gpr .eax = b.setWidth 32 ∧ Keeps [.edi, .ebx] s t)
    ?_ (fun _ h => ⟨h.1, h.2.2⟩) ⟨by simpa using h, value, Keeps.refl _ _⟩ count
  intro i hi t ⟨hw, hv, hr⟩ _
  refine WP.mono (psStep_ok buf (by simp only [List.length_append, List.length_replicate]; omega_using [bound, hi]) b hw hv)
    fun u ⟨hu, vu, cu, zu, ku⟩ => ?_
  exact ⟨⟨by simpa only [List.replicate_succ', ← List.append_assoc] using hu, vu, hr.trans ku⟩, cu, zu⟩

end VG.Proof.RsaPkcs1Sig.X86
