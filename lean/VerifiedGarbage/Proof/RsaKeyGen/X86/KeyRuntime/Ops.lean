module

public import VerifiedGarbage.Proof.RsaKeyGen.X86.KeyRuntime.Workspace
import VerifiedGarbage.Proof.Rsa.X86.KeyRt.Scalar
import VerifiedGarbage.Proof.Rsa.X86.KeyRt.Half
public import VerifiedGarbage.Proof.Rsa.X86.KeyRt.Chain
public import VerifiedGarbage.Proof.RsaKeyGen.X86.KeyRuntime.InverseCall
import VerifiedGarbage.Proof.RsaKeyGen.X86.KeyRuntime.Address

/-! # Runtime key arithmetic reuses the common RSA word-loop proofs -/

@[expose] public section
namespace VG.Proof.RsaKeyGen.X86.KeyRuntime
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86
open VG.Proof.Rsa.X86.Keys (Keep KeepR RetFar num slot)
open VG.Impl.RsaKeyGen.X86.KeyRuntime

/-! ## Frames through a call's return address -/

theorem Ws.retFar {s : State} {B : Addr} {Z n N : Nat} (h : Ws s B Z n N) : RetFar B (s.gpr .esp) Z :=
  VG.Proof.Rsa.X86.KeyRt.Scr.retFar h.full.ws.workspace

/-- The stack arguments a call of the carry chain stays below, at any width's layout. -/
theorem Ws.rtTop {s : State} {B : Addr} {Z n N : Nat} (h : Ws s B Z n N) (w : Width) :
    VG.Proof.Rsa.X86.KeyRt.RtTop w.lay s := by
  have high := h.deep.2.1
  unfold VG.Proof.Rsa.X86.KeyRt.RtTop
  cases w <;> simp only [Width.lay] <;> omega_using [high]

/-- A run that keeps all but some arrays, header words and a call's return address keeps all but
the working space and the stack below `esp`. -/
theorem Ws.frameR {s : State} {B : Addr} {Z n N : Nat} {js ds : List Nat} {m' : Mem} (h : Ws s B Z n N)
    (k : KeepR B n js ds (s.gpr .esp) s.mem m') (hj : ∀ j ∈ js, j < N)
    (hd : ∀ d ∈ ds, d + 4 ≤ VG.Impl.Rsa.X86.Keys.hdr) :
    Frame [⟨B, Z⟩, below (s.gpr .esp) 52] s.mem m' := by
  have low := h.deep.1
  refine (k.frame h.retFar (fun j hj' => h.arr_fit (hj j hj'))
    (fun d hd' => Nat.le_trans (hd d hd') h.hdr_le)).sub fun r hr => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨_, List.mem_cons_self, Region.sub_prefix (Nat.le_refl _)⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, below_sub (by decide : 4 ≤ 52) low⟩

theorem Ws.afterKeepR {s t : State} {B : Addr} {Z n N : Nat} {rs : List Reg} {js ds : List Nat}
    (h : Ws s B Z n N) (K : Keeps rs s t) (O : KeepR B n js ds (s.gpr .esp) s.mem t.mem)
    (hj : ∀ j ∈ js, j < N) (hd : ∀ d ∈ ds, d + 4 ≤ VG.Impl.Rsa.X86.Keys.hdr)
    (edi : .edi ∉ rs := by decide) (esp : .esp ∉ rs := by decide) : Ws t B Z n N :=
  h.keepBelow K (h.frameR O hj hd) edi esp

/-- `Ws.afterBank` through a call's return address. -/
theorem Ws.afterBankR {s t : State} {B : Addr} {Z n N : Nat} {w : Width} {rs : List Reg} {js ds : List Nat}
    (h : Ws s B Z n N) (hw : w ≠ .correction) (K : Keeps rs s t)
    (O : KeepR B (w.words n) js ds (s.gpr .esp) s.mem t.mem)
    (hj : ∀ j ∈ js, j < N) (hd : ∀ d ∈ ds, d + 4 ≤ VG.Impl.Rsa.X86.Keys.hdr)
    (edi : .edi ∉ rs := by decide) (esp : .esp ∉ rs := by decide) : Ws t B Z n N := by
  have H := h.runtime hw
  have low := h.deep.1
  have fit : ∀ j ∈ js, VG.Proof.Rsa.X86.Keys.arr (w.words n) j + VG.Proof.Rsa.X86.Keys.S (w.words n) ≤ Z :=
    fun j hj' => by have := H.ws.arr_fit (hj j hj'); rwa [kw_words h.width] at this
  refine h.keepBelow K ((O.frame h.retFar fit (fun d hd' => Nat.le_trans (hd d hd') h.hdr_le)).sub
    fun r hr => ?_) edi esp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨_, List.mem_cons_self, Region.sub_prefix (Nat.le_refl _)⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, below_sub (by decide : 4 ≤ 52) low⟩

theorem _root_.VG.Proof.Rsa.X86.Keys.KeepR.numK {s : State} {B : Addr} {Z n N : Nat} {js ds : List Nat}
    {m' : Mem} (h : Ws s B Z n N) (k : KeepR B n js ds (s.gpr .esp) s.mem m') {j : Nat}
    (hj : ∀ x ∈ js, x ≠ j) (hd : ∀ d ∈ ds, d + 4 ≤ VG.Impl.Rsa.X86.Keys.hdr) (hjN : j < N) :
    num m' B n j = num s.mem B n j :=
  k.num h.retFar hj hd (h.arr_fit hjN)

theorem _root_.VG.Proof.Rsa.X86.Keys.KeepR.slotK {s : State} {B : Addr} {Z n N : Nat} {js ds : List Nat}
    {m' : Mem} (h : Ws s B Z n N) (k : KeepR B n js ds (s.gpr .esp) s.mem m') {e : Nat}
    (he : e + 4 ≤ VG.Impl.Rsa.X86.Keys.hdr) (hd : ∀ d ∈ ds, e + 4 ≤ d ∨ d + 4 ≤ e) :
    slot m' B e = slot s.mem B e :=
  k.slot h.retFar he h.hdr_le hd

theorem sub_ok {s : State} {B : Addr} {Z n N o a b : Nat}
    (h : Ws s B Z n N) (ho : o < N) (ha : a < N) (hb : b < N) :
    WP isa (sub o a b) s fun t => Ws t B Z n N ∧ KeepR B n [o] [] (s.gpr .esp) s.mem t.mem ∧
      num t.mem B n o + num s.mem B n b =
        num s.mem B n a + 2 ^ (32 * n) * (t.gpr .ebx).toNat ∧
      (t.gpr .ebx).toNat ≤ 1 ∧ Keeps [.eax, .ecx, .edx, .ebp, .ebx] s t := by
  have core := VG.Proof.Rsa.X86.KeyRt.sub3_ok h.full ho ha hb (h.rtTop .modulus)
  rw [kw_full h.width] at core
  exact WP.mono core fun _ ⟨_, O, V, bit, K⟩ =>
    ⟨h.afterKeepR K O (by simpa using ho) (by simp), O, V, bit, K.mono (by decide)⟩

theorem copy_ok {s : State} {B : Addr} {Z n N o a : Nat}
    (h : Ws s B Z n N) (ho : o < N) (ha : a < N) (hoa : o ≠ a) :
    WP isa (cp o a) s fun t => Ws t B Z n N ∧ Keep B n [o] [] s.mem t.mem ∧
      num t.mem B n o = num s.mem B n a ∧ Keeps [.eax, .ecx, .edx, .ebp, .ebx] s t ∧
      w32 t.mem B (VG.Proof.Rsa.X86.Keys.arr n o + 4 * n) =
        w32 s.mem B (VG.Proof.Rsa.X86.Keys.arr n o + 4 * n) := by
  have core := VG.Proof.Rsa.X86.KeyRt.copy_ok h.full ho ha hoa
  rw [kw_full h.width] at core
  exact WP.mono core fun _ ⟨_, O, V, K, top⟩ =>
    ⟨h.afterKeep K O (by simpa using ho) (by simp), O, V, K.mono (by decide), top⟩

theorem sel_ok {s : State} {B : Addr} {Z n N o a b sl : Nat}
    (h : Ws s B Z n N) (ho : o < N) (ha : a < N) (hb : b < N)
    (hs : sl + 4 ≤ VG.Impl.Rsa.X86.Keys.hdr) (bit : slot s.mem B sl ≤ 1)
    (hab : o ≠ a ∨ o ≠ b) :
    WP isa (sel o a b sl) s fun t => Ws t B Z n N ∧ Keep B n [o] [] s.mem t.mem ∧
      num t.mem B n o = (if slot s.mem B sl = 0 then num s.mem B n a else num s.mem B n b) ∧
      Keeps [.eax, .ecx, .edx, .ebp, .ebx] s t := by
  have core := VG.Proof.Rsa.X86.KeyRt.sel_ok h.full ho ha hb hs bit hab
  rw [kw_full h.width] at core
  exact WP.mono core fun _ ⟨_, O, V, K⟩ =>
    ⟨h.afterKeep K O (by simpa using ho) (by simp), O, V, K.mono (by decide)⟩

theorem eq_ok {s : State} {B : Addr} {Z n N d a b tmp : Nat}
    (h : Ws s B Z n N) (ht : tmp < N) (ha : a < N) (hb : b < N)
    (hta : tmp ≠ a) (htb : tmp ≠ b) (hd : d + 4 ≤ VG.Impl.Rsa.X86.Keys.hdr) :
    WP isa (eq d a b tmp) s fun t => Ws t B Z n N ∧
      KeepR B n [tmp] [VG.Impl.Rsa.X86.Keys.sT, d] (s.gpr .esp) s.mem t.mem ∧
      slot t.mem B d = (if num s.mem B n a = num s.mem B n b then 1 else 0) ∧
      Keeps [.eax, .ecx, .edx, .ebp, .ebx] s t := by
  have core := VG.Proof.Rsa.X86.KeyRt.eqS_ok h.full ht ha hb hta htb hd (h.rtTop .modulus)
  rw [kw_full h.width] at core
  refine WP.mono core fun _ ⟨_, O, V, K⟩ => ⟨h.afterKeepR K O (by simpa using ht) ?_, O, V, K⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · decide
  · exact hd


theorem half_ok {s : State} {B : Addr} {Z n N j : Nat}
    (h : Ws s B Z n N) (hj : j < N) (bit : (s.gpr .ebx).toNat ≤ 1) :
    WP isa (VG.Impl.Rsa.X86.KeyRt.half full j) s fun t => Ws t B Z n N ∧
      Keep B n [j] [] s.mem t.mem ∧
      num t.mem B n j = (num s.mem B n j + 2 ^ (32 * n) * (s.gpr .ebx).toNat) / 2 ∧
      Keeps [.eax, .ecx, .edx, .ebp] s t := by
  have core := VG.Proof.Rsa.X86.KeyRt.half_ok h.full hj bit
  rw [kw_full h.width] at core
  exact WP.mono core fun _ ⟨_, O, V, K⟩ =>
    ⟨h.afterKeep K O (by simpa using hj) (by simp), O, V, K⟩

end VG.Proof.RsaKeyGen.X86.KeyRuntime
