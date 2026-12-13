module

import VerifiedGarbage.Proof.Rsa.KeyWorkspace
public import VerifiedGarbage.Impl.Rsa.X86.KeyWs
public import VerifiedGarbage.Proof.Mont.X86.Words
public import VerifiedGarbage.Proof.Mont.Words32
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.PlainSimp

/-! # Workspace geometry and memory frames for i686 RSA key operations -/

@[expose] public section
namespace VG.Proof.Rsa.X86.Keys
open VG VG.X86 VG.Proof.Mont VG.Proof.Mont.X86
open VG.Impl.Rsa.X86.Keys hiding slot

abbrev S (w : Nat) : Nat := 4 * (w + 2)
abbrev arr (w j : Nat) : Nat := hdr + j * S w
abbrev num (m : Mem) (B : Addr) (w j : Nat) : Nat := val32 m B (arr w j) w
abbrev slot (m : Mem) (B : Addr) (d : Nat) : Nat := w32 m B d

structure Ws (s : State) (B : Addr) (Z w N : Nat) : Prop where
  workspace : Scr s B Z
  fits : arr w N ≤ Z
  wpos : 0 < w
  wle : w ≤ 1024

theorem Ws.rest {s t : State} {B : Addr} {Z w N : Nat} {rs : List Reg}
    (h : Ws s B Z w N) (r : Keeps rs s t)
    (edi : .edi ∉ rs := by decide) (esp : .esp ∉ rs := by decide) : Ws t B Z w N :=
  { h with workspace := h.workspace.of_keeps r edi esp }

theorem arr_succ (w j : Nat) : arr w (j + 1) = arr w j + S w :=
  VG.Proof.Rsa.KeyWorkspace.arr_succ w j

theorem arr_mono {w j k : Nat} (h : j ≤ k) : arr w j ≤ arr w k :=
  VG.Proof.Rsa.KeyWorkspace.arr_mono h

theorem arr_end {w j k : Nat} (h : j < k) : arr w j + S w ≤ arr w k :=
  VG.Proof.Rsa.KeyWorkspace.arr_end h

theorem arr_disj {w j k : Nat} (h : j ≠ k) : arr w j + S w ≤ arr w k ∨ arr w k + S w ≤ arr w j :=
  VG.Proof.Rsa.KeyWorkspace.arr_disj h

theorem Ws.arr_fit {s : State} {B : Addr} {Z w N j : Nat} (h : Ws s B Z w N) (hj : j < N) :
    arr w j + S w ≤ Z := Nat.le_trans (arr_end hj) h.fits

theorem Ws.fit64 {s : State} {B : Addr} {Z w N j : Nat} (h : Ws s B Z w N) (hj : j < N) :
    arr w j + S w ≤ 2 ^ 64 := by
  have := h.arr_fit hj; have := h.workspace.nowrap; omega_arith

theorem Ws.hdr_le {s : State} {B : Addr} {Z w N : Nat} (h : Ws s B Z w N) : hdr ≤ Z :=
  Nat.le_trans (Nat.le_add_right _ _) h.fits

/-! ## Frames -/

/-- The bytes of the arrays `js` and the header words `ds`. -/
def ranges (w : Nat) (js ds : List Nat) : List (Nat × Nat) :=
  js.map (fun j => (arr w j, S w)) ++ ds.map (fun d => (d, 4))

/-- `m'` is `m` but on the arrays `js` and the header words `ds`. -/
def Keep (B : Addr) (w : Nat) (js ds : List Nat) (m m' : Mem) : Prop :=
  Outs B (ranges w js ds) m m'

theorem Keep.refl (B : Addr) (w : Nat) (js ds : List Nat) (m : Mem) : Keep B w js ds m m :=
  VG.Proof.Rsa.KeyWorkspace.Keep.refl B w js ds m

theorem Keep.trans {B : Addr} {w : Nat} {js ds : List Nat} {m₁ m₂ m₃ : Mem}
    (h₁ : Keep B w js ds m₁ m₂) (h₂ : Keep B w js ds m₂ m₃) : Keep B w js ds m₁ m₃ :=
  VG.Proof.Rsa.KeyWorkspace.Keep.trans h₁ h₂

theorem Keep.mono {B : Addr} {w : Nat} {js ds js' ds' : List Nat} {m m' : Mem}
    (h : Keep B w js ds m m') (hj : ∀ j ∈ js, j ∈ js' := by simp)
    (hd : ∀ d ∈ ds, d ∈ ds' := by simp) : Keep B w js' ds' m m' :=
  VG.Proof.Rsa.KeyWorkspace.Keep.mono h hj hd

/-- Two frames, each widened to the union. -/
theorem Keep.join {B : Addr} {w : Nat} {js₁ ds₁ js₂ ds₂ js ds : List Nat} {m₁ m₂ m₃ : Mem}
    (h₁ : Keep B w js₁ ds₁ m₁ m₂) (h₂ : Keep B w js₂ ds₂ m₂ m₃)
    (hj₁ : ∀ j ∈ js₁, j ∈ js := by simp) (hd₁ : ∀ d ∈ ds₁, d ∈ ds := by simp)
    (hj₂ : ∀ j ∈ js₂, j ∈ js := by simp) (hd₂ : ∀ d ∈ ds₂, d ∈ ds := by simp) :
    Keep B w js ds m₁ m₃ :=
  VG.Proof.Rsa.KeyWorkspace.Keep.join h₁ h₂ hj₁ hd₁ hj₂ hd₂

theorem Keep.of_arr {B : Addr} {w o n d : Nat} {js ds : List Nat} {m m' : Mem}
    (h : Outside B (arr w o + d) n m m') (hn : d + n ≤ S w) (ho : o ∈ js) :
    Keep B w js ds m m' :=
  VG.Proof.Rsa.KeyWorkspace.Keep.of_arr h hn ho

theorem Keep.of_slot {B : Addr} {w e : Nat} {js ds : List Nat} {m m' : Mem}
    (h : Outside B e 4 m m') (he : e ∈ ds) : Keep B w js ds m m' :=
  VG.Proof.Rsa.KeyWorkspace.Keep.of_slot h he

/-- An array outside the frame. -/
theorem Keep.num {B : Addr} {w : Nat} {js ds : List Nat} {m m' : Mem}
    (h : Keep B w js ds m m') {j : Nat} (hj : ∀ k ∈ js, k ≠ j) (hd : ∀ d ∈ ds, d + 4 ≤ hdr)
    (fit : arr w j + S w ≤ 2 ^ 64) : num m' B w j = num m B w j :=
  VG.Proof.Rsa.KeyWorkspace.Keep.num h hj hd fit

/-- All the words of an array outside the frame. -/
theorem Keep.full {B : Addr} {w : Nat} {js ds : List Nat} {m m' : Mem}
    (h : Keep B w js ds m m') {j : Nat} (hj : ∀ k ∈ js, k ≠ j) (hd : ∀ d ∈ ds, d + 4 ≤ hdr)
    (fit : arr w j + S w ≤ 2 ^ 64) :
    val32 m' B (arr w j) (w + 2) = val32 m B (arr w j) (w + 2) :=
  VG.Proof.Rsa.KeyWorkspace.Keep.full h hj hd fit

/-- A word of an array outside the frame. -/
theorem Keep.word {B : Addr} {w : Nat} {js ds : List Nat} {m m' : Mem}
    (h : Keep B w js ds m m') {j i : Nat} (hi : 4 * i + 4 ≤ S w) (hj : ∀ k ∈ js, k ≠ j)
    (hd : ∀ d ∈ ds, d + 4 ≤ hdr) (fit : arr w j + S w ≤ 2 ^ 64) :
    w32 m' B (arr w j + 4 * i) = w32 m B (arr w j + 4 * i) :=
  VG.Proof.Rsa.KeyWorkspace.Keep.word h hi hj hd fit

/-- A header word outside the frame. -/
theorem Keep.slot {B : Addr} {w : Nat} {js ds : List Nat} {m m' : Mem}
    (h : Keep B w js ds m m') {e : Nat} (he : e + 4 ≤ hdr) (hd : ∀ d ∈ ds, e + 4 ≤ d ∨ d + 4 ≤ e) :
    slot m' B e = slot m B e :=
  VG.Proof.Rsa.KeyWorkspace.Keep.slot h he hd

/-! ## Frames with a call's return address

A call stores its return address in the 4 bytes below `esp` (`sp`), outside the working space:
`KeepR` is `Keep` but for those bytes too. -/

/-- The 4 bytes below `sp`, as a range of offsets from `B`. -/
abbrev retR (B : Addr) (sp : BitVec 32) : Nat × Nat := (ofs B ((sp - 4).setWidth 64), 4)

/-- `m'` is `m` but on the arrays `js`, the header words `ds` and the 4 bytes below `sp`. -/
def KeepR (B : Addr) (w : Nat) (js ds : List Nat) (sp : BitVec 32) (m m' : Mem) : Prop :=
  Outs B (ranges w js ds ++ [retR B sp]) m m'

section
variable {B : Addr} {w : Nat} {js ds : List Nat} {sp : BitVec 32}

theorem KeepR.refl (m : Mem) : KeepR B w js ds sp m m := Outs.refl _ _ _

theorem KeepR.trans {m₁ m₂ m₃ : Mem} (h₁ : KeepR B w js ds sp m₁ m₂) (h₂ : KeepR B w js ds sp m₂ m₃) :
    KeepR B w js ds sp m₁ m₃ :=
  Outs.trans h₁ h₂

theorem Keep.keepR {m m' : Mem} (h : Keep B w js ds m m') : KeepR B w js ds sp m m' :=
  Outs.mono h fun _ hr => List.mem_append_left _ hr

theorem KeepR.mono {js' ds' : List Nat} {m m' : Mem} (h : KeepR B w js ds sp m m')
    (hj : ∀ j ∈ js, j ∈ js' := by simp) (hd : ∀ d ∈ ds, d ∈ ds' := by simp) : KeepR B w js' ds' sp m m' := by
  refine Outs.mono h fun r hr => ?_
  rcases List.mem_append.mp hr with hr | hr
  · refine List.mem_append_left _ ?_
    simp only [ranges, List.mem_append, List.mem_map] at hr ⊢
    rcases hr with ⟨j, hj', rfl⟩ | ⟨d, hd', rfl⟩
    · exact .inl ⟨j, hj j hj', rfl⟩
    · exact .inr ⟨d, hd d hd', rfl⟩
  · exact List.mem_append_right _ hr

/-- Two frames, each widened to the union. -/
theorem KeepR.join {js₁ ds₁ js₂ ds₂ : List Nat} {m₁ m₂ m₃ : Mem}
    (h₁ : KeepR B w js₁ ds₁ sp m₁ m₂) (h₂ : KeepR B w js₂ ds₂ sp m₂ m₃)
    (hj₁ : ∀ j ∈ js₁, j ∈ js := by simp) (hd₁ : ∀ d ∈ ds₁, d ∈ ds := by simp)
    (hj₂ : ∀ j ∈ js₂, j ∈ js := by simp) (hd₂ : ∀ d ∈ ds₂, d ∈ ds := by simp) :
    KeepR B w js ds sp m₁ m₃ :=
  (h₁.mono hj₁ hd₁).trans (h₂.mono hj₂ hd₂)

/-- The return address's bytes lie past `Z`, below `2⁶⁴`. -/
def RetFar (B : Addr) (sp : BitVec 32) (Z : Nat) : Prop :=
  Z ≤ ofs B ((sp - 4).setWidth 64) ∧ ofs B ((sp - 4).setWidth 64) + 4 ≤ 2 ^ 64

/-- `KeepR` as `Keep` for what lies before `Z`. -/
theorem KeepR.vals {m m' : Mem} {Z : Nat} (h : KeepR B w js ds sp m m') (far : RetFar B sp Z) {d k : Nat}
    (hd : ∀ r ∈ ranges w js ds, d + 4 * k ≤ r.1 ∨ r.1 + r.2 ≤ d) (hZ : d + 4 * k ≤ Z) :
    val32 m' B d k = val32 m B d k := by
  refine Outs.val32 h (fun r hr => ?_) (by obtain ⟨f1, f2⟩ := far; omega_using [hZ, f1, f2])
  rcases List.mem_append.mp hr with hr | hr
  · exact hd r hr
  · rw [List.mem_singleton.mp hr]; exact .inl (by have := far.1; dsimp only; omega_using [hZ, this])

/-- An array outside the frame. -/
theorem KeepR.num {m m' : Mem} {Z : Nat} (h : KeepR B w js ds sp m m') (far : RetFar B sp Z) {j : Nat}
    (hj : ∀ k ∈ js, k ≠ j) (hd : ∀ d ∈ ds, d + 4 ≤ hdr) (fit : arr w j + S w ≤ Z) :
    num m' B w j = num m B w j := by
  have hS : 4 * w ≤ S w := by simp only [S]; omega_using []
  refine h.vals far (fun r hr => ?_) (by omega_using [fit, hS])
  simp only [ranges, List.mem_append, List.mem_map] at hr
  rcases hr with ⟨k, hk, rfl⟩ | ⟨d, hd', rfl⟩
  · have := arr_disj (w := w) (hj k hk); dsimp only; omega_using [hS, this]
  · have := hd d hd'; have : hdr ≤ arr w j := Nat.le_add_right _ _; dsimp only; omega_arith

/-- All the words of an array outside the frame. -/
theorem KeepR.full {m m' : Mem} {Z : Nat} (h : KeepR B w js ds sp m m') (far : RetFar B sp Z) {j : Nat}
    (hj : ∀ k ∈ js, k ≠ j) (hd : ∀ d ∈ ds, d + 4 ≤ hdr) (fit : arr w j + S w ≤ Z) :
    val32 m' B (arr w j) (w + 2) = val32 m B (arr w j) (w + 2) := by
  refine h.vals far (fun r hr => ?_) (by simp only [S] at fit; omega_using [fit])
  simp only [ranges, List.mem_append, List.mem_map] at hr
  rcases hr with ⟨k, hk, rfl⟩ | ⟨d, hd', rfl⟩
  · have := arr_disj (w := w) (hj k hk); dsimp only; simp only [S] at *; omega_using [this]
  · have := hd d hd'; have : hdr ≤ arr w j := Nat.le_add_right _ _; dsimp only; omega_arith

/-- A word of an array outside the frame. -/
theorem KeepR.word {m m' : Mem} {Z : Nat} (h : KeepR B w js ds sp m m') (far : RetFar B sp Z) {j i : Nat}
    (hi : 4 * i + 4 ≤ S w) (hj : ∀ k ∈ js, k ≠ j) (hd : ∀ d ∈ ds, d + 4 ≤ hdr) (fit : arr w j + S w ≤ Z) :
    w32 m' B (arr w j + 4 * i) = w32 m B (arr w j + 4 * i) := by
  have := h.vals (k := 1) (d := arr w j + 4 * i) far (fun r hr => ?_) (by omega_using [hi, fit])
  · simpa only [val32, Nat.mul_zero, Nat.add_zero] using this
  simp only [ranges, List.mem_append, List.mem_map] at hr
  rcases hr with ⟨k, hk, rfl⟩ | ⟨d, hd', rfl⟩
  · have := arr_disj (w := w) (hj k hk); dsimp only; omega_using [hi, this]
  · have := hd d hd'; have : hdr ≤ arr w j := Nat.le_add_right _ _; dsimp only; omega_arith

/-- A header word outside the frame. -/
theorem KeepR.slot {m m' : Mem} {Z : Nat} (h : KeepR B w js ds sp m m') (far : RetFar B sp Z) {e : Nat}
    (he : e + 4 ≤ hdr) (hZ : hdr ≤ Z) (hd : ∀ d ∈ ds, e + 4 ≤ d ∨ d + 4 ≤ e) : slot m' B e = slot m B e := by
  have := h.vals (k := 1) (d := e) far (fun r hr => ?_) (by omega_using [he, hZ])
  · simpa only [val32, Nat.mul_zero, Nat.add_zero] using this
  simp only [ranges, List.mem_append, List.mem_map] at hr
  rcases hr with ⟨k, hk, rfl⟩ | ⟨d, hd', rfl⟩
  · have : hdr ≤ arr w k := Nat.le_add_right _ _; dsimp only; omega_using [he, this]
  · exact hd d hd'

end

end VG.Proof.Rsa.X86.Keys
