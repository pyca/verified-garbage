module

public import VerifiedGarbage.Impl.Rsa.PPC64LE.KeyWs
public import VerifiedGarbage.Proof.Rsa.KeyWorkspace
public import VerifiedGarbage.Proof.Bignum.PPC64LE.Run
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega

/-!
# The working space of the RSA key operations on PPC64LE

`Ws s B Z w N`: `r29`, `r30` and `r31` hold `w`, the stride and the base
`B`, and the working space (`Z` bytes at `B`, `N` arrays after the header) is
writable (`Scr`). The arrays and the header's slots are
`Proof/Rsa/KeyWorkspace.lean`'s: `num m B w j` is the number in array `j`,
`slot m B d` the 32-bit word at byte `d` of the header, and `Keep B w js ds m
m'` says `m'` is `m` but on the arrays `js` and the slots `ds`.
-/

@[expose] public section

namespace VG.Proof.Rsa.PPC64LE.Keys

open VG VG.PPC64LE VG.Proof.Mont VG.Proof.Bignum.PPC64LE VG.Proof.Rsa.KeyWorkspace
open VG.Impl.Rsa.PPC64LE.Keys (ptr)

theorem hdr_eq : VG.Impl.Rsa.PPC64LE.Keys.hdr = KeyWorkspace.hdr := rfl

structure Ws (s : State) (B : Addr) (Z w N : Nat) : Prop where
  scr : Scr s B Z
  fits : arr w N ≤ Z
  wpos : 0 < w
  wle : w ≤ 1024
  r29 : s.gpr .r29 = BitVec.ofNat 64 w
  r30 : s.gpr .r30 = BitVec.ofNat 64 (S w)
  r31 : s.gpr .r31 = B

theorem Ws.of_keep {s t : State} {B : Addr} {Z w N : Nat} {rs : List Reg} (h : Ws s B Z w N)
    (k : Keep rs s t) (h29 : .r29 ∉ rs := by decide) (h30 : .r30 ∉ rs := by decide)
    (h31 : .r31 ∉ rs := by decide) : Ws t B Z w N :=
  ⟨h.scr.congr k.wr, h.fits, h.wpos, h.wle, (k.gpr _ h29).trans h.r29, (k.gpr _ h30).trans h.r30,
    (k.gpr _ h31).trans h.r31⟩

theorem Ws.nowrap {s : State} {B : Addr} {Z w N : Nat} (h : Ws s B Z w N) : B.toNat + Z ≤ 2 ^ 64 :=
  h.scr.nowrap

theorem Ws.arr_fit {s : State} {B : Addr} {Z w N j : Nat} (h : Ws s B Z w N) (hj : j < N) :
    arr w j + S w ≤ Z :=
  Nat.le_trans (arr_end hj) h.fits

theorem Ws.fit64 {s : State} {B : Addr} {Z w N j : Nat} (h : Ws s B Z w N) (hj : j < N) :
    arr w j + S w ≤ 2 ^ 64 := by
  have := h.arr_fit hj; have := h.nowrap; omega_arith

theorem Ws.hdr_le {s : State} {B : Addr} {Z w N : Nat} (h : Ws s B Z w N) : KeyWorkspace.hdr ≤ Z :=
  Nat.le_trans (Nat.le_add_right _ _) h.fits

/-! ## Array addresses -/

theorem ptr_val (B : Addr) (j S : Nat) :
    BitVec.ofNat 64 j * BitVec.ofNat 64 S + B + BitVec.ofNat 64 KeyWorkspace.hdr =
      off B (KeyWorkspace.hdr + j * S) := by
  simp only [off, BitVec.ofNat_add, BitVec.ofNat_mul]
  ac_rfl

theorem write_write (s : State) (r : Reg) (a b : BitVec 64) : (s.write r a).write r b = s.write r b := by
  simp only [State.write]
  congr 1
  funext x
  split <;> rfl

/-- `ptr r j`: `r` holds the address of array `j`. -/
theorem ptr_ok {s : State} {B : Addr} {Z w N : Nat} (h : Ws s B Z w N) {r : Reg} (hr : r ≠ .r0)
    (h30 : r ≠ .r30) (h31 : r ≠ .r31) {j : Nat} (hj : j < 2 ^ 15) {rest : List Instr}
    {Q : State → Prop} (k : WP isa (.block rest) (s.write r (off B (arr w j))) Q) :
    WP isa (.block (ptr r j ++ rest)) s Q := by
  rw [WP.block_append_iff]
  refine WP.of_runBlock ?_
  simp only [ptr, runBlock_cons, runStep_some, runBlock_nil, exec_li hj, exec_mul, exec_add,
    exec_addi hr (show KeyWorkspace.hdr < 2 ^ 15 by decide), Option.some.injEq,
    exists_eq_left', gpr_write, ite_true, Ne.symm h30, Ne.symm h31, ite_false, write_write, h.r30,
    h.r31, hdr_eq, ptr_val]
  exact k

/-! ## The base moved up by `k` arrays

The internal functions of the divisions (`Div.callAt`, `KeyDiv.divWCall`)
run on arrays 0, 1, … of the base `B + k S`: those are arrays `k`, `k + 1`, …
of `B`. -/

theorem off_up (B : Addr) (c d : Nat) : off (B + BitVec.ofNat 64 c) d = off B (c + d) := by
  simp only [off, BitVec.add_assoc, BitVec.ofNat_add]

theorem w32_up (m : Mem) (B : Addr) (c d : Nat) : w32 m (B + BitVec.ofNat 64 c) d = w32 m B (c + d) := by
  simp only [w32, off_up]

theorem val32_up (m : Mem) (B : Addr) (c : Nat) :
    ∀ (k d : Nat), val32 m (B + BitVec.ofNat 64 c) d k = val32 m B (c + d) k
  | 0, _ => rfl
  | k + 1, d => by
    rw [val32, val32, w32_up, val32_up m B c k (d + 4), Nat.add_assoc]

theorem arr_up (w k j : Nat) : k * S w + arr w j = arr w (k + j) := by
  simp only [arr, Nat.add_mul]; omega_arith

theorem num_up (m : Mem) (B : Addr) (w k j : Nat) :
    num m (B + BitVec.ofNat 64 (k * S w)) w j = num m B w (k + j) := by
  show val32 _ _ _ _ = val32 _ _ _ _
  rw [val32_up, arr_up]

theorem val32_up' (m : Mem) (B : Addr) (w k j n : Nat) :
    val32 m (B + BitVec.ofNat 64 (k * S w)) (arr w j) n = val32 m B (arr w (k + j)) n := by
  rw [val32_up, arr_up]

/-- A frame of arrays of the moved base is one of `B`'s. -/
theorem Keep_up {B : Addr} {w k : Nat} {js : List Nat} {m m' : Mem}
    (h : KeyWorkspace.Keep (B + BitVec.ofNat 64 (k * S w)) w js [] m m')
    (hb : ∀ j ∈ js, arr w (k + j) + S w ≤ 2 ^ 64) :
    KeyWorkspace.Keep B w (js.map (k + ·)) [] m m' := by
  intro x hx
  refine h x fun r hr => ?_
  simp only [KeyWorkspace.ranges, List.map_nil, List.append_nil, List.mem_map] at hr
  obtain ⟨j, hj, rfl⟩ := hr
  have hxj := hx (arr w (k + j), S w) (by
    simp only [KeyWorkspace.ranges, List.map_nil, List.append_nil, List.mem_map, List.map_map]
    exact ⟨j, hj, rfl⟩)
  have hbj := hb j hj
  have e := arr_up w k j
  have hS : 0 < S w := by simp only [S]; omega_arith
  have hc : k * S w < 2 ^ 64 := by omega_arith
  have hofs : ofs (B + BitVec.ofNat 64 (k * S w)) x = (2 ^ 64 - k * S w + ofs B x) % 2 ^ 64 := by
    simp only [ofs, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
    have := x.isLt
    have := B.isLt
    omega_arith
  have hx64 : ofs B x < 2 ^ 64 := (x - B).isLt
  simp only at hxj ⊢
  rw [hofs]
  omega_arith

/-- The working space of the moved base: its arrays 0 … `N' - 1`. -/
theorem Ws.up {s t : State} {B : Addr} {Z w N k N' : Nat} (h : Ws s B Z w N) (hk : arr w (k + N') ≤ Z)
    (h29 : t.gpr .r29 = s.gpr .r29) (h30 : t.gpr .r30 = s.gpr .r30)
    (h31 : t.gpr .r31 = B + BitVec.ofNat 64 (k * S w)) (hwr : t.wr = s.wr) :
    Ws t (B + BitVec.ofNat 64 (k * S w)) (Z - k * S w) w N' := by
  have e := arr_up w k N'
  have hkZ : k * S w ≤ Z := by omega_arith
  have nw := h.nowrap
  obtain ⟨⟨B₀, o, L, hm, hb, hL, hL'⟩, _⟩ := h.scr
  refine ⟨⟨⟨B₀, o + k * S w, L, hwr ▸ hm, ?_, by omega_arith, hL'⟩, ?_⟩, by omega_arith, h.wpos, h.wle,
    h29.trans h.r29, h30.trans h.r30, h31⟩
  · rw [hb]; exact off_up B₀ o (k * S w)
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := B.isLt
    omega_arith

end VG.Proof.Rsa.PPC64LE.Keys
