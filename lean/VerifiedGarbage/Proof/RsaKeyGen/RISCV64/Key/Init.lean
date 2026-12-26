module

public import VerifiedGarbage.Impl.RsaKeyGen.RISCV64.Ops
public import VerifiedGarbage.Proof.Rsa.RISCV64.InvLaw
public import VerifiedGarbage.Proof.Rsa.RISCV64.KeyOps
public import VerifiedGarbage.Proof.Rsa.RISCV64.RdOps
public import VerifiedGarbage.Proof.RsaKeyGen.RISCV64.Key.Front
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.RISCV64.Call
import VerifiedGarbage.Proof.Rsa.RISCV64.KeyDiv
public meta import VerifiedGarbage.Proof.Bignum.RISCV64.Run

/-!
# The operations of `vg_rsa_keygen_key` on RISC-V beyond the key routines'

On the RSA key operations' working space (`Proof/Rsa/RISCV64/KeyLayout.lean`):

* `notS_ok`, `andNotS_ok`, `selS_ok`: slots holding bits;
* `setLow_ok`: the low word of an array := a small constant;
* `mulTo_ok`: `[o] := [a] [b] mod 2^(64 w)`;
* `invOf_ok`: `[a]` and `[m]` into the batched inverse's arrays 0 and 8, and
  `InvBatch.inverse` (through `InvLaw`): `gcd([a], [m])` in array 1 and the
  inverse in array 3;
* `nP_ok`, `nTwo_ok`, `nW_ok`: the digit counts `invOf` takes.
-/

@[expose] public section

namespace VG.Proof.Rsa.RISCV64.Keys

open VG VG.RISCV64 VG.RISCV64.RegUpd VG.Proof.Mont VG.Proof.Bignum.RISCV64 VG.Proof.Rsa.RISCV64.Loops
open VG.Impl.Rsa.RISCV64.Keys (copy sub3 setOne seqs)
open VG.Impl.RsaKeyGen.RISCV64.Key (aZero)

/-! ## Bits -/

theorem bit01 {x : BitVec 64} (h : x.toNat ≤ 1) : x = 0#64 ∨ x = 1#64 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with e | e
  · exact .inl (BitVec.eq_of_toNat_eq (by simpa using e))
  · exact .inr (BitVec.eq_of_toNat_eq (by simpa using e))

theorem not01 {x : BitVec 64} (hx : x.toNat ≤ 1) : (x ^^^ BitVec.ofInt 64 1).toNat = 1 - x.toNat := by
  rcases bit01 hx with rfl | rfl <;> decide

theorem andNot01 {x y : BitVec 64} (hx : x.toNat ≤ 1) (hy : y.toNat ≤ 1) :
    ((x ^^^ BitVec.ofInt 64 1) &&& y).toNat = (1 - x.toNat) * y.toNat := by
  rcases bit01 hx with rfl | rfl <;> rcases bit01 hy with rfl | rfl <;> decide

theorem sel01 {x y z : BitVec 64} (hx : x.toNat ≤ 1) (hy : y.toNat ≤ 1) (hz : z.toNat ≤ 1) :
    (x ^^^ ((y ^^^ x) &&& z)).toNat = if z.toNat = 0 then x.toNat else y.toNat := by
  rcases bit01 hx with rfl | rfl <;> rcases bit01 hy with rfl | rfl <;> rcases bit01 hz with rfl | rfl <;> decide

/-! ## The slot operations -/

theorem notS_ok {s : State} {B : Addr} {Z w N d a : Nat} (h : Ws s B Z w N)
    (hd : d + 8 ≤ hdr) (hd8 : d % 8 = 0) (ha : a + 8 ≤ hdr) (ha8 : a % 8 = 0)
    (ba : slot s.mem B a ≤ 1) :
    WP isa (.block (Impl.RsaKeyGen.RISCV64.Key.notS d a)) s fun t => Ws t B Z w N ∧
      Frame B w [] [d] s.mem t.mem ∧ slot t.mem B d = 1 - slot s.mem B a ∧ Keep opRegs s t := by
  have nw := h.nowrap
  have hz := h.hdr_le
  have hk : WP isa (.block (Impl.RsaKeyGen.RISCV64.Key.notS d a)) s fun u =>
      (u.mem = s.mem.writeW (off B d) (word s.mem B a ^^^ BitVec.ofInt 64 1)) ∧ Keep [.t5] s u := by
    refine WP.keep _ ?_ (by rfl) (by rfl)
    brun [Impl.RsaKeyGen.RISCV64.Key.notS, h.s11, h.scr.st (d := d) (n := 8) (by omega_arith),
      h.scr.al8 (d := d) (by omega_arith) hd8,
      h.scr.ld (d := a) (n := 8) (by omega_arith), h.scr.al8 (d := a) (by omega_arith) ha8,
      show d < 2048 by simp only [hdr_eq] at hd; omega_arith, show a < 2048 by simp only [hdr_eq] at ha; omega_arith]
  refine WP.mono hk fun u ⟨mu, ku⟩ => ?_
  have sw := slot_write (m := s.mem) (B := B) (w := w) (d := d) (word s.mem B a ^^^ BitVec.ofInt 64 1)
    (by omega_arith)
  rw [← mu] at sw
  exact ⟨h.of_keep ku, sw.1, by rw [sw.2]; exact not01 ba, ku.mono (by decide)⟩

theorem andNotS_ok {s : State} {B : Addr} {Z w N d a b : Nat} (h : Ws s B Z w N)
    (hd : d + 8 ≤ hdr) (hd8 : d % 8 = 0) (ha : a + 8 ≤ hdr) (ha8 : a % 8 = 0)
    (hb : b + 8 ≤ hdr) (hb8 : b % 8 = 0) (ba : slot s.mem B a ≤ 1) (bb : slot s.mem B b ≤ 1) :
    WP isa (.block (Impl.RsaKeyGen.RISCV64.Key.andNotS d a b)) s fun t => Ws t B Z w N ∧
      Frame B w [] [d] s.mem t.mem ∧ slot t.mem B d = (1 - slot s.mem B a) * slot s.mem B b ∧
      Keep opRegs s t := by
  have nw := h.nowrap
  have hz := h.hdr_le
  have hk : WP isa (.block (Impl.RsaKeyGen.RISCV64.Key.andNotS d a b)) s fun u =>
      (u.mem = s.mem.writeW (off B d) ((word s.mem B a ^^^ BitVec.ofInt 64 1) &&& word s.mem B b)) ∧
        Keep [.t5, .t6] s u := by
    refine WP.keep _ ?_ (by rfl) (by rfl)
    brun [Impl.RsaKeyGen.RISCV64.Key.andNotS, h.s11, h.scr.st (d := d) (n := 8) (by omega_arith),
      h.scr.al8 (d := d) (by omega_arith) hd8,
      h.scr.ld (d := a) (n := 8) (by omega_arith), h.scr.al8 (d := a) (by omega_arith) ha8,
      h.scr.ld (d := b) (n := 8) (by omega_arith), h.scr.al8 (d := b) (by omega_arith) hb8,
      show d < 2048 by simp only [hdr_eq] at hd; omega_arith, show a < 2048 by simp only [hdr_eq] at ha; omega_arith,
      show b < 2048 by simp only [hdr_eq] at hb; omega_arith]
  refine WP.mono hk fun u ⟨mu, ku⟩ => ?_
  have sw := slot_write (m := s.mem) (B := B) (w := w) (d := d)
    ((word s.mem B a ^^^ BitVec.ofInt 64 1) &&& word s.mem B b) (by omega_arith)
  rw [← mu] at sw
  exact ⟨h.of_keep ku, sw.1, by rw [sw.2]; exact andNot01 ba bb, ku.mono (by decide)⟩

/-- `d := c ? b : a`, all three slots bits. -/
theorem selS_ok {s : State} {B : Addr} {Z w N d a b c : Nat} (h : Ws s B Z w N)
    (hd : d + 8 ≤ hdr) (hd8 : d % 8 = 0) (ha : a + 8 ≤ hdr) (ha8 : a % 8 = 0)
    (hb : b + 8 ≤ hdr) (hb8 : b % 8 = 0) (hc : c + 8 ≤ hdr) (hc8 : c % 8 = 0)
    (ba : slot s.mem B a ≤ 1) (bb : slot s.mem B b ≤ 1) (bc : slot s.mem B c ≤ 1) :
    WP isa (.block (Impl.RsaKeyGen.RISCV64.Key.selS d a b c)) s fun t => Ws t B Z w N ∧
      Frame B w [] [d] s.mem t.mem ∧
      slot t.mem B d = (if slot s.mem B c = 0 then slot s.mem B a else slot s.mem B b) ∧
      Keep opRegs s t := by
  have nw := h.nowrap
  have hz := h.hdr_le
  have hk : WP isa (.block (Impl.RsaKeyGen.RISCV64.Key.selS d a b c)) s fun u =>
      (u.mem = s.mem.writeW (off B d)
        (word s.mem B a ^^^ ((word s.mem B b ^^^ word s.mem B a) &&& word s.mem B c))) ∧
        Keep [.t4, .t5, .t6] s u := by
    refine WP.keep _ ?_ (by rfl) (by rfl)
    brun [Impl.RsaKeyGen.RISCV64.Key.selS, h.s11, h.scr.st (d := d) (n := 8) (by omega_arith),
      h.scr.al8 (d := d) (by omega_arith) hd8,
      h.scr.ld (d := a) (n := 8) (by omega_arith), h.scr.al8 (d := a) (by omega_arith) ha8,
      h.scr.ld (d := b) (n := 8) (by omega_arith), h.scr.al8 (d := b) (by omega_arith) hb8,
      h.scr.ld (d := c) (n := 8) (by omega_arith), h.scr.al8 (d := c) (by omega_arith) hc8,
      show d < 2048 by simp only [hdr_eq] at hd; omega_arith, show a < 2048 by simp only [hdr_eq] at ha; omega_arith,
      show b < 2048 by simp only [hdr_eq] at hb; omega_arith, show c < 2048 by simp only [hdr_eq] at hc; omega_arith]
  refine WP.mono hk fun u ⟨mu, ku⟩ => ?_
  have sw := slot_write (m := s.mem) (B := B) (w := w) (d := d)
    (word s.mem B a ^^^ ((word s.mem B b ^^^ word s.mem B a) &&& word s.mem B c)) (by omega_arith)
  rw [← mu] at sw
  exact ⟨h.of_keep ku, sw.1, by rw [sw.2]; exact sel01 ba bb bc, ku.mono (by decide)⟩

/-! ## The low word -/

theorem exec_li_small {s : State} {d : Reg} {x : Nat} (hx : x < 2048) :
    exec (.li d (x : Int)) s = some (s.write d (BitVec.ofNat 64 x)) := by
  rw [exec_li (by simp only [imm12]; omega_using [hx])]
  congr 2

/-- The low word of `[j]` := `x` (a small constant). -/
theorem setLow_ok {s : State} {B : Addr} {Z w N j x : Nat} (h : Ws s B Z w N) (hj : j < N) (hN : N ≤ 2048)
    (hx : x < 2048) :
    WP isa (.block (Impl.RsaKeyGen.RISCV64.Key.setLow j (x : Int))) s fun t => Ws t B Z w N ∧
      Frame B w [j] [] s.mem t.mem ∧ num t.mem B w j = x + 2 ^ 64 * (num s.mem B w j / 2 ^ 64) ∧
      Keep opRegs s t := by
  have fit := h.arr_fit hj
  have nw := h.nowrap
  have hS : S w = 8 * (w + 2) := rfl
  refine WP.mono (low_ok h hj hN (f := fun _ => BitVec.ofNat 64 x) fun s₀ e0 em ew er => ?_)
    fun t ⟨a, b, c, d⟩ => ⟨a, b, by rw [c, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [hx])], d⟩
  refine WP.keep _ ?_ (by rfl) (by rfl)
  brun [e0, em, exec_li_small (d := .t5) hx, (h.scr.congr ew).st (d := arr w j) (n := 8) (by omega_arith),
    (h.scr.congr ew).al8 (d := arr w j) (by omega_arith) (arr_al _ _)]

/-! ## The product -/

/-- `[o] := [a] [b] mod 2^(64 w)`; the words past `w` of `[o]` are kept (`Outside`). -/
theorem mulTo_ok {s : State} {B : Addr} {Z w N o a b : Nat} (h : Ws s B Z w N)
    (ho : o < N) (ha : a < N) (hb : b < N) (hN : N ≤ 2048) (hz : aZero < N)
    (hoa : o ≠ a) (hob : o ≠ b) (hoz : o ≠ aZero) (hz0 : num s.mem B w aZero = 0) :
    WP isa (Impl.RsaKeyGen.RISCV64.Key.mulTo o a b) s fun t => Ws t B Z w N ∧
      Frame B w [o] [] s.mem t.mem ∧ Outside B (arr w o) (8 * w) s.mem t.mem ∧
      num t.mem B w o = num s.mem B w a * num s.mem B w b % 2 ^ (64 * w) ∧ Keep mulRegs s t := by
  have fa := h.fit64 ha
  have fb := h.fit64 hb
  rw [Impl.RsaKeyGen.RISCV64.Key.mulTo, WP.seq_iff]
  refine WP.mono (copy_ok h ho hz hN hoz) fun u ⟨wu, fu, vu, ku, ou⟩ => ?_
  have ea : num u.mem B w a = num s.mem B w a :=
    fu.num (fun _ hk => by rw [List.mem_singleton.mp hk]; exact hoa) (by simp) fa
  have eb : num u.mem B w b = num s.mem B w b :=
    fu.num (fun _ hk => by rw [List.mem_singleton.mp hk]; exact hob) (by simp) fb
  refine WP.mono (mulLow_ok wu ho ha hb hN hoa hob (by rw [vu, hz0])) fun t ⟨wt, ft, ot, vt, kt⟩ => ?_
  exact ⟨wt, fu.trans ft |>.mono (by simp) (by simp), ou.trans ot, by rw [vt, ea, eb],
    Keep.trans' (ku.mono (by decide)) kt⟩

/-! ## The inverse -/

/-- The arrays `invOf` writes: the batched inverse's input arrays and the ones it writes. -/
abbrev invOfArrs : List Nat := 0 :: 8 :: VG.Proof.Rsa.RISCV64.InvBatch.invArrs

/-- The registers `invOf` changes. -/
abbrev invOfRegs : List Reg := .s8 :: VG.Proof.Rsa.RISCV64.InvBatch.invRegs

private theorem saveInverseRA_ok {s : State} {B : Addr} {Z w N : Nat} (h : Ws s B Z w N) :
    WP isa (.block [.store .d .ra .s11 96]) s fun a =>
      a.mem = s.mem.writeW (off B 96) (s.gpr .ra) ∧ Keep [] s a := by
  have hz := h.hdr_le
  simp only [hdr_eq] at hz
  refine WP.keep [] ?_ (by rfl) (by rfl)
  brun [h.s11, h.scr.st (d := 96) (n := 8) (by omega_using [hz]),
    h.scr.al8 (d := 96) (by omega_using [hz]) (by decide)]

/-- The inverse's arithmetic is unchanged by the internal call. Only its
existing arrays and the link-save words at bytes 96 and 104 can change. -/
private theorem inverseCall_ok [InvLaw] {s : State} {B : Addr} {Z w N n x m : Nat}
    (h : VG.Proof.Rsa.RISCV64.InvBatch.Ctx s B Z w N n) (hN : N ≤ 256)
    (hx : num s.mem B w 0 = x) (hxn : x < 2 ^ (32 * n))
    (hm : num s.mem B w 8 = m) (hmn : m < 2 ^ (32 * n)) (hodd : m % 2 = 1) :
    WP isa Impl.RsaKeyGen.RISCV64.Key.inverseCall s fun t => Ws t B Z w N ∧
      Frame B w VG.Proof.Rsa.RISCV64.InvBatch.invArrs [96, 104] s.mem t.mem ∧
      Keep VG.Proof.Rsa.RISCV64.InvBatch.invRegs s t ∧
      (1 < m → num t.mem B w 1 = Nat.gcd x m ∧
        (m : Int) ∣ (num t.mem B w 3 : Int) * x - num t.mem B w 1 ∧ num t.mem B w 3 < m) := by
  unfold Impl.RsaKeyGen.RISCV64.Key.inverseCall
  refine WP.seq (WP.mono (saveInverseRA_ok h.ws) fun a ⟨ma, ka⟩ => ?_)
  have fs := slot_write (m := s.mem) (B := B) (w := w) (d := 96) (s.gpr .ra) (by decide)
  rw [← ma] at fs
  have ha := h.of_keep' ka
  have kc : Keep linkRegs a a.callEntry :=
    ⟨fun r hr => State.callEntry_gpr a hr, State.callEntry_rd a, State.callEntry_wr a⟩
  have hc := ha.of_keep' kc
  have xa : num a.callEntry.mem B w 0 = x := by
    rw [State.callEntry_mem, fs.1.num (j := 0) (by simp) (by decide)
      (h.ws.fit64 (by omega_using [h.room]))]
    exact hx
  have mm : num a.callEntry.mem B w 8 = m := by
    rw [State.callEntry_mem, fs.1.num (j := 8) (by simp) (by decide)
      (h.ws.fit64 (by omega_using [h.room]))]
    exact hm
  obtain ⟨trace, u, eu, wu, fu, ku, vu⟩ := InvLaw.inverse_ok hc hN xa hxn mm hmn hodd
  have ret : isa.ret a.callEntry u = some u := by
    simp only [isa, VG.RISCV64.ret, ku.gpr (r := .ra) (by decide), ite_true]
  refine WP.seq (show WP isa (.call "vg_rsa_keygen_inverse" Impl.Rsa.RISCV64.InvBatch.inverse) a _ from
    ⟨_, u, Exec.call (call_callEntry a) eu ret, ?_⟩)
  have saved : word u.mem B 96 = s.gpr .ra := by
    apply BitVec.eq_of_toNat_eq
    change slot u.mem B 96 = (s.gpr .ra).toNat
    rw [fu.slot (by decide) (by decide), State.callEntry_mem, fs.2]
  have load : WP isa (.block [.load .d .ra .s11 96]) u fun z =>
      (z.gpr .ra = word u.mem B 96 ∧ z.mem = u.mem) ∧ Keep [.ra] u z := by
    have hz := wu.hdr_le
    simp only [hdr_eq] at hz
    refine WP.keep [.ra] ?_ (by rfl) (by rfl)
    brun [wu.s11, wu.scr.ld (d := 96) (n := 8) (by omega_using [hz]),
      wu.scr.al8 (d := 96) (by omega_using [hz]) (by decide)]
  refine WP.mono load fun z ⟨⟨zr, zm⟩, kz⟩ => ?_
  have links : ∀ r, r ≠ .ra → r ∉ VG.Proof.Rsa.RISCV64.InvBatch.invRegs → r ∉ linkRegs := by
    intro r hr hc
    revert hr hc
    cases r <;> decide
  have keep : Keep VG.Proof.Rsa.RISCV64.InvBatch.invRegs s z := by
    refine ⟨fun r hr => ?_, kz.2.1.trans (ku.2.1.trans ((State.callEntry_rd a).trans ka.2.1)),
      kz.2.2.trans (ku.2.2.trans ((State.callEntry_wr a).trans ka.2.2))⟩
    by_cases he : r = .ra
    · subst r
      exact zr.trans saved
    · rw [kz.gpr (by simpa using he), ku.gpr hr, State.callEntry_gpr a (links r he hr), ka.gpr (by simp)]
  refine ⟨wu.of_keep kz, ?_, keep, ?_⟩
  · rw [State.callEntry_mem] at fu
    rw [zm]
    exact (fs.1.mono (by simp) (by simp)).trans (fu.mono (by simp) (by simp))
  · rw [zm]
    exact vu

/-- `invOf a m k`: with `k` setting `s8 := n` (the digit count) from registers the copies
keep (`hk`), for `[a]` and an odd `[m]` below `2^(32 n)`, `gcd([a], [m])` in array 1 and,
for `[m] > 1`, the inverse in array 3. `a` and `m` are past the inverse's arrays. -/
theorem invOf_ok [InvLaw] {s : State} {B : Addr} {Z w N a m n : Nat} {k : List Instr}
    (h : Ws s B Z w N) (hN15 : 15 ≤ N) (hN : N ≤ 256) (hw : 4 ≤ w) (ha : a < N) (hm : m < N)
    (ha15 : 15 ≤ a) (hm15 : 15 ≤ m) (hn1 : 1 ≤ n) (hnw : n ≤ 2 * w)
    (hk : ∀ u : State, (∀ r ∉ opRegs, u.gpr r = s.gpr r) →
      WP isa (.block k) u fun v => (v.gpr .s8 = BitVec.ofNat 64 n ∧ v.mem = u.mem) ∧ Keep [.s8] u v)
    (hxn : num s.mem B w a < 2 ^ (32 * n)) (hmn : num s.mem B w m < 2 ^ (32 * n))
    (hodd : num s.mem B w m % 2 = 1) :
    WP isa (Impl.RsaKeyGen.RISCV64.Key.invOf a m k) s fun t => Ws t B Z w N ∧
      Frame B w invOfArrs [96, 104] s.mem t.mem ∧ Keep invOfRegs s t ∧
      (1 < num s.mem B w m →
        num t.mem B w 1 = Nat.gcd (num s.mem B w a) (num s.mem B w m) ∧
        (num s.mem B w m : Int) ∣ (num t.mem B w 3 : Int) * num s.mem B w a - num t.mem B w 1 ∧
        num t.mem B w 3 < num s.mem B w m) := by
  have fit : ∀ j < N, arr w j + S w ≤ 2 ^ 64 := fun j hj => h.fit64 hj
  have h0 : 0 < N := by omega_using [hN15]
  have h8 : 8 < N := by omega_using [hN15]
  have hN' : N ≤ 2048 := by omega_using [hN]
  have ha0 : a ≠ 0 := by omega_using [ha15]
  have hm8 : m ≠ 8 := by omega_using [hm15]
  have hm0 : m ≠ 0 := by omega_using [hm15]
  have e : Impl.RsaKeyGen.RISCV64.Key.invOf a m k =
      seqs [copy VG.Impl.Rsa.RISCV64.InvBatch.aX a, copy VG.Impl.Rsa.RISCV64.InvBatch.aMin m, .block k,
        Impl.RsaKeyGen.RISCV64.Key.inverseCall] := rfl
  rw [e, wp_seqs_cons (List.cons_ne_nil _ _)]
  refine WP.mono (copy_ok h h0 ha hN' (Ne.symm ha0)) fun t1 ⟨w1, f1, v1, k1, _⟩ => ?_
  rw [wp_seqs_cons (List.cons_ne_nil _ _)]
  refine WP.mono (copy_ok w1 h8 hm hN' (Ne.symm hm8)) fun t2 ⟨w2, f2, v2, k2, _⟩ => ?_
  have m1 : num t1.mem B w m = num s.mem B w m :=
    f1.num (j := m) (fun _ hk => by rw [List.mem_singleton.mp hk]; exact Ne.symm hm0) (by simp) (fit m hm)
  have a2 : num t2.mem B w VG.Impl.Rsa.RISCV64.InvBatch.aX = num s.mem B w a := by
    rw [f2.num (j := VG.Impl.Rsa.RISCV64.InvBatch.aX) (fun _ hk => by rw [List.mem_singleton.mp hk]; decide)
      (by simp) (fit 0 h0), v1]
  have K2 : Keep opRegs s t2 := Keep.trans' k1 k2 |>.mono (by decide)
  rw [wp_seqs_cons (List.cons_ne_nil _ _)]
  refine WP.mono (hk t2 fun r hr => K2.gpr hr) fun t3 ⟨⟨c3, m3⟩, k3⟩ => ?_
  have w3 := w2.of_keep k3
  have ctx : VG.Proof.Rsa.RISCV64.InvBatch.Ctx t3 B Z w N n := ⟨w3, c3, hn1, hnw, hN15, hw⟩
  have x3 : num t3.mem B w VG.Impl.Rsa.RISCV64.InvBatch.aX = num s.mem B w a := by rw [m3, a2]
  have mm3 : num t3.mem B w VG.Impl.Rsa.RISCV64.InvBatch.aMin = num s.mem B w m := by
    rw [m3, v2, m1]
  simp only [seqs]
  refine WP.mono (inverseCall_ok ctx hN x3 hxn mm3 hmn hodd) fun t ⟨wt, ft, kt, vt⟩ => ?_
  rw [m3] at ft
  refine ⟨wt, ((f1.mono (by decide) (by simp)).trans (f2.mono (by decide) (by simp))).trans
      (ft.mono (by decide) (by simp)),
    Keep.trans' (Keep.trans' (K2.mono (by decide)) (k3.mono (by decide))) (kt.mono (by decide)), vt⟩

end VG.Proof.Rsa.RISCV64.Keys

end

/-!
# `vg_rsa_keygen_key` on RISC-V: the body's state, the set-up, the reads and the constants

`St s0 used s`: `CB`, the working space in `w = wOf s0` with `nArr` arrays,
and the arrays not in `used` still zero. `St.step` carries it through a step
writing arrays and slots. `setup_ok` establishes it, `loads_ok` reads `p`,
`q` and `e`, and `consts_ok` writes the constants (`Consts`). `nP_ok`,
`nTwo_ok` and `nW_ok` are `invOf`'s counts.
-/

@[expose] public section

namespace VG.Proof.RsaKeyGen.RISCV64.Key

open VG VG.RISCV64 VG.RISCV64.RegUpd VG.Proof.Mont VG.Proof.Bignum.RISCV64 VG.Proof.Rsa.RISCV64.Keys
open VG.Impl.Rsa.RISCV64.Keys (seqs ptr setOne half load zeroArrays setW)
open VG.Impl.RsaKeyGen.RISCV64.Key (nArr setup loads consts setLow aOne aTwo aThree aC aC33 aTop aP0 aQ0 aE
  nP nTwo nW cnt8)

/-! ## The body's state -/

/-- The inputs' bytes, as read. -/
abbrev pB (s0 : State) : List Byte := Spec.Rsa.bytesAt s0.mem (s0.gpr .a4) (pLen s0)
abbrev qB (s0 : State) : List Byte := Spec.Rsa.bytesAt s0.mem (s0.gpr .a6) (pLen s0)
abbrev eB (s0 : State) : List Byte := Spec.Rsa.bytesAt s0.mem (stackArg s0 6) (stackArg s0 7).toNat

/-- The body's state: `CB`, the working space in `w = wOf s0` with `nArr` arrays, and the
arrays not in `used` still zero (over their `w + 2` words). -/
structure St (s0 : State) (used : List Nat) (s : State) : Prop where
  cb : CB s0 s0.mem s
  ws : Ws s (bOf s0) (zOf s0) (wOf s0) nArr
  free : ∀ j < nArr, j ∉ used → wordsVal s.mem (bOf s0) (arr (wOf s0) j) (wOf s0 + 2) = 0

theorem St.fit {s0 s : State} {used : List Nat} (h : St s0 used s) {j : Nat} (hj : j < nArr) :
    arr (wOf s0) j + S (wOf s0) ≤ 2 ^ 64 :=
  h.ws.fit64 hj

/-- A free array is zero. -/
theorem St.zero {s0 s : State} {used : List Nat} (h : St s0 used s) {j : Nat} (hj : j < nArr)
    (hu : j ∉ used) : num s.mem (bOf s0) (wOf s0) j = 0 :=
  wordsVal_zero_part (a := 0) (h.free j hj hu) (by omega_using [])

/-- A step writing arrays `js` and slots `ds` (from 96 on, below `hdr`) and keeping
`cbRegs`. -/
theorem St.step {s0 s t : State} {used js ds : List Nat} (h : St s0 used s)
    (ws : Ws t (bOf s0) (zOf s0) (wOf s0) nArr)
    (f : VG.Proof.Rsa.RISCV64.Keys.Frame (bOf s0) (wOf s0) js ds s.mem t.mem) (hjs : ∀ j ∈ js, j < nArr)
    (hds : ∀ d ∈ ds, 96 ≤ d ∧ d + 8 ≤ hdr) {rs : List Reg} (k : Keep rs s t)
    (hr : ∀ r ∈ cbRegs, r ∉ rs := by decide) : St s0 (js ++ used) t := by
  have hz := h.ws.hdr_le
  refine ⟨h.cb.of_frame f (fun j hj => Nat.le_trans (arr_end (hjs j hj)) h.ws.fits) hds hz k hr, ws,
    fun j hj hu => ?_⟩
  obtain hu1 : j ∉ js := fun e => hu (List.mem_append_left _ e)
  obtain hu2 : j ∉ used := fun e => hu (List.mem_append_right _ e)
  rw [f.full (j := j) (fun k hk e => hu1 (e ▸ hk)) (fun d hd => (hds d hd).2) (h.fit hj)]
  exact h.free j hj hu2

/-- `St` through a step that changes only registers. -/
theorem St.regs {s0 s t : State} {used : List Nat} (h : St s0 used s) {rs : List Reg} (k : Keep rs s t)
    (hm : t.mem = s.mem) (hr : ∀ r ∈ cbRegs, r ∉ rs := by decide) (h9 : .s9 ∉ rs := by decide)
    (h10 : .s10 ∉ rs := by decide) (h11 : .s11 ∉ rs := by decide) : St s0 used t :=
  ⟨h.cb.of_keep k hm hr, h.ws.of_keep k h9 h10 h11, fun j hj hu => by rw [hm]; exact h.free j hj hu⟩

/-! ## The set-up -/

theorem pLen_ofNat {s0 : State} {s : State} (c : CB s0 s0.mem s) :
    s.gpr .a1 = BitVec.ofNat 64 (pLen s0) := by
  rw [c.a1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem setup_ok {s0 s : State} (h : PreC s0) (c : CB s0 s0.mem s) (ha7 : EArgs s0 s) :
    WP isa setup s fun t => St s0 [] t ∧ EArgs s0 t := by
  have ⟨f1, w1, w2⟩ := h.fits
  have hp := h.p512
  have hz := h.zk
  rw [setup, WP.seq_iff, WP.block_append_iff]
  obtain hb : WP isa (.block [.shift .sll .d .t6 .a1 1]) s fun u =>
      (u.gpr .t6 = BitVec.ofNat 64 (2 * pLen s0) ∧ u.mem = s.mem) ∧ Keep [.t6] s u := by
    refine WP.keep _ ?_ (by rfl) (by rfl)
    brun [pLen_ofNat c, shl1_ofNat _ (show 2 * pLen s0 < 2 ^ 64 by simp only [pLen] at hp ⊢; omega_arith)]
  refine WP.mono hb fun u ⟨⟨u6, um⟩, ku⟩ => ?_
  obtain cu := c.of_keep ku um
  refine WP.mono (setW_ok (k := 2 * pLen s0) u6 (by simp only [pLen] at hp ⊢; omega_arith))
    fun v ⟨⟨v9, v10, vm⟩, kv⟩ => ?_
  obtain cv := cu.of_keep kv vm
  obtain wv : Ws v (bOf s0) (zOf s0) (wOf s0) nArr :=
    ⟨Scr.of_mem (by rw [cv.wr]; exact h.sR_wr) h.ws h.al, f1, by omega_arith, by omega_arith, v9, v10, cv.s11⟩
  refine WP.mono (zeroArrays_ok wv (by decide) (by decide) (by decide)) fun t ⟨wt, ft, zt, kt⟩ => ?_
  refine ⟨⟨cv.of_frame ft (fun j hj => Nat.le_trans (arr_end (List.mem_range.mp hj)) f1) (by simp)
    wv.hdr_le kt, wt, fun j hj _ => zt j hj⟩, ?_⟩
  exact ⟨by rw [kt.gpr (by decide), kv.gpr (by decide), ku.gpr (by decide), ha7.1],
    by rw [kt.gpr (by decide), kv.gpr (by decide), ku.gpr (by decide), ha7.2]⟩

/-! ## The reads -/

theorem PreC.pR_wr {s : State} (h : PreC s) : pR s ∈ s.wr := by rw [h.hwr]; simp
theorem PreC.qR_wr {s : State} (h : PreC s) : qR s ∈ s.wr := by rw [h.hwr]; simp
theorem PreC.eR_rd {s : State} (h : PreC s) : eR s ∈ s.rd := by rw [h.hrd]; simp

theorem inRegions_left {rs ws : List Region} {a : Addr} {n : Nat} (h : InRegions rs a n) :
    InRegions (rs ++ ws) a n :=
  let ⟨r, hr, hc⟩ := h; ⟨r, List.mem_append_left _ hr, hc⟩

theorem inRegions_right {rs ws : List Region} {a : Addr} {n : Nat} (h : InRegions ws a n) :
    InRegions (rs ++ ws) a n :=
  let ⟨r, hr, hc⟩ := h; ⟨r, List.mem_append_right _ hr, hc⟩

/-- One read: the `L` bytes of an input region at `P` into a free array `j`. -/
theorem ld1_ok {s0 t : State} {used : List Nat} (c : St s0 used t)
    {j : Nat} (hj : j < nArr) (hju : j ∉ used) {P : Addr} {L : Nat} {src len : Reg} (hl1 : len ≠ .t1)
    (hr : ∀ i < L, InRegions (s0.rd ++ s0.wr) (off P i) 1)
    (hd : (⟨P, L⟩ : Region).Disjoint (sR s0)) (hL64 : L ≤ 2 ^ 64)
    (hs : t.gpr src = P) (hl : t.gpr len = BitVec.ofNat 64 L) (hL : 1 ≤ L) (hLw : L ≤ 8 * wOf s0) :
    WP isa (load j src len) t fun u => St s0 (j :: used) u ∧
      VG.Proof.Rsa.RISCV64.Keys.Frame (bOf s0) (wOf s0) [j] [] t.mem u.mem ∧
      num u.mem (bOf s0) (wOf s0) j = Spec.Rsa.os2ip (Spec.Rsa.bytesAt s0.mem P L) ∧
      u.gpr .a7 = t.gpr .a7 ∧ u.gpr .s8 = t.gpr .s8 := by
  refine WP.mono (load_ok c.ws hj (by decide) hl1 hs hl hL hLw
    (fun i hi => by rw [c.cb.rd, c.cb.wr]; exact hr i hi) (bytes_sep hd hL64) (c.zero hj hju))
    fun u ⟨wu, fu, vu, ku, _⟩ => ?_
  refine ⟨c.step wu fu (by simpa using hj) (by simp) ku, fu, ?_, ku.gpr (by decide), ku.gpr (by decide)⟩
  rw [vu, c.cb.bytes hd hL64]

/-- After the reads: `[aP0] = p`, `[aQ0] = q`, `[aE] = e`. -/
theorem loads_ok {s0 s : State} (h : PreC s0) (c : St s0 [] s) (ha7 : EArgs s0 s) :
    WP isa loads s fun t => St s0 [aE, aQ0, aP0] t ∧
      num t.mem (bOf s0) (wOf s0) aP0 = Spec.Rsa.os2ip (pB s0) ∧
      num t.mem (bOf s0) (wOf s0) aQ0 = Spec.Rsa.os2ip (qB s0) ∧
      num t.mem (bOf s0) (wOf s0) aE = Spec.Rsa.os2ip (eB s0) := by
  have hp := h.p32
  have hp2 := h.p512
  have he1 := h.e1
  have he2 := h.e2
  have hw : 4 * wOf s0 = (s0.gpr .a5).toNat := h.wOf_eq
  have hpl : pLen s0 = (s0.gpr .a5).toNat := rfl
  have ⟨_, w8, _⟩ := h.fits
  have wpq : (s0.gpr .a4).toNat + pLen s0 ≤ 2 ^ 64 := h.wp
  obtain wq : (s0.gpr .a6).toNat + pLen s0 ≤ 2 ^ 64 := by have := h.wq; rw [h.hq] at this; exact this
  obtain qR' : (⟨s0.gpr .a6, pLen s0⟩ : Region) = qR s0 := by simp only [qR, pLen, h.hq]
  unfold loads
  rw [wp_seqs_cons (List.cons_ne_nil _ _)]
  refine WP.mono (ld1_ok c (j := aP0) (by decide) (by simp) (by decide)
    (fun i hi => inRegions_right (bytes_in h.pR_wr (by omega_arith) i hi)) h.ps (by omega_arith)
    c.cb.s2 (pLen_ofNat c.cb) (by omega_arith) (by omega_arith)) fun t1 ⟨c1, f1, v1, r1, e1⟩ => ?_
  rw [wp_seqs_cons (List.cons_ne_nil _ _)]
  refine WP.mono (ld1_ok c1 (j := aQ0) (by decide) (by simp [aP0, aQ0]) (by decide)
    (fun i hi => inRegions_right (bytes_in (by rw [qR']; exact h.qR_wr) (by omega_arith) i hi))
    (by rw [qR']; exact h.qs) (by omega_arith)
    c1.cb.s3 (pLen_ofNat c1.cb) (by omega_arith) (by omega_arith)) fun t2 ⟨c2, f2, v2, r2, e2⟩ => ?_
  simp only [seqs]
  refine WP.mono (ld1_ok c2 (j := aE) (by decide) (by simp [aP0, aQ0, aE]) (by decide)
    (fun i hi => inRegions_left (bytes_in h.eR_rd (by have := h.we; omega_arith) i hi)) h.es
    (by have := h.we; omega_arith) (by rw [e2, e1, ha7.2]) (by rw [r2, r1, ha7.1, BitVec.ofNat_toNat, BitVec.setWidth_eq])
    he1 (by omega_arith)) fun t ⟨c3, f3, v3, _⟩ => ?_
  refine ⟨c3, ?_, ?_, v3⟩
  · rw [f3.num (by simp [aP0, aE]) (by simp) (c2.fit (by decide)),
      f2.num (by simp [aP0, aQ0]) (by simp) (c1.fit (by decide)), v1]
  · rw [f3.num (by simp [aQ0, aE]) (by simp) (c2.fit (by decide)), v2]

/-! ## The constants -/

/-- The arrays the constants write. -/
abbrev constArrs : List Nat := [aOne, aTwo, aThree, aC, aC33, aTop]

/-- The constants: `[aOne] = 1`, `[aTwo] = 2`, `[aThree] = 3`, `[aC] = 2^(8 p_len) + 1`,
`[aC33] = 2^33`, `[aTop] = 2^(64 w - 1)`. -/
structure Consts (s0 : State) (m : Mem) : Prop where
  one : num m (bOf s0) (wOf s0) aOne = 1
  two : num m (bOf s0) (wOf s0) aTwo = 2
  three : num m (bOf s0) (wOf s0) aThree = 3
  c : num m (bOf s0) (wOf s0) aC = 2 ^ (8 * pLen s0) + 1
  c33 : num m (bOf s0) (wOf s0) aC33 = 2 ^ 33
  top : num m (bOf s0) (wOf s0) aTop = 2 ^ (64 * wOf s0 - 1)

/-- The word `L / 8` of an array holding 1 := 1: `1 + 2^(8 L)`. -/
theorem cHigh_ok {s : State} {B : Addr} {Z w N j L : Nat} (h : Ws s B Z w N) (hj : j < N) (hN : N ≤ 2048)
    (hl : s.gpr .a1 = BitVec.ofNat 64 L) (hL8 : L % 8 = 0) (hLw : L / 8 < w) (hL0 : 0 < L)
    (hv : num s.mem B w j = 1) :
    WP isa (.block (ptr .t0 j ++ ([.add .t0 .t0 .a1, .li .t5 1, .store .d .t5 .t0 0] : List Instr))) s
      fun t => Ws t B Z w N ∧ VG.Proof.Rsa.RISCV64.Keys.Frame B w [j] [] s.mem t.mem ∧ num t.mem B w j = 2 ^ (8 * L) + 1 ∧
        Keep opRegs s t := by
  obtain fit := h.arr_fit hj
  have nw := h.nowrap
  have hS : S w = 8 * (w + 2) := rfl
  have hle := h.wle
  refine ptr_ok h (by decide) (by decide) (show j < 2048 by omega_arith) ?_
  obtain hb : WP isa (.block [.add .t0 .t0 .a1, .li .t5 1, .store .d .t5 .t0 0]) (s.write .t0 (off B (arr w j)))
      fun u => (u.mem = s.mem.writeW (off B (arr w j + 8 * (L / 8))) (BitVec.ofNat 64 1)) ∧
        Keep [.t0, .t5] (s.write .t0 (off B (arr w j))) u := by
    refine WP.keep _ ?_ (by rfl) (by rfl)
    obtain e : off B (arr w j) + BitVec.ofNat 64 L = off B (arr w j + 8 * (L / 8)) := by
      rw [off_add, show arr w j + L = arr w j + 8 * (L / 8) by omega_using [hL8]]
    brun [hl, e, keys_exec_li_one, h.scr.st (d := arr w j + 8 * (L / 8)) (n := 8) (by omega_arith),
      h.scr.al8 (d := arr w j + 8 * (L / 8)) (by omega_arith) (by have := arr_al w j; omega_arith)]
  refine WP.mono hb fun u ⟨um, ku⟩ => ?_
  obtain k₁ : Keep opRegs s u := ((Keep.write _ _ _).trans ku).mono (by decide)
  obtain o := writeW_outside s.mem B (d := arr w j + 8 * (L / 8)) (BitVec.ofNat 64 1) (by omega_arith)
  refine ⟨h.of_keep k₁, ?_, ?_, k₁⟩
  · rw [um]
    exact Frame.of_arr (d := 8 * (L / 8)) o (by omega_arith) (by simp)
  · -- The old number: 1 in the low `L / 8` words, 0 above.
    have hv' : wordsVal s.mem B (arr w j) w = 1 := hv
    obtain split := wordsVal_append s.mem B (d := arr w j) (a := L / 8) (b := w - L / 8)
    rw [show L / 8 + (w - L / 8) = w by omega_using [hLw], hv'] at split
    obtain split2 := wordsVal_append s.mem B (d := arr w j + 8 * (L / 8)) (a := 1) (b := w - L / 8 - 1)
    rw [show 1 + (w - L / 8 - 1) = w - L / 8 by omega_using [hLw]] at split2
    obtain hp : 2 ≤ 2 ^ (64 * (L / 8)) := by
      have : 1 ≤ 64 * (L / 8) := by omega_using [hL8, hL0]
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (64 * (L / 8)) := Nat.pow_le_pow_right (by decide) this
    obtain lo : wordsVal s.mem B (arr w j) (L / 8) = 1 := by
      rcases Nat.eq_zero_or_pos (wordsVal s.mem B (arr w j + 8 * (L / 8)) (w - L / 8)) with e | e
      · rw [e] at split; omega_using [split]
      · have : 2 ^ (64 * (L / 8)) ≤ 2 ^ (64 * (L / 8)) * wordsVal s.mem B (arr w j + 8 * (L / 8)) (w - L / 8) :=
          Nat.le_mul_of_pos_right _ e
        omega_using [split, hp, this]
    obtain hi : wordsVal s.mem B (arr w j + 8 * (L / 8)) (w - L / 8) = 0 := by
      rw [lo] at split
      rcases Nat.eq_zero_or_pos (wordsVal s.mem B (arr w j + 8 * (L / 8)) (w - L / 8)) with e | e
      · exact e
      · have : 2 ^ (64 * (L / 8)) ≤ 2 ^ (64 * (L / 8)) * wordsVal s.mem B (arr w j + 8 * (L / 8)) (w - L / 8) :=
          Nat.le_mul_of_pos_right _ e
        omega_using [split, hp, this]
    obtain hi2 : wordsVal s.mem B (arr w j + 8 * (L / 8) + 8 * 1) (w - L / 8 - 1) = 0 := by
      rw [hi] at split2
      have := Nat.two_pow_pos (64 * 1)
      exact (Nat.mul_eq_zero.mp (show 2 ^ (64 * 1) *
        wordsVal s.mem B (arr w j + 8 * (L / 8) + 8 * 1) (w - L / 8 - 1) = 0 by omega_using [split2])).resolve_left (by omega_using [])
    show wordsVal u.mem B (arr w j) w = _
    rw [um, wordsVal_write_mid s.mem B hLw _ (by omega_arith), lo, show arr w j + 8 * (L / 8) + 8 =
      arr w j + 8 * (L / 8) + 8 * 1 by omega_using [], show w - L / 8 - 1 = w - L / 8 - 1 from rfl, hi2]
    simp only [BitVec.toNat_ofNat, Nat.mul_zero, Nat.add_zero]
    rw [show 8 * L = 64 * (L / 8) by omega_using [hL8]]
    omega_using []

/-- `[aC33] := 2^33` and `t4 := 1`, on the zero array. -/
theorem c33_ok {s : State} {B : Addr} {Z w N : Nat} (h : Ws s B Z w N) (hN : aC33 < N) (hN' : N ≤ 2048)
    (hz : num s.mem B w aC33 = 0) :
    WP isa (.block (ptr .t0 aC33 ++
      ([.li .t5 1, .shift .sll .d .t5 .t5 33, .store .d .t5 .t0 0, .li .t4 1] : List Instr)))
      s fun t => Ws t B Z w N ∧ VG.Proof.Rsa.RISCV64.Keys.Frame B w [aC33] [] s.mem t.mem ∧ num t.mem B w aC33 = 2 ^ 33 ∧
        t.gpr .t4 = 1#64 ∧ Keep opRegs s t := by
  rw [show ptr .t0 aC33 ++ ([.li .t5 1, .shift .sll .d .t5 .t5 33, .store .d .t5 .t0 0, .li .t4 1] : List Instr) =
    (ptr .t0 aC33 ++ ([.li .t5 1, .shift .sll .d .t5 .t5 33, .store .d .t5 .t0 0] : List Instr)) ++
      ([.li .t4 1] : List Instr) by simp,
    WP.block_append_iff]
  obtain fit := h.arr_fit hN
  have hS : S w = 8 * (w + 2) := rfl
  refine WP.mono (low_ok h hN hN' (f := fun _ => BitVec.ofNat 64 (2 ^ 33)) fun s₀ e0 em ew er => ?_)
    fun u ⟨wu, fu, vu, ku⟩ => ?_
  · refine WP.keep _ ?_ (by rfl) (by rfl)
    brun [e0, em, keys_exec_li_one, (h.scr.congr ew).st (d := arr w aC33) (n := 8) (by omega_arith),
      (h.scr.congr ew).al8 (d := arr w aC33) (by omega_arith) (arr_al _ _)]
    rfl
  · have hb : WP isa (.block [.li .t4 1]) u fun v => (v.gpr .t4 = 1#64 ∧ v.mem = u.mem) ∧ Keep [.t4] u v := by
      refine WP.keep _ ?_ (by rfl) (by rfl)
      brun [keys_exec_li_one]
    refine WP.mono hb fun t ⟨⟨t4, tm⟩, kt⟩ => ?_
    refine ⟨wu.of_keep kt, by rw [tm]; exact fu, by rw [tm, vu, hz]; rfl, t4,
      Keep.trans' ku (kt.mono (by decide))⟩

theorem consts_ok {s0 s : State} {used : List Nat} (h : PreC s0) (c : St s0 used s)
    (hu : ∀ j ∈ constArrs, j ∉ used) :
    WP isa (seqs consts) s fun t => St s0 (constArrs ++ used) t ∧ Consts s0 t.mem ∧
      (∀ j < nArr, j ∉ constArrs → num t.mem (bOf s0) (wOf s0) j = num s.mem (bOf s0) (wOf s0) j) := by
  have hp := h.p32
  have hp8 := h.p8
  have hw : 4 * wOf s0 = (s0.gpr .a5).toNat := h.wOf_eq
  have hpl : pLen s0 = (s0.gpr .a5).toNat := rfl
  have ⟨_, w8, w128⟩ := h.fits
  obtain z : ∀ j ∈ constArrs, num s.mem (bOf s0) (wOf s0) j = 0 := by
    intro j hj
    obtain hj' : j < nArr := by
      simp only [constArrs, List.mem_cons, List.mem_nil_iff, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact c.zero hj' (hu j hj)
  unfold consts
  rw [wp_seqs_cons (List.cons_ne_nil _ _)]
  simp only [List.append_assoc]
  -- `[aOne] := 1`
  rw [WP.block_append_iff]
  refine WP.mono (setOne_ok c.ws (j := aOne) (by decide) (by decide)) fun t1 ⟨w1, f1, v1, k1⟩ => ?_
  obtain c1 := c.step w1 f1 (by decide) (by simp) k1
  rw [WP.block_append_iff]
  refine WP.mono (setLow_ok w1 (j := aTwo) (x := 2) (by decide) (by decide) (by decide))
    fun t2 ⟨w2, f2, v2, k2⟩ => ?_
  obtain c2 := c1.step w2 f2 (by decide) (by simp) k2
  rw [WP.block_append_iff]
  refine WP.mono (setLow_ok w2 (j := aThree) (x := 3) (by decide) (by decide) (by decide))
    fun t3 ⟨w3, f3, v3, k3⟩ => ?_
  obtain c3 := c2.step w3 f3 (by decide) (by simp) k3
  rw [WP.block_append_iff]
  refine WP.mono (setOne_ok w3 (j := aC) (by decide) (by decide)) fun t4 ⟨w4, f4, v4, k4⟩ => ?_
  obtain c4 := c3.step w4 f4 (by decide) (by simp) k4
  -- The values so far, through the frames.
  obtain fit := fun j (hj : j < nArr) => c.fit hj
  obtain keepNum : ∀ {m m' : Mem} {o : Nat}, VG.Proof.Rsa.RISCV64.Keys.Frame (bOf s0) (wOf s0) [o] [] m m' → ∀ j < nArr, j ≠ o →
      num m' (bOf s0) (wOf s0) j = num m (bOf s0) (wOf s0) j := fun f j hj hjo =>
    f.num (fun _ hk => by rw [List.mem_singleton.mp hk]; exact Ne.symm hjo) (by simp) (fit j hj)
  obtain zC4 : num t3.mem (bOf s0) (wOf s0) aC = 0 := by
    rw [keepNum f3 _ (by decide) (by decide), keepNum f2 _ (by decide) (by decide),
      keepNum f1 _ (by decide) (by decide), z aC (by simp)]
  rw [zC4] at v4
  obtain hv4 : num t4.mem (bOf s0) (wOf s0) aC = 1 := by rw [v4]
  rw [← List.append_assoc, WP.block_append_iff]
  refine WP.mono (cHigh_ok w4 (j := aC) (L := pLen s0) (by decide) (by decide) (pLen_ofNat c4.cb)
    hp8 (by omega_using [hw, hpl, w8]) (by omega_using [hp, hpl]) hv4) fun t5 ⟨w5, f5, v5, k5⟩ => ?_
  obtain c5 := c4.step w5 f5 (by decide) (by simp) k5
  obtain zC33 : num t5.mem (bOf s0) (wOf s0) aC33 = 0 := by
    rw [keepNum f5 _ (by decide) (by decide), keepNum f4 _ (by decide) (by decide),
      keepNum f3 _ (by decide) (by decide), keepNum f2 _ (by decide) (by decide),
      keepNum f1 _ (by decide) (by decide), z aC33 (by simp)]
  refine WP.mono (c33_ok w5 (by decide) (by decide) zC33) fun t6 ⟨w6, f6, v6, t46, k6⟩ => ?_
  obtain c6 := c5.step w6 f6 (by decide) (by simp) k6
  simp only [seqs]
  obtain zT : num t6.mem (bOf s0) (wOf s0) aTop = 0 := by
    rw [keepNum f6 _ (by decide) (by decide), keepNum f5 _ (by decide) (by decide),
      keepNum f4 _ (by decide) (by decide), keepNum f3 _ (by decide) (by decide),
      keepNum f2 _ (by decide) (by decide), keepNum f1 _ (by decide) (by decide), z aTop (by simp)]
  refine WP.mono (half_ok w6 (j := aTop) (by decide) (by decide) (by rw [t46]; decide))
    fun t ⟨wt, ft, vt, _, kt⟩ => ?_
  obtain c7 := c6.step wt ft (by decide) (by simp) kt
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun j hj hjn => ?_⟩
  · refine ⟨c7.cb, c7.ws, fun j hj hu' => c7.free j hj fun e => hu' ?_⟩
    simp only [List.mem_cons, constArrs, List.cons_append, List.nil_append] at e ⊢
    rcases e with e | e | e | e | e | e | e | e <;> simp [e]
  · rw [keepNum ft _ (by decide) (by decide), keepNum f6 _ (by decide) (by decide),
      keepNum f5 _ (by decide) (by decide), keepNum f4 _ (by decide) (by decide),
      keepNum f3 _ (by decide) (by decide), keepNum f2 _ (by decide) (by decide), v1,
      z aOne (by simp)]
  · rw [keepNum ft _ (by decide) (by decide), keepNum f6 _ (by decide) (by decide),
      keepNum f5 _ (by decide) (by decide), keepNum f4 _ (by decide) (by decide),
      keepNum f3 _ (by decide) (by decide), v2, keepNum f1 _ (by decide) (by decide), z aTwo (by simp)]
  · rw [keepNum ft _ (by decide) (by decide), keepNum f6 _ (by decide) (by decide),
      keepNum f5 _ (by decide) (by decide), keepNum f4 _ (by decide) (by decide), v3,
      keepNum f2 _ (by decide) (by decide), keepNum f1 _ (by decide) (by decide), z aThree (by simp)]
  · rw [keepNum ft _ (by decide) (by decide), keepNum f6 _ (by decide) (by decide), v5]
  · rw [keepNum ft _ (by decide) (by decide), v6]
  · rw [vt, zT, t46]
    have e : (1#64).toNat = 1 := rfl
    rw [e, Nat.zero_add, Nat.mul_one]
    obtain ⟨x, hx⟩ : ∃ x, 64 * wOf s0 = x + 1 := ⟨64 * wOf s0 - 1, by omega_using [w8]⟩
    rw [hx, Nat.add_sub_cancel, Nat.pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  · have ne : ∀ k ∈ constArrs, k ≠ j := fun k hk e => hjn (e ▸ hk)
    rw [keepNum ft _ hj (Ne.symm (ne _ (by simp))), keepNum f6 _ hj (Ne.symm (ne _ (by simp))),
      keepNum f5 _ hj (Ne.symm (ne _ (by simp))), keepNum f4 _ hj (Ne.symm (ne _ (by simp))),
      keepNum f3 _ hj (Ne.symm (ne _ (by simp))), keepNum f2 _ hj (Ne.symm (ne _ (by simp))),
      keepNum f1 _ hj (Ne.symm (ne _ (by simp)))]

/-! ## The digit counts of `invOf` -/

/-- `cnt8`, the halving's count: `s7 := 8 p_len`. -/
theorem cnt8_ok (s : State) {L : Nat} (hl : s.gpr .a1 = BitVec.ofNat 64 L) :
    WP isa (.block cnt8) s fun v => (v.gpr .s7 = BitVec.ofNat 64 (8 * L) ∧ v.mem = s.mem) ∧ Keep [.s7] s v := by
  refine WP.keep _ ?_ (by rfl) (by rfl)
  brun [cnt8, hl, shl3_ofNat]

theorem srl_ofNat (L k : Nat) (hL : L < 2 ^ 64) :
    BitVec.ofNat 64 L >>> k = BitVec.ofNat 64 (L / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hL, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hL)]

theorem nP_ok (s : State) {L : Nat} (hl : s.gpr .a1 = BitVec.ofNat 64 L) (hL : L < 2 ^ 64) :
    WP isa (.block nP) s fun v => (v.gpr .s8 = BitVec.ofNat 64 (L / 4) ∧ v.mem = s.mem) ∧
      Keep [.s8] s v := by
  refine WP.keep _ ?_ (by rfl) (by rfl)
  brun [nP, hl, srl_ofNat L 2 hL]

theorem nTwo_ok (s : State) :
    WP isa (.block nTwo) s fun v => (v.gpr .s8 = BitVec.ofNat 64 2 ∧ v.mem = s.mem) ∧ Keep [.s8] s v := by
  refine WP.keep _ ?_ (by rfl) (by rfl)
  obtain e : exec (.li .s8 2) s = some (s.write .s8 (BitVec.ofNat 64 2)) := exec_li_small (x := 2) (by decide)
  brun [nTwo, e]

theorem nW_ok (s : State) {L : Nat} (hl : s.gpr .a1 = BitVec.ofNat 64 L) (hL : L < 2 ^ 64) :
    WP isa (.block nW) s fun v => (v.gpr .s8 = BitVec.ofNat 64 (L / 2) ∧ v.mem = s.mem) ∧
      Keep [.s8] s v := by
  refine WP.keep _ ?_ (by rfl) (by rfl)
  brun [nW, hl, srl_ofNat L 1 hL]

end VG.Proof.RsaKeyGen.RISCV64.Key
