module

public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86.Curve
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86.Layout
public import VerifiedGarbage.Proof.Framework.ICall
public import VerifiedGarbage.Proof.Framework.X86.Wp
public import VerifiedGarbage.Proof.Pbkdf2.Whole.X86.Loop
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86.Call
import VerifiedGarbage.Proof.Framework.X86.Syms
import VerifiedGarbage.Proof.Mont.X86.Instr
public meta import VerifiedGarbage.Proof.Framework.TacticTemplate

/-! ### `Ecdsa.Rfc6979.X86.Hash`, which the modules that import this one used -/

section

/-!
# Deterministic ECDSA on x86 (32-bit): the hash function

What the proof needs of the hash function, for any one of them (`RfcHash`),
as on x86-64 (`Proof/Ecdsa/Rfc6979/X86_64/Reduce.lean`): the curve
(`RfcCurve`, with what is proven of `vg_ecdsa_<curve>_sign_k`, which each
candidate calls), the instance of the contract it implements (the curve's,
the hash function's HMAC, its output length, the bound on candidates), the
functions PBKDF2's code calls, verified (`FnsOK`: the streaming `update`, and
HMAC's `finalize`, which take their working space as an argument, and which
the table holds), HMAC's `init` for a key of any length, which the table
holds too, verified (`any`), the functions an indirect call of a table's
functions may reach (`f`), and the sizes the frame and `scratch` hold: the
output and block sizes of one of the hash functions of `shapes` (MD5's,
SHA-1's or the SHA-2 family's), and states and working space no larger than
SHA-512's.

The code is the same for every hash function (`cfgOf`): the proof is
written for each one, with the table's digest length `D` and block size `B`
the values the frame holds.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.X86

open VG VG.X86 VG.Impl.Ecdsa.Rfc6979.X86

open VG.Proof.Pbkdf2.Whole.X86 (FnsOK ReprOK Sound)

/-- The digest lengths and block sizes of the hash functions with HMAC on
x86: MD5, SHA-1, SHA-224, SHA-256, SHA-384, SHA-512, SHA-512/224 and
SHA-512/256. -/
def shapes : List (Nat × Nat) := [(16, 64), (20, 64), (28, 64), (32, 64), (48, 128), (64, 128), (28, 128), (32, 128)]

/-- A curve and a hash function, for RFC 6979 on x86. -/
structure RfcHash where
  /-- The curve. -/
  R : RfcCurve
  /-- The instance of the contract, with the hash function fixed. -/
  I : Proof.Ecdsa.Rfc6979.Instance
  /-- The functions the code calls through the table, verified. -/
  F : Impl.Pbkdf2.Whole.X86.Fns
  ok : FnsOK F
  /-- The functions an indirect call of a table's functions may reach. -/
  f : Impl.Ecdsa.Rfc6979.X86.Fns
  /-- The instance is of the curve, with this hash function's HMAC and its
  output length, and tries at least one candidate, as many as a 32-bit
  immediate holds. -/
  ecdsa : I.ecdsa = R.inst
  hash : I.hash = ok.hH.SH.H
  len : I.hashLen = F.H.D
  /-- The hash function's digests have `F.H.D` bytes. -/
  macLen : ∀ x, (ok.hH.SH.H.hash x).length = F.H.D
  tries_pos : 0 < I.tries
  tries_lt : I.tries < 2 ^ 32
  /-- The sizes the frame and `scratch` hold. -/
  hDB : (F.H.D, F.H.B) ∈ shapes
  hS : F.H.S ≤ 192
  hWf : ok.Wf * 8 ≤ 1872
  hWb : ok.hH.Wb ≤ 1872
  /-- HMAC's `init` for a key of any length (`hmacInitAny`), which the table
  holds, verified with `W + S` words of working space, which `scratch` holds. -/
  any : Sound F.hmacInitAny (Proof.Pbkdf2.Whole.X86.Any.anyScratchContract ok.hH.SH (F.W + F.H.S))
  anySp : NoSp F.hmacInitAny
  anySU : stackUse F.hmacInitAny ≤ 76
  hWA : (F.W + F.H.S) * 8 ≤ 3408

namespace RfcHash

variable (P : RfcHash)

/-- HMAC with the hash function. -/
abbrev mac (K text : List Byte) : List Byte := Spec.Hmac.hmac P.ok.hH.SH.H K text

theorem reprOK : ReprOK P.ok.hH.SH := fun m m' p q msg hb =>
  P.ok.hH.repr m m' p q msg (fun i hi => hb i (by rw [P.ok.hH.hS]; exact hi))

/-- The 64-bit words of the curve's scalars. -/
abbrev w : Nat := P.R.E.n

/-- Their 32-bit words: seven for P-224, otherwise two per 64-bit word. -/
abbrev k : Nat := 2 * P.R.E.n - (if P.R.E.C.len = 28 then 1 else 0)

/-- The bytes of the curve's scalars. -/
abbrev Q : Nat := P.R.E.C.len

theorem shape (h : (P.F.H.D, P.F.H.B) ∈ shapes) :
    16 ≤ P.F.H.D ∧ P.F.H.D ≤ 64 ∧ P.F.H.D % 4 = 0 ∧ P.F.H.D < P.F.H.B ∧ P.F.H.B ≤ 128 ∧ 64 ≤ P.F.H.B := by
  simp only [shapes, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega_using [h, h']

/-- The sizes, as the proofs use them. -/
theorem sizes : P.F.H.S ≤ 192 ∧ (P.F.W + P.F.H.S) * 8 ≤ 3408 ∧ P.ok.Wf * 8 ≤ 1872 ∧ P.ok.hH.Wb ≤ 1872 ∧
    16 ≤ P.F.H.D ∧ P.F.H.D ≤ 64 ∧ P.F.H.D % 4 = 0 ∧ P.F.H.D < P.F.H.B ∧ P.F.H.B ≤ 128 ∧ 64 ≤ P.F.H.B ∧
    0 < P.F.H.S ∧ 3 ≤ P.w ∧ P.w ≤ 9 ∧ 6 ≤ P.k ∧ P.k ≤ 2 * P.w ∧ 8 ≤ P.Q ∧ P.Q ≤ 66 ∧ P.Q ≤ 8 * P.w ∧
    8 * P.w < P.Q + 8 := by
  have hs := P.shape P.hDB
  have hS0 := P.ok.hH.hS0
  have hw : 8 ≤ P.Q ∧ 8 * P.w < P.Q + 8 ∧ P.Q ≤ 8 * P.w := P.R.len_words
  have hn9 := P.R.n9
  have hn3 := P.R.n3
  have hc : (P.R.E.C.len = 28 → P.R.E.n = 4) ∧ P.Q ≤ 66 := by
    cases hb : P.R.big
    · have := P.R.sizesA hb; simp only [Q]; omega_using [this]
    · have := P.R.sizesW hb; simp only [Q]; omega_using [this]
  refine ⟨P.hS, P.hWA, P.hWf, P.hWb, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2, hS0, hn3, hn9,
    (by simp only [k]; split <;> omega_arith), (by simp only [k, w]; omega_using []), hw.1, hc.2, hw.2.2, hw.2.1⟩

/-- Unless `big`, the scalars are `Q = 4 k` bytes, in at most sixteen 32-bit words. -/
theorem sizesA (h : P.R.big = false) : P.Q = 4 * P.k ∧ P.k ≤ 16 ∧ P.Q ≤ 64 := by
  have := P.R.sizesA h
  rcases this.1 with h' | h' | h' | h' | h' <;> simp only [Q, k] <;> split <;> omega_arith

/-- If `big`, P-521's sizes, longer than any digest. -/
theorem sizesW (h : P.R.big = true) : P.w = 9 ∧ P.k = 18 ∧ P.Q = 66 ∧ P.F.H.D < P.Q := by
  have h₁ := P.R.sizesW h
  have h₂ := (P.shape P.hDB).2.1
  exact ⟨h₁.1, by simp only [k, h₁.1, h₁.2.1]; decide, h₁.2.1, by simp only [Q]; omega_using [h₁, h₂]⟩

/-- The curve's scalars are `Q` bytes. -/
theorem curveLen : P.I.ecdsa.curve.len = P.Q := by rw [P.ecdsa, P.R.curve]

end RfcHash

/-- Facts about the sizes of the hash function `‹RfcHash›`'s states, working
space, block and output, and the arithmetic they decide. -/
tactic_template "nums" : tactic => `(tactic| first | omega |
  (obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := RfcHash.sizes ‹RfcHash›; omega))

/-- The code, for the curve of `P` and the functions an indirect call may reach. -/
def cfgOf (P : RfcHash) : Cfg where
  f := P.f
  w := 2 * P.R.E.n - (if P.R.E.C.len = 28 then 1 else 0)
  len := P.R.E.C.len
  big := P.R.big
  sh := P.R.sh
  n := P.R.E.C.n
  tries := P.I.tries
  coreN := P.R.coreN
  coreC := P.R.coreC

end VG.Proof.Ecdsa.Rfc6979.X86

end

end

/-!
# Deterministic ECDSA on x86 (32-bit): addresses and registers

Our arguments as the code loads them (`argM`), the code that sets one
register to an address in `scratch` or the frame or to a constant (`Upd`),
and the bytes of a region a frame of writes misses.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.X86

open VG VG.X86 VG.X86.Wp VG.Impl.Ecdsa.Rfc6979.X86
open VG.Proof.Mont.X86 (wp_movS)

/-- The bytes of a region a frame of writes misses. -/
theorem bytesAt_frame {ws : List Region} {m m' : Mem} (hf : Frame ws m m') {p : Addr} {n : Nat}
    (hd : ∀ r ∈ ws, Region.Disjoint ⟨p, n⟩ r) (hn : n ≤ 2 ^ 64) :
    Spec.Sha256.bytesAt m' p n = Spec.Sha256.bytesAt m p n := by
  simp only [Spec.Sha256.bytesAt]
  exact List.map_congr_left fun i hi => Frame.bytes (R := ⟨p, n⟩) hf hd hn (List.mem_range.mp hi)

theorem sub_refl (r : Region) : Region.Sub r r := fun _ h => h

theorem sub_trans {a b c : Region} (h₁ : Region.Sub a b) (h₂ : Region.Sub b c) : Region.Sub a c :=
  fun x hx => h₂ x (h₁ x hx)

theorem Lay.Ok.low_scr {dn : Nat} {L : Lay dn} (h : L.Ok) {e k : Nat} (h₂ : e + k ≤ 8192) :
    Region.Disjoint ⟨L.B, 76⟩ ⟨L.scr + BitVec.ofNat 64 e, k⟩ :=
  (h.kc.sub_left (Lay.sub_STK' (by omega_using []))).sub_right (Offset.sub_base _ h₂)

variable {dn : Nat} {L : Lay dn} {g : Reg → BitVec 32} {m₀ : Mem}

theorem argM_eq (i : Nat) : argM i = .mem ⟨.esp, 516 + 4 * i⟩ := by
  simp only [argM, Impl.Ecdsa.Rfc6979.X86.frameBytes, stk]

/-- `argM i` reads our argument `i`. -/
theorem Ctx.readArg {u : State} (hL : L.Ok) (hc : Ctx L g m₀ u) {i : Nat} (hi : i < 6) :
    readSrc u (argM i) = some (L.a i) := by
  have e : addr L.F (516 + 4 * i) = L.B + BitVec.ofNat 64 (592 + 4 * i) := by
    rw [hL.addrF (by omega_using [hi]), show 76 + (516 + 4 * i) = 592 + 4 * i by omega_using []]
  rw [argM_eq, readSrc_mem hc.esp (by rw [e]; exact hc.inArgs hi hL), e, hc.pArg i hi]

/-! ## Code that sets one register -/

/-- `u'` is `u` with only the register `d` (not `esp`, and the flags)
changed, to `v`. -/
structure Upd {dn : Nat} (L : Lay dn) (g : Reg → BitVec 32) (m₀ : Mem) (u : State) (d : Reg) (v : BitVec 32)
    (u' : State) : Prop where
  ctx : Ctx L g m₀ u'
  mem : u'.mem = u.mem
  val : u'.gpr d = v
  keep : ∀ r, r ≠ d → u'.gpr r = u.gpr r
  syms : u'.syms = u.syms

theorem Ctx.set (hL : L.Ok) {u u' : State} (hc : Ctx L g m₀ u) {d : Reg} (hd : d ≠ .esp)
    (hrd : u'.rd = u.rd) (hwr : u'.wr = u.wr) (hm : u'.mem = u.mem) (hk : ∀ r, r ≠ d → u'.gpr r = u.gpr r) (hsy : u'.syms = u.syms) :
    Ctx L g m₀ u' :=
  hc.regs hL hrd hwr hm (hk .esp (Ne.symm hd)) hsy

theorem Upd.of_wp {u u' : State} {d : Reg} {v : BitVec 32} (hL : L.Ok) (hc : Ctx L g m₀ u) (hd : d ≠ .esp)
    (h : VG.X86.Wp.Upd u u' d v) : Upd L g m₀ u d v u' :=
  ⟨hc.set hL hd h.rd h.wr h.mem h.other h.syms, h.mem, h.gpr, h.other, h.syms⟩

theorem Upd.trans {u u' u'' : State} {d : Reg} {v w : BitVec 32} (hL : L.Ok) (hd : d ≠ .esp)
    (h₁ : VG.X86.Wp.Upd u u' d v) (h₂ : VG.X86.Wp.Upd u' u'' d w) (hc : Ctx L g m₀ u) :
    Upd L g m₀ u d w u'' :=
  ⟨hc.set hL hd (h₂.rd.trans h₁.rd) (h₂.wr.trans h₁.wr) (h₂.mem.trans h₁.mem)
      (fun r hr => (h₂.other r hr).trans (h₁.other r hr)) (h₂.syms.trans h₁.syms),
    h₂.mem.trans h₁.mem, h₂.gpr, fun r hr => (h₂.other r hr).trans (h₁.other r hr), h₂.syms.trans h₁.syms⟩

/-- `d ← scratch + a`. -/
theorem scr_ok (hL : L.Ok) {u : State} (hc : Ctx L g m₀ u) {d : Reg} (hd : d ≠ .esp) (a : Nat) :
    WP isa (.block (Cfg.scr d a)) u (Upd L g m₀ u d (L.sc + BitVec.ofNat 32 a)) := by
  refine wp_movS (hc.readArg hL (i := 4) (by omega_using [])) fun _ v₁ _ => wp_addi fun u₂ v₂ => WP.block_nil ?_
  rw [v₁.gpr] at v₂
  exact Upd.trans hL hd v₁ v₂ hc

/-- `d ← esp + o`, an address in the frame. -/
theorem fr_ok (hL : L.Ok) {u : State} (hc : Ctx L g m₀ u) {d : Reg} (hd : d ≠ .esp) (o : Nat) :
    WP isa (.block (Cfg.fr d o)) u (Upd L g m₀ u d (L.F + BitVec.ofNat 32 o)) := by
  refine wp_mov fun _ v₁ => wp_addi fun u₂ v₂ => WP.block_nil ?_
  rw [v₁.gpr, hc.esp] at v₂
  exact Upd.trans hL hd v₁ v₂ hc

/-- `d ← v`. -/
theorem movi_ok (hL : L.Ok) {u : State} (hc : Ctx L g m₀ u) {d : Reg} (hd : d ≠ .esp) (v : BitVec 32) :
    WP isa (.block [.mov d (.imm v)]) u (Upd L g m₀ u d v) :=
  wp_movi fun _ v₁ => WP.block_nil (Upd.of_wp hL hc hd v₁)

/-- `d ← argument i`. -/
theorem arg_ok (hL : L.Ok) {u : State} (hc : Ctx L g m₀ u) {d : Reg} (hd : d ≠ .esp) {i : Nat} (hi : i < 6) :
    WP isa (.block [.mov d (argM i)]) u (Upd L g m₀ u d (L.a i)) :=
  wp_movS (hc.readArg hL hi) fun _ v₁ _ => WP.block_nil (Upd.of_wp hL hc hd v₁)

end VG.Proof.Ecdsa.Rfc6979.X86

end

/-!
# Deterministic ECDSA on x86 (32-bit): HMAC through the table

As on x86-64 (`Proof/Ecdsa/Rfc6979/X86_64/Hmac.lean`): the table's
functions, each called indirectly in a frame of its arguments (`tcall_ok`:
the table's word, which `Ctx` says holds the function of `L.H`, whose call
an indirect call of `L.f`'s functions reaches), with the lengths and counts
the frame's `D` and `B` give:

* HMAC's `init` for a key of any length with the key `K` (`D` bytes, the
  frame's first), through its contract (`any_frame`): HMAC's states for the
  block key `K₀` of `K` (`init_step`);
* the streaming `update` of the inner state with `len` bytes of data in the
  frame below the saved registers or in `scratch` above HMAC's working space
  (`DataOk`), the inner state holding `K₀ ⊕ ipad ‖ text`, of `B + |text|`
  bytes: it then holds the data after `text` (`upd_call_ok`), with `V`
  (`updV_step`) or with the message at `scratch + sMsg` (`updM_step`);
* HMAC's `finalize`, with the count `B + D + len` for a text of that length,
  writing `HMAC(K₀, text)` (`D` bytes) to the frame at `dst` (`fin_step`).

`St P L g m₀ k0 text` is what holds between them: `Ctx`, and HMAC's states
for `K₀` with the inner one holding `text`. They change only HMAC's states
and working space (the first 3792 bytes of `scratch`), the 100 bytes below the
frame (`W`), and `dst`.
-/

@[expose] public section

namespace VG.Proof.Ecdsa.Rfc6979.X86

open VG VG.X86 VG.X86.Wp VG.Impl.Ecdsa.Rfc6979.X86
open VG.Proof.Pbkdf2.Whole.X86 (HfArgs hf_frameB)
open VG.Proof.Pbkdf2.Whole.X86.Any (AnyArgs any_frameB)
open VG.Proof.Pbkdf2.Stream.X86 (UpdArgs upd_frameB updK_view)

variable {P : RfcHash} {dn : Nat} {L : Lay dn} {g : Reg → BitVec 32} {m₀ : Mem}

/-! ## Pointers into `scratch` and the frame -/

namespace Lay.Ok

theorem scrv (hL : L.Ok) {o : Nat} (ho : o < 8192) :
    (L.sc + BitVec.ofNat 32 o).setWidth 64 = L.scr + BitVec.ofNat 64 o :=
  addr_eq (by have := hL.nc; omega_arith)

theorem scrN (hL : L.Ok) {o : Nat} (ho : o < 8192) : (L.sc + BitVec.ofNat 32 o).toNat = L.sc.toNat + o := by
  have := hL.nc
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega_arith), Nat.mod_eq_of_lt (by omega_arith)]

theorem frv (hL : L.Ok) {o : Nat} (ho : o < 540) :
    (L.F + BitVec.ofNat 32 o).setWidth 64 = L.B + BitVec.ofNat 64 (76 + o) := hL.addrF ho

theorem frN (hL : L.Ok) {o : Nat} (ho : o < 540) : (L.F + BitVec.ofNat 32 o).toNat = L.E.toNat - 512 + o := by
  have := hL.e588; have := hL.e28
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega_arith), hL.FN,
    Nat.mod_eq_of_lt (by omega_arith)]

/-- Two ranges of `scratch`. -/
theorem scr_disj (hL : L.Ok) {a n b k : Nat} (h : a + n ≤ b ∨ b + k ≤ a) (ha : a < 8192) (hb : b < 8192)
    (han : a + n ≤ 8192) (hbk : b + k ≤ 8192) :
    Region.Disjoint ⟨(L.sc + BitVec.ofNat 32 a).setWidth 64, n⟩ ⟨(L.sc + BitVec.ofNat 32 b).setWidth 64, k⟩ := by
  have := hL.nc
  rw [hL.scrv ha, hL.scrv hb]
  exact Offset.disjoint _ h (by omega_arith) (by omega_arith)

/-- A range of the frame, and one of `scratch`. -/
theorem fr_scr (hL : L.Ok) {o n b k : Nat} (ho : o + n ≤ 512) (hb : b < 8192) (hbk : b + k ≤ 8192) :
    Region.Disjoint ⟨(L.F + BitVec.ofNat 32 o).setWidth 64, n⟩ ⟨(L.sc + BitVec.ofNat 32 b).setWidth 64, k⟩ := by
  rw [hL.frv (by omega_arith), hL.scrv hb]
  exact hL.stk_scr (by omega_arith) hbk

/-- The 76 bytes below the frame, and a range of `scratch`. -/
theorem low_scr' (hL : L.Ok) {b k : Nat} (hb : b < 8192) (hbk : b + k ≤ 8192) :
    Region.Disjoint (below L.F 76) ⟨(L.sc + BitVec.ofNat 32 b).setWidth 64, k⟩ := by
  rw [hL.below_F, hL.scrv hb]; exact hL.low_scr hbk

/-- The 76 bytes below the frame, and a range of the frame. -/
theorem low_fr (hL : L.Ok) {o n : Nat} (ho : o + n ≤ 512) :
    Region.Disjoint (below L.F 76) ⟨(L.F + BitVec.ofNat 32 o).setWidth 64, n⟩ := by
  have := hL.nB
  rw [hL.below_F, hL.frv (by omega_arith)]; exact Offset.base_disjoint _ (by omega_arith) (by omega_arith)

/-- The 48 bytes below the frame (the streaming functions' calls) are among the 76. -/
theorem below48 (hL : L.Ok) : Region.Sub (below L.F 48) (below L.F 76) :=
  below_sub (by omega_arith) (by rw [hL.FN]; have := hL.e588; omega_arith)

end Lay.Ok

theorem within_scr (hL : L.Ok) {a n : Nat} (ha : a < 8192) (h : a + n ≤ 8192) :
    Within ⟨(L.sc + BitVec.ofNat 32 a).setWidth 64, n⟩ L.SCR := by
  rw [hL.scrv ha]; exact within_off _ h

theorem within_frv (hL : L.Ok) {o n : Nat} (h : o + n ≤ 512) :
    Within ⟨(L.F + BitVec.ofNat 32 o).setWidth 64, n⟩ L.FR := by
  rw [hL.frv (by omega_arith)]; exact within_fr _ (by omega_arith) (by omega_arith)

/-- Where the data may be: in the frame below the saved registers, or in
`scratch` above HMAC's working space. -/
def DataOk {dn : Nat} (L : Lay dn) (dv : BitVec 32) (len : Nat) : Prop :=
  (∃ o, dv = L.F + BitVec.ofNat 32 o ∧ o + len ≤ 128) ∨
    (∃ o, dv = L.sc + BitVec.ofNat 32 o ∧ 3792 ≤ o ∧ o + len ≤ 4608)

namespace DataOk

variable {dv : BitVec 32} {len : Nat}

theorem low (hd : DataOk L dv len) (hL : L.Ok) : Region.Disjoint (below L.F 76) ⟨dv.setWidth 64, len⟩ := by
  rcases hd with ⟨o, rfl, h⟩ | ⟨o, rfl, h₁, h₂⟩
  · exact hL.low_fr (by omega_arith)
  · exact hL.low_scr' (by omega_arith) (by omega_arith)

/-- The data is apart from HMAC's states and working space. -/
theorem work (hd : DataOk L dv len) (hL : L.Ok) {e k : Nat} (h : e + k ≤ 3792) :
    Region.Disjoint ⟨dv.setWidth 64, len⟩ ⟨(L.sc + BitVec.ofNat 32 e).setWidth 64, k⟩ := by
  rcases hd with ⟨o, rfl, h'⟩ | ⟨o, rfl, h₁, h₂⟩
  · exact hL.fr_scr (by omega_arith) (by omega_arith) (by omega_arith)
  · exact hL.scr_disj (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith) (by omega_arith)

theorem within (hd : DataOk L dv len) (hL : L.Ok) :
    ∃ R ∈ [L.D, L.DG, L.FR, L.OUT, L.SCR], Within ⟨dv.setWidth 64, len⟩ R := by
  rcases hd with ⟨o, rfl, h⟩ | ⟨o, rfl, h₁, h₂⟩
  · exact ⟨L.FR, by simp, within_frv hL (by omega_arith)⟩
  · exact ⟨L.SCR, by simp, within_scr hL (by omega_arith) (by omega_arith)⟩

theorem fits (hd : DataOk L dv len) (hL : L.Ok) : dv.toNat + len ≤ 2 ^ 32 := by
  rcases hd with ⟨o, rfl, h⟩ | ⟨o, rfl, h₁, h₂⟩
  · rw [hL.frN (by omega_arith)]; have := hL.e28; have := hL.e588; omega_arith
  · rw [hL.scrN (by omega_arith)]; have := hL.nc; omega_arith

end DataOk

/-! ## Loads from the frame -/

/-- `d ← [esp + o]`, a word of the frame. -/
theorem ldF_ok (hL : L.Ok) {u : State} (hc : Ctx L g m₀ u) {d : Reg} (hd : d ≠ .esp) {o : Nat}
    (ho : o + 4 ≤ 512) :
    WP isa (.block [.mov d (.mem (stk o))]) u
      (Upd L g m₀ u d (u.mem.readW (L.B + BitVec.ofNat 64 (76 + o)) 32)) := by
  obtain e := hL.addrF (o := o) (by omega_arith)
  refine wp_ldm hc.esp (by rw [e]; exact hc.inFr (by omega_arith) (by omega_arith) hL) fun u' v => WP.block_nil ?_
  rw [e] at v
  exact Upd.of_wp hL hc hd v

/-- `d ← d + [esp + o]`, a word of the frame. -/
theorem addF_ok (hL : L.Ok) {u : State} (hc : Ctx L g m₀ u) {d : Reg} (hd : d ≠ .esp) {o : Nat}
    (ho : o + 4 ≤ 512) :
    WP isa (.block [.alu .add d (.mem (stk o))]) u
      (Upd L g m₀ u d (u.gpr d + u.mem.readW (L.B + BitVec.ofNat 64 (76 + o)) 32)) := by
  obtain e := hL.addrF (o := o) (by omega_arith)
  refine wp_addm hc.esp (by rw [e]; exact hc.inFr (by omega_arith) (by omega_arith) hL) fun u' v => WP.block_nil ?_
  rw [e] at v
  exact Upd.of_wp hL hc hd v

/-- `d ← d + n`. -/
theorem addI_ok (hL : L.Ok) {u : State} (hc : Ctx L g m₀ u) {d : Reg} (hd : d ≠ .esp) (v : BitVec 32) :
    WP isa (.block [.alu .add d (.imm v)]) u (Upd L g m₀ u d (u.gpr d + v)) :=
  wp_addi fun _ v₁ => WP.block_nil (Upd.of_wp hL hc hd v₁)

/-! ## The table -/

/-- The layout's table is of `P`'s hash function and functions. -/
def TabL (P : RfcHash) {dn : Nat} (L : Lay dn) : Prop := L.H = P.F ∧ L.f = P.f

/-- The frame's `D`. -/
theorem Ctx.dl (hT : TabL P L) {t : State} (hc : Ctx L g m₀ t) :
    t.mem.readW (L.B + BitVec.ofNat 64 (76 + fDl)) 32 = BitVec.ofNat 32 P.F.H.D := by
  rw [← hT.1]; exact hc.pDl

/-- The frame's `B`. -/
theorem Ctx.bl (hT : TabL P L) {t : State} (hc : Ctx L g m₀ t) :
    t.mem.readW (L.B + BitVec.ofNat 64 (76 + fBl)) 32 = BitVec.ofNat 32 P.F.H.B := by
  rw [← hT.1]; exact hc.pBl

/-- What the loads of the table's word `j` after the push of `rs` need: the
table's address, our argument 5, above the frame, and its word `j`, which
`Ctx` says holds the address of `n`. -/
theorem tcall_loads (hL : L.Ok) {t : State} (hc : Ctx L g m₀ t) {j : Nat} (hj : 4 * j + 4 ≤ 24)
    {n : String} {c : Prog isa} {ts : List (String × Prog isa)} {rs : List Reg} (hr : rs.length ≤ 6)
    (hw : m₀.readW (addr L.tb (4 * j)) 32 = t.syms n)
    (hf : ts.find? (fun q => (t.syms q.1).setWidth 64 == (t.syms n).setWidth 64) = some (n, c)) :
    LoadsTo rs (Impl.Ecdsa.Rfc6979.X86.frameBytes + 4 + 4 * 5) j ts n c L.tb (t.syms n) t := by
  have e612 := hL.e612
  have nB := hL.nB
  have nt := hL.nt
  have hF : 76 ≤ (t.gpr .esp).toNat := by rw [hc.esp, hL.FN]; omega_arith
  have hA : addr (t.gpr .esp) (Impl.Ecdsa.Rfc6979.X86.frameBytes + 4 + 4 * 5) = L.B + BitVec.ofNat 64 (592 + 4 * 5) := by
    rw [hc.esp, hL.addrF (by simp only [Impl.Ecdsa.Rfc6979.X86.frameBytes]; omega_arith),
      show 76 + (Impl.Ecdsa.Rfc6979.X86.frameBytes + 4 + 4 * 5) = 592 + 4 * 5 by simp only [Impl.Ecdsa.Rfc6979.X86.frameBytes]]
  have hlow : Region.Sub (below (t.gpr .esp) (4 * rs.length)) ⟨L.B, 76⟩ := by
    have h := below_sub (sp := t.gpr .esp) (a := 4 * rs.length) (b := 76) (by omega_arith) hF
    rw [hc.esp, hL.below_F] at h; rw [hc.esp]; exact h
  have hT : Region.Sub ⟨addr L.tb (4 * j), 4⟩ L.TAB := by
    rw [addr_eq (by omega_arith)]; exact Offset.sub_base _ hj
  exact
    { n4 := by omega_arith
      in₁ := by rw [hA]; exact hc.inArgs (by decide) hL
      d₁ := by
        rw [hA]
        exact (Offset.disjoint_base L.B (by omega_arith) (by omega_arith)).sub_right hlow
      w₁ := by rw [hA]; exact hc.pArg 5 (by decide)
      in₂ := hc.inTab hL hj
      d₂ := (hL.tk.sub_left hT).sub_right (sub_trans hlow (Lay.sub_STK' (by omega_arith)))
      w₂ := by rw [hc.tabWord hL hj, hw]
      hf := hf }

/-- The indirect call of the table's function `j`, at the address its word
`j` holds, of `n`, in a frame pushing `rs`, loading the address after the
push. -/
theorem tcall_ok (hL : L.Ok) {t : State} (hc : Ctx L g m₀ t) {j : Nat} (hj : 4 * j + 4 ≤ 24)
    {n : String} {c : Prog isa} {ts : List (String × Prog isa)} {rs : List Reg}
    (hw : m₀.readW (addr L.tb (4 * j)) 32 = t.syms n)
    (hf : ts.find? (fun q => (t.syms q.1).setWidth 64 == (t.syms n).setWidth 64) = some (n, c))
    {Q : State → Prop}
    (h : LoadsTo rs (Impl.Ecdsa.Rfc6979.X86.frameBytes + 4 + 4 * 5) j ts n c L.tb (t.syms n) t →
      WP isa (.frame (.push rs) (loadCall rs (Impl.Ecdsa.Rfc6979.X86.frameBytes + 4 + 4 * 5) j ts) (.pop .eax rs.length)) t Q)
    (hr : rs.length ≤ 6 := by decide) :
    WP isa (Cfg.tcall j ts rs) t Q :=
  h (tcall_loads hL hc hj hr hw hf)

/-! ## HMAC's states -/

/-- The key `K`: the first `D` bytes of the frame. -/
abbrev keyOf (P : RfcHash) {dn : Nat} (L : Lay dn) (m : Mem) : List Byte :=
  Spec.Sha256.bytesAt m (L.B + BitVec.ofNat 64 76) P.F.H.D

/-- HMAC's states for the block key `k0`, the inner one holding `text`
after `K₀ ⊕ ipad`. -/
structure St (P : RfcHash) {dn : Nat} (L : Lay dn) (g : Reg → BitVec 32) (m₀ : Mem) (k0 text : List Byte)
    (u : State) : Prop where
  ctx : Ctx L g m₀ u
  klen : k0.length = P.F.H.B
  tlen : text.length ≤ 512
  inner : P.ok.hH.SH.Repr u.mem (L.scr + BitVec.ofNat 64 0) (Spec.Hmac.xorPad k0 Spec.Hmac.ipad ++ text)
  outer : P.ok.hH.SH.Repr u.mem (L.scr + BitVec.ofNat 64 192) (Spec.Hmac.xorPad k0 Spec.Hmac.opad)

/-- What HMAC's functions write: their states and working space, and the
stack below the frame. -/
abbrev W {dn : Nat} (L : Lay dn) : List Region := [⟨L.scr, 3792⟩, L.CALLS]

theorem scr_work {e k : Nat} (h : e + k ≤ 3792) : Region.Sub ⟨L.scr + BitVec.ofNat 64 e, k⟩ ⟨L.scr, 3792⟩ :=
  Offset.sub_base _ h

theorem scr_work' (hL : L.Ok) {e k : Nat} (he : e < 8192) (h : e + k ≤ 3792) :
    Region.Sub ⟨(L.sc + BitVec.ofNat 32 e).setWidth 64, k⟩ ⟨L.scr, 3792⟩ := by
  rw [hL.scrv he]; exact scr_work h

/-- The writes of a call, within HMAC's working space and the stack below the frame. -/
theorem safe_call (hL : L.Ok) {u : State} (hc : Ctx L g m₀ u) {ws : List Region} (hs : ∀ r ∈ ws, Safe L r) {n : Nat}
    (hn : n ≤ 76) : ∀ r ∈ ws ++ [below (u.gpr .esp) n], Safe L r := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact hs r hr
  · simp only [List.mem_singleton] at hr; subst hr
    refine .inr (.inr (.inl (sub_trans (below_sub hn (by rw [hc.esp, hL.FN]; have := hL.e588; omega_arith)) ?_)))
    rw [hc.esp, hL.below_F]; exact Lay.sub_LOW' (by omega_arith)

theorem xorPad_length (k : List Byte) (p : Byte) : (Spec.Hmac.xorPad k p).length = k.length :=
  List.length_map _

theorem blockKey_length {k : List Byte} (hk : k.length = P.F.H.D) :
    (Spec.Hmac.blockKey P.ok.hH.SH.H k).length = P.F.H.B := by
  have hB := P.ok.hH.hB
  obtain hDB : P.F.H.D < P.F.H.B := by nums
  simp only [Spec.Hmac.blockKey, hk, hB, show ¬ P.F.H.B < P.F.H.D by omega_arith, ite_false, List.length_append,
    List.length_replicate]
  omega_arith

theorem keyOf_length (m : Mem) : (keyOf P L m).length = P.F.H.D := by simp [keyOf, Spec.Sha256.bytesAt]

/-! ## HMAC's `init` -/

/-- The arguments of HMAC's `init`. -/
theorem initArgs_ok (hL : L.Ok) (hT : TabL P L) {t : State} (hc : Ctx L g m₀ t) :
    WP isa (.block Cfg.initArgs) t fun t' => Ctx L g m₀ t' ∧ t'.mem = t.mem ∧ t'.syms = t.syms ∧
      t'.gpr .edi = L.sc + BitVec.ofNat 32 0 ∧ t'.gpr .esi = L.sc + BitVec.ofNat 32 192 ∧
      t'.gpr .edx = L.F + BitVec.ofNat 32 0 ∧ t'.gpr .ecx = BitVec.ofNat 32 P.F.H.D ∧
      t'.gpr .ebx = L.sc + BitVec.ofNat 32 384 := by
  rw [Cfg.initArgs, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (scr_ok hL hc (d := .edi) (by decide) 0) fun u₁ h₁ => ?_
  refine WP.mono (scr_ok hL h₁.ctx (d := .esi) (by decide) 192) fun u₂ h₂ => ?_
  refine WP.mono (fr_ok hL h₂.ctx (d := .edx) (by decide) 0) fun u₃ h₃ => ?_
  refine WP.mono (ldF_ok hL h₃.ctx (d := .ecx) (by decide) (o := fDl) (by decide)) fun u₄ h₄ => ?_
  refine WP.mono (scr_ok hL h₄.ctx (d := .ebx) (by decide) 384) fun u₅ h₅ => ?_
  refine ⟨h₅.ctx, by rw [h₅.mem, h₄.mem, h₃.mem, h₂.mem, h₁.mem], by rw [h₅.syms, h₄.syms, h₃.syms, h₂.syms, h₁.syms],
    ?_, ?_, ?_, ?_, h₅.val⟩
  · rw [h₅.keep _ (by decide), h₄.keep _ (by decide), h₃.keep _ (by decide), h₂.keep _ (by decide), h₁.val]
  · rw [h₅.keep _ (by decide), h₄.keep _ (by decide), h₃.keep _ (by decide), h₂.val]
  · rw [h₅.keep _ (by decide), h₄.keep _ (by decide), h₃.val]
  · rw [h₅.keep _ (by decide), h₄.val]; exact h₃.ctx.dl hT

/-- The arguments of HMAC's `init` for a key of any length, which the table
holds: the states, the key `K` of `D` bytes in the frame, and `W + S` words
of working space in `scratch`; the frame of its arguments, its return
address and the 76 bytes it uses below that are the calls' (`below_F100`). -/
theorem anyA (hL : L.Ok) {u : State} (hcu : Ctx L g m₀ u) (hdi : u.gpr .edi = L.sc + BitVec.ofNat 32 0)
    (hsi : u.gpr .esi = L.sc + BitVec.ofNat 32 192) (hdx : u.gpr .edx = L.F + BitVec.ofNat 32 0)
    (hcx : u.gpr .ecx = BitVec.ofNat 32 P.F.H.D) (hbp : u.gpr .ebx = L.sc + BitVec.ofNat 32 384) :
    AnyArgs P.ok.hH.SH (P.F.W + P.F.H.S) u (L.sc + BitVec.ofNat 32 0) (L.sc + BitVec.ofNat 32 192)
      (L.F + BitVec.ofNat 32 0) (L.sc + BitVec.ofNat 32 384) P.F.H.D .ebx := by
  have hS := P.ok.hH.hS
  have nc := hL.nc
  have nB := hL.nB
  obtain hsp : Proof.Pbkdf2.Whole.X86.Any.stk100 u = L.CALLS := by
    show below (u.gpr .esp) 100 = _; rw [hcu.esp, hL.below_F100]
  obtain hk : (L.F + BitVec.ofNat 32 0).setWidth 64 = L.B + BitVec.ofNat 64 76 := hL.frv (by omega_arith)
  exact
    { edi := hdi, esi := hsi, edx := hdx, ecx := hcx, ebp := hbp
      kl32 := by nums
      sp := by rw [hcu.esp, hL.FN]; have := hL.e612; omega_arith
      cr := hcu.covers fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨L.FR, by simp, within_frv hL (by nums)⟩
      cw := hcu.coversW fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;>
          exact ⟨L.SCR, by simp, within_scr hL (by omega_arith) (by first | nums | (rw [hS]; nums))⟩
      i_o := hL.scr_disj (by rw [hS]; nums) (by omega_arith) (by omega_arith) (by rw [hS]; nums) (by rw [hS]; nums)
      i_k := (hL.fr_scr (by nums) (by omega_arith) (by rw [hS]; nums)).symm
      i_s := hL.scr_disj (by rw [hS]; nums) (by omega_arith) (by omega_arith) (by rw [hS]; nums) (by nums)
      o_k := (hL.fr_scr (by nums) (by omega_arith) (by rw [hS]; nums)).symm
      o_s := hL.scr_disj (by rw [hS]; nums) (by omega_arith) (by omega_arith) (by rw [hS]; nums) (by nums)
      k_s := hL.fr_scr (by nums) (by omega_arith) (by nums)
      b_i := by rw [hsp, hL.scrv (by omega_arith)]; exact hL.calls_scr (by rw [hS]; nums)
      b_o := by rw [hsp, hL.scrv (by omega_arith)]; exact hL.calls_scr (by rw [hS]; nums)
      b_k := by rw [hsp, hk]; exact Lay.CALLS_disj (by omega_arith) (by nums)
      b_s := by rw [hsp, hL.scrv (by omega_arith)]; exact hL.calls_scr (by nums)
      ni := by rw [hL.scrN (by omega_arith), hS]; nums
      no := by rw [hL.scrN (by omega_arith), hS]; nums
      nk := by rw [hL.frN (by omega_arith)]; have := hL.e28; have := hL.e588; nums
      nsc := by rw [hL.scrN (by omega_arith)]; nums }

/-- HMAC's `init` with the key `K` in the frame: HMAC's states for its block key. -/
theorem init_step (hL : L.Ok) (hT : TabL P L) {t : State} (hc : Ctx L g m₀ t) :
    WP isa (cfgOf P).initK t fun u => St P L g m₀ (Spec.Hmac.blockKey P.ok.hH.SH.H (keyOf P L t.mem)) [] u ∧
      Frame (W L) t.mem u.mem := by
  refine WP.seq (WP.mono (initArgs_ok hL hT hc) fun u ⟨hcu, hmu, hsu, hdi, hsi, hdx, hcx, hbp⟩ => ?_)
  have hok := hcu.tabOk
  have htm := hcu.tabMem
  rw [hT.1, hT.2] at hok
  rw [hT.1] at htm
  refine tcall_ok hL hcu (j := 0) (by decide) htm.1 hok.i fun hl => ?_
  obtain a := anyA (P := P) hL hcu hdi hsi hdx hcx hbp
  have hS := P.ok.hH.hS
  refine WP.of_syms (any_frameB P.reprOK P.anySU a
    (CallBody.load P.any.ok P.anySp ViewOnly.sig (by decide) (by decide) hl) fun v hrd hwr hcs hf hi ho => ?_)
  obtain hsafe : ∀ r ∈ [(⟨(L.sc + BitVec.ofNat 32 0).setWidth 64, P.ok.hH.SH.stateBytes⟩ : Region),
      ⟨(L.sc + BitVec.ofNat 32 192).setWidth 64, P.ok.hH.SH.stateBytes⟩,
      ⟨(L.sc + BitVec.ofNat 32 384).setWidth 64, (P.F.W + P.F.H.S) * 8⟩], Region.Sub r ⟨L.scr, 3792⟩ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact scr_work' hL (by omega_arith) (by first | nums | (rw [hS]; nums))
  obtain hk : Spec.Sha256.bytesAt u.mem ((L.F + BitVec.ofNat 32 0).setWidth 64) P.F.H.D = keyOf P L t.mem := by
    rw [hmu, hL.frv (by omega_arith)]
  obtain hb : Proof.Pbkdf2.Whole.X86.Any.stk100 u = L.CALLS := by
    show below (u.gpr .esp) 100 = _; rw [hcu.esp, hL.below_F100]
  refine fun hsy => ⟨⟨hcu.keep (hsy := hsy) hL hrd hwr (hcs .esp (by decide)) hf fun r hr => ?_,
    blockKey_length (keyOf_length _), by simp, ?_, ?_⟩, ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact .inr (.inl (sub_trans (hsafe r hr) (Region.sub_prefix (by omega_arith))))
    · simp only [List.mem_singleton] at hr; subst hr
      rw [hb]; exact safe_calls L (sub_refl _)
  · rw [← hL.scrv (by omega_arith), ← hk, List.append_nil]; exact hi
  · rw [← hL.scrv (by omega_arith), ← hk]; exact ho
  · rw [← hmu]
    exact hf.sub fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · exact ⟨⟨L.scr, 3792⟩, by simp, hsafe r hr⟩
      · simp only [List.mem_singleton] at hr; subst hr
        exact ⟨L.CALLS, by simp, by rw [hb]; exact sub_refl _⟩

/-! ## The streaming `update` -/

/-- The arguments of the streaming `update` with `V`. -/
theorem updVArgs_ok (hL : L.Ok) (hT : TabL P L) {u : State} (hc : Ctx L g m₀ u) :
    WP isa (.block Cfg.updVArgs) u fun u' => Ctx L g m₀ u' ∧ u'.mem = u.mem ∧ u'.syms = u.syms ∧
      u'.gpr .edi = L.sc + BitVec.ofNat 32 0 ∧ u'.gpr .esi = BitVec.ofNat 32 P.F.H.B ∧ u'.gpr .eax = 0 ∧
      u'.gpr .edx = L.F + BitVec.ofNat 32 fV ∧ u'.gpr .ecx = BitVec.ofNat 32 P.F.H.D ∧
      u'.gpr .ebx = L.sc + BitVec.ofNat 32 384 := by
  rw [Cfg.updVArgs, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (scr_ok hL hc (d := .edi) (by decide) 0) fun u₁ h₁ => ?_
  rw [show ([.mov .esi (.mem (stk fBl)), .mov .eax (.imm 0)] : List Instr) =
    [.mov .esi (.mem (stk fBl))] ++ [.mov .eax (.imm 0)] from rfl, WP.block_append_iff]
  refine WP.mono (ldF_ok hL h₁.ctx (d := .esi) (by decide) (o := fBl) (by decide)) fun u₂ h₂ => ?_
  refine WP.mono (movi_ok hL h₂.ctx (d := .eax) (by decide) 0) fun u₂' h₂' => ?_
  refine WP.mono (fr_ok hL h₂'.ctx (d := .edx) (by decide) fV) fun u₃ h₃ => ?_
  refine WP.mono (ldF_ok hL h₃.ctx (d := .ecx) (by decide) (o := fDl) (by decide)) fun u₄ h₄ => ?_
  refine WP.mono (scr_ok hL h₄.ctx (d := .ebx) (by decide) 384) fun u₅ h₅ => ?_
  refine ⟨h₅.ctx, by rw [h₅.mem, h₄.mem, h₃.mem, h₂'.mem, h₂.mem, h₁.mem],
    by rw [h₅.syms, h₄.syms, h₃.syms, h₂'.syms, h₂.syms, h₁.syms], ?_, ?_, ?_, ?_, ?_, h₅.val⟩
  · rw [h₅.keep _ (by decide), h₄.keep _ (by decide), h₃.keep _ (by decide), h₂'.keep _ (by decide),
      h₂.keep _ (by decide), h₁.val]
  · rw [h₅.keep _ (by decide), h₄.keep _ (by decide), h₃.keep _ (by decide), h₂'.keep _ (by decide), h₂.val,
      h₁.mem]; exact hc.bl hT
  · rw [h₅.keep _ (by decide), h₄.keep _ (by decide), h₃.keep _ (by decide), h₂'.val]
  · rw [h₅.keep _ (by decide), h₄.keep _ (by decide), h₃.val]
  · rw [h₅.keep _ (by decide), h₄.val]; exact h₃.ctx.dl hT

/-- The arguments of the streaming `update` with the message's `len` bytes. -/
theorem updMArgs_ok (hL : L.Ok) (hT : TabL P L) {u : State} (hc : Ctx L g m₀ u) (len : Nat) :
    WP isa (.block (Cfg.updMArgs len)) u fun u' => Ctx L g m₀ u' ∧ u'.mem = u.mem ∧ u'.syms = u.syms ∧
      u'.gpr .edi = L.sc + BitVec.ofNat 32 0 ∧ u'.gpr .esi = BitVec.ofNat 32 (P.F.H.B + P.F.H.D) ∧
      u'.gpr .eax = 0 ∧ u'.gpr .edx = L.sc + BitVec.ofNat 32 sMsg ∧ u'.gpr .ecx = BitVec.ofNat 32 len ∧
      u'.gpr .ebx = L.sc + BitVec.ofNat 32 384 := by
  rw [Cfg.updMArgs, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (scr_ok hL hc (d := .edi) (by decide) 0) fun u₁ h₁ => ?_
  rw [show ([.mov .esi (.mem (stk fBl)), .alu .add .esi (.mem (stk fDl)), .mov .eax (.imm 0)] : List Instr) =
    [.mov .esi (.mem (stk fBl))] ++ [.alu .add .esi (.mem (stk fDl))] ++ [.mov .eax (.imm 0)] from rfl,
    WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (ldF_ok hL h₁.ctx (d := .esi) (by decide) (o := fBl) (by decide)) fun u₂ h₂ => ?_
  refine WP.mono (addF_ok hL h₂.ctx (d := .esi) (by decide) (o := fDl) (by decide)) fun u₂' h₂' => ?_
  refine WP.mono (movi_ok hL h₂'.ctx (d := .eax) (by decide) 0) fun v₂ i₂ => ?_
  refine WP.mono (scr_ok hL i₂.ctx (d := .edx) (by decide) sMsg) fun u₃ h₃ => ?_
  refine WP.mono (movi_ok hL h₃.ctx (d := .ecx) (by decide) _) fun u₄ h₄ => ?_
  refine WP.mono (scr_ok hL h₄.ctx (d := .ebx) (by decide) 384) fun u₅ h₅ => ?_
  refine ⟨h₅.ctx, by rw [h₅.mem, h₄.mem, h₃.mem, i₂.mem, h₂'.mem, h₂.mem, h₁.mem],
    by rw [h₅.syms, h₄.syms, h₃.syms, i₂.syms, h₂'.syms, h₂.syms, h₁.syms], ?_, ?_, ?_, ?_, ?_, h₅.val⟩
  · rw [h₅.keep _ (by decide), h₄.keep _ (by decide), h₃.keep _ (by decide), i₂.keep _ (by decide),
      h₂'.keep _ (by decide), h₂.keep _ (by decide), h₁.val]
  · rw [h₅.keep _ (by decide), h₄.keep _ (by decide), h₃.keep _ (by decide), i₂.keep _ (by decide), h₂'.val,
      h₂.val, h₂.mem, h₁.mem, hc.bl hT, hc.dl hT, BitVec.ofNat_add_ofNat]
  · rw [h₅.keep _ (by decide), h₄.keep _ (by decide), h₃.keep _ (by decide), i₂.val]
  · rw [h₅.keep _ (by decide), h₄.keep _ (by decide), h₃.val]
  · rw [h₅.keep _ (by decide), h₄.val]

/-- The arguments of the streaming `update`. -/
theorem updA (hL : L.Ok) {w : State} (hcw : Ctx L g m₀ w) {dv : BitVec 32} {len : Nat} (hd : DataOk L dv len)
    (hlen : len ≤ 256) {c : Nat} (hdi : w.gpr .edi = L.sc + BitVec.ofNat 32 0)
    (hsi : w.gpr .esi = BitVec.ofNat 32 c) (hax : w.gpr .eax = 0) (hdx : w.gpr .edx = dv)
    (hcx : w.gpr .ecx = BitVec.ofNat 32 len) (hbp : w.gpr .ebx = L.sc + BitVec.ofNat 32 384) :
    UpdArgs P.ok.hH w .esi .edi (L.sc + BitVec.ofNat 32 0) dv (L.sc + BitVec.ofNat 32 384)
      (BitVec.ofNat 32 c) len .ebx := by
  obtain hsp : Region.Sub (Proof.Pbkdf2.Stream.X86.stk w) (below L.F 76) := by
    show Region.Sub (below (w.gpr .esp) 48) _; rw [hcw.esp]; exact hL.below48
  exact
    { hst := hdi, hlo := hsi, eax := hax, ecx := hcx, edx := hdx, ebp := hbp, hr := by decide, hl := by decide
      hlen := by omega_arith
      sp48 := by rw [hcw.esp, hL.FN]; have := hL.e588; omega_arith
      cd := hcw.covers fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact hd.within hL
      cw := hcw.coversW fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> exact ⟨L.SCR, by simp, within_scr hL (by omega_arith) (by nums)⟩
      st_sc := hL.scr_disj (by nums) (by omega_arith) (by omega_arith) (by nums) (by nums)
      d_st := hd.work hL (by nums)
      d_sc := hd.work hL (by nums)
      b_st := (hL.low_scr' (by omega_arith) (by nums)).sub_left hsp
      b_d := (hd.low hL).sub_left hsp
      b_sc := (hL.low_scr' (by omega_arith) (by nums)).sub_left hsp
      nst := by rw [hL.scrN (by omega_arith)]; have := hL.nc; nums
      nd := hd.fits hL
      nsc := by rw [hL.scrN (by omega_arith)]; have := hL.nc; nums }

/-- The table's `update` of the inner state, holding `text`, with the data. -/
theorem upd_call_ok (hL : L.Ok) (hT : TabL P L) {k0 text : List Byte} {u : State} (hu : St P L g m₀ k0 text u)
    {dv : BitVec 32} {len : Nat} (hd : DataOk L dv len) (hlen : len ≤ 256) (htl : text.length + len ≤ 512)
    (hdi : u.gpr .edi = L.sc + BitVec.ofNat 32 0) (hsi : u.gpr .esi = BitVec.ofNat 32 (P.F.H.B + text.length))
    (hax : u.gpr .eax = 0) (hdx : u.gpr .edx = dv) (hcx : u.gpr .ecx = BitVec.ofNat 32 len)
    (hbp : u.gpr .ebx = L.sc + BitVec.ofNat 32 384) :
    WP isa (Cfg.tcall 1 P.f.upd upd6) u fun u' =>
      St P L g m₀ k0 (text ++ Spec.Sha256.bytesAt u.mem (dv.setWidth 64) len) u' ∧ Frame (W L) u.mem u'.mem := by
  have hc := hu.ctx
  have hok := hc.tabOk
  have htm := hc.tabMem
  rw [hT.1, hT.2] at hok
  rw [hT.1] at htm
  refine tcall_ok hL hc (j := 1) (by decide) htm.2.1 hok.u fun hl => ?_
  have hcw := hc
  have hmw : u.mem = u.mem := rfl
  obtain hsp : Region.Sub (Proof.Pbkdf2.Stream.X86.stk u) (below L.F 76) := by
    show Region.Sub (below (u.gpr .esp) 48) _; rw [hcw.esp]; exact hL.below48
  obtain a := updA (P := P) hL hcw hd hlen hdi hsi hax hdx hcx hbp
  refine WP.of_syms (upd_frameB P.ok.hH (CallBody.load P.ok.hH.upd.1 P.ok.hH.updSp (updK_view _ _ _) (by decide)
    (by decide) hl) a fun w' af hr hsy => ?_)
  obtain hws : ∀ r ∈ [(⟨(L.sc + BitVec.ofNat 32 0).setWidth 64, P.F.H.S⟩ : Region),
      ⟨(L.sc + BitVec.ofNat 32 384).setWidth 64, P.ok.hH.Wb⟩], Region.Sub r ⟨L.scr, 3792⟩ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact scr_work' hL (by omega_arith) (by nums)
  obtain h76 : Region.Sub (below L.F 76) ⟨L.B, 76⟩ := by rw [hL.below_F]; exact sub_refl _
  obtain hf' : Frame (W L) u.mem w'.mem := af.frame.sub fun r hr => by
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨⟨L.scr, 3792⟩, by simp, hws r hr⟩
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨L.CALLS, by simp, sub_trans hsp (sub_trans h76 (Lay.sub_CALLS (Nat.le_refl _)))⟩
  have hkl := hu.klen
  have hS := P.ok.hH.hS
  refine ⟨⟨hcw.keep (hsy := hsy) hL af.rd af.wr (af.cs .esp (by decide)) af.frame fun r hr => ?_, hkl,
    by simp [Spec.Sha256.bytesAt]; omega_arith, ?_, ?_⟩, hmw ▸ hf'⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact .inr (.inl (sub_trans (hws r hr) (Region.sub_prefix (by omega_arith))))
    · simp only [List.mem_singleton] at hr; subst hr
      exact .inr (.inr (.inl (sub_trans hsp (sub_trans h76 (Lay.sub_LOW' (by omega_arith))))))
  · rw [← hmw, ← List.append_assoc, ← hL.scrv (by omega_arith)]
    refine hr _ (by rw [hL.scrv (by omega_arith)]; exact hmw ▸ hu.inner) ?_
    rw [List.length_append, xorPad_length, hkl, Proof.Pbkdf2.Stream.X86.zero_append_ofNat (by nums)]
  · refine P.reprOK u.mem w'.mem _ _ _ (fun i hi => ?_) (hmw ▸ hu.outer)
    refine Frame.bytes (R := ⟨L.scr + BitVec.ofNat 64 192, P.ok.hH.SH.stateBytes⟩) af.frame (fun r hr => ?_)
      (by show P.ok.hH.SH.stateBytes ≤ 2 ^ 64; rw [hS]; nums) hi
    rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [hS]
      rcases hr with rfl | rfl <;> (rw [hL.scrv (by omega_arith)]; exact Offset.disjoint _ (by nums) (by nums) (by nums))
    · simp only [List.mem_singleton] at hr; subst hr
      rw [← hL.scrv (by omega_arith)]
      exact ((hL.low_scr' (by omega_arith) (by rw [hS]; nums)).sub_left hsp).symm

/-- The inner state, for the key `K₀`, updated with `V`. -/
theorem updV_step (hL : L.Ok) (hT : TabL P L) {k0 : List Byte} {u : State} (hu : St P L g m₀ k0 [] u) :
    WP isa (cfgOf P).updV u fun u' =>
      St P L g m₀ k0 (Spec.Sha256.bytesAt u.mem (L.B + BitVec.ofNat 64 140) P.F.H.D) u' ∧
      Frame (W L) u.mem u'.mem := by
  refine WP.seq (WP.mono (updVArgs_ok hL hT hu.ctx) fun w ⟨hcw, hmw, _, hdi, hsi, hax, hdx, hcx, hbp⟩ => ?_)
  obtain hw : St P L g m₀ k0 [] w := ⟨hcw, hu.klen, hu.tlen, hmw ▸ hu.inner, hmw ▸ hu.outer⟩
  refine WP.mono (upd_call_ok hL hT hw (len := P.F.H.D)
    (.inl ⟨fV, rfl, by simp only [fV]; nums⟩) (by nums) (by simp; nums) hdi (by simpa using hsi) hax hdx hcx hbp)
    fun u' ⟨hs, hf⟩ => ?_
  rw [List.nil_append, hmw, hL.frv (by decide)] at hs
  exact ⟨hs, hmw ▸ hf⟩

/-- The inner state, for the key `K₀`, holding `text`, updated with the message's `len` bytes. -/
theorem updM_step (hL : L.Ok) (hT : TabL P L) {k0 text : List Byte} {u : State}
    (hu : St P L g m₀ k0 text u) (ht : text.length = P.F.H.D) {len : Nat} (hlen : len ≤ 256) :
    WP isa ((cfgOf P).updM len) u fun u' =>
      St P L g m₀ k0 (text ++ Spec.Sha256.bytesAt u.mem (L.scr + BitVec.ofNat 64 sMsg) len) u' ∧
      Frame (W L) u.mem u'.mem := by
  refine WP.seq (WP.mono (updMArgs_ok hL hT hu.ctx len)
    fun w ⟨hcw, hmw, _, hdi, hsi, hax, hdx, hcx, hbp⟩ => ?_)
  obtain hw : St P L g m₀ k0 text w := ⟨hcw, hu.klen, hu.tlen, hmw ▸ hu.inner, hmw ▸ hu.outer⟩
  refine WP.mono (upd_call_ok hL hT hw (len := len) (.inr ⟨sMsg, rfl, by decide, by simp only [sMsg]; omega_arith⟩)
    hlen (by rw [ht]; nums) hdi (by rw [hsi, ht]) hax hdx hcx hbp) fun u' ⟨hs, hf⟩ => ?_
  rw [hmw, hL.scrv (by decide)] at hs
  exact ⟨hs, hmw ▸ hf⟩

/-! ## HMAC's `finalize` -/

theorem finArgs_ok (hL : L.Ok) (hT : TabL P L) {u : State} (hc : Ctx L g m₀ u) (len dst : Nat) :
    WP isa (.block (Cfg.finArgs len dst)) u
      fun u' => Ctx L g m₀ u' ∧ u'.mem = u.mem ∧ u'.syms = u.syms ∧ u'.gpr .edx = L.sc + BitVec.ofNat 32 0 ∧
        u'.gpr .esi = L.sc + BitVec.ofNat 32 192 ∧ u'.gpr .eax = BitVec.ofNat 32 (P.F.H.B + P.F.H.D + len) ∧
        u'.gpr .ecx = 0 ∧ u'.gpr .edi = L.F + BitVec.ofNat 32 dst ∧ u'.gpr .ebx = L.sc + BitVec.ofNat 32 384 := by
  rw [Cfg.finArgs, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (scr_ok hL hc (d := .edx) (by decide) 0) fun u₁ h₁ => ?_
  refine WP.mono (scr_ok hL h₁.ctx (d := .esi) (by decide) 192) fun u₂ h₂ => ?_
  rw [show ([.mov .eax (.mem (stk fBl)), .alu .add .eax (.mem (stk fDl)),
      .alu .add .eax (.imm (BitVec.ofNat 32 len)), .mov .ecx (.imm 0)] : List Instr) =
    [.mov .eax (.mem (stk fBl))] ++ [.alu .add .eax (.mem (stk fDl))] ++
      [.alu .add .eax (.imm (BitVec.ofNat 32 len))] ++ [.mov .ecx (.imm 0)] from rfl, WP.block_append_iff,
    WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (ldF_ok hL h₂.ctx (d := .eax) (by decide) (o := fBl) (by decide)) fun u₃ h₃ => ?_
  refine WP.mono (addF_ok hL h₃.ctx (d := .eax) (by decide) (o := fDl) (by decide)) fun v₃ i₃ => ?_
  refine WP.mono (addI_ok hL i₃.ctx (d := .eax) (by decide) _) fun w₃ j₃ => ?_
  refine WP.mono (movi_ok hL j₃.ctx (d := .ecx) (by decide) 0) fun x₃ k₃ => ?_
  refine WP.mono (fr_ok hL k₃.ctx (d := .edi) (by decide) dst) fun u₄ h₄ => ?_
  refine WP.mono (scr_ok hL h₄.ctx (d := .ebx) (by decide) 384) fun u₅ h₅ => ?_
  obtain hm2 : u₂.mem = u.mem := by rw [h₂.mem, h₁.mem]
  refine ⟨h₅.ctx, by rw [h₅.mem, h₄.mem, k₃.mem, j₃.mem, i₃.mem, h₃.mem, hm2],
    by rw [h₅.syms, h₄.syms, k₃.syms, j₃.syms, i₃.syms, h₃.syms, h₂.syms, h₁.syms], ?_, ?_, ?_, ?_, ?_, h₅.val⟩
  · rw [h₅.keep _ (by decide), h₄.keep _ (by decide), k₃.keep _ (by decide), j₃.keep _ (by decide),
      i₃.keep _ (by decide), h₃.keep _ (by decide), h₂.keep _ (by decide), h₁.val]
  · rw [h₅.keep _ (by decide), h₄.keep _ (by decide), k₃.keep _ (by decide), j₃.keep _ (by decide),
      i₃.keep _ (by decide), h₃.keep _ (by decide), h₂.val]
  · rw [h₅.keep _ (by decide), h₄.keep _ (by decide), k₃.keep _ (by decide), j₃.val, i₃.val, h₃.val,
      h₃.mem, hm2, hc.bl hT, hc.dl hT, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
  · rw [h₅.keep _ (by decide), h₄.keep _ (by decide), k₃.val]
  · rw [h₅.keep _ (by decide), h₄.val]

/-- The arguments of HMAC's `finalize`. -/
theorem finA (hL : L.Ok) {w : State} (hcw : Ctx L g m₀ w) {cnt dst : Nat} (hdst : dst + P.F.H.D ≤ 128)
    (hdx : w.gpr .edx = L.sc + BitVec.ofNat 32 0) (hsi : w.gpr .esi = L.sc + BitVec.ofNat 32 192)
    (hax : w.gpr .eax = BitVec.ofNat 32 cnt) (hcx : w.gpr .ecx = 0)
    (hdi : w.gpr .edi = L.F + BitVec.ofNat 32 dst) (hbp : w.gpr .ebx = L.sc + BitVec.ofNat 32 384) :
    HfArgs P.ok.hH.SH P.ok.Wf w (L.sc + BitVec.ofNat 32 0) (L.sc + BitVec.ofNat 32 192)
      (BitVec.ofNat 32 cnt) 0 (L.F + BitVec.ofNat 32 dst) (L.sc + BitVec.ofNat 32 384) .ebx := by
  have hS := P.ok.hH.hS
  have hD := P.ok.hH.hD
  have nc := hL.nc
  obtain hsp : Proof.Pbkdf2.Whole.X86.stk w = below L.F 76 := by
    show below (w.gpr .esp) 76 = _; rw [hcw.esp]
  exact
    { edx := hdx, esi := hsi, eax := hax, ecx := hcx, edi := hdi, ebp := hbp
      sp := by rw [hcw.esp, hL.FN]; have := hL.e588; omega_arith
      cr := hcw.covers fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨L.SCR, by simp, within_scr hL (by omega_arith) (by rw [hS]; nums)⟩
      cw := hcw.coversW fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact ⟨L.SCR, by simp, within_scr hL (by omega_arith) (by rw [hS]; nums)⟩
        · exact ⟨L.FR, by simp, within_frv hL (by rw [hD]; nums)⟩
        · exact ⟨L.SCR, by simp, within_scr hL (by omega_arith) (by nums)⟩
      i_u := hL.scr_disj (by rw [hS]; nums) (by omega_arith) (by omega_arith) (by rw [hS]; nums) (by rw [hS]; nums)
      i_o := (hL.fr_scr (by rw [hD]; nums) (by omega_arith) (by rw [hS]; nums)).symm
      i_s := hL.scr_disj (by rw [hS]; nums) (by omega_arith) (by omega_arith) (by rw [hS]; nums) (by nums)
      u_o := (hL.fr_scr (by rw [hD]; nums) (by omega_arith) (by rw [hS]; nums)).symm
      u_s := hL.scr_disj (by rw [hS]; nums) (by omega_arith) (by omega_arith) (by rw [hS]; nums) (by nums)
      o_s := hL.fr_scr (by rw [hD]; nums) (by omega_arith) (by nums)
      b_i := by rw [hsp]; exact hL.low_scr' (by omega_arith) (by rw [hS]; nums)
      b_u := by rw [hsp]; exact hL.low_scr' (by omega_arith) (by rw [hS]; nums)
      b_o := by rw [hsp]; exact hL.low_fr (by rw [hD]; nums)
      b_s := by rw [hsp]; exact hL.low_scr' (by omega_arith) (by nums)
      ni := by rw [hL.scrN (by omega_arith), hS]; nums
      nu := by rw [hL.scrN (by omega_arith), hS]; nums
      no := by rw [hL.frN (by omega_arith), hD]; have := hL.e28; have := hL.e588; nums
      nsc := by rw [hL.scrN (by omega_arith)]; nums }

/-- HMAC's `finalize`, for the key `K₀` and the text `text`, of `D + len`
bytes: the MAC in the frame at `dst`. -/
theorem fin_step (hL : L.Ok) (hT : TabL P L) {k0 text : List Byte} {u : State} (hu : St P L g m₀ k0 text u)
    {len dst : Nat} (ht : text.length = P.F.H.D + len) (hlen : len ≤ 256) (hdst : dst + P.F.H.D ≤ 128) :
    WP isa ((cfgOf P).fin len dst) u fun u' => Ctx L g m₀ u' ∧
      Frame (W L ++ [⟨L.B + BitVec.ofNat 64 (76 + dst), P.F.H.D⟩]) u.mem u'.mem ∧
      Spec.Sha256.bytesAt u'.mem (L.B + BitVec.ofNat 64 (76 + dst)) P.F.H.D =
        Spec.Hmac.hmacBlockKey P.ok.hH.SH.H k0 text := by
  refine WP.seq (WP.mono (finArgs_ok hL hT hu.ctx len dst)
    fun w ⟨hcw, hmw, _, hdx, hsi, hax, hcx, hdi, hbp⟩ => ?_)
  have hok := hcw.tabOk
  have htm := hcw.tabMem
  rw [hT.1, hT.2] at hok
  rw [hT.1] at htm
  refine tcall_ok hL hcw (j := 2) (by decide) htm.2.2 hok.f fun hl => ?_
  have hc₁ := hcw
  have hm₁ : w.mem = w.mem := rfl
  obtain a := finA (P := P) hL hc₁ (cnt := P.F.H.B + P.F.H.D + len) hdst hdx hsi hax hcx hdi hbp
  have hS := P.ok.hH.hS
  have hD := P.ok.hH.hD
  have hB := P.ok.hH.hB
  refine WP.of_syms (hf_frameB P.reprOK (by rw [hS]; nums) P.ok.hfSU a
    (CallBody.load P.ok.hf.ok P.ok.hfSp ViewOnly.sig (by decide) (by decide) hl) fun w' af hpost hsy => ?_)
  obtain hO : (L.F + BitVec.ofNat 32 dst).setWidth 64 = L.B + BitVec.ofNat 64 (76 + dst) := hL.frv (by nums)
  obtain hws : ∀ r ∈ [(⟨(L.sc + BitVec.ofNat 32 0).setWidth 64, P.ok.hH.SH.stateBytes⟩ : Region),
      ⟨(L.F + BitVec.ofNat 32 dst).setWidth 64, P.ok.hH.SH.digestBytes⟩,
      ⟨(L.sc + BitVec.ofNat 32 384).setWidth 64, P.ok.Wf * 8⟩] ++ [below (w.gpr .esp) 76],
      ∃ r' ∈ W L ++ [⟨L.B + BitVec.ofNat 64 (76 + dst), P.F.H.D⟩], Region.Sub r r' := by
    simp only [W, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, hc₁.esp, hL.below_F]
    rintro r (rfl | rfl | rfl | rfl)
    · exact ⟨⟨L.scr, 3792⟩, by simp, scr_work' hL (by omega_arith) (by rw [hS]; nums)⟩
    · exact ⟨⟨L.B + BitVec.ofNat 64 (76 + dst), P.F.H.D⟩, by simp, by rw [hO, hD]; exact sub_refl _⟩
    · exact ⟨⟨L.scr, 3792⟩, by simp, scr_work' hL (by omega_arith) (by nums)⟩
    · exact ⟨L.CALLS, by simp, Lay.sub_CALLS (Nat.le_refl _)⟩
  obtain hm : w.mem = u.mem := hm₁.trans hmw
  refine ⟨hc₁.keep (hsy := hsy) hL af.rd af.wr (af.cs .esp (by decide)) af.frame fun r hr => ?_,
    hm ▸ af.frame.sub hws, ?_⟩
  · obtain ⟨r', hr', hs⟩ := hws r hr
    simp only [W, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · exact .inr (.inl (sub_trans hs (Region.sub_prefix (by omega_arith))))
    · exact safe_calls L hs
    · exact (safe_low L (by nums)).of_sub hs
  · have hk := hu.klen
    have := hpost k0 text (by rw [hk, hB]) (by rw [hk]; have := hu.tlen; nums)
      (by rw [hL.scrv (by omega_arith)]; exact hm ▸ hu.inner)
      (by rw [hB, ht, Proof.Pbkdf2.Stream.X86.zero_append_ofNat (by nums)]; congr 1; omega_arith)
      (by rw [hL.scrv (by omega_arith)]; exact hm ▸ hu.outer)
    rw [hO, hD] at this
    exact this

end VG.Proof.Ecdsa.Rfc6979.X86
