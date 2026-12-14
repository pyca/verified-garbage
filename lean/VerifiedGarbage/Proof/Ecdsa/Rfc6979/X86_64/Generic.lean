module

public import VerifiedGarbage.Impl.Ecdsa.Rfc6979.X86_64.Shared
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Prep
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Reduce
public import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Table
public import VerifiedGarbage.Proof.RsaOaep.X86_64.Mgf
import VerifiedGarbage.Proof.Ecdsa.Rfc6979.Bytes
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.GetElem
import VerifiedGarbage.Proof.Framework.ICall
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Hmac.Common
import VerifiedGarbage.Proof.MlKem.X86_64.Wp
import VerifiedGarbage.Proof.Weierstrass.BytesLen
import VerifiedGarbage.Proof.Weierstrass.Words
import VerifiedGarbage.Proof.X25519.X86_64.Step
meta import VerifiedGarbage.Impl.Ecdsa.Rfc6979.X86_64.Shared
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.Bytes
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Prep
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Reduce
meta import VerifiedGarbage.Proof.Ecdsa.Rfc6979.X86_64.Table
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.GetElem
meta import VerifiedGarbage.Proof.Framework.ICall
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.Framework.X86_64.Syms
meta import VerifiedGarbage.Proof.Hmac.Common
meta import VerifiedGarbage.Proof.MlKem.X86_64.Wp
meta import VerifiedGarbage.Proof.RsaOaep.X86_64.Mgf
meta import VerifiedGarbage.Proof.Weierstrass.BytesLen
meta import VerifiedGarbage.Proof.Weierstrass.Words
meta import VerifiedGarbage.Proof.X25519.X86_64.Step

/-!
# Deterministic ECDSA on x86-64: one signing function for every curve but P-521

`vg_ecdsa_rfc6979_sign` (`Cfg.driverG`) is `Cfg.body` with the size of the
scalars `Q`, the order `n`, the number of candidates and `core` read from the
caller's slots (`SlotsG`). Its steps do what `body`'s do
(`Table.lean`): the candidate's loop compares `T`'s length with `Q`'s slot
(`tStepG_ok`), and `core` is called through its slot (`try₃G_ok`).
-/

@[expose] public section

/-!
## `h`, with `Q` and `n` from the caller's slots

`vg_ecdsa_rfc6979_sign`'s `reduceG` (`Impl/Ecdsa/Rfc6979/X86_64/Shared.lean`)
computes what `reduce` does (`Reduce.lean`) by two loops over the `w` words,
reading `n`'s words from the caller's slots (`SlotsG`, in a region the code
only reads, `slotR`, one of `Lay.xr`): the first subtracts, a word at a time,
with the borrow kept in `r10` as `0` or all ones (`subBody_ok`, `subs_okG`), the
second selects by the mask that leaves in `r10` (`sels_okG`). The top word of
four bytes (`Q % 8 = 4`) is read as eight, of which the four below `X` are
zero (`xwG_eq`).
-/

namespace VG.Proof.Ecdsa.Rfc6979.X86_64

open VG VG.X86_64 VG.Impl.Ecdsa.Rfc6979.X86_64
open VG.Impl.Ecdsa.Rfc6979.X86_64.Shared (stkIx qOp subBody selBody redInit selInit reduceG xArgsG prepXG updMArgsG
  finArgsG msgG)
open VG.Impl.Ecdsa.Rfc6979.X86_64.Shared (frameBytes slotTries)
open VG.Proof.X25519.X86_64 (sbb_borrow)
open VG.Proof.Mont (word wordsVal wordsVal_lt wordsVal_succ_top Outside off ofs writeW_outside)

variable {P : RfcHash} {dn : Nat} {L : Lay dn} {g : Reg → BitVec 64} {m₀ : Mem}

/-- `[rsp + 8 r8 + d]`. -/
theorem ea_stkIx (t : State) (d : Nat) :
    t.ea (stkIx d) = t.gpr .rsp + (t.gpr .r8 * BitVec.ofNat 64 8 + BitVec.ofNat 64 d) := by
  simp only [State.ea, stkIx, ofInt_nat]
  rw [BitVec.add_assoc]

theorem ixOff (j d : Nat) : BitVec.ofNat 64 j * BitVec.ofNat 64 8 + BitVec.ofNat 64 d = BitVec.ofNat 64 (8 * j + d) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- The number of words the loops run: `⌈Q / 8⌉`. -/
abbrev wG (P : RfcHash) : Nat := (P.Q + 7) / 8

theorem wG_facts (hA : P.R.big = false) :
    3 ≤ wG P ∧ wG P ≤ P.w ∧ P.Q ≤ 8 * wG P ∧ 8 * wG P ≤ P.Q + 4 ∧
      (P.Q = 8 * wG P ∨ P.Q + 4 = 8 * wG P) := by
  obtain ⟨hQ, -, -⟩ := P.sizesA hA
  have h4 : 4 ≤ P.w := P.R.n4
  unfold wG
  omega_arith

/-- `rcx`, from `Q`: `(Q + 7) >> 3`. -/
theorem wG_bv (hA : P.R.big = false) :
    (BitVec.ofNat 64 P.Q + BitVec.ofNat 64 7) >>> 3 = BitVec.ofNat 64 (wG P) := by
  obtain ⟨-, -, h64⟩ := P.sizesA hA
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  unfold wG
  omega_arith

/-! ## The caller's slots -/

/-- The caller's slots, above the driver's return address: `core`'s address,
the number of candidates, `Q`, and `n`'s `w` words. -/
abbrev slotR (P : RfcHash) (L : Lay dn) : Region := ⟨L.B + BitVec.ofNat 64 640, 24 + 8 * P.w⟩

/-- What the slots of `Q` and of `n`'s words hold. -/
structure SlotsG (P : RfcHash) (L : Lay dn) (m : Mem) : Prop where
  tr : m.readW (L.B + BitVec.ofNat 64 648) 64 = BitVec.ofNat 64 P.I.tries
  q : m.readW (L.B + BitVec.ofNat 64 656) 64 = BitVec.ofNat 64 P.Q
  n : ∀ j < P.w, m.readW (L.B + BitVec.ofNat 64 (664 + 8 * j)) 64 = (cfgOf P).nWord j

theorem slotR_tbl (hx : slotR P L ∈ L.xr) : slotR P L ∈ L.TBLs := List.mem_append_right _ hx

/-- A word of the slots may be read. -/
theorem Ctx.inSlot {t : State} (hA : P.R.big = false) (hc : Ctx L g m₀ t) (hx : slotR P L ∈ L.xr) {d : Nat}
    (h₁ : 640 ≤ d) (h₂ : d + 8 ≤ 664 + 8 * P.w) :
    InRegions (t.rd ++ t.wr) (L.B + BitVec.ofNat 64 d) 8 := by
  obtain h6 : P.w ≤ 8 := (P.sizesA hA).2.1
  exact ⟨slotR P L, List.mem_append_left _ (by rw [hc.rd]; exact List.mem_append_right _ (slotR_tbl hx)),
    Offset.contains _ h₁ (by omega_arith) (by omega_arith)⟩

/-- A word of the slots, as on entry: the code writes none of them. -/
theorem Ctx.slotW {t : State} (hA : P.R.big = false) (hL : L.Ok) (hc : Ctx L g m₀ t) (hx : slotR P L ∈ L.xr)
    {d : Nat} (h₁ : 640 ≤ d) (h₂ : d + 8 ≤ 664 + 8 * P.w) :
    t.mem.readW (L.B + BitVec.ofNat 64 d) 64 = m₀.readW (L.B + BitVec.ofNat 64 d) 64 := by
  obtain ⟨-, tO, tS, -⟩ := hL.tbl _ (slotR_tbl hx)
  obtain tX := hL.xt _ (slotR_tbl hx)
  obtain h6 : P.w ≤ 8 := (P.sizesA hA).2.1
  exact hc.frame.readW (r := slotR P L) (Offset.contains _ h₁ (by omega_arith) (by omega_arith)) (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact tO
    · exact tS
    · exact tX) (by decide)

/-- The slots, as on entry: the code writes none of them. -/
theorem Ctx.slots {t : State} (hA : P.R.big = false) (hL : L.Ok) (hc : Ctx L g m₀ t) (hx : slotR P L ∈ L.xr)
    (hs : SlotsG P L m₀) : SlotsG P L t.mem := by
  have h4 : 4 ≤ P.w := P.R.n4
  exact ⟨by rw [hc.slotW hA hL hx (by omega_arith) (by omega_arith)]; exact hs.tr,
    by rw [hc.slotW hA hL hx (by omega_arith) (by omega_arith)]; exact hs.q,
    fun j hj => by rw [hc.slotW hA hL hx (by omega_arith) (by omega_arith)]; exact hs.n j hj⟩

/-! ## The subtraction -/

/-- Word `j` of `X` as the loop reads it: the eight bytes ending `8 j`
bytes before `X`'s end, byte-reversed. -/
def xwG (P : RfcHash) (L : Lay dn) (m : Mem) (j : Nat) : BitVec 64 :=
  bswap64 (m.readW (L.B + BitVec.ofNat 64 (336 + P.Q - 8 * j)) 64)

/-- The borrow as a mask: `0` or all ones. -/
abbrev bmask (c : Bool) : BitVec 64 := 0#64 - (BitVec.ofBool c).setWidth 64

theorem bmask_cf (c : Bool) : decide (2 ^ 64 ≤ (bmask c).toNat + (bmask c).toNat) = c := by
  cases c <;> decide

theorem bmask_sbb (x : BitVec 64) (c : Bool) : x - x - (BitVec.ofBool c).setWidth 64 = bmask c := by
  rw [BitVec.sub_self]

/-- `X` is apart from `K` and `V`: code that writes only there keeps the words the loop reads. -/
theorem xwG_kept (hA : P.R.big = false) {m m' : Mem} (h : Outside L.B 24 128 m m') {j : Nat} (hj : j < P.w) :
    xwG P L m' j = xwG P L m j := by
  obtain ⟨hQ, h6, h64⟩ := P.sizesA hA
  unfold xwG
  have h4 : 4 ≤ P.w := P.R.n4
  refine congrArg bswap64 (Proof.Weierstrass.readW_keep (d := 336 + P.Q - 8 * j) fun i hi => ?_)
  rw [← Offset.add_add]
  exact Proof.Weierstrass.keep_of_disjoint (k := 8) h (Offset.disjoint _ (.inr (by omega_arith))
    (by omega_arith) (by omega_arith)) (by omega_arith) hi (by decide)

/-- The slots are apart from `K` and `V`. -/
theorem slot_kept {m m' : Mem} (h : Outside L.B 24 128 m m') {d : Nat} (hd : 640 ≤ d) (hd' : d + 8 ≤ 2 ^ 63) :
    m'.readW (L.B + BitVec.ofNat 64 d) 64 = m.readW (L.B + BitVec.ofNat 64 d) 64 :=
  Proof.Weierstrass.readW_keep fun i hi => by
    rw [← Offset.add_add]
    exact Proof.Weierstrass.keep_of_disjoint (k := 8) h (Offset.disjoint _ (.inr (by omega_arith))
      (by omega_arith) (by omega_arith)) (by omega_arith) hi (by decide)

/-- One word of the first loop: word `j` of `X` to `V`'s place, it minus
word `j` of `n` and the borrow `c` to `K`'s, the borrow out to `r10`. -/
theorem subBody_ok (hL : L.Ok) (hA : P.R.big = false) (hx : slotR P L ∈ L.xr) (hs : SlotsG P L m₀)
    {t u : State} (hc : Ctx L g m₀ t) (ku : VG.Proof.MlKem.X86_64.Keep [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r10] t u)
    (Ou : Outside L.B 24 128 t.mem u.mem) {j : Nat} (hj : j < P.w) {c : Bool}
    (h8 : u.gpr .r8 = BitVec.ofNat 64 j)
    (hsi : u.gpr .rsi = L.B + BitVec.ofNat 64 (336 + P.Q - 8 * j))
    (h10 : u.gpr .r10 = bmask c) :
    WP isa (.block subBody) u fun u' =>
      VG.Proof.MlKem.X86_64.Keep [.rax, .r10, .rsi] u u' ∧
      u'.mem = (u.mem.writeW (off L.B (88 + 8 * j)) (xwG P L u.mem j)).writeW (off L.B (24 + 8 * j))
        (xwG P L u.mem j - (cfgOf P).nWord j - (BitVec.ofBool c).setWidth 64) ∧
      u'.gpr .r10 = bmask (decide ((xwG P L u.mem j).toNat < ((cfgOf P).nWord j).toNat + c.toNat)) ∧
      u'.gpr .rsi = L.B + BitVec.ofNat 64 (336 + P.Q - 8 * (j + 1)) := by
  obtain ⟨hQ, h6, h64⟩ := P.sizesA hA
  have h4 : 4 ≤ P.w := P.R.n4
  have he := L.he
  obtain hrsp : u.gpr .rsp = L.B + BitVec.ofNat 64 24 := (ku.gpr (by decide)).trans hc.rsp
  obtain hS := hc.slots hA hL hx hs
  obtain hX : InRegions (u.rd ++ u.wr) (L.B + BitVec.ofNat 64 (336 + P.Q - 8 * j)) 8 := by
    rw [ku.2.1, ku.2.2]; exact hc.inFr (by omega_arith) (by omega_arith)
  obtain hV : InRegions u.wr (L.B + BitVec.ofNat 64 (88 + 8 * j)) 8 := by
    rw [ku.2.2]; exact hc.inFrW (by omega_arith) (by omega_arith)
  obtain hK : InRegions u.wr (L.B + BitVec.ofNat 64 (24 + 8 * j)) 8 := by
    rw [ku.2.2]; exact hc.inFrW (by omega_arith) (by omega_arith)
  obtain hN : InRegions (u.rd ++ u.wr) (L.B + BitVec.ofNat 64 (664 + 8 * j)) 8 := by
    rw [ku.2.1, ku.2.2]; exact hc.inSlot hA hx (by omega_arith) (by omega_arith)
  obtain eV : 24 + (8 * j + 64) = 88 + 8 * j := by omega_arith
  obtain eN : 24 + (8 * j + (8 * (28 + 48) + (32 + 8 * 0))) = 664 + 8 * j := by omega_arith
  obtain eK : 24 + (8 * j + 0) = 24 + 8 * j := by omega_arith
  obtain eS : L.B + BitVec.ofNat 64 (336 + P.Q - 8 * j) - (8 : BitVec 32).signExtend 64 =
      L.B + BitVec.ofNat 64 (336 + P.Q - 8 * (j + 1)) := by
    rw [show (8 : BitVec 32).signExtend 64 = BitVec.ofNat 64 8 from rfl,
      Offset.add_ofNat_sub _ (by omega_arith), show 336 + P.Q - 8 * j - 8 = 336 + P.Q - 8 * (j + 1) by omega_arith]
  obtain eX : bswap64 (u.mem.readW (L.B + BitVec.ofNat 64 (336 + P.Q - 8 * j)) 64) = xwG P L u.mem j := rfl
  obtain hNw : (u.mem.writeW (L.B + BitVec.ofNat 64 (88 + 8 * j)) (xwG P L u.mem j)).readW
      (L.B + BitVec.ofNat 64 (664 + 8 * j)) 64 = (cfgOf P).nWord j := by
    rw [Mem.readW_writeW_sep (Offset.sep _ (.inr (by omega_arith)) (by omega_arith) (by omega_arith)) (by decide),
      slot_kept Ou (by omega_arith) (by omega_arith)]
    exact hS.n j hj
  apply WP.of_runBlock
  simp only [subBody, Shared.frameBytes, Shared.slotNG, extra, fV, fK, runBlock_cons, runStep_some, runBlock_nil,
    exec, execAlu, readSrc, State.load64, State.store64, ea_at, ea_stkIx, h8, ixOff, hsi, hrsp, Nat.add_zero,
    Offset.add_add, eV, eN, hX, hV, hK, hN, h10,
    RegUpd.gpr_setReg, RegUpd.rd_setReg, RegUpd.wr_setReg, RegUpd.mem_setReg, RegUpd.gpr_arithFlags,
    RegUpd.mem_arithFlags, RegUpd.rd_arithFlags, RegUpd.wr_arithFlags, RegUpd.cf_setReg, RegUpd.cf_arithFlags,
    Option.map_some, Option.bind_some, reduceCtorEq, ite_true, ite_false, Option.some.injEq, exists_eq_left']
  refine ⟨⟨fun r hr => ?_, by simp only [RegUpd.rd_setReg, RegUpd.rd_arithFlags],
    by simp only [RegUpd.wr_setReg, RegUpd.wr_arithFlags]⟩, ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3⟩ := hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, h1, h2, h3, ite_false]
  · simp only [off, eX, hNw, bmask_cf]
  · rw [bmask_sbb]
    simp only [eX, hNw, bmask_cf]
  · exact eS

/-- After `j` words of the first loop, from `t₁`: the number's words in
`V`'s place, the difference's in `K`'s, with the borrow `c` as `r10`'s mask. -/
def SubI (P : RfcHash) (L : Lay dn) (t₁ : State) (j : Nat) (u : State) : Prop :=
  VG.Proof.MlKem.X86_64.Keep [.rax, .r10, .rsi, .r8] t₁ u ∧ u.gpr .r8 = BitVec.ofNat 64 j ∧
    u.gpr .rsi = L.B + BitVec.ofNat 64 (336 + P.Q - 8 * j) ∧ Outside L.B 24 128 t₁.mem u.mem ∧
    (∀ i < j, word u.mem L.B (88 + 8 * i) = xwG P L t₁.mem i) ∧
    ∃ c : Bool, (j = 0 → c = false) ∧ u.gpr .r10 = bmask c ∧
      wordsVal u.mem L.B 24 j + P.R.E.C.n % 2 ^ (64 * j) = wordsVal u.mem L.B 88 j + 2 ^ (64 * j) * c.toNat

private theorem borrow_stepG {a b r x y z c d Q : Nat} (hs : a + r = b + Q * c)
    (e : x + y + c = z + 2 ^ 64 * d) : a + Q * x + (r + Q * y) = b + Q * z + 2 ^ 64 * Q * d := by
  grind

/-- The first loop: `w` words. -/
theorem subs_okG (hL : L.Ok) (hA : P.R.big = false) (hx : slotR P L ∈ L.xr) (hs : SlotsG P L m₀)
    {t t₁ : State} (hc : Ctx L g m₀ t) (k₁ : VG.Proof.MlKem.X86_64.Keep [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r10] t t₁) (hm₁ : t₁.mem = t.mem)
    (hcx : t₁.gpr .rcx = BitVec.ofNat 64 (wG P))
    (h8 : t₁.gpr .r8 = BitVec.ofNat 64 0) (hsi : t₁.gpr .rsi = L.B + BitVec.ofNat 64 (336 + P.Q))
    (h10 : t₁.gpr .r10 = bmask false) :
    WP isa (Impl.Mgf1.X86_64.byteLoop subBody (.reg .rcx)) t₁ (SubI P L t₁ (wG P)) := by
  obtain ⟨hQ, h6, h64⟩ := P.sizesA hA
  have h4 : 4 ≤ P.w := P.R.n4
  obtain ⟨g3, gw, gq, gq', gm⟩ := wG_facts hA
  refine VG.Proof.RsaOaep.X86_64.byteLoop_ok (by omega_arith)
    (VG.Proof.RsaOaep.X86_64.stepR_ok (rs := [.rax, .r10, .rsi, .r8]) (by omega_arith) t₁ (by decide) (by decide) hcx) _ ?_
    ⟨VG.Proof.MlKem.X86_64.Keep.refl _ _, h8, by rw [hsi, Nat.mul_zero, Nat.sub_zero], Outside.refl _ _ _ _,
      fun _ h => absurd h (Nat.not_lt_zero _), false, fun _ => rfl, h10, by simp [wordsVal, Nat.mod_one]⟩
  intro j hj' u ⟨ku, h8u, hsu, Ou, eu, c, hc0, h10u, hsum⟩
  obtain hj : j < P.w := by omega_arith
  refine WP.mono (subBody_ok hL hA hx hs hc ((k₁.trans ku).mono (by decide)) (by rw [← hm₁]; exact Ou) hj h8u hsu h10u) fun u₁ ⟨k₁, m₁, r₁, s₁⟩ => ?_
  obtain hx' : xwG P L u.mem j = xwG P L t₁.mem j := xwG_kept hA Ou hj
  rw [hx'] at m₁ r₁
  -- The two writes, outside each other's word and the words below `j`.
  obtain oK : Outside L.B (24 + 8 * j) 8 _ _ := writeW_outside (u.mem.writeW (off L.B (88 + 8 * j)) (xwG P L t₁.mem j))
    L.B (xwG P L t₁.mem j - (cfgOf P).nWord j - (BitVec.ofBool c).setWidth 64) (d := 24 + 8 * j) (by omega_arith)
  obtain oV : Outside L.B (88 + 8 * j) 8 _ _ := writeW_outside u.mem L.B (xwG P L t₁.mem j) (d := 88 + 8 * j)
    (by omega_arith)
  rw [← m₁] at oK
  refine ⟨(ku.trans k₁).mono (by decide), (k₁.gpr (by decide)).trans h8u, fun u₂ k₂ hm₂ h8₂ => ?_⟩
  rw [← hm₂] at oK
  obtain wK : ∀ d, d + 8 ≤ 24 + 8 * j ∨ 24 + 8 * j + 8 ≤ d → d + 8 ≤ 2 ^ 64 →
      d + 8 ≤ 88 + 8 * j ∨ 88 + 8 * j + 8 ≤ d → word u₂.mem L.B d = word u.mem L.B d := fun d h₁ h₂ h₃ => by
    rw [Proof.Mont.Outside.word oK h₁ h₂, Proof.Mont.Outside.word oV h₃ h₂]
  obtain wsK : wordsVal u₂.mem L.B 24 j = wordsVal u.mem L.B 24 j := by
    rw [Proof.Mont.Outside.wordsVal oK (.inl (by omega_arith)) (by omega_arith),
      Proof.Mont.Outside.wordsVal oV (.inl (by omega_arith)) (by omega_arith)]
  obtain wsV : wordsVal u₂.mem L.B 88 j = wordsVal u.mem L.B 88 j := by
    rw [Proof.Mont.Outside.wordsVal oK (.inr (by omega_arith)) (by omega_arith),
      Proof.Mont.Outside.wordsVal oV (.inl (by omega_arith)) (by omega_arith)]
  obtain hV : word u₂.mem L.B (88 + 8 * j) = xwG P L t₁.mem j := by
    rw [Proof.Mont.Outside.word oK (.inr (by omega_arith)) (by omega_arith), Proof.Mont.word_writeW_self]
  obtain hK : word u₂.mem L.B (24 + 8 * j) =
      xwG P L t₁.mem j - (cfgOf P).nWord j - (BitVec.ofBool c).setWidth 64 := by
    rw [hm₂, m₁, Proof.Mont.word_writeW_self]
  refine ⟨(((ku.trans k₁).trans k₂).mono (by decide)), h8₂, by rw [k₂.gpr (by decide), s₁], ?_, fun i hi => ?_,
    _, fun h => absurd h (by omega_arith), by rw [k₂.gpr (by decide), r₁], ?_⟩
  · rw [hm₂, m₁]
    exact Ou.trans (((writeW_outside _ _ _ (by omega_arith)).mono (by omega_arith) (by omega_arith)).trans
      ((writeW_outside _ _ _ (by omega_arith)).mono (by omega_arith) (by omega_arith)))
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [wK _ (.inr (by omega_arith)) (by omega_arith) (.inl (by omega_arith)), eu i hi]
    · exact hV
  · rw [wordsVal_succ_top, wordsVal_succ_top, wsK, wsV, hK, hV, n_split]
    obtain e := sbb_borrow (xwG P L t₁.mem j) ((cfgOf P).nWord j) c
    have hn : (cfgOf P).nWord j = BitVec.ofNat 64 (P.R.E.C.n >>> (64 * j)) := rfl
    rw [hn] at e ⊢
    rw [Proof.Mont.pow64_succ]
    generalize 2 ^ (64 * j) = Q at *
    exact borrow_stepG hsum e

/-! ## The selection -/

theorem sel_maskG (x d : BitVec 64) (c : Bool) : ((x ^^^ d) &&& bmask c) ^^^ d = if c then x else d := by
  rw [← bmask_sbb 0#64 c, sel_mask]

/-- One word of the second loop: word `j` of the result, by the mask
`r10`, big-endian to `rdi`, and `rdi` a word lower. -/
theorem selBody_ok (hA : P.R.big = false) {t u : State} (hc : Ctx L g m₀ t)
    (ku : VG.Proof.MlKem.X86_64.Keep [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r10] t u) {j : Nat} (hj : j < P.w) {c : Bool}
    (h8 : u.gpr .r8 = BitVec.ofNat 64 j)
    (hdi : u.gpr .rdi = L.B + BitVec.ofNat 64 (hB + P.Q - 8 * (j + 1)))
    (h10 : u.gpr .r10 = bmask c) :
    WP isa (.block selBody) u fun u' =>
      VG.Proof.MlKem.X86_64.Keep [.rax, .rdx, .rdi] u u' ∧
      u'.mem = u.mem.writeW (off L.B (hB + P.Q - 8 * (j + 1)))
        (bswap64 (if c then word u.mem L.B (88 + 8 * j) else word u.mem L.B (24 + 8 * j))) ∧
      u'.gpr .rdi = L.B + BitVec.ofNat 64 (hB + P.Q - 8 * (j + 2)) := by
  obtain ⟨hQ, h6, -⟩ := P.sizesA hA
  obtain ⟨hb₁, hb₂, hb₃, hb₄, -, -, -⟩ := hb_facts (L := L) hA
  have he := L.he
  obtain hrsp : u.gpr .rsp = L.B + BitVec.ofNat 64 24 := (ku.gpr (by decide)).trans hc.rsp
  obtain hV : InRegions (u.rd ++ u.wr) (L.B + BitVec.ofNat 64 (88 + 8 * j)) 8 := by
    rw [ku.2.1, ku.2.2]; exact hc.inFr (by omega_arith) (by omega_arith)
  obtain hK : InRegions (u.rd ++ u.wr) (L.B + BitVec.ofNat 64 (24 + 8 * j)) 8 := by
    rw [ku.2.1, ku.2.2]; exact hc.inFr (by omega_arith) (by omega_arith)
  obtain hH : InRegions u.wr (L.B + BitVec.ofNat 64 (hB + P.Q - 8 * (j + 1))) 8 := by
    rw [ku.2.2]; exact hc.inFrW (by omega_arith) (by omega_arith)
  obtain eV : 24 + (8 * j + 64) = 88 + 8 * j := by omega_arith
  obtain eS : L.B + BitVec.ofNat 64 (hB + P.Q - 8 * (j + 1)) - (8 : BitVec 32).signExtend 64 =
      L.B + BitVec.ofNat 64 (hB + P.Q - 8 * (j + 2)) := by
    rw [show (8 : BitVec 32).signExtend 64 = BitVec.ofNat 64 8 from rfl,
      Offset.add_ofNat_sub _ (by omega_arith), show hB + P.Q - 8 * (j + 1) - 8 = hB + P.Q - 8 * (j + 2) by omega_arith]
  apply WP.of_runBlock
  simp only [selBody, fV, fK, runBlock_cons, runStep_some, runBlock_nil,
    exec, execAlu, readSrc, State.load64, State.store64, ea_at, ea_stkIx, h8, ixOff, hdi, hrsp, Nat.add_zero,
    Offset.add_add, eV, hV, hK, hH, h10,
    RegUpd.gpr_setReg, RegUpd.rd_setReg, RegUpd.wr_setReg, RegUpd.mem_setReg, RegUpd.gpr_arithFlags,
    RegUpd.mem_arithFlags, RegUpd.rd_arithFlags, RegUpd.wr_arithFlags,
    Option.map_some, Option.bind_some, reduceCtorEq, ite_true, ite_false, Option.some.injEq, exists_eq_left']
  refine ⟨⟨fun r hr => ?_, by simp only [RegUpd.rd_setReg, RegUpd.rd_arithFlags],
    by simp only [RegUpd.wr_setReg, RegUpd.wr_arithFlags]⟩, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h1, h2, h3⟩ := hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, h1, h2, h3, ite_false]
  · simp only [off, Proof.Mont.word, sel_maskG]
  · exact eS

/-- After `j` words of the second loop, from `t₂`, with the mask of `c` in `r10`. -/
def SelI (P : RfcHash) (L : Lay dn) (c : Bool) (t₂ : State) (j : Nat) (u : State) : Prop :=
  VG.Proof.MlKem.X86_64.Keep [.rax, .rdx, .rdi, .r8] t₂ u ∧ u.gpr .r8 = BitVec.ofNat 64 j ∧
    u.gpr .rdi = L.B + BitVec.ofNat 64 (hB + P.Q - 8 * (j + 1)) ∧
    Outside L.B (hB + P.Q - 8 * wG P) (8 * wG P) t₂.mem u.mem ∧
    ∀ i < j, word u.mem L.B (hB + P.Q - 8 * (i + 1)) =
      bswap64 (word t₂.mem L.B ((if c then 88 else 24) + 8 * i))

/-- The second loop: `w` words. -/
theorem sels_okG (hA : P.R.big = false) {t t₂ : State} (hc : Ctx L g m₀ t)
    (k₂ : VG.Proof.MlKem.X86_64.Keep [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r10] t t₂) {c : Bool}
    (hcx : t₂.gpr .rcx = BitVec.ofNat 64 (wG P)) (h8 : t₂.gpr .r8 = BitVec.ofNat 64 0)
    (hdi : t₂.gpr .rdi = L.B + BitVec.ofNat 64 (hB + P.Q - 8)) (h10 : t₂.gpr .r10 = bmask c) :
    WP isa (Impl.Mgf1.X86_64.byteLoop selBody (.reg .rcx)) t₂ (SelI P L c t₂ (wG P)) := by
  obtain ⟨hQ, h6, h64⟩ := P.sizesA hA
  obtain ⟨hb₁, hb₂, hb₃, hb₄, -, -, -⟩ := hb_facts (L := L) hA
  have he := L.he
  have h4 : 4 ≤ P.w := P.R.n4
  obtain ⟨g3, gw, gq, gq', gm⟩ := wG_facts hA
  refine VG.Proof.RsaOaep.X86_64.byteLoop_ok (by omega_arith)
    (VG.Proof.RsaOaep.X86_64.stepR_ok (rs := [.rax, .rdx, .rdi, .r8]) (by omega_arith) t₂ (by decide) (by decide) hcx) _ ?_
    ⟨VG.Proof.MlKem.X86_64.Keep.refl _ _, h8, hdi, Outside.refl _ _ _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  intro j hj' u ⟨ku, h8u, hdu, Ou, eu⟩
  obtain hj : j < P.w := by omega_arith
  refine WP.mono (selBody_ok hA hc ((k₂.trans ku).mono (by decide)) hj h8u hdu ((ku.gpr (by decide)).trans h10)) fun u₁ ⟨k₁, m₁, d₁⟩ => ?_
  obtain oH : Outside L.B (hB + P.Q - 8 * (j + 1)) 8 u.mem u₁.mem := by
    rw [m₁]; exact writeW_outside _ _ _ (by omega_arith)
  obtain hV : word u.mem L.B (88 + 8 * j) = word t₂.mem L.B (88 + 8 * j) :=
    Proof.Mont.Outside.word Ou (.inl (by omega_arith)) (by omega_arith)
  obtain hK : word u.mem L.B (24 + 8 * j) = word t₂.mem L.B (24 + 8 * j) :=
    Proof.Mont.Outside.word Ou (.inl (by omega_arith)) (by omega_arith)
  refine ⟨(ku.trans k₁).mono (by decide), (k₁.gpr (by decide)).trans h8u, fun u₂ k₂ hm₂ h8₂ => ?_⟩
  refine ⟨((ku.trans k₁).trans k₂).mono (by decide), h8₂, by rw [k₂.gpr (by decide), d₁], ?_, fun i hi => ?_⟩
  · rw [hm₂]
    exact Ou.trans (oH.mono (by omega_arith) (by omega_arith))
  · rw [hm₂]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [Proof.Mont.Outside.word oH (by omega_arith) (by omega_arith), eu i hi]
    · rw [m₁, Proof.Mont.word_writeW_self, hV, hK]
      cases c <;> rfl

/-! ## The top word -/

theorem cat8_zero (b4 b5 b6 b7 : BitVec 8) :
    (0#8 ++ 0#8 ++ 0#8 ++ 0#8 ++ b4 ++ b5 ++ b6 ++ b7 : BitVec 64) = (b4 ++ b5 ++ b6 ++ b7 : BitVec 32).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  obtain h4 := b4.isLt; have h5 := b5.isLt; have h6 := b6.isLt; have h7 := b7.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_append, BitVec.toNat_ofNat]
  simp only [← Nat.shiftLeft_add_eq_or_of_lt h5, ← Nat.shiftLeft_add_eq_or_of_lt h6,
    ← Nat.shiftLeft_add_eq_or_of_lt h7, Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
  simp only [Nat.shiftLeft_eq]
  omega_using []

theorem addB_one (B : Addr) (k : Nat) : B + BitVec.ofNat 64 k + 1 = B + BitVec.ofNat 64 (k + 1) := by
  rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega_using []

/-- A top word of four bytes, read as eight from four bytes below `X`, which are zero. -/
theorem xwG_top (m : Mem) (hz : ∀ k, 340 ≤ k → k < 344 → m (L.B + BitVec.ofNat 64 k) = 0#8) :
    bswap64 (m.readW (L.B + BitVec.ofNat 64 340) 64) = (bswap32 (m.readW (xa L) 32)).setWidth 64 := by
  rw [show bswap64 (m.readW (L.B + BitVec.ofNat 64 340) 64) = byteRev64 (m.readW (L.B + BitVec.ofNat 64 340) 64)
      from rfl, show bswap32 (m.readW (xa L) 32) = byteRev32 (m.readW (xa L) 32) from rfl,
    byteRev64_readW, byteRev32_readW]
  simp only [addB_one, xa, fX, Nat.reduceAdd]
  rw [hz 340 (by decide) (by decide), hz 341 (by decide) (by decide), hz 342 (by decide) (by decide),
    hz 343 (by decide) (by decide), cat8_zero]

/-- The words the loops read are `X`'s. -/
theorem xwG_eq (hA : P.R.big = false) (m : Mem)
    (hz : ∀ k, 340 ≤ k → k < 344 → m (L.B + BitVec.ofNat 64 k) = 0#8) {j : Nat} (hj : j < wG P) :
    xwG P L m j = xw P L m j := by
  obtain ⟨g3, gw, gq, gq', gm⟩ := wG_facts (P := P) hA
  by_cases h : 8 * (j + 1) ≤ P.Q
  · obtain e : 24 + fX + (P.Q - 8 * (j + 1)) = 336 + P.Q - 8 * j := by simp only [fX]; omega_arith
    unfold xwG xw
    simp only [h, ite_true]
    rw [xa, Offset.add_add, e]
  · obtain e : 336 + P.Q - 8 * j = 340 := by omega_using [h, gq, gq', gm, hj]
    obtain h' : ¬ P.Q ≤ 8 * j := by omega_using [h, gq, gq', gm, hj]
    unfold xwG xw
    simp only [h, h', ite_false]
    rw [e, xwG_top m hz]

/-! ## `h` -/

/-- Registers `reduceG` may change. -/
abbrev R7 : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r10]

theorem redInit_ok (hA : P.R.big = false) (hL : L.Ok) (hx : slotR P L ∈ L.xr) (hs : SlotsG P L m₀) {t : State}
    (hc : Ctx L g m₀ t) :
    WP isa (.block redInit) t fun u => u.mem = t.mem ∧ u.gpr .rcx = BitVec.ofNat 64 (wG P) ∧
      u.gpr .rsi = L.B + BitVec.ofNat 64 (336 + P.Q) ∧ u.gpr .r10 = bmask false ∧ u.gpr .r8 = BitVec.ofNat 64 0 := by
  have h4 : 4 ≤ P.w := P.R.n4
  obtain hq : InRegions (t.rd ++ t.wr) (L.B + BitVec.ofNat 64 656) 8 :=
    hc.inSlot hA hx (by omega_arith) (by omega_arith)
  obtain hS := hc.slots hA hL hx hs
  have hrsp := hc.rsp
  xrun [redInit, qOp, Shared.frameBytes, Shared.slotQ, extra, fX, ea_stk, hrsp, Offset.add_add, hq, hS.q,
    VG.Proof.MlKem.X86_64.sx_ofNat, wG_bv hA]
  rw [show BitVec.signExtend 64 (7 : BitVec 32) = BitVec.ofNat 64 7 by decide, wG_bv hA]

theorem selInit_ok (hA : P.R.big = false) (hL : L.Ok) (hx : slotR P L ∈ L.xr) (hs : SlotsG P L m₀) {t u : State}
    (hc : Ctx L g m₀ t) (ku : VG.Proof.MlKem.X86_64.Keep R7 t u) (Ou : Outside L.B 24 128 t.mem u.mem) :
    WP isa (.block selInit) u fun u' => (u'.mem = u.mem ∧ u'.gpr .rdi = L.B + BitVec.ofNat 64 (hB + P.Q - 8) ∧
      u'.gpr .r8 = BitVec.ofNat 64 0) ∧ VG.Proof.MlKem.X86_64.Keep [.rdi, .r8] u u' := by
  have h4 : 4 ≤ P.w := P.R.n4
  obtain ⟨hQ, h6, h64⟩ := P.sizesA hA
  obtain hq : InRegions (u.rd ++ u.wr) (L.B + BitVec.ofNat 64 656) 8 := by
    rw [ku.2.1, ku.2.2]; exact hc.inSlot hA hx (by omega_arith) (by omega_arith)
  obtain hS : u.mem.readW (L.B + BitVec.ofNat 64 656) 64 = BitVec.ofNat 64 P.Q := by
    rw [slot_kept Ou (by omega_arith) (by omega_arith)]; exact (hc.slots hA hL hx hs).q
  obtain hrsp : u.gpr .rsp = L.B + BitVec.ofNat 64 24 := (ku.gpr (by decide)).trans hc.rsp
  obtain e : 24 + (fH - 8) + P.Q = hB + P.Q - 8 := by simp only [hB, fH]; omega_arith
  refine VG.Proof.MlKem.X86_64.WP.keep [.rdi, .r8] ?_ rfl
  xrun [selInit, qOp, Shared.frameBytes, Shared.slotQ, extra, ea_stk, hrsp, Offset.add_add, hq, hS,
    VG.Proof.MlKem.X86_64.sx_ofNat, e]

/-- `h`: `X`'s `Q` bytes modulo `n`, big-endian in the frame at `hB`, from
`n`'s words in the slots, with the four bytes below `X` zero. -/
theorem reduceG_ok (hA : P.R.big = false) (hL : L.Ok) (hx : slotR P L ∈ L.xr) (hs : SlotsG P L m₀) {t : State}
    (hc : Ctx L g m₀ t) (hz : ∀ k, 340 ≤ k → k < 344 → t.mem (L.B + BitVec.ofNat 64 k) = 0#8) :
    WP isa reduceG t fun t' => Ctx L g m₀ t' ∧
      Frame [⟨L.B + BitVec.ofNat 64 24, 128⟩, ⟨L.B + BitVec.ofNat 64 (hB + P.Q - 8 * wG P), 8 * wG P⟩] t.mem t'.mem ∧
      Spec.Sha256.bytesAt t'.mem (L.B + BitVec.ofNat 64 hB) P.Q =
        Spec.Weierstrass.toBytes P.Q
          (Spec.Weierstrass.ofBytes (Spec.Sha256.bytesAt t.mem (xa L) P.Q) % P.R.E.C.n) := by
  obtain ⟨hQ, h6, -⟩ := P.sizesA hA
  obtain ⟨hb₁, hb₂, hb₃, hb₄, -, -, -⟩ := hb_facts (L := L) hA
  obtain ⟨g3, gw, gq, gq', gm⟩ := wG_facts hA
  have he := L.he
  have h4 : 4 ≤ P.w := P.R.n4
  refine WP.mono_syms (VG.Proof.MlKem.X86_64.WP.keep R7 (Q := fun t' =>
      Frame [⟨L.B + BitVec.ofNat 64 24, 128⟩, ⟨L.B + BitVec.ofNat 64 (hB + P.Q - 8 * wG P), 8 * wG P⟩] t.mem t'.mem ∧
      Spec.Sha256.bytesAt t'.mem (L.B + BitVec.ofNat 64 hB) P.Q =
        Spec.Weierstrass.toBytes P.Q
          (Spec.Weierstrass.ofBytes (Spec.Sha256.bytesAt t.mem (xa L) P.Q) % P.R.E.C.n)) ?_ rfl)
    fun t' ⟨⟨hf, hv⟩, k'⟩ hsy => ⟨hc.keep hL k'.2.1 k'.2.2 (k'.gpr (by decide))
      (fun r hr _ => k'.gpr fun h => by
        simp only [R7, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hr (by decide))
      hf (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact safe_low L (by omega_arith)
        · exact safe_high L (by omega_arith) (by omega_arith)) hsy, hf, hv⟩
  refine WP.seq ?_
  refine WP.mono (VG.Proof.MlKem.X86_64.WP.keep R7 (redInit_ok hA hL hx hs hc) rfl) fun t₁ ⟨⟨m₁, cx₁, si₁, r₁, e₁⟩, k₁⟩ => ?_
  refine WP.seq ?_
  refine WP.mono (subs_okG hL hA hx hs hc k₁ m₁ cx₁ e₁ si₁ r₁) fun u₁ ⟨ku₁, _, _, O₁, eu, c, _, h10, hsum⟩ => ?_
  obtain k₁' : VG.Proof.MlKem.X86_64.Keep R7 t u₁ := (k₁.trans ku₁).mono (by decide)
  obtain O₁' : Outside L.B 24 128 t.mem u₁.mem := by rw [← m₁]; exact O₁
  refine WP.seq ?_
  refine WP.mono (selInit_ok hA hL hx hs hc k₁' O₁') fun t₂ ⟨⟨m₂, di₂, e₂⟩, k₂⟩ => ?_
  obtain k₂' : VG.Proof.MlKem.X86_64.Keep R7 t t₂ := (k₁'.trans k₂).mono (by decide)
  obtain cx₂ : t₂.gpr .rcx = BitVec.ofNat 64 (wG P) := (k₂.gpr (by decide)).trans ((ku₁.gpr (by decide)).trans cx₁)
  obtain r₂ : t₂.gpr .r10 = bmask c := (k₂.gpr (by decide)).trans h10
  refine WP.mono (sels_okG hA hc k₂' cx₂ e₂ di₂ r₂) fun t' ⟨_, _, _, O₃, e₃⟩ => ?_
  obtain f₁ : Frame [⟨L.B + BitVec.ofNat 64 24, 128⟩] t.mem t₂.mem := by
    rw [m₂]; exact frame_of_outside O₁' (by omega_arith)
  obtain f₃ : Frame [⟨L.B + BitVec.ofNat 64 (hB + P.Q - 8 * wG P), 8 * wG P⟩] t₂.mem t'.mem :=
    frame_of_outside O₃ (by omega_arith)
  refine ⟨(f₁.sub fun r hr => ⟨r, by simp_all, sub_refl _⟩).trans (f₃.sub fun r hr => ⟨r, by simp_all, sub_refl _⟩), ?_⟩
  -- The number, the difference, and the one selected.
  obtain ⟨w', hw'⟩ : ∃ w', wG P = w' + 1 := ⟨wG P - 1, by omega_arith⟩
  obtain hX : wordsVal u₁.mem L.B 88 (wG P) = Spec.Weierstrass.ofBytes (Spec.Sha256.bytesAt t.mem (xa L) P.Q) := by
    rw [hw']
    exact Proof.Weierstrass.wordsVal_eq_ofBytes_len _ _ _ _ 88 w' P.Q (by omega_arith) (by omega_arith) fun j hj => by
      rw [eu j (by omega_arith), m₁, xwG_eq hA t.mem hz (by omega_arith), xw_eq P L t.mem (by omega_arith)]
  obtain hsel := Proof.Weierstrass.bytesAt_eq_toBytes t'.mem t₂.mem L.B (L.B + BitVec.ofNat 64 (hB + P.Q - 8 * wG P))
    (a := if c then 88 else 24) (n := wG P) true fun j hj => by
      rw [Offset.add_add, show hB + P.Q - 8 * wG P + 8 * (wG P - 1 - j) = hB + P.Q - 8 * (j + 1) by
        omega_arith]
      simp only [ite_true, BitVec.and_allOnes]
      exact e₃ j hj
  simp only [ite_true] at hsel
  rw [show Spec.Sha256.bytesAt = Spec.Ecdsa.bytesAt from rfl] at hX ⊢
  obtain hu : ∀ d, wordsVal t₂.mem L.B d (wG P) = wordsVal u₁.mem L.B d (wG P) := fun d => by rw [m₂]
  obtain hnb : P.R.E.C.n < 2 ^ (8 * P.Q) := by
    have := Nat.lt_log2_self (n := P.R.E.C.n)
    rwa [show P.R.E.C.n.log2 + 1 = 8 * P.R.E.C.len from (P.R.sizesA hA).2.2.1] at this
  obtain hn : P.R.E.C.n % 2 ^ (64 * wG P) = P.R.E.C.n :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hnb (Nat.pow_le_pow_right (by decide) (by omega_arith)))
  rw [hn] at hsum
  obtain hN := (P.R.sizesA hA).2.2.2
  obtain hXl : wordsVal u₁.mem L.B 88 (wG P) < 2 * P.R.E.C.n := by
    rw [hX]
    have := Proof.Ecdsa.Rfc6979.ofBytes_lt (Spec.Ecdsa.bytesAt t.mem (xa L) P.Q)
    rw [Proof.Weierstrass.length_bytesAt] at this
    exact Nat.lt_trans this hN
  obtain key := Proof.Ecdsa.Rfc6979.mod_math2 _ _ _ _ c hsum (wordsVal_lt _ _ _ _) hXl
  obtain hv : (if c then wordsVal t₂.mem L.B 88 (wG P) else wordsVal t₂.mem L.B 24 (wG P)) =
      Spec.Weierstrass.ofBytes (Spec.Ecdsa.bytesAt t.mem (xa L) P.Q) % P.R.E.C.n := by
    rw [← hX, ← key, hu, hu]
  obtain hlt : Spec.Weierstrass.ofBytes (Spec.Ecdsa.bytesAt t.mem (xa L) P.Q) % P.R.E.C.n < 2 ^ (8 * P.Q) := by
    have := Nat.mod_lt (Spec.Weierstrass.ofBytes (Spec.Ecdsa.bytesAt t.mem (xa L) P.Q)) (Nat.pos_of_ne_zero P.R.n_ne)
    omega_using [this, hnb]
  obtain hsel' : Spec.Sha256.bytesAt t'.mem (L.B + BitVec.ofNat 64 (hB + P.Q - 8 * wG P)) (8 * wG P) =
      Spec.Weierstrass.toBytes (8 * wG P) (Spec.Weierstrass.ofBytes (Spec.Ecdsa.bytesAt t.mem (xa L) P.Q) % P.R.E.C.n) := by
    rw [show Spec.Sha256.bytesAt = Spec.Ecdsa.bytesAt from rfl, hsel]
    refine congrArg _ ?_
    rw [← hv]; cases c <;> rfl
  rw [show 8 * wG P = (8 * wG P - P.Q) + P.Q by omega_arith, Proof.Hmac.Common.bytesAt_add, Offset.add_add,
    show hB + P.Q - ((8 * wG P - P.Q) + P.Q) + (8 * wG P - P.Q) = hB by omega_arith,
    Proof.Ecdsa.Rfc6979.toBytes_pad _ _ _ hlt] at hsel'
  exact (List.append_inj' hsel' (by
    simp only [Spec.Sha256.bytesAt, List.length_map, List.length_range, Proof.Weierstrass.length_toBytes])).2

/-! ## `X` -/

theorem cs_notR7 : ∀ r ∈ calleeSaved, r ∉ R7 := by decide

/-- A block that writes only registers of `R7`, and no memory: `Ctx` kept. -/
theorem blkR_ok (hL : L.Ok) {is : List Instr} (hw : VG.Proof.MlKem.X86_64.writesOnly R7 (.block is) = true)
    {u : State} (hc : Ctx L g m₀ u) {Q : State → Prop} (h : WP isa (.block is) u fun u' => u'.mem = u.mem ∧ Q u') :
    WP isa (.block is) u fun u' => Ctx L g m₀ u' ∧ VG.Proof.MlKem.X86_64.Keep R7 u u' ∧ u'.mem = u.mem ∧ Q u' :=
  WP.mono_syms (VG.Proof.MlKem.X86_64.WP.keep R7 h hw) fun _ ⟨⟨hm, hq⟩, k⟩ hsy =>
    ⟨hc.regs hL k.2.1 k.2.2 hm hsy (fun r hr => k.gpr (cs_notR7 r hr)), k, hm, hq⟩

/-- A zero word, from `rax`, at `rsp + o`, above the frame's pointers. -/
theorem storeZ_ok (hL : L.Ok) {u : State} (hc : Ctx L g m₀ u) (hax : u.gpr .rax = 0) {o : Nat} (ho₁ : 232 ≤ o)
    (ho₂ : 24 + o + 8 ≤ 240 + 8 * L.e) :
    WP isa (.block [.store (stk o) .rax]) u fun u' => Ctx L g m₀ u' ∧
      (∀ r, u'.gpr r = u.gpr r) ∧ Frame [⟨L.B + BitVec.ofNat 64 (24 + o), 8⟩] u.mem u'.mem ∧
      Spec.Sha256.bytesAt u'.mem (L.B + BitVec.ofNat 64 (24 + o)) 8 = List.replicate 8 0 := by
  obtain w := hc.inFrW (d := 24 + o) (n := 8) (by omega_arith) (by omega_arith)
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, State.store64, ea_stk, hc.rsp, Offset.add_add, hax,
    ite_true, w, Option.some.injEq, exists_eq_left']
  obtain hf : Frame [⟨L.B + BitVec.ofNat 64 (24 + o), 8⟩] u.mem
      (u.mem.writeW (L.B + BitVec.ofNat 64 (24 + o)) (0 : BitVec 64)) :=
    (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  refine ⟨hc.keep hL rfl rfl rfl (fun r _ _ => rfl) hf
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact safe_high L (by omega_arith) ho₂) rfl,
    fun _ => trivial, hf, ?_⟩
  rw [bytesAt_of_readW (k := 1) _ _ 0 fun j hj => by
      rw [show j = 0 by omega_arith, Nat.mul_zero, add_ofNat_zero, Mem.readW_writeW_self64]]
  decide

/-- `k` zero words, from `rax`, at `rsp + o`. -/
theorem zerosG_ok (hL : L.Ok) {o : Nat} (ho₁ : 232 ≤ o) (ho₂ : 24 + o + 80 ≤ 240 + 8 * L.e) :
    ∀ k ≤ 10, ∀ {u : State}, Ctx L g m₀ u → u.gpr .rax = 0 →
    WP isa (.block ((List.range k).map fun j => .store (stk (o + 8 * j)) .rax)) u
      fun u' => Ctx L g m₀ u' ∧ (∀ r, u'.gpr r = u.gpr r) ∧
        Frame [⟨L.B + BitVec.ofNat 64 (24 + o), 80⟩] u.mem u'.mem ∧
        Spec.Sha256.bytesAt u'.mem (L.B + BitVec.ofNat 64 (24 + o)) (8 * k) = List.replicate (8 * k) 0
  | 0, _, u, hc, _ => WP.of_runBlock ⟨u, rfl, hc, fun _ => rfl, Frame.refl _ _, rfl⟩
  | k + 1, hk, u, hc, hax => by
    have := hL.nb
    have := L.he
    rw [List.range_succ, List.map_append, List.map_singleton, WP.block_append_iff]
    refine WP.mono (zerosG_ok hL ho₁ ho₂ k (by omega_arith) hc hax) fun u₁ ⟨hc₁, hg₁, hf₁, hb₁⟩ => ?_
    refine WP.mono (storeZ_ok hL hc₁ ((hg₁ _).trans hax) (o := o + 8 * k) (by omega_arith) (by omega_arith))
      fun u₂ ⟨hc₂, hg₂, hf₂, hb₂⟩ => ?_
    refine ⟨hc₂, fun r => (hg₂ r).trans (hg₁ r), hf₁.trans (hf₂.sub fun r hr => ⟨_, List.mem_singleton_self _,
      by simp only [List.mem_singleton] at hr; subst hr; exact Offset.sub _ (by omega_arith) (by omega_arith)⟩), ?_⟩
    rw [show 8 * (k + 1) = 8 * k + 8 by omega_arith, Proof.Hmac.Common.bytesAt_add, Offset.add_add,
      show 24 + o + 8 * k = 24 + (o + 8 * k) by omega_arith, hb₂,
      bytesAt_frame hf₂ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint _ (by omega_arith) (by omega_arith) (by omega_arith)) (by omega_arith), hb₁,
      List.replicate_append_replicate]

/-- The arguments of `X`'s copy: `X` and the word below it cleared,
`rcx = m = min(D, Q)`, the digest in `rsi`, `X + Q - m` in `rdi` and `r8 = 0`. -/
theorem xArgsG_ok (hL : L.Ok) (hT : TabL P L) (hA : P.R.big = false) (hx : slotR P L ∈ L.xr) (hs : SlotsG P L m₀)
    {t : State} (hc : Ctx L g m₀ t) :
    WP isa (.block xArgsG) t fun u => Ctx L g m₀ u ∧
      Frame [⟨L.B + BitVec.ofNat 64 336, 80⟩] t.mem u.mem ∧
      Spec.Sha256.bytesAt u.mem (L.B + BitVec.ofNat 64 336) (8 * 10) = List.replicate (8 * 10) 0 ∧
      u.gpr .rcx = BitVec.ofNat 64 (min P.H.D P.Q) ∧
      u.gpr .rdi = L.B + BitVec.ofNat 64 (24 + fX + (P.Q - min P.H.D P.Q)) ∧ u.gpr .rsi = L.dg ∧
      u.gpr .r8 = BitVec.ofNat 64 0 := by
  have he := L.he
  have h4 : 4 ≤ P.w := P.R.n4
  obtain ⟨-, -, -, -, -, -, hD16, hD64, -, -, -, -, -, -, hQ8, hQ66, -, -⟩ := P.sizes
  rw [xArgsG, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (blkR_ok hL rfl hc (Q := fun u => u.gpr .rax = 0) (by xrun)) fun u₀ ⟨hc₀, _, hm₀, ha₀⟩ => ?_
  refine WP.mono (zerosG_ok hL (o := fX - 8) (by decide) (by simp only [fX]; omega_arith) 10 (Nat.le_refl _) hc₀ ha₀)
    fun u₁ ⟨hc₁, _, hf₁, hb₁⟩ => ?_
  rw [show ([.mov .rcx (.mem (stk fDl)), .mov .rax (.mem qOp), .alu .cmp .rcx (.reg .rax),
      .cmov .ae .rcx (.reg .rax), .mov .rdi (.reg .rsp), .alu .add .rdi (.imm (BitVec.ofNat 32 fX)),
      .alu .add .rdi (.reg .rax), .alu .sub .rdi (.reg .rcx), .mov .rsi (.mem (stk fDigest)),
      .alu32 .xor .r8 (.reg .r8)] : List Instr) =
    [.mov .rcx (.mem (stk fDl))] ++ [.mov .rax (.mem qOp)] ++
      [.alu .cmp .rcx (.reg .rax), .cmov .ae .rcx (.reg .rax)] ++
      [.mov .rdi (.reg .rsp), .alu .add .rdi (.imm (BitVec.ofNat 32 fX)), .alu .add .rdi (.reg .rax),
        .alu .sub .rdi (.reg .rcx), .mov .rsi (.mem (stk fDigest)), .alu32 .xor .r8 (.reg .r8)] from rfl,
    WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (ldF_ok hL hc₁ (d := .rcx) (by decide) (o := fDl) (by simp only [fDl]; omega_arith)) fun u₂ h₂ => ?_
  obtain hq : InRegions (u₂.rd ++ u₂.wr) (L.B + BitVec.ofNat 64 656) 8 :=
    h₂.ctx.inSlot hA hx (by omega_arith) (by omega_arith)
  obtain hS := h₂.ctx.slots hA hL hx hs
  have hrsp := h₂.ctx.rsp
  refine WP.mono (blkR_ok hL rfl h₂.ctx (Q := fun u => u.gpr .rax = BitVec.ofNat 64 P.Q ∧ u.gpr .rcx = u₂.gpr .rcx) (by
    xrun [qOp, Shared.frameBytes, Shared.slotQ, extra, ea_stk, hrsp, Offset.add_add, hq, hS.q]))
    fun u₃ ⟨hc₃, _, hm₃, ha₃, hc3⟩ => ?_
  obtain hcx₃ : u₃.gpr .rcx = BitVec.ofNat 64 P.H.D := by
    rw [hc3, h₂.val, hc₁.dl hT]
  refine WP.mono (min_ok hL hc₃ (a := P.H.D) (b := P.Q) (by omega_arith) (by omega_arith) hcx₃ ha₃) fun u₄ h₄ => ?_
  obtain hax₄ : u₄.gpr .rax = BitVec.ofNat 64 P.Q := (h₄.keep _ (by decide)).trans ha₃
  obtain h216 := h₄.ctx.inFr (d := 216) (by decide) (by omega_arith)
  have hrsp₄ := h₄.ctx.rsp
  have hpd := h₄.ctx.pDg
  obtain hm : min P.H.D P.Q ≤ P.Q := Nat.min_le_right _ _
  obtain e := sub_min L.B (a := 24 + fX) hm
  refine WP.mono (blkR_ok hL rfl h₄.ctx (Q := fun u => u.gpr .rdi = L.B + BitVec.ofNat 64 (24 + fX + (P.Q - min P.H.D P.Q)) ∧
      u.gpr .rsi = L.dg ∧ u.gpr .r8 = BitVec.ofNat 64 0 ∧ u.gpr .rcx = u₄.gpr .rcx) (by
    xrun [hrsp₄, ea_stk, fDigest, Offset.add_add, h216, hpd, hax₄, h₄.val, VG.Proof.MlKem.X86_64.sx_ofNat, e]))
    fun u₅ ⟨hc₅, _, hm₅, hdi₅, hsi₅, h8₅, hc5⟩ => ?_
  obtain hm₄ : u₅.mem = u₁.mem := by rw [hm₅, h₄.mem, hm₃, h₂.mem]
  refine ⟨hc₅, ?_, hm₄ ▸ hb₁, by rw [hc5, h₄.val], hdi₅, hsi₅, h8₅⟩
  rw [hm₄, ← hm₀]
  exact hf₁

theorem bytes_zero_drop {m : Mem} {p : Addr} {a b : Nat}
    (h : Spec.Sha256.bytesAt m p (a + b) = List.replicate (a + b) 0) :
    Spec.Sha256.bytesAt m (p + BitVec.ofNat 64 a) b = List.replicate b 0 := by
  rw [Proof.Hmac.Common.bytesAt_add, ← List.replicate_append_replicate] at h
  exact (List.append_inj' h (by simp only [Spec.Sha256.bytesAt, List.length_map, List.length_range,
    List.length_replicate])).2

theorem bytes_zero_take {m : Mem} {p : Addr} {a b : Nat}
    (h : Spec.Sha256.bytesAt m p (a + b) = List.replicate (a + b) 0) :
    Spec.Sha256.bytesAt m p a = List.replicate a 0 := by
  rw [Proof.Hmac.Common.bytesAt_add, ← List.replicate_append_replicate] at h
  exact (List.append_inj' h (by simp only [Spec.Sha256.bytesAt, List.length_map, List.length_range,
    List.length_replicate])).1

theorem hz_of_bytes {m : Mem} (h : Spec.Sha256.bytesAt m (L.B + BitVec.ofNat 64 340) 4 = List.replicate 4 0) :
    ∀ k, 340 ≤ k → k < 344 → m (L.B + BitVec.ofNat 64 k) = 0#8 := fun k h₁ h₂ => by
  obtain e := (List.eq_replicate_iff.mp h).2 (m (L.B + BitVec.ofNat 64 340 + BitVec.ofNat 64 (k - 340)))
    (List.mem_map.mpr ⟨k - 340, List.mem_range.mpr (by omega_arith), rfl⟩)
  rwa [Offset.add_add, show 340 + (k - 340) = k by omega_arith] at e

/-- `X`, the `Q` bytes at `fX`: `Q - m` zero bytes, then the digest's first
`m = min(D, Q)`; the four bytes below it zero. -/
theorem prepXG_ok (hL : L.Ok) (hT : TabL P L) (hdn : P.H.D ≤ dn) (hA : P.R.big = false) (hx : slotR P L ∈ L.xr)
    (hs : SlotsG P L m₀) {t : State} (hc : Ctx L g m₀ t) :
    WP isa prepXG t fun u => Ctx L g m₀ u ∧
      Frame [⟨L.B + BitVec.ofNat 64 336, 80⟩] t.mem u.mem ∧
      Spec.Sha256.bytesAt u.mem (L.B + BitVec.ofNat 64 (24 + fX)) P.Q =
        List.replicate (P.Q - min P.H.D P.Q) 0 ++ Spec.Sha256.bytesAt t.mem L.dg (min P.H.D P.Q) ∧
      ∀ k, 340 ≤ k → k < 344 → u.mem (L.B + BitVec.ofNat 64 k) = 0#8 := by
  have he := L.he
  have hnb := hL.nb
  obtain ⟨-, -, -, -, -, -, hD16, hD64, -, -, -, -, -, -, hQ8, hQ66, -, -⟩ := P.sizes
  obtain ⟨-, -, hQ64⟩ := P.sizesA hA
  rw [prepXG]
  refine WP.seq (WP.mono (xArgsG_ok hL hT hA hx hs hc) fun u₅ ⟨hc₅, hf₁, hb₁, hcx₅, hdi₅, hsi₅, h8₅⟩ => ?_)
  obtain hm : min P.H.D P.Q ≤ P.Q := Nat.min_le_right _ _
  obtain hm8 : 8 ≤ min P.H.D P.Q := by omega_arith
  refine WP.mono (cp_ok hL hc₅ (p := L.B + BitVec.ofNat 64 (24 + fX + (P.Q - min P.H.D P.Q))) (q := L.dg)
      (n := min P.H.D P.Q) (by omega_arith) (by omega_arith) hcx₅
      hdi₅ hsi₅ h8₅ ?_ (hc₅.inFrW (by omega_arith) (by simp only [fX]; omega_arith))
      (safe_high L (by simp only [fX]; omega_arith) (by simp only [fX]; omega_arith))
      (fun i hi => hc₅.inDg (o := i) (n := 1) (by omega_arith) (by omega_arith))
      (fun i hi hcon => hL.kg _ (Offset.sub_base L.B (k := 248 + 8 * L.e) (by simp only [fX]; omega_arith) _ hcon)
        (Offset.contains_base L.dg (d := i) (n := 1) (k := dn) (by omega_arith) (by omega_arith))))
    fun u ⟨hc', _, hf, hb⟩ => ?_
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 24 + fX + _) (by simp only [fX]; omega_arith),
      Nat.mod_eq_of_lt (by simp only [fX]; omega_arith)]
    simp only [fX]; omega_arith
  obtain hdn' : min P.H.D P.Q ≤ dn := by omega_arith
  obtain hdg : Spec.Sha256.bytesAt u₅.mem L.dg (min P.H.D P.Q) = Spec.Sha256.bytesAt t.mem L.dg (min P.H.D P.Q) :=
    bytesAt_frame hf₁ (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact fun a h₁ h₂ => hL.kg a (Offset.sub_base L.B (d := 336) (n := 80) (k := 248 + 8 * L.e)
        (by omega_arith) a h₂) (Region.sub_prefix hdn' a h₁)) (by omega_arith)
  obtain hdis : ∀ r ∈ [(⟨L.B + BitVec.ofNat 64 (24 + fX + (P.Q - min P.H.D P.Q)), min P.H.D P.Q⟩ : Region)],
      Region.Disjoint ⟨L.B + BitVec.ofNat 64 336, 8⟩ r := fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact Offset.disjoint _ (.inl (by simp only [fX]; omega_arith)) (by omega_arith) (by simp only [fX]; omega_arith)
  refine ⟨hc', hf₁.trans ?_, ?_, ?_⟩
  · exact hf.sub fun r hr => ⟨_, List.mem_singleton_self _, by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.sub _ (by simp only [fX]; omega_arith) (by simp only [fX]; omega_arith)⟩
  · obtain hb₂ : Spec.Sha256.bytesAt u₅.mem (L.B + BitVec.ofNat 64 (24 + fX)) 72 = List.replicate 72 0 := by
      obtain h := bytes_zero_drop (a := 8) (b := 72) hb₁
      rwa [Offset.add_add] at h
    rw [show P.Q = (P.Q - min P.H.D P.Q) + min P.H.D P.Q by omega_arith, Proof.Hmac.Common.bytesAt_add,
      Offset.add_add, hb, ← show P.Q = (P.Q - min P.H.D P.Q) + min P.H.D P.Q by omega_arith,
      bytesAt_frame hf (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint _ (.inl (by omega_arith)) (by simp only [fX]; omega_arith) (by simp only [fX]; omega_arith)) (by omega_arith),
      hdg]
    rw [bytesAt_take _ _ (k := 72) (by omega_arith), hb₂, List.take_replicate, Nat.min_eq_left (by omega_arith)]
  · refine hz_of_bytes ?_
    rw [bytesAt_frame hf (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact Offset.disjoint _ (.inl (by simp only [fX]; omega_arith)) (by omega_arith) (by simp only [fX]; omega_arith)) (by omega_arith)]
    obtain h := bytes_zero_take (a := 4) (b := 72) (bytes_zero_drop (a := 4) (b := 4 + 72) hb₁)
    rwa [Offset.add_add] at h

/-! ## `Q` from its slot -/

theorem qOp_read (hA : P.R.big = false) (hL : L.Ok) (hx : slotR P L ∈ L.xr) (hs : SlotsG P L m₀) {u : State}
    (hc : Ctx L g m₀ u) :
    InRegions (u.rd ++ u.wr) (L.B + BitVec.ofNat 64 656) 8 ∧
      u.mem.readW (L.B + BitVec.ofNat 64 656) 64 = BitVec.ofNat 64 P.Q := by
  have h4 : 4 ≤ P.w := P.R.n4
  exact ⟨hc.inSlot hA hx (by omega_arith) (by omega_arith), (hc.slots hA hL hx hs).q⟩

/-- `d ← [qOp] = Q`. -/
theorem ldQ_ok (hA : P.R.big = false) (hL : L.Ok) (hx : slotR P L ∈ L.xr) (hs : SlotsG P L m₀) {u : State}
    (hc : Ctx L g m₀ u) {d : Reg} (hd : d ∉ calleeSaved) :
    WP isa (.block [.mov d (.mem qOp)]) u (Upd L g m₀ u d (BitVec.ofNat 64 P.Q)) := by
  obtain ⟨hr, hv⟩ := qOp_read hA hL hx hs hc
  apply WP.of_runBlock
  simp only [qOp, Shared.frameBytes, Shared.slotQ, extra, runBlock_cons, runStep_some, runBlock_nil, exec, readSrc,
    State.load64, ea_stk, hc.rsp, Offset.add_add, Nat.reduceAdd, Nat.reduceMul, hr, hv, ite_true, Option.map_some,
    Option.some.injEq, exists_eq_left']
  exact ⟨hc.set hL hd rfl rfl rfl rfl fun r hr => RegUpd.gpr_setReg_of_ne _ _ hr, rfl,
    RegUpd.gpr_setReg_self _ _ _, fun r hr => RegUpd.gpr_setReg_of_ne _ _ hr⟩

/-- `d ← d + [qOp] = d + Q`. -/
theorem addQ_ok (hA : P.R.big = false) (hL : L.Ok) (hx : slotR P L ∈ L.xr) (hs : SlotsG P L m₀) {u : State}
    (hc : Ctx L g m₀ u) {d : Reg} (hd : d ∉ calleeSaved) :
    WP isa (.block [.alu .add d (.mem qOp)]) u (Upd L g m₀ u d (u.gpr d + BitVec.ofNat 64 P.Q)) := by
  obtain ⟨hr, hv⟩ := qOp_read hA hL hx hs hc
  apply WP.of_runBlock
  simp only [qOp, Shared.frameBytes, Shared.slotQ, extra, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu,
    readSrc, State.load64, ea_stk, hc.rsp, Offset.add_add, Nat.reduceAdd, Nat.reduceMul, hr, hv, ite_true,
    Option.bind_some, Option.some.injEq, exists_eq_left']
  refine ⟨hc.set hL hd rfl rfl rfl rfl fun r hr => ?_, rfl, RegUpd.gpr_setReg_self _ _ _, fun r hr => ?_⟩
  · rw [RegUpd.gpr_setReg_of_ne _ _ hr, RegUpd.gpr_arithFlags]
  · rw [RegUpd.gpr_setReg_of_ne _ _ hr, RegUpd.gpr_arithFlags]

/-- `d ← d + d`. -/
theorem dbl_ok (hL : L.Ok) {u : State} (hc : Ctx L g m₀ u) {d : Reg} (hd : d ∉ calleeSaved) :
    WP isa (.block [.alu .add d (.reg d)]) u (Upd L g m₀ u d (u.gpr d + u.gpr d)) := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu, readSrc,
    Option.bind_some, Option.some.injEq, exists_eq_left']
  refine ⟨hc.set hL hd rfl rfl rfl rfl fun r hr => ?_, rfl, RegUpd.gpr_setReg_self _ _ _, fun r hr => ?_⟩
  · rw [RegUpd.gpr_setReg_of_ne _ _ hr, RegUpd.gpr_arithFlags]
  · rw [RegUpd.gpr_setReg_of_ne _ _ hr, RegUpd.gpr_arithFlags]

theorem ofNat_len (Q : Nat) : BitVec.ofNat 64 Q + BitVec.ofNat 64 Q + BitVec.ofNat 64 1 = BitVec.ofNat 64 (1 + 2 * Q) := by
  rw [BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]; congr 1; omega_using []

/-- `updMArgs (1 + 2 Q)`'s registers, with `Q` from its slot. -/
theorem updMArgsG_ok (hA : P.R.big = false) (hL : L.Ok) (hx : slotR P L ∈ L.xr) (hs : SlotsG P L m₀)
    (hT : TabL P L) {u : State} (hc : Ctx L g m₀ u) :
    WP isa (.block updMArgsG) u fun u' => Ctx L g m₀ u' ∧
      u'.mem = u.mem ∧ u'.gpr .rdi = L.scr + BitVec.ofNat 64 0 ∧
      u'.gpr .rsi = BitVec.ofNat 64 (P.H.P.B + P.H.D) ∧
      u'.gpr .rdx = L.scr + BitVec.ofNat 64 sMsg ∧ u'.gpr .rcx = BitVec.ofNat 64 (1 + 2 * P.Q) ∧
      u'.gpr .r8 = L.scr + BitVec.ofNat 64 384 := by
  rw [updMArgsG, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (scr_ok hL hc (d := .rdi) (by decide) (a := 0) (by decide)) fun u₁ h₁ => ?_
  rw [show ([.mov .rsi (.mem (stk fBl)), .alu .add .rsi (.mem (stk fDl))] : List Instr) =
    [.mov .rsi (.mem (stk fBl))] ++ [.alu .add .rsi (.mem (stk fDl))] from rfl, WP.block_append_iff]
  refine WP.mono (ldF_ok hL h₁.ctx (d := .rsi) (by decide) (o := fBl) (by simp only [fBl]; have := L.he; omega_using [this]))
    fun u₂ h₂ => ?_
  refine WP.mono (addF_ok hL h₂.ctx (d := .rsi) (by decide) (o := fDl) (by simp only [fDl]; have := L.he; omega_using []))
    fun u₂' h₂' => ?_
  refine WP.mono (scr_ok hL h₂'.ctx (d := .rdx) (by decide) (a := sMsg) (by decide)) fun u₃ h₃ => ?_
  rw [show ([.mov .rcx (.mem qOp), .alu .add .rcx (.reg .rcx), .alu .add .rcx (.imm 1)] : List Instr) =
    [.mov .rcx (.mem qOp)] ++ [.alu .add .rcx (.reg .rcx)] ++ [.alu .add .rcx (.imm (BitVec.ofNat 32 1))] from rfl,
    WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (ldQ_ok hA hL hx hs h₃.ctx (d := .rcx) (by decide)) fun u₄ h₄ => ?_
  refine WP.mono (dbl_ok hL h₄.ctx (d := .rcx) (by decide)) fun u₄' h₄' => ?_
  refine WP.mono (addI_ok hL h₄'.ctx (d := .rcx) (by decide) (n := 1) (by decide)) fun u₄'' h₄'' => ?_
  refine WP.mono (scr_ok hL h₄''.ctx (d := .r8) (by decide) (a := 384) (by decide)) fun u₅ h₅ => ?_
  refine ⟨h₅.ctx, by rw [h₅.mem, h₄''.mem, h₄'.mem, h₄.mem, h₃.mem, h₂'.mem, h₂.mem, h₁.mem], ?_, ?_, ?_, ?_, h₅.val⟩
  · rw [h₅.keep _ (by decide), h₄''.keep _ (by decide), h₄'.keep _ (by decide), h₄.keep _ (by decide),
      h₃.keep _ (by decide), h₂'.keep _ (by decide), h₂.keep _ (by decide), h₁.val]
  · rw [h₅.keep _ (by decide), h₄''.keep _ (by decide), h₄'.keep _ (by decide), h₄.keep _ (by decide),
      h₃.keep _ (by decide), h₂'.val, h₂.val, h₂.mem, h₁.mem, hc.bl hT, hc.dl hT, BitVec.ofNat_add_ofNat]
  · rw [h₅.keep _ (by decide), h₄''.keep _ (by decide), h₄'.keep _ (by decide), h₄.keep _ (by decide), h₃.val]
  · rw [h₅.keep _ (by decide), h₄''.val, h₄'.val, h₄.val, ofNat_len]

/-- `finArgs (1 + 2 Q) fK`'s registers, with `Q` from its slot. -/
theorem finArgsG_ok (hA : P.R.big = false) (hL : L.Ok) (hx : slotR P L ∈ L.xr) (hs : SlotsG P L m₀)
    (hT : TabL P L) {u : State} (hc : Ctx L g m₀ u) :
    WP isa (.block finArgsG) u
      fun u' => Ctx L g m₀ u' ∧ u'.mem = u.mem ∧ u'.gpr .rdi = L.scr + BitVec.ofNat 64 0 ∧
        u'.gpr .rsi = L.scr + BitVec.ofNat 64 192 ∧ u'.gpr .rdx = BitVec.ofNat 64 (P.H.P.B + P.H.D + (1 + 2 * P.Q)) ∧
        u'.gpr .rcx = L.B + BitVec.ofNat 64 (24 + fK) ∧ u'.gpr .r8 = L.scr + BitVec.ofNat 64 384 := by
  rw [finArgsG, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (scr_ok hL hc (d := .rdi) (by decide) (a := 0) (by decide)) fun u₁ h₁ => ?_
  refine WP.mono (scr_ok hL h₁.ctx (d := .rsi) (by decide) (a := 192) (by decide)) fun u₂ h₂ => ?_
  rw [show ([.mov .rdx (.mem (stk fBl)), .alu .add .rdx (.mem (stk fDl)), .alu .add .rdx (.mem qOp),
      .alu .add .rdx (.mem qOp), .alu .add .rdx (.imm 1)] : List Instr) =
    [.mov .rdx (.mem (stk fBl))] ++ [.alu .add .rdx (.mem (stk fDl))] ++ [.alu .add .rdx (.mem qOp)] ++
      [.alu .add .rdx (.mem qOp)] ++ [.alu .add .rdx (.imm (BitVec.ofNat 32 1))] from rfl,
    WP.block_append_iff, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (ldF_ok hL h₂.ctx (d := .rdx) (by decide) (o := fBl) (by simp only [fBl]; have := L.he; omega_using [this]))
    fun u₃ h₃ => ?_
  refine WP.mono (addF_ok hL h₃.ctx (d := .rdx) (by decide) (o := fDl) (by simp only [fDl]; have := L.he; omega_using []))
    fun u₃' h₃' => ?_
  refine WP.mono (addQ_ok hA hL hx hs h₃'.ctx (d := .rdx) (by decide)) fun u₃a h₃a => ?_
  refine WP.mono (addQ_ok hA hL hx hs h₃a.ctx (d := .rdx) (by decide)) fun u₃b h₃b => ?_
  refine WP.mono (addI_ok hL h₃b.ctx (d := .rdx) (by decide) (n := 1) (by decide)) fun u₃'' h₃'' => ?_
  refine WP.mono (fr_ok hL h₃''.ctx (d := .rcx) (by decide) (o := fK) (by decide)) fun u₄ h₄ => ?_
  refine WP.mono (scr_ok hL h₄.ctx (d := .r8) (by decide) (a := 384) (by decide)) fun u₅ h₅ => ?_
  obtain hm2 : u₂.mem = u.mem := by rw [h₂.mem, h₁.mem]
  refine ⟨h₅.ctx, by rw [h₅.mem, h₄.mem, h₃''.mem, h₃b.mem, h₃a.mem, h₃'.mem, h₃.mem, hm2], ?_, ?_, ?_, ?_, h₅.val⟩
  · rw [h₅.keep _ (by decide), h₄.keep _ (by decide), h₃''.keep _ (by decide), h₃b.keep _ (by decide),
      h₃a.keep _ (by decide), h₃'.keep _ (by decide), h₃.keep _ (by decide), h₂.keep _ (by decide), h₁.val]
  · rw [h₅.keep _ (by decide), h₄.keep _ (by decide), h₃''.keep _ (by decide), h₃b.keep _ (by decide),
      h₃a.keep _ (by decide), h₃'.keep _ (by decide), h₃.keep _ (by decide), h₂.val]
  · rw [h₅.keep _ (by decide), h₄.keep _ (by decide), h₃''.val, h₃b.val, h₃a.val, h₃'.val, h₃.val, h₃.mem, hm2,
      hc.bl hT, hc.dl hT, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat,
      BitVec.ofNat_add_ofNat]
    congr 1; omega_using []
  · rw [h₅.keep _ (by decide), h₄.val]

/-! ## `K = HMAC_K(V ‖ m)`, with the length of `m` from `Q`'s slot -/

theorem vmfinG_ok (hA : P.R.big = false) (hL : L.Ok) (hx : slotR P L ∈ L.xr) (hs : SlotsG P L m₀) (hT : TabL P L)
    {k0 : List Byte} {u : State} (hu : St P L g m₀ k0 [] u) :
    WP isa (.seq (cfgOf P).updV (.seq (.seq (.block updMArgsG) (Cfg.tcall 1 (cfgOf P).f.upd))
        (.seq (.block finArgsG) (Cfg.tcall 2 (cfgOf P).f.fin)))) u fun u' => Ctx L g m₀ u' ∧
      Frame (W L ++ [⟨L.B + BitVec.ofNat 64 (24 + fK), P.H.D⟩]) u.mem u'.mem ∧
      kOf P L u'.mem = Spec.Hmac.hmacBlockKey P.ok.SH.H k0
        (vOf P L u.mem ++ Spec.Sha256.bytesAt u.mem (L.scr + BitVec.ofNat 64 3488) (1 + 2 * P.Q)) := by
  obtain ⟨-, -, hQ64⟩ := P.sizesA hA
  obtain hlen : 1 + 2 * P.Q ≤ 256 := by omega_arith
  refine WP.seq (WP.mono (updV_step hL hT hu) fun w ⟨hw, hfw⟩ => ?_)
  refine WP.seq (WP.mono (updM_stepA hL hT hw (by simp [Spec.Sha256.bytesAt]) hlen
    (updMArgsG_ok hA hL hx hs hT hw.ctx)) fun w' ⟨hw', hfw'⟩ => ?_)
  refine WP.mono (fin_stepA hL hT hw' (len := 1 + 2 * P.Q) (dst := fK)
    (by simp [Spec.Sha256.bytesAt]) (by simp only [fK]; nums) (finArgsG_ok hA hL hx hs hT hw'.ctx))
    fun u' ⟨hc', hf', hm'⟩ => ⟨hc', ?_, ?_⟩
  · exact ((hfw.sub fun r hr => ⟨r, List.mem_append_left _ hr, sub_refl _⟩).trans
      (hfw'.sub fun r hr => ⟨r, List.mem_append_left _ hr, sub_refl _⟩)).trans hf'
  · show Spec.Sha256.bytesAt u'.mem (L.B + BitVec.ofNat 64 24) P.H.D = _
    rw [show L.B + BitVec.ofNat 64 24 = L.B + BitVec.ofNat 64 (24 + fK) from rfl, hm',
      show sMsg = 3488 from rfl, msg_W hL hfw (len := 1 + 2 * P.Q) (by omega_arith)]

/-- `K = HMAC_K(V ‖ m)`, for the message `m` of `1 + 2 Q` bytes at
`scratch + 3488`, from HMAC's states for `K` by `init` or, if `fresh` is
false, from the saved ones. -/
theorem hmacKG_ok (hA : P.R.big = false) (hL : L.Ok) (hx : slotR P L ∈ L.xr) (hs : SlotsG P L m₀) (hT : TabL P L)
    {t : State} (hc : Ctx L g m₀ t) (fresh : Bool) (hS : fresh = false → SavedK P L t.mem (kOf P L t.mem)) :
    WP isa ((cfgOf P).hmacKG fresh) t fun t' =>
      Ctx L g m₀ t' ∧ Frame (KVW L) t.mem t'.mem ∧ vOf P L t'.mem = vOf P L t.mem ∧
      kOf P L t'.mem = P.mac (kOf P L t.mem)
        (vOf P L t.mem ++ Spec.Sha256.bytesAt t.mem (L.scr + BitVec.ofNat 64 3488) (1 + 2 * P.Q)) := by
  obtain ⟨-, -, hQ64⟩ := P.sizesA hA
  obtain hlen : 1 + 2 * P.Q ≤ 256 := by omega_arith
  obtain post : ∀ {u : State}, St P L g m₀ (Spec.Hmac.blockKey P.ok.SH.H (kOf P L t.mem)) [] u →
      ∀ {ws : List Region}, Frame ws t.mem u.mem → (∀ r ∈ ws, ∃ r' ∈ KVW L, Region.Sub r r') →
      (∀ r ∈ ws, Region.Disjoint ⟨L.B + BitVec.ofNat 64 88, P.H.D⟩ r) →
      (∀ r ∈ ws, Region.Disjoint ⟨L.scr + BitVec.ofNat 64 3488, 1 + 2 * P.Q⟩ r) →
      WP isa (.seq (cfgOf P).updV (.seq (.seq (.block updMArgsG) (Cfg.tcall 1 (cfgOf P).f.upd))
        (.seq (.block finArgsG) (Cfg.tcall 2 (cfgOf P).f.fin)))) u fun t' =>
        Ctx L g m₀ t' ∧ Frame (KVW L) t.mem t'.mem ∧ vOf P L t'.mem = vOf P L t.mem ∧
        kOf P L t'.mem = P.mac (kOf P L t.mem)
          (vOf P L t.mem ++ Spec.Sha256.bytesAt t.mem (L.scr + BitVec.ofNat 64 3488) (1 + 2 * P.Q)) := by
    intro u hu ws hf hk hdv hdm
    refine WP.mono (vmfinG_ok hA hL hx hs hT hu) fun t' ⟨hc', hf', hm⟩ => ⟨hc', ?_, ?_, ?_⟩
    · exact (hf.sub hk).trans (hf'.sub (wd_kvw (P := P) (dst := fK) (by simp only [fK]; nums)))
    · show Spec.Sha256.bytesAt t'.mem (L.B + BitVec.ofNat 64 88) P.H.D = _
      rw [kv_frame hL hf' (o := 88) (by decide) (.inr (by simp only [fK]; nums)) (by nums) (by simp only [fK]; nums)]
      exact bytesAt_frame hf hdv (by nums)
    · rw [hm]
      obtain hv : vOf P L u.mem = vOf P L t.mem := bytesAt_frame hf hdv (by nums)
      obtain hmsg : Spec.Sha256.bytesAt u.mem (L.scr + BitVec.ofNat 64 3488) (1 + 2 * P.Q) =
          Spec.Sha256.bytesAt t.mem (L.scr + BitVec.ofNat 64 3488) (1 + 2 * P.Q) :=
        bytesAt_frame hf hdm (by omega_arith)
      rw [hv, hmsg, mac_eq]
  cases fresh
  · refine WP.seq (WP.mono (restore_ok hL hc (hS rfl) (blockKey_length (keyOf_length _))) fun u ⟨hu, hfu, _⟩ => ?_)
    have hu' : St P L g m₀ (Spec.Hmac.blockKey P.ok.SH.H (kOf P L t.mem)) [] u := hu
    refine post hu' hfu (fun r hr => ?_) (fun r hr => ?_) (fun r hr => ?_) <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> rcases hr with rfl | rfl
    · exact ⟨L.SCR, by simp, Offset.sub_base _ (by decide)⟩
    · exact ⟨⟨L.B, 152⟩, by simp, Region.sub_prefix (by omega_arith)⟩
    · exact hL.stk_scr (by have := L.he; nums) (by decide)
    · exact Offset.disjoint_base _ (by omega_arith) (by nums)
    · exact Offset.disjoint _ (by omega_arith) (by omega_arith) (by decide)
    · exact hL.low_scr (by omega_arith) |>.symm
  · refine WP.seq (WP.mono (init_step hL hT hc) fun u ⟨hu, hfu⟩ => ?_)
    refine post hu hfu (fun r hr => ?_) (fun r hr => ?_) (fun r hr => ?_) <;>
      simp only [W, List.mem_cons, List.not_mem_nil, or_false] at hr <;> rcases hr with rfl | rfl
    · exact ⟨L.SCR, by simp, Region.sub_prefix (by omega_arith)⟩
    · exact ⟨⟨L.B, 152⟩, by simp, Region.sub_prefix (by omega_arith)⟩
    · exact hL.stk_scr0 (by have := L.he; nums) (by decide)
    · exact Offset.disjoint_base _ (by omega_arith) (by nums)
    · exact Offset.disjoint_base _ (by decide) (by omega_arith)
    · exact hL.low_scr (by omega_arith) |>.symm

/-! ## The message `b ‖ d ‖ h`, by two byte loops -/

theorem xor8_ok (hL : L.Ok) {u : State} (hc : Ctx L g m₀ u) :
    WP isa (.block [.alu32 .xor .r8 (.reg .r8)]) u (Upd L g m₀ u .r8 (BitVec.ofNat 64 0)) := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, execAlu32, readSrc32, State.setReg32,
    Option.bind_some, Option.some.injEq, exists_eq_left', xor_self_zx]
  refine ⟨hc.set hL (d := .r8) (by decide) rfl rfl rfl rfl fun r hr => ?_, rfl, ?_, fun r hr => ?_⟩
  · rw [RegUpd.gpr_setReg_of_ne _ _ hr, RegUpd.gpr_arithFlags]
  · rw [RegUpd.gpr_setReg_self]; rfl
  · rw [RegUpd.gpr_setReg_of_ne _ _ hr, RegUpd.gpr_arithFlags]

/-- `n` bytes from `q` to `scratch + d` by `cpLoop`. -/
theorem cpS_ok (hL : L.Ok) {u : State} (hc : Ctx L g m₀ u) {q : Addr} {d n : Nat} (hn : 0 < n) (hn' : n ≤ 66)
    (hdn : d + n ≤ 8192) (hcx : u.gpr .rcx = BitVec.ofNat 64 n) (hdi : u.gpr .rdi = L.scr + BitVec.ofNat 64 d)
    (hsi : u.gpr .rsi = q) (h8 : u.gpr .r8 = BitVec.ofNat 64 0)
    (hsrc : ∀ i < n, InRegions (u.rd ++ u.wr) (q + BitVec.ofNat 64 i) 1)
    (hdis : ∀ i < n, Region.Disjoint ⟨q + BitVec.ofNat 64 i, 1⟩ ⟨L.scr + BitVec.ofNat 64 d, n⟩) :
    WP isa Cfg.cpLoop u fun u' => Ctx L g m₀ u' ∧ (∀ r, r ≠ .rax → r ≠ .r8 → u'.gpr r = u.gpr r) ∧
      Frame [⟨L.scr + BitVec.ofNat 64 d, n⟩] u.mem u'.mem ∧
      Spec.Sha256.bytesAt u'.mem (L.scr + BitVec.ofNat 64 d) n = Spec.Sha256.bytesAt u.mem q n := by
  have hnc := hL.nc
  refine cp_ok hL hc hn (by omega_arith) hcx hdi hsi h8 ?_ (hc.inScrW hdn) (safe_scr L hdn) hsrc
    fun i hi hcon => hdis i hi _ (Region.contains_self _ _) hcon
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := d) (by omega_arith),
    Nat.mod_eq_of_lt (by omega_arith)]
  omega_arith

/-- `msgG`'s first block: the byte `b`, then the first copy's registers. -/
theorem msgB1_ok (hA : P.R.big = false) (hL : L.Ok) (hx : slotR P L ∈ L.xr) (hs : SlotsG P L m₀)
    {t : State} (hc : Ctx L g m₀ t) (hdi : t.gpr .rdi = L.scr) (hsi : t.gpr .rsi = L.d) (b : Nat) :
    WP isa (.block [.mov32 .rax (.imm (BitVec.ofNat 32 b)), .store8 (at_ .rdi sMsg) .rax,
      .alu .add .rdi (.imm (BitVec.ofNat 32 (sMsg + 1))), .mov .rcx (.mem qOp), .alu32 .xor .r8 (.reg .r8)]) t
      fun u => Ctx L g m₀ u ∧ Frame [⟨L.scr + BitVec.ofNat 64 3488, 1⟩] t.mem u.mem ∧
        Spec.Sha256.bytesAt u.mem (L.scr + BitVec.ofNat 64 3488) 1 = [BitVec.ofNat 8 b] ∧
        u.gpr .rsi = L.d ∧ u.gpr .rdi = L.scr + BitVec.ofNat 64 3489 ∧ u.gpr .rcx = BitVec.ofNat 64 P.Q ∧
        u.gpr .r8 = BitVec.ofNat 64 0 := by
  rw [show ([.mov32 .rax (.imm (BitVec.ofNat 32 b)), .store8 (at_ .rdi sMsg) .rax,
      .alu .add .rdi (.imm (BitVec.ofNat 32 (sMsg + 1))), .mov .rcx (.mem qOp), .alu32 .xor .r8 (.reg .r8)] : List Instr) =
    [.mov32 .rax (.imm (BitVec.ofNat 32 b)), .store8 (at_ .rdi sMsg) .rax] ++
      [.alu .add .rdi (.imm (BitVec.ofNat 32 (sMsg + 1)))] ++ [.mov .rcx (.mem qOp)] ++ [.alu32 .xor .r8 (.reg .r8)]
      from rfl, WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (byte_ok hL hc hdi b) fun u₁ ⟨hc₁, hg₁, hf₁, hb₁⟩ => ?_
  refine WP.mono (addI_ok hL hc₁ (d := .rdi) (by decide) (n := sMsg + 1) (by decide)) fun u₂ h₂ => ?_
  refine WP.mono (ldQ_ok hA hL hx hs h₂.ctx (d := .rcx) (by decide)) fun u₃ h₃ => ?_
  refine WP.mono (xor8_ok hL h₃.ctx) fun u₄ h₄ => ?_
  obtain hm₄ : u₄.mem = u₁.mem := by rw [h₄.mem, h₃.mem, h₂.mem]
  refine ⟨h₄.ctx, hm₄ ▸ hf₁, hm₄ ▸ hb₁, ?_, ?_, by rw [h₄.keep _ (by decide), h₃.val], h₄.val⟩
  · rw [h₄.keep _ (by decide), h₃.keep _ (by decide), h₂.keep _ (by decide), hg₁ _ (by decide), hsi]
  · rw [h₄.keep _ (by decide), h₃.keep _ (by decide), h₂.val, hg₁ _ (by decide), hdi]; rfl

/-- `msgG`'s second block: the second copy's registers. -/
theorem msgB2_ok (hL : L.Ok) {u : State} (hc : Ctx L g m₀ u) (hcx : u.gpr .rcx = BitVec.ofNat 64 P.Q)
    (hdi : u.gpr .rdi = L.scr + BitVec.ofNat 64 3489) :
    WP isa (.block [.mov .rsi (.reg .rsp), .alu .add .rsi (.imm (BitVec.ofNat 32 fH)), .alu .add .rdi (.reg .rcx),
      .alu32 .xor .r8 (.reg .r8)]) u fun u' => Ctx L g m₀ u' ∧ u'.mem = u.mem ∧
        u'.gpr .rsi = L.B + BitVec.ofNat 64 (24 + fH) ∧ u'.gpr .rdi = L.scr + BitVec.ofNat 64 (3489 + P.Q) ∧
        u'.gpr .rcx = BitVec.ofNat 64 P.Q ∧ u'.gpr .r8 = BitVec.ofNat 64 0 :=
  WP.mono (blkR_ok hL rfl hc (Q := fun u => u.gpr .rsi = L.B + BitVec.ofNat 64 (24 + fH) ∧
      u.gpr .rdi = L.scr + BitVec.ofNat 64 (3489 + P.Q) ∧ u.gpr .r8 = BitVec.ofNat 64 0 ∧
      u.gpr .rcx = BitVec.ofNat 64 P.Q) (by
    have hrsp := hc.rsp
    xrun [hcx, hdi, hrsp, Offset.add_add, VG.Proof.MlKem.X86_64.sx_ofNat, fH]))
    fun _ ⟨hc', _, hm, si, di, r8, cx⟩ => ⟨hc', hm, si, di, cx, r8⟩

/-- The message `b ‖ d ‖ h` at `scratch + 3488`, `Q` bytes each. -/
theorem msgG_ok (hA : P.R.big = false) (hL : L.Ok) (hx : slotR P L ∈ L.xr) (hs : SlotsG P L m₀) (hq : L.q = P.Q)
    {t : State} (hc : Ctx L g m₀ t) (hdi : t.gpr .rdi = L.scr) (hsi : t.gpr .rsi = L.d) (b : Nat) :
    WP isa (msgG b) t fun t' => Ctx L g m₀ t' ∧
      Frame [⟨L.scr + BitVec.ofNat 64 3488, 1 + 2 * P.Q⟩] t.mem t'.mem ∧
      Spec.Sha256.bytesAt t'.mem (L.scr + BitVec.ofNat 64 3488) (1 + 2 * P.Q) =
        [BitVec.ofNat 8 b] ++ (Spec.Sha256.bytesAt t.mem L.d P.Q ++ hOf P L t.mem) := by
  obtain ⟨-, -, hQ64⟩ := P.sizesA hA
  have hQ8 : 8 ≤ P.Q := P.R.len_words.1
  have he := L.he
  obtain hfv : fH = 248 := rfl
  obtain hfH : (cfgOf P).fHo = fH := by simp only [Cfg.fHo, show (cfgOf P).big = false from hA, Bool.false_eq_true, ite_false]
  rw [msgG]
  refine WP.seq (WP.mono (msgB1_ok hA hL hx hs hc hdi hsi b) fun u₄ ⟨hc₄, hf₁, hb₁, hsi₄, hdi₄, hcx₄, h8₄⟩ => ?_)
  refine WP.seq (WP.mono (cpS_ok hL hc₄ (q := L.d) (d := 3489) (n := P.Q) (by omega_arith) (by omega_arith)
    (by omega_arith) hcx₄ hdi₄ hsi₄ h8₄
    (fun i hi => hc₄.inD (o := i) (n := 1) (by omega_arith) (by omega_arith))
    (fun i hi => (hL.dc.sub_left (Offset.sub_base _ (d := i) (n := 1) (k := L.q) (by omega_arith))).sub_right
      (Offset.sub_base _ (by omega_arith)))) fun u₅ ⟨hc₅, hg₅, hf₅, hb₅⟩ => ?_)
  refine WP.seq (WP.mono (msgB2_ok hL hc₅ ((hg₅ _ (by decide) (by decide)).trans hcx₄)
    ((hg₅ _ (by decide) (by decide)).trans hdi₄)) fun u₆ ⟨hc₆, hm₆, hsi₆, hdi₆, hcx₆, h8₆⟩ => ?_)
  refine WP.mono (cpS_ok hL hc₆ (q := L.B + BitVec.ofNat 64 (24 + fH)) (d := 3489 + P.Q) (n := P.Q) (by omega_arith)
    (by omega_arith) (by omega_arith) hcx₆ hdi₆ hsi₆ h8₆
    (fun i hi => by
      rw [Offset.add_add]
      exact ⟨L.FR, by rw [hc₆.rd, hc₆.wr]; simp, Offset.contains _ (by omega_arith) (by omega_arith)
        (by omega_arith)⟩)
    (fun i hi => by rw [Offset.add_add]; exact hL.stk_scr (by simp only [fH]; omega_arith) (by omega_arith)))
    fun t' ⟨hc', _, hf', hb'⟩ => ⟨hc', ?_, ?_⟩
  · refine ((hf₁.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩).trans
      (hf₅.sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩)).trans
      ((hm₆ ▸ hf').sub fun r hr => ⟨_, List.mem_singleton_self _, ?_⟩) <;>
    · simp only [List.mem_singleton] at hr; subst hr
      exact Offset.sub _ (by omega_arith) (by omega_arith)
  · obtain hd₁ : Spec.Sha256.bytesAt u₄.mem L.d P.Q = Spec.Sha256.bytesAt t.mem L.d P.Q :=
      bytesAt_frame hf₁ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact (hL.dc.sub_left (Region.sub_prefix (by rw [hq]))).sub_right (Offset.sub_base _ (by omega_arith)))
        (by omega_arith)
    obtain hh₁ : hOf P L u₄.mem = hOf P L t.mem := bytesAt_frame hf₁ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        rw [hfH]; exact hL.stk_scr (by simp only [fH]; omega_arith) (by omega_arith)) (by omega_arith)
    obtain hh₅ : Spec.Sha256.bytesAt u₆.mem (L.B + BitVec.ofNat 64 (24 + fH)) P.Q = hOf P L u₄.mem := by
      rw [hm₆, hOf, hfH]
      exact bytesAt_frame hf₅ (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact hL.stk_scr (by simp only [fH]; omega_arith) (by omega_arith)) (by omega_arith)
    obtain hb₅' : Spec.Sha256.bytesAt t'.mem (L.scr + BitVec.ofNat 64 3489) P.Q = Spec.Sha256.bytesAt t.mem L.d P.Q := by
      rw [bytesAt_frame hf' (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact Offset.disjoint _ (.inl (by omega_arith)) (by omega_arith) (by omega_arith)) (by omega_arith), hm₆, hb₅,
        hd₁]
    obtain hb₁' : Spec.Sha256.bytesAt t'.mem (L.scr + BitVec.ofNat 64 3488) 1 = [BitVec.ofNat 8 b] := by
      rw [bytesAt_frame hf' (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact Offset.disjoint _ (.inl (by omega_arith)) (by omega_arith) (by omega_arith)) (by omega_arith), hm₆,
        bytesAt_frame hf₅ (fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact Offset.disjoint _ (.inl (by omega_arith)) (by omega_arith) (by omega_arith)) (by omega_arith), hb₁]
    rw [show 1 + 2 * P.Q = 1 + (P.Q + P.Q) by omega_arith, Proof.Hmac.Common.bytesAt_add, Proof.Hmac.Common.bytesAt_add,
      Offset.add_add, Offset.add_add, hb₁', hb₅', hb', hh₅, hh₁]

/-- `K = HMAC_K(V ‖ b ‖ d ‖ h)`, then `V = HMAC_K(V)` (steps d–e, f–g), with `Q` from its slot. -/
theorem rekeyFullG_ok (hA : P.R.big = false) (hL : L.Ok) (hx : slotR P L ∈ L.xr) (hs : SlotsG P L m₀)
    (hq : HOk P L) {t : State} (hc : Ctx L g m₀ t) (b : Nat) (hS : b ≠ 0 → SavedK P L t.mem (kOf P L t.mem)) :
    WP isa ((cfgOf P).rekeyFullG b) t fun t' => Ctx L g m₀ t' ∧ Frame (KVW L) t.mem t'.mem ∧
      kOf P L t'.mem = P.mac (kOf P L t.mem) (vOf P L t.mem ++ [BitVec.ofNat 8 b] ++
        (Spec.Sha256.bytesAt t.mem L.d P.Q ++ hOf P L t.mem)) ∧
      vOf P L t'.mem = P.mac (kOf P L t'.mem) (vOf P L t.mem) ∧ SavedK P L t'.mem (kOf P L t'.mem) := by
  obtain ⟨-, -, hQ64⟩ := P.sizesA hA
  have hT := hq.2
  unfold Cfg.rekeyFullG
  refine WP.seq (WP.mono (ptrs_ok hL hc) fun p ⟨hcp, hmp, hdip, hsip⟩ => ?_)
  obtain hS' : decide (b = 0) = false → SavedK P L p.mem (kOf P L p.mem) := fun h => by
    rw [hmp]; exact hS (by simpa using h)
  rw [← hmp]
  refine WP.seq (WP.mono (msgG_ok hA hL hx hs hq.1 hcp hdip hsip b) fun u ⟨hcu, hfu, hbu⟩ => ?_)
  obtain hsafe : Region.Disjoint ⟨L.B + BitVec.ofNat 64 24, 128⟩ ⟨L.scr + BitVec.ofNat 64 3488, 1 + 2 * P.Q⟩ :=
    hL.stk_scr (by have := L.he; omega_arith) (by omega_arith)
  obtain hku : kOf P L u.mem = kOf P L p.mem := bytesAt_frame hfu (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact hsafe.sub_left (Offset.sub _ (by omega_arith) (by nums))) (by nums)
  obtain hvu : vOf P L u.mem = vOf P L p.mem := bytesAt_frame hfu (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact hsafe.sub_left (Offset.sub _ (by omega_arith) (by nums))) (by nums)
  obtain hSu : decide (b = 0) = false → SavedK P L u.mem (kOf P L u.mem) := fun h => hku ▸ (hS' h).frame hfu
    fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact Offset.disjoint _ (by omega_arith) (by nums) (by omega_arith)
  refine WP.seq (WP.mono (hmacKG_ok hA hL hx hs hT hcu (decide (b = 0)) hSu) fun w ⟨hcw, hfw, hvw, hkw⟩ => ?_)
  refine WP.mono (hmacVS_ok hL hT hcw) fun t' ⟨hc', hf', hk', hv', hs'⟩ => ⟨hc', ?_, ?_, ?_, hs'⟩
  · exact ((hfu.sub (kvw_of fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact .inl (Offset.sub_base _ (by omega_arith)))).trans hfw).trans hf'
  · rw [hk', hkw, hku, hvu, hbu, List.append_assoc]
  · rw [hv', hk', hvw, hvu]

/-! ## The number of candidates, from its slot -/

theorem initCntS_ok (hA : P.R.big = false) (hL : L.Ok) (hx : slotR P L ∈ L.xr) (hs : SlotsG P L m₀) {t : State}
    (hc : Ctx L g m₀ t) :
    WP isa (.block Cfg.initCntS) t fun t' => Ctx L g m₀ t' ∧
      Frame [⟨L.B + BitVec.ofNat 64 200, 8⟩] t.mem t'.mem ∧ cnt L t'.mem = BitVec.ofNat 64 P.I.tries := by
  have h4 : 4 ≤ P.w := P.R.n4
  have w := hc.inFrW (d := 200) (n := 8) (by omega_arith) (by omega_arith)
  obtain hr : InRegions (t.rd ++ t.wr) (L.B + BitVec.ofNat 64 648) 8 :=
    hc.inSlot hA hx (by omega_arith) (by omega_arith)
  obtain hv := (hc.slots hA hL hx hs).tr
  refine Ctx.of_keep hL hc ?_ (by rfl) fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact safe_low L (by omega_arith)
  apply WP.of_runBlock
  simp only [Cfg.initCntS, frameBytes, slotTries, extra, fCnt, runBlock_cons, runStep_some, runBlock_nil, exec,
    readSrc, State.load64, State.store64, ea_stk, Option.map_some, RegUpd.gpr_setReg_self, RegUpd.gpr_setReg,
    reduceCtorEq, ite_false, RegUpd.wr_setReg, RegUpd.rd_setReg, RegUpd.mem_setReg, hc.rsp, Offset.add_add,
    Nat.reduceAdd, Nat.reduceMul, hr, hv, w, ite_true, Option.some.injEq, exists_eq_left']
  refine ⟨by triv, by triv, (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _), ?_⟩
  simp only [cnt, Mem.readW_writeW_self64]

end VG.Proof.Ecdsa.Rfc6979.X86_64

namespace VG.Proof.Ecdsa.Rfc6979.X86_64

open VG VG.X86_64 VG.Impl.Ecdsa.Rfc6979.X86_64
open VG.Impl.Ecdsa.Rfc6979.X86_64.Shared (qOp tStepG coreArgsG frameBytes slotCore msgG updMArgsG finArgsG)

variable {P : RfcHash} {L : Lay P.I.hashLen} {g : Reg → BitVec 64} {m₀ : Mem}

/-! ## The candidate -/

/-- `cmp rax, [qOp]`: the carry flag set iff `rax < Q`. -/
theorem cmpQ_ok (hA : P.R.big = false) (hL : L.Ok) (hx : slotR P L ∈ L.xr) (hs : SlotsG P L m₀) {u : State}
    (hc : Ctx L g m₀ u) {n : Nat} (hax : u.gpr .rax = BitVec.ofNat 64 n) (hn : n < 2 ^ 63) :
    WP isa (.block [.alu .cmp .rax (.mem qOp)]) u fun u' =>
      Ctx L g m₀ u' ∧ u'.mem = u.mem ∧ u'.cf = some (decide (n < P.Q)) := by
  obtain ⟨hr, hv⟩ := qOp_read hA hL hx hs hc
  obtain ⟨-, -, hQ64⟩ := P.sizesA hA
  have hQt : (BitVec.ofNat 64 P.Q).toNat = P.Q := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith)]
  have hnt : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith)]
  refine WP.mono (Ctx.of_keep (ws := []) (Q := fun u' => u'.mem = u.mem ∧ u'.cf = some (decide (n < P.Q))) hL hc ?_
    (by rfl) fun r hr => absurd hr (List.not_mem_nil)) fun u' ⟨hc', _, hq⟩ => ⟨hc', hq⟩
  apply WP.of_runBlock
  simp only [qOp, Shared.frameBytes, Shared.slotQ, extra, runBlock_cons, runStep_some, runBlock_nil, exec, execAlu,
    readSrc, State.load64, ea_stk, hc.rsp, Offset.add_add, Nat.reduceAdd, Nat.reduceMul, hr, hv, ite_true, hax, hQt,
    hnt, RegUpd.wr_arithFlags, RegUpd.rd_arithFlags, RegUpd.mem_arithFlags, RegUpd.cf_arithFlags, Option.bind_some,
    Option.some.injEq, exists_eq_left']
  exact ⟨trivial, trivial, Frame.refl _ _, trivial, trivial⟩

/-- `T`'s length from `rax`. -/
theorem stT_ok (hL : L.Ok) {u : State} (hc : Ctx L g m₀ u) :
    WP isa (.block [.store (stk fTlen) .rax]) u fun u' => Ctx L g m₀ u' ∧
      Frame [⟨L.B + BitVec.ofNat 64 (24 + fTlen), 8⟩] u.mem u'.mem ∧ tlen L u'.mem = u.gpr .rax ∧
      u'.gpr .rax = u.gpr .rax := by
  have w := hc.inFrW (d := 152) (n := 8) (by omega_arith) (by have := L.he; omega_arith)
  refine Ctx.of_keep hL hc ?_ (by rfl) fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact safe_low L (by decide)
  apply WP.of_runBlock
  simp only [fTlen, runBlock_cons, runStep_some, runBlock_nil, exec, State.store64, ea_stk, hc.rsp, Offset.add_add,
    Nat.reduceAdd, w, ite_true, Option.some.injEq, exists_eq_left']
  exact ⟨by triv, by triv, (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _),
    Mem.readW_writeW_self64 _ _ _, by triv⟩

/-- `tStepG` does what `tStep` does. -/
theorem tStepG_ok (hA : P.R.big = false) (hL : L.Ok) (hT : TabL P L) (hx : slotR P L ∈ L.xr)
    (hs : SlotsG P L m₀) : TStepOk P L g m₀ tStepG := by
  intro u a hc ha hn
  have he := L.he
  rw [show tStepG = [.mov .rax (.mem (stk fTlen))] ++ [.alu .add .rax (.mem (stk fDl))] ++
      [.store (stk fTlen) .rax] ++ [.alu .cmp .rax (.mem qOp)] from rfl,
    WP.block_append_iff, WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (ldF_ok hL hc (d := .rax) (by decide) (o := fTlen) (by simp only [fTlen]; omega_using [])) fun u₁ h₁ => ?_
  refine WP.mono (addF_ok hL h₁.ctx (d := .rax) (by decide) (o := fDl) (by simp only [fDl]; omega_using [])) fun u₂ h₂ => ?_
  have hax : u₂.gpr .rax = BitVec.ofNat 64 (a + P.H.D) := by
    rw [h₂.val, h₁.val, h₁.mem, hc.dl hT, show u.mem.readW (L.B + BitVec.ofNat 64 (24 + fTlen)) 64 = tlen L u.mem
      from rfl, ha, BitVec.ofNat_add_ofNat]
  refine WP.mono (stT_ok hL h₂.ctx) fun u₃ ⟨hc₃, hf₃, hl₃, hg₃⟩ => ?_
  refine WP.mono (cmpQ_ok hA hL hx hs hc₃ (by rw [hg₃]; exact hax) hn) fun u₄ ⟨hc₄, hm₄, hcf₄⟩ => ?_
  rw [h₂.mem, h₁.mem] at hf₃
  exact ⟨hc₄, hm₄ ▸ hf₃, by rw [hm₄, hl₃, hax], hcf₄⟩

/-- The candidate (`cand_ok`), with `Q` from its slot. -/
theorem candG_ok (hA : P.R.big = false) (hL : L.Ok) (hT : TabL P L) (hx : slotR P L ∈ L.xr) (hs : SlotsG P L m₀)
    {t : State} (hc : Ctx L g m₀ t) (hS : SavedK P L t.mem (kOf P L t.mem)) :
    WP isa (cfgOf P).candG t fun u => Ctx L g m₀ u ∧ Frame (CW L) t.mem u.mem ∧ kOf P L u.mem = kOf P L t.mem ∧
      vOf P L u.mem = (Spec.Ecdsa.Rfc6979.genT P.ok.SH.H (kOf P L t.mem) P.nV (vOf P L t.mem)).2 ∧
      Spec.Weierstrass.ofBytes (Spec.Sha256.bytesAt u.mem (kArg P L) P.Q) =
        Spec.Ecdsa.Rfc6979.bits2int P.R.E.C
          (Spec.Ecdsa.Rfc6979.genT P.ok.SH.H (kOf P L t.mem) P.nV (vOf P L t.mem)).1 ∧
      SavedK P L u.mem (kOf P L t.mem) := by
  have hl := P.R.nBits_len
  obtain ⟨-, hND, hQN⟩ := nV_facts P
  rw [Cfg.candG]
  refine WP.seq (WP.mono (tInit_ci hL hc hS) fun u₀ hI0 => ?_)
  refine WP.mono (loop_okA hL hT (tStepG_ok hA hL hT hx hs) hI0) fun u₁ hI₁ => ?_
  have hTl := genT_length P (kOf P L t.mem) P.nV (vOf P L t.mem)
  have hbits : Spec.Ecdsa.Rfc6979.bits2int P.R.E.C
      (Spec.Ecdsa.Rfc6979.genT P.ok.SH.H (kOf P L t.mem) P.nV (vOf P L t.mem)).1 =
      Spec.Weierstrass.ofBytes (Spec.Sha256.bytesAt u₁.mem (kArg P L) P.Q) >>> P.R.sh := by
    rw [Spec.Ecdsa.Rfc6979.bits2int, hashToInt_takeR (R := P.Q) (by show _ ≤ 8 * P.R.E.C.len; omega_using [hl])
      (by rw [hTl]; exact hQN),
      show (Spec.Ecdsa.Rfc6979.genT P.ok.SH.H (kOf P L t.mem) P.nV (vOf P L t.mem)).1 =
        Spec.Sha256.bytesAt u₁.mem (kArg P L) (P.nV * P.H.D) from hI₁.t.symm,
      ← bytesAt_take _ _ hQN, show 8 * P.Q - Spec.Ecdsa.nBits P.R.E.C = P.R.sh by rw [hl.2.2]]
  have hsh : P.R.sh = 0 := by have := (P.R.sizesA hA).2.2.1; omega_using [hl, this]
  exact ⟨hI₁.ctx, hI₁.frame, hI₁.k, hI₁.v, by rw [hbits, hsh, Nat.shiftRight_zero], hI₁.saved⟩

/-! ## One candidate -/

theorem try₁G_ok (hA : P.R.big = false) (hL : L.Ok) (hk : CoreOk P L) (hx : slotR P L ∈ L.xr)
    (hs : SlotsG P L m₀) {t : State} (hc : Ctx L g m₀ t) {i : Nat} (hi : LoopInv P L m₀ i t) :
    WP isa (cfgOf P).candG t fun u => Ctx L g m₀ u ∧ P₁ P L m₀ i u :=
  WP.mono (candG_ok hA hL (hok_of hk).2 hx hs hc hi.saved) fun u₁ ⟨hc₁, hf₁, hk₁, hv₁, hb₁, _⟩ => ⟨hc₁, hi.lt,
    hk₁.trans hi.k, by rw [hv₁, hi.k, hi.v], (cnt_frame hf₁ (cw_cnt hL)).trans hi.cnt, hi.fails,
    hi.dg.frameOf hL hf₁ cw_apart, by rw [hb₁, hi.k, hi.v]; rfl⟩

/-- `core`'s arguments: `coreArgs`, whose digest is `X`'s. -/
theorem coreArgsG_eq (hA : P.R.big = false) : coreArgsG = (cfgOf P).coreArgs := by
  simp only [Cfg.coreArgs, Cfg.fDg, show (cfgOf P).big = false from hA, Bool.false_eq_true, ite_false]; rfl

/-- The address `call [rsp + frameBytes + slotCore]` loads: the slot's on entry. -/
theorem slotCore_load (hA : P.R.big = false) (hL : L.Ok) (hx : slotR P L ∈ L.xr) {t : State}
    (hc : Ctx L g m₀ t) :
    t.load64 (t.ea (stk (frameBytes + slotCore))) = some (m₀.readW (L.B + BitVec.ofNat 64 640) 64) := by
  have h4 : 4 ≤ P.w := P.R.n4
  have hr : InRegions (t.rd ++ t.wr) (L.B + BitVec.ofNat 64 640) 8 := hc.inSlot hA hx (by omega_arith) (by omega_arith)
  have hv := hc.slotW hA hL hx (d := 640) (by omega_arith) (by omega_arith)
  simp only [State.load64, ea_stk, hc.rsp, Offset.add_add, frameBytes, slotCore, extra, Nat.reduceAdd,
    Nat.reduceMul, hr, hv, ite_true]

/-- `core`, called through its slot, which holds its address `σ`. -/
theorem try₃G_ok (hA : P.R.big = false) (hL : L.Ok) (hk : CoreOk P L) (hx : slotR P L ∈ L.xr) {σ : Addr}
    (hco : m₀.readW (L.B + BitVec.ofNat 64 640) 64 = σ) {t : State} (hc : Ctx L g m₀ t)
    (hsy : t.syms (cfgOf P).coreN = σ) {i : Nat} (hi : P₁ P L m₀ i t) (ha : Args P L t) :
    WP isa (.icall (.callm (stk (frameBytes + slotCore))) (cfgOf P).coreN (cfgOf P).coreC (.block [])) t
      fun u => Ctx L g m₀ u ∧ P₃ P L m₀ i u := by
  refine WP.icalls_of_call (M := isa) (ts := [((cfgOf P).coreN, (cfgOf P).coreC)]) (a := σ) ?_ ?_
    (try₃_ok hL hk hc hi ha)
  · exact (slotCore_load hA hL hx hc).trans (congrArg some hco)
  · show List.find? (fun (p : String × Prog isa) => t.syms p.1 == σ) [((cfgOf P).coreN, (cfgOf P).coreC)] = _
    simp only [List.find?_cons, hsy, beq_self_eq_true]

/-- One candidate (`tryOne_ok`), with `Q`, `n` and `core` from the slots. -/
theorem tryOneG_ok (hA : P.R.big = false) (hL : L.Ok) (hk : CoreOk P L) (hx : slotR P L ∈ L.xr)
    (hs : SlotsG P L m₀) {σ : Addr} (hco : m₀.readW (L.B + BitVec.ofNat 64 640) 64 = σ) {t : State}
    (hc : Ctx L g m₀ t) (hsy : t.syms (cfgOf P).coreN = σ) {i : Nat} (hi : LoopInv P L m₀ i t) :
    WP isa (cfgOf P).tryOneG t fun t' => Ctx L g m₀ t' ∧ t'.syms (cfgOf P).coreN = σ ∧
      ((isa.eval .ne t' = some false ∧ Exit P L m₀ i t') ∨
        (isa.eval .ne t' = some true ∧ LoopInv P L m₀ (i + 1) t')) := by
  rw [Cfg.tryOneG, coreArgsG_eq hA]
  exact WP.seq (WP.mono_syms (try₁G_ok hA hL hk hx hs hc hi) fun u₁ ⟨h₁, p₁⟩ sy₁ =>
    WP.seq (WP.mono_syms (try₂_ok hL h₁ p₁) fun u₂ ⟨h₂, p₂, a₂⟩ sy₂ =>
      WP.seq (WP.mono_syms (try₃G_ok hA hL hk hx hco h₂ (by rw [sy₂, sy₁, hsy]) p₂ a₂) fun u₃ ⟨h₃, p₃⟩ sy₃ =>
        WP.seq (WP.mono_syms (try₄_ok hL hk h₃ p₃) fun u₄ ⟨h₄, p₄⟩ sy₄ =>
          WP.mono_syms (branch_ok hL hk h₄ p₄) fun _ ⟨h₅, p₅⟩ sy₅ =>
            ⟨h₅, by rw [sy₅, sy₄, sy₃, sy₂, sy₁, hsy], p₅⟩))))

/-- The candidates' loop (`tries_ok`). -/
theorem triesG_ok (hA : P.R.big = false) (hL : L.Ok) (hk : CoreOk P L) (hx : slotR P L ∈ L.xr)
    (hs : SlotsG P L m₀) {σ : Addr} (hco : m₀.readW (L.B + BitVec.ofNat 64 640) 64 = σ) {t : State}
    (hc : Ctx L g m₀ t) (hsy : t.syms (cfgOf P).coreN = σ) (h0 : LoopInv P L m₀ 0 t) :
    WP isa (.loop (cfgOf P).tryOneG .ne) t fun t' => Ctx L g m₀ t' ∧ ∃ i, Exit P L m₀ i t' := by
  refine WP.loop (M := isa) (fun n (s : State) => Ctx L g m₀ s ∧ s.syms (cfgOf P).coreN = σ ∧
      LoopInv P L m₀ (P.I.tries - n) s ∧ n ≤ P.I.tries) ?_ P.I.tries t
    ⟨hc, hsy, by rw [Nat.sub_self]; exact h0, Nat.le_refl _⟩
  rintro n s ⟨hcs, hss, hi, hn⟩
  have hn1 : 1 ≤ n := by have := hi.lt; omega_using [this]
  refine WP.mono (tryOneG_ok hA hL hk hx hs hco hcs hss hi) fun s' ⟨hc', hs', h⟩ => ?_
  rcases h with ⟨he, hx'⟩ | ⟨he, hx'⟩
  · exact .inl ⟨he, hc', _, hx'⟩
  · refine .inr ⟨he, n - 1, by omega_using [hn1], hc', hs', ?_, by omega_using [hn]⟩
    rwa [show P.I.tries - (n - 1) = P.I.tries - n + 1 by omega_using [hn, hn1]]

/-! ## Steps a–g -/

theorem stageXG_ok (hA : P.R.big = false) (hL : L.Ok) (hk : CoreOk P L) (hx : slotR P L ∈ L.xr)
    (hs : SlotsG P L m₀) {u : State} (hc : Ctx L g m₀ u) :
    WP isa Shared.prepXG u fun u' => Ctx L g m₀ u' ∧ QX P L m₀ u' ∧
      ∀ k, 340 ≤ k → k < 344 → u'.mem (L.B + BitVec.ofNat 64 k) = 0#8 := by
  have hT : TabL P L := (hok_of hk).2
  have hD : P.H.D = P.I.hashLen := P.len.symm
  obtain ⟨-, -, -, -, -, -, hD16, hD64, -, -, -, -, -, -, hQ8, hQ66, -, -⟩ := P.sizes
  have hdg : Spec.Sha256.bytesAt u.mem L.dg (min P.H.D P.Q) =
      (hBOf P L m₀).take (min P.H.D P.Q) := by
    rw [hc.dgBytes hL (by rw [← hD]; omega_using []), hBOf, ← bytesAt_take _ _ (Nat.min_le_left _ _)]
  exact WP.mono (prepXG_ok hL hT (by rw [← hD]) hA hx hs hc) fun u₁ ⟨hc₁, _, hx₁, hz₁⟩ =>
    ⟨hc₁, by show Spec.Sha256.bytesAt _ _ _ = _; rw [hx₁, hdg], hz₁⟩

theorem stageHG_ok (hA : P.R.big = false) (hL : L.Ok) (hx : slotR P L ∈ L.xr) (hs : SlotsG P L m₀)
    {u₁ : State} (hc₁ : Ctx L g m₀ u₁) (hx₁ : QX P L m₀ u₁)
    (hz : ∀ k, 340 ≤ k → k < 344 → u₁.mem (L.B + BitVec.ofNat 64 k) = 0#8) :
    WP isa Shared.reduceG u₁ fun u' => Ctx L g m₀ u' ∧ QA P L m₀ u' := by
  have hl := P.R.nBits_len
  obtain ⟨-, -, -, -, -, -, hD16, hD64, -, -, -, -, -, -, hQ8, hQ66, -, -⟩ := P.sizes
  obtain ⟨-, -, hQ64⟩ := P.sizesA hA
  obtain ⟨-, hb₂, -, -, -, -, hb₇⟩ := hb_facts (L := L) hA
  obtain ⟨g3, gw, gq, gq', gm⟩ := wG_facts hA
  have hlB : (hBOf P L m₀).length = P.H.D := length_bytesAt _ _ _
  unfold QX at hx₁
  have hq : Spec.Ecdsa.nBits P.R.E.C = 8 * P.Q := (P.R.sizesA hA).2.2.1
  have hX : Spec.Weierstrass.ofBytes (Spec.Sha256.bytesAt u₁.mem (xa L) P.Q) = eOf P L m₀ := by
    rw [show xa L = L.B + BitVec.ofNat 64 (24 + fX) from rfl, hx₁, x_eq hq P.R.n_ne hlB]
  refine WP.mono (reduceG_ok hA hL hx hs hc₁ hz) fun u₂ ⟨hc₂, hf₂, hh₂⟩ => ⟨hc₂, ?_, ?_⟩
  · show Spec.Sha256.bytesAt u₂.mem (L.B + BitVec.ofNat 64 (24 + (cfgOf P).fHo)) P.Q = _
    rw [show (cfgOf P).fHo = fH by simp only [Cfg.fHo, show (cfgOf P).big = false from hA, Bool.false_eq_true,
      ite_false], show 24 + fH = hB from rfl, hh₂, hX, hSpec, Spec.Ecdsa.Rfc6979.bits2octets,
      Spec.Ecdsa.Rfc6979.int2octets, Spec.Ecdsa.Rfc6979.bits2int, rlen_eq]
  · unfold DgOk
    simp only [dgArg, hA, Bool.false_eq_true, ite_false]
    simp only [fX] at hb₇
    rw [bytesAt_frame hf₂ (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact Offset.disjoint _ (.inr (by simp only [fX]; omega_using [])) (by simp only [fX]; omega_using [hQ66])
            (by omega_using [])
        · exact Offset.disjoint _ (.inr (by simp only [fX]; omega_arith)) (by simp only [fX]; omega_using [hQ66])
            (by omega_arith)) (by omega_using [hQ66]),
      hashToInt_takeQ hq (by rw [length_bytesAt]), List.take_of_length_le (by rw [length_bytesAt])]
    exact hX

theorem stageCG_ok (hA : P.R.big = false) (hL : L.Ok) (hk : CoreOk P L) (hx : slotR P L ∈ L.xr)
    (hs : SlotsG P L m₀) {u : State} (hc : Ctx L g m₀ u) (hq : QB P L m₀ u) :
    WP isa ((cfgOf P).rekeyFullG 0) u fun u' => Ctx L g m₀ u' ∧ QC P L m₀ u' :=
  WP.mono (rekeyFullG_ok hA hL hx hs (hok_of hk) hc 0 fun h => absurd rfl h) fun u' ⟨hc', hf', hk', hv', hS'⟩ =>
    ⟨(hOf_kvw hL hf').trans hq.h,
      by rw [hk', hq.k, hq.v, hq.h, hc.dBytes hL (by rw [hk.1])],
      by rw [hv', hk', hq.k, hq.v, hq.h, hc.dBytes hL (by rw [hk.1])], hq.dg.frameOf hL hf' kvw_apart, hS'⟩ |>
    fun h => ⟨hc', h⟩

theorem stageDG_ok (hA : P.R.big = false) (hL : L.Ok) (hk : CoreOk P L) (hx : slotR P L ∈ L.xr)
    (hs : SlotsG P L m₀) {u : State} (hc : Ctx L g m₀ u) (hq : QC P L m₀ u) :
    WP isa ((cfgOf P).rekeyFullG 1) u fun u' => Ctx L g m₀ u' ∧ QD P L m₀ u' :=
  WP.mono (rekeyFullG_ok hA hL hx hs (hok_of hk) hc 1 fun _ => hq.saved) fun u' ⟨hc', hf', hk', hv', hS'⟩ =>
    ⟨hc', by rw [kv0_eq', hk', hq.k, hq.v, hq.h, hc.dBytes hL (by rw [hk.1])],
      by rw [kv0_eq', hv', hk', hq.k, hq.v, hq.h, hc.dBytes hL (by rw [hk.1])], hq.dg.frameOf hL hf' kvw_apart, hS'⟩

theorem stageEG_ok (hA : P.R.big = false) (hL : L.Ok) (hx : slotR P L ∈ L.xr) (hs : SlotsG P L m₀) {u : State}
    (hc : Ctx L g m₀ u) (hq : QD P L m₀ u) :
    WP isa (.block Cfg.initCntS) u fun u' => Ctx L g m₀ u' ∧ LoopInv P L m₀ 0 u' :=
  WP.mono (initCntS_ok hA hL hx hs hc) fun u' ⟨hc', hf', hn'⟩ => ⟨hc', P.tries_pos,
    (bytesAt_frame hf' (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact Offset.disjoint _ (by nums) (by nums) (by nums))
      (by nums)).trans hq.k,
    (bytesAt_frame hf' (fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact Offset.disjoint _ (by nums) (by nums) (by nums))
      (by nums)).trans hq.v,
    by rw [hn', Nat.sub_zero], fun j hj => absurd hj (Nat.not_lt_zero _), hq.dg.frameOf hL hf' (by simp [DgApart]),
    by
      have hk' : kOf P L u'.mem = kOf P L u.mem := bytesAt_frame hf' (fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact Offset.disjoint _ (by nums) (by nums) (by nums)) (by nums)
      rw [hk']
      exact hq.saved.frame hf' fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr; exact (hL.stk_scr (by nums) (by nums)).symm⟩

/-- The frame's body (`body_ok`), with `Q`, `n`, the number of candidates and
`core`, whose address is `σ`, from the slots. -/
theorem bodyG_ok (hA : P.R.big = false) (hL : L.Ok) (hk : CoreOk P L) (hx : slotR P L ∈ L.xr)
    (hs : SlotsG P L m₀) {σ : Addr} (hco : m₀.readW (L.B + BitVec.ofNat 64 640) 64 = σ) {t : State}
    (hc : Ctx L g m₀ t) (hsy : t.syms (cfgOf P).coreN = σ) :
    WP isa (cfgOf P).bodyG t fun t' => Ctx L g m₀ t' ∧ ∃ i, Exit P L m₀ i t' := by
  rw [Cfg.bodyG]
  exact WP.seq (WP.mono_syms (stageXG_ok hA hL hk hx hs hc) fun _ ⟨h₀, q₀, z₀⟩ s₀ =>
    WP.seq (WP.mono_syms (stageHG_ok hA hL hx hs h₀ q₀ z₀) fun _ ⟨h₁, q₁⟩ s₁ =>
    WP.seq (WP.mono_syms (stageB_ok hL h₁ q₁) fun _ ⟨h₂, q₂⟩ s₂ =>
      WP.seq (WP.mono_syms (stageCG_ok hA hL hk hx hs h₂ q₂) fun _ ⟨h₃, q₃⟩ s₃ =>
        WP.seq (WP.mono_syms (stageDG_ok hA hL hk hx hs h₃ q₃) fun _ ⟨h₄, q₄⟩ s₄ =>
          WP.seq (WP.mono_syms (stageEG_ok hA hL hx hs h₄ q₄) fun _ ⟨h₅, q₅⟩ s₅ =>
            WP.seq (WP.mono (triesG_ok hA hL hk hx hs hco h₅ (by rw [s₅, s₄, s₃, s₂, s₁, s₀, hsy]) q₅)
              fun _ ⟨h₆, i, q₆⟩ =>
              WP.mono (stageG_ok hL hk h₆ q₆) fun _ ⟨h₇, q₇⟩ => ⟨h₇, i, q₇⟩)))))))

/-! ## The layout of a call, with the caller's slots -/

theorem pushRegs_withRegions (s : State) (rd wr : List Region) :
    ∀ rs, pushRegs (s.withRegions rd wr) rs = (pushRegs s rs).withRegions rd wr := by
  intro rs
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih => exact ih { s.setReg .rsp (s.gpr .rsp - 8) with mem := s.mem.writeW (s.gpr .rsp - 8) (s.gpr r) }

/-- `Ctx` of a layout with more regions it only reads (`xr`, of none before)
and the addresses of more functions public (`fa`, as before on `H`'s), of a
state that may read them too. -/
theorem Ctx.ext {dn : Nat} {L : Lay dn} {g : Reg → BitVec 64} {m₀ : Mem} {t t' : State} (hc : Ctx L g m₀ t)
    (hx : L.xr = []) {F : String → Addr} {X : List Region}
    (hF : ∀ n ∈ [L.H.hmacInitAnyN, L.H.updN, L.H.hmacFinN], F n = L.fa n) (hrd : t'.rd = t.rd ++ X)
    (hwr : t'.wr = t.wr) (hg : t'.gpr = t.gpr) (hm : t'.mem = t.mem) (hsy : t'.syms = t.syms) :
    Ctx ({ L with fa := F, xr := X } : Lay dn) g m₀ t' :=
  ⟨by rw [hrd, hc.rd]; simp only [Lay.TBLs, Lay.CR, hx, List.append_nil, List.append_assoc], by rw [hwr, hc.wr],
    by rw [hg, hc.rsp], fun r h₁ h₂ => by rw [hg]; exact hc.cs r h₁ h₂, by rw [hm]; exact hc.pScr,
    by rw [hm]; exact hc.pDg, by rw [hm]; exact hc.pD, by rw [hm]; exact hc.pOut, by rw [hm]; exact hc.pTab,
    by rw [hm]; exact hc.pDl, by rw [hm]; exact hc.pBl, by rw [hm]; exact hc.frame,
    fun c h => by rw [hsy]; exact hc.sy c h, hc.held, by rw [hsy]; exact hc.tabOk, by rw [hsy]; exact hc.tabMem,
    fun n h => by rw [hsy]; exact (hc.fsy n h).trans (hF n h).symm⟩

/-- `Lay.Ok` of a layout with more regions it only reads, apart from what it writes. -/
theorem Lay.Ok.ext {dn : Nat} {L : Lay dn} (hL : L.Ok) (hx : L.xr = []) {F : String → Addr} {X : List Region}
    (hX : ∀ T ∈ X, T.base.toNat + T.len ≤ 2 ^ 64 ∧ T.Disjoint L.OUT ∧ T.Disjoint L.SCR ∧ T.Disjoint L.STK ∧
      T.Disjoint L.STKX) :
    ({ L with fa := F, xr := X } : Lay dn).Ok :=
  { hL with
    tbl := fun T hT => by
      rcases List.mem_append.mp hT with h | h
      · exact hL.tbl T (by rw [Lay.TBLs, hx, List.append_nil]; exact h)
      · obtain ⟨a, b, c, d, -⟩ := hX T h; exact ⟨a, b, c, d⟩
    xt := fun T hT => by
      rcases List.mem_append.mp hT with h | h
      · exact hL.xt T (by rw [Lay.TBLs, hx, List.append_nil]; exact h)
      · exact (hX T h).2.2.2.2 }

/-- The layout of a call from `s` of `vg_ecdsa_rfc6979_sign`: `layOf`, with
the caller's slots read, and `core`'s address public. -/
abbrev layG (P : RfcHash) (s : State) : Lay P.I.hashLen :=
  { layOf P s with
    fa := fun n => if n ∈ [P.H.hmacInitAnyN, P.H.updN, P.H.hmacFinN, (cfgOf P).coreN] then s.syms n else 0
    xr := [⟨(layOf P s).B + BitVec.ofNat 64 640, 24 + 8 * P.w⟩] }

theorem slotR_layG (P : RfcHash) (s : State) : slotR P (layG P s) ∈ (layG P s).xr := List.mem_singleton_self _

/-- What the caller's slots need of a call from `s`, beyond the contract: they
do not wrap around, are apart from what the code writes, and hold `Q`, `n`'s
words, the number of candidates and `core`'s address. -/
structure SlotPre (P : RfcHash) (s : State) : Prop where
  nw : (layOf P s).B.toNat + 640 + (24 + 8 * P.w) ≤ 2 ^ 64
  out : (slotR P (layG P s)).Disjoint (layOf P s).OUT
  scr : (slotR P (layG P s)).Disjoint (layOf P s).SCR
  slots : SlotsG P (layG P s) s.mem
  core : s.mem.readW ((layOf P s).B + BitVec.ofNat 64 640) 64 = s.syms (cfgOf P).coreN

/-- The state of a call from `s` with the caller's slots readable. -/
abbrev withSlots (P : RfcHash) (s : State) : State := s.withRegions (s.rd ++ [slotR P (layG P s)]) s.wr

theorem layG_ok (hA : P.R.big = false) {ns : List String} {s : State} (h : (rfcP P ns).pre s) (hS : SlotPre P s) :
    (layG P s).Ok := by
  have h6 : P.w ≤ 8 := (P.sizesA hA).2.1
  have hL := lay_ok rfl P.R.hxs h
  have hxs := P.R.hxs
  have hb : (layOf P s).B.toNat + (248 + 8 * 48) ≤ 2 ^ 64 := hL.nb
  refine hL.ext rfl fun T hT => ?_
  simp only [List.mem_singleton] at hT; subst hT
  have hw : (layOf P s).B.toNat + 640 + (24 + 8 * P.w) ≤ 2 ^ 64 := hS.nw
  refine ⟨?_, hS.out, hS.scr, ?_, ?_⟩
  · show (_ + BitVec.ofNat 64 640).toNat + _ ≤ _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 640) (by decide), Nat.mod_eq_of_lt (by omega_arith)]
    exact hw
  · show Region.Disjoint ⟨(layOf P s).B + BitVec.ofNat 64 640, _⟩ ⟨(layOf P s).B, 248 + 8 * 48⟩
    exact Offset.disjoint_base _ (by omega_arith) (by omega_arith)
  · show Region.Disjoint ⟨(layOf P s).B + BitVec.ofNat 64 640, _⟩
      ⟨(layOf P s).B - BitVec.ofNat 64 (8 + P.R.xs), 256 + 8 * 48 + P.R.xs⟩
    rw [add_eq_subX _ _ P.R.xs]
    exact Offset.disjoint_base _ (by omega_arith) (by omega_arith)

theorem pushed_withRegions_gpr (rs : List Reg) (s : State) (rd wr : List Region) :
    (pushed rs (s.withRegions rd wr)).gpr = (pushed rs s).gpr := by
  show (pushRegs (s.withRegions rd wr) rs).gpr = (pushRegs s rs).gpr
  rw [pushRegs_withRegions]; rfl

theorem pushed_withRegions_mem (rs : List Reg) (s : State) (rd wr : List Region) :
    (pushed rs (s.withRegions rd wr)).mem = (pushed rs s).mem := by
  show (pushRegs (s.withRegions rd wr) rs).mem = (pushRegs s rs).mem
  rw [pushRegs_withRegions]; rfl

theorem pushed_withRegions_syms (rs : List Reg) (s : State) (rd wr : List Region) :
    (pushed rs (s.withRegions rd wr)).syms = (pushed rs s).syms := by
  show (pushRegs (s.withRegions rd wr) rs).syms = (pushRegs s rs).syms
  rw [pushRegs_withRegions]; rfl

theorem push_ctxG {ns : List String} {s : State} (h : (rfcP P ns).pre s) :
    Ctx (layG P s) s.gpr s.mem (pushed (pushRs 48) (withSlots P s)) :=
  Ctx.ext (push_ctx rfl P.R.hxs h) rfl (fun n hn => by
      replace hn : n ∈ [P.H.hmacInitAnyN, P.H.updN, P.H.hmacFinN] := hn
      have h4 : n ∈ [P.H.hmacInitAnyN, P.H.updN, P.H.hmacFinN, (cfgOf P).coreN] :=
        List.mem_append_left [(cfgOf P).coreN] hn
      show (if n ∈ [P.H.hmacInitAnyN, P.H.updN, P.H.hmacFinN, (cfgOf P).coreN] then s.syms n else 0) =
        (if n ∈ [P.H.hmacInitAnyN, P.H.updN, P.H.hmacFinN] then s.syms n else 0)
      simp only [h4, hn, ↓reduceIte])
    (by simp only [pushed_rd, State.withRegions_rd])
    (by simp only [pushed_wr, State.withRegions_wr, State.withRegions_gpr])
    (pushed_withRegions_gpr _ _ _ _) (pushed_withRegions_mem _ _ _ _) (pushed_withRegions_syms _ _ _ _)

/-! ## The function -/

/-- `vg_ecdsa_rfc6979_sign` after its entry (`sign_ok`), called from `s` with
the caller's slots readable. -/
theorem signG_ok (hA : P.R.big = false) {ns : List String} {s : State} (h : (rfcP P ns).pre s)
    (hS : SlotPre P s) :
    WP isa (.frame (.push (pushRs 48)) (cfgOf P).bodyG (.pop .rcx (pushRs 48).length)) (withSlots P s)
      fun s' => gprPreserved s s' ∧ (rfcP P ns).post s s' := by
  have hL := layG_ok hA h hS
  have hc := push_ctxG h
  have hsyc : (pushed (pushRs 48) (withSlots P s)).syms (cfgOf P).coreN = s.syms (cfgOf P).coreN := by
    rw [pushed_withRegions_syms]; exact congrFun (pushRegs_syms s (pushRs 48)) (cfgOf P).coreN
  refine WP.frame (rs := pushRs 48) (by simp [pushRs]) (by simp [pushRs]) (by decide)
    (by rw [pushRs_length (by decide)]; have := h.1; show _ ≤ (s.gpr .rsp).toNat; omega_using [this])
    (WP.mono (bodyG_ok hA hL (coreOk_lay P s) (slotR_layG P s) hS.slots hS.core hc hsyc) fun u ⟨hu, i, hx⟩ =>
      ⟨hu.rsp.trans hc.rsp.symm, hu.wr.trans hc.wr.symm, fun m uu fm => ?_⟩)
  rw [pushRs_length (by decide)] at fm
  generalize hX : ({ popped .rcx (pushRs 48).length u with mem := m, unknowns := uu } : State) = X
  have hXg : X.gpr = (popped .rcx (pushRs 48).length u).gpr := by rw [← hX]
  have hXm : X.mem = m := by rw [← hX]
  have hsub : Region.Sub ⟨s.gpr .rsp - BitVec.ofNat 64 (8 * (28 + 48)), 8 * (28 + 48)⟩
      ⟨s.gpr .rsp - BitVec.ofNat 64 (248 + 8 * 48), 248 + 8 * 48⟩ :=
    Offset.sub_below _ (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · have hrsp : X.gpr .rsp = s.gpr .rsp := by
      rw [hXg, popped_rsp, hu.rsp, pushRs_length (by decide), pop_rsp]
      exact lay_ret P.I.hashLen P.I.ecdsa.curve.len 48 rfl P.R.xs P.R.hxs P.R.E.combConsts P.H P.f s
    refine ⟨fun r hr => ?_, ?_⟩
    · by_cases hr' : r = .rsp
      · subst hr'; exact hrsp
      · rw [hXg, popped_gpr _ _ _ hr' (ne_cs hr (by decide)), hu.cs r hr hr']
    · rw [hXm]
      refine (fm.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) ?_ (by decide)).trans ?_
      · simp only [List.mem_singleton]
        rintro r rfl
        exact Offset.base_disjoint_below _ (by decide)
      refine hu.frame.readW (r := (layOf P s).RET) ?_ ?_ (by decide)
      · show (⟨_ + BitVec.ofNat 64 (248 + 8 * 48), 8⟩ : Region).Contains (s.gpr .rsp) 8
        rw [lay_ret P.I.hashLen P.I.ecdsa.curve.len 48 rfl P.R.xs P.R.hxs P.R.E.combConsts P.H P.f s]
        exact Region.contains_self _ _
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact hL.ro
        · exact hL.rc
        · show Region.Disjoint ⟨_ + BitVec.ofNat 64 (248 + 8 * 48), 8⟩
            ⟨_ - BitVec.ofNat 64 (8 + P.R.xs), 256 + 8 * 48 + P.R.xs⟩
          rw [add_eq_subX _ _ P.R.xs]
          exact Offset.disjoint_base _ (by omega_arith) (by have := P.R.hxs; omega_arith)
  · have hko : (⟨(layOf P s).out, 2 * P.I.ecdsa.curve.len⟩ : Region).Disjoint
        ⟨s.gpr .rsp - BitVec.ofNat 64 (8 * (28 + 48)), 8 * (28 + 48)⟩ :=
      fun x h₁ h₂ => hL.ko x (hsub x h₂) h₁
    rw [P.curveLen] at hko
    show match (result P.I s.mem (layG P s).d (layG P s).dg).1 with
      | some rs => _ | none => _
    rw [result_eq hx]
    have e₁ : 2 * P.I.ecdsa.curve.len = 2 * P.Q := by rw [P.curveLen]
    have e₂ : P.I.ecdsa.curve = P.R.E.C := by rw [P.ecdsa, P.R.curve]
    rw [e₁, e₂]
    refine hx.res.keep (by rw [hXg]; exact popped_gpr _ _ _ (by decide) (by decide)) ?_
    rw [hXm]
    simp only [Spec.Sha256.bytesAt]
    exact List.map_congr_left fun i hi => lost_byte fm hko (List.mem_range.mp hi)

theorem driverG_eq (P : RfcHash) :
    (cfgOf P).driverG = .seq (.block entry)
      (.frame (.push (pushRs 48)) (cfgOf P).bodyG (.pop .rcx (pushRs 48).length)) := by
  rw [pushRs_length (by decide)]; rfl

/-- An address in the caller's slots, from the frame's base. -/
theorem bsl (x : Addr) {d : Nat} (hd : 632 ≤ d) :
    x - BitVec.ofNat 64 (248 + 8 * 48) + BitVec.ofNat 64 d = x + BitVec.ofNat 64 (d - 632) := by
  have e : BitVec.ofNat 64 d = BitVec.ofNat 64 632 + BitVec.ofNat 64 (d - 632) := by
    rw [BitVec.ofNat_add_ofNat, show 632 + (d - 632) = d by omega_arith]
  rw [show 248 + 8 * 48 = 632 from rfl, e, ← BitVec.add_assoc, BitVec.sub_add_cancel]

section
open VG.Proof.Pbkdf2.Md.X86_64 (MdHash)
open VG.Proof.HmacTable.X86_64 (fnsOf names)

variable {R : RfcCurve} {T : Spec.Ecdsa.Rfc6979.TableInstance} {vs : List MdHash}

/-- The caller's slots, above the return address of a call from `s`. -/
abbrev slotsAt (R : RfcCurve) (s : State) : Region := ⟨s.gpr .rsp + BitVec.ofNat 64 8, 24 + 8 * R.E.n⟩

/-- What a call from `s` of `vg_ecdsa_rfc6979_sign` needs of the caller's
slots: they do not wrap around, are apart from `out` and `scratch`, and hold
`core`'s address, the number of candidates, `Q` and `n`'s words. -/
structure SlotPreW (R : RfcCurve) (tries : Nat) (s : State) : Prop where
  nw : (s.gpr .rsp).toNat + 8 + (24 + 8 * R.E.n) ≤ 2 ^ 64
  out : (slotsAt R s).Disjoint ⟨s.gpr .rdi, 2 * R.E.C.len⟩
  scr : (slotsAt R s).Disjoint ⟨s.gpr .r8, 8192⟩
  core : s.mem.readW (s.gpr .rsp + BitVec.ofNat 64 8) 64 = s.syms R.coreN
  tr : s.mem.readW (s.gpr .rsp + BitVec.ofNat 64 16) 64 = BitVec.ofNat 64 tries
  q : s.mem.readW (s.gpr .rsp + BitVec.ofNat 64 24) 64 = BitVec.ofNat 64 R.E.C.len
  n : ∀ j < R.E.n, s.mem.readW (s.gpr .rsp + BitVec.ofNat 64 (32 + 8 * j)) 64 =
    BitVec.ofNat 64 (R.E.C.n >>> (64 * j))

theorem slotPre_of (hC : CurveT R T) {w : MdHash} (hw : WOk w) {s u : State}
    (hp : (rfcP (hashOf hC vs w hw) (names vs)).pre u) (hS : SlotPreW R T.tries s) (hf : EntryF s u) :
    SlotPre (hashOf hC vs w hw) u := by
  obtain ⟨hg, hcx, -, -, hm, -, -, hsy⟩ := hf
  have hsp : u.gpr .rsp = s.gpr .rsp := hg .rsp (by decide) (by decide) (by decide)
  have hdi : u.gpr .rdi = s.gpr .rdi := hg .rdi (by decide) (by decide) (by decide)
  have h640 : 640 ≤ (s.gpr .rsp).toNat := by
    have := hp.1; rw [hsp] at this; exact Nat.le_trans (by omega_arith) this
  have eR : slotR (hashOf hC vs w hw) (layG (hashOf hC vs w hw) u) = slotsAt R s := by
    show (⟨u.gpr .rsp - BitVec.ofNat 64 (248 + 8 * 48) + BitVec.ofNat 64 640, _⟩ : Region) = _
    rw [bsl _ (by decide), hsp]; rfl
  have rd : ∀ d, 632 ≤ d → u.mem.readW (u.gpr .rsp - BitVec.ofNat 64 (248 + 8 * 48) + BitVec.ofNat 64 d) 64 =
      s.mem.readW (s.gpr .rsp + BitVec.ofNat 64 (d - 632)) 64 := fun d hd => by rw [bsl _ hd, hsp, hm]
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, fun j hj => ?_⟩, ?_⟩
  · show (u.gpr .rsp - BitVec.ofNat 64 (248 + 8 * 48)).toNat + 640 + _ ≤ _
    rw [hsp, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; omega_arith), BitVec.toNat_ofNat]
    have := hS.nw
    have hn : (hashOf hC vs w hw).w = R.E.n := rfl
    exact (by omega_arith)
  · rw [eR]; show Region.Disjoint _ ⟨u.gpr .rdi, 2 * (instOf T w).ecdsa.curve.len⟩
    have hl : (instOf T w).ecdsa.curve.len = R.E.C.len := (hashOf hC vs w hw).curveLen
    rw [hdi, hl]; exact hS.out
  · rw [eR]; show Region.Disjoint _ ⟨u.gpr .rcx, 8192⟩
    rw [hcx]; exact hS.scr
  · exact (rd 648 (by decide)).trans hS.tr
  · exact (rd 656 (by decide)).trans hS.q
  · refine (rd (664 + 8 * j) (by omega_arith)).trans ?_
    rw [show 664 + 8 * j - 632 = 32 + 8 * j by omega_arith]; exact hS.n j hj
  · show u.mem.readW (u.gpr .rsp - BitVec.ofNat 64 (248 + 8 * 48) + BitVec.ofNat 64 640) 64 = _
    rw [rd 640 (by decide), hsy]; exact hS.core

/-- `entry`'s run, with the caller's slots readable. -/
theorem entry_widen (hC : CurveT R T) {w : MdHash} (hw : WOk w) {s u : State} {tr : List Leak}
    (e : Exec isa (.block entry) s tr u) (hf : EntryF s u) :
    Exec isa (.block entry) (s.withRegions (s.rd ++ [slotsAt R s]) s.wr) tr (withSlots (hashOf hC vs w hw) u) := by
  have e' := Exec.widen e (rd := s.rd ++ [slotsAt R s]) (wr := s.wr)
    (Covers.of_mem fun r hr => by
      simp only [List.mem_append] at hr ⊢
      rcases hr with h | h
      · exact .inl (.inl h)
      · exact .inr h)
    (Covers.of_mem fun r hr => hr)
  obtain ⟨hg, -, -, -, -, hrd, hwr, -⟩ := hf
  have eR : slotR (hashOf hC vs w hw) (layG (hashOf hC vs w hw) u) = slotsAt R s := by
    show (⟨u.gpr .rsp - BitVec.ofNat 64 (248 + 8 * 48) + BitVec.ofNat 64 640, _⟩ : Region) = _
    rw [bsl _ (by decide), hg .rsp (by decide) (by decide) (by decide)]; rfl
  rw [withSlots, eR, hrd, hwr]
  exact e'

/-- `vg_ecdsa_rfc6979_sign` meets `tabK` (`signT_ok`), called from `s` with
the caller's slots readable, and keeps the callee-saved registers and its
return address. -/
theorem driverG_ok (hC : CurveT R T) (hA : R.big = false) {s : State} (h : (tabK R T vs).pre s)
    (hS : SlotPreW R T.tries s) :
    WP isa (cfgT R T.tries vs).driverG (s.withRegions (s.rd ++ [slotsAt R s]) s.wr) fun s' =>
      gprPreserved s s' ∧ (tabK R T vs).post s s' := by
  obtain ⟨w, -, hw, hp⟩ := h
  obtain ⟨tr, u, e, hf⟩ := entry_ok hp
  have e' := entry_widen (vs := vs) hC hw e hf
  rw [cfgT_eq hC vs hw, driverG_eq]
  have hpre := pre_at hC hw hp hf
  have hS' := slotPre_of hC hw hpre hS hf
  obtain ⟨hg, -, -, -, hm, -, -, -⟩ := hf
  obtain ⟨t₂, s', e₂, ⟨hcs, hret⟩, hpost⟩ := signG_ok hA hpre hS'
  refine ⟨_, s', Exec.seq e' e₂, ⟨fun r hr => ?_, ?_⟩, ?_⟩
  · rw [hcs r hr, hg r (ne_cs hr (by decide)) (ne_cs hr (by decide)) (ne_cs hr (by decide))]
  · rw [hg .rsp (by decide) (by decide) (by decide), hm] at hret; exact hret
  · intro w' _ hw' hp'
    obtain ⟨hG, hH⟩ := same_hash hw hw' (hp'.2.1.symm.trans hp.2.1)
    have e₁ := hg .rsi (by decide) (by decide) (by decide)
    have e₂ := hg .rdx (by decide) (by decide) (by decide)
    have e₃ := hg .rdi (by decide) (by decide) (by decide)
    rw [hG, hH]
    have hpost' : match ((instOf T w).result u.mem (u.gpr .rsi) (u.gpr .rdx)).1 with
      | some rs => (s'.gpr .rax).setWidth 32 = 1 ∧ Spec.Ecdsa.bytesAt s'.mem (u.gpr .rdi)
          (2 * T.ecdsa.curve.len) = Spec.Ecdsa.encode T.ecdsa.curve rs
      | none => (s'.gpr .rax).setWidth 32 = 0 ∧ Spec.Ecdsa.bytesAt s'.mem (u.gpr .rdi)
          (2 * T.ecdsa.curve.len) = List.replicate (2 * T.ecdsa.curve.len) 0 := hpost
    rw [tresult_eq, e₁, e₂, e₃, hm] at hpost'
    exact hpost'

end

/-! ## Constant time

Two runs (`Two`) whose layouts have the caller's slots (`SE`): `Q`, `n`'s
words and the number of candidates are the same in both, and so is `core`'s
address, which is public (`Lay.fa`). -/

open VG.Proof.MlKem.X86_64 (Keep)

/-- The caller's slots, of a run's layout and memory on entry. -/
abbrev SE (P : RfcHash) (L : Lay P.I.hashLen) (m₀ : Mem) : Prop :=
  SlotsG P L m₀ ∧ slotR P L ∈ L.xr ∧ m₀.readW (L.B + BitVec.ofNat 64 640) 64 = L.fa (cfgOf P).coreN

/-- The caller's slots, and `core`'s address. -/
abbrev GE (P : RfcHash) : Pr P := fun L m₀ t => SE P L m₀ ∧ t.syms (cfgOf P).coreN = L.fa (cfgOf P).coreN

/-- `Φ`, with the caller's slots and `core`'s address. -/
abbrev GP (P : RfcHash) (Φ : Pr P) : Pr P := fun L m₀ t => GE P L m₀ t ∧ Φ L m₀ t

theorem GE.syms {L : Lay P.I.hashLen} {m₀ : Mem} {t u : State} (h : GE P L m₀ t) (hs : u.syms = t.syms) :
    GE P L m₀ u :=
  ⟨h.1, by rw [hs]; exact h.2⟩

theorem two_wpG {c : Prog isa} {Φ Ψ : Pr P} (hct : RelCT isa (Two P (GP P Φ)) c fun _ _ => True)
    (hw : ∀ (L : Lay P.I.hashLen) g m₀ (t : State), L.Ok → CoreOk P L → SE P L m₀ → Ctx L g m₀ t →
      t.syms (cfgOf P).coreN = L.fa (cfgOf P).coreN → Φ L m₀ t → WP isa c t fun t' => Ctx L g m₀ t' ∧ Ψ L m₀ t') :
    RelCT isa (Two P (GP P Φ)) c (Two P (GP P Ψ)) :=
  two_wp hct fun L g m₀ t hL hk hc ⟨⟨he, hsy⟩, hφ⟩ => WP.mono_syms (hw L g m₀ t hL hk he hc hsy hφ)
    fun _ ⟨hc', hψ⟩ sy => ⟨hc', ⟨he, by rw [sy]; exact hsy⟩, hψ⟩

/-- A piece, with the caller's slots and `core`'s address kept. -/
theorem Piece.liftG {Φ Ψ : Pr P} {c : Prog isa} (h : Piece P Φ c Ψ) : Piece P (GP P Φ) c (GP P Ψ) :=
  Piece.of (h.rel fun _ _ _ hp => hp.2) fun L g m₀ t hL hk hc ⟨he, hφ⟩ =>
    WP.mono_syms (h.wp L g m₀ t hL hk hc hφ) fun _ ⟨c', ψ⟩ sy => ⟨c', he.syms sy, ψ⟩

theorem r11_gp {Φ : Pr P} (h : R11 Φ) : R11 (GP P Φ) :=
  fun L m₀ t u ⟨he, hφ⟩ hr hm hs => ⟨he.syms hs, h L m₀ t u hφ hr hm hs⟩

/-- `Ctx`, kept by code that writes only the registers `R7`, and memory only in `ws`. -/
theorem Ctx.keepR7 {dn : Nat} {L : Lay dn} {g : Reg → BitVec 64} {m₀ : Mem} (hL : L.Ok) {t u : State}
    (hc : Ctx L g m₀ t) (k : Keep R7 t u) {ws : List Region} (hf : Frame ws t.mem u.mem) (hs : ∀ r ∈ ws, Safe L r)
    (hsy : u.syms = t.syms) : Ctx L g m₀ u :=
  hc.keep hL k.2.1 k.2.2 (k.gpr (by decide)) (fun r hr _ => k.gpr fun h => by
    simp only [R7, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd hr (by decide)) hf hs hsy

/-- After `redInit`: the first loop's registers. -/
abbrev RI1 (P : RfcHash) : Pr P := fun L _ u => u.gpr .rcx = BitVec.ofNat 64 (wG P) ∧
  u.gpr .rsi = L.B + BitVec.ofNat 64 (336 + P.Q) ∧ u.gpr .r8 = BitVec.ofNat 64 0 ∧ u.gpr .r10 = bmask false

/-- After the first loop: the count, and a borrow. -/
abbrev RI2 (P : RfcHash) : Pr P := fun _ _ u => u.gpr .rcx = BitVec.ofNat 64 (wG P) ∧ ∃ c, u.gpr .r10 = bmask c

/-- After `selInit`: the second loop's registers. -/
abbrev RI3 (P : RfcHash) : Pr P := fun L _ u => u.gpr .rcx = BitVec.ofNat 64 (wG P) ∧
  u.gpr .rdi = L.B + BitVec.ofNat 64 (hB + P.Q - 8) ∧ u.gpr .r8 = BitVec.ofNat 64 0 ∧ ∃ c, u.gpr .r10 = bmask c

theorem redInit_taint : TaintOk [.rsp] Shared.redInit := ⟨_, by taint_decide⟩
theorem selInit_taint : TaintOk [.rsp] Shared.selInit := ⟨_, by taint_decide⟩
theorem subs_taint :
    ∃ hc, (taint.check (Taint.ofRegs [.rsp, .rcx, .rsi, .r8])
      (Impl.Mgf1.X86_64.byteLoop Shared.subBody (.reg .rcx)) hc).isSome = true := ⟨_, by taint_decide⟩
theorem sels_taint :
    ∃ hc, (taint.check (Taint.ofRegs [.rsp, .rcx, .rdi, .r8])
      (Impl.Mgf1.X86_64.byteLoop Shared.selBody (.reg .rcx)) hc).isSome = true := ⟨_, by taint_decide⟩

/-- `reduceG`'s blocks and loops leak the same in both runs. -/
theorem reduceG_trace (hA : P.R.big = false) {Φ : Pr P} :
    RelCT isa (Two P (GP P Φ)) Shared.reduceG fun _ _ => True := by
  have h4 : 4 ≤ P.w := P.R.n4
  obtain ⟨hQ, h6, -⟩ := P.sizesA hA
  obtain ⟨g3, gw, gq, gq', gm⟩ := wG_facts hA
  unfold Shared.reduceG
  refine (two_wpG (Ψ := RI1 P) (two_blk [.rsp] rspOnly redInit_taint)
    fun L g m₀ t hL _ ⟨hs, hx, _⟩ hc _ _ => WP.mono_syms (VG.Proof.MlKem.X86_64.WP.keep R7 (redInit_ok hA hL hx hs hc) rfl)
      fun u ⟨⟨m, cx, si, r10, r8⟩, k⟩ sy => ⟨hc.keepR7 hL k (ws := []) (by rw [m]; exact Frame.refl _ _)
        (fun r hr => absurd hr (List.not_mem_nil)) sy, cx, si, r8, r10⟩).seq ?_
  refine (two_wpG (Ψ := RI2 P) (two_prog [.rsp, .rcx, .rsi, .r8] (fun _ _ _ _ _ _ _ c₁ c₂ f₁ f₂ r hr => by
      obtain ⟨-, a₁, b₁, d₁, -⟩ := f₁; obtain ⟨-, a₂, b₂, d₂, -⟩ := f₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact rsp_two c₁ c₂
      · exact a₁.trans a₂.symm
      · exact b₁.trans b₂.symm
      · exact d₁.trans d₂.symm) subs_taint)
    fun L g m₀ t hL _ ⟨hs, hx, _⟩ hc _ ⟨cx, si, r8, r10⟩ => by
      have he := L.he
      have hnb := hL.nb
      exact WP.mono_syms
        (subs_okG hL hA hx hs hc (Keep.refl _ _) rfl cx r8 si r10) fun u ⟨ku, _, _, O, _, c, _, h10, _⟩ sy =>
          ⟨hc.keepR7 hL (ku.mono (by decide)) (frame_of_outside O (by omega_arith))
            (fun r hr => by
              simp only [List.mem_singleton] at hr; subst hr; exact safe_low L (by omega_arith)) sy,
            (ku.gpr (by decide)).trans cx, c, h10⟩).seq ?_
  refine (two_wpG (Ψ := RI3 P) (two_blk [.rsp] rspOnly selInit_taint)
    fun L g m₀ t hL _ ⟨hs, hx, _⟩ hc _ ⟨cx, c, h10⟩ => WP.mono_syms
      (selInit_ok hA hL hx hs hc (Keep.refl _ _) (VG.Proof.Mont.Outside.refl _ _ _ _)) fun u ⟨⟨m, di, r8⟩, k⟩ sy =>
        ⟨hc.keepR7 hL (k.mono (by decide)) (ws := []) (by rw [m]; exact Frame.refl _ _)
          (fun r hr => absurd hr (List.not_mem_nil)) sy, (k.gpr (by decide)).trans cx, di, r8, c,
          (k.gpr (by decide)).trans h10⟩).seq ?_
  exact two_prog [.rsp, .rcx, .rdi, .r8] (fun _ _ _ _ _ _ _ c₁ c₂ f₁ f₂ r hr => by
      obtain ⟨-, a₁, b₁, d₁, -⟩ := f₁; obtain ⟨-, a₂, b₂, d₂, -⟩ := f₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact rsp_two c₁ c₂
      · exact a₁.trans a₂.symm
      · exact b₁.trans b₂.symm
      · exact d₁.trans d₂.symm) sels_taint

/-- The four bytes below `X`, zero. -/
abbrev HZ (P : RfcHash) : Pr P := fun L _ u => ∀ k, 340 ≤ k → k < 344 → u.mem (L.B + BitVec.ofNat 64 k) = 0#8

theorem xArgsG_taint : TaintOk [.rsp] Shared.xArgsG := ⟨_, by taint_decide⟩

theorem prepXG_ct (hA : P.R.big = false) :
    RelCT isa (Two P (GP P (Tt P))) Shared.prepXG (Two P (GP P fun L m₀ u => QX P L m₀ u ∧ HZ P L m₀ u)) := by
  refine two_wpG ?_ fun L g m₀ t hL hk ⟨hs, hx, _⟩ hc _ _ =>
    WP.mono (stageXG_ok hA hL hk hx hs hc) fun _ ⟨c, q, z⟩ => ⟨c, q, z⟩
  unfold Shared.prepXG
  exact (two_wpG (Ψ := CpA P (fun L => L.B + BitVec.ofNat 64 (24 + fX + (P.Q - min P.H.D P.Q))) (fun L => L.dg)
      (min P.H.D P.Q)) (two_blk [.rsp] rspOnly xArgsG_taint) fun L g m₀ t hL hk ⟨hs, hx, _⟩ hc _ _ =>
    WP.mono (xArgsG_ok hL hk.tabL hA hx hs hc) fun _ ⟨c, _, _, cx, di, si, r8⟩ => ⟨c, si, di, cx, r8⟩).seq
    (cp_ct fun _ _ _ h => h.2)

theorem reduceG_ct (hA : P.R.big = false) :
    RelCT isa (Two P (GP P fun L m₀ u => QX P L m₀ u ∧ HZ P L m₀ u)) Shared.reduceG (Two P (GP P (QA P))) :=
  two_wpG (reduceG_trace hA) fun _ _ _ _ hL _ ⟨hs, hx, _⟩ hc _ ⟨hq, hz⟩ => stageHG_ok hA hL hx hs hc hq hz


/-! ### `K` and `V` from a message, with `Q` from its slot -/

theorem msgB1_taint (b : Nat) : TaintOk [.rsp, .rdi] [.mov32 .rax (.imm (BitVec.ofNat 32 b)),
    .store8 (at_ .rdi sMsg) .rax, .alu .add .rdi (.imm (BitVec.ofNat 32 (sMsg + 1))), .mov .rcx (.mem qOp),
    .alu32 .xor .r8 (.reg .r8)] :=
  taintOk_erase (is₀ := [.mov32 .rax (.imm (BitVec.ofNat 32 0)), .store8 (at_ .rdi sMsg) .rax,
    .alu .add .rdi (.imm (BitVec.ofNat 32 (sMsg + 1))), .mov .rcx (.mem qOp), .alu32 .xor .r8 (.reg .r8)])
    ⟨_, by taint_decide⟩ rfl

theorem msgB2_taint : TaintOk [.rsp] [.mov .rsi (.reg .rsp), .alu .add .rsi (.imm (BitVec.ofNat 32 fH)),
    .alu .add .rdi (.reg .rcx), .alu32 .xor .r8 (.reg .r8)] := ⟨_, by taint_decide⟩

/-- The message `b ‖ d ‖ h` (`msgG`): its blocks and loops leak the same in both runs. -/
theorem msgG_piece (hA : P.R.big = false) (b : Nat) : Piece P (GP P (PtrsIn P)) (msgG b) (GP P (Tt P)) := by
  have hQ8 : 8 ≤ P.Q := P.R.len_words.1
  obtain ⟨-, -, hQ64⟩ := P.sizesA hA
  unfold msgG
  refine (Piece.blk [.rsp, .rdi]
    (Ψ := GP P (CpA P (fun L => L.scr + BitVec.ofNat 64 3489) (fun L => L.d) P.Q))
    (fun _ _ _ _ _ _ _ c₁ c₂ f₁ f₂ r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact rsp_two c₁ c₂
      · exact f₁.2.1.trans f₂.2.1.symm) (msgB1_taint b)
    fun L g m₀ t hL hk hc ⟨he, hdi, hsi⟩ => WP.mono_syms (msgB1_ok hA hL he.1.2.1 he.1.1 hc hdi hsi b)
      fun _ ⟨c, _, _, si, di, cx, r8⟩ sy => ⟨c, he.syms sy, si, di, cx, r8⟩).seq ?_
  refine (Piece.of (Ψ := GP P fun L _ u => u.gpr .rdi = L.scr + BitVec.ofNat 64 3489 ∧
      u.gpr .rcx = BitVec.ofNat 64 P.Q) (cp_ct fun _ _ _ h => h.2)
    fun L g m₀ t hL hk hc ⟨he, si, di, cx, r8⟩ => by
      have hq : L.q = P.Q := (hok_of hk).1
      exact WP.mono_syms (cpS_ok hL hc (q := L.d) (d := 3489) (n := P.Q) (by omega_arith) (by omega_arith)
        (by omega_arith) cx di si r8
        (fun i hi => hc.inD (o := i) (n := 1) (by omega_arith) (by omega_arith))
        (fun i hi => (hL.dc.sub_left (Offset.sub_base _ (d := i) (n := 1) (k := L.q) (by omega_arith))).sub_right
          (Offset.sub_base _ (by omega_arith)))) fun _ ⟨c, hg, _, _⟩ sy =>
        ⟨c, he.syms sy, (hg _ (by decide) (by decide)).trans di, (hg _ (by decide) (by decide)).trans cx⟩).seq ?_
  refine (Piece.blkS (Ψ := GP P (CpA P (fun L => L.scr + BitVec.ofNat 64 (3489 + P.Q))
      (fun L => L.B + BitVec.ofNat 64 (24 + fH)) P.Q)) msgB2_taint
    fun L g m₀ t hL hk hc ⟨he, di, cx⟩ => WP.mono_syms (msgB2_ok hL hc cx di)
      fun _ ⟨c, _, si, di', cx', r8⟩ sy => ⟨c, he.syms sy, si, di', cx', r8⟩).seq ?_
  exact Piece.of (cp_ct fun _ _ _ h => h.2) fun L g m₀ t hL hk hc ⟨he, si, di, cx, r8⟩ => by
    have he' := L.he
    obtain hfv : fH = 248 := rfl
    exact WP.mono_syms (cpS_ok hL hc (q := L.B + BitVec.ofNat 64 (24 + fH)) (d := 3489 + P.Q) (n := P.Q)
      (by omega_arith) (by omega_arith) (by omega_arith) cx di si r8
      (fun i hi => by
        rw [Offset.add_add]
        exact ⟨L.FR, by rw [hc.rd, hc.wr]; simp, Offset.contains _ (by omega_arith) (by omega_arith)
          (by omega_arith)⟩)
      (fun i hi => by rw [Offset.add_add]; exact hL.stk_scr (by simp only [fH]; omega_arith) (by omega_arith)))
      fun _ ⟨c, _, _, _⟩ sy => ⟨c, he.syms sy, trivial⟩

theorem updMArgsG_taint : TaintOk [.rsp] updMArgsG := ⟨_, by taint_decide⟩

theorem finArgsG_taint : TaintOk [.rsp] finArgsG := ⟨_, by taint_decide⟩

/-- The inner state updated with the message's `1 + 2 Q` bytes. -/
theorem updMG_piece (hA : P.R.big = false) :
    Piece P (GP P (Tt P)) (.seq (.block updMArgsG) (Cfg.tcall 1 (cfgOf P).f.upd)) (GP P (Tt P)) := by
  obtain ⟨-, -, hQ64⟩ := P.sizesA hA
  obtain hlen : 1 + 2 * P.Q ≤ 256 := by omega_arith
  exact (Piece.blkS (Ψ := GP P (UA P (P.H.P.B + P.H.D) (fun L => L.scr + BitVec.ofNat 64 sMsg) (1 + 2 * P.Q)))
    updMArgsG_taint fun L g m₀ t hL hk hc ⟨he, _⟩ =>
      WP.mono_syms (updMArgsG_ok hA hL he.1.2.1 he.1.1 hk.tabL hc) fun _ ⟨c, _, d, s, x, k, r⟩ sy =>
        ⟨c, he.syms sy, d, s, x, k, r⟩).seq
    (tcall_piece (by decide) tfn_upd (r11_gp r11_ua) (upd_piece (fun L _ => .inr ⟨sMsg, rfl,
      by simp only [sMsg]; omega_using [], by simp only [sMsg]; omega_using [hlen]⟩) hlen).liftG)

/-- The MAC of the `D + 1 + 2 Q` bytes, to `K`'s place. -/
theorem finG_piece (hA : P.R.big = false) :
    Piece P (GP P (Tt P)) (.seq (.block finArgsG) (Cfg.tcall 2 (cfgOf P).f.fin)) (GP P (Tt P)) :=
  (Piece.blkS (Ψ := GP P (FA P (P.H.P.B + P.H.D + (1 + 2 * P.Q)) fK)) finArgsG_taint
    fun L g m₀ t hL hk hc ⟨he, _⟩ =>
      WP.mono_syms (finArgsG_ok hA hL he.1.2.1 he.1.1 hk.tabL hc) fun _ ⟨c, _, d, s, x, k, r⟩ sy =>
        ⟨c, he.syms sy, d, s, x, k, r⟩).seq
    (tcall_piece (by decide) tfn_fin (r11_gp r11_fa) (hfin_piece (by simp only [fK]; nums)).liftG)

/-- `K = HMAC_K(V ‖ msg)` (`hmacKG`), with `Q` from its slot. -/
theorem hmacKG_piece (hA : P.R.big = false) (fresh : Bool) :
    Piece P (GP P (Tt P)) ((cfgOf P).hmacKG fresh) (GP P (Tt P)) := by
  unfold Cfg.hmacKG
  cases fresh
  · exact (copyStates_piece false).liftG.seq (updV_piece.liftG.seq ((updMG_piece hA).seq (finG_piece hA)))
  · exact initK_piece.liftG.seq (updV_piece.liftG.seq ((updMG_piece hA).seq (finG_piece hA)))

/-- `K = HMAC_K(V ‖ b ‖ d ‖ h)`, then `V = HMAC_K(V)` (`rekeyFullG`). -/
theorem rekeyFullG_piece (hA : P.R.big = false) (b : Nat) :
    Piece P (GP P (Tt P)) ((cfgOf P).rekeyFullG b) (GP P (Tt P)) := by
  unfold Cfg.rekeyFullG
  exact msgPtrs_piece.liftG.seq ((msgG_piece hA b).seq ((hmacKG_piece hA _).seq hmacVS_piece.liftG))

/-! ### The candidates -/

theorem tStepG_taint : TaintOk [.rsp] tStepG := ⟨_, by taint_decide⟩

/-- The candidate (`candG`): its calls, blocks and loops leak the same in both runs. -/
theorem candG_ct (hA : P.R.big = false) :
    RelCT isa (Two P (GP P fun L _ t => SavedK P L t.mem (kOf P L t.mem))) (cfgOf P).candG fun _ _ => True := by
  unfold Cfg.candG
  exact ((two_wpG (Ψ := CJ P 0) (two_blk [.rsp] rspOnly ⟨_, by taint_decide⟩) fun L g m₀ t hL hk he hc hsy hS =>
    WP.mono (tInit_ci hL hc hS) fun u hI => ⟨hI.ctx, _, _, _, _, hI⟩).seq
    (candLoopA_ct (E := GE P) (fun _ _ _ _ h sy => h.syms sy) tStepG_taint
      fun L m₀ t hL hk he g => tStepG_ok (g := g) hA hL hk.tabL he.1.2.1 he.1.1)).mono (fun _ _ h => h)
    fun _ _ _ => trivial

theorem coreArgsG_taint : TaintOk [.rsp] coreArgsG := ⟨_, by taint_decide⟩

/-- `core`, through its slot: in both runs at `core`'s address, from the same slot. -/
theorem icallG_ct (hA : P.R.big = false) {i : Nat} :
    RelCT isa (Two P (GP P fun L m₀ u => P₁ P L m₀ i u ∧ Args P L u))
      (.icall (.callm (stk (frameBytes + slotCore))) (cfgOf P).coreN (cfgOf P).coreC (.block []))
      fun _ _ => True :=
  RelCT.icalls_of_call (p := ((cfgOf P).coreN, (cfgOf P).coreC)) (ts := [])
    (core_ct.mono (fun _ _ => Two.mono fun _ _ _ h => h.2) fun _ _ h => h)
    fun s₁ s₂ ⟨⟨L, g₁, g₂, m₁, m₂⟩, hL, _, _, c₁, c₂, ⟨⟨⟨_, hx₁, hco₁⟩, sy₁⟩, _⟩, ⟨⟨⟨_, hx₂, hco₂⟩, sy₂⟩, _⟩⟩ =>
    ⟨L.fa (cfgOf P).coreN, (slotCore_load hA hL hx₁ c₁).trans (congrArg some hco₁),
      (slotCore_load hA hL hx₂ c₂).trans (congrArg some hco₂),
      by show List.find? (fun (p : String × Prog isa) => s₁.syms p.1 == _) [((cfgOf P).coreN, (cfgOf P).coreC)] = _
         simp only [List.find?_cons, sy₁, beq_self_eq_true],
      by show List.find? (fun (p : String × Prog isa) => s₂.syms p.1 == _) [((cfgOf P).coreN, (cfgOf P).coreC)] = _
         simp only [List.find?_cons, sy₂, beq_self_eq_true],
      by show [s₁.ea _] = [s₂.ea _]; rw [ea_stk, ea_stk, rsp_two c₁ c₂]⟩

theorem tryOneG_trace (hA : P.R.big = false) {i : Nat} :
    RelCT isa (Two P (GP P fun L m₀ t => LoopInv P L m₀ i t)) (cfgOf P).tryOneG fun _ _ => True := by
  unfold Cfg.tryOneG
  refine (two_wpG (Ψ := fun L m₀ u => P₁ P L m₀ i u)
    ((candG_ct hA).mono (fun _ _ h => Two.mono (fun _ _ _ hi => ⟨hi.1, hi.2.saved⟩) h) fun _ _ h => h)
    fun _ _ _ _ hL hk he hc _ hi => try₁G_ok hA hL hk he.2.1 he.1 hc hi).seq ?_
  refine (two_wpG (Ψ := fun L m₀ u => P₁ P L m₀ i u ∧ Args P L u) (two_blk [.rsp] rspOnly coreArgsG_taint)
    fun _ _ _ _ hL hk _ hc _ hi => by rw [coreArgsG_eq hA]; exact try₂_ok hL hc hi).seq ?_
  refine (two_wpG (Ψ := fun L m₀ u => P₃ P L m₀ i u) (icallG_ct hA)
    fun _ _ _ _ hL hk he hc hsy hi => try₃G_ok hA hL hk he.2.1 he.2.2 hc hsy hi.1 hi.2).seq ?_
  refine (two_wpG (Ψ := fun L m₀ u => Mid P L m₀ i u) (two_blk [.rsp] rspOnly ⟨_, by taint_decide⟩)
    fun _ _ _ _ hL hk _ hc _ hi => try₄_ok hL hk hc hi).seq ?_
  refine VG.RelCT.ite (fun _ _ ⟨_, _, _, hx, _, _, f₁, f₂⟩ => dec_two hx f₁.2 f₂.2) ?_ ?_
  · exact (rekey_piece.ct.seq (two_blk [.rsp] rspOnly ⟨_, by taint_decide⟩)).mono (fun _ _ h => h.1) fun _ _ h => h
  · exact (two_blk [.rsp] rspOnly ⟨_, by taint_decide⟩).mono (fun _ _ h => h.1) fun _ _ h => h

/-- One candidate: both runs end, or both go on. -/
theorem tryOneG_ct (hA : P.R.big = false) {i : Nat} :
    RelCT isa (Two P (GP P fun L m₀ t => LoopInv P L m₀ i t)) (cfgOf P).tryOneG fun s₁ s₂ =>
      isa.eval .ne s₁ = isa.eval .ne s₂ ∧ (isa.eval .ne s₁ = some false → Two P (GP P (Exit P · · i)) s₁ s₂) ∧
        (isa.eval .ne s₁ = some true → Two P (GP P (LoopInv P · · (i + 1))) s₁ s₂) :=
  (two_wpG (Ψ := After P i) (tryOneG_trace hA) fun _ _ _ _ hL hk he hc hsy hi =>
    WP.mono (tryOneG_ok hA hL hk he.2.1 he.1 he.2.2 hc hsy hi) fun _ ⟨c, _, h⟩ => ⟨c, h⟩).mono
    (fun _ _ h => h) fun _ _ h => after_two (E := GE P) h

theorem triesG_ct (hA : P.R.big = false) :
    RelCT isa (Two P (GP P fun L m₀ t => LoopInv P L m₀ 0 t)) (.loop (cfgOf P).tryOneG .ne)
      (Two P (GP P fun L m₀ t => ∃ i, Exit P L m₀ i t)) :=
  (triesA_ct (I := fun i => GP P fun L m₀ t => LoopInv P L m₀ i t) (X := fun i => GP P fun L m₀ t => Exit P L m₀ i t)
    (fun _ => tryOneG_ct hA) fun _ _ _ _ h => h.2.lt).mono (fun _ _ h => h)
    fun _ _ => Two.mono fun _ _ _ ⟨i, he, hx⟩ => ⟨he, i, hx⟩

/-! ### The frame's body -/

theorem initCntS_taint : TaintOk [.rsp] Cfg.initCntS := ⟨_, by taint_decide⟩

theorem bodyG_ct (hA : P.R.big = false) :
    RelCT isa (Two P (GP P (Tt P))) (cfgOf P).bodyG (Two P fun L m₀ t => ∃ i, Exit P L m₀ i t) := by
  rw [Cfg.bodyG]
  refine (prepXG_ct hA).seq ((reduceG_ct hA).seq ?_)
  refine (two_wpG (Ψ := QB P) (two_blk [.rsp] rspOnly ⟨_, by taint_decide⟩)
    fun _ _ _ _ hL _ _ hc _ h => stageB_ok hL hc h).seq ?_
  refine (two_wpG (Ψ := QC P) ((rekeyFullG_piece hA 0).rel fun _ _ _ h => ⟨h.1, trivial⟩)
    fun _ _ _ _ hL hk he hc _ h => stageCG_ok hA hL hk he.2.1 he.1 hc h).seq ?_
  refine (two_wpG (Ψ := QD P) ((rekeyFullG_piece hA 1).rel fun _ _ _ h => ⟨h.1, trivial⟩)
    fun _ _ _ _ hL hk he hc _ h => stageDG_ok hA hL hk he.2.1 he.1 hc h).seq ?_
  refine (two_wpG (Ψ := fun L m₀ t => LoopInv P L m₀ 0 t) (two_blk [.rsp] rspOnly initCntS_taint)
    fun _ _ _ _ hL _ he hc _ h => stageEG_ok hA hL he.2.1 he.1 hc h).seq ?_
  refine (triesG_ct hA).seq ?_
  exact two_wp (two_blk [.rsp] rspOnly ⟨_, by taint_decide⟩) fun _ _ _ _ hL hk hc ⟨_, i, h⟩ =>
    WP.mono (stageG_ok hL hk hc h) fun _ ⟨c, x⟩ => ⟨c, i, x⟩

/-! ### The function -/

theorem layG_fa_core (P : RfcHash) (s : State) : (layG P s).fa (cfgOf P).coreN = s.syms (cfgOf P).coreN :=
  ite_eq_left_of_eq_true _ _ (eq_true
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))))

theorem ge_push {s : State} (hS : SlotPre P s) :
    GE P (layG P s) s.mem (pushed (pushRs 48) (withSlots P s)) :=
  ⟨⟨hS.slots, slotR_layG P s, hS.core.trans (layG_fa_core P s).symm⟩, by
    rw [pushed_withRegions_syms]
    exact (congrFun (pushRegs_syms s (pushRs 48)) (cfgOf P).coreN).trans (layG_fa_core P s).symm⟩

/-- `vg_ecdsa_rfc6979_sign` after its entry, in two runs whose public data
agree, with the caller's slots and `core`'s address (`sign_ct`). -/
theorem signG_ct (hA : P.R.big = false) {ns : List String}
    (hns : ∀ n ∈ [P.H.hmacInitAnyN, P.H.updN, P.H.hmacFinN], n ∈ ns) :
    RelCT isa (fun a b => ∃ s₁ s₂, ((rfcP P ns).pre s₁ ∧ (rfcP P ns).pre s₂ ∧ (rfcP P ns).pub s₁ s₂ ∧
        SlotPre P s₁ ∧ SlotPre P s₂ ∧ s₁.syms (cfgOf P).coreN = s₂.syms (cfgOf P).coreN) ∧
        a = withSlots P s₁ ∧ b = withSlots P s₂)
      (.frame (.push (pushRs 48)) (cfgOf P).bodyG (.pop .rcx (pushRs 48).length)) fun _ _ => True := by
  refine RelCT.frame (R := fun _ _ => True)
    (fun _ _ ⟨_, _, ⟨_, _, ⟨hsp, _⟩, _⟩, ea, eb⟩ => by rw [ea, eb]; exact hsp) ?_
  refine (bodyG_ct hA).mono (fun a b ⟨_, _, ⟨s₁, s₂, ⟨p₁, p₂, ⟨hsp, hdi, hsi, hdx, hcx, h9, hres, hsy, hns'⟩,
    S₁, S₂, hco⟩, ea, eb⟩, ea', eb'⟩ => ?_) fun _ _ _ => trivial
  subst ea eb ea' eb'
  have hsy' : (fun n => if n ∈ P.R.E.combConsts.map Prod.fst then s₁.syms n else 0) =
      fun n => if n ∈ P.R.E.combConsts.map Prod.fst then s₂.syms n else 0 := funext fun n => by
    split
    · next h => obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h; exact hsy c hc
    · rfl
  have hfa : (fun n => if n ∈ [P.H.hmacInitAnyN, P.H.updN, P.H.hmacFinN, (cfgOf P).coreN] then s₁.syms n else 0) =
      fun n => if n ∈ [P.H.hmacInitAnyN, P.H.updN, P.H.hmacFinN, (cfgOf P).coreN] then s₂.syms n else 0 :=
    funext fun n => by
      split
      · next h =>
        have h' : n ∈ [P.H.hmacInitAnyN, P.H.updN, P.H.hmacFinN] ++ [(cfgOf P).coreN] := h
        rcases List.mem_append.mp h' with h | h
        · exact hns' n (hns n h)
        · rw [List.mem_singleton.mp h]; exact hco
      · rfl
  have hl : layG P s₁ = layG P s₂ := by
    unfold layG layOf lay; rw [hsp, hdi, hsi, hdx, hcx, h9, hsy', hfa]
  have hr : (result P.I s₁.mem (s₁.gpr .rsi) (s₁.gpr .rdx)).2 = (result P.I s₂.mem (s₁.gpr .rsi) (s₁.gpr .rdx)).2 := by
    rw [hres, hsi, hdx]
  refine ⟨⟨layG P s₁, s₁.gpr, s₂.gpr, s₁.mem, s₂.mem⟩, layG_ok hA p₁ S₁, coreOk_lay P s₁,
    congrArg (fun x => if x = 0 then P.I.tries - 1 else x - 1) hr,
    push_ctxG p₁, by rw [hl]; exact push_ctxG p₂, ⟨ge_push S₁, trivial⟩, ⟨by rw [hl]; exact ge_push S₂, trivial⟩⟩

section
open VG.Proof.Pbkdf2.Md.X86_64 (MdHash)
open VG.Proof.HmacTable.X86_64 (fnsOf names mem_names)

variable {R : RfcCurve} {T : Spec.Ecdsa.Rfc6979.TableInstance} {vs : List MdHash}

/-- `vg_ecdsa_rfc6979_sign`, in two runs whose public data agree, with the
caller's slots, and `core`'s address the same (`signT_ct`). -/
theorem driverG_ct (hC : CurveT R T) (hA : R.big = false) :
    RelCT isa (fun a b => ∃ s₁ s₂, ((tabK R T vs).pre s₁ ∧ (tabK R T vs).pre s₂ ∧ (tabK R T vs).pub s₁ s₂ ∧
        SlotPreW R T.tries s₁ ∧ SlotPreW R T.tries s₂ ∧ s₁.syms R.coreN = s₂.syms R.coreN) ∧
        a = s₁.withRegions (s₁.rd ++ [slotsAt R s₁]) s₁.wr ∧ b = s₂.withRegions (s₂.rd ++ [slotsAt R s₂]) s₂.wr)
      (cfgT R T.tries vs).driverG fun _ _ => True := by
  rintro _ _ t₁ t₂ a' b' ⟨s₁, s₂, ⟨k₁, k₂, hpub, S₁, S₂, hco⟩, rfl, rfl⟩ e₁ e₂
  obtain ⟨w, hv, hw, p₁, p₂, hpub'⟩ := hpub
  obtain ⟨tr₁, u₁, x₁, f₁⟩ := entry_ok p₁
  obtain ⟨tr₂, u₂, x₂, f₂⟩ := entry_ok p₂
  have htr : tr₁ = tr₂ := (entry_ct _ _ _ _ _ _ ⟨k₁, k₂, w, hv, hw, p₁, p₂, hpub'⟩ x₁ x₂).1
  rw [cfgT_eq hC vs hw, driverG_eq] at e₁ e₂
  cases e₁ with
  | seq a₁ b₁ =>
  cases e₂ with
  | seq a₂ b₂ =>
  obtain ⟨rfl, rfl⟩ := Exec.det a₁ (entry_widen (vs := vs) hC hw x₁ f₁)
  obtain ⟨rfl, rfl⟩ := Exec.det a₂ (entry_widen (vs := vs) hC hw x₂ f₂)
  have hns : ∀ n ∈ [(hashOf hC vs w hw).H.hmacInitAnyN, (hashOf hC vs w hw).H.updN,
      (hashOf hC vs w hw).H.hmacFinN], n ∈ names vs := by
    have := mem_names hv
    intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl
    · exact this.1
    · exact this.2.1
    · exact this.2.2
  have reg : ∀ {σ u : State}, EntryF σ u → ∀ r ∈ [Reg.rdi, .rsi, .rdx, .rcx, .r9, .rsp],
      u.gpr r = (entryOf w σ).gpr r := fun {σ u} f r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact f.1 _ (by decide) (by decide) (by decide)
    · exact f.1 _ (by decide) (by decide) (by decide)
    · exact f.1 _ (by decide) (by decide) (by decide)
    · exact f.2.1
    · exact f.1 _ (by decide) (by decide) (by decide)
    · exact f.1 _ (by decide) (by decide) (by decide)
  have pu : (rfcP (hashOf hC vs w hw) (names vs)).pub u₁ u₂ :=
    pub_trans (a := entryOf w s₁) (S := stackT R.xs) (F := tabFacts w.H (fnsOf vs))
      (pub_congr (pub_refl (S := stackT R.xs) (F := tabFacts w.H (fnsOf vs)) _) (reg f₁) f₁.2.2.2.2.1
        f₁.2.2.2.2.2.2.2)
      (pub_congr hpub' (reg f₂) f₂.2.2.2.2.1 f₂.2.2.2.2.2.2.2)
  have q₁ := pre_at hC hw p₁ f₁
  have q₂ := pre_at hC hw p₂ f₂
  obtain ⟨hb, -⟩ := signG_ct hA hns _ _ _ _ _ _ ⟨u₁, u₂, ⟨q₁, q₂, pu, slotPre_of hC hw q₁ S₁ f₁,
    slotPre_of hC hw q₂ S₂ f₂, by rw [f₁.2.2.2.2.2.2.2, f₂.2.2.2.2.2.2.2]; exact hco⟩, rfl, rfl⟩ b₁ b₂
  exact ⟨by rw [htr, hb], trivial⟩

end

/-! ## No instruction loads MXCSR, or writes `rsp` but the frame's -/

section
open VG.Proof.Pbkdf2.Md.X86_64 (MdHash)
open VG.Proof.RsaOaep.X86_64 (okI)

theorem okP_icall {i : Instr} {n : String} {b k : Prog isa} (hi : okI i = true) (hb : OkP b) (hk : OkP k) :
    OkP (.icall i n b k) := by
  show (okI i && b.allInstrs okI && k.allInstrs okI) = true; rw [hi, hb, hk]; rfl

variable {c : Cfg} (hT : RfcT (strip c)) (hf : FnsOk c.f.init ∧ FnsOk c.f.upd ∧ FnsOk c.f.fin)

include hf in
theorem hmacKG_okP (fresh : Bool) : OkP (c.hmacKG fresh) := by
  unfold Cfg.hmacKG
  refine okP_seq ?_ (okP_seq (updV_okP hf) (okP_seq (okP_seq rfl (tcall_okP hf.2.1)) (okP_seq rfl (tcall_okP hf.2.2))))
  cases fresh
  · exact by rfl
  · exact initK_okP hf

include hf in
theorem rekeyFullG_okP (b : Nat) (hb : b < 2) : OkP (c.rekeyFullG b) := by
  unfold Cfg.rekeyFullG
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega_using [hb]
  · exact okP_seq rfl (okP_seq rfl (okP_seq (hmacKG_okP hf _) (hmacVS_okP hf)))
  · exact okP_seq rfl (okP_seq rfl (okP_seq (hmacKG_okP hf _) (hmacVS_okP hf)))

include hT hf in
/-- `bodyG`: no instruction writes `rsp` or loads MXCSR. -/
theorem bodyG_okP (hcore : OkP c.coreC) : OkP c.bodyG :=
  okP_seq (okP_seq rfl cpLoop_okP) (okP_seq rfl (okP_seq rfl
    (okP_seq (rekeyFullG_okP hf 0 (by decide)) (okP_seq (rekeyFullG_okP hf 1 (by decide)) (okP_seq rfl
      (okP_seq (okP_loop (okP_seq (okP_seq rfl (okP_loop (okP_seq (hmacVR_okP hf) (okP_seq rfl
        (okP_seq cpLoop_okP rfl))))) (okP_seq rfl (okP_seq (okP_icall rfl hcore rfl) (okP_seq rfl
          (okP_ite (okP_seq (rekey_okP hT hf) rfl) rfl)))))) rfl))))))

/-- No instruction of `vg_ecdsa_rfc6979_sign`, or of the functions it calls, loads MXCSR. -/
theorem driverG_mx (R : RfcCurve) (tries : Nat) (vs : List MdHash) :
    (cfgT R tries vs).driverG.allInstrs (fun i => !loadsMxcsr i) = true := by
  have hb := okP_all (bodyG_okP (c := cfgT R tries vs) R.blk (fnsOk_of vs) (core_okP R))
    (p := fun x => !loadsMxcsr x) fun x h => by
    simp only [VG.Proof.RsaOaep.X86_64.okI, Bool.and_eq_true] at h; exact h.2
  show (_ && (_ && _ && _)) = true
  rw [hb]; rfl

/-- `rsp` is written only by the frame's push and pop. -/
theorem driverG_sp (R : RfcCurve) (tries : Nat) (vs : List MdHash) :
    (cfgT R tries vs).driverG.all (fun i => !isa.writesSp i) = true := by
  have hb : (cfgT R tries vs).bodyG.all (fun i => !isa.writesSp i) = true :=
    Code.all_of_allInstrs (by
      rw [Code.allInstrs_eq]
      have hn : NoSp (cfgT R tries vs).bodyG := fun x hx => by
        have := List.all_eq_true.mp ((Code.allInstrs_eq _ _).symm.trans
          (bodyG_okP (c := cfgT R tries vs) R.blk (fnsOk_of vs) (core_okP R))) x hx
        simp only [VG.Proof.RsaOaep.X86_64.okI, Bool.and_eq_true, Bool.not_eq_true'] at this
        exact this.1
      exact List.all_eq_true.mpr fun x hx => by rw [VG.Proof.RsaOaep.X86_64.SpSafe.of_noSp hn x hx]; rfl)
  show (_ && (_ && _ && _)) = true
  rw [hb]; rfl

end

end VG.Proof.Ecdsa.Rfc6979.X86_64
