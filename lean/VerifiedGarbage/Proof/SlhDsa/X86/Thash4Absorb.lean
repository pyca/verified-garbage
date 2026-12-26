module

public import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Lane
public import VerifiedGarbage.Proof.MlKem.X86.Piece
import VerifiedGarbage.Proof.MlKem.X86.Common
public import VerifiedGarbage.Proof.Framework.X86.Wp
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.NativeTaint
public import VerifiedGarbage.Proof.SlhDsa.X86.PermuteCall
meta import VerifiedGarbage.Proof.SlhDsa.X86.Thash4Lane
meta import VerifiedGarbage.Proof.MlKem.X86.Piece
meta import VerifiedGarbage.Proof.MlKem.X86.Common
meta import VerifiedGarbage.Proof.Framework.X86.Wp
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.NativeTaint

/-!
# SLH-DSA on x86 (32-bit), `thash4`: absorbing a lane's message

A row of the block at `edi` XORed into the state (`row_ok`): its two
doublewords, each loaded from the message and from the state and stored to
the state (`xorWord_at`). The rows of a block (`rows_piece`), each only if
the message has a word for it; and a block (`block_piece`): its rows, and the
permutation if it was complete. After the iterations of the loop, the state
represents the whole message (`AS`).
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86.Thash4

open VG VG.X86 VG.X86.Wp
open VG.Proof.MlKem.X86 (P0 E0 frameR P0_esp P0_wr Piece)
open VG.Spec.Sha3 (bytesAt stateAt shake256)
open VG.Proof.Sha3 (byteOf Rep xorAt)
open VG.Proof.Sha3.X86 (reg32)
open VG.Impl.SlhDsa.X86.Thash4 (xorRow absorbRow absorbRows)

/-- A doubleword XORed into memory at `W + o` from `P`, byte by byte. -/
theorem xorWord_at (m : Mem) (W P : Addr) {o j : Nat} (ho : o < 2 ^ 32) (hj : j < 2 ^ 32) :
    m.writeW (W + BitVec.ofNat 64 o) (m.readW P 32 ^^^ m.readW (W + BitVec.ofNat 64 o) 32) (W + BitVec.ofNat 64 j) =
      if o ≤ j ∧ j < o + 4 then m (P + BitVec.ofNat 64 (j - o)) ^^^ m (W + BitVec.ofNat 64 j)
      else m (W + BitVec.ofNat 64 j) := by
  rw [xorWord_byte, Offset.sub_toNat' W (by omega_using [ho]) (by omega_using [hj])]
  by_cases h : o ≤ j
  · rw [ite_eq_left h]
    by_cases h' : j < o + 4
    · rw [ite_eq_left (show j - o < 4 by omega_using [h, h']), ite_eq_left ⟨h, h'⟩]
      have e : W + BitVec.ofNat 64 j - (W + BitVec.ofNat 64 o) = BitVec.ofNat 64 (j - o) :=
        BitVec.eq_of_toNat_eq (by
          rw [Offset.sub_toNat W h (by omega_using [hj]), BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega_using [hj])])
      rw [e]
    · rw [ite_eq_right (show ¬ j - o < 4 by omega_using [h']), ite_eq_right (fun e => h' e.2)]
  · rw [ite_eq_right h, ite_eq_right (show ¬ 2 ^ 64 + j - o < 4 by omega_using [ho, hj]),
      ite_eq_right (fun e => h e.1)]

/-! ## The state of the loop -/

/-- The number of iterations of the absorbing loop, and the position of the
block of iteration `i` in the message. -/
abbrev nIt (s₀ : State) : Nat := msgLen s₀ / 136 + 1
abbrev off (s₀ : State) (i : Nat) : Nat := 136 * min i (msgLen s₀ / 136)

/-- After `i` iterations of the loop of lane `k`: the state represents the
first `136 i` bytes of the message. -/
structure AS (n : Nat) (s₀ : State) (k i : Nat) (s : State) : Prop where
  lc : LC n s₀ k s
  edi : s.gpr .edi = L32 s₀ k + BitVec.ofNat 32 (off s₀ i)
  edx : s.gpr .edx = BitVec.ofNat 32 (msgLen s₀ - off s₀ i)
  st : SB s.mem (WA s₀) (Rep 136 ((msg s₀ k).take (136 * i)))

/-- The bytes of the message from block `i`, and the state before it. -/
abbrev rest (s₀ : State) (k i : Nat) : List Byte := (msg s₀ k).drop (136 * i)
abbrev st0 (s₀ : State) (k i : Nat) : Spec.Sha3.State := Rep 136 ((msg s₀ k).take (136 * i))

/-- In iteration `i < nIt` of lane `k`, after the guarded rows before `r`. -/
structure RS (n : Nat) (s₀ : State) (k i r : Nat) (s : State) : Prop where
  lc : LC n s₀ k s
  edi : s.gpr .edi = L32 s₀ k + BitVec.ofNat 32 (136 * i)
  edx : s.gpr .edx = BitVec.ofNat 32 (msgLen s₀ - 136 * i)
  st : SB s.mem (WA s₀) (xorAt (st0 s₀ k i) 0 ((rest s₀ k i).take (8 * min r ((msgLen s₀ - 136 * i) / 8))))

namespace Pre

variable {s₀ : State}

theorem msg_length (k : Nat) : (msg s₀ k).length = msgLen s₀ := Proof.MlKem.bytesAt_length _ _ _

/-- Byte `j` of the rest of the message from block `i`, in lane `k`. -/
theorem rest_getD {k i j : Nat} (_h : 136 * i + j < msgLen s₀) :
    (rest s₀ k i).getD j 0 = (msg s₀ k).getD (136 * i + j) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

end Pre

/-! ## A row -/

/-- A byte apart from the state is not changed by a doubleword XORed into it. -/
theorem xorWord_apart (m : Mem) (W P x : Addr) {o : Nat} (ho : o + 4 ≤ 200)
    (hx : ¬ (⟨W, 200⟩ : Region).Contains x 1) :
    m.writeW (W + BitVec.ofNat 64 o) (m.readW P 32 ^^^ m.readW (W + BitVec.ofNat 64 o) 32) x = m x := by
  rw [xorWord_byte, ite_eq_right fun h => hx ((Offset.contains_base W (d := o) (n := 4) (k := 200) ho
    (by omega_using [ho])).byte h)]

/-- The bytes of the state after a row's two doublewords, from those before:
`m (Q + j)` XORed into byte `j ∈ [8r, 8r + 8)`. -/
theorem row_bytes (m : Mem) (W Q : Addr) {r : Nat} (hr : r < 25)
    (hd : ∀ t < 8, ¬ (⟨W, 200⟩ : Region).Contains (Q + BitVec.ofNat 64 (8 * r + t)) 1) {j : Nat} (hj : j < 200) :
    let m₁ := m.writeW (W + BitVec.ofNat 64 (8 * r))
      (m.readW (Q + BitVec.ofNat 64 (8 * r)) 32 ^^^ m.readW (W + BitVec.ofNat 64 (8 * r)) 32)
    m₁.writeW (W + BitVec.ofNat 64 (8 * r + 4))
      (m₁.readW (Q + BitVec.ofNat 64 (8 * r + 4)) 32 ^^^ m₁.readW (W + BitVec.ofNat 64 (8 * r + 4)) 32)
      (W + BitVec.ofNat 64 j) =
    if 8 * r ≤ j ∧ j < 8 * r + 8 then m (Q + BitVec.ofNat 64 j) ^^^ m (W + BitVec.ofNat 64 j)
    else m (W + BitVec.ofNat 64 j) := by
  intro m₁
  have e₂ := xorWord_at m₁ W (Q + BitVec.ofNat 64 (8 * r + 4)) (o := 8 * r + 4) (j := j) (by omega_using [hr])
    (by omega_using [hj])
  rw [show (m₁.writeW (W + BitVec.ofNat 64 (8 * r + 4))
      (m₁.readW (Q + BitVec.ofNat 64 (8 * r + 4)) 32 ^^^ m₁.readW (W + BitVec.ofNat 64 (8 * r + 4)) 32)
      (W + BitVec.ofNat 64 j)) = _ from e₂]
  have b₁ : m₁ (W + BitVec.ofNat 64 j) = if 8 * r ≤ j ∧ j < 8 * r + 4 then
      m (Q + BitVec.ofNat 64 (8 * r) + BitVec.ofNat 64 (j - 8 * r)) ^^^ m (W + BitVec.ofNat 64 j)
      else m (W + BitVec.ofNat 64 j) :=
    xorWord_at m W (Q + BitVec.ofNat 64 (8 * r)) (o := 8 * r) (j := j) (by omega_using [hr]) (by omega_using [hj])
  rw [b₁]
  by_cases h₁ : 8 * r ≤ j ∧ j < 8 * r + 4
  · rw [ite_eq_right (show ¬ (8 * r + 4 ≤ j ∧ j < 8 * r + 4 + 4) by omega_using [h₁]), ite_eq_left h₁,
      ite_eq_left (show 8 * r ≤ j ∧ j < 8 * r + 8 by omega_using [h₁]), BitVec.add_assoc, ← BitVec.ofNat_add,
      show 8 * r + (j - 8 * r) = j by omega_using [h₁]]
  · rw [ite_eq_right h₁]
    by_cases h₂ : 8 * r + 4 ≤ j ∧ j < 8 * r + 4 + 4
    · rw [ite_eq_left h₂, ite_eq_left (show 8 * r ≤ j ∧ j < 8 * r + 8 by omega_using [h₂]), BitVec.add_assoc,
        ← BitVec.ofNat_add, show 8 * r + 4 + (j - (8 * r + 4)) = j by omega_using [h₂]]
      congr 1
      have := hd (j - 8 * r) (by omega_using [h₂])
      rw [show 8 * r + (j - 8 * r) = j by omega_using [h₂]] at this
      exact xorWord_apart m W (Q + BitVec.ofNat 64 (8 * r)) (Q + BitVec.ofNat 64 j) (o := 8 * r)
        (by omega_using [hr]) this
    · rw [ite_eq_right h₂, ite_eq_right (show ¬ (8 * r ≤ j ∧ j < 8 * r + 8) by omega_using [h₁, h₂])]

/-- `[x + a + b + c]` of a 32-bit pointer `x`, where nothing wraps around. -/
theorem addr3 (x : BitVec 32) {a b c : Nat} (h : x.toNat + a + b + c < 2 ^ 32) :
    addr (x + BitVec.ofNat 32 a + BitVec.ofNat 32 b) c = x.setWidth 64 + BitVec.ofNat 64 (a + b + c) := by
  rw [addr, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc]
  exact Proof.MlKem.X86.ea_off (by omega_using [h])

theorem getD_take (l : List Byte) {n j : Nat} : (l.take n).getD j 0 = if j < n then l.getD j 0 else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
  split <;> rfl

theorem length_take_rest {s₀ : State} {k i c : Nat} (h : c ≤ msgLen s₀ - 136 * i) :
    ((rest s₀ k i).take c).length = c := by
  rw [List.length_take, List.length_drop, Pre.msg_length]; omega_using [h]

namespace Pre

variable {n : Nat} {s₀ : State} (hp : Pre n s₀)
include hp

/-- `[edi + o]` in iteration `i` of lane `k`. -/
theorem edi_addr {k i o : Nat} (hk : k < 4) (h : 136 * i + o < stride s₀) :
    addr (L32 s₀ k + BitVec.ofNat 32 (136 * i)) o = LA s₀ k + BitVec.ofNat 64 (136 * i + o) := by
  have h₁ := hp.lanes_fit
  have h₂ := k_stride s₀ hk
  rw [L32, addr3 _ (by omega_using [h₁, h₂, h]), LA, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

/-- The lanes are readable, and `work` writable. -/
theorem lanes_in {s : State} (hc : Ctx s₀ s) {k o m : Nat} (hk : k < 4) (h : o + m ≤ stride s₀) :
    InRegions (s.rd ++ s.wr) (LA s₀ k + BitVec.ofNat 64 o) m := by
  rw [hc.rd, hc.wr, P0_wr, hp.wr]
  exact ⟨lanesR s₀, by simp, hp.lane_contains hk h⟩

theorem work_in {s : State} (hc : Ctx s₀ s) {o m : Nat} (h : o + m ≤ workLen) :
    InRegions s.wr (WA s₀ + BitVec.ofNat 64 o) m := by
  rw [hc.wr, P0_wr, hp.wr]
  exact ⟨workR s₀, by simp, hp.work_contains h⟩

theorem work_inRW {s : State} (hc : Ctx s₀ s) {o m : Nat} (h : o + m ≤ workLen) :
    InRegions (s.rd ++ s.wr) (WA s₀ + BitVec.ofNat 64 o) m := by
  obtain ⟨R, hR, c⟩ := hp.work_in hc h
  exact ⟨R, List.mem_append_right _ hR, c⟩

end Pre

/-- Row `r` of iteration `i`, if the message has a word for it. -/
theorem row_ok {n : Nat} {s₀ : State} (hp : Pre n s₀) {k i r : Nat} (hk : k < 4) (hr : r < 17)
    (hq : 8 * (r + 1) ≤ msgLen s₀ - 136 * i) {s : State} (h : RS n s₀ k i r s) :
    WP isa (.block (xorRow r)) s (RS n s₀ k i (r + 1)) := by
  have hl := hp.len_le
  have hw : ∀ o, o < 200 → addr (work s₀) o = WA s₀ + BitVec.ofNat 64 o :=
    fun o ho => hp.work_addr (by simp [workLen]; omega_using [ho])
  rw [show xorRow r = [.mov .eax (.mem (Impl.SlhDsa.X86.at_ .edi (8 * r + 4 * 0))),
      .alu .xor .eax (.mem (Impl.SlhDsa.X86.at_ .ebx (8 * r + 4 * 0))),
      .store (Impl.SlhDsa.X86.at_ .ebx (8 * r + 4 * 0)) .eax,
      .mov .eax (.mem (Impl.SlhDsa.X86.at_ .edi (8 * r + 4 * 1))),
      .alu .xor .eax (.mem (Impl.SlhDsa.X86.at_ .ebx (8 * r + 4 * 1))),
      .store (Impl.SlhDsa.X86.at_ .ebx (8 * r + 4 * 1)) .eax] from rfl]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one]
  have ed₀ := hp.edi_addr (i := i) (o := 8 * r) hk (by omega_using [hq, hl])
  have ed₁ := hp.edi_addr (i := i) (o := 8 * r + 4) hk (by omega_using [hq, hl])
  refine wp_ldm h.edi (by rw [ed₀]; exact hp.lanes_in h.lc.ctx hk (by omega_using [hq, hl])) fun s₁ u₁ => ?_
  refine wp_xorm (h.lc.ctx.ebx ▸ u₁.other _ (by decide))
    (by rw [hw _ (by omega_using [hr]), u₁.rd, u₁.wr]; exact hp.work_inRW h.lc.ctx (by simp [workLen]; omega_using [hr]))
    fun s₂ u₂ => ?_
  refine wp_stm (h.lc.ctx.ebx ▸ (u₂.other _ (by decide)).trans (u₁.other _ (by decide)))
    (by rw [hw _ (by omega_using [hr]), u₂.wr, u₁.wr]; exact hp.work_in h.lc.ctx (by simp [workLen]; omega_using [hr]))
    fun s₃ u₃ => ?_
  have bx₃ : s₃.gpr .ebx = work s₀ := by
    rw [congrFun u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide)]; exact h.lc.ctx.ebx
  have di₃ : s₃.gpr .edi = L32 s₀ k + BitVec.ofNat 32 (136 * i) := by
    rw [congrFun u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide)]; exact h.edi
  have m₃ : s₃.mem = s.mem.writeW (WA s₀ + BitVec.ofNat 64 (8 * r))
      (s.mem.readW (LA s₀ k + BitVec.ofNat 64 (136 * i + 8 * r)) 32 ^^^ s.mem.readW (WA s₀ + BitVec.ofNat 64 (8 * r)) 32) := by
    rw [u₃.mem, u₂.gpr, u₁.gpr, u₂.mem, u₁.mem, ed₀, hw _ (by omega_using [hr])]
  have lc₃ : LC n s₀ k s₃ := h.lc.store hp hk (o := 8 * r) (by omega_using [hr])
    (u₃.rd.trans (u₂.rd.trans u₁.rd)) (u₃.wr.trans (u₂.wr.trans u₁.wr))
    (by rw [congrFun u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide)])
    (by rw [congrFun u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide)])
    (by rw [congrFun u₃.gpr, u₂.other _ (by decide), u₁.other _ (by decide)]) m₃
  have c₃ : Ctx s₀ s₃ := lc₃.ctx
  refine wp_ldm di₃ (by rw [ed₁]; exact hp.lanes_in c₃ hk (by omega_using [hq, hl])) fun s₄ u₄ => ?_
  refine wp_xorm (bx₃ ▸ u₄.other _ (by decide))
    (by rw [hw _ (by omega_using [hr]), u₄.rd, u₄.wr]; exact hp.work_inRW c₃ (by simp [workLen]; omega_using [hr]))
    fun s₅ u₅ => ?_
  refine wp_stm (bx₃ ▸ (u₅.other _ (by decide)).trans (u₄.other _ (by decide)))
    (by rw [hw _ (by omega_using [hr]), u₅.wr, u₄.wr]; exact hp.work_in c₃ (by simp [workLen]; omega_using [hr]))
    fun s₆ u₆ => WP.block_nil ?_
  have m₆ : s₆.mem = s₃.mem.writeW (WA s₀ + BitVec.ofNat 64 (8 * r + 4))
      (s₃.mem.readW (LA s₀ k + BitVec.ofNat 64 (136 * i + (8 * r + 4))) 32 ^^^
        s₃.mem.readW (WA s₀ + BitVec.ofNat 64 (8 * r + 4)) 32) := by
    rw [u₆.mem, u₅.gpr, u₄.gpr, u₅.mem, u₄.mem, ed₁, hw _ (by omega_using [hr])]
  have rg : ∀ g, g ≠ .eax → s₆.gpr g = s.gpr g := fun g hg => by
    rw [congrFun u₆.gpr, u₅.other _ hg, u₄.other _ hg, congrFun u₃.gpr, u₂.other _ hg, u₁.other _ hg]
  refine ⟨lc₃.store hp hk (o := 8 * r + 4) (by omega_using [hr]) (u₆.rd.trans (u₅.rd.trans u₄.rd))
      (u₆.wr.trans (u₅.wr.trans u₄.wr))
      (by rw [congrFun u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide)])
      (by rw [congrFun u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide)])
      (by rw [congrFun u₆.gpr, u₅.other _ (by decide), u₄.other _ (by decide)]) m₆,
    by rw [rg _ (by decide)]; exact h.edi, by rw [rg _ (by decide)]; exact h.edx, fun j hj => ?_⟩
  -- the bytes
  have eQ : ∀ o, LA s₀ k + BitVec.ofNat 64 (136 * i + o) = (LA s₀ k + BitVec.ofNat 64 (136 * i)) + BitVec.ofNat 64 o :=
    fun o => by simp only [LA, BitVec.ofNat_add, BitVec.add_assoc]
  rw [m₆, m₃, eQ, eQ]
  have hd : ∀ t < 8, ¬ (⟨WA s₀, 200⟩ : Region).Contains
      ((LA s₀ k + BitVec.ofNat 64 (136 * i)) + BitVec.ofNat 64 (8 * r + t)) 1 := fun t ht hc => by
    have hx := hp.lane_work (o := 136 * i + (8 * r + t)) (m := 1) hk (by omega_using [hq, hl, ht])
    rw [eQ] at hx
    exact hx _ (Region.contains_self _ _) (Proof.MlKem.X86.sub_of_contains
      (hp.work_contains (o := 0) (k := 200) (by simp [workLen])) _ (by simpa using hc))
  rw [row_bytes s.mem (WA s₀) _ (by omega_using [hr]) hd hj, h.st j hj]
  have hq' : (msgLen s₀ - 136 * i) / 8 ≥ r + 1 := by omega_using [hq]
  rw [Nat.min_eq_left (by omega_using [hq'] : r ≤ (msgLen s₀ - 136 * i) / 8),
    Nat.min_eq_left (by omega_using [hq'] : r + 1 ≤ (msgLen s₀ - 136 * i) / 8),
    Proof.Sha3.byteOf_xorAt _ _ _ hj, Proof.Sha3.byteOf_xorAt _ _ _ hj,
    length_take_rest (by omega_using [hq]), length_take_rest (by omega_using [hq]),
    getD_take, getD_take, Nat.sub_zero]
  by_cases hj₁ : 8 * r ≤ j ∧ j < 8 * r + 8
  · rw [ite_eq_left hj₁, ite_eq_right (show ¬ (0 ≤ j ∧ j < 0 + 8 * r) by omega_using [hj₁]),
      ite_eq_left (show 0 ≤ j ∧ j < 0 + 8 * (r + 1) by omega_using [hj₁]),
      ite_eq_left (show j < 8 * (r + 1) by omega_using [hj₁]), ← eQ,
      h.lc.msgOk _ (by omega_using [hq, hj₁]), Pre.rest_getD (by omega_using [hq, hj₁]), BitVec.xor_comm]
  · rw [ite_eq_right hj₁]
    by_cases hj₂ : j < 8 * r
    · rw [ite_eq_left (show 0 ≤ j ∧ j < 0 + 8 * r by omega_using [hj₂]),
        ite_eq_left (show 0 ≤ j ∧ j < 0 + 8 * (r + 1) by omega_using [hj₂]),
        ite_eq_left hj₂, ite_eq_left (show j < 8 * (r + 1) by omega_using [hj₂])]
    · rw [ite_eq_right (show ¬ (0 ≤ j ∧ j < 0 + 8 * r) by omega_using [hj₂]),
        ite_eq_right (show ¬ (0 ≤ j ∧ j < 0 + 8 * (r + 1)) by omega_using [hj₁, hj₂])]

/-- Row `r` skipped: the message has no word for it, and nothing changes. -/
theorem RS.skip {n : Nat} {s₀ : State} {k i r : Nat} (hq : ¬ 8 * (r + 1) ≤ msgLen s₀ - 136 * i) {s : State}
    (h : RS n s₀ k i r s) : RS n s₀ k i (r + 1) s := by
  refine ⟨h.lc, h.edi, h.edx, ?_⟩
  have e : min (r + 1) ((msgLen s₀ - 136 * i) / 8) = min r ((msgLen s₀ - 136 * i) / 8) := by omega_using [hq]
  rw [e]; exact h.st

/-- A comparison keeps the rows' state. -/
theorem RS.flags {n : Nat} {s₀ : State} {k i r : Nat} {s s' : State} (h : RS n s₀ k i r s) (u : Fupd s s') :
    RS n s₀ k i r s' :=
  ⟨⟨h.lc.ctx.regs u.rd u.wr u.mem (by rw [u.gpr]) (by rw [u.gpr]), by rw [u.gpr]; exact h.lc.esi,
    by rw [u.mem]; exact h.lc.frame, fun j hj => by rw [u.mem]; exact h.lc.done j hj,
    fun x hx => by rw [u.mem]; exact h.lc.msgOk x hx⟩,
    by rw [u.gpr]; exact h.edi, by rw [u.gpr]; exact h.edx, by rw [u.mem]; exact h.st⟩

/-- The guarded rows before `r ≤ 17`. -/
theorem rows_wp {n : Nat} {s₀ : State} (hp : Pre n s₀) {k i : Nat} (hk : k < 4) (hi : 136 * i ≤ msgLen s₀) :
    ∀ r ≤ 17, ∀ s, RS n s₀ k i 0 s → WP isa (absorbRows r) s (RS n s₀ k i r)
  | 0, _, s, h => WP.block_nil h
  | r + 1, hr, s, h => by
    refine WP.seq (WP.mono (rows_wp hp hk hi r (by omega_using [hr]) s h) fun s₁ h₁ => ?_)
    refine WP.seq (wp_cmpi fun s₂ u₂ c₂ _ => WP.block_nil ?_)
    have h₂ := h₁.flags u₂
    have hbp : (s₁.gpr .edx).toNat = msgLen s₀ - 136 * i := by
      rw [h₁.edx, Proof.MlKem.X86.toNat_ofNat32 (by have := hp.len_lt; omega_using [this])]
    rw [hbp, Proof.MlKem.X86.toNat_ofNat32 (by omega_using [hr])] at c₂
    have ev : isa.eval .ae s₂ = some (decide (8 * (r + 1) ≤ msgLen s₀ - 136 * i)) := by
      rw [show isa.eval .ae s₂ = s₂.cf.map (!·) from rfl, c₂, Option.map_some]
      by_cases hq : 8 * (r + 1) ≤ msgLen s₀ - 136 * i
      · rw [decide_eq_false (by omega_using [hq]), decide_eq_true hq]; rfl
      · rw [decide_eq_true (by omega_using [hq]), decide_eq_false hq]; rfl
    refine WP.ite _ ev (fun e => row_ok hp hk (by omega_using [hr]) (of_decide_eq_true e) h₂)
      (fun e => WP.block_nil (RS.skip (of_decide_eq_false e) h₂))

theorem xorAt_nil (A : Spec.Sha3.State) (j : Nat) : xorAt A j [] = A := by simp [xorAt]

/-- From the loop's state to the rows'. -/
theorem AS.rows {n : Nat} {s₀ : State} {k i : Nat} {s : State} (hi : i < nIt s₀) (h : AS n s₀ k i s) :
    RS n s₀ k i 0 s := by
  have e : off s₀ i = 136 * i := by
    simp only [off, nIt] at hi ⊢; rw [Nat.min_eq_left (by omega_using [hi])]
  refine ⟨h.lc, by rw [h.edi, e], by rw [h.edx, e], ?_⟩
  rw [Nat.zero_min, Nat.mul_zero, List.take_zero, xorAt_nil]; exact h.st

/-- The state after the permutation of a block. -/
theorem rep_block {s₀ : State} {k i : Nat} (hq : 136 ≤ msgLen s₀ - 136 * i) :
    Spec.Sha3.keccakF (xorAt (st0 s₀ k i) 0 ((rest s₀ k i).take 136)) =
      Rep 136 ((msg s₀ k).take (136 * (i + 1))) := by
  have hl : ((msg s₀ k).take (136 * i)).length = 136 * i := by
    rw [List.length_take, Pre.msg_length]; omega_using [hq]
  have hb : ((rest s₀ k i).take 136).length = 136 := length_take_rest hq
  rw [show 136 * (i + 1) = 136 * i + 136 by omega_using [], List.take_add,
    Proof.Sha3.rep_append (by decide) (by decide) _ _ (by rw [hb]; decide) (by rw [hl, hb]; omega_using []),
    hl, ite_eq_left (by rw [hb]; omega_using []), show 136 * i % 136 = 0 by omega_using []]

/-- The state after the last block, which is not complete. -/
theorem rep_last {s₀ : State} {k i : Nat} (hq : msgLen s₀ - 136 * i < 136) (hm : msgLen s₀ % 8 = 0)
    (hi : 136 * i ≤ msgLen s₀) :
    xorAt (st0 s₀ k i) 0 ((rest s₀ k i).take (8 * min 17 ((msgLen s₀ - 136 * i) / 8))) =
      Rep 136 ((msg s₀ k).take (136 * (i + 1))) := by
  have hl : ((msg s₀ k).take (136 * i)).length = 136 * i := by
    rw [List.length_take, Pre.msg_length]; omega_using [hi]
  have e₁ : 8 * min 17 ((msgLen s₀ - 136 * i) / 8) = (rest s₀ k i).length := by
    rw [List.length_drop, Pre.msg_length]; omega_using [hq, hm, hi]
  have e₂ : (msg s₀ k).take (136 * (i + 1)) = (msg s₀ k).take (136 * i) ++ rest s₀ k i := by
    rw [List.take_of_length_le (by rw [Pre.msg_length]; omega_using [hq]), List.take_append_drop]
  rw [e₁, List.take_length, e₂]
  by_cases h0 : rest s₀ k i = []
  · rw [h0, xorAt_nil, List.append_nil]
  · rw [Proof.Sha3.rep_append (by decide) (by decide) _ _ (List.length_pos_iff.mpr h0)
      (by rw [hl, List.length_drop, Pre.msg_length]; omega_using [hq]), hl,
      ite_eq_right (by rw [List.length_drop, Pre.msg_length]; omega_using [hq]),
      show 136 * i % 136 = 0 by omega_using []]

namespace Pre

variable {n : Nat} {s₀ : State} (hp : Pre n s₀)
include hp

theorem e1_12 : 12 ≤ (E1 s₀).toNat := by
  rw [hp.e1_toNat]; have := hp.sp; simp only [E0] at this ⊢; omega_using [this]

theorem work_fit' : (work s₀).toNat + 200 ≤ 2 ^ 32 := by have := hp.work_fit; simp only [workLen] at this; omega_using [this]

/-- The call of the permutation on the state, from a state of lane `k`'s context. -/
theorem permute_wp {k : Nat} (hk : k < 4) {s : State} (hc : LC n s₀ k s) {Q : State → Prop}
    (hQ : ∀ s', LC n s₀ k s' → (∀ r ∈ calleeSaved, s'.gpr r = s.gpr r) →
      stateAt s'.mem (WA s₀) = Spec.Sha3.keccakF (stateAt s.mem (WA s₀)) → Q s') :
    WP isa Impl.SlhDsa.X86.Thash4.permuteCall s Q := by
  have fw := hp.work_fit'
  refine WP.seq (wp_mov fun s₁ u₁ => ?_)
  have c₁ : Ctx s₀ s₁ := hc.ctx.regs u₁.rd u₁.wr u₁.mem (u₁.other _ (by decide)) (u₁.other _ (by decide))
  refine wp_ldm (b := .esp) rfl (c₁.argIn hp (i := 3) (by decide)) fun s₂ u₂ => WP.block_nil ?_
  have eax₂ : s₂.gpr .eax = work s₀ := by
    rw [u₂.other _ (by decide), u₁.gpr, hc.ctx.ebx]
  have ecx₂ : s₂.gpr .ecx = ks s₀ := by
    rw [u₂.gpr]; exact c₁.argV 3 (by decide)
  have g₂ : ∀ r, r ≠ .eax → r ≠ .ecx → s₂.gpr r = s.gpr r := fun r h₁ h₂ => by
    rw [u₂.other _ h₂, u₁.other _ h₁]
  have m₂ : s₂.mem = s.mem := by rw [u₂.mem, u₁.mem]
  have wr₂ : s₂.wr = s.wr := by rw [u₂.wr, u₁.wr]
  have rd₂ : s₂.rd = s.rd := by rw [u₂.rd, u₁.rd]
  have hw : s₂.wr = frameR s₀ :: [lanesR s₀, workR s₀, ksR s₀] := by rw [wr₂, hc.ctx.wr, P0_wr, hp.wr]
  have dSt : Region.Sub (reg32 (work s₀) 200) (stR s₀) := fun _ h => h
  have dKs : Region.Sub (reg32 (ks s₀) 512) (ksR s₀) := fun _ h => h
  have stw : Region.Sub (stR s₀) (workR s₀) := st_work s₀
  refine permuteCall_within (st := .eax) (scr := .ecx) (by decide) (by decide)
    (by rw [g₂ _ (by decide) (by decide)]; exact hc.ctx.esp) eax₂ ecx₂ hp.e1_12 (by omega_using [fw]) hp.ks_fit
    (hp.st_ks.sub_left dSt |>.sub_right dKs)
    (hp.stk_work'.sub_right fun a h => stw a (dSt a h)) (hp.stk_ks'.sub_right dKs)
    ⟨workR s₀, by rw [hw]; simp, 0, by simp, by simp [workLen]⟩
    ⟨ksR s₀, by rw [hw]; simp, 0, by simp, by simp⟩
    fun s' rd' wr' cs' hf hst => ?_
  have cs : ∀ r ∈ calleeSaved, s'.gpr r = s.gpr r := fun r hr => by
    rw [cs' r hr]
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact g₂ _ (by decide) (by decide)
  refine hQ s' (hc.frameStk hp hk (rs := [reg32 (work s₀) 200, reg32 (ks s₀) 512, below (E1 s₀) 12])
      (fun r hr => ?_) (by rw [← m₂]; exact hf)
      (rd'.trans rd₂) (wr'.trans wr₂) (cs _ (by simp [calleeSaved])) (cs _ (by simp [calleeSaved]))
      (cs _ (by simp [calleeSaved]))) cs (by rw [hst, m₂])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact .inl dSt
  · exact .inr (.inl dKs)
  · exact .inr (.inr fun _ h => h)

end Pre

/-- The bytes left after a block, from the length, the lane and the next block. -/
theorem sub_lane (l p o : BitVec 32) : l + p - (p + o) = l - o := by bv_omega

/-- One iteration of the absorbing loop: its block's rows, and the
permutation if the block was complete; CF clear iff another follows. -/
theorem block_wp {n : Nat} {s₀ : State} (hp : Pre n s₀) {k i : Nat} (hk : k < 4) (hi : i < nIt s₀) {s : State}
    (h : AS n s₀ k i s) :
    WP isa Impl.SlhDsa.X86.Thash4.block s fun s' =>
      AS n s₀ k (i + 1) s' ∧ isa.eval .ae s' = some (decide (i + 1 < nIt s₀)) := by
  have hl := hp.len_lt
  have hm := hp.len_mod
  have hi' : i ≤ msgLen s₀ / 136 := by simp only [nIt] at hi; omega_using [hi]
  have hi136 : 136 * i ≤ msgLen s₀ := by omega_using [hi']
  refine WP.seq (WP.mono (rows_wp hp hk hi136 17 (Nat.le_refl _) s (h.rows hi)) fun s₁ h₁ => ?_)
  refine WP.seq (wp_cmpi fun s₂ u₂ c₂ _ => WP.block_nil ?_)
  have h₂ := h₁.flags u₂
  have hbp : (s₁.gpr .edx).toNat = msgLen s₀ - 136 * i := by
    rw [h₁.edx, Proof.MlKem.X86.toNat_ofNat32 (by omega_using [hl])]
  rw [hbp, show (136 : BitVec 32).toNat = 136 from rfl] at c₂
  have eo : ∀ j, j ≤ msgLen s₀ / 136 → off s₀ j = 136 * j := fun j hj => by
    simp only [off]; rw [Nat.min_eq_left hj]
  by_cases hq : 136 ≤ msgLen s₀ - 136 * i
  · refine WP.ite true (by rw [show isa.eval .ae s₂ = s₂.cf.map (!·) from rfl, c₂, Option.map_some,
        decide_eq_false (by omega_using [hq])]; rfl) (fun _ => ?_) (fun e => absurd e (by decide))
    refine WP.seq (hp.permute_wp hk h₂.lc fun s₃ lc₃ cs₃ st₃ => ?_)
    have hi1 : i + 1 ≤ msgLen s₀ / 136 := by omega_using [hq]
    refine wp_addi fun s₄ u₄ => ?_
    have lc₄ : LC n s₀ k s₄ := lc₃.frameStk hp hk (rs := []) (fun r hr => absurd hr (by simp))
      (fun _ _ => by rw [u₄.mem]) u₄.rd u₄.wr (u₄.other _ (by decide)) (u₄.other _ (by decide))
      (u₄.other _ (by decide))
    have edi₄ : s₄.gpr .edi = L32 s₀ k + BitVec.ofNat 32 (136 * (i + 1)) := by
      rw [u₄.gpr, cs₃ _ (by simp [calleeSaved]), congrFun u₂.gpr, h₁.edi, BitVec.add_assoc]
      congr 1
      rw [show (136 : BitVec 32) = BitVec.ofNat 32 136 from rfl, ← BitVec.ofNat_add]
      rfl
    refine wp_ldm (b := .esp) rfl (lc₄.ctx.argIn hp (i := 2) (by decide)) fun s₅ u₅ => ?_
    have edx₅ : s₅.gpr .edx = BitVec.ofNat 32 (msgLen s₀) := by
      rw [u₅.gpr, lc₄.ctx.argV 2 (by decide), BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine wp_add fun s₆ u₆ _ => wp_sub fun s₇ u₇ _ => wp_cmpi fun s₈ u₈ c₈ _ => WP.block_nil ?_
    have edi₇ : s₇.gpr .edi = L32 s₀ k + BitVec.ofNat 32 (136 * (i + 1)) := by
      rw [u₇.other .edi (by decide), u₆.other .edi (by decide), u₅.other .edi (by decide), edi₄]
    have edx₇ : s₇.gpr .edx = BitVec.ofNat 32 (msgLen s₀ - 136 * (i + 1)) := by
      rw [u₇.gpr, u₆.gpr, u₆.other .edi (by decide), u₅.other .edi (by decide), u₅.other .esi (by decide),
        edx₅, edi₄, lc₄.esi, sub_lane, Proof.MlKem.X86.ofNat_sub_ofNat (by omega_using [hq])]
    have hbp₇ : (s₇.gpr .edx).toNat = msgLen s₀ - 136 * (i + 1) := by
      rw [edx₇, Proof.MlKem.X86.toNat_ofNat32 (by omega_using [hl])]
    refine ⟨?_, ?_⟩
    · have g : ∀ r, r ≠ .edx → r ≠ .edi → s₈.gpr r = s₃.gpr r := fun r h₁ h₂ => by
        rw [congrFun u₈.gpr, u₇.other _ h₁, u₆.other _ h₁, u₅.other _ h₁, u₄.other _ h₂]
      refine ⟨lc₃.frameStk hp hk (rs := []) (fun r hr => absurd hr (by simp)) (fun _ _ => by
          rw [u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem]) (by rw [u₈.rd, u₇.rd, u₆.rd, u₅.rd, u₄.rd])
          (by rw [u₈.wr, u₇.wr, u₆.wr, u₅.wr, u₄.wr])
          (g _ (by decide) (by decide)) (g _ (by decide) (by decide)) (g _ (by decide) (by decide)), ?_, ?_, ?_⟩
      · rw [congrFun u₈.gpr, edi₇, eo _ hi1]
      · rw [congrFun u₈.gpr, edx₇, eo _ hi1]
      · refine SB.of_stateAt ?_
        rw [u₈.mem, u₇.mem, u₆.mem, u₅.mem, u₄.mem, st₃, ← rep_block hq]
        refine congrArg Spec.Sha3.keccakF (SB.stateAt (fun j hj => ?_))
        rw [congrArg (fun m => m (WA s₀ + BitVec.ofNat 64 j)) u₂.mem, h₁.st j hj,
          Nat.min_eq_left (show 17 ≤ (msgLen s₀ - 136 * i) / 8 by omega_using [hq])]
    · rw [show isa.eval .ae s₈ = s₈.cf.map (!·) from rfl, c₈, hbp₇]
      rw [Option.map_some, show (0 : BitVec 32).toNat = 0 from rfl,
        decide_eq_false (Nat.not_lt_zero _), decide_eq_true (show i + 1 < nIt s₀ by simp only [nIt]; omega_using [hq])]
      rfl
  · refine WP.ite false (by rw [show isa.eval .ae s₂ = s₂.cf.map (!·) from rfl, c₂, Option.map_some,
        decide_eq_true (by omega_using [hq])]; rfl) (fun e => absurd e (by decide)) (fun _ => WP.block_nil ⟨?_, ?_⟩)
    · have ei : i = msgLen s₀ / 136 := by omega_using [hq, hi']
      have e1 : off s₀ (i + 1) = 136 * i := by simp only [off]; rw [Nat.min_eq_right (by omega_using [ei]), ← ei]
      refine ⟨h₂.lc, by rw [h₂.edi, e1], by rw [h₂.edx, e1], ?_⟩
      rw [← rep_last (by omega_using [hq]) hm hi136]; exact h₂.st
    · rw [show isa.eval .ae s₂ = s₂.cf.map (!·) from rfl, c₂, Option.map_some,
        decide_eq_true (by omega_using [hq]), decide_eq_false (show ¬ i + 1 < nIt s₀ by simp only [nIt]; omega_using [hq, hi'])]
      rfl

end VG.Proof.SlhDsa.X86.Thash4
