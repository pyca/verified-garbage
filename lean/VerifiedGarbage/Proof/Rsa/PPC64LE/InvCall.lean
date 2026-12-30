module

public import VerifiedGarbage.Impl.Rsa.PPC64LE.CrtValues
public import VerifiedGarbage.Proof.Rsa.PPC64LE.InvLaw
public import VerifiedGarbage.Proof.Rsa.PPC64LE.Seqs
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PPC64LE.CallOf
public import VerifiedGarbage.Proof.Framework.PPC64LE.Call
import VerifiedGarbage.Proof.Bignum.PPC64LE.Run
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Proof.Mont.Words
public import VerifiedGarbage.Proof.Rsa.PPC64LE.KeyWs

/-!
# The batched inverse as a call on PPC64LE

`invCall_ok`: `CrtValues.invCall`, the call of `vg_rsa_inv_batch`
(`InvBatch.inverseFn`) with the link register kept in array `aNM`, does what
`InvLaw.inverse_ok` says the inverse does, and writes `aNM` too, in a key
working space of any `N` arrays: `vg_rsa_crt_values` and key generation call
it.
-/

@[expose] public section

namespace VG.Proof.Rsa.PPC64LE.CrtValues

open VG VG.PPC64LE VG.Proof.Mont VG.Proof.Bignum.PPC64LE VG.Proof.Rsa VG.Proof.Rsa.PPC64LE.Keys
open VG.Impl.Rsa.PPC64LE.Keys (aNM seqs)
open VG.Impl.Rsa.PPC64LE.CrtValues (invCall invCallS batchCall)
open VG.Proof.Rsa.KeyWorkspace (arr S num)
open VG.Proof.Rsa.PPC64LE (InvLaw InvReady invBatchArrs invBatchRegs)

section
variable {s : State} {B : Addr} {Z w N : Nat}

/-- The address of `aNM`'s first doubleword, where `invCall` keeps the link register. -/
abbrev lrAt (B : Addr) (w : Nat) : Addr := off B (arr w aNM)

/-- Memory outside the arrays `js` at `aNM`'s first doubleword. -/
theorem keep_lrAt {js : List Nat} {m m' : Mem} (hk : KeyWorkspace.Keep B w js [] m m') (hj : aNM ∉ js)
    (fit : arr w aNM + S w ≤ 2 ^ 64) : m'.readW (lrAt B w) 64 = m.readW (lrAt B w) 64 := by
  have hS : 8 ≤ S w := by simp only [S]; omega_using []
  refine (Mem.readW_congr fun i hi => (hk _ fun r hr => ?_).symm).symm
  simp only [KeyWorkspace.ranges, List.map_nil, List.append_nil, List.mem_map] at hr
  obtain ⟨k, hk', rfl⟩ := hr
  have hne : k ≠ aNM := fun e => hj (e ▸ hk')
  have := VG.Proof.Rsa.KeyWorkspace.arr_disj (w := w) hne
  rw [ofs_off B (by omega_using [fit, hi, hS])]
  dsimp only; omega_using [this, hi, hS]

/-- The registers `rs` and nothing else of the machine changed, but the link
register, which a call writes. -/
structure KeepC (rs : List Reg) (s t : State) : Prop where
  gpr : ∀ r, r ∉ rs → t.gpr r = s.gpr r
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  sp : t.sp = s.sp

theorem KeepC.trans {rs : List Reg} {s t u : State} (h : KeepC rs s t) (k : KeepC rs t u) : KeepC rs s u :=
  ⟨fun r hr => (k.gpr r hr).trans (h.gpr r hr), k.rd.trans h.rd, k.wr.trans h.wr, k.sp.trans h.sp⟩

theorem not_link {r : Reg} (hr : r ∉ invBatchRegs) : r ∉ linkRegs := fun h => hr (by
  simp only [linkRegs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide)

theorem KeepC.of_entry {s t : State} (h : Keep invBatchRegs s.callEntry t) : KeepC invBatchRegs s t :=
  ⟨fun r hr => (h.gpr r hr).trans (State.callEntry_gpr _ (not_link hr)), h.rd, h.wr, h.sp⟩

theorem ws_callEntry {s : State} (h : Ws s B Z w N) : Ws s.callEntry B Z w N :=
  ⟨h.scr.congr rfl, h.fits, h.wpos, h.wle, (State.callEntry_gpr _ (by decide)).trans h.r29,
    (State.callEntry_gpr _ (by decide)).trans h.r30, (State.callEntry_gpr _ (by decide)).trans h.r31⟩

/-- `keepLr c`, for a `c` that writes the inverse's arrays and registers and
the link register: `aNM` is written too, and the link register kept. -/
theorem keepLr_ok {c : Prog isa} {R : Mem → Prop} (h : Ws s B Z w N) (hN15 : 15 ≤ N)
    (hc : ∀ u, Ws u B Z w N → KeyWorkspace.Keep B w [aNM] [] s.mem u.mem → u.gpr .r10 = s.gpr .r11 →
      WP isa c u fun t => Ws t B Z w N ∧ KeyWorkspace.Keep B w invBatchArrs [] u.mem t.mem ∧
        KeepC invBatchRegs u t ∧ R t.mem) :
    WP isa (VG.Impl.Rsa.PPC64LE.CrtValues.keepLr c) s fun t => Ws t B Z w N ∧
      KeyWorkspace.Keep B w (aNM :: invBatchArrs) [] s.mem t.mem ∧ Keep invBatchRegs s t ∧ R t.mem := by
  have fit : arr w aNM + S w ≤ 2 ^ 64 := h.fit64 (by unfold aNM; omega_using [hN15])
  have hS : 8 ≤ S w := by simp only [S]; omega_using []
  have hZ : arr w aNM + 8 ≤ Z := by
    have e1 := VG.Proof.Rsa.KeyWorkspace.arr_end (w := w) (show aNM < N by unfold aNM; omega_using [hN15])
    have e2 := h.fits; omega_using [e1, e2, hS]
  -- The link register into `aNM`, `n` into `r10`.
  have b1 : WP isa (.block (.mflr .r0 :: VG.Impl.Rsa.PPC64LE.Keys.ptr .r5 aNM ++
      [.store .d .r0 .r5 0, .addi .r10 .r11 0])) s fun u =>
      u.mem = s.mem.writeW (lrAt B w) s.lr ∧ u.gpr .r10 = s.gpr .r11 ∧ Keep [.r0, .r5, .r10] s u := by
    refine WP.block_cons_iff.mpr ⟨_, exec_mflr, ?_⟩
    have h0 : Ws (s.write .r0 s.lr) B Z w N := h.of_keep (Keep.write s .r0 s.lr)
    refine ptr_ok h0 (by decide) (by decide) (by decide) (by decide) ?_
    have hst : InRegions ((s.write .r0 s.lr).write .r5 (off B (arr w aNM))).wr
        (((s.write .r0 s.lr).write .r5 (off B (arr w aNM))).gpr .r5 + BitVec.ofNat 64 0) 8 := by
      simp only [gpr_write, ite_true, wr_write, BitVec.add_zero]
      exact h.scr.st (d := arr w aNM) hZ
    prun [exec_store_d (show Reg.r5 ≠ .r0 by decide) (by decide) hst]
    refine ⟨BitVec.add_zero _, fun r hr => ?_, rfl, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [gpr_write, hr.1, hr.2.1, hr.2.2]
  simp only [VG.Impl.Rsa.PPC64LE.CrtValues.keepLr, seqs]
  refine WP.seq (WP.mono b1 fun u ⟨um, u10, uk⟩ => ?_)
  have hu : Ws u B Z w N := h.of_keep uk
  have O1 : KeyWorkspace.Keep B w [aNM] [] s.mem u.mem := by
    rw [um]
    refine KeyWorkspace.Keep.of_arr (o := aNM) (d := 0) (n := 8) ?_ hS List.mem_cons_self
    rw [Nat.add_zero]; exact writeW_outside _ _ _ (by omega_using [fit, hS])
  refine WP.seq (WP.mono (hc u hu O1 u10) fun t ⟨ht, kt, rt, vt⟩ => ?_)
  -- The link register back from `aNM`.
  have hl : t.mem.readW (lrAt B w) 64 = s.lr := by
    rw [keep_lrAt kt (by decide) fit, um, Mem.readW_writeW_self64]
  refine ptr_ok ht (by decide) (by decide) (by decide) (by decide) ?_
  have hrd : InRegions ((t.write .r5 (off B (arr w aNM))).rd ++ (t.write .r5 (off B (arr w aNM))).wr)
      ((t.write .r5 (off B (arr w aNM))).gpr .r5 + BitVec.ofNat 64 0) 8 := by
    simp only [gpr_write, ite_true, rd_write, wr_write, BitVec.add_zero]
    exact ht.scr.ld (d := arr w aNM) hZ
  prun [exec_load_d (show Reg.r5 ≠ .r0 by decide) (by decide) hrd, exec_mtlr]
  have hl' : t.mem.readW (off B (arr w aNM)) 64 = s.lr := hl
  refine ⟨⟨ht.scr.congr rfl, ht.fits, ht.wpos, ht.wle, by simp [gpr_write, ht.r29], by simp [gpr_write, ht.r30],
      by simp [gpr_write, ht.r31]⟩, O1.join kt (by simp) (by simp) (by simp) (by simp),
    ⟨fun r hr => ?_, ?_, ?_, ?_, hl'⟩, vt⟩
  · have h0 : r ≠ .r0 := fun e => hr (by rw [e]; decide)
    have h5 : r ≠ .r5 := fun e => hr (by rw [e]; decide)
    have h10 : r ∉ [Reg.r0, Reg.r5, Reg.r10] := fun e => hr (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with rfl | rfl | rfl <;> decide)
    show ((t.write .r5 _).write .r0 _).gpr r = s.gpr r
    simp only [gpr_write, h0, h5, ite_false]
    rw [rt.gpr r hr, uk.gpr r h10]
  · show t.rd = s.rd; rw [rt.rd]; exact uk.rd
  · show t.wr = s.wr; rw [rt.wr]; exact uk.wr
  · show t.sp = s.sp; rw [rt.sp]; exact uk.sp

section
variable [InvLaw] {n x m : Nat}

/-- The call of `vg_rsa_inv_batch`: `InvLaw.inverseS_ok`, with `n` in `r10`. -/
theorem batchCall_ok {u : State} (hu : Ws u B Z w N) (hN15 : 15 ≤ N) (hN : N ≤ 256) (hw : 10 ≤ w)
    (h10 : u.gpr .r10 = BitVec.ofNat 64 n) (hn1 : 1 ≤ n) (hnw : n ≤ w) (hfit : n + n % 2 ≤ w)
    (hx : num u.mem B w 0 = x) (hxn : x < 2 ^ (32 * n)) (hm : num u.mem B w 8 = m)
    (hmn : m < 2 ^ (32 * n)) (hodd : m % 2 = 1) :
    WP isa batchCall u fun t => KeyWorkspace.Keep B w invBatchArrs [] u.mem t.mem ∧ KeepC invBatchRegs u t ∧
      (1 < m → num t.mem B w 1 = Nat.gcd x m ∧
        (m : Int) ∣ ((num t.mem B w 3 * 2 ^ (5 * (3 * ((n + 1) / 2) + 2)) % m : Nat) : Int) * x -
          num t.mem B w 1 ∧ num t.mem B w 3 < m) ∧ InvReady t B Z w N n m (num t.mem B w 3) := by
  refine WP.callOf (WP.seq (WP.block_cons_iff.mpr ⟨_, exec_addi (d := .r11) (n := .r10) (imm := 0) (by decide)
    (by decide), WP.block_nil ?_⟩))
  have k0 : Keep [.r11] u.callEntry (u.callEntry.write .r11 (u.callEntry.gpr .r10 + BitVec.ofNat 64 0)) :=
    Keep.write _ _ _
  have e11 : (u.callEntry.write .r11 (u.callEntry.gpr .r10 + BitVec.ofNat 64 0)).gpr .r11 = BitVec.ofNat 64 n := by
    simp only [gpr_write, ite_true, BitVec.add_zero]; rw [State.callEntry_gpr _ (by decide), h10]
  refine WP.mono (InvLaw.inverseS_ok ((ws_callEntry hu).of_keep k0) hN15 hN hw e11 hn1 hnw hfit hx hxn hm hmn hodd)
    fun t ⟨_, kt, rt, vt, dt⟩ => ?_
  have k := (k0.trans rt).mono (rs' := invBatchRegs) (by decide)
  exact ⟨k.lr, kt, .of_entry k, vt, dt⟩

/-- `invCallS`: the inverse without its doublings, in a key working space
whose array `aNM` it writes too. -/
theorem invCallS_ok (h : Ws s B Z w N) (hN15 : 15 ≤ N) (hN : N ≤ 256) (hw : 10 ≤ w)
    (h11 : s.gpr .r11 = BitVec.ofNat 64 n) (hn1 : 1 ≤ n) (hnw : n ≤ w) (hfit : n + n % 2 ≤ w)
    (hx : num s.mem B w 0 = x) (hxn : x < 2 ^ (32 * n)) (hm : num s.mem B w 8 = m)
    (hmn : m < 2 ^ (32 * n)) (hodd : m % 2 = 1) :
    WP isa invCallS s fun t => Ws t B Z w N ∧
      KeyWorkspace.Keep B w (aNM :: invBatchArrs) [] s.mem t.mem ∧ Keep invBatchRegs s t ∧
      (1 < m → num t.mem B w 1 = Nat.gcd x m ∧
        (m : Int) ∣ ((num t.mem B w 3 * 2 ^ (5 * (3 * ((n + 1) / 2) + 2)) % m : Nat) : Int) * x -
          num t.mem B w 1 ∧ num t.mem B w 3 < m) :=
  keepLr_ok (R := fun μ => 1 < m → num μ B w 1 = Nat.gcd x m ∧
      (m : Int) ∣ ((num μ B w 3 * 2 ^ (5 * (3 * ((n + 1) / 2) + 2)) % m : Nat) : Int) * x -
        num μ B w 1 ∧ num μ B w 3 < m) h hN15 fun u hu O1 u10 =>
    WP.mono (batchCall_ok hu hN15 hN hw (u10.trans h11) hn1 hnw hfit
      (by rw [O1.num (by decide) (by decide) (h.fit64 (by omega_using [hN15]))]; exact hx) hxn
      (by rw [O1.num (by decide) (by decide) (h.fit64 (by omega_using [hN15]))]; exact hm) hmn hodd)
      fun _ ⟨kt, rt, vt, dt⟩ => ⟨dt.ws, kt, rt, vt⟩

/-- `invCall`: the inverse. -/
theorem invCall_ok (h : Ws s B Z w N) (hN15 : 15 ≤ N) (hN : N ≤ 256) (hw : 10 ≤ w)
    (h11 : s.gpr .r11 = BitVec.ofNat 64 n) (hn1 : 1 ≤ n) (hnw : n ≤ w) (hfit : n + n % 2 ≤ w)
    (hx : num s.mem B w 0 = x) (hxn : x < 2 ^ (32 * n)) (hm : num s.mem B w 8 = m)
    (hmn : m < 2 ^ (32 * n)) (hodd : m % 2 = 1) :
    WP isa invCall s fun t => Ws t B Z w N ∧
      KeyWorkspace.Keep B w (aNM :: invBatchArrs) [] s.mem t.mem ∧ Keep invBatchRegs s t ∧
      (1 < m → num t.mem B w 1 = Nat.gcd x m ∧
        (m : Int) ∣ (num t.mem B w 3 : Int) * x - num t.mem B w 1 ∧ num t.mem B w 3 < m) := by
  refine keepLr_ok (R := fun μ => 1 < m → num μ B w 1 = Nat.gcd x m ∧
      (m : Int) ∣ (num μ B w 3 : Int) * x - num μ B w 1 ∧ num μ B w 3 < m) h hN15 fun u hu O1 u10 => ?_
  refine WP.seq (WP.mono (batchCall_ok hu hN15 hN hw (u10.trans h11) hn1 hnw hfit
    (by rw [O1.num (by decide) (by decide) (h.fit64 (by omega_using [hN15]))]; exact hx) hxn
    (by rw [O1.num (by decide) (by decide) (h.fit64 (by omega_using [hN15]))]; exact hm) hmn hodd)
    fun t ⟨kt, rt, vt, dt⟩ => ?_)
  refine WP.callOf (WP.mono (InvLaw.scale_ok ⟨ws_callEntry dt.ws, (State.callEntry_gpr _ (by decide)).trans dt.r10,
    dt.mz, dt.a, dt.lt⟩ hN15 hN hw hn1 hnw hfit hmn) fun t' ⟨ht, k2, r2, v1, v3⟩ => ⟨r2.lr, ht, kt.trans k2,
      rt.trans (.of_entry r2), fun hm1 => ?_⟩)
  obtain ⟨g, d, _⟩ := vt hm1
  rw [v1, v3]
  exact ⟨g, d, Nat.mod_lt _ (Nat.zero_lt_of_lt hm1)⟩

end

end

end VG.Proof.Rsa.PPC64LE.CrtValues
