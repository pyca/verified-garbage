module

public import VerifiedGarbage.Impl.Seed.PPC64LE.Ecb
public import VerifiedGarbage.Proof.Seed.PPC64LE.Crypt
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.RegUpd
import VerifiedGarbage.Proof.Framework.PPC64LE.Step
import VerifiedGarbage.Proof.Framework.PPC64LE.Keep
import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
meta import VerifiedGarbage.Proof.Framework.PPC64LE.Lit
meta import VerifiedGarbage.Impl.Seed.PPC64LE.Ecb
import VerifiedGarbage.Proof.Seed.Memory
import VerifiedGarbage.Proof.VBlocks.PPC64LE.Copy

/-!
# SEED ECB on PPC64LE

`batch_ok`: a batch copies up to sixteen blocks to the scratch buffer,
enciphers its sixteen blocks (`crypt_wp`) and copies them back. `blocks_ok`:
the batches make every block of the data its encryption or decryption.
-/

@[expose] public section

namespace VG.Proof.Seed.PPC64LE

open VG VG.PPC64LE VG.PPC64LE.RegUpd VG.Impl.Seed.PPC64LE VG.Proof.Seed
open VG.Impl.Aes.PPC64LE (sb movR shrI)
open VG.Impl.VBlocks.PPC64LE VG.Proof.VBlocks.PPC64LE

theorem exec_movR (s : State) (d n : Reg) : exec (movR d n) s = some (s.write d (s.gpr n)) := exec_or_self

theorem contains_prefix {a : Addr} {k n : Nat} (h : k ≤ n) : (⟨a, n⟩ : Region).Contains a k := by
  simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add]; exact h

theorem ofNat_zero_add (p : Addr) : p + BitVec.ofNat 64 0 = p := BitVec.add_zero p

/-- The scratch buffer. -/
def scratchR (s : State) : Region := ⟨s.gpr .r8, 8 * scratchSlots⟩

/-- The scratch buffer is writable, maybe as part of a larger one. -/
def Room (s : State) : Prop := ∃ n, 8 * scratchSlots ≤ n ∧ (⟨s.gpr .r8, n⟩ : Region) ∈ s.wr

theorem room_congr {s s' : State} (h : Room s) (hr : s'.gpr .r8 = s.gpr .r8) (hw : s'.wr = s.wr) : Room s' := by
  obtain ⟨n, hn, hm⟩ := h; exact ⟨n, hn, by rw [hr, hw]; exact hm⟩

theorem Room.block {s : State} (h : Room s) {o n : Nat} (ho : o + n ≤ 256) :
    InRegions s.wr (s.gpr .r8 + BitVec.ofNat 64 o) n := by
  obtain ⟨l, hl, hm⟩ := h
  unfold scratchSlots at hl
  exact ⟨_, hm, Offset.contains_base _ (by omega) (by omega)⟩

/-- Code without calls that never writes the link register keeps it. -/
theorem lr_intro {c : Prog isa} {s : State} {Q : State → Prop} (hn : c.noCalls = true)
    (hl : (instrs c).all (fun i => !i.writesLr) = true) (h : WP isa c s fun t => t.lr = s.lr → Q t) : WP isa c s Q :=
  let ⟨t, s', he, hq⟩ := h; ⟨t, s', he, hq (Exec.lr he hn hl)⟩

/-! ## A batch -/

/-- What a batch needs: the scratch buffer; the batch's blocks writable, and
they and the keys apart from the scratch buffer. -/
structure BatchPre (d : Spec.Seed.Direction) (s : State) : Prop where
  room : Room s
  pos : 1 ≤ (s.gpr .r5).toNat
  data : ∀ t < 2 * min (s.gpr .r5).toNat 16, InRegions s.wr (s.gpr .r4 + BitVec.ofNat 64 (8 * t)) 8
  dataSep : Region.Disjoint ⟨s.gpr .r4, 16 * min (s.gpr .r5).toNat 16⟩ (scratchR s)
  keys : KeysOk d s (s.gpr .r7)
  keySep : ∀ j < 16, Region.Disjoint ⟨kp d (s.gpr .r7) j, 8⟩ (scratchR s)
  step : s.gpr .r0 = stepW d

/-- The registers that hold the function's state. -/
def held : List Reg := [.r7, .r8, .r0]

structure BatchPost (d : Spec.Seed.Direction) (s s' : State) : Prop where
  done : ∀ b < min (s.gpr .r5).toNat 16,
    Spec.Seed.blockAt s'.mem (s.gpr .r4 + BitVec.ofNat 64 (16 * b)) =
      Spec.Seed.crypt (keysAt d s.mem (s.gpr .r7))
        (Spec.Seed.blockAt s.mem (s.gpr .r4 + BitVec.ofNat 64 (16 * b)))
  r4 : s'.gpr .r4 = s.gpr .r4 + BitVec.ofNat 64 256
  r5 : s'.gpr .r5 = s.gpr .r5 - BitVec.ofNat 64 (min (s.gpr .r5).toNat 16)
  regs : ∀ r ∈ held, s'.gpr r = s.gpr r
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  lr : s'.lr = s.lr
  frame : Frame [scratchR s, ⟨s.gpr .r4, 16 * min (s.gpr .r5).toNat 16⟩] s.mem s'.mem

/-- A copied block. -/
theorem blockAt_copied {m m' : Mem} {p q : Addr} {c b : Nat} (h : ∀ t < 16 * c, m' (q + BitVec.ofNat 64 t) = m (p + BitVec.ofNat 64 t))
    (hb : b < c) : Spec.Seed.blockAt m' (q + BitVec.ofNat 64 (16 * b)) = Spec.Seed.blockAt m (p + BitVec.ofNat 64 (16 * b)) := by
  apply Vector.ext
  intro i hi
  simp only [Spec.Seed.blockAt, Vector.getElem_ofFn, Offset.add_ofNat_add_ofNat]
  exact h _ (by omega)

/-- The scratch buffer's blocks, enciphered. -/
theorem cryptBatch_wp (d : Spec.Seed.Direction) {s : State} (h : Room s) (hk : KeysOk d s (s.gpr .r7)) (hst : s.gpr .r0 = stepW d) :
    WP isa cryptBatch s fun t => (∀ r, r ∉ cryptGs → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧ t.lr = s.lr ∧
      Frame [scratchR s] s.mem t.mem ∧ ∀ b < 16, Spec.Seed.blockAt t.mem (s.gpr .r8 + BitVec.ofNat 64 (16 * b)) =
        Spec.Seed.crypt (keysAt d s.mem (s.gpr .r7)) (Spec.Seed.blockAt s.mem (s.gpr .r8 + BitVec.ofNat 64 (16 * b))) := by
  obtain ⟨a, ea, a3, ga, ma, rda, wra⟩ := movR_ok s .r3 .r7
  have a8 : a.gpr .r8 = s.gpr .r8 := ga _ (by decide)
  have ra : Room a := room_congr h a8 wra
  have alr : a.lr = s.lr := (Option.some.inj ea ▸ rfl)
  refine WP.seq (WP.of_runBlock ⟨a, ea, crypt_wp (d := d) (by decide) (by decide) (by rw [a3]; intro j hj; rw [rda, wra]; exact hk j hj)
    ((ga _ (by decide)).trans hst) (q := fun j e => decodeQ (Spec.Seed.blockAt a.mem (a.gpr .r8 + BitVec.ofNat 64 (blockOff 0 j e))))
    (fun b sb mb cb => ?_) (fun c sc mc cc _ qc => ?_)⟩)
  · have b8 : b.gpr .r8 = a.gpr .r8 := sb.gpr _ (by decide)
    obtain ⟨t, et, st, mt, lt⟩ := loadGroups_run (base := .r8) (by decide) 0 b cb 4 (by decide) (by decide)
      fun i hi => inRd ((room_congr ra b8 sb.wr).block (by omega))
    refine ⟨t, et, st, mt, fun j hj e he => words_quad fun w hw => ?_⟩
    rw [lt j hj e he w hw, b8, mb]
  · have c8 : c.gpr .r8 = a.gpr .r8 := sc.gpr _ (by decide)
    obtain ⟨t, et, st, ft, lt⟩ := storeGroups_run (base := .r8) (by decide) 0 outWord (by decide) c cc 4 (by decide) (by decide)
      fun i hi => (room_congr ra c8 sc.wr).block (by omega)
    rw [c8, a8, ofNat_zero_add, mc, ma] at ft
    refine ⟨t, et, fun r hr => ?_, st.rd.trans (sc.rd.trans rda), st.wr.trans (sc.wr.trans wra),
      st.lr.trans (sc.lr.trans alr), ft, fun b hb => ?_⟩
    · rw [st.gpr _ fun h => hr ((by decide : ∀ r ∈ [Reg.r11], r ∈ cryptGs) _ h), sc.gpr _ hr, ga _ fun e => hr (by rw [e]; decide)]
    · have e : 16 * b = blockOff 0 (b / 4) (b % 4) := by unfold blockOff; omega
      rw [e, ← a8, ← c8, stored_block (fun i hi => lt (b / 4) (by omega) (b % 4) (by omega) i hi), qc _ (by omega) _ (by omega),
        c8, ← crypt_eq, a3, ma]

theorem batch_ok (d : Spec.Seed.Direction) {s : State} (h : BatchPre d s) : WP isa batch s (BatchPost d s) := by
  have hp := h.pos
  have h64 := (s.gpr .r5).isLt
  have data := h.data
  have dsep := h.dataSep
  have r5s : s.gpr .r5 = BitVec.ofNat 64 (s.gpr .r5).toNat := by simp
  generalize hc : min (s.gpr .r5).toNat 16 = c at data dsep
  have hc1 : 0 < c := by omega
  have hc16 : c ≤ 16 := by omega
  have sub : Region.Sub ⟨s.gpr .r8, 16 * c⟩ (scratchR s) := Region.sub_prefix (by unfold scratchSlots; omega)
  -- the copy in
  refine WP.seq (lr_intro (by lit_decide) (by lit_decide) (WP.seq (WP.mono (groupCount_wp r5s h64) fun a ⟨a12, ga, ma, rda, wra⟩ => ?_)))
  rw [hc] at a12
  obtain ⟨b, eb, b6, gb, mb, rdb, wrb⟩ := movR_ok a .r6 .r4
  obtain ⟨b', eb', b10, gb', mb', rdb', wrb'⟩ := movR_ok b .r10 .r8
  obtain ⟨e, ee, e3, ge, me, rde, wre⟩ := movR_ok b' .r3 .r12
  have Ge : ∀ r, r ∉ [Reg.r3, .r6, .r9, .r10, .r12] → e.gpr r = s.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [ge _ hr.1, gb' _ hr.2.2.2.1, gb _ hr.2.1, ga _ hr.2.2.2.2 hr.2.2.1]
  have We : e.wr = s.wr := by rw [wre, wrb', wrb, wra]
  have De : e.rd = s.rd := by rw [rde, rdb', rdb, rda]
  have Me : e.mem = s.mem := by rw [me, mb', mb, ma]
  refine WP.seq (WP.of_runBlock ⟨e, VG.Proof.VBlocks.PPC64LE.run_append (a := [_]) eb (VG.Proof.VBlocks.PPC64LE.run_append (a := [_]) eb' ee), ?_⟩)
  have R : ∀ {t : State}, t.gpr .r8 = s.gpr .r8 → t.wr = s.wr → Room t := fun h8 hw => room_congr h.room h8 hw
  refine WP.mono (copy_wp (X := s.gpr .r4) (Y := s.gpr .r8) hc1 hc16 (by rw [ge _ (by decide), gb' _ (by decide), b6, ga _ (by decide) (by decide)])
    (by rw [ge _ (by decide), b10, gb _ (by decide), ga _ (by decide) (by decide)])
    (by rw [e3, gb' _ (by decide), gb _ (by decide), a12])
    (fun t ht => inRd (by rw [We]; exact data t ht))
    (fun t ht => by rw [We]; exact h.room.block (by omega)) (dsep.sub_right sub)) fun f ⟨cf, ff, gf, rdf, wrf⟩ flr => ?_
  rw [Me] at cf ff
  have Gf : ∀ r, r ∉ [Reg.r3, .r6, .r9, .r10, .r12] → f.gpr r = s.gpr r := fun r hr => by
    have hr' := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    rw [gf _ hr'.2.1 hr'.2.2.2.1 hr'.1 hr'.2.2.1, Ge _ hr]
  have f12 : f.gpr .r12 = BitVec.ofNat 64 c := by
    rw [gf _ (by decide) (by decide) (by decide) (by decide), ge _ (by decide), gb' _ (by decide), gb _ (by decide), a12]
  have Wf := wrf.trans We
  have Df := rdf.trans De
  have f7 : f.gpr .r7 = s.gpr .r7 := Gf _ (by decide)
  have f8 : f.gpr .r8 = s.gpr .r8 := Gf _ (by decide)
  have ff' : Frame [scratchR s] s.mem f.mem := ff.sub fun r hr => ⟨_, List.mem_cons_self, by rw [List.mem_singleton.mp hr]; exact sub⟩
  have Kf : ∀ j < 16, keysAt d f.mem (s.gpr .r7) j = keysAt d s.mem (s.gpr .r7) j := fun j hj => by
    rw [keysAt_read, keysAt_read, ff'.readW (Region.contains_self _ _) (fun r hr => by rw [List.mem_singleton.mp hr]; exact h.keySep j hj) (by decide)]
  -- the rounds
  refine WP.seq (WP.mono (cryptBatch_wp d (R f8 Wf) (by rw [f7]; intro j hj; rw [Df, Wf]; exact h.keys j hj)
    ((Gf _ (by decide)).trans h.step)) fun g ⟨gg, rdg, wrg, glr, fg, bg⟩ => lr_intro (by lit_decide) (by lit_decide) ?_)
  rw [f8, f7] at bg
  rw [show scratchR f = scratchR s by simp only [scratchR, f8]] at fg
  have Gg : ∀ r, r ∉ [Reg.r3, .r6, .r9, .r10, .r11, .r12] → g.gpr r = s.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [gg _ (by simp only [cryptGs, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hr.1, hr.2.1, hr.2.2.2.1, hr.2.2.2.2.1⟩),
      Gf _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.2⟩)]
  -- the copy out
  obtain ⟨i, ei, i6, gi, mi, rdi, wri⟩ := movR_ok g .r6 .r8
  obtain ⟨i', ei', i10, gi', mi', rdi', wri'⟩ := movR_ok i .r10 .r4
  obtain ⟨k, ek, k3, gk, mk, rdk, wrk⟩ := movR_ok i' .r3 .r12
  have Gk : ∀ r, r ∉ [Reg.r3, .r6, .r9, .r10, .r11, .r12] → k.gpr r = s.gpr r := fun r hr => by
    have hr' := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    rw [gk _ hr'.1, gi' _ hr'.2.2.2.1, gi _ hr'.2.1, Gg _ hr]
  have k12 : k.gpr .r12 = BitVec.ofNat 64 c := by
    rw [gk _ (by decide), gi' _ (by decide), gi _ (by decide), gg _ (by decide), f12]
  have Wk : k.wr = s.wr := by rw [wrk, wri', wri, wrg, Wf]
  have Dk : k.rd = s.rd := by rw [rdk, rdi', rdi, rdg, Df]
  have Mk : k.mem = g.mem := by rw [mk, mi', mi]
  refine WP.seq (WP.of_runBlock ⟨k, VG.Proof.VBlocks.PPC64LE.run_append (a := [_]) ei (VG.Proof.VBlocks.PPC64LE.run_append (a := [_]) ei' ek), ?_⟩)
  refine WP.seq (WP.mono (copy_wp (X := s.gpr .r8) (Y := s.gpr .r4) hc1 hc16 (by rw [gk _ (by decide), gi' _ (by decide), i6, Gg _ (by decide)])
    (by rw [gk _ (by decide), i10, gi _ (by decide), Gg _ (by decide)])
    (by rw [k3, gi' _ (by decide), gi _ (by decide), gg _ (by decide), f12])
    (fun t ht => inRd (by rw [Wk]; exact h.room.block (by omega)))
    (fun t ht => by rw [Wk]; exact data t ht) (dsep.sub_right sub).symm) fun l ⟨cl, fl, gl, rdl, wrl⟩ => ?_)
  rw [Mk] at cl fl
  obtain ⟨m, em, m5, gm, mm, rdm, wrm⟩ := subR_ok l .r5 .r5 .r12
  obtain ⟨n, en, n4, gn, mn, rdn, wrn⟩ := addI_ok m .r4 .r4 (imm := 256)
  have Gn : ∀ r, r ∉ [Reg.r3, .r4, .r5, .r6, .r9, .r10, .r11, .r12] → n.gpr r = s.gpr r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [gn _ hr.2.1, gm _ hr.2.2.1, gl _ hr.2.2.2.1 hr.2.2.2.2.2.1 hr.1 hr.2.2.2.2.1,
      Gk _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hr.1, hr.2.2.2⟩)]
  have L : ∀ r ∈ [Reg.r4, .r5, .r12], l.gpr r = k.gpr r := fun r hr => gl _ (fun e => by subst e; exact absurd hr (by decide))
    (fun e => by subst e; exact absurd hr (by decide)) (fun e => by subst e; exact absurd hr (by decide))
    (fun e => by subst e; exact absurd hr (by decide))
  refine WP.of_runBlock ⟨n, VG.Proof.VBlocks.PPC64LE.run_append (a := [_]) em en, fun nlr => ⟨fun b hb => ?_, ?_, ?_, fun r hr => Gn r ?_,
    by rw [rdn, rdm, rdl, Dk], by rw [wrn, wrm, wrl, Wk], nlr.trans (glr.trans flr), ?_⟩⟩
  · rw [hc] at hb
    rw [mn, mm, blockAt_copied cl hb, bg b (by omega), blockAt_copied cf hb]
    exact crypt_congr Kf _
  · rw [n4, gm _ (by decide), L _ (by decide), Gk _ (by decide)]
  · rw [gn _ (by decide), m5, L _ (by decide), L _ (by decide), Gk _ (by decide), k12, hc]
  · exact (by decide : ∀ r ∈ held, r ∉ [Reg.r3, .r4, .r5, .r6, .r9, .r10, .r11, .r12]) r hr
  · rw [mn, mm, hc]
    exact ((ff'.trans fg).mono (by simp)).trans (fl.mono (by simp))

theorem toNat_ofNat_le {m n : Nat} (hm : m ≤ n) (hn : 16 * n ≤ 2 ^ 64) : (BitVec.ofNat 64 m).toNat = m := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_arith)]

theorem blockAt_frame {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr}
    (hd : ∀ r ∈ rs, (⟨p, 16⟩ : Region).Disjoint r) : Spec.Seed.blockAt m' p = Spec.Seed.blockAt m p := by
  apply Vector.ext
  intro i hi
  simp only [Spec.Seed.blockAt, Vector.getElem_ofFn]
  exact hf.bytes (R := ⟨p, 16⟩) hd (by show 16 ≤ 2 ^ 64; decide) hi

/-- The keys are as in `m` wherever the frame's regions leave them. -/
theorem keysAt_frame {d : Spec.Seed.Direction} {rs : List Region} {m m' : Mem} (hf : Frame rs m m') {p : Addr}
    {j : Nat} (hd : ∀ r ∈ rs, (⟨kp d p j, 8⟩ : Region).Disjoint r) : keysAt d m' p j = keysAt d m p j := by
  simp only [keysAt]
  congr 1
  · exact hf.readW (contains_prefix (by decide)) hd (by decide)
  · rw [show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl]
    exact hf.readW (Offset.contains_base _ (d := 4) (n := 4) (k := 8) (by omega_arith) (by omega_arith)) hd (by decide)

/-! ## The loop of batches -/

/-- What the loop may assume throughout, of the state it starts in. -/
structure BatchesEnv (d : Spec.Seed.Direction) (s₀ : State) (n : Nat) : Prop where
  room : Room s₀
  dataIn : (⟨s₀.gpr .r4, 16 * n⟩ : Region) ∈ s₀.wr
  dataSep : Region.Disjoint ⟨s₀.gpr .r4, 16 * n⟩ (scratchR s₀)
  fit : 16 * n ≤ 2 ^ 64
  keys : KeysOk d s₀ (s₀.gpr .r7)
  keySep : ∀ j < 16, Region.Disjoint ⟨kp d (s₀.gpr .r7) j, 8⟩ (scratchR s₀)
  keyData : ∀ j < 16, Region.Disjoint ⟨kp d (s₀.gpr .r7) j, 8⟩ ⟨s₀.gpr .r4, 16 * n⟩
  step : s₀.gpr .r0 = stepW d

/-- `m` blocks left, the first `n - m` done. -/
structure BatchesInv (d : Spec.Seed.Direction) (s₀ : State) (n m : Nat) (s : State) : Prop where
  pos : 1 ≤ m
  le : m ≤ n
  r5 : s.gpr .r5 = BitVec.ofNat 64 m
  r4 : s.gpr .r4 = s₀.gpr .r4 + BitVec.ofNat 64 (16 * (n - m))
  regs : ∀ r ∈ held, s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  lr : s.lr = s₀.lr
  done : ∀ b < n - m, Spec.Seed.blockAt s.mem (s₀.gpr .r4 + BitVec.ofNat 64 (16 * b)) =
    Spec.Seed.crypt (keysAt d s₀.mem (s₀.gpr .r7))
      (Spec.Seed.blockAt s₀.mem (s₀.gpr .r4 + BitVec.ofNat 64 (16 * b)))
  frame : Frame [scratchR s₀, ⟨s₀.gpr .r4, 16 * (n - m)⟩] s₀.mem s.mem

structure BatchesPost (d : Spec.Seed.Direction) (s₀ : State) (n : Nat) (s : State) : Prop where
  regs : ∀ r ∈ held, s.gpr r = s₀.gpr r
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  lr : s.lr = s₀.lr
  done : ∀ b < n, Spec.Seed.blockAt s.mem (s₀.gpr .r4 + BitVec.ofNat 64 (16 * b)) =
    Spec.Seed.crypt (keysAt d s₀.mem (s₀.gpr .r7))
      (Spec.Seed.blockAt s₀.mem (s₀.gpr .r4 + BitVec.ofNat 64 (16 * b)))
  frame : Frame [scratchR s₀, ⟨s₀.gpr .r4, 16 * n⟩] s₀.mem s.mem

theorem BatchesInv.batchPre {d : Spec.Seed.Direction} {s₀ : State} {n m : Nat} (E : BatchesEnv d s₀ n)
    {s : State} (h : BatchesInv d s₀ n m s) : BatchPre d s := by
  have hp := h.pos
  have hl := h.le
  have hfit := E.fit
  have hm : (s.gpr .r5).toNat = m := by rw [h.r5]; exact toNat_ofNat_le h.le E.fit
  have r9 : s.gpr .r8 = s₀.gpr .r8 := h.regs _ (by decide)
  have rdi : s.gpr .r7 = s₀.gpr .r7 := h.regs _ (by decide)
  have scr : scratchR s = scratchR s₀ := by simp only [scratchR, r9]
  let D := s₀.gpr .r4
  have hsub : Region.Sub ⟨s.gpr .r4, 16 * min (s.gpr .r5).toNat 16⟩ ⟨D, 16 * n⟩ := by
    rw [h.r4, hm]; exact Offset.sub_base _ (by omega_arith)
  refine ⟨room_congr E.room r9 h.wr, by omega_arith, fun t ht => ?_, ?_, ?_, ?_,
    (h.regs .r0 (by decide)).trans E.step⟩
  · rw [h.wr, h.r4, Offset.add_ofNat_add_ofNat]
    rw [hm] at ht
    exact ⟨_, E.dataIn, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩
  · rw [scr]; exact E.dataSep.sub_left hsub
  · rw [rdi]
    intro j hj
    rw [h.rd, h.wr]
    exact E.keys j hj
  · rw [rdi, scr]; exact E.keySep

theorem loop_ok (d : Spec.Seed.Direction) {s₀ : State} {n : Nat} (E : BatchesEnv d s₀ n) (m : Nat) (s : State)
    (hs : BatchesInv d s₀ n m s) : WP isa (.loop batch (.nonzero .d .r5)) s (BatchesPost d s₀ n) := by
  refine WP.loop (M := isa) (BatchesInv d s₀ n) ?_ m s hs
  intro m s h
  have hp := h.pos
  have hl := h.le
  have hfit := E.fit
  apply WP.mono (batch_ok d (h.batchPre E))
  intro s' q
  have hm : (s.gpr .r5).toNat = m := by rw [h.r5]; exact toNat_ofNat_le h.le E.fit
  obtain ⟨qdone, qrsi, qrdx, qregs, qrd, qwr, qlr, qframe⟩ := q
  rw [hm] at qdone qrdx qframe
  generalize hk : min m 16 = k at qdone qrdx qframe
  have hk1 : 1 ≤ k := by omega_arith
  have hkm : k ≤ m := by omega_arith
  let D := s₀.gpr .r4
  let S := s₀.gpr .r7
  have r9 : s.gpr .r8 = s₀.gpr .r8 := h.regs _ (by decide)
  have rdi : s.gpr .r7 = S := h.regs _ (by decide)
  have scratchR_eq : scratchR s = scratchR s₀ := by simp only [scratchR, r9]
  rw [h.r4, scratchR_eq] at qframe
  rw [h.r4] at qrsi qdone
  rw [rdi] at qdone
  -- the memory written so far
  have frame' : Frame [scratchR s₀, ⟨D, 16 * (n - (m - k))⟩] s₀.mem s'.mem := by
    have f₁ : Frame [scratchR s₀, ⟨D, 16 * (n - (m - k))⟩] s₀.mem s.mem := h.frame.sub fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨scratchR s₀, List.mem_cons_self, fun _ h => h⟩
      · exact ⟨⟨D, 16 * (n - (m - k))⟩, List.mem_cons_of_mem _ List.mem_cons_self,
          Region.sub_prefix (by omega_arith)⟩
    have f₂ : Frame [scratchR s₀, ⟨D, 16 * (n - (m - k))⟩] s.mem s'.mem := qframe.sub fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨scratchR s₀, List.mem_cons_self, fun _ h => h⟩
      · exact ⟨⟨D, 16 * (n - (m - k))⟩, List.mem_cons_of_mem _ List.mem_cons_self,
          Offset.sub_base _ (by omega_arith)⟩
    exact f₁.trans f₂
  have workSep : ∀ b, b < n → (⟨D + BitVec.ofNat 64 (16 * b), 16⟩ : Region).Disjoint (scratchR s₀) :=
    fun b hb => E.dataSep.sub_left (Offset.sub_base _ (by omega_arith))
  have done' : ∀ b < n - (m - k), Spec.Seed.blockAt s'.mem (D + BitVec.ofNat 64 (16 * b)) =
      Spec.Seed.crypt (keysAt d s₀.mem S) (Spec.Seed.blockAt s₀.mem (D + BitVec.ofNat 64 (16 * b))) := by
    intro b hb
    by_cases hb' : b < n - m
    · rw [← h.done b hb']
      refine blockAt_frame qframe fun r hr => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact workSep b (by omega_arith)
      · exact Offset.disjoint D (Or.inl (by omega_arith)) (by omega_arith) (by omega_arith)
    · obtain ⟨j, rfl⟩ : ∃ j, b = n - m + j := ⟨b - (n - m), by omega_arith⟩
      have e := qdone j (by omega_arith)
      rw [Offset.add_ofNat_add_ofNat, show 16 * (n - m) + 16 * j = 16 * (n - m + j) by omega_arith] at e
      rw [e]
      have hK : ∀ i < 16, keysAt d s.mem S i = keysAt d s₀.mem S i := fun i hi =>
        keysAt_frame h.frame fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact E.keySep i hi
          · exact (E.keyData i hi).sub_right (Region.sub_prefix (by omega_arith))
      have hB : Spec.Seed.blockAt s.mem (D + BitVec.ofNat 64 (16 * (n - m + j))) =
          Spec.Seed.blockAt s₀.mem (D + BitVec.ofNat 64 (16 * (n - m + j))) :=
        blockAt_frame h.frame fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact workSep _ (by omega_arith)
          · exact Offset.disjoint_base D (by omega_arith) (by omega_arith)
      rw [hB]
      exact crypt_congr hK _
  have rdx' : s'.gpr .r5 = BitVec.ofNat 64 (m - k) := by
    rw [qrdx, h.r5, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega_arith) hkm]
  have zf' : isa.eval (.nonzero .d .r5) s' = some (BitVec.ofNat 64 (m - k) != 0) := by
    show some (s'.read .d .r5 != 0) = _
    rw [show s'.read .d .r5 = s'.gpr .r5 from BitVec.setWidth_eq _, rdx']
  have regs' : ∀ r ∈ held, s'.gpr r = s₀.gpr r := fun r hr =>
    (qregs r hr).trans (h.regs r hr)
  have rd' := qrd.trans h.rd
  have wr' := qwr.trans h.wr
  have lr' := qlr.trans h.lr
  by_cases hend : m ≤ 16
  · have hkm' : k = m := by omega_arith
    left
    refine ⟨?_, regs', rd', wr', lr', ?_, ?_⟩
    · rw [zf', hkm', Nat.sub_self]; rfl
    · rw [hkm', Nat.sub_self, Nat.sub_zero] at done'; exact done'
    · rw [hkm', Nat.sub_self, Nat.sub_zero] at frame'; exact frame'
  · have hk16 : k = 16 := by omega_arith
    right
    refine ⟨?_, m - k, by omega_arith, ⟨by omega_arith, by omega_arith, rdx', ?_, regs', rd', wr', lr', done', frame'⟩⟩
    · rw [zf']
      have : (BitVec.ofNat 64 (m - k) != 0) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h0
        have := congrArg BitVec.toNat h0
        rw [toNat_ofNat_le (show m - k ≤ n by omega_arith) E.fit] at this
        have z : (0 : BitVec 64).toNat = 0 := rfl
        omega_arith
      rw [this]
    · rw [qrsi, Offset.add_ofNat_add_ofNat]; congr 2; clear qdone qframe done' frame'; omega_arith

/-! ## The keys -/

/-- Where round `j + 1`'s key is in the schedule. -/
def keyOff : Spec.Seed.Direction → Nat → Nat
  | .encrypt, j => 8 * j
  | .decrypt, j => 8 * (15 - j)

theorem keyOff_le (d : Spec.Seed.Direction) {j : Nat} (hj : j < 16) : keyOff d j + 8 ≤ 128 := by
  cases d <;> simp only [keyOff] <;> omega_arith

theorem kp_start_const (d : Spec.Seed.Direction) :
    ∀ j < 16, BitVec.ofNat 64 (keyStart d) + BitVec.ofNat 64 j * stepW d = BitVec.ofNat 64 (keyOff d j) := by
  cases d <;> decide

theorem kp_start (d : Spec.Seed.Direction) (S : Addr) {j : Nat} (hj : j < 16) :
    kp d (S + BitVec.ofNat 64 (keyStart d)) j = S + BitVec.ofNat 64 (keyOff d j) := by
  rw [kp, BitVec.add_assoc, kp_start_const d j hj]

/-- The block function in the direction `d`. -/
def cipher (d : Spec.Seed.Direction) (K : Spec.Seed.Schedule) (b : Spec.Seed.Block) : Spec.Seed.Block :=
  match d with
  | .encrypt => Spec.Seed.encryptBlock K b
  | .decrypt => Spec.Seed.decryptBlock K b

theorem crypt_keysAt (d : Spec.Seed.Direction) (m : Mem) (S : Addr) (b : Spec.Seed.Block) :
    Spec.Seed.crypt (keysAt d m (S + BitVec.ofNat 64 (keyStart d))) b = cipher d (Spec.Seed.scheduleAt m S) b := by
  cases d
  · show _ = Spec.Seed.crypt (Spec.Seed.roundKey (Spec.Seed.scheduleAt m S)) b
    refine crypt_congr (fun j hj => ?_) b
    rw [keysAt, kp_start _ _ hj, roundKey_readW _ _ hj]
    simp only [keyOff]
  · show _ = Spec.Seed.crypt (fun j => Spec.Seed.roundKey (Spec.Seed.scheduleAt m S) (15 - j)) b
    refine crypt_congr (fun j hj => ?_) b
    rw [keysAt, kp_start _ _ hj, roundKey_readW _ _ (by omega_arith)]
    simp only [keyOff]

theorem ecb_blocks (K : Spec.Seed.Schedule) (d : Spec.Seed.Direction) (m m' : Mem) (D : Addr) (n : Nat)
    (h : ∀ b < n, Spec.Seed.blockAt m' (D + BitVec.ofNat 64 (16 * b)) =
      cipher d K (Spec.Seed.blockAt m (D + BitVec.ofNat 64 (16 * b)))) :
    Spec.Seed.blocksAt m' D n = Spec.Seed.ecb K d (Spec.Seed.blocksAt m D n) := by
  cases d <;>
  · simp only [Spec.Seed.blocksAt, Spec.Seed.ecb, List.map_map]
    apply List.map_congr_left
    intro b hb
    rw [Function.comp_apply]
    exact h b (List.mem_range.mp hb)

/-! ## The function -/

/-- What the function needs: the scratch buffer and the data writable, the
schedule readable, apart from each other. -/
structure EcbPre (s : State) : Prop where
  scratch : ∃ n, 8 * scratchSlots ≤ n ∧ (⟨s.gpr .r6, n⟩ : Region) ∈ s.wr
  dataIn : (⟨s.gpr .r4, 16 * (s.gpr .r5).toNat⟩ : Region) ∈ s.wr
  keyIn : (⟨s.gpr .r3, 128⟩ : Region) ∈ s.rd
  keyData : (⟨s.gpr .r3, 128⟩ : Region).Disjoint ⟨s.gpr .r4, 16 * (s.gpr .r5).toNat⟩
  keyBuf : (⟨s.gpr .r3, 128⟩ : Region).Disjoint ⟨s.gpr .r6, 8 * scratchSlots⟩
  dataBuf : (⟨s.gpr .r4, 16 * (s.gpr .r5).toNat⟩ : Region).Disjoint ⟨s.gpr .r6, 8 * scratchSlots⟩
  fit : 16 * (s.gpr .r5).toNat ≤ 2 ^ 64

/-- What the function does: every block of the data becomes its encryption or
decryption, the scratch buffer's address is in `r8` and the first round's
key's in `r3`, and only the scratch buffer and the data change. -/
structure EcbPost (d : Spec.Seed.Direction) (s s' : State) : Prop where
  r8 : s'.gpr .r8 = s.gpr .r6
  lr : s'.lr = s.lr
  r3 : s'.gpr .r3 = s.gpr .r3 + BitVec.ofNat 64 (keyStart d)
  done : ∀ b < (s.gpr .r5).toNat, Spec.Seed.blockAt s'.mem (s.gpr .r4 + BitVec.ofNat 64 (16 * b)) =
    cipher d (Spec.Seed.scheduleAt s.mem (s.gpr .r3))
      (Spec.Seed.blockAt s.mem (s.gpr .r4 + BitVec.ofNat 64 (16 * b)))
  frame : Frame [⟨s.gpr .r6, 8 * scratchSlots⟩, ⟨s.gpr .r4, 16 * (s.gpr .r5).toNat⟩] s.mem s'.mem

theorem keyStart_lt (d : Spec.Seed.Direction) : keyStart d < 32768 := by cases d <;> decide

/-- The step that `keySetup` computes from the first round's key's offset. -/
theorem step_of_start (d : Spec.Seed.Direction) :
    BitVec.ofNat 64 8 - (BitVec.ofNat 64 (keyStart d) >>> 6) <<< 4 = stepW d := by
  cases d <;> decide

theorem blocks_ok (d : Spec.Seed.Direction) {s : State} (h : EcbPre s)
    (h7 : s.gpr .r7 = BitVec.ofNat 64 (keyStart d)) : WP isa blocks s (EcbPost d s) := by
  let n := (s.gpr .r5).toNat
  let D := s.gpr .r4
  let S := s.gpr .r3
  have hn := h.fit
  rw [blocks]
  -- `r8 := r6`, the step and the first key
  let s₁ := s.write .r8 (s.gpr .r6)
  let s₂ := s₁.write .r9 (s₁.gpr .r7 >>> 6)
  let s₃ := s₂.write .r9 (s₂.gpr .r9 <<< 4)
  let s₄ := s₃.write .r0 (BitVec.ofNat 64 8)
  let s₄' := s₄.write .r0 (s₄.gpr .r0 - s₄.gpr .r9)
  let s₅ := s₄'.write .r7 (s₄'.gpr .r3 + s₄'.gpr .r7)
  refine WP.seq (WP.of_runBlock ⟨s₅, by
    rw [setup, runBlock_cons, exec_movR, runStep_some, runBlock_cons, exec_lsr_d (by decide), runStep_some, runBlock_cons,
      exec_lsl (by decide), runStep_some, runBlock_cons, exec_li (by decide), runStep_some, runBlock_cons, exec_sub,
      runStep_some, runBlock_cons, exec_add, runStep_some, runBlock_nil]; rfl, ?_⟩)
  have G₅ : ∀ r, r ≠ .r8 → r ≠ .r7 → r ≠ .r9 → r ≠ .r0 → s₅.gpr r = s.gpr r := fun r a b c e => by
    rw [gpr_write_of_ne _ _ b, gpr_write_of_ne _ _ e, gpr_write_of_ne _ _ e, gpr_write_of_ne _ _ c, gpr_write_of_ne _ _ c,
      gpr_write_of_ne _ _ a]
  have r9₅ : s₅.gpr .r8 = s.gpr .r6 := by
    rw [gpr_write_of_ne _ _ (by decide), gpr_write_of_ne _ _ (by decide), gpr_write_of_ne _ _ (by decide),
      gpr_write_of_ne _ _ (by decide), gpr_write_of_ne _ _ (by decide), gpr_write_self]
  have rdi₅ : s₅.gpr .r7 = S + BitVec.ofNat 64 (keyStart d) := by
    rw [gpr_write_self]
    simp only [s₄', s₄, s₃, s₂, s₁]
    rw [gpr_write_of_ne _ _ (by decide), gpr_write_of_ne _ _ (by decide), gpr_write_of_ne _ _ (by decide),
      gpr_write_of_ne _ _ (by decide), gpr_write_of_ne _ _ (by decide), gpr_write_of_ne _ _ (by decide),
      gpr_write_of_ne _ _ (by decide), gpr_write_of_ne _ _ (by decide), gpr_write_of_ne _ _ (by decide),
      gpr_write_of_ne _ _ (by decide), h7]
  have step₅ : s₅.gpr .r0 = stepW d := by
    rw [gpr_write_of_ne _ _ (by decide), gpr_write_self, gpr_write_self, gpr_write_of_ne _ _ (by decide), gpr_write_self,
      gpr_write_self, gpr_write_of_ne _ _ (by decide), h7, step_of_start]
  have rd₅ : s₅.rd = s.rd := rfl
  have wr₅ : s₅.wr = s.wr := rfl
  have mem₅ : s₅.mem = s.mem := rfl
  have scr₅ : scratchR s₅ = ⟨s.gpr .r6, 8 * scratchSlots⟩ := by simp only [scratchR, r9₅]
  have room₅ : Room s₅ := by
    obtain ⟨n, hn, hm⟩ := h.scratch; exact ⟨n, hn, by rw [r9₅, wr₅]; exact hm⟩
  have zf₅ : isa.eval (.zero .d .r5) s₅ = some (s.gpr .r5 == 0) := by
    show some (s₅.read .d .r5 == 0) = _
    rw [show s₅.read .d .r5 = s₅.gpr .r5 from BitVec.setWidth_eq _, G₅ _ (by decide) (by decide) (by decide)
      (by decide)]
  have rsi₅ : s₅.gpr .r4 = D := G₅ _ (by decide) (by decide) (by decide) (by decide)
  have rdx₅ : s₅.gpr .r5 = s.gpr .r5 := G₅ _ (by decide) (by decide) (by decide) (by decide)
  -- after the loop (or none)
  refine WP.seq (WP.mono (Q := BatchesPost d s₅ n) ?_ fun s₆ p => ?_)
  rotate_left
  · obtain ⟨s₇, e₇, r₇, o₇, m₇, -, -⟩ := movR_ok s₆ .r3 .r7
    refine lr_intro (by lit_decide) (by lit_decide) (WP.of_runBlock ⟨s₇, e₇, fun h₇ => ?_⟩)
    have pf := p.frame
    rw [rsi₅, scr₅, mem₅] at pf
    refine ⟨?_, h₇.trans p.lr, ?_, fun b hb => ?_, by rw [m₇]; exact pf⟩
    · rw [o₇ _ (by decide), p.regs _ (by decide), r9₅]
    · rw [r₇, p.regs _ (by decide), rdi₅]
    · have e := p.done b hb
      rw [rsi₅, rdi₅, mem₅] at e
      rw [m₇, e, crypt_keysAt]
  apply WP.ite (s.gpr .r5 == 0) zf₅
  · intro hz
    apply WP.block_nil
    have hn0 : n = 0 := by
      have := congrArg BitVec.toNat (beq_iff_eq.mp hz)
      simpa [n] using this
    refine ⟨fun _ _ => rfl, rfl, rfl, rfl, fun b hb => by omega_arith, ?_⟩
    rw [hn0]; exact Frame.refl _ _
  · intro hz
    have hn1 : 1 ≤ n := by
      have : s.gpr .r5 ≠ 0 := by simpa using hz
      have : (s.gpr .r5).toNat ≠ 0 := fun e => this (BitVec.eq_of_toNat_eq e)
      omega_arith
    have E : BatchesEnv d s₅ n := by
      refine ⟨room₅, by rw [rsi₅, wr₅]; exact h.dataIn, by rw [rsi₅, scr₅]; exact h.dataBuf, hn,
        fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, step₅⟩
      · rw [rdi₅, kp_start _ _ hj, rd₅, wr₅]
        have hle := keyOff_le d hj
        exact ⟨_, List.mem_append_left _ h.keyIn, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩
      · rw [rdi₅, kp_start _ _ hj, scr₅]
        exact h.keyBuf.sub_left (Offset.sub_base _ (keyOff_le d hj))
      · rw [rdi₅, kp_start _ _ hj, rsi₅]
        exact h.keyData.sub_left (Offset.sub_base _ (keyOff_le d hj))
    have I : BatchesInv d s₅ n n s₅ := by
      refine ⟨hn1, Nat.le_refl _, ?_, ?_, fun _ _ => rfl, rfl, rfl, rfl, fun b hb => by omega_arith,
        by rw [Nat.sub_self]; exact Frame.refl _ _⟩
      · rw [rdx₅]; exact BitVec.eq_of_toNat_eq (by simp [n])
      · rw [Nat.sub_self, Nat.mul_zero, ofNat_zero_add]
    exact loop_ok d E n s₅ I

end VG.Proof.Seed.PPC64LE
