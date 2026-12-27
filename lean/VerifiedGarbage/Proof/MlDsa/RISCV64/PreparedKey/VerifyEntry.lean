module

-- separate module: it needs none of the kernels `Inst` imports, so it builds in parallel with them
import VerifiedGarbage.Proof.Framework.RISCV64.RegUpd
import VerifiedGarbage.Proof.Framework.RISCV64.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.MlDsa.RISCV64.Pack.Contracts
import VerifiedGarbage.Proof.MlKem.Mem
public import VerifiedGarbage.Proof.MlDsa.RISCV64.Message.Contracts
public import VerifiedGarbage.Proof.MlDsa.RowsContract
public import VerifiedGarbage.Proof.MlDsa.RISCV64.Verify.Lay
public import VerifiedGarbage.Proof.Framework.RISCV64.RelCT
public import VerifiedGarbage.Impl.MlDsa.RISCV64.PreparedKey.Entry
public import VerifiedGarbage.Proof.Framework.RISCV64.Call
public import VerifiedGarbage.Proof.Framework.RISCV64.CallAny
public import VerifiedGarbage.Proof.Framework.RISCV64.Steps
public import VerifiedGarbage.TCB.RISCV64.Target
import VerifiedGarbage.Proof.MlDsa.MatrixKey
import VerifiedGarbage.Proof.MlDsa.RISCV64.KeyGen.Base

/-!
# ML-DSA on RISC-V: the frame and the rows' arguments of the entries

What the entries of the kernels (`Impl/MlDsa/RISCV64/PreparedKey/Entry.lean`)
do around their call: the rows' arguments (`rowArgs_ok`), and the frame of
16 bytes at `sp - 16`, which keeps the return address at `sp - 8` and changes
nothing else (`pushed_frame`, `slot_read`), and which the regions of the
arguments, apart from the stack below the stack pointer, are apart from
(`bytes_pushed`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.RISCV64.PreparedKey

open VG VG.RISCV64 VG.RISCV64.RegUpd
open VG.Impl.MlDsa.RISCV64.PreparedKey
open VG.Impl.MlDsa (KeyForm)
open VG.Spec.MlDsa
open VG.Impl.MlDsa.RISCV64.KeyGen (Arg)
open VG.Spec.Sha3 (bytesAt)

/-- What the rows' arguments leave: `vp` in `cp` and `vl` in `cl`, and the
rest of `s`, but for `t0`. -/
structure ArgsSet (cp cl : Reg) (vp vl : BitVec 64) (s u : State) : Prop where
  vcp : u.gpr cp = vp
  vcl : u.gpr cl = vl
  other : ∀ r, r ≠ cp → r ≠ cl → r ≠ .t0 → u.gpr r = s.gpr r
  mem : u.mem = s.mem
  rd : u.rd = s.rd
  wr : u.wr = s.wr
  sp : u.sp = s.sp

/-- The rows' pointer: where a matrix key whose encoding has `len` bytes has them, and `a0` (no rows) otherwise. -/
def cpVal (s : State) (len : Nat) : KeyForm → BitVec 64
  | .matrix => s.gpr .a0 + BitVec.ofNat 64 (matrixKeyRows len)
  | .encoded => s.gpr .a0

/-- The rows' length, of a key with the flag `f`. -/
def clVal (p : Params) (f : BitVec 64) : BitVec 64 := if f = 0 then 0 else BitVec.ofNat 64 (rowBytes p)

/-- The flag of the key at `a0`. -/
abbrev flagOf (len : Nat) (q : KeyForm) (s : State) : BitVec 64 := keyFlag len q s.mem (s.gpr .a0)

/-- What the proofs use of a parameter set and the length of an encoded key. -/
structure EFacts (p : Params) (len : Nat) : Prop where
  l : len < 2 ^ 31 - 2048
  c : rowBytes p < 2 ^ 31 - 2048
  pos : 0 < rowBytes p

theorem efacts {p : Params} (h : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) : EFacts p p.skLen ∧ EFacts p p.pkLen := by
  rcases h with rfl | rfl | rfl <;> exact ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩⟩

theorem size_eq (p : Params) (len : Nat) : keySize p len .matrix = matrixKeyRows len + rowBytes p := by
  exact MatrixKey.bytes_eq p len

theorem rows_sub (len : Nat) : matrixKeyRows len - len < 2048 ∧ len + (matrixKeyRows len - len) = matrixKeyRows len := by
  unfold matrixKeyRows; omega_using []

/-- The first byte of a flag, 0 or 1. -/
theorem flag_byte {len : Nat} {m : Mem} {key : Addr}
    (h : matrixKeyFlag len m key = 0 ∨ matrixKeyFlag len m key = 1) :
    (m (key + BitVec.ofNat 64 len)).setWidth 64 = matrixKeyFlag len m key := by
  have e : (m (key + BitVec.ofNat 64 len)).setWidth 64 =
      ((matrixKeyFlag len m key).setWidth 8).setWidth 64 := by
    refine congrArg (BitVec.setWidth 64) ?_
    unfold matrixKeyFlag Mem.readW
    rw [show ∀ x : BitVec (8 * (64 / 8)), (x.setWidth 64).setWidth 8 = x.extractLsb' (8 * 0) 8 from
      fun x => by apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, Nat.lt_trans hi (by decide : 8 < 64)]]
    rw [Mem.extractLsb'_read _ _ (by decide : 0 < 64 / 8)]
    simp
  rw [e]
  rcases h with h | h <;> rw [h] <;> decide

theorem rowArgs_ok {p : Params} {cp cl : Reg} (hcp : cp ≠ .a0) (hne : cl ≠ cp) (hct : cl ≠ .t0) (hpt : cp ≠ .t0)
    {len : Nat} (hF : EFacts p len) (q : KeyForm) (s : State)
    (hin : q = .matrix → InRegions (s.rd ++ s.wr) (s.gpr .a0 + BitVec.ofNat 64 len) 1)
    (hf : flagOf len q s = 0 ∨ flagOf len q s = 1) :
    WP isa (.block (rowArgs p cp cl len q)) s (ArgsSet cp cl (cpVal s len q) (clVal p (flagOf len q s)) s) := by
  cases q with
  | matrix =>
    obtain ⟨hr, hr'⟩ := rows_sub len
    rw [rowArgs, WP.block_append_iff, Arg.instrs, WP.block_append_iff]
    refine WP.mono (KeyGen.loadImm_ok cp hF.l s) fun s₁ e₁ => ?_
    subst e₁
    refine Steps.wp_add fun u₁ v₁ => WP.block_nil ?_
    have g₁ : u₁.gpr cp = s.gpr .a0 + BitVec.ofNat 64 len := by
      rw [v₁.gpr, gpr_write_self, gpr_write_of_ne _ _ (Ne.symm hcp), BitVec.add_comm]
    refine Steps.wp_lbu (a := s.gpr .a0 + BitVec.ofNat 64 len) (by decide) (by rw [g₁]; exact BitVec.add_zero _)
      (by rw [v₁.rd, v₁.wr]; exact hin rfl) fun u₂ v₂ => ?_
    refine Steps.wp_addi hr fun u₃ v₃ => ?_
    show WP isa (.block (Impl.MlDsa.RISCV64.Arith.loadImm .t0 (rowBytes p) ++ ([.mul cl cl .t0] : List Instr))) u₃ _
    rw [WP.block_append_iff]
    refine WP.mono (KeyGen.loadImm_ok .t0 hF.c _) fun u₄ e => ?_
    subst e
    refine Steps.WP.cons exec_mul (WP.block_nil ?_)
    have hm : u₁.mem = s.mem := v₁.mem
    refine ⟨?_, ?_, fun r h1 h2 h3 => ?_, ?_, ?_, ?_, ?_⟩
    · rw [gpr_write_of_ne _ _ hne.symm, gpr_write_of_ne _ _ hpt, v₃.gpr, v₂.other _ hne.symm, g₁, BitVec.add_assoc,
        ← BitVec.ofNat_add, hr', cpVal]
    · rw [gpr_write_self, gpr_write_self, gpr_write_of_ne _ _ hct, v₃.other _ hne, v₂.gpr, hm, flag_byte hf]
      rcases hf with h | h
      · rw [show matrixKeyFlag len s.mem (s.gpr .a0) = 0 from h, show flagOf len .matrix s = 0 from h, clVal,
          ite_eq_left rfl]; exact BitVec.zero_mul
      · rw [show matrixKeyFlag len s.mem (s.gpr .a0) = 1 from h, show flagOf len .matrix s = 1 from h, clVal,
          ite_eq_right (by decide)]; exact BitVec.one_mul _
    · rw [gpr_write_of_ne _ _ h2, gpr_write_of_ne _ _ h3, v₃.other _ h1, v₂.other _ h2, v₁.other _ h1,
        gpr_write_of_ne _ _ h1]
    · exact v₃.mem.trans (v₂.mem.trans v₁.mem)
    · exact v₃.rd.trans (v₂.rd.trans v₁.rd)
    · exact v₃.wr.trans (v₂.wr.trans v₁.wr)
    · exact v₃.sp.trans (v₂.sp.trans v₁.sp)
  | encoded =>
    rw [rowArgs]
    exact Steps.wp_mv fun u₁ v₁ => Steps.wp_li (imm := 0) (by decide) fun u₂ v₂ => WP.block_nil
      ⟨by rw [v₂.other _ hne.symm, v₁.gpr]; rfl, by rw [v₂.gpr]; rfl,
        fun r h1 h2 _ => by rw [v₂.other _ h2, v₁.other _ h1],
        by rw [v₂.mem, v₁.mem], by rw [v₂.rd, v₁.rd], by rw [v₂.wr, v₁.wr], by rw [v₂.sp, v₁.sp]⟩

/-- What a block leaks whose only access to memory is one load. -/
theorem trace_load {wd : Width} {t n : Reg} {off : Nat} {B : List Instr} (hB : B.all Pack.noMem = true) :
    ∀ {A : List Instr}, A.all Pack.noMem = true → ∀ {s s' : State} {l : List Leak},
      execBlock isa (A ++ .load wd t n off :: B) s = some (s', l) →
      ∃ s₁, execBlock isa A s = some (s₁, []) ∧ l = (VG.RISCV64.addrs (.load wd t n off) s₁).map Leak.addr
  | [], _, s, s', l, h => by
    simp only [List.nil_append, execBlock] at h
    split at h
    · cases h
    · obtain ⟨⟨s'', t'⟩, h₁, h₂⟩ := Option.map_eq_some_iff.mp h
      cases h₂
      refine ⟨s, rfl, ?_⟩
      rw [Pack.execBlock_noMem hB h₁, List.append_nil]
  | i :: is, hm, s, s', l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hm
    simp only [List.cons_append, execBlock] at h
    split at h
    · cases h
    · rename_i s₂ e₂
      obtain ⟨⟨s'', t'⟩, h₁, h₂⟩ := Option.map_eq_some_iff.mp h
      cases h₂
      obtain ⟨s₁, g₁, g₂⟩ := trace_load hB hm.2 h₁
      refine ⟨s₁, ?_, ?_⟩
      · simp only [execBlock, e₂, g₁, Option.map_some]
        rw [Pack.addrs_noMem hm.1 s]; rfl
      · rw [Pack.addrs_noMem hm.1 s]; exact g₂

/-- A pointer to the flag. -/
theorem ptr_ok {p : Params} {cp : Reg} (hcp : cp ≠ .a0) {len : Nat} (hF : EFacts p len) (x : State) :
    WP isa (.block (Arg.instrs cp (.ptr (.a0, len)))) x fun u => u.gpr cp = x.gpr .a0 + BitVec.ofNat 64 len := by
  rw [Arg.instrs, WP.block_append_iff]
  refine WP.mono (KeyGen.loadImm_ok cp hF.l x) fun s₁ e₁ => ?_
  subst e₁
  refine Steps.wp_add fun u₁ v₁ => WP.block_nil ?_
  rw [v₁.gpr, gpr_write_self, gpr_write_of_ne _ _ (Ne.symm hcp), BitVec.add_comm]

/-- What the rows' arguments leak depends on `a0` alone. -/
theorem rowArgs_trace {p : Params} {cp cl : Reg} (hcp : cp ≠ .a0) {len : Nat} (hF : EFacts p len) (q : KeyForm)
    {x₁ x₂ y₁ y₂ : State} {t₁ t₂ : List Leak} (h : x₁.gpr .a0 = x₂.gpr .a0)
    (f₁ : Exec isa (.block (rowArgs p cp cl len q)) x₁ t₁ y₁)
    (f₂ : Exec isa (.block (rowArgs p cp cl len q)) x₂ t₂ y₂) : t₁ = t₂ := by
  cases q with
  | encoded => exact (Pack.relct_noMem (P := fun _ _ => True) rfl x₁ x₂ t₁ t₂ y₁ y₂ trivial f₁ f₂).1
  | matrix =>
    have key : ∀ {x y : State} {t : List Leak}, Exec isa (.block (rowArgs p cp cl len .matrix)) x t y →
        t = [.addr (x.gpr .a0 + BitVec.ofNat 64 len + BitVec.ofNat 64 0)] := fun {x y t} f => by
      rw [Exec.block_iff, rowArgs] at f
      obtain ⟨s₁, g₁, g₂⟩ := trace_load (by rfl) (by rfl) f
      obtain ⟨_, u, g, a⟩ := ptr_ok hcp hF x
      obtain ⟨-, rfl⟩ := Exec.det (Exec.block_iff.mpr g₁) g
      rw [g₂]
      show [Leak.addr (s₁.gpr cp + BitVec.ofNat 64 0)] = _
      rw [a]
    rw [key f₁, key f₂, h]

/-- The frame's push changes memory only in the frame. -/
theorem pushed_frame (r : Reg) (s : State) : Frame [⟨s.sp - 16, 16⟩] s.mem (pushed r s).mem := by
  refine (Frame.refl _ _).write (List.mem_singleton_self _) _ ?_
  simp only [Region.Contains]
  rw [show s.sp - 16 + 8 - (s.sp - 16) = 8 from by bv_omega]
  decide

/-- The return address, in the frame's slot. -/
theorem slot_read (r : Reg) (s : State) : (pushed r s).mem.read (s.sp - 16 + 8) 8 = s.gpr r :=
  read_write_self _ _ _

/-- The frame lies in the stack below the stack pointer. -/
theorem frame_sub {s : State} {N : Nat} (hN : 16 ≤ N) :
    Region.Sub ⟨s.sp - 16, 16⟩ (below s.sp N) := by
  have e : s.sp - 16 = (s.sp - BitVec.ofNat 64 N) + BitVec.ofNat 64 (N - 16) := by
    have := s.sp.isLt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [show (16 : BitVec 64).toNat = 16 from rfl]
    omega_using [hN]
  rw [e]
  exact Offset.sub_base _ (by omega_using [hN])

/-- The bytes of a region apart from the stack below the stack pointer, after
the push. -/
theorem bytes_pushed {r : Reg} {s : State} {N : Nat} (hN : 16 ≤ N) {R : Region}
    (hR : R.len ≤ 2 ^ 64) (hd : (below s.sp N).Disjoint R) :
    bytesAt (pushed r s).mem R.base R.len = bytesAt s.mem R.base R.len :=
  Proof.MlKem.bytesAt_frame (pushed_frame r s) (fun r' hr' => by
    rw [List.mem_singleton] at hr'; subst hr'
    exact (hd.sub_left (frame_sub hN)).symm) hR

/-! ## The key and its rows -/

theorem disj_of_sub {X Y R : Region} (h : X.len = 0 ∨ Region.Sub X Y) (d : Y.Disjoint R) : X.Disjoint R := by
  rcases h with h | h
  · intro a ha; simp only [Region.Contains, h] at ha; omega
  · exact d.sub_left h

section
variable {p : Params} {len : Nat} (hF : EFacts p len) (q : KeyForm) (s : State)

/-- The kernel's key lies in the entry's key. -/
theorem key_sub (p : Params) (len : Nat) (q : KeyForm) (s : State) :
    Region.Sub ⟨s.gpr .a0, len⟩ ⟨s.gpr .a0, keySize p len q⟩ := by
  have := len_le_size p len q
  have e := Offset.sub_base (s.gpr .a0) (d := 0) (n := len) (k := keySize p len q) (by omega_using [this])
  rwa [BitVec.add_zero] at e

theorem clVal_zero (p : Params) : clVal p 0 = 0 := ite_eq_left rfl

include hF in
theorem clVal_nat {f : BitVec 64} (hf : f ≠ 0) : (clVal p f).toNat = rowBytes p := by
  have := hF.c
  rw [clVal, ite_eq_right hf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_using [this])]

include hF in
/-- The rows at an offset of the entry's key. -/
theorem cache_off : ∃ off, cpVal s len q = s.gpr .a0 + BitVec.ofNat 64 off ∧
    off + (clVal p (flagOf len q s)).toNat ≤ keySize p len q := by
  have := hF.c
  cases q
  · exact ⟨0, by simp [cpVal], by
      rw [show flagOf len .encoded s = 0 from rfl, clVal_zero]; exact Nat.zero_le _⟩
  · refine ⟨matrixKeyRows len, rfl, ?_⟩
    rw [size_eq]
    by_cases hf : flagOf len .matrix s = 0
    · rw [hf, clVal_zero]; exact Nat.le_add_right _ _
    · rw [clVal_nat hF hf]

include hF in
theorem cache_sub : (clVal p (flagOf len q s)).toNat = 0 ∨
    Region.Sub ⟨cpVal s len q, (clVal p (flagOf len q s)).toNat⟩ ⟨s.gpr .a0, keySize p len q⟩ := by
  obtain ⟨off, e, h⟩ := cache_off hF q s
  rw [e]
  exact .inr (Offset.sub_base _ h)

include hF in
theorem cache_fit (hk : (s.gpr .a0).toNat + keySize p len q ≤ 2 ^ 64) :
    (cpVal s len q).toNat + (clVal p (flagOf len q s)).toNat ≤ 2 ^ 64 := by
  obtain ⟨off, e, h⟩ := cache_off hF q s
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  have h₁ := Nat.mod_le ((s.gpr .a0).toNat + off % 2 ^ 64) (2 ^ 64)
  have h₂ := Nat.mod_le off (2 ^ 64)
  omega_using [hk, h, h₁, h₂]

variable {s}

/-- The key's bytes, after the push. -/
theorem key_pushed {N : Nat} (hN : 16 ≤ N) (hk : (s.gpr .a0).toNat + keySize p len q ≤ 2 ^ 64)
    (hd : (below s.sp N).Disjoint ⟨s.gpr .a0, keySize p len q⟩) :
    bytesAt (pushed .ra s).mem (s.gpr .a0) (keySize p len q) = bytesAt s.mem (s.gpr .a0) (keySize p len q) :=
  bytes_pushed (R := ⟨s.gpr .a0, keySize p len q⟩) hN (by simp only; omega_using [hk]) hd

theorem flag_pushed {N : Nat} (hN : 16 ≤ N) (hk : (s.gpr .a0).toNat + keySize p len q ≤ 2 ^ 64)
    (hd : (below s.sp N).Disjoint ⟨s.gpr .a0, keySize p len q⟩) : flagOf len q (pushed .ra s) = flagOf len q s :=
  keyFlag_congr (key_pushed (p := p) q hN hk hd)

/-- What the kernel is given of the rows, after the push. -/
theorem rows_held {N : Nat} (hN : 16 ≤ N) (hk : (s.gpr .a0).toNat + keySize p len q ≤ 2 ^ 64)
    (hd : (below s.sp N).Disjoint ⟨s.gpr .a0, keySize p len q⟩) (hF : EFacts p len) {ρ : List Byte} {ts : List Poly}
    (h : KeyHolds p len ρ ts q s.mem (s.gpr .a0)) :
    RowsHeld p ρ ts (pushed .ra s).mem (cpVal s len q) (clVal p (flagOf len q s)) := by
  by_cases hf : flagOf len q s = 0
  · rw [hf, clVal_zero]; exact .inl rfl
  · refine .inr ⟨clVal_nat hF hf, ?_⟩
    have := (h.congr (key_pushed (p := p) q hN hk hd)).rows (by
      rw [show keyFlag len q (pushed .ra s).mem (s.gpr .a0) = _ from flag_pushed (p := p) q hN hk hd]; exact hf)
    cases q
    · exact absurd rfl hf
    · exact this

/-- The flag of a key that a function takes is 0 or 1. -/
theorem flag_01 {ρ : List Byte} {ts : List Poly} (h : KeyHolds p len ρ ts q s.mem (s.gpr .a0)) :
    flagOf len q s = 0 ∨ flagOf len q s = 1 := by
  cases q
  · exact .inl rfl
  · exact h.imp And.left And.left

/-- The flag's first byte can be read. -/
theorem flag_in {rs : List Region} (hm : ⟨s.gpr .a0, keySize p len q⟩ ∈ rs)
    (hk : (s.gpr .a0).toNat + keySize p len q ≤ 2 ^ 64) :
    q = .matrix → InRegions rs (s.gpr .a0 + BitVec.ofNat 64 len) 1 := fun h => by
  subst h
  have c := flag_contains (p := p) hk
  exact ⟨_, hm, Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 8) _) c⟩

end

section
variable {p : Params} {cp cl : Reg} {len : Nat}

/-- The rows' arguments, in the frame. -/
theorem args_pushed (hcp : cp ≠ .a0) (hne : cl ≠ cp) (hct : cl ≠ .t0) (hpt : cp ≠ .t0) (hF : EFacts p len)
    {q : KeyForm} {s : State} {N : Nat} (hN : 16 ≤ N) (hk : (s.gpr .a0).toNat + keySize p len q ≤ 2 ^ 64)
    (hd : (below s.sp N).Disjoint ⟨s.gpr .a0, keySize p len q⟩) (hm : ⟨s.gpr .a0, keySize p len q⟩ ∈ s.rd)
    (hf : flagOf len q s = 0 ∨ flagOf len q s = 1) :
    WP isa (.block (rowArgs p cp cl len q)) (pushed .ra s)
      (ArgsSet cp cl (cpVal s len q) (clVal p (flagOf len q s)) (pushed .ra s)) := by
  have e := flag_pushed (p := p) q hN hk hd
  have h := rowArgs_ok hcp hne hct hpt hF q (pushed .ra s)
    (flag_in (s := s) (p := p) q (List.mem_append_left _ hm) hk) (by rw [e]; exact hf)
  rw [e] at h
  cases q <;> exact h

/-- The rows' arguments, after the push, from two runs. -/
theorem args_tr (hcp : cp ≠ .a0) (hF : EFacts p len) {q : KeyForm} {P : State → State → Prop} {A : State → State → Prop}
    (hP : ∀ s₁ s₂, P s₁ s₂ → s₁.gpr .a0 = s₂.gpr .a0 ∧
      WP isa (.block (rowArgs p cp cl len q)) (pushed .ra s₁) (A s₁) ∧
      WP isa (.block (rowArgs p cp cl len q)) (pushed .ra s₂) (A s₂)) :
    RelCT isa (fun a b => ∃ s₁ s₂, P s₁ s₂ ∧ a = pushed .ra s₁ ∧ b = pushed .ra s₂)
      (.block (rowArgs p cp cl len q)) fun a b => ∃ s₁ s₂, P s₁ s₂ ∧ A s₁ a ∧ A s₂ b := by
  intro x₁ x₂ t₁ t₂ y₁ y₂ ⟨s₁, s₂, hp, e₁, e₂⟩ f₁ f₂
  subst e₁ e₂
  obtain ⟨e, ⟨_, u₁, g₁, a₁⟩, _, u₂, g₂, a₂⟩ := hP s₁ s₂ hp
  have ht := rowArgs_trace hcp hF q (x₁ := pushed .ra s₁) (x₂ := pushed .ra s₂) e f₁ f₂
  obtain ⟨-, rfl⟩ := Exec.det f₁ g₁
  obtain ⟨-, rfl⟩ := Exec.det f₂ g₂
  exact ⟨ht, s₁, s₂, hp, a₁, a₂⟩

end

/-- A cover of regions by others, each in one of them at an offset. -/
theorem cov_of {rs rs' : List Region}
    (h : ∀ r ∈ rs, ∃ r' ∈ rs', ∃ off, r.base = r'.base + BitVec.ofNat 64 off ∧ off + r.len ≤ r'.len) :
    Covers rs rs' := Covers.of_sub h

/-- The kernel's stack is below the frame. -/
theorem below_sub {sp : Addr} (S : Nat) : Region.Sub (below (sp - 16) S) (below sp (S + 16)) :=
  below_body' sp 16 S

end VG.Proof.MlDsa.RISCV64.PreparedKey

/-!
# ML-DSA on RISC-V: the entries of the verification kernel

`vg_mldsa*_verify` and
`vg_mldsa*_verify_prepared_matrix` (`verifyEntry`, with `cp = a4`, `cl = a5`) call
`vg_mldsa*_verify_with_rows`, verified with `S` bytes of stack
(`Verify/Top.lean`), with an empty cache or with the `k` polynomials after the
encoded key in a prepared key, in a frame of 16 bytes: so they meet
`verifyContract` and `matrixVerifyContract` with `S + 16`
(`verifyEntry_verified`).
-/

namespace VG.Proof.MlDsa.RISCV64.PreparedKey

open VG VG.RISCV64 VG.RISCV64.RegUpd VG.Spec.MlDsa
open VG.Impl.MlDsa.RISCV64.PreparedKey
open VG.Impl.MlDsa (KeyForm verifyWords)
open VG.Impl.MlDsa.RISCV64.KeyGen (Arg)
open VG.Spec.Sha3 (bytesAt)

/-- `verifyEK`'s precondition, by register. -/
structure VEPre (p : Params) (q : KeyForm) (STK : Nat) (s : State) : Prop where
  al : s.sp.toNat % 16 = 0
  stk : STK ≤ s.sp.toNat
  rd : s.rd = [⟨s.gpr .a0, pkBytes p q⟩, ⟨s.gpr .a1, 64⟩, ⟨s.gpr .a2, p.sigLen⟩]
  wr : s.wr = [⟨s.gpr .a3, verifyWords p q * 8⟩]
  d_pc : Region.Disjoint ⟨s.gpr .a0, pkBytes p q⟩ ⟨s.gpr .a3, verifyWords p q * 8⟩
  d_mc : Region.Disjoint ⟨s.gpr .a1, 64⟩ ⟨s.gpr .a3, verifyWords p q * 8⟩
  d_sc : Region.Disjoint ⟨s.gpr .a2, p.sigLen⟩ ⟨s.gpr .a3, verifyWords p q * 8⟩
  b_p : (below s.sp STK).Disjoint ⟨s.gpr .a0, pkBytes p q⟩
  b_m : (below s.sp STK).Disjoint ⟨s.gpr .a1, 64⟩
  b_s : (below s.sp STK).Disjoint ⟨s.gpr .a2, p.sigLen⟩
  b_c : (below s.sp STK).Disjoint ⟨s.gpr .a3, verifyWords p q * 8⟩
  f_p : (s.gpr .a0).toNat + pkBytes p q ≤ 2 ^ 64
  f_m : (s.gpr .a1).toNat + 64 ≤ 2 ^ 64
  f_s : (s.gpr .a2).toNat + p.sigLen ≤ 2 ^ 64
  f_c : (s.gpr .a3).toNat + verifyWords p q * 8 ≤ 2 ^ 64
  kp : PublicHolds p q s.mem (s.gpr .a0)
  al_k : q = .matrix → (s.gpr .a0).toNat % 8 = 0
  al_c : (s.gpr .a3).toNat % 8 = 0

theorem vepre_of {p : Params} {q : KeyForm} {n : Nat} {s : State} (h : (verifyEK p q (n + 1)).pre s) :
    VEPre p q (n + 1) s := by
  cases q
  · simp only [verifyEK] at h
    sig_pre [verifyContract, verifySig, RISCV64.abi, RISCV64.argRegs] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, trivial, nofun, h15⟩
  · simp only [verifyEK] at h
    sig_pre [matrixVerifyContract, matrixVerifySig, RISCV64.abi, RISCV64.argRegs] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, fun _ => h16.1, h16.2⟩

/-- The kernel's precondition, from the facts about its arguments. -/
theorem vwc_pre {p : Params} {q : KeyForm} {stk : Nat} {x : State} {k m g c cp : Addr} {cl : BitVec 64}
    (g0 : x.gpr .a0 = k) (g1 : x.gpr .a1 = m) (g2 : x.gpr .a2 = g) (g3 : x.gpr .a3 = c)
    (g4 : x.gpr .a4 = cp) (g5 : x.gpr .a5 = cl)
    (hrd : x.rd = [⟨k, p.pkLen⟩, ⟨m, 64⟩, ⟨g, p.sigLen⟩, ⟨cp, cl.toNat⟩])
    (hwr : x.wr = [⟨c, verifyWords p q * 8⟩])
    (hsp : stk ≤ x.sp.toNat) (hal : x.sp.toNat % 16 = 0) (alc : c.toNat % 8 = 0)
    (d1 : Region.Disjoint ⟨k, p.pkLen⟩ ⟨c, verifyWords p q * 8⟩) (d2 : Region.Disjoint ⟨m, 64⟩ ⟨c, verifyWords p q * 8⟩)
    (d3 : Region.Disjoint ⟨g, p.sigLen⟩ ⟨c, verifyWords p q * 8⟩)
    (d4 : Region.Disjoint ⟨c, verifyWords p q * 8⟩ ⟨cp, cl.toNat⟩)
    (b1 : (below x.sp stk).Disjoint ⟨k, p.pkLen⟩) (b2 : (below x.sp stk).Disjoint ⟨m, 64⟩)
    (b3 : (below x.sp stk).Disjoint ⟨g, p.sigLen⟩) (b4 : (below x.sp stk).Disjoint ⟨c, verifyWords p q * 8⟩)
    (b5 : (below x.sp stk).Disjoint ⟨cp, cl.toNat⟩)
    (f1 : k.toNat + p.pkLen ≤ 2 ^ 64) (f2 : m.toNat + 64 ≤ 2 ^ 64) (f3 : g.toNat + p.sigLen ≤ 2 ^ 64)
    (f4 : c.toNat + verifyWords p q * 8 ≤ 2 ^ 64) (f5 : cp.toNat + cl.toNat ≤ 2 ^ 64)
    (hc : RowsHeld p (pkDecode p (bytesAt x.mem k p.pkLen)).1 (preparedPublicPolys p (bytesAt x.mem k p.pkLen)) x.mem
      cp cl) (alx : cl = 0 ∨ cp.toNat % 8 = 0) (hcl : q = .matrix → cl ≠ 0) (hcp : q = .matrix → cp ≠ 0) :
    (Verify.rowsContract p stk q).pre x := by
  refine ⟨?_, by rw [g4, g5]; exact alx, by rw [g4]; exact hcp⟩
  sig_pre [verifyWithRowsContract, verifyWithRowsSig, verifySig, RISCV64.abi, RISCV64.argRegs]
  simp only [g0, g1, g2, g3, g4, g5]
  and_intros
  all_goals first
    | with_reducible assumption
    | (rcases stk with _ | n <;> simp only [Sig.conj, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil] <;> and_intros <;> first
        | with_reducible assumption | omega | skip)
    | omega
    | skip
  all_goals assumption

/-- The kernel's regions to read: its key, `μ`, the signature and its rows. -/
abbrev vkRd (p : Params) (q : KeyForm) (s : State) : List Region :=
  [⟨s.gpr .a0, p.pkLen⟩, ⟨s.gpr .a1, 64⟩, ⟨s.gpr .a2, p.sigLen⟩,
    ⟨cpVal s p.pkLen q, (clVal p (flagOf p.pkLen q s)).toNat⟩]

section
variable {p : Params} (hF : EFacts p p.pkLen) {q : KeyForm} {S : Nat} {K : Prog isa}
  (hk : Verify.KernelOk K (Verify.rowsContract p S q)) (hd : sdepth K ≤ S)
include hF hk hd

omit hk hd in
/-- The rows' arguments, in the frame. -/
theorem veargs_ok {s : State} (h : VEPre p q (S + 16) s) :
    WP isa (.block (rowArgs p .a4 .a5 p.pkLen q)) (pushed .ra s)
      (ArgsSet .a4 .a5 (cpVal s p.pkLen q) (clVal p (flagOf p.pkLen q s)) (pushed .ra s)) :=
  args_pushed (by decide) (by decide) (by decide) (by decide) hF (Nat.le_add_left 16 S) h.f_p h.b_p
    (by rw [h.rd]; exact List.mem_cons_self ..) (flag_01 q h.kp)

omit hF hk hd in
/-- The rows given, if any, are aligned: they are at a multiple of 64 in an aligned key. -/
theorem rows_al {s : State} (h : VEPre p q (S + 16) s) :
    clVal p (flagOf p.pkLen q s) = 0 ∨ (cpVal s p.pkLen q).toNat % 8 = 0 := by
  cases q with
  | encoded => exact .inl (clVal_zero p)
  | matrix =>
    refine .inr ?_
    have h8 := h.al_k rfl
    have e : matrixKeyRows p.pkLen = 64 * ((p.pkLen + 8 + 63) / 64) := Nat.mul_comm ..
    show (s.gpr .a0 + BitVec.ofNat 64 (matrixKeyRows p.pkLen)).toNat % 8 = 0
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, e]
    omega_using [h8]

omit hk hd in
/-- A key with a flag has rows, and not at address 0. -/
theorem rows_ne {s : State} (h : VEPre p q (S + 16) s) (hz : q = .matrix → flagOf p.pkLen q s ≠ 0) :
    (q = .matrix → clVal p (flagOf p.pkLen q s) ≠ 0) ∧ (q = .matrix → cpVal s p.pkLen q ≠ 0) := by
  refine ⟨fun e h0 => ?_, fun e h0 => ?_⟩
  · have := clVal_nat hF (hz e)
    rw [h0] at this; exact absurd this (Nat.ne_of_lt hF.pos)
  · subst e
    have hf := h.f_p
    have hs := size_eq p p.pkLen
    have hc := hF.pos
    have hl := (rows_sub p.pkLen).2
    have h1 := congrArg BitVec.toNat h0
    have h2 : 0 < matrixKeyRows p.pkLen := by unfold matrixKeyRows; omega_using []
    simp only [cpVal, BitVec.toNat_add, BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl] at h1
    simp only [pkBytes, hs] at hf
    omega_using [hf, h1, h2, hc]

omit hk hd in
/-- At the kernel's entry: its precondition, and the regions it is given. -/
theorem vkernel_call {s u : State} (h : VEPre p q (S + 16) s)
    (hz : q = .matrix → flagOf p.pkLen q s ≠ 0)
    (hu : ArgsSet .a4 .a5 (cpVal s p.pkLen q) (clVal p (flagOf p.pkLen q s)) (pushed .ra s) u) :
    (Verify.rowsContract p S q).pre (u.callEntry.withRegions (vkRd p q s) s.wr) ∧
      Covers (vkRd p q s ++ s.wr) (u.rd ++ u.wr) ∧ Covers s.wr u.wr := by
  have hstk := h.stk
  have hspl := s.sp.isLt
  have hpk := hF.l
  have spm : (s.sp - 16).toNat = s.sp.toNat - 16 := by
    rw [BitVec.toNat_sub, show (16 : BitVec 64).toNat = 16 from rfl]; omega_using [hstk]
  have gu : ∀ r, r ≠ .a4 → r ≠ .a5 → r ≠ .t0 → u.gpr r = s.gpr r := hu.other
  have g4 : u.gpr .a4 = cpVal s p.pkLen q := hu.vcp
  have g5 : u.gpr .a5 = clVal p (flagOf p.pkLen q s) := hu.vcl
  have usp : u.sp = s.sp - 16 := hu.sp
  have bsub := below_sub (sp := s.sp) S
  have ksub := key_sub p p.pkLen q s
  have csub := cache_sub hF q s
  have gx : ∀ r ∈ [Reg.a0, .a1, .a2, .a3, .a4, .a5],
      (u.callEntry.withRegions (vkRd p q s) s.wr).gpr r = u.gpr r := fun r hr => by
    rw [State.withRegions_gpr, State.callEntry_gpr _ (by revert r; decide)]
  have hpre : (Verify.rowsContract p S q).pre (u.callEntry.withRegions (vkRd p q s) s.wr) := by
    refine vwc_pre (k := s.gpr .a0) (m := s.gpr .a1) (g := s.gpr .a2) (c := s.gpr .a3)
      (cp := cpVal s p.pkLen q) (cl := clVal p (flagOf p.pkLen q s))
      (by rw [gx _ (by simp), gu _ (by decide) (by decide) (by decide)]) (by rw [gx _ (by simp), gu _ (by decide) (by decide) (by decide)])
      (by rw [gx _ (by simp), gu _ (by decide) (by decide) (by decide)]) (by rw [gx _ (by simp), gu _ (by decide) (by decide) (by decide)])
      (by rw [gx _ (by simp), g4]) (by rw [gx _ (by simp), g5]) rfl (by rw [State.withRegions_wr]; exact h.wr)
      (by simp only [State.withRegions_sp, State.callEntry_sp, usp, spm]; omega_using [hstk])
      (by simp only [State.withRegions_sp, State.callEntry_sp, usp, spm]; have := h.al; omega_using [this]) h.al_c
      (h.d_pc.sub_left ksub) h.d_mc h.d_sc (disj_of_sub csub h.d_pc).symm ?_ ?_ ?_ ?_ ?_
      (Nat.le_trans (Nat.add_le_add_left (len_le_size p p.pkLen q) _) h.f_p) h.f_m h.f_s h.f_c (cache_fit hF q s h.f_p) ?_
      (rows_al h) (rows_ne hF h hz).1 (rows_ne hF h hz).2
    all_goals try simp only [State.withRegions_sp, State.callEntry_sp, usp]
    · exact (h.b_p.sub_left bsub).sub_right ksub
    · exact h.b_m.sub_left bsub
    · exact h.b_s.sub_left bsub
    · exact h.b_c.sub_left bsub
    · exact (disj_of_sub csub (h.b_p.sub_left bsub).symm).symm
    · simp only [State.withRegions_mem, State.callEntry_mem, hu.mem]
      have hb := key_pushed (p := p) q (Nat.le_add_left 16 S) h.f_p h.b_p
      rw [encoding_congr hb]
      exact rows_held q (Nat.le_add_left 16 S) h.f_p h.b_p hF h.kp
  have hcov : Covers (vkRd p q s ++ s.wr) (u.rd ++ u.wr) := by
    rw [hu.rd, hu.wr]
    refine cov_of fun r hr => ?_
    simp only [vkRd, List.cons_append, List.nil_append, List.mem_cons, h.wr, List.not_mem_nil, or_false] at hr
    show ∃ r' ∈ s.rd ++ (⟨s.sp - 16, 16⟩ :: s.wr), _
    rw [h.rd, h.wr]
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨s.gpr .a0, pkBytes p q⟩, by simp, 0, by simp, by simp only [Nat.zero_add]; exact len_le_size p p.pkLen q⟩
    · exact ⟨⟨s.gpr .a1, 64⟩, by simp, 0, by simp, by simp⟩
    · exact ⟨⟨s.gpr .a2, p.sigLen⟩, by simp, 0, by simp, by simp⟩
    · obtain ⟨off, e, hl⟩ := cache_off hF q s
      exact ⟨⟨s.gpr .a0, pkBytes p q⟩, by simp, off, e, hl⟩
    · exact ⟨⟨s.gpr .a3, verifyWords p q * 8⟩, by simp, 0, by simp, by simp⟩
  have hcw : Covers s.wr u.wr := by
    rw [hu.wr]
    refine cov_of fun r hr => ⟨r, List.mem_cons_of_mem _ hr, 0, by simp, by simp⟩
  exact ⟨hpre, hcov, hcw⟩

/-- The entry: the kernel's result, in a frame. -/
theorem entryV_wp (name : String) {s : State} (h : VEPre p q (S + 16) s)
    (hz : q = .matrix → flagOf p.pkLen q s ≠ 0) :
    WP isa (entry p name K .a4 .a5 p.pkLen q) s fun s' => RISCV64.abiPreserved s s' ∧
      let v := fun b => verifyMu p b (bytesAt s.mem (s.gpr .a0) p.pkLen) (bytesAt s.mem (s.gpr .a1) 64)
        (bytesAt s.mem (s.gpr .a2) p.sigLen)
      ((s'.gpr .a0).setWidth 32 = 1 ∧ ∃ b, v b = some true) ∨
        ((s'.gpr .a0).setWidth 32 = 0 ∧ v minBounds ≠ some true) := by
  have hstk := h.stk
  have hspl := s.sp.isLt
  have hpk := hF.l
  unfold entry
  refine WP.frame (by omega_using [hstk]) ?_
  refine WP.seq (WP.mono (veargs_ok hF h) fun u hu => ?_)
  obtain ⟨hpre, hcov, hcw⟩ := vkernel_call hF h hz hu
  have gu : ∀ r, r ≠ .a4 → r ≠ .a5 → r ≠ .t0 → u.gpr r = s.gpr r := hu.other
  have usp : u.sp = s.sp - 16 := hu.sp
  have ksub := key_sub p p.pkLen q s
  refine WP.callAny hk.1 hpre hcov hcw (fun s' rd' wr' sp' fr' cs' post' mL _ fl => ?_)
    (by omega_using [hd, hstk])
  have sp₂ : s'.sp = s.sp - 16 := sp'.trans usp
  have hslot : s'.mem.read (s'.sp + 8) 8 = s.gpr .ra := by
    rw [sp₂, show (8 : Addr) = BitVec.ofNat 64 8 from rfl]
    rw [Frame.read fr' (r := ⟨s.sp - 16 + BitVec.ofNat 64 8, 8⟩) (Region.contains_self _ _) (fun r hr => ?_)
      (by decide), hu.mem]
    · exact slot_read .ra s
    · have fs : Region.Sub ⟨s.sp - 16 + BitVec.ofNat 64 8, 8⟩ (below s.sp (S + 16)) :=
        fun x hx => frame_sub (s := s) (N := S + 16) (by omega_using []) x (Offset.sub_base (s.sp - 16) (d := 8) (n := 8)
          (k := 16) (by omega_using []) x hx)
      simp only [List.mem_append, h.wr, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact h.b_c.sub_left fs
      · rw [usp]; exact Offset.disjoint_below _ (by omega_using [hd, hstk])
  refine ⟨⟨fun r hr => ?_, ?_, ?_⟩, ?_⟩
  · show (s'.write .ra _).gpr r = _
    rw [gpr_write_of_ne _ _ (fun e => by subst e; revert hr; decide), cs' r hr,
      gu r (fun e => by subst e; revert hr; decide) (fun e => by subst e; revert hr; decide)
        (fun e => by subst e; revert hr; decide)]
  · show s'.sp + 16 = s.sp
    rw [sp₂]; exact BitVec.sub_add_cancel _ _
  · show (s'.write .ra (s'.mem.read (s'.sp + 8) 8)).gpr .ra = s.gpr .ra
    rw [gpr_write_self, hslot]
  · dsimp only [Verify.rowsContract] at post'
    sig_post [verifyWithRowsContract, verifyWithRowsSig, verifySig, RISCV64.abi, RISCV64.argRegs] at post'
    simp only [hu.mem] at post'
    rw [gu .a0 (by decide) (by decide) (by decide), gu .a1 (by decide) (by decide) (by decide), gu .a2 (by decide) (by decide) (by decide)] at post'
    rw [bytes_pushed (R := ⟨s.gpr .a0, p.pkLen⟩) (by omega_using []) (by simp only; omega_using [hpk]) ((h.b_p.sub_right ksub)),
      bytes_pushed (R := ⟨s.gpr .a1, 64⟩) (by omega_using []) (by simp only; omega_using []) h.b_m,
      bytes_pushed (R := ⟨s.gpr .a2, p.sigLen⟩) (by omega_using []) (by simp only; have := h.f_s; omega_using [this]) h.b_s] at post'
    show _ ∨ _
    simp only [popped, gpr_write_of_ne _ _ (show Reg.a0 ≠ Reg.ra by decide)]
    exact post'

/-- What two runs of an entry agree on: the stack pointer, the leakage and the
arguments. -/
def VEPub (p : Params) (q : KeyForm) (s₁ s₂ : State) : Prop :=
  s₁.sp = s₂.sp ∧ flagOf p.pkLen q s₁ = flagOf p.pkLen q s₂ ∧
    leakBytes (bytesAt s₁.mem (s₁.gpr .a0) p.pkLen ++ bytesAt s₁.mem (s₁.gpr .a1) 64 ++
        bytesAt s₁.mem (s₁.gpr .a2) p.sigLen) =
      leakBytes (bytesAt s₂.mem (s₂.gpr .a0) p.pkLen ++ bytesAt s₂.mem (s₂.gpr .a1) 64 ++
        bytesAt s₂.mem (s₂.gpr .a2) p.sigLen) ∧
    s₁.gpr .a0 = s₂.gpr .a0 ∧ s₁.gpr .a1 = s₂.gpr .a1 ∧ s₁.gpr .a2 = s₂.gpr .a2 ∧ s₁.gpr .a3 = s₂.gpr .a3

/-- Two runs of an entry that call the kernel, and agree on what is public. -/
abbrev VERel (p : Params) (q : KeyForm) (S : Nat) (a b : State) : Prop :=
  VEPre p q (S + 16) a ∧ VEPre p q (S + 16) b ∧ (q = .matrix → flagOf p.pkLen q a ≠ 0) ∧ VEPub p q a b

/-- The state at the kernel's call, from an entry's `s`. -/
abbrev VEArgs (p : Params) (q : KeyForm) (s u : State) : Prop :=
  ArgsSet .a4 .a5 (cpVal s p.pkLen q) (clVal p (flagOf p.pkLen q s)) (pushed .ra s) u

omit hd in
/-- The kernel's call leaks the same in two such runs. -/
theorem entryCall_tr (name : String) :
    RelCT isa (fun a b => ∃ s₁ s₂, VERel p q S s₁ s₂ ∧ VEArgs p q s₁ a ∧ VEArgs p q s₂ b) (.call name K)
      fun _ _ => True := by
  refine RelCT.mono (RelCT.exists_ (P := fun (σ : State) a b => ∃ σ₂,
      VERel p q S σ σ₂ ∧ VEArgs p q σ a ∧ VEArgs p q σ₂ b)
      fun σ => RelCT.call hk.1 hk.2 (vkRd p q σ) σ.wr fun a b ⟨σ₂, ⟨p₁, p₂, z₁, pub⟩, a₁, a₂⟩ => ?_)
    (fun a b ⟨σ₁, σ₂, hp, a₁, a₂⟩ => ⟨σ₁, σ₂, hp, a₁, a₂⟩) fun _ _ h => h
  obtain ⟨psp, pf, pl, q0, q1, q2, q3⟩ := pub
  have eRd : vkRd p q σ₂ = vkRd p q σ := by simp only [vkRd, cpVal, pf, q0, q1, q2]
  have eWr : σ₂.wr = σ.wr := by rw [p₁.wr, p₂.wr, q3]
  obtain ⟨k₁, c₁, w₁⟩ := vkernel_call hF p₁ z₁ a₁
  obtain ⟨k₂, c₂, w₂⟩ := vkernel_call hF p₂ (pf ▸ z₁) a₂
  rw [eRd, eWr] at k₂ c₂
  rw [eWr] at w₂
  refine ⟨k₁, k₂, ?_, c₁, w₁, c₂, w₂⟩
  have gu : ∀ {σ' u : State}, ArgsSet .a4 .a5 (cpVal σ' p.pkLen q) (clVal p (flagOf p.pkLen q σ'))
      (pushed .ra σ') u → ∀ r ∈ [Reg.a0, .a1, .a2, .a3, .a4, .a5],
        u.gpr r = if r = .a4 then cpVal σ' p.pkLen q else if r = .a5 then clVal p (flagOf p.pkLen q σ') else σ'.gpr r := by
    intro σ' u hu r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact hu.vcp
      | exact hu.vcl
      | exact hu.other _ (by decide) (by decide) (by decide)
  have hb : ∀ {σ' u : State} {N : Nat}, VEPre p q N σ' → 16 ≤ N →
      ArgsSet .a4 .a5 (cpVal σ' p.pkLen q) (clVal p (flagOf p.pkLen q σ')) (pushed .ra σ') u →
      bytesAt u.mem (σ'.gpr .a0) p.pkLen ++ bytesAt u.mem (σ'.gpr .a1) 64 ++ bytesAt u.mem (σ'.gpr .a2) p.sigLen =
        bytesAt σ'.mem (σ'.gpr .a0) p.pkLen ++ bytesAt σ'.mem (σ'.gpr .a1) 64 ++
          bytesAt σ'.mem (σ'.gpr .a2) p.sigLen := by
    intro σ' u N hp hN hu
    have := hF.l
    have := hp.f_s
    rw [hu.mem, bytes_pushed (R := ⟨σ'.gpr .a0, p.pkLen⟩) hN (by simp only; omega_arith)
      (hp.b_p.sub_right (key_sub p p.pkLen q σ')),
      bytes_pushed (R := ⟨σ'.gpr .a1, 64⟩) hN (by simp only; omega_using []) hp.b_m,
      bytes_pushed (R := ⟨σ'.gpr .a2, p.sigLen⟩) hN (by simp only; omega_using [this]) hp.b_s]
  dsimp only [Verify.rowsContract]
  sig_pub [verifyWithRowsContract, verifyWithRowsSig, verifySig, RISCV64.abi, RISCV64.argRegs]
  refine ⟨by simp only [a₁.sp, a₂.sp, pushed, psp], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gu a₁ .a0 (by simp), gu a₁ .a1 (by simp), gu a₁ .a2 (by simp), gu a₂ .a0 (by simp), gu a₂ .a1 (by simp),
      gu a₂ .a2 (by simp)]
    simp only [reduceCtorEq, ↓reduceIte]
    rw [hb p₁ (by omega_using []) a₁, hb p₂ (by omega_using []) a₂]
    exact pl
  all_goals rw [gu a₁ _ (by simp), gu a₂ _ (by simp)]
  all_goals simp only [reduceCtorEq, ↓reduceIte, cpVal, pf, q0, q1, q2, q3]

omit hd in
/-- Two runs of the entry whose arguments agree leak the same. -/
theorem entryV_tr (name : String) :
    RelCT isa (VERel p q S) (entry p name K .a4 .a5 p.pkLen q) fun _ _ => True :=
  RelCT.mono (RelCT.frame (P := VERel p q S) (R := fun _ _ => True) (fun _ _ h => h.2.2.2.1)
    (RelCT.seq (args_tr (A := VEArgs p q) (by decide) hF fun _ _ h =>
      ⟨h.2.2.2.2.2.2.1, veargs_ok hF h.1, veargs_ok hF h.2.1⟩) (entryCall_tr hF hk name)))
    (fun _ _ h => h) fun _ _ _ => trivial

end

/-! ## A matrix key without rows -/

/-- What loading the flag of the key keeps, with `v` in `a5`. -/
structure FlagSet (v : BitVec 64) (s u : State) : Prop where
  flag : u.gpr .a5 = v
  other : ∀ r, r ≠ .a4 → r ≠ .a5 → u.gpr r = s.gpr r
  mem : u.mem = s.mem
  rd : u.rd = s.rd
  wr : u.wr = s.wr
  sp : u.sp = s.sp

section
variable {p : Params} {v : BitVec 64} {s u : State}

theorem VEPre.flagSet {q : KeyForm} {N : Nat} (h : VEPre p q N s) (hu : FlagSet v s u) : VEPre p q N u := by
  have e0 := hu.other .a0 (by decide) (by decide)
  have e1 := hu.other .a1 (by decide) (by decide)
  have e2 := hu.other .a2 (by decide) (by decide)
  have e3 := hu.other .a3 (by decide) (by decide)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [e0, e1, e2, e3, hu.mem, hu.rd, hu.wr, hu.sp] <;> with_reducible assumption

theorem FlagSet.flagOf (hu : FlagSet v s u) (len : Nat) (q : KeyForm) : flagOf len q u = PreparedKey.flagOf len q s := by
  simp only [PreparedKey.flagOf, hu.mem, hu.other .a0 (by decide) (by decide)]

theorem flagLoad_ok (hF : EFacts p p.pkLen) {N : Nat} (h : VEPre p .matrix N s) :
    WP isa (.block (flagLoad p.pkLen)) s (FlagSet (PreparedKey.flagOf p.pkLen .matrix s) s) := by
  rw [flagLoad, WP.block_append_iff, Arg.instrs, WP.block_append_iff]
  refine WP.mono (KeyGen.loadImm_ok .a4 hF.l s) fun s₁ e₁ => ?_
  subst e₁
  refine Steps.wp_add fun u₁ v₁ => WP.block_nil ?_
  have g₁ : u₁.gpr .a4 = s.gpr .a0 + BitVec.ofNat 64 p.pkLen := by
    rw [v₁.gpr, gpr_write_self, gpr_write_of_ne _ _ (show Reg.a0 ≠ .a4 by decide), BitVec.add_comm]
  have hm : u₁.mem = s.mem := v₁.mem
  refine Steps.wp_lbu (a := s.gpr .a0 + BitVec.ofNat 64 p.pkLen) (by decide) (by rw [g₁]; exact BitVec.add_zero _)
    (by rw [v₁.rd, v₁.wr]
        exact flag_in (s := s) (p := p) .matrix (List.mem_append_left _ (by
          show _ ∈ s.rd; rw [h.rd]; exact List.mem_cons_self ..)) h.f_p rfl)
    fun u₂ v₂ => WP.block_nil ⟨?_, fun r h4 h5 => ?_, v₂.mem.trans v₁.mem, v₂.rd.trans v₁.rd, v₂.wr.trans v₁.wr,
      v₂.sp.trans v₁.sp⟩
  · rw [v₂.gpr, hm]; exact flag_byte (flag_01 .matrix h.kp)
  · rw [v₂.other _ h5, v₁.other _ h4, gpr_write_of_ne _ _ h4]

/-- Loading the flag leaks its address. -/
theorem flagLoad_tr (hF : EFacts p p.pkLen) {P : State → State → Prop} (hP : ∀ x y, P x y → x.gpr .a0 = y.gpr .a0) :
    RelCT isa P (.block (flagLoad p.pkLen)) fun _ _ => True := by
  have key : ∀ {x y : State} {t : List Leak}, Exec isa (.block (flagLoad p.pkLen)) x t y →
      t = [.addr (x.gpr .a0 + BitVec.ofNat 64 p.pkLen + BitVec.ofNat 64 0)] := fun {x y t} f => by
    rw [Exec.block_iff, flagLoad] at f
    obtain ⟨s₁, g₁, g₂⟩ := trace_load (by rfl) (by rfl) f
    obtain ⟨_, u, g, a⟩ := ptr_ok (cp := .a4) (by decide) hF x
    obtain ⟨-, rfl⟩ := Exec.det (Exec.block_iff.mpr g₁) g
    rw [g₂]
    show [Leak.addr (s₁.gpr .a4 + BitVec.ofNat 64 0)] = _
    rw [a]
  exact fun x y _ _ _ _ h f₁ f₂ => ⟨by rw [key f₁, key f₂, hP x y h], trivial⟩

end

section
variable {p : Params} (hF : EFacts p p.pkLen) {S : Nat} {K : Prog isa}
include hF

/-- The entry: the kernel's result, or 0 for a matrix key without rows. -/
theorem verifyEntry_wp {q : KeyForm} (hk : Verify.KernelOk K (Verify.rowsContract p S q)) (hd : sdepth K ≤ S)
    (name : String) {s : State} (h : VEPre p q (S + 16) s) :
    WP isa (verifyEntry p name K q) s fun s' => RISCV64.abiPreserved s s' ∧
      let v := fun b => verifyMu p b (bytesAt s.mem (s.gpr .a0) p.pkLen) (bytesAt s.mem (s.gpr .a1) 64)
        (bytesAt s.mem (s.gpr .a2) p.sigLen)
      ((s'.gpr .a0).setWidth 32 = 1 ∧ ∃ b, v b = some true) ∨
        ((s'.gpr .a0).setWidth 32 = 0 ∧ v minBounds ≠ some true) := by
  cases q with
  | encoded => exact entryV_wp hF hk hd name h nofun
  | matrix =>
    have pr (r : Reg) (hr : r ∈ preserved) : r ≠ .a4 ∧ r ≠ .a5 ∧ r ≠ .a0 := by
      refine ⟨?_, ?_, ?_⟩ <;> exact fun e => by subst e; revert hr; decide
    refine WP.seq (WP.mono (flagLoad_ok hF h) fun u hu => ?_)
    refine WP.ite _ (Steps.eval_nonzero u .a5) (fun hz => ?_) fun hz => ?_
    · have hz : u.gpr .a5 ≠ 0 := by simpa using hz
      refine WP.mono (entryV_wp hF hk hd name (h.flagSet hu) fun _ => by rw [hu.flagOf, ← hu.flag]; exact hz)
        fun s' ⟨ha, hq⟩ => ⟨⟨fun r hr => (ha.1 r hr).trans (hu.other r (pr r hr).1 (pr r hr).2.1), ha.2.1.trans hu.sp,
          ha.2.2.trans (hu.other .ra (by decide) (by decide))⟩, ?_⟩
      simp only [hu.mem, hu.other .a0 (by decide) (by decide), hu.other .a1 (by decide) (by decide),
        hu.other .a2 (by decide) (by decide)] at hq
      exact hq
    · have hz : u.gpr .a5 = 0 := by simpa using hz
      refine Steps.wp_li (imm := 0) (by decide) fun u₂ v₂ => WP.block_nil
        ⟨⟨fun r hr => (v₂.other r (pr r hr).2.2).trans (hu.other r (pr r hr).1 (pr r hr).2.1), v₂.sp.trans hu.sp,
          (v₂.other .ra (by decide)).trans (hu.other .ra (by decide) (by decide))⟩,
          .inr ⟨by rw [v₂.gpr]; rfl, Proof.MlDsa.Verify.verifyMu_ne_flag h.kp (hu.flag.symm.trans hz)⟩⟩

/-- Two runs of the entry whose arguments agree leak the same. -/
theorem verifyEntry_ct {q : KeyForm} (hk : Verify.KernelOk K (Verify.rowsContract p S q)) (name : String) :
    ConstantTime isa (VEPre p q (S + 16)) (VEPub p q) (verifyEntry p name K q) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂
  cases q with
  | encoded => exact (entryV_tr hF hk name _ _ _ _ _ _ ⟨h₁, h₂, nofun, hpub⟩ e₁ e₂).1
  | matrix =>
    refine (RelCT.seq (P := fun x y => VEPre p .matrix (S + 16) x ∧ VEPre p .matrix (S + 16) y ∧ VEPub p .matrix x y)
      (RelCT.wpDep (F := fun x x' : State => FlagSet (PreparedKey.flagOf p.pkLen .matrix x) x x')
        (flagLoad_tr hF fun x y ⟨_, _, c⟩ => c.2.2.2.1) fun x y ⟨a, b, _⟩ => ⟨flagLoad_ok hF a, flagLoad_ok hF b⟩)
      (RelCT.ite (fun x' y' ⟨_, x, y, ⟨_, _, c⟩, ex, ey⟩ => by
          rw [Steps.eval_nonzero, Steps.eval_nonzero, ex.flag, ey.flag, c.2.1])
        (RelCT.mono (entryV_tr hF hk name) (fun x' y' ⟨⟨_, x, y, ⟨a, b, c⟩, ex, ey⟩, hz⟩ => ?_) fun _ _ h => h)
        (Pack.relct_noMem rfl)) s₁ s₂ t₁ t₂ s₁' s₂' ⟨h₁, h₂, hpub⟩ e₁ e₂).1
    rw [Steps.eval_nonzero] at hz
    have hz : x'.gpr .a5 ≠ 0 := by simpa using hz
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := c
    refine ⟨a.flagSet ex, b.flagSet ey, fun _ => by rw [ex.flagOf, ← ex.flag]; exact hz, ?_⟩
    refine ⟨by rw [ex.sp, ey.sp, c1], by rw [ex.flagOf, ey.flagOf, c2], ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [ex.mem, ey.mem, ex.other .a0 (by decide) (by decide), ex.other .a1 (by decide) (by decide),
        ex.other .a2 (by decide) (by decide), ex.other .a3 (by decide) (by decide),
        ey.other .a0 (by decide) (by decide), ey.other .a1 (by decide) (by decide),
        ey.other .a2 (by decide) (by decide), ey.other .a3 (by decide) (by decide)] <;> with_reducible assumption

end

theorem vepub_of {p : Params} {q : KeyForm} {stk : Nat} {s₁ s₂ : State} (h : (verifyEK p q stk).pub s₁ s₂) :
    VEPub p q s₁ s₂ := by
  cases q
  · simp only [verifyEK] at h
    sig_pub [verifyContract, verifySig, RISCV64.abi, RISCV64.argRegs] at h
    exact ⟨h.1, rfl, h.2⟩
  · simp only [verifyEK] at h
    sig_pub [matrixVerifyContract, matrixVerifySig, RISCV64.abi, RISCV64.argRegs] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨hf, hl⟩ := matrixLeak_inj h2
    exact ⟨h1, hf, hl, h3⟩

/-- `vg_mldsa*_verify` and `vg_mldsa*_verify_prepared_matrix`, calling the kernel
`K` verified with `S` bytes of stack, meet their contracts with `S + 16`. -/
theorem verifyEntry_verified {p : Params} (hp3 : p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87) {S : Nat} {K : Prog isa}
    (q : KeyForm) (hk : Verify.KernelOk K (Verify.rowsContract p S q)) (hd : sdepth K ≤ S) (name : String)
    (hsat : ∃ s, (verifyEK p q (S + 16)).pre s) :
    Verified RISCV64.target (verifyEntry p name K q) (verifyEK p q (S + 16)) := by
  have hF := (efacts hp3).2
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hpub e₁ e₂ =>
    verifyEntry_ct hF hk name s₁ s₂ t₁ t₂ s₁' s₂' (vepre_of h₁) (vepre_of h₂) (vepub_of hpub) e₁ e₂, hsat⟩
  obtain ⟨t, s', e, ha, ho⟩ := verifyEntry_wp hF hk hd name (vepre_of hs)
  refine ⟨t, s', e, ha, ?_⟩
  cases q
  · simp only [verifyEK]
    sig_post [verifyContract, verifySig, RISCV64.abi, RISCV64.argRegs]
    exact ho
  · simp only [verifyEK]
    sig_post [matrixVerifyContract, matrixVerifySig, RISCV64.abi, RISCV64.argRegs]
    exact ho

end VG.Proof.MlDsa.RISCV64.PreparedKey
