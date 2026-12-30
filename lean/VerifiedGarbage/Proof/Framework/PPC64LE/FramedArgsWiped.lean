module

public import VerifiedGarbage.Impl.Frame.PPC64LE.ArgsWiped
public import VerifiedGarbage.Proof.Framework.PPC64LE.FramedArgs
public import VerifiedGarbage.Proof.Framework.PPC64LE.ScrubShared
import VerifiedGarbage.Proof.Framework.PPC64LE.Exec
import VerifiedGarbage.Proof.Framework.PPC64LE.Inline
import VerifiedGarbage.Proof.Framework.Covers
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.PPC64LE.FramedScrub

/-!
# A frame record and arguments on the stack that are not all public doublewords (64-bit little-endian PowerPC)

`sharedArgsWipedScrubbedAll`: `sharedArgsScrubbedAll` for `framedArgsWiped`,
which needs no `stackPub`. The code runs from `argStateW`, `argState` with
`r11` cleared. Its runs are those of `framedArgs` (`Proof/Framework/PPC64LE/FramedArgs.lean`)
with the wipe after the code. For the residue, the caller's arguments on the
stack, which two runs need not agree on (the high half of a 32-bit
argument's doubleword), are in no region of the code's state: the code's
second run is moved to a memory that has the first run's bytes there
(`Exec.above`), which its contract does not read.
-/

@[expose] public section

namespace VG.PPC64LE

open VG.Impl.Frame.PPC64LE VG.PPC64LE.Scrub

/-! ## The wipe -/

/-- `m` with the `n` bytes at `p` zero. -/
def zeroed (p : Addr) (n : Nat) (m : Mem) : Mem := fun x => if (x - p).toNat < n then 0 else m x

/-- The addresses the wipe stores to, in the frame at `q`. -/
def wipeLeak (q : Addr) : Nat → List Leak
  | 0 => []
  | i + 1 => wipeLeak q i ++ [.addr (q + BitVec.ofNat 64 (96 + 8 * i))]

theorem zeroed_zero (p : Addr) (m : Mem) : zeroed p 0 m = m := funext fun _ => ite_eq_right (Nat.not_lt_zero _)

theorem zeroed_step {p : Addr} {i : Nat} {m : Mem} (hp : p.toNat + 8 * (i + 1) ≤ 2 ^ 64) :
    (zeroed p (8 * i) m).writeW (p + BitVec.ofNat 64 (8 * i)) (0 : BitVec 64) = zeroed p (8 * (i + 1)) m := by
  have hlt := p.isLt
  have hqn : (p + BitVec.ofNat 64 (8 * i)).toNat = p.toNat + 8 * i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * i) (by omega_using [hp, hlt]),
      Nat.mod_eq_of_lt (by omega_using [hp])]
  funext x
  have h₁ := sub_lt_iff (x := x) (p := p + BitVec.ofNat 64 (8 * i)) (n := 8) (by omega_using [hp, hqn])
  have h₂ := sub_lt_iff (x := x) (p := p) (n := 8 * i) (by omega_using [hp])
  have h₃ := sub_lt_iff (x := x) (p := p) (n := 8 * (i + 1)) (by omega_using [hp])
  show (zeroed p (8 * i) m).write _ 8 ((0 : BitVec 64).setWidth (8 * 8)) x = _
  simp only [Mem.write, zeroed]
  by_cases c₁ : (x - (p + BitVec.ofNat 64 (8 * i))).toNat < 8
  · have c₃ : (x - p).toNat < 8 * (i + 1) := h₃.mpr (by have := h₁.mp c₁; omega_using [this, hqn])
    simp only [c₁, c₃, ite_true]
    simp
  · by_cases c₂ : (x - p).toNat < 8 * i
    · have c₃ : (x - p).toNat < 8 * (i + 1) := by omega_using [c₂]
      simp only [c₁, c₂, c₃, ite_true, ite_false]
    · have c₃ : ¬ (x - p).toNat < 8 * (i + 1) := fun c₃ => by
        have h₃ := h₃.mp c₃
        have h₁ := mt h₁.mpr c₁
        have h₂ := mt h₂.mpr c₂
        omega_using [h₁, h₂, h₃, hqn]
      simp only [c₁, c₂, c₃, ite_false]

theorem wipeArgs_run {k b : Nat} {q : Addr} {σ : State} (hb : 96 + 8 * k ≤ b) (hk : k < 120)
    (hq : q.toNat + b ≤ 2 ^ 64) (h11 : σ.gpr .r11 = 0) (h12 : σ.gpr .r12 = q)
    (hwr : (⟨q + 32, b - 32⟩ : Region) ∈ σ.wr) :
    ∀ i ≤ k, execBlock isa (wipeArgs i) σ = some ({ σ with mem := zeroed (argAt q) (8 * i) σ.mem }, wipeLeak q i)
  | 0, _ => by
    simp only [wipeArgs, execBlock, wipeLeak, Nat.mul_zero, zeroed_zero]
  | i + 1, hi => by
    have hlt := q.isLt
    rw [wipeArgs, execBlock_append, wipeArgs_run hb hk hq h11 h12 hwr i (Nat.le_of_succ_le hi), Option.bind_some]
    have hin : InRegions ({ σ with mem := zeroed (argAt q) (8 * i) σ.mem } : State).wr
        ((({ σ with mem := zeroed (argAt q) (8 * i) σ.mem } : State)).gpr .r12 + BitVec.ofNat 64 (96 + 8 * i)) 8 := by
      refine ⟨_, hwr, ?_⟩
      simp only [Region.Contains, h12]
      rw [show q + BitVec.ofNat 64 (96 + 8 * i) - (q + 32) = BitVec.ofNat 64 (64 + 8 * i) by
          rw [BitVec.ofNat_add (64 : Nat), BitVec.ofNat_add (96 : Nat)]; bv_omega, BitVec.toNat_ofNat]
      omega_using [hb, hi, hk]
    have hs' := exec_store_d (s := { σ with mem := zeroed (argAt q) (8 * i) σ.mem }) (t := .r11) (n := .r12)
      (off := 96 + 8 * i) (by decide) ⟨by omega_using [hk, hi], by omega_using []⟩ hin
    simp only [execBlock, hs']
    simp only [h11, h12]
    have ha : q + BitVec.ofNat 64 (96 + 8 * i) = argAt q + BitVec.ofNat 64 (8 * i) := by
      simp only [argAt]; rw [BitVec.ofNat_add 96 (8 * i), BitVec.add_assoc]
    rw [ha, zeroed_step (by simp only [argAt, BitVec.toNat_add, BitVec.toNat_ofNat]; omega_using [hq, hb, hi, hlt])]
    simp only [addrs, wipeLeak, Option.map_some, List.append_nil, h12, List.map_cons, List.map_nil]

/-! ## The run -/

/-- The state `framedArgsWiped k` runs its code from, called from `s`: `argState k s`, with `r11` clear. -/
def argStateW (k : Nat) (s : State) : State :=
  moved (argSp k) k 0 s.lr (s.ovm (argCopy (argSp k) k s))

/-- The state the frame of the copies closes in, when its code ends in `u` with the memory `m`: the wipe's
registers, and the copies overwritten with zeros. -/
def argClosedW (k : Nat) (s u : State) (m : Mem) : State :=
  argClosed k s ((u.write .r12 (u.sp + BitVec.ofNat 64 0)).write .r11 (BitVec.ofNat 64 0)) (zeroed (argAt u.sp) (8 * k) m)

/-- `framedArgsWiped k`'s trace, around its code's `t`. -/
abbrev argLeakW (k : Nat) (s : State) (t : List Leak) : List Leak :=
  (addrs .pushLr s).map .addr ++ ((addrs (.alloc (argBytes k)) (inner s)).map .addr ++
    ((copyLeak (argAt s.sp) (argSp k) k ++ []) ++ t ++ wipeLeak (s.sp - BitVec.ofNat 64 (argSp k)) k) ++ []) ++ []

/-- A run of `c` from `argStateW k s` is a run of `framedArgsWiped k c` from `s`. -/
theorem framedArgsW_run {c : Prog isa} {k : Nat} {s u : State} {t : List Leak} (h0 : 0 < k) (hk : k < 120)
    (hdep : 56 + argBytes k + c.ppc64leDepth ≤ s.sp.toNat) (hw : s.sp.toNat + 96 + 8 * k ≤ 2 ^ 64)
    (hrd : s.rd.getLast? = some ⟨argAt s.sp, 8 * k⟩)
    (hd : ∀ r ∈ s.rd ++ s.wr, ∀ x, Saved s x → ¬ r.Contains x 1)
    (hbl : ∀ r ∈ s.rd ++ s.wr, ∀ x, (below s.sp (argSp k)).Contains x 1 → ¬ r.Contains x 1)
    (he : Exec isa c (argStateW k s) t u) :
    ∃ m' m, Exec isa (framedArgsWiped k c) s (argLeakW k s t)
        (framedEnd s (argClosedW k s u m') (lose m (s.sp - 32) 32 (argClosedW k s u m').unknowns)) ∧
      (∀ x, ¬ ChainX k s x → m' x = u.mem x) ∧
      (∀ x, ChainX k s x → m' x = (ov (argCopy (argSp k) k s) ((s.mem.write (s.sp - BitVec.ofNat 64 (argSp k)) 8
        (s.sp - 32)))) x) ∧
      ∀ x, m x = if Saved s x then withRecord s x else (argClosedW k s u m').mem x := by
  have hb := argBytes_ge k
  have hlt := s.sp.isLt
  have hS : argSp k = argBytes k + 32 := rfl
  have hsp : argSp k ≤ s.sp.toNat := by omega_using [hdep, hS]
  have hfs := frameSteps_argBytes hk
  have hmem : (⟨argAt s.sp, 8 * k⟩ : Region) ∈ s.rd := List.mem_of_getLast? hrd
  have hcsp : (inner s).sp - BitVec.ofNat 64 (argBytes k) = s.sp - BitVec.ofNat 64 (argSp k) :=
    fa_sub_sub s.sp (argBytes k)
  obtain ⟨M₀, hM₀⟩ : ∃ m : Mem, m = s.mem.write (s.sp - BitVec.ofNat 64 (argSp k)) 8 (s.sp - 32) := ⟨_, rfl⟩
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ : State, σ = { inner s with
      sp := s.sp - BitVec.ofNat 64 (argSp k), mem := M₀,
      wr := ⟨s.sp - BitVec.ofNat 64 (argSp k) + 32, argBytes k - 32⟩ :: s.wr } := ⟨_, rfl⟩
  have hisp : (inner s).sp.toNat = s.sp.toNat - 32 := toNat_sub_ofNat' (by omega_using [hsp, hS])
  have hpush : isa.push (.alloc (argBytes k)) (inner s) = some σ₀ := by
    have hc : 32 < argBytes k ∧ argBytes k ≤ frameMax ∧ argBytes k % 16 = 0 ∧ argBytes k ≤ (inner s).sp.toNat :=
      ⟨by omega_using [hb], by rw [frameMax]; omega_using [hb, hk], hb.2.1, by rw [hisp]; omega_using [hsp, hS]⟩
    simp only [isa, push, hc, and_self, ite_true, hfs, chainStores, hcsp, hσ₀, hM₀]
    rfl
  obtain ⟨σ, hσ⟩ : ∃ σ : State, σ = σ₀.write .r12 (σ₀.sp + BitVec.ofNat 64 0) := ⟨_, rfl⟩
  have hσsp : σ.sp = s.sp - BitVec.ofNat 64 (argBytes k + 32) := by rw [hσ, hσ₀]; rfl
  have hσmem : σ.mem = M₀ := by rw [hσ, hσ₀]; rfl
  have hM₀s : ∀ x, ¬ ChainX k s x → M₀ x = s.mem x := fun x hx => by rw [hM₀]; exact Mem.write_apply hx
  have hcopy := copy_run hb hk (by omega_using [hsp, hS]) hw (σ := σ) hσsp
    (by rw [hσ]; simp only [State.write, ite_true, BitVec.add_zero])
    (fun x hx => by
      rw [hσmem]; refine hM₀s x fun hc => ?_
      have hc : (x - (s.sp - BitVec.ofNat 64 (argSp k))).toNat < 8 := hc
      have h := (sub_lt_iff (x := x) (p := s.sp - BitVec.ofNat 64 (argSp k)) (n := 8)
        (by rw [toNat_sub_ofNat' hsp]; omega_using [hsp, hlt, hS, hb])).mp hc
      rw [toNat_sub_ofNat' hsp] at h
      omega_using [h, hx, hb, hS, hsp])
    (by rw [hσ, hσ₀]; exact hmem) (by rw [hσ, hσ₀]; exact List.mem_cons_self ..) k (Nat.le_refl _)
  have hblk : Exec isa (.block (.addSp .r12 0 :: copyArgs (argBytes k) k ++ [.li .r11 0])) σ₀
      (copyLeak (argAt s.sp) (argSp k) k ++ []) ((copied (argSp k) k s σ).write .r11 (BitVec.ofNat 64 0)) := by
    refine .block ?_
    simp only [List.cons_append, execBlock, isa, exec, show (0 : Nat) < 2 ^ 15 by decide, ite_true, ← hσ]
    rw [execBlock_append, hcopy]
    rfl
  -- The state the code runs in.
  obtain ⟨M, hM⟩ : ∃ m : Mem, m = ov (argCopy (argSp k) k s) M₀ := ⟨_, rfl⟩
  have hst : (copied (argSp k) k s σ).write .r11 (BitVec.ofNat 64 0) =
      ((argStateW k s).withMem M).withRegions s.rd σ₀.wr := by
    rw [hσ, hσ₀, hM]
    simp only [copied, argStateW, moved, State.withMem, State.withRegions, State.ovm, inner, State.write, h0, and_true,
      BitVec.add_zero]
    congr 1
    funext r
    by_cases h : r = .r11 <;> simp only [h, ite_true, ite_false] <;> rfl
  -- The code runs the same with the back chain.
  have hcx := fun {x} => chainX_iff (k := k) (s := s) hsp (x := x)
  have hapart : ∀ x, ChainX k s x →
      ¬ (⟨argAt (s.sp - BitVec.ofNat 64 (argSp k)), 8 * k⟩ : Region).Contains x 1 := by
    intro x hx ha
    have hx := hcx.mp hx
    have hq := argAt_sub_toNat (p := s.sp) (d := argSp k) (by omega_using [hb, hS]) hsp
    have ha' := (sub_lt_iff (x := x) (p := argAt (s.sp - BitVec.ofNat 64 (argSp k))) (n := 8 * k)
      (by rw [hq]; omega_using [hb, hS, hsp, hlt, hw])).mp (by simp only [Region.Contains] at ha; omega_using [ha])
    omega_using [ha', hx, hq]
  have hA : Above (ChainX k s) 0 (argStateW k s) := by
    refine ⟨fun r hr x hx hX => ?_, fun x hX => .inl ?_, fun x hX hc => ?_⟩
    · have hr' : r ∈ (s.rd.dropLast ++ [⟨argAt (s.sp - BitVec.ofNat 64 (argSp k)), 8 * k⟩]) ++ s.wr := by
        rw [← relocArgs_zero]; exact hr
      rcases List.mem_append.mp hr' with hr' | hr'
      · rcases List.mem_append.mp hr' with hr' | hr'
        · refine hbl r (List.mem_append_left _ (List.dropLast_subset _ hr')) x ?_ hx
          have := hcx.mp hX
          simp only [Region.Contains]
          have h := (sub_lt_iff (x := x) (p := s.sp - BitVec.ofNat 64 (argSp k)) (n := argSp k)
            (by rw [toNat_sub_ofNat' hsp]; omega_using [hsp, hlt])).mpr
            (by rw [toNat_sub_ofNat' hsp]; omega_using [this, hb, hS, hsp])
          omega_using [h]
        · rw [List.mem_singleton.mp hr'] at hx
          exact hapart x hX hx
      · refine hbl r (List.mem_append_right _ hr') x ?_ hx
        have := hcx.mp hX
        have h := (sub_lt_iff (x := x) (p := s.sp - BitVec.ofNat 64 (argSp k)) (n := argSp k)
          (by rw [toNat_sub_ofNat' hsp]; omega_using [hsp, hlt])).mpr
          (by rw [toNat_sub_ofNat' hsp]; omega_using [this, hb, hS, hsp])
        simp only [Region.Contains]; omega_using [h]
    · have := hcx.mp hX
      show (s.sp - BitVec.ofNat 64 (argSp k)).toNat ≤ x.toNat
      rw [toNat_sub_ofNat' hsp]; exact this.1
    · have := hcx.mp hX
      have hc : (x - ((s.sp - BitVec.ofNat 64 (argSp k)) + 16)).toNat < 8 := by
        have h := hc; simp only [Region.Contains] at h; exact Nat.lt_of_succ_le h
      have hp := toNat_sub_ofNat' hsp
      have h16 : (16 : Addr).toNat = 16 := rfl
      have hpt : ((s.sp - BitVec.ofNat 64 (argSp k)) + 16).toNat = s.sp.toNat - argSp k + 16 := by
        rw [BitVec.toNat_add, hp, h16]; omega_using [hsp, hlt, hb, hS]
      have h16' := (sub_lt_iff (x := x) (p := (s.sp - BitVec.ofNat 64 (argSp k)) + 16) (n := 8)
        (by rw [hpt]; omega_using [hsp, hlt, hb, hS])).mp hc
      rw [hpt] at h16'
      omega_using [h16', this]
  have hL : 0 + c.ppc64leDepth ≤ (argStateW k s).sp.toNat := by
    show _ ≤ (s.sp - BitVec.ofNat 64 (argSp k)).toNat
    rw [toNat_sub_ofNat' hsp]; omega_using [hdep, hS]
  have hagr : AgreeOff (ChainX k s) (argStateW k s).mem M := fun x hx => by
    show ov _ s.mem x = M x
    rw [hM]; simp only [ov]; rw [hM₀s x hx]
  obtain ⟨m', e₁, a₁, -⟩ := Exec.above he hA hL hagr
  have k₁ : ∀ x, ChainX k s x → m' x = M x :=
    (Exec.above e₁ (hA.congr rfl rfl rfl) hL (m := M) fun _ _ => rfl).choose_spec.2.2
  -- With the permissions of the frame.
  have hwid := Exec.widen e₁ (rd := s.rd) (wr := σ₀.wr) (fun a n ⟨r, hr, hc⟩ => by
      have hr' : r ∈ (s.rd.dropLast ++ [⟨argAt (s.sp - BitVec.ofNat 64 (argSp k)), 8 * k⟩]) ++ s.wr := by
        rw [← relocArgs_zero]; exact hr
      rcases List.mem_append.mp hr' with hr' | hr'
      · rcases List.mem_append.mp hr' with hr' | hr'
        · exact ⟨r, List.mem_append_left _ (List.dropLast_subset _ hr'), hc⟩
        · rw [List.mem_singleton.mp hr'] at hc
          refine ⟨_, List.mem_append_right _ (by rw [hσ₀]; exact List.mem_cons_self ..), ?_⟩
          simp only [Region.Contains] at hc ⊢
          rw [fa_sub_shift, BitVec.toNat_add, BitVec.toNat_ofNat]
          have := (a - (s.sp - BitVec.ofNat 64 (argSp k) + BitVec.ofNat 64 96)).isLt
          have hc' : (a - argAt (s.sp - BitVec.ofNat 64 (argSp k))).toNat + n ≤ 8 * k := hc
          simp only [argAt] at hc'
          rw [Nat.mod_eq_of_lt (by omega_using [hc', hk])]
          omega_using [hc', hb]
      · exact ⟨r, List.mem_append_right _ (by rw [hσ₀]; exact List.mem_cons_of_mem _ hr'), hc⟩)
    (fun a n ⟨r, hr, hc⟩ => ⟨r, by rw [hσ₀]; exact List.mem_cons_of_mem _ hr, hc⟩)
  rw [← hst] at hwid
  obtain ⟨-, -, hus⟩ := Exec.rdwr he
  have hus' : u.sp = s.sp - BitVec.ofNat 64 (argSp k) := hus
  -- The wipe.
  obtain ⟨W, hW⟩ : ∃ W : State, W = (((u.withMem m').withRegions s.rd σ₀.wr).write .r12
      (((u.withMem m').withRegions s.rd σ₀.wr).sp + BitVec.ofNat 64 0)).write .r11 (BitVec.ofNat 64 0) := ⟨_, rfl⟩
  have hWsp : W.sp = u.sp := by rw [hW]; rfl
  have hWwr : W.wr = σ₀.wr := by rw [hW]; rfl
  have hWmem : W.mem = m' := by rw [hW]; rfl
  have hwr0 : (⟨u.sp + 32, argBytes k - 32⟩ : Region) ∈ W.wr := by
    rw [hWwr, hσ₀, hus']; exact List.mem_cons_self ..
  have hwp := wipeArgs_run (b := argBytes k) (q := u.sp) (σ := W) hb.1 hk
    (by rw [hus', toNat_sub_ofNat' hsp]; omega_using [hsp, hS, hlt]) (by rw [hW]; rfl)
    (by rw [hW]; simp only [State.write, State.withRegions, State.withMem, reduceCtorEq, ite_true, ite_false,
      BitVec.add_zero]) hwr0 k (Nat.le_refl _)
  have hwblk : Exec isa (.block (.addSp .r12 0 :: .li .r11 0 :: wipeArgs k)) ((u.withMem m').withRegions s.rd σ₀.wr)
      (wipeLeak u.sp k) { W with mem := zeroed (argAt u.sp) (8 * k) W.mem } := by
    refine .block ?_
    simp only [execBlock, isa, exec, show (0 : Nat) < 2 ^ 15 by decide, ite_true]
    rw [← hW, hwp]
    rfl
  have hpop : isa.pop (.free (argBytes k)) σ₀ { W with mem := zeroed (argAt u.sp) (8 * k) W.mem } =
      some (argClosedW k s u m') := by
    have hc : 32 < argBytes k ∧ argBytes k ≤ frameMax ∧ argBytes k % 16 = 0 :=
      ⟨by omega_using [hb], by rw [frameMax]; omega_using [hb, hk], hb.2.1⟩
    rw [hW, hσ₀]
    simp only [isa, pop, hc, State.write, State.withRegions, State.withMem, hus', List.head?_cons, List.tail_cons,
      and_self, ite_true, argClosedW, argClosed]
  have hin : Exec isa (.frame (.alloc (argBytes k))
      (.seq (.seq (.block (.addSp .r12 0 :: copyArgs (argBytes k) k ++ [.li .r11 0])) c)
        (.block (.addSp .r12 0 :: .li .r11 0 :: wipeArgs k)))
      (.free (argBytes k))) (inner s)
      ((addrs (.alloc (argBytes k)) (inner s)).map .addr ++
        ((copyLeak (argAt s.sp) (argSp k) k ++ []) ++ t ++ wipeLeak u.sp k) ++ [])
      (argClosedW k s u m') :=
    Exec.frame hpush (Exec.seq (Exec.seq hblk hwid) hwblk) hpop
  have hdep' : 56 + (Code.frame (.alloc (argBytes k))
      (.seq (.seq (.block (.addSp .r12 0 :: copyArgs (argBytes k) k ++ [.li .r11 0])) c)
        (.block (.addSp .r12 0 :: .li .r11 0 :: wipeArgs k)))
      (.free (argBytes k)) : Prog isa).ppc64leDepth ≤ s.sp.toNat := by
    simp only [Code.ppc64leDepth, frameBytes, Nat.zero_max, Nat.max_zero]; omega_using [hdep]
  obtain ⟨m, e, hm⟩ := framed_run hdep' hd hin
  refine ⟨m', m, ?_, fun x hx => (a₁ x hx).symm, fun x hx => (k₁ x hx).trans (by rw [hM, hM₀]), hm⟩
  rw [hus'] at e
  exact e


/-! ## Memory outside the regions -/

/-- `α` changes no byte of a region of `s`. -/
def Off (s : State) (α : Ghost) : Prop := ∀ x, α x ≠ none → ∀ r ∈ s.rd ++ s.wr, ¬ r.Contains x 1

section
variable {sig : Sig} {pre : Curry (sig.words abi.ptrBits) (Mem → Prop)} {post : sig.Post abi.ptrBits} {wa : Bool}
  {n : Nat} {leak : Option (Curry (sig.words abi.ptrBits) (Mem → List Nat))}

theorem Off.none {s : State} {α : Ghost} (h : Off s α) {r : Region} (hr : r ∈ s.rd ++ s.wr) {x : Addr}
    (hx : r.Contains x 1) : α x = none :=
  Decidable.byContradiction fun hn => h x hn r hr hx

/-- The arguments of a state that meets a contract are the same where `α` changes no byte of its regions. -/
theorem off_args {ws : List Nat} {f : State → List (BitVec 64)} (h : abi.args ws = some f) {s : State} {α : Ghost}
    (hw : abi.wf ws n s) (hrd : ∀ r ∈ abi.argArea ws s, r.1 ∈ s.rd) (hα : Off s α) : f (s.ovm α) = f s := by
  have hargs := h
  simp only [VG.PPC64LE.abi] at h
  by_cases hl : ws.length ≤ argRegs.length
  · rw [ite_eq_left hl] at h; cases h; rfl
  · rw [ite_eq_right hl] at h
    split at h
    · cases h
      have h8 : argRegs.length = 8 := rfl
      have hk0 : 0 < ws.length - 8 := by omega_using [hl, h8]
      obtain ⟨-, -, harea, hwf⟩ := stk_facts (k := ws.length - 8) rfl hk0
      have hw' := ((hwf n s).mp hw).2
      have hr : (⟨argAt s.sp, 8 * (ws.length - 8)⟩ : Region) ∈ s.rd := hrd _ (by rw [harea]; exact List.mem_singleton_self _)
      refine congrArg _ (List.map_congr_left fun i hi => ?_)
      have hi := List.mem_range.mp hi
      rw [h8] at hi
      simp only [stackArg, Mem.readW, State.ovm]
      refine congrArg (BitVec.setWidth 64) (ov_read fun x hx => hα.none (List.mem_append_left _ hr) ?_)
      have hlt := s.sp.isLt
      rw [stackArgAddr_argAt] at hx
      have ha : (argAt s.sp).toNat = s.sp.toNat + 96 := by
        rw [argAt, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 96 < 2 ^ 64 by decide),
          Nat.mod_eq_of_lt (by omega_using [hw', hlt, hl, h8])]
      have hq : (argAt s.sp + BitVec.ofNat 64 (8 * i)).toNat = s.sp.toNat + 96 + 8 * i := by
        rw [BitVec.toNat_add, ha, BitVec.toNat_ofNat]; omega_using [hw', hi, hlt]
      have h₁ := (sub_lt_iff (x := x) (p := argAt s.sp + BitVec.ofNat 64 (8 * i)) (n := 8)
        (by rw [hq]; omega_using [hw', hi])).mp hx
      rw [hq] at h₁
      show (x - argAt s.sp).toNat + 1 ≤ 8 * (ws.length - 8)
      have h₂ := (sub_lt_iff (x := x) (p := argAt s.sp) (n := 8 * (ws.length - 8)) (by rw [ha]; omega_using [hw'])).mpr
        (by rw [ha]; omega_using [h₁, hi])
      omega_using [h₂]
    · cases h

/-- What a contract says of a state, it says of the state with other bytes outside its regions. -/
theorem off_entry (hloc : EntryLocal abi.ptrBits sig pre post leak) {s : State}
    (hs : (sig.contract abi pre post wa n leak).pre s) :
    ∃ f, abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) = some f ∧
      (f s).length = (sig.words abi.ptrBits).length ∧ Curry.apply (sig.words abi.ptrBits) pre (f s) s.mem ∧
      (∀ α, Off s α → EntryLocal.AgreeAll abi.ptrBits s.mem (ov α s.mem) sig.params (f s)) ∧
      (∀ α, Off s α → ∀ r ∈ Sig.lists abi.ptrBits s.mem sig.params (f s), ∀ a, r.Contains a 1 → α a = none) ∧
      ∀ α, Off s α → f (s.ovm α) = f s ∧ (sig.contract abi pre post wa n leak).pre (s.ovm α) := by
  simp only [Sig.contract] at hs ⊢
  cases e : abi.args ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) with
  | none => rw [e] at hs; exact hs.elim
  | some f =>
    simp only [e] at hs ⊢
    obtain ⟨hwf, hrd, hwr, hpw, hresv, hnw, hpre⟩ := hs
    have hlen := (abi_len e s).trans (List.length_map _)
    have hin : ∀ a ∈ Sig.bufs sig.params (f s) ++
        (Sig.lists abi.ptrBits (abi.mem s) sig.params (f s)).map (fun r => (r, false)) ++
        (abi.argArea ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) s).map (fun (r, w) => (r, w && wa)),
        a.1 ∈ s.rd ++ s.wr := by
      intro a ha
      have hrd' : s.rd = _ := hrd
      have hwr' : s.wr = _ := hwr
      rw [hrd', hwr']
      cases hb : a.2
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, by rw [hb]; rfl⟩, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, hb⟩, rfl⟩)
    have hno : ∀ α, Off s α → ∀ r ∈ Sig.lists abi.ptrBits s.mem sig.params (f s), ∀ a, r.Contains a 1 → α a = none :=
      fun α hα r hr a ha => hα.none (hin (r, false)
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hr)))) ha
    have hag : ∀ α, Off s α → EntryLocal.AgreeAll abi.ptrBits s.mem (ov α s.mem) sig.params (f s) :=
      fun α hα => ⟨fun b hb a ha => (ov_eq (hα.none (hin b (List.mem_append_left _ (List.mem_append_left _ hb))) ha)).symm,
        fun r hr a ha => (ov_eq (hno α hα r hr a ha)).symm⟩
    have hargA : ∀ r ∈ abi.argArea ((sig.words abi.ptrBits).map (·.bits abi.ptrBits)) s, r.1 ∈ s.rd := by
      intro r hr
      have hrd' : s.rd = _ := hrd
      rw [hrd']
      refine List.mem_map.mpr ⟨(r.1, r.2 && wa), List.mem_filter.mpr ⟨List.mem_append_right _
        (List.mem_map.mpr ⟨r, hr, rfl⟩), ?_⟩, rfl⟩
      -- PowerPC's argument area is read-only.
      simp only [VG.PPC64LE.abi] at hr
      split at hr
      · exact absurd hr (List.not_mem_nil)
      · rw [List.mem_singleton.mp hr]; rfl
    refine ⟨f, rfl, hlen, hpre, hag, hno, fun α hα => ?_⟩
    have hf := off_args e hwf hargA hα
    have hls : Sig.lists abi.ptrBits (s.ovm α).mem sig.params (f s) = Sig.lists abi.ptrBits s.mem sig.params (f s) :=
      (Sig.lists_eq_of_agree abi.ptrBits (hag α hα).2).symm
    refine ⟨hf, ?_⟩
    rw [hf]
    refine ⟨abi_wf_mono hwf (Nat.le_refl _) rfl, ?_, ?_, ?_, fun r hr a ha => ?_,
      by rw [show abi.mem (s.ovm α) = (s.ovm α).mem from rfl, hls]; exact hnw, ?_⟩
    · show (s.ovm α).rd = _
      exact hrd.trans (by rw [show abi.mem (s.ovm α) = (s.ovm α).mem from rfl, hls]; rfl)
    · show (s.ovm α).wr = _
      exact hwr.trans (by rw [show abi.mem (s.ovm α) = (s.ovm α).mem from rfl, hls]; rfl)
    · rw [show abi.mem (s.ovm α) = (s.ovm α).mem from rfl, hls]; exact hpw
    · rw [show abi.mem (s.ovm α) = (s.ovm α).mem from rfl, hls] at ha
      exact hresv r hr a ha
    · exact hloc.onPre _ _ _ hlen (hag α hα) hpre

/-- And so does its public data, where `α` changes no byte of a region of either state. -/
theorem off_pub (hloc : EntryLocal abi.ptrBits sig pre post leak) {s₁ s₂ : State} {α : Ghost}
    (h₁ : (sig.contract abi pre post wa n leak).pre s₁) (h₂ : (sig.contract abi pre post wa n leak).pre s₂)
    (hp : (sig.contract abi pre post wa n leak).pub s₁ s₂) (hα₁ : Off s₁ α) (hα₂ : Off s₂ α) :
    (sig.contract abi pre post wa n leak).pub s₁ (s₂.ovm α) := by
  obtain ⟨f, e, -, -, -, hn₁, -⟩ := off_entry hloc h₁
  obtain ⟨f', e', hl₂, hp₂, ha₂, -, hf₂⟩ := off_entry hloc h₂
  rw [e] at e'; cases e'
  simp only [Sig.contract, e] at hp ⊢
  rw [(hf₂ α hα₂).1]
  refine ⟨?_, hp.2.1, fun r hr i hi => ?_⟩
  · cases leak with
    | none => exact hp.1
    | some g => exact ⟨hp.1.1, hp.1.2.trans (hloc.onLeak g rfl _ _ _ hl₂ (ha₂ α hα₂) hp₂)⟩
  · have hc : r.Contains (r.base + BitVec.ofNat 64 i) 1 := by
      simp only [Region.Contains]
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
    exact (hp.2.2 r hr i hi).trans (ov_eq (hn₁ α hα₁ r (Sig.descs_sub_lists _ _ _ _ r hr) _ hc)).symm

end

section
variable {sig : Sig} {ts : List (String × List FnTable)} {wa : Bool} {n : Nat}
  {pre : Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → Prop)} {post : sig.Post (abi.withTables sig ts).ptrBits}
  {leak : Option (Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → List Nat))}

/-- `off_entry`'s precondition, for a function that is passed tables of functions. -/
theorem offT_pre (hloc : EntryLocal (abi.withTables sig ts).ptrBits sig pre post leak)
    (ht : tablesFit sig.params ts = true) {s : State} {α : Ghost}
    (hs : (sig.contract (abi.withTables sig ts) pre post wa n leak).pre s) (hα : Off s α) :
    (sig.contract (abi.withTables sig ts) pre post wa n leak).pre (s.ovm α) := by
  cases ts with
  | nil => exact ((off_entry hloc hs).choose_spec.2.2.2.2.2 α hα).2
  | cons t ts =>
    change Curry (sig.words abi.ptrBits) (Mem → Prop) at pre
    change sig.Post abi.ptrBits at post
    change Option (Curry (sig.words abi.ptrBits) (Mem → List Nat)) at leak
    change EntryLocal abi.ptrBits sig pre post leak at hloc
    have hs' : (sig.contract abi pre post wa n leak).pre s := by
      simp only [Sig.contract, Abi.withTables] at hs ⊢
      split at hs
      · exact hs.elim
      · exact ⟨hs.1.1, hs.2⟩
    obtain ⟨f, e, hl, -, -, hn, hf⟩ := off_entry hloc hs'
    have hg := (hf α hα).2
    have hT := tables_ovm hl (hn α hα) ht
    simp only [Sig.contract, Abi.withTables, e] at hs hg ⊢
    refine ⟨⟨hg.1, fun u hu => ?_, hs.1.2.2⟩, hg.2⟩
    obtain ⟨p, hp, T, hT', h⟩ := hs.1.2.1 u hu
    exact ⟨p, by rw [(hf α hα).1]; exact hp, T, hT', (hT u hu p hp T hT').mp h⟩

/-- `off_pub`, for a function that is passed tables of functions. -/
theorem offT_pub (hloc : EntryLocal (abi.withTables sig ts).ptrBits sig pre post leak)
    (ht : tablesFit sig.params ts = true) {s₁ s₂ : State} {α : Ghost}
    (h₁ : (sig.contract (abi.withTables sig ts) pre post wa n leak).pre s₁)
    (h₂ : (sig.contract (abi.withTables sig ts) pre post wa n leak).pre s₂)
    (hp : (sig.contract (abi.withTables sig ts) pre post wa n leak).pub s₁ s₂) (hα₁ : Off s₁ α) (hα₂ : Off s₂ α) :
    (sig.contract (abi.withTables sig ts) pre post wa n leak).pub s₁ (s₂.ovm α) := by
  cases ts with
  | nil => exact off_pub hloc h₁ h₂ hp hα₁ hα₂
  | cons t ts =>
    change Curry (sig.words abi.ptrBits) (Mem → Prop) at pre
    change sig.Post abi.ptrBits at post
    change Option (Curry (sig.words abi.ptrBits) (Mem → List Nat)) at leak
    change EntryLocal abi.ptrBits sig pre post leak at hloc
    have hpre : ∀ {s}, (sig.contract (abi.withTables sig (t :: ts)) pre post wa n leak).pre s →
        (sig.contract abi pre post wa n leak).pre s := by
      intro s h
      simp only [Sig.contract, Abi.withTables] at h ⊢
      split at h
      · exact h.elim
      · exact ⟨h.1.1, h.2⟩
    have hpub : ∀ {s₁ s₂}, (sig.contract (abi.withTables sig (t :: ts)) pre post wa n leak).pub s₁ s₂ →
        (sig.contract abi pre post wa n leak).pub s₁ s₂ := by
      intro s₁ s₂ h
      simp only [Sig.contract, Abi.withTables] at h ⊢
      split at h
      · exact h.elim
      · cases leak with
        | none => exact ⟨h.1.1, h.2⟩
        | some g => exact ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩
    have hg := off_pub hloc (hpre h₁) (hpre h₂) (hpub hp) hα₁ hα₂
    obtain ⟨f, e, -, -, -, -, -⟩ := off_entry hloc (hpre h₁)
    obtain ⟨f', e', hl₂, -, -, hn₂, hf₂⟩ := off_entry hloc (hpre h₂)
    rw [e] at e'; cases e'
    have hT₂ := tables_ovm hl₂ (hn₂ α hα₂) ht
    have hP : (∀ x ∈ (t :: ts).flatMap (fun t => t.2.flatMap (·.fns)), isa.fnAddr s₁ x = isa.fnAddr s₂ x) ∧
      ∀ u ∈ t :: ts, ∀ p₁ p₂, (Sig.wordIndex sig.params u.1).map (fun k => (f s₁).getD k 0) = some p₁ →
        (Sig.wordIndex sig.params u.1).map (fun k => (f s₂).getD k 0) = some p₂ →
        ∀ T ∈ u.2, (Abi.tableHeld abi.ptrBits s₁.mem p₁ (T.words isa s₁) ↔ Abi.tableHeld abi.ptrBits s₂.mem p₂ (T.words isa s₂)) := by
      simp only [Sig.contract, Abi.withTables, e] at hp
      cases leak with
      | none => exact ⟨fun x hx => hp.1.2.1 x hx, fun u hu => hp.1.2.2 u hu⟩
      | some g => exact ⟨fun x hx => hp.1.1.2.1 x hx, fun u hu => hp.1.1.2.2 u hu⟩
    have hP' : (∀ x ∈ (t :: ts).flatMap (fun t => t.2.flatMap (·.fns)), isa.fnAddr s₁ x = isa.fnAddr s₂ x) ∧
      ∀ u ∈ t :: ts, ∀ p₁ p₂, (Sig.wordIndex sig.params u.1).map (fun k => (f s₁).getD k 0) = some p₁ →
        (Sig.wordIndex sig.params u.1).map (fun k => (f s₂).getD k 0) = some p₂ →
        ∀ T ∈ u.2, (Abi.tableHeld abi.ptrBits s₁.mem p₁ (T.words isa s₁) ↔
          Abi.tableHeld abi.ptrBits (ov α s₂.mem) p₂ (T.words isa s₂)) :=
      ⟨hP.1, fun t ht p₁ p₂ h₁ h₂ T hT => (hP.2 t ht p₁ p₂ h₁ h₂ T hT).trans (hT₂ t ht p₂ h₂ T hT)⟩
    simp only [Sig.contract, Abi.withTables, e, (hf₂ α hα₂).1] at hg ⊢
    cases leak with
    | none => exact ⟨⟨hg.1, hP'⟩, hg.2⟩
    | some g => exact ⟨⟨⟨hg.1.1, hP'⟩, hg.1.2⟩, hg.2⟩

end

/-! ## The function is verified -/

section
variable {sig : Sig} {ts : List (String × List FnTable)} {wa : Bool} {n k : Nat}
  {pre : Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → Prop)} {post : sig.Post (abi.withTables sig ts).ptrBits}
  {leak : Option (Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → List Nat))}

/-- The copies, and the facts about them the code's contract needs. -/
theorem argStateW_facts (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) {s : State}
    (hs : (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pre s) :
    Stk (n + argDrop k) s (argCopy (argSp k) k s) ∧
      ∀ i < k, stackArg (argStateW k s) i = stackArg (s.ovm (argCopy (argSp k) k s)) i :=
  argState_facts hk h0 hs

/-- What `framedArgsWiped k c` does from a state that meets the contract with `argDrop k` more bytes of stack, for code
`c` verified without them whose frames use at most `n` bytes. -/
theorem framedArgsW_runs {c : Prog isa}
    (h : ∀ s, (sig.contract (abi.withTables sig ts) pre post wa n leak).pre s →
      ∃ t s', Exec isa c s t s' ∧ target.abiPreserved s s' ∧ (sig.contract (abi.withTables sig ts) pre post wa n leak).post s s')
    (hloc : EntryLocal (abi.withTables sig ts).ptrBits sig pre post leak) (g : ArgGhost sig ts pre post wa n k leak)
    (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) (hk' : k < 120) (hdep : c.ppc64leDepth ≤ n) {s : State}
    (hs : (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pre s) :
    ∃ t u m' m, (sig.contract (abi.withTables sig ts) pre post wa n leak).pre (argStateW k s) ∧
      Exec isa c (argStateW k s) t u ∧ abiPreserved (argStateW k s) u ∧
      Exec isa (framedArgsWiped k c) s (argLeakW k s t)
        (framedEnd s (argClosedW k s u m') (lose m (s.sp - 32) 32 (argClosedW k s u m').unknowns)) ∧
      (∀ x, ¬ ChainX k s x → m' x = u.mem x) ∧
      (∀ x, ChainX k s x → m' x = (ov (argCopy (argSp k) k s) ((s.mem.write (s.sp - BitVec.ofNat 64 (argSp k)) 8
        (s.sp - 32)))) x) ∧
      (∀ x, m x = if Saved s x then withRecord s x else (argClosedW k s u m').mem x) ∧
      abiPreserved s (framedEnd s (argClosedW k s u m') (lose m (s.sp - 32) 32 (argClosedW k s u m').unknowns)) ∧
      (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).post s
        (framedEnd s (argClosedW k s u m') (lose m (s.sp - 32) 32 (argClosedW k s u m').unknowns)) := by
  have hb := argBytes_ge k
  have hS : argSp k = argBytes k + 32 := rfl
  have hD : argDrop k = argBytes k + 56 := rfl
  obtain ⟨hroom, hw, hrd, hres⟩ := argPre hk h0 hs
  have hlt := s.sp.isLt
  have hN : n + argDrop k < 2 ^ 64 := Nat.lt_of_le_of_lt hroom hlt
  have hpos : 0 < n + argDrop k := by omega_using [hD]
  obtain ⟨hstk, ha⟩ := argStateW_facts hk h0 hs
  have hp : (sig.contract (abi.withTables sig ts) pre post wa n leak).pre (argStateW k s) :=
    moved_pre hk h0 (by omega_using [hb, hS]) ha (g.pre s _ hs hstk)
  obtain ⟨t, u, he, hab, hq⟩ := h _ hp
  have hbm : below s.sp (n + argDrop k) ∈ abi.reserved (n + argDrop k) s :=
    stackBelow_resv (by rw [stackBelow_pos _ hpos]; exact List.mem_singleton_self _)
  have hsl := slot_resv (s := s) hpos
  have hBN : ∀ {d}, d ≤ n + argDrop k → Region.Sub (below s.sp d) (below s.sp (n + argDrop k)) :=
    fun hd => below_sub hd hN
  have hsv : ∀ x, Saved s x → ∃ q ∈ abi.reserved (n + argDrop k) s, q.Contains x 1 := by
    intro x hx
    rcases saved_touched hx with hx | hx
    · exact ⟨_, hsl, hx⟩
    · exact ⟨_, hbm, hBN (by omega_using [hD]) x hx⟩
  obtain ⟨m', m, e, hm₁, hm₂, hm⟩ := framedArgsW_run h0 hk' (by omega_using [hroom, hdep, hD]) hw hrd
    (fun r hr x hx hc => by obtain ⟨q, hq, hqx⟩ := hsv x hx; exact hres r hr q hq x hc hqx)
    (fun r hr x hx hc => hres r hr _ hbm x hc (hBN (by omega_using [hS, hD]) x hx)) he
  have husp : u.sp = s.sp - BitVec.ofNat 64 (argSp k) := hab.2.1
  refine ⟨t, u, m', m, hp, he, hab, e, hm₁, hm₂, hm, ⟨fun r hr => ?_, rfl, hab.2.2⟩, ?_⟩
  · have h11 : r ≠ .r11 := by rintro rfl; exact absurd hr (by decide)
    have h12 : r ≠ .r12 := by rintro rfl; exact absurd hr (by decide)
    have h0' : r ≠ .r0 := by rintro rfl; exact absurd hr (by decide)
    have := hab.1 r hr
    simp only [argStateW, moved, State.ovm, h11, h12, h0', ite_false] at this
    simp only [framedEnd, argClosedW, argClosed, State.write, h11, h12, ite_false]
    exact this
  · have hq' : (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).post s u :=
      g.post s u _ hs hstk (moved_post hk ha hq)
    refine argPost hloc hs hq' rfl fun x hx => ?_
    have hnb : ¬ (below s.sp (n + argDrop k)).Contains x 1 := fun hc => hx _ hbm hc
    have h32 : ¬ (x - (s.sp - 32)).toNat < 32 := fun hc =>
      hnb (hBN (d := 32) (by omega_using [hD]) x (in_below (Nat.le_refl _) hc))
    have hns : ¬ Saved s x := fun hc => by obtain ⟨q, hq, hqx⟩ := hsv x hc; exact hx q hq hqx
    have hcl : ¬ (x - u.sp).toNat < argBytes k := fun hc => by
      rw [husp] at hc
      exact hnb (hBN (d := argSp k) (by omega_using [hS, hD]) x (in_below (by omega_using [hS]) hc))
    have hcx : ¬ ChainX k s x := fun hc =>
      hnb (hBN (d := argSp k) (by omega_using [hS, hD]) x (in_below (by omega_using [hS]) hc))
    have hz : ¬ (x - argAt u.sp).toNat < 8 * k := fun hc => by
      rw [husp] at hc
      have hq := argAt_sub_toNat (p := s.sp) (d := argSp k) (by omega_using [hS, hb]) (by omega_using [hroom, hS, hD])
      have hc := (sub_lt_iff (by rw [hq]; omega_using [hroom, hS, hD, hb, hlt, hw])).mp hc
      rw [hq] at hc
      exact hnb (hBN (d := argSp k) (by omega_using [hS, hD]) x
        (in_below (B := argSp k) (Nat.le_refl _) (by
          rw [sub_lt_iff (by rw [toNat_sub_ofNat' (by omega_using [hroom, hS, hD])]; omega_using [hroom, hlt, hS, hD]),
            toNat_sub_ofNat' (by omega_using [hroom, hS, hD])]
          omega_using [hc, hb, hS, hroom, hD])))
    show lose m (s.sp - 32) 32 _ x = u.mem x
    simp only [lose, h32, ite_false, hm, hns, argClosedW, argClosed, State.write, hcl, zeroed, hz, hm₁ x hcx]

/-- Runs that agree on what is public agree on it where `framedArgs` runs its code. -/
theorem argStateW_pub (g : ArgGhost sig ts pre post wa n k leak)
    (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) {s₁ s₂ : State}
    (h₁ : (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pre s₁)
    (h₂ : (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pre s₂)
    (hp : (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pub s₁ s₂) :
    (sig.contract (abi.withTables sig ts) pre post wa n leak).pub (argStateW k s₁) (argStateW k s₂) := by
  obtain ⟨k₁, a₁⟩ := argStateW_facts hk h0 h₁
  obtain ⟨k₂, a₂⟩ := argStateW_facts hk h0 h₂
  exact moved_pub hk a₁ a₂ (g.pub _ _ _ _ h₁ h₂ hp k₁ k₂)

/-- Code verified for a function of which `k` arguments are on the stack, whose frames use at most `n` bytes,
meets its contract in constant time as `framedArgs k` runs it, with `argDrop k` more bytes of stack. -/
theorem _root_.VG.Verified.framedArgsWPPC64LE {c : Prog isa}
    (h : Verified target c (sig.contract (abi.withTables sig ts) pre post wa n leak))
    (hloc : EntryLocal (abi.withTables sig ts).ptrBits sig pre post leak) (ht : tablesFit sig.params ts = true)
    (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) (hk' : k < 120) (hdep : c.ppc64leDepth ≤ n)
    (hsat : ∃ s, (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pre s) :
    Verified target (framedArgsWiped k c) (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak) := by
  have g : ArgGhost sig ts pre post wa n k leak := ghostOkT hloc (by show n + (argBytes k + 32) ≤ n + (argBytes k + 56); omega_using []) ht hsat
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ => ?_, hsat⟩
  · obtain ⟨t, u, m', m, -, -, -, e, -, -, -, ha, hq⟩ := framedArgsW_runs h.1 hloc g hk h0 hk' hdep hs
    exact ⟨_, _, e, ha, hq⟩
  · obtain ⟨u₁, v₁, m₁', m₁, p₁, f₁, -, x₁, -⟩ := framedArgsW_runs h.1 hloc g hk h0 hk' hdep h₁
    obtain ⟨u₂, v₂, m₂', m₂, p₂, f₂, -, x₂, -⟩ := framedArgsW_runs h.1 hloc g hk h0 hk' hdep h₂
    have hsp := g.sp _ _ hp
    rw [(Exec.det e₁ x₁).1, (Exec.det e₂ x₂).1, h.2.1 _ _ _ _ _ _ p₁ p₂ (argStateW_pub g hk h0 h₁ h₂ hp) f₁ f₂]
    simp only [argLeakW, addrs, inner, hsp]

end

/-! ## The function returns without secret residue -/

section
variable {sig : Sig} {ts : List (String × List FnTable)} {wa : Bool} {n k : Nat}
  {pre : Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → Prop)} {post : sig.Post (abi.withTables sig ts).ptrBits}
  {leak : Option (Curry (sig.words (abi.withTables sig ts).ptrBits) (Mem → List Nat))}

/-- The bytes of `s`'s arguments on the stack. -/
abbrev InArg (k : Nat) (s : State) (x : Addr) : Prop := (x - argAt s.sp).toNat < 8 * k

/-- The bytes of `s₁`'s arguments on the stack that are in no region of `t₁` nor of `t₂`, with `t₁`'s memory. -/
def argFix (k : Nat) (s₁ t₁ t₂ : State) : Ghost := fun x =>
  if InArg k s₁ x ∧ (∀ r ∈ t₁.rd ++ t₁.wr, ¬ r.Contains x 1) ∧ (∀ r ∈ t₂.rd ++ t₂.wr, ¬ r.Contains x 1) then
    some (t₁.mem x) else none

theorem argFix_ne {k : Nat} {s₁ t₁ t₂ : State} {x : Addr} (h : argFix k s₁ t₁ t₂ x ≠ none) :
    InArg k s₁ x ∧ (∀ r ∈ t₁.rd ++ t₁.wr, ¬ r.Contains x 1) ∧ (∀ r ∈ t₂.rd ++ t₂.wr, ¬ r.Contains x 1) :=
  Decidable.byContradiction fun hn => h (ite_eq_right hn)

/-- Code verified for a function of which `k` arguments are on the stack, that returns without secret residue,
does as `framedArgsWiped k` runs it, with `argDrop k` more bytes of stack, if the frames it opens fit in its
`n` bytes. -/
theorem framedArgsW_kept {c : Prog isa} {rb : Nat}
    (h : VerifiedScrubbed target c (sig.contract (abi.withTables sig ts) pre post wa n leak) rb)
    (hloc : EntryLocal (abi.withTables sig ts).ptrBits sig pre post leak) (ht : tablesFit sig.params ts = true)
    (hy : ∀ s₁ s₂, (sig.contract (abi.withTables sig ts) pre post wa n leak).pub s₁ s₂ →
      ∀ n ∈ inames c, s₁.syms n = s₂.syms n)
    (hdep : c.ppc64leDepth ≤ n)
    (hk : k = (sig.words abi.ptrBits).length - 8) (h0 : 0 < k) (hk' : k < 120)
    (hsat : ∃ s, (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak).pre s) :
    VerifiedScrubbed target (framedArgsWiped k c)
      (sig.contract (abi.withTables sig ts) pre post wa (n + argDrop k) leak) rb := by
  have g : ArgGhost sig ts pre post wa n k leak :=
    ghostOkT hloc (by show n + (argBytes k + 32) ≤ n + (argBytes k + 56); omega_using []) ht hsat
  obtain ⟨hv, hres, hret, -⟩ := h
  have hrun := fun s => framedArgsW_runs (s := s) hv.1 hloc g hk h0 hk' hdep
  have hS : argSp k = argBytes k + 32 := rfl
  have hD : argDrop k = argBytes k + 56 := rfl
  have hb := argBytes_ge k
  refine ⟨hv.framedArgsWPPC64LE hloc ht hk h0 hk' hdep hsat,
    fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp ho hu hd e₁ e₂ => ?_, ?_, Code.fpSafe_of_forall (fun _ => rfl) _⟩
  · obtain ⟨u₁, v₁, m₁', m₁, p₁, f₁, -, x₁, c₁, cc₁, w₁, -⟩ := hrun s₁ h₁
    obtain ⟨u₂, v₂, m₂', m₂, p₂, f₂, -, x₂, c₂, cc₂, w₂, -⟩ := hrun s₂ h₂
    obtain ⟨hroom, hw, hrd₁, -⟩ := argPre hk h0 h₁
    have hlt := s₁.sp.isLt
    have hsp := g.sp _ _ hp
    have hp' := argStateW_pub g hk h0 h₁ h₂ hp
    obtain ⟨o₁, o₂, o₃, o₄, o₅, o₆, o₇, o₈, o₉, o₁₀⟩ := id ho
    have hsp' : argSp k ≤ s₁.sp.toNat := by omega_using [hroom, hS, hD]
    have hT : (s₁.sp - BitVec.ofNat 64 (argSp k)).toNat = s₁.sp.toNat - argSp k := toNat_sub_ofNat' hsp'
    have hA₁₂ : (argStateW k s₁).rd = (argStateW k s₂).rd ∧ (argStateW k s₁).wr = (argStateW k s₂).wr := by
      constructor <;> simp only [argStateW, moved, State.ovm, o₁, o₂, hsp]
    -- The second run, with the first run's bytes of the arguments that no region holds.
    obtain ⟨α, hα⟩ : ∃ α, α = argFix k s₁ (argStateW k s₁) (argStateW k s₂) := ⟨_, rfl⟩
    have hα₁ : Off (argStateW k s₁) α := fun x hx r hr => by rw [hα] at hx; exact (argFix_ne hx).2.1 r hr
    have hα₂ : Off (argStateW k s₂) α := fun x hx r hr => by rw [hα] at hx; exact (argFix_ne hx).2.2 r hr
    have hq := argAt_sub_toNat (p := s₁.sp) (d := argSp k) (by omega_using [hS, hb]) hsp'
    have ha : (argAt s₁.sp).toNat = s₁.sp.toNat + 96 := by
      rw [argAt, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 96 < 2 ^ 64 by decide),
        Nat.mod_eq_of_lt (by omega_using [hw, hlt, h0])]
    have hin : ∀ x, InArg k s₁ x → s₁.sp.toNat + 96 ≤ x.toNat ∧ x.toNat < s₁.sp.toNat + 96 + 8 * k := fun x hx => by
      have := (sub_lt_iff (x := x) (p := argAt s₁.sp) (n := 8 * k) (by rw [ha]; omega_using [hw])).mp hx
      rw [ha] at this; exact this
    have hA : Above (fun x => α x ≠ none) 0 (argStateW k s₂) := by
      refine ⟨fun r hr x hx hX => hα₂ x hX r hr hx, fun x hX => .inl ?_, fun x hX hc => ?_⟩
      · rw [hα] at hX
        have := hin x (argFix_ne hX).1
        show (s₂.sp - BitVec.ofNat 64 (argSp k)).toNat ≤ x.toNat
        rw [← hsp, hT]
        omega_using [this]
      · rw [hα] at hX
        have := hin x (argFix_ne hX).1
        have hc : (x - ((s₂.sp - BitVec.ofNat 64 (argSp k)) + 16)).toNat < 8 := by
          have h := hc; simp only [Region.Contains] at h; exact Nat.lt_of_succ_le h
        rw [← hsp] at hc
        have hpt : ((s₁.sp - BitVec.ofNat 64 (argSp k)) + 16).toNat = s₁.sp.toNat - argSp k + 16 := by
          rw [BitVec.toNat_add, hT, show (16 : Addr).toNat = 16 from rfl]; omega_using [hsp', hlt, hb, hS]
        have h16 := (sub_lt_iff (x := x) (p := (s₁.sp - BitVec.ofNat 64 (argSp k)) + 16) (n := 8)
          (by rw [hpt]; omega_using [hsp', hlt, hb, hS])).mp hc
        rw [hpt] at h16
        omega_using [h16, this, hb, hS]
    have hL : 0 + c.ppc64leDepth ≤ (argStateW k s₂).sp.toNat := by
      show _ ≤ (s₂.sp - BitVec.ofNat 64 (argSp k)).toNat
      rw [← hsp, hT]; omega_using [hroom, hdep, hS, hD]
    obtain ⟨m₂X, f₂X, a₂X, -⟩ := Exec.above f₂ hA hL (m := ov α (argStateW k s₂).mem) fun x hx => by
      simp only [ov, Decidable.not_not.mp hx, Option.getD_none]
    have hpre₂ := offT_pre hloc ht p₂ hα₂
    have hpub₂ := offT_pub hloc ht p₁ p₂ hp' hα₁ hα₂
    have hA₁rd : (argStateW k s₁).rd = s₁.rd.dropLast ++ [⟨argAt (s₁.sp - BitVec.ofNat 64 (argSp k)), 8 * k⟩] :=
      relocArgs_zero _ _
    have hA₁wr : (argStateW k s₁).wr = s₁.wr := rfl
    obtain ⟨rs, hrs⟩ := List.getLast?_eq_some_iff.mp hrd₁
    have hdl : s₁.rd = s₁.rd.dropLast ++ [⟨argAt s₁.sp, 8 * k⟩] := by rw [hrs, List.dropLast_concat]
    -- The code's residue, from the first run and the moved second one.
    have hout : Outside 0 (argStateW k s₁) ((argStateW k s₂).ovm α) := by
      refine ⟨hA₁₂.1, hA₁₂.2, fun r hr => ?_, ?_, o₅, o₆, o₇, by simp only [argStateW, moved, State.ovm, hsp], o₉,
        fun x hx => ?_⟩
      · simp only [argStateW, moved, State.ovm, hsp, o₇]
        split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · exact o₃ r hr
      · simp only [argStateW, moved, State.ovm,
          show (Reg.r3 = .r11) = False from propext ⟨fun h => Reg.noConfusion h, False.elim⟩,
          show (Reg.r3 = .r12) = False from propext ⟨fun h => Reg.noConfusion h, False.elim⟩,
          show (Reg.r3 = .r0) = False from propext ⟨fun h => Reg.noConfusion h, False.elim⟩, ite_false]
        exact o₄
      · rw [hA₁rd, hA₁wr] at hx
        by_cases hX : α x = none
        · show ov (argCopy (argSp k) k s₁) s₁.mem x = ov α (ov (argCopy (argSp k) k s₂) s₂.mem) x
          rw [ov_eq hX]
          have hcp : ¬ (x - argAt (s₁.sp - BitVec.ofNat 64 (argSp k))).toNat < 8 * k := fun hc =>
            hx _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))) (Nat.succ_le_of_lt hc)
          have e : argAt (s₂.sp - BitVec.ofNat 64 (argSp k)) = argAt (s₁.sp - BitVec.ofNat 64 (argSp k)) := by rw [hsp]
          simp only [ov, argCopy, e, hcp, ite_false, Option.getD_none]
          refine o₁₀ x fun r hr => ?_
          rw [hdl, List.append_assoc] at hr
          rcases List.mem_append.mp hr with hr | hr
          · exact hx r (List.mem_append_left _ (List.mem_append_left _ hr))
          · rcases List.mem_append.mp hr with hr | hr
            · rw [List.mem_singleton.mp hr]
              intro hcx
              have hia : InArg k s₁ x := Nat.lt_of_succ_le hcx
              have hx₁ : ∀ r ∈ (argStateW k s₁).rd ++ (argStateW k s₁).wr, ¬ r.Contains x 1 := by
                rw [hA₁rd, hA₁wr]; exact hx
              have hx₂ : ∀ r ∈ (argStateW k s₂).rd ++ (argStateW k s₂).wr, ¬ r.Contains x 1 := by
                rw [← hA₁₂.1, ← hA₁₂.2]; exact hx₁
              rw [hα] at hX
              simp only [argFix] at hX
              rw [ite_eq_left ⟨hia, hx₁, hx₂⟩] at hX
              cases hX
            · exact hx r (List.mem_append_right _ hr)
        · rw [hα] at hX ⊢
          obtain ⟨hia, h₁', h₂'⟩ := argFix_ne hX
          show _ = ov _ _ x
          simp only [ov, argFix]
          rw [ite_eq_left ⟨hia, h₁', h₂'⟩]
          rfl
    have hr := hres _ _ _ _ _ _ p₁ hpre₂ hpub₂ hout hu hd f₁ f₂X
    have ht' := hv.2.1 _ _ _ _ _ _ p₁ hpre₂ hpub₂ f₁ f₂X
    obtain ⟨-, hun, -⟩ :=
      Exec.agreeS (R := (argStateW k s₁).rd ++ (argStateW k s₁).wr) (L := 0) (T := (argStateW k s₁).sp) f₁ [] [] f₂X
        (hy _ _ hpub₂) hout.2.2.2.2.2.2.2.1 hout.2.1 hu (fun r hr => .inl (List.mem_append_right _ hr))
        (by show 0 + _ ≤ (s₁.sp - BitVec.ofNat 64 (argSp k)).toNat; rw [hT]; omega_using [hroom, hdep, hS, hD])
        (Nat.le_refl _) (fun x hx _ => hout.2.2.2.2.2.2.2.2.2 x hx) (by rw [ht'])
    obtain ⟨hrd, hwr, husp⟩ := Exec.rdwr f₁
    have hsp₁ : v₁.sp = v₂.sp := hr.2.2.2.2.2.2.2.1
    have hv₁sp : v₁.sp = s₁.sp - BitVec.ofNat 64 (argSp k) := husp
    -- The memory the code returns with agrees outside the caller's regions, but in the copies.
    have hvm : ∀ x, (∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1) → ¬ (x - argAt v₁.sp).toNat < 8 * k →
        v₁.mem x = v₂.mem x := fun x hx hz => by
      have hnα : α x = none := by
        rw [hα]
        exact ite_eq_right fun h =>
          hx _ (List.mem_append_left _ (List.mem_of_getLast? hrd₁)) (Nat.succ_le_of_lt h.1)
      rw [a₂X x (fun h => h hnα)]
      refine hr.2.2.2.2.2.2.2.2.2 x fun r hr' => ?_
      rw [hrd, hwr, hA₁rd, hA₁wr] at hr'
      rcases List.mem_append.mp hr' with hr' | hr'
      · rcases List.mem_append.mp hr' with hr' | hr'
        · exact hx r (List.mem_append_left _ (List.dropLast_subset _ hr'))
        · rw [List.mem_singleton.mp hr', ← hv₁sp]; exact fun h => hz (Nat.lt_of_succ_le h)
      · exact hx r (List.mem_append_right _ hr')
    have hcm : ∀ x, (∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1) →
        zeroed (argAt v₁.sp) (8 * k) m₁' x = zeroed (argAt v₁.sp) (8 * k) m₂' x := fun x hx => by
      by_cases hz : (x - argAt v₁.sp).toNat < 8 * k
      · simp only [zeroed, hz, ite_true]
      simp only [zeroed, hz, ite_false]
      have hX : ChainX k s₂ x ↔ ChainX k s₁ x := by unfold ChainX; rw [hsp]
      by_cases hc : ChainX k s₁ x
      · have hn : ∀ s : State, s.sp = s₁.sp → ChainX k s x → argCopy (argSp k) k s x = none := by
          intro s hs hcs
          have hss : argSp k ≤ s.sp.toNat := by rw [hs]; omega_using [hroom, hS, hD]
          have hcs := (chainX_iff hss).mp hcs
          simp only [argCopy]
          split
          · next hq =>
            exfalso
            have ha := argAt_sub_toNat (p := s.sp) (d := argSp k) (by omega_using [hS, hb])
              (by rw [hs]; omega_using [hroom, hS, hD])
            rw [sub_lt_iff (by rw [ha, hs]; omega_using [hroom, hS, hD, hb, hlt, hw]), ha] at hq
            omega_using [hq, hcs]
          · rfl
        rw [cc₁ x hc, cc₂ x (hX.mpr hc)]
        have hc₂ := hX.mpr hc
        unfold ChainX at hc hc₂
        simp only [ov, hn s₁ rfl ((hX.mp hc₂)), hn s₂ hsp.symm hc₂, Option.getD_none, Mem.write, hc₂, ite_true, hsp]
      · rw [c₁ x hc, c₂ x (mt hX.mp hc)]; exact hvm x hx hz
    have hcl : ∀ x, (∀ r ∈ s₁.rd ++ s₁.wr, ¬ r.Contains x 1) →
        (argClosedW k s₁ v₁ m₁').mem x = (argClosedW k s₂ v₂ m₂').mem x := fun x hx => by
      show lose (zeroed (argAt v₁.sp) (8 * k) m₁') v₁.sp _ v₁.unknowns x =
        lose (zeroed (argAt v₂.sp) (8 * k) m₂') v₂.sp _ v₂.unknowns x
      rw [← hsp₁]
      simp only [lose, hun, hcm x hx]
      rfl
    have hcO : Outside rb (argClosedW k s₁ v₁ m₁') (argClosedW k s₂ v₂ m₂') := by
      obtain ⟨-, -, r₃, r₄, r₅, r₆, r₇, -, r₉, -⟩ := hr
      refine ⟨o₁, o₂, fun r hr => ?_, ?_, r₅, r₆, r₇, ?_, r₉, hcl⟩
      · simp only [argClosedW, argClosed, State.write]
        split
        · rfl
        · split
          · rw [hsp₁]
          · exact r₃ r hr
      · simp only [argClosedW, argClosed, State.write,
          show (Reg.r3 = .r11) = False from propext ⟨fun h => Reg.noConfusion h, False.elim⟩,
          show (Reg.r3 = .r12) = False from propext ⟨fun h => Reg.noConfusion h, False.elim⟩, ite_false]
        exact r₄
      · simp only [argClosedW, argClosed, State.write]; rw [hsp₁]
    rw [(Exec.det e₁ x₁).2, (Exec.det e₂ x₂).2]
    refine ho.framedEnd hcO fun x hx => ?_
    have hm : m₁ x = m₂ x := by
      have hSv : Saved s₂ x = Saved s₁ x := by unfold Saved lrSlot chain; rw [hsp]
      rw [w₁, w₂]
      by_cases hx' : Saved s₁ x
      · rw [ite_eq_left hx', ite_eq_left (by rw [hSv]; exact hx')]
        simp only [withRecord, Mem.write]
        rw [o₇, hsp, o₁₀ x hx]
      · rw [ite_eq_right hx', ite_eq_right (by rw [hSv]; exact hx')]
        exact hcl x hx
    have hu' : (argClosedW k s₁ v₁ m₁').unknowns = (argClosedW k s₂ v₂ m₂').unknowns := by
      simp only [argClosedW, argClosed, State.write, hun]; rfl
    simp only [lose, hm, hu', hsp]
  · intro ty f h₁ h₂ s t s' hs e
    obtain ⟨u, v, m', m, hp, x, -, x', -⟩ := hrun s hs
    rw [(Exec.det e x').2]
    have := hret ty f h₁ h₂ _ _ _ hp x
    exact this

end

/-- `sharedArgsScrubbedAll` for `framedArgsWiped`, whose arguments on the stack need not be public doublewords. -/
theorem sharedArgsWipedScrubbedAll {api : Api} {K : Nat → Contract isa} (r : Unscrubbed api target)
    (hl : LocalContract (abi.withTables api.sig r.tables) api.sig K) (m : Nat) {W rb N k : Nat}
    (hpost : PostOut r.contract rb) (hs : sharedSide r.code m rb r.tables = true) (hsat : ∃ s, (K N).pre s)
    (hr : r.contract = K W := by rfl)
    (hW : W + argDrop k ≤ N := by decide) (hm : m + argDrop k ≤ N := by decide)
    (hb : api.sig.retBits 64 = rb := by rfl)
    (hk : k = (api.sig.words abi.ptrBits).length - 8 := by decide) (h0 : 0 < k := by decide)
    (hk' : k < 120 := by decide)
    (ht : tablesFit api.sig.params r.tables = true := by first | decide | (dsimp only; decide)) :
    VerifiedScrubbed target (framedArgsWiped k (Impl.Scrub.PPC64LE.scrubAllShared rb m r.code)) (K N) rb := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + argDrop k := ⟨N - argDrop k, by omega_using [hW]⟩
  have hW := Nat.le_of_add_le_add_right hW
  have hm := Nat.le_of_add_le_add_right hm
  obtain ⟨pre, post, wa, leak, hK, hloc⟩ := hl
  have hA := ScrubAbi.plain.tables api.sig r.tables
  have hM := StackMono.abi.tables api.sig r.tables
  have hv := r.verified
  subst hb
  rw [hr, hK] at hv hpost
  rw [hK] at hsat ⊢
  obtain ⟨h, hd, hsy⟩ := VerifiedScrubbed.sharedAll hA hM hv
    (hsat.elim fun s h => ⟨s, hM.contractPre (Nat.le_add_right _ _) h⟩) hW hm (by rw [hA.ptrBits]; exact hs)
    (by rw [hA.ptrBits]; exact hpost) (fun s₁ s₂ hp => tables_pub_syms (contract_pub hp))
  rw [hA.ptrBits] at h hd hsy
  exact framedArgsW_kept h hloc ht hsy hd hk h0 hk' hsat

end VG.PPC64LE
