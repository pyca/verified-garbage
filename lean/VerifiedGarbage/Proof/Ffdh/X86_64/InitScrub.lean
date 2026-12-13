module

public import VerifiedGarbage.Impl.Ffdh.X86_64.Fn
public import VerifiedGarbage.Impl.Ffdh.X86_64.Generation.Init
public import VerifiedGarbage.Impl.Ffdh.X86_64.KeyGeneration.Init
public import VerifiedGarbage.Proof.Bignum.X86_64.Mont
public import VerifiedGarbage.Proof.Bignum.X86_64.Words
public import VerifiedGarbage.Proof.Ffdh.ParameterPublic
public import VerifiedGarbage.Proof.Ffdh.X86_64.Generation.InitValues
public import VerifiedGarbage.Proof.Framework.X86_64.Scrub
public import VerifiedGarbage.Proof.Framework.X86_64.ScrubProved
public import VerifiedGarbage.Proof.MlKem.X86_64.Wp
public import VerifiedGarbage.Spec.Ffdh.Generation
public import VerifiedGarbage.Spec.Ffdh.KeyGenerationContract
import VerifiedGarbage.Proof.EntropyRequest
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Registration
import VerifiedGarbage.Proof.Framework.X86_64.Depth
meta import VerifiedGarbage.Impl.Ffdh.X86_64.Generation.Init
meta import VerifiedGarbage.Impl.Ffdh.X86_64.KeyGeneration.Init
meta import VerifiedGarbage.Proof.Bignum.X86_64.Mont
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.X86_64.Depth

/-! # Native validation branches and invalid-input output for FFDH generation -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Generation

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Ffdh.X86_64.Generation

def cleared (m : Mem) (B : Addr) : Mem :=
  (((m.writeW B (0 : BitVec 64)).writeW (off B 8) (0 : BitVec 64)).writeW
    (off B 16) (0 : BitVec 64)).writeW (off B 24) (0 : BitVec 64)

theorem clear_ok {s : State} {B : Addr} (scr : Scr s B 128) (hdi : s.gpr .rdi = B) :
    WP isa clear s fun t => t.gpr .rax = 0 ∧ t.mem = cleared s.mem B := by
  have hstore : ∀ j < 4, InRegions s.wr (off B (8 * j)) 8 :=
    fun j hj => scr.st (by omega_using [hj])
  unfold clear cleared
  xrun [field, State.ea, off, BitVec.ofInt_natCast, hdi,
    hstore 0 (by decide), hstore 1 (by decide), hstore 2 (by decide), hstore 3 (by decide)]
  simp only [Nat.reduceMul, BitVec.add_zero]
  rfl

theorem cleared_words (m : Mem) (B : Addr) :
    Spec.Rsa.wordsAt (cleared m B) B 4 = List.replicate 4 (0 : BitVec 64) := by
  have hm : cleared m B = initialized m B 0 := by
    simp only [cleared, initialized, Spec.Ffdh.parameterAttempts, Spec.Ffdh.parameterEntropy,
      Nat.zero_mul, Nat.zero_add, Nat.reduceDiv, Nat.mul_zero]
    rfl
  rw [hm]
  have hw := initialized_words m B 0
  simp only [Spec.Ffdh.parameterAttempts, Spec.Ffdh.parameterEntropy, Nat.zero_mul,
    Nat.zero_add, Nat.reduceDiv, Nat.mul_zero] at hw
  change Spec.Rsa.wordsAt (initialized m B 0) B 4 =
    [BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0]
  exact hw

private theorem compared_keep {s t : State} {r : Reg}
    (k : Keep [r] s t) (hr : t.gpr r = s.gpr r) : Keep [] s t := by
  refine ⟨fun q _ => ?_, k.2⟩
  by_cases he : q = r
  · subst he; exact hr
  · exact k.gpr (by simpa only [List.mem_singleton] using he)

theorem lower_guard (s : State) :
    WP isa (.block [.alu .cmp .rsi (.imm 512)]) s fun t =>
      (eval .b t = some (decide ((s.gpr .rsi).toNat < 512)) ∧ t.mem = s.mem) ∧ Keep [] s t := by
  refine WP.mono (WP.keep [.rsi] (Q := fun t =>
    eval .b t = some (decide ((s.gpr .rsi).toNat < 512)) ∧ t.mem = s.mem ∧
      t.gpr .rsi = s.gpr .rsi) ?_ rfl) fun t ⟨⟨he, hm, hr⟩, k⟩ =>
        ⟨⟨he, hm⟩, compared_keep k hr⟩
  have h : BitVec.signExtend 64 (512 : BitVec 32) = (512 : BitVec 64) := by decide
  xrun [h, eval]
  rfl

theorem upper_guard (s : State) :
    WP isa (.block [.alu .cmp .rsi (.imm 8193)]) s fun t =>
      (eval .ae t = some (decide (8193 ≤ (s.gpr .rsi).toNat)) ∧ t.mem = s.mem) ∧ Keep [] s t := by
  refine WP.mono (WP.keep [.rsi] (Q := fun t =>
    eval .ae t = some (decide (8193 ≤ (s.gpr .rsi).toNat)) ∧ t.mem = s.mem ∧
      t.gpr .rsi = s.gpr .rsi) ?_ rfl) fun t ⟨⟨he, hm, hr⟩, k⟩ =>
        ⟨⟨he, hm⟩, compared_keep k hr⟩
  have h : BitVec.signExtend 64 (8193 : BitVec 32) = (8193 : BitVec 64) := by decide
  xrun [h, eval]
  change (!decide ((s.gpr .rsi).toNat < 8193)) = decide (8193 ≤ (s.gpr .rsi).toNat)
  by_cases hb : 8193 ≤ (s.gpr .rsi).toNat
  · simp only [show ¬(s.gpr .rsi).toNat < 8193 by omega_using [hb], decide_false,
      Bool.not_false, hb, decide_true]
  · simp only [show (s.gpr .rsi).toNat < 8193 by omega_using [hb], decide_true,
      Bool.not_true, hb, decide_false]

theorem generator_guard (s : State) (n : BitVec 32) :
    WP isa (.block [.alu32 .cmp .rdx (.imm n)]) s fun t =>
      (eval .e t = some (((s.gpr .rdx).setWidth 32) == n) ∧ t.mem = s.mem) ∧ Keep [] s t := by
  refine WP.mono (WP.keep [.rdx] (Q := fun t =>
    eval .e t = some (((s.gpr .rdx).setWidth 32) == n) ∧ t.mem = s.mem ∧
      t.gpr .rdx = s.gpr .rdx) ?_ rfl) fun t ⟨⟨he, hm, hr⟩, k⟩ =>
        ⟨⟨he, hm⟩, compared_keep k hr⟩
  xrun [eval]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  bv_omega

theorem generator_guard_nat (s : State) (n : Nat) (hn : n < 2 ^ 32) :
    WP isa (.block [.alu32 .cmp .rdx (.imm (BitVec.ofNat 32 n))]) s fun t =>
      (eval .e t = some (decide (((s.gpr .rdx).setWidth 32).toNat = n)) ∧ t.mem = s.mem) ∧
        Keep [] s t := by
  have he : (((s.gpr .rdx).setWidth 32) == BitVec.ofNat 32 n) =
      decide (((s.gpr .rdx).setWidth 32).toNat = n) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  exact WP.mono (generator_guard s (BitVec.ofNat 32 n)) fun _ ⟨⟨hg, hm⟩, k⟩ =>
    ⟨⟨hg.trans (congrArg some he), hm⟩, k⟩

end VG.Proof.Ffdh.X86_64.Generation

end

/-! ### `Ffdh.X86_64.Generation.InitCT`, which only this module used -/

section

/-! # Initialization only exposes its public pointer, bit count and u32 generator -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Generation

open VG VG.X86_64 VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Ffdh.X86_64.Generation

structure InitPublic where
  ptr : Addr
  bits : BitVec 64
  generator : BitVec 32

def InitInput (p : InitPublic) (s : State) : Prop :=
  s.gpr .rdi = p.ptr ∧ s.gpr .rsi = p.bits ∧ (s.gpr .rdx).setWidth 32 = p.generator

def InitNormalized (p : InitPublic) (s : State) : Prop :=
  s.gpr .rdi = p.ptr ∧ s.gpr .rsi = p.bits ∧ s.gpr .rdx = p.generator.setWidth 64

private theorem normalize_ok (p : InitPublic) (s : State) (h : InitInput p s) :
    WP isa (.block [.mov32 .rdx (.reg .rdx)]) s (InitNormalized p) := by
  refine WP.mono (WP.keep [.rdx] (Q := fun t =>
    t.gpr .rdx = ((s.gpr .rdx).setWidth 32).setWidth 64) (by xrun []) rfl)
    fun _ ⟨hd, k⟩ => ?_
  exact ⟨(k.gpr (by decide)).trans h.1, (k.gpr (by decide)).trans h.2.1,
    hd.trans (congrArg (BitVec.setWidth 64) h.2.2)⟩

theorem init_ct : RelCT isa (Two InitInput) init fun _ _ => True := by
  unfold init
  refine RelCT.seq (two_piece [] (fun _ _ _ _ _ _ h => by cases h)
    (by taint_decide) normalize_ok) ?_
  exact two_taint [.rdi, .rsi, .rdx] (fun _ _ _ h₁ h₂ r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    exacts [h₁.1.trans h₂.1.symm, h₁.2.1.trans h₂.2.1.symm, h₁.2.2.trans h₂.2.2.symm])
    (by taint_decide)

def initPub (s t : State) : Prop :=
  s.gpr .rdi = t.gpr .rdi ∧ s.gpr .rsi = t.gpr .rsi ∧
    (s.gpr .rdx).setWidth 32 = (t.gpr .rdx).setWidth 32

theorem init_constantTime : ConstantTime isa (fun _ => True) initPub init := by
  refine RelCT.constantTime (init_ct.mono (fun s t h => ?_) fun _ _ h => h)
  obtain ⟨_, _, hdi, hsi, hg⟩ := h
  exact ⟨⟨s.gpr .rdi, s.gpr .rsi, (s.gpr .rdx).setWidth 32⟩,
    ⟨rfl, rfl, rfl⟩, hdi.symm, hsi.symm, hg.symm⟩

end VG.Proof.Ffdh.X86_64.Generation

end

end

/-! ### `Ffdh.X86_64.Generation.InitCorrect`, which only this module used -/

section

/-! # Correct native parameter-generation initialization, including validation -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Generation

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Ffdh.X86_64.Generation

/-- The full initialization result, including invalid public inputs. -/
def InitPost (bits generator : Nat) (m : Mem) (B : Addr) (t : State) : Prop :=
  match Spec.Ffdh.parameterInit bits generator with
  | none => t.gpr .rax = 0 ∧ t.mem = cleared m B
  | some _ => t.gpr .rax = 1 ∧ t.mem = initialized m B bits

private theorem valid_init {bits generator : Nat} (hlo : 512 ≤ bits) (hhi : bits ≤ 8192)
    (hg : generator = 2 ∨ generator = 5) :
    Spec.Ffdh.parameterInit bits generator = some [Spec.Ffdh.parameterAttempts bits,
      (bits + 7) / 8, Spec.Ffdh.parameterEntropy bits] := by
  rcases hg with rfl | rfl <;> simp [Spec.Ffdh.parameterInit, hlo, hhi]

private theorem invalid_generator {bits generator : Nat} (h2 : generator ≠ 2) (h5 : generator ≠ 5) :
    Spec.Ffdh.parameterInit bits generator = none := by
  simp [Spec.Ffdh.parameterInit, h2, h5]

private theorem clear_result {s : State} {B : Addr} {bits generator : Nat} {m : Mem}
    (scr : Scr s B 128) (hdi : s.gpr .rdi = B) (hm : s.mem = m)
    (hinvalid : Spec.Ffdh.parameterInit bits generator = none) :
    WP isa clear s (InitPost bits generator m B) := by
  refine WP.mono (clear_ok scr hdi) fun t ⟨ha, ht⟩ => ?_
  simp only [InitPost, hinvalid]
  exact ⟨ha, by simpa only [hm] using ht⟩

private theorem initialize_result {s : State} {B : Addr} {bits generator : Nat} {m : Mem}
    (scr : Scr s B 128) (hdi : s.gpr .rdi = B) (hsi : s.gpr .rsi = BitVec.ofNat 64 bits)
    (hm : s.mem = m) (hlo : 512 ≤ bits) (hhi : bits ≤ 8192) (hg : generator = 2 ∨ generator = 5) :
    WP isa initializeState s (InitPost bits generator m B) := by
  refine WP.mono (initialize_ok scr hdi hsi hhi) fun t ⟨ha, ht⟩ => ?_
  simp only [InitPost, valid_init hlo hhi hg]
  exact ⟨ha, by simpa only [hm] using ht⟩

theorem generator_init_ok {s : State} {B : Addr} {bits generator : Nat} {m : Mem}
    (scr : Scr s B 128) (hdi : s.gpr .rdi = B) (hsi : s.gpr .rsi = BitVec.ofNat 64 bits)
    (hgen : ((s.gpr .rdx).setWidth 32).toNat = generator) (hm : s.mem = m)
    (hlo : 512 ≤ bits) (hhi : bits ≤ 8192) :
    WP isa checkGenerator s (InitPost bits generator m B) := by
  unfold checkGenerator
  refine WP.seq (WP.mono (generator_guard_nat s 2 (by decide)) fun u ⟨⟨he, hmem⟩, k⟩ => ?_)
  rw [hgen] at he
  have hu : u.mem = m := hmem.trans hm
  have hdu : u.gpr .rdi = B := (k.gpr (by decide)).trans hdi
  have hsu : u.gpr .rsi = BitVec.ofNat 64 bits := (k.gpr (by decide)).trans hsi
  refine WP.ite (decide (generator = 2)) he ?_ ?_
  · intro h2
    exact initialize_result (scr.congr k.2.2) hdu hsu hu hlo hhi (Or.inl (of_decide_eq_true h2))
  · intro h2
    have hn2 := of_decide_eq_false h2
    refine WP.seq (WP.mono (generator_guard_nat u 5 (by decide)) fun v ⟨⟨he5, hmem5⟩, kv⟩ => ?_)
    have hgu : ((u.gpr .rdx).setWidth 32).toNat = generator := by
      rw [k.gpr (by decide)]; exact hgen
    rw [hgu] at he5
    have hv : v.mem = m := hmem5.trans hu
    have hdv : v.gpr .rdi = B := (kv.gpr (by decide)).trans hdu
    have hsv : v.gpr .rsi = BitVec.ofNat 64 bits := (kv.gpr (by decide)).trans hsu
    refine WP.ite (decide (generator = 5)) he5 ?_ ?_
    · intro h5
      exact initialize_result ((scr.congr k.2.2).congr kv.2.2) hdv hsv hv hlo hhi
        (Or.inr (of_decide_eq_true h5))
    · intro h5
      exact clear_result ((scr.congr k.2.2).congr kv.2.2) hdv hv
        (invalid_generator hn2 (of_decide_eq_false h5))

theorem checks_ok {s : State} {B : Addr} (scr : Scr s B 128) (hdi : s.gpr .rdi = B) :
    WP isa checks s (InitPost (s.gpr .rsi).toNat ((s.gpr .rdx).setWidth 32).toNat s.mem B) := by
  let bits := (s.gpr .rsi).toNat
  let generator := ((s.gpr .rdx).setWidth 32).toNat
  change WP isa checks s (InitPost bits generator s.mem B)
  unfold checks
  refine WP.seq (WP.mono (lower_guard s) fun u ⟨⟨he, hm⟩, k⟩ => ?_)
  change eval .b u = some (decide (bits < 512)) at he
  have hdu : u.gpr .rdi = B := (k.gpr (by decide)).trans hdi
  refine WP.ite (decide (bits < 512)) he ?_ ?_
  · intro hlow
    refine clear_result (scr.congr k.2.2) hdu hm ?_
    have hn : ¬512 ≤ bits := by omega_using [of_decide_eq_true hlow]
    simp [Spec.Ffdh.parameterInit, hn]
  · intro hlow
    have hlo : 512 ≤ bits := by omega_using [of_decide_eq_false hlow]
    refine WP.seq (WP.mono (upper_guard u) fun v ⟨⟨he2, hm2⟩, kv⟩ => ?_)
    have hbu : (u.gpr .rsi).toNat = bits := by rw [k.gpr (by decide)]
    rw [hbu] at he2
    have hdv : v.gpr .rdi = B := (kv.gpr (by decide)).trans hdu
    have hmv : v.mem = s.mem := hm2.trans hm
    refine WP.ite (decide (8193 ≤ bits)) he2 ?_ ?_
    · intro hhigh
      refine clear_result ((scr.congr k.2.2).congr kv.2.2) hdv hmv ?_
      have hn : ¬bits ≤ 8192 := by omega_using [of_decide_eq_true hhigh]
      simp [Spec.Ffdh.parameterInit, hn]
    · intro hhigh
      have hhi : bits ≤ 8192 := by omega_using [of_decide_eq_false hhigh]
      refine generator_init_ok ((scr.congr k.2.2).congr kv.2.2) hdv ?_ ?_ hmv hlo hhi
      · rw [kv.gpr (by decide), k.gpr (by decide)]
        simp only [bits, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · rw [kv.gpr (by decide), k.gpr (by decide)]

theorem init_ok {s : State} {B : Addr} (scr : Scr s B 128) (hdi : s.gpr .rdi = B) :
    WP isa init s (InitPost (s.gpr .rsi).toNat ((s.gpr .rdx).setWidth 32).toNat s.mem B) := by
  unfold init
  refine WP.seq (WP.mono (WP.keep [.rdx] (Q := fun u =>
    u.gpr .rdx = ((s.gpr .rdx).setWidth 32).setWidth 64 ∧ u.mem = s.mem)
    (by xrun []) rfl) fun u ⟨⟨hdx, hm⟩, k⟩ => ?_)
  have hdu : u.gpr .rdi = B := (k.gpr (by decide)).trans hdi
  refine WP.mono (checks_ok (scr.congr k.2.2) hdu) fun t ht => ?_
  have hs : (u.gpr .rsi).toNat = (s.gpr .rsi).toNat := by rw [k.gpr (by decide)]
  have hg : ((u.gpr .rdx).setWidth 32).toNat = ((s.gpr .rdx).setWidth 32).toNat := by
    rw [hdx]
    simp only [BitVec.toNat_setWidth]
    omega_using []
  simpa only [hs, hg, hm] using ht

end VG.Proof.Ffdh.X86_64.Generation

end

end

/-! # Verified native parameter-generation initialization -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Generation

open VG VG.X86_64 VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Impl.Ffdh.X86_64.Generation

def initPre (s : State) : Prop :=
  s.rd = [] ∧ s.wr = [⟨s.gpr .rdi, 128⟩] ∧ (s.gpr .rdi).toNat + 128 ≤ 2 ^ 64 ∧
    (⟨s.gpr .rsp, 8⟩ : Region).Disjoint ⟨s.gpr .rdi, 128⟩

def initPost (s t : State) : Prop :=
  match Spec.Ffdh.parameterInit (s.gpr .rsi).toNat ((s.gpr .rdx).setWidth 32).toNat with
  | none => ((t.gpr .rax).setWidth 32).toNat = 0 ∧
      Spec.Rsa.wordsAt t.mem (s.gpr .rdi) 4 = List.replicate 4 0
  | some values => ((t.gpr .rax).setWidth 32).toNat = 1 ∧ ∃ first,
      Spec.Rsa.wordsAt t.mem (s.gpr .rdi) 4 = (values ++ [first]).map (BitVec.ofNat 64) ∧
      Proof.Ffdh.FirstAsked (s.gpr .rsi).toNat first

def initContract : Contract isa where
  pre := initPre
  post := initPost
  pub := initPub

private theorem init_values {bits generator : Nat} {values : List Nat}
    (h : Spec.Ffdh.parameterInit bits generator = some values) :
    values = [Spec.Ffdh.parameterAttempts bits, (bits + 7) / 8, Spec.Ffdh.parameterEntropy bits] ∧
      512 ≤ bits := by
  unfold Spec.Ffdh.parameterInit at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨(Option.some.inj h).symm, hc.1.1⟩
  · cases h

private theorem result_post {s t : State}
    (h : InitPost (s.gpr .rsi).toNat ((s.gpr .rdx).setWidth 32).toNat s.mem (s.gpr .rdi) t) :
    initPost s t := by
  unfold InitPost at h
  unfold initPost
  cases he : Spec.Ffdh.parameterInit (s.gpr .rsi).toNat ((s.gpr .rdx).setWidth 32).toNat with
  | none =>
    simp only [he] at h
    refine ⟨?_, ?_⟩
    · rw [h.1]; rfl
    · rw [h.2]; exact cleared_words _ _
  | some values =>
    simp only [he] at h
    obtain ⟨hv, hb⟩ := init_values he
    refine ⟨?_, _, ?_, Proof.Ffdh.firstAsked hb⟩
    · rw [h.1]; rfl
    · rw [h.2, hv]
      exact initialized_words _ _ _

theorem init_correct (s : State) (h : initPre s) :
    ∃ tr t, Exec isa init s tr t ∧ abiPreserved s t ∧ initPost s t := by
  obtain ⟨_, hwr, hroom, hret⟩ := h
  have scr : Scr s (s.gpr .rdi) 128 := Scr.of_mem (by rw [hwr]; simp) hroom
  obtain ⟨tr, t, he, hp, k⟩ := WP.keep [.rax, .rdx, .rcx, .rsi] (init_ok scr rfl) (by decide +kernel)
  have safe : SpSafe init := SpSafe.of_all (Code.all_of_spTest (by decide +kernel))
  have hd : init.x86_64Depth = 0 := rfl
  have hf := Exec.stackFrame safe he (by rw [hd]; decide)
  rw [hwr, hd] at hf
  have hr : t.mem.readW (s.gpr .rsp) 64 = s.mem.readW (s.gpr .rsp) 64 := by
    refine hf.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hret
    · exact Offset.base_disjoint_below _ (by decide)
  refine ⟨tr, t, he, abiPreserved_of_exec (by decide +kernel) he ⟨?_, hr⟩, result_post hp⟩
  intro r hr
  exact k.gpr (by revert r; decide)

private def initSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 512 | .rdx => 2 | .rsp => 0x3000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := []
  wr := [⟨0x1000, 128⟩]

theorem init_verified : Verified target init (Proof.Ffdh.parameterInitAskedContract abi) := by
  refine Verified.of_correct (k := initContract) init_correct ?_ ?_
  · intro s₁ s₂ tr₁ tr₂ t₁ t₂ _ _ hp h₁ h₂
    exact init_constantTime s₁ s₂ tr₁ tr₂ t₁ t₂ trivial trivial hp h₁ h₂
  · sig_implies [Proof.Ffdh.parameterInitAskedContract, Spec.Ffdh.parameterInitSig,
      initContract, initPre, initPost, initPub, abi, argRegs] [initSat] using initSat

end VG.Proof.Ffdh.X86_64.Generation

end

/-! # Native FFDH key-generation initialization: correctness, constant time -/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.KeyGeneration

open VG VG.X86_64 VG.Proof.Bignum VG.Proof.Bignum.X86_64 VG.Proof.MlKem.X86_64
open VG.Proof.Ffdh.X86_64.Generation (controller_store_word cleared clear_ok cleared_words)
open VG.Impl.Ffdh.X86_64.Generation (field clear)
open VG.Impl.Ffdh.X86_64.KeyGeneration

/-- The four public words of `keyInit`. -/
def keyInitialized (m : Mem) (B : Addr) (len : Nat) : Mem :=
  (((m.writeW B (BitVec.ofNat 64 128)).writeW (off B 8) (BitVec.ofNat 64 128)).writeW
    (off B 16) (BitVec.ofNat 64 len)).writeW (off B 24) (BitVec.ofNat 64 len)

theorem initialize_ok {s : State} {B : Addr} {len : Nat}
    (scr : Scr s B 128) (hdi : s.gpr .rdi = B) (hsi : s.gpr .rsi = BitVec.ofNat 64 len) :
    WP isa initializeState s fun t => t.gpr .rax = 1 ∧ t.mem = keyInitialized s.mem B len := by
  have hstore : ∀ j < 4, InRegions s.wr (off B (8 * j)) 8 :=
    fun j hj => scr.st (by omega_using [hj])
  unfold initializeState keyInitialized
  xrun [field, State.ea, off, BitVec.ofInt_natCast, hdi, hsi, hstore 0 (by decide),
    hstore 1 (by decide), hstore 2 (by decide), hstore 3 (by decide)]
  simp only [Nat.reduceMul, BitVec.add_zero]
  rfl

theorem keyInitialized_words (m : Mem) (B : Addr) (len : Nat) :
    Spec.Rsa.wordsAt (keyInitialized m B len) B 4 =
      [BitVec.ofNat 64 128, BitVec.ofNat 64 128, BitVec.ofNat 64 len, BitVec.ofNat 64 len] := by
  change [word (keyInitialized m B len) B 0, word (keyInitialized m B len) B 8,
    word (keyInitialized m B len) B 16, word (keyInitialized m B len) B 24] = _
  have hm : keyInitialized m B len =
      (((m.writeW (off B (8 * 0)) (BitVec.ofNat 64 128)).writeW
        (off B (8 * 1)) (BitVec.ofNat 64 128)).writeW
        (off B (8 * 2)) (BitVec.ofNat 64 len)).writeW
        (off B (8 * 3)) (BitVec.ofNat 64 len) := by
    simp only [keyInitialized, off, Nat.mul_zero, BitVec.add_zero]
  rw [hm]
  have hword (j : Nat) (hj : j < 16) :
      word
        ((((m.writeW (off B (8 * 0)) (BitVec.ofNat 64 128)).writeW
          (off B (8 * 1)) (BitVec.ofNat 64 128)).writeW
          (off B (8 * 2)) (BitVec.ofNat 64 len)).writeW
          (off B (8 * 3)) (BitVec.ofNat 64 len)) B (8 * j) =
        if j = 3 then BitVec.ofNat 64 len else
        if j = 2 then BitVec.ofNat 64 len else
        if j = 1 then BitVec.ofNat 64 128 else
        if j = 0 then BitVec.ofNat 64 128 else word m B (8 * j) := by
    rw [controller_store_word _ _ _ (i := 3) (by decide) hj,
      controller_store_word _ _ _ (i := 2) (by decide) hj,
      controller_store_word _ _ _ (i := 1) (by decide) hj,
      controller_store_word _ _ _ (i := 0) (by decide) hj]
  rw [hword 0 (by decide), hword 1 (by decide), hword 2 (by decide), hword 3 (by decide)]
  rfl

/-- The full initialization result, including an invalid length. -/
def InitPost (len : Nat) (m : Mem) (B : Addr) (t : State) : Prop :=
  match Spec.Ffdh.keyInit len with
  | none => t.gpr .rax = 0 ∧ t.mem = cleared m B
  | some _ => t.gpr .rax = 1 ∧ t.mem = keyInitialized m B len

private theorem compared_keep {s t : State} {r : Reg}
    (k : Keep [r] s t) (hr : t.gpr r = s.gpr r) : Keep [] s t := by
  refine ⟨fun q _ => ?_, k.2⟩
  by_cases he : q = r
  · subst he; exact hr
  · exact k.gpr (by simpa only [List.mem_singleton] using he)

private theorem lower_guard (s : State) :
    WP isa (.block [.alu .cmp .rsi (.imm 64)]) s fun t =>
      (eval .b t = some (decide ((s.gpr .rsi).toNat < 64)) ∧ t.mem = s.mem) ∧ Keep [] s t := by
  refine WP.mono (WP.keep [.rsi] (Q := fun t =>
    eval .b t = some (decide ((s.gpr .rsi).toNat < 64)) ∧ t.mem = s.mem ∧
      t.gpr .rsi = s.gpr .rsi) ?_ rfl) fun t ⟨⟨he, hm, hr⟩, k⟩ =>
        ⟨⟨he, hm⟩, compared_keep k hr⟩
  have h : BitVec.signExtend 64 (64 : BitVec 32) = (64 : BitVec 64) := by decide
  xrun [h, eval]
  rfl

private theorem upper_guard (s : State) :
    WP isa (.block [.alu .cmp .rsi (.imm 1025)]) s fun t =>
      (eval .ae t = some (decide (1025 ≤ (s.gpr .rsi).toNat)) ∧ t.mem = s.mem) ∧ Keep [] s t := by
  refine WP.mono (WP.keep [.rsi] (Q := fun t =>
    eval .ae t = some (decide (1025 ≤ (s.gpr .rsi).toNat)) ∧ t.mem = s.mem ∧
      t.gpr .rsi = s.gpr .rsi) ?_ rfl) fun t ⟨⟨he, hm, hr⟩, k⟩ =>
        ⟨⟨he, hm⟩, compared_keep k hr⟩
  have h : BitVec.signExtend 64 (1025 : BitVec 32) = (1025 : BitVec 64) := by decide
  xrun [h, eval]
  change (!decide ((s.gpr .rsi).toNat < 1025)) = decide (1025 ≤ (s.gpr .rsi).toNat)
  by_cases hb : 1025 ≤ (s.gpr .rsi).toNat
  · simp only [show ¬(s.gpr .rsi).toNat < 1025 by omega_using [hb], decide_false,
      Bool.not_false, hb, decide_true]
  · simp only [show (s.gpr .rsi).toNat < 1025 by omega_using [hb], decide_true,
      Bool.not_true, hb, decide_false]

private theorem clear_result {s : State} {B : Addr} {len : Nat} {m : Mem}
    (scr : Scr s B 128) (hdi : s.gpr .rdi = B) (hm : s.mem = m)
    (hinvalid : Spec.Ffdh.keyInit len = none) :
    WP isa clear s (InitPost len m B) := by
  refine WP.mono (clear_ok scr hdi) fun t ⟨ha, ht⟩ => ?_
  simp only [InitPost, hinvalid]
  exact ⟨ha, by simpa only [hm] using ht⟩

theorem init_ok {s : State} {B : Addr} (scr : Scr s B 128) (hdi : s.gpr .rdi = B) :
    WP isa init s (InitPost (s.gpr .rsi).toNat s.mem B) := by
  let len := (s.gpr .rsi).toNat
  change WP isa init s (InitPost len s.mem B)
  unfold init
  refine WP.seq (WP.mono (lower_guard s) fun u ⟨⟨he, hm⟩, k⟩ => ?_)
  change eval .b u = some (decide (len < 64)) at he
  have hdu : u.gpr .rdi = B := (k.gpr (by decide)).trans hdi
  refine WP.ite (decide (len < 64)) he ?_ ?_
  · intro hlow
    refine clear_result (scr.congr k.2.2) hdu hm ?_
    have hn : ¬64 ≤ len := by omega_using [of_decide_eq_true hlow]
    simp [Spec.Ffdh.keyInit, hn]
  · intro hlow
    have hlo : 64 ≤ len := by omega_using [of_decide_eq_false hlow]
    refine WP.seq (WP.mono (upper_guard u) fun v ⟨⟨he2, hm2⟩, kv⟩ => ?_)
    have hbu : (u.gpr .rsi).toNat = len := by rw [k.gpr (by decide)]
    rw [hbu] at he2
    have hdv : v.gpr .rdi = B := (kv.gpr (by decide)).trans hdu
    have hmv : v.mem = s.mem := hm2.trans hm
    refine WP.ite (decide (1025 ≤ len)) he2 ?_ ?_
    · intro hhigh
      refine clear_result ((scr.congr k.2.2).congr kv.2.2) hdv hmv ?_
      have hn : ¬len ≤ 1024 := by omega_using [of_decide_eq_true hhigh]
      simp [Spec.Ffdh.keyInit, hn]
    · intro hhigh
      have hhi : len ≤ 1024 := by omega_using [of_decide_eq_false hhigh]
      have hsv : v.gpr .rsi = BitVec.ofNat 64 len := by
        rw [kv.gpr (by decide), k.gpr (by decide)]
        simp only [len, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      refine WP.mono (initialize_ok ((scr.congr k.2.2).congr kv.2.2) hdv hsv) fun t ⟨ha, ht⟩ => ?_
      have hv : Spec.Ffdh.keyInit len = some [128, 128, len, len] := by
        simp [Spec.Ffdh.keyInit, hlo, hhi]
      simp only [InitPost, hv]
      exact ⟨ha, by simpa only [hmv] using ht⟩

def initPre (s : State) : Prop :=
  s.rd = [] ∧ s.wr = [⟨s.gpr .rdi, 128⟩] ∧ (s.gpr .rdi).toNat + 128 ≤ 2 ^ 64 ∧
    (⟨s.gpr .rsp, 8⟩ : Region).Disjoint ⟨s.gpr .rdi, 128⟩

def initPost (s t : State) : Prop :=
  match Spec.Ffdh.keyInit (s.gpr .rsi).toNat with
  | none => ((t.gpr .rax).setWidth 32).toNat = 0 ∧
      Spec.Rsa.wordsAt t.mem (s.gpr .rdi) 4 = List.replicate 4 0
  | some values => ((t.gpr .rax).setWidth 32).toNat = 1 ∧
      Spec.Rsa.wordsAt t.mem (s.gpr .rdi) 4 = values.map (BitVec.ofNat 64)

def initPub (s t : State) : Prop := s.gpr .rdi = t.gpr .rdi ∧ s.gpr .rsi = t.gpr .rsi

def initContract : Contract isa where
  pre := initPre
  post := initPost
  pub := initPub

private theorem result_post {s t : State}
    (h : InitPost (s.gpr .rsi).toNat s.mem (s.gpr .rdi) t) : initPost s t := by
  unfold InitPost at h
  unfold initPost
  cases he : Spec.Ffdh.keyInit (s.gpr .rsi).toNat with
  | none =>
    simp only [he] at h
    refine ⟨?_, ?_⟩
    · rw [h.1]; rfl
    · rw [h.2]; exact cleared_words _ _
  | some values =>
    simp only [he] at h
    have hv : values = [128, 128, (s.gpr .rsi).toNat, (s.gpr .rsi).toNat] := by
      unfold Spec.Ffdh.keyInit at he
      split at he
      · exact (Option.some.inj he).symm
      · cases he
    refine ⟨?_, ?_⟩
    · rw [h.1]; rfl
    · rw [h.2, hv, keyInitialized_words]
      rfl

theorem init_correct (s : State) (h : initPre s) :
    ∃ tr t, Exec isa init s tr t ∧ abiPreserved s t ∧ initPost s t := by
  obtain ⟨_, hwr, hroom, hret⟩ := h
  have scr : Scr s (s.gpr .rdi) 128 := Scr.of_mem (by rw [hwr]; simp) hroom
  obtain ⟨tr, t, he, hp, k⟩ := WP.keep [.rax, .rsi] (init_ok scr rfl) (by decide +kernel)
  have safe : SpSafe init := SpSafe.of_all (Code.all_of_spTest (by decide +kernel))
  have hd : init.x86_64Depth = 0 := rfl
  have hf := Exec.stackFrame safe he (by rw [hd]; decide)
  rw [hwr, hd] at hf
  have hr : t.mem.readW (s.gpr .rsp) 64 = s.mem.readW (s.gpr .rsp) 64 := by
    refine hf.readW (r := ⟨s.gpr .rsp, 8⟩) (Region.contains_self _ _) (fun r hr => ?_) (by decide)
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hret
    · exact Offset.base_disjoint_below _ (by decide)
  refine ⟨tr, t, he, abiPreserved_of_exec (by decide +kernel) he ⟨?_, hr⟩, result_post hp⟩
  intro r hr
  exact k.gpr (by revert r; decide)

def InitInput (p : Addr × BitVec 64) (s : State) : Prop := s.gpr .rdi = p.1 ∧ s.gpr .rsi = p.2

theorem init_constantTime : ConstantTime isa (fun _ => True) initPub init := by
  have ct : RelCT isa (Two InitInput) init fun _ _ => True :=
    two_taint [.rdi, .rsi] (fun _ _ _ h₁ h₂ r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      exacts [h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm]) (by taint_decide)
  refine RelCT.constantTime (ct.mono (fun s t h => ?_) fun _ _ h => h)
  obtain ⟨_, _, hdi, hsi⟩ := h
  exact ⟨(s.gpr .rdi, s.gpr .rsi), ⟨rfl, rfl⟩, hdi.symm, hsi.symm⟩

private def initSat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 64 | .rsp => 0x3000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := []
  wr := [⟨0x1000, 128⟩]

theorem init_verified : Verified target init (Spec.Ffdh.keyInitContract abi) := by
  refine Verified.of_correct (k := initContract) init_correct ?_ ?_
  · intro s₁ s₂ tr₁ tr₂ t₁ t₂ _ _ hp h₁ h₂
    exact init_constantTime s₁ s₂ tr₁ tr₂ t₁ t₂ trivial trivial hp h₁ h₂
  · sig_implies [Spec.Ffdh.keyInitContract, Spec.Ffdh.keyInitSig,
      initContract, initPre, initPost, initPub, abi, argRegs] [initSat] using initSat

end VG.Proof.Ffdh.X86_64.KeyGeneration

end

/-!
# FFDH's `init` functions on x86-64, without secret residue

`vg_ffdh_parameter_generation_init` and `vg_ffdh_key_generation_init`, each
followed by its cleanup, which clears every register it may write
(`X86_64.Scrub.verifiedScrubbedAll`; they use no stack). Their
postconditions read the memory on return only within the state
(`wordsAt_congr`).
-/

@[expose] public section

namespace VG.Proof.Ffdh.X86_64.Scrub

open VG.X86_64 VG.X86_64.Scrub

/-- `n` words at `q` are the same in two memories that agree on the `N`
bytes at `q`, `8 * n ≤ N`. -/
theorem wordsAt_congr {m₁ m₂ : Mem} {q : Addr} {k N : Nat} (hk : 8 * k ≤ N) (hN : N < 2 ^ 64)
    (h : ∀ a, Region.Contains ⟨q, N⟩ a 1 → m₁ a = m₂ a) :
    Spec.Rsa.wordsAt m₂ q k = Spec.Rsa.wordsAt m₁ q k :=
  List.map_congr_left fun i hi => Mem.readW_congr fun t ht => by
    have := List.mem_range.mp hi
    rw [Offset.add_add]
    exact (h _ (Offset.contains_base _ (by omega_using [hk, ht, this]) (by omega_using [hk, hN, ht, this]))).symm

theorem parameterInitOut : PostOut (Proof.Ffdh.parameterInitAskedContract abi) (Spec.Ffdh.parameterInitSig.retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨a0, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 2) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨a1, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨a2, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [Spec.Ffdh.parameterInitSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, Elem.size] at hb
    have hw := wordsAt_congr (k := 4) (by decide) (by decide) hb
    change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _] _ _ _ m₁ r at h
    change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _, _] _ _ _ m₂ r
    dsimp only [Curry.apply] at h ⊢
    rw [show ArgWord.addr.ofRaw a0 = a0 from rfl, hw]; exact h

theorem parameterInit_codeSp : Impl.Ffdh.X86_64.Generation.init.all (fun i => !isa.writesSp i) = true := by
  sp_safe

/-- `Proof.Ffdh.parameterInitAskedApi`'s function as emitted (`Impl.Ffdh.X86_64.Fn.parameterInit`) meets its
contract in constant time and returns without secret residue. -/
theorem parameterInit_asked :
    VerifiedScrubbed target Impl.Ffdh.X86_64.Fn.parameterInit (Proof.Ffdh.parameterInitAskedApi.contract X86_64.abi 0) 32 :=
  verifiedScrubbedAll (api := Proof.Ffdh.parameterInitAskedApi)
    { code := Impl.Ffdh.X86_64.Generation.init, verified := Generation.init_verified, spSafe := parameterInit_codeSp }
    .sse parameterInitOut

theorem parameterInit_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.X86_64.Fn.parameterInit
      (Spec.Ffdh.parameterInitContract X86_64.abi) 32 :=
  Proof.Ffdh.parameterInit_imp parameterInit_asked id

theorem parameterInit_public :
    Spec.Ffdh.parameterInitOut.Of X86_64.abi Impl.Ffdh.X86_64.Fn.parameterInit
      (Spec.Ffdh.parameterInitContract X86_64.abi) :=
  Proof.Ffdh.parameterInit_public parameterInit_asked

theorem parameterInit_spSafe : Impl.Ffdh.X86_64.Fn.parameterInit.all (fun i => !isa.writesSp i) = true :=
  scrubKs_spSafe parameterInit_codeSp

theorem keyInitOut : PostOut (Spec.Ffdh.keyInitContract abi) (Spec.Ffdh.keyInitSig.retBits 64) :=
  postOut_of_local ScrubAbi.plain fun vs m m₁ m₂ r hlen hb h => by
    obtain ⟨a0, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 1) hlen
    replace hlen := Nat.succ.inj hlen
    obtain ⟨a1, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
    simp only [Spec.Ffdh.keyInitSig, Sig.bufs, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, Elem.size] at hb
    have hw := wordsAt_congr (k := 4) (by decide) (by decide) hb
    change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _] _ _ _ m₁ r at h
    change @Curry.apply (Mem → Mem → BitVec _ → Prop) [_, _] _ _ _ m₂ r
    dsimp only [Curry.apply] at h ⊢
    rw [show ArgWord.addr.ofRaw a0 = a0 from rfl, hw]; exact h

theorem keyInit_codeSp : Impl.Ffdh.X86_64.KeyGeneration.init.all (fun i => !isa.writesSp i) = true := by sp_safe

/-- `Spec.Ffdh.keyInitApi`'s function as emitted (`Impl.Ffdh.X86_64.Fn.keyInit`) meets its contract in
constant time and returns without secret residue. -/
theorem keyInit_scrubbed :
    VerifiedScrubbed target Impl.Ffdh.X86_64.Fn.keyInit (Spec.Ffdh.keyInitApi.contract X86_64.abi 0) 32 :=
  verifiedScrubbedAll (api := Spec.Ffdh.keyInitApi)
    { code := Impl.Ffdh.X86_64.KeyGeneration.init, verified := KeyGeneration.init_verified, spSafe := keyInit_codeSp }
    .sse keyInitOut

theorem keyInit_spSafe : Impl.Ffdh.X86_64.Fn.keyInit.all (fun i => !isa.writesSp i) = true :=
  scrubKs_spSafe keyInit_codeSp

end VG.Proof.Ffdh.X86_64.Scrub
