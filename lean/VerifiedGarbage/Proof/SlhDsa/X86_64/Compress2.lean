module

-- separate module: the compression of two messages alone, rebuilt only when it changes

public import VerifiedGarbage.Impl.SlhDsa.X86_64.Compress2
public import VerifiedGarbage.Proof.Sha256.X86_64.ShaNi.Compress
public import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.Call
public import VerifiedGarbage.Proof.Framework.X86_64.Steps
import VerifiedGarbage.Proof.SlhDsa.X86_64.CountLoop
import VerifiedGarbage.Proof.Sha256.Stream
import VerifiedGarbage.Proof.Sha256.Md
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Framework.X86_64.Exec

/-!
# SLH-DSA on x86-64: two SHA-256 messages at once, correctness

`Impl/SlhDsa/X86_64/Compress2.lean` updates each of its two hash values with
its own blocks (`compress2_ok`). A step does four rounds of one message
(`step_ok`): what the rounds so far have computed for a message (`Ln`) is in
registers of its own, so a step of the other message keeps it.
-/

@[expose] public section

namespace VG.Proof.SlhDsa.X86_64.Compress2

open VG VG.X86_64 VG.X86_64.Steps
open VG.Impl.SlhDsa.X86_64.Compress2
open VG.Impl.Sha256.X86_64.ShaNi (at_ kName kTable kQuad bswapMask)
open VG.Proof.Sha256.X86_64.ShaNi (abef cdgh quad ea_at ofInt_natCast' kTable_quad kTable_mask tbl_exec rounds_four
  kq_quad rnds2_eq cdgh_two load_quad schedule_eq stateAt_lo stateAt_hi stateAt_store paddd_abef paddd_cdgh)
open VG.Proof.Sha256 (roundKW)
open VG.Spec.Sha256 (HashValue Word Block K W stateAt blockAt compressBlocks compress)

/-! ## The registers -/

/-- One of the two messages. -/
def Is (u : Msg) : Prop := u = fst ∨ u = snd

/-- The registers a step of `u` writes. -/
def touched (u : Msg) : List XReg := [.xmm0, .xmm7, u.s1, u.s2, u.m 0, u.m 1, u.m 2, u.m 3]

theorem m_mod {u : Msg} (hu : Is u) (c i : Nat) : u.m (4 * c + i) = u.m i := by
  rcases hu with rfl | rfl <;> simp only [fst, snd, Nat.mul_add_mod]

theorem m_mem {u : Msg} (hu : Is u) (k : Nat) : u.m k ∈ touched u := by
  have e := m_mod hu (k / 4) (k % 4)
  rw [Nat.div_add_mod] at e
  rw [e]
  have key : ∀ j < 4, u.m j ∈ touched u := by rcases hu with rfl | rfl <;> decide
  exact key _ (Nat.mod_lt _ (by decide))

theorem nodup {u : Msg} (hu : Is u) (n : Nat) :
    [u.m n, u.m (n + 1), u.m (n + 2), u.m (n + 3), .xmm0, u.s1, u.s2, .xmm7, .xmm8].Nodup := by
  have e : ∀ k, u.m (n + k) = u.m (n % 4 + k) := fun k => by
    rw [← m_mod hu (n / 4) (n % 4 + k), ← Nat.add_assoc, Nat.div_add_mod]
  have key : ∀ c < 4, [u.m c, u.m (c + 1), u.m (c + 2), u.m (c + 3), .xmm0, u.s1, u.s2, .xmm7, .xmm8].Nodup := by
    rcases hu with rfl | rfl <;> decide
  have e₀ := e 0
  simp only [Nat.add_zero] at e₀
  rw [e₀, e 1, e 2, e 3]
  exact key _ (Nat.mod_lt _ (by decide))

/-- The registers of one message that the rounds of the other keep. -/
theorem apart : (∀ r ∈ [snd.s1, snd.s2, snd.m 0, snd.m 1, snd.m 2, snd.m 3, .xmm8], r ∉ touched fst) ∧
    ∀ r ∈ [fst.s1, fst.s2, fst.m 0, fst.m 1, fst.m 2, fst.m 3, .xmm8], r ∉ touched snd := by decide

/-! ## A step -/

/-- What a step changes: `rs` and nothing else but the flags. -/
structure Keep (rs : List XReg) (s s' : State) : Prop where
  xmm : ∀ r, r ∉ rs → s'.xmm r = s.xmm r
  gpr : s'.gpr = s.gpr
  mem : s'.mem = s.mem
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr

theorem Keep.trans {rs : List XReg} {s t v : State} (h₁ : Keep rs s t) (h₂ : Keep rs t v) : Keep rs s v :=
  ⟨fun r h => (h₂.xmm r h).trans (h₁.xmm r h), h₂.gpr.trans h₁.gpr, h₂.mem.trans h₁.mem, h₂.rd.trans h₁.rd, h₂.wr.trans h₁.wr⟩

/-- What rounds `0 … 4n-1` of the block `M` of `u` leave, from the hash value `H`. -/
structure Ln (u : Msg) (H : HashValue) (M : Block) (n : Nat) (s : State) : Prop where
  x1 : s.xmm u.s1 = abef (Spec.Sha256.rounds H M (4 * n))
  x2 : s.xmm u.s2 = cdgh (Spec.Sha256.rounds H M (4 * n))
  msgs : ∀ k < n, n ≤ k + 4 → s.xmm (u.m k) = quad M k

/-- A step of the other message keeps it. -/
theorem Ln.keep {u v : Msg} (h : u = fst ∧ v = snd ∨ u = snd ∧ v = fst) {H : HashValue} {M : Block} {n : Nat}
    {s s' : State} (hl : Ln u H M n s) (hk : Keep (touched v) s s') : Ln u H M n s' := by
  have hu : Is u := h.elim (fun h => .inl h.1) fun h => .inr h.1
  have key : u.s1 ∉ touched v ∧ u.s2 ∉ touched v ∧ ∀ j < 4, u.m j ∉ touched v := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  refine ⟨by rw [hk.xmm _ key.1, hl.x1], by rw [hk.xmm _ key.2.1, hl.x2], fun k h₁ h₂ => ?_⟩
  rw [hk.xmm _ ?_, hl.msgs k h₁ h₂]
  have e := m_mod hu (k / 4) (k % 4)
  rw [Nat.div_add_mod] at e
  rw [e]; exact key.2.2 _ (Nat.mod_lt _ (by decide))

theorem words_ok {u : Msg} (hu : Is u) (i : Nat) (s : State)
    (hin : InRegions (s.rd ++ s.wr) (s.gpr .rsi + BitVec.ofInt 64 ((u.buf + 16 * i : Nat) : Int)) 16) :
    WP isa (.block (words u i)) s fun s' =>
      s'.xmm (u.m i) = XBinOp.eval .pshufb
        (s.mem.readW (s.gpr .rsi + BitVec.ofInt 64 ((u.buf + 16 * i : Nat) : Int)) 128) (s.xmm .xmm8) ∧
      Keep [.xmm7, u.m i] s s' := by
  have hd := nodup hu i
  have hd'' := VG.nodup_reverse hd
  apply WP.of_runBlock
  simp only [words]
  generalize u.m i = x₀ at *
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append] at hd hd''
  simp only [↓reduceIte, runBlock_cons, runStep_some, runBlock_nil, reduceExec, XOp.exec,
    isa, RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne,
    not_false_eq_true, State.load128, ea_at, hin,
    hd'',
    Option.map_some, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, ⟨fun r h0 => ?_, rfl, rfl, rfl, rfl⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h0
  simp only [RegUpd.xmm_setXmm_of_ne, h0, not_false_eq_true]

theorem sched_ok {u : Msg} (hu : Is u) (n : Nat) (s : State) (a b c d : BitVec 128)
    (ha : s.xmm (u.m n) = a) (hb : s.xmm (u.m (n + 1)) = b) (hc : s.xmm (u.m (n + 2)) = c)
    (hd' : s.xmm (u.m (n + 3)) = d) :
    WP isa (.block (sched u n)) s fun s' =>
      s'.xmm (u.m n) = sha256Msg2 (XBinOp.eval .paddd (XBinOp.eval .sha256msg1 a b) (alignRight d c 4)) d ∧
      Keep [.xmm7, u.m n] s s' := by
  have hd := nodup hu n
  have hd'' := VG.nodup_reverse hd
  apply WP.of_runBlock
  simp only [sched]
  generalize u.m n = x₀ at *
  generalize u.m (n + 1) = x₁ at *
  generalize u.m (n + 2) = x₂ at *
  generalize u.m (n + 3) = x₃ at *
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append] at hd hd''
  simp only [runBlock_cons, runStep_some, runBlock_nil, reduceExec, XOp.exec,
    isa, RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne,
    not_false_eq_true, hd, hd'', ha, hb, hc, hd',
    eval_movdqa, eval_sha256msg2,
    Option.some.injEq, exists_eq_left']
  refine ⟨trivial, fun r h0 => ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h0
  simp only [RegUpd.xmm_setXmm_of_ne, h0, not_false_eq_true]

/-- The constants of the `i`-th four rounds from `64·c` on in the table. -/
theorem kload_exec (s : State) {c i : Nat} (hc : c < 4) (hi : i < 4) (hrax : s.gpr .rax = s.syms kName)
    (hrcx : s.gpr .rcx = BitVec.ofNat 64 (64 * c)) :
    exec (.movdquTbl .xmm0 { base := .rax, index := some .rcx, scale := 1, disp := ((16 * i : Nat) : Int) } kName kTable) s =
      some (s.setXmm .xmm0 (kQuad (4 * (4 * c + i)))) := by
  have hoff : (s.ea { base := .rax, index := some .rcx, scale := 1, disp := ((16 * i : Nat) : Int) } - s.syms kName).toNat =
      16 * (4 * c + i) := by
    simp only [State.ea, hrax, hrcx, BitVec.mul_one, ofInt_natCast']
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hlen : kTable.length = 34 := by simp [kTable]
  simp only [reduceExec, hrax, hoff, hlen]
  rw [ite_eq_left ⟨trivial, by omega, by omega⟩, show 16 * (4 * c + i) / 8 = 2 * (4 * c + i) by omega]
  exact congrArg (fun q => some (s.setXmm .xmm0 q)) (kTable_quad (by omega))

theorem rounds4_ok {u : Msg} (hu : Is u) {c i : Nat} (hc : c < 4) (hi : i < 4) (s : State) {H : HashValue} {M : Block}
    (h1 : s.xmm u.s1 = abef (Spec.Sha256.rounds H M (4 * (4 * c + i))))
    (h2 : s.xmm u.s2 = cdgh (Spec.Sha256.rounds H M (4 * (4 * c + i)))) (hq : s.xmm (u.m i) = quad M (4 * c + i))
    (hrax : s.gpr .rax = s.syms kName) (hrcx : s.gpr .rcx = BitVec.ofNat 64 (64 * c)) :
    WP isa (.block (rounds4 u i)) s fun s' =>
      s'.xmm u.s1 = abef (Spec.Sha256.rounds H M (4 * (4 * c + i + 1))) ∧
      s'.xmm u.s2 = cdgh (Spec.Sha256.rounds H M (4 * (4 * c + i + 1))) ∧ Keep [.xmm0, u.s1, u.s2] s s' := by
  have hd := nodup hu i
  have hd'' := VG.nodup_reverse hd
  refine WP.block_cons_iff.mpr ⟨_, kload_exec s hc hi hrax hrcx, ?_⟩
  obtain ⟨k0, k1, k2, k3⟩ := kq_quad (4 * c + i) M
  have r1 := rnds2_eq (Spec.Sha256.rounds H M (4 * (4 * c + i))) _ k0 k1
  have r2 := rnds2_eq (roundKW (roundKW (Spec.Sha256.rounds H M (4 * (4 * c + i))) (K (4 * (4 * c + i))) (W M (4 * (4 * c + i))))
    (K (4 * (4 * c + i) + 1)) (W M (4 * (4 * c + i) + 1))) _ k2 k3
  rw [cdgh_two] at r2
  rw [rounds_four]
  apply WP.of_runBlock
  generalize u.m i = x at *
  generalize u.s1 = y₁ at *
  generalize u.s2 = y₂ at *
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append] at hd hd''
  simp only [runBlock_cons, runStep_some, runBlock_nil, reduceExec, XOp.exec,
    isa, RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne,
    not_false_eq_true, hd, hd'', h1, h2, hq, r1, r2,
    Option.some.injEq, exists_eq_left']
  refine ⟨trivial, (cdgh_two _ _ _ _ _).symm, fun r h0 => ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h0
  simp only [RegUpd.xmm_setXmm_of_ne, h0, not_false_eq_true]

theorem Keep.mono {rs rs' : List XReg} {s s' : State} (h : Keep rs s s') (hr : ∀ r ∈ rs, r ∈ rs') : Keep rs' s s' :=
  ⟨fun r h' => h.xmm r fun c => h' (hr r c), h.gpr, h.mem, h.rd, h.wr⟩

/-- Four rounds of `u`, whose words `w` computes. -/
theorem step_ok {u : Msg} (hu : Is u) {c i : Nat} (hc : c < 4) (hi : i < 4) {H : HashValue} {M : Block} {w : List Instr}
    {s : State} (hl : Ln u H M (4 * c + i) s) (hrax : s.gpr .rax = s.syms kName) (hrcx : s.gpr .rcx = BitVec.ofNat 64 (64 * c))
    (hw : WP isa (.block w) s fun s' => s'.xmm (u.m i) = quad M (4 * c + i) ∧ Keep [.xmm7, u.m i] s s') :
    WP isa (.block (w ++ rounds4 u i)) s fun s' => Ln u H M (4 * c + i + 1) s' ∧ Keep (touched u) s s' := by
  have hd := nodup hu (4 * c + i)
  have hd'' := VG.nodup_reverse hd
  have hm := m_mod hu c i
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, hm] at hd hd''
  refine WP.block_append (WP.mono_syms hw fun t ⟨q, k⟩ sy => ?_)
  have k1 : t.xmm u.s1 = s.xmm u.s1 := k.xmm _ (by simp [hd, hd''])
  have k2 : t.xmm u.s2 = s.xmm u.s2 := k.xmm _ (by simp [hd, hd''])
  refine WP.mono (rounds4_ok hu hc hi t (H := H) (M := M) (by rw [k1, hl.x1]) (by rw [k2, hl.x2]) q
    (by rw [k.gpr, sy, hrax]) (by rw [k.gpr, hrcx])) fun v ⟨e1, e2, k'⟩ => ⟨⟨e1, e2, fun j h₁ h₂ => ?_⟩, ?_⟩
  · have hdj := nodup hu j
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hdj
    rw [k'.xmm _ (by simp [hdj])]
    by_cases e : j = 4 * c + i
    · rw [e, hm]; exact q
    · rw [k.xmm _ ?_]
      · exact hl.msgs j (by omega) (by omega)
      · rw [← hm]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨by simp [hdj], ?_⟩
        rcases (by omega : 4 * c + i = j + 1 ∨ 4 * c + i = j + 2 ∨ 4 * c + i = j + 3) with h | h | h <;> rw [h]
        · exact hdj.1.1
        · exact hdj.1.2.1
        · exact hdj.1.2.2.1
  · refine (k.mono fun r hr => ?_).trans (k'.mono fun r hr => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · simp [touched]
      · exact m_mem hu i
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [touched]

/-! ## Sixteen rounds of both -/

/-- Every register that the rounds write. -/
def all : List XReg := touched fst ++ touched snd

/-- Both messages after rounds `0 … 4n-1`. -/
def Two (hv : Msg → HashValue) (bl : Msg → Block) (n : Nat) (s₀ s : State) : Prop :=
  (∀ u, Is u → Ln u (hv u) (bl u) n s) ∧ Keep all s₀ s

theorem rounds16_ok {hv : Msg → HashValue} {bl : Msg → Block} {w : Msg → Nat → List Instr} {s₀ : State} {c : Nat} (hc : c < 4)
    (hrax : s₀.gpr .rax = s₀.syms kName) (hrcx : s₀.gpr .rcx = BitVec.ofNat 64 (64 * c))
    (hw : ∀ u, Is u → ∀ i < 4, ∀ s, Ln u (hv u) (bl u) (4 * c + i) s → Keep all s₀ s →
      WP isa (.block (w u i)) s fun s' => s'.xmm (u.m i) = quad (bl u) (4 * c + i) ∧ Keep [.xmm7, u.m i] s s')
    (h₀ : ∀ u, Is u → Ln u (hv u) (bl u) (4 * c) s₀) :
    WP isa (.block (rounds16 w)) s₀ (Two hv bl (4 * (c + 1)) s₀) := by
  have key : ∀ i ≤ 4, WP isa (.block ((List.range i).flatMap fun i => (w fst i ++ rounds4 fst i) ++ (w snd i ++ rounds4 snd i)))
      s₀ (Two hv bl (4 * c + i) s₀) := by
    intro i
    induction i with
    | zero => intro _; exact WP.block_nil ⟨h₀, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
    | succ i ih =>
      intro hi
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      refine WP.block_append (WP.mono_syms (ih (by omega)) fun s ⟨hl, hk⟩ sy => ?_)
      refine WP.block_append (WP.mono_syms (step_ok (.inl rfl) hc (by omega) (hl _ (.inl rfl)) (by rw [hk.gpr, sy, hrax])
        (by rw [hk.gpr, hrcx]) (hw _ (.inl rfl) i (by omega) s (hl _ (.inl rfl)) hk)) fun t ⟨l₁, k₁⟩ sy₁ => ?_)
      have k₁' : Keep all s₀ t := hk.trans (k₁.mono fun r h => List.mem_append_left _ h)
      have l₂ := (hl _ (.inr rfl)).keep (.inr ⟨rfl, rfl⟩) k₁
      refine WP.mono (step_ok (.inr rfl) hc (by omega) l₂ (by rw [k₁'.gpr, sy₁, sy, hrax])
        (by rw [k₁'.gpr, hrcx]) (hw _ (.inr rfl) i (by omega) t l₂ k₁')) fun v ⟨l₃, k₃⟩ => ⟨fun u hu => ?_, ?_⟩
      · rcases hu with rfl | rfl
        · exact l₁.keep (.inl ⟨rfl, rfl⟩) k₃
        · exact l₃
      · exact k₁'.trans (k₃.mono fun r h => List.mem_append_right _ h)
  exact key 4 (Nat.le_refl _)

/-! ## The hash values -/

theorem load_ok {u : Msg} (hu : Is u) (s : State)
    (hlo : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofInt 64 ((u.st : Nat) : Int)) 16)
    (hhi : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofInt 64 ((u.st + 16 : Nat) : Int)) 16) :
    WP isa (.block (load u)) s fun s' =>
      s'.xmm u.s1 = abef (stateAt s.mem (s.gpr .rdi + BitVec.ofNat 64 u.st)) ∧
      s'.xmm u.s2 = cdgh (stateAt s.mem (s.gpr .rdi + BitVec.ofNat 64 u.st)) ∧ Keep (touched u) s s' := by
  have hd := nodup hu 0
  have hd'' := VG.nodup_reverse hd
  have e₀ : s.gpr .rdi + BitVec.ofInt 64 ((u.st : Nat) : Int) =
      s.gpr .rdi + BitVec.ofNat 64 u.st + BitVec.ofInt 64 ((0 : Nat) : Int) := by
    rw [ofInt_natCast']; simp
  have e₁ : s.gpr .rdi + BitVec.ofInt 64 ((u.st + 16 : Nat) : Int) =
      s.gpr .rdi + BitVec.ofNat 64 u.st + BitVec.ofInt 64 ((16 : Nat) : Int) := by
    rw [ofInt_natCast', ofInt_natCast', BitVec.ofNat_add, BitVec.add_assoc]
  have ht : u.s1 ∈ touched u ∧ u.s2 ∈ touched u ∧ .xmm7 ∈ touched u := by simp [touched]
  rw [e₀] at hlo; rw [e₁] at hhi
  apply WP.of_runBlock
  simp only [load]
  generalize touched u = T at *
  generalize u.s1 = y₁ at *
  generalize u.s2 = y₂ at *
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append] at hd hd''
  simp only [↓reduceIte, runBlock_cons, runStep_some, runBlock_nil, reduceExec, XOp.exec,
    isa, RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne, RegUpd.gpr_setXmm, RegUpd.mem_setXmm,
    RegUpd.rd_setXmm, RegUpd.wr_setXmm,
    not_false_eq_true, State.load128, ea_at, e₀, e₁, hlo, hhi, hd, hd'', eval_movdqa,
    Option.map_some, Option.some.injEq, exists_eq_left']
  refine ⟨?_, ?_, ⟨fun r h0 => ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [punpcklqdq_eq, shufDwords_b1, dword_ofDwords_0, dword_ofDwords_1,
      abef, stateAt_lo _ _ (show 0 < 4 by decide),
      stateAt_lo _ _ (show 1 < 4 by decide), stateAt_hi _ _ (show 0 < 4 by decide),
      stateAt_hi _ _ (show 1 < 4 by decide)]
  · simp only [punpckhqdq_eq, shufDwords_b1,
      dword_ofDwords_2, dword_ofDwords_3, cdgh, stateAt_lo _ _ (show 2 < 4 by decide),
      stateAt_lo _ _ (show 3 < 4 by decide), stateAt_hi _ _ (show 2 < 4 by decide),
      stateAt_hi _ _ (show 3 < 4 by decide)]
  · have n1 : r ≠ y₁ := fun e => h0 (e ▸ ht.1)
    have n2 : r ≠ y₂ := fun e => h0 (e ▸ ht.2.1)
    have n7 : r ≠ .xmm7 := fun e => h0 (e ▸ ht.2.2)
    simp only [RegUpd.xmm_setXmm_of_ne, n1, n2, n7, not_false_eq_true]
  all_goals simp only [RegUpd.gpr_setXmm, RegUpd.mem_setXmm, RegUpd.rd_setXmm, RegUpd.wr_setXmm]

theorem add_ok {u : Msg} (hu : Is u) (s : State) {v : HashValue} (h1 : s.xmm u.s1 = abef v) (h2 : s.xmm u.s2 = cdgh v)
    (hlo : InRegions s.wr (s.gpr .rdi + BitVec.ofInt 64 ((u.st : Nat) : Int)) 16)
    (hhi : InRegions s.wr (s.gpr .rdi + BitVec.ofInt 64 ((u.st + 16 : Nat) : Int)) 16) :
    WP isa (.block (add u)) s fun s' =>
      (∃ x y : BitVec 128, s'.mem = (s.mem.writeW (s.gpr .rdi + BitVec.ofNat 64 u.st + BitVec.ofInt 64 ((0 : Nat) : Int)) x).writeW
        (s.gpr .rdi + BitVec.ofNat 64 u.st + BitVec.ofInt 64 ((16 : Nat) : Int)) y) ∧
      stateAt s'.mem (s.gpr .rdi + BitVec.ofNat 64 u.st) =
        Vector.zipWith (· + ·) v (stateAt s.mem (s.gpr .rdi + BitVec.ofNat 64 u.st)) ∧
      (∀ r, r ∉ touched u → s'.xmm r = s.xmm r) ∧ s'.gpr = s.gpr ∧ s'.rd = s.rd ∧ s'.wr = s.wr := by
  have hd := nodup hu 0
  have hd'' := VG.nodup_reverse hd
  have e₀ : s.gpr .rdi + BitVec.ofInt 64 ((u.st : Nat) : Int) =
      s.gpr .rdi + BitVec.ofNat 64 u.st + BitVec.ofInt 64 ((0 : Nat) : Int) := by
    rw [ofInt_natCast']; simp
  have e₁ : s.gpr .rdi + BitVec.ofInt 64 ((u.st + 16 : Nat) : Int) =
      s.gpr .rdi + BitVec.ofNat 64 u.st + BitVec.ofInt 64 ((16 : Nat) : Int) := by
    rw [ofInt_natCast', ofInt_natCast', BitVec.ofNat_add, BitVec.add_assoc]
  have ht : u.s1 ∈ touched u ∧ .xmm0 ∈ touched u ∧ .xmm7 ∈ touched u := by simp [touched]
  rw [e₀] at hlo; rw [e₁] at hhi
  have rlo : InRegions (s.rd ++ s.wr) _ 16 := let ⟨r, hr, hc⟩ := hlo; ⟨r, List.mem_append_right _ hr, hc⟩
  have rhi : InRegions (s.rd ++ s.wr) _ 16 := let ⟨r, hr, hc⟩ := hhi; ⟨r, List.mem_append_right _ hr, hc⟩
  apply WP.of_runBlock
  simp only [add]
  generalize touched u = T at *
  generalize u.s1 = y₁ at *
  generalize u.s2 = y₂ at *
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append] at hd hd''
  simp only [↓reduceIte, runBlock_cons, runStep_some, runBlock_nil, reduceExec, XOp.exec,
    isa, RegUpd.xmm_setXmm_self, RegUpd.xmm_setXmm_of_ne, RegUpd.gpr_setXmm, RegUpd.mem_setXmm,
    RegUpd.rd_setXmm, RegUpd.wr_setXmm,
    not_false_eq_true, State.load128, State.store128, ea_at, e₀, e₁, hlo, hhi, rlo, rhi, hd, hd'', h1, h2, eval_movdqa,
    Option.map_some, Option.some.injEq, exists_eq_left']
  refine ⟨⟨_, _, rfl⟩, ?_, fun r h0 => ?_, trivial, trivial, trivial⟩
  · rw [stateAt_store]
    simp only [punpcklqdq_eq, punpckhqdq_eq, shufDwords_b1, reduceXBinOpEval, dword_ofDwords_0, dword_ofDwords_1,
      dword_ofDwords_2, dword_ofDwords_3, abef, cdgh, stateAt_lo _ _ (show 0 < 4 by decide),
      stateAt_lo _ _ (show 1 < 4 by decide), stateAt_lo _ _ (show 2 < 4 by decide),
      stateAt_lo _ _ (show 3 < 4 by decide), stateAt_hi _ _ (show 0 < 4 by decide),
      stateAt_hi _ _ (show 1 < 4 by decide), stateAt_hi _ _ (show 2 < 4 by decide),
      stateAt_hi _ _ (show 3 < 4 by decide)]
    apply Vector.ext
    intro j hj
    rw [Vector.getElem_zipWith]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have n1 : r ≠ y₁ := fun e => h0 (e ▸ ht.1)
    have n0 : r ≠ .xmm0 := fun e => h0 (e ▸ ht.2.1)
    have n7 : r ≠ .xmm7 := fun e => h0 (e ▸ ht.2.2)
    simp only [RegUpd.xmm_setXmm_of_ne, n1, n0, n7, not_false_eq_true]

/-! ## All rounds of a block -/

/-- Block `u` of the two at `a`. -/
def blk (m : Mem) (a : Addr) (u : Msg) : Block := blockAt m (a + BitVec.ofNat 64 u.buf)

/-- What the loop over the later rounds keeps, from `s₀`, with `4·c` groups of four rounds done. -/
structure Rd (hv : Msg → HashValue) (bl : Msg → Block) (s₀ : State) (c : Nat) (s : State) : Prop where
  ln : ∀ u, Is u → Ln u (hv u) (bl u) (4 * c) s
  x8 : s.xmm .xmm8 = s₀.xmm .xmm8
  gpr : ∀ r, r ≠ .rcx → s.gpr r = s₀.gpr r
  mem : s.mem = s₀.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr
  syms : s.syms = s₀.syms
  rcx : s.gpr .rcx = BitVec.ofNat 64 (64 * c)

theorem x8_all : XReg.xmm8 ∉ all := by decide

theorem later_ok {hv : Msg → HashValue} {bl : Msg → Block} {s₀ s : State} (hrax : s₀.gpr .rax = s₀.syms kName)
    (h : Rd hv bl s₀ 1 s) : WP isa later s (Rd hv bl s₀ 4) := by
  refine count_wp (N := 3) (I := fun n => Rd hv bl s₀ (n + 1)) (fun n hn s h => ?_) (n := 0) (by decide) h
  refine WP.block_append (WP.mono_syms (rounds16_ok (c := n + 1) (by omega) (by rw [h.gpr _ (by decide), h.syms, hrax]) h.rcx
    (fun u hu i hi t hl _ => ?_) h.ln) fun t ⟨hl, k⟩ sy => ?_)
  · have e : ∀ j, t.xmm (u.m (i + j)) = t.xmm (u.m (4 * n + i + j)) := fun j => by
      rw [Nat.add_assoc (4 * n), m_mod hu]
    refine WP.mono (sched_ok hu i t (quad (bl u) (4 * n + i)) (quad (bl u) (4 * n + i + 1)) (quad (bl u) (4 * n + i + 2))
      (quad (bl u) (4 * n + i + 3)) ?_ ?_ ?_ ?_) fun v ⟨e', k'⟩ => ⟨?_, k'⟩
    · exact (e 0).trans (hl.msgs _ (by omega) (by omega))
    · exact (e 1).trans (hl.msgs _ (by omega) (by omega))
    · exact (e 2).trans (hl.msgs _ (by omega) (by omega))
    · exact (e 3).trans (hl.msgs _ (by omega) (by omega))
    · rw [e', schedule_eq, show 4 * n + i + 4 = 4 * (n + 1) + i by omega]
  · refine WP.cons rfl (WP.cons rfl (WP.block_nil ⟨⟨fun u hu => ⟨(hl u hu).x1, (hl u hu).x2, (hl u hu).msgs⟩, ?_, fun r hr => ?_,
      k.mem.trans h.mem, k.rd.trans h.rd, k.wr.trans h.wr, sy.trans h.syms, ?_⟩, ?_⟩))
    · exact (k.xmm _ x8_all).trans h.x8
    · refine Eq.trans ?_ (h.gpr r hr)
      rw [← k.gpr]; simp [State.setReg, arithFlags, State.setFlags, hr]
    · have e : t.gpr .rcx = BitVec.ofNat 64 (64 * (n + 1)) := by rw [k.gpr, h.rcx]
      simp only [State.setReg, arithFlags, State.setFlags, e, ite_true]
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> rfl
    · have e : t.gpr .rcx = BitVec.ofNat 64 (64 * (n + 1)) := by rw [k.gpr, h.rcx]
      simp only [State.setReg, arithFlags, State.setFlags, e, ite_true]
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> decide

/-- The words of a block, big-endian. -/
theorem word_eq (s : State) (a : Addr) (t : Nat) (ht : t < 16) :
    bswap32 (s.mem.readW (a + BitVec.ofInt 64 ((4 * t : Nat) : Int)) 32) = W (blockAt s.mem a) t := by
  have h := VG.Proof.Sha256.X86_64.blk_word (s₀ := { s with gpr := fun _ => a }) 0 t ht
  simpa [VG.Proof.Sha256.X86_64.blk, VG.Proof.Sha256.X86_64.blkAddr, VG.Proof.Sha256.X86_64.bp] using h

/-! ## The loop over the blocks -/

/-- What the code needs: the hash values at `rdi` and `rdi + 32`, and `rdx`
blocks of each message at `rsi` and `rsi + 640`. -/
def contract : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rsi, 640 + 64 * (s.gpr .rdx).toNat⟩] ∧ s.wr = [⟨s.gpr .rdi, 64⟩] ∧
    Region.Disjoint ⟨s.gpr .rdi, 64⟩ ⟨s.gpr .rsi, 640 + 64 * (s.gpr .rdx).toNat⟩ ∧
    Region.Disjoint ⟨s.gpr .rsp, 8⟩ ⟨s.gpr .rdi, 64⟩ ∧
    1 ≤ (s.gpr .rdx).toNat ∧ (s.gpr .rdx).toNat ≤ 10
  post s s' := ∀ u, Is u → stateAt s'.mem (s.gpr .rdi + BitVec.ofNat 64 u.st) =
    compressBlocks (stateAt s.mem (s.gpr .rdi + BitVec.ofNat 64 u.st)) s.mem (s.gpr .rsi + BitVec.ofNat 64 u.buf)
      (s.gpr .rdx).toNat
  pub _ _ := True

section
variable (σ : State)
abbrev P : Addr := σ.gpr .rdi
abbrev B : Addr := σ.gpr .rsi
abbrev N : Nat := (σ.gpr .rdx).toNat

/-- The hash value of `u` after `i` blocks. -/
abbrev H (i : Nat) (u : Msg) : HashValue :=
  compressBlocks (stateAt σ.mem (P σ + BitVec.ofNat 64 u.st)) σ.mem (B σ + BitVec.ofNat 64 u.buf) i

/-- After `i` blocks. -/
structure Inv (i : Nat) (s : State) : Prop where
  st : ∀ u, Is u → stateAt s.mem (P σ + BitVec.ofNat 64 u.st) = H σ i u
  x8 : s.xmm .xmm8 = bswapMask
  rax : s.gpr .rax = s.syms kName
  rsi : s.gpr .rsi = B σ + BitVec.ofNat 64 (64 * i)
  rdx : s.gpr .rdx = BitVec.ofNat 64 (N σ - i)
  gpr : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .rsi → s.gpr r = σ.gpr r
  frame : Frame [⟨P σ, 64⟩] σ.mem s.mem
  rd : s.rd = σ.rd
  wr : s.wr = σ.wr
end

variable {σ : State}

theorem slot {u : Msg} (hu : Is u) : u.st + 32 ≤ 64 ∧ u.buf ≤ 640 := by rcases hu with rfl | rfl <;> decide

theorem blockAt_congr {m m' : Mem} {a : Addr} (h : ∀ k < 64, m' (a + BitVec.ofNat 64 k) = m (a + BitVec.ofNat 64 k)) :
    blockAt m' a = blockAt m a :=
  Proof.Sha256.md.parse_congr (f := fun k => m' (a + BitVec.ofNat 64 k)) (g := fun k => m (a + BitVec.ofNat 64 k)) h

/-- The count of blocks left is zero after the last. -/
theorem left_zero {n i : Nat} (hn : n ≤ 10) (hi : i < n) :
    (BitVec.ofNat 64 (n - (i + 1)) == 0) = decide (i + 1 = n) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj]
  rw [BitVec.toNat_ofNat, show (0 : BitVec 64).toNat = 0 from rfl]; omega

/-- A block of `u`, as on entry. -/
theorem blockAt_frame (hp : contract.pre σ) {u : Msg} (hu : Is u) {i : Nat} (hi : i < N σ) {m : Mem}
    (hf : Frame [⟨P σ, 64⟩] σ.mem m) : blockAt m (B σ + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 u.buf) =
      blockAt σ.mem (B σ + BitVec.ofNat 64 u.buf + BitVec.ofNat 64 (64 * i)) := by
  obtain ⟨_, _, hd, _, _, h10⟩ := hp
  have hu' := slot hu
  have hi' : i < (σ.gpr .rdx).toNat := hi
  rw [show B σ + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 u.buf = B σ + BitVec.ofNat 64 u.buf + BitVec.ofNat 64 (64 * i) by
    rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (64 * i)), ← BitVec.add_assoc]]
  have key : ∀ k < 64, m (B σ + BitVec.ofNat 64 u.buf + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 k) =
      σ.mem (B σ + BitVec.ofNat 64 u.buf + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 k) := fun k hk => by
    refine hf _ fun r hr hc => ?_
    rw [List.mem_singleton.mp hr] at hc
    refine hd _ hc ?_
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact Offset.contains_base _ (by omega) (by omega)
  exact blockAt_congr key

theorem in_blk (hp : contract.pre σ) {u : Msg} (hu : Is u) {i j : Nat} (hi : i < N σ) (hj : j < 4) :
    InRegions (σ.rd ++ σ.wr) (B σ + BitVec.ofNat 64 (64 * i) + BitVec.ofInt 64 ((u.buf + 16 * j : Nat) : Int)) 16 := by
  obtain ⟨hr, _, _, _, _, h10⟩ := hp
  have hu' := slot hu
  have hi' : i < (σ.gpr .rdx).toNat := hi
  refine ⟨_, by rw [hr]; exact .head _, ?_⟩
  rw [ofInt_natCast', BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Offset.contains_base _ (by omega) (by omega)

theorem in_st (hp : contract.pre σ) {u : Msg} (hu : Is u) {d : Nat} (hd : d ≤ 16) :
    InRegions σ.wr (P σ + BitVec.ofInt 64 ((u.st + d : Nat) : Int)) 16 := by
  have hu' := slot hu
  refine ⟨_, by rw [hp.2.1]; exact .head _, ?_⟩
  rw [ofInt_natCast']
  exact Offset.contains_base _ (by omega) (by omega)

theorem in_st' (hp : contract.pre σ) {u : Msg} (hu : Is u) {d : Nat} (hd : d ≤ 16) :
    InRegions (σ.rd ++ σ.wr) (P σ + BitVec.ofInt 64 ((u.st + d : Nat) : Int)) 16 :=
  let ⟨r, hr, hc⟩ := in_st hp hu hd; ⟨r, List.mem_append_right _ hr, hc⟩

/-- Both hash values, loaded. -/
theorem loads_ok (hp : contract.pre σ) {s : State} (hg : s.gpr .rdi = P σ) (hr : s.rd = σ.rd) (hw : s.wr = σ.wr) :
    WP isa (.block (load fst ++ load snd)) s fun t =>
      (∀ u, Is u → Ln u (stateAt s.mem (P σ + BitVec.ofNat 64 u.st)) (blk s.mem (s.gpr .rsi) u) 0 t) ∧ Keep all s t := by
  have a : ∀ {u : Msg} (_ : Is u) {d : Nat} (_ : d ≤ 16) {t : State}, t.gpr = s.gpr → t.rd = s.rd → t.wr = s.wr →
      InRegions (t.rd ++ t.wr) (t.gpr .rdi + BitVec.ofInt 64 ((u.st + d : Nat) : Int)) 16 := fun hu d hd t h₁ h₂ h₃ => by
    rw [h₁, h₂, h₃, hg, hr, hw]; exact in_st' hp hu hd
  refine WP.block_append (WP.mono (load_ok (.inl rfl) s (a (.inl rfl) (d := 0) (by decide) rfl rfl rfl)
    (a (.inl rfl) (d := 16) (by decide) rfl rfl rfl)) fun t ⟨h1, h2, k⟩ => ?_)
  refine WP.mono (load_ok (.inr rfl) t (a (.inr rfl) (d := 0) (by decide) k.gpr k.rd k.wr)
    (a (.inr rfl) (d := 16) (by decide) k.gpr k.rd k.wr)) fun v ⟨g1, g2, k'⟩ => ⟨fun u hu => ?_, ?_⟩
  · rcases hu with rfl | rfl
    · refine Ln.keep (.inl ⟨rfl, rfl⟩) (s := t) ⟨?_, ?_, fun k h => absurd h (Nat.not_lt_zero _)⟩ k'
      · rw [h1, hg]; rfl
      · rw [h2, hg]; rfl
    · refine ⟨?_, ?_, fun k h => absurd h (Nat.not_lt_zero _)⟩
      · rw [g1, k.gpr, k.mem, hg]; rfl
      · rw [g2, k.gpr, k.mem, hg]; rfl
  · exact (k.mono fun r h => List.mem_append_left _ h).trans (k'.mono fun r h => List.mem_append_right _ h)

/-- The stores of a hash value, within `[p, 64]`. -/
theorem add_frame {m m' : Mem} {p : Addr} {u : Msg}
    (h : ∃ x y : BitVec 128, m' = (m.writeW (p + BitVec.ofNat 64 u.st + BitVec.ofInt 64 ((0 : Nat) : Int)) x).writeW
      (p + BitVec.ofNat 64 u.st + BitVec.ofInt 64 ((16 : Nat) : Int)) y) :
    Frame [⟨p + BitVec.ofNat 64 u.st, 32⟩] m m' := by
  obtain ⟨x, y, rfl⟩ := h
  refine ((Frame.refl _ _).writeW (.head _) _ ?_).writeW (.head _) _ ?_ <;>
  · rw [ofInt_natCast']; exact Offset.contains_base _ (by decide) (by decide)

/-- The hash value of the other message, through them. -/
theorem other_st {m m' : Mem} {p : Addr} {u v : Msg} (h : u = fst ∧ v = snd ∨ u = snd ∧ v = fst)
    (hf : Frame [⟨p + BitVec.ofNat 64 v.st, 32⟩] m m') :
    stateAt m' (p + BitVec.ofNat 64 u.st) = stateAt m (p + BitVec.ofNat 64 u.st) := by
  refine Proof.Sha256.Stream.stateAt_congr fun i hi => hf _ fun r hr hc => ?_
  rw [List.mem_singleton.mp hr] at hc
  have hd : Region.Disjoint ⟨p + BitVec.ofNat 64 u.st, 32⟩ ⟨p + BitVec.ofNat 64 v.st, 32⟩ := by
    refine Offset.disjoint _ ?_ ?_ ?_ <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  exact hd _ (Offset.contains_base _ (by omega) (by omega)) hc

theorem compress_eq (h : HashValue) (M : Block) :
    Vector.zipWith (· + ·) (Spec.Sha256.rounds h M (4 * 16)) h = compress h M := rfl

theorem wp_mov32i' {is : List Instr} {s : State} {Q : State → Prop} {d : Reg} {v : BitVec 32}
    (k : ∀ s', Upd s s' d (v.setWidth 64) → s'.xmm = s.xmm → WP isa (.block is) s' Q) :
    WP isa (.block (.mov32 d (.imm v) :: is)) s Q :=
  WP.cons rfl (k _ (Upd.setReg _ _ _) rfl)

/-- The new hash values, stored. -/
theorem adds_ok (hp : contract.pre σ) {s : State} (hg : s.gpr .rdi = P σ) (hw : s.wr = σ.wr) {v : Msg → HashValue}
    (hv : ∀ u, Is u → s.xmm u.s1 = abef (v u) ∧ s.xmm u.s2 = cdgh (v u)) :
    WP isa (.block (add fst ++ add snd)) s fun t =>
      (∀ u, Is u → stateAt t.mem (P σ + BitVec.ofNat 64 u.st) =
        Vector.zipWith (· + ·) (v u) (stateAt s.mem (P σ + BitVec.ofNat 64 u.st))) ∧
      Frame [⟨P σ, 64⟩] s.mem t.mem ∧ t.xmm .xmm8 = s.xmm .xmm8 ∧ t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  have a : ∀ {u : Msg} (_ : Is u) {d : Nat} (_ : d ≤ 16) {t : State}, t.gpr = s.gpr → t.wr = s.wr →
      InRegions t.wr (t.gpr .rdi + BitVec.ofInt 64 ((u.st + d : Nat) : Int)) 16 := fun hu d hd t h₁ h₃ => by
    rw [h₁, h₃, hg, hw]; exact in_st hp hu hd
  have sub : ∀ {u : Msg}, Is u → ∀ {m m' : Mem}, Frame [⟨P σ + BitVec.ofNat 64 u.st, 32⟩] m m' → Frame [⟨P σ, 64⟩] m m' :=
    fun hu _ _ hf => hf.sub fun r hr => ⟨_, .head _, by
      rw [List.mem_singleton.mp hr]; exact Offset.sub_base _ (slot hu).1⟩
  refine WP.block_append (WP.mono (add_ok (.inl rfl) s (hv _ (.inl rfl)).1 (hv _ (.inl rfl)).2 (a (.inl rfl) (d := 0) (by decide) rfl rfl)
    (a (.inl rfl) (d := 16) (by decide) rfl rfl)) fun t ⟨m₁, e₁, x₁, g₁, r₁, w₁⟩ => ?_)
  have k : ∀ r, r ∉ touched fst → t.xmm r = s.xmm r := x₁
  refine WP.mono (add_ok (.inr rfl) t (v := v snd) ((k _ (by decide)).trans (hv _ (.inr rfl)).1) ((k _ (by decide)).trans (hv _ (.inr rfl)).2)
    (a (.inr rfl) (d := 0) (by decide) g₁ w₁) (a (.inr rfl) (d := 16) (by decide) g₁ w₁)) fun y ⟨m₂, e₂, x₂, g₂, r₂, w₂⟩ => ?_
  rw [hg] at m₁ e₁
  rw [g₁, hg] at m₂ e₂
  have f₁ := add_frame m₁
  have f₂ := add_frame m₂
  refine ⟨fun u hu => ?_, (sub (.inl rfl) f₁).trans (sub (.inr rfl) f₂), (x₂ _ (by decide)).trans (x₁ _ (by decide)), g₂.trans g₁,
    r₂.trans r₁, w₂.trans w₁⟩
  rcases hu with rfl | rfl
  · rw [other_st (.inl ⟨rfl, rfl⟩) f₂, e₁]
  · rw [e₂, other_st (.inr ⟨rfl, rfl⟩) f₁]

/-- Block `i`. -/
theorem body_ok (hp : contract.pre σ) {i : Nat} (hi : i < N σ) {s : State} (h : Inv σ i s) :
    WP isa body s fun s' => Inv σ (i + 1) s' ∧ s'.zf = some (decide (i + 1 = N σ)) := by
  have hdi : s.gpr .rdi = P σ := h.gpr _ (by decide) (by decide) (by decide) (by decide)
  let bl : Msg → Block := fun u => blockAt σ.mem (B σ + BitVec.ofNat 64 u.buf + BitVec.ofNat 64 (64 * i))
  have hbl : ∀ u, Is u → blk s.mem (s.gpr .rsi) u = bl u :=
    fun u hu => by rw [blk, h.rsi]; exact blockAt_frame hp hu hi h.frame
  -- the first 16 rounds
  refine WP.seq (WP.block_append (WP.mono_syms (loads_ok hp hdi h.rd h.wr) fun t ⟨l, k⟩ sy => ?_))
  have l' : ∀ u, Is u → Ln u (H σ i u) (bl u) 0 t := fun u hu => by have := l u hu; rwa [h.st u hu, hbl u hu] at this
  refine wp_mov32i' fun t₁ u₁ x₁ => ?_
  have hrax : t.gpr .rax = t.syms kName := by rw [k.gpr, h.rax, sy]
  change WP isa (.block (rounds16 words ++ _)) t₁ _
  refine WP.block_append (WP.mono_syms (rounds16_ok (hv := H σ i) (bl := bl) (c := 0) (by decide)
    (by rw [u₁.other _ (by decide), hrax, u₁.syms]) u₁.gpr (fun u hu j hj t₂ hl k₂ => ?_)
    (fun u hu => ⟨by rw [x₁]; exact (l' u hu).x1, by rw [x₁]; exact (l' u hu).x2, by rw [x₁]; exact (l' u hu).msgs⟩)) fun t₂ ⟨l₂, k₂⟩ sy₂ => ?_)
  · have e : t₂.gpr .rsi = B σ + BitVec.ofNat 64 (64 * i) := by rw [k₂.gpr, u₁.other _ (by decide), k.gpr, h.rsi]
    have em : t₂.mem = s.mem := by rw [k₂.mem, u₁.mem, k.mem]
    refine WP.mono (words_ok hu j t₂ (by rw [e, k₂.rd, k₂.wr, u₁.rd, u₁.wr, k.rd, k.wr, h.rd, h.wr]; exact in_blk hp hu hi hj))
      fun v ⟨q, k₃⟩ => ⟨?_, k₃⟩
    rw [q, k₂.xmm _ x8_all, x₁, k.xmm _ x8_all, h.x8, e]
    have key := load_quad (bl u) t₂.mem (B σ + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 u.buf) hj fun t ht => by
      rw [word_eq t₂ _ t ht, em, blockAt_frame hp hu hi h.frame]
    rw [ofInt_natCast'] at key ⊢
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, key, Nat.mul_zero, Nat.zero_add]
  refine wp_mov32i' fun t₃ u₃ x₃ => WP.block_nil ?_
  -- the others
  refine WP.seq (WP.mono (later_ok (s₀ := t) (hv := H σ i) (bl := bl) hrax ⟨fun u hu => ⟨by rw [x₃]; exact (l₂ u hu).x1, by rw [x₃]; exact (l₂ u hu).x2,
      by rw [x₃]; exact (l₂ u hu).msgs⟩, by rw [x₃, k₂.xmm _ x8_all, x₁], fun r hr => by rw [u₃.other r hr, k₂.gpr, u₁.other r hr],
      by rw [u₃.mem, k₂.mem, u₁.mem], by rw [u₃.rd, k₂.rd, u₁.rd], by rw [u₃.wr, k₂.wr, u₁.wr], by rw [u₃.syms, sy₂, u₁.syms], u₃.gpr⟩)
    fun t₄ r₄ => ?_)
  -- the sums
  have g₄ : ∀ r, r ≠ .rcx → t₄.gpr r = s.gpr r := fun r hr => by rw [r₄.gpr r hr, k.gpr]
  have m₄ : t₄.mem = s.mem := by rw [r₄.mem, k.mem]
  refine WP.block_append (WP.mono_syms (adds_ok hp (by rw [g₄ _ (by decide), hdi]) (by rw [r₄.wr, k.wr, h.wr])
    fun u hu => ⟨(r₄.ln u hu).x1, (r₄.ln u hu).x2⟩) fun t₅ ⟨e₅, f₅, x₅, g₅, rd₅, wr₅⟩ sy₅ => ?_)
  have hdx : t₅.gpr .rdx = BitVec.ofNat 64 (N σ - i) := by rw [g₅, g₄ _ (by decide), h.rdx]
  have hN : N σ ≤ 10 := hp.2.2.2.2.2
  have hdx' : t₅.gpr .rdx - BitVec.signExtend 64 (1 : BitVec 32) = BitVec.ofNat 64 (N σ - (i + 1)) := by
    rw [hdx, show BitVec.signExtend 64 (1 : BitVec 32) = BitVec.ofNat 64 1 from rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine WP.cons rfl (WP.cons rfl (WP.block_nil ⟨⟨fun u hu => ?_, ?_, ?_, ?_, ?_, fun r a b c d => ?_, ?_, ?_, ?_⟩, ?_⟩))
  · refine (e₅ u hu).trans ?_
    rw [m₄, h.st u hu]; exact (VG.Proof.Sha256.X86_64.compressBlocks_succ ..).symm
  · exact x₅.trans (r₄.x8.trans ((k.xmm _ x8_all).trans h.x8))
  · refine Eq.trans (b := t₅.gpr .rax) (by simp [State.setReg, arithFlags, State.setFlags]) ?_
    rw [g₅, g₄ _ (by decide), h.rax]
    exact ((sy₅.trans r₄.syms).trans sy).symm ▸ rfl
  · refine Eq.trans (b := t₅.gpr .rsi + BitVec.signExtend 64 (64 : BitVec 32)) (by simp [State.setReg, arithFlags, State.setFlags]) ?_
    rw [g₅, g₄ _ (by decide), h.rsi, BitVec.add_assoc, show BitVec.signExtend 64 (64 : BitVec 32) = BitVec.ofNat 64 64 from rfl, ← BitVec.ofNat_add]; rfl
  · refine Eq.trans (b := t₅.gpr .rdx - BitVec.signExtend 64 (1 : BitVec 32)) (by simp [State.setReg, arithFlags, State.setFlags]) hdx'
  · refine Eq.trans (b := t₅.gpr r) (by simp [State.setReg, arithFlags, State.setFlags, c, d]) ?_
    rw [g₅, g₄ r b, h.gpr r a b c d]
  · exact h.frame.trans (m₄ ▸ f₅)
  · exact rd₅.trans (r₄.rd.trans (k.rd.trans h.rd))
  · exact wr₅.trans (r₄.wr.trans (k.wr.trans h.wr))
  · refine Eq.trans (b := some (t₅.gpr .rdx - BitVec.signExtend 64 (1 : BitVec 32) == 0)) (by simp [State.setReg, arithFlags, State.setFlags]) ?_
    rw [hdx', left_zero hN hi]

/-- Both hash values, updated with their blocks. -/
theorem correct (hp : contract.pre σ) : WP isa compress2 σ fun s' =>
    gprPreserved σ s' ∧ s'.gpr .r8 = σ.gpr .r8 ∧ s'.gpr .r9 = σ.gpr .r9 ∧ contract.post σ s' := by
  obtain ⟨hr, hw, hd, hret, h1, h10⟩ := id hp
  refine WP.seq (WP.block_cons_iff.mpr ⟨σ.setReg .rax (σ.syms kName), rfl, WP.block_cons_iff.mpr ⟨_, tbl_exec .xmm8 256 _
    (RegUpd.gpr_setReg_self _ _ _) (by decide) (by decide), WP.block_nil (WP.mono (count_wp (N := N σ) (I := Inv σ)
      (fun n hn s h => body_ok hp hn h) (n := 0) h1 ?_) fun s' h => ?_)⟩⟩)
  · refine ⟨fun u _ => rfl, ?_, ?_, ?_, ?_, fun r a _ _ _ => ?_, Frame.refl _ _, rfl, rfl⟩
    · rw [RegUpd.xmm_setXmm_self]; exact kTable_mask
    · simp [State.setReg, State.setXmm]
    · simp [State.setReg, State.setXmm]
    · simp [State.setReg, State.setXmm]
    · simp [State.setReg, State.setXmm, a]
  · refine ⟨⟨fun r hr => ?_, ?_⟩, h.gpr _ (by decide) (by decide) (by decide) (by decide),
      h.gpr _ (by decide) (by decide) (by decide) (by decide), h.st⟩
    · have : r ≠ .rax ∧ r ≠ .rcx ∧ r ≠ .rdx ∧ r ≠ .rsi := by
        simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact h.gpr r this.1 this.2.1 this.2.2.1 this.2.2.2
    · exact h.frame.readW (r := ⟨σ.gpr .rsp, 8⟩) (Region.contains_self _ _) (fun r hr => by
        rw [List.mem_singleton.mp hr]; exact hret) (by decide)

theorem ok (s : State) (hp : contract.pre s) : ∃ t s', Exec isa compress2 s t s' ∧ abiPreserved s s' ∧ contract.post s s' := by
  obtain ⟨t, s', he, h⟩ := correct hp
  exact ⟨t, s', he, abiPreserved_of_exec (by decide +kernel) he h.1, h.2.2.2⟩

theorem depth : compress2.depth = 0 := by decide +kernel

end VG.Proof.SlhDsa.X86_64.Compress2
