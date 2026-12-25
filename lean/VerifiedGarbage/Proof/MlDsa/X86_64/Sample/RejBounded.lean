module

public import VerifiedGarbage.Impl.MlDsa.X86_64.Sample.RejBounded
public import VerifiedGarbage.Proof.MlDsa.Sample.RejBounded
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.SpongeStream
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejBoundedLoop
public import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.Started
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.MlDsa.X86_64.Sample.RejNttLoop
import VerifiedGarbage.Proof.Framework.Offset

/-!
# ML-DSA on x86-64: `vg_mldsa_rej_bounded_poly`, the loop

The loop over the output of the sponge: after `t` bytes of it, the half-bytes
that they have for `CoeffFromHalfByte` to accept (`Ac σ t`) are in memory
(`PB`), and an iteration takes the state from there to the next bytes
(`body_ok`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.X86_64.Sample

open VG VG.X86_64
open VG.Proof.MlKem.X86_64
open VG.Impl.MlDsa.X86_64.Sample
open VG.Proof.MlDsa.Sample
open VG.Spec.MlDsa (Zq q H)
open VG.Proof.MlDsa (PolyIs)
open VG.Spec.Sha3 (bytesAt)

/-- `η`, the `u32` argument in `esi`. -/
abbrev etaOf (s : State) : Nat := ((s.gpr .rsi).setWidth 32).toNat

/-- `vg_mldsa_rej_bounded_poly(seed = rdi, eta = esi, a = rdx, scratch = rcx, ready = r8d) -> eax`,
with 16 bytes of stack below `rsp`. -/
def rbK : Contract isa where
  pre s :=
    s.rd = [⟨s.gpr .rdi, 66⟩] ∧ s.wr = [pR (s.gpr .rdx), ⟨s.gpr .rcx, 2048⟩] ∧
    Region.Disjoint ⟨s.gpr .rdi, 66⟩ (pR (s.gpr .rdx)) ∧ Region.Disjoint ⟨s.gpr .rdi, 66⟩ ⟨s.gpr .rcx, 2048⟩ ∧
    (pR (s.gpr .rdx)).Disjoint ⟨s.gpr .rcx, 2048⟩ ∧
    (retR s).Disjoint ⟨s.gpr .rdi, 66⟩ ∧ (retR s).Disjoint (pR (s.gpr .rdx)) ∧
    (retR s).Disjoint ⟨s.gpr .rcx, 2048⟩ ∧
    (below (s.gpr .rsp) 16).Disjoint ⟨s.gpr .rdi, 66⟩ ∧ (below (s.gpr .rsp) 16).Disjoint (pR (s.gpr .rdx)) ∧
    (below (s.gpr .rsp) 16).Disjoint ⟨s.gpr .rcx, 2048⟩ ∧ (s.gpr .rcx).toNat + 2048 ≤ 2 ^ 64 ∧
    (etaOf s = 2 ∨ etaOf s = 4) ∧
    ((s.gpr .r8).setWidth 32 = 0 ∨ Started s.mem (s.gpr .rcx) (bytesAt s.mem (s.gpr .rdi) 66))
  post s s' :=
    (s'.gpr .rax).setWidth 32 =
        (if (rbFold (etaOf s) [] (H (bytesAt s.mem (s.gpr .rdi) 66) 544)).length = 256 then 1 else 0) ∧
      ((rbFold (etaOf s) [] (H (bytesAt s.mem (s.gpr .rdi) 66) 544)).length = 256 →
        PolyIs s'.mem (s.gpr .rdx) (toPoly (rbFold (etaOf s) [] (H (bytesAt s.mem (s.gpr .rdi) 66) 544))))
  pub s₁ s₂ := s₁.gpr .rdi = s₂.gpr .rdi ∧ (s₁.gpr .rsi).setWidth 32 = (s₂.gpr .rsi).setWidth 32 ∧
    s₁.gpr .rdx = s₂.gpr .rdx ∧ s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .rsp = s₂.gpr .rsp ∧
    Spec.MlDsa.rejBoundedLeak (etaOf s₁) (bytesAt s₁.mem (s₁.gpr .rdi) 66) =
      Spec.MlDsa.rejBoundedLeak (etaOf s₂) (bytesAt s₂.mem (s₂.gpr .rdi) 66) ∧
    (s₁.gpr .r8).setWidth 32 = (s₂.gpr .r8).setWidth 32

namespace RejBounded

/-- The call, with `pos` in `r12`. -/
abbrev spOf (σ : State) (pos : BitVec 64) : Sp := ⟨σ.gpr .rdi, 66, σ.gpr .rcx, σ.gpr .rdx, pos⟩

/-- The seed. -/
abbrev B (σ : State) : List Byte := bytesAt σ.mem (σ.gpr .rdi) 66

/-- Byte `t` of the output of the sponge. -/
abbrev Zb (σ : State) (t : Nat) : Byte := (H (B σ) (t + 1)).getD t 0

/-- The accepted half-bytes of the first `t` bytes of the output. -/
abbrev Ac (σ : State) (t : Nat) : List Nat := acc (etaOf σ) (H (B σ) t)

theorem ac_succ (σ : State) (t : Nat) : Ac σ (t + 1) = stA (etaOf σ) (Ac σ t) (Zb σ t) := by
  have hl : (H (B σ) (t + 1)).length = t + 1 := H_length _ _
  have h : H (B σ) (t + 1) = H (B σ) t ++ [Zb σ t] := by
    have h1 := List.take_add_one (l := H (B σ) (t + 1)) (i := t)
    rw [List.take_of_length_le (Nat.le_of_eq hl), H_take _ (Nat.le_succ t),
      List.getElem?_eq_getElem (show t < _ by rw [hl]; exact Nat.lt_succ_self t)] at h1
    rw [Zb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < _ by rw [hl]; exact Nat.lt_succ_self t)]
    exact h1
  rw [Ac, h, acc_snoc]

theorem ac_zero (σ : State) : Ac σ 0 = [] := by
  have : H (B σ) 0 = [] := List.length_eq_zero_iff.mp (H_length _ _)
  rw [Ac, this]; rfl

theorem ac_length_succ (σ : State) (t : Nat) : (Ac σ (t + 1)).length ≤ (Ac σ t).length + 2 := by
  rw [ac_succ]; exact stA_length_le _ _ _

theorem ac_length_add (σ : State) (t : Nat) : ∀ u, (Ac σ (t + u)).length ≤ (Ac σ t).length + 2 * u
  | 0 => Nat.le_refl _
  | u + 1 => Nat.le_trans (ac_length_succ σ (t + u)) (Nat.add_le_add_right (ac_length_add σ t u) 2)

/-- In the loop over `M` bytes of output: the half-bytes `A` in the list, in
an iteration that started at byte `t₀`. -/
structure PB (σ : State) (pos : BitVec 64) (M t₀ : Nat) (A : List Nat) (s : State) : Prop where
  env : Env (spOf σ pos) σ s
  out : bytesAt s.mem ((spOf σ pos).at' 840) M = H (B σ) M
  rsi : s.gpr .rsi = (spOf σ pos).at' (840 + t₀)
  r9 : s.gpr .r9 = (spOf σ pos).at' 1384
  rdi : s.gpr .rdi = BitVec.ofNat 64 A.length
  rcx : s.gpr .rcx = BitVec.ofNat 64 (M - t₀)
  wds : Wds s.mem ((spOf σ pos).at' 1384) A
  stream : M = 272 → SpongeStream.Stream 136 272 (spOf σ pos) σ pos s

section
variable {σ : State} {pos : BitVec 64} (hp : rbK.pre σ)
include hp

theorem spOk : SpOk (spOf σ pos) σ :=
  ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1,
    by show (66 : Nat) < 2 ^ 64; decide⟩

theorem eta : etaOf σ = 2 ∨ etaOf σ = 4 := hp.2.2.2.2.2.2.2.2.2.2.2.2.1

omit hp in
theorem sx66 : BitVec.signExtend 64 (66 : BitVec 32) = BitVec.ofNat 64 66 := by decide

omit hp in
theorem PB.keep {M t₀ : Nat} {A : List Nat} {s s' : State} (h : PB σ pos M t₀ A s) (hm : s'.mem = s.mem)
    (hk : Keep [.rax, .rdx] s s') : PB σ pos M t₀ A s' :=
  ⟨h.env.keep hm (hk.mono (by decide)), by rw [hm]; exact h.out, (hk.gpr (by decide)).trans h.rsi,
    (hk.gpr (by decide)).trans h.r9, (hk.gpr (by decide)).trans h.rdi, (hk.gpr (by decide)).trans h.rcx,
    by rw [hm]; exact h.wds, fun e => (h.stream e).mem_eq hm⟩

/-- A half-byte to the list. -/
theorem nib_ok {M t₀ : Nat} {A : List Nat} {r : Reg} (hr : r = .rax ∨ r = .rdx) {s : State} (h : PB σ pos M t₀ A s)
    (hM : M ≤ 544) (hA : A.length < 264) {b : Nat} (hb : b < 16) (hv : s.gpr r = BitVec.ofNat 64 b) :
    WP isa (.block (rbNib (etaOf σ) r)) s fun s' => PB σ pos M t₀ (hbA (etaOf σ) A b) s' ∧ Keep [.rdi, r] s s' := by
  have hp' := spOk (pos := pos) hp
  have ea : (spOf σ pos).at' 1384 + BitVec.ofNat 64 (2 * A.length) = (spOf σ pos).at' (1384 + 2 * A.length) := at_add _ _ _
  refine WP.mono (rbNib_ok (eta hp) hr s h.r9 h.rdi hb hv
    (by rw [ea]; exact inScr hp' h.env (by omega_using [hA]))) fun s' ⟨⟨hdi, hm⟩, hk⟩ => ⟨?_, hk⟩
  have hf : Frame [⟨(spOf σ pos).at' (1384 + 2 * A.length), 2⟩] s.mem s'.mem := by
    rw [hm, ea]; exact (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
  have hk' : Keep [.rdi, .rax, .rdx] s s' := hk.mono (by rcases hr with rfl | rfl <;> decide)
  refine ⟨Env.call hp' h.env (rs := [⟨(spOf σ pos).at' (1384 + 2 * A.length), 2⟩])
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact Offset.sub_base _ (by omega_using [hA]))
      hk.2.1 hk.2.2 (fun r hr => hk'.gpr (by revert r; decide)) (hf.mono (by simp)), ?_, (hk'.gpr (by decide)).trans h.rsi,
    (hk'.gpr (by decide)).trans h.r9, hdi, (hk'.gpr (by decide)).trans h.rcx,
    by rw [hm]; exact wds_hb h.wds (by omega_using [hA]) b, fun e => (h.stream e).frame hf
      (by simpa using disj_scr0 (P := spOf σ pos) (n := 200) (b := 1384 + 2 * A.length) (m := 2) (by omega_using []) (by omega_using [hA]))⟩
  have hd := disj_scr (P := spOf σ pos) (a := 840) (n := M) (b := 1384 + 2 * A.length) (m := 2) (by omega_using [hM])
    (by omega_using [hA])
  rw [MlKem.bytesAt_frame hf (by simpa using hd) (by omega_using [hM])]
  exact h.out

/-- The half-bytes of byte `t` loaded. -/
theorem load_ok {M t₀ k : Nat} {A : List Nat} {s : State} (h : PB σ pos M t₀ A s) (hM : M ≤ 544) (ht : t₀ + k < M) :
    WP isa (.block (rbLoad k)) s fun s' => PB σ pos M t₀ A s' ∧
      s'.gpr .rdx = BitVec.ofNat 64 ((Zb σ (t₀ + k)).toNat % 16) ∧
      s'.gpr .rax = BitVec.ofNat 64 ((Zb σ (t₀ + k)).toNat / 16) := by
  have e : s.gpr .rsi + BitVec.ofNat 64 k = (spOf σ pos).at' 840 + BitVec.ofNat 64 (t₀ + k) := by
    rw [h.rsi, at_add, at_add, Nat.add_assoc]
  have hz : s.mem (s.gpr .rsi + BitVec.ofNat 64 k) = Zb σ (t₀ + k) := by
    have := congrArg (fun L => L.getD (t₀ + k) 0) h.out
    rw [MlKem.bytesAt_getD _ _ ht] at this
    rw [e, this, Zb, ← H_take (B σ) (show t₀ + k + 1 ≤ M from ht), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (Nat.lt_succ_self _)]
  refine WP.mono (rbLoad_ok k s (by rw [e, at_add]; exact inScrRd (spOk hp) h.env (by omega_using [hM, ht])))
    fun s' ⟨⟨hd, ha, hm⟩, hk⟩ => ⟨h.keep hm hk, by rw [hd, hz], by rw [ha, hz]⟩

/-- A byte. -/
theorem byte_ok {M t₀ k : Nat} {s : State} (h : PB σ pos M t₀ (Ac σ (t₀ + k)) s) (hM : M ≤ 544) (ht : t₀ + k < M)
    (hA : (Ac σ (t₀ + k)).length < 263) :
    WP isa (rbByte (etaOf σ) k) s (PB σ pos M t₀ (Ac σ (t₀ + k + 1))) := by
  have hz := (Zb σ (t₀ + k)).isLt
  refine WP.seq (WP.mono (load_ok hp h hM ht) fun s1 ⟨h1, hd, ha⟩ => WP.seq (WP.mono (nib_ok hp (.inr rfl) h1 hM
    (by omega_using [hA]) (Nat.mod_lt _ (by decide)) hd) fun s2 ⟨h2, k2⟩ => ?_))
  refine WP.mono (nib_ok hp (.inl rfl) h2 hM (Nat.lt_of_le_of_lt (hbA_length_le _ _ _) (by omega_using [hA]))
    (show (Zb σ (t₀ + k)).toNat / 16 < 16 by omega_using [hz]) ((k2.gpr (by decide)).trans ha)) fun s3 ⟨h3, _⟩ => ?_
  rw [ac_succ]; exact h3

/-- The bytes of an iteration. -/
theorem bytes_ok {M t₀ : Nat} (hM : M ≤ 544) : ∀ (n k : Nat) {s : State}, PB σ pos M t₀ (Ac σ (t₀ + k)) s →
    t₀ + k + n ≤ M → (Ac σ (t₀ + k)).length + 2 * n ≤ 264 →
    WP isa (rbBytes (etaOf σ) n k) s (PB σ pos M t₀ (Ac σ (t₀ + k + n)))
  | 0, _, _, h, _, _ => WP.block_nil h
  | n + 1, k, _, h, ht, hA => by
    refine WP.seq (WP.mono (byte_ok hp h hM (by omega_using [ht]) (by omega_using [hA])) fun s1 h1 => ?_)
    have hl := ac_length_succ σ (t₀ + k)
    refine WP.mono (bytes_ok hM n (k + 1) h1 (by omega_using [ht]) (by rw [← Nat.add_assoc]; omega_using [hA, hl])) fun s2 h2 => ?_
    rw [show t₀ + k + (n + 1) = t₀ + (k + 1) + n by omega_using []]; exact h2

omit hp in
/-- The end of an iteration. -/
theorem step_ok {M t₀ u : Nat} {A : List Nat} {s : State} (h : PB σ pos M t₀ A s) (hM : M ≤ 544) (ht : t₀ + u ≤ M)
    (hA : A.length < 2 ^ 32) :
    WP isa (.block (rbStepEnd u)) s fun s' => PB σ pos M (t₀ + u) A s' ∧
      s'.zf = some (decide (256 ≤ A.length ∨ t₀ + u = M)) := by
  refine WP.mono (rbStepEnd_ok (u := u) (c := M - t₀) (by omega_using [hM, ht]) (by omega_using [ht]) (by omega_using [hM]) hA s h.rdi h.rcx)
    fun s' ⟨⟨hsi, hcx, hdi, hm, hz⟩, hk⟩ => ⟨⟨h.env.keep hm (hk.mono (by decide)), by rw [hm]; exact h.out, ?_,
      (hk.gpr (by decide)).trans h.r9, hdi.trans h.rdi, by rw [hcx, Nat.sub_sub], by rw [hm]; exact h.wds,
      fun e => (h.stream e).mem_eq hm⟩, ?_⟩
  · rw [hsi, h.rsi, at_add, Nat.add_assoc]
  · rw [hz]; exact congrArg some (decide_eq_decide.mpr (by omega_using [ht]))

/-- An iteration of `u` bytes. -/
theorem body_ok {M t₀ u : Nat} {s : State} (h : PB σ pos M t₀ (Ac σ t₀) s) (hM : M ≤ 544) (ht : t₀ + u ≤ M) (hu : u ≤ 4)
    (hA : (Ac σ t₀).length < 256) :
    WP isa (.seq (rbBytes (etaOf σ) u 0) (.block (rbStepEnd u))) s fun s' => PB σ pos M (t₀ + u) (Ac σ (t₀ + u)) s' ∧
      s'.zf = some (decide (256 ≤ (Ac σ (t₀ + u)).length ∨ t₀ + u = M)) :=
  WP.seq (WP.mono (bytes_ok hp hM u 0 h ht (by rw [Nat.add_zero]; omega_using [hA, hu])) fun _ h1 =>
    step_ok h1 hM ht (by have := ac_length_add σ t₀ u; omega_using [this, hA, hu]))

end

/-! ## The loop -/

/-- Whether the loop over `M` bytes ends after `t` of them. -/
abbrev Lst (σ : State) (M t : Nat) : Prop := 256 ≤ (Ac σ t).length ∨ t = M

/-- At the start of the iteration from byte `t`, of `u` bytes. -/
structure LS (σ : State) (pos : BitVec 64) (M u t : Nat) (s : State) : Prop extends PB σ pos M t (Ac σ t) s where
  dvd : u ∣ M - t
  lt : t < M
  len : (Ac σ t).length < 256

/-- After the loop. -/
structure LE (σ : State) (pos : BitVec 64) (M t : Nat) (s : State) : Prop extends PB σ pos M t (Ac σ t) s where
  le : t ≤ M
  len : (Ac σ t).length < 288
  lst : Lst σ M t

theorem LS.add_le {σ : State} {pos : BitVec 64} {M u t : Nat} {s : State} (h : LS σ pos M u t s) : t + u ≤ M := by
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h.lt) h.dvd
  have := h.lt
  omega_arith

/-- The last iteration. -/
theorem LS.last {σ : State} {pos : BitVec 64} {M u t : Nat} {s s' : State} (h : LS σ pos M u t s) (hu : u ≤ 16)
    (hb : PB σ pos M (t + u) (Ac σ (t + u)) s') (hl : Lst σ M (t + u)) : LE σ pos M (t + u) s' :=
  ⟨hb, h.add_le, by have := ac_length_add σ t u; have := h.len; omega_arith, hl⟩

/-- An iteration that is not the last. -/
theorem LS.next {σ : State} {pos : BitVec 64} {M u t : Nat} {s s' : State} (h : LS σ pos M u t s)
    (hb : PB σ pos M (t + u) (Ac σ (t + u)) s') (hl : ¬ Lst σ M (t + u)) : LS σ pos M u (t + u) s' := by
  have hle := h.add_le
  have hl := not_or.mp hl
  refine ⟨hb, ?_, Nat.lt_of_le_of_ne hle hl.2, Nat.lt_of_not_le hl.1⟩
  rw [← Nat.sub_sub]
  exact Nat.dvd_sub h.dvd (Nat.dvd_refl u)

/-- A loop whose body is an iteration. -/
theorem loop_gen {σ : State} {pos : BitVec 64} {M u : Nat} (hu : u ≤ 16) (hu0 : 0 < u) {I : State → Prop} {body : Prog isa}
    (hb : ∀ t s, LS σ pos M u t s → I s → WP isa body s fun s' => (PB σ pos M (t + u) (Ac σ (t + u)) s' ∧
      s'.zf = some (decide (Lst σ M (t + u)))) ∧ I s') {t : Nat} {s : State} (h : LS σ pos M u t s) (hi : I s) :
    WP isa (.loop body .ne) s fun s' => ∃ t', LE σ pos M t' s' := by
  refine WP.loop (M := isa) (fun n s => ∃ t, n = M - t ∧ LS σ pos M u t s ∧ I s) ?_ (M - t) s ⟨t, rfl, h, hi⟩
  rintro n s ⟨t, rfl, h, hi⟩
  refine WP.mono (hb t s h hi) fun s' ⟨⟨hb, hz⟩, hi'⟩ => ?_
  have hev : isa.eval .ne s' = some (!decide (Lst σ M (t + u))) := congrArg (Option.map (!·)) hz
  by_cases hl : Lst σ M (t + u)
  · exact .inl ⟨by rw [hev, decide_eq_true hl]; rfl, t + u, h.last hu hb hl⟩
  · exact .inr ⟨by rw [hev, decide_eq_false hl]; rfl, M - (t + u), by have := h.lt; omega_arith, t + u, rfl, h.next hb hl, hi'⟩

theorem loop_ok {σ : State} {pos : BitVec 64} (hp : rbK.pre σ) {M u : Nat} (hM : M ≤ 544) (hu : u ≤ 4) (hu0 : 0 < u)
    {t : Nat} {s : State} (h : LS σ pos M u t s) :
    WP isa (rbLoop (etaOf σ) u) s fun s' => ∃ t', LE σ pos M t' s' :=
  loop_gen (I := fun _ => True) (Nat.le_trans hu (by decide)) hu0 (fun _ _ h _ =>
    WP.mono (body_ok hp h.toPB hM h.add_le hu h.len) fun _ h' => ⟨h', trivial⟩) h trivial

end RejBounded

end VG.Proof.MlDsa.X86_64.Sample
