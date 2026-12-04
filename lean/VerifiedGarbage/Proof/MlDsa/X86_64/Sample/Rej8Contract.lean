module

public import VerifiedGarbage.Proof.MlDsa.Contract
public import VerifiedGarbage.Proof.Framework.RelCT
public import VerifiedGarbage.Proof.Framework.X86_64.Call
public import VerifiedGarbage.Proof.Framework.X86_64.ModeSim
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.MlKem.X86_64.Rel
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.AddrArith

/-! # ML-DSA on x86-64: the contract of `vg_mldsa_rej_ntt_poly8`, and calls whose result is public -/

@[expose] public section

namespace VG.Proof.MlDsa

open VG
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

/-- `vg_mldsa_rej_ntt_poly8(seeds: *const [u8; 272], a: *mut [u32; 2048], scratch: *mut [u64; 1152]) -> u32`. -/
def rejNTT8Sig : Sig where
  params := [("seeds", .array false .u8 272), ("a", .array true .u32 2048),
    ("scratch", .array true .u64 1152)]
  ret := some .u32

/-- `RejNTTPoly` eight times, as `rejNTT3Contract` does it three times: with
the 34-byte seeds `ρ₀, …, ρ₇` at `seeds` (`seed4`), writes `RejNTTPoly(ρₖ)`
to the polynomial at `a + 1024 k` (`poly4`), reduced, for each `k`, and
returns 1; or returns 0 if one does not finish within the least bound, and
`a` is unspecified. May leak the seeds. -/
def rejNTT8Contract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  rejNTT8Sig.contract A
    (post := fun seeds a _scratch m m' r =>
      (r = 1 → ∀ k < 8, Reduced m' (poly4 a k)) ∧
        ((r = 1 ∧ ∀ k < 8, ∃ b : Bounds,
            rejNTTPoly b.rejNTT (seed4 m seeds k) = some (polyAt m' (poly4 a k))) ∨
          (r = 0 ∧ ∃ k < 8, rejNTTPoly minBounds.rejNTT (seed4 m seeds k) = none)))
    (writeArgs := true)
    (stack := stack)
    (leak := some fun seeds _a _scratch m => leakBytes (bytesAt m seeds 272))

/-- The 272 bytes of the seeds, from each seed. -/
theorem bytes272 {m m' : Mem} {a a' : Addr} (h : ∀ k < 8, seed4 m a k = seed4 m' a' k) :
    bytesAt m a 272 = bytesAt m' a' 272 := by
  refine List.ext_getElem (by rw [Proof.MlKem.bytesAt_length, Proof.MlKem.bytesAt_length]) fun i hi _ => ?_
  rw [Proof.MlKem.bytesAt_length] at hi
  have e := congrArg (List.getD · (i % 34) 0) (h (i / 34) (by omega))
  simp only [seed4] at e
  rw [Proof.MlKem.bytesAt_getD _ _ (Nat.mod_lt _ (by decide)), Proof.MlKem.bytesAt_getD _ _ (Nat.mod_lt _ (by decide)),
    BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at e
  rw [Proof.MlKem.bytesAt_getElem, Proof.MlKem.bytesAt_getElem]
  exact e

end VG.Proof.MlDsa

/-! ## Calls whose result is public -/

namespace VG.Proof.MlDsa.X86_64

open VG VG.X86_64

/-- The result of `c` (the low 32 bits of `rax`) is the same in two runs from
states that satisfy `k.pre` and agree on `k.pub`. -/
def RetPub (k : Contract isa) (c : Prog isa) : Prop :=
  RelCT isa (fun s₁ s₂ => k.pre s₁ ∧ k.pre s₂ ∧ k.pub s₁ s₂) c
    fun s₁ s₂ => (s₁.gpr .rax).setWidth 32 = (s₂.gpr .rax).setWidth 32

/-- `RetPub` from public data that agree but in MXCSR, for code that never
touches it (`Exec.withMx`). -/
theorem RetPub.mxFree {k : Contract isa} {c : Prog isa} (h : RetPub k c)
    (hc : c.allInstrs (fun i => !touchesMxcsr i) = true) (hpre : ∀ s m, k.pre s → k.pre (s.withMx m)) :
    RetPub k.mxFree c := fun s₁ s₂ t₁ t₂ s₁' s₂' ⟨h₁, h₂, hp⟩ e₁ e₂ =>
  h s₁ (s₂.withMx s₁.mxcsr) t₁ t₂ s₁' (s₂'.withMx s₁.mxcsr) ⟨h₁, hpre _ _ h₂, hp⟩ e₁
    (Exec.withMx (noTouch_instrs hc) e₂ _)

/-- A call of verified code whose result is public in its own runs, narrowed
in each run to regions of its own: the same trace, and the same result. -/
theorem RelCT.callRet {n : String} {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hr : RetPub k c) {P : State → State → Prop}
    (hP : ∀ s₁ s₂, P s₁ s₂ → ∃ rd₁ wr₁ rd₂ wr₂ : List Region,
      k.pre (s₁.callEntry.withRegions rd₁ wr₁) ∧ k.pre (s₂.callEntry.withRegions rd₂ wr₂) ∧
      k.pub (s₁.callEntry.withRegions rd₁ wr₁) (s₂.callEntry.withRegions rd₂ wr₂) ∧
      Covers (rd₁ ++ wr₁) (s₁.rd ++ s₁.wr) ∧ Covers wr₁ s₁.wr ∧
      Covers (rd₂ ++ wr₂) (s₂.rd ++ s₂.wr) ∧ Covers wr₂ s₂.wr ∧ s₁.gpr .rsp = s₂.gpr .rsp) :
    RelCT isa P (.call n c) fun s₁ s₂ => (s₁.gpr .rax).setWidth 32 = (s₂.gpr .rax).setWidth 32 := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  obtain ⟨rd₁, wr₁, rd₂, wr₂, p₁, p₂, hpub, c₁, w₁, c₂, w₂, hsp⟩ := hP _ _ hp
  cases e₁ with
  | call h₁ b₁ r₁ =>
    cases e₂ with
    | call h₂ b₂ r₂ =>
      rw [call_callEntry, Option.some.injEq] at h₁ h₂
      subst h₁ h₂
      -- Each run is the widening of the narrowed run.
      have narrow : ∀ {s : State} {rd wr : List Region} {t : List Leak} {s' : State},
          k.pre (s.callEntry.withRegions rd wr) → Covers (rd ++ wr) (s.rd ++ s.wr) → Covers wr s.wr →
          Exec isa c s.callEntry t s' → ∃ s'', Exec isa c (s.callEntry.withRegions rd wr) t s'' ∧
            s''.gpr = s'.gpr := by
        intro s rd wr t s' hpre hc hw he
        obtain ⟨t', s'', he', -⟩ := hv _ hpre
        have hw' := Exec.widen he' (rd := s.rd) (wr := s.wr) (by simpa using hc) (by simpa using hw)
        simp only [State.withRegions_withRegions] at hw'
        rw [show s.callEntry.withRegions s.rd s.wr = s.callEntry from rfl] at hw'
        obtain ⟨rfl, rfl⟩ := Exec.det he hw'
        exact ⟨_, he', rfl⟩
      obtain ⟨n₁, x₁, g₁⟩ := narrow p₁ c₁ w₁ b₁
      obtain ⟨n₂, x₂, g₂⟩ := narrow p₂ c₂ w₂ b₂
      obtain ⟨ht, hrax⟩ := hr _ _ _ _ _ _ ⟨p₁, p₂, hpub⟩ x₁ x₂
      have q₁ := VG.X86_64.ret_rsp r₁
      have q₂ := VG.X86_64.ret_rsp r₂
      simp only [State.callEntry_rsp] at q₁ q₂
      refine ⟨?_, ?_⟩
      · simp only [q₁, q₂, hsp, ht]
      · simp only [isa, ret] at r₁ r₂
        split at r₁ <;> [skip; cases r₁]
        split at r₂ <;> [skip; cases r₂]
        cases r₁; cases r₂
        simp only [State.setReg]
        rw [← g₁, ← g₂]; exact hrax

/-- The moves of the arguments then a call whose result is public: the same
trace, and the same result, in both runs. -/
theorem glueCallRet_tr {glue : List Instr} {n : String} {c : Prog isa} {k : Contract isa}
    (hv : ∀ s, k.pre s → ∃ t s', Exec isa c s t s' ∧ abiPreserved s s' ∧ k.post s s')
    (hr : RetPub k c) {P : State → State → Prop} {V : State → State → Prop}
    (hgt : RelCT isa P (.block glue) fun _ _ => True)
    (hg : ∀ x y, P x y → WP isa (.block glue) x (V x) ∧ WP isa (.block glue) y (V y))
    (hP : ∀ x y x1 y1, P x y → V x x1 → V y y1 → ∃ rd₁ wr₁ rd₂ wr₂ : List Region,
      k.pre (x1.callEntry.withRegions rd₁ wr₁) ∧ k.pre (y1.callEntry.withRegions rd₂ wr₂) ∧
      k.pub (x1.callEntry.withRegions rd₁ wr₁) (y1.callEntry.withRegions rd₂ wr₂) ∧
      Covers (rd₁ ++ wr₁) (x1.rd ++ x1.wr) ∧ Covers wr₁ x1.wr ∧
      Covers (rd₂ ++ wr₂) (y1.rd ++ y1.wr) ∧ Covers wr₂ y1.wr ∧ x1.gpr .rsp = y1.gpr .rsp) :
    RelCT isa P (.seq (.block glue) (.call n c))
      fun s₁ s₂ => (s₁.gpr .rax).setWidth 32 = (s₂.gpr .rax).setWidth 32 :=
  RelCT.seq (VG.Proof.MlKem.X86_64.RelCT.postDep (Q := fun x1 y1 => ∃ x y, P x y ∧ V x x1 ∧ V y y1) hgt hg
      fun x y _ _ hp h1 h2 => ⟨x, y, hp, h1, h2⟩)
    (RelCT.callRet hv hr fun x1 y1 ⟨x, y, hp, h1, h2⟩ => hP x y x1 y1 hp h1 h2)

end VG.Proof.MlDsa.X86_64
