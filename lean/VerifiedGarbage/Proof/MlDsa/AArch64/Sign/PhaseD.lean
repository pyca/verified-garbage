module

public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.PhaseA
public import VerifiedGarbage.Proof.MlDsa.AArch64.Call.Hash
public import VerifiedGarbage.Proof.MlDsa.AArch64.Sign.Windows
import VerifiedGarbage.Proof.MlDsa.Sign.Mem
import VerifiedGarbage.Proof.MlKem.Mem
import VerifiedGarbage.Proof.Framework.Contract

/-!
# ML-DSA signing on AArch64: the private key and `ρ″`

Once `Â` is sampled (`IM`): the tables of `s₁[r]` and `s₂[i]` (`TFam`), the
`BitUnpack` of their pieces of `sk` (`S1b`, `S2b`), and `t̂₀[i]`, the `NTT` of
the `BitUnpack` of its (`T0v`; `S1v` and `S2v` are `ŝ₁` and `ŝ₂`), and
`ρ″ = H(K ‖ rnd ‖ μ, 64)` (`rppOf`); and the layout checks of decoding
(`idChk`, `decChk`, `dChk`).
-/

@[expose] public section

namespace VG.Proof.MlDsa.AArch64.Sign

variable {keccak : VG.Proof.Sha3.AArch64.Permutation}

open VG VG.AArch64 VG.Impl.MlDsa.AArch64.Sign
open VG.Impl.MlDsa.AArch64.Call (Ptr sc Arg glue callAt setB and24 seqR movV lea)
open VG.Proof.MlDsa.Sign
open VG.Spec.MlDsa
open VG.Spec.Sha3 (bytesAt)

section
variable (p : Params)

/-- The slots of the tables of `s₁` and `s₂`, and of `t̂₀`. -/
abbrev s1Base : Nat := 5 + 2 * p.k + 2 * p.ℓ
abbrev s2Base : Nat := 5 + 2 * p.k + 3 * p.ℓ
abbrev t0Base : Nat := 5 + 3 * p.k + 3 * p.ℓ

/-- `ŝ₁[r]`, `ŝ₂[i]` and `t̂₀[i]`, and the encodings of `s₁[r]` and `s₂[i]`, of the function
entered in `σ`. -/
abbrev S1v (σ : State) (r : Nat) : Poly := s1F p (skOf p σ) r
abbrev S2v (σ : State) (i : Nat) : Poly := s2F p (skOf p σ) i
abbrev S1b (σ : State) (r : Nat) : List Byte := ((skOf p σ).drop (128 + lenS p * r)).take (lenS p)
abbrev S2b (σ : State) (i : Nat) : List Byte := ((skOf p σ).drop (128 + lenS p * p.ℓ + lenS p * i)).take (lenS p)
abbrev T0v (σ : State) (i : Nat) : Poly := t0F p (skOf p σ) i

/-- `ρ″ = H(K ‖ rnd ‖ μ, 64)`. -/
abbrev rppOf (σ : State) : List Byte := H (((skOf p σ).drop 32).take 32 ++ rndOf σ ++ muOf σ) 64

end

/-! ## `Â` -/

/-- `Â` sampled within `maxBounds`, in its slots. -/
structure IM (p : Params) (D : Nat) (σ s : State) : Prop where
  st : St p D σ s
  ok : ∀ e < p.k * p.ℓ, (rejNTTPoly maxBounds.rejNTT (seedE p σ e)).isSome
  A : Fam s (aBase p) (p.k * p.ℓ) (aVal p σ)

def imChk (p : Params) (ws : List (Ptr × Nat)) : Bool := stChk p ws && famChk (sgR p) (sgW p) ws (aBase p) (p.k * p.ℓ)

theorem IM.step {p : Params} {D : Nat} {σ s s' : State} (h : IM p D σ s) {ws : List (Ptr × Nat)}
    (hP : PPostB D s s' ws) (hc : imChk p ws = true) : IM p D σ s' := by
  simp only [imChk, Bool.and_eq_true] at hc
  exact ⟨h.st.step hP hc.1, h.ok, Fam.keep h.st.lay hP hc.2 h.A⟩

/-! ## The private key -/

/-- The table of the polynomial of `η` with the encoding `l`, in slot `j`. -/
abbrev TabAt (s : State) (η j : Nat) (l : List Byte) : Prop :=
  TableOf 1024 s.mem (pa s (pS j)) (tabB η) fun i => (bitUnpack l η η)[i]!

/-- Such tables of `g 0`, …, `g (m - 1)` in the slots from `b`. -/
def TFam (s : State) (η b m : Nat) (g : Nat → List Byte) : Prop := ∀ j < m, TabAt s η (b + j) (g j)

theorem TFam.keep {D η : Nat} {rbs wbs : List (Reg × Nat)} {s s' : State} (L : Lay D rbs wbs s)
    {ws : List (Ptr × Nat)} (hP : PPostB D s s' ws) {b m : Nat} {g : Nat → List Byte}
    (hc : famChk rbs wbs ws b m = true) (h : TFam s η b m g) : TFam s' η b m g := fun j hj => by
  have hk := famChk_one hc hj
  have hb := L.keepBytes hP hk
  show TableOf 1024 s'.mem (pa s' (pS (b + j))) _ _
  rw [hP.pa (L.keepBs hk)] at hb ⊢
  exact (h j hj).congr (bytes_of_bytesAt hb)

theorem TFam.snoc {s : State} {η b m : Nat} {g : Nat → List Byte} (h : TFam s η b m g) (h' : TabAt s η (b + m) (g m)) :
    TFam s η b (m + 1) g := fun j hj => by
  rcases (by omega_using [hj] : j < m ∨ j = m) with hj | rfl
  exacts [h j hj, h']

def idChk (p : Params) (ws : List (Ptr × Nat)) (a b c : Nat) : Bool :=
  imChk p ws && famChk (sgR p) (sgW p) ws (s1Base p) a && famChk (sgR p) (sgW p) ws (s2Base p) b && famChk (sgR p) (sgW p) ws (t0Base p) c

theorem pS_bases (j : Nat) : (pS j).1 ∈ keptRegs := by simp

theorem sc_bases (o : Nat) : (sc o).1 ∈ keptRegs := by simp

theorem pa_add (s : State) (r : Reg) (a b : Nat) : pa s (r, a) + BitVec.ofNat 64 b = pa s (r, a + b) := by
  rw [pa, pa, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem sk_slice {p : Params} {D : Nat} {σ s : State} (h : St p D σ s) {o len : Nat} (hk : o + len ≤ p.skLen) :
    bytesAt s.mem (pa s (.x25, o)) len = ((skOf p σ).drop o).take len := by
  rw [← h.sk, VG.Proof.MlKem.bytesAt_slice _ _ hk, pa_add, Nat.zero_add]

/-- What decoding a polynomial of `len` bytes at `src` to slot `j` needs of the layout. -/
def decChk (p : Params) (a b c : Nat) (src : Ptr) (len j : Nat) : Bool :=
  rwChk (sgR p) (sgW p) src len (pS j) 1024 && ipChkS (sgR p) (sgW p) (pS j) &&
    idChk p [(pS j, 1024)] a b c && idChk p [(pS j, 1024), (sc oPS, 1024)] a b c

/-- What a table of the `sLen p` bytes at `src` in slot `j` needs of the layout. -/
def tbChk (p : Params) (a b : Nat) (src : Ptr) (j : Nat) : Bool :=
  tabChk p (sgR p) (sgW p) src (pS j) && idChk p [(pS j, 1024)] a b 0

/-- What decoding the private key needs of the layout. -/
def dChk (p : Params) : Bool :=
  (List.range p.ℓ).all (fun r => tbChk p r 0 (.x25, skS1 p r) (s1Base p + r) &&
      decide (skS1 p r + sLen p ≤ p.skLen)) &&
    (List.range p.k).all (fun i => tbChk p p.ℓ i (.x25, skS2 p i) (s2Base p + i) &&
      decide (skS2 p i + sLen p ≤ p.skLen)) &&
    (List.range p.k).all (fun i => decChk p p.ℓ p.k i (.x25, skT0 p i) 416 (t0Base p + i) &&
      decide (skT0 p i + 416 ≤ p.skLen)) &&
    hashChk (sgR p) (sgW p) [⟨.x25, 32, 32⟩, ⟨.x26, oRND, 32⟩, ⟨.x27, 0, 64⟩] ⟨.x26, oMS, 64⟩ &&
    idChk p [(sc 0, 200), (sc 200, 640), (sc oMS, 64)] p.ℓ p.k p.k && inB (sgB p) (sc oMS) 64 &&
    decide (64 ≤ p.skLen)

theorem dChk_ok {p : Params} (h : Ok3 p) : dChk p = true := by
  rcases h with rfl | rfl | rfl <;> decide +kernel

theorem dChk_spec {p : Params} (hc : dChk p = true) :
    (∀ r < p.ℓ, tbChk p r 0 (.x25, skS1 p r) (s1Base p + r) = true ∧ skS1 p r + sLen p ≤ p.skLen) ∧
    (∀ i < p.k, tbChk p p.ℓ i (.x25, skS2 p i) (s2Base p + i) = true ∧ skS2 p i + sLen p ≤ p.skLen) ∧
    (∀ i < p.k, decChk p p.ℓ p.k i (.x25, skT0 p i) 416 (t0Base p + i) = true ∧ skT0 p i + 416 ≤ p.skLen) ∧
    hashChk (sgR p) (sgW p) [⟨.x25, 32, 32⟩, ⟨.x26, oRND, 32⟩, ⟨.x27, 0, 64⟩] ⟨.x26, oMS, 64⟩ = true ∧
    idChk p [(sc 0, 200), (sc 200, 640), (sc oMS, 64)] p.ℓ p.k p.k = true ∧ inB (sgB p) (sc oMS) 64 = true ∧
    64 ≤ p.skLen := by
  simp only [dChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hsk⟩ := hc
  exact ⟨h1, h2, h3, h4, h5, h6, hsk⟩

theorem sLen_eq (p : Params) : sLen p = 32 * bitlen (p.η + p.η) := by rw [← Nat.two_mul]

end VG.Proof.MlDsa.AArch64.Sign
