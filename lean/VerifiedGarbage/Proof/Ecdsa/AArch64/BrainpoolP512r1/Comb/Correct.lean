module

-- separate module: isolate the comb correctness proof from the signing wrapper and its literal checks

public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP512r1.AArch64.Comb
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Main
import VerifiedGarbage.Proof.Ecdsa.AArch64.BrainpoolP512r1.Config
import VerifiedGarbage.Proof.BrainpoolP512r1.HComb2
import VerifiedGarbage.Proof.BrainpoolP512r1.Prime
import VerifiedGarbage.Proof.Ecdsa.AArch64.CombZ

/-! # brainpoolP512r1 signing: the signed comb computes [k]G -/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64.BrainpoolP512r1.Comb

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.AArch64.BrainpoolP512r1
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 Spec.Weierstrass

private theorem with_tables_ok (c : Cfg) (h : BaseCfgOk c)
    (tbl : List (List (Nat × Nat))) (start : Nat × Nat) (tsym : String) :
    BaseCfgOk { c with tbl := tbl, start := start, tsym := tsym } where
  n0 := h.n0
  n10 := h.n10
  onG := h.onG
  p_odd := h.p_odd
  n_odd := h.n_odd
  p_lt := h.p_lt
  n_lt := h.n_lt
  p_ge := h.p_ge
  n_ge := h.n_ge
  p_lt_2n := h.p_lt_2n
  minv_p := h.minv_p
  minv_n := h.minv_n
  red_p := h.red_p
  red_n := h.red_n
  len8 := h.len8
  len_lo := h.len_lo
  len_hi := h.len_hi
  sh := h.sh
  n4 := h.n4
  sound_p := h.sound_p
  inv_p := h.inv_p
  inv_n := h.inv_n
  chain_n := h.chain_n
  call_p := h.call_p
  call_n := h.call_n
  inv_at := h.inv_at
  inv_fn := h.inv_fn
  check_fn := h.check_fn
  padd := fun hn => ⟨(h.padd hn).n4, (h.padd hn).pres, (h.padd hn).vec, (h.padd hn).presV, (h.padd hn).nf⟩

theorem cfg_ok (hI : InvSounds) : BaseCfgOk combCfg :=
  with_tables_ok brainpoolp512r1 (brainpoolp512r1_ok hI) _ _ _

/-- The comb's facts: its table checked by `Proof.BrainpoolP512r1.hcomb2Rows`, and its last addition of
distinct points for every `k < n` (`safe62_of_checks`). -/
private theorem combZOk (hC : Law Spec.BrainpoolP512r1.curve) :
    CombZOk combCfg 42 4 (ptN Spec.BrainpoolP512r1.curve Proof.BrainpoolP512r1.hcomb2P) where
  len := by decide
  hamb := hambOk_of_gRows (Proof.BrainpoolP512r1.hcomb2Rows hC) (nf := 42) (w := 6) (by decide) (by decide)
  top := hRows_top hC (Proof.BrainpoolP512r1.hcomb2Rows hC) (nf := 42) (b := 252) (t := 4) (by decide) (by decide)
  tb := by decide
  nfb := by decide
  N := by decide
  n2 := by decide +kernel
  nle := by decide +kernel
  n8 := by decide
  npr := Proof.BrainpoolP512r1.n_prime
  safe := by
    rw [show Impl.Ecdsa.AArch64.CombZ.c0 combCfg 42 4 =
      2229422861146182273958711091523346352658378088247019433189482128260853509830064224211446283761689233916290229908228385135329833599032262986539628445269963 by decide +kernel]
    exact safe62_of_checks (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem correct (hC : Law Spec.BrainpoolP512r1.curve) (hI : InvSounds) :
    CombCorrect combCfg comb :=
  combZ_ok (cfg_ok hI) hC (combZOk hC)

end VG.Proof.Ecdsa.AArch64.BrainpoolP512r1.Comb
