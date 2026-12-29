module

-- separate module: isolate the comb correctness proof from the signing wrapper and its literal checks

public import VerifiedGarbage.Impl.Ecdsa.BrainpoolP384r1.AArch64.Comb
public import VerifiedGarbage.Proof.Ecdsa.AArch64.Main
import VerifiedGarbage.Proof.Ecdsa.AArch64.BrainpoolP384r1.Config
import VerifiedGarbage.Proof.BrainpoolP384r1.HComb
import VerifiedGarbage.Proof.BrainpoolP384r1.HCombS
import VerifiedGarbage.Proof.BrainpoolP384r1.Prime
import VerifiedGarbage.Proof.Ecdsa.AArch64.CombLC

/-! # brainpoolP384r1 signing: the signed comb computes [k]G -/

@[expose] public section

namespace VG.Proof.Ecdsa.AArch64.BrainpoolP384r1.Comb

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Ecdsa.AArch64.BrainpoolP384r1
open VG.Proof.Weierstrass VG.Proof.Weierstrass.AArch64 Spec.Weierstrass

private theorem with_tables_ok (c : Cfg) (h : BaseCfgOk c)
    (tbl : List (List (Nat × Nat))) (start : Nat × Nat) (tsym : String) :
    BaseCfgOk { c with tbl := tbl, start := start, tsym := tsym } where
  room := h.room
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
  with_tables_ok brainpoolp384r1 (brainpoolp384r1_ok hI) _ _ _

/-- The comb's facts: its table checked by `Proof.BrainpoolP384r1.hcombSOk`, and every addition by
`Proof.BrainpoolP384r1.hcombSSafe`. -/
private theorem combLOk (hC : Law Spec.BrainpoolP384r1.curve) :
    CombLOk combCfg 7 4 14 67 383 (ptN Spec.BrainpoolP384r1.curve Proof.BrainpoolP384r1.hcombP) where
  hamb := Proof.BrainpoolP384r1.hcombSOk hC
  w49 := by decide
  nc1 := by decide
  st1 := by decide
  sum := by decide
  ws := by decide
  N := by decide
  fit := by decide +kernel
  nle := by decide +kernel
  n8 := by decide
  quiet := by unfold Quiet; decide +kernel
  npr := Proof.BrainpoolP384r1.n_prime
  safe := Proof.BrainpoolP384r1.hcombSSafe

theorem correct (hC : Law Spec.BrainpoolP384r1.curve) (hI : InvSounds) :
    CombCorrect combCfg comb :=
  combLC_ok (cfg_ok hI) hC (combLOk hC) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end VG.Proof.Ecdsa.AArch64.BrainpoolP384r1.Comb
