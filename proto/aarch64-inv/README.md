# Prototype only (unverified, never a PR): AArch64 P-384 field inversion

* `old.S`: main's `vg_inv6`, `vg_divsteps59`, `vg_inv_lin` (`extract.py` from the generated assembly).
* `new.S` (`gen_new.py`): an 11-instruction divstep in `vg_divsteps59` and one fused in-place loop
  over the words of f, g, a, b per batch in `vg_inv6`, with instructions the AArch64 model already has.
* `ho_core.S`, `ho.c`: the earlier prototype of `bench/p384-inv-aarch64` (correct for P-384's p and n only).
* `tm3.c`: bit-exactness against main (P-384 and brainpoolP384r1 moduli) and timing of all three.
