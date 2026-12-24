# bench/ only: a divstep P-384 inversion for POWER (ppc64le)

A speed prototype, never a PR. `inv51.c` is the scheme of `proto/inv52.c` on
branch `bench/p384-comb-kara` (half-delta divsteps on packed words, 18 passes of
26 + 25 steps) with a scalar update of f, g, d, e in 8 limbs of 51 bits
(`mulld`/`mulhd`). Its result is `R^2 x^-1 mod m`, `R = 2^384`, as the
generated `vg_p384_inv_mod_p` (x at ws+832) and `vg_p384_inv_mod_n` (x at
ws+1840) return at ws+1456.

    F="-O2 -mcpu=power8 -mno-vsx -mno-altivec -fno-tree-vectorize"
    powerpc64le-linux-gnu-gcc $F -c inv51.c -o inv51.o
    # the generated functions, from crates/verified-garbage-asm-powerpc64le/assembly/internal/*.s,
    # with `{sym}` replaced by `sym`, as vg_p384_*.S
    powerpc64le-linux-gnu-gcc -O2 -static -o test test.c inv51.o callvg.S vg_p384_*.S
    qemu-ppc64le ./test full    # 20000 cases, bit-exact mod p and mod n

The machine code of `inv51_p` and `inv51_n` replaces the bodies of
`src/internal/vg_p384_inv_mod_{p,n}.rs` in the POWER crate.
