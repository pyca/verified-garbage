# bench/ only: P-384 inversion prototype for 32-bit x86

Never a PR. `inv28.c`: half-delta divsteps packed in 32-bit words (14 steps a group, 2 groups a pass, 32 passes = 896
steps >= 885), then the update of f, g, d, e in signed 28-bit limbs by the pass's matrix. `inv28.s` is GCC's output
(`gcc -m32 -O2 -msse2 -mtune=generic -fPIC -fno-stack-protector -fno-asynchronous-unwind-tables -mincoming-stack-boundary=2 -S`,
`.file`/`.ident`/GNU-stack lines dropped, symbols prefixed `vg_proto_`), included by the crate's `src/proto_inv.rs`;
`splice.py` replaced the four Fermat ladders of the generated x86 P-384 code (ECDH, public key, ECDSA sign mod p and
mod n) with calls of it.

Checks: `python3 gen_vec.py 1 20000 > vec.txt; gcc -m32 -O2 -o harness harness.c inv28.c mul_p.s mul_n.s; ./harness vec.txt`
(mul_p.s / mul_n.s: the generated `assembly/internal/vg_p384_mul_mod_{p,n}.s` with `.intel_syntax noprefix`, `.globl`),
compares against Python and the ladder run on the generated Montgomery multiplications. `gt.c`: one 14-step group
against plain divsteps on 20M inputs. `tm.c`: rough native TSC timing.
