# riscv64 P-384 inversion by divsteps (bench/ only: never merged)

A speed-only prototype of `vg_p384_inv_mod_p` and `vg_p384_inv_mod_n` for
riscv64, after `proto/inv52.c` (the x86-64 IFMA version): half-delta divsteps on
packed words, 18 passes of 26 + 25 steps (918 >= the proven 885), each pass's
2x2 matrix applied to f, g (exact division by 2^51) and d, e (division by 2^51
Montgomery-style, adding t m).

* `inv.c`: the prototype, in C. Long numbers are 8 limbs of 51 bits, each kept
  shifted left by 13, so that `mulhsu(a, limb << 13)` is `floor(a limb / 2^51)`
  and `mul(a, limb << 13) >> 13` is `a limb mod 2^51`. A step is 14
  instructions, base ISA only (`slli`, `srai` x3, `and` x2, `sltu`, `neg`,
  `xor` x4, `sub`, `addi`), no branch: the masks pass through an empty `asm`
  so that gcc cannot turn the selects into branches (it does without it).
  The update of d and e for pass i runs between pass i + 1's two groups of
  steps, which do not wait for it.
* `consts.h` (from `genconst.py`): m, m and 2^768 mod m in limbs, -1/m mod 2^51.
* `tinv.c`, `mkref.sh`: the check against the generated inversions (the Fermat
  chains of `vg_p384_mul_mod_p` / `_n`), 20,000 inputs mod p and mod n each,
  0, 1, 2 and m - 1 among them, under `qemu-riscv64`.
* `splice.py`: puts gcc's output (`-O2 -march=rv64gc`) in place of the generated
  functions' bodies, behind a wrapper from their ABI (working space in `s0`,
  input at `s0+832` / `s0+1024`, the result `R^2 / x mod m` at `s0+1456`) to C's;
  it keeps `ra` and `t1`.

```sh
python3 -I genconst.py
CC="riscv64-linux-gnu-gcc -O2 -march=rv64gc -mabi=lp64d"
$CC -S inv.c -o inv_p.s && $CC -DMODN -S inv.c -o inv_n.s
./mkref.sh ref.s && $CC -static tinv.c inv_p.s inv_n.s ref.s -o tinv && qemu-riscv64 ./tinv 20000
python3 -I splice.py p inv_p.s ../../crates/verified-garbage-asm-riscv64/src/internal/vg_p384_inv_mod_p.rs
python3 -I splice.py n inv_n.s ../../crates/verified-garbage-asm-riscv64/src/internal/vg_p384_inv_mod_n.rs
```

## What vg's riscv64 model lacks for it

* `mulhsu` (signed x unsigned, high 64 bits) and `mulh` (signed x signed): every
  product of a matrix entry and a limb (per pass 56 `mulhsu`, 8 `mulh`, and 16
  `mulhu`). Both are in Zkt's list of data-independent-latency instructions
  (M extension: `mul`, `mulh`, `mulhsu`, `mulhu`, `mulw`) and need no CPU
  feature beyond M. Without them each is `mulhu` and two more instructions
  (`mulhu(a, b) - (b & (a >> 63))`, the sign mask shared), about 130 more
  instructions a pass, ~9% of the inversion.
* `mulw` (gcc uses it 4 times, for the 32-bit products of the hand-over): `mul`
  then `addiw` does it.
* Nothing else: no Zbb or Zicond. `andn` (Zbb) would not shorten the step, which
  makes its swap mask with `sltu` and `neg`.

Tested only on inputs below m. The chain also accepts an input in [m, 2^384);
the prototype does not reduce one first. It gives a wrong result for x = p,
where the chain gives 0. Other such inputs are untested.

## Measured

Benchmarks run https://github.com/pyca/verified-garbage/actions/runs/51690527753
(riscv64, `f7ccaf56` against main `c89dfc9b`; fastest of each side's copies):

| benchmark | main | prototype | |
|---|---|---|---|
| `ec_p384_public_key/97` | 259.91 µs | 191.47 µs | 26.3% faster |
| `ecdh_p384/48` | 1.33 ms | 1.27 ms | 4.5% faster |
| `ecdsa_p384_sha384_sign/64` | 427.36 µs | 251.12 µs | 41.2% faster |
| `ecdsa_p384_sha384_sign/1024` | 442.70 µs | 261.15 µs | 41.0% faster |
| `ecdsa_p384_sha384_sign/16384` | 615.95 µs | 438.90 µs | 28.7% faster |
| `ecdsa_p384_sha384_verify/64` | 1.73 ms | 1.55 ms | 10.2% faster |
| `ecdsa_p384_sha384_verify/1024` | 1.73 ms | 1.55 ms | 10.4% faster |
| `ecdsa_p384_sha384_verify/16384` | 1.91 ms | 1.73 ms | 9.2% faster |

Code size (`size` of the objects): 7,514 bytes mod p and 8,416 mod n, against
4,736 and 5,120 for the chains (which also call `mul_mod_p` / `mul_mod_n`).
