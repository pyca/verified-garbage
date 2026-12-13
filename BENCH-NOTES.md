# Why this branch is not a PR (remove this file before opening one)

The riscv64 crate shrinks by 23,296 B, but GCM at small sizes gets slower on the
benchmark runner, which breaks the 1% rule:

* Run 49085463119 (round loops unaligned): gcm-encrypt-out-of-place/384 +4.47%.
* Run 49087445860 (round loops at 0 mod 64): gcm-decrypt/128 +4.58%
  (base 11,227 ns, head 11,741 ns). All 7 fresh copies agree: base medians
  11298 11227 11274 11313 11480 11359 11318, head 11758 11810 11973 11957 11782
  11741 12142. gcm-encrypt/128 is 2.5% faster in every copy. Every aes-ctr row
  is within +0.94%.

The executed instructions do not explain it. Counted under qemu
(`-one-insn-per-tb -d exec,nochain`), 10 iterations of the benchmark's body
(`AesGcm::new` and then decrypt or encrypt in place, 128 bytes, 16 bytes of AAD),
including the program's startup:

| path | main | branch | per operation |
|---|---|---|---|
| decrypt 128 | 665,627 | 665,947 | +32 (+0.1%) |
| encrypt 128 | 651,797 | 652,257 | +46 (+0.1%) |

Decrypt, which gets slower, adds fewer instructions than encrypt, which gets
faster. So the loop form does not add work on this path, and a separate
single-group fast path would not remove any. The cause is not established.
