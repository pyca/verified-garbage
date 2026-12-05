# What `signRejectNear` leaks

A proof that what [#7060](https://github.com/pyca/verified-garbage/pull/7060) lets ML-DSA signing reveal of a rejected
attempt can be simulated from public values, up to a negligible distance, under the assumptions below. It extends the proof
of [mldsa-rejorder](https://github.com/bwesterb/mldsa-rejorder) (`RejOrder.lean`, which it imports) from the order of the
checks to that repository's idea P1 (`IDEAS.md`). This branch is not meant to be merged.

## What is proven

`Contract.lean`, `contract`: all that the contract's `signLeakLoop` says that signing may leak is a function of public
values (`A`, `t` and `t₀`), of the `c̃` of each attempt, and of what the model below says that the attempt reveals.

The model reveals more than the contract does: of a rejected attempt, for *every* polynomial of `z` and `r₀`, whether it
passes, fails at its first near coefficient, or fails only elsewhere; and of an attempt that passes both checks, `z`.
So it covers any order of the checks, too.

`Attempts.lean`, `mldsa44`, `mldsa65` and `mldsa87`: what 2^80 attempts with one key and random challenges reveal is this
far from what a simulator makes of `(A, t)` alone, but for this fraction of the matrices `A`:

| | Distance to the simulator | Fraction of `A` for which it may be larger |
|---|---|---|
| ML-DSA-44 | ≤ 2^-129 | ≤ 2^-129 |
| ML-DSA-65 | ≤ 2^-186 | ≤ 2^-185 |
| ML-DSA-87 | ≤ 2^-261 | ≤ 2^-262 |

All theorems depend on Lean's standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## What is not

* **The hash as a random oracle.** The challenge of each attempt is uniform and independent of its `w`, although it is
  `H` of `w`'s high bits. The contract before #7060 needs this too: it reveals the `c̃` of rejected attempts.
* **The pseudorandom functions.** The masks `y` (`ExpandMask`) and the matrix `A` (`ExpandA`) are uniform, and the secrets
  are chosen independently of `A`.
* **`t₀` is public**, as ML-DSA's security proofs and the contract before #7060 take it to be.
* **Around the loop.** `contract` is about `signLeakLoop`, for secrets in `[-η, η]`, not about `signLeak`, which decodes
  the private key first (a malformed key can hold larger ones).

## How it works

Which coefficients of `r₀` are near depends on `w = A y`, and so on `y`: unlike the contract before
#7060, this leak is not independent of the secrets exactly. It would be if `w` were uniform and independent of `y`, as each
coefficient's values are as often near and failing for every secret. `RejOrder.lean` bounds how far `w` is from that, on
average over `A`, for tests of `w` that are products of one test per coefficient. All tests here contain the coefficients
that are not near, so sums of such products are closed under multiplication (`States.lean`, `Sg`), and the state of every
polynomial is one of a few of them.

| File | |
|---|---|
| `Deviation.lean` | The bound for one product of tests |
| `States.lean` | The states of the polynomials as sums of them |
| `Simulator.lean` | One attempt and its simulator |
| `Bounds.lean` | The numbers for each parameter set |
| `Attempts.lean` | Keys, challenges and many attempts |
| `Arith.lean`, `Checks.lean`, `Contract.lean` | The spec and the contract of this repository |

## Checking it

With this repository's Lean build restored or built in `lean/` (with its private parts: `ci/lean_cache.py fill-private`
if it was unpacked without), `./build.sh` fetches `RejOrder.lean` and the whole of Mathlib, and checks everything in about
a minute.
