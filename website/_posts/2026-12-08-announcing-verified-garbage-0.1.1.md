---
title: "Announcing Verified Garbage 0.1.1"
---

I am pleased to announce the release of Verified Garbage 0.1.1. Verified Garbage is a high-performance cryptography library built on formal verification of assembly. You can find Verified Garbage on [`crates.io`](https://crates.io/crates/verified-garbage).

0.1.1 is a small release, which has the following improvements over 0.1.0:

**Reduced Binary Size:** Compiled binaries on arm64 are 35% smaller and x86-64 binaries are 35% smaller. The vast majority of the changes contributing to this were performance neutral (or even performance wins), in a very small number of cases for less commonly used algorithms there may be some very slight performance regressions.

**Much faster P-384 and P-521:** We have significantly optimized P-384 and P-521 operations for both ARM64 and x86-64. Here are some benchmark results on an AMD Zen 5 CPU, comparing against OpenSSL, AWS-LC, and Verified Garbage 0.1.0.

![ECDSA throughput on AMD Ryzen 9 9950X]({{ '/assets/announcing-verified-garbage-0.1.1/ecdsa-ryzen-9950x.png' | relative_url }})

![ECDH throughput on AMD Ryzen 9 9950X]({{ '/assets/announcing-verified-garbage-0.1.1/ecdh-ryzen-9950x.png' | relative_url }})

**Faster ML-KEM and ML-DSA:** We have also continued to optimize ML-KEM and ML-DSA for ARM64 and x86-64.

![ML-KEM throughput on AMD Ryzen 9 9950X]({{ '/assets/announcing-verified-garbage-0.1.1/ml-kem-ryzen-9950x.png' | relative_url }})

![ML-DSA throughput on AMD Ryzen 9 9950X]({{ '/assets/announcing-verified-garbage-0.1.1/ml-dsa-ryzen-9950x.png' | relative_url }})

## Steal this Assembly

For other cryptography projects that are interested in improving the performance for some of their cryptography algorithms (such as P-384 or P-521), please steal our assembly! Verified Garbage is available under a permissive license which should make it possible for any project to incorporate our assembly.

Our goal is to make high assurance, high performance, cryptography more available to the world. We're more than happy if that happens from other projects stealing our assembly!

If for any reason you believe our license precludes you from being able to do this, please file an issue.
