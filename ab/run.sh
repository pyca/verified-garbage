#!/bin/sh
# Prototype: time base (va) and head (vb) in one binary, in alternating slices.
set -e
W=$GITHUB_WORKSPACE
rm -rf /tmp/abva /tmp/abvb /tmp/abx; cp -r "$W/base" /tmp/abva; cp -r "$W/head" /tmp/abvb; cp -r "$W/head/ab" /tmp/abx
sed -i 's/"0\.1\.1"/"0.1.99"/;s/"=0\.1\.1"/"=0.1.99"/' /tmp/abva/Cargo.toml
for d in /tmp/abva /tmp/abvb; do for c in $d/crates/*/; do [ -e "$c/src/lib.rs" ] || { mkdir -p "$c/src"; : > "$c/src/lib.rs"; }; done; done
cd /tmp/abx
cargo build --release 2>&1 | tail -20
grep -m1 'model name' /proc/cpuinfo | sed 's/^/CMP /'
target/release/eq | sed 's/^/CMP eq /'
for f in ""; do
  if [ -n "$f" ]; then export VG_CPU_FEATURES=$f; echo "CMP $f"; target/release/eq | sed 's/^/CMP eq /'; fi
  for i in 1 2 3 4 5 6 7 8 9 10; do SECS=1 target/release/ab kem768-keygen kem768-encaps kem768-decaps kem1024-keygen kem1024-encaps kem1024-decaps dsa44-keygen dsa65-keygen dsa87-keygen dsa44-sign dsa65-sign dsa87-sign; done
done
