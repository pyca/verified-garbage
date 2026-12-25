#!/bin/sh
# Prototype: search the order of a Keccak round's instructions on this CPU.
set -e
rm -rf /tmp/kz; cp -r "$GITHUB_WORKSPACE/head/kz" /tmp/kz; cd /tmp/kz
cargo build --release 2>&1 | tail -5
target/release/kz search 40
