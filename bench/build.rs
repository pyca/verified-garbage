// Prototype, not for merging: builds crypto-notes' C library for a comparison.
use std::process::Command;
fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    let out = std::env::var("OUT_DIR").unwrap();
    let dir = format!("{out}/crypto-notes");
    if !std::path::Path::new(&dir).exists() {
        assert!(Command::new("git").args(["clone", "-q", "--depth", "1", "https://github.com/anthropics/crypto-notes", &dir]).status().unwrap().success());
    }
    let code = format!("{dir}/notes/000003-fast-mlkem-mldsa/code");
    assert!(Command::new("make").args(["-s", "-j4", "-C", &code, "build/libfastpq.a"]).status().unwrap().success());
    assert!(Command::new("objcopy").args(["--globalize-symbol=fastpq_dsa_row_avx2", &format!("{code}/build/libfastpq.a")]).status().unwrap().success());
    println!("cargo::rustc-link-search=native={code}/build");
    println!("cargo::rustc-link-lib=static=fastpq");
}
