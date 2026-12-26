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
    if std::env::var("CARGO_CFG_TARGET_ARCH").unwrap() == "aarch64" {
        let f = format!("{code}/asm/aarch64/dsa_wide.S");
        let mut t = std::fs::read_to_string(&f).unwrap();
        for n in ["products5", "row_head", "row_tail"] {
            t = t.replace(&format!("FASTP_STATIC fastpq_dsa_{n}_wide"), &format!("FASTP_LOCAL fastpq_dsa_{n}_wide"));
        }
        std::fs::write(&f, t).unwrap();
        let f = format!("{code}/asm/aarch64/dsa_windows.S");
        let t = std::fs::read_to_string(&f).unwrap().replace("FASTP_STATIC fastpq_dsa_small_product65_neon", "FASTP_LOCAL fastpq_dsa_small_product65_neon");
        std::fs::write(&f, t).unwrap();
    }
    assert!(Command::new("make").args(["-s", "-j4", "-C", &code, "build/libfastpq.a"]).status().unwrap().success());
    println!("cargo::rustc-link-search=native={code}/build");
    println!("cargo::rustc-link-lib=static=fastpq");
}
