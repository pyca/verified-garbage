//! Prototype, not for merging: searches for the fastest order of the instructions
//! of ARM64 functions on the CPU it runs on.
const FILES: &[(&str, &str)] = &[
    ("ci.py", include_str!("../../mb/ci.py")),
    ("h.c", include_str!("../../mb/h.c")),
    ("hs.py", include_str!("../../mb/hs.py")),
    ("tab_vg_mldsa_dot_inverse4.s", include_str!("../../mb/tab_vg_mldsa_dot_inverse4.s")),
    ("tab_vg_mldsa_montgomery_dot5.s", include_str!("../../mb/tab_vg_mldsa_montgomery_dot5.s")),
    ("tab_vg_mldsa_montgomery_inv_ntt.s", include_str!("../../mb/tab_vg_mldsa_montgomery_inv_ntt.s")),
    ("tab_vg_mldsa_ntt_lazy.s", include_str!("../../mb/tab_vg_mldsa_ntt_lazy.s")),
    ("tab_vg_mlkem16_inv_ntt.s", include_str!("../../mb/tab_vg_mlkem16_inv_ntt.s")),
    ("tab_vg_mlkem16_ntt.s", include_str!("../../mb/tab_vg_mlkem16_ntt.s")),
    ("vg_mldsa_dot_inverse4.s", include_str!("../../mb/vg_mldsa_dot_inverse4.s")),
    ("vg_mldsa_montgomery_dot5.s", include_str!("../../mb/vg_mldsa_montgomery_dot5.s")),
    ("vg_mldsa_montgomery_inv_ntt.s", include_str!("../../mb/vg_mldsa_montgomery_inv_ntt.s")),
    ("vg_mldsa_ntt_lazy.s", include_str!("../../mb/vg_mldsa_ntt_lazy.s")),
    ("vg_mlkem16_inv_ntt.s", include_str!("../../mb/vg_mlkem16_inv_ntt.s")),
    ("vg_mlkem16_ntt.s", include_str!("../../mb/vg_mlkem16_ntt.s")),
];
pub fn run() {
    let cpu = std::fs::read_to_string("/proc/cpuinfo").unwrap_or_default();
    let part = cpu.lines().find(|l| l.starts_with("CPU part"));
    eprintln!("MB {}", part.unwrap_or(""));
    let d = "/tmp/mb";
    std::fs::create_dir_all(d).unwrap();
    for (n, t) in FILES {
        std::fs::write(format!("{d}/{n}"), t).unwrap();
    }
    let mut c = std::process::Command::new("sh");
    let cmd = "python3 ci.py 280 1 vg_mldsa_dot_inverse4 vg_mlkem16_inv_ntt vg_mlkem16_ntt vg_mldsa_ntt_lazy vg_mldsa_montgomery_inv_ntt vg_mldsa_montgomery_dot5";
    let o = c.args(["-c", cmd]).current_dir(d).output();
    let o = o.unwrap();
    eprintln!("{}", String::from_utf8_lossy(&o.stdout));
    let e = String::from_utf8_lossy(&o.stderr);
    for l in e.lines().rev().take(12) {
        eprintln!("MBERR {l}");
    }
}
