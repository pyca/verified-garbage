//! Prototype, not for merging: searches for the fastest order of the instructions
//! of ARM64 functions on the CPU it runs on.
const FILES: &[(&str, &str)] = &[
    ("ca_vg_mldsa_dot_inverse4.json", include_str!("../../mb/ca_vg_mldsa_dot_inverse4.json")),
    ("ca_vg_mldsa_montgomery_inv_ntt.json", include_str!("../../mb/ca_vg_mldsa_montgomery_inv_ntt.json")),
    ("ca_vg_mldsa_ntt_lazy.json", include_str!("../../mb/ca_vg_mldsa_ntt_lazy.json")),
    ("ca_vg_mlkem16_inv_ntt.json", include_str!("../../mb/ca_vg_mlkem16_inv_ntt.json")),
    ("ca_vg_mlkem16_ntt.json", include_str!("../../mb/ca_vg_mlkem16_ntt.json")),
    ("cb_vg_mldsa_dot_inverse4.json", include_str!("../../mb/cb_vg_mldsa_dot_inverse4.json")),
    ("cb_vg_mldsa_montgomery_inv_ntt.json", include_str!("../../mb/cb_vg_mldsa_montgomery_inv_ntt.json")),
    ("cb_vg_mldsa_ntt_lazy.json", include_str!("../../mb/cb_vg_mldsa_ntt_lazy.json")),
    ("cb_vg_mlkem16_inv_ntt.json", include_str!("../../mb/cb_vg_mlkem16_inv_ntt.json")),
    ("cb_vg_mlkem16_ntt.json", include_str!("../../mb/cb_vg_mlkem16_ntt.json")),
    ("ci.py", include_str!("../../mb/ci.py")),
    ("cv_vg_mldsa_dot_inverse4.json", include_str!("../../mb/cv_vg_mldsa_dot_inverse4.json")),
    ("cv_vg_mldsa_montgomery_inv_ntt.json", include_str!("../../mb/cv_vg_mldsa_montgomery_inv_ntt.json")),
    ("cv_vg_mldsa_ntt_lazy.json", include_str!("../../mb/cv_vg_mldsa_ntt_lazy.json")),
    ("cv_vg_mlkem16_inv_ntt.json", include_str!("../../mb/cv_vg_mlkem16_inv_ntt.json")),
    ("cv_vg_mlkem16_ntt.json", include_str!("../../mb/cv_vg_mlkem16_ntt.json")),
    ("cw_vg_mldsa_dot_inverse4.json", include_str!("../../mb/cw_vg_mldsa_dot_inverse4.json")),
    ("cw_vg_mldsa_montgomery_inv_ntt.json", include_str!("../../mb/cw_vg_mldsa_montgomery_inv_ntt.json")),
    ("cw_vg_mldsa_ntt_lazy.json", include_str!("../../mb/cw_vg_mldsa_ntt_lazy.json")),
    ("cw_vg_mlkem16_inv_ntt.json", include_str!("../../mb/cw_vg_mlkem16_inv_ntt.json")),
    ("cw_vg_mlkem16_ntt.json", include_str!("../../mb/cw_vg_mlkem16_ntt.json")),
    ("h.c", include_str!("../../mb/h.c")),
    ("hs.py", include_str!("../../mb/hs.py")),
    ("tab_vg_mldsa_dot_inverse4.s", include_str!("../../mb/tab_vg_mldsa_dot_inverse4.s")),
    ("tab_vg_mldsa_dot_inverse5.s", include_str!("../../mb/tab_vg_mldsa_dot_inverse5.s")),
    ("tab_vg_mldsa_dot_inverse7.s", include_str!("../../mb/tab_vg_mldsa_dot_inverse7.s")),
    ("tab_vg_mldsa_montgomery_inv_ntt.s", include_str!("../../mb/tab_vg_mldsa_montgomery_inv_ntt.s")),
    ("tab_vg_mldsa_ntt_lazy.s", include_str!("../../mb/tab_vg_mldsa_ntt_lazy.s")),
    ("tab_vg_mlkem16_inv_ntt.s", include_str!("../../mb/tab_vg_mlkem16_inv_ntt.s")),
    ("tab_vg_mlkem16_ntt.s", include_str!("../../mb/tab_vg_mlkem16_ntt.s")),
    ("vg_mldsa_dot_inverse4.s", include_str!("../../mb/vg_mldsa_dot_inverse4.s")),
    ("vg_mldsa_dot_inverse5.s", include_str!("../../mb/vg_mldsa_dot_inverse5.s")),
    ("vg_mldsa_dot_inverse7.s", include_str!("../../mb/vg_mldsa_dot_inverse7.s")),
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
    let cmd = "python3 ci.py 0 1 vg_mlkem16_inv_ntt vg_mlkem16_ntt; python3 ci.py 280 3 vg_mldsa_ntt_lazy vg_mldsa_montgomery_inv_ntt vg_mldsa_dot_inverse4 vg_mldsa_dot_inverse5 vg_mldsa_dot_inverse7";
    let o = c.args(["-c", cmd]).current_dir(d).output();
    let o = o.unwrap();
    eprintln!("{}", String::from_utf8_lossy(&o.stdout));
    let e = String::from_utf8_lossy(&o.stderr);
    for l in e.lines().rev().take(12) {
        eprintln!("MBERR {l}");
    }
}
