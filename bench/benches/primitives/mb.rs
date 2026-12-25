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
    ("cp_vg_mldsa_dot_inverse4.json", include_str!("../../mb/cp_vg_mldsa_dot_inverse4.json")),
    ("cp_vg_mldsa_dot_inverse5.json", include_str!("../../mb/cp_vg_mldsa_dot_inverse5.json")),
    ("cp_vg_mldsa_dot_inverse7.json", include_str!("../../mb/cp_vg_mldsa_dot_inverse7.json")),
    ("cp_vg_mldsa_montgomery_inv_ntt.json", include_str!("../../mb/cp_vg_mldsa_montgomery_inv_ntt.json")),
    ("cp_vg_mldsa_ntt_lazy.json", include_str!("../../mb/cp_vg_mldsa_ntt_lazy.json")),
    ("cq_vg_mldsa_dot_inverse4.json", include_str!("../../mb/cq_vg_mldsa_dot_inverse4.json")),
    ("cq_vg_mldsa_dot_inverse5.json", include_str!("../../mb/cq_vg_mldsa_dot_inverse5.json")),
    ("cq_vg_mldsa_dot_inverse7.json", include_str!("../../mb/cq_vg_mldsa_dot_inverse7.json")),
    ("cq_vg_mldsa_montgomery_inv_ntt.json", include_str!("../../mb/cq_vg_mldsa_montgomery_inv_ntt.json")),
    ("cq_vg_mldsa_ntt_lazy.json", include_str!("../../mb/cq_vg_mldsa_ntt_lazy.json")),
    ("cr_vg_mldsa_dot_inverse4.json", include_str!("../../mb/cr_vg_mldsa_dot_inverse4.json")),
    ("cr_vg_mldsa_dot_inverse5.json", include_str!("../../mb/cr_vg_mldsa_dot_inverse5.json")),
    ("cr_vg_mldsa_dot_inverse7.json", include_str!("../../mb/cr_vg_mldsa_dot_inverse7.json")),
    ("cr_vg_mldsa_montgomery_inv_ntt.json", include_str!("../../mb/cr_vg_mldsa_montgomery_inv_ntt.json")),
    ("cr_vg_mldsa_ntt_lazy.json", include_str!("../../mb/cr_vg_mldsa_ntt_lazy.json")),
    ("cs_vg_mldsa_dot_inverse4.json", include_str!("../../mb/cs_vg_mldsa_dot_inverse4.json")),
    ("cs_vg_mldsa_dot_inverse5.json", include_str!("../../mb/cs_vg_mldsa_dot_inverse5.json")),
    ("cs_vg_mldsa_dot_inverse7.json", include_str!("../../mb/cs_vg_mldsa_dot_inverse7.json")),
    ("cs_vg_mldsa_montgomery_inv_ntt.json", include_str!("../../mb/cs_vg_mldsa_montgomery_inv_ntt.json")),
    ("cs_vg_mldsa_ntt_lazy.json", include_str!("../../mb/cs_vg_mldsa_ntt_lazy.json")),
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
    ("mldsa_addn.s", include_str!("../../mb/mldsa_addn.s")),
    ("mldsa_ctail.s", include_str!("../../mb/mldsa_ctail.s")),
    ("mldsa_dot5.s", include_str!("../../mb/mldsa_dot5.s")),
    ("mldsa_dot6.s", include_str!("../../mb/mldsa_dot6.s")),
    ("mldsa_dot8.s", include_str!("../../mb/mldsa_dot8.s")),
    ("mldsa_hp4.s", include_str!("../../mb/mldsa_hp4.s")),
    ("mldsa_hp6.s", include_str!("../../mb/mldsa_hp6.s")),
    ("mldsa_rowp.s", include_str!("../../mb/mldsa_rowp.s")),
    ("mldsa_slow.s", include_str!("../../mb/mldsa_slow.s")),
    ("mldsa_slow2.s", include_str!("../../mb/mldsa_slow2.s")),
    ("mldsa_uh1.s", include_str!("../../mb/mldsa_uh1.s")),
    ("mldsa_uh2.s", include_str!("../../mb/mldsa_uh2.s")),
    ("mlkem_ac10.s", include_str!("../../mb/mlkem_ac10.s")),
    ("mlkem_ac11.s", include_str!("../../mb/mlkem_ac11.s")),
    ("mlkem_erow.s", include_str!("../../mb/mlkem_erow.s")),
    ("mlkem_erow0.s", include_str!("../../mb/mlkem_erow0.s")),
    ("mlkem_krow.s", include_str!("../../mb/mlkem_krow.s")),
    ("tab_mldsa_addn.s", include_str!("../../mb/tab_mldsa_addn.s")),
    ("tab_mldsa_ctail.s", include_str!("../../mb/tab_mldsa_ctail.s")),
    ("tab_mldsa_dot5.s", include_str!("../../mb/tab_mldsa_dot5.s")),
    ("tab_mldsa_dot6.s", include_str!("../../mb/tab_mldsa_dot6.s")),
    ("tab_mldsa_dot8.s", include_str!("../../mb/tab_mldsa_dot8.s")),
    ("tab_mldsa_hp4.s", include_str!("../../mb/tab_mldsa_hp4.s")),
    ("tab_mldsa_hp6.s", include_str!("../../mb/tab_mldsa_hp6.s")),
    ("tab_mldsa_rowp.s", include_str!("../../mb/tab_mldsa_rowp.s")),
    ("tab_mldsa_slow.s", include_str!("../../mb/tab_mldsa_slow.s")),
    ("tab_mldsa_slow2.s", include_str!("../../mb/tab_mldsa_slow2.s")),
    ("tab_mldsa_uh1.s", include_str!("../../mb/tab_mldsa_uh1.s")),
    ("tab_mldsa_uh2.s", include_str!("../../mb/tab_mldsa_uh2.s")),
    ("tab_mlkem_ac10.s", include_str!("../../mb/tab_mlkem_ac10.s")),
    ("tab_mlkem_ac11.s", include_str!("../../mb/tab_mlkem_ac11.s")),
    ("tab_mlkem_erow.s", include_str!("../../mb/tab_mlkem_erow.s")),
    ("tab_mlkem_erow0.s", include_str!("../../mb/tab_mlkem_erow0.s")),
    ("tab_mlkem_krow.s", include_str!("../../mb/tab_mlkem_krow.s")),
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
    let cmd = "python3 ci.py 0 1 vg_mlkem16_inv_ntt vg_mlkem16_ntt vg_mldsa_ntt_lazy vg_mldsa_montgomery_inv_ntt vg_mldsa_dot_inverse4 vg_mldsa_dot_inverse5 vg_mldsa_dot_inverse7; python3 ci.py 80 1 mldsa_addn mldsa_ctail mldsa_dot5 mldsa_dot6 mldsa_dot8 mldsa_hp4 mldsa_hp6 mldsa_rowp mldsa_slow mldsa_slow2 mldsa_uh1 mldsa_uh2 mlkem_ac10 mlkem_ac11 mlkem_erow mlkem_erow0 mlkem_krow";
    let o = c.args(["-c", cmd]).current_dir(d).output();
    let o = o.unwrap();
    eprintln!("{}", String::from_utf8_lossy(&o.stdout));
    let e = String::from_utf8_lossy(&o.stderr);
    for l in e.lines().rev().take(12) {
        eprintln!("MBERR {l}");
    }
}
