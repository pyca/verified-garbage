//! Prototype, not for merging: searches for the fastest order of the instructions
//! of the Keccak permutations on the CPU it runs on.
const FILES: &[(&str, &str)] = &[
    ("ci3.py", include_str!("../../mb/ci3.py")),
    ("s_692.json", include_str!("../../mb/s_692.json")),
    ("s_148.json", include_str!("../../mb/s_148.json")),
    ("ci2.py", include_str!("../../mb/ci2.py")),
    ("cands_x1.json", include_str!("../../mb/cands_x1.json")),
    ("cands_x2.json", include_str!("../../mb/cands_x2.json")),
    ("cands_x3.json", include_str!("../../mb/cands_x3.json")),
    ("ah.c", include_str!("../../mb/ah.c")),
    ("ar.py", include_str!("../../mb/ar.py")),
    ("ci.py", include_str!("../../mb/ci.py")),
    ("rc.py", include_str!("../../mb/rc.py")),
    ("vg_keccak_f1600.s", include_str!("../../mb/vg_keccak_f1600.s")),
    ("vg_keccak_f1600_lanes.s", include_str!("../../mb/vg_keccak_f1600_lanes.s")),
    ("vg_keccak_f1600_x2_sha3.s", include_str!("../../mb/vg_keccak_f1600_x2_sha3.s")),
    ("vg_keccak_f1600_x3_sha3.s", include_str!("../../mb/vg_keccak_f1600_x3_sha3.s")),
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
    let cmd = "python3 ci2.py x1 1; python3 ci2.py x2 1; python3 ci2.py x3 1";
    let o = c.args(["-c", cmd]).current_dir(d).output();
    let o = o.unwrap();
    eprintln!("{}", String::from_utf8_lossy(&o.stdout));
    let e = String::from_utf8_lossy(&o.stderr);
    for l in e.lines().rev().take(12) {
        eprintln!("MBERR {l}");
    }
}
