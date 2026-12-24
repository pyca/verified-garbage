//! Prototype, not for merging: searches for the fastest order of the instructions
//! of a one-state Keccak permutation with AVX-512 on the CPU it runs on.
const FILES: &[(&str, &str)] = &[
    ("gen.py", include_str!("../../mb/gen.py")),
    ("try_.py", include_str!("../../mb/try_.py")),
    ("build.py", include_str!("../../mb/build.py")),
    ("sched.py", include_str!("../../mb/sched.py")),
    ("hc.py", include_str!("../../mb/hc.py")),
    ("hc3.py", include_str!("../../mb/hc3.py")),
    ("ci.py", include_str!("../../mb/ci.py")),
    ("hc.c", include_str!("../../mb/hc.c")),
    ("ours.s", include_str!("../../mb/ours.s")),
    ("start.json", include_str!("../../mb/start.json")),
    ("old/gen.py", include_str!("../../mb/old/gen.py")),
    ("old/try_.py", include_str!("../../mb/old/try_.py")),
    ("old/so.py", include_str!("../../mb/old/so.py")),
    ("old/build0.py", include_str!("../../mb/old/build0.py")),
    ("old/so2.py", include_str!("../../mb/old/so2.py")),
    ("old/ci2.py", include_str!("../../mb/old/ci2.py")),
    ("old/cands.json", include_str!("../../mb/old/cands.json")),
    ("old/old.lean", include_str!("../../mb/old/old.lean")),
];
pub fn run() {
    let cpu = std::fs::read_to_string("/proc/cpuinfo").unwrap_or_default();
    eprintln!("MB {}", cpu.lines().find(|l| l.starts_with("model name")).unwrap_or(""));
    if !std::is_x86_feature_detected!("avx512f") {
        eprintln!("MB no AVX-512");
        return;
    }
    let d = "/tmp/mb";
    std::fs::create_dir_all(format!("{d}/old")).unwrap();
    for (n, t) in FILES {
        std::fs::write(format!("{d}/{n}"), t).unwrap();
    }
    let o = std::process::Command::new("sh").args(["-c", "gcc -O1 -c hc.c -o old/hc.o && cd old && python3 ci2.py"]).current_dir(d).output().unwrap();
    eprintln!("{}", String::from_utf8_lossy(&o.stdout));
    let e = String::from_utf8_lossy(&o.stderr);
    for l in e.lines().rev().take(12) {
        eprintln!("MBERR {l}");
    }
}
