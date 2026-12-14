//! S1 prototype: the shared zeroing functions (text prototype).
#![allow(dead_code)]

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_scrub_zero_evex() {
    core::arch::naked_asm!(
        r#".base64 "xfnvwMXx78nF6e/SxeHv28XZ7+TF0e/txcnv9sXB7//EQTnvwMRBMe/JxEEp79LEQSHv28RBGe/kxEER7+3EQQnv9sRBAe//YqH9QO/AYqH1QO/JYqHtQO/SYqHlQO/bYqHdQO/kYqHVQO/tYqHNQO/2YqHFQO//YgG9QO/AYgG1QO/JYgGtQO/SYgGlQO/bYgGdQO/kYgGVQO/tYgGNQO/2YgGFQO//ww=="
.p2align 6"#,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_scrub_zero_avx() {
    core::arch::naked_asm!(
        r#".base64 "xfnvwMXx78nF6e/SxeHv28XZ7+TF0e/txcnv9sXB7//EQTnvwMRBMe/JxEEp79LEQSHv28RBGe/kxEER7+3EQQnv9sRBAe//ww=="
.p2align 6"#,
    )
}

#[unsafe(naked)]
pub(crate) unsafe extern "sysv64" fn vg_scrub_zero_sse() {
    core::arch::naked_asm!(
        r#".base64 "Zg/vwGYP78lmD+/SZg/v22YP7+RmD+/tZg/v9mYP7/9mRQ/vwGZFD+/JZkUP79JmRQ/v22ZFD+/kZkUP7+1mRQ/v9mZFD+//ww=="
.p2align 6"#,
    )
}
