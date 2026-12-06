//! Prototype only (bench branch): two-state Keccak-f[1600] with VSX.
#![allow(dead_code, missing_docs)]

#[repr(C, align(16))]
pub struct Consts(pub [u64; 98]);
pub static CONSTS: Consts = Consts([
    0x1,
    0x1,
    0x1,
    0x1,
    0x2c,
    0x2c,
    0x14,
    0x14,
    0x3d,
    0x3d,
    0x27,
    0x27,
    0x12,
    0x12,
    0x3e,
    0x3e,
    0x2b,
    0x2b,
    0x19,
    0x19,
    0x8,
    0x8,
    0x38,
    0x38,
    0x29,
    0x29,
    0x1b,
    0x1b,
    0xe,
    0xe,
    0x2,
    0x2,
    0x37,
    0x37,
    0x2d,
    0x2d,
    0x24,
    0x24,
    0x1c,
    0x1c,
    0x15,
    0x15,
    0xf,
    0xf,
    0xa,
    0xa,
    0x6,
    0x6,
    0x3,
    0x3,
    0x1,
    0x1,
    0x8082,
    0x8082,
    0x800000000000808a,
    0x800000000000808a,
    0x8000000080008000,
    0x8000000080008000,
    0x808b,
    0x808b,
    0x80000001,
    0x80000001,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008009,
    0x8000000000008009,
    0x8a,
    0x8a,
    0x88,
    0x88,
    0x80008009,
    0x80008009,
    0x8000000a,
    0x8000000a,
    0x8000808b,
    0x8000808b,
    0x800000000000008b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000008002,
    0x8000000000000080,
    0x8000000000000080,
    0x800a,
    0x800a,
    0x800000008000000a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008080,
    0x8000000000008080,
    0x80000001,
    0x80000001,
    0x8000000080008008,
    0x8000000080008008,
]);

#[unsafe(naked)]
pub unsafe extern "C" fn vg_proto_keccak_x2(state: *mut u64, consts: *const u64) {
    core::arch::naked_asm!(
        r#"stxv %vs52, -192(%r1)
stxv %vs53, -176(%r1)
stxv %vs54, -160(%r1)
stxv %vs55, -144(%r1)
stxv %vs56, -128(%r1)
stxv %vs57, -112(%r1)
stxv %vs58, -96(%r1)
stxv %vs59, -80(%r1)
stxv %vs60, -64(%r1)
stxv %vs61, -48(%r1)
stxv %vs62, -32(%r1)
stxv %vs63, -16(%r1)
lxv %vs32, 0(%r3)
lxv %vs33, 16(%r3)
lxv %vs34, 32(%r3)
lxv %vs35, 48(%r3)
lxv %vs36, 64(%r3)
lxv %vs37, 80(%r3)
lxv %vs38, 96(%r3)
lxv %vs39, 112(%r3)
lxv %vs40, 128(%r3)
lxv %vs41, 144(%r3)
lxv %vs42, 160(%r3)
lxv %vs43, 176(%r3)
lxv %vs44, 192(%r3)
lxv %vs45, 208(%r3)
lxv %vs46, 224(%r3)
lxv %vs47, 240(%r3)
lxv %vs48, 256(%r3)
lxv %vs49, 272(%r3)
lxv %vs50, 288(%r3)
lxv %vs51, 304(%r3)
lxv %vs52, 320(%r3)
lxv %vs53, 336(%r3)
lxv %vs54, 352(%r3)
lxv %vs55, 368(%r3)
lxv %vs56, 384(%r3)
lxv %vs63, 0(%r4)
addi %r5, %r4, 400
li %r6, 24
mtctr %r6
1:
vxor %v25, %v0, %v5
vxor %v25, %v25, %v10
vxor %v25, %v25, %v15
vxor %v25, %v25, %v20
vxor %v26, %v1, %v6
vxor %v26, %v26, %v11
vxor %v26, %v26, %v16
vxor %v26, %v26, %v21
vxor %v27, %v2, %v7
vxor %v27, %v27, %v12
vxor %v27, %v27, %v17
vxor %v27, %v27, %v22
vxor %v28, %v3, %v8
vxor %v28, %v28, %v13
vxor %v28, %v28, %v18
vxor %v28, %v28, %v23
vxor %v29, %v4, %v9
vxor %v29, %v29, %v14
vxor %v29, %v29, %v19
vxor %v29, %v29, %v24
vrld %v30, %v26, %v31
vxor %v30, %v30, %v29
vxor %v0, %v0, %v30
vxor %v5, %v5, %v30
vxor %v10, %v10, %v30
vxor %v15, %v15, %v30
vxor %v20, %v20, %v30
vrld %v30, %v27, %v31
vxor %v30, %v30, %v25
vxor %v1, %v1, %v30
vxor %v6, %v6, %v30
vxor %v11, %v11, %v30
vxor %v16, %v16, %v30
vxor %v21, %v21, %v30
vrld %v30, %v28, %v31
vxor %v30, %v30, %v26
vxor %v2, %v2, %v30
vxor %v7, %v7, %v30
vxor %v12, %v12, %v30
vxor %v17, %v17, %v30
vxor %v22, %v22, %v30
vrld %v30, %v29, %v31
vxor %v30, %v30, %v27
vxor %v3, %v3, %v30
vxor %v8, %v8, %v30
vxor %v13, %v13, %v30
vxor %v18, %v18, %v30
vxor %v23, %v23, %v30
vrld %v30, %v25, %v31
vxor %v30, %v30, %v28
vxor %v4, %v4, %v30
vxor %v9, %v9, %v30
vxor %v14, %v14, %v30
vxor %v19, %v19, %v30
vxor %v24, %v24, %v30
lxv %vs57, 16(%r4)
vrld %v30, %v1, %v25
lxv %vs58, 32(%r4)
vrld %v1, %v6, %v26
lxv %vs59, 48(%r4)
vrld %v6, %v9, %v27
lxv %vs60, 64(%r4)
vrld %v9, %v22, %v28
lxv %vs61, 80(%r4)
vrld %v22, %v14, %v29
lxv %vs57, 96(%r4)
vrld %v14, %v20, %v25
lxv %vs58, 112(%r4)
vrld %v20, %v2, %v26
lxv %vs59, 128(%r4)
vrld %v2, %v12, %v27
lxv %vs60, 144(%r4)
vrld %v12, %v13, %v28
lxv %vs61, 160(%r4)
vrld %v13, %v19, %v29
lxv %vs57, 176(%r4)
vrld %v19, %v23, %v25
lxv %vs58, 192(%r4)
vrld %v23, %v15, %v26
lxv %vs59, 208(%r4)
vrld %v15, %v4, %v27
lxv %vs60, 224(%r4)
vrld %v4, %v24, %v28
lxv %vs61, 240(%r4)
vrld %v24, %v21, %v29
lxv %vs57, 256(%r4)
vrld %v21, %v8, %v25
lxv %vs58, 272(%r4)
vrld %v8, %v16, %v26
lxv %vs59, 288(%r4)
vrld %v16, %v5, %v27
lxv %vs60, 304(%r4)
vrld %v5, %v3, %v28
lxv %vs61, 320(%r4)
vrld %v3, %v18, %v29
lxv %vs57, 336(%r4)
vrld %v18, %v17, %v25
lxv %vs58, 352(%r4)
vrld %v17, %v11, %v26
lxv %vs59, 368(%r4)
vrld %v11, %v7, %v27
lxv %vs60, 384(%r4)
vrld %v7, %v10, %v28
vor %v10, %v30, %v30
vandc %v25, %v2, %v1
vandc %v26, %v3, %v2
vandc %v27, %v4, %v3
vxor %v2, %v2, %v27
vandc %v27, %v0, %v4
vxor %v3, %v3, %v27
vandc %v27, %v1, %v0
vxor %v4, %v4, %v27
vxor %v0, %v0, %v25
vxor %v1, %v1, %v26
vandc %v25, %v7, %v6
vandc %v26, %v8, %v7
vandc %v27, %v9, %v8
vxor %v7, %v7, %v27
vandc %v27, %v5, %v9
vxor %v8, %v8, %v27
vandc %v27, %v6, %v5
vxor %v9, %v9, %v27
vxor %v5, %v5, %v25
vxor %v6, %v6, %v26
vandc %v25, %v12, %v11
vandc %v26, %v13, %v12
vandc %v27, %v14, %v13
vxor %v12, %v12, %v27
vandc %v27, %v10, %v14
vxor %v13, %v13, %v27
vandc %v27, %v11, %v10
vxor %v14, %v14, %v27
vxor %v10, %v10, %v25
vxor %v11, %v11, %v26
vandc %v25, %v17, %v16
vandc %v26, %v18, %v17
vandc %v27, %v19, %v18
vxor %v17, %v17, %v27
vandc %v27, %v15, %v19
vxor %v18, %v18, %v27
vandc %v27, %v16, %v15
vxor %v19, %v19, %v27
vxor %v15, %v15, %v25
vxor %v16, %v16, %v26
vandc %v25, %v22, %v21
vandc %v26, %v23, %v22
vandc %v27, %v24, %v23
vxor %v22, %v22, %v27
vandc %v27, %v20, %v24
vxor %v23, %v23, %v27
vandc %v27, %v21, %v20
vxor %v24, %v24, %v27
vxor %v20, %v20, %v25
vxor %v21, %v21, %v26
lxv %vs60, 0(%r5)
addi %r5, %r5, 16
vxor %v0, %v0, %v28
bdnz 1b
stxv %vs32, 0(%r3)
stxv %vs33, 16(%r3)
stxv %vs34, 32(%r3)
stxv %vs35, 48(%r3)
stxv %vs36, 64(%r3)
stxv %vs37, 80(%r3)
stxv %vs38, 96(%r3)
stxv %vs39, 112(%r3)
stxv %vs40, 128(%r3)
stxv %vs41, 144(%r3)
stxv %vs42, 160(%r3)
stxv %vs43, 176(%r3)
stxv %vs44, 192(%r3)
stxv %vs45, 208(%r3)
stxv %vs46, 224(%r3)
stxv %vs47, 240(%r3)
stxv %vs48, 256(%r3)
stxv %vs49, 272(%r3)
stxv %vs50, 288(%r3)
stxv %vs51, 304(%r3)
stxv %vs52, 320(%r3)
stxv %vs53, 336(%r3)
stxv %vs54, 352(%r3)
stxv %vs55, 368(%r3)
stxv %vs56, 384(%r3)
lxv %vs52, -192(%r1)
lxv %vs53, -176(%r1)
lxv %vs54, -160(%r1)
lxv %vs55, -144(%r1)
lxv %vs56, -128(%r1)
lxv %vs57, -112(%r1)
lxv %vs58, -96(%r1)
lxv %vs59, -80(%r1)
lxv %vs60, -64(%r1)
lxv %vs61, -48(%r1)
lxv %vs62, -32(%r1)
lxv %vs63, -16(%r1)
blr"#
    )
}

/// # Safety
/// `state` holds two interleaved states (50 u64s, 16-byte aligned).
pub unsafe fn x2(state: *mut u64) {
    unsafe { vg_proto_keccak_x2(state, CONSTS.0.as_ptr()) }
}

/// # Safety
/// `state` is 25 u64s; `scratch` 32 u64s.
pub unsafe fn scalar(state: *mut u64, scratch: *mut u64) {
    unsafe {
        core::arch::asm!(
            "bl {f}",
            f = sym super::ed448::vg_keccak_f1600::vg_keccak_f1600,
            inout("r3") state => _, inout("r4") scratch => _,
            clobber_abi("C"),
        );
    }
}

#[repr(C, align(16))]
pub struct Consts20(pub [u64; 98]);
pub static CONSTS20: Consts20 = Consts20([
    0x1,
    0x1,
    0x2c,
    0x2c,
    0x2b,
    0x2b,
    0x15,
    0x15,
    0xe,
    0xe,
    0x1c,
    0x1c,
    0x14,
    0x14,
    0x3,
    0x3,
    0x2d,
    0x2d,
    0x3d,
    0x3d,
    0x1,
    0x1,
    0x6,
    0x6,
    0x19,
    0x19,
    0x8,
    0x8,
    0x12,
    0x12,
    0x1b,
    0x1b,
    0x24,
    0x24,
    0xa,
    0xa,
    0xf,
    0xf,
    0x38,
    0x38,
    0x3e,
    0x3e,
    0x37,
    0x37,
    0x27,
    0x27,
    0x29,
    0x29,
    0x2,
    0x2,
    0x1,
    0x1,
    0x8082,
    0x8082,
    0x800000000000808a,
    0x800000000000808a,
    0x8000000080008000,
    0x8000000080008000,
    0x808b,
    0x808b,
    0x80000001,
    0x80000001,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008009,
    0x8000000000008009,
    0x8a,
    0x8a,
    0x88,
    0x88,
    0x80008009,
    0x80008009,
    0x8000000a,
    0x8000000a,
    0x8000808b,
    0x8000808b,
    0x800000000000008b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000008002,
    0x8000000000000080,
    0x8000000000000080,
    0x800a,
    0x800a,
    0x800000008000000a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008080,
    0x8000000000008080,
    0x80000001,
    0x80000001,
    0x8000000080008008,
    0x8000000080008008,
]);

#[unsafe(naked)]
pub unsafe extern "C" fn vg_proto_keccak_x2_20(
    state: *mut u64,
    consts: *const u64,
    _r5: u64,
    scratch: *mut u64,
) {
    core::arch::naked_asm!(
        r#"lxv %vs37, 0(%r3)
lxv %vs47, 80(%r3)
vxor %v5, %v5, %v15
lxv %vs47, 160(%r3)
vxor %v5, %v5, %v15
lxv %vs47, 240(%r3)
vxor %v5, %v5, %v15
lxv %vs47, 320(%r3)
vxor %v5, %v5, %v15
lxv %vs38, 16(%r3)
lxv %vs47, 96(%r3)
vxor %v6, %v6, %v15
lxv %vs47, 176(%r3)
vxor %v6, %v6, %v15
lxv %vs47, 256(%r3)
vxor %v6, %v6, %v15
lxv %vs47, 336(%r3)
vxor %v6, %v6, %v15
lxv %vs39, 32(%r3)
lxv %vs47, 112(%r3)
vxor %v7, %v7, %v15
lxv %vs47, 192(%r3)
vxor %v7, %v7, %v15
lxv %vs47, 272(%r3)
vxor %v7, %v7, %v15
lxv %vs47, 352(%r3)
vxor %v7, %v7, %v15
lxv %vs40, 48(%r3)
lxv %vs47, 128(%r3)
vxor %v8, %v8, %v15
lxv %vs47, 208(%r3)
vxor %v8, %v8, %v15
lxv %vs47, 288(%r3)
vxor %v8, %v8, %v15
lxv %vs47, 368(%r3)
vxor %v8, %v8, %v15
lxv %vs41, 64(%r3)
lxv %vs47, 144(%r3)
vxor %v9, %v9, %v15
lxv %vs47, 224(%r3)
vxor %v9, %v9, %v15
lxv %vs47, 304(%r3)
vxor %v9, %v9, %v15
lxv %vs47, 384(%r3)
vxor %v9, %v9, %v15
addi %r5, %r4, 400
li %r7, 12
mtctr %r7
1:
lxv %vs48, 0(%r4)
vrld %v15, %v6, %v16
vxor %v0, %v15, %v9
vrld %v15, %v7, %v16
vxor %v1, %v15, %v5
vrld %v15, %v8, %v16
vxor %v2, %v15, %v6
vrld %v15, %v9, %v16
vxor %v3, %v15, %v7
vrld %v15, %v5, %v16
vxor %v4, %v15, %v8
lxv %vs42, 0(%r3)
vxor %v10, %v10, %v0
lxv %vs43, 96(%r3)
vxor %v11, %v11, %v1
lxv %vs49, 16(%r4)
vrld %v11, %v11, %v17
lxv %vs44, 192(%r3)
vxor %v12, %v12, %v2
lxv %vs50, 32(%r4)
vrld %v12, %v12, %v18
lxv %vs45, 288(%r3)
vxor %v13, %v13, %v3
lxv %vs51, 48(%r4)
vrld %v13, %v13, %v19
lxv %vs46, 384(%r3)
vxor %v14, %v14, %v4
lxv %vs49, 64(%r4)
vrld %v14, %v14, %v17
vandc %v5, %v12, %v11
vxor %v5, %v5, %v10
lxv %vs48, 0(%r5)
addi %r5, %r5, 16
vxor %v5, %v5, %v16
stxv %vs37, 0(%r6)
vandc %v6, %v13, %v12
vxor %v6, %v6, %v11
stxv %vs38, 16(%r6)
vandc %v7, %v14, %v13
vxor %v7, %v7, %v12
stxv %vs39, 32(%r6)
vandc %v8, %v10, %v14
vxor %v8, %v8, %v13
stxv %vs40, 48(%r6)
vandc %v9, %v11, %v10
vxor %v9, %v9, %v14
stxv %vs41, 64(%r6)
lxv %vs42, 48(%r3)
vxor %v10, %v10, %v3
lxv %vs50, 80(%r4)
vrld %v10, %v10, %v18
lxv %vs43, 144(%r3)
vxor %v11, %v11, %v4
lxv %vs51, 96(%r4)
vrld %v11, %v11, %v19
lxv %vs44, 160(%r3)
vxor %v12, %v12, %v0
lxv %vs49, 112(%r4)
vrld %v12, %v12, %v17
lxv %vs45, 256(%r3)
vxor %v13, %v13, %v1
lxv %vs50, 128(%r4)
vrld %v13, %v13, %v18
lxv %vs46, 352(%r3)
vxor %v14, %v14, %v2
lxv %vs51, 144(%r4)
vrld %v14, %v14, %v19
vandc %v15, %v12, %v11
vxor %v15, %v15, %v10
stxv %vs47, 80(%r6)
vxor %v5, %v5, %v15
vandc %v15, %v13, %v12
vxor %v15, %v15, %v11
stxv %vs47, 96(%r6)
vxor %v6, %v6, %v15
vandc %v15, %v14, %v13
vxor %v15, %v15, %v12
stxv %vs47, 112(%r6)
vxor %v7, %v7, %v15
vandc %v15, %v10, %v14
vxor %v15, %v15, %v13
stxv %vs47, 128(%r6)
vxor %v8, %v8, %v15
vandc %v15, %v11, %v10
vxor %v15, %v15, %v14
stxv %vs47, 144(%r6)
vxor %v9, %v9, %v15
lxv %vs42, 16(%r3)
vxor %v10, %v10, %v1
lxv %vs49, 160(%r4)
vrld %v10, %v10, %v17
lxv %vs43, 112(%r3)
vxor %v11, %v11, %v2
lxv %vs50, 176(%r4)
vrld %v11, %v11, %v18
lxv %vs44, 208(%r3)
vxor %v12, %v12, %v3
lxv %vs51, 192(%r4)
vrld %v12, %v12, %v19
lxv %vs45, 304(%r3)
vxor %v13, %v13, %v4
lxv %vs49, 208(%r4)
vrld %v13, %v13, %v17
lxv %vs46, 320(%r3)
vxor %v14, %v14, %v0
lxv %vs50, 224(%r4)
vrld %v14, %v14, %v18
vandc %v15, %v12, %v11
vxor %v15, %v15, %v10
stxv %vs47, 160(%r6)
vxor %v5, %v5, %v15
vandc %v15, %v13, %v12
vxor %v15, %v15, %v11
stxv %vs47, 176(%r6)
vxor %v6, %v6, %v15
vandc %v15, %v14, %v13
vxor %v15, %v15, %v12
stxv %vs47, 192(%r6)
vxor %v7, %v7, %v15
vandc %v15, %v10, %v14
vxor %v15, %v15, %v13
stxv %vs47, 208(%r6)
vxor %v8, %v8, %v15
vandc %v15, %v11, %v10
vxor %v15, %v15, %v14
stxv %vs47, 224(%r6)
vxor %v9, %v9, %v15
lxv %vs42, 64(%r3)
vxor %v10, %v10, %v4
lxv %vs51, 240(%r4)
vrld %v10, %v10, %v19
lxv %vs43, 80(%r3)
vxor %v11, %v11, %v0
lxv %vs49, 256(%r4)
vrld %v11, %v11, %v17
lxv %vs44, 176(%r3)
vxor %v12, %v12, %v1
lxv %vs50, 272(%r4)
vrld %v12, %v12, %v18
lxv %vs45, 272(%r3)
vxor %v13, %v13, %v2
lxv %vs51, 288(%r4)
vrld %v13, %v13, %v19
lxv %vs46, 368(%r3)
vxor %v14, %v14, %v3
lxv %vs49, 304(%r4)
vrld %v14, %v14, %v17
vandc %v15, %v12, %v11
vxor %v15, %v15, %v10
stxv %vs47, 240(%r6)
vxor %v5, %v5, %v15
vandc %v15, %v13, %v12
vxor %v15, %v15, %v11
stxv %vs47, 256(%r6)
vxor %v6, %v6, %v15
vandc %v15, %v14, %v13
vxor %v15, %v15, %v12
stxv %vs47, 272(%r6)
vxor %v7, %v7, %v15
vandc %v15, %v10, %v14
vxor %v15, %v15, %v13
stxv %vs47, 288(%r6)
vxor %v8, %v8, %v15
vandc %v15, %v11, %v10
vxor %v15, %v15, %v14
stxv %vs47, 304(%r6)
vxor %v9, %v9, %v15
lxv %vs42, 32(%r3)
vxor %v10, %v10, %v2
lxv %vs50, 320(%r4)
vrld %v10, %v10, %v18
lxv %vs43, 128(%r3)
vxor %v11, %v11, %v3
lxv %vs51, 336(%r4)
vrld %v11, %v11, %v19
lxv %vs44, 224(%r3)
vxor %v12, %v12, %v4
lxv %vs49, 352(%r4)
vrld %v12, %v12, %v17
lxv %vs45, 240(%r3)
vxor %v13, %v13, %v0
lxv %vs50, 368(%r4)
vrld %v13, %v13, %v18
lxv %vs46, 336(%r3)
vxor %v14, %v14, %v1
lxv %vs51, 384(%r4)
vrld %v14, %v14, %v19
vandc %v15, %v12, %v11
vxor %v15, %v15, %v10
stxv %vs47, 320(%r6)
vxor %v5, %v5, %v15
vandc %v15, %v13, %v12
vxor %v15, %v15, %v11
stxv %vs47, 336(%r6)
vxor %v6, %v6, %v15
vandc %v15, %v14, %v13
vxor %v15, %v15, %v12
stxv %vs47, 352(%r6)
vxor %v7, %v7, %v15
vandc %v15, %v10, %v14
vxor %v15, %v15, %v13
stxv %vs47, 368(%r6)
vxor %v8, %v8, %v15
vandc %v15, %v11, %v10
vxor %v15, %v15, %v14
stxv %vs47, 384(%r6)
vxor %v9, %v9, %v15
lxv %vs48, 0(%r4)
vrld %v15, %v6, %v16
vxor %v0, %v15, %v9
vrld %v15, %v7, %v16
vxor %v1, %v15, %v5
vrld %v15, %v8, %v16
vxor %v2, %v15, %v6
vrld %v15, %v9, %v16
vxor %v3, %v15, %v7
vrld %v15, %v5, %v16
vxor %v4, %v15, %v8
lxv %vs42, 0(%r6)
vxor %v10, %v10, %v0
lxv %vs43, 96(%r6)
vxor %v11, %v11, %v1
lxv %vs49, 16(%r4)
vrld %v11, %v11, %v17
lxv %vs44, 192(%r6)
vxor %v12, %v12, %v2
lxv %vs50, 32(%r4)
vrld %v12, %v12, %v18
lxv %vs45, 288(%r6)
vxor %v13, %v13, %v3
lxv %vs51, 48(%r4)
vrld %v13, %v13, %v19
lxv %vs46, 384(%r6)
vxor %v14, %v14, %v4
lxv %vs49, 64(%r4)
vrld %v14, %v14, %v17
vandc %v5, %v12, %v11
vxor %v5, %v5, %v10
lxv %vs48, 0(%r5)
addi %r5, %r5, 16
vxor %v5, %v5, %v16
stxv %vs37, 0(%r3)
vandc %v6, %v13, %v12
vxor %v6, %v6, %v11
stxv %vs38, 16(%r3)
vandc %v7, %v14, %v13
vxor %v7, %v7, %v12
stxv %vs39, 32(%r3)
vandc %v8, %v10, %v14
vxor %v8, %v8, %v13
stxv %vs40, 48(%r3)
vandc %v9, %v11, %v10
vxor %v9, %v9, %v14
stxv %vs41, 64(%r3)
lxv %vs42, 48(%r6)
vxor %v10, %v10, %v3
lxv %vs50, 80(%r4)
vrld %v10, %v10, %v18
lxv %vs43, 144(%r6)
vxor %v11, %v11, %v4
lxv %vs51, 96(%r4)
vrld %v11, %v11, %v19
lxv %vs44, 160(%r6)
vxor %v12, %v12, %v0
lxv %vs49, 112(%r4)
vrld %v12, %v12, %v17
lxv %vs45, 256(%r6)
vxor %v13, %v13, %v1
lxv %vs50, 128(%r4)
vrld %v13, %v13, %v18
lxv %vs46, 352(%r6)
vxor %v14, %v14, %v2
lxv %vs51, 144(%r4)
vrld %v14, %v14, %v19
vandc %v15, %v12, %v11
vxor %v15, %v15, %v10
stxv %vs47, 80(%r3)
vxor %v5, %v5, %v15
vandc %v15, %v13, %v12
vxor %v15, %v15, %v11
stxv %vs47, 96(%r3)
vxor %v6, %v6, %v15
vandc %v15, %v14, %v13
vxor %v15, %v15, %v12
stxv %vs47, 112(%r3)
vxor %v7, %v7, %v15
vandc %v15, %v10, %v14
vxor %v15, %v15, %v13
stxv %vs47, 128(%r3)
vxor %v8, %v8, %v15
vandc %v15, %v11, %v10
vxor %v15, %v15, %v14
stxv %vs47, 144(%r3)
vxor %v9, %v9, %v15
lxv %vs42, 16(%r6)
vxor %v10, %v10, %v1
lxv %vs49, 160(%r4)
vrld %v10, %v10, %v17
lxv %vs43, 112(%r6)
vxor %v11, %v11, %v2
lxv %vs50, 176(%r4)
vrld %v11, %v11, %v18
lxv %vs44, 208(%r6)
vxor %v12, %v12, %v3
lxv %vs51, 192(%r4)
vrld %v12, %v12, %v19
lxv %vs45, 304(%r6)
vxor %v13, %v13, %v4
lxv %vs49, 208(%r4)
vrld %v13, %v13, %v17
lxv %vs46, 320(%r6)
vxor %v14, %v14, %v0
lxv %vs50, 224(%r4)
vrld %v14, %v14, %v18
vandc %v15, %v12, %v11
vxor %v15, %v15, %v10
stxv %vs47, 160(%r3)
vxor %v5, %v5, %v15
vandc %v15, %v13, %v12
vxor %v15, %v15, %v11
stxv %vs47, 176(%r3)
vxor %v6, %v6, %v15
vandc %v15, %v14, %v13
vxor %v15, %v15, %v12
stxv %vs47, 192(%r3)
vxor %v7, %v7, %v15
vandc %v15, %v10, %v14
vxor %v15, %v15, %v13
stxv %vs47, 208(%r3)
vxor %v8, %v8, %v15
vandc %v15, %v11, %v10
vxor %v15, %v15, %v14
stxv %vs47, 224(%r3)
vxor %v9, %v9, %v15
lxv %vs42, 64(%r6)
vxor %v10, %v10, %v4
lxv %vs51, 240(%r4)
vrld %v10, %v10, %v19
lxv %vs43, 80(%r6)
vxor %v11, %v11, %v0
lxv %vs49, 256(%r4)
vrld %v11, %v11, %v17
lxv %vs44, 176(%r6)
vxor %v12, %v12, %v1
lxv %vs50, 272(%r4)
vrld %v12, %v12, %v18
lxv %vs45, 272(%r6)
vxor %v13, %v13, %v2
lxv %vs51, 288(%r4)
vrld %v13, %v13, %v19
lxv %vs46, 368(%r6)
vxor %v14, %v14, %v3
lxv %vs49, 304(%r4)
vrld %v14, %v14, %v17
vandc %v15, %v12, %v11
vxor %v15, %v15, %v10
stxv %vs47, 240(%r3)
vxor %v5, %v5, %v15
vandc %v15, %v13, %v12
vxor %v15, %v15, %v11
stxv %vs47, 256(%r3)
vxor %v6, %v6, %v15
vandc %v15, %v14, %v13
vxor %v15, %v15, %v12
stxv %vs47, 272(%r3)
vxor %v7, %v7, %v15
vandc %v15, %v10, %v14
vxor %v15, %v15, %v13
stxv %vs47, 288(%r3)
vxor %v8, %v8, %v15
vandc %v15, %v11, %v10
vxor %v15, %v15, %v14
stxv %vs47, 304(%r3)
vxor %v9, %v9, %v15
lxv %vs42, 32(%r6)
vxor %v10, %v10, %v2
lxv %vs50, 320(%r4)
vrld %v10, %v10, %v18
lxv %vs43, 128(%r6)
vxor %v11, %v11, %v3
lxv %vs51, 336(%r4)
vrld %v11, %v11, %v19
lxv %vs44, 224(%r6)
vxor %v12, %v12, %v4
lxv %vs49, 352(%r4)
vrld %v12, %v12, %v17
lxv %vs45, 240(%r6)
vxor %v13, %v13, %v0
lxv %vs50, 368(%r4)
vrld %v13, %v13, %v18
lxv %vs46, 336(%r6)
vxor %v14, %v14, %v1
lxv %vs51, 384(%r4)
vrld %v14, %v14, %v19
vandc %v15, %v12, %v11
vxor %v15, %v15, %v10
stxv %vs47, 320(%r3)
vxor %v5, %v5, %v15
vandc %v15, %v13, %v12
vxor %v15, %v15, %v11
stxv %vs47, 336(%r3)
vxor %v6, %v6, %v15
vandc %v15, %v14, %v13
vxor %v15, %v15, %v12
stxv %vs47, 352(%r3)
vxor %v7, %v7, %v15
vandc %v15, %v10, %v14
vxor %v15, %v15, %v13
stxv %vs47, 368(%r3)
vxor %v8, %v8, %v15
vandc %v15, %v11, %v10
vxor %v15, %v15, %v14
stxv %vs47, 384(%r3)
vxor %v9, %v9, %v15
bdnz 1b
blr"#
    )
}

/// # Safety
/// `state` holds two interleaved states (50 u64s, 16-byte aligned).
pub unsafe fn x2_20(state: *mut u64) {
    #[repr(C, align(16))]
    struct S([u64; 50]);
    let mut scratch = S([0; 50]);
    unsafe { vg_proto_keccak_x2_20(state, CONSTS20.0.as_ptr(), 0, scratch.0.as_mut_ptr()) }
}

#[repr(C, align(16))]
pub struct Consts20x(pub [u64; 108]);
pub static CONSTS20X: Consts20x = Consts20x([
    0x1,
    0x1,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x2c,
    0x2c,
    0x2b,
    0x2b,
    0x15,
    0x15,
    0xe,
    0xe,
    0x1c,
    0x1c,
    0x14,
    0x14,
    0x3,
    0x3,
    0x2d,
    0x2d,
    0x3d,
    0x3d,
    0x1,
    0x1,
    0x6,
    0x6,
    0x19,
    0x19,
    0x8,
    0x8,
    0x12,
    0x12,
    0x1b,
    0x1b,
    0x24,
    0x24,
    0xa,
    0xa,
    0xf,
    0xf,
    0x38,
    0x38,
    0x3e,
    0x3e,
    0x37,
    0x37,
    0x27,
    0x27,
    0x29,
    0x29,
    0x2,
    0x2,
    0x1,
    0x1,
    0x8082,
    0x8082,
    0x800000000000808a,
    0x800000000000808a,
    0x8000000080008000,
    0x8000000080008000,
    0x808b,
    0x808b,
    0x80000001,
    0x80000001,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008009,
    0x8000000000008009,
    0x8a,
    0x8a,
    0x88,
    0x88,
    0x80008009,
    0x80008009,
    0x8000000a,
    0x8000000a,
    0x8000808b,
    0x8000808b,
    0x800000000000008b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000008002,
    0x8000000000000080,
    0x8000000000000080,
    0x800a,
    0x800a,
    0x800000008000000a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008080,
    0x8000000000008080,
    0x80000001,
    0x80000001,
    0x8000000080008008,
    0x8000000080008008,
]);

#[unsafe(naked)]
pub unsafe extern "C" fn vg_proto_keccak_x2_20x(
    state: *mut u64,
    consts: *const u64,
    _r5: u64,
    scratch: *mut u64,
) {
    core::arch::naked_asm!(
        r#"std %r14, -80(%r1)
std %r15, -72(%r1)
std %r16, -64(%r1)
std %r17, -56(%r1)
std %r18, -48(%r1)
std %r19, -40(%r1)
std %r20, -32(%r1)
std %r21, -24(%r1)
std %r22, -16(%r1)
li %r7, 0
li %r8, 16
li %r9, 32
li %r10, 48
li %r11, 64
addi %r12, %r3, 80
addi %r17, %r6, 80
addi %r14, %r3, 160
addi %r18, %r6, 160
addi %r15, %r3, 240
addi %r19, %r6, 240
addi %r16, %r3, 320
addi %r20, %r6, 320
lxvd2x %vs37, %r3, %r7
lxvd2x %vs47, %r12, %r7
vxor %v5, %v5, %v15
lxvd2x %vs47, %r14, %r7
vxor %v5, %v5, %v15
lxvd2x %vs47, %r15, %r7
vxor %v5, %v5, %v15
lxvd2x %vs47, %r16, %r7
vxor %v5, %v5, %v15
lxvd2x %vs38, %r3, %r8
lxvd2x %vs47, %r12, %r8
vxor %v6, %v6, %v15
lxvd2x %vs47, %r14, %r8
vxor %v6, %v6, %v15
lxvd2x %vs47, %r15, %r8
vxor %v6, %v6, %v15
lxvd2x %vs47, %r16, %r8
vxor %v6, %v6, %v15
lxvd2x %vs39, %r3, %r9
lxvd2x %vs47, %r12, %r9
vxor %v7, %v7, %v15
lxvd2x %vs47, %r14, %r9
vxor %v7, %v7, %v15
lxvd2x %vs47, %r15, %r9
vxor %v7, %v7, %v15
lxvd2x %vs47, %r16, %r9
vxor %v7, %v7, %v15
lxvd2x %vs40, %r3, %r10
lxvd2x %vs47, %r12, %r10
vxor %v8, %v8, %v15
lxvd2x %vs47, %r14, %r10
vxor %v8, %v8, %v15
lxvd2x %vs47, %r15, %r10
vxor %v8, %v8, %v15
lxvd2x %vs47, %r16, %r10
vxor %v8, %v8, %v15
lxvd2x %vs41, %r3, %r11
lxvd2x %vs47, %r12, %r11
vxor %v9, %v9, %v15
lxvd2x %vs47, %r14, %r11
vxor %v9, %v9, %v15
lxvd2x %vs47, %r15, %r11
vxor %v9, %v9, %v15
lxvd2x %vs47, %r16, %r11
vxor %v9, %v9, %v15
addi %r5, %r4, 480
li %r21, 12
1:
vspltisw %v16, 1
vrld %v15, %v6, %v16
vxor %v0, %v15, %v9
vrld %v15, %v7, %v16
vxor %v1, %v15, %v5
vrld %v15, %v8, %v16
vxor %v2, %v15, %v6
vrld %v15, %v9, %v16
vxor %v3, %v15, %v7
vrld %v15, %v5, %v16
vxor %v4, %v15, %v8
addi %r22, %r4, 80
lxvd2x %vs42, %r3, %r7
vxor %v10, %v10, %v0
lxvd2x %vs43, %r12, %r8
vxor %v11, %v11, %v1
lxvd2x %vs49, %r22, %r8
vrld %v11, %v11, %v17
lxvd2x %vs44, %r14, %r9
vxor %v12, %v12, %v2
lxvd2x %vs50, %r22, %r9
vrld %v12, %v12, %v18
lxvd2x %vs45, %r15, %r10
vxor %v13, %v13, %v3
lxvd2x %vs51, %r22, %r10
vrld %v13, %v13, %v19
lxvd2x %vs46, %r16, %r11
vxor %v14, %v14, %v4
lxvd2x %vs49, %r22, %r11
vrld %v14, %v14, %v17
vandc %v5, %v12, %v11
vxor %v5, %v5, %v10
lxvd2x %vs48, %r5, %r7
addi %r5, %r5, 16
vxor %v5, %v5, %v16
stxvd2x %vs37, %r6, %r7
vandc %v6, %v13, %v12
vxor %v6, %v6, %v11
stxvd2x %vs38, %r6, %r8
vandc %v7, %v14, %v13
vxor %v7, %v7, %v12
stxvd2x %vs39, %r6, %r9
vandc %v8, %v10, %v14
vxor %v8, %v8, %v13
stxvd2x %vs40, %r6, %r10
vandc %v9, %v11, %v10
vxor %v9, %v9, %v14
stxvd2x %vs41, %r6, %r11
addi %r22, %r4, 160
lxvd2x %vs42, %r3, %r10
vxor %v10, %v10, %v3
lxvd2x %vs50, %r22, %r7
vrld %v10, %v10, %v18
lxvd2x %vs43, %r12, %r11
vxor %v11, %v11, %v4
lxvd2x %vs51, %r22, %r8
vrld %v11, %v11, %v19
lxvd2x %vs44, %r14, %r7
vxor %v12, %v12, %v0
lxvd2x %vs49, %r22, %r9
vrld %v12, %v12, %v17
lxvd2x %vs45, %r15, %r8
vxor %v13, %v13, %v1
lxvd2x %vs50, %r22, %r10
vrld %v13, %v13, %v18
lxvd2x %vs46, %r16, %r9
vxor %v14, %v14, %v2
lxvd2x %vs51, %r22, %r11
vrld %v14, %v14, %v19
vandc %v15, %v12, %v11
vxor %v15, %v15, %v10
stxvd2x %vs47, %r17, %r7
vxor %v5, %v5, %v15
vandc %v15, %v13, %v12
vxor %v15, %v15, %v11
stxvd2x %vs47, %r17, %r8
vxor %v6, %v6, %v15
vandc %v15, %v14, %v13
vxor %v15, %v15, %v12
stxvd2x %vs47, %r17, %r9
vxor %v7, %v7, %v15
vandc %v15, %v10, %v14
vxor %v15, %v15, %v13
stxvd2x %vs47, %r17, %r10
vxor %v8, %v8, %v15
vandc %v15, %v11, %v10
vxor %v15, %v15, %v14
stxvd2x %vs47, %r17, %r11
vxor %v9, %v9, %v15
addi %r22, %r4, 240
lxvd2x %vs42, %r3, %r8
vxor %v10, %v10, %v1
lxvd2x %vs49, %r22, %r7
vrld %v10, %v10, %v17
lxvd2x %vs43, %r12, %r9
vxor %v11, %v11, %v2
lxvd2x %vs50, %r22, %r8
vrld %v11, %v11, %v18
lxvd2x %vs44, %r14, %r10
vxor %v12, %v12, %v3
lxvd2x %vs51, %r22, %r9
vrld %v12, %v12, %v19
lxvd2x %vs45, %r15, %r11
vxor %v13, %v13, %v4
lxvd2x %vs49, %r22, %r10
vrld %v13, %v13, %v17
lxvd2x %vs46, %r16, %r7
vxor %v14, %v14, %v0
lxvd2x %vs50, %r22, %r11
vrld %v14, %v14, %v18
vandc %v15, %v12, %v11
vxor %v15, %v15, %v10
stxvd2x %vs47, %r18, %r7
vxor %v5, %v5, %v15
vandc %v15, %v13, %v12
vxor %v15, %v15, %v11
stxvd2x %vs47, %r18, %r8
vxor %v6, %v6, %v15
vandc %v15, %v14, %v13
vxor %v15, %v15, %v12
stxvd2x %vs47, %r18, %r9
vxor %v7, %v7, %v15
vandc %v15, %v10, %v14
vxor %v15, %v15, %v13
stxvd2x %vs47, %r18, %r10
vxor %v8, %v8, %v15
vandc %v15, %v11, %v10
vxor %v15, %v15, %v14
stxvd2x %vs47, %r18, %r11
vxor %v9, %v9, %v15
addi %r22, %r4, 320
lxvd2x %vs42, %r3, %r11
vxor %v10, %v10, %v4
lxvd2x %vs51, %r22, %r7
vrld %v10, %v10, %v19
lxvd2x %vs43, %r12, %r7
vxor %v11, %v11, %v0
lxvd2x %vs49, %r22, %r8
vrld %v11, %v11, %v17
lxvd2x %vs44, %r14, %r8
vxor %v12, %v12, %v1
lxvd2x %vs50, %r22, %r9
vrld %v12, %v12, %v18
lxvd2x %vs45, %r15, %r9
vxor %v13, %v13, %v2
lxvd2x %vs51, %r22, %r10
vrld %v13, %v13, %v19
lxvd2x %vs46, %r16, %r10
vxor %v14, %v14, %v3
lxvd2x %vs49, %r22, %r11
vrld %v14, %v14, %v17
vandc %v15, %v12, %v11
vxor %v15, %v15, %v10
stxvd2x %vs47, %r19, %r7
vxor %v5, %v5, %v15
vandc %v15, %v13, %v12
vxor %v15, %v15, %v11
stxvd2x %vs47, %r19, %r8
vxor %v6, %v6, %v15
vandc %v15, %v14, %v13
vxor %v15, %v15, %v12
stxvd2x %vs47, %r19, %r9
vxor %v7, %v7, %v15
vandc %v15, %v10, %v14
vxor %v15, %v15, %v13
stxvd2x %vs47, %r19, %r10
vxor %v8, %v8, %v15
vandc %v15, %v11, %v10
vxor %v15, %v15, %v14
stxvd2x %vs47, %r19, %r11
vxor %v9, %v9, %v15
addi %r22, %r4, 400
lxvd2x %vs42, %r3, %r9
vxor %v10, %v10, %v2
lxvd2x %vs50, %r22, %r7
vrld %v10, %v10, %v18
lxvd2x %vs43, %r12, %r10
vxor %v11, %v11, %v3
lxvd2x %vs51, %r22, %r8
vrld %v11, %v11, %v19
lxvd2x %vs44, %r14, %r11
vxor %v12, %v12, %v4
lxvd2x %vs49, %r22, %r9
vrld %v12, %v12, %v17
lxvd2x %vs45, %r15, %r7
vxor %v13, %v13, %v0
lxvd2x %vs50, %r22, %r10
vrld %v13, %v13, %v18
lxvd2x %vs46, %r16, %r8
vxor %v14, %v14, %v1
lxvd2x %vs51, %r22, %r11
vrld %v14, %v14, %v19
vandc %v15, %v12, %v11
vxor %v15, %v15, %v10
stxvd2x %vs47, %r20, %r7
vxor %v5, %v5, %v15
vandc %v15, %v13, %v12
vxor %v15, %v15, %v11
stxvd2x %vs47, %r20, %r8
vxor %v6, %v6, %v15
vandc %v15, %v14, %v13
vxor %v15, %v15, %v12
stxvd2x %vs47, %r20, %r9
vxor %v7, %v7, %v15
vandc %v15, %v10, %v14
vxor %v15, %v15, %v13
stxvd2x %vs47, %r20, %r10
vxor %v8, %v8, %v15
vandc %v15, %v11, %v10
vxor %v15, %v15, %v14
stxvd2x %vs47, %r20, %r11
vxor %v9, %v9, %v15
vspltisw %v16, 1
vrld %v15, %v6, %v16
vxor %v0, %v15, %v9
vrld %v15, %v7, %v16
vxor %v1, %v15, %v5
vrld %v15, %v8, %v16
vxor %v2, %v15, %v6
vrld %v15, %v9, %v16
vxor %v3, %v15, %v7
vrld %v15, %v5, %v16
vxor %v4, %v15, %v8
addi %r22, %r4, 80
lxvd2x %vs42, %r6, %r7
vxor %v10, %v10, %v0
lxvd2x %vs43, %r17, %r8
vxor %v11, %v11, %v1
lxvd2x %vs49, %r22, %r8
vrld %v11, %v11, %v17
lxvd2x %vs44, %r18, %r9
vxor %v12, %v12, %v2
lxvd2x %vs50, %r22, %r9
vrld %v12, %v12, %v18
lxvd2x %vs45, %r19, %r10
vxor %v13, %v13, %v3
lxvd2x %vs51, %r22, %r10
vrld %v13, %v13, %v19
lxvd2x %vs46, %r20, %r11
vxor %v14, %v14, %v4
lxvd2x %vs49, %r22, %r11
vrld %v14, %v14, %v17
vandc %v5, %v12, %v11
vxor %v5, %v5, %v10
lxvd2x %vs48, %r5, %r7
addi %r5, %r5, 16
vxor %v5, %v5, %v16
stxvd2x %vs37, %r3, %r7
vandc %v6, %v13, %v12
vxor %v6, %v6, %v11
stxvd2x %vs38, %r3, %r8
vandc %v7, %v14, %v13
vxor %v7, %v7, %v12
stxvd2x %vs39, %r3, %r9
vandc %v8, %v10, %v14
vxor %v8, %v8, %v13
stxvd2x %vs40, %r3, %r10
vandc %v9, %v11, %v10
vxor %v9, %v9, %v14
stxvd2x %vs41, %r3, %r11
addi %r22, %r4, 160
lxvd2x %vs42, %r6, %r10
vxor %v10, %v10, %v3
lxvd2x %vs50, %r22, %r7
vrld %v10, %v10, %v18
lxvd2x %vs43, %r17, %r11
vxor %v11, %v11, %v4
lxvd2x %vs51, %r22, %r8
vrld %v11, %v11, %v19
lxvd2x %vs44, %r18, %r7
vxor %v12, %v12, %v0
lxvd2x %vs49, %r22, %r9
vrld %v12, %v12, %v17
lxvd2x %vs45, %r19, %r8
vxor %v13, %v13, %v1
lxvd2x %vs50, %r22, %r10
vrld %v13, %v13, %v18
lxvd2x %vs46, %r20, %r9
vxor %v14, %v14, %v2
lxvd2x %vs51, %r22, %r11
vrld %v14, %v14, %v19
vandc %v15, %v12, %v11
vxor %v15, %v15, %v10
stxvd2x %vs47, %r12, %r7
vxor %v5, %v5, %v15
vandc %v15, %v13, %v12
vxor %v15, %v15, %v11
stxvd2x %vs47, %r12, %r8
vxor %v6, %v6, %v15
vandc %v15, %v14, %v13
vxor %v15, %v15, %v12
stxvd2x %vs47, %r12, %r9
vxor %v7, %v7, %v15
vandc %v15, %v10, %v14
vxor %v15, %v15, %v13
stxvd2x %vs47, %r12, %r10
vxor %v8, %v8, %v15
vandc %v15, %v11, %v10
vxor %v15, %v15, %v14
stxvd2x %vs47, %r12, %r11
vxor %v9, %v9, %v15
addi %r22, %r4, 240
lxvd2x %vs42, %r6, %r8
vxor %v10, %v10, %v1
lxvd2x %vs49, %r22, %r7
vrld %v10, %v10, %v17
lxvd2x %vs43, %r17, %r9
vxor %v11, %v11, %v2
lxvd2x %vs50, %r22, %r8
vrld %v11, %v11, %v18
lxvd2x %vs44, %r18, %r10
vxor %v12, %v12, %v3
lxvd2x %vs51, %r22, %r9
vrld %v12, %v12, %v19
lxvd2x %vs45, %r19, %r11
vxor %v13, %v13, %v4
lxvd2x %vs49, %r22, %r10
vrld %v13, %v13, %v17
lxvd2x %vs46, %r20, %r7
vxor %v14, %v14, %v0
lxvd2x %vs50, %r22, %r11
vrld %v14, %v14, %v18
vandc %v15, %v12, %v11
vxor %v15, %v15, %v10
stxvd2x %vs47, %r14, %r7
vxor %v5, %v5, %v15
vandc %v15, %v13, %v12
vxor %v15, %v15, %v11
stxvd2x %vs47, %r14, %r8
vxor %v6, %v6, %v15
vandc %v15, %v14, %v13
vxor %v15, %v15, %v12
stxvd2x %vs47, %r14, %r9
vxor %v7, %v7, %v15
vandc %v15, %v10, %v14
vxor %v15, %v15, %v13
stxvd2x %vs47, %r14, %r10
vxor %v8, %v8, %v15
vandc %v15, %v11, %v10
vxor %v15, %v15, %v14
stxvd2x %vs47, %r14, %r11
vxor %v9, %v9, %v15
addi %r22, %r4, 320
lxvd2x %vs42, %r6, %r11
vxor %v10, %v10, %v4
lxvd2x %vs51, %r22, %r7
vrld %v10, %v10, %v19
lxvd2x %vs43, %r17, %r7
vxor %v11, %v11, %v0
lxvd2x %vs49, %r22, %r8
vrld %v11, %v11, %v17
lxvd2x %vs44, %r18, %r8
vxor %v12, %v12, %v1
lxvd2x %vs50, %r22, %r9
vrld %v12, %v12, %v18
lxvd2x %vs45, %r19, %r9
vxor %v13, %v13, %v2
lxvd2x %vs51, %r22, %r10
vrld %v13, %v13, %v19
lxvd2x %vs46, %r20, %r10
vxor %v14, %v14, %v3
lxvd2x %vs49, %r22, %r11
vrld %v14, %v14, %v17
vandc %v15, %v12, %v11
vxor %v15, %v15, %v10
stxvd2x %vs47, %r15, %r7
vxor %v5, %v5, %v15
vandc %v15, %v13, %v12
vxor %v15, %v15, %v11
stxvd2x %vs47, %r15, %r8
vxor %v6, %v6, %v15
vandc %v15, %v14, %v13
vxor %v15, %v15, %v12
stxvd2x %vs47, %r15, %r9
vxor %v7, %v7, %v15
vandc %v15, %v10, %v14
vxor %v15, %v15, %v13
stxvd2x %vs47, %r15, %r10
vxor %v8, %v8, %v15
vandc %v15, %v11, %v10
vxor %v15, %v15, %v14
stxvd2x %vs47, %r15, %r11
vxor %v9, %v9, %v15
addi %r22, %r4, 400
lxvd2x %vs42, %r6, %r9
vxor %v10, %v10, %v2
lxvd2x %vs50, %r22, %r7
vrld %v10, %v10, %v18
lxvd2x %vs43, %r17, %r10
vxor %v11, %v11, %v3
lxvd2x %vs51, %r22, %r8
vrld %v11, %v11, %v19
lxvd2x %vs44, %r18, %r11
vxor %v12, %v12, %v4
lxvd2x %vs49, %r22, %r9
vrld %v12, %v12, %v17
lxvd2x %vs45, %r19, %r7
vxor %v13, %v13, %v0
lxvd2x %vs50, %r22, %r10
vrld %v13, %v13, %v18
lxvd2x %vs46, %r20, %r8
vxor %v14, %v14, %v1
lxvd2x %vs51, %r22, %r11
vrld %v14, %v14, %v19
vandc %v15, %v12, %v11
vxor %v15, %v15, %v10
stxvd2x %vs47, %r16, %r7
vxor %v5, %v5, %v15
vandc %v15, %v13, %v12
vxor %v15, %v15, %v11
stxvd2x %vs47, %r16, %r8
vxor %v6, %v6, %v15
vandc %v15, %v14, %v13
vxor %v15, %v15, %v12
stxvd2x %vs47, %r16, %r9
vxor %v7, %v7, %v15
vandc %v15, %v10, %v14
vxor %v15, %v15, %v13
stxvd2x %vs47, %r16, %r10
vxor %v8, %v8, %v15
vandc %v15, %v11, %v10
vxor %v15, %v15, %v14
stxvd2x %vs47, %r16, %r11
vxor %v9, %v9, %v15
addi %r21, %r21, -1
cmpldi %r21, 0
bne 1b
ld %r14, -80(%r1)
ld %r15, -72(%r1)
ld %r16, -64(%r1)
ld %r17, -56(%r1)
ld %r18, -48(%r1)
ld %r19, -40(%r1)
ld %r20, -32(%r1)
ld %r21, -24(%r1)
ld %r22, -16(%r1)
blr"#
    )
}

/// # Safety
/// `state` holds two interleaved states (50 u64s).
pub unsafe fn x2_20x(state: *mut u64) {
    #[repr(C, align(16))]
    struct S([u64; 50]);
    let mut scratch = S([0; 50]);
    unsafe { vg_proto_keccak_x2_20x(state, CONSTS20X.0.as_ptr(), 0, scratch.0.as_mut_ptr()) }
}

#[repr(C, align(16))]
pub struct Consts20s(pub [u64; 108]);
pub static CONSTS20S: Consts20s = Consts20s([
    0x1,
    0x1,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x0,
    0x2c,
    0x2c,
    0x2b,
    0x2b,
    0x15,
    0x15,
    0xe,
    0xe,
    0x1c,
    0x1c,
    0x14,
    0x14,
    0x3,
    0x3,
    0x2d,
    0x2d,
    0x3d,
    0x3d,
    0x1,
    0x1,
    0x6,
    0x6,
    0x19,
    0x19,
    0x8,
    0x8,
    0x12,
    0x12,
    0x1b,
    0x1b,
    0x24,
    0x24,
    0xa,
    0xa,
    0xf,
    0xf,
    0x38,
    0x38,
    0x3e,
    0x3e,
    0x37,
    0x37,
    0x27,
    0x27,
    0x29,
    0x29,
    0x2,
    0x2,
    0x1,
    0x1,
    0x8082,
    0x8082,
    0x800000000000808a,
    0x800000000000808a,
    0x8000000080008000,
    0x8000000080008000,
    0x808b,
    0x808b,
    0x80000001,
    0x80000001,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008009,
    0x8000000000008009,
    0x8a,
    0x8a,
    0x88,
    0x88,
    0x80008009,
    0x80008009,
    0x8000000a,
    0x8000000a,
    0x8000808b,
    0x8000808b,
    0x800000000000008b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000008002,
    0x8000000000000080,
    0x8000000000000080,
    0x800a,
    0x800a,
    0x800000008000000a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008080,
    0x8000000000008080,
    0x80000001,
    0x80000001,
    0x8000000080008008,
    0x8000000080008008,
]);

#[unsafe(naked)]
pub unsafe extern "C" fn vg_proto_keccak_x2_20s(
    state: *mut u64,
    consts: *const u64,
    _r5: u64,
    scratch: *mut u64,
) {
    core::arch::naked_asm!(
        r#"std %r14, -80(%r1)
std %r15, -72(%r1)
std %r16, -64(%r1)
std %r17, -56(%r1)
std %r18, -48(%r1)
std %r19, -40(%r1)
std %r20, -32(%r1)
std %r21, -24(%r1)
std %r22, -16(%r1)
li %r7, 0
li %r8, 16
li %r9, 32
li %r10, 48
li %r11, 64
addi %r12, %r3, 80
addi %r17, %r6, 80
addi %r14, %r3, 160
addi %r18, %r6, 160
addi %r15, %r3, 240
addi %r19, %r6, 240
addi %r16, %r3, 320
addi %r20, %r6, 320
lxvd2x %vs37, %r3, %r7
lxvd2x %vs47, %r12, %r7
vxor %v5, %v5, %v15
lxvd2x %vs47, %r14, %r7
vxor %v5, %v5, %v15
lxvd2x %vs47, %r15, %r7
vxor %v5, %v5, %v15
lxvd2x %vs47, %r16, %r7
vxor %v5, %v5, %v15
lxvd2x %vs38, %r3, %r8
lxvd2x %vs47, %r12, %r8
vxor %v6, %v6, %v15
lxvd2x %vs47, %r14, %r8
vxor %v6, %v6, %v15
lxvd2x %vs47, %r15, %r8
vxor %v6, %v6, %v15
lxvd2x %vs47, %r16, %r8
vxor %v6, %v6, %v15
lxvd2x %vs39, %r3, %r9
lxvd2x %vs47, %r12, %r9
vxor %v7, %v7, %v15
lxvd2x %vs47, %r14, %r9
vxor %v7, %v7, %v15
lxvd2x %vs47, %r15, %r9
vxor %v7, %v7, %v15
lxvd2x %vs47, %r16, %r9
vxor %v7, %v7, %v15
lxvd2x %vs40, %r3, %r10
lxvd2x %vs47, %r12, %r10
vxor %v8, %v8, %v15
lxvd2x %vs47, %r14, %r10
vxor %v8, %v8, %v15
lxvd2x %vs47, %r15, %r10
vxor %v8, %v8, %v15
lxvd2x %vs47, %r16, %r10
vxor %v8, %v8, %v15
lxvd2x %vs41, %r3, %r11
lxvd2x %vs47, %r12, %r11
vxor %v9, %v9, %v15
lxvd2x %vs47, %r14, %r11
vxor %v9, %v9, %v15
lxvd2x %vs47, %r15, %r11
vxor %v9, %v9, %v15
lxvd2x %vs47, %r16, %r11
vxor %v9, %v9, %v15
addi %r5, %r4, 480
li %r21, 12
vspltisw %v19, -16
1:
vspltisw %v16, 1
vrld %v15, %v6, %v16
vxor %v0, %v15, %v9
vrld %v15, %v7, %v16
vxor %v1, %v15, %v5
vrld %v15, %v8, %v16
vxor %v2, %v15, %v6
vrld %v15, %v9, %v16
vxor %v3, %v15, %v7
vrld %v15, %v5, %v16
vxor %v4, %v15, %v8
lxvd2x %vs42, %r3, %r7
vxor %v10, %v10, %v0
lxvd2x %vs43, %r12, %r8
vxor %v11, %v11, %v1
vspltisw %v17, -4
vadduwm %v17, %v17, %v19
vrld %v11, %v11, %v17
lxvd2x %vs44, %r14, %r9
vxor %v12, %v12, %v2
vspltisw %v18, -5
vadduwm %v18, %v18, %v19
vrld %v12, %v12, %v18
lxvd2x %vs45, %r15, %r10
vxor %v13, %v13, %v3
vspltisw %v17, 5
vsubuwm %v17, %v17, %v19
vrld %v13, %v13, %v17
lxvd2x %vs46, %r16, %r11
vxor %v14, %v14, %v4
vspltisw %v18, 14
vrld %v14, %v14, %v18
vandc %v5, %v12, %v11
vxor %v5, %v5, %v10
lxvd2x %vs48, %r5, %r7
addi %r5, %r5, 16
vxor %v5, %v5, %v16
stxvd2x %vs37, %r6, %r7
vandc %v6, %v13, %v12
vxor %v6, %v6, %v11
stxvd2x %vs38, %r6, %r8
vandc %v7, %v14, %v13
vxor %v7, %v7, %v12
stxvd2x %vs39, %r6, %r9
vandc %v8, %v10, %v14
vxor %v8, %v8, %v13
stxvd2x %vs40, %r6, %r10
vandc %v9, %v11, %v10
vxor %v9, %v9, %v14
stxvd2x %vs41, %r6, %r11
lxvd2x %vs42, %r3, %r10
vxor %v10, %v10, %v3
vspltisw %v17, 12
vsubuwm %v17, %v17, %v19
vrld %v10, %v10, %v17
lxvd2x %vs43, %r12, %r11
vxor %v11, %v11, %v4
vspltisw %v18, 4
vsubuwm %v18, %v18, %v19
vrld %v11, %v11, %v18
lxvd2x %vs44, %r14, %r7
vxor %v12, %v12, %v0
vspltisw %v17, 3
vrld %v12, %v12, %v17
lxvd2x %vs45, %r15, %r8
vxor %v13, %v13, %v1
vspltisw %v18, -3
vadduwm %v18, %v18, %v19
vrld %v13, %v13, %v18
lxvd2x %vs46, %r16, %r9
vxor %v14, %v14, %v2
vspltisw %v17, -3
vrld %v14, %v14, %v17
vandc %v15, %v12, %v11
vxor %v15, %v15, %v10
stxvd2x %vs47, %r17, %r7
vxor %v5, %v5, %v15
vandc %v15, %v13, %v12
vxor %v15, %v15, %v11
stxvd2x %vs47, %r17, %r8
vxor %v6, %v6, %v15
vandc %v15, %v14, %v13
vxor %v15, %v15, %v12
stxvd2x %vs47, %r17, %r9
vxor %v7, %v7, %v15
vandc %v15, %v10, %v14
vxor %v15, %v15, %v13
stxvd2x %vs47, %r17, %r10
vxor %v8, %v8, %v15
vandc %v15, %v11, %v10
vxor %v15, %v15, %v14
stxvd2x %vs47, %r17, %r11
vxor %v9, %v9, %v15
lxvd2x %vs42, %r3, %r8
vxor %v10, %v10, %v1
vspltisw %v18, 1
vrld %v10, %v10, %v18
lxvd2x %vs43, %r12, %r9
vxor %v11, %v11, %v2
vspltisw %v17, 6
vrld %v11, %v11, %v17
lxvd2x %vs44, %r14, %r10
vxor %v12, %v12, %v3
vspltisw %v18, 9
vsubuwm %v18, %v18, %v19
vrld %v12, %v12, %v18
lxvd2x %vs45, %r15, %r11
vxor %v13, %v13, %v4
vspltisw %v17, 8
vrld %v13, %v13, %v17
lxvd2x %vs46, %r16, %r7
vxor %v14, %v14, %v0
vspltisw %v18, 2
vsubuwm %v18, %v18, %v19
vrld %v14, %v14, %v18
vandc %v15, %v12, %v11
vxor %v15, %v15, %v10
stxvd2x %vs47, %r18, %r7
vxor %v5, %v5, %v15
vandc %v15, %v13, %v12
vxor %v15, %v15, %v11
stxvd2x %vs47, %r18, %r8
vxor %v6, %v6, %v15
vandc %v15, %v14, %v13
vxor %v15, %v15, %v12
stxvd2x %vs47, %r18, %r9
vxor %v7, %v7, %v15
vandc %v15, %v10, %v14
vxor %v15, %v15, %v13
stxvd2x %vs47, %r18, %r10
vxor %v8, %v8, %v15
vandc %v15, %v11, %v10
vxor %v15, %v15, %v14
stxvd2x %vs47, %r18, %r11
vxor %v9, %v9, %v15
lxvd2x %vs42, %r3, %r11
vxor %v10, %v10, %v4
vspltisw %v17, 11
vsubuwm %v17, %v17, %v19
vrld %v10, %v10, %v17
lxvd2x %vs43, %r12, %r7
vxor %v11, %v11, %v0
vspltisw %v18, -12
vadduwm %v18, %v18, %v19
vrld %v11, %v11, %v18
lxvd2x %vs44, %r14, %r8
vxor %v12, %v12, %v1
vspltisw %v17, 10
vrld %v12, %v12, %v17
lxvd2x %vs45, %r15, %r9
vxor %v13, %v13, %v2
vspltisw %v18, 15
vrld %v13, %v13, %v18
lxvd2x %vs46, %r16, %r10
vxor %v14, %v14, %v3
vspltisw %v17, -8
vrld %v14, %v14, %v17
vandc %v15, %v12, %v11
vxor %v15, %v15, %v10
stxvd2x %vs47, %r19, %r7
vxor %v5, %v5, %v15
vandc %v15, %v13, %v12
vxor %v15, %v15, %v11
stxvd2x %vs47, %r19, %r8
vxor %v6, %v6, %v15
vandc %v15, %v14, %v13
vxor %v15, %v15, %v12
stxvd2x %vs47, %r19, %r9
vxor %v7, %v7, %v15
vandc %v15, %v10, %v14
vxor %v15, %v15, %v13
stxvd2x %vs47, %r19, %r10
vxor %v8, %v8, %v15
vandc %v15, %v11, %v10
vxor %v15, %v15, %v14
stxvd2x %vs47, %r19, %r11
vxor %v9, %v9, %v15
lxvd2x %vs42, %r3, %r9
vxor %v10, %v10, %v2
vspltisw %v18, -2
vrld %v10, %v10, %v18
lxvd2x %vs43, %r12, %r10
vxor %v11, %v11, %v3
vspltisw %v17, -9
vrld %v11, %v11, %v17
lxvd2x %vs44, %r14, %r11
vxor %v12, %v12, %v4
vspltisw %v18, -9
vadduwm %v18, %v18, %v19
vrld %v12, %v12, %v18
lxvd2x %vs45, %r15, %r7
vxor %v13, %v13, %v0
vspltisw %v17, -7
vadduwm %v17, %v17, %v19
vrld %v13, %v13, %v17
lxvd2x %vs46, %r16, %r8
vxor %v14, %v14, %v1
vspltisw %v18, 2
vrld %v14, %v14, %v18
vandc %v15, %v12, %v11
vxor %v15, %v15, %v10
stxvd2x %vs47, %r20, %r7
vxor %v5, %v5, %v15
vandc %v15, %v13, %v12
vxor %v15, %v15, %v11
stxvd2x %vs47, %r20, %r8
vxor %v6, %v6, %v15
vandc %v15, %v14, %v13
vxor %v15, %v15, %v12
stxvd2x %vs47, %r20, %r9
vxor %v7, %v7, %v15
vandc %v15, %v10, %v14
vxor %v15, %v15, %v13
stxvd2x %vs47, %r20, %r10
vxor %v8, %v8, %v15
vandc %v15, %v11, %v10
vxor %v15, %v15, %v14
stxvd2x %vs47, %r20, %r11
vxor %v9, %v9, %v15
vspltisw %v16, 1
vrld %v15, %v6, %v16
vxor %v0, %v15, %v9
vrld %v15, %v7, %v16
vxor %v1, %v15, %v5
vrld %v15, %v8, %v16
vxor %v2, %v15, %v6
vrld %v15, %v9, %v16
vxor %v3, %v15, %v7
vrld %v15, %v5, %v16
vxor %v4, %v15, %v8
lxvd2x %vs42, %r6, %r7
vxor %v10, %v10, %v0
lxvd2x %vs43, %r17, %r8
vxor %v11, %v11, %v1
vspltisw %v17, -4
vadduwm %v17, %v17, %v19
vrld %v11, %v11, %v17
lxvd2x %vs44, %r18, %r9
vxor %v12, %v12, %v2
vspltisw %v18, -5
vadduwm %v18, %v18, %v19
vrld %v12, %v12, %v18
lxvd2x %vs45, %r19, %r10
vxor %v13, %v13, %v3
vspltisw %v17, 5
vsubuwm %v17, %v17, %v19
vrld %v13, %v13, %v17
lxvd2x %vs46, %r20, %r11
vxor %v14, %v14, %v4
vspltisw %v18, 14
vrld %v14, %v14, %v18
vandc %v5, %v12, %v11
vxor %v5, %v5, %v10
lxvd2x %vs48, %r5, %r7
addi %r5, %r5, 16
vxor %v5, %v5, %v16
stxvd2x %vs37, %r3, %r7
vandc %v6, %v13, %v12
vxor %v6, %v6, %v11
stxvd2x %vs38, %r3, %r8
vandc %v7, %v14, %v13
vxor %v7, %v7, %v12
stxvd2x %vs39, %r3, %r9
vandc %v8, %v10, %v14
vxor %v8, %v8, %v13
stxvd2x %vs40, %r3, %r10
vandc %v9, %v11, %v10
vxor %v9, %v9, %v14
stxvd2x %vs41, %r3, %r11
lxvd2x %vs42, %r6, %r10
vxor %v10, %v10, %v3
vspltisw %v17, 12
vsubuwm %v17, %v17, %v19
vrld %v10, %v10, %v17
lxvd2x %vs43, %r17, %r11
vxor %v11, %v11, %v4
vspltisw %v18, 4
vsubuwm %v18, %v18, %v19
vrld %v11, %v11, %v18
lxvd2x %vs44, %r18, %r7
vxor %v12, %v12, %v0
vspltisw %v17, 3
vrld %v12, %v12, %v17
lxvd2x %vs45, %r19, %r8
vxor %v13, %v13, %v1
vspltisw %v18, -3
vadduwm %v18, %v18, %v19
vrld %v13, %v13, %v18
lxvd2x %vs46, %r20, %r9
vxor %v14, %v14, %v2
vspltisw %v17, -3
vrld %v14, %v14, %v17
vandc %v15, %v12, %v11
vxor %v15, %v15, %v10
stxvd2x %vs47, %r12, %r7
vxor %v5, %v5, %v15
vandc %v15, %v13, %v12
vxor %v15, %v15, %v11
stxvd2x %vs47, %r12, %r8
vxor %v6, %v6, %v15
vandc %v15, %v14, %v13
vxor %v15, %v15, %v12
stxvd2x %vs47, %r12, %r9
vxor %v7, %v7, %v15
vandc %v15, %v10, %v14
vxor %v15, %v15, %v13
stxvd2x %vs47, %r12, %r10
vxor %v8, %v8, %v15
vandc %v15, %v11, %v10
vxor %v15, %v15, %v14
stxvd2x %vs47, %r12, %r11
vxor %v9, %v9, %v15
lxvd2x %vs42, %r6, %r8
vxor %v10, %v10, %v1
vspltisw %v18, 1
vrld %v10, %v10, %v18
lxvd2x %vs43, %r17, %r9
vxor %v11, %v11, %v2
vspltisw %v17, 6
vrld %v11, %v11, %v17
lxvd2x %vs44, %r18, %r10
vxor %v12, %v12, %v3
vspltisw %v18, 9
vsubuwm %v18, %v18, %v19
vrld %v12, %v12, %v18
lxvd2x %vs45, %r19, %r11
vxor %v13, %v13, %v4
vspltisw %v17, 8
vrld %v13, %v13, %v17
lxvd2x %vs46, %r20, %r7
vxor %v14, %v14, %v0
vspltisw %v18, 2
vsubuwm %v18, %v18, %v19
vrld %v14, %v14, %v18
vandc %v15, %v12, %v11
vxor %v15, %v15, %v10
stxvd2x %vs47, %r14, %r7
vxor %v5, %v5, %v15
vandc %v15, %v13, %v12
vxor %v15, %v15, %v11
stxvd2x %vs47, %r14, %r8
vxor %v6, %v6, %v15
vandc %v15, %v14, %v13
vxor %v15, %v15, %v12
stxvd2x %vs47, %r14, %r9
vxor %v7, %v7, %v15
vandc %v15, %v10, %v14
vxor %v15, %v15, %v13
stxvd2x %vs47, %r14, %r10
vxor %v8, %v8, %v15
vandc %v15, %v11, %v10
vxor %v15, %v15, %v14
stxvd2x %vs47, %r14, %r11
vxor %v9, %v9, %v15
lxvd2x %vs42, %r6, %r11
vxor %v10, %v10, %v4
vspltisw %v17, 11
vsubuwm %v17, %v17, %v19
vrld %v10, %v10, %v17
lxvd2x %vs43, %r17, %r7
vxor %v11, %v11, %v0
vspltisw %v18, -12
vadduwm %v18, %v18, %v19
vrld %v11, %v11, %v18
lxvd2x %vs44, %r18, %r8
vxor %v12, %v12, %v1
vspltisw %v17, 10
vrld %v12, %v12, %v17
lxvd2x %vs45, %r19, %r9
vxor %v13, %v13, %v2
vspltisw %v18, 15
vrld %v13, %v13, %v18
lxvd2x %vs46, %r20, %r10
vxor %v14, %v14, %v3
vspltisw %v17, -8
vrld %v14, %v14, %v17
vandc %v15, %v12, %v11
vxor %v15, %v15, %v10
stxvd2x %vs47, %r15, %r7
vxor %v5, %v5, %v15
vandc %v15, %v13, %v12
vxor %v15, %v15, %v11
stxvd2x %vs47, %r15, %r8
vxor %v6, %v6, %v15
vandc %v15, %v14, %v13
vxor %v15, %v15, %v12
stxvd2x %vs47, %r15, %r9
vxor %v7, %v7, %v15
vandc %v15, %v10, %v14
vxor %v15, %v15, %v13
stxvd2x %vs47, %r15, %r10
vxor %v8, %v8, %v15
vandc %v15, %v11, %v10
vxor %v15, %v15, %v14
stxvd2x %vs47, %r15, %r11
vxor %v9, %v9, %v15
lxvd2x %vs42, %r6, %r9
vxor %v10, %v10, %v2
vspltisw %v18, -2
vrld %v10, %v10, %v18
lxvd2x %vs43, %r17, %r10
vxor %v11, %v11, %v3
vspltisw %v17, -9
vrld %v11, %v11, %v17
lxvd2x %vs44, %r18, %r11
vxor %v12, %v12, %v4
vspltisw %v18, -9
vadduwm %v18, %v18, %v19
vrld %v12, %v12, %v18
lxvd2x %vs45, %r19, %r7
vxor %v13, %v13, %v0
vspltisw %v17, -7
vadduwm %v17, %v17, %v19
vrld %v13, %v13, %v17
lxvd2x %vs46, %r20, %r8
vxor %v14, %v14, %v1
vspltisw %v18, 2
vrld %v14, %v14, %v18
vandc %v15, %v12, %v11
vxor %v15, %v15, %v10
stxvd2x %vs47, %r16, %r7
vxor %v5, %v5, %v15
vandc %v15, %v13, %v12
vxor %v15, %v15, %v11
stxvd2x %vs47, %r16, %r8
vxor %v6, %v6, %v15
vandc %v15, %v14, %v13
vxor %v15, %v15, %v12
stxvd2x %vs47, %r16, %r9
vxor %v7, %v7, %v15
vandc %v15, %v10, %v14
vxor %v15, %v15, %v13
stxvd2x %vs47, %r16, %r10
vxor %v8, %v8, %v15
vandc %v15, %v11, %v10
vxor %v15, %v15, %v14
stxvd2x %vs47, %r16, %r11
vxor %v9, %v9, %v15
addi %r21, %r21, -1
cmpldi %r21, 0
bne 1b
ld %r14, -80(%r1)
ld %r15, -72(%r1)
ld %r16, -64(%r1)
ld %r17, -56(%r1)
ld %r18, -48(%r1)
ld %r19, -40(%r1)
ld %r20, -32(%r1)
ld %r21, -24(%r1)
ld %r22, -16(%r1)
blr"#
    )
}

/// # Safety
/// `state` holds two interleaved states (50 u64s).
pub unsafe fn x2_20s(state: *mut u64) {
    #[repr(C, align(16))]
    struct S([u64; 50]);
    let mut scratch = S([0; 50]);
    unsafe { vg_proto_keccak_x2_20s(state, CONSTS20S.0.as_ptr(), 0, scratch.0.as_mut_ptr()) }
}

#[repr(C, align(16))]
pub struct Consts34(pub [u64; 96]);
pub static CONSTS34: Consts34 = Consts34([
    0x1,
    0x1,
    0x2c,
    0x2c,
    0x14,
    0x14,
    0x3d,
    0x3d,
    0x27,
    0x27,
    0x12,
    0x12,
    0x3e,
    0x3e,
    0x2b,
    0x2b,
    0x19,
    0x19,
    0x8,
    0x8,
    0x38,
    0x38,
    0x29,
    0x29,
    0x1b,
    0x1b,
    0xe,
    0xe,
    0x2,
    0x2,
    0x37,
    0x37,
    0x2d,
    0x2d,
    0x24,
    0x24,
    0x1c,
    0x1c,
    0x15,
    0x15,
    0xf,
    0xf,
    0xa,
    0xa,
    0x6,
    0x6,
    0x3,
    0x3,
    0x1,
    0x1,
    0x8082,
    0x8082,
    0x800000000000808a,
    0x800000000000808a,
    0x8000000080008000,
    0x8000000080008000,
    0x808b,
    0x808b,
    0x80000001,
    0x80000001,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008009,
    0x8000000000008009,
    0x8a,
    0x8a,
    0x88,
    0x88,
    0x80008009,
    0x80008009,
    0x8000000a,
    0x8000000a,
    0x8000808b,
    0x8000808b,
    0x800000000000008b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000008002,
    0x8000000000000080,
    0x8000000000000080,
    0x800a,
    0x800a,
    0x800000008000000a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008080,
    0x8000000000008080,
    0x80000001,
    0x80000001,
    0x8000000080008008,
    0x8000000080008008,
]);

#[unsafe(naked)]
pub unsafe extern "C" fn vg_proto_keccak_x2_34(
    state: *mut u64,
    consts: *const u64,
    rc: *const u64,
) {
    core::arch::naked_asm!(
        r#"lxv %vs0, 0(%r3)
lxv %vs32, 16(%r3)
lxv %vs33, 32(%r3)
lxv %vs34, 48(%r3)
lxv %vs35, 64(%r3)
lxv %vs36, 80(%r3)
lxv %vs37, 96(%r3)
lxv %vs38, 112(%r3)
lxv %vs39, 128(%r3)
lxv %vs40, 144(%r3)
lxv %vs41, 160(%r3)
lxv %vs42, 176(%r3)
lxv %vs43, 192(%r3)
lxv %vs1, 208(%r3)
lxv %vs2, 224(%r3)
lxv %vs3, 240(%r3)
lxv %vs4, 256(%r3)
lxv %vs5, 272(%r3)
lxv %vs6, 288(%r3)
lxv %vs7, 304(%r3)
lxv %vs8, 320(%r3)
lxv %vs9, 336(%r3)
lxv %vs10, 352(%r3)
lxv %vs11, 368(%r3)
lxv %vs12, 384(%r3)
li %r7, 0
li %r8, 0
li %r6, 12
1:
xxlxor %vs44, %vs0, %vs36
xxlxor %vs44, %vs44, %vs41
xxlxor %vs44, %vs44, %vs3
xxlxor %vs44, %vs44, %vs8
xxlxor %vs45, %vs32, %vs37
xxlxor %vs45, %vs45, %vs42
xxlxor %vs45, %vs45, %vs4
xxlxor %vs45, %vs45, %vs9
xxlxor %vs46, %vs33, %vs38
xxlxor %vs46, %vs46, %vs43
xxlxor %vs46, %vs46, %vs5
xxlxor %vs46, %vs46, %vs10
xxlxor %vs47, %vs34, %vs39
xxlxor %vs47, %vs47, %vs1
xxlxor %vs47, %vs47, %vs6
xxlxor %vs47, %vs47, %vs11
xxlxor %vs48, %vs35, %vs40
xxlxor %vs48, %vs48, %vs2
xxlxor %vs48, %vs48, %vs7
xxlxor %vs48, %vs48, %vs12
vspltisw %v19, 1
vrld %v17, %v16, %v19
xxlxor %vs49, %vs49, %vs46
vrld %v14, %v14, %v19
xxlxor %vs46, %vs46, %vs44
vrld %v12, %v12, %v19
xxlxor %vs44, %vs44, %vs47
vrld %v15, %v15, %v19
xxlxor %vs47, %vs47, %vs45
vrld %v13, %v13, %v19
xxlxor %vs45, %vs45, %vs48
xxlxor %vs0, %vs0, %vs45
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs48, %vs32, %vs46
vrld %v16, %v16, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs37, %vs46
vrld %v0, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs40, %vs44
vrld %v5, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs10, %vs47
vrld %v8, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs2, %vs44
vrld %v18, %v18, %v19
xxlor %vs10, %vs50, %vs50
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs8, %vs45
vrld %v18, %v18, %v19
xxlor %vs2, %vs50, %vs50
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs33, %vs47
vrld %v18, %v18, %v19
xxlor %vs8, %vs50, %vs50
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs43, %vs47
vrld %v1, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs1, %vs49
vrld %v11, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs7, %vs44
vrld %v18, %v18, %v19
xxlor %vs1, %vs50, %vs50
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs11, %vs49
vrld %v18, %v18, %v19
xxlor %vs7, %vs50, %vs50
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs3, %vs45
vrld %v18, %v18, %v19
xxlor %vs11, %vs50, %vs50
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs35, %vs44
vrld %v18, %v18, %v19
xxlor %vs3, %vs50, %vs50
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs12, %vs44
vrld %v3, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs9, %vs46
vrld %v18, %v18, %v19
xxlor %vs12, %vs50, %vs50
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs39, %vs49
vrld %v18, %v18, %v19
xxlor %vs9, %vs50, %vs50
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs4, %vs46
vrld %v7, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs36, %vs45
vrld %v18, %v18, %v19
xxlor %vs4, %vs50, %vs50
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs34, %vs49
vrld %v4, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs6, %vs49
vrld %v2, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs5, %vs47
vrld %v18, %v18, %v19
xxlor %vs6, %vs50, %vs50
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs42, %vs46
vrld %v18, %v18, %v19
xxlor %vs5, %vs50, %vs50
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs38, %vs47
vrld %v10, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs41, %vs45
vrld %v6, %v18, %v19
xxlor %vs41, %vs48, %vs48
xxlandc %vs45, %vs33, %vs32
xxlandc %vs46, %vs34, %vs33
xxlandc %vs47, %vs35, %vs34
xxlxor %vs33, %vs33, %vs47
xxlandc %vs47, %vs0, %vs35
xxlxor %vs34, %vs34, %vs47
xxlandc %vs47, %vs32, %vs0
xxlxor %vs35, %vs35, %vs47
xxlxor %vs0, %vs0, %vs45
xxlxor %vs32, %vs32, %vs46
xxlandc %vs45, %vs38, %vs37
xxlandc %vs46, %vs39, %vs38
xxlandc %vs47, %vs40, %vs39
xxlxor %vs38, %vs38, %vs47
xxlandc %vs47, %vs36, %vs40
xxlxor %vs39, %vs39, %vs47
xxlandc %vs47, %vs37, %vs36
xxlxor %vs40, %vs40, %vs47
xxlxor %vs36, %vs36, %vs45
xxlxor %vs37, %vs37, %vs46
xxlandc %vs45, %vs43, %vs42
xxlandc %vs46, %vs1, %vs43
xxlandc %vs47, %vs2, %vs1
xxlxor %vs43, %vs43, %vs47
xxlandc %vs47, %vs41, %vs2
xxlxor %vs1, %vs1, %vs47
xxlandc %vs47, %vs42, %vs41
xxlxor %vs2, %vs2, %vs47
xxlxor %vs41, %vs41, %vs45
xxlxor %vs42, %vs42, %vs46
xxlandc %vs45, %vs5, %vs4
xxlandc %vs46, %vs6, %vs5
xxlandc %vs47, %vs7, %vs6
xxlxor %vs5, %vs5, %vs47
xxlandc %vs47, %vs3, %vs7
xxlxor %vs6, %vs6, %vs47
xxlandc %vs47, %vs4, %vs3
xxlxor %vs7, %vs7, %vs47
xxlxor %vs3, %vs3, %vs45
xxlxor %vs4, %vs4, %vs46
xxlandc %vs45, %vs10, %vs9
xxlandc %vs46, %vs11, %vs10
xxlandc %vs47, %vs12, %vs11
xxlxor %vs10, %vs10, %vs47
xxlandc %vs47, %vs8, %vs12
xxlxor %vs11, %vs11, %vs47
xxlandc %vs47, %vs9, %vs8
xxlxor %vs12, %vs12, %vs47
xxlxor %vs8, %vs8, %vs45
xxlxor %vs9, %vs9, %vs46
lxvd2x %vs48, %r5, %r8
addi %r5, %r5, 16
xxlxor %vs0, %vs0, %vs48
li %r7, 0
xxlxor %vs44, %vs0, %vs36
xxlxor %vs44, %vs44, %vs41
xxlxor %vs44, %vs44, %vs3
xxlxor %vs44, %vs44, %vs8
xxlxor %vs45, %vs32, %vs37
xxlxor %vs45, %vs45, %vs42
xxlxor %vs45, %vs45, %vs4
xxlxor %vs45, %vs45, %vs9
xxlxor %vs46, %vs33, %vs38
xxlxor %vs46, %vs46, %vs43
xxlxor %vs46, %vs46, %vs5
xxlxor %vs46, %vs46, %vs10
xxlxor %vs47, %vs34, %vs39
xxlxor %vs47, %vs47, %vs1
xxlxor %vs47, %vs47, %vs6
xxlxor %vs47, %vs47, %vs11
xxlxor %vs48, %vs35, %vs40
xxlxor %vs48, %vs48, %vs2
xxlxor %vs48, %vs48, %vs7
xxlxor %vs48, %vs48, %vs12
vspltisw %v19, 1
vrld %v17, %v16, %v19
xxlxor %vs49, %vs49, %vs46
vrld %v14, %v14, %v19
xxlxor %vs46, %vs46, %vs44
vrld %v12, %v12, %v19
xxlxor %vs44, %vs44, %vs47
vrld %v15, %v15, %v19
xxlxor %vs47, %vs47, %vs45
vrld %v13, %v13, %v19
xxlxor %vs45, %vs45, %vs48
xxlxor %vs0, %vs0, %vs45
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs48, %vs32, %vs46
vrld %v16, %v16, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs37, %vs46
vrld %v0, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs40, %vs44
vrld %v5, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs10, %vs47
vrld %v8, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs2, %vs44
vrld %v18, %v18, %v19
xxlor %vs10, %vs50, %vs50
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs8, %vs45
vrld %v18, %v18, %v19
xxlor %vs2, %vs50, %vs50
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs33, %vs47
vrld %v18, %v18, %v19
xxlor %vs8, %vs50, %vs50
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs43, %vs47
vrld %v1, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs1, %vs49
vrld %v11, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs7, %vs44
vrld %v18, %v18, %v19
xxlor %vs1, %vs50, %vs50
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs11, %vs49
vrld %v18, %v18, %v19
xxlor %vs7, %vs50, %vs50
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs3, %vs45
vrld %v18, %v18, %v19
xxlor %vs11, %vs50, %vs50
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs35, %vs44
vrld %v18, %v18, %v19
xxlor %vs3, %vs50, %vs50
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs12, %vs44
vrld %v3, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs9, %vs46
vrld %v18, %v18, %v19
xxlor %vs12, %vs50, %vs50
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs39, %vs49
vrld %v18, %v18, %v19
xxlor %vs9, %vs50, %vs50
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs4, %vs46
vrld %v7, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs36, %vs45
vrld %v18, %v18, %v19
xxlor %vs4, %vs50, %vs50
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs34, %vs49
vrld %v4, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs6, %vs49
vrld %v2, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs5, %vs47
vrld %v18, %v18, %v19
xxlor %vs6, %vs50, %vs50
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs42, %vs46
vrld %v18, %v18, %v19
xxlor %vs5, %vs50, %vs50
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs38, %vs47
vrld %v10, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs41, %vs45
vrld %v6, %v18, %v19
xxlor %vs41, %vs48, %vs48
xxlandc %vs45, %vs33, %vs32
xxlandc %vs46, %vs34, %vs33
xxlandc %vs47, %vs35, %vs34
xxlxor %vs33, %vs33, %vs47
xxlandc %vs47, %vs0, %vs35
xxlxor %vs34, %vs34, %vs47
xxlandc %vs47, %vs32, %vs0
xxlxor %vs35, %vs35, %vs47
xxlxor %vs0, %vs0, %vs45
xxlxor %vs32, %vs32, %vs46
xxlandc %vs45, %vs38, %vs37
xxlandc %vs46, %vs39, %vs38
xxlandc %vs47, %vs40, %vs39
xxlxor %vs38, %vs38, %vs47
xxlandc %vs47, %vs36, %vs40
xxlxor %vs39, %vs39, %vs47
xxlandc %vs47, %vs37, %vs36
xxlxor %vs40, %vs40, %vs47
xxlxor %vs36, %vs36, %vs45
xxlxor %vs37, %vs37, %vs46
xxlandc %vs45, %vs43, %vs42
xxlandc %vs46, %vs1, %vs43
xxlandc %vs47, %vs2, %vs1
xxlxor %vs43, %vs43, %vs47
xxlandc %vs47, %vs41, %vs2
xxlxor %vs1, %vs1, %vs47
xxlandc %vs47, %vs42, %vs41
xxlxor %vs2, %vs2, %vs47
xxlxor %vs41, %vs41, %vs45
xxlxor %vs42, %vs42, %vs46
xxlandc %vs45, %vs5, %vs4
xxlandc %vs46, %vs6, %vs5
xxlandc %vs47, %vs7, %vs6
xxlxor %vs5, %vs5, %vs47
xxlandc %vs47, %vs3, %vs7
xxlxor %vs6, %vs6, %vs47
xxlandc %vs47, %vs4, %vs3
xxlxor %vs7, %vs7, %vs47
xxlxor %vs3, %vs3, %vs45
xxlxor %vs4, %vs4, %vs46
xxlandc %vs45, %vs10, %vs9
xxlandc %vs46, %vs11, %vs10
xxlandc %vs47, %vs12, %vs11
xxlxor %vs10, %vs10, %vs47
xxlandc %vs47, %vs8, %vs12
xxlxor %vs11, %vs11, %vs47
xxlandc %vs47, %vs9, %vs8
xxlxor %vs12, %vs12, %vs47
xxlxor %vs8, %vs8, %vs45
xxlxor %vs9, %vs9, %vs46
lxvd2x %vs48, %r5, %r8
addi %r5, %r5, 16
xxlxor %vs0, %vs0, %vs48
li %r7, 0
addi %r6, %r6, -1
cmpldi %r6, 0
bne 1b
stxv %vs0, 0(%r3)
stxv %vs32, 16(%r3)
stxv %vs33, 32(%r3)
stxv %vs34, 48(%r3)
stxv %vs35, 64(%r3)
stxv %vs36, 80(%r3)
stxv %vs37, 96(%r3)
stxv %vs38, 112(%r3)
stxv %vs39, 128(%r3)
stxv %vs40, 144(%r3)
stxv %vs41, 160(%r3)
stxv %vs42, 176(%r3)
stxv %vs43, 192(%r3)
stxv %vs1, 208(%r3)
stxv %vs2, 224(%r3)
stxv %vs3, 240(%r3)
stxv %vs4, 256(%r3)
stxv %vs5, 272(%r3)
stxv %vs6, 288(%r3)
stxv %vs7, 304(%r3)
stxv %vs8, 320(%r3)
stxv %vs9, 336(%r3)
stxv %vs10, 352(%r3)
stxv %vs11, 368(%r3)
stxv %vs12, 384(%r3)
blr"#
    )
}

/// # Safety
/// `state` holds two interleaved states (50 u64s, 16-byte aligned).
pub unsafe fn x2_34(state: *mut u64) {
    unsafe { vg_proto_keccak_x2_34(state, CONSTS34.0.as_ptr(), CONSTS34.0.as_ptr().add(48)) }
}

#[repr(C, align(16))]
pub struct ConstsXx(pub [u64; 98]);
pub static CONSTSXX: ConstsXx = ConstsXx([
    0x1,
    0x1,
    0x1,
    0x1,
    0x2c,
    0x2c,
    0x14,
    0x14,
    0x3d,
    0x3d,
    0x27,
    0x27,
    0x12,
    0x12,
    0x3e,
    0x3e,
    0x2b,
    0x2b,
    0x19,
    0x19,
    0x8,
    0x8,
    0x38,
    0x38,
    0x29,
    0x29,
    0x1b,
    0x1b,
    0xe,
    0xe,
    0x2,
    0x2,
    0x37,
    0x37,
    0x2d,
    0x2d,
    0x24,
    0x24,
    0x1c,
    0x1c,
    0x15,
    0x15,
    0xf,
    0xf,
    0xa,
    0xa,
    0x6,
    0x6,
    0x3,
    0x3,
    0x1,
    0x1,
    0x8082,
    0x8082,
    0x800000000000808a,
    0x800000000000808a,
    0x8000000080008000,
    0x8000000080008000,
    0x808b,
    0x808b,
    0x80000001,
    0x80000001,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008009,
    0x8000000000008009,
    0x8a,
    0x8a,
    0x88,
    0x88,
    0x80008009,
    0x80008009,
    0x8000000a,
    0x8000000a,
    0x8000808b,
    0x8000808b,
    0x800000000000008b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000008002,
    0x8000000000000080,
    0x8000000000000080,
    0x800a,
    0x800a,
    0x800000008000000a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008080,
    0x8000000000008080,
    0x80000001,
    0x80000001,
    0x8000000080008008,
    0x8000000080008008,
]);

#[unsafe(naked)]
pub unsafe extern "C" fn vg_proto_keccak_x2xx(state: *mut u64, consts: *const u64) {
    core::arch::naked_asm!(
        r#"stxv %vs52, -192(%r1)
stxv %vs53, -176(%r1)
stxv %vs54, -160(%r1)
stxv %vs55, -144(%r1)
stxv %vs56, -128(%r1)
stxv %vs57, -112(%r1)
stxv %vs58, -96(%r1)
stxv %vs59, -80(%r1)
stxv %vs60, -64(%r1)
stxv %vs61, -48(%r1)
stxv %vs62, -32(%r1)
stxv %vs63, -16(%r1)
lxv %vs32, 0(%r3)
lxv %vs33, 16(%r3)
lxv %vs34, 32(%r3)
lxv %vs35, 48(%r3)
lxv %vs36, 64(%r3)
lxv %vs37, 80(%r3)
lxv %vs38, 96(%r3)
lxv %vs39, 112(%r3)
lxv %vs40, 128(%r3)
lxv %vs41, 144(%r3)
lxv %vs42, 160(%r3)
lxv %vs43, 176(%r3)
lxv %vs44, 192(%r3)
lxv %vs45, 208(%r3)
lxv %vs46, 224(%r3)
lxv %vs47, 240(%r3)
lxv %vs48, 256(%r3)
lxv %vs49, 272(%r3)
lxv %vs50, 288(%r3)
lxv %vs51, 304(%r3)
lxv %vs52, 320(%r3)
lxv %vs53, 336(%r3)
lxv %vs54, 352(%r3)
lxv %vs55, 368(%r3)
lxv %vs56, 384(%r3)
lxv %vs63, 0(%r4)
addi %r5, %r4, 400
li %r6, 24
mtctr %r6
1:
xxlxor %vs57, %vs32, %vs37
xxlxor %vs57, %vs57, %vs42
xxlxor %vs57, %vs57, %vs47
xxlxor %vs57, %vs57, %vs52
xxlxor %vs58, %vs33, %vs38
xxlxor %vs58, %vs58, %vs43
xxlxor %vs58, %vs58, %vs48
xxlxor %vs58, %vs58, %vs53
xxlxor %vs59, %vs34, %vs39
xxlxor %vs59, %vs59, %vs44
xxlxor %vs59, %vs59, %vs49
xxlxor %vs59, %vs59, %vs54
xxlxor %vs60, %vs35, %vs40
xxlxor %vs60, %vs60, %vs45
xxlxor %vs60, %vs60, %vs50
xxlxor %vs60, %vs60, %vs55
xxlxor %vs61, %vs36, %vs41
xxlxor %vs61, %vs61, %vs46
xxlxor %vs61, %vs61, %vs51
xxlxor %vs61, %vs61, %vs56
vrld %v30, %v26, %v31
xxlxor %vs62, %vs62, %vs61
xxlxor %vs32, %vs32, %vs62
xxlxor %vs37, %vs37, %vs62
xxlxor %vs42, %vs42, %vs62
xxlxor %vs47, %vs47, %vs62
xxlxor %vs52, %vs52, %vs62
vrld %v30, %v27, %v31
xxlxor %vs62, %vs62, %vs57
xxlxor %vs33, %vs33, %vs62
xxlxor %vs38, %vs38, %vs62
xxlxor %vs43, %vs43, %vs62
xxlxor %vs48, %vs48, %vs62
xxlxor %vs53, %vs53, %vs62
vrld %v30, %v28, %v31
xxlxor %vs62, %vs62, %vs58
xxlxor %vs34, %vs34, %vs62
xxlxor %vs39, %vs39, %vs62
xxlxor %vs44, %vs44, %vs62
xxlxor %vs49, %vs49, %vs62
xxlxor %vs54, %vs54, %vs62
vrld %v30, %v29, %v31
xxlxor %vs62, %vs62, %vs59
xxlxor %vs35, %vs35, %vs62
xxlxor %vs40, %vs40, %vs62
xxlxor %vs45, %vs45, %vs62
xxlxor %vs50, %vs50, %vs62
xxlxor %vs55, %vs55, %vs62
vrld %v30, %v25, %v31
xxlxor %vs62, %vs62, %vs60
xxlxor %vs36, %vs36, %vs62
xxlxor %vs41, %vs41, %vs62
xxlxor %vs46, %vs46, %vs62
xxlxor %vs51, %vs51, %vs62
xxlxor %vs56, %vs56, %vs62
lxv %vs57, 16(%r4)
vrld %v30, %v1, %v25
lxv %vs58, 32(%r4)
vrld %v1, %v6, %v26
lxv %vs59, 48(%r4)
vrld %v6, %v9, %v27
lxv %vs60, 64(%r4)
vrld %v9, %v22, %v28
lxv %vs61, 80(%r4)
vrld %v22, %v14, %v29
lxv %vs57, 96(%r4)
vrld %v14, %v20, %v25
lxv %vs58, 112(%r4)
vrld %v20, %v2, %v26
lxv %vs59, 128(%r4)
vrld %v2, %v12, %v27
lxv %vs60, 144(%r4)
vrld %v12, %v13, %v28
lxv %vs61, 160(%r4)
vrld %v13, %v19, %v29
lxv %vs57, 176(%r4)
vrld %v19, %v23, %v25
lxv %vs58, 192(%r4)
vrld %v23, %v15, %v26
lxv %vs59, 208(%r4)
vrld %v15, %v4, %v27
lxv %vs60, 224(%r4)
vrld %v4, %v24, %v28
lxv %vs61, 240(%r4)
vrld %v24, %v21, %v29
lxv %vs57, 256(%r4)
vrld %v21, %v8, %v25
lxv %vs58, 272(%r4)
vrld %v8, %v16, %v26
lxv %vs59, 288(%r4)
vrld %v16, %v5, %v27
lxv %vs60, 304(%r4)
vrld %v5, %v3, %v28
lxv %vs61, 320(%r4)
vrld %v3, %v18, %v29
lxv %vs57, 336(%r4)
vrld %v18, %v17, %v25
lxv %vs58, 352(%r4)
vrld %v17, %v11, %v26
lxv %vs59, 368(%r4)
vrld %v11, %v7, %v27
lxv %vs60, 384(%r4)
vrld %v7, %v10, %v28
xxlor %vs42, %vs62, %vs62
xxlandc %vs57, %vs34, %vs33
xxlandc %vs58, %vs35, %vs34
xxlandc %vs59, %vs36, %vs35
xxlxor %vs34, %vs34, %vs59
xxlandc %vs59, %vs32, %vs36
xxlxor %vs35, %vs35, %vs59
xxlandc %vs59, %vs33, %vs32
xxlxor %vs36, %vs36, %vs59
xxlxor %vs32, %vs32, %vs57
xxlxor %vs33, %vs33, %vs58
xxlandc %vs57, %vs39, %vs38
xxlandc %vs58, %vs40, %vs39
xxlandc %vs59, %vs41, %vs40
xxlxor %vs39, %vs39, %vs59
xxlandc %vs59, %vs37, %vs41
xxlxor %vs40, %vs40, %vs59
xxlandc %vs59, %vs38, %vs37
xxlxor %vs41, %vs41, %vs59
xxlxor %vs37, %vs37, %vs57
xxlxor %vs38, %vs38, %vs58
xxlandc %vs57, %vs44, %vs43
xxlandc %vs58, %vs45, %vs44
xxlandc %vs59, %vs46, %vs45
xxlxor %vs44, %vs44, %vs59
xxlandc %vs59, %vs42, %vs46
xxlxor %vs45, %vs45, %vs59
xxlandc %vs59, %vs43, %vs42
xxlxor %vs46, %vs46, %vs59
xxlxor %vs42, %vs42, %vs57
xxlxor %vs43, %vs43, %vs58
xxlandc %vs57, %vs49, %vs48
xxlandc %vs58, %vs50, %vs49
xxlandc %vs59, %vs51, %vs50
xxlxor %vs49, %vs49, %vs59
xxlandc %vs59, %vs47, %vs51
xxlxor %vs50, %vs50, %vs59
xxlandc %vs59, %vs48, %vs47
xxlxor %vs51, %vs51, %vs59
xxlxor %vs47, %vs47, %vs57
xxlxor %vs48, %vs48, %vs58
xxlandc %vs57, %vs54, %vs53
xxlandc %vs58, %vs55, %vs54
xxlandc %vs59, %vs56, %vs55
xxlxor %vs54, %vs54, %vs59
xxlandc %vs59, %vs52, %vs56
xxlxor %vs55, %vs55, %vs59
xxlandc %vs59, %vs53, %vs52
xxlxor %vs56, %vs56, %vs59
xxlxor %vs52, %vs52, %vs57
xxlxor %vs53, %vs53, %vs58
lxv %vs60, 0(%r5)
addi %r5, %r5, 16
xxlxor %vs32, %vs32, %vs60
bdnz 1b
stxv %vs32, 0(%r3)
stxv %vs33, 16(%r3)
stxv %vs34, 32(%r3)
stxv %vs35, 48(%r3)
stxv %vs36, 64(%r3)
stxv %vs37, 80(%r3)
stxv %vs38, 96(%r3)
stxv %vs39, 112(%r3)
stxv %vs40, 128(%r3)
stxv %vs41, 144(%r3)
stxv %vs42, 160(%r3)
stxv %vs43, 176(%r3)
stxv %vs44, 192(%r3)
stxv %vs45, 208(%r3)
stxv %vs46, 224(%r3)
stxv %vs47, 240(%r3)
stxv %vs48, 256(%r3)
stxv %vs49, 272(%r3)
stxv %vs50, 288(%r3)
stxv %vs51, 304(%r3)
stxv %vs52, 320(%r3)
stxv %vs53, 336(%r3)
stxv %vs54, 352(%r3)
stxv %vs55, 368(%r3)
stxv %vs56, 384(%r3)
lxv %vs52, -192(%r1)
lxv %vs53, -176(%r1)
lxv %vs54, -160(%r1)
lxv %vs55, -144(%r1)
lxv %vs56, -128(%r1)
lxv %vs57, -112(%r1)
lxv %vs58, -96(%r1)
lxv %vs59, -80(%r1)
lxv %vs60, -64(%r1)
lxv %vs61, -48(%r1)
lxv %vs62, -32(%r1)
lxv %vs63, -16(%r1)
blr"#
    )
}

/// # Safety
/// `state` holds two interleaved states (50 u64s, 16-byte aligned).
pub unsafe fn x2xx(state: *mut u64) {
    unsafe { vg_proto_keccak_x2xx(state, CONSTSXX.0.as_ptr()) }
}

#[repr(C, align(16))]
pub struct Consts34v(pub [u64; 96]);
pub static CONSTS34V: Consts34v = Consts34v([
    0x1,
    0x1,
    0x2c,
    0x2c,
    0x14,
    0x14,
    0x3d,
    0x3d,
    0x27,
    0x27,
    0x12,
    0x12,
    0x3e,
    0x3e,
    0x2b,
    0x2b,
    0x19,
    0x19,
    0x8,
    0x8,
    0x38,
    0x38,
    0x29,
    0x29,
    0x1b,
    0x1b,
    0xe,
    0xe,
    0x2,
    0x2,
    0x37,
    0x37,
    0x2d,
    0x2d,
    0x24,
    0x24,
    0x1c,
    0x1c,
    0x15,
    0x15,
    0xf,
    0xf,
    0xa,
    0xa,
    0x6,
    0x6,
    0x3,
    0x3,
    0x1,
    0x1,
    0x8082,
    0x8082,
    0x800000000000808a,
    0x800000000000808a,
    0x8000000080008000,
    0x8000000080008000,
    0x808b,
    0x808b,
    0x80000001,
    0x80000001,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008009,
    0x8000000000008009,
    0x8a,
    0x8a,
    0x88,
    0x88,
    0x80008009,
    0x80008009,
    0x8000000a,
    0x8000000a,
    0x8000808b,
    0x8000808b,
    0x800000000000008b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000008002,
    0x8000000000000080,
    0x8000000000000080,
    0x800a,
    0x800a,
    0x800000008000000a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008080,
    0x8000000000008080,
    0x80000001,
    0x80000001,
    0x8000000080008008,
    0x8000000080008008,
]);

#[unsafe(naked)]
pub unsafe extern "C" fn vg_proto_keccak_x2_34v(
    state: *mut u64,
    consts: *const u64,
    rc: *const u64,
) {
    core::arch::naked_asm!(
        r#"stxv %vs52, -192(%r1)
stxv %vs53, -176(%r1)
stxv %vs54, -160(%r1)
stxv %vs55, -144(%r1)
stxv %vs56, -128(%r1)
stxv %vs57, -112(%r1)
stxv %vs58, -96(%r1)
stxv %vs59, -80(%r1)
stxv %vs60, -64(%r1)
stxv %vs61, -48(%r1)
stxv %vs62, -32(%r1)
stxv %vs63, -16(%r1)
lxv %vs0, 0(%r3)
lxv %vs32, 16(%r3)
lxv %vs33, 32(%r3)
lxv %vs34, 48(%r3)
lxv %vs35, 64(%r3)
lxv %vs36, 80(%r3)
lxv %vs37, 96(%r3)
lxv %vs38, 112(%r3)
lxv %vs39, 128(%r3)
lxv %vs40, 144(%r3)
lxv %vs41, 160(%r3)
lxv %vs42, 176(%r3)
lxv %vs43, 192(%r3)
lxv %vs52, 208(%r3)
lxv %vs53, 224(%r3)
lxv %vs54, 240(%r3)
lxv %vs55, 256(%r3)
lxv %vs56, 272(%r3)
lxv %vs57, 288(%r3)
lxv %vs58, 304(%r3)
lxv %vs59, 320(%r3)
lxv %vs60, 336(%r3)
lxv %vs61, 352(%r3)
lxv %vs62, 368(%r3)
lxv %vs63, 384(%r3)
li %r7, 0
li %r8, 0
li %r6, 12
1:
xxlxor %vs44, %vs0, %vs36
xxlxor %vs44, %vs44, %vs41
xxlxor %vs44, %vs44, %vs54
xxlxor %vs44, %vs44, %vs59
xxlxor %vs45, %vs32, %vs37
xxlxor %vs45, %vs45, %vs42
xxlxor %vs45, %vs45, %vs55
xxlxor %vs45, %vs45, %vs60
xxlxor %vs46, %vs33, %vs38
xxlxor %vs46, %vs46, %vs43
xxlxor %vs46, %vs46, %vs56
xxlxor %vs46, %vs46, %vs61
xxlxor %vs47, %vs34, %vs39
xxlxor %vs47, %vs47, %vs52
xxlxor %vs47, %vs47, %vs57
xxlxor %vs47, %vs47, %vs62
xxlxor %vs48, %vs35, %vs40
xxlxor %vs48, %vs48, %vs53
xxlxor %vs48, %vs48, %vs58
xxlxor %vs48, %vs48, %vs63
vspltisw %v19, 1
vrld %v17, %v16, %v19
xxlxor %vs49, %vs49, %vs46
vrld %v14, %v14, %v19
xxlxor %vs46, %vs46, %vs44
vrld %v12, %v12, %v19
xxlxor %vs44, %vs44, %vs47
vrld %v15, %v15, %v19
xxlxor %vs47, %vs47, %vs45
vrld %v13, %v13, %v19
xxlxor %vs45, %vs45, %vs48
xxlxor %vs0, %vs0, %vs45
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs48, %vs32, %vs46
vrld %v16, %v16, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs37, %vs46
vrld %v0, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs40, %vs44
vrld %v5, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs61, %vs47
vrld %v8, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs53, %vs44
vrld %v29, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs59, %vs45
vrld %v21, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs33, %vs47
vrld %v27, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs43, %vs47
vrld %v1, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs52, %vs49
vrld %v11, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs58, %vs44
vrld %v20, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs62, %vs49
vrld %v26, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs54, %vs45
vrld %v30, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs35, %vs44
vrld %v22, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs63, %vs44
vrld %v3, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs60, %vs46
vrld %v31, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs39, %vs49
vrld %v28, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs55, %vs46
vrld %v7, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs36, %vs45
vrld %v23, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs34, %vs49
vrld %v4, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs57, %vs49
vrld %v2, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs56, %vs47
vrld %v25, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs42, %vs46
vrld %v24, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs38, %vs47
vrld %v10, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs41, %vs45
vrld %v6, %v18, %v19
xxlor %vs41, %vs48, %vs48
xxlandc %vs45, %vs33, %vs32
xxlandc %vs46, %vs34, %vs33
xxlandc %vs47, %vs35, %vs34
xxlxor %vs33, %vs33, %vs47
xxlandc %vs47, %vs0, %vs35
xxlxor %vs34, %vs34, %vs47
xxlandc %vs47, %vs32, %vs0
xxlxor %vs35, %vs35, %vs47
xxlxor %vs0, %vs0, %vs45
xxlxor %vs32, %vs32, %vs46
xxlandc %vs45, %vs38, %vs37
xxlandc %vs46, %vs39, %vs38
xxlandc %vs47, %vs40, %vs39
xxlxor %vs38, %vs38, %vs47
xxlandc %vs47, %vs36, %vs40
xxlxor %vs39, %vs39, %vs47
xxlandc %vs47, %vs37, %vs36
xxlxor %vs40, %vs40, %vs47
xxlxor %vs36, %vs36, %vs45
xxlxor %vs37, %vs37, %vs46
xxlandc %vs45, %vs43, %vs42
xxlandc %vs46, %vs52, %vs43
xxlandc %vs47, %vs53, %vs52
xxlxor %vs43, %vs43, %vs47
xxlandc %vs47, %vs41, %vs53
xxlxor %vs52, %vs52, %vs47
xxlandc %vs47, %vs42, %vs41
xxlxor %vs53, %vs53, %vs47
xxlxor %vs41, %vs41, %vs45
xxlxor %vs42, %vs42, %vs46
xxlandc %vs45, %vs56, %vs55
xxlandc %vs46, %vs57, %vs56
xxlandc %vs47, %vs58, %vs57
xxlxor %vs56, %vs56, %vs47
xxlandc %vs47, %vs54, %vs58
xxlxor %vs57, %vs57, %vs47
xxlandc %vs47, %vs55, %vs54
xxlxor %vs58, %vs58, %vs47
xxlxor %vs54, %vs54, %vs45
xxlxor %vs55, %vs55, %vs46
xxlandc %vs45, %vs61, %vs60
xxlandc %vs46, %vs62, %vs61
xxlandc %vs47, %vs63, %vs62
xxlxor %vs61, %vs61, %vs47
xxlandc %vs47, %vs59, %vs63
xxlxor %vs62, %vs62, %vs47
xxlandc %vs47, %vs60, %vs59
xxlxor %vs63, %vs63, %vs47
xxlxor %vs59, %vs59, %vs45
xxlxor %vs60, %vs60, %vs46
lxvd2x %vs48, %r5, %r8
addi %r5, %r5, 16
xxlxor %vs0, %vs0, %vs48
li %r7, 0
xxlxor %vs44, %vs0, %vs36
xxlxor %vs44, %vs44, %vs41
xxlxor %vs44, %vs44, %vs54
xxlxor %vs44, %vs44, %vs59
xxlxor %vs45, %vs32, %vs37
xxlxor %vs45, %vs45, %vs42
xxlxor %vs45, %vs45, %vs55
xxlxor %vs45, %vs45, %vs60
xxlxor %vs46, %vs33, %vs38
xxlxor %vs46, %vs46, %vs43
xxlxor %vs46, %vs46, %vs56
xxlxor %vs46, %vs46, %vs61
xxlxor %vs47, %vs34, %vs39
xxlxor %vs47, %vs47, %vs52
xxlxor %vs47, %vs47, %vs57
xxlxor %vs47, %vs47, %vs62
xxlxor %vs48, %vs35, %vs40
xxlxor %vs48, %vs48, %vs53
xxlxor %vs48, %vs48, %vs58
xxlxor %vs48, %vs48, %vs63
vspltisw %v19, 1
vrld %v17, %v16, %v19
xxlxor %vs49, %vs49, %vs46
vrld %v14, %v14, %v19
xxlxor %vs46, %vs46, %vs44
vrld %v12, %v12, %v19
xxlxor %vs44, %vs44, %vs47
vrld %v15, %v15, %v19
xxlxor %vs47, %vs47, %vs45
vrld %v13, %v13, %v19
xxlxor %vs45, %vs45, %vs48
xxlxor %vs0, %vs0, %vs45
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs48, %vs32, %vs46
vrld %v16, %v16, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs37, %vs46
vrld %v0, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs40, %vs44
vrld %v5, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs61, %vs47
vrld %v8, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs53, %vs44
vrld %v29, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs59, %vs45
vrld %v21, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs33, %vs47
vrld %v27, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs43, %vs47
vrld %v1, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs52, %vs49
vrld %v11, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs58, %vs44
vrld %v20, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs62, %vs49
vrld %v26, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs54, %vs45
vrld %v30, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs35, %vs44
vrld %v22, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs63, %vs44
vrld %v3, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs60, %vs46
vrld %v31, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs39, %vs49
vrld %v28, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs55, %vs46
vrld %v7, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs36, %vs45
vrld %v23, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs34, %vs49
vrld %v4, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs57, %vs49
vrld %v2, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs56, %vs47
vrld %v25, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs42, %vs46
vrld %v24, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs38, %vs47
vrld %v10, %v18, %v19
lxvd2x %vs51, %r4, %r7
addi %r7, %r7, 16
xxlxor %vs50, %vs41, %vs45
vrld %v6, %v18, %v19
xxlor %vs41, %vs48, %vs48
xxlandc %vs45, %vs33, %vs32
xxlandc %vs46, %vs34, %vs33
xxlandc %vs47, %vs35, %vs34
xxlxor %vs33, %vs33, %vs47
xxlandc %vs47, %vs0, %vs35
xxlxor %vs34, %vs34, %vs47
xxlandc %vs47, %vs32, %vs0
xxlxor %vs35, %vs35, %vs47
xxlxor %vs0, %vs0, %vs45
xxlxor %vs32, %vs32, %vs46
xxlandc %vs45, %vs38, %vs37
xxlandc %vs46, %vs39, %vs38
xxlandc %vs47, %vs40, %vs39
xxlxor %vs38, %vs38, %vs47
xxlandc %vs47, %vs36, %vs40
xxlxor %vs39, %vs39, %vs47
xxlandc %vs47, %vs37, %vs36
xxlxor %vs40, %vs40, %vs47
xxlxor %vs36, %vs36, %vs45
xxlxor %vs37, %vs37, %vs46
xxlandc %vs45, %vs43, %vs42
xxlandc %vs46, %vs52, %vs43
xxlandc %vs47, %vs53, %vs52
xxlxor %vs43, %vs43, %vs47
xxlandc %vs47, %vs41, %vs53
xxlxor %vs52, %vs52, %vs47
xxlandc %vs47, %vs42, %vs41
xxlxor %vs53, %vs53, %vs47
xxlxor %vs41, %vs41, %vs45
xxlxor %vs42, %vs42, %vs46
xxlandc %vs45, %vs56, %vs55
xxlandc %vs46, %vs57, %vs56
xxlandc %vs47, %vs58, %vs57
xxlxor %vs56, %vs56, %vs47
xxlandc %vs47, %vs54, %vs58
xxlxor %vs57, %vs57, %vs47
xxlandc %vs47, %vs55, %vs54
xxlxor %vs58, %vs58, %vs47
xxlxor %vs54, %vs54, %vs45
xxlxor %vs55, %vs55, %vs46
xxlandc %vs45, %vs61, %vs60
xxlandc %vs46, %vs62, %vs61
xxlandc %vs47, %vs63, %vs62
xxlxor %vs61, %vs61, %vs47
xxlandc %vs47, %vs59, %vs63
xxlxor %vs62, %vs62, %vs47
xxlandc %vs47, %vs60, %vs59
xxlxor %vs63, %vs63, %vs47
xxlxor %vs59, %vs59, %vs45
xxlxor %vs60, %vs60, %vs46
lxvd2x %vs48, %r5, %r8
addi %r5, %r5, 16
xxlxor %vs0, %vs0, %vs48
li %r7, 0
addi %r6, %r6, -1
cmpldi %r6, 0
bne 1b
stxv %vs0, 0(%r3)
stxv %vs32, 16(%r3)
stxv %vs33, 32(%r3)
stxv %vs34, 48(%r3)
stxv %vs35, 64(%r3)
stxv %vs36, 80(%r3)
stxv %vs37, 96(%r3)
stxv %vs38, 112(%r3)
stxv %vs39, 128(%r3)
stxv %vs40, 144(%r3)
stxv %vs41, 160(%r3)
stxv %vs42, 176(%r3)
stxv %vs43, 192(%r3)
stxv %vs52, 208(%r3)
stxv %vs53, 224(%r3)
stxv %vs54, 240(%r3)
stxv %vs55, 256(%r3)
stxv %vs56, 272(%r3)
stxv %vs57, 288(%r3)
stxv %vs58, 304(%r3)
stxv %vs59, 320(%r3)
stxv %vs60, 336(%r3)
stxv %vs61, 352(%r3)
stxv %vs62, 368(%r3)
stxv %vs63, 384(%r3)
lxv %vs52, -192(%r1)
lxv %vs53, -176(%r1)
lxv %vs54, -160(%r1)
lxv %vs55, -144(%r1)
lxv %vs56, -128(%r1)
lxv %vs57, -112(%r1)
lxv %vs58, -96(%r1)
lxv %vs59, -80(%r1)
lxv %vs60, -64(%r1)
lxv %vs61, -48(%r1)
lxv %vs62, -32(%r1)
lxv %vs63, -16(%r1)
blr"#
    )
}

/// # Safety
/// `state` holds two interleaved states (50 u64s, 16-byte aligned).
pub unsafe fn x2_34v(state: *mut u64) {
    unsafe { vg_proto_keccak_x2_34v(state, CONSTS34V.0.as_ptr(), CONSTS34V.0.as_ptr().add(48)) }
}

#[repr(C, align(16))]
pub struct ConstsLD8(pub [u64; 98]);
pub static CONSTSLD8: ConstsLD8 = ConstsLD8([
    0x1,
    0x1,
    0x1,
    0x1,
    0x2c,
    0x2c,
    0x14,
    0x14,
    0x3d,
    0x3d,
    0x27,
    0x27,
    0x12,
    0x12,
    0x3e,
    0x3e,
    0x2b,
    0x2b,
    0x19,
    0x19,
    0x8,
    0x8,
    0x38,
    0x38,
    0x29,
    0x29,
    0x1b,
    0x1b,
    0xe,
    0xe,
    0x2,
    0x2,
    0x37,
    0x37,
    0x2d,
    0x2d,
    0x24,
    0x24,
    0x1c,
    0x1c,
    0x15,
    0x15,
    0xf,
    0xf,
    0xa,
    0xa,
    0x6,
    0x6,
    0x3,
    0x3,
    0x1,
    0x1,
    0x8082,
    0x8082,
    0x800000000000808a,
    0x800000000000808a,
    0x8000000080008000,
    0x8000000080008000,
    0x808b,
    0x808b,
    0x80000001,
    0x80000001,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008009,
    0x8000000000008009,
    0x8a,
    0x8a,
    0x88,
    0x88,
    0x80008009,
    0x80008009,
    0x8000000a,
    0x8000000a,
    0x8000808b,
    0x8000808b,
    0x800000000000008b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000008002,
    0x8000000000000080,
    0x8000000000000080,
    0x800a,
    0x800a,
    0x800000008000000a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008080,
    0x8000000000008080,
    0x80000001,
    0x80000001,
    0x8000000080008008,
    0x8000000080008008,
]);

#[unsafe(naked)]
pub unsafe extern "C" fn vg_proto_keccak_x2ld8(state: *mut u64, consts: *const u64) {
    core::arch::naked_asm!(
        r#"stxv %vs52, -192(%r1)
stxv %vs53, -176(%r1)
stxv %vs54, -160(%r1)
stxv %vs55, -144(%r1)
stxv %vs56, -128(%r1)
stxv %vs57, -112(%r1)
stxv %vs58, -96(%r1)
stxv %vs59, -80(%r1)
stxv %vs60, -64(%r1)
stxv %vs61, -48(%r1)
stxv %vs62, -32(%r1)
stxv %vs63, -16(%r1)
lxv %vs32, 0(%r3)
lxv %vs33, 16(%r3)
lxv %vs34, 32(%r3)
lxv %vs35, 48(%r3)
lxv %vs36, 64(%r3)
lxv %vs37, 80(%r3)
lxv %vs38, 96(%r3)
lxv %vs39, 112(%r3)
lxv %vs40, 128(%r3)
lxv %vs41, 144(%r3)
lxv %vs42, 160(%r3)
lxv %vs43, 176(%r3)
lxv %vs44, 192(%r3)
lxv %vs45, 208(%r3)
lxv %vs46, 224(%r3)
lxv %vs47, 240(%r3)
lxv %vs48, 256(%r3)
lxv %vs49, 272(%r3)
lxv %vs50, 288(%r3)
lxv %vs51, 304(%r3)
lxv %vs52, 320(%r3)
lxv %vs53, 336(%r3)
lxv %vs54, 352(%r3)
lxv %vs55, 368(%r3)
lxv %vs56, 384(%r3)
lxv %vs63, 0(%r4)
addi %r5, %r4, 400
li %r6, 24
mtctr %r6
1:
li %r7, 16
vxor %v25, %v0, %v5
vxor %v25, %v25, %v10
vxor %v25, %v25, %v15
vxor %v25, %v25, %v20
vxor %v26, %v1, %v6
vxor %v26, %v26, %v11
vxor %v26, %v26, %v16
vxor %v26, %v26, %v21
vxor %v27, %v2, %v7
vxor %v27, %v27, %v12
vxor %v27, %v27, %v17
vxor %v27, %v27, %v22
vxor %v28, %v3, %v8
vxor %v28, %v28, %v13
vxor %v28, %v28, %v18
vxor %v28, %v28, %v23
vxor %v29, %v4, %v9
vxor %v29, %v29, %v14
vxor %v29, %v29, %v19
vxor %v29, %v29, %v24
vrld %v30, %v26, %v31
vxor %v30, %v30, %v29
vxor %v0, %v0, %v30
vxor %v5, %v5, %v30
vxor %v10, %v10, %v30
vxor %v15, %v15, %v30
vxor %v20, %v20, %v30
vrld %v30, %v27, %v31
vxor %v30, %v30, %v25
vxor %v1, %v1, %v30
vxor %v6, %v6, %v30
vxor %v11, %v11, %v30
vxor %v16, %v16, %v30
vxor %v21, %v21, %v30
vrld %v30, %v28, %v31
vxor %v30, %v30, %v26
vxor %v2, %v2, %v30
vxor %v7, %v7, %v30
vxor %v12, %v12, %v30
vxor %v17, %v17, %v30
vxor %v22, %v22, %v30
vrld %v30, %v29, %v31
vxor %v30, %v30, %v27
vxor %v3, %v3, %v30
vxor %v8, %v8, %v30
vxor %v13, %v13, %v30
vxor %v18, %v18, %v30
vxor %v23, %v23, %v30
vrld %v30, %v25, %v31
vxor %v30, %v30, %v28
vxor %v4, %v4, %v30
vxor %v9, %v9, %v30
vxor %v14, %v14, %v30
vxor %v19, %v19, %v30
vxor %v24, %v24, %v30
lxvd2x %vs57, %r4, %r7
addi %r7, %r7, 16
vrld %v30, %v1, %v25
lxvd2x %vs58, %r4, %r7
addi %r7, %r7, 16
vrld %v1, %v6, %v26
lxvd2x %vs59, %r4, %r7
addi %r7, %r7, 16
vrld %v6, %v9, %v27
lxvd2x %vs60, %r4, %r7
addi %r7, %r7, 16
vrld %v9, %v22, %v28
lxvd2x %vs61, %r4, %r7
addi %r7, %r7, 16
vrld %v22, %v14, %v29
lxvd2x %vs57, %r4, %r7
addi %r7, %r7, 16
vrld %v14, %v20, %v25
lxvd2x %vs58, %r4, %r7
addi %r7, %r7, 16
vrld %v20, %v2, %v26
lxvd2x %vs59, %r4, %r7
addi %r7, %r7, 16
vrld %v2, %v12, %v27
lxvd2x %vs60, %r4, %r7
addi %r7, %r7, 16
vrld %v12, %v13, %v28
lxvd2x %vs61, %r4, %r7
addi %r7, %r7, 16
vrld %v13, %v19, %v29
lxvd2x %vs57, %r4, %r7
addi %r7, %r7, 16
vrld %v19, %v23, %v25
lxvd2x %vs58, %r4, %r7
addi %r7, %r7, 16
vrld %v23, %v15, %v26
lxvd2x %vs59, %r4, %r7
addi %r7, %r7, 16
vrld %v15, %v4, %v27
lxvd2x %vs60, %r4, %r7
addi %r7, %r7, 16
vrld %v4, %v24, %v28
lxvd2x %vs61, %r4, %r7
addi %r7, %r7, 16
vrld %v24, %v21, %v29
lxvd2x %vs57, %r4, %r7
addi %r7, %r7, 16
vrld %v21, %v8, %v25
lxvd2x %vs58, %r4, %r7
addi %r7, %r7, 16
vrld %v8, %v16, %v26
lxvd2x %vs59, %r4, %r7
addi %r7, %r7, 16
vrld %v16, %v5, %v27
lxvd2x %vs60, %r4, %r7
addi %r7, %r7, 16
vrld %v5, %v3, %v28
lxvd2x %vs61, %r4, %r7
addi %r7, %r7, 16
vrld %v3, %v18, %v29
lxvd2x %vs57, %r4, %r7
addi %r7, %r7, 16
vrld %v18, %v17, %v25
lxvd2x %vs58, %r4, %r7
addi %r7, %r7, 16
vrld %v17, %v11, %v26
lxvd2x %vs59, %r4, %r7
addi %r7, %r7, 16
vrld %v11, %v7, %v27
lxvd2x %vs60, %r4, %r7
addi %r7, %r7, 16
vrld %v7, %v10, %v28
vor %v10, %v30, %v30
vandc %v25, %v2, %v1
vandc %v26, %v3, %v2
vandc %v27, %v4, %v3
vxor %v2, %v2, %v27
vandc %v27, %v0, %v4
vxor %v3, %v3, %v27
vandc %v27, %v1, %v0
vxor %v4, %v4, %v27
vxor %v0, %v0, %v25
vxor %v1, %v1, %v26
vandc %v25, %v7, %v6
vandc %v26, %v8, %v7
vandc %v27, %v9, %v8
vxor %v7, %v7, %v27
vandc %v27, %v5, %v9
vxor %v8, %v8, %v27
vandc %v27, %v6, %v5
vxor %v9, %v9, %v27
vxor %v5, %v5, %v25
vxor %v6, %v6, %v26
vandc %v25, %v12, %v11
vandc %v26, %v13, %v12
vandc %v27, %v14, %v13
vxor %v12, %v12, %v27
vandc %v27, %v10, %v14
vxor %v13, %v13, %v27
vandc %v27, %v11, %v10
vxor %v14, %v14, %v27
vxor %v10, %v10, %v25
vxor %v11, %v11, %v26
vandc %v25, %v17, %v16
vandc %v26, %v18, %v17
vandc %v27, %v19, %v18
vxor %v17, %v17, %v27
vandc %v27, %v15, %v19
vxor %v18, %v18, %v27
vandc %v27, %v16, %v15
vxor %v19, %v19, %v27
vxor %v15, %v15, %v25
vxor %v16, %v16, %v26
vandc %v25, %v22, %v21
vandc %v26, %v23, %v22
vandc %v27, %v24, %v23
vxor %v22, %v22, %v27
vandc %v27, %v20, %v24
vxor %v23, %v23, %v27
vandc %v27, %v21, %v20
vxor %v24, %v24, %v27
vxor %v20, %v20, %v25
vxor %v21, %v21, %v26
lxv %vs60, 0(%r5)
addi %r5, %r5, 16
vxor %v0, %v0, %v28
bdnz 1b
stxv %vs32, 0(%r3)
stxv %vs33, 16(%r3)
stxv %vs34, 32(%r3)
stxv %vs35, 48(%r3)
stxv %vs36, 64(%r3)
stxv %vs37, 80(%r3)
stxv %vs38, 96(%r3)
stxv %vs39, 112(%r3)
stxv %vs40, 128(%r3)
stxv %vs41, 144(%r3)
stxv %vs42, 160(%r3)
stxv %vs43, 176(%r3)
stxv %vs44, 192(%r3)
stxv %vs45, 208(%r3)
stxv %vs46, 224(%r3)
stxv %vs47, 240(%r3)
stxv %vs48, 256(%r3)
stxv %vs49, 272(%r3)
stxv %vs50, 288(%r3)
stxv %vs51, 304(%r3)
stxv %vs52, 320(%r3)
stxv %vs53, 336(%r3)
stxv %vs54, 352(%r3)
stxv %vs55, 368(%r3)
stxv %vs56, 384(%r3)
lxv %vs52, -192(%r1)
lxv %vs53, -176(%r1)
lxv %vs54, -160(%r1)
lxv %vs55, -144(%r1)
lxv %vs56, -128(%r1)
lxv %vs57, -112(%r1)
lxv %vs58, -96(%r1)
lxv %vs59, -80(%r1)
lxv %vs60, -64(%r1)
lxv %vs61, -48(%r1)
lxv %vs62, -32(%r1)
lxv %vs63, -16(%r1)
blr"#
    )
}

/// # Safety
/// `state` holds two interleaved states (50 u64s, 16-byte aligned).
pub unsafe fn x2ld8(state: *mut u64) {
    unsafe { vg_proto_keccak_x2ld8(state, CONSTSLD8.0.as_ptr()) }
}

#[repr(C, align(16))]
pub struct ConstsONEK(pub [u64; 98]);
pub static CONSTSONEK: ConstsONEK = ConstsONEK([
    0x1,
    0x1,
    0x1,
    0x1,
    0x2c,
    0x2c,
    0x14,
    0x14,
    0x3d,
    0x3d,
    0x27,
    0x27,
    0x12,
    0x12,
    0x3e,
    0x3e,
    0x2b,
    0x2b,
    0x19,
    0x19,
    0x8,
    0x8,
    0x38,
    0x38,
    0x29,
    0x29,
    0x1b,
    0x1b,
    0xe,
    0xe,
    0x2,
    0x2,
    0x37,
    0x37,
    0x2d,
    0x2d,
    0x24,
    0x24,
    0x1c,
    0x1c,
    0x15,
    0x15,
    0xf,
    0xf,
    0xa,
    0xa,
    0x6,
    0x6,
    0x3,
    0x3,
    0x1,
    0x1,
    0x8082,
    0x8082,
    0x800000000000808a,
    0x800000000000808a,
    0x8000000080008000,
    0x8000000080008000,
    0x808b,
    0x808b,
    0x80000001,
    0x80000001,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008009,
    0x8000000000008009,
    0x8a,
    0x8a,
    0x88,
    0x88,
    0x80008009,
    0x80008009,
    0x8000000a,
    0x8000000a,
    0x8000808b,
    0x8000808b,
    0x800000000000008b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000008002,
    0x8000000000000080,
    0x8000000000000080,
    0x800a,
    0x800a,
    0x800000008000000a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008080,
    0x8000000000008080,
    0x80000001,
    0x80000001,
    0x8000000080008008,
    0x8000000080008008,
]);

#[unsafe(naked)]
pub unsafe extern "C" fn vg_proto_keccak_x2onek(state: *mut u64, consts: *const u64) {
    core::arch::naked_asm!(
        r#"stxv %vs52, -192(%r1)
stxv %vs53, -176(%r1)
stxv %vs54, -160(%r1)
stxv %vs55, -144(%r1)
stxv %vs56, -128(%r1)
stxv %vs57, -112(%r1)
stxv %vs58, -96(%r1)
stxv %vs59, -80(%r1)
stxv %vs60, -64(%r1)
stxv %vs61, -48(%r1)
stxv %vs62, -32(%r1)
stxv %vs63, -16(%r1)
lxv %vs32, 0(%r3)
lxv %vs33, 16(%r3)
lxv %vs34, 32(%r3)
lxv %vs35, 48(%r3)
lxv %vs36, 64(%r3)
lxv %vs37, 80(%r3)
lxv %vs38, 96(%r3)
lxv %vs39, 112(%r3)
lxv %vs40, 128(%r3)
lxv %vs41, 144(%r3)
lxv %vs42, 160(%r3)
lxv %vs43, 176(%r3)
lxv %vs44, 192(%r3)
lxv %vs45, 208(%r3)
lxv %vs46, 224(%r3)
lxv %vs47, 240(%r3)
lxv %vs48, 256(%r3)
lxv %vs49, 272(%r3)
lxv %vs50, 288(%r3)
lxv %vs51, 304(%r3)
lxv %vs52, 320(%r3)
lxv %vs53, 336(%r3)
lxv %vs54, 352(%r3)
lxv %vs55, 368(%r3)
lxv %vs56, 384(%r3)
lxv %vs63, 0(%r4)
addi %r5, %r4, 400
li %r6, 24
mtctr %r6
1:
vxor %v25, %v0, %v5
vxor %v25, %v25, %v10
vxor %v25, %v25, %v15
vxor %v25, %v25, %v20
vxor %v26, %v1, %v6
vxor %v26, %v26, %v11
vxor %v26, %v26, %v16
vxor %v26, %v26, %v21
vxor %v27, %v2, %v7
vxor %v27, %v27, %v12
vxor %v27, %v27, %v17
vxor %v27, %v27, %v22
vxor %v28, %v3, %v8
vxor %v28, %v28, %v13
vxor %v28, %v28, %v18
vxor %v28, %v28, %v23
vxor %v29, %v4, %v9
vxor %v29, %v29, %v14
vxor %v29, %v29, %v19
vxor %v29, %v29, %v24
vrld %v30, %v26, %v31
vxor %v30, %v30, %v29
vxor %v0, %v0, %v30
vxor %v5, %v5, %v30
vxor %v10, %v10, %v30
vxor %v15, %v15, %v30
vxor %v20, %v20, %v30
vrld %v30, %v27, %v31
vxor %v30, %v30, %v25
vxor %v1, %v1, %v30
vxor %v6, %v6, %v30
vxor %v11, %v11, %v30
vxor %v16, %v16, %v30
vxor %v21, %v21, %v30
vrld %v30, %v28, %v31
vxor %v30, %v30, %v26
vxor %v2, %v2, %v30
vxor %v7, %v7, %v30
vxor %v12, %v12, %v30
vxor %v17, %v17, %v30
vxor %v22, %v22, %v30
vrld %v30, %v29, %v31
vxor %v30, %v30, %v27
vxor %v3, %v3, %v30
vxor %v8, %v8, %v30
vxor %v13, %v13, %v30
vxor %v18, %v18, %v30
vxor %v23, %v23, %v30
vrld %v30, %v25, %v31
vxor %v30, %v30, %v28
vxor %v4, %v4, %v30
vxor %v9, %v9, %v30
vxor %v14, %v14, %v30
vxor %v19, %v19, %v30
vxor %v24, %v24, %v30
lxv %vs57, 16(%r4)
vrld %v30, %v1, %v25
lxv %vs57, 32(%r4)
vrld %v1, %v6, %v25
lxv %vs57, 48(%r4)
vrld %v6, %v9, %v25
lxv %vs57, 64(%r4)
vrld %v9, %v22, %v25
lxv %vs57, 80(%r4)
vrld %v22, %v14, %v25
lxv %vs57, 96(%r4)
vrld %v14, %v20, %v25
lxv %vs57, 112(%r4)
vrld %v20, %v2, %v25
lxv %vs57, 128(%r4)
vrld %v2, %v12, %v25
lxv %vs57, 144(%r4)
vrld %v12, %v13, %v25
lxv %vs57, 160(%r4)
vrld %v13, %v19, %v25
lxv %vs57, 176(%r4)
vrld %v19, %v23, %v25
lxv %vs57, 192(%r4)
vrld %v23, %v15, %v25
lxv %vs57, 208(%r4)
vrld %v15, %v4, %v25
lxv %vs57, 224(%r4)
vrld %v4, %v24, %v25
lxv %vs57, 240(%r4)
vrld %v24, %v21, %v25
lxv %vs57, 256(%r4)
vrld %v21, %v8, %v25
lxv %vs57, 272(%r4)
vrld %v8, %v16, %v25
lxv %vs57, 288(%r4)
vrld %v16, %v5, %v25
lxv %vs57, 304(%r4)
vrld %v5, %v3, %v25
lxv %vs57, 320(%r4)
vrld %v3, %v18, %v25
lxv %vs57, 336(%r4)
vrld %v18, %v17, %v25
lxv %vs57, 352(%r4)
vrld %v17, %v11, %v25
lxv %vs57, 368(%r4)
vrld %v11, %v7, %v25
lxv %vs57, 384(%r4)
vrld %v7, %v10, %v25
vor %v10, %v30, %v30
vandc %v25, %v2, %v1
vandc %v26, %v3, %v2
vandc %v27, %v4, %v3
vxor %v2, %v2, %v27
vandc %v27, %v0, %v4
vxor %v3, %v3, %v27
vandc %v27, %v1, %v0
vxor %v4, %v4, %v27
vxor %v0, %v0, %v25
vxor %v1, %v1, %v26
vandc %v25, %v7, %v6
vandc %v26, %v8, %v7
vandc %v27, %v9, %v8
vxor %v7, %v7, %v27
vandc %v27, %v5, %v9
vxor %v8, %v8, %v27
vandc %v27, %v6, %v5
vxor %v9, %v9, %v27
vxor %v5, %v5, %v25
vxor %v6, %v6, %v26
vandc %v25, %v12, %v11
vandc %v26, %v13, %v12
vandc %v27, %v14, %v13
vxor %v12, %v12, %v27
vandc %v27, %v10, %v14
vxor %v13, %v13, %v27
vandc %v27, %v11, %v10
vxor %v14, %v14, %v27
vxor %v10, %v10, %v25
vxor %v11, %v11, %v26
vandc %v25, %v17, %v16
vandc %v26, %v18, %v17
vandc %v27, %v19, %v18
vxor %v17, %v17, %v27
vandc %v27, %v15, %v19
vxor %v18, %v18, %v27
vandc %v27, %v16, %v15
vxor %v19, %v19, %v27
vxor %v15, %v15, %v25
vxor %v16, %v16, %v26
vandc %v25, %v22, %v21
vandc %v26, %v23, %v22
vandc %v27, %v24, %v23
vxor %v22, %v22, %v27
vandc %v27, %v20, %v24
vxor %v23, %v23, %v27
vandc %v27, %v21, %v20
vxor %v24, %v24, %v27
vxor %v20, %v20, %v25
vxor %v21, %v21, %v26
lxv %vs60, 0(%r5)
addi %r5, %r5, 16
vxor %v0, %v0, %v28
bdnz 1b
stxv %vs32, 0(%r3)
stxv %vs33, 16(%r3)
stxv %vs34, 32(%r3)
stxv %vs35, 48(%r3)
stxv %vs36, 64(%r3)
stxv %vs37, 80(%r3)
stxv %vs38, 96(%r3)
stxv %vs39, 112(%r3)
stxv %vs40, 128(%r3)
stxv %vs41, 144(%r3)
stxv %vs42, 160(%r3)
stxv %vs43, 176(%r3)
stxv %vs44, 192(%r3)
stxv %vs45, 208(%r3)
stxv %vs46, 224(%r3)
stxv %vs47, 240(%r3)
stxv %vs48, 256(%r3)
stxv %vs49, 272(%r3)
stxv %vs50, 288(%r3)
stxv %vs51, 304(%r3)
stxv %vs52, 320(%r3)
stxv %vs53, 336(%r3)
stxv %vs54, 352(%r3)
stxv %vs55, 368(%r3)
stxv %vs56, 384(%r3)
lxv %vs52, -192(%r1)
lxv %vs53, -176(%r1)
lxv %vs54, -160(%r1)
lxv %vs55, -144(%r1)
lxv %vs56, -128(%r1)
lxv %vs57, -112(%r1)
lxv %vs58, -96(%r1)
lxv %vs59, -80(%r1)
lxv %vs60, -64(%r1)
lxv %vs61, -48(%r1)
lxv %vs62, -32(%r1)
lxv %vs63, -16(%r1)
blr"#
    )
}

/// # Safety
/// `state` holds two interleaved states (50 u64s, 16-byte aligned).
pub unsafe fn x2onek(state: *mut u64) {
    unsafe { vg_proto_keccak_x2onek(state, CONSTSONEK.0.as_ptr()) }
}

#[repr(C, align(16))]
pub struct ConstsCNT(pub [u64; 98]);
pub static CONSTSCNT: ConstsCNT = ConstsCNT([
    0x1,
    0x1,
    0x1,
    0x1,
    0x2c,
    0x2c,
    0x14,
    0x14,
    0x3d,
    0x3d,
    0x27,
    0x27,
    0x12,
    0x12,
    0x3e,
    0x3e,
    0x2b,
    0x2b,
    0x19,
    0x19,
    0x8,
    0x8,
    0x38,
    0x38,
    0x29,
    0x29,
    0x1b,
    0x1b,
    0xe,
    0xe,
    0x2,
    0x2,
    0x37,
    0x37,
    0x2d,
    0x2d,
    0x24,
    0x24,
    0x1c,
    0x1c,
    0x15,
    0x15,
    0xf,
    0xf,
    0xa,
    0xa,
    0x6,
    0x6,
    0x3,
    0x3,
    0x1,
    0x1,
    0x8082,
    0x8082,
    0x800000000000808a,
    0x800000000000808a,
    0x8000000080008000,
    0x8000000080008000,
    0x808b,
    0x808b,
    0x80000001,
    0x80000001,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008009,
    0x8000000000008009,
    0x8a,
    0x8a,
    0x88,
    0x88,
    0x80008009,
    0x80008009,
    0x8000000a,
    0x8000000a,
    0x8000808b,
    0x8000808b,
    0x800000000000008b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000008002,
    0x8000000000000080,
    0x8000000000000080,
    0x800a,
    0x800a,
    0x800000008000000a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008080,
    0x8000000000008080,
    0x80000001,
    0x80000001,
    0x8000000080008008,
    0x8000000080008008,
]);

#[unsafe(naked)]
pub unsafe extern "C" fn vg_proto_keccak_x2cnt(state: *mut u64, consts: *const u64) {
    core::arch::naked_asm!(
        r#"stxv %vs52, -192(%r1)
stxv %vs53, -176(%r1)
stxv %vs54, -160(%r1)
stxv %vs55, -144(%r1)
stxv %vs56, -128(%r1)
stxv %vs57, -112(%r1)
stxv %vs58, -96(%r1)
stxv %vs59, -80(%r1)
stxv %vs60, -64(%r1)
stxv %vs61, -48(%r1)
stxv %vs62, -32(%r1)
stxv %vs63, -16(%r1)
lxv %vs32, 0(%r3)
lxv %vs33, 16(%r3)
lxv %vs34, 32(%r3)
lxv %vs35, 48(%r3)
lxv %vs36, 64(%r3)
lxv %vs37, 80(%r3)
lxv %vs38, 96(%r3)
lxv %vs39, 112(%r3)
lxv %vs40, 128(%r3)
lxv %vs41, 144(%r3)
lxv %vs42, 160(%r3)
lxv %vs43, 176(%r3)
lxv %vs44, 192(%r3)
lxv %vs45, 208(%r3)
lxv %vs46, 224(%r3)
lxv %vs47, 240(%r3)
lxv %vs48, 256(%r3)
lxv %vs49, 272(%r3)
lxv %vs50, 288(%r3)
lxv %vs51, 304(%r3)
lxv %vs52, 320(%r3)
lxv %vs53, 336(%r3)
lxv %vs54, 352(%r3)
lxv %vs55, 368(%r3)
lxv %vs56, 384(%r3)
lxv %vs63, 0(%r4)
addi %r5, %r4, 400
li %r6, 24
1:
vxor %v25, %v0, %v5
vxor %v25, %v25, %v10
vxor %v25, %v25, %v15
vxor %v25, %v25, %v20
vxor %v26, %v1, %v6
vxor %v26, %v26, %v11
vxor %v26, %v26, %v16
vxor %v26, %v26, %v21
vxor %v27, %v2, %v7
vxor %v27, %v27, %v12
vxor %v27, %v27, %v17
vxor %v27, %v27, %v22
vxor %v28, %v3, %v8
vxor %v28, %v28, %v13
vxor %v28, %v28, %v18
vxor %v28, %v28, %v23
vxor %v29, %v4, %v9
vxor %v29, %v29, %v14
vxor %v29, %v29, %v19
vxor %v29, %v29, %v24
vrld %v30, %v26, %v31
vxor %v30, %v30, %v29
vxor %v0, %v0, %v30
vxor %v5, %v5, %v30
vxor %v10, %v10, %v30
vxor %v15, %v15, %v30
vxor %v20, %v20, %v30
vrld %v30, %v27, %v31
vxor %v30, %v30, %v25
vxor %v1, %v1, %v30
vxor %v6, %v6, %v30
vxor %v11, %v11, %v30
vxor %v16, %v16, %v30
vxor %v21, %v21, %v30
vrld %v30, %v28, %v31
vxor %v30, %v30, %v26
vxor %v2, %v2, %v30
vxor %v7, %v7, %v30
vxor %v12, %v12, %v30
vxor %v17, %v17, %v30
vxor %v22, %v22, %v30
vrld %v30, %v29, %v31
vxor %v30, %v30, %v27
vxor %v3, %v3, %v30
vxor %v8, %v8, %v30
vxor %v13, %v13, %v30
vxor %v18, %v18, %v30
vxor %v23, %v23, %v30
vrld %v30, %v25, %v31
vxor %v30, %v30, %v28
vxor %v4, %v4, %v30
vxor %v9, %v9, %v30
vxor %v14, %v14, %v30
vxor %v19, %v19, %v30
vxor %v24, %v24, %v30
lxv %vs57, 16(%r4)
vrld %v30, %v1, %v25
lxv %vs58, 32(%r4)
vrld %v1, %v6, %v26
lxv %vs59, 48(%r4)
vrld %v6, %v9, %v27
lxv %vs60, 64(%r4)
vrld %v9, %v22, %v28
lxv %vs61, 80(%r4)
vrld %v22, %v14, %v29
lxv %vs57, 96(%r4)
vrld %v14, %v20, %v25
lxv %vs58, 112(%r4)
vrld %v20, %v2, %v26
lxv %vs59, 128(%r4)
vrld %v2, %v12, %v27
lxv %vs60, 144(%r4)
vrld %v12, %v13, %v28
lxv %vs61, 160(%r4)
vrld %v13, %v19, %v29
lxv %vs57, 176(%r4)
vrld %v19, %v23, %v25
lxv %vs58, 192(%r4)
vrld %v23, %v15, %v26
lxv %vs59, 208(%r4)
vrld %v15, %v4, %v27
lxv %vs60, 224(%r4)
vrld %v4, %v24, %v28
lxv %vs61, 240(%r4)
vrld %v24, %v21, %v29
lxv %vs57, 256(%r4)
vrld %v21, %v8, %v25
lxv %vs58, 272(%r4)
vrld %v8, %v16, %v26
lxv %vs59, 288(%r4)
vrld %v16, %v5, %v27
lxv %vs60, 304(%r4)
vrld %v5, %v3, %v28
lxv %vs61, 320(%r4)
vrld %v3, %v18, %v29
lxv %vs57, 336(%r4)
vrld %v18, %v17, %v25
lxv %vs58, 352(%r4)
vrld %v17, %v11, %v26
lxv %vs59, 368(%r4)
vrld %v11, %v7, %v27
lxv %vs60, 384(%r4)
vrld %v7, %v10, %v28
vor %v10, %v30, %v30
vandc %v25, %v2, %v1
vandc %v26, %v3, %v2
vandc %v27, %v4, %v3
vxor %v2, %v2, %v27
vandc %v27, %v0, %v4
vxor %v3, %v3, %v27
vandc %v27, %v1, %v0
vxor %v4, %v4, %v27
vxor %v0, %v0, %v25
vxor %v1, %v1, %v26
vandc %v25, %v7, %v6
vandc %v26, %v8, %v7
vandc %v27, %v9, %v8
vxor %v7, %v7, %v27
vandc %v27, %v5, %v9
vxor %v8, %v8, %v27
vandc %v27, %v6, %v5
vxor %v9, %v9, %v27
vxor %v5, %v5, %v25
vxor %v6, %v6, %v26
vandc %v25, %v12, %v11
vandc %v26, %v13, %v12
vandc %v27, %v14, %v13
vxor %v12, %v12, %v27
vandc %v27, %v10, %v14
vxor %v13, %v13, %v27
vandc %v27, %v11, %v10
vxor %v14, %v14, %v27
vxor %v10, %v10, %v25
vxor %v11, %v11, %v26
vandc %v25, %v17, %v16
vandc %v26, %v18, %v17
vandc %v27, %v19, %v18
vxor %v17, %v17, %v27
vandc %v27, %v15, %v19
vxor %v18, %v18, %v27
vandc %v27, %v16, %v15
vxor %v19, %v19, %v27
vxor %v15, %v15, %v25
vxor %v16, %v16, %v26
vandc %v25, %v22, %v21
vandc %v26, %v23, %v22
vandc %v27, %v24, %v23
vxor %v22, %v22, %v27
vandc %v27, %v20, %v24
vxor %v23, %v23, %v27
vandc %v27, %v21, %v20
vxor %v24, %v24, %v27
vxor %v20, %v20, %v25
vxor %v21, %v21, %v26
lxv %vs60, 0(%r5)
addi %r5, %r5, 16
vxor %v0, %v0, %v28
addi %r6, %r6, -1
cmpldi %r6, 0
bne 1b
stxv %vs32, 0(%r3)
stxv %vs33, 16(%r3)
stxv %vs34, 32(%r3)
stxv %vs35, 48(%r3)
stxv %vs36, 64(%r3)
stxv %vs37, 80(%r3)
stxv %vs38, 96(%r3)
stxv %vs39, 112(%r3)
stxv %vs40, 128(%r3)
stxv %vs41, 144(%r3)
stxv %vs42, 160(%r3)
stxv %vs43, 176(%r3)
stxv %vs44, 192(%r3)
stxv %vs45, 208(%r3)
stxv %vs46, 224(%r3)
stxv %vs47, 240(%r3)
stxv %vs48, 256(%r3)
stxv %vs49, 272(%r3)
stxv %vs50, 288(%r3)
stxv %vs51, 304(%r3)
stxv %vs52, 320(%r3)
stxv %vs53, 336(%r3)
stxv %vs54, 352(%r3)
stxv %vs55, 368(%r3)
stxv %vs56, 384(%r3)
lxv %vs52, -192(%r1)
lxv %vs53, -176(%r1)
lxv %vs54, -160(%r1)
lxv %vs55, -144(%r1)
lxv %vs56, -128(%r1)
lxv %vs57, -112(%r1)
lxv %vs58, -96(%r1)
lxv %vs59, -80(%r1)
lxv %vs60, -64(%r1)
lxv %vs61, -48(%r1)
lxv %vs62, -32(%r1)
lxv %vs63, -16(%r1)
blr"#
    )
}

/// # Safety
/// `state` holds two interleaved states (50 u64s, 16-byte aligned).
pub unsafe fn x2cnt(state: *mut u64) {
    unsafe { vg_proto_keccak_x2cnt(state, CONSTSCNT.0.as_ptr()) }
}

#[repr(C, align(16))]
pub struct ConstsFIX(pub [u64; 98]);
pub static CONSTSFIX: ConstsFIX = ConstsFIX([
    0x1,
    0x1,
    0x1,
    0x1,
    0x2c,
    0x2c,
    0x14,
    0x14,
    0x3d,
    0x3d,
    0x27,
    0x27,
    0x12,
    0x12,
    0x3e,
    0x3e,
    0x2b,
    0x2b,
    0x19,
    0x19,
    0x8,
    0x8,
    0x38,
    0x38,
    0x29,
    0x29,
    0x1b,
    0x1b,
    0xe,
    0xe,
    0x2,
    0x2,
    0x37,
    0x37,
    0x2d,
    0x2d,
    0x24,
    0x24,
    0x1c,
    0x1c,
    0x15,
    0x15,
    0xf,
    0xf,
    0xa,
    0xa,
    0x6,
    0x6,
    0x3,
    0x3,
    0x1,
    0x1,
    0x8082,
    0x8082,
    0x800000000000808a,
    0x800000000000808a,
    0x8000000080008000,
    0x8000000080008000,
    0x808b,
    0x808b,
    0x80000001,
    0x80000001,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008009,
    0x8000000000008009,
    0x8a,
    0x8a,
    0x88,
    0x88,
    0x80008009,
    0x80008009,
    0x8000000a,
    0x8000000a,
    0x8000808b,
    0x8000808b,
    0x800000000000008b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000008002,
    0x8000000000000080,
    0x8000000000000080,
    0x800a,
    0x800a,
    0x800000008000000a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008080,
    0x8000000000008080,
    0x80000001,
    0x80000001,
    0x8000000080008008,
    0x8000000080008008,
]);

#[unsafe(naked)]
pub unsafe extern "C" fn vg_proto_keccak_x2fix(state: *mut u64, consts: *const u64) {
    core::arch::naked_asm!(
        r#"stdu %r1, -400(%r1)
stxv %vs52, -192(%r1)
stxv %vs53, -176(%r1)
stxv %vs54, -160(%r1)
stxv %vs55, -144(%r1)
stxv %vs56, -128(%r1)
stxv %vs57, -112(%r1)
stxv %vs58, -96(%r1)
stxv %vs59, -80(%r1)
stxv %vs60, -64(%r1)
stxv %vs61, -48(%r1)
stxv %vs62, -32(%r1)
stxv %vs63, -16(%r1)
lxv %vs32, 0(%r3)
lxv %vs33, 16(%r3)
lxv %vs34, 32(%r3)
lxv %vs35, 48(%r3)
lxv %vs36, 64(%r3)
lxv %vs37, 80(%r3)
lxv %vs38, 96(%r3)
lxv %vs39, 112(%r3)
lxv %vs40, 128(%r3)
lxv %vs41, 144(%r3)
lxv %vs42, 160(%r3)
lxv %vs43, 176(%r3)
lxv %vs44, 192(%r3)
lxv %vs45, 208(%r3)
lxv %vs46, 224(%r3)
lxv %vs47, 240(%r3)
lxv %vs48, 256(%r3)
lxv %vs49, 272(%r3)
lxv %vs50, 288(%r3)
lxv %vs51, 304(%r3)
lxv %vs52, 320(%r3)
lxv %vs53, 336(%r3)
lxv %vs54, 352(%r3)
lxv %vs55, 368(%r3)
lxv %vs56, 384(%r3)
lxv %vs63, 0(%r4)
addi %r5, %r4, 400
std %r14, 48(%r1)
std %r15, 56(%r1)
std %r16, 64(%r1)
std %r17, 72(%r1)
std %r18, 80(%r1)
std %r19, 88(%r1)
std %r20, 96(%r1)
std %r21, 104(%r1)
std %r22, 112(%r1)
std %r23, 120(%r1)
std %r24, 128(%r1)
std %r25, 136(%r1)
std %r26, 144(%r1)
std %r27, 152(%r1)
std %r28, 160(%r1)
std %r29, 168(%r1)
std %r30, 176(%r1)
std %r31, 184(%r1)
li %r7, 16
li %r8, 32
li %r9, 48
li %r10, 64
li %r11, 80
li %r12, 96
li %r14, 112
li %r15, 128
li %r16, 144
li %r17, 160
li %r18, 176
li %r19, 192
li %r20, 208
li %r21, 224
li %r22, 240
li %r23, 256
li %r24, 272
li %r25, 288
li %r26, 304
li %r27, 320
li %r28, 336
li %r29, 352
li %r30, 368
li %r31, 384
li %r6, 24
mtctr %r6
1:
vxor %v25, %v0, %v5
vxor %v25, %v25, %v10
vxor %v25, %v25, %v15
vxor %v25, %v25, %v20
vxor %v26, %v1, %v6
vxor %v26, %v26, %v11
vxor %v26, %v26, %v16
vxor %v26, %v26, %v21
vxor %v27, %v2, %v7
vxor %v27, %v27, %v12
vxor %v27, %v27, %v17
vxor %v27, %v27, %v22
vxor %v28, %v3, %v8
vxor %v28, %v28, %v13
vxor %v28, %v28, %v18
vxor %v28, %v28, %v23
vxor %v29, %v4, %v9
vxor %v29, %v29, %v14
vxor %v29, %v29, %v19
vxor %v29, %v29, %v24
vrld %v30, %v26, %v31
vxor %v30, %v30, %v29
vxor %v0, %v0, %v30
vxor %v5, %v5, %v30
vxor %v10, %v10, %v30
vxor %v15, %v15, %v30
vxor %v20, %v20, %v30
vrld %v30, %v27, %v31
vxor %v30, %v30, %v25
vxor %v1, %v1, %v30
vxor %v6, %v6, %v30
vxor %v11, %v11, %v30
vxor %v16, %v16, %v30
vxor %v21, %v21, %v30
vrld %v30, %v28, %v31
vxor %v30, %v30, %v26
vxor %v2, %v2, %v30
vxor %v7, %v7, %v30
vxor %v12, %v12, %v30
vxor %v17, %v17, %v30
vxor %v22, %v22, %v30
vrld %v30, %v29, %v31
vxor %v30, %v30, %v27
vxor %v3, %v3, %v30
vxor %v8, %v8, %v30
vxor %v13, %v13, %v30
vxor %v18, %v18, %v30
vxor %v23, %v23, %v30
vrld %v30, %v25, %v31
vxor %v30, %v30, %v28
vxor %v4, %v4, %v30
vxor %v9, %v9, %v30
vxor %v14, %v14, %v30
vxor %v19, %v19, %v30
vxor %v24, %v24, %v30
lxvd2x %vs57, %r4, %r7
vrld %v30, %v1, %v25
lxvd2x %vs58, %r4, %r8
vrld %v1, %v6, %v26
lxvd2x %vs59, %r4, %r9
vrld %v6, %v9, %v27
lxvd2x %vs60, %r4, %r10
vrld %v9, %v22, %v28
lxvd2x %vs61, %r4, %r11
vrld %v22, %v14, %v29
lxvd2x %vs57, %r4, %r12
vrld %v14, %v20, %v25
lxvd2x %vs58, %r4, %r14
vrld %v20, %v2, %v26
lxvd2x %vs59, %r4, %r15
vrld %v2, %v12, %v27
lxvd2x %vs60, %r4, %r16
vrld %v12, %v13, %v28
lxvd2x %vs61, %r4, %r17
vrld %v13, %v19, %v29
lxvd2x %vs57, %r4, %r18
vrld %v19, %v23, %v25
lxvd2x %vs58, %r4, %r19
vrld %v23, %v15, %v26
lxvd2x %vs59, %r4, %r20
vrld %v15, %v4, %v27
lxvd2x %vs60, %r4, %r21
vrld %v4, %v24, %v28
lxvd2x %vs61, %r4, %r22
vrld %v24, %v21, %v29
lxvd2x %vs57, %r4, %r23
vrld %v21, %v8, %v25
lxvd2x %vs58, %r4, %r24
vrld %v8, %v16, %v26
lxvd2x %vs59, %r4, %r25
vrld %v16, %v5, %v27
lxvd2x %vs60, %r4, %r26
vrld %v5, %v3, %v28
lxvd2x %vs61, %r4, %r27
vrld %v3, %v18, %v29
lxvd2x %vs57, %r4, %r28
vrld %v18, %v17, %v25
lxvd2x %vs58, %r4, %r29
vrld %v17, %v11, %v26
lxvd2x %vs59, %r4, %r30
vrld %v11, %v7, %v27
lxvd2x %vs60, %r4, %r31
vrld %v7, %v10, %v28
vor %v10, %v30, %v30
vandc %v25, %v2, %v1
vandc %v26, %v3, %v2
vandc %v27, %v4, %v3
vxor %v2, %v2, %v27
vandc %v27, %v0, %v4
vxor %v3, %v3, %v27
vandc %v27, %v1, %v0
vxor %v4, %v4, %v27
vxor %v0, %v0, %v25
vxor %v1, %v1, %v26
vandc %v25, %v7, %v6
vandc %v26, %v8, %v7
vandc %v27, %v9, %v8
vxor %v7, %v7, %v27
vandc %v27, %v5, %v9
vxor %v8, %v8, %v27
vandc %v27, %v6, %v5
vxor %v9, %v9, %v27
vxor %v5, %v5, %v25
vxor %v6, %v6, %v26
vandc %v25, %v12, %v11
vandc %v26, %v13, %v12
vandc %v27, %v14, %v13
vxor %v12, %v12, %v27
vandc %v27, %v10, %v14
vxor %v13, %v13, %v27
vandc %v27, %v11, %v10
vxor %v14, %v14, %v27
vxor %v10, %v10, %v25
vxor %v11, %v11, %v26
vandc %v25, %v17, %v16
vandc %v26, %v18, %v17
vandc %v27, %v19, %v18
vxor %v17, %v17, %v27
vandc %v27, %v15, %v19
vxor %v18, %v18, %v27
vandc %v27, %v16, %v15
vxor %v19, %v19, %v27
vxor %v15, %v15, %v25
vxor %v16, %v16, %v26
vandc %v25, %v22, %v21
vandc %v26, %v23, %v22
vandc %v27, %v24, %v23
vxor %v22, %v22, %v27
vandc %v27, %v20, %v24
vxor %v23, %v23, %v27
vandc %v27, %v21, %v20
vxor %v24, %v24, %v27
vxor %v20, %v20, %v25
vxor %v21, %v21, %v26
lxv %vs60, 0(%r5)
addi %r5, %r5, 16
vxor %v0, %v0, %v28
bdnz 1b
stxv %vs32, 0(%r3)
stxv %vs33, 16(%r3)
stxv %vs34, 32(%r3)
stxv %vs35, 48(%r3)
stxv %vs36, 64(%r3)
stxv %vs37, 80(%r3)
stxv %vs38, 96(%r3)
stxv %vs39, 112(%r3)
stxv %vs40, 128(%r3)
stxv %vs41, 144(%r3)
stxv %vs42, 160(%r3)
stxv %vs43, 176(%r3)
stxv %vs44, 192(%r3)
stxv %vs45, 208(%r3)
stxv %vs46, 224(%r3)
stxv %vs47, 240(%r3)
stxv %vs48, 256(%r3)
stxv %vs49, 272(%r3)
stxv %vs50, 288(%r3)
stxv %vs51, 304(%r3)
stxv %vs52, 320(%r3)
stxv %vs53, 336(%r3)
stxv %vs54, 352(%r3)
stxv %vs55, 368(%r3)
stxv %vs56, 384(%r3)
lxv %vs52, -192(%r1)
lxv %vs53, -176(%r1)
lxv %vs54, -160(%r1)
lxv %vs55, -144(%r1)
lxv %vs56, -128(%r1)
lxv %vs57, -112(%r1)
lxv %vs58, -96(%r1)
lxv %vs59, -80(%r1)
lxv %vs60, -64(%r1)
lxv %vs61, -48(%r1)
lxv %vs62, -32(%r1)
lxv %vs63, -16(%r1)
ld %r14, 48(%r1)
ld %r15, 56(%r1)
ld %r16, 64(%r1)
ld %r17, 72(%r1)
ld %r18, 80(%r1)
ld %r19, 88(%r1)
ld %r20, 96(%r1)
ld %r21, 104(%r1)
ld %r22, 112(%r1)
ld %r23, 120(%r1)
ld %r24, 128(%r1)
ld %r25, 136(%r1)
ld %r26, 144(%r1)
ld %r27, 152(%r1)
ld %r28, 160(%r1)
ld %r29, 168(%r1)
ld %r30, 176(%r1)
ld %r31, 184(%r1)
addi %r1, %r1, 400
blr"#
    )
}

/// # Safety
/// `state` holds two interleaved states (50 u64s, 16-byte aligned).
pub unsafe fn x2fix(state: *mut u64) {
    unsafe { vg_proto_keccak_x2fix(state, CONSTSFIX.0.as_ptr()) }
}

#[repr(C, align(16))]
pub struct ConstsCHAIN(pub [u64; 98]);
pub static CONSTSCHAIN: ConstsCHAIN = ConstsCHAIN([
    0x1,
    0x1,
    0x1,
    0x1,
    0x2c,
    0x2c,
    0x14,
    0x14,
    0x3d,
    0x3d,
    0x27,
    0x27,
    0x12,
    0x12,
    0x3e,
    0x3e,
    0x2b,
    0x2b,
    0x19,
    0x19,
    0x8,
    0x8,
    0x38,
    0x38,
    0x29,
    0x29,
    0x1b,
    0x1b,
    0xe,
    0xe,
    0x2,
    0x2,
    0x37,
    0x37,
    0x2d,
    0x2d,
    0x24,
    0x24,
    0x1c,
    0x1c,
    0x15,
    0x15,
    0xf,
    0xf,
    0xa,
    0xa,
    0x6,
    0x6,
    0x3,
    0x3,
    0x1,
    0x1,
    0x8082,
    0x8082,
    0x800000000000808a,
    0x800000000000808a,
    0x8000000080008000,
    0x8000000080008000,
    0x808b,
    0x808b,
    0x80000001,
    0x80000001,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008009,
    0x8000000000008009,
    0x8a,
    0x8a,
    0x88,
    0x88,
    0x80008009,
    0x80008009,
    0x8000000a,
    0x8000000a,
    0x8000808b,
    0x8000808b,
    0x800000000000008b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000008002,
    0x8000000000000080,
    0x8000000000000080,
    0x800a,
    0x800a,
    0x800000008000000a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008080,
    0x8000000000008080,
    0x80000001,
    0x80000001,
    0x8000000080008008,
    0x8000000080008008,
]);

#[unsafe(naked)]
pub unsafe extern "C" fn vg_proto_keccak_x2chain(state: *mut u64, consts: *const u64) {
    core::arch::naked_asm!(
        r#"stxv %vs52, -192(%r1)
stxv %vs53, -176(%r1)
stxv %vs54, -160(%r1)
stxv %vs55, -144(%r1)
stxv %vs56, -128(%r1)
stxv %vs57, -112(%r1)
stxv %vs58, -96(%r1)
stxv %vs59, -80(%r1)
stxv %vs60, -64(%r1)
stxv %vs61, -48(%r1)
stxv %vs62, -32(%r1)
stxv %vs63, -16(%r1)
lxv %vs32, 0(%r3)
lxv %vs33, 16(%r3)
lxv %vs34, 32(%r3)
lxv %vs35, 48(%r3)
lxv %vs36, 64(%r3)
lxv %vs37, 80(%r3)
lxv %vs38, 96(%r3)
lxv %vs39, 112(%r3)
lxv %vs40, 128(%r3)
lxv %vs41, 144(%r3)
lxv %vs42, 160(%r3)
lxv %vs43, 176(%r3)
lxv %vs44, 192(%r3)
lxv %vs45, 208(%r3)
lxv %vs46, 224(%r3)
lxv %vs47, 240(%r3)
lxv %vs48, 256(%r3)
lxv %vs49, 272(%r3)
lxv %vs50, 288(%r3)
lxv %vs51, 304(%r3)
lxv %vs52, 320(%r3)
lxv %vs53, 336(%r3)
lxv %vs54, 352(%r3)
lxv %vs55, 368(%r3)
lxv %vs56, 384(%r3)
lxv %vs63, 0(%r4)
addi %r5, %r4, 400
li %r6, 24
mtctr %r6
1:
addi %r7, %r4, 16
vxor %v25, %v0, %v5
vxor %v25, %v25, %v10
vxor %v25, %v25, %v15
vxor %v25, %v25, %v20
vxor %v26, %v1, %v6
vxor %v26, %v26, %v11
vxor %v26, %v26, %v16
vxor %v26, %v26, %v21
vxor %v27, %v2, %v7
vxor %v27, %v27, %v12
vxor %v27, %v27, %v17
vxor %v27, %v27, %v22
vxor %v28, %v3, %v8
vxor %v28, %v28, %v13
vxor %v28, %v28, %v18
vxor %v28, %v28, %v23
vxor %v29, %v4, %v9
vxor %v29, %v29, %v14
vxor %v29, %v29, %v19
vxor %v29, %v29, %v24
vrld %v30, %v26, %v31
vxor %v30, %v30, %v29
vxor %v0, %v0, %v30
vxor %v5, %v5, %v30
vxor %v10, %v10, %v30
vxor %v15, %v15, %v30
vxor %v20, %v20, %v30
vrld %v30, %v27, %v31
vxor %v30, %v30, %v25
vxor %v1, %v1, %v30
vxor %v6, %v6, %v30
vxor %v11, %v11, %v30
vxor %v16, %v16, %v30
vxor %v21, %v21, %v30
vrld %v30, %v28, %v31
vxor %v30, %v30, %v26
vxor %v2, %v2, %v30
vxor %v7, %v7, %v30
vxor %v12, %v12, %v30
vxor %v17, %v17, %v30
vxor %v22, %v22, %v30
vrld %v30, %v29, %v31
vxor %v30, %v30, %v27
vxor %v3, %v3, %v30
vxor %v8, %v8, %v30
vxor %v13, %v13, %v30
vxor %v18, %v18, %v30
vxor %v23, %v23, %v30
vrld %v30, %v25, %v31
vxor %v30, %v30, %v28
vxor %v4, %v4, %v30
vxor %v9, %v9, %v30
vxor %v14, %v14, %v30
vxor %v19, %v19, %v30
vxor %v24, %v24, %v30
lxv %vs57, 0(%r7)
addi %r7, %r7, 16
vrld %v30, %v1, %v25
lxv %vs58, 0(%r7)
addi %r7, %r7, 16
vrld %v1, %v6, %v26
lxv %vs59, 0(%r7)
addi %r7, %r7, 16
vrld %v6, %v9, %v27
lxv %vs60, 0(%r7)
addi %r7, %r7, 16
vrld %v9, %v22, %v28
lxv %vs61, 0(%r7)
addi %r7, %r7, 16
vrld %v22, %v14, %v29
lxv %vs57, 0(%r7)
addi %r7, %r7, 16
vrld %v14, %v20, %v25
lxv %vs58, 0(%r7)
addi %r7, %r7, 16
vrld %v20, %v2, %v26
lxv %vs59, 0(%r7)
addi %r7, %r7, 16
vrld %v2, %v12, %v27
lxv %vs60, 0(%r7)
addi %r7, %r7, 16
vrld %v12, %v13, %v28
lxv %vs61, 0(%r7)
addi %r7, %r7, 16
vrld %v13, %v19, %v29
lxv %vs57, 0(%r7)
addi %r7, %r7, 16
vrld %v19, %v23, %v25
lxv %vs58, 0(%r7)
addi %r7, %r7, 16
vrld %v23, %v15, %v26
lxv %vs59, 0(%r7)
addi %r7, %r7, 16
vrld %v15, %v4, %v27
lxv %vs60, 0(%r7)
addi %r7, %r7, 16
vrld %v4, %v24, %v28
lxv %vs61, 0(%r7)
addi %r7, %r7, 16
vrld %v24, %v21, %v29
lxv %vs57, 0(%r7)
addi %r7, %r7, 16
vrld %v21, %v8, %v25
lxv %vs58, 0(%r7)
addi %r7, %r7, 16
vrld %v8, %v16, %v26
lxv %vs59, 0(%r7)
addi %r7, %r7, 16
vrld %v16, %v5, %v27
lxv %vs60, 0(%r7)
addi %r7, %r7, 16
vrld %v5, %v3, %v28
lxv %vs61, 0(%r7)
addi %r7, %r7, 16
vrld %v3, %v18, %v29
lxv %vs57, 0(%r7)
addi %r7, %r7, 16
vrld %v18, %v17, %v25
lxv %vs58, 0(%r7)
addi %r7, %r7, 16
vrld %v17, %v11, %v26
lxv %vs59, 0(%r7)
addi %r7, %r7, 16
vrld %v11, %v7, %v27
lxv %vs60, 0(%r7)
addi %r7, %r7, 16
vrld %v7, %v10, %v28
vor %v10, %v30, %v30
vandc %v25, %v2, %v1
vandc %v26, %v3, %v2
vandc %v27, %v4, %v3
vxor %v2, %v2, %v27
vandc %v27, %v0, %v4
vxor %v3, %v3, %v27
vandc %v27, %v1, %v0
vxor %v4, %v4, %v27
vxor %v0, %v0, %v25
vxor %v1, %v1, %v26
vandc %v25, %v7, %v6
vandc %v26, %v8, %v7
vandc %v27, %v9, %v8
vxor %v7, %v7, %v27
vandc %v27, %v5, %v9
vxor %v8, %v8, %v27
vandc %v27, %v6, %v5
vxor %v9, %v9, %v27
vxor %v5, %v5, %v25
vxor %v6, %v6, %v26
vandc %v25, %v12, %v11
vandc %v26, %v13, %v12
vandc %v27, %v14, %v13
vxor %v12, %v12, %v27
vandc %v27, %v10, %v14
vxor %v13, %v13, %v27
vandc %v27, %v11, %v10
vxor %v14, %v14, %v27
vxor %v10, %v10, %v25
vxor %v11, %v11, %v26
vandc %v25, %v17, %v16
vandc %v26, %v18, %v17
vandc %v27, %v19, %v18
vxor %v17, %v17, %v27
vandc %v27, %v15, %v19
vxor %v18, %v18, %v27
vandc %v27, %v16, %v15
vxor %v19, %v19, %v27
vxor %v15, %v15, %v25
vxor %v16, %v16, %v26
vandc %v25, %v22, %v21
vandc %v26, %v23, %v22
vandc %v27, %v24, %v23
vxor %v22, %v22, %v27
vandc %v27, %v20, %v24
vxor %v23, %v23, %v27
vandc %v27, %v21, %v20
vxor %v24, %v24, %v27
vxor %v20, %v20, %v25
vxor %v21, %v21, %v26
lxv %vs60, 0(%r5)
addi %r5, %r5, 16
vxor %v0, %v0, %v28
bdnz 1b
stxv %vs32, 0(%r3)
stxv %vs33, 16(%r3)
stxv %vs34, 32(%r3)
stxv %vs35, 48(%r3)
stxv %vs36, 64(%r3)
stxv %vs37, 80(%r3)
stxv %vs38, 96(%r3)
stxv %vs39, 112(%r3)
stxv %vs40, 128(%r3)
stxv %vs41, 144(%r3)
stxv %vs42, 160(%r3)
stxv %vs43, 176(%r3)
stxv %vs44, 192(%r3)
stxv %vs45, 208(%r3)
stxv %vs46, 224(%r3)
stxv %vs47, 240(%r3)
stxv %vs48, 256(%r3)
stxv %vs49, 272(%r3)
stxv %vs50, 288(%r3)
stxv %vs51, 304(%r3)
stxv %vs52, 320(%r3)
stxv %vs53, 336(%r3)
stxv %vs54, 352(%r3)
stxv %vs55, 368(%r3)
stxv %vs56, 384(%r3)
lxv %vs52, -192(%r1)
lxv %vs53, -176(%r1)
lxv %vs54, -160(%r1)
lxv %vs55, -144(%r1)
lxv %vs56, -128(%r1)
lxv %vs57, -112(%r1)
lxv %vs58, -96(%r1)
lxv %vs59, -80(%r1)
lxv %vs60, -64(%r1)
lxv %vs61, -48(%r1)
lxv %vs62, -32(%r1)
lxv %vs63, -16(%r1)
blr"#
    )
}

/// # Safety
/// `state` holds two interleaved states (50 u64s, 16-byte aligned).
pub unsafe fn x2chain(state: *mut u64) {
    unsafe { vg_proto_keccak_x2chain(state, CONSTSCHAIN.0.as_ptr()) }
}

#[repr(C, align(16))]
pub struct Consts34f(pub [u64; 96]);
pub static CONSTS34F: Consts34f = Consts34f([
    0x1,
    0x1,
    0x2c,
    0x2c,
    0x14,
    0x14,
    0x3d,
    0x3d,
    0x27,
    0x27,
    0x12,
    0x12,
    0x3e,
    0x3e,
    0x2b,
    0x2b,
    0x19,
    0x19,
    0x8,
    0x8,
    0x38,
    0x38,
    0x29,
    0x29,
    0x1b,
    0x1b,
    0xe,
    0xe,
    0x2,
    0x2,
    0x37,
    0x37,
    0x2d,
    0x2d,
    0x24,
    0x24,
    0x1c,
    0x1c,
    0x15,
    0x15,
    0xf,
    0xf,
    0xa,
    0xa,
    0x6,
    0x6,
    0x3,
    0x3,
    0x1,
    0x1,
    0x8082,
    0x8082,
    0x800000000000808a,
    0x800000000000808a,
    0x8000000080008000,
    0x8000000080008000,
    0x808b,
    0x808b,
    0x80000001,
    0x80000001,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008009,
    0x8000000000008009,
    0x8a,
    0x8a,
    0x88,
    0x88,
    0x80008009,
    0x80008009,
    0x8000000a,
    0x8000000a,
    0x8000808b,
    0x8000808b,
    0x800000000000008b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000008002,
    0x8000000000000080,
    0x8000000000000080,
    0x800a,
    0x800a,
    0x800000008000000a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008080,
    0x8000000000008080,
    0x80000001,
    0x80000001,
    0x8000000080008008,
    0x8000000080008008,
]);

#[unsafe(naked)]
pub unsafe extern "C" fn vg_proto_keccak_x2_34f(
    state: *mut u64,
    consts: *const u64,
    rc: *const u64,
) {
    core::arch::naked_asm!(
        r#"stdu %r1, -400(%r1)
std %r14, 48(%r1)
std %r15, 56(%r1)
std %r16, 64(%r1)
std %r17, 72(%r1)
std %r18, 80(%r1)
std %r19, 88(%r1)
std %r20, 96(%r1)
std %r21, 104(%r1)
std %r22, 112(%r1)
std %r23, 120(%r1)
std %r24, 128(%r1)
std %r25, 136(%r1)
std %r26, 144(%r1)
std %r27, 152(%r1)
std %r28, 160(%r1)
std %r29, 168(%r1)
std %r30, 176(%r1)
std %r31, 184(%r1)
li %r7, 0
li %r8, 16
li %r9, 32
li %r10, 48
li %r11, 64
li %r12, 80
li %r14, 96
li %r15, 112
li %r16, 128
li %r17, 144
li %r18, 160
li %r19, 176
li %r20, 192
li %r21, 208
li %r22, 224
li %r23, 240
li %r24, 256
li %r25, 272
li %r26, 288
li %r27, 304
li %r28, 320
li %r29, 336
li %r30, 352
li %r31, 368
lxv %vs0, 0(%r3)
lxv %vs32, 16(%r3)
lxv %vs33, 32(%r3)
lxv %vs34, 48(%r3)
lxv %vs35, 64(%r3)
lxv %vs36, 80(%r3)
lxv %vs37, 96(%r3)
lxv %vs38, 112(%r3)
lxv %vs39, 128(%r3)
lxv %vs40, 144(%r3)
lxv %vs41, 160(%r3)
lxv %vs42, 176(%r3)
lxv %vs43, 192(%r3)
lxv %vs1, 208(%r3)
lxv %vs2, 224(%r3)
lxv %vs3, 240(%r3)
lxv %vs4, 256(%r3)
lxv %vs5, 272(%r3)
lxv %vs6, 288(%r3)
lxv %vs7, 304(%r3)
lxv %vs8, 320(%r3)
lxv %vs9, 336(%r3)
lxv %vs10, 352(%r3)
lxv %vs11, 368(%r3)
lxv %vs12, 384(%r3)
li %r6, 12
1:
xxlxor %vs44, %vs0, %vs36
xxlxor %vs44, %vs44, %vs41
xxlxor %vs44, %vs44, %vs3
xxlxor %vs44, %vs44, %vs8
xxlxor %vs45, %vs32, %vs37
xxlxor %vs45, %vs45, %vs42
xxlxor %vs45, %vs45, %vs4
xxlxor %vs45, %vs45, %vs9
xxlxor %vs46, %vs33, %vs38
xxlxor %vs46, %vs46, %vs43
xxlxor %vs46, %vs46, %vs5
xxlxor %vs46, %vs46, %vs10
xxlxor %vs47, %vs34, %vs39
xxlxor %vs47, %vs47, %vs1
xxlxor %vs47, %vs47, %vs6
xxlxor %vs47, %vs47, %vs11
xxlxor %vs48, %vs35, %vs40
xxlxor %vs48, %vs48, %vs2
xxlxor %vs48, %vs48, %vs7
xxlxor %vs48, %vs48, %vs12
vspltisw %v19, 1
vrld %v17, %v16, %v19
xxlxor %vs49, %vs49, %vs46
vrld %v14, %v14, %v19
xxlxor %vs46, %vs46, %vs44
vrld %v12, %v12, %v19
xxlxor %vs44, %vs44, %vs47
vrld %v15, %v15, %v19
xxlxor %vs47, %vs47, %vs45
vrld %v13, %v13, %v19
xxlxor %vs45, %vs45, %vs48
xxlxor %vs0, %vs0, %vs45
lxvd2x %vs51, %r4, %r7
xxlxor %vs48, %vs32, %vs46
vrld %v16, %v16, %v19
lxvd2x %vs51, %r4, %r8
xxlxor %vs50, %vs37, %vs46
vrld %v0, %v18, %v19
lxvd2x %vs51, %r4, %r9
xxlxor %vs50, %vs40, %vs44
vrld %v5, %v18, %v19
lxvd2x %vs51, %r4, %r10
xxlxor %vs50, %vs10, %vs47
vrld %v8, %v18, %v19
lxvd2x %vs51, %r4, %r11
xxlxor %vs50, %vs2, %vs44
vrld %v18, %v18, %v19
xxlor %vs10, %vs50, %vs50
lxvd2x %vs51, %r4, %r12
xxlxor %vs50, %vs8, %vs45
vrld %v18, %v18, %v19
xxlor %vs2, %vs50, %vs50
lxvd2x %vs51, %r4, %r14
xxlxor %vs50, %vs33, %vs47
vrld %v18, %v18, %v19
xxlor %vs8, %vs50, %vs50
lxvd2x %vs51, %r4, %r15
xxlxor %vs50, %vs43, %vs47
vrld %v1, %v18, %v19
lxvd2x %vs51, %r4, %r16
xxlxor %vs50, %vs1, %vs49
vrld %v11, %v18, %v19
lxvd2x %vs51, %r4, %r17
xxlxor %vs50, %vs7, %vs44
vrld %v18, %v18, %v19
xxlor %vs1, %vs50, %vs50
lxvd2x %vs51, %r4, %r18
xxlxor %vs50, %vs11, %vs49
vrld %v18, %v18, %v19
xxlor %vs7, %vs50, %vs50
lxvd2x %vs51, %r4, %r19
xxlxor %vs50, %vs3, %vs45
vrld %v18, %v18, %v19
xxlor %vs11, %vs50, %vs50
lxvd2x %vs51, %r4, %r20
xxlxor %vs50, %vs35, %vs44
vrld %v18, %v18, %v19
xxlor %vs3, %vs50, %vs50
lxvd2x %vs51, %r4, %r21
xxlxor %vs50, %vs12, %vs44
vrld %v3, %v18, %v19
lxvd2x %vs51, %r4, %r22
xxlxor %vs50, %vs9, %vs46
vrld %v18, %v18, %v19
xxlor %vs12, %vs50, %vs50
lxvd2x %vs51, %r4, %r23
xxlxor %vs50, %vs39, %vs49
vrld %v18, %v18, %v19
xxlor %vs9, %vs50, %vs50
lxvd2x %vs51, %r4, %r24
xxlxor %vs50, %vs4, %vs46
vrld %v7, %v18, %v19
lxvd2x %vs51, %r4, %r25
xxlxor %vs50, %vs36, %vs45
vrld %v18, %v18, %v19
xxlor %vs4, %vs50, %vs50
lxvd2x %vs51, %r4, %r26
xxlxor %vs50, %vs34, %vs49
vrld %v4, %v18, %v19
lxvd2x %vs51, %r4, %r27
xxlxor %vs50, %vs6, %vs49
vrld %v2, %v18, %v19
lxvd2x %vs51, %r4, %r28
xxlxor %vs50, %vs5, %vs47
vrld %v18, %v18, %v19
xxlor %vs6, %vs50, %vs50
lxvd2x %vs51, %r4, %r29
xxlxor %vs50, %vs42, %vs46
vrld %v18, %v18, %v19
xxlor %vs5, %vs50, %vs50
lxvd2x %vs51, %r4, %r30
xxlxor %vs50, %vs38, %vs47
vrld %v10, %v18, %v19
lxvd2x %vs51, %r4, %r31
xxlxor %vs50, %vs41, %vs45
vrld %v6, %v18, %v19
xxlor %vs41, %vs48, %vs48
xxlandc %vs45, %vs33, %vs32
xxlandc %vs46, %vs34, %vs33
xxlandc %vs47, %vs35, %vs34
xxlxor %vs33, %vs33, %vs47
xxlandc %vs47, %vs0, %vs35
xxlxor %vs34, %vs34, %vs47
xxlandc %vs47, %vs32, %vs0
xxlxor %vs35, %vs35, %vs47
xxlxor %vs0, %vs0, %vs45
xxlxor %vs32, %vs32, %vs46
xxlandc %vs45, %vs38, %vs37
xxlandc %vs46, %vs39, %vs38
xxlandc %vs47, %vs40, %vs39
xxlxor %vs38, %vs38, %vs47
xxlandc %vs47, %vs36, %vs40
xxlxor %vs39, %vs39, %vs47
xxlandc %vs47, %vs37, %vs36
xxlxor %vs40, %vs40, %vs47
xxlxor %vs36, %vs36, %vs45
xxlxor %vs37, %vs37, %vs46
xxlandc %vs45, %vs43, %vs42
xxlandc %vs46, %vs1, %vs43
xxlandc %vs47, %vs2, %vs1
xxlxor %vs43, %vs43, %vs47
xxlandc %vs47, %vs41, %vs2
xxlxor %vs1, %vs1, %vs47
xxlandc %vs47, %vs42, %vs41
xxlxor %vs2, %vs2, %vs47
xxlxor %vs41, %vs41, %vs45
xxlxor %vs42, %vs42, %vs46
xxlandc %vs45, %vs5, %vs4
xxlandc %vs46, %vs6, %vs5
xxlandc %vs47, %vs7, %vs6
xxlxor %vs5, %vs5, %vs47
xxlandc %vs47, %vs3, %vs7
xxlxor %vs6, %vs6, %vs47
xxlandc %vs47, %vs4, %vs3
xxlxor %vs7, %vs7, %vs47
xxlxor %vs3, %vs3, %vs45
xxlxor %vs4, %vs4, %vs46
xxlandc %vs45, %vs10, %vs9
xxlandc %vs46, %vs11, %vs10
xxlandc %vs47, %vs12, %vs11
xxlxor %vs10, %vs10, %vs47
xxlandc %vs47, %vs8, %vs12
xxlxor %vs11, %vs11, %vs47
xxlandc %vs47, %vs9, %vs8
xxlxor %vs12, %vs12, %vs47
xxlxor %vs8, %vs8, %vs45
xxlxor %vs9, %vs9, %vs46
lxvd2x %vs48, %r5, %r7
addi %r5, %r5, 16
xxlxor %vs0, %vs0, %vs48
xxlxor %vs44, %vs0, %vs36
xxlxor %vs44, %vs44, %vs41
xxlxor %vs44, %vs44, %vs3
xxlxor %vs44, %vs44, %vs8
xxlxor %vs45, %vs32, %vs37
xxlxor %vs45, %vs45, %vs42
xxlxor %vs45, %vs45, %vs4
xxlxor %vs45, %vs45, %vs9
xxlxor %vs46, %vs33, %vs38
xxlxor %vs46, %vs46, %vs43
xxlxor %vs46, %vs46, %vs5
xxlxor %vs46, %vs46, %vs10
xxlxor %vs47, %vs34, %vs39
xxlxor %vs47, %vs47, %vs1
xxlxor %vs47, %vs47, %vs6
xxlxor %vs47, %vs47, %vs11
xxlxor %vs48, %vs35, %vs40
xxlxor %vs48, %vs48, %vs2
xxlxor %vs48, %vs48, %vs7
xxlxor %vs48, %vs48, %vs12
vspltisw %v19, 1
vrld %v17, %v16, %v19
xxlxor %vs49, %vs49, %vs46
vrld %v14, %v14, %v19
xxlxor %vs46, %vs46, %vs44
vrld %v12, %v12, %v19
xxlxor %vs44, %vs44, %vs47
vrld %v15, %v15, %v19
xxlxor %vs47, %vs47, %vs45
vrld %v13, %v13, %v19
xxlxor %vs45, %vs45, %vs48
xxlxor %vs0, %vs0, %vs45
lxvd2x %vs51, %r4, %r7
xxlxor %vs48, %vs32, %vs46
vrld %v16, %v16, %v19
lxvd2x %vs51, %r4, %r8
xxlxor %vs50, %vs37, %vs46
vrld %v0, %v18, %v19
lxvd2x %vs51, %r4, %r9
xxlxor %vs50, %vs40, %vs44
vrld %v5, %v18, %v19
lxvd2x %vs51, %r4, %r10
xxlxor %vs50, %vs10, %vs47
vrld %v8, %v18, %v19
lxvd2x %vs51, %r4, %r11
xxlxor %vs50, %vs2, %vs44
vrld %v18, %v18, %v19
xxlor %vs10, %vs50, %vs50
lxvd2x %vs51, %r4, %r12
xxlxor %vs50, %vs8, %vs45
vrld %v18, %v18, %v19
xxlor %vs2, %vs50, %vs50
lxvd2x %vs51, %r4, %r14
xxlxor %vs50, %vs33, %vs47
vrld %v18, %v18, %v19
xxlor %vs8, %vs50, %vs50
lxvd2x %vs51, %r4, %r15
xxlxor %vs50, %vs43, %vs47
vrld %v1, %v18, %v19
lxvd2x %vs51, %r4, %r16
xxlxor %vs50, %vs1, %vs49
vrld %v11, %v18, %v19
lxvd2x %vs51, %r4, %r17
xxlxor %vs50, %vs7, %vs44
vrld %v18, %v18, %v19
xxlor %vs1, %vs50, %vs50
lxvd2x %vs51, %r4, %r18
xxlxor %vs50, %vs11, %vs49
vrld %v18, %v18, %v19
xxlor %vs7, %vs50, %vs50
lxvd2x %vs51, %r4, %r19
xxlxor %vs50, %vs3, %vs45
vrld %v18, %v18, %v19
xxlor %vs11, %vs50, %vs50
lxvd2x %vs51, %r4, %r20
xxlxor %vs50, %vs35, %vs44
vrld %v18, %v18, %v19
xxlor %vs3, %vs50, %vs50
lxvd2x %vs51, %r4, %r21
xxlxor %vs50, %vs12, %vs44
vrld %v3, %v18, %v19
lxvd2x %vs51, %r4, %r22
xxlxor %vs50, %vs9, %vs46
vrld %v18, %v18, %v19
xxlor %vs12, %vs50, %vs50
lxvd2x %vs51, %r4, %r23
xxlxor %vs50, %vs39, %vs49
vrld %v18, %v18, %v19
xxlor %vs9, %vs50, %vs50
lxvd2x %vs51, %r4, %r24
xxlxor %vs50, %vs4, %vs46
vrld %v7, %v18, %v19
lxvd2x %vs51, %r4, %r25
xxlxor %vs50, %vs36, %vs45
vrld %v18, %v18, %v19
xxlor %vs4, %vs50, %vs50
lxvd2x %vs51, %r4, %r26
xxlxor %vs50, %vs34, %vs49
vrld %v4, %v18, %v19
lxvd2x %vs51, %r4, %r27
xxlxor %vs50, %vs6, %vs49
vrld %v2, %v18, %v19
lxvd2x %vs51, %r4, %r28
xxlxor %vs50, %vs5, %vs47
vrld %v18, %v18, %v19
xxlor %vs6, %vs50, %vs50
lxvd2x %vs51, %r4, %r29
xxlxor %vs50, %vs42, %vs46
vrld %v18, %v18, %v19
xxlor %vs5, %vs50, %vs50
lxvd2x %vs51, %r4, %r30
xxlxor %vs50, %vs38, %vs47
vrld %v10, %v18, %v19
lxvd2x %vs51, %r4, %r31
xxlxor %vs50, %vs41, %vs45
vrld %v6, %v18, %v19
xxlor %vs41, %vs48, %vs48
xxlandc %vs45, %vs33, %vs32
xxlandc %vs46, %vs34, %vs33
xxlandc %vs47, %vs35, %vs34
xxlxor %vs33, %vs33, %vs47
xxlandc %vs47, %vs0, %vs35
xxlxor %vs34, %vs34, %vs47
xxlandc %vs47, %vs32, %vs0
xxlxor %vs35, %vs35, %vs47
xxlxor %vs0, %vs0, %vs45
xxlxor %vs32, %vs32, %vs46
xxlandc %vs45, %vs38, %vs37
xxlandc %vs46, %vs39, %vs38
xxlandc %vs47, %vs40, %vs39
xxlxor %vs38, %vs38, %vs47
xxlandc %vs47, %vs36, %vs40
xxlxor %vs39, %vs39, %vs47
xxlandc %vs47, %vs37, %vs36
xxlxor %vs40, %vs40, %vs47
xxlxor %vs36, %vs36, %vs45
xxlxor %vs37, %vs37, %vs46
xxlandc %vs45, %vs43, %vs42
xxlandc %vs46, %vs1, %vs43
xxlandc %vs47, %vs2, %vs1
xxlxor %vs43, %vs43, %vs47
xxlandc %vs47, %vs41, %vs2
xxlxor %vs1, %vs1, %vs47
xxlandc %vs47, %vs42, %vs41
xxlxor %vs2, %vs2, %vs47
xxlxor %vs41, %vs41, %vs45
xxlxor %vs42, %vs42, %vs46
xxlandc %vs45, %vs5, %vs4
xxlandc %vs46, %vs6, %vs5
xxlandc %vs47, %vs7, %vs6
xxlxor %vs5, %vs5, %vs47
xxlandc %vs47, %vs3, %vs7
xxlxor %vs6, %vs6, %vs47
xxlandc %vs47, %vs4, %vs3
xxlxor %vs7, %vs7, %vs47
xxlxor %vs3, %vs3, %vs45
xxlxor %vs4, %vs4, %vs46
xxlandc %vs45, %vs10, %vs9
xxlandc %vs46, %vs11, %vs10
xxlandc %vs47, %vs12, %vs11
xxlxor %vs10, %vs10, %vs47
xxlandc %vs47, %vs8, %vs12
xxlxor %vs11, %vs11, %vs47
xxlandc %vs47, %vs9, %vs8
xxlxor %vs12, %vs12, %vs47
xxlxor %vs8, %vs8, %vs45
xxlxor %vs9, %vs9, %vs46
lxvd2x %vs48, %r5, %r7
addi %r5, %r5, 16
xxlxor %vs0, %vs0, %vs48
addi %r6, %r6, -1
cmpldi %r6, 0
bne 1b
stxv %vs0, 0(%r3)
stxv %vs32, 16(%r3)
stxv %vs33, 32(%r3)
stxv %vs34, 48(%r3)
stxv %vs35, 64(%r3)
stxv %vs36, 80(%r3)
stxv %vs37, 96(%r3)
stxv %vs38, 112(%r3)
stxv %vs39, 128(%r3)
stxv %vs40, 144(%r3)
stxv %vs41, 160(%r3)
stxv %vs42, 176(%r3)
stxv %vs43, 192(%r3)
stxv %vs1, 208(%r3)
stxv %vs2, 224(%r3)
stxv %vs3, 240(%r3)
stxv %vs4, 256(%r3)
stxv %vs5, 272(%r3)
stxv %vs6, 288(%r3)
stxv %vs7, 304(%r3)
stxv %vs8, 320(%r3)
stxv %vs9, 336(%r3)
stxv %vs10, 352(%r3)
stxv %vs11, 368(%r3)
stxv %vs12, 384(%r3)
ld %r14, 48(%r1)
ld %r15, 56(%r1)
ld %r16, 64(%r1)
ld %r17, 72(%r1)
ld %r18, 80(%r1)
ld %r19, 88(%r1)
ld %r20, 96(%r1)
ld %r21, 104(%r1)
ld %r22, 112(%r1)
ld %r23, 120(%r1)
ld %r24, 128(%r1)
ld %r25, 136(%r1)
ld %r26, 144(%r1)
ld %r27, 152(%r1)
ld %r28, 160(%r1)
ld %r29, 168(%r1)
ld %r30, 176(%r1)
ld %r31, 184(%r1)
addi %r1, %r1, 400
blr"#
    )
}

/// # Safety
/// `state` holds two interleaved states (50 u64s, 16-byte aligned).
pub unsafe fn x2_34f(state: *mut u64) {
    unsafe { vg_proto_keccak_x2_34f(state, CONSTS34F.0.as_ptr(), CONSTS34F.0.as_ptr().add(48)) }
}

#[repr(C, align(16))]
pub struct Consts34m(pub [u64; 96]);
pub static CONSTS34M: Consts34m = Consts34m([
    0x1,
    0x1,
    0x2c,
    0x2c,
    0x14,
    0x14,
    0x3d,
    0x3d,
    0x27,
    0x27,
    0x12,
    0x12,
    0x3e,
    0x3e,
    0x2b,
    0x2b,
    0x19,
    0x19,
    0x8,
    0x8,
    0x38,
    0x38,
    0x29,
    0x29,
    0x1b,
    0x1b,
    0xe,
    0xe,
    0x2,
    0x2,
    0x37,
    0x37,
    0x2d,
    0x2d,
    0x24,
    0x24,
    0x1c,
    0x1c,
    0x15,
    0x15,
    0xf,
    0xf,
    0xa,
    0xa,
    0x6,
    0x6,
    0x3,
    0x3,
    0x1,
    0x1,
    0x8082,
    0x8082,
    0x800000000000808a,
    0x800000000000808a,
    0x8000000080008000,
    0x8000000080008000,
    0x808b,
    0x808b,
    0x80000001,
    0x80000001,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008009,
    0x8000000000008009,
    0x8a,
    0x8a,
    0x88,
    0x88,
    0x80008009,
    0x80008009,
    0x8000000a,
    0x8000000a,
    0x8000808b,
    0x8000808b,
    0x800000000000008b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000008002,
    0x8000000000000080,
    0x8000000000000080,
    0x800a,
    0x800a,
    0x800000008000000a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000080008081,
    0x8000000000008080,
    0x8000000000008080,
    0x80000001,
    0x80000001,
    0x8000000080008008,
    0x8000000080008008,
]);

#[unsafe(naked)]
pub unsafe extern "C" fn vg_proto_keccak_x2_34m(
    state: *mut u64,
    consts: *const u64,
    rc: *const u64,
) {
    core::arch::naked_asm!(
        r#"stdu %r1, -400(%r1)
std %r14, 48(%r1)
std %r15, 56(%r1)
std %r16, 64(%r1)
std %r17, 72(%r1)
std %r18, 80(%r1)
std %r19, 88(%r1)
std %r20, 96(%r1)
std %r21, 104(%r1)
std %r22, 112(%r1)
std %r23, 120(%r1)
std %r24, 128(%r1)
std %r25, 136(%r1)
std %r26, 144(%r1)
std %r27, 152(%r1)
std %r28, 160(%r1)
std %r29, 168(%r1)
std %r30, 176(%r1)
std %r31, 184(%r1)
li %r7, 0
li %r8, 16
li %r9, 32
li %r10, 48
li %r11, 64
li %r12, 80
li %r14, 96
li %r15, 112
li %r16, 128
li %r17, 144
li %r18, 160
li %r19, 176
li %r20, 192
li %r21, 208
li %r22, 224
li %r23, 240
li %r24, 256
li %r25, 272
li %r26, 288
li %r27, 304
li %r28, 320
li %r29, 336
li %r30, 352
li %r31, 368
lxv %vs0, 0(%r3)
lxv %vs32, 16(%r3)
lxv %vs33, 32(%r3)
lxv %vs34, 48(%r3)
lxv %vs35, 64(%r3)
lxv %vs36, 80(%r3)
lxv %vs37, 96(%r3)
lxv %vs38, 112(%r3)
lxv %vs39, 128(%r3)
lxv %vs40, 144(%r3)
lxv %vs41, 160(%r3)
lxv %vs42, 176(%r3)
lxv %vs43, 192(%r3)
lxv %vs1, 208(%r3)
lxv %vs2, 224(%r3)
lxv %vs3, 240(%r3)
lxv %vs4, 256(%r3)
lxv %vs5, 272(%r3)
lxv %vs6, 288(%r3)
lxv %vs7, 304(%r3)
lxv %vs8, 320(%r3)
lxv %vs9, 336(%r3)
lxv %vs10, 352(%r3)
lxv %vs11, 368(%r3)
lxv %vs12, 384(%r3)
li %r6, 12
1:
xxlxor %vs44, %vs0, %vs36
vxor %v12, %v12, %v9
xxlxor %vs44, %vs44, %vs3
xxlxor %vs44, %vs44, %vs8
vxor %v13, %v0, %v5
vxor %v13, %v13, %v10
xxlxor %vs45, %vs45, %vs4
xxlxor %vs45, %vs45, %vs9
vxor %v14, %v1, %v6
vxor %v14, %v14, %v11
xxlxor %vs46, %vs46, %vs5
xxlxor %vs46, %vs46, %vs10
vxor %v15, %v2, %v7
xxlxor %vs47, %vs47, %vs1
xxlxor %vs47, %vs47, %vs6
xxlxor %vs47, %vs47, %vs11
vxor %v16, %v3, %v8
xxlxor %vs48, %vs48, %vs2
xxlxor %vs48, %vs48, %vs7
xxlxor %vs48, %vs48, %vs12
vspltisw %v19, 1
vrld %v17, %v16, %v19
vxor %v17, %v17, %v14
vrld %v14, %v14, %v19
vxor %v14, %v14, %v12
vrld %v12, %v12, %v19
vxor %v12, %v12, %v15
vrld %v15, %v15, %v19
vxor %v15, %v15, %v13
vrld %v13, %v13, %v19
vxor %v13, %v13, %v16
xxlxor %vs0, %vs0, %vs45
lxvd2x %vs51, %r4, %r7
vxor %v16, %v0, %v14
vrld %v16, %v16, %v19
lxvd2x %vs51, %r4, %r8
vxor %v18, %v5, %v14
vrld %v0, %v18, %v19
lxvd2x %vs51, %r4, %r9
vxor %v18, %v8, %v12
vrld %v5, %v18, %v19
lxvd2x %vs51, %r4, %r10
xxlxor %vs50, %vs10, %vs47
vrld %v8, %v18, %v19
lxvd2x %vs51, %r4, %r11
xxlxor %vs50, %vs2, %vs44
vrld %v18, %v18, %v19
xxlor %vs10, %vs50, %vs50
lxvd2x %vs51, %r4, %r12
xxlxor %vs50, %vs8, %vs45
vrld %v18, %v18, %v19
xxlor %vs2, %vs50, %vs50
lxvd2x %vs51, %r4, %r14
vxor %v18, %v1, %v15
vrld %v18, %v18, %v19
xxlor %vs8, %vs50, %vs50
lxvd2x %vs51, %r4, %r15
vxor %v18, %v11, %v15
vrld %v1, %v18, %v19
lxvd2x %vs51, %r4, %r16
xxlxor %vs50, %vs1, %vs49
vrld %v11, %v18, %v19
lxvd2x %vs51, %r4, %r17
xxlxor %vs50, %vs7, %vs44
vrld %v18, %v18, %v19
xxlor %vs1, %vs50, %vs50
lxvd2x %vs51, %r4, %r18
xxlxor %vs50, %vs11, %vs49
vrld %v18, %v18, %v19
xxlor %vs7, %vs50, %vs50
lxvd2x %vs51, %r4, %r19
xxlxor %vs50, %vs3, %vs45
vrld %v18, %v18, %v19
xxlor %vs11, %vs50, %vs50
lxvd2x %vs51, %r4, %r20
vxor %v18, %v3, %v12
vrld %v18, %v18, %v19
xxlor %vs3, %vs50, %vs50
lxvd2x %vs51, %r4, %r21
xxlxor %vs50, %vs12, %vs44
vrld %v3, %v18, %v19
lxvd2x %vs51, %r4, %r22
xxlxor %vs50, %vs9, %vs46
vrld %v18, %v18, %v19
xxlor %vs12, %vs50, %vs50
lxvd2x %vs51, %r4, %r23
vxor %v18, %v7, %v17
vrld %v18, %v18, %v19
xxlor %vs9, %vs50, %vs50
lxvd2x %vs51, %r4, %r24
xxlxor %vs50, %vs4, %vs46
vrld %v7, %v18, %v19
lxvd2x %vs51, %r4, %r25
vxor %v18, %v4, %v13
vrld %v18, %v18, %v19
xxlor %vs4, %vs50, %vs50
lxvd2x %vs51, %r4, %r26
vxor %v18, %v2, %v17
vrld %v4, %v18, %v19
lxvd2x %vs51, %r4, %r27
xxlxor %vs50, %vs6, %vs49
vrld %v2, %v18, %v19
lxvd2x %vs51, %r4, %r28
xxlxor %vs50, %vs5, %vs47
vrld %v18, %v18, %v19
xxlor %vs6, %vs50, %vs50
lxvd2x %vs51, %r4, %r29
vxor %v18, %v10, %v14
vrld %v18, %v18, %v19
xxlor %vs5, %vs50, %vs50
lxvd2x %vs51, %r4, %r30
vxor %v18, %v6, %v15
vrld %v10, %v18, %v19
lxvd2x %vs51, %r4, %r31
vxor %v18, %v9, %v13
vrld %v6, %v18, %v19
vor %v9, %v16, %v16
vandc %v13, %v1, %v0
vandc %v14, %v2, %v1
vandc %v15, %v3, %v2
vxor %v1, %v1, %v15
xxlandc %vs47, %vs0, %vs35
vxor %v2, %v2, %v15
xxlandc %vs47, %vs32, %vs0
vxor %v3, %v3, %v15
xxlxor %vs0, %vs0, %vs45
vxor %v0, %v0, %v14
vandc %v13, %v6, %v5
vandc %v14, %v7, %v6
vandc %v15, %v8, %v7
vxor %v6, %v6, %v15
vandc %v15, %v4, %v8
vxor %v7, %v7, %v15
vandc %v15, %v5, %v4
vxor %v8, %v8, %v15
vxor %v4, %v4, %v13
vxor %v5, %v5, %v14
vandc %v13, %v11, %v10
xxlandc %vs46, %vs1, %vs43
xxlandc %vs47, %vs2, %vs1
vxor %v11, %v11, %v15
xxlandc %vs47, %vs41, %vs2
xxlxor %vs1, %vs1, %vs47
vandc %v15, %v10, %v9
xxlxor %vs2, %vs2, %vs47
vxor %v9, %v9, %v13
vxor %v10, %v10, %v14
xxlandc %vs45, %vs5, %vs4
xxlandc %vs46, %vs6, %vs5
xxlandc %vs47, %vs7, %vs6
xxlxor %vs5, %vs5, %vs47
xxlandc %vs47, %vs3, %vs7
xxlxor %vs6, %vs6, %vs47
xxlandc %vs47, %vs4, %vs3
xxlxor %vs7, %vs7, %vs47
xxlxor %vs3, %vs3, %vs45
xxlxor %vs4, %vs4, %vs46
xxlandc %vs45, %vs10, %vs9
xxlandc %vs46, %vs11, %vs10
xxlandc %vs47, %vs12, %vs11
xxlxor %vs10, %vs10, %vs47
xxlandc %vs47, %vs8, %vs12
xxlxor %vs11, %vs11, %vs47
xxlandc %vs47, %vs9, %vs8
xxlxor %vs12, %vs12, %vs47
xxlxor %vs8, %vs8, %vs45
xxlxor %vs9, %vs9, %vs46
lxvd2x %vs48, %r5, %r7
addi %r5, %r5, 16
xxlxor %vs0, %vs0, %vs48
xxlxor %vs44, %vs0, %vs36
vxor %v12, %v12, %v9
xxlxor %vs44, %vs44, %vs3
xxlxor %vs44, %vs44, %vs8
vxor %v13, %v0, %v5
vxor %v13, %v13, %v10
xxlxor %vs45, %vs45, %vs4
xxlxor %vs45, %vs45, %vs9
vxor %v14, %v1, %v6
vxor %v14, %v14, %v11
xxlxor %vs46, %vs46, %vs5
xxlxor %vs46, %vs46, %vs10
vxor %v15, %v2, %v7
xxlxor %vs47, %vs47, %vs1
xxlxor %vs47, %vs47, %vs6
xxlxor %vs47, %vs47, %vs11
vxor %v16, %v3, %v8
xxlxor %vs48, %vs48, %vs2
xxlxor %vs48, %vs48, %vs7
xxlxor %vs48, %vs48, %vs12
vspltisw %v19, 1
vrld %v17, %v16, %v19
vxor %v17, %v17, %v14
vrld %v14, %v14, %v19
vxor %v14, %v14, %v12
vrld %v12, %v12, %v19
vxor %v12, %v12, %v15
vrld %v15, %v15, %v19
vxor %v15, %v15, %v13
vrld %v13, %v13, %v19
vxor %v13, %v13, %v16
xxlxor %vs0, %vs0, %vs45
lxvd2x %vs51, %r4, %r7
vxor %v16, %v0, %v14
vrld %v16, %v16, %v19
lxvd2x %vs51, %r4, %r8
vxor %v18, %v5, %v14
vrld %v0, %v18, %v19
lxvd2x %vs51, %r4, %r9
vxor %v18, %v8, %v12
vrld %v5, %v18, %v19
lxvd2x %vs51, %r4, %r10
xxlxor %vs50, %vs10, %vs47
vrld %v8, %v18, %v19
lxvd2x %vs51, %r4, %r11
xxlxor %vs50, %vs2, %vs44
vrld %v18, %v18, %v19
xxlor %vs10, %vs50, %vs50
lxvd2x %vs51, %r4, %r12
xxlxor %vs50, %vs8, %vs45
vrld %v18, %v18, %v19
xxlor %vs2, %vs50, %vs50
lxvd2x %vs51, %r4, %r14
vxor %v18, %v1, %v15
vrld %v18, %v18, %v19
xxlor %vs8, %vs50, %vs50
lxvd2x %vs51, %r4, %r15
vxor %v18, %v11, %v15
vrld %v1, %v18, %v19
lxvd2x %vs51, %r4, %r16
xxlxor %vs50, %vs1, %vs49
vrld %v11, %v18, %v19
lxvd2x %vs51, %r4, %r17
xxlxor %vs50, %vs7, %vs44
vrld %v18, %v18, %v19
xxlor %vs1, %vs50, %vs50
lxvd2x %vs51, %r4, %r18
xxlxor %vs50, %vs11, %vs49
vrld %v18, %v18, %v19
xxlor %vs7, %vs50, %vs50
lxvd2x %vs51, %r4, %r19
xxlxor %vs50, %vs3, %vs45
vrld %v18, %v18, %v19
xxlor %vs11, %vs50, %vs50
lxvd2x %vs51, %r4, %r20
vxor %v18, %v3, %v12
vrld %v18, %v18, %v19
xxlor %vs3, %vs50, %vs50
lxvd2x %vs51, %r4, %r21
xxlxor %vs50, %vs12, %vs44
vrld %v3, %v18, %v19
lxvd2x %vs51, %r4, %r22
xxlxor %vs50, %vs9, %vs46
vrld %v18, %v18, %v19
xxlor %vs12, %vs50, %vs50
lxvd2x %vs51, %r4, %r23
vxor %v18, %v7, %v17
vrld %v18, %v18, %v19
xxlor %vs9, %vs50, %vs50
lxvd2x %vs51, %r4, %r24
xxlxor %vs50, %vs4, %vs46
vrld %v7, %v18, %v19
lxvd2x %vs51, %r4, %r25
vxor %v18, %v4, %v13
vrld %v18, %v18, %v19
xxlor %vs4, %vs50, %vs50
lxvd2x %vs51, %r4, %r26
vxor %v18, %v2, %v17
vrld %v4, %v18, %v19
lxvd2x %vs51, %r4, %r27
xxlxor %vs50, %vs6, %vs49
vrld %v2, %v18, %v19
lxvd2x %vs51, %r4, %r28
xxlxor %vs50, %vs5, %vs47
vrld %v18, %v18, %v19
xxlor %vs6, %vs50, %vs50
lxvd2x %vs51, %r4, %r29
vxor %v18, %v10, %v14
vrld %v18, %v18, %v19
xxlor %vs5, %vs50, %vs50
lxvd2x %vs51, %r4, %r30
vxor %v18, %v6, %v15
vrld %v10, %v18, %v19
lxvd2x %vs51, %r4, %r31
vxor %v18, %v9, %v13
vrld %v6, %v18, %v19
vor %v9, %v16, %v16
vandc %v13, %v1, %v0
vandc %v14, %v2, %v1
vandc %v15, %v3, %v2
vxor %v1, %v1, %v15
xxlandc %vs47, %vs0, %vs35
vxor %v2, %v2, %v15
xxlandc %vs47, %vs32, %vs0
vxor %v3, %v3, %v15
xxlxor %vs0, %vs0, %vs45
vxor %v0, %v0, %v14
vandc %v13, %v6, %v5
vandc %v14, %v7, %v6
vandc %v15, %v8, %v7
vxor %v6, %v6, %v15
vandc %v15, %v4, %v8
vxor %v7, %v7, %v15
vandc %v15, %v5, %v4
vxor %v8, %v8, %v15
vxor %v4, %v4, %v13
vxor %v5, %v5, %v14
vandc %v13, %v11, %v10
xxlandc %vs46, %vs1, %vs43
xxlandc %vs47, %vs2, %vs1
vxor %v11, %v11, %v15
xxlandc %vs47, %vs41, %vs2
xxlxor %vs1, %vs1, %vs47
vandc %v15, %v10, %v9
xxlxor %vs2, %vs2, %vs47
vxor %v9, %v9, %v13
vxor %v10, %v10, %v14
xxlandc %vs45, %vs5, %vs4
xxlandc %vs46, %vs6, %vs5
xxlandc %vs47, %vs7, %vs6
xxlxor %vs5, %vs5, %vs47
xxlandc %vs47, %vs3, %vs7
xxlxor %vs6, %vs6, %vs47
xxlandc %vs47, %vs4, %vs3
xxlxor %vs7, %vs7, %vs47
xxlxor %vs3, %vs3, %vs45
xxlxor %vs4, %vs4, %vs46
xxlandc %vs45, %vs10, %vs9
xxlandc %vs46, %vs11, %vs10
xxlandc %vs47, %vs12, %vs11
xxlxor %vs10, %vs10, %vs47
xxlandc %vs47, %vs8, %vs12
xxlxor %vs11, %vs11, %vs47
xxlandc %vs47, %vs9, %vs8
xxlxor %vs12, %vs12, %vs47
xxlxor %vs8, %vs8, %vs45
xxlxor %vs9, %vs9, %vs46
lxvd2x %vs48, %r5, %r7
addi %r5, %r5, 16
xxlxor %vs0, %vs0, %vs48
addi %r6, %r6, -1
cmpldi %r6, 0
bne 1b
stxv %vs0, 0(%r3)
stxv %vs32, 16(%r3)
stxv %vs33, 32(%r3)
stxv %vs34, 48(%r3)
stxv %vs35, 64(%r3)
stxv %vs36, 80(%r3)
stxv %vs37, 96(%r3)
stxv %vs38, 112(%r3)
stxv %vs39, 128(%r3)
stxv %vs40, 144(%r3)
stxv %vs41, 160(%r3)
stxv %vs42, 176(%r3)
stxv %vs43, 192(%r3)
stxv %vs1, 208(%r3)
stxv %vs2, 224(%r3)
stxv %vs3, 240(%r3)
stxv %vs4, 256(%r3)
stxv %vs5, 272(%r3)
stxv %vs6, 288(%r3)
stxv %vs7, 304(%r3)
stxv %vs8, 320(%r3)
stxv %vs9, 336(%r3)
stxv %vs10, 352(%r3)
stxv %vs11, 368(%r3)
stxv %vs12, 384(%r3)
ld %r14, 48(%r1)
ld %r15, 56(%r1)
ld %r16, 64(%r1)
ld %r17, 72(%r1)
ld %r18, 80(%r1)
ld %r19, 88(%r1)
ld %r20, 96(%r1)
ld %r21, 104(%r1)
ld %r22, 112(%r1)
ld %r23, 120(%r1)
ld %r24, 128(%r1)
ld %r25, 136(%r1)
ld %r26, 144(%r1)
ld %r27, 152(%r1)
ld %r28, 160(%r1)
ld %r29, 168(%r1)
ld %r30, 176(%r1)
ld %r31, 184(%r1)
addi %r1, %r1, 400
blr"#
    )
}

/// # Safety
/// `state` holds two interleaved states (50 u64s, 16-byte aligned).
pub unsafe fn x2_34m(state: *mut u64) {
    unsafe { vg_proto_keccak_x2_34m(state, CONSTS34M.0.as_ptr(), CONSTS34M.0.as_ptr().add(48)) }
}
