//! bench/ only: the prototype P-384 inversion (`proto-x86/inv28.c`), compiled by GCC, in place of the Fermat ladders.
core::arch::global_asm!(include_str!("../../../proto-x86/inv28.s"), options(att_syntax));
unsafe extern "C" {
    pub fn vg_proto_inv_p384_p(ws: *mut u32);
    pub fn vg_proto_inv_p384_n(ws: *mut u32);
}
