// Hand-edited prototype (bench branch only): not generated, not proven.
//! The ML-KEM-768 K-PKE.Encrypt core shared by encaps, encaps_h and decaps bodies.
#![allow(dead_code)]

/// Prototype internal function: the `encrypt` core of `Impl/MlKem/X86/Encrypt.lean`, called with `esi` = scratch.
#[unsafe(naked)]
pub(crate) unsafe extern "C" fn vg_mlkem768_encrypt() {
    core::arch::naked_asm!(
        r#".base64 "uAAAAAC4AAAAALgAAAAAuAAAAAC4AAAAALgAAAAAuAAAAAC4AAAAALgAAAAAuAAAAAC4AAAAAInAuAEAAACJhsgzAAC4AAAAAIiG0DgAAInygcIAMAAAuAAAAAC5MgAAAA=="
24:
.base64 "iQKDwgSD6QE="
jne 24b
.base64 "ifAFADAAALmIAAAAugAAAACJ84HDsDgAAL0hAAAAifeBx8gwAABXVVNSUVA="
call {vg_keccak_absorb_scratch}
.base64 "WFhYWFhYifAFADAAALmIAAAAuiEAAAC7HwAAAIn3gcfIMAAAV1NSUVA="
call {vg_keccak_pad_scratch}
.base64 "WFhYWFiJ8AUAMAAAuYgAAAC6AAAAAInzgcNIMwAAvYAAAACJ94HHyDAAAFdVU1JRUA=="
call {vg_keccak_squeeze_scratch}
.base64 "WFhYWFhYifAFSDMAAInxg8EAUVA="
call {vg_mlkem_cbd2}
.base64 "WFiJ8IPAAInxgcEAJAAAUVA="
call {vg_mlkem_ntt}
.base64 "WFi4AQAAAIiG0DgAAInygcIAMAAAuAAAAAC5MgAAAA=="
25:
.base64 "iQKDwgSD6QE="
jne 25b
.base64 "ifAFADAAALmIAAAAugAAAACJ84HDsDgAAL0hAAAAifeBx8gwAABXVVNSUVA="
call {vg_keccak_absorb_scratch}
.base64 "WFhYWFhYifAFADAAALmIAAAAuiEAAAC7HwAAAIn3gcfIMAAAV1NSUVA="
call {vg_keccak_pad_scratch}
.base64 "WFhYWFiJ8AUAMAAAuYgAAAC6AAAAAInzgcNIMwAAvYAAAACJ94HHyDAAAFdVU1JRUA=="
call {vg_keccak_squeeze_scratch}
.base64 "WFhYWFhYifAFSDMAAInxgcEABAAAUVA="
call {vg_mlkem_cbd2}
.base64 "WFiJ8AUABAAAifGBwQAkAABRUA=="
call {vg_mlkem_ntt}
.base64 "WFi4AgAAAIiG0DgAAInygcIAMAAAuAAAAAC5MgAAAA=="
26:
.base64 "iQKDwgSD6QE="
jne 26b
.base64 "ifAFADAAALmIAAAAugAAAACJ84HDsDgAAL0hAAAAifeBx8gwAABXVVNSUVA="
call {vg_keccak_absorb_scratch}
.base64 "WFhYWFhYifAFADAAALmIAAAAuiEAAAC7HwAAAIn3gcfIMAAAV1NSUVA="
call {vg_keccak_pad_scratch}
.base64 "WFhYWFiJ8AUAMAAAuYgAAAC6AAAAAInzgcNIMwAAvYAAAACJ94HHyDAAAFdVU1JRUA=="
call {vg_keccak_squeeze_scratch}
.base64 "WFhYWFhYifAFSDMAAInxgcEACAAAUVA="
call {vg_mlkem_cbd2}
.base64 "WFiJ8AUACAAAifGBwQAkAABRUA=="
call {vg_mlkem_ntt}
.base64 "WFi4AAAAAIiGbDgAALgAAAAAiIZtOAAAifAFTDgAAInxgcEAFAAAifKBwgAoAABSUVA="
call {vg_mlkem_sample_ntt}
.base64 "WVlZugAAAAApwouOyDMAACHBiY7IMwAAifeBxwAUAAC5AAEAAA=="
27:
.base64 "iwch0IkHg8cEg+kB"
jne 27b
.base64 "ifAFABAAAInxgcEAFAAAifKDwgCJ94HHACQAAFdSUVA="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWLgAAAAAiIZsOAAAuAEAAACIhm04AACJ8AVMOAAAifGBwQAUAACJ8oHCACgAAFJRUA=="
call {vg_mlkem_sample_ntt}
.base64 "WVlZugAAAAApwouOyDMAACHBiY7IMwAAifeBxwAUAAC5AAEAAA=="
28:
.base64 "iwch0IkHg8cEg+kB"
jne 28b
.base64 "ifAFABgAAInxgcEAFAAAifKBwgAEAACJ94HHACQAAFdSUVA="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWInwBQAQAACJ8YHBABgAAFFQ"
call {vg_mlkem_add}
.base64 "WFi4AAAAAIiGbDgAALgCAAAAiIZtOAAAifAFTDgAAInxgcEAFAAAifKBwgAoAABSUVA="
call {vg_mlkem_sample_ntt}
.base64 "WVlZugAAAAApwouOyDMAACHBiY7IMwAAifeBxwAUAAC5AAEAAA=="
29:
.base64 "iwch0IkHg8cEg+kB"
jne 29b
.base64 "ifAFABgAAInxgcEAFAAAifKBwgAIAACJ94HHACQAAFdSUVA="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWInwBQAQAACJ8YHBABgAAFFQ"
call {vg_mlkem_add}
.base64 "WFiJ8AUAEAAAifGBwQAkAABRUA=="
call {vg_mlkem_inv_ntt}
.base64 "WFi4AwAAAIiG0DgAAInygcIAMAAAuAAAAAC5MgAAAA=="
210:
.base64 "iQKDwgSD6QE="
jne 210b
.base64 "ifAFADAAALmIAAAAugAAAACJ84HDsDgAAL0hAAAAifeBx8gwAABXVVNSUVA="
call {vg_keccak_absorb_scratch}
.base64 "WFhYWFhYifAFADAAALmIAAAAuiEAAAC7HwAAAIn3gcfIMAAAV1NSUVA="
call {vg_keccak_pad_scratch}
.base64 "WFhYWFiJ8AUAMAAAuYgAAAC6AAAAAInzgcNIMwAAvYAAAACJ94HHyDAAAFdVU1JRUA=="
call {vg_keccak_squeeze_scratch}
.base64 "WFhYWFhYifAFSDMAAInxgcEADAAAUVA="
call {vg_mlkem_cbd2}
.base64 "WFiJ8AUAEAAAifGBwQAMAABRUA=="
call {vg_mlkem_add}
.base64 "WFiJ8AUAEAAAuQoAAACJ8oHC1DgAAL9AAQAAV1JRUA=="
call {vg_mlkem_compress_encode}
.base64 "WFhYWLgBAAAAiIZsOAAAuAAAAACIhm04AACJ8AVMOAAAifGBwQAUAACJ8oHCACgAAFJRUA=="
call {vg_mlkem_sample_ntt}
.base64 "WVlZugAAAAApwouOyDMAACHBiY7IMwAAifeBxwAUAAC5AAEAAA=="
211:
.base64 "iwch0IkHg8cEg+kB"
jne 211b
.base64 "ifAFABAAAInxgcEAFAAAifKDwgCJ94HHACQAAFdSUVA="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWLgBAAAAiIZsOAAAuAEAAACIhm04AACJ8AVMOAAAifGBwQAUAACJ8oHCACgAAFJRUA=="
call {vg_mlkem_sample_ntt}
.base64 "WVlZugAAAAApwouOyDMAACHBiY7IMwAAifeBxwAUAAC5AAEAAA=="
212:
.base64 "iwch0IkHg8cEg+kB"
jne 212b
.base64 "ifAFABgAAInxgcEAFAAAifKBwgAEAACJ94HHACQAAFdSUVA="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWInwBQAQAACJ8YHBABgAAFFQ"
call {vg_mlkem_add}
.base64 "WFi4AQAAAIiGbDgAALgCAAAAiIZtOAAAifAFTDgAAInxgcEAFAAAifKBwgAoAABSUVA="
call {vg_mlkem_sample_ntt}
.base64 "WVlZugAAAAApwouOyDMAACHBiY7IMwAAifeBxwAUAAC5AAEAAA=="
213:
.base64 "iwch0IkHg8cEg+kB"
jne 213b
.base64 "ifAFABgAAInxgcEAFAAAifKBwgAIAACJ94HHACQAAFdSUVA="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWInwBQAQAACJ8YHBABgAAFFQ"
call {vg_mlkem_add}
.base64 "WFiJ8AUAEAAAifGBwQAkAABRUA=="
call {vg_mlkem_inv_ntt}
.base64 "WFi4BAAAAIiG0DgAAInygcIAMAAAuAAAAAC5MgAAAA=="
214:
.base64 "iQKDwgSD6QE="
jne 214b
.base64 "ifAFADAAALmIAAAAugAAAACJ84HDsDgAAL0hAAAAifeBx8gwAABXVVNSUVA="
call {vg_keccak_absorb_scratch}
.base64 "WFhYWFhYifAFADAAALmIAAAAuiEAAAC7HwAAAIn3gcfIMAAAV1NSUVA="
call {vg_keccak_pad_scratch}
.base64 "WFhYWFiJ8AUAMAAAuYgAAAC6AAAAAInzgcNIMwAAvYAAAACJ94HHyDAAAFdVU1JRUA=="
call {vg_keccak_squeeze_scratch}
.base64 "WFhYWFhYifAFSDMAAInxgcEADAAAUVA="
call {vg_mlkem_cbd2}
.base64 "WFiJ8AUAEAAAifGBwQAMAABRUA=="
call {vg_mlkem_add}
.base64 "WFiJ8AUAEAAAuQoAAACJ8oHCFDoAAL9AAQAAV1JRUA=="
call {vg_mlkem_compress_encode}
.base64 "WFhYWLgCAAAAiIZsOAAAuAAAAACIhm04AACJ8AVMOAAAifGBwQAUAACJ8oHCACgAAFJRUA=="
call {vg_mlkem_sample_ntt}
.base64 "WVlZugAAAAApwouOyDMAACHBiY7IMwAAifeBxwAUAAC5AAEAAA=="
215:
.base64 "iwch0IkHg8cEg+kB"
jne 215b
.base64 "ifAFABAAAInxgcEAFAAAifKDwgCJ94HHACQAAFdSUVA="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWLgCAAAAiIZsOAAAuAEAAACIhm04AACJ8AVMOAAAifGBwQAUAACJ8oHCACgAAFJRUA=="
call {vg_mlkem_sample_ntt}
.base64 "WVlZugAAAAApwouOyDMAACHBiY7IMwAAifeBxwAUAAC5AAEAAA=="
216:
.base64 "iwch0IkHg8cEg+kB"
jne 216b
.base64 "ifAFABgAAInxgcEAFAAAifKBwgAEAACJ94HHACQAAFdSUVA="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWInwBQAQAACJ8YHBABgAAFFQ"
call {vg_mlkem_add}
.base64 "WFi4AgAAAIiGbDgAALgCAAAAiIZtOAAAifAFTDgAAInxgcEAFAAAifKBwgAoAABSUVA="
call {vg_mlkem_sample_ntt}
.base64 "WVlZugAAAAApwouOyDMAACHBiY7IMwAAifeBxwAUAAC5AAEAAA=="
217:
.base64 "iwch0IkHg8cEg+kB"
jne 217b
.base64 "ifAFABgAAInxgcEAFAAAifKBwgAIAACJ94HHACQAAFdSUVA="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWInwBQAQAACJ8YHBABgAAFFQ"
call {vg_mlkem_add}
.base64 "WFiJ8AUAEAAAifGBwQAkAABRUA=="
call {vg_mlkem_inv_ntt}
.base64 "WFi4BQAAAIiG0DgAAInygcIAMAAAuAAAAAC5MgAAAA=="
218:
.base64 "iQKDwgSD6QE="
jne 218b
.base64 "ifAFADAAALmIAAAAugAAAACJ84HDsDgAAL0hAAAAifeBx8gwAABXVVNSUVA="
call {vg_keccak_absorb_scratch}
.base64 "WFhYWFhYifAFADAAALmIAAAAuiEAAAC7HwAAAIn3gcfIMAAAV1NSUVA="
call {vg_keccak_pad_scratch}
.base64 "WFhYWFiJ8AUAMAAAuYgAAAC6AAAAAInzgcNIMwAAvYAAAACJ94HHyDAAAFdVU1JRUA=="
call {vg_keccak_squeeze_scratch}
.base64 "WFhYWFhYifAFSDMAAInxgcEADAAAUVA="
call {vg_mlkem_cbd2}
.base64 "WFiJ8AUAEAAAifGBwQAMAABRUA=="
call {vg_mlkem_add}
.base64 "WFiJ8AUAEAAAuQoAAACJ8oHCVDsAAL9AAQAAV1JRUA=="
call {vg_mlkem_compress_encode}
.base64 "WFhYWInwBcwzAACJ8YHBABwAAFFQ"
call {vg_mlkem_decode12}
.base64 "WFiJ8AUAEAAAifGBwQAcAACJ8oPCAIn3gccAJAAAV1JRUA=="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWInwBUw1AACJ8YHBABwAAFFQ"
call {vg_mlkem_decode12}
.base64 "WFiJ8AUAGAAAifGBwQAcAACJ8oHCAAQAAIn3gccAJAAAV1JRUA=="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWInwBQAQAACJ8YHBABgAAFFQ"
call {vg_mlkem_add}
.base64 "WFiJ8AXMNgAAifGBwQAcAABRUA=="
call {vg_mlkem_decode12}
.base64 "WFiJ8AUAGAAAifGBwQAcAACJ8oHCAAgAAIn3gccAJAAAV1JRUA=="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWInwBQAQAACJ8YHBABgAAFFQ"
call {vg_mlkem_add}
.base64 "WFiJ8AUAEAAAifGBwQAkAABRUA=="
call {vg_mlkem_inv_ntt}
.base64 "WFi4BgAAAIiG0DgAAInygcIAMAAAuAAAAAC5MgAAAA=="
219:
.base64 "iQKDwgSD6QE="
jne 219b
.base64 "ifAFADAAALmIAAAAugAAAACJ84HDsDgAAL0hAAAAifeBx8gwAABXVVNSUVA="
call {vg_keccak_absorb_scratch}
.base64 "WFhYWFhYifAFADAAALmIAAAAuiEAAAC7HwAAAIn3gcfIMAAAV1NSUVA="
call {vg_keccak_pad_scratch}
.base64 "WFhYWFiJ8AUAMAAAuYgAAAC6AAAAAInzgcNIMwAAvYAAAACJ94HHyDAAAFdVU1JRUA=="
call {vg_keccak_squeeze_scratch}
.base64 "WFhYWFhYifAFSDMAAInxgcEADAAAUVA="
call {vg_mlkem_cbd2}
.base64 "WFiJ8AUAEAAAifGBwQAMAABRUA=="
call {vg_mlkem_add}
.base64 "WFiJ8AVwOAAAuSAAAAC6AQAAAIn3gccAIAAAV1JRUA=="
call {vg_mlkem_decode_decompress}
.base64 "WFhYWInwBQAQAACJ8YHBACAAAFFQ"
call {vg_mlkem_add}
.base64 "WFiJ8AUAEAAAuQQAAACJ8oHClDwAAL+AAAAAV1JRUA=="
call {vg_mlkem_compress_encode}
.base64 "WFhYWA=="
.base64 "ww=="
.p2align 6"#,
        vg_keccak_absorb_scratch = sym crate::ed448::vg_keccak_absorb_scratch::vg_keccak_absorb_scratch,
        vg_keccak_pad_scratch = sym crate::ed448::vg_keccak_pad_scratch::vg_keccak_pad_scratch,
        vg_keccak_squeeze_scratch = sym crate::ed448::vg_keccak_squeeze_scratch::vg_keccak_squeeze_scratch,
        vg_mlkem_cbd2 = sym crate::mlkem1024::vg_mlkem_cbd2::vg_mlkem_cbd2,
        vg_mlkem_ntt = sym crate::mlkem1024::vg_mlkem_ntt::vg_mlkem_ntt,
        vg_mlkem_sample_ntt = sym crate::mlkem1024::vg_mlkem_sample_ntt::vg_mlkem_sample_ntt,
        vg_mlkem_multiply_ntts = sym crate::mlkem1024::vg_mlkem_multiply_ntts::vg_mlkem_multiply_ntts,
        vg_mlkem_add = sym crate::mlkem1024::vg_mlkem_add::vg_mlkem_add,
        vg_mlkem_inv_ntt = sym crate::mlkem1024::vg_mlkem_inv_ntt::vg_mlkem_inv_ntt,
        vg_mlkem_compress_encode = sym crate::mlkem1024::vg_mlkem_compress_encode::vg_mlkem_compress_encode,
        vg_mlkem_decode12 = sym crate::mlkem1024::vg_mlkem_decode12::vg_mlkem_decode12,
        vg_mlkem_decode_decompress = sym crate::mlkem1024::vg_mlkem_decode_decompress::vg_mlkem_decode_decompress,
    )
}
