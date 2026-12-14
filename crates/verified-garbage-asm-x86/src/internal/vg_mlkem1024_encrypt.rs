// Hand-edited prototype (bench branch only): not generated, not proven.
//! The ML-KEM-1024 K-PKE.Encrypt core shared by encaps, encaps_h and decaps bodies.
#![allow(dead_code)]

/// Prototype internal function: the `encrypt` core of `Impl/MlKem/X86/Encrypt.lean`, called with `esi` = scratch.
#[unsafe(naked)]
pub(crate) unsafe extern "C" fn vg_mlkem1024_encrypt() {
    core::arch::naked_asm!(
        r#".base64 "uAAAAAC4AAAAALgAAAAAuAAAAAC4AAAAALgAAAAAuAAAAAC4AAAAALgAAAAAicC4AQAAAImGyDcAALgAAAAAiIZQPgAAifKBwgA0AAC4AAAAALkyAAAA"
24:
.base64 "iQKDwgSD6QE="
jne 24b
.base64 "ifAFADQAALmIAAAAugAAAACJ84HDMD4AAL0hAAAAifeBx8g0AABXVVNSUVA="
call {vg_keccak_absorb_scratch}
.base64 "WFhYWFhYifAFADQAALmIAAAAuiEAAAC7HwAAAIn3gcfINAAAV1NSUVA="
call {vg_keccak_pad_scratch}
.base64 "WFhYWFiJ8AUANAAAuYgAAAC6AAAAAInzgcNINwAAvYAAAACJ94HHyDQAAFdVU1JRUA=="
call {vg_keccak_squeeze_scratch}
.base64 "WFhYWFhYifAFSDcAAInxg8EAUVA="
call {vg_mlkem_cbd2}
.base64 "WFiJ8IPAAInxgcEAKAAAUVA="
call {vg_mlkem_ntt}
.base64 "WFi4AQAAAIiGUD4AAInygcIANAAAuAAAAAC5MgAAAA=="
25:
.base64 "iQKDwgSD6QE="
jne 25b
.base64 "ifAFADQAALmIAAAAugAAAACJ84HDMD4AAL0hAAAAifeBx8g0AABXVVNSUVA="
call {vg_keccak_absorb_scratch}
.base64 "WFhYWFhYifAFADQAALmIAAAAuiEAAAC7HwAAAIn3gcfINAAAV1NSUVA="
call {vg_keccak_pad_scratch}
.base64 "WFhYWFiJ8AUANAAAuYgAAAC6AAAAAInzgcNINwAAvYAAAACJ94HHyDQAAFdVU1JRUA=="
call {vg_keccak_squeeze_scratch}
.base64 "WFhYWFhYifAFSDcAAInxgcEABAAAUVA="
call {vg_mlkem_cbd2}
.base64 "WFiJ8AUABAAAifGBwQAoAABRUA=="
call {vg_mlkem_ntt}
.base64 "WFi4AgAAAIiGUD4AAInygcIANAAAuAAAAAC5MgAAAA=="
26:
.base64 "iQKDwgSD6QE="
jne 26b
.base64 "ifAFADQAALmIAAAAugAAAACJ84HDMD4AAL0hAAAAifeBx8g0AABXVVNSUVA="
call {vg_keccak_absorb_scratch}
.base64 "WFhYWFhYifAFADQAALmIAAAAuiEAAAC7HwAAAIn3gcfINAAAV1NSUVA="
call {vg_keccak_pad_scratch}
.base64 "WFhYWFiJ8AUANAAAuYgAAAC6AAAAAInzgcNINwAAvYAAAACJ94HHyDQAAFdVU1JRUA=="
call {vg_keccak_squeeze_scratch}
.base64 "WFhYWFhYifAFSDcAAInxgcEACAAAUVA="
call {vg_mlkem_cbd2}
.base64 "WFiJ8AUACAAAifGBwQAoAABRUA=="
call {vg_mlkem_ntt}
.base64 "WFi4AwAAAIiGUD4AAInygcIANAAAuAAAAAC5MgAAAA=="
27:
.base64 "iQKDwgSD6QE="
jne 27b
.base64 "ifAFADQAALmIAAAAugAAAACJ84HDMD4AAL0hAAAAifeBx8g0AABXVVNSUVA="
call {vg_keccak_absorb_scratch}
.base64 "WFhYWFhYifAFADQAALmIAAAAuiEAAAC7HwAAAIn3gcfINAAAV1NSUVA="
call {vg_keccak_pad_scratch}
.base64 "WFhYWFiJ8AUANAAAuYgAAAC6AAAAAInzgcNINwAAvYAAAACJ94HHyDQAAFdVU1JRUA=="
call {vg_keccak_squeeze_scratch}
.base64 "WFhYWFhYifAFSDcAAInxgcEADAAAUVA="
call {vg_mlkem_cbd2}
.base64 "WFiJ8AUADAAAifGBwQAoAABRUA=="
call {vg_mlkem_ntt}
.base64 "WFi4AAAAAIiG7D0AALgAAAAAiIbtPQAAifAFzD0AAInxgcEAGAAAifKBwgAsAABSUVA="
call {vg_mlkem_sample_ntt}
.base64 "WVlZugAAAAApwouOyDcAACHBiY7INwAAifeBxwAYAAC5AAEAAA=="
28:
.base64 "iwch0IkHg8cEg+kB"
jne 28b
.base64 "ifAFABQAAInxgcEAGAAAifKDwgCJ94HHACgAAFdSUVA="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWLgAAAAAiIbsPQAAuAEAAACIhu09AACJ8AXMPQAAifGBwQAYAACJ8oHCACwAAFJRUA=="
call {vg_mlkem_sample_ntt}
.base64 "WVlZugAAAAApwouOyDcAACHBiY7INwAAifeBxwAYAAC5AAEAAA=="
29:
.base64 "iwch0IkHg8cEg+kB"
jne 29b
.base64 "ifAFABwAAInxgcEAGAAAifKBwgAEAACJ94HHACgAAFdSUVA="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWInwBQAUAACJ8YHBABwAAFFQ"
call {vg_mlkem_add}
.base64 "WFi4AAAAAIiG7D0AALgCAAAAiIbtPQAAifAFzD0AAInxgcEAGAAAifKBwgAsAABSUVA="
call {vg_mlkem_sample_ntt}
.base64 "WVlZugAAAAApwouOyDcAACHBiY7INwAAifeBxwAYAAC5AAEAAA=="
210:
.base64 "iwch0IkHg8cEg+kB"
jne 210b
.base64 "ifAFABwAAInxgcEAGAAAifKBwgAIAACJ94HHACgAAFdSUVA="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWInwBQAUAACJ8YHBABwAAFFQ"
call {vg_mlkem_add}
.base64 "WFi4AAAAAIiG7D0AALgDAAAAiIbtPQAAifAFzD0AAInxgcEAGAAAifKBwgAsAABSUVA="
call {vg_mlkem_sample_ntt}
.base64 "WVlZugAAAAApwouOyDcAACHBiY7INwAAifeBxwAYAAC5AAEAAA=="
211:
.base64 "iwch0IkHg8cEg+kB"
jne 211b
.base64 "ifAFABwAAInxgcEAGAAAifKBwgAMAACJ94HHACgAAFdSUVA="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWInwBQAUAACJ8YHBABwAAFFQ"
call {vg_mlkem_add}
.base64 "WFiJ8AUAFAAAifGBwQAoAABRUA=="
call {vg_mlkem_inv_ntt}
.base64 "WFi4BAAAAIiGUD4AAInygcIANAAAuAAAAAC5MgAAAA=="
212:
.base64 "iQKDwgSD6QE="
jne 212b
.base64 "ifAFADQAALmIAAAAugAAAACJ84HDMD4AAL0hAAAAifeBx8g0AABXVVNSUVA="
call {vg_keccak_absorb_scratch}
.base64 "WFhYWFhYifAFADQAALmIAAAAuiEAAAC7HwAAAIn3gcfINAAAV1NSUVA="
call {vg_keccak_pad_scratch}
.base64 "WFhYWFiJ8AUANAAAuYgAAAC6AAAAAInzgcNINwAAvYAAAACJ94HHyDQAAFdVU1JRUA=="
call {vg_keccak_squeeze_scratch}
.base64 "WFhYWFhYifAFSDcAAInxgcEAEAAAUVA="
call {vg_mlkem_cbd2}
.base64 "WFiJ8AUAFAAAifGBwQAQAABRUA=="
call {vg_mlkem_add}
.base64 "WFiJ8AUAFAAAuQsAAACJ8oHCVD4AAL9gAQAAV1JRUA=="
call {vg_mlkem1024_compress_encode}
.base64 "WFhYWLgBAAAAiIbsPQAAuAAAAACIhu09AACJ8AXMPQAAifGBwQAYAACJ8oHCACwAAFJRUA=="
call {vg_mlkem_sample_ntt}
.base64 "WVlZugAAAAApwouOyDcAACHBiY7INwAAifeBxwAYAAC5AAEAAA=="
213:
.base64 "iwch0IkHg8cEg+kB"
jne 213b
.base64 "ifAFABQAAInxgcEAGAAAifKDwgCJ94HHACgAAFdSUVA="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWLgBAAAAiIbsPQAAuAEAAACIhu09AACJ8AXMPQAAifGBwQAYAACJ8oHCACwAAFJRUA=="
call {vg_mlkem_sample_ntt}
.base64 "WVlZugAAAAApwouOyDcAACHBiY7INwAAifeBxwAYAAC5AAEAAA=="
214:
.base64 "iwch0IkHg8cEg+kB"
jne 214b
.base64 "ifAFABwAAInxgcEAGAAAifKBwgAEAACJ94HHACgAAFdSUVA="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWInwBQAUAACJ8YHBABwAAFFQ"
call {vg_mlkem_add}
.base64 "WFi4AQAAAIiG7D0AALgCAAAAiIbtPQAAifAFzD0AAInxgcEAGAAAifKBwgAsAABSUVA="
call {vg_mlkem_sample_ntt}
.base64 "WVlZugAAAAApwouOyDcAACHBiY7INwAAifeBxwAYAAC5AAEAAA=="
215:
.base64 "iwch0IkHg8cEg+kB"
jne 215b
.base64 "ifAFABwAAInxgcEAGAAAifKBwgAIAACJ94HHACgAAFdSUVA="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWInwBQAUAACJ8YHBABwAAFFQ"
call {vg_mlkem_add}
.base64 "WFi4AQAAAIiG7D0AALgDAAAAiIbtPQAAifAFzD0AAInxgcEAGAAAifKBwgAsAABSUVA="
call {vg_mlkem_sample_ntt}
.base64 "WVlZugAAAAApwouOyDcAACHBiY7INwAAifeBxwAYAAC5AAEAAA=="
216:
.base64 "iwch0IkHg8cEg+kB"
jne 216b
.base64 "ifAFABwAAInxgcEAGAAAifKBwgAMAACJ94HHACgAAFdSUVA="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWInwBQAUAACJ8YHBABwAAFFQ"
call {vg_mlkem_add}
.base64 "WFiJ8AUAFAAAifGBwQAoAABRUA=="
call {vg_mlkem_inv_ntt}
.base64 "WFi4BQAAAIiGUD4AAInygcIANAAAuAAAAAC5MgAAAA=="
217:
.base64 "iQKDwgSD6QE="
jne 217b
.base64 "ifAFADQAALmIAAAAugAAAACJ84HDMD4AAL0hAAAAifeBx8g0AABXVVNSUVA="
call {vg_keccak_absorb_scratch}
.base64 "WFhYWFhYifAFADQAALmIAAAAuiEAAAC7HwAAAIn3gcfINAAAV1NSUVA="
call {vg_keccak_pad_scratch}
.base64 "WFhYWFiJ8AUANAAAuYgAAAC6AAAAAInzgcNINwAAvYAAAACJ94HHyDQAAFdVU1JRUA=="
call {vg_keccak_squeeze_scratch}
.base64 "WFhYWFhYifAFSDcAAInxgcEAEAAAUVA="
call {vg_mlkem_cbd2}
.base64 "WFiJ8AUAFAAAifGBwQAQAABRUA=="
call {vg_mlkem_add}
.base64 "WFiJ8AUAFAAAuQsAAACJ8oHCtD8AAL9gAQAAV1JRUA=="
call {vg_mlkem1024_compress_encode}
.base64 "WFhYWLgCAAAAiIbsPQAAuAAAAACIhu09AACJ8AXMPQAAifGBwQAYAACJ8oHCACwAAFJRUA=="
call {vg_mlkem_sample_ntt}
.base64 "WVlZugAAAAApwouOyDcAACHBiY7INwAAifeBxwAYAAC5AAEAAA=="
218:
.base64 "iwch0IkHg8cEg+kB"
jne 218b
.base64 "ifAFABQAAInxgcEAGAAAifKDwgCJ94HHACgAAFdSUVA="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWLgCAAAAiIbsPQAAuAEAAACIhu09AACJ8AXMPQAAifGBwQAYAACJ8oHCACwAAFJRUA=="
call {vg_mlkem_sample_ntt}
.base64 "WVlZugAAAAApwouOyDcAACHBiY7INwAAifeBxwAYAAC5AAEAAA=="
219:
.base64 "iwch0IkHg8cEg+kB"
jne 219b
.base64 "ifAFABwAAInxgcEAGAAAifKBwgAEAACJ94HHACgAAFdSUVA="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWInwBQAUAACJ8YHBABwAAFFQ"
call {vg_mlkem_add}
.base64 "WFi4AgAAAIiG7D0AALgCAAAAiIbtPQAAifAFzD0AAInxgcEAGAAAifKBwgAsAABSUVA="
call {vg_mlkem_sample_ntt}
.base64 "WVlZugAAAAApwouOyDcAACHBiY7INwAAifeBxwAYAAC5AAEAAA=="
220:
.base64 "iwch0IkHg8cEg+kB"
jne 220b
.base64 "ifAFABwAAInxgcEAGAAAifKBwgAIAACJ94HHACgAAFdSUVA="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWInwBQAUAACJ8YHBABwAAFFQ"
call {vg_mlkem_add}
.base64 "WFi4AgAAAIiG7D0AALgDAAAAiIbtPQAAifAFzD0AAInxgcEAGAAAifKBwgAsAABSUVA="
call {vg_mlkem_sample_ntt}
.base64 "WVlZugAAAAApwouOyDcAACHBiY7INwAAifeBxwAYAAC5AAEAAA=="
221:
.base64 "iwch0IkHg8cEg+kB"
jne 221b
.base64 "ifAFABwAAInxgcEAGAAAifKBwgAMAACJ94HHACgAAFdSUVA="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWInwBQAUAACJ8YHBABwAAFFQ"
call {vg_mlkem_add}
.base64 "WFiJ8AUAFAAAifGBwQAoAABRUA=="
call {vg_mlkem_inv_ntt}
.base64 "WFi4BgAAAIiGUD4AAInygcIANAAAuAAAAAC5MgAAAA=="
222:
.base64 "iQKDwgSD6QE="
jne 222b
.base64 "ifAFADQAALmIAAAAugAAAACJ84HDMD4AAL0hAAAAifeBx8g0AABXVVNSUVA="
call {vg_keccak_absorb_scratch}
.base64 "WFhYWFhYifAFADQAALmIAAAAuiEAAAC7HwAAAIn3gcfINAAAV1NSUVA="
call {vg_keccak_pad_scratch}
.base64 "WFhYWFiJ8AUANAAAuYgAAAC6AAAAAInzgcNINwAAvYAAAACJ94HHyDQAAFdVU1JRUA=="
call {vg_keccak_squeeze_scratch}
.base64 "WFhYWFhYifAFSDcAAInxgcEAEAAAUVA="
call {vg_mlkem_cbd2}
.base64 "WFiJ8AUAFAAAifGBwQAQAABRUA=="
call {vg_mlkem_add}
.base64 "WFiJ8AUAFAAAuQsAAACJ8oHCFEEAAL9gAQAAV1JRUA=="
call {vg_mlkem1024_compress_encode}
.base64 "WFhYWLgDAAAAiIbsPQAAuAAAAACIhu09AACJ8AXMPQAAifGBwQAYAACJ8oHCACwAAFJRUA=="
call {vg_mlkem_sample_ntt}
.base64 "WVlZugAAAAApwouOyDcAACHBiY7INwAAifeBxwAYAAC5AAEAAA=="
223:
.base64 "iwch0IkHg8cEg+kB"
jne 223b
.base64 "ifAFABQAAInxgcEAGAAAifKDwgCJ94HHACgAAFdSUVA="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWLgDAAAAiIbsPQAAuAEAAACIhu09AACJ8AXMPQAAifGBwQAYAACJ8oHCACwAAFJRUA=="
call {vg_mlkem_sample_ntt}
.base64 "WVlZugAAAAApwouOyDcAACHBiY7INwAAifeBxwAYAAC5AAEAAA=="
224:
.base64 "iwch0IkHg8cEg+kB"
jne 224b
.base64 "ifAFABwAAInxgcEAGAAAifKBwgAEAACJ94HHACgAAFdSUVA="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWInwBQAUAACJ8YHBABwAAFFQ"
call {vg_mlkem_add}
.base64 "WFi4AwAAAIiG7D0AALgCAAAAiIbtPQAAifAFzD0AAInxgcEAGAAAifKBwgAsAABSUVA="
call {vg_mlkem_sample_ntt}
.base64 "WVlZugAAAAApwouOyDcAACHBiY7INwAAifeBxwAYAAC5AAEAAA=="
225:
.base64 "iwch0IkHg8cEg+kB"
jne 225b
.base64 "ifAFABwAAInxgcEAGAAAifKBwgAIAACJ94HHACgAAFdSUVA="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWInwBQAUAACJ8YHBABwAAFFQ"
call {vg_mlkem_add}
.base64 "WFi4AwAAAIiG7D0AALgDAAAAiIbtPQAAifAFzD0AAInxgcEAGAAAifKBwgAsAABSUVA="
call {vg_mlkem_sample_ntt}
.base64 "WVlZugAAAAApwouOyDcAACHBiY7INwAAifeBxwAYAAC5AAEAAA=="
226:
.base64 "iwch0IkHg8cEg+kB"
jne 226b
.base64 "ifAFABwAAInxgcEAGAAAifKBwgAMAACJ94HHACgAAFdSUVA="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWInwBQAUAACJ8YHBABwAAFFQ"
call {vg_mlkem_add}
.base64 "WFiJ8AUAFAAAifGBwQAoAABRUA=="
call {vg_mlkem_inv_ntt}
.base64 "WFi4BwAAAIiGUD4AAInygcIANAAAuAAAAAC5MgAAAA=="
227:
.base64 "iQKDwgSD6QE="
jne 227b
.base64 "ifAFADQAALmIAAAAugAAAACJ84HDMD4AAL0hAAAAifeBx8g0AABXVVNSUVA="
call {vg_keccak_absorb_scratch}
.base64 "WFhYWFhYifAFADQAALmIAAAAuiEAAAC7HwAAAIn3gcfINAAAV1NSUVA="
call {vg_keccak_pad_scratch}
.base64 "WFhYWFiJ8AUANAAAuYgAAAC6AAAAAInzgcNINwAAvYAAAACJ94HHyDQAAFdVU1JRUA=="
call {vg_keccak_squeeze_scratch}
.base64 "WFhYWFhYifAFSDcAAInxgcEAEAAAUVA="
call {vg_mlkem_cbd2}
.base64 "WFiJ8AUAFAAAifGBwQAQAABRUA=="
call {vg_mlkem_add}
.base64 "WFiJ8AUAFAAAuQsAAACJ8oHCdEIAAL9gAQAAV1JRUA=="
call {vg_mlkem1024_compress_encode}
.base64 "WFhYWInwBcw3AACJ8YHBACAAAFFQ"
call {vg_mlkem_decode12}
.base64 "WFiJ8AUAFAAAifGBwQAgAACJ8oPCAIn3gccAKAAAV1JRUA=="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWInwBUw5AACJ8YHBACAAAFFQ"
call {vg_mlkem_decode12}
.base64 "WFiJ8AUAHAAAifGBwQAgAACJ8oHCAAQAAIn3gccAKAAAV1JRUA=="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWInwBQAUAACJ8YHBABwAAFFQ"
call {vg_mlkem_add}
.base64 "WFiJ8AXMOgAAifGBwQAgAABRUA=="
call {vg_mlkem_decode12}
.base64 "WFiJ8AUAHAAAifGBwQAgAACJ8oHCAAgAAIn3gccAKAAAV1JRUA=="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWInwBQAUAACJ8YHBABwAAFFQ"
call {vg_mlkem_add}
.base64 "WFiJ8AVMPAAAifGBwQAgAABRUA=="
call {vg_mlkem_decode12}
.base64 "WFiJ8AUAHAAAifGBwQAgAACJ8oHCAAwAAIn3gccAKAAAV1JRUA=="
call {vg_mlkem_multiply_ntts}
.base64 "WFhYWInwBQAUAACJ8YHBABwAAFFQ"
call {vg_mlkem_add}
.base64 "WFiJ8AUAFAAAifGBwQAoAABRUA=="
call {vg_mlkem_inv_ntt}
.base64 "WFi4CAAAAIiGUD4AAInygcIANAAAuAAAAAC5MgAAAA=="
228:
.base64 "iQKDwgSD6QE="
jne 228b
.base64 "ifAFADQAALmIAAAAugAAAACJ84HDMD4AAL0hAAAAifeBx8g0AABXVVNSUVA="
call {vg_keccak_absorb_scratch}
.base64 "WFhYWFhYifAFADQAALmIAAAAuiEAAAC7HwAAAIn3gcfINAAAV1NSUVA="
call {vg_keccak_pad_scratch}
.base64 "WFhYWFiJ8AUANAAAuYgAAAC6AAAAAInzgcNINwAAvYAAAACJ94HHyDQAAFdVU1JRUA=="
call {vg_keccak_squeeze_scratch}
.base64 "WFhYWFhYifAFSDcAAInxgcEAEAAAUVA="
call {vg_mlkem_cbd2}
.base64 "WFiJ8AUAFAAAifGBwQAQAABRUA=="
call {vg_mlkem_add}
.base64 "WFiJ8AXwPQAAuSAAAAC6AQAAAIn3gccAJAAAV1JRUA=="
call {vg_mlkem_decode_decompress}
.base64 "WFhYWInwBQAUAACJ8YHBACQAAFFQ"
call {vg_mlkem_add}
.base64 "WFiJ8AUAFAAAuQUAAACJ8oHC1EMAAL+gAAAAV1JRUA=="
call {vg_mlkem1024_compress_encode}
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
        vg_mlkem1024_compress_encode = sym crate::mlkem1024::vg_mlkem1024_compress_encode::vg_mlkem1024_compress_encode,
        vg_mlkem_decode12 = sym crate::mlkem1024::vg_mlkem_decode12::vg_mlkem_decode12,
        vg_mlkem_decode_decompress = sym crate::mlkem1024::vg_mlkem_decode_decompress::vg_mlkem_decode_decompress,
    )
}
