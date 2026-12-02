module
public import VerifiedGarbage.Impl.AesGcm.X86_64
public import VerifiedGarbage.Impl.Scrub.X86_64

/-!
# AES-GCM streaming on x86-64: the text, clearing registers by path

`vg_aes_gcm_stream_encrypt_prepared` and `_decrypt_prepared` of the
variants whose callees never touch the stack (`_aesni_pclmul`,
`_vaes_vpclmul`) leave secrets on the stack only in `T`, the padded
additional data, and in registers. So that they need not clear the stack or
all the registers on every return, this is `streamText` with two changes:

* the additional data is padded in the streaming state's keystream block
  (`r14 + 64`), which holds nothing before the first text (`firstFlushS`),
  rather than in `T` on the stack;
* every call (of `vg_aes_ctr32`, `vg_ghash` and the whole blocks) is
  followed by `clrAfter v`, which zeroes the vector registers (at the
  level `v`) and the caller-saved general-purpose registers but `rax`,
  in the branch that made it, after the last use of what it left there.

The code is written as `streamTextS` over callees whose code ends in
`clrAfter v` (`Callees.wrapC`), which `hoist` then moves out of each call to
just after it: the same instructions run in the same order (the clearing
touches neither memory nor the stack pointer), and the callees keep their
own code and names. `streamText`, which SM4-GCM also uses, is unchanged.

The baseline `vg_ghash` and `vg_aes_ctr32` write secrets in their working
space on the stack. Over them, the streaming functions call copies that zero
it before they return (`Fn.wipeR`, `wipeX`), and whole-blocks functions that
zero the working space they give them (`Fn.wipeS`).
-/

@[expose] public section
