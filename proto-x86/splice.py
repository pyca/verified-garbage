# bench/ only: replace the Fermat ladders of the x86 P-384 code (generated crate) with calls of the prototype.
import base64, re, sys
MOV_ESI_384 = bytes.fromhex("be80010000")
files = ["crates/verified-garbage-asm-x86/src/ecdh_p384.rs", "crates/verified-garbage-asm-x86/src/ec_p384.rs",
         "crates/verified-garbage-asm-x86/src/internal/vg_ecdsa_p384_sign_k.rs"]
for fn in files:
    L = open(fn).read().split("\n")
    out, i, n = [], 0, 0
    while i < len(L):
        m = re.fullmatch(r"(\d+):", L[i])
        if m and out and out[-1].startswith('.base64 "'):
            prev = base64.b64decode(out[-1][9:-1])
            j = L.index(f"jne {m.group(1)}b", i)
            body = "\n".join(L[i:j])
            if prev.endswith(MOV_ESI_384) and "vg_p384_mul_mod_" in body:
                which = "n" if "vg_p384_mul_mod_n" in body else "p"
                rest = prev[:-len(MOV_ESI_384)]
                out[-1] = '.base64 "' + base64.b64encode(rest).decode() + '"' if rest else out.pop() and None
                if out[-1] is None: out.pop()
                out += ["push edi", f"call {{vg_proto_inv_p384_{which}}}", "pop eax", "xor esi, esi"]
                i = j + 1; n += 1
                continue
        out.append(L[i]); i += 1
    s = "\n".join(out)
    used = sorted(set(re.findall(r"\{(vg_proto_inv_p384_[pn])\}", s)))
    s = re.sub(r"(\n\s+)(vg_p384_mul_mod_p = sym [^\n]*,)", lambda mm: mm.group(1) + mm.group(2) + "".join(
        f"{mm.group(1)}{u} = sym crate::proto_inv::{u}," for u in used), s, count=1)
    open(fn, "w").write(s)
    print(fn, n, used)
