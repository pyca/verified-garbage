"""Interval check of mul4n / sqr4n alone for a box of inputs: python3 leaf.py <lo_log2> <hi_log2> (x, y limbs in (-2^lo, 2^hi))"""
import sys, math; sys.path.insert(0,'/tmp/claude-0/s/046297993360/scratchpad/agent-avx2alt-scratch'); import iv
lo, hi = float(sys.argv[1]), float(sys.argv[2]); L = -int(2**lo) + 1; H = int(2**hi) - 1
K = {0: [2**48-1], 32: [2**24-1], 160: [2**62], 192: [2**46], 256: [0x10000ffffffff0], 288: [0xffffffffffff0], 320: [0xfffefffffffe0]}
for name in ('vg_p384_mul4n_avx2', 'vg_p384_sqr4n_avx2'):
    iv.viol.clear(); st = iv.St()
    for o, (v,) in K.items():
        for k in range(4): st.m[iv.KC + o + 8 * k] = (v, v)
    for i in range(8):
        st.y[i] = [(L, H)] * 4
        for k in range(4): st.m[992 + 32 * i + 8 * k] = (L, H)
    r = iv.M({}, iv.point_model).run(iv.clean(f'spec/{name}.s'), st, name)
    out = (min(r.y[i][k][0] for i in range(8) for k in range(4)), max(r.y[i][k][1] for i in range(8) for k in range(4)))
    print(name, f'inputs (-2^{lo}, 2^{hi}): violations {len(iv.viol)}', 'outputs', [hex(out[0]), hex(out[1])], sorted(set(k for k, _ in iv.viol))[:3])
