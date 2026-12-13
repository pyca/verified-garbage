import sys, math; sys.path.insert(0,'/tmp/claude-0/s/046297993360/scratchpad/agent-avx2alt-scratch'); import iv
d=sys.argv[1]; V6='/tmp/claude-0/s/046297993360/scratchpad/agent-avx2alt-scratch/v6'
F={}
F['vg_p384_hcomb4_step_avx2']=iv.clean(f'{d}/vg_p384_hcomb4_step_avx2.s'); F["vg_p384_hcomb4_steptail_avx2"]=iv.clean(f"{d}/vg_p384_hcomb4_steptail_avx2.s") if __import__("os").path.exists(f"{d}/vg_p384_hcomb4_steptail_avx2.s") else []
F['vg_p384_hcomb4_dbl2_avx2']=iv.clean(f'{V6}/vg_p384_hcomb4_dbl2_avx2.s')
F['vg_p384_mul4n_avx2']=iv.clean(sys.argv[2]); F['vg_p384_sqr4n_avx2']=iv.clean(f'{d}/vg_p384_sqr4n_avx2.s')
mb=iv.clean(f'{d}/vg_p384_mul_base_avx2_noadx.s')
cnt={}
orig=iv.M.run
def run(self,L,st,where):
    if where.startswith('vg_p384_'): cnt[where]=cnt.get(where,0)+1
    return orig(self,L,st,where)
iv.M.run=run
st0=iv.St()
mm=iv.M(F, iv.point_model); st=mm.run(mb, st0, 'mb')
def b(v): return (('-' if v[0]<0 else '')+str(round(math.log2(abs(v[0])+1),1)), round(math.log2(v[1]+1),1))
for (k, wh), v in sorted(iv.viol.items(), key=lambda x: str(x)): print(k, wh[:140], b(v))
print('violations', len(iv.viol)); print(cnt)
