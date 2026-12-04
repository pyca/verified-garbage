import gzip,re,subprocess,sys
mac=sys.platform=='darwin'
def fix(t):
    if not mac: return t
    t=re.sub(r'adrp (x\d+), (\w+)',r'adrp \1, _\2@PAGE',t)
    t=re.sub(r':lo12:(\w+)',r'_\1@PAGEOFF',t)
    t=re.sub(r'\bbl (\w+)',r'bl _\1',t)
    t=re.sub(r'\.globl (\w+)',r'.globl _\1',t)
    t=re.sub(r'(?m)^([on][gv]\d\d_\w+):',r'_\1:',t)
    t=re.sub(r'\.([LTD])([on][gv]\d\d_\d+)',r'L\1\2',t)
    t=t.replace('.arch armv8.2-a+sha3','').replace('.section .note.GNU-stack,"",@progbits','').replace('.section .rodata','.const')
    return t
open('s.s','w').write(fix(gzip.open('s.s.gz','rt').read()))
open('tab2.s','w').write(fix(open('tab.s').read()))
subprocess.run('cc -O2 -march=armv8.2-a+sha3 t.c s.s tab2.s -o y && ./y 300',shell=True)
