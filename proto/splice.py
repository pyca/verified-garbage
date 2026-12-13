# splice.py crate_src_file new.tmpl : replace the naked_asm! template, keep sym operands.
import sys,re
f,t=sys.argv[1],sys.argv[2]
s=open(f).read(); new=open(t).read()
a=s.index('naked_asm!(\n')+len('naked_asm!(\n')
m=re.compile(r'^        \w+ = sym ',re.M).search(s,a)
b=m.start() if m else s.index('    )\n}',a)
old=s[a:b]
syms_old=set(re.findall(r'\{(\w+)\}',old)); syms_new=set(re.findall(r'\{(\w+)\}',new))
assert syms_old==syms_new,(syms_old,syms_new)
open(f,'w').write(s[:a]+new+s[b:])
print(f, len(old),'->',len(new))
