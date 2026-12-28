import sys,re
s=open(sys.argv[1]).read()
for n in (5,10):
    t=s.replace('Ltimes521_window:\n\tsub x0, x0, #160\n\tmov x1, #5\n','Ltimes521_window:\n\tsub x0, x0, #160\n\tmov x1, #%d\n'%n)
    assert n==5 or t!=s
    t=t.replace('\nLfastp521_core_mul_a64_v2:','\n\t.globl theirs%d\ntheirs%d:\nLfastp521_core_mul_a64_v2:'%(n,n))
    t=re.sub(r'\bfastp_run',lambda m:'fr%d_run'%n,t); t=re.sub(r'\bfastp_text',lambda m:'ft%d_text'%n,t)
    open('/tmp/theirs%d.S'%n,'w').write(t)
