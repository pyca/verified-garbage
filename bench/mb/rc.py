RCS=[]
def _rc():
    R=1
    def bit():
        nonlocal R
        b=R&1; R=(R<<1)^((R>>7)*0x171); return b
    for _ in range(24):
        v=0
        for j in range(7):
            if bit(): v|=1<<((1<<j)-1)
        RCS.append(v)
_rc()
