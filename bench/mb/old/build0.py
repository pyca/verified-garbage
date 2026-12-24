def lfsr():
    r=1
    def bit():
        nonlocal r
        b=r&1; r=(r<<1)^(0x171 if r&0x80 else 0); return b
    out=[]
    for i in range(24):
        v=0
        for j in range(7):
            if bit(): v|=1<<((1<<j)-1)
        out.append(v)
    return out
