import sys; n=int(sys.argv[1]); 
sys.argv=['x',str(n),'a']
src=open('test.py').read(); exec(src)
import madd; madd.addition()
def rr(at): return sum((g64(at+gen.off_right(i))>>3)<<(58*i) for i in range(9))%P
def rl(at): return rdT(at)%P
el=lambda k:(rl(madd.el(k)),rr(madd.el(k)+208))
r0=r
X_,N_,Z_,=3*x*z0*z0%P,N0,z0
xq,yq=qx,qy
a3=3*Z_*Z_%P; h=(xq*a3-X_)%P; b9=3*Z_*a3%P; c3=3*h*h%P; R_=(2*yq*b9-9*N_)%P; w3=X_*c3%P; Zc=6*Z_*h%P; e=c3*h%P; Xs=(R_*R_-4*e-8*w3)%P; q=N_*e%P; T_=(4*w3-Xs)%P; Nn=(2*R_*T_-72*q)%P; A=Zc*Zc%P
for k,v in dict(a3=a3,h=h,b9=b9,c3=c3,R=R_,w3=w3,Z=Zc,e=e,Xs=Xs,q=q,N=Nn,A=A,g=Nn*Nn%P).items(): print(k,[a==v for a in el(k)])
print('T',rr(madd.el('T'))==T_)
l=(p[1]-qy)
