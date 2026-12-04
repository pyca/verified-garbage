#define AI static inline __attribute__((always_inline))
// 3x3 -> 5 columns, 6 products
AI void m3(u128*c,const u64*a,const u64*b){
 u128 d0=(u128)a[0]*b[0],d1=(u128)a[1]*b[1],d2=(u128)a[2]*b[2];
 u128 s01=d0+d1,s12=d1+d2;
 c[0]=d0; c[1]=(u128)(a[0]+a[1])*(b[0]+b[1])-s01; c[2]=(u128)(a[0]+a[2])*(b[0]+b[2])-s01+d1+d1-d2; c[3]=(u128)(a[1]+a[2])*(b[1]+b[2])-s12; c[4]=d2;}
AI void s3(u128*c,const u64*a){
 u64 x0=2*a[0],x1=2*a[1];
 c[0]=(u128)a[0]*a[0]; c[1]=(u128)x0*a[1]; c[2]=(u128)x0*a[2]+(u128)a[1]*a[1]; c[3]=(u128)x1*a[2]; c[4]=(u128)a[2]*a[2];}

AI void mk(u64*o,const u64*a,const u64*b){u128 D0[5],D1[5],D2[5],F01[5],F12[5],F02[5];u64 p[3],q[3];
m3(D0,a,b);m3(D1,a+3,b+3);m3(D2,a+6,b+6);
for(int i=0;i<3;i++){p[i]=a[0+i]+a[3+i];q[i]=b[0+i]+b[3+i];} m3(F01,p,q);
for(int i=0;i<3;i++){p[i]=a[3+i]+a[6+i];q[i]=b[3+i]+b[6+i];} m3(F12,p,q);
for(int i=0;i<3;i++){p[i]=a[0+i]+a[6+i];q[i]=b[0+i]+b[6+i];} m3(F02,p,q);

 u128 C[9];
 // D0,D1,D2, E01=(A0+A1)(B0+B1)-D0-D1 ...; t^3=2
 // block0: D0 + 2*E12 ; block1: E01 + 2*D2 ; block2: E02 + D1 ; columns 3,4 of block j spill to block j+1 (wrap *2)
 u128 X0[5],X1[5],X2[5];
 for(int i=0;i<5;i++){u128 s=D1[i]+D2[i]; X0[i]=D0[i]+2*(F12[i]-s); X1[i]=F01[i]-D0[i]-D1[i]+2*D2[i]; X2[i]=F02[i]-D0[i]-D2[i]+D1[i];}
 C[0]=X0[0]+2*X2[3]; C[1]=X0[1]+2*X2[4]; C[2]=X0[2];
 C[3]=X1[0]+X0[3]; C[4]=X1[1]+X0[4]; C[5]=X1[2];
 C[6]=X2[0]+X1[3]; C[7]=X2[1]+X1[4]; C[8]=X2[2];
 u64 l[9],m[9],h[9];
 for(int k=0;k<9;k++){l[k]=(u64)C[k]&M58; m[k]=(u64)(C[k]>>58);}
 // one serial-free carry: columns < 2^123 so >>58 < 2^65: split
 for(int k=0;k<9;k++){m[k]&=M58; h[k]=(u64)(C[k]>>116);}
 for(int k=0;k<9;k++){u64 a=m[(k+8)%9],b=h[(k+7)%9]; if(k<1)a*=2; if(k<2)b*=2; o[k]=l[k]+a+b;}
}
AI void sk(u64*o,const u64*a){u128 D0[5],D1[5],D2[5],F01[5],F12[5],F02[5];u64 p[3];
s3(D0,a);s3(D1,a+3);s3(D2,a+6);
for(int i=0;i<3;i++)p[i]=a[0+i]+a[3+i]; s3(F01,p);
for(int i=0;i<3;i++)p[i]=a[3+i]+a[6+i]; s3(F12,p);
for(int i=0;i<3;i++)p[i]=a[0+i]+a[6+i]; s3(F02,p);

 u128 C[9];
 // D0,D1,D2, E01=(A0+A1)(B0+B1)-D0-D1 ...; t^3=2
 // block0: D0 + 2*E12 ; block1: E01 + 2*D2 ; block2: E02 + D1 ; columns 3,4 of block j spill to block j+1 (wrap *2)
 u128 X0[5],X1[5],X2[5];
 for(int i=0;i<5;i++){u128 s=D1[i]+D2[i]; X0[i]=D0[i]+2*(F12[i]-s); X1[i]=F01[i]-D0[i]-D1[i]+2*D2[i]; X2[i]=F02[i]-D0[i]-D2[i]+D1[i];}
 C[0]=X0[0]+2*X2[3]; C[1]=X0[1]+2*X2[4]; C[2]=X0[2];
 C[3]=X1[0]+X0[3]; C[4]=X1[1]+X0[4]; C[5]=X1[2];
 C[6]=X2[0]+X1[3]; C[7]=X2[1]+X1[4]; C[8]=X2[2];
 u64 l[9],m[9],h[9];
 for(int k=0;k<9;k++){l[k]=(u64)C[k]&M58; m[k]=(u64)(C[k]>>58);}
 // one serial-free carry: columns < 2^123 so >>58 < 2^65: split
 for(int k=0;k<9;k++){m[k]&=M58; h[k]=(u64)(C[k]>>116);}
 for(int k=0;k<9;k++){u64 a=m[(k+8)%9],b=h[(k+7)%9]; if(k<1)a*=2; if(k<2)b*=2; o[k]=l[k]+a+b;}
}
NI void m36(u64*o,const u64*a,const u64*b){mk(o,a,b);}
NI void s36(u64*o,const u64*a){sk(o,a);}
#define L for(int i=0;i<9;i++)
NI void dbl36(u64*p){ u64 *x=p,*y=p+9,*z=p+18; u64 t0[9],t1[9],t2[9],t3[9];
 s36(t0,z); L t1[i]=x[i]+4*M58-t0[i]-(i==0?4:0); m36(z,y,z); L t0[i]=x[i]+t0[i];
 m36(t0,t1,t0); L t0[i]=3*t0[i]; s36(t1,y); m36(t2,x,t1); s36(t3,t0);
 L x[i]=t3[i]+8*M58-2*t2[i]-(i==0?8:0); s36(t1,t1); L t2[i]=t2[i]+16*M58-x[i]-(i==0?16:0); L t0[i]=2*t0[i];
 m36(t0,t0,t2); L y[i]=t0[i]+4*M58-t1[i]-(i==0?4:0); }
NI void dbl36m(u64*p){ u64 *x=p,*y=p+9,*z=p+18; u64 t0[9],t1[9],t2[9],t3[9];
 s58(t0,z); L t1[i]=x[i]+4*M58-t0[i]-(i==0?4:0); m36(z,y,z); L t0[i]=x[i]+t0[i];
 m36(t0,t1,t0); L t0[i]=3*t0[i]; s58(t1,y); m36(t2,x,t1); s58(t3,t0);
 L x[i]=t3[i]+8*M58-2*t2[i]-(i==0?8:0); s58(t1,t1); L t2[i]=t2[i]+16*M58-x[i]-(i==0?16:0); L t0[i]=2*t0[i];
 m36(t0,t0,t2); L y[i]=t0[i]+4*M58-t1[i]-(i==0?4:0); }
