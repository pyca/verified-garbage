extern void base(void);
extern void cutZ(void);
extern void cutZG(void);
extern void cutZG_n256_180(void);
extern void cutZG_n256_300(void);
extern void base_n256_180(void);
extern void cutZ_n256_180(void);
static struct {const char*n; void(*f)(void); int m, e;} V[]={
{"base",base,1893,0},
{"cutZ",cutZ,1624,0},
{"cutZG",cutZG,1544,0},
{"cutZG_n256_180",cutZG_n256_180,1544,436},
{"cutZG_n256_300",cutZG_n256_300,1544,556},
{"base_n256_180",base_n256_180,1893,436},
{"cutZ_n256_180",cutZ_n256_180,1624,436},
};
