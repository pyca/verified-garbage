// The functions of `src/internal/vg_p521_inv_mod_p.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p521_inv_mod_p:
	mov eax, DWORD PTR [edi+1216]
	mov DWORD PTR [edi+2152], eax
	mov eax, DWORD PTR [edi+1220]
	mov DWORD PTR [edi+2156], eax
	mov eax, DWORD PTR [edi+1224]
	mov DWORD PTR [edi+2160], eax
	mov eax, DWORD PTR [edi+1228]
	mov DWORD PTR [edi+2164], eax
	mov eax, DWORD PTR [edi+1232]
	mov DWORD PTR [edi+2168], eax
	mov eax, DWORD PTR [edi+1236]
	mov DWORD PTR [edi+2172], eax
	mov eax, DWORD PTR [edi+1240]
	mov DWORD PTR [edi+2176], eax
	mov eax, DWORD PTR [edi+1244]
	mov DWORD PTR [edi+2180], eax
	mov eax, DWORD PTR [edi+1248]
	mov DWORD PTR [edi+2184], eax
	mov eax, DWORD PTR [edi+1252]
	mov DWORD PTR [edi+2188], eax
	mov eax, DWORD PTR [edi+1256]
	mov DWORD PTR [edi+2192], eax
	mov eax, DWORD PTR [edi+1260]
	mov DWORD PTR [edi+2196], eax
	mov eax, DWORD PTR [edi+1264]
	mov DWORD PTR [edi+2200], eax
	mov eax, DWORD PTR [edi+1268]
	mov DWORD PTR [edi+2204], eax
	mov eax, DWORD PTR [edi+1272]
	mov DWORD PTR [edi+2208], eax
	mov eax, DWORD PTR [edi+1276]
	mov DWORD PTR [edi+2212], eax
	mov eax, DWORD PTR [edi+1280]
	mov DWORD PTR [edi+2216], eax
	mov eax, DWORD PTR [edi+1284]
	mov DWORD PTR [edi+2220], eax
	mov eax, DWORD PTR [edi+1216]
	mov DWORD PTR [edi+2224], eax
	mov eax, DWORD PTR [edi+1220]
	mov DWORD PTR [edi+2228], eax
	mov eax, DWORD PTR [edi+1224]
	mov DWORD PTR [edi+2232], eax
	mov eax, DWORD PTR [edi+1228]
	mov DWORD PTR [edi+2236], eax
	mov eax, DWORD PTR [edi+1232]
	mov DWORD PTR [edi+2240], eax
	mov eax, DWORD PTR [edi+1236]
	mov DWORD PTR [edi+2244], eax
	mov eax, DWORD PTR [edi+1240]
	mov DWORD PTR [edi+2248], eax
	mov eax, DWORD PTR [edi+1244]
	mov DWORD PTR [edi+2252], eax
	mov eax, DWORD PTR [edi+1248]
	mov DWORD PTR [edi+2256], eax
	mov eax, DWORD PTR [edi+1252]
	mov DWORD PTR [edi+2260], eax
	mov eax, DWORD PTR [edi+1256]
	mov DWORD PTR [edi+2264], eax
	mov eax, DWORD PTR [edi+1260]
	mov DWORD PTR [edi+2268], eax
	mov eax, DWORD PTR [edi+1264]
	mov DWORD PTR [edi+2272], eax
	mov eax, DWORD PTR [edi+1268]
	mov DWORD PTR [edi+2276], eax
	mov eax, DWORD PTR [edi+1272]
	mov DWORD PTR [edi+2280], eax
	mov eax, DWORD PTR [edi+1276]
	mov DWORD PTR [edi+2284], eax
	mov eax, DWORD PTR [edi+1280]
	mov DWORD PTR [edi+2288], eax
	mov eax, DWORD PTR [edi+1284]
	mov DWORD PTR [edi+2292], eax
	mov esi, 1
20:
	sub esi, 1
	mov eax, 2152
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	test esi, esi
	jne 20b
	mov eax, 2224
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [edi+2152]
	mov DWORD PTR [edi+2224], eax
	mov eax, DWORD PTR [edi+2156]
	mov DWORD PTR [edi+2228], eax
	mov eax, DWORD PTR [edi+2160]
	mov DWORD PTR [edi+2232], eax
	mov eax, DWORD PTR [edi+2164]
	mov DWORD PTR [edi+2236], eax
	mov eax, DWORD PTR [edi+2168]
	mov DWORD PTR [edi+2240], eax
	mov eax, DWORD PTR [edi+2172]
	mov DWORD PTR [edi+2244], eax
	mov eax, DWORD PTR [edi+2176]
	mov DWORD PTR [edi+2248], eax
	mov eax, DWORD PTR [edi+2180]
	mov DWORD PTR [edi+2252], eax
	mov eax, DWORD PTR [edi+2184]
	mov DWORD PTR [edi+2256], eax
	mov eax, DWORD PTR [edi+2188]
	mov DWORD PTR [edi+2260], eax
	mov eax, DWORD PTR [edi+2192]
	mov DWORD PTR [edi+2264], eax
	mov eax, DWORD PTR [edi+2196]
	mov DWORD PTR [edi+2268], eax
	mov eax, DWORD PTR [edi+2200]
	mov DWORD PTR [edi+2272], eax
	mov eax, DWORD PTR [edi+2204]
	mov DWORD PTR [edi+2276], eax
	mov eax, DWORD PTR [edi+2208]
	mov DWORD PTR [edi+2280], eax
	mov eax, DWORD PTR [edi+2212]
	mov DWORD PTR [edi+2284], eax
	mov eax, DWORD PTR [edi+2216]
	mov DWORD PTR [edi+2288], eax
	mov eax, DWORD PTR [edi+2220]
	mov DWORD PTR [edi+2292], eax
	mov esi, 2
21:
	sub esi, 1
	mov eax, 2152
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	test esi, esi
	jne 21b
	mov eax, 2224
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [edi+2152]
	mov DWORD PTR [edi+2224], eax
	mov eax, DWORD PTR [edi+2156]
	mov DWORD PTR [edi+2228], eax
	mov eax, DWORD PTR [edi+2160]
	mov DWORD PTR [edi+2232], eax
	mov eax, DWORD PTR [edi+2164]
	mov DWORD PTR [edi+2236], eax
	mov eax, DWORD PTR [edi+2168]
	mov DWORD PTR [edi+2240], eax
	mov eax, DWORD PTR [edi+2172]
	mov DWORD PTR [edi+2244], eax
	mov eax, DWORD PTR [edi+2176]
	mov DWORD PTR [edi+2248], eax
	mov eax, DWORD PTR [edi+2180]
	mov DWORD PTR [edi+2252], eax
	mov eax, DWORD PTR [edi+2184]
	mov DWORD PTR [edi+2256], eax
	mov eax, DWORD PTR [edi+2188]
	mov DWORD PTR [edi+2260], eax
	mov eax, DWORD PTR [edi+2192]
	mov DWORD PTR [edi+2264], eax
	mov eax, DWORD PTR [edi+2196]
	mov DWORD PTR [edi+2268], eax
	mov eax, DWORD PTR [edi+2200]
	mov DWORD PTR [edi+2272], eax
	mov eax, DWORD PTR [edi+2204]
	mov DWORD PTR [edi+2276], eax
	mov eax, DWORD PTR [edi+2208]
	mov DWORD PTR [edi+2280], eax
	mov eax, DWORD PTR [edi+2212]
	mov DWORD PTR [edi+2284], eax
	mov eax, DWORD PTR [edi+2216]
	mov DWORD PTR [edi+2288], eax
	mov eax, DWORD PTR [edi+2220]
	mov DWORD PTR [edi+2292], eax
	mov esi, 4
22:
	sub esi, 1
	mov eax, 2152
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	test esi, esi
	jne 22b
	mov eax, 2224
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [edi+2152]
	mov DWORD PTR [edi+2224], eax
	mov eax, DWORD PTR [edi+2156]
	mov DWORD PTR [edi+2228], eax
	mov eax, DWORD PTR [edi+2160]
	mov DWORD PTR [edi+2232], eax
	mov eax, DWORD PTR [edi+2164]
	mov DWORD PTR [edi+2236], eax
	mov eax, DWORD PTR [edi+2168]
	mov DWORD PTR [edi+2240], eax
	mov eax, DWORD PTR [edi+2172]
	mov DWORD PTR [edi+2244], eax
	mov eax, DWORD PTR [edi+2176]
	mov DWORD PTR [edi+2248], eax
	mov eax, DWORD PTR [edi+2180]
	mov DWORD PTR [edi+2252], eax
	mov eax, DWORD PTR [edi+2184]
	mov DWORD PTR [edi+2256], eax
	mov eax, DWORD PTR [edi+2188]
	mov DWORD PTR [edi+2260], eax
	mov eax, DWORD PTR [edi+2192]
	mov DWORD PTR [edi+2264], eax
	mov eax, DWORD PTR [edi+2196]
	mov DWORD PTR [edi+2268], eax
	mov eax, DWORD PTR [edi+2200]
	mov DWORD PTR [edi+2272], eax
	mov eax, DWORD PTR [edi+2204]
	mov DWORD PTR [edi+2276], eax
	mov eax, DWORD PTR [edi+2208]
	mov DWORD PTR [edi+2280], eax
	mov eax, DWORD PTR [edi+2212]
	mov DWORD PTR [edi+2284], eax
	mov eax, DWORD PTR [edi+2216]
	mov DWORD PTR [edi+2288], eax
	mov eax, DWORD PTR [edi+2220]
	mov DWORD PTR [edi+2292], eax
	mov esi, 8
23:
	sub esi, 1
	mov eax, 2152
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	test esi, esi
	jne 23b
	mov eax, 2224
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [edi+2152]
	mov DWORD PTR [edi+2224], eax
	mov eax, DWORD PTR [edi+2156]
	mov DWORD PTR [edi+2228], eax
	mov eax, DWORD PTR [edi+2160]
	mov DWORD PTR [edi+2232], eax
	mov eax, DWORD PTR [edi+2164]
	mov DWORD PTR [edi+2236], eax
	mov eax, DWORD PTR [edi+2168]
	mov DWORD PTR [edi+2240], eax
	mov eax, DWORD PTR [edi+2172]
	mov DWORD PTR [edi+2244], eax
	mov eax, DWORD PTR [edi+2176]
	mov DWORD PTR [edi+2248], eax
	mov eax, DWORD PTR [edi+2180]
	mov DWORD PTR [edi+2252], eax
	mov eax, DWORD PTR [edi+2184]
	mov DWORD PTR [edi+2256], eax
	mov eax, DWORD PTR [edi+2188]
	mov DWORD PTR [edi+2260], eax
	mov eax, DWORD PTR [edi+2192]
	mov DWORD PTR [edi+2264], eax
	mov eax, DWORD PTR [edi+2196]
	mov DWORD PTR [edi+2268], eax
	mov eax, DWORD PTR [edi+2200]
	mov DWORD PTR [edi+2272], eax
	mov eax, DWORD PTR [edi+2204]
	mov DWORD PTR [edi+2276], eax
	mov eax, DWORD PTR [edi+2208]
	mov DWORD PTR [edi+2280], eax
	mov eax, DWORD PTR [edi+2212]
	mov DWORD PTR [edi+2284], eax
	mov eax, DWORD PTR [edi+2216]
	mov DWORD PTR [edi+2288], eax
	mov eax, DWORD PTR [edi+2220]
	mov DWORD PTR [edi+2292], eax
	mov esi, 16
24:
	sub esi, 1
	mov eax, 2152
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	test esi, esi
	jne 24b
	mov eax, 2224
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [edi+2152]
	mov DWORD PTR [edi+2224], eax
	mov eax, DWORD PTR [edi+2156]
	mov DWORD PTR [edi+2228], eax
	mov eax, DWORD PTR [edi+2160]
	mov DWORD PTR [edi+2232], eax
	mov eax, DWORD PTR [edi+2164]
	mov DWORD PTR [edi+2236], eax
	mov eax, DWORD PTR [edi+2168]
	mov DWORD PTR [edi+2240], eax
	mov eax, DWORD PTR [edi+2172]
	mov DWORD PTR [edi+2244], eax
	mov eax, DWORD PTR [edi+2176]
	mov DWORD PTR [edi+2248], eax
	mov eax, DWORD PTR [edi+2180]
	mov DWORD PTR [edi+2252], eax
	mov eax, DWORD PTR [edi+2184]
	mov DWORD PTR [edi+2256], eax
	mov eax, DWORD PTR [edi+2188]
	mov DWORD PTR [edi+2260], eax
	mov eax, DWORD PTR [edi+2192]
	mov DWORD PTR [edi+2264], eax
	mov eax, DWORD PTR [edi+2196]
	mov DWORD PTR [edi+2268], eax
	mov eax, DWORD PTR [edi+2200]
	mov DWORD PTR [edi+2272], eax
	mov eax, DWORD PTR [edi+2204]
	mov DWORD PTR [edi+2276], eax
	mov eax, DWORD PTR [edi+2208]
	mov DWORD PTR [edi+2280], eax
	mov eax, DWORD PTR [edi+2212]
	mov DWORD PTR [edi+2284], eax
	mov eax, DWORD PTR [edi+2216]
	mov DWORD PTR [edi+2288], eax
	mov eax, DWORD PTR [edi+2220]
	mov DWORD PTR [edi+2292], eax
	mov esi, 32
25:
	sub esi, 1
	mov eax, 2152
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	test esi, esi
	jne 25b
	mov eax, 2224
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [edi+2152]
	mov DWORD PTR [edi+2224], eax
	mov eax, DWORD PTR [edi+2156]
	mov DWORD PTR [edi+2228], eax
	mov eax, DWORD PTR [edi+2160]
	mov DWORD PTR [edi+2232], eax
	mov eax, DWORD PTR [edi+2164]
	mov DWORD PTR [edi+2236], eax
	mov eax, DWORD PTR [edi+2168]
	mov DWORD PTR [edi+2240], eax
	mov eax, DWORD PTR [edi+2172]
	mov DWORD PTR [edi+2244], eax
	mov eax, DWORD PTR [edi+2176]
	mov DWORD PTR [edi+2248], eax
	mov eax, DWORD PTR [edi+2180]
	mov DWORD PTR [edi+2252], eax
	mov eax, DWORD PTR [edi+2184]
	mov DWORD PTR [edi+2256], eax
	mov eax, DWORD PTR [edi+2188]
	mov DWORD PTR [edi+2260], eax
	mov eax, DWORD PTR [edi+2192]
	mov DWORD PTR [edi+2264], eax
	mov eax, DWORD PTR [edi+2196]
	mov DWORD PTR [edi+2268], eax
	mov eax, DWORD PTR [edi+2200]
	mov DWORD PTR [edi+2272], eax
	mov eax, DWORD PTR [edi+2204]
	mov DWORD PTR [edi+2276], eax
	mov eax, DWORD PTR [edi+2208]
	mov DWORD PTR [edi+2280], eax
	mov eax, DWORD PTR [edi+2212]
	mov DWORD PTR [edi+2284], eax
	mov eax, DWORD PTR [edi+2216]
	mov DWORD PTR [edi+2288], eax
	mov eax, DWORD PTR [edi+2220]
	mov DWORD PTR [edi+2292], eax
	mov esi, 64
26:
	sub esi, 1
	mov eax, 2152
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	test esi, esi
	jne 26b
	mov eax, 2224
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, 1
27:
	sub esi, 1
	mov eax, 2152
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	test esi, esi
	jne 27b
	mov eax, 1216
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [edi+2152]
	mov DWORD PTR [edi+2224], eax
	mov eax, DWORD PTR [edi+2156]
	mov DWORD PTR [edi+2228], eax
	mov eax, DWORD PTR [edi+2160]
	mov DWORD PTR [edi+2232], eax
	mov eax, DWORD PTR [edi+2164]
	mov DWORD PTR [edi+2236], eax
	mov eax, DWORD PTR [edi+2168]
	mov DWORD PTR [edi+2240], eax
	mov eax, DWORD PTR [edi+2172]
	mov DWORD PTR [edi+2244], eax
	mov eax, DWORD PTR [edi+2176]
	mov DWORD PTR [edi+2248], eax
	mov eax, DWORD PTR [edi+2180]
	mov DWORD PTR [edi+2252], eax
	mov eax, DWORD PTR [edi+2184]
	mov DWORD PTR [edi+2256], eax
	mov eax, DWORD PTR [edi+2188]
	mov DWORD PTR [edi+2260], eax
	mov eax, DWORD PTR [edi+2192]
	mov DWORD PTR [edi+2264], eax
	mov eax, DWORD PTR [edi+2196]
	mov DWORD PTR [edi+2268], eax
	mov eax, DWORD PTR [edi+2200]
	mov DWORD PTR [edi+2272], eax
	mov eax, DWORD PTR [edi+2204]
	mov DWORD PTR [edi+2276], eax
	mov eax, DWORD PTR [edi+2208]
	mov DWORD PTR [edi+2280], eax
	mov eax, DWORD PTR [edi+2212]
	mov DWORD PTR [edi+2284], eax
	mov eax, DWORD PTR [edi+2216]
	mov DWORD PTR [edi+2288], eax
	mov eax, DWORD PTR [edi+2220]
	mov DWORD PTR [edi+2292], eax
	mov esi, 129
28:
	sub esi, 1
	mov eax, 2152
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	test esi, esi
	jne 28b
	mov eax, 2224
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, 1
29:
	sub esi, 1
	mov eax, 2152
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	test esi, esi
	jne 29b
	mov eax, 1216
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [edi+2152]
	mov DWORD PTR [edi+2224], eax
	mov eax, DWORD PTR [edi+2156]
	mov DWORD PTR [edi+2228], eax
	mov eax, DWORD PTR [edi+2160]
	mov DWORD PTR [edi+2232], eax
	mov eax, DWORD PTR [edi+2164]
	mov DWORD PTR [edi+2236], eax
	mov eax, DWORD PTR [edi+2168]
	mov DWORD PTR [edi+2240], eax
	mov eax, DWORD PTR [edi+2172]
	mov DWORD PTR [edi+2244], eax
	mov eax, DWORD PTR [edi+2176]
	mov DWORD PTR [edi+2248], eax
	mov eax, DWORD PTR [edi+2180]
	mov DWORD PTR [edi+2252], eax
	mov eax, DWORD PTR [edi+2184]
	mov DWORD PTR [edi+2256], eax
	mov eax, DWORD PTR [edi+2188]
	mov DWORD PTR [edi+2260], eax
	mov eax, DWORD PTR [edi+2192]
	mov DWORD PTR [edi+2264], eax
	mov eax, DWORD PTR [edi+2196]
	mov DWORD PTR [edi+2268], eax
	mov eax, DWORD PTR [edi+2200]
	mov DWORD PTR [edi+2272], eax
	mov eax, DWORD PTR [edi+2204]
	mov DWORD PTR [edi+2276], eax
	mov eax, DWORD PTR [edi+2208]
	mov DWORD PTR [edi+2280], eax
	mov eax, DWORD PTR [edi+2212]
	mov DWORD PTR [edi+2284], eax
	mov eax, DWORD PTR [edi+2216]
	mov DWORD PTR [edi+2288], eax
	mov eax, DWORD PTR [edi+2220]
	mov DWORD PTR [edi+2292], eax
	mov esi, 259
210:
	sub esi, 1
	mov eax, 2152
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	test esi, esi
	jne 210b
	mov eax, 2224
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, 1
211:
	sub esi, 1
	mov eax, 2152
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	test esi, esi
	jne 211b
	mov eax, 1216
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	mov esi, 2
212:
	sub esi, 1
	mov eax, 2152
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	test esi, esi
	jne 212b
	mov eax, 1216
	mov ecx, 2152
	mov edx, 2152
	push eax
	push ecx
	push edx
	push edi
	call {vg_p521_mul_mod_p}
	pop eax
	pop eax
	pop eax
	pop eax
	ret
	.p2align 6
