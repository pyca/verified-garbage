// The functions of `src/cmac_triple_des.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_cmac_triple_des_stream_init:
	push ebp
	mov ebp, esp
	lea esp, [esp-28]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [esp+12], eax
	lea esp, [esp-660]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+664]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+668]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+672]
	mov DWORD PTR [esp+12], eax
	mov eax, esp
	add eax, 20
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [eax+400], ebx
	mov ebx, DWORD PTR [esp+8]
	mov ecx, DWORD PTR [esp+12]
	mov edx, DWORD PTR [esp+16]
	push edx
	push eax
	push ecx
	push ebx
	push esi
	mov eax, DWORD PTR [esp+16]
	mov DWORD PTR [eax+84], ebx
	mov DWORD PTR [eax+88], esi
	mov DWORD PTR [eax+92], edi
	mov esi, eax
	add esi, 100
	mov ecx, DWORD PTR [esp+4]
	mov eax, DWORD PTR [ecx]
	bswap eax
	mov DWORD PTR [esi], eax
	mov eax, DWORD PTR [ecx+4]
	bswap eax
	mov DWORD PTR [esi+4], eax
	mov eax, DWORD PTR [ecx+8]
	bswap eax
	mov DWORD PTR [esi+8], eax
	mov eax, DWORD PTR [ecx+12]
	bswap eax
	mov DWORD PTR [esi+12], eax
	mov eax, DWORD PTR [esp+8]
	cmp eax, 16
	je 20f
	mov eax, DWORD PTR [ecx+16]
	mov edx, DWORD PTR [ecx+20]
	jmp 21f
20:
	mov eax, DWORD PTR [ecx]
	mov edx, DWORD PTR [ecx+4]
21:
	bswap eax
	bswap edx
	mov DWORD PTR [esi+16], eax
	mov DWORD PTR [esi+20], edx
	mov edi, DWORD PTR [esp+12]
	mov edx, 3
22:
	mov ecx, DWORD PTR [esi]
	ror ecx, 1
	and ecx, 1025
	mov ebx, DWORD PTR [esi]
	ror ebx, 3
	and ebx, 268435456
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 6
	and ebx, 64
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 10
	and ebx, 262272
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 11
	and ebx, 67108864
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 12
	and ebx, 32768
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 14
	and ebx, 4194320
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 16
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 18
	and ebx, 65536
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 19
	and ebx, 8388608
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 21
	and ebx, 33554432
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 23
	and ebx, 4096
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 28
	and ebx, 8192
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	and ebx, 131076
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 1
	and ebx, 134217728
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 4
	and ebx, 2097152
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 8
	and ebx, 1611137026
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 14
	and ebx, 32
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 17
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 21
	and ebx, -2147483648
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 22
	and ebx, 1048576
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 24
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 25
	and ebx, 256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 29
	and ebx, 16384
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 31
	and ebx, 16777216
	xor ecx, ebx
	mov DWORD PTR [edi], ecx
	mov ecx, DWORD PTR [esi]
	ror ecx, 5
	and ecx, 1026
	mov ebx, DWORD PTR [esi]
	ror ebx, 7
	and ebx, 32769
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 8
	and ebx, 32
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 17
	and ebx, 64
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 23
	and ebx, 128
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 26
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 4
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 17
	and ebx, 8192
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 18
	and ebx, 16
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 22
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 24
	and ebx, 4096
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 27
	and ebx, 4
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 31
	and ebx, 16640
	xor ecx, ebx
	mov DWORD PTR [edi+4], ecx
	mov ecx, DWORD PTR [esi]
	ror ecx, 4
	and ecx, 8192
	mov ebx, DWORD PTR [esi]
	ror ebx, 9
	and ebx, 1025
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 12
	and ebx, 2097152
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 14
	and ebx, 64
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 16
	and ebx, 524288
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 18
	and ebx, 128
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 19
	and ebx, 67108864
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 21
	and ebx, 32768
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 22
	and ebx, 4194320
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 24
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 25
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 26
	and ebx, 65536
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 27
	and ebx, 8388608
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 29
	and ebx, 33554432
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 31
	and ebx, 4096
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 1
	and ebx, 256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 5
	and ebx, 16384
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 7
	and ebx, 16777216
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 8
	and ebx, 131076
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 10
	and ebx, 268435456
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 12
	and ebx, 134217728
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 15
	and ebx, 262144
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 16
	and ebx, 1610612738
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 22
	and ebx, 32
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 29
	and ebx, -2147483648
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 30
	and ebx, 1048576
	xor ecx, ebx
	mov DWORD PTR [edi+8], ecx
	mov ecx, DWORD PTR [esi]
	ror ecx, 3
	and ecx, 4
	mov ebx, DWORD PTR [esi]
	ror ebx, 13
	and ebx, 1026
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 15
	and ebx, 32769
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 16
	and ebx, 32
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 25
	and ebx, 8256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 30
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	and ebx, 4096
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 1
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 7
	and ebx, 16640
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 12
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 26
	and ebx, 16
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 30
	and ebx, 128
	xor ecx, ebx
	mov DWORD PTR [edi+12], ecx
	mov ecx, DWORD PTR [esi]
	and ecx, 524290
	mov ebx, DWORD PTR [esi]
	ror ebx, 3
	and ebx, 67108864
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 5
	and ebx, 32768
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 6
	and ebx, 4194336
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 9
	and ebx, 520
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 10
	and ebx, 65536
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 14
	and ebx, 1048576
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 15
	and ebx, 4096
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 21
	and ebx, 16384
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 23
	and ebx, 16777216
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 24
	and ebx, 131072
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 25
	and ebx, 1
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 26
	and ebx, 1024
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 28
	and ebx, 2097152
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	and ebx, 1610612736
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 3
	and ebx, 128
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 7
	and ebx, 16
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 12
	and ebx, 41943040
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 16
	and ebx, -2147481600
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 17
	and ebx, 256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 21
	and ebx, 8192
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 24
	and ebx, 4
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 26
	and ebx, 268435456
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 27
	and ebx, 64
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 28
	and ebx, 134217728
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 31
	and ebx, 262144
	xor ecx, ebx
	mov DWORD PTR [edi+16], ecx
	mov ecx, DWORD PTR [esi]
	ror ecx, 9
	and ecx, 8192
	mov ebx, DWORD PTR [esi]
	ror ebx, 10
	and ebx, 16
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 14
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 19
	and ebx, 4
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 23
	and ebx, 16384
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 28
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 29
	and ebx, 2
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 31
	and ebx, 1
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 8
	and ebx, 64
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 14
	and ebx, 128
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 16
	and ebx, 4096
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 17
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 23
	and ebx, 256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 28
	and ebx, 1024
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 30
	and ebx, 32768
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 31
	and ebx, 32
	xor ecx, ebx
	mov DWORD PTR [edi+20], ecx
	mov ecx, DWORD PTR [esi]
	and ecx, 6144
	mov ebx, DWORD PTR [esi]
	ror ebx, 1
	and ebx, 256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 5
	and ebx, 16384
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 7
	and ebx, 16777216
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 8
	and ebx, 131076
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 10
	and ebx, 268436480
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 12
	and ebx, 134217728
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 15
	and ebx, 262144
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 16
	and ebx, 1610612738
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 17
	and ebx, 524288
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 22
	and ebx, 32
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 25
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 30
	and ebx, 1048576
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	and ebx, -2147483648
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 5
	and ebx, 8192
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 10
	and ebx, 1
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 11
	and ebx, 64
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 13
	and ebx, 2097152
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 18
	and ebx, 67141632
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 19
	and ebx, 4194432
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 23
	and ebx, 16
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 26
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 27
	and ebx, 65536
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 28
	and ebx, 41943040
	xor ecx, ebx
	mov DWORD PTR [edi+24], ecx
	mov ecx, DWORD PTR [esi]
	ror ecx, 7
	and ecx, 16640
	mov ebx, DWORD PTR [esi]
	ror ebx, 12
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 26
	and ebx, 16
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 30
	and ebx, 128
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 2
	and ebx, 4
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 3
	and ebx, 4096
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 4
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 12
	and ebx, 1026
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 14
	and ebx, 32769
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 15
	and ebx, 32
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 24
	and ebx, 8256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 29
	and ebx, 512
	xor ecx, ebx
	mov DWORD PTR [edi+28], ecx
	mov ecx, DWORD PTR [esi]
	and ecx, 1610612736
	mov ebx, DWORD PTR [esi]
	ror ebx, 1
	and ebx, 524288
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 3
	and ebx, 128
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 7
	and ebx, 48
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 12
	and ebx, 41943040
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 16
	and ebx, -2147477504
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 17
	and ebx, 256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 21
	and ebx, 8192
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 22
	and ebx, 16384
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 24
	and ebx, 4
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 26
	and ebx, 268435456
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 27
	and ebx, 64
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 28
	and ebx, 134217728
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 31
	and ebx, 262144
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 1
	and ebx, 2
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 2
	and ebx, 67141632
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 3
	and ebx, 4194304
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 6
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 10
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 11
	and ebx, 65536
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 15
	and ebx, 1048576
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 22
	and ebx, 16777216
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 23
	and ebx, 1024
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 25
	and ebx, 131072
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 26
	and ebx, 1
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 29
	and ebx, 2097152
	xor ecx, ebx
	mov DWORD PTR [edi+32], ecx
	mov ecx, DWORD PTR [esi]
	ror ecx, 8
	and ecx, 64
	mov ebx, DWORD PTR [esi]
	ror ebx, 14
	and ebx, 128
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 23
	and ebx, 256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 28
	and ebx, 1024
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 30
	and ebx, 32768
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 2
	and ebx, 32
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 8
	and ebx, 8192
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 9
	and ebx, 16
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 13
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 18
	and ebx, 4
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 19
	and ebx, 4096
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 20
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 22
	and ebx, 16384
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 27
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 28
	and ebx, 2
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 30
	and ebx, 1
	xor ecx, ebx
	mov DWORD PTR [edi+36], ecx
	mov ecx, DWORD PTR [esi]
	and ecx, -2147483648
	mov ebx, DWORD PTR [esi]
	ror ebx, 1
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 5
	and ebx, 8192
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 6
	and ebx, 16384
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 10
	and ebx, 1
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 11
	and ebx, 64
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 13
	and ebx, 2097152
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 18
	and ebx, 32768
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 19
	and ebx, 4194432
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 23
	and ebx, 48
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 26
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 27
	and ebx, 65536
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 28
	and ebx, 41943040
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 2
	and ebx, 256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 6
	and ebx, 16777216
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 7
	and ebx, 1024
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 9
	and ebx, 268566532
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 11
	and ebx, 134217728
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 14
	and ebx, 524288
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 15
	and ebx, 1610612736
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 16
	and ebx, 262144
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 17
	and ebx, 2
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 21
	and ebx, 67108864
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 22
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 29
	and ebx, 4096
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 31
	and ebx, 1048576
	xor ecx, ebx
	mov DWORD PTR [edi+40], ecx
	mov ecx, DWORD PTR [esi]
	ror ecx, 3
	and ecx, 4096
	mov ebx, DWORD PTR [esi]
	ror ebx, 4
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 12
	and ebx, 1026
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 14
	and ebx, 32769
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 24
	and ebx, 8256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 29
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 5
	and ebx, 4
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 6
	and ebx, 16640
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 11
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 18
	and ebx, 32
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 25
	and ebx, 16
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 29
	and ebx, 128
	xor ecx, ebx
	mov DWORD PTR [edi+44], ecx
	mov ecx, DWORD PTR [esi]
	ror ecx, 1
	and ecx, 2
	mov ebx, DWORD PTR [esi]
	ror ebx, 2
	and ebx, 32768
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 3
	and ebx, 4194304
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 6
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 8
	and ebx, 16
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 10
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 11
	and ebx, 65536
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 13
	and ebx, 8388608
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 15
	and ebx, 1048576
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 17
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 22
	and ebx, 16777216
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 23
	and ebx, 1024
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 25
	and ebx, 131072
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 26
	and ebx, 1
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 29
	and ebx, 2097152
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	and ebx, 262144
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 4
	and ebx, 160
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 5
	and ebx, 67108864
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 11
	and ebx, 33554432
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 13
	and ebx, 4096
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 15
	and ebx, -2147483648
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 18
	and ebx, 256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 19
	and ebx, 16384
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 22
	and ebx, 8192
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 25
	and ebx, 268435460
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 27
	and ebx, 134217728
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 28
	and ebx, 64
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 30
	and ebx, 524288
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 31
	and ebx, 1610612736
	xor ecx, ebx
	mov DWORD PTR [edi+48], ecx
	mov ecx, DWORD PTR [esi]
	ror ecx, 2
	and ecx, 32
	mov ebx, DWORD PTR [esi]
	ror ebx, 8
	and ebx, 8192
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 9
	and ebx, 16
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 13
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 19
	and ebx, 4096
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 20
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 27
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 28
	and ebx, 2
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 30
	and ebx, 1
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 7
	and ebx, 64
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 13
	and ebx, 128
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 21
	and ebx, 4
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 22
	and ebx, 256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 25
	and ebx, 16384
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 27
	and ebx, 1024
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 29
	and ebx, 32768
	xor ecx, ebx
	mov DWORD PTR [edi+52], ecx
	mov ecx, DWORD PTR [esi]
	ror ecx, 2
	and ecx, 256
	mov ebx, DWORD PTR [esi]
	ror ebx, 6
	and ebx, 16777216
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 7
	and ebx, 1024
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 9
	and ebx, 268566532
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 11
	and ebx, 134217728
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 14
	and ebx, 524288
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 15
	and ebx, 1073741824
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 16
	and ebx, 262144
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 17
	and ebx, 2
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 21
	and ebx, 67108864
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 22
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 24
	and ebx, 16
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 27
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 28
	and ebx, 65536
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 29
	and ebx, 8392704
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 31
	and ebx, 1048576
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 3
	and ebx, 16384
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 6
	and ebx, 8192
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 11
	and ebx, 1
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 12
	and ebx, 64
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 14
	and ebx, 2097152
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 18
	and ebx, 536870912
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 19
	and ebx, 32768
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 20
	and ebx, 4194464
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 27
	and ebx, 33554432
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 30
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 31
	and ebx, -2147483648
	xor ecx, ebx
	mov DWORD PTR [edi+56], ecx
	mov ecx, DWORD PTR [esi]
	ror ecx, 5
	and ecx, 4
	mov ebx, DWORD PTR [esi]
	ror ebx, 6
	and ebx, 256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 11
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 18
	and ebx, 32
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 25
	and ebx, 16
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	and ebx, 128
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 2
	and ebx, 4096
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 3
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 9
	and ebx, 16384
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 11
	and ebx, 1026
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 13
	and ebx, 32769
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 23
	and ebx, 8256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 28
	and ebx, 512
	xor ecx, ebx
	mov DWORD PTR [edi+60], ecx
	mov ecx, DWORD PTR [esi]
	ror ecx, 3
	and ecx, 512
	mov ebx, DWORD PTR [esi]
	ror ebx, 4
	and ebx, 65536
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 5
	and ebx, 8392704
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 7
	and ebx, -2146435072
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 10
	and ebx, 256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 15
	and ebx, 1024
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 17
	and ebx, 268435460
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 19
	and ebx, 134217728
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 22
	and ebx, 524288
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 23
	and ebx, 1073741824
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 24
	and ebx, 262144
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 25
	and ebx, 2
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 28
	and ebx, 160
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 29
	and ebx, 67108864
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 3
	and ebx, 33554432
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 6
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 11
	and ebx, 16384
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 13
	and ebx, 16777216
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 14
	and ebx, 8192
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 18
	and ebx, 131072
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 19
	and ebx, 1
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 20
	and ebx, 64
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 22
	and ebx, 2097152
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 26
	and ebx, 536870912
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 27
	and ebx, 32768
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 28
	and ebx, 4194304
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 29
	and ebx, 16
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 31
	and ebx, 8
	xor ecx, ebx
	mov DWORD PTR [edi+64], ecx
	mov ecx, DWORD PTR [esi]
	ror ecx, 13
	and ecx, 4
	mov ebx, DWORD PTR [esi]
	ror ebx, 14
	and ebx, 256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 19
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 26
	and ebx, 32
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 31
	and ebx, 64
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	and ebx, 16
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 4
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 8
	and ebx, 128
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 10
	and ebx, 4096
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 11
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 17
	and ebx, 16384
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 19
	and ebx, 1026
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 21
	and ebx, 1
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 24
	and ebx, 32768
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 31
	and ebx, 8192
	xor ecx, ebx
	mov DWORD PTR [edi+68], ecx
	mov ecx, DWORD PTR [esi]
	ror ecx, 1
	and ecx, 268435456
	mov ebx, DWORD PTR [esi]
	ror ebx, 2
	and ebx, 4
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 3
	and ebx, 134217729
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 4
	and ebx, 64
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 6
	and ebx, 524288
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 8
	and ebx, 262144
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 10
	and ebx, 536870912
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 12
	and ebx, 4194464
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 19
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 22
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 23
	and ebx, -2147483648
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 24
	and ebx, 1048576
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 27
	and ebx, 16384
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 30
	and ebx, 8192
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	and ebx, 1024
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 2
	and ebx, 131072
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 6
	and ebx, 1075838976
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 10
	and ebx, 2
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 11
	and ebx, 32768
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 12
	and ebx, 67108864
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 13
	and ebx, 16
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 15
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 17
	and ebx, 65536
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 18
	and ebx, 8388608
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 22
	and ebx, 33558528
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 27
	and ebx, 256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 29
	and ebx, 16777216
	xor ecx, ebx
	mov DWORD PTR [edi+72], ecx
	mov ecx, DWORD PTR [esi]
	ror ecx, 1
	and ecx, 16384
	mov ebx, DWORD PTR [esi]
	ror ebx, 3
	and ebx, 1024
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 5
	and ebx, 1
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 15
	and ebx, 64
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 26
	and ebx, 4096
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 29
	and ebx, 4
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 2
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 6
	and ebx, 2
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 8
	and ebx, 32768
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 9
	and ebx, 32
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 15
	and ebx, 8192
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 16
	and ebx, 16
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 20
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 24
	and ebx, 128
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 27
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 29
	and ebx, 256
	xor ecx, ebx
	mov DWORD PTR [edi+76], ecx
	mov ecx, DWORD PTR [esi]
	ror ecx, 6
	and ecx, 2048
	mov ebx, DWORD PTR [esi]
	ror ebx, 8
	and ebx, 1048576
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 11
	and ebx, 16384
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 13
	and ebx, 16777216
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 14
	and ebx, 8192
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 18
	and ebx, 131076
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 19
	and ebx, 1
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 20
	and ebx, 64
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 22
	and ebx, 2097152
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 26
	and ebx, 536870912
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 27
	and ebx, 32768
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 28
	and ebx, 4194304
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 29
	and ebx, 144
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 31
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 1
	and ebx, 65536
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 2
	and ebx, 8388608
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 6
	and ebx, -2113925120
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 11
	and ebx, 256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 16
	and ebx, 268436480
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 18
	and ebx, 134217728
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 22
	and ebx, 1073741824
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 23
	and ebx, 524288
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 25
	and ebx, 262144
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 26
	and ebx, 2
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 28
	and ebx, 67108864
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 29
	and ebx, 32
	xor ecx, ebx
	mov DWORD PTR [edi+80], ecx
	mov ecx, DWORD PTR [esi]
	ror ecx, 4
	and ecx, 512
	mov ebx, DWORD PTR [esi]
	ror ebx, 8
	and ebx, 128
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 10
	and ebx, 4096
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 11
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 17
	and ebx, 16384
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 19
	and ebx, 1024
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 21
	and ebx, 1
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 24
	and ebx, 32768
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 2
	and ebx, 8192
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 3
	and ebx, 16
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 12
	and ebx, 4
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 13
	and ebx, 256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 18
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 22
	and ebx, 2
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 25
	and ebx, 32
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 30
	and ebx, 64
	xor ecx, ebx
	mov DWORD PTR [edi+84], ecx
	mov ecx, DWORD PTR [esi]
	and ecx, 1024
	mov ebx, DWORD PTR [esi]
	ror ebx, 2
	and ebx, 131072
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 4
	and ebx, 1
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 6
	and ebx, 2097152
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 10
	and ebx, 2
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 11
	and ebx, 32768
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 12
	and ebx, 67108864
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 13
	and ebx, 144
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 15
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 17
	and ebx, 65536
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 18
	and ebx, 8388608
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 22
	and ebx, 33558528
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 27
	and ebx, 256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 29
	and ebx, 16777216
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 31
	and ebx, 8192
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	and ebx, 268435456
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 2
	and ebx, 134217728
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 5
	and ebx, 64
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 7
	and ebx, 524288
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 9
	and ebx, 1610874880
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 13
	and ebx, 4194336
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 16
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 21
	and ebx, 1048576
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 22
	and ebx, -2147483648
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 23
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 28
	and ebx, 16384
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 31
	and ebx, 4
	xor ecx, ebx
	mov DWORD PTR [edi+88], ecx
	mov ecx, DWORD PTR [esi]
	ror ecx, 2
	and ecx, 2048
	mov ebx, DWORD PTR [esi]
	ror ebx, 6
	and ebx, 2
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 8
	and ebx, 32768
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 9
	and ebx, 32
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 20
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 24
	and ebx, 128
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 27
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 29
	and ebx, 256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	and ebx, 16384
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 2
	and ebx, 1024
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 4
	and ebx, 1
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 14
	and ebx, 64
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 18
	and ebx, 8192
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 19
	and ebx, 16
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 25
	and ebx, 4096
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 28
	and ebx, 4
	xor ecx, ebx
	mov DWORD PTR [edi+92], ecx
	mov ecx, DWORD PTR [esi]
	and ecx, 512
	mov ebx, DWORD PTR [esi]
	ror ebx, 1
	and ebx, 65536
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 2
	and ebx, 8388608
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 6
	and ebx, -2113925120
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 11
	and ebx, 256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 15
	and ebx, 8192
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 16
	and ebx, 1024
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 18
	and ebx, 134217728
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 19
	and ebx, 131072
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 20
	and ebx, 1
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 23
	and ebx, 2621440
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 25
	and ebx, 262144
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 26
	and ebx, 2
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 28
	and ebx, 67108864
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 29
	and ebx, 32
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 5
	and ebx, 1048576
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 7
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 12
	and ebx, 16793600
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 15
	and ebx, 4
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 19
	and ebx, 268435456
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 21
	and ebx, 64
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 25
	and ebx, 1610612736
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 26
	and ebx, 128
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 28
	and ebx, 32768
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 29
	and ebx, 4194304
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 30
	and ebx, 16
	xor ecx, ebx
	mov DWORD PTR [edi+96], ecx
	mov ecx, DWORD PTR [esi]
	ror ecx, 2
	and ecx, 8192
	mov ebx, DWORD PTR [esi]
	ror ebx, 3
	and ebx, 16
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 12
	and ebx, 4
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 13
	and ebx, 256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 18
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 22
	and ebx, 2
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 25
	and ebx, 32
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 1
	and ebx, 64
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 3
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 7
	and ebx, 128
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 9
	and ebx, 4096
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 10
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 16
	and ebx, 16384
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 18
	and ebx, 1024
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 20
	and ebx, 1
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 23
	and ebx, 32768
	xor ecx, ebx
	mov DWORD PTR [edi+100], ecx
	mov ecx, DWORD PTR [esi]
	ror ecx, 2
	and ecx, 134217728
	mov ebx, DWORD PTR [esi]
	ror ebx, 3
	and ebx, 131072
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 5
	and ebx, 64
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 7
	and ebx, 2621440
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 9
	and ebx, 1610874880
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 11
	and ebx, 2
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 13
	and ebx, 4194336
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 16
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 21
	and ebx, 1048576
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 22
	and ebx, -2147483648
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 23
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 28
	and ebx, 16640
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 31
	and ebx, 4
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 1
	and ebx, 1025
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 3
	and ebx, 268435456
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 10
	and ebx, 128
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 11
	and ebx, 67108864
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 12
	and ebx, 32768
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 14
	and ebx, 16
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 16
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 18
	and ebx, 65536
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 19
	and ebx, 8388608
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 21
	and ebx, 33554432
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 23
	and ebx, 4096
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 28
	and ebx, 16785408
	xor ecx, ebx
	mov DWORD PTR [edi+104], ecx
	mov ecx, DWORD PTR [esi]
	and ecx, 16384
	mov ebx, DWORD PTR [esi]
	ror ebx, 18
	and ebx, 8192
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 19
	and ebx, 16
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 25
	and ebx, 4096
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 28
	and ebx, 4
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 1
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 5
	and ebx, 1026
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 7
	and ebx, 32769
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 8
	and ebx, 32
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 17
	and ebx, 64
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 19
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 23
	and ebx, 128
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 26
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 28
	and ebx, 256
	xor ecx, ebx
	mov DWORD PTR [edi+108], ecx
	mov ecx, DWORD PTR [esi]
	and ecx, 8
	mov ebx, DWORD PTR [esi]
	ror ebx, 5
	and ebx, 1048576
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 7
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 12
	and ebx, 16640
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 15
	and ebx, 4
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 19
	and ebx, 268435456
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 21
	and ebx, 64
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 25
	and ebx, 1610612736
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 26
	and ebx, 262272
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 27
	and ebx, 2
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 28
	and ebx, 32768
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 29
	and ebx, 4194304
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 30
	and ebx, 16
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 1
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 2
	and ebx, 65536
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 3
	and ebx, 8388608
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 5
	and ebx, -2113929216
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 7
	and ebx, 4096
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 12
	and ebx, 8192
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 15
	and ebx, 16777216
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 16
	and ebx, 131072
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 17
	and ebx, 134218753
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 20
	and ebx, 2097152
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 24
	and ebx, 524288
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 27
	and ebx, 67108864
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 30
	and ebx, 32
	xor ecx, ebx
	mov DWORD PTR [edi+112], ecx
	mov ecx, DWORD PTR [esi]
	ror ecx, 1
	and ecx, 64
	mov ebx, DWORD PTR [esi]
	ror ebx, 7
	and ebx, 128
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 9
	and ebx, 4096
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 10
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 16
	and ebx, 16384
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 23
	and ebx, 32768
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 1
	and ebx, 8192
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 2
	and ebx, 16
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 6
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 11
	and ebx, 4
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 12
	and ebx, 256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 17
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 21
	and ebx, 1026
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 23
	and ebx, 1
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 24
	and ebx, 32
	xor ecx, ebx
	mov DWORD PTR [edi+116], ecx
	mov ecx, DWORD PTR [esi]
	ror ecx, 1
	and ecx, 1610612736
	mov ebx, DWORD PTR [esi]
	ror ebx, 2
	and ebx, 262272
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 4
	and ebx, 32768
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 5
	and ebx, 4194304
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 6
	and ebx, 16
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 8
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 11
	and ebx, 8388608
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 13
	and ebx, 33554432
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 15
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 20
	and ebx, 8448
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 23
	and ebx, 4
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 25
	and ebx, 1024
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 27
	and ebx, 268435456
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 30
	and ebx, 64
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	and ebx, 524290
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 3
	and ebx, 67108864
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 6
	and ebx, 32
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 9
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 10
	and ebx, 65536
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 13
	and ebx, -2147483648
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 14
	and ebx, 1048576
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 15
	and ebx, 4096
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 21
	and ebx, 16384
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 23
	and ebx, 16777216
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 24
	and ebx, 131072
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 25
	and ebx, 134217729
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 28
	and ebx, 2097152
	xor ecx, ebx
	mov DWORD PTR [edi+120], ecx
	mov ecx, DWORD PTR [esi]
	and ecx, 32
	mov ebx, DWORD PTR [esi]
	ror ebx, 9
	and ebx, 64
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 15
	and ebx, 128
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 17
	and ebx, 4096
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 18
	and ebx, 8
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 29
	and ebx, 1024
	xor ecx, ebx
	mov ebx, DWORD PTR [esi]
	ror ebx, 31
	and ebx, 32768
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 9
	and ebx, 8192
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 10
	and ebx, 16
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 14
	and ebx, 512
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 19
	and ebx, 4
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 20
	and ebx, 256
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 23
	and ebx, 16384
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 28
	and ebx, 2048
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 29
	and ebx, 2
	xor ecx, ebx
	mov ebx, DWORD PTR [esi+4]
	ror ebx, 31
	and ebx, 1
	xor ecx, ebx
	mov DWORD PTR [edi+124], ecx
	add edi, 128
	add esi, 8
	sub edx, 1
	jne 22b
	mov ecx, DWORD PTR [esp+12]
	add ecx, 384
	mov eax, 0
	mov DWORD PTR [ecx], eax
	mov DWORD PTR [ecx+4], eax
	mov edx, DWORD PTR [esp+12]
	mov eax, DWORD PTR [esp+16]
	push eax
	push ecx
	push edx
	call {vg_triple_des_encrypt_block}
	pop eax
	pop eax
	pop eax
	mov edi, DWORD PTR [esp+12]
	add edi, 384
	mov eax, DWORD PTR [edi]
	mov edx, DWORD PTR [edi+4]
	bswap eax
	bswap edx
	mov ecx, eax
	shr ecx, 31
	mov ebx, 0
	sub ebx, ecx
	and ebx, 27
	mov ecx, edx
	shr ecx, 31
	add eax, eax
	or eax, ecx
	add edx, edx
	xor edx, ebx
	mov ecx, eax
	bswap ecx
	mov DWORD PTR [edi], ecx
	mov ecx, edx
	bswap ecx
	mov DWORD PTR [edi+4], ecx
	mov ecx, eax
	shr ecx, 31
	mov ebx, 0
	sub ebx, ecx
	and ebx, 27
	mov ecx, edx
	shr ecx, 31
	add eax, eax
	or eax, ecx
	add edx, edx
	xor edx, ebx
	mov ecx, eax
	bswap ecx
	mov DWORD PTR [edi+8], ecx
	mov ecx, edx
	bswap ecx
	mov DWORD PTR [edi+12], ecx
	mov eax, DWORD PTR [esp+16]
	mov ebx, DWORD PTR [eax+84]
	mov esi, DWORD PTR [eax+88]
	mov edi, DWORD PTR [eax+92]
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+4]
	mov ebx, DWORD PTR [eax+400]
	mov ecx, 0
	mov DWORD PTR [eax+400], ecx
	mov DWORD PTR [eax+404], ecx
	lea esp, [esp+660]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-696]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	movdqu XMMWORD PTR [esp+96], xmm0
	movdqu XMMWORD PTR [esp+112], xmm0
	movdqu XMMWORD PTR [esp+128], xmm0
	movdqu XMMWORD PTR [esp+144], xmm0
	movdqu XMMWORD PTR [esp+160], xmm0
	movdqu XMMWORD PTR [esp+176], xmm0
	movdqu XMMWORD PTR [esp+192], xmm0
	movdqu XMMWORD PTR [esp+208], xmm0
	movdqu XMMWORD PTR [esp+224], xmm0
	movdqu XMMWORD PTR [esp+240], xmm0
	movdqu XMMWORD PTR [esp+256], xmm0
	movdqu XMMWORD PTR [esp+272], xmm0
	movdqu XMMWORD PTR [esp+288], xmm0
	movdqu XMMWORD PTR [esp+304], xmm0
	movdqu XMMWORD PTR [esp+320], xmm0
	movdqu XMMWORD PTR [esp+336], xmm0
	movdqu XMMWORD PTR [esp+352], xmm0
	movdqu XMMWORD PTR [esp+368], xmm0
	movdqu XMMWORD PTR [esp+384], xmm0
	movdqu XMMWORD PTR [esp+400], xmm0
	movdqu XMMWORD PTR [esp+416], xmm0
	movdqu XMMWORD PTR [esp+432], xmm0
	movdqu XMMWORD PTR [esp+448], xmm0
	movdqu XMMWORD PTR [esp+464], xmm0
	movdqu XMMWORD PTR [esp+480], xmm0
	movdqu XMMWORD PTR [esp+496], xmm0
	movdqu XMMWORD PTR [esp+512], xmm0
	movdqu XMMWORD PTR [esp+528], xmm0
	movdqu XMMWORD PTR [esp+544], xmm0
	movdqu XMMWORD PTR [esp+560], xmm0
	movdqu XMMWORD PTR [esp+576], xmm0
	movdqu XMMWORD PTR [esp+592], xmm0
	movdqu XMMWORD PTR [esp+608], xmm0
	movdqu XMMWORD PTR [esp+624], xmm0
	movdqu XMMWORD PTR [esp+640], xmm0
	movdqu XMMWORD PTR [esp+656], xmm0
	movdqu XMMWORD PTR [esp+672], xmm0
	mov DWORD PTR [esp+688], ecx
	mov DWORD PTR [esp+692], ecx
	lea esp, [esp+696]
	mov eax, 0
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6

vg_cmac_triple_des_absorb_ssse3:
	push ebp
	mov ebp, esp
	lea esp, [esp-28]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+20], eax
	lea esp, [esp-728]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+732]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+736]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+740]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+744]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+748]
	mov DWORD PTR [esp+20], eax
	mov eax, esp
	add eax, 28
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [eax+640], ebx
	mov DWORD PTR [eax+644], esi
	mov DWORD PTR [eax+648], edi
	mov eax, DWORD PTR [esp+8]
	mov ecx, DWORD PTR [esp+12]
	or ecx, eax
	je 20f
	sub eax, 1
	and eax, 7
	add eax, 1
20:
	mov ecx, 8
	sub ecx, eax
	mov edx, DWORD PTR [esp+20]
	cmp edx, ecx
	jb 21f
	jmp 22f
21:
	mov ecx, edx
22:
	mov esi, DWORD PTR [esp+16]
	mov edi, DWORD PTR [esp+4]
	add edi, 408
	add edi, eax
	test ecx, ecx
	je 23f
24:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [edi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 24b
23:
	mov eax, DWORD PTR [esp+8]
	mov ecx, DWORD PTR [esp+12]
	or ecx, eax
	je 25f
	sub eax, 1
	and eax, 7
	add eax, 1
25:
	mov ecx, 8
	sub ecx, eax
	mov edx, DWORD PTR [esp+20]
	cmp edx, ecx
	jb 26f
	jmp 27f
26:
	mov ecx, edx
27:
	mov esi, 0
	mov edx, DWORD PTR [esp+20]
	sub edx, ecx
	je 28f
	mov esi, 1
28:
	mov eax, DWORD PTR [esp+4]
	mov edx, eax
	add edx, 400
	mov ebx, eax
	add ebx, 408
	mov edi, DWORD PTR [esp+24]
	call {vg_cmac_triple_des_chain_ssse3}
	mov eax, DWORD PTR [esp+8]
	mov ecx, DWORD PTR [esp+12]
	or ecx, eax
	je 29f
	sub eax, 1
	and eax, 7
	add eax, 1
29:
	mov ecx, 8
	sub ecx, eax
	mov edx, DWORD PTR [esp+20]
	cmp edx, ecx
	jb 210f
	jmp 211f
210:
	mov ecx, edx
211:
	mov ebx, ecx
	mov ecx, 0
	mov edx, DWORD PTR [esp+20]
	sub edx, ebx
	je 212f
	mov ecx, edx
	sub ecx, 1
	mov eax, ecx
	and eax, 7
	sub ecx, eax
	mov eax, ebx
	mov ebx, DWORD PTR [esp+16]
	add ebx, eax
	jmp 213f
212:
	mov ebx, DWORD PTR [esp+4]
	add ebx, 408
213:
	mov esi, ecx
	shr esi, 3
	mov eax, DWORD PTR [esp+4]
	mov edx, eax
	add edx, 400
	mov edi, DWORD PTR [esp+24]
	call {vg_cmac_triple_des_chain_ssse3}
	mov eax, DWORD PTR [esp+8]
	mov ecx, DWORD PTR [esp+12]
	or ecx, eax
	je 214f
	sub eax, 1
	and eax, 7
	add eax, 1
214:
	mov ecx, 8
	sub ecx, eax
	mov edx, DWORD PTR [esp+20]
	cmp edx, ecx
	jb 215f
	jmp 216f
215:
	mov ecx, edx
216:
	mov esi, DWORD PTR [esp+16]
	add esi, ecx
	sub edx, ecx
	je 217f
	sub edx, 1
	mov ecx, edx
	and ecx, 7
	sub edx, ecx
	add esi, edx
	add ecx, 1
	jmp 218f
217:
	mov ecx, 0
218:
	mov edi, DWORD PTR [esp+4]
	add edi, 408
	test ecx, ecx
	je 219f
220:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [edi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 220b
219:
	mov eax, DWORD PTR [esp+24]
	mov ebx, DWORD PTR [eax+640]
	mov esi, DWORD PTR [eax+644]
	mov edi, DWORD PTR [eax+648]
	lea esp, [esp+728]
	pxor xmm0, xmm0
	lea esp, [esp-752]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	movdqu XMMWORD PTR [esp+96], xmm0
	movdqu XMMWORD PTR [esp+112], xmm0
	movdqu XMMWORD PTR [esp+128], xmm0
	movdqu XMMWORD PTR [esp+144], xmm0
	movdqu XMMWORD PTR [esp+160], xmm0
	movdqu XMMWORD PTR [esp+176], xmm0
	movdqu XMMWORD PTR [esp+192], xmm0
	movdqu XMMWORD PTR [esp+208], xmm0
	movdqu XMMWORD PTR [esp+224], xmm0
	movdqu XMMWORD PTR [esp+240], xmm0
	movdqu XMMWORD PTR [esp+256], xmm0
	movdqu XMMWORD PTR [esp+272], xmm0
	movdqu XMMWORD PTR [esp+288], xmm0
	movdqu XMMWORD PTR [esp+304], xmm0
	movdqu XMMWORD PTR [esp+320], xmm0
	movdqu XMMWORD PTR [esp+336], xmm0
	movdqu XMMWORD PTR [esp+352], xmm0
	movdqu XMMWORD PTR [esp+368], xmm0
	movdqu XMMWORD PTR [esp+384], xmm0
	movdqu XMMWORD PTR [esp+400], xmm0
	movdqu XMMWORD PTR [esp+416], xmm0
	movdqu XMMWORD PTR [esp+432], xmm0
	movdqu XMMWORD PTR [esp+448], xmm0
	movdqu XMMWORD PTR [esp+464], xmm0
	movdqu XMMWORD PTR [esp+480], xmm0
	movdqu XMMWORD PTR [esp+496], xmm0
	movdqu XMMWORD PTR [esp+512], xmm0
	movdqu XMMWORD PTR [esp+528], xmm0
	movdqu XMMWORD PTR [esp+544], xmm0
	movdqu XMMWORD PTR [esp+560], xmm0
	movdqu XMMWORD PTR [esp+576], xmm0
	movdqu XMMWORD PTR [esp+592], xmm0
	movdqu XMMWORD PTR [esp+608], xmm0
	movdqu XMMWORD PTR [esp+624], xmm0
	movdqu XMMWORD PTR [esp+640], xmm0
	movdqu XMMWORD PTR [esp+656], xmm0
	movdqu XMMWORD PTR [esp+672], xmm0
	movdqu XMMWORD PTR [esp+688], xmm0
	movdqu XMMWORD PTR [esp+704], xmm0
	movdqu XMMWORD PTR [esp+720], xmm0
	movdqu XMMWORD PTR [esp+736], xmm0
	lea esp, [esp+752]
	mov eax, 0
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6

vg_cmac_triple_des_absorb:
	push ebp
	mov ebp, esp
	lea esp, [esp-28]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+52]
	mov DWORD PTR [esp+20], eax
	lea esp, [esp-716]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+720]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+724]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+728]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+732]
	mov DWORD PTR [esp+16], eax
	mov eax, DWORD PTR [esp+736]
	mov DWORD PTR [esp+20], eax
	mov eax, esp
	add eax, 28
	mov DWORD PTR [esp+24], eax
	mov eax, DWORD PTR [esp+24]
	mov DWORD PTR [eax+640], ebx
	mov DWORD PTR [eax+644], esi
	mov DWORD PTR [eax+648], edi
	mov eax, DWORD PTR [esp+8]
	mov ecx, DWORD PTR [esp+12]
	or ecx, eax
	je 20f
	sub eax, 1
	and eax, 7
	add eax, 1
20:
	mov ecx, 8
	sub ecx, eax
	mov edx, DWORD PTR [esp+20]
	cmp edx, ecx
	jb 21f
	jmp 22f
21:
	mov ecx, edx
22:
	mov esi, DWORD PTR [esp+16]
	mov edi, DWORD PTR [esp+4]
	add edi, 408
	add edi, eax
	test ecx, ecx
	je 23f
24:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [edi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 24b
23:
	mov eax, DWORD PTR [esp+8]
	mov ecx, DWORD PTR [esp+12]
	or ecx, eax
	je 25f
	sub eax, 1
	and eax, 7
	add eax, 1
25:
	mov ecx, 8
	sub ecx, eax
	mov edx, DWORD PTR [esp+20]
	cmp edx, ecx
	jb 26f
	jmp 27f
26:
	mov ecx, edx
27:
	mov esi, 0
	mov edx, DWORD PTR [esp+20]
	sub edx, ecx
	je 28f
	mov esi, 1
28:
	mov eax, DWORD PTR [esp+4]
	mov edx, eax
	add edx, 400
	mov ebx, eax
	add ebx, 408
	mov edi, DWORD PTR [esp+24]
	push edi
	push esi
	push ebx
	push edx
	push eax
	push ecx
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+84], ebx
	mov DWORD PTR [eax+88], esi
	mov DWORD PTR [eax+92], edi
	mov esi, DWORD PTR [esp+4]
	mov edi, DWORD PTR [esp+12]
	mov ebx, DWORD PTR [esp+16]
	cmp ebx, 0
	je 29f
210:
	mov ecx, DWORD PTR [esp+8]
	mov eax, DWORD PTR [ecx]
	mov edx, DWORD PTR [ecx+4]
	xor eax, DWORD PTR [edi]
	xor edx, DWORD PTR [edi+4]
	mov DWORD PTR [ecx], eax
	mov DWORD PTR [ecx+4], edx
	mov edx, esi
	mov eax, DWORD PTR [esp+20]
	push eax
	push ecx
	push edx
	call {vg_triple_des_encrypt_block}
	pop eax
	pop eax
	pop eax
	add edi, 8
	sub ebx, 1
	jne 210b
29:
	mov eax, DWORD PTR [esp+20]
	mov ebx, DWORD PTR [eax+84]
	mov esi, DWORD PTR [eax+88]
	mov edi, DWORD PTR [eax+92]
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+8]
	mov ecx, DWORD PTR [esp+12]
	or ecx, eax
	je 211f
	sub eax, 1
	and eax, 7
	add eax, 1
211:
	mov ecx, 8
	sub ecx, eax
	mov edx, DWORD PTR [esp+20]
	cmp edx, ecx
	jb 212f
	jmp 213f
212:
	mov ecx, edx
213:
	mov ebx, ecx
	mov ecx, 0
	mov edx, DWORD PTR [esp+20]
	sub edx, ebx
	je 214f
	mov ecx, edx
	sub ecx, 1
	mov eax, ecx
	and eax, 7
	sub ecx, eax
	mov eax, ebx
	mov ebx, DWORD PTR [esp+16]
	add ebx, eax
	jmp 215f
214:
	mov ebx, DWORD PTR [esp+4]
	add ebx, 408
215:
	mov esi, ecx
	shr esi, 3
	mov eax, DWORD PTR [esp+4]
	mov edx, eax
	add edx, 400
	mov edi, DWORD PTR [esp+24]
	push edi
	push esi
	push ebx
	push edx
	push eax
	push ecx
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+84], ebx
	mov DWORD PTR [eax+88], esi
	mov DWORD PTR [eax+92], edi
	mov esi, DWORD PTR [esp+4]
	mov edi, DWORD PTR [esp+12]
	mov ebx, DWORD PTR [esp+16]
	cmp ebx, 0
	je 216f
217:
	mov ecx, DWORD PTR [esp+8]
	mov eax, DWORD PTR [ecx]
	mov edx, DWORD PTR [ecx+4]
	xor eax, DWORD PTR [edi]
	xor edx, DWORD PTR [edi+4]
	mov DWORD PTR [ecx], eax
	mov DWORD PTR [ecx+4], edx
	mov edx, esi
	mov eax, DWORD PTR [esp+20]
	push eax
	push ecx
	push edx
	call {vg_triple_des_encrypt_block}
	pop eax
	pop eax
	pop eax
	add edi, 8
	sub ebx, 1
	jne 217b
216:
	mov eax, DWORD PTR [esp+20]
	mov ebx, DWORD PTR [eax+84]
	mov esi, DWORD PTR [eax+88]
	mov edi, DWORD PTR [eax+92]
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+8]
	mov ecx, DWORD PTR [esp+12]
	or ecx, eax
	je 218f
	sub eax, 1
	and eax, 7
	add eax, 1
218:
	mov ecx, 8
	sub ecx, eax
	mov edx, DWORD PTR [esp+20]
	cmp edx, ecx
	jb 219f
	jmp 220f
219:
	mov ecx, edx
220:
	mov esi, DWORD PTR [esp+16]
	add esi, ecx
	sub edx, ecx
	je 221f
	sub edx, 1
	mov ecx, edx
	and ecx, 7
	sub edx, ecx
	add esi, edx
	add ecx, 1
	jmp 222f
221:
	mov ecx, 0
222:
	mov edi, DWORD PTR [esp+4]
	add edi, 408
	test ecx, ecx
	je 223f
224:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [edi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 224b
223:
	mov eax, DWORD PTR [esp+24]
	mov ebx, DWORD PTR [eax+640]
	mov esi, DWORD PTR [eax+644]
	mov edi, DWORD PTR [eax+648]
	lea esp, [esp+716]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-756]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	movdqu XMMWORD PTR [esp+96], xmm0
	movdqu XMMWORD PTR [esp+112], xmm0
	movdqu XMMWORD PTR [esp+128], xmm0
	movdqu XMMWORD PTR [esp+144], xmm0
	movdqu XMMWORD PTR [esp+160], xmm0
	movdqu XMMWORD PTR [esp+176], xmm0
	movdqu XMMWORD PTR [esp+192], xmm0
	movdqu XMMWORD PTR [esp+208], xmm0
	movdqu XMMWORD PTR [esp+224], xmm0
	movdqu XMMWORD PTR [esp+240], xmm0
	movdqu XMMWORD PTR [esp+256], xmm0
	movdqu XMMWORD PTR [esp+272], xmm0
	movdqu XMMWORD PTR [esp+288], xmm0
	movdqu XMMWORD PTR [esp+304], xmm0
	movdqu XMMWORD PTR [esp+320], xmm0
	movdqu XMMWORD PTR [esp+336], xmm0
	movdqu XMMWORD PTR [esp+352], xmm0
	movdqu XMMWORD PTR [esp+368], xmm0
	movdqu XMMWORD PTR [esp+384], xmm0
	movdqu XMMWORD PTR [esp+400], xmm0
	movdqu XMMWORD PTR [esp+416], xmm0
	movdqu XMMWORD PTR [esp+432], xmm0
	movdqu XMMWORD PTR [esp+448], xmm0
	movdqu XMMWORD PTR [esp+464], xmm0
	movdqu XMMWORD PTR [esp+480], xmm0
	movdqu XMMWORD PTR [esp+496], xmm0
	movdqu XMMWORD PTR [esp+512], xmm0
	movdqu XMMWORD PTR [esp+528], xmm0
	movdqu XMMWORD PTR [esp+544], xmm0
	movdqu XMMWORD PTR [esp+560], xmm0
	movdqu XMMWORD PTR [esp+576], xmm0
	movdqu XMMWORD PTR [esp+592], xmm0
	movdqu XMMWORD PTR [esp+608], xmm0
	movdqu XMMWORD PTR [esp+624], xmm0
	movdqu XMMWORD PTR [esp+640], xmm0
	movdqu XMMWORD PTR [esp+656], xmm0
	movdqu XMMWORD PTR [esp+672], xmm0
	movdqu XMMWORD PTR [esp+688], xmm0
	movdqu XMMWORD PTR [esp+704], xmm0
	movdqu XMMWORD PTR [esp+720], xmm0
	movdqu XMMWORD PTR [esp+736], xmm0
	mov DWORD PTR [esp+752], ecx
	lea esp, [esp+756]
	mov eax, 0
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6

vg_cmac_triple_des_finish_ssse3:
	push ebp
	mov ebp, esp
	lea esp, [esp-28]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [esp+16], eax
	lea esp, [esp-724]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+728]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+732]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+736]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+740]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+640], ebx
	mov DWORD PTR [eax+644], esi
	mov DWORD PTR [eax+648], edi
	mov esi, DWORD PTR [esp+4]
	add esi, 400
	mov edi, DWORD PTR [esp+16]
	mov ecx, 8
	test ecx, ecx
	je 20f
21:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [edi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 21b
20:
	mov esi, DWORD PTR [esp+8]
	mov ecx, DWORD PTR [esp+12]
	or ecx, esi
	je 22f
	sub esi, 1
	and esi, 7
	add esi, 1
22:
	mov eax, DWORD PTR [esp+4]
	mov edx, DWORD PTR [esp+16]
	mov ebx, eax
	add ebx, 408
	mov edi, DWORD PTR [esp+20]
	mov DWORD PTR [edi+472], ebx
	mov DWORD PTR [edi+476], esi
	mov DWORD PTR [edi+480], eax
	mov DWORD PTR [edi+484], edx
	cmp esi, 8
	je 23f
	mov eax, 0
	mov DWORD PTR [edi+464], eax
	mov DWORD PTR [edi+468], eax
	cmp esi, 1
	jb 25f
	movzx eax, BYTE PTR [ebx]
	mov BYTE PTR [edi+464], al
25:
	cmp esi, 2
	jb 26f
	movzx eax, BYTE PTR [ebx+1]
	mov BYTE PTR [edi+465], al
26:
	cmp esi, 3
	jb 27f
	movzx eax, BYTE PTR [ebx+2]
	mov BYTE PTR [edi+466], al
27:
	cmp esi, 4
	jb 28f
	movzx eax, BYTE PTR [ebx+3]
	mov BYTE PTR [edi+467], al
28:
	cmp esi, 5
	jb 29f
	movzx eax, BYTE PTR [ebx+4]
	mov BYTE PTR [edi+468], al
29:
	cmp esi, 6
	jb 210f
	movzx eax, BYTE PTR [ebx+5]
	mov BYTE PTR [edi+469], al
210:
	cmp esi, 7
	jb 211f
	movzx eax, BYTE PTR [ebx+6]
	mov BYTE PTR [edi+470], al
211:
	mov ecx, edi
	add ecx, esi
	mov eax, 128
	mov BYTE PTR [ecx+464], al
	mov eax, DWORD PTR [edi+464]
	mov edx, DWORD PTR [edi+468]
	mov ecx, DWORD PTR [edi+480]
	xor eax, DWORD PTR [ecx+392]
	xor edx, DWORD PTR [ecx+396]
	jmp 24f
23:
	mov eax, DWORD PTR [ebx]
	mov edx, DWORD PTR [ebx+4]
	mov ecx, DWORD PTR [edi+480]
	xor eax, DWORD PTR [ecx+384]
	xor edx, DWORD PTR [ecx+388]
24:
	mov DWORD PTR [edi+464], eax
	mov DWORD PTR [edi+468], edx
	mov eax, DWORD PTR [edi+480]
	mov edx, DWORD PTR [edi+484]
	mov ebx, edi
	add ebx, 464
	mov esi, 1
	call {vg_cmac_triple_des_chain_ssse3}
	mov ebx, DWORD PTR [edi+472]
	mov esi, DWORD PTR [edi+476]
	mov eax, DWORD PTR [esp+20]
	mov ebx, DWORD PTR [eax+640]
	mov esi, DWORD PTR [eax+644]
	mov edi, DWORD PTR [eax+648]
	lea esp, [esp+724]
	pxor xmm0, xmm0
	mov ecx, 0
	lea esp, [esp-748]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	movdqu XMMWORD PTR [esp+96], xmm0
	movdqu XMMWORD PTR [esp+112], xmm0
	movdqu XMMWORD PTR [esp+128], xmm0
	movdqu XMMWORD PTR [esp+144], xmm0
	movdqu XMMWORD PTR [esp+160], xmm0
	movdqu XMMWORD PTR [esp+176], xmm0
	movdqu XMMWORD PTR [esp+192], xmm0
	movdqu XMMWORD PTR [esp+208], xmm0
	movdqu XMMWORD PTR [esp+224], xmm0
	movdqu XMMWORD PTR [esp+240], xmm0
	movdqu XMMWORD PTR [esp+256], xmm0
	movdqu XMMWORD PTR [esp+272], xmm0
	movdqu XMMWORD PTR [esp+288], xmm0
	movdqu XMMWORD PTR [esp+304], xmm0
	movdqu XMMWORD PTR [esp+320], xmm0
	movdqu XMMWORD PTR [esp+336], xmm0
	movdqu XMMWORD PTR [esp+352], xmm0
	movdqu XMMWORD PTR [esp+368], xmm0
	movdqu XMMWORD PTR [esp+384], xmm0
	movdqu XMMWORD PTR [esp+400], xmm0
	movdqu XMMWORD PTR [esp+416], xmm0
	movdqu XMMWORD PTR [esp+432], xmm0
	movdqu XMMWORD PTR [esp+448], xmm0
	movdqu XMMWORD PTR [esp+464], xmm0
	movdqu XMMWORD PTR [esp+480], xmm0
	movdqu XMMWORD PTR [esp+496], xmm0
	movdqu XMMWORD PTR [esp+512], xmm0
	movdqu XMMWORD PTR [esp+528], xmm0
	movdqu XMMWORD PTR [esp+544], xmm0
	movdqu XMMWORD PTR [esp+560], xmm0
	movdqu XMMWORD PTR [esp+576], xmm0
	movdqu XMMWORD PTR [esp+592], xmm0
	movdqu XMMWORD PTR [esp+608], xmm0
	movdqu XMMWORD PTR [esp+624], xmm0
	movdqu XMMWORD PTR [esp+640], xmm0
	movdqu XMMWORD PTR [esp+656], xmm0
	movdqu XMMWORD PTR [esp+672], xmm0
	movdqu XMMWORD PTR [esp+688], xmm0
	movdqu XMMWORD PTR [esp+704], xmm0
	movdqu XMMWORD PTR [esp+720], xmm0
	mov DWORD PTR [esp+736], ecx
	mov DWORD PTR [esp+740], ecx
	mov DWORD PTR [esp+744], ecx
	lea esp, [esp+748]
	mov eax, 0
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6

vg_cmac_triple_des_finish:
	push ebp
	mov ebp, esp
	lea esp, [esp-28]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+36]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+40]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+44]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+48]
	mov DWORD PTR [esp+16], eax
	lea esp, [esp-712]
	test byte ptr [esp], 0
	mov eax, DWORD PTR [esp+716]
	mov DWORD PTR [esp+4], eax
	mov eax, DWORD PTR [esp+720]
	mov DWORD PTR [esp+8], eax
	mov eax, DWORD PTR [esp+724]
	mov DWORD PTR [esp+12], eax
	mov eax, DWORD PTR [esp+728]
	mov DWORD PTR [esp+16], eax
	mov eax, esp
	add eax, 24
	mov DWORD PTR [esp+20], eax
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+640], ebx
	mov DWORD PTR [eax+644], esi
	mov DWORD PTR [eax+648], edi
	mov esi, DWORD PTR [esp+4]
	add esi, 400
	mov edi, DWORD PTR [esp+16]
	mov ecx, 8
	test ecx, ecx
	je 20f
21:
	movzx eax, BYTE PTR [esi]
	mov BYTE PTR [edi], al
	add esi, 1
	add edi, 1
	sub ecx, 1
	jne 21b
20:
	mov esi, DWORD PTR [esp+8]
	mov ecx, DWORD PTR [esp+12]
	or ecx, esi
	je 22f
	sub esi, 1
	and esi, 7
	add esi, 1
22:
	mov eax, DWORD PTR [esp+4]
	mov edx, DWORD PTR [esp+16]
	mov ebx, eax
	add ebx, 408
	mov edi, DWORD PTR [esp+20]
	push edi
	push esi
	push ebx
	push edx
	push eax
	push ecx
	mov eax, DWORD PTR [esp+20]
	mov DWORD PTR [eax+84], ebx
	mov DWORD PTR [eax+88], esi
	mov DWORD PTR [eax+92], edi
	mov esi, DWORD PTR [esp+4]
	mov eax, DWORD PTR [esp+16]
	cmp eax, 8
	je 23f
	mov edi, DWORD PTR [esp+20]
	add edi, 136
	mov eax, 0
	mov DWORD PTR [edi], eax
	mov DWORD PTR [edi+4], eax
	mov ecx, DWORD PTR [esp+12]
	mov edx, DWORD PTR [esp+16]
	cmp edx, 0
	je 25f
26:
	movzx eax, BYTE PTR [ecx]
	mov BYTE PTR [edi], al
	add ecx, 1
	add edi, 1
	sub edx, 1
	jne 26b
25:
	mov eax, 128
	mov BYTE PTR [edi], al
	mov edx, DWORD PTR [esp+20]
	mov eax, DWORD PTR [edx+136]
	mov edx, DWORD PTR [edx+140]
	xor eax, DWORD PTR [esi+392]
	xor edx, DWORD PTR [esi+396]
	jmp 24f
23:
	mov ecx, DWORD PTR [esp+12]
	mov eax, DWORD PTR [ecx]
	mov edx, DWORD PTR [ecx+4]
	xor eax, DWORD PTR [esi+384]
	xor edx, DWORD PTR [esi+388]
24:
	mov ecx, DWORD PTR [esp+8]
	xor eax, DWORD PTR [ecx]
	xor edx, DWORD PTR [ecx+4]
	mov DWORD PTR [ecx], eax
	mov DWORD PTR [ecx+4], edx
	mov edx, esi
	mov eax, DWORD PTR [esp+20]
	push eax
	push ecx
	push edx
	call {vg_triple_des_encrypt_block}
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+20]
	mov ebx, DWORD PTR [eax+84]
	mov esi, DWORD PTR [eax+88]
	mov edi, DWORD PTR [eax+92]
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	pop eax
	mov eax, DWORD PTR [esp+20]
	mov ebx, DWORD PTR [eax+640]
	mov esi, DWORD PTR [eax+644]
	mov edi, DWORD PTR [eax+648]
	lea esp, [esp+712]
	pxor xmm0, xmm0
	lea esp, [esp-752]
	test byte ptr [esp], 0
	movdqu XMMWORD PTR [esp], xmm0
	movdqu XMMWORD PTR [esp+16], xmm0
	movdqu XMMWORD PTR [esp+32], xmm0
	movdqu XMMWORD PTR [esp+48], xmm0
	movdqu XMMWORD PTR [esp+64], xmm0
	movdqu XMMWORD PTR [esp+80], xmm0
	movdqu XMMWORD PTR [esp+96], xmm0
	movdqu XMMWORD PTR [esp+112], xmm0
	movdqu XMMWORD PTR [esp+128], xmm0
	movdqu XMMWORD PTR [esp+144], xmm0
	movdqu XMMWORD PTR [esp+160], xmm0
	movdqu XMMWORD PTR [esp+176], xmm0
	movdqu XMMWORD PTR [esp+192], xmm0
	movdqu XMMWORD PTR [esp+208], xmm0
	movdqu XMMWORD PTR [esp+224], xmm0
	movdqu XMMWORD PTR [esp+240], xmm0
	movdqu XMMWORD PTR [esp+256], xmm0
	movdqu XMMWORD PTR [esp+272], xmm0
	movdqu XMMWORD PTR [esp+288], xmm0
	movdqu XMMWORD PTR [esp+304], xmm0
	movdqu XMMWORD PTR [esp+320], xmm0
	movdqu XMMWORD PTR [esp+336], xmm0
	movdqu XMMWORD PTR [esp+352], xmm0
	movdqu XMMWORD PTR [esp+368], xmm0
	movdqu XMMWORD PTR [esp+384], xmm0
	movdqu XMMWORD PTR [esp+400], xmm0
	movdqu XMMWORD PTR [esp+416], xmm0
	movdqu XMMWORD PTR [esp+432], xmm0
	movdqu XMMWORD PTR [esp+448], xmm0
	movdqu XMMWORD PTR [esp+464], xmm0
	movdqu XMMWORD PTR [esp+480], xmm0
	movdqu XMMWORD PTR [esp+496], xmm0
	movdqu XMMWORD PTR [esp+512], xmm0
	movdqu XMMWORD PTR [esp+528], xmm0
	movdqu XMMWORD PTR [esp+544], xmm0
	movdqu XMMWORD PTR [esp+560], xmm0
	movdqu XMMWORD PTR [esp+576], xmm0
	movdqu XMMWORD PTR [esp+592], xmm0
	movdqu XMMWORD PTR [esp+608], xmm0
	movdqu XMMWORD PTR [esp+624], xmm0
	movdqu XMMWORD PTR [esp+640], xmm0
	movdqu XMMWORD PTR [esp+656], xmm0
	movdqu XMMWORD PTR [esp+672], xmm0
	movdqu XMMWORD PTR [esp+688], xmm0
	movdqu XMMWORD PTR [esp+704], xmm0
	movdqu XMMWORD PTR [esp+720], xmm0
	movdqu XMMWORD PTR [esp+736], xmm0
	lea esp, [esp+752]
	mov eax, 0
	mov edx, 0
	xor ecx, ecx
	pxor xmm0, xmm0
	pxor xmm1, xmm1
	pxor xmm2, xmm2
	pxor xmm3, xmm3
	pxor xmm4, xmm4
	pxor xmm5, xmm5
	pxor xmm6, xmm6
	pxor xmm7, xmm7
	lea esp, [esp+28]
	pop ebp
	ret
	.p2align 6
