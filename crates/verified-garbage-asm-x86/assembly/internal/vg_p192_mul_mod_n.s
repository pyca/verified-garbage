// The functions of `src/internal/vg_p192_mul_mod_n.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_p192_mul_mod_n:
	mov eax, DWORD PTR [esp+4]
	mov DWORD PTR [eax+3980], ebx
	mov DWORD PTR [eax+3984], esi
	mov DWORD PTR [eax+3988], edi
	mov DWORD PTR [eax+3992], ebp
	mov ebx, eax
	mov esi, DWORD PTR [esp+16]
	add esi, ebx
	mov edi, DWORD PTR [esp+12]
	add edi, ebx
	cmp edi, esi
	je 20f
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebx+3904], eax
	mov eax, DWORD PTR [edi+4]
	mov DWORD PTR [ebx+3908], eax
	mov eax, DWORD PTR [edi+8]
	mov DWORD PTR [ebx+3912], eax
	mov eax, DWORD PTR [edi+12]
	mov DWORD PTR [ebx+3916], eax
	mov eax, DWORD PTR [edi+16]
	mov DWORD PTR [ebx+3920], eax
	mov eax, DWORD PTR [edi+20]
	mov DWORD PTR [ebx+3924], eax
	mov eax, DWORD PTR [esi]
	mov DWORD PTR [ebx+3956], eax
	mov eax, DWORD PTR [esi+4]
	mov DWORD PTR [ebx+3960], eax
	mov eax, DWORD PTR [esi+8]
	mov DWORD PTR [ebx+3964], eax
	mov eax, DWORD PTR [esi+12]
	mov DWORD PTR [ebx+3968], eax
	mov eax, DWORD PTR [esi+16]
	mov DWORD PTR [ebx+3972], eax
	mov eax, DWORD PTR [esi+20]
	mov DWORD PTR [ebx+3976], eax
	mov edi, ebx
	mov ebx, 0
	mov ecx, 0
	mov esi, 0
	mov eax, DWORD PTR [edi+3904]
	mov edx, DWORD PTR [edi+3956]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, ebx
	mov edx, 232509231
	mul edx
	mov DWORD PTR [edi+3928], eax
	mov edx, -1261295567
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+3904]
	mov edx, DWORD PTR [edi+3960]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3908]
	mov edx, DWORD PTR [edi+3956]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3928]
	mov edx, 342608305
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, ebx
	mov edx, 232509231
	mul edx
	mov DWORD PTR [edi+3932], eax
	mov edx, -1261295567
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+3904]
	mov edx, DWORD PTR [edi+3964]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3908]
	mov edx, DWORD PTR [edi+3960]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3912]
	mov edx, DWORD PTR [edi+3956]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3928]
	mov edx, -1713440714
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3932]
	mov edx, 342608305
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, ebx
	mov edx, 232509231
	mul edx
	mov DWORD PTR [edi+3936], eax
	mov edx, -1261295567
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+3904]
	mov edx, DWORD PTR [edi+3968]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3908]
	mov edx, DWORD PTR [edi+3964]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3912]
	mov edx, DWORD PTR [edi+3960]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3916]
	mov edx, DWORD PTR [edi+3956]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3928]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3932]
	mov edx, -1713440714
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3936]
	mov edx, 342608305
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, ebx
	mov edx, 232509231
	mul edx
	mov DWORD PTR [edi+3940], eax
	mov edx, -1261295567
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+3904]
	mov edx, DWORD PTR [edi+3972]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3908]
	mov edx, DWORD PTR [edi+3968]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3912]
	mov edx, DWORD PTR [edi+3964]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3916]
	mov edx, DWORD PTR [edi+3960]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3920]
	mov edx, DWORD PTR [edi+3956]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3928]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3932]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3936]
	mov edx, -1713440714
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3940]
	mov edx, 342608305
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, ebx
	mov edx, 232509231
	mul edx
	mov DWORD PTR [edi+3944], eax
	mov edx, -1261295567
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+3904]
	mov edx, DWORD PTR [edi+3976]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3908]
	mov edx, DWORD PTR [edi+3972]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3912]
	mov edx, DWORD PTR [edi+3968]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3916]
	mov edx, DWORD PTR [edi+3964]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3920]
	mov edx, DWORD PTR [edi+3960]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3924]
	mov edx, DWORD PTR [edi+3956]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3928]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3932]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3936]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3940]
	mov edx, -1713440714
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3944]
	mov edx, 342608305
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, ebx
	mov edx, 232509231
	mul edx
	mov DWORD PTR [edi+3948], eax
	mov edx, -1261295567
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+3908]
	mov edx, DWORD PTR [edi+3976]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3912]
	mov edx, DWORD PTR [edi+3972]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3916]
	mov edx, DWORD PTR [edi+3968]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3920]
	mov edx, DWORD PTR [edi+3964]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3924]
	mov edx, DWORD PTR [edi+3960]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3932]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3936]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3940]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3944]
	mov edx, -1713440714
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3948]
	mov edx, 342608305
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+3928], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+3912]
	mov edx, DWORD PTR [edi+3976]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3916]
	mov edx, DWORD PTR [edi+3972]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3920]
	mov edx, DWORD PTR [edi+3968]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3924]
	mov edx, DWORD PTR [edi+3964]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3936]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3940]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3944]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3948]
	mov edx, -1713440714
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+3932], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+3916]
	mov edx, DWORD PTR [edi+3976]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3920]
	mov edx, DWORD PTR [edi+3972]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3924]
	mov edx, DWORD PTR [edi+3968]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3940]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3944]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3948]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+3936], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+3920]
	mov edx, DWORD PTR [edi+3976]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3924]
	mov edx, DWORD PTR [edi+3972]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3944]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3948]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+3940], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+3924]
	mov edx, DWORD PTR [edi+3976]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3948]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+3944], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov DWORD PTR [edi+3948], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov DWORD PTR [edi+3952], ebx
	mov ebx, edi
	jmp 21f
20:
	mov eax, DWORD PTR [edi]
	mov DWORD PTR [ebx+3904], eax
	mov eax, DWORD PTR [edi+4]
	mov DWORD PTR [ebx+3908], eax
	mov eax, DWORD PTR [edi+8]
	mov DWORD PTR [ebx+3912], eax
	mov eax, DWORD PTR [edi+12]
	mov DWORD PTR [ebx+3916], eax
	mov eax, DWORD PTR [edi+16]
	mov DWORD PTR [ebx+3920], eax
	mov eax, DWORD PTR [edi+20]
	mov DWORD PTR [ebx+3924], eax
	mov edi, ebx
	mov ebx, 0
	mov ecx, 0
	mov esi, 0
	mov eax, DWORD PTR [edi+3904]
	mov edx, DWORD PTR [edi+3904]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, ebx
	mov edx, 232509231
	mul edx
	mov DWORD PTR [edi+3928], eax
	mov edx, -1261295567
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+3904]
	mov edx, DWORD PTR [edi+3908]
	mul edx
	add eax, eax
	adc edx, edx
	adc esi, 0
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3928]
	mov edx, 342608305
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, ebx
	mov edx, 232509231
	mul edx
	mov DWORD PTR [edi+3932], eax
	mov edx, -1261295567
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+3904]
	mov edx, DWORD PTR [edi+3912]
	mul edx
	add eax, eax
	adc edx, edx
	adc esi, 0
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3908]
	mov edx, DWORD PTR [edi+3908]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3928]
	mov edx, -1713440714
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3932]
	mov edx, 342608305
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, ebx
	mov edx, 232509231
	mul edx
	mov DWORD PTR [edi+3936], eax
	mov edx, -1261295567
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+3904]
	mov edx, DWORD PTR [edi+3916]
	mul edx
	add eax, eax
	adc edx, edx
	adc esi, 0
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3908]
	mov edx, DWORD PTR [edi+3912]
	mul edx
	add eax, eax
	adc edx, edx
	adc esi, 0
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3928]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3932]
	mov edx, -1713440714
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3936]
	mov edx, 342608305
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, ebx
	mov edx, 232509231
	mul edx
	mov DWORD PTR [edi+3940], eax
	mov edx, -1261295567
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+3904]
	mov edx, DWORD PTR [edi+3920]
	mul edx
	add eax, eax
	adc edx, edx
	adc esi, 0
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3908]
	mov edx, DWORD PTR [edi+3916]
	mul edx
	add eax, eax
	adc edx, edx
	adc esi, 0
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3912]
	mov edx, DWORD PTR [edi+3912]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3928]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3932]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3936]
	mov edx, -1713440714
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3940]
	mov edx, 342608305
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, ebx
	mov edx, 232509231
	mul edx
	mov DWORD PTR [edi+3944], eax
	mov edx, -1261295567
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+3904]
	mov edx, DWORD PTR [edi+3924]
	mul edx
	add eax, eax
	adc edx, edx
	adc esi, 0
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3908]
	mov edx, DWORD PTR [edi+3920]
	mul edx
	add eax, eax
	adc edx, edx
	adc esi, 0
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3912]
	mov edx, DWORD PTR [edi+3916]
	mul edx
	add eax, eax
	adc edx, edx
	adc esi, 0
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3928]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3932]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3936]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3940]
	mov edx, -1713440714
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3944]
	mov edx, 342608305
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, ebx
	mov edx, 232509231
	mul edx
	mov DWORD PTR [edi+3948], eax
	mov edx, -1261295567
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+3908]
	mov edx, DWORD PTR [edi+3924]
	mul edx
	add eax, eax
	adc edx, edx
	adc esi, 0
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3912]
	mov edx, DWORD PTR [edi+3920]
	mul edx
	add eax, eax
	adc edx, edx
	adc esi, 0
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3916]
	mov edx, DWORD PTR [edi+3916]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3932]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3936]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3940]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3944]
	mov edx, -1713440714
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3948]
	mov edx, 342608305
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+3928], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+3912]
	mov edx, DWORD PTR [edi+3924]
	mul edx
	add eax, eax
	adc edx, edx
	adc esi, 0
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3916]
	mov edx, DWORD PTR [edi+3920]
	mul edx
	add eax, eax
	adc edx, edx
	adc esi, 0
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3936]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3940]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3944]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3948]
	mov edx, -1713440714
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+3932], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+3916]
	mov edx, DWORD PTR [edi+3924]
	mul edx
	add eax, eax
	adc edx, edx
	adc esi, 0
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3920]
	mov edx, DWORD PTR [edi+3920]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3940]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3944]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3948]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+3936], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+3920]
	mov edx, DWORD PTR [edi+3924]
	mul edx
	add eax, eax
	adc edx, edx
	adc esi, 0
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3944]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3948]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+3940], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+3924]
	mov edx, DWORD PTR [edi+3924]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+3948]
	mov edx, -1
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+3944], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov DWORD PTR [edi+3948], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov DWORD PTR [edi+3952], ebx
	mov ebx, edi
21:
	mov eax, DWORD PTR [ebx+3928]
	sub eax, -1261295567
	mov DWORD PTR [ebx+3956], eax
	mov eax, DWORD PTR [ebx+3932]
	sbb eax, 342608305
	mov DWORD PTR [ebx+3960], eax
	mov eax, DWORD PTR [ebx+3936]
	sbb eax, -1713440714
	mov DWORD PTR [ebx+3964], eax
	mov eax, DWORD PTR [ebx+3940]
	sbb eax, -1
	mov DWORD PTR [ebx+3968], eax
	mov eax, DWORD PTR [ebx+3944]
	sbb eax, -1
	mov DWORD PTR [ebx+3972], eax
	mov eax, DWORD PTR [ebx+3948]
	sbb eax, -1
	mov DWORD PTR [ebx+3976], eax
	mov eax, DWORD PTR [ebx+3952]
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ecx, DWORD PTR [esp+8]
	add ecx, ebx
	mov esi, DWORD PTR [ebx+3984]
	mov edi, DWORD PTR [ebx+3988]
	mov edx, DWORD PTR [ebx+3928]
	xor edx, DWORD PTR [ebx+3956]
	and edx, eax
	xor edx, DWORD PTR [ebx+3928]
	mov DWORD PTR [ecx], edx
	mov edx, DWORD PTR [ebx+3932]
	xor edx, DWORD PTR [ebx+3960]
	and edx, eax
	xor edx, DWORD PTR [ebx+3932]
	mov DWORD PTR [ecx+4], edx
	mov edx, DWORD PTR [ebx+3936]
	xor edx, DWORD PTR [ebx+3964]
	and edx, eax
	xor edx, DWORD PTR [ebx+3936]
	mov DWORD PTR [ecx+8], edx
	mov edx, DWORD PTR [ebx+3940]
	xor edx, DWORD PTR [ebx+3968]
	and edx, eax
	xor edx, DWORD PTR [ebx+3940]
	mov DWORD PTR [ecx+12], edx
	mov edx, DWORD PTR [ebx+3944]
	xor edx, DWORD PTR [ebx+3972]
	and edx, eax
	xor edx, DWORD PTR [ebx+3944]
	mov DWORD PTR [ecx+16], edx
	mov edx, DWORD PTR [ebx+3948]
	xor edx, DWORD PTR [ebx+3976]
	and edx, eax
	xor edx, DWORD PTR [ebx+3948]
	mov DWORD PTR [ecx+20], edx
	mov ebp, DWORD PTR [ebx+3992]
	mov ebx, DWORD PTR [ebx+3980]
	ret
	.p2align 6
