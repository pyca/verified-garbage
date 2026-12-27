// The functions of `src/internal/vg_ed25519_comb_main.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_comb_main:
	mov eax, 0
	mov DWORD PTR [edi+1168], eax
20:
	mov esi, DWORD PTR [edi+1168]
	mov edx, esi
	add edx, edx
	add edx, edx
	add edx, edx
	add edx, edi
	mov eax, DWORD PTR [edi+1164]
	add edx, eax
	movzx eax, BYTE PTR [edx+3]
	add eax, eax
	movzx ecx, BYTE PTR [edx+2]
	add eax, ecx
	add eax, eax
	movzx ecx, BYTE PTR [edx+1]
	add eax, ecx
	add eax, eax
	movzx ecx, BYTE PTR [edx]
	add eax, ecx
	sub eax, 8
	sbb ecx, ecx
	mov DWORD PTR [edi+1152], ecx
	xor eax, ecx
	sub eax, ecx
	mov ecx, eax
	xor ecx, 0
	sub ecx, 1
	sbb ecx, ecx
	mov DWORD PTR [edi+1024], ecx
	mov ecx, eax
	xor ecx, 1
	sub ecx, 1
	sbb ecx, ecx
	mov DWORD PTR [edi+1028], ecx
	mov ecx, eax
	xor ecx, 2
	sub ecx, 1
	sbb ecx, ecx
	mov DWORD PTR [edi+1032], ecx
	mov ecx, eax
	xor ecx, 3
	sub ecx, 1
	sbb ecx, ecx
	mov DWORD PTR [edi+1036], ecx
	mov ecx, eax
	xor ecx, 4
	sub ecx, 1
	sbb ecx, ecx
	mov DWORD PTR [edi+1040], ecx
	mov ecx, eax
	xor ecx, 5
	sub ecx, 1
	sbb ecx, ecx
	mov DWORD PTR [edi+1044], ecx
	mov ecx, eax
	xor ecx, 6
	sub ecx, 1
	sbb ecx, ecx
	mov DWORD PTR [edi+1048], ecx
	mov ecx, eax
	xor ecx, 7
	sub ecx, 1
	sbb ecx, ecx
	mov DWORD PTR [edi+1052], ecx
	mov ecx, eax
	xor ecx, 8
	sub ecx, 1
	sbb ecx, ecx
	mov DWORD PTR [edi+1056], ecx
	mov eax, esi
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	add eax, eax
	mov ecx, DWORD PTR [edi+1160]
	add ecx, eax
	add ecx, eax
	add ecx, eax
	mov ebx, DWORD PTR [edi+1024]
	and ebx, 1
	mov eax, DWORD PTR [ecx]
	and eax, DWORD PTR [edi+1028]
	or ebx, eax
	mov eax, DWORD PTR [ecx+32]
	and eax, DWORD PTR [edi+1032]
	or ebx, eax
	mov eax, DWORD PTR [ecx+64]
	and eax, DWORD PTR [edi+1036]
	or ebx, eax
	mov eax, DWORD PTR [ecx+96]
	and eax, DWORD PTR [edi+1040]
	or ebx, eax
	mov eax, DWORD PTR [ecx+128]
	and eax, DWORD PTR [edi+1044]
	or ebx, eax
	mov eax, DWORD PTR [ecx+160]
	and eax, DWORD PTR [edi+1048]
	or ebx, eax
	mov eax, DWORD PTR [ecx+192]
	and eax, DWORD PTR [edi+1052]
	or ebx, eax
	mov eax, DWORD PTR [ecx+224]
	and eax, DWORD PTR [edi+1056]
	or ebx, eax
	mov DWORD PTR [edi+192], ebx
	mov ebx, 0
	mov eax, DWORD PTR [ecx+4]
	and eax, DWORD PTR [edi+1028]
	or ebx, eax
	mov eax, DWORD PTR [ecx+36]
	and eax, DWORD PTR [edi+1032]
	or ebx, eax
	mov eax, DWORD PTR [ecx+68]
	and eax, DWORD PTR [edi+1036]
	or ebx, eax
	mov eax, DWORD PTR [ecx+100]
	and eax, DWORD PTR [edi+1040]
	or ebx, eax
	mov eax, DWORD PTR [ecx+132]
	and eax, DWORD PTR [edi+1044]
	or ebx, eax
	mov eax, DWORD PTR [ecx+164]
	and eax, DWORD PTR [edi+1048]
	or ebx, eax
	mov eax, DWORD PTR [ecx+196]
	and eax, DWORD PTR [edi+1052]
	or ebx, eax
	mov eax, DWORD PTR [ecx+228]
	and eax, DWORD PTR [edi+1056]
	or ebx, eax
	mov DWORD PTR [edi+196], ebx
	mov ebx, 0
	mov eax, DWORD PTR [ecx+8]
	and eax, DWORD PTR [edi+1028]
	or ebx, eax
	mov eax, DWORD PTR [ecx+40]
	and eax, DWORD PTR [edi+1032]
	or ebx, eax
	mov eax, DWORD PTR [ecx+72]
	and eax, DWORD PTR [edi+1036]
	or ebx, eax
	mov eax, DWORD PTR [ecx+104]
	and eax, DWORD PTR [edi+1040]
	or ebx, eax
	mov eax, DWORD PTR [ecx+136]
	and eax, DWORD PTR [edi+1044]
	or ebx, eax
	mov eax, DWORD PTR [ecx+168]
	and eax, DWORD PTR [edi+1048]
	or ebx, eax
	mov eax, DWORD PTR [ecx+200]
	and eax, DWORD PTR [edi+1052]
	or ebx, eax
	mov eax, DWORD PTR [ecx+232]
	and eax, DWORD PTR [edi+1056]
	or ebx, eax
	mov DWORD PTR [edi+200], ebx
	mov ebx, 0
	mov eax, DWORD PTR [ecx+12]
	and eax, DWORD PTR [edi+1028]
	or ebx, eax
	mov eax, DWORD PTR [ecx+44]
	and eax, DWORD PTR [edi+1032]
	or ebx, eax
	mov eax, DWORD PTR [ecx+76]
	and eax, DWORD PTR [edi+1036]
	or ebx, eax
	mov eax, DWORD PTR [ecx+108]
	and eax, DWORD PTR [edi+1040]
	or ebx, eax
	mov eax, DWORD PTR [ecx+140]
	and eax, DWORD PTR [edi+1044]
	or ebx, eax
	mov eax, DWORD PTR [ecx+172]
	and eax, DWORD PTR [edi+1048]
	or ebx, eax
	mov eax, DWORD PTR [ecx+204]
	and eax, DWORD PTR [edi+1052]
	or ebx, eax
	mov eax, DWORD PTR [ecx+236]
	and eax, DWORD PTR [edi+1056]
	or ebx, eax
	mov DWORD PTR [edi+204], ebx
	mov ebx, 0
	mov eax, DWORD PTR [ecx+16]
	and eax, DWORD PTR [edi+1028]
	or ebx, eax
	mov eax, DWORD PTR [ecx+48]
	and eax, DWORD PTR [edi+1032]
	or ebx, eax
	mov eax, DWORD PTR [ecx+80]
	and eax, DWORD PTR [edi+1036]
	or ebx, eax
	mov eax, DWORD PTR [ecx+112]
	and eax, DWORD PTR [edi+1040]
	or ebx, eax
	mov eax, DWORD PTR [ecx+144]
	and eax, DWORD PTR [edi+1044]
	or ebx, eax
	mov eax, DWORD PTR [ecx+176]
	and eax, DWORD PTR [edi+1048]
	or ebx, eax
	mov eax, DWORD PTR [ecx+208]
	and eax, DWORD PTR [edi+1052]
	or ebx, eax
	mov eax, DWORD PTR [ecx+240]
	and eax, DWORD PTR [edi+1056]
	or ebx, eax
	mov DWORD PTR [edi+208], ebx
	mov ebx, 0
	mov eax, DWORD PTR [ecx+20]
	and eax, DWORD PTR [edi+1028]
	or ebx, eax
	mov eax, DWORD PTR [ecx+52]
	and eax, DWORD PTR [edi+1032]
	or ebx, eax
	mov eax, DWORD PTR [ecx+84]
	and eax, DWORD PTR [edi+1036]
	or ebx, eax
	mov eax, DWORD PTR [ecx+116]
	and eax, DWORD PTR [edi+1040]
	or ebx, eax
	mov eax, DWORD PTR [ecx+148]
	and eax, DWORD PTR [edi+1044]
	or ebx, eax
	mov eax, DWORD PTR [ecx+180]
	and eax, DWORD PTR [edi+1048]
	or ebx, eax
	mov eax, DWORD PTR [ecx+212]
	and eax, DWORD PTR [edi+1052]
	or ebx, eax
	mov eax, DWORD PTR [ecx+244]
	and eax, DWORD PTR [edi+1056]
	or ebx, eax
	mov DWORD PTR [edi+212], ebx
	mov ebx, 0
	mov eax, DWORD PTR [ecx+24]
	and eax, DWORD PTR [edi+1028]
	or ebx, eax
	mov eax, DWORD PTR [ecx+56]
	and eax, DWORD PTR [edi+1032]
	or ebx, eax
	mov eax, DWORD PTR [ecx+88]
	and eax, DWORD PTR [edi+1036]
	or ebx, eax
	mov eax, DWORD PTR [ecx+120]
	and eax, DWORD PTR [edi+1040]
	or ebx, eax
	mov eax, DWORD PTR [ecx+152]
	and eax, DWORD PTR [edi+1044]
	or ebx, eax
	mov eax, DWORD PTR [ecx+184]
	and eax, DWORD PTR [edi+1048]
	or ebx, eax
	mov eax, DWORD PTR [ecx+216]
	and eax, DWORD PTR [edi+1052]
	or ebx, eax
	mov eax, DWORD PTR [ecx+248]
	and eax, DWORD PTR [edi+1056]
	or ebx, eax
	mov DWORD PTR [edi+216], ebx
	mov ebx, 0
	mov eax, DWORD PTR [ecx+28]
	and eax, DWORD PTR [edi+1028]
	or ebx, eax
	mov eax, DWORD PTR [ecx+60]
	and eax, DWORD PTR [edi+1032]
	or ebx, eax
	mov eax, DWORD PTR [ecx+92]
	and eax, DWORD PTR [edi+1036]
	or ebx, eax
	mov eax, DWORD PTR [ecx+124]
	and eax, DWORD PTR [edi+1040]
	or ebx, eax
	mov eax, DWORD PTR [ecx+156]
	and eax, DWORD PTR [edi+1044]
	or ebx, eax
	mov eax, DWORD PTR [ecx+188]
	and eax, DWORD PTR [edi+1048]
	or ebx, eax
	mov eax, DWORD PTR [ecx+220]
	and eax, DWORD PTR [edi+1052]
	or ebx, eax
	mov eax, DWORD PTR [ecx+252]
	and eax, DWORD PTR [edi+1056]
	or ebx, eax
	mov DWORD PTR [edi+220], ebx
	mov ebx, DWORD PTR [edi+1024]
	and ebx, 1
	mov eax, DWORD PTR [ecx+256]
	and eax, DWORD PTR [edi+1028]
	or ebx, eax
	mov eax, DWORD PTR [ecx+288]
	and eax, DWORD PTR [edi+1032]
	or ebx, eax
	mov eax, DWORD PTR [ecx+320]
	and eax, DWORD PTR [edi+1036]
	or ebx, eax
	mov eax, DWORD PTR [ecx+352]
	and eax, DWORD PTR [edi+1040]
	or ebx, eax
	mov eax, DWORD PTR [ecx+384]
	and eax, DWORD PTR [edi+1044]
	or ebx, eax
	mov eax, DWORD PTR [ecx+416]
	and eax, DWORD PTR [edi+1048]
	or ebx, eax
	mov eax, DWORD PTR [ecx+448]
	and eax, DWORD PTR [edi+1052]
	or ebx, eax
	mov eax, DWORD PTR [ecx+480]
	and eax, DWORD PTR [edi+1056]
	or ebx, eax
	mov DWORD PTR [edi+224], ebx
	mov ebx, 0
	mov eax, DWORD PTR [ecx+260]
	and eax, DWORD PTR [edi+1028]
	or ebx, eax
	mov eax, DWORD PTR [ecx+292]
	and eax, DWORD PTR [edi+1032]
	or ebx, eax
	mov eax, DWORD PTR [ecx+324]
	and eax, DWORD PTR [edi+1036]
	or ebx, eax
	mov eax, DWORD PTR [ecx+356]
	and eax, DWORD PTR [edi+1040]
	or ebx, eax
	mov eax, DWORD PTR [ecx+388]
	and eax, DWORD PTR [edi+1044]
	or ebx, eax
	mov eax, DWORD PTR [ecx+420]
	and eax, DWORD PTR [edi+1048]
	or ebx, eax
	mov eax, DWORD PTR [ecx+452]
	and eax, DWORD PTR [edi+1052]
	or ebx, eax
	mov eax, DWORD PTR [ecx+484]
	and eax, DWORD PTR [edi+1056]
	or ebx, eax
	mov DWORD PTR [edi+228], ebx
	mov ebx, 0
	mov eax, DWORD PTR [ecx+264]
	and eax, DWORD PTR [edi+1028]
	or ebx, eax
	mov eax, DWORD PTR [ecx+296]
	and eax, DWORD PTR [edi+1032]
	or ebx, eax
	mov eax, DWORD PTR [ecx+328]
	and eax, DWORD PTR [edi+1036]
	or ebx, eax
	mov eax, DWORD PTR [ecx+360]
	and eax, DWORD PTR [edi+1040]
	or ebx, eax
	mov eax, DWORD PTR [ecx+392]
	and eax, DWORD PTR [edi+1044]
	or ebx, eax
	mov eax, DWORD PTR [ecx+424]
	and eax, DWORD PTR [edi+1048]
	or ebx, eax
	mov eax, DWORD PTR [ecx+456]
	and eax, DWORD PTR [edi+1052]
	or ebx, eax
	mov eax, DWORD PTR [ecx+488]
	and eax, DWORD PTR [edi+1056]
	or ebx, eax
	mov DWORD PTR [edi+232], ebx
	mov ebx, 0
	mov eax, DWORD PTR [ecx+268]
	and eax, DWORD PTR [edi+1028]
	or ebx, eax
	mov eax, DWORD PTR [ecx+300]
	and eax, DWORD PTR [edi+1032]
	or ebx, eax
	mov eax, DWORD PTR [ecx+332]
	and eax, DWORD PTR [edi+1036]
	or ebx, eax
	mov eax, DWORD PTR [ecx+364]
	and eax, DWORD PTR [edi+1040]
	or ebx, eax
	mov eax, DWORD PTR [ecx+396]
	and eax, DWORD PTR [edi+1044]
	or ebx, eax
	mov eax, DWORD PTR [ecx+428]
	and eax, DWORD PTR [edi+1048]
	or ebx, eax
	mov eax, DWORD PTR [ecx+460]
	and eax, DWORD PTR [edi+1052]
	or ebx, eax
	mov eax, DWORD PTR [ecx+492]
	and eax, DWORD PTR [edi+1056]
	or ebx, eax
	mov DWORD PTR [edi+236], ebx
	mov ebx, 0
	mov eax, DWORD PTR [ecx+272]
	and eax, DWORD PTR [edi+1028]
	or ebx, eax
	mov eax, DWORD PTR [ecx+304]
	and eax, DWORD PTR [edi+1032]
	or ebx, eax
	mov eax, DWORD PTR [ecx+336]
	and eax, DWORD PTR [edi+1036]
	or ebx, eax
	mov eax, DWORD PTR [ecx+368]
	and eax, DWORD PTR [edi+1040]
	or ebx, eax
	mov eax, DWORD PTR [ecx+400]
	and eax, DWORD PTR [edi+1044]
	or ebx, eax
	mov eax, DWORD PTR [ecx+432]
	and eax, DWORD PTR [edi+1048]
	or ebx, eax
	mov eax, DWORD PTR [ecx+464]
	and eax, DWORD PTR [edi+1052]
	or ebx, eax
	mov eax, DWORD PTR [ecx+496]
	and eax, DWORD PTR [edi+1056]
	or ebx, eax
	mov DWORD PTR [edi+240], ebx
	mov ebx, 0
	mov eax, DWORD PTR [ecx+276]
	and eax, DWORD PTR [edi+1028]
	or ebx, eax
	mov eax, DWORD PTR [ecx+308]
	and eax, DWORD PTR [edi+1032]
	or ebx, eax
	mov eax, DWORD PTR [ecx+340]
	and eax, DWORD PTR [edi+1036]
	or ebx, eax
	mov eax, DWORD PTR [ecx+372]
	and eax, DWORD PTR [edi+1040]
	or ebx, eax
	mov eax, DWORD PTR [ecx+404]
	and eax, DWORD PTR [edi+1044]
	or ebx, eax
	mov eax, DWORD PTR [ecx+436]
	and eax, DWORD PTR [edi+1048]
	or ebx, eax
	mov eax, DWORD PTR [ecx+468]
	and eax, DWORD PTR [edi+1052]
	or ebx, eax
	mov eax, DWORD PTR [ecx+500]
	and eax, DWORD PTR [edi+1056]
	or ebx, eax
	mov DWORD PTR [edi+244], ebx
	mov ebx, 0
	mov eax, DWORD PTR [ecx+280]
	and eax, DWORD PTR [edi+1028]
	or ebx, eax
	mov eax, DWORD PTR [ecx+312]
	and eax, DWORD PTR [edi+1032]
	or ebx, eax
	mov eax, DWORD PTR [ecx+344]
	and eax, DWORD PTR [edi+1036]
	or ebx, eax
	mov eax, DWORD PTR [ecx+376]
	and eax, DWORD PTR [edi+1040]
	or ebx, eax
	mov eax, DWORD PTR [ecx+408]
	and eax, DWORD PTR [edi+1044]
	or ebx, eax
	mov eax, DWORD PTR [ecx+440]
	and eax, DWORD PTR [edi+1048]
	or ebx, eax
	mov eax, DWORD PTR [ecx+472]
	and eax, DWORD PTR [edi+1052]
	or ebx, eax
	mov eax, DWORD PTR [ecx+504]
	and eax, DWORD PTR [edi+1056]
	or ebx, eax
	mov DWORD PTR [edi+248], ebx
	mov ebx, 0
	mov eax, DWORD PTR [ecx+284]
	and eax, DWORD PTR [edi+1028]
	or ebx, eax
	mov eax, DWORD PTR [ecx+316]
	and eax, DWORD PTR [edi+1032]
	or ebx, eax
	mov eax, DWORD PTR [ecx+348]
	and eax, DWORD PTR [edi+1036]
	or ebx, eax
	mov eax, DWORD PTR [ecx+380]
	and eax, DWORD PTR [edi+1040]
	or ebx, eax
	mov eax, DWORD PTR [ecx+412]
	and eax, DWORD PTR [edi+1044]
	or ebx, eax
	mov eax, DWORD PTR [ecx+444]
	and eax, DWORD PTR [edi+1048]
	or ebx, eax
	mov eax, DWORD PTR [ecx+476]
	and eax, DWORD PTR [edi+1052]
	or ebx, eax
	mov eax, DWORD PTR [ecx+508]
	and eax, DWORD PTR [edi+1056]
	or ebx, eax
	mov DWORD PTR [edi+252], ebx
	mov ebx, 0
	mov eax, DWORD PTR [ecx+512]
	and eax, DWORD PTR [edi+1028]
	or ebx, eax
	mov eax, DWORD PTR [ecx+544]
	and eax, DWORD PTR [edi+1032]
	or ebx, eax
	mov eax, DWORD PTR [ecx+576]
	and eax, DWORD PTR [edi+1036]
	or ebx, eax
	mov eax, DWORD PTR [ecx+608]
	and eax, DWORD PTR [edi+1040]
	or ebx, eax
	mov eax, DWORD PTR [ecx+640]
	and eax, DWORD PTR [edi+1044]
	or ebx, eax
	mov eax, DWORD PTR [ecx+672]
	and eax, DWORD PTR [edi+1048]
	or ebx, eax
	mov eax, DWORD PTR [ecx+704]
	and eax, DWORD PTR [edi+1052]
	or ebx, eax
	mov eax, DWORD PTR [ecx+736]
	and eax, DWORD PTR [edi+1056]
	or ebx, eax
	mov DWORD PTR [edi+256], ebx
	mov ebx, 0
	mov eax, DWORD PTR [ecx+516]
	and eax, DWORD PTR [edi+1028]
	or ebx, eax
	mov eax, DWORD PTR [ecx+548]
	and eax, DWORD PTR [edi+1032]
	or ebx, eax
	mov eax, DWORD PTR [ecx+580]
	and eax, DWORD PTR [edi+1036]
	or ebx, eax
	mov eax, DWORD PTR [ecx+612]
	and eax, DWORD PTR [edi+1040]
	or ebx, eax
	mov eax, DWORD PTR [ecx+644]
	and eax, DWORD PTR [edi+1044]
	or ebx, eax
	mov eax, DWORD PTR [ecx+676]
	and eax, DWORD PTR [edi+1048]
	or ebx, eax
	mov eax, DWORD PTR [ecx+708]
	and eax, DWORD PTR [edi+1052]
	or ebx, eax
	mov eax, DWORD PTR [ecx+740]
	and eax, DWORD PTR [edi+1056]
	or ebx, eax
	mov DWORD PTR [edi+260], ebx
	mov ebx, 0
	mov eax, DWORD PTR [ecx+520]
	and eax, DWORD PTR [edi+1028]
	or ebx, eax
	mov eax, DWORD PTR [ecx+552]
	and eax, DWORD PTR [edi+1032]
	or ebx, eax
	mov eax, DWORD PTR [ecx+584]
	and eax, DWORD PTR [edi+1036]
	or ebx, eax
	mov eax, DWORD PTR [ecx+616]
	and eax, DWORD PTR [edi+1040]
	or ebx, eax
	mov eax, DWORD PTR [ecx+648]
	and eax, DWORD PTR [edi+1044]
	or ebx, eax
	mov eax, DWORD PTR [ecx+680]
	and eax, DWORD PTR [edi+1048]
	or ebx, eax
	mov eax, DWORD PTR [ecx+712]
	and eax, DWORD PTR [edi+1052]
	or ebx, eax
	mov eax, DWORD PTR [ecx+744]
	and eax, DWORD PTR [edi+1056]
	or ebx, eax
	mov DWORD PTR [edi+264], ebx
	mov ebx, 0
	mov eax, DWORD PTR [ecx+524]
	and eax, DWORD PTR [edi+1028]
	or ebx, eax
	mov eax, DWORD PTR [ecx+556]
	and eax, DWORD PTR [edi+1032]
	or ebx, eax
	mov eax, DWORD PTR [ecx+588]
	and eax, DWORD PTR [edi+1036]
	or ebx, eax
	mov eax, DWORD PTR [ecx+620]
	and eax, DWORD PTR [edi+1040]
	or ebx, eax
	mov eax, DWORD PTR [ecx+652]
	and eax, DWORD PTR [edi+1044]
	or ebx, eax
	mov eax, DWORD PTR [ecx+684]
	and eax, DWORD PTR [edi+1048]
	or ebx, eax
	mov eax, DWORD PTR [ecx+716]
	and eax, DWORD PTR [edi+1052]
	or ebx, eax
	mov eax, DWORD PTR [ecx+748]
	and eax, DWORD PTR [edi+1056]
	or ebx, eax
	mov DWORD PTR [edi+268], ebx
	mov ebx, 0
	mov eax, DWORD PTR [ecx+528]
	and eax, DWORD PTR [edi+1028]
	or ebx, eax
	mov eax, DWORD PTR [ecx+560]
	and eax, DWORD PTR [edi+1032]
	or ebx, eax
	mov eax, DWORD PTR [ecx+592]
	and eax, DWORD PTR [edi+1036]
	or ebx, eax
	mov eax, DWORD PTR [ecx+624]
	and eax, DWORD PTR [edi+1040]
	or ebx, eax
	mov eax, DWORD PTR [ecx+656]
	and eax, DWORD PTR [edi+1044]
	or ebx, eax
	mov eax, DWORD PTR [ecx+688]
	and eax, DWORD PTR [edi+1048]
	or ebx, eax
	mov eax, DWORD PTR [ecx+720]
	and eax, DWORD PTR [edi+1052]
	or ebx, eax
	mov eax, DWORD PTR [ecx+752]
	and eax, DWORD PTR [edi+1056]
	or ebx, eax
	mov DWORD PTR [edi+272], ebx
	mov ebx, 0
	mov eax, DWORD PTR [ecx+532]
	and eax, DWORD PTR [edi+1028]
	or ebx, eax
	mov eax, DWORD PTR [ecx+564]
	and eax, DWORD PTR [edi+1032]
	or ebx, eax
	mov eax, DWORD PTR [ecx+596]
	and eax, DWORD PTR [edi+1036]
	or ebx, eax
	mov eax, DWORD PTR [ecx+628]
	and eax, DWORD PTR [edi+1040]
	or ebx, eax
	mov eax, DWORD PTR [ecx+660]
	and eax, DWORD PTR [edi+1044]
	or ebx, eax
	mov eax, DWORD PTR [ecx+692]
	and eax, DWORD PTR [edi+1048]
	or ebx, eax
	mov eax, DWORD PTR [ecx+724]
	and eax, DWORD PTR [edi+1052]
	or ebx, eax
	mov eax, DWORD PTR [ecx+756]
	and eax, DWORD PTR [edi+1056]
	or ebx, eax
	mov DWORD PTR [edi+276], ebx
	mov ebx, 0
	mov eax, DWORD PTR [ecx+536]
	and eax, DWORD PTR [edi+1028]
	or ebx, eax
	mov eax, DWORD PTR [ecx+568]
	and eax, DWORD PTR [edi+1032]
	or ebx, eax
	mov eax, DWORD PTR [ecx+600]
	and eax, DWORD PTR [edi+1036]
	or ebx, eax
	mov eax, DWORD PTR [ecx+632]
	and eax, DWORD PTR [edi+1040]
	or ebx, eax
	mov eax, DWORD PTR [ecx+664]
	and eax, DWORD PTR [edi+1044]
	or ebx, eax
	mov eax, DWORD PTR [ecx+696]
	and eax, DWORD PTR [edi+1048]
	or ebx, eax
	mov eax, DWORD PTR [ecx+728]
	and eax, DWORD PTR [edi+1052]
	or ebx, eax
	mov eax, DWORD PTR [ecx+760]
	and eax, DWORD PTR [edi+1056]
	or ebx, eax
	mov DWORD PTR [edi+280], ebx
	mov ebx, 0
	mov eax, DWORD PTR [ecx+540]
	and eax, DWORD PTR [edi+1028]
	or ebx, eax
	mov eax, DWORD PTR [ecx+572]
	and eax, DWORD PTR [edi+1032]
	or ebx, eax
	mov eax, DWORD PTR [ecx+604]
	and eax, DWORD PTR [edi+1036]
	or ebx, eax
	mov eax, DWORD PTR [ecx+636]
	and eax, DWORD PTR [edi+1040]
	or ebx, eax
	mov eax, DWORD PTR [ecx+668]
	and eax, DWORD PTR [edi+1044]
	or ebx, eax
	mov eax, DWORD PTR [ecx+700]
	and eax, DWORD PTR [edi+1048]
	or ebx, eax
	mov eax, DWORD PTR [ecx+732]
	and eax, DWORD PTR [edi+1052]
	or ebx, eax
	mov eax, DWORD PTR [ecx+764]
	and eax, DWORD PTR [edi+1056]
	or ebx, eax
	mov DWORD PTR [edi+284], ebx
	xor ecx, ecx
	mov eax, DWORD PTR [edi+736]
	sbb eax, DWORD PTR [edi+256]
	mov DWORD PTR [edi+320], eax
	mov eax, DWORD PTR [edi+740]
	sbb eax, DWORD PTR [edi+260]
	mov DWORD PTR [edi+324], eax
	mov eax, DWORD PTR [edi+744]
	sbb eax, DWORD PTR [edi+264]
	mov DWORD PTR [edi+328], eax
	mov eax, DWORD PTR [edi+748]
	sbb eax, DWORD PTR [edi+268]
	mov DWORD PTR [edi+332], eax
	mov eax, DWORD PTR [edi+752]
	sbb eax, DWORD PTR [edi+272]
	mov DWORD PTR [edi+336], eax
	mov eax, DWORD PTR [edi+756]
	sbb eax, DWORD PTR [edi+276]
	mov DWORD PTR [edi+340], eax
	mov eax, DWORD PTR [edi+760]
	sbb eax, DWORD PTR [edi+280]
	mov DWORD PTR [edi+344], eax
	mov eax, DWORD PTR [edi+764]
	sbb eax, DWORD PTR [edi+284]
	mov DWORD PTR [edi+348], eax
	sbb ecx, ecx
	and ecx, 38
	mov eax, DWORD PTR [edi+320]
	sbb eax, ecx
	mov DWORD PTR [edi+320], eax
	mov eax, DWORD PTR [edi+324]
	sbb eax, 0
	mov DWORD PTR [edi+324], eax
	mov eax, DWORD PTR [edi+328]
	sbb eax, 0
	mov DWORD PTR [edi+328], eax
	mov eax, DWORD PTR [edi+332]
	sbb eax, 0
	mov DWORD PTR [edi+332], eax
	mov eax, DWORD PTR [edi+336]
	sbb eax, 0
	mov DWORD PTR [edi+336], eax
	mov eax, DWORD PTR [edi+340]
	sbb eax, 0
	mov DWORD PTR [edi+340], eax
	mov eax, DWORD PTR [edi+344]
	sbb eax, 0
	mov DWORD PTR [edi+344], eax
	mov eax, DWORD PTR [edi+348]
	sbb eax, 0
	mov DWORD PTR [edi+348], eax
	sbb ecx, ecx
	and ecx, 38
	mov eax, DWORD PTR [edi+320]
	sbb eax, ecx
	mov DWORD PTR [edi+320], eax
	mov ecx, DWORD PTR [edi+1152]
	mov eax, DWORD PTR [edi+192]
	mov edx, DWORD PTR [edi+224]
	mov ebx, eax
	xor ebx, edx
	and ebx, ecx
	xor eax, ebx
	xor edx, ebx
	mov DWORD PTR [edi+192], eax
	mov DWORD PTR [edi+224], edx
	mov eax, DWORD PTR [edi+196]
	mov edx, DWORD PTR [edi+228]
	mov ebx, eax
	xor ebx, edx
	and ebx, ecx
	xor eax, ebx
	xor edx, ebx
	mov DWORD PTR [edi+196], eax
	mov DWORD PTR [edi+228], edx
	mov eax, DWORD PTR [edi+200]
	mov edx, DWORD PTR [edi+232]
	mov ebx, eax
	xor ebx, edx
	and ebx, ecx
	xor eax, ebx
	xor edx, ebx
	mov DWORD PTR [edi+200], eax
	mov DWORD PTR [edi+232], edx
	mov eax, DWORD PTR [edi+204]
	mov edx, DWORD PTR [edi+236]
	mov ebx, eax
	xor ebx, edx
	and ebx, ecx
	xor eax, ebx
	xor edx, ebx
	mov DWORD PTR [edi+204], eax
	mov DWORD PTR [edi+236], edx
	mov eax, DWORD PTR [edi+208]
	mov edx, DWORD PTR [edi+240]
	mov ebx, eax
	xor ebx, edx
	and ebx, ecx
	xor eax, ebx
	xor edx, ebx
	mov DWORD PTR [edi+208], eax
	mov DWORD PTR [edi+240], edx
	mov eax, DWORD PTR [edi+212]
	mov edx, DWORD PTR [edi+244]
	mov ebx, eax
	xor ebx, edx
	and ebx, ecx
	xor eax, ebx
	xor edx, ebx
	mov DWORD PTR [edi+212], eax
	mov DWORD PTR [edi+244], edx
	mov eax, DWORD PTR [edi+216]
	mov edx, DWORD PTR [edi+248]
	mov ebx, eax
	xor ebx, edx
	and ebx, ecx
	xor eax, ebx
	xor edx, ebx
	mov DWORD PTR [edi+216], eax
	mov DWORD PTR [edi+248], edx
	mov eax, DWORD PTR [edi+220]
	mov edx, DWORD PTR [edi+252]
	mov ebx, eax
	xor ebx, edx
	and ebx, ecx
	xor eax, ebx
	xor edx, ebx
	mov DWORD PTR [edi+220], eax
	mov DWORD PTR [edi+252], edx
	mov eax, DWORD PTR [edi+256]
	mov edx, DWORD PTR [edi+320]
	mov ebx, eax
	xor ebx, edx
	and ebx, ecx
	xor eax, ebx
	xor edx, ebx
	mov DWORD PTR [edi+256], eax
	mov DWORD PTR [edi+320], edx
	mov eax, DWORD PTR [edi+260]
	mov edx, DWORD PTR [edi+324]
	mov ebx, eax
	xor ebx, edx
	and ebx, ecx
	xor eax, ebx
	xor edx, ebx
	mov DWORD PTR [edi+260], eax
	mov DWORD PTR [edi+324], edx
	mov eax, DWORD PTR [edi+264]
	mov edx, DWORD PTR [edi+328]
	mov ebx, eax
	xor ebx, edx
	and ebx, ecx
	xor eax, ebx
	xor edx, ebx
	mov DWORD PTR [edi+264], eax
	mov DWORD PTR [edi+328], edx
	mov eax, DWORD PTR [edi+268]
	mov edx, DWORD PTR [edi+332]
	mov ebx, eax
	xor ebx, edx
	and ebx, ecx
	xor eax, ebx
	xor edx, ebx
	mov DWORD PTR [edi+268], eax
	mov DWORD PTR [edi+332], edx
	mov eax, DWORD PTR [edi+272]
	mov edx, DWORD PTR [edi+336]
	mov ebx, eax
	xor ebx, edx
	and ebx, ecx
	xor eax, ebx
	xor edx, ebx
	mov DWORD PTR [edi+272], eax
	mov DWORD PTR [edi+336], edx
	mov eax, DWORD PTR [edi+276]
	mov edx, DWORD PTR [edi+340]
	mov ebx, eax
	xor ebx, edx
	and ebx, ecx
	xor eax, ebx
	xor edx, ebx
	mov DWORD PTR [edi+276], eax
	mov DWORD PTR [edi+340], edx
	mov eax, DWORD PTR [edi+280]
	mov edx, DWORD PTR [edi+344]
	mov ebx, eax
	xor ebx, edx
	and ebx, ecx
	xor eax, ebx
	xor edx, ebx
	mov DWORD PTR [edi+280], eax
	mov DWORD PTR [edi+344], edx
	mov eax, DWORD PTR [edi+284]
	mov edx, DWORD PTR [edi+348]
	mov ebx, eax
	xor ebx, edx
	and ebx, ecx
	xor eax, ebx
	xor edx, ebx
	mov DWORD PTR [edi+284], eax
	mov DWORD PTR [edi+348], edx
	xor ecx, ecx
	mov eax, DWORD PTR [edi+96]
	sbb eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+320], eax
	mov eax, DWORD PTR [edi+100]
	sbb eax, DWORD PTR [edi+68]
	mov DWORD PTR [edi+324], eax
	mov eax, DWORD PTR [edi+104]
	sbb eax, DWORD PTR [edi+72]
	mov DWORD PTR [edi+328], eax
	mov eax, DWORD PTR [edi+108]
	sbb eax, DWORD PTR [edi+76]
	mov DWORD PTR [edi+332], eax
	mov eax, DWORD PTR [edi+112]
	sbb eax, DWORD PTR [edi+80]
	mov DWORD PTR [edi+336], eax
	mov eax, DWORD PTR [edi+116]
	sbb eax, DWORD PTR [edi+84]
	mov DWORD PTR [edi+340], eax
	mov eax, DWORD PTR [edi+120]
	sbb eax, DWORD PTR [edi+88]
	mov DWORD PTR [edi+344], eax
	mov eax, DWORD PTR [edi+124]
	sbb eax, DWORD PTR [edi+92]
	mov DWORD PTR [edi+348], eax
	sbb ecx, ecx
	and ecx, 38
	mov eax, DWORD PTR [edi+320]
	sbb eax, ecx
	mov DWORD PTR [edi+320], eax
	mov eax, DWORD PTR [edi+324]
	sbb eax, 0
	mov DWORD PTR [edi+324], eax
	mov eax, DWORD PTR [edi+328]
	sbb eax, 0
	mov DWORD PTR [edi+328], eax
	mov eax, DWORD PTR [edi+332]
	sbb eax, 0
	mov DWORD PTR [edi+332], eax
	mov eax, DWORD PTR [edi+336]
	sbb eax, 0
	mov DWORD PTR [edi+336], eax
	mov eax, DWORD PTR [edi+340]
	sbb eax, 0
	mov DWORD PTR [edi+340], eax
	mov eax, DWORD PTR [edi+344]
	sbb eax, 0
	mov DWORD PTR [edi+344], eax
	mov eax, DWORD PTR [edi+348]
	sbb eax, 0
	mov DWORD PTR [edi+348], eax
	sbb ecx, ecx
	and ecx, 38
	mov eax, DWORD PTR [edi+320]
	sbb eax, ecx
	mov DWORD PTR [edi+320], eax
	mov ebx, 0
	mov ecx, 0
	mov esi, 0
	mov eax, DWORD PTR [edi+320]
	mov edx, DWORD PTR [edi+192]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+864], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+320]
	mov edx, DWORD PTR [edi+196]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+324]
	mov edx, DWORD PTR [edi+192]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+868], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+320]
	mov edx, DWORD PTR [edi+200]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+324]
	mov edx, DWORD PTR [edi+196]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+328]
	mov edx, DWORD PTR [edi+192]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+872], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+320]
	mov edx, DWORD PTR [edi+204]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+324]
	mov edx, DWORD PTR [edi+200]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+328]
	mov edx, DWORD PTR [edi+196]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+332]
	mov edx, DWORD PTR [edi+192]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+876], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+320]
	mov edx, DWORD PTR [edi+208]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+324]
	mov edx, DWORD PTR [edi+204]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+328]
	mov edx, DWORD PTR [edi+200]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+332]
	mov edx, DWORD PTR [edi+196]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+336]
	mov edx, DWORD PTR [edi+192]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+880], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+320]
	mov edx, DWORD PTR [edi+212]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+324]
	mov edx, DWORD PTR [edi+208]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+328]
	mov edx, DWORD PTR [edi+204]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+332]
	mov edx, DWORD PTR [edi+200]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+336]
	mov edx, DWORD PTR [edi+196]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+340]
	mov edx, DWORD PTR [edi+192]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+884], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+320]
	mov edx, DWORD PTR [edi+216]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+324]
	mov edx, DWORD PTR [edi+212]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+328]
	mov edx, DWORD PTR [edi+208]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+332]
	mov edx, DWORD PTR [edi+204]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+336]
	mov edx, DWORD PTR [edi+200]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+340]
	mov edx, DWORD PTR [edi+196]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+344]
	mov edx, DWORD PTR [edi+192]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+888], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+320]
	mov edx, DWORD PTR [edi+220]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+324]
	mov edx, DWORD PTR [edi+216]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+328]
	mov edx, DWORD PTR [edi+212]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+332]
	mov edx, DWORD PTR [edi+208]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+336]
	mov edx, DWORD PTR [edi+204]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+340]
	mov edx, DWORD PTR [edi+200]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+344]
	mov edx, DWORD PTR [edi+196]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+348]
	mov edx, DWORD PTR [edi+192]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+892], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+324]
	mov edx, DWORD PTR [edi+220]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+328]
	mov edx, DWORD PTR [edi+216]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+332]
	mov edx, DWORD PTR [edi+212]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+336]
	mov edx, DWORD PTR [edi+208]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+340]
	mov edx, DWORD PTR [edi+204]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+344]
	mov edx, DWORD PTR [edi+200]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+348]
	mov edx, DWORD PTR [edi+196]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+896], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+328]
	mov edx, DWORD PTR [edi+220]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+332]
	mov edx, DWORD PTR [edi+216]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+336]
	mov edx, DWORD PTR [edi+212]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+340]
	mov edx, DWORD PTR [edi+208]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+344]
	mov edx, DWORD PTR [edi+204]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+348]
	mov edx, DWORD PTR [edi+200]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+900], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+332]
	mov edx, DWORD PTR [edi+220]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+336]
	mov edx, DWORD PTR [edi+216]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+340]
	mov edx, DWORD PTR [edi+212]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+344]
	mov edx, DWORD PTR [edi+208]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+348]
	mov edx, DWORD PTR [edi+204]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+904], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+336]
	mov edx, DWORD PTR [edi+220]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+340]
	mov edx, DWORD PTR [edi+216]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+344]
	mov edx, DWORD PTR [edi+212]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+348]
	mov edx, DWORD PTR [edi+208]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+908], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+340]
	mov edx, DWORD PTR [edi+220]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+344]
	mov edx, DWORD PTR [edi+216]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+348]
	mov edx, DWORD PTR [edi+212]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+912], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+344]
	mov edx, DWORD PTR [edi+220]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+348]
	mov edx, DWORD PTR [edi+216]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+916], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+348]
	mov edx, DWORD PTR [edi+220]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+920], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov DWORD PTR [edi+924], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov ebx, 0
	mov ecx, 38
	mov eax, DWORD PTR [edi+896]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+864]
	adc edx, 0
	mov DWORD PTR [edi+320], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+900]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+868]
	adc edx, 0
	mov DWORD PTR [edi+324], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+904]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+872]
	adc edx, 0
	mov DWORD PTR [edi+328], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+908]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+876]
	adc edx, 0
	mov DWORD PTR [edi+332], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+912]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+880]
	adc edx, 0
	mov DWORD PTR [edi+336], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+916]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+884]
	adc edx, 0
	mov DWORD PTR [edi+340], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+920]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+888]
	adc edx, 0
	mov DWORD PTR [edi+344], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+924]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+892]
	adc edx, 0
	mov DWORD PTR [edi+348], eax
	mov ebx, edx
	mov eax, 38
	mul ebx
	mov ecx, eax
	test ecx, ecx
	mov eax, DWORD PTR [edi+320]
	adc eax, ecx
	mov DWORD PTR [edi+320], eax
	mov eax, DWORD PTR [edi+324]
	adc eax, 0
	mov DWORD PTR [edi+324], eax
	mov eax, DWORD PTR [edi+328]
	adc eax, 0
	mov DWORD PTR [edi+328], eax
	mov eax, DWORD PTR [edi+332]
	adc eax, 0
	mov DWORD PTR [edi+332], eax
	mov eax, DWORD PTR [edi+336]
	adc eax, 0
	mov DWORD PTR [edi+336], eax
	mov eax, DWORD PTR [edi+340]
	adc eax, 0
	mov DWORD PTR [edi+340], eax
	mov eax, DWORD PTR [edi+344]
	adc eax, 0
	mov DWORD PTR [edi+344], eax
	mov eax, DWORD PTR [edi+348]
	adc eax, 0
	mov DWORD PTR [edi+348], eax
	sbb ecx, ecx
	and ecx, 38
	mov eax, DWORD PTR [edi+320]
	adc eax, ecx
	mov DWORD PTR [edi+320], eax
	xor ecx, ecx
	mov eax, DWORD PTR [edi+96]
	adc eax, DWORD PTR [edi+64]
	mov DWORD PTR [edi+352], eax
	mov eax, DWORD PTR [edi+100]
	adc eax, DWORD PTR [edi+68]
	mov DWORD PTR [edi+356], eax
	mov eax, DWORD PTR [edi+104]
	adc eax, DWORD PTR [edi+72]
	mov DWORD PTR [edi+360], eax
	mov eax, DWORD PTR [edi+108]
	adc eax, DWORD PTR [edi+76]
	mov DWORD PTR [edi+364], eax
	mov eax, DWORD PTR [edi+112]
	adc eax, DWORD PTR [edi+80]
	mov DWORD PTR [edi+368], eax
	mov eax, DWORD PTR [edi+116]
	adc eax, DWORD PTR [edi+84]
	mov DWORD PTR [edi+372], eax
	mov eax, DWORD PTR [edi+120]
	adc eax, DWORD PTR [edi+88]
	mov DWORD PTR [edi+376], eax
	mov eax, DWORD PTR [edi+124]
	adc eax, DWORD PTR [edi+92]
	mov DWORD PTR [edi+380], eax
	sbb ecx, ecx
	and ecx, 38
	mov eax, DWORD PTR [edi+352]
	adc eax, ecx
	mov DWORD PTR [edi+352], eax
	mov eax, DWORD PTR [edi+356]
	adc eax, 0
	mov DWORD PTR [edi+356], eax
	mov eax, DWORD PTR [edi+360]
	adc eax, 0
	mov DWORD PTR [edi+360], eax
	mov eax, DWORD PTR [edi+364]
	adc eax, 0
	mov DWORD PTR [edi+364], eax
	mov eax, DWORD PTR [edi+368]
	adc eax, 0
	mov DWORD PTR [edi+368], eax
	mov eax, DWORD PTR [edi+372]
	adc eax, 0
	mov DWORD PTR [edi+372], eax
	mov eax, DWORD PTR [edi+376]
	adc eax, 0
	mov DWORD PTR [edi+376], eax
	mov eax, DWORD PTR [edi+380]
	adc eax, 0
	mov DWORD PTR [edi+380], eax
	sbb ecx, ecx
	and ecx, 38
	mov eax, DWORD PTR [edi+352]
	adc eax, ecx
	mov DWORD PTR [edi+352], eax
	mov ebx, 0
	mov ecx, 0
	mov esi, 0
	mov eax, DWORD PTR [edi+352]
	mov edx, DWORD PTR [edi+224]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+864], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+352]
	mov edx, DWORD PTR [edi+228]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+356]
	mov edx, DWORD PTR [edi+224]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+868], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+352]
	mov edx, DWORD PTR [edi+232]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+356]
	mov edx, DWORD PTR [edi+228]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+360]
	mov edx, DWORD PTR [edi+224]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+872], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+352]
	mov edx, DWORD PTR [edi+236]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+356]
	mov edx, DWORD PTR [edi+232]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+360]
	mov edx, DWORD PTR [edi+228]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+364]
	mov edx, DWORD PTR [edi+224]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+876], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+352]
	mov edx, DWORD PTR [edi+240]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+356]
	mov edx, DWORD PTR [edi+236]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+360]
	mov edx, DWORD PTR [edi+232]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+364]
	mov edx, DWORD PTR [edi+228]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+368]
	mov edx, DWORD PTR [edi+224]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+880], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+352]
	mov edx, DWORD PTR [edi+244]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+356]
	mov edx, DWORD PTR [edi+240]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+360]
	mov edx, DWORD PTR [edi+236]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+364]
	mov edx, DWORD PTR [edi+232]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+368]
	mov edx, DWORD PTR [edi+228]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+372]
	mov edx, DWORD PTR [edi+224]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+884], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+352]
	mov edx, DWORD PTR [edi+248]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+356]
	mov edx, DWORD PTR [edi+244]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+360]
	mov edx, DWORD PTR [edi+240]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+364]
	mov edx, DWORD PTR [edi+236]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+368]
	mov edx, DWORD PTR [edi+232]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+372]
	mov edx, DWORD PTR [edi+228]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+376]
	mov edx, DWORD PTR [edi+224]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+888], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+352]
	mov edx, DWORD PTR [edi+252]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+356]
	mov edx, DWORD PTR [edi+248]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+360]
	mov edx, DWORD PTR [edi+244]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+364]
	mov edx, DWORD PTR [edi+240]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+368]
	mov edx, DWORD PTR [edi+236]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+372]
	mov edx, DWORD PTR [edi+232]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+376]
	mov edx, DWORD PTR [edi+228]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+380]
	mov edx, DWORD PTR [edi+224]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+892], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+356]
	mov edx, DWORD PTR [edi+252]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+360]
	mov edx, DWORD PTR [edi+248]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+364]
	mov edx, DWORD PTR [edi+244]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+368]
	mov edx, DWORD PTR [edi+240]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+372]
	mov edx, DWORD PTR [edi+236]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+376]
	mov edx, DWORD PTR [edi+232]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+380]
	mov edx, DWORD PTR [edi+228]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+896], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+360]
	mov edx, DWORD PTR [edi+252]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+364]
	mov edx, DWORD PTR [edi+248]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+368]
	mov edx, DWORD PTR [edi+244]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+372]
	mov edx, DWORD PTR [edi+240]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+376]
	mov edx, DWORD PTR [edi+236]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+380]
	mov edx, DWORD PTR [edi+232]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+900], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+364]
	mov edx, DWORD PTR [edi+252]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+368]
	mov edx, DWORD PTR [edi+248]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+372]
	mov edx, DWORD PTR [edi+244]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+376]
	mov edx, DWORD PTR [edi+240]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+380]
	mov edx, DWORD PTR [edi+236]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+904], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+368]
	mov edx, DWORD PTR [edi+252]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+372]
	mov edx, DWORD PTR [edi+248]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+376]
	mov edx, DWORD PTR [edi+244]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+380]
	mov edx, DWORD PTR [edi+240]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+908], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+372]
	mov edx, DWORD PTR [edi+252]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+376]
	mov edx, DWORD PTR [edi+248]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+380]
	mov edx, DWORD PTR [edi+244]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+912], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+376]
	mov edx, DWORD PTR [edi+252]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+380]
	mov edx, DWORD PTR [edi+248]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+916], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+380]
	mov edx, DWORD PTR [edi+252]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+920], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov DWORD PTR [edi+924], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov ebx, 0
	mov ecx, 38
	mov eax, DWORD PTR [edi+896]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+864]
	adc edx, 0
	mov DWORD PTR [edi+352], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+900]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+868]
	adc edx, 0
	mov DWORD PTR [edi+356], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+904]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+872]
	adc edx, 0
	mov DWORD PTR [edi+360], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+908]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+876]
	adc edx, 0
	mov DWORD PTR [edi+364], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+912]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+880]
	adc edx, 0
	mov DWORD PTR [edi+368], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+916]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+884]
	adc edx, 0
	mov DWORD PTR [edi+372], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+920]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+888]
	adc edx, 0
	mov DWORD PTR [edi+376], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+924]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+892]
	adc edx, 0
	mov DWORD PTR [edi+380], eax
	mov ebx, edx
	mov eax, 38
	mul ebx
	mov ecx, eax
	test ecx, ecx
	mov eax, DWORD PTR [edi+352]
	adc eax, ecx
	mov DWORD PTR [edi+352], eax
	mov eax, DWORD PTR [edi+356]
	adc eax, 0
	mov DWORD PTR [edi+356], eax
	mov eax, DWORD PTR [edi+360]
	adc eax, 0
	mov DWORD PTR [edi+360], eax
	mov eax, DWORD PTR [edi+364]
	adc eax, 0
	mov DWORD PTR [edi+364], eax
	mov eax, DWORD PTR [edi+368]
	adc eax, 0
	mov DWORD PTR [edi+368], eax
	mov eax, DWORD PTR [edi+372]
	adc eax, 0
	mov DWORD PTR [edi+372], eax
	mov eax, DWORD PTR [edi+376]
	adc eax, 0
	mov DWORD PTR [edi+376], eax
	mov eax, DWORD PTR [edi+380]
	adc eax, 0
	mov DWORD PTR [edi+380], eax
	sbb ecx, ecx
	and ecx, 38
	mov eax, DWORD PTR [edi+352]
	adc eax, ecx
	mov DWORD PTR [edi+352], eax
	mov ebx, 0
	mov ecx, 0
	mov esi, 0
	mov eax, DWORD PTR [edi+160]
	mov edx, DWORD PTR [edi+256]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+864], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+160]
	mov edx, DWORD PTR [edi+260]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+164]
	mov edx, DWORD PTR [edi+256]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+868], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+160]
	mov edx, DWORD PTR [edi+264]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+164]
	mov edx, DWORD PTR [edi+260]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+168]
	mov edx, DWORD PTR [edi+256]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+872], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+160]
	mov edx, DWORD PTR [edi+268]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+164]
	mov edx, DWORD PTR [edi+264]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+168]
	mov edx, DWORD PTR [edi+260]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+172]
	mov edx, DWORD PTR [edi+256]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+876], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+160]
	mov edx, DWORD PTR [edi+272]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+164]
	mov edx, DWORD PTR [edi+268]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+168]
	mov edx, DWORD PTR [edi+264]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+172]
	mov edx, DWORD PTR [edi+260]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+176]
	mov edx, DWORD PTR [edi+256]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+880], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+160]
	mov edx, DWORD PTR [edi+276]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+164]
	mov edx, DWORD PTR [edi+272]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+168]
	mov edx, DWORD PTR [edi+268]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+172]
	mov edx, DWORD PTR [edi+264]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+176]
	mov edx, DWORD PTR [edi+260]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+180]
	mov edx, DWORD PTR [edi+256]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+884], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+160]
	mov edx, DWORD PTR [edi+280]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+164]
	mov edx, DWORD PTR [edi+276]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+168]
	mov edx, DWORD PTR [edi+272]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+172]
	mov edx, DWORD PTR [edi+268]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+176]
	mov edx, DWORD PTR [edi+264]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+180]
	mov edx, DWORD PTR [edi+260]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+184]
	mov edx, DWORD PTR [edi+256]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+888], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+160]
	mov edx, DWORD PTR [edi+284]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+164]
	mov edx, DWORD PTR [edi+280]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+168]
	mov edx, DWORD PTR [edi+276]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+172]
	mov edx, DWORD PTR [edi+272]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+176]
	mov edx, DWORD PTR [edi+268]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+180]
	mov edx, DWORD PTR [edi+264]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+184]
	mov edx, DWORD PTR [edi+260]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+188]
	mov edx, DWORD PTR [edi+256]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+892], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+164]
	mov edx, DWORD PTR [edi+284]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+168]
	mov edx, DWORD PTR [edi+280]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+172]
	mov edx, DWORD PTR [edi+276]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+176]
	mov edx, DWORD PTR [edi+272]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+180]
	mov edx, DWORD PTR [edi+268]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+184]
	mov edx, DWORD PTR [edi+264]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+188]
	mov edx, DWORD PTR [edi+260]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+896], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+168]
	mov edx, DWORD PTR [edi+284]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+172]
	mov edx, DWORD PTR [edi+280]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+176]
	mov edx, DWORD PTR [edi+276]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+180]
	mov edx, DWORD PTR [edi+272]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+184]
	mov edx, DWORD PTR [edi+268]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+188]
	mov edx, DWORD PTR [edi+264]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+900], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+172]
	mov edx, DWORD PTR [edi+284]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+176]
	mov edx, DWORD PTR [edi+280]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+180]
	mov edx, DWORD PTR [edi+276]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+184]
	mov edx, DWORD PTR [edi+272]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+188]
	mov edx, DWORD PTR [edi+268]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+904], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+176]
	mov edx, DWORD PTR [edi+284]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+180]
	mov edx, DWORD PTR [edi+280]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+184]
	mov edx, DWORD PTR [edi+276]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+188]
	mov edx, DWORD PTR [edi+272]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+908], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+180]
	mov edx, DWORD PTR [edi+284]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+184]
	mov edx, DWORD PTR [edi+280]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+188]
	mov edx, DWORD PTR [edi+276]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+912], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+184]
	mov edx, DWORD PTR [edi+284]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+188]
	mov edx, DWORD PTR [edi+280]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+916], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+188]
	mov edx, DWORD PTR [edi+284]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+920], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov DWORD PTR [edi+924], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov ebx, 0
	mov ecx, 38
	mov eax, DWORD PTR [edi+896]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+864]
	adc edx, 0
	mov DWORD PTR [edi+384], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+900]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+868]
	adc edx, 0
	mov DWORD PTR [edi+388], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+904]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+872]
	adc edx, 0
	mov DWORD PTR [edi+392], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+908]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+876]
	adc edx, 0
	mov DWORD PTR [edi+396], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+912]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+880]
	adc edx, 0
	mov DWORD PTR [edi+400], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+916]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+884]
	adc edx, 0
	mov DWORD PTR [edi+404], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+920]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+888]
	adc edx, 0
	mov DWORD PTR [edi+408], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+924]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+892]
	adc edx, 0
	mov DWORD PTR [edi+412], eax
	mov ebx, edx
	mov eax, 38
	mul ebx
	mov ecx, eax
	test ecx, ecx
	mov eax, DWORD PTR [edi+384]
	adc eax, ecx
	mov DWORD PTR [edi+384], eax
	mov eax, DWORD PTR [edi+388]
	adc eax, 0
	mov DWORD PTR [edi+388], eax
	mov eax, DWORD PTR [edi+392]
	adc eax, 0
	mov DWORD PTR [edi+392], eax
	mov eax, DWORD PTR [edi+396]
	adc eax, 0
	mov DWORD PTR [edi+396], eax
	mov eax, DWORD PTR [edi+400]
	adc eax, 0
	mov DWORD PTR [edi+400], eax
	mov eax, DWORD PTR [edi+404]
	adc eax, 0
	mov DWORD PTR [edi+404], eax
	mov eax, DWORD PTR [edi+408]
	adc eax, 0
	mov DWORD PTR [edi+408], eax
	mov eax, DWORD PTR [edi+412]
	adc eax, 0
	mov DWORD PTR [edi+412], eax
	sbb ecx, ecx
	and ecx, 38
	mov eax, DWORD PTR [edi+384]
	adc eax, ecx
	mov DWORD PTR [edi+384], eax
	xor ecx, ecx
	mov eax, DWORD PTR [edi+128]
	adc eax, DWORD PTR [edi+128]
	mov DWORD PTR [edi+416], eax
	mov eax, DWORD PTR [edi+132]
	adc eax, DWORD PTR [edi+132]
	mov DWORD PTR [edi+420], eax
	mov eax, DWORD PTR [edi+136]
	adc eax, DWORD PTR [edi+136]
	mov DWORD PTR [edi+424], eax
	mov eax, DWORD PTR [edi+140]
	adc eax, DWORD PTR [edi+140]
	mov DWORD PTR [edi+428], eax
	mov eax, DWORD PTR [edi+144]
	adc eax, DWORD PTR [edi+144]
	mov DWORD PTR [edi+432], eax
	mov eax, DWORD PTR [edi+148]
	adc eax, DWORD PTR [edi+148]
	mov DWORD PTR [edi+436], eax
	mov eax, DWORD PTR [edi+152]
	adc eax, DWORD PTR [edi+152]
	mov DWORD PTR [edi+440], eax
	mov eax, DWORD PTR [edi+156]
	adc eax, DWORD PTR [edi+156]
	mov DWORD PTR [edi+444], eax
	sbb ecx, ecx
	and ecx, 38
	mov eax, DWORD PTR [edi+416]
	adc eax, ecx
	mov DWORD PTR [edi+416], eax
	mov eax, DWORD PTR [edi+420]
	adc eax, 0
	mov DWORD PTR [edi+420], eax
	mov eax, DWORD PTR [edi+424]
	adc eax, 0
	mov DWORD PTR [edi+424], eax
	mov eax, DWORD PTR [edi+428]
	adc eax, 0
	mov DWORD PTR [edi+428], eax
	mov eax, DWORD PTR [edi+432]
	adc eax, 0
	mov DWORD PTR [edi+432], eax
	mov eax, DWORD PTR [edi+436]
	adc eax, 0
	mov DWORD PTR [edi+436], eax
	mov eax, DWORD PTR [edi+440]
	adc eax, 0
	mov DWORD PTR [edi+440], eax
	mov eax, DWORD PTR [edi+444]
	adc eax, 0
	mov DWORD PTR [edi+444], eax
	sbb ecx, ecx
	and ecx, 38
	mov eax, DWORD PTR [edi+416]
	adc eax, ecx
	mov DWORD PTR [edi+416], eax
	xor ecx, ecx
	mov eax, DWORD PTR [edi+352]
	adc eax, DWORD PTR [edi+320]
	mov DWORD PTR [edi+448], eax
	mov eax, DWORD PTR [edi+356]
	adc eax, DWORD PTR [edi+324]
	mov DWORD PTR [edi+452], eax
	mov eax, DWORD PTR [edi+360]
	adc eax, DWORD PTR [edi+328]
	mov DWORD PTR [edi+456], eax
	mov eax, DWORD PTR [edi+364]
	adc eax, DWORD PTR [edi+332]
	mov DWORD PTR [edi+460], eax
	mov eax, DWORD PTR [edi+368]
	adc eax, DWORD PTR [edi+336]
	mov DWORD PTR [edi+464], eax
	mov eax, DWORD PTR [edi+372]
	adc eax, DWORD PTR [edi+340]
	mov DWORD PTR [edi+468], eax
	mov eax, DWORD PTR [edi+376]
	adc eax, DWORD PTR [edi+344]
	mov DWORD PTR [edi+472], eax
	mov eax, DWORD PTR [edi+380]
	adc eax, DWORD PTR [edi+348]
	mov DWORD PTR [edi+476], eax
	sbb ecx, ecx
	and ecx, 38
	mov eax, DWORD PTR [edi+448]
	adc eax, ecx
	mov DWORD PTR [edi+448], eax
	mov eax, DWORD PTR [edi+452]
	adc eax, 0
	mov DWORD PTR [edi+452], eax
	mov eax, DWORD PTR [edi+456]
	adc eax, 0
	mov DWORD PTR [edi+456], eax
	mov eax, DWORD PTR [edi+460]
	adc eax, 0
	mov DWORD PTR [edi+460], eax
	mov eax, DWORD PTR [edi+464]
	adc eax, 0
	mov DWORD PTR [edi+464], eax
	mov eax, DWORD PTR [edi+468]
	adc eax, 0
	mov DWORD PTR [edi+468], eax
	mov eax, DWORD PTR [edi+472]
	adc eax, 0
	mov DWORD PTR [edi+472], eax
	mov eax, DWORD PTR [edi+476]
	adc eax, 0
	mov DWORD PTR [edi+476], eax
	sbb ecx, ecx
	and ecx, 38
	mov eax, DWORD PTR [edi+448]
	adc eax, ecx
	mov DWORD PTR [edi+448], eax
	xor ecx, ecx
	mov eax, DWORD PTR [edi+352]
	sbb eax, DWORD PTR [edi+320]
	mov DWORD PTR [edi+320], eax
	mov eax, DWORD PTR [edi+356]
	sbb eax, DWORD PTR [edi+324]
	mov DWORD PTR [edi+324], eax
	mov eax, DWORD PTR [edi+360]
	sbb eax, DWORD PTR [edi+328]
	mov DWORD PTR [edi+328], eax
	mov eax, DWORD PTR [edi+364]
	sbb eax, DWORD PTR [edi+332]
	mov DWORD PTR [edi+332], eax
	mov eax, DWORD PTR [edi+368]
	sbb eax, DWORD PTR [edi+336]
	mov DWORD PTR [edi+336], eax
	mov eax, DWORD PTR [edi+372]
	sbb eax, DWORD PTR [edi+340]
	mov DWORD PTR [edi+340], eax
	mov eax, DWORD PTR [edi+376]
	sbb eax, DWORD PTR [edi+344]
	mov DWORD PTR [edi+344], eax
	mov eax, DWORD PTR [edi+380]
	sbb eax, DWORD PTR [edi+348]
	mov DWORD PTR [edi+348], eax
	sbb ecx, ecx
	and ecx, 38
	mov eax, DWORD PTR [edi+320]
	sbb eax, ecx
	mov DWORD PTR [edi+320], eax
	mov eax, DWORD PTR [edi+324]
	sbb eax, 0
	mov DWORD PTR [edi+324], eax
	mov eax, DWORD PTR [edi+328]
	sbb eax, 0
	mov DWORD PTR [edi+328], eax
	mov eax, DWORD PTR [edi+332]
	sbb eax, 0
	mov DWORD PTR [edi+332], eax
	mov eax, DWORD PTR [edi+336]
	sbb eax, 0
	mov DWORD PTR [edi+336], eax
	mov eax, DWORD PTR [edi+340]
	sbb eax, 0
	mov DWORD PTR [edi+340], eax
	mov eax, DWORD PTR [edi+344]
	sbb eax, 0
	mov DWORD PTR [edi+344], eax
	mov eax, DWORD PTR [edi+348]
	sbb eax, 0
	mov DWORD PTR [edi+348], eax
	sbb ecx, ecx
	and ecx, 38
	mov eax, DWORD PTR [edi+320]
	sbb eax, ecx
	mov DWORD PTR [edi+320], eax
	xor ecx, ecx
	mov eax, DWORD PTR [edi+416]
	adc eax, DWORD PTR [edi+384]
	mov DWORD PTR [edi+352], eax
	mov eax, DWORD PTR [edi+420]
	adc eax, DWORD PTR [edi+388]
	mov DWORD PTR [edi+356], eax
	mov eax, DWORD PTR [edi+424]
	adc eax, DWORD PTR [edi+392]
	mov DWORD PTR [edi+360], eax
	mov eax, DWORD PTR [edi+428]
	adc eax, DWORD PTR [edi+396]
	mov DWORD PTR [edi+364], eax
	mov eax, DWORD PTR [edi+432]
	adc eax, DWORD PTR [edi+400]
	mov DWORD PTR [edi+368], eax
	mov eax, DWORD PTR [edi+436]
	adc eax, DWORD PTR [edi+404]
	mov DWORD PTR [edi+372], eax
	mov eax, DWORD PTR [edi+440]
	adc eax, DWORD PTR [edi+408]
	mov DWORD PTR [edi+376], eax
	mov eax, DWORD PTR [edi+444]
	adc eax, DWORD PTR [edi+412]
	mov DWORD PTR [edi+380], eax
	sbb ecx, ecx
	and ecx, 38
	mov eax, DWORD PTR [edi+352]
	adc eax, ecx
	mov DWORD PTR [edi+352], eax
	mov eax, DWORD PTR [edi+356]
	adc eax, 0
	mov DWORD PTR [edi+356], eax
	mov eax, DWORD PTR [edi+360]
	adc eax, 0
	mov DWORD PTR [edi+360], eax
	mov eax, DWORD PTR [edi+364]
	adc eax, 0
	mov DWORD PTR [edi+364], eax
	mov eax, DWORD PTR [edi+368]
	adc eax, 0
	mov DWORD PTR [edi+368], eax
	mov eax, DWORD PTR [edi+372]
	adc eax, 0
	mov DWORD PTR [edi+372], eax
	mov eax, DWORD PTR [edi+376]
	adc eax, 0
	mov DWORD PTR [edi+376], eax
	mov eax, DWORD PTR [edi+380]
	adc eax, 0
	mov DWORD PTR [edi+380], eax
	sbb ecx, ecx
	and ecx, 38
	mov eax, DWORD PTR [edi+352]
	adc eax, ecx
	mov DWORD PTR [edi+352], eax
	xor ecx, ecx
	mov eax, DWORD PTR [edi+416]
	sbb eax, DWORD PTR [edi+384]
	mov DWORD PTR [edi+384], eax
	mov eax, DWORD PTR [edi+420]
	sbb eax, DWORD PTR [edi+388]
	mov DWORD PTR [edi+388], eax
	mov eax, DWORD PTR [edi+424]
	sbb eax, DWORD PTR [edi+392]
	mov DWORD PTR [edi+392], eax
	mov eax, DWORD PTR [edi+428]
	sbb eax, DWORD PTR [edi+396]
	mov DWORD PTR [edi+396], eax
	mov eax, DWORD PTR [edi+432]
	sbb eax, DWORD PTR [edi+400]
	mov DWORD PTR [edi+400], eax
	mov eax, DWORD PTR [edi+436]
	sbb eax, DWORD PTR [edi+404]
	mov DWORD PTR [edi+404], eax
	mov eax, DWORD PTR [edi+440]
	sbb eax, DWORD PTR [edi+408]
	mov DWORD PTR [edi+408], eax
	mov eax, DWORD PTR [edi+444]
	sbb eax, DWORD PTR [edi+412]
	mov DWORD PTR [edi+412], eax
	sbb ecx, ecx
	and ecx, 38
	mov eax, DWORD PTR [edi+384]
	sbb eax, ecx
	mov DWORD PTR [edi+384], eax
	mov eax, DWORD PTR [edi+388]
	sbb eax, 0
	mov DWORD PTR [edi+388], eax
	mov eax, DWORD PTR [edi+392]
	sbb eax, 0
	mov DWORD PTR [edi+392], eax
	mov eax, DWORD PTR [edi+396]
	sbb eax, 0
	mov DWORD PTR [edi+396], eax
	mov eax, DWORD PTR [edi+400]
	sbb eax, 0
	mov DWORD PTR [edi+400], eax
	mov eax, DWORD PTR [edi+404]
	sbb eax, 0
	mov DWORD PTR [edi+404], eax
	mov eax, DWORD PTR [edi+408]
	sbb eax, 0
	mov DWORD PTR [edi+408], eax
	mov eax, DWORD PTR [edi+412]
	sbb eax, 0
	mov DWORD PTR [edi+412], eax
	sbb ecx, ecx
	and ecx, 38
	mov eax, DWORD PTR [edi+384]
	sbb eax, ecx
	mov DWORD PTR [edi+384], eax
	mov ebx, 0
	mov ecx, 0
	mov esi, 0
	mov eax, DWORD PTR [edi+320]
	mov edx, DWORD PTR [edi+384]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+864], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+320]
	mov edx, DWORD PTR [edi+388]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+324]
	mov edx, DWORD PTR [edi+384]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+868], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+320]
	mov edx, DWORD PTR [edi+392]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+324]
	mov edx, DWORD PTR [edi+388]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+328]
	mov edx, DWORD PTR [edi+384]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+872], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+320]
	mov edx, DWORD PTR [edi+396]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+324]
	mov edx, DWORD PTR [edi+392]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+328]
	mov edx, DWORD PTR [edi+388]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+332]
	mov edx, DWORD PTR [edi+384]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+876], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+320]
	mov edx, DWORD PTR [edi+400]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+324]
	mov edx, DWORD PTR [edi+396]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+328]
	mov edx, DWORD PTR [edi+392]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+332]
	mov edx, DWORD PTR [edi+388]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+336]
	mov edx, DWORD PTR [edi+384]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+880], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+320]
	mov edx, DWORD PTR [edi+404]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+324]
	mov edx, DWORD PTR [edi+400]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+328]
	mov edx, DWORD PTR [edi+396]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+332]
	mov edx, DWORD PTR [edi+392]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+336]
	mov edx, DWORD PTR [edi+388]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+340]
	mov edx, DWORD PTR [edi+384]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+884], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+320]
	mov edx, DWORD PTR [edi+408]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+324]
	mov edx, DWORD PTR [edi+404]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+328]
	mov edx, DWORD PTR [edi+400]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+332]
	mov edx, DWORD PTR [edi+396]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+336]
	mov edx, DWORD PTR [edi+392]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+340]
	mov edx, DWORD PTR [edi+388]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+344]
	mov edx, DWORD PTR [edi+384]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+888], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+320]
	mov edx, DWORD PTR [edi+412]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+324]
	mov edx, DWORD PTR [edi+408]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+328]
	mov edx, DWORD PTR [edi+404]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+332]
	mov edx, DWORD PTR [edi+400]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+336]
	mov edx, DWORD PTR [edi+396]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+340]
	mov edx, DWORD PTR [edi+392]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+344]
	mov edx, DWORD PTR [edi+388]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+348]
	mov edx, DWORD PTR [edi+384]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+892], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+324]
	mov edx, DWORD PTR [edi+412]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+328]
	mov edx, DWORD PTR [edi+408]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+332]
	mov edx, DWORD PTR [edi+404]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+336]
	mov edx, DWORD PTR [edi+400]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+340]
	mov edx, DWORD PTR [edi+396]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+344]
	mov edx, DWORD PTR [edi+392]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+348]
	mov edx, DWORD PTR [edi+388]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+896], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+328]
	mov edx, DWORD PTR [edi+412]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+332]
	mov edx, DWORD PTR [edi+408]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+336]
	mov edx, DWORD PTR [edi+404]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+340]
	mov edx, DWORD PTR [edi+400]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+344]
	mov edx, DWORD PTR [edi+396]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+348]
	mov edx, DWORD PTR [edi+392]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+900], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+332]
	mov edx, DWORD PTR [edi+412]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+336]
	mov edx, DWORD PTR [edi+408]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+340]
	mov edx, DWORD PTR [edi+404]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+344]
	mov edx, DWORD PTR [edi+400]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+348]
	mov edx, DWORD PTR [edi+396]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+904], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+336]
	mov edx, DWORD PTR [edi+412]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+340]
	mov edx, DWORD PTR [edi+408]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+344]
	mov edx, DWORD PTR [edi+404]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+348]
	mov edx, DWORD PTR [edi+400]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+908], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+340]
	mov edx, DWORD PTR [edi+412]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+344]
	mov edx, DWORD PTR [edi+408]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+348]
	mov edx, DWORD PTR [edi+404]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+912], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+344]
	mov edx, DWORD PTR [edi+412]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+348]
	mov edx, DWORD PTR [edi+408]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+916], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+348]
	mov edx, DWORD PTR [edi+412]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+920], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov DWORD PTR [edi+924], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov ebx, 0
	mov ecx, 38
	mov eax, DWORD PTR [edi+896]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+864]
	adc edx, 0
	mov DWORD PTR [edi+64], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+900]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+868]
	adc edx, 0
	mov DWORD PTR [edi+68], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+904]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+872]
	adc edx, 0
	mov DWORD PTR [edi+72], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+908]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+876]
	adc edx, 0
	mov DWORD PTR [edi+76], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+912]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+880]
	adc edx, 0
	mov DWORD PTR [edi+80], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+916]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+884]
	adc edx, 0
	mov DWORD PTR [edi+84], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+920]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+888]
	adc edx, 0
	mov DWORD PTR [edi+88], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+924]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+892]
	adc edx, 0
	mov DWORD PTR [edi+92], eax
	mov ebx, edx
	mov eax, 38
	mul ebx
	mov ecx, eax
	test ecx, ecx
	mov eax, DWORD PTR [edi+64]
	adc eax, ecx
	mov DWORD PTR [edi+64], eax
	mov eax, DWORD PTR [edi+68]
	adc eax, 0
	mov DWORD PTR [edi+68], eax
	mov eax, DWORD PTR [edi+72]
	adc eax, 0
	mov DWORD PTR [edi+72], eax
	mov eax, DWORD PTR [edi+76]
	adc eax, 0
	mov DWORD PTR [edi+76], eax
	mov eax, DWORD PTR [edi+80]
	adc eax, 0
	mov DWORD PTR [edi+80], eax
	mov eax, DWORD PTR [edi+84]
	adc eax, 0
	mov DWORD PTR [edi+84], eax
	mov eax, DWORD PTR [edi+88]
	adc eax, 0
	mov DWORD PTR [edi+88], eax
	mov eax, DWORD PTR [edi+92]
	adc eax, 0
	mov DWORD PTR [edi+92], eax
	sbb ecx, ecx
	and ecx, 38
	mov eax, DWORD PTR [edi+64]
	adc eax, ecx
	mov DWORD PTR [edi+64], eax
	mov ebx, 0
	mov ecx, 0
	mov esi, 0
	mov eax, DWORD PTR [edi+352]
	mov edx, DWORD PTR [edi+448]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+864], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+352]
	mov edx, DWORD PTR [edi+452]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+356]
	mov edx, DWORD PTR [edi+448]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+868], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+352]
	mov edx, DWORD PTR [edi+456]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+356]
	mov edx, DWORD PTR [edi+452]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+360]
	mov edx, DWORD PTR [edi+448]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+872], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+352]
	mov edx, DWORD PTR [edi+460]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+356]
	mov edx, DWORD PTR [edi+456]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+360]
	mov edx, DWORD PTR [edi+452]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+364]
	mov edx, DWORD PTR [edi+448]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+876], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+352]
	mov edx, DWORD PTR [edi+464]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+356]
	mov edx, DWORD PTR [edi+460]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+360]
	mov edx, DWORD PTR [edi+456]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+364]
	mov edx, DWORD PTR [edi+452]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+368]
	mov edx, DWORD PTR [edi+448]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+880], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+352]
	mov edx, DWORD PTR [edi+468]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+356]
	mov edx, DWORD PTR [edi+464]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+360]
	mov edx, DWORD PTR [edi+460]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+364]
	mov edx, DWORD PTR [edi+456]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+368]
	mov edx, DWORD PTR [edi+452]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+372]
	mov edx, DWORD PTR [edi+448]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+884], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+352]
	mov edx, DWORD PTR [edi+472]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+356]
	mov edx, DWORD PTR [edi+468]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+360]
	mov edx, DWORD PTR [edi+464]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+364]
	mov edx, DWORD PTR [edi+460]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+368]
	mov edx, DWORD PTR [edi+456]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+372]
	mov edx, DWORD PTR [edi+452]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+376]
	mov edx, DWORD PTR [edi+448]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+888], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+352]
	mov edx, DWORD PTR [edi+476]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+356]
	mov edx, DWORD PTR [edi+472]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+360]
	mov edx, DWORD PTR [edi+468]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+364]
	mov edx, DWORD PTR [edi+464]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+368]
	mov edx, DWORD PTR [edi+460]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+372]
	mov edx, DWORD PTR [edi+456]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+376]
	mov edx, DWORD PTR [edi+452]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+380]
	mov edx, DWORD PTR [edi+448]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+892], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+356]
	mov edx, DWORD PTR [edi+476]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+360]
	mov edx, DWORD PTR [edi+472]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+364]
	mov edx, DWORD PTR [edi+468]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+368]
	mov edx, DWORD PTR [edi+464]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+372]
	mov edx, DWORD PTR [edi+460]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+376]
	mov edx, DWORD PTR [edi+456]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+380]
	mov edx, DWORD PTR [edi+452]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+896], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+360]
	mov edx, DWORD PTR [edi+476]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+364]
	mov edx, DWORD PTR [edi+472]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+368]
	mov edx, DWORD PTR [edi+468]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+372]
	mov edx, DWORD PTR [edi+464]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+376]
	mov edx, DWORD PTR [edi+460]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+380]
	mov edx, DWORD PTR [edi+456]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+900], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+364]
	mov edx, DWORD PTR [edi+476]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+368]
	mov edx, DWORD PTR [edi+472]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+372]
	mov edx, DWORD PTR [edi+468]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+376]
	mov edx, DWORD PTR [edi+464]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+380]
	mov edx, DWORD PTR [edi+460]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+904], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+368]
	mov edx, DWORD PTR [edi+476]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+372]
	mov edx, DWORD PTR [edi+472]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+376]
	mov edx, DWORD PTR [edi+468]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+380]
	mov edx, DWORD PTR [edi+464]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+908], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+372]
	mov edx, DWORD PTR [edi+476]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+376]
	mov edx, DWORD PTR [edi+472]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+380]
	mov edx, DWORD PTR [edi+468]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+912], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+376]
	mov edx, DWORD PTR [edi+476]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+380]
	mov edx, DWORD PTR [edi+472]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+916], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+380]
	mov edx, DWORD PTR [edi+476]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+920], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov DWORD PTR [edi+924], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov ebx, 0
	mov ecx, 38
	mov eax, DWORD PTR [edi+896]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+864]
	adc edx, 0
	mov DWORD PTR [edi+96], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+900]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+868]
	adc edx, 0
	mov DWORD PTR [edi+100], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+904]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+872]
	adc edx, 0
	mov DWORD PTR [edi+104], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+908]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+876]
	adc edx, 0
	mov DWORD PTR [edi+108], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+912]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+880]
	adc edx, 0
	mov DWORD PTR [edi+112], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+916]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+884]
	adc edx, 0
	mov DWORD PTR [edi+116], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+920]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+888]
	adc edx, 0
	mov DWORD PTR [edi+120], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+924]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+892]
	adc edx, 0
	mov DWORD PTR [edi+124], eax
	mov ebx, edx
	mov eax, 38
	mul ebx
	mov ecx, eax
	test ecx, ecx
	mov eax, DWORD PTR [edi+96]
	adc eax, ecx
	mov DWORD PTR [edi+96], eax
	mov eax, DWORD PTR [edi+100]
	adc eax, 0
	mov DWORD PTR [edi+100], eax
	mov eax, DWORD PTR [edi+104]
	adc eax, 0
	mov DWORD PTR [edi+104], eax
	mov eax, DWORD PTR [edi+108]
	adc eax, 0
	mov DWORD PTR [edi+108], eax
	mov eax, DWORD PTR [edi+112]
	adc eax, 0
	mov DWORD PTR [edi+112], eax
	mov eax, DWORD PTR [edi+116]
	adc eax, 0
	mov DWORD PTR [edi+116], eax
	mov eax, DWORD PTR [edi+120]
	adc eax, 0
	mov DWORD PTR [edi+120], eax
	mov eax, DWORD PTR [edi+124]
	adc eax, 0
	mov DWORD PTR [edi+124], eax
	sbb ecx, ecx
	and ecx, 38
	mov eax, DWORD PTR [edi+96]
	adc eax, ecx
	mov DWORD PTR [edi+96], eax
	mov ebx, 0
	mov ecx, 0
	mov esi, 0
	mov eax, DWORD PTR [edi+384]
	mov edx, DWORD PTR [edi+352]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+864], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+384]
	mov edx, DWORD PTR [edi+356]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+388]
	mov edx, DWORD PTR [edi+352]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+868], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+384]
	mov edx, DWORD PTR [edi+360]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+388]
	mov edx, DWORD PTR [edi+356]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+392]
	mov edx, DWORD PTR [edi+352]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+872], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+384]
	mov edx, DWORD PTR [edi+364]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+388]
	mov edx, DWORD PTR [edi+360]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+392]
	mov edx, DWORD PTR [edi+356]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+396]
	mov edx, DWORD PTR [edi+352]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+876], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+384]
	mov edx, DWORD PTR [edi+368]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+388]
	mov edx, DWORD PTR [edi+364]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+392]
	mov edx, DWORD PTR [edi+360]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+396]
	mov edx, DWORD PTR [edi+356]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+400]
	mov edx, DWORD PTR [edi+352]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+880], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+384]
	mov edx, DWORD PTR [edi+372]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+388]
	mov edx, DWORD PTR [edi+368]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+392]
	mov edx, DWORD PTR [edi+364]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+396]
	mov edx, DWORD PTR [edi+360]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+400]
	mov edx, DWORD PTR [edi+356]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+404]
	mov edx, DWORD PTR [edi+352]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+884], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+384]
	mov edx, DWORD PTR [edi+376]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+388]
	mov edx, DWORD PTR [edi+372]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+392]
	mov edx, DWORD PTR [edi+368]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+396]
	mov edx, DWORD PTR [edi+364]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+400]
	mov edx, DWORD PTR [edi+360]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+404]
	mov edx, DWORD PTR [edi+356]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+408]
	mov edx, DWORD PTR [edi+352]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+888], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+384]
	mov edx, DWORD PTR [edi+380]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+388]
	mov edx, DWORD PTR [edi+376]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+392]
	mov edx, DWORD PTR [edi+372]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+396]
	mov edx, DWORD PTR [edi+368]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+400]
	mov edx, DWORD PTR [edi+364]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+404]
	mov edx, DWORD PTR [edi+360]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+408]
	mov edx, DWORD PTR [edi+356]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+412]
	mov edx, DWORD PTR [edi+352]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+892], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+388]
	mov edx, DWORD PTR [edi+380]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+392]
	mov edx, DWORD PTR [edi+376]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+396]
	mov edx, DWORD PTR [edi+372]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+400]
	mov edx, DWORD PTR [edi+368]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+404]
	mov edx, DWORD PTR [edi+364]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+408]
	mov edx, DWORD PTR [edi+360]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+412]
	mov edx, DWORD PTR [edi+356]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+896], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+392]
	mov edx, DWORD PTR [edi+380]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+396]
	mov edx, DWORD PTR [edi+376]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+400]
	mov edx, DWORD PTR [edi+372]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+404]
	mov edx, DWORD PTR [edi+368]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+408]
	mov edx, DWORD PTR [edi+364]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+412]
	mov edx, DWORD PTR [edi+360]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+900], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+396]
	mov edx, DWORD PTR [edi+380]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+400]
	mov edx, DWORD PTR [edi+376]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+404]
	mov edx, DWORD PTR [edi+372]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+408]
	mov edx, DWORD PTR [edi+368]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+412]
	mov edx, DWORD PTR [edi+364]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+904], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+400]
	mov edx, DWORD PTR [edi+380]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+404]
	mov edx, DWORD PTR [edi+376]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+408]
	mov edx, DWORD PTR [edi+372]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+412]
	mov edx, DWORD PTR [edi+368]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+908], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+404]
	mov edx, DWORD PTR [edi+380]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+408]
	mov edx, DWORD PTR [edi+376]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+412]
	mov edx, DWORD PTR [edi+372]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+912], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+408]
	mov edx, DWORD PTR [edi+380]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+412]
	mov edx, DWORD PTR [edi+376]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+916], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+412]
	mov edx, DWORD PTR [edi+380]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+920], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov DWORD PTR [edi+924], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov ebx, 0
	mov ecx, 38
	mov eax, DWORD PTR [edi+896]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+864]
	adc edx, 0
	mov DWORD PTR [edi+128], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+900]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+868]
	adc edx, 0
	mov DWORD PTR [edi+132], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+904]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+872]
	adc edx, 0
	mov DWORD PTR [edi+136], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+908]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+876]
	adc edx, 0
	mov DWORD PTR [edi+140], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+912]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+880]
	adc edx, 0
	mov DWORD PTR [edi+144], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+916]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+884]
	adc edx, 0
	mov DWORD PTR [edi+148], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+920]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+888]
	adc edx, 0
	mov DWORD PTR [edi+152], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+924]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+892]
	adc edx, 0
	mov DWORD PTR [edi+156], eax
	mov ebx, edx
	mov eax, 38
	mul ebx
	mov ecx, eax
	test ecx, ecx
	mov eax, DWORD PTR [edi+128]
	adc eax, ecx
	mov DWORD PTR [edi+128], eax
	mov eax, DWORD PTR [edi+132]
	adc eax, 0
	mov DWORD PTR [edi+132], eax
	mov eax, DWORD PTR [edi+136]
	adc eax, 0
	mov DWORD PTR [edi+136], eax
	mov eax, DWORD PTR [edi+140]
	adc eax, 0
	mov DWORD PTR [edi+140], eax
	mov eax, DWORD PTR [edi+144]
	adc eax, 0
	mov DWORD PTR [edi+144], eax
	mov eax, DWORD PTR [edi+148]
	adc eax, 0
	mov DWORD PTR [edi+148], eax
	mov eax, DWORD PTR [edi+152]
	adc eax, 0
	mov DWORD PTR [edi+152], eax
	mov eax, DWORD PTR [edi+156]
	adc eax, 0
	mov DWORD PTR [edi+156], eax
	sbb ecx, ecx
	and ecx, 38
	mov eax, DWORD PTR [edi+128]
	adc eax, ecx
	mov DWORD PTR [edi+128], eax
	mov ebx, 0
	mov ecx, 0
	mov esi, 0
	mov eax, DWORD PTR [edi+320]
	mov edx, DWORD PTR [edi+448]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+864], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+320]
	mov edx, DWORD PTR [edi+452]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+324]
	mov edx, DWORD PTR [edi+448]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+868], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+320]
	mov edx, DWORD PTR [edi+456]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+324]
	mov edx, DWORD PTR [edi+452]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+328]
	mov edx, DWORD PTR [edi+448]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+872], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+320]
	mov edx, DWORD PTR [edi+460]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+324]
	mov edx, DWORD PTR [edi+456]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+328]
	mov edx, DWORD PTR [edi+452]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+332]
	mov edx, DWORD PTR [edi+448]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+876], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+320]
	mov edx, DWORD PTR [edi+464]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+324]
	mov edx, DWORD PTR [edi+460]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+328]
	mov edx, DWORD PTR [edi+456]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+332]
	mov edx, DWORD PTR [edi+452]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+336]
	mov edx, DWORD PTR [edi+448]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+880], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+320]
	mov edx, DWORD PTR [edi+468]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+324]
	mov edx, DWORD PTR [edi+464]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+328]
	mov edx, DWORD PTR [edi+460]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+332]
	mov edx, DWORD PTR [edi+456]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+336]
	mov edx, DWORD PTR [edi+452]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+340]
	mov edx, DWORD PTR [edi+448]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+884], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+320]
	mov edx, DWORD PTR [edi+472]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+324]
	mov edx, DWORD PTR [edi+468]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+328]
	mov edx, DWORD PTR [edi+464]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+332]
	mov edx, DWORD PTR [edi+460]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+336]
	mov edx, DWORD PTR [edi+456]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+340]
	mov edx, DWORD PTR [edi+452]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+344]
	mov edx, DWORD PTR [edi+448]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+888], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+320]
	mov edx, DWORD PTR [edi+476]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+324]
	mov edx, DWORD PTR [edi+472]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+328]
	mov edx, DWORD PTR [edi+468]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+332]
	mov edx, DWORD PTR [edi+464]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+336]
	mov edx, DWORD PTR [edi+460]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+340]
	mov edx, DWORD PTR [edi+456]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+344]
	mov edx, DWORD PTR [edi+452]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+348]
	mov edx, DWORD PTR [edi+448]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+892], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+324]
	mov edx, DWORD PTR [edi+476]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+328]
	mov edx, DWORD PTR [edi+472]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+332]
	mov edx, DWORD PTR [edi+468]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+336]
	mov edx, DWORD PTR [edi+464]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+340]
	mov edx, DWORD PTR [edi+460]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+344]
	mov edx, DWORD PTR [edi+456]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+348]
	mov edx, DWORD PTR [edi+452]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+896], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+328]
	mov edx, DWORD PTR [edi+476]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+332]
	mov edx, DWORD PTR [edi+472]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+336]
	mov edx, DWORD PTR [edi+468]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+340]
	mov edx, DWORD PTR [edi+464]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+344]
	mov edx, DWORD PTR [edi+460]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+348]
	mov edx, DWORD PTR [edi+456]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+900], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+332]
	mov edx, DWORD PTR [edi+476]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+336]
	mov edx, DWORD PTR [edi+472]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+340]
	mov edx, DWORD PTR [edi+468]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+344]
	mov edx, DWORD PTR [edi+464]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+348]
	mov edx, DWORD PTR [edi+460]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+904], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+336]
	mov edx, DWORD PTR [edi+476]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+340]
	mov edx, DWORD PTR [edi+472]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+344]
	mov edx, DWORD PTR [edi+468]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+348]
	mov edx, DWORD PTR [edi+464]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+908], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+340]
	mov edx, DWORD PTR [edi+476]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+344]
	mov edx, DWORD PTR [edi+472]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+348]
	mov edx, DWORD PTR [edi+468]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+912], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+344]
	mov edx, DWORD PTR [edi+476]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov eax, DWORD PTR [edi+348]
	mov edx, DWORD PTR [edi+472]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+916], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov eax, DWORD PTR [edi+348]
	mov edx, DWORD PTR [edi+476]
	mul edx
	add ebx, eax
	adc ecx, edx
	adc esi, 0
	mov DWORD PTR [edi+920], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov DWORD PTR [edi+924], ebx
	mov ebx, ecx
	mov ecx, esi
	mov esi, 0
	mov ebx, 0
	mov ecx, 38
	mov eax, DWORD PTR [edi+896]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+864]
	adc edx, 0
	mov DWORD PTR [edi+160], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+900]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+868]
	adc edx, 0
	mov DWORD PTR [edi+164], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+904]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+872]
	adc edx, 0
	mov DWORD PTR [edi+168], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+908]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+876]
	adc edx, 0
	mov DWORD PTR [edi+172], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+912]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+880]
	adc edx, 0
	mov DWORD PTR [edi+176], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+916]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+884]
	adc edx, 0
	mov DWORD PTR [edi+180], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+920]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+888]
	adc edx, 0
	mov DWORD PTR [edi+184], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+924]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [edi+892]
	adc edx, 0
	mov DWORD PTR [edi+188], eax
	mov ebx, edx
	mov eax, 38
	mul ebx
	mov ecx, eax
	test ecx, ecx
	mov eax, DWORD PTR [edi+160]
	adc eax, ecx
	mov DWORD PTR [edi+160], eax
	mov eax, DWORD PTR [edi+164]
	adc eax, 0
	mov DWORD PTR [edi+164], eax
	mov eax, DWORD PTR [edi+168]
	adc eax, 0
	mov DWORD PTR [edi+168], eax
	mov eax, DWORD PTR [edi+172]
	adc eax, 0
	mov DWORD PTR [edi+172], eax
	mov eax, DWORD PTR [edi+176]
	adc eax, 0
	mov DWORD PTR [edi+176], eax
	mov eax, DWORD PTR [edi+180]
	adc eax, 0
	mov DWORD PTR [edi+180], eax
	mov eax, DWORD PTR [edi+184]
	adc eax, 0
	mov DWORD PTR [edi+184], eax
	mov eax, DWORD PTR [edi+188]
	adc eax, 0
	mov DWORD PTR [edi+188], eax
	sbb ecx, ecx
	and ecx, 38
	mov eax, DWORD PTR [edi+160]
	adc eax, ecx
	mov DWORD PTR [edi+160], eax
	mov eax, DWORD PTR [edi+1168]
	add eax, 1
	mov DWORD PTR [edi+1168], eax
	cmp eax, 32
	jne 20b
	ret
	.p2align 6
