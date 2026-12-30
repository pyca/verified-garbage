// The functions of `src/internal/vg_seed_round.rs` of `verified-garbage-asm-x86_64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_seed_round:
	mov eax, DWORD PTR [r9+872]
	xor eax, r11d
	mov DWORD PTR [r9+552], eax
	xor eax, DWORD PTR [r9+936]
	xor eax, r12d
	mov DWORD PTR [r9+488], eax
	mov eax, DWORD PTR [r9+876]
	xor eax, r11d
	mov DWORD PTR [r9+556], eax
	xor eax, DWORD PTR [r9+940]
	xor eax, r12d
	mov DWORD PTR [r9+492], eax
	mov eax, DWORD PTR [r9+880]
	xor eax, r11d
	mov DWORD PTR [r9+560], eax
	xor eax, DWORD PTR [r9+944]
	xor eax, r12d
	mov DWORD PTR [r9+496], eax
	mov eax, DWORD PTR [r9+884]
	xor eax, r11d
	mov DWORD PTR [r9+564], eax
	xor eax, DWORD PTR [r9+948]
	xor eax, r12d
	mov DWORD PTR [r9+500], eax
	mov eax, DWORD PTR [r9+888]
	xor eax, r11d
	mov DWORD PTR [r9+568], eax
	xor eax, DWORD PTR [r9+952]
	xor eax, r12d
	mov DWORD PTR [r9+504], eax
	mov eax, DWORD PTR [r9+892]
	xor eax, r11d
	mov DWORD PTR [r9+572], eax
	xor eax, DWORD PTR [r9+956]
	xor eax, r12d
	mov DWORD PTR [r9+508], eax
	mov eax, DWORD PTR [r9+896]
	xor eax, r11d
	mov DWORD PTR [r9+576], eax
	xor eax, DWORD PTR [r9+960]
	xor eax, r12d
	mov DWORD PTR [r9+512], eax
	mov eax, DWORD PTR [r9+900]
	xor eax, r11d
	mov DWORD PTR [r9+580], eax
	xor eax, DWORD PTR [r9+964]
	xor eax, r12d
	mov DWORD PTR [r9+516], eax
	mov eax, DWORD PTR [r9+904]
	xor eax, r11d
	mov DWORD PTR [r9+584], eax
	xor eax, DWORD PTR [r9+968]
	xor eax, r12d
	mov DWORD PTR [r9+520], eax
	mov eax, DWORD PTR [r9+908]
	xor eax, r11d
	mov DWORD PTR [r9+588], eax
	xor eax, DWORD PTR [r9+972]
	xor eax, r12d
	mov DWORD PTR [r9+524], eax
	mov eax, DWORD PTR [r9+912]
	xor eax, r11d
	mov DWORD PTR [r9+592], eax
	xor eax, DWORD PTR [r9+976]
	xor eax, r12d
	mov DWORD PTR [r9+528], eax
	mov eax, DWORD PTR [r9+916]
	xor eax, r11d
	mov DWORD PTR [r9+596], eax
	xor eax, DWORD PTR [r9+980]
	xor eax, r12d
	mov DWORD PTR [r9+532], eax
	mov eax, DWORD PTR [r9+920]
	xor eax, r11d
	mov DWORD PTR [r9+600], eax
	xor eax, DWORD PTR [r9+984]
	xor eax, r12d
	mov DWORD PTR [r9+536], eax
	mov eax, DWORD PTR [r9+924]
	xor eax, r11d
	mov DWORD PTR [r9+604], eax
	xor eax, DWORD PTR [r9+988]
	xor eax, r12d
	mov DWORD PTR [r9+540], eax
	mov eax, DWORD PTR [r9+928]
	xor eax, r11d
	mov DWORD PTR [r9+608], eax
	xor eax, DWORD PTR [r9+992]
	xor eax, r12d
	mov DWORD PTR [r9+544], eax
	mov eax, DWORD PTR [r9+932]
	xor eax, r11d
	mov DWORD PTR [r9+612], eax
	xor eax, DWORD PTR [r9+996]
	xor eax, r12d
	mov DWORD PTR [r9+548], eax
	call {vg_seed_g16}
	mov eax, DWORD PTR [r9+488]
	mov DWORD PTR [r9+616], eax
	add eax, DWORD PTR [r9+552]
	mov DWORD PTR [r9+488], eax
	mov eax, DWORD PTR [r9+492]
	mov DWORD PTR [r9+620], eax
	add eax, DWORD PTR [r9+556]
	mov DWORD PTR [r9+492], eax
	mov eax, DWORD PTR [r9+496]
	mov DWORD PTR [r9+624], eax
	add eax, DWORD PTR [r9+560]
	mov DWORD PTR [r9+496], eax
	mov eax, DWORD PTR [r9+500]
	mov DWORD PTR [r9+628], eax
	add eax, DWORD PTR [r9+564]
	mov DWORD PTR [r9+500], eax
	mov eax, DWORD PTR [r9+504]
	mov DWORD PTR [r9+632], eax
	add eax, DWORD PTR [r9+568]
	mov DWORD PTR [r9+504], eax
	mov eax, DWORD PTR [r9+508]
	mov DWORD PTR [r9+636], eax
	add eax, DWORD PTR [r9+572]
	mov DWORD PTR [r9+508], eax
	mov eax, DWORD PTR [r9+512]
	mov DWORD PTR [r9+640], eax
	add eax, DWORD PTR [r9+576]
	mov DWORD PTR [r9+512], eax
	mov eax, DWORD PTR [r9+516]
	mov DWORD PTR [r9+644], eax
	add eax, DWORD PTR [r9+580]
	mov DWORD PTR [r9+516], eax
	mov eax, DWORD PTR [r9+520]
	mov DWORD PTR [r9+648], eax
	add eax, DWORD PTR [r9+584]
	mov DWORD PTR [r9+520], eax
	mov eax, DWORD PTR [r9+524]
	mov DWORD PTR [r9+652], eax
	add eax, DWORD PTR [r9+588]
	mov DWORD PTR [r9+524], eax
	mov eax, DWORD PTR [r9+528]
	mov DWORD PTR [r9+656], eax
	add eax, DWORD PTR [r9+592]
	mov DWORD PTR [r9+528], eax
	mov eax, DWORD PTR [r9+532]
	mov DWORD PTR [r9+660], eax
	add eax, DWORD PTR [r9+596]
	mov DWORD PTR [r9+532], eax
	mov eax, DWORD PTR [r9+536]
	mov DWORD PTR [r9+664], eax
	add eax, DWORD PTR [r9+600]
	mov DWORD PTR [r9+536], eax
	mov eax, DWORD PTR [r9+540]
	mov DWORD PTR [r9+668], eax
	add eax, DWORD PTR [r9+604]
	mov DWORD PTR [r9+540], eax
	mov eax, DWORD PTR [r9+544]
	mov DWORD PTR [r9+672], eax
	add eax, DWORD PTR [r9+608]
	mov DWORD PTR [r9+544], eax
	mov eax, DWORD PTR [r9+548]
	mov DWORD PTR [r9+676], eax
	add eax, DWORD PTR [r9+612]
	mov DWORD PTR [r9+548], eax
	call {vg_seed_g16}
	mov eax, DWORD PTR [r9+488]
	mov DWORD PTR [r9+680], eax
	add eax, DWORD PTR [r9+616]
	mov DWORD PTR [r9+488], eax
	mov eax, DWORD PTR [r9+492]
	mov DWORD PTR [r9+684], eax
	add eax, DWORD PTR [r9+620]
	mov DWORD PTR [r9+492], eax
	mov eax, DWORD PTR [r9+496]
	mov DWORD PTR [r9+688], eax
	add eax, DWORD PTR [r9+624]
	mov DWORD PTR [r9+496], eax
	mov eax, DWORD PTR [r9+500]
	mov DWORD PTR [r9+692], eax
	add eax, DWORD PTR [r9+628]
	mov DWORD PTR [r9+500], eax
	mov eax, DWORD PTR [r9+504]
	mov DWORD PTR [r9+696], eax
	add eax, DWORD PTR [r9+632]
	mov DWORD PTR [r9+504], eax
	mov eax, DWORD PTR [r9+508]
	mov DWORD PTR [r9+700], eax
	add eax, DWORD PTR [r9+636]
	mov DWORD PTR [r9+508], eax
	mov eax, DWORD PTR [r9+512]
	mov DWORD PTR [r9+704], eax
	add eax, DWORD PTR [r9+640]
	mov DWORD PTR [r9+512], eax
	mov eax, DWORD PTR [r9+516]
	mov DWORD PTR [r9+708], eax
	add eax, DWORD PTR [r9+644]
	mov DWORD PTR [r9+516], eax
	mov eax, DWORD PTR [r9+520]
	mov DWORD PTR [r9+712], eax
	add eax, DWORD PTR [r9+648]
	mov DWORD PTR [r9+520], eax
	mov eax, DWORD PTR [r9+524]
	mov DWORD PTR [r9+716], eax
	add eax, DWORD PTR [r9+652]
	mov DWORD PTR [r9+524], eax
	mov eax, DWORD PTR [r9+528]
	mov DWORD PTR [r9+720], eax
	add eax, DWORD PTR [r9+656]
	mov DWORD PTR [r9+528], eax
	mov eax, DWORD PTR [r9+532]
	mov DWORD PTR [r9+724], eax
	add eax, DWORD PTR [r9+660]
	mov DWORD PTR [r9+532], eax
	mov eax, DWORD PTR [r9+536]
	mov DWORD PTR [r9+728], eax
	add eax, DWORD PTR [r9+664]
	mov DWORD PTR [r9+536], eax
	mov eax, DWORD PTR [r9+540]
	mov DWORD PTR [r9+732], eax
	add eax, DWORD PTR [r9+668]
	mov DWORD PTR [r9+540], eax
	mov eax, DWORD PTR [r9+544]
	mov DWORD PTR [r9+736], eax
	add eax, DWORD PTR [r9+672]
	mov DWORD PTR [r9+544], eax
	mov eax, DWORD PTR [r9+548]
	mov DWORD PTR [r9+740], eax
	add eax, DWORD PTR [r9+676]
	mov DWORD PTR [r9+548], eax
	call {vg_seed_g16}
	mov eax, DWORD PTR [r9+488]
	mov ecx, DWORD PTR [r9+808]
	xor ecx, eax
	mov DWORD PTR [r9+808], ecx
	add eax, DWORD PTR [r9+680]
	xor eax, DWORD PTR [r9+744]
	mov DWORD PTR [r9+744], eax
	mov eax, DWORD PTR [r9+492]
	mov ecx, DWORD PTR [r9+812]
	xor ecx, eax
	mov DWORD PTR [r9+812], ecx
	add eax, DWORD PTR [r9+684]
	xor eax, DWORD PTR [r9+748]
	mov DWORD PTR [r9+748], eax
	mov eax, DWORD PTR [r9+496]
	mov ecx, DWORD PTR [r9+816]
	xor ecx, eax
	mov DWORD PTR [r9+816], ecx
	add eax, DWORD PTR [r9+688]
	xor eax, DWORD PTR [r9+752]
	mov DWORD PTR [r9+752], eax
	mov eax, DWORD PTR [r9+500]
	mov ecx, DWORD PTR [r9+820]
	xor ecx, eax
	mov DWORD PTR [r9+820], ecx
	add eax, DWORD PTR [r9+692]
	xor eax, DWORD PTR [r9+756]
	mov DWORD PTR [r9+756], eax
	mov eax, DWORD PTR [r9+504]
	mov ecx, DWORD PTR [r9+824]
	xor ecx, eax
	mov DWORD PTR [r9+824], ecx
	add eax, DWORD PTR [r9+696]
	xor eax, DWORD PTR [r9+760]
	mov DWORD PTR [r9+760], eax
	mov eax, DWORD PTR [r9+508]
	mov ecx, DWORD PTR [r9+828]
	xor ecx, eax
	mov DWORD PTR [r9+828], ecx
	add eax, DWORD PTR [r9+700]
	xor eax, DWORD PTR [r9+764]
	mov DWORD PTR [r9+764], eax
	mov eax, DWORD PTR [r9+512]
	mov ecx, DWORD PTR [r9+832]
	xor ecx, eax
	mov DWORD PTR [r9+832], ecx
	add eax, DWORD PTR [r9+704]
	xor eax, DWORD PTR [r9+768]
	mov DWORD PTR [r9+768], eax
	mov eax, DWORD PTR [r9+516]
	mov ecx, DWORD PTR [r9+836]
	xor ecx, eax
	mov DWORD PTR [r9+836], ecx
	add eax, DWORD PTR [r9+708]
	xor eax, DWORD PTR [r9+772]
	mov DWORD PTR [r9+772], eax
	mov eax, DWORD PTR [r9+520]
	mov ecx, DWORD PTR [r9+840]
	xor ecx, eax
	mov DWORD PTR [r9+840], ecx
	add eax, DWORD PTR [r9+712]
	xor eax, DWORD PTR [r9+776]
	mov DWORD PTR [r9+776], eax
	mov eax, DWORD PTR [r9+524]
	mov ecx, DWORD PTR [r9+844]
	xor ecx, eax
	mov DWORD PTR [r9+844], ecx
	add eax, DWORD PTR [r9+716]
	xor eax, DWORD PTR [r9+780]
	mov DWORD PTR [r9+780], eax
	mov eax, DWORD PTR [r9+528]
	mov ecx, DWORD PTR [r9+848]
	xor ecx, eax
	mov DWORD PTR [r9+848], ecx
	add eax, DWORD PTR [r9+720]
	xor eax, DWORD PTR [r9+784]
	mov DWORD PTR [r9+784], eax
	mov eax, DWORD PTR [r9+532]
	mov ecx, DWORD PTR [r9+852]
	xor ecx, eax
	mov DWORD PTR [r9+852], ecx
	add eax, DWORD PTR [r9+724]
	xor eax, DWORD PTR [r9+788]
	mov DWORD PTR [r9+788], eax
	mov eax, DWORD PTR [r9+536]
	mov ecx, DWORD PTR [r9+856]
	xor ecx, eax
	mov DWORD PTR [r9+856], ecx
	add eax, DWORD PTR [r9+728]
	xor eax, DWORD PTR [r9+792]
	mov DWORD PTR [r9+792], eax
	mov eax, DWORD PTR [r9+540]
	mov ecx, DWORD PTR [r9+860]
	xor ecx, eax
	mov DWORD PTR [r9+860], ecx
	add eax, DWORD PTR [r9+732]
	xor eax, DWORD PTR [r9+796]
	mov DWORD PTR [r9+796], eax
	mov eax, DWORD PTR [r9+544]
	mov ecx, DWORD PTR [r9+864]
	xor ecx, eax
	mov DWORD PTR [r9+864], ecx
	add eax, DWORD PTR [r9+736]
	xor eax, DWORD PTR [r9+800]
	mov DWORD PTR [r9+800], eax
	mov eax, DWORD PTR [r9+548]
	mov ecx, DWORD PTR [r9+868]
	xor ecx, eax
	mov DWORD PTR [r9+868], ecx
	add eax, DWORD PTR [r9+740]
	xor eax, DWORD PTR [r9+804]
	mov DWORD PTR [r9+804], eax
	mov rax, QWORD PTR [r9+744]
	mov rcx, QWORD PTR [r9+872]
	mov QWORD PTR [r9+744], rcx
	mov QWORD PTR [r9+872], rax
	mov rax, QWORD PTR [r9+752]
	mov rcx, QWORD PTR [r9+880]
	mov QWORD PTR [r9+752], rcx
	mov QWORD PTR [r9+880], rax
	mov rax, QWORD PTR [r9+760]
	mov rcx, QWORD PTR [r9+888]
	mov QWORD PTR [r9+760], rcx
	mov QWORD PTR [r9+888], rax
	mov rax, QWORD PTR [r9+768]
	mov rcx, QWORD PTR [r9+896]
	mov QWORD PTR [r9+768], rcx
	mov QWORD PTR [r9+896], rax
	mov rax, QWORD PTR [r9+776]
	mov rcx, QWORD PTR [r9+904]
	mov QWORD PTR [r9+776], rcx
	mov QWORD PTR [r9+904], rax
	mov rax, QWORD PTR [r9+784]
	mov rcx, QWORD PTR [r9+912]
	mov QWORD PTR [r9+784], rcx
	mov QWORD PTR [r9+912], rax
	mov rax, QWORD PTR [r9+792]
	mov rcx, QWORD PTR [r9+920]
	mov QWORD PTR [r9+792], rcx
	mov QWORD PTR [r9+920], rax
	mov rax, QWORD PTR [r9+800]
	mov rcx, QWORD PTR [r9+928]
	mov QWORD PTR [r9+800], rcx
	mov QWORD PTR [r9+928], rax
	mov rax, QWORD PTR [r9+808]
	mov rcx, QWORD PTR [r9+936]
	mov QWORD PTR [r9+808], rcx
	mov QWORD PTR [r9+936], rax
	mov rax, QWORD PTR [r9+816]
	mov rcx, QWORD PTR [r9+944]
	mov QWORD PTR [r9+816], rcx
	mov QWORD PTR [r9+944], rax
	mov rax, QWORD PTR [r9+824]
	mov rcx, QWORD PTR [r9+952]
	mov QWORD PTR [r9+824], rcx
	mov QWORD PTR [r9+952], rax
	mov rax, QWORD PTR [r9+832]
	mov rcx, QWORD PTR [r9+960]
	mov QWORD PTR [r9+832], rcx
	mov QWORD PTR [r9+960], rax
	mov rax, QWORD PTR [r9+840]
	mov rcx, QWORD PTR [r9+968]
	mov QWORD PTR [r9+840], rcx
	mov QWORD PTR [r9+968], rax
	mov rax, QWORD PTR [r9+848]
	mov rcx, QWORD PTR [r9+976]
	mov QWORD PTR [r9+848], rcx
	mov QWORD PTR [r9+976], rax
	mov rax, QWORD PTR [r9+856]
	mov rcx, QWORD PTR [r9+984]
	mov QWORD PTR [r9+856], rcx
	mov QWORD PTR [r9+984], rax
	mov rax, QWORD PTR [r9+864]
	mov rcx, QWORD PTR [r9+992]
	mov QWORD PTR [r9+864], rcx
	mov QWORD PTR [r9+992], rax
	ret
	.p2align 6
