// The functions of `src/internal/vg_inv256.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv256:
	mov eax, DWORD PTR [edi+16]
	mov DWORD PTR [edi+1536], eax
	mov eax, DWORD PTR [edi+20]
	mov DWORD PTR [edi+1540], eax
	mov eax, DWORD PTR [edi+24]
	mov DWORD PTR [edi+1544], eax
	mov eax, DWORD PTR [edi+28]
	mov DWORD PTR [edi+1548], eax
	mov eax, DWORD PTR [edi+32]
	mov DWORD PTR [edi+1552], eax
	mov eax, DWORD PTR [edi+36]
	mov DWORD PTR [edi+1556], eax
	mov eax, DWORD PTR [edi+40]
	mov DWORD PTR [edi+1560], eax
	mov eax, DWORD PTR [edi+44]
	mov DWORD PTR [edi+1564], eax
	mov eax, 0
	mov DWORD PTR [edi+1568], eax
	mov eax, DWORD PTR [edi+1504]
	mov DWORD PTR [edi+1572], eax
	mov eax, DWORD PTR [edi+1508]
	mov DWORD PTR [edi+1576], eax
	mov eax, DWORD PTR [edi+1512]
	mov DWORD PTR [edi+1580], eax
	mov eax, DWORD PTR [edi+1516]
	mov DWORD PTR [edi+1584], eax
	mov eax, DWORD PTR [edi+1520]
	mov DWORD PTR [edi+1588], eax
	mov eax, DWORD PTR [edi+1524]
	mov DWORD PTR [edi+1592], eax
	mov eax, DWORD PTR [edi+1528]
	mov DWORD PTR [edi+1596], eax
	mov eax, DWORD PTR [edi+1532]
	mov DWORD PTR [edi+1600], eax
	mov eax, 0
	mov DWORD PTR [edi+1604], eax
	mov eax, 0
	mov DWORD PTR [edi+1608], eax
	mov DWORD PTR [edi+1612], eax
	mov DWORD PTR [edi+1616], eax
	mov DWORD PTR [edi+1620], eax
	mov DWORD PTR [edi+1624], eax
	mov DWORD PTR [edi+1628], eax
	mov DWORD PTR [edi+1632], eax
	mov DWORD PTR [edi+1636], eax
	mov eax, 0
	mov DWORD PTR [edi+1640], eax
	mov DWORD PTR [edi+1644], eax
	mov DWORD PTR [edi+1648], eax
	mov DWORD PTR [edi+1652], eax
	mov DWORD PTR [edi+1656], eax
	mov DWORD PTR [edi+1660], eax
	mov DWORD PTR [edi+1664], eax
	mov DWORD PTR [edi+1668], eax
	mov eax, 1
	mov DWORD PTR [edi+1640], eax
	mov eax, 1
	mov DWORD PTR [edi+1824], eax
	mov eax, 20
	mov DWORD PTR [edi+1852], eax
20:
	mov eax, DWORD PTR [edi+1536]
	mov DWORD PTR [edi+1828], eax
	mov eax, DWORD PTR [edi+1572]
	mov DWORD PTR [edi+1832], eax
	mov eax, 1
	mov DWORD PTR [edi+1836], eax
	mov eax, 0
	mov DWORD PTR [edi+1840], eax
	mov eax, 0
	mov DWORD PTR [edi+1844], eax
	mov eax, 1
	mov DWORD PTR [edi+1848], eax
	mov esi, 30
21:
	sub esi, 1
	mov eax, DWORD PTR [edi+1832]
	mov edx, DWORD PTR [edi+1824]
	mov ebx, edx
	and eax, 1
	mov ecx, 0
	sub ecx, eax
	shr edx, 31
	sub edx, 1
	and edx, ecx
	mov eax, ebx
	xor eax, edx
	sub eax, edx
	add eax, 2
	mov DWORD PTR [edi+1824], eax
	mov ebx, DWORD PTR [edi+1828]
	mov eax, DWORD PTR [edi+1832]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	shr eax, 1
	mov DWORD PTR [edi+1828], ebx
	mov DWORD PTR [edi+1832], eax
	mov ebx, DWORD PTR [edi+1836]
	mov eax, DWORD PTR [edi+1844]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	add ebx, ebx
	mov DWORD PTR [edi+1836], ebx
	mov DWORD PTR [edi+1844], eax
	mov ebx, DWORD PTR [edi+1840]
	mov eax, DWORD PTR [edi+1848]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	add ebx, ebx
	mov DWORD PTR [edi+1840], ebx
	mov DWORD PTR [edi+1848], eax
	test esi, esi
	jne 21b
	mov eax, 0
	mov DWORD PTR [edi+1744], eax
	mov DWORD PTR [edi+1748], eax
	mov DWORD PTR [edi+1752], eax
	mov DWORD PTR [edi+1756], eax
	mov DWORD PTR [edi+1760], eax
	mov DWORD PTR [edi+1764], eax
	mov DWORD PTR [edi+1768], eax
	mov DWORD PTR [edi+1772], eax
	mov DWORD PTR [edi+1776], eax
	mov DWORD PTR [edi+1780], eax
	mov DWORD PTR [edi+1784], eax
	mov ecx, DWORD PTR [edi+1836]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+1536]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1744]
	adc edx, 0
	mov DWORD PTR [ebp+1744], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1540]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1748]
	adc edx, 0
	mov DWORD PTR [ebp+1748], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1544]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1752]
	adc edx, 0
	mov DWORD PTR [ebp+1752], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1548]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1756]
	adc edx, 0
	mov DWORD PTR [ebp+1756], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1552]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1760]
	adc edx, 0
	mov DWORD PTR [ebp+1760], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1556]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1764]
	adc edx, 0
	mov DWORD PTR [ebp+1764], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1560]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1768]
	adc edx, 0
	mov DWORD PTR [ebp+1768], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1564]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1772]
	adc edx, 0
	mov DWORD PTR [ebp+1772], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1568]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1776]
	adc edx, 0
	mov DWORD PTR [ebp+1776], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+1780]
	add eax, ebx
	mov DWORD PTR [ebp+1780], eax
	mov eax, DWORD PTR [ebp+1784]
	adc eax, 0
	mov DWORD PTR [ebp+1784], eax
	mov ecx, DWORD PTR [edi+1840]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+1572]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1744]
	adc edx, 0
	mov DWORD PTR [ebp+1744], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1576]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1748]
	adc edx, 0
	mov DWORD PTR [ebp+1748], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1580]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1752]
	adc edx, 0
	mov DWORD PTR [ebp+1752], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1584]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1756]
	adc edx, 0
	mov DWORD PTR [ebp+1756], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1588]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1760]
	adc edx, 0
	mov DWORD PTR [ebp+1760], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1592]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1764]
	adc edx, 0
	mov DWORD PTR [ebp+1764], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1596]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1768]
	adc edx, 0
	mov DWORD PTR [ebp+1768], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1600]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1772]
	adc edx, 0
	mov DWORD PTR [ebp+1772], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1604]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1776]
	adc edx, 0
	mov DWORD PTR [ebp+1776], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+1780]
	add eax, ebx
	mov DWORD PTR [ebp+1780], eax
	mov eax, DWORD PTR [ebp+1784]
	adc eax, 0
	mov DWORD PTR [ebp+1784], eax
	mov eax, DWORD PTR [edi+1836]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1536]
	and eax, ecx
	mov DWORD PTR [edi+1788], eax
	mov eax, DWORD PTR [edi+1540]
	and eax, ecx
	mov DWORD PTR [edi+1792], eax
	mov eax, DWORD PTR [edi+1544]
	and eax, ecx
	mov DWORD PTR [edi+1796], eax
	mov eax, DWORD PTR [edi+1548]
	and eax, ecx
	mov DWORD PTR [edi+1800], eax
	mov eax, DWORD PTR [edi+1552]
	and eax, ecx
	mov DWORD PTR [edi+1804], eax
	mov eax, DWORD PTR [edi+1556]
	and eax, ecx
	mov DWORD PTR [edi+1808], eax
	mov eax, DWORD PTR [edi+1560]
	and eax, ecx
	mov DWORD PTR [edi+1812], eax
	mov eax, DWORD PTR [edi+1564]
	and eax, ecx
	mov DWORD PTR [edi+1816], eax
	mov eax, DWORD PTR [edi+1748]
	sub eax, DWORD PTR [edi+1788]
	mov DWORD PTR [edi+1748], eax
	mov eax, DWORD PTR [edi+1752]
	sbb eax, DWORD PTR [edi+1792]
	mov DWORD PTR [edi+1752], eax
	mov eax, DWORD PTR [edi+1756]
	sbb eax, DWORD PTR [edi+1796]
	mov DWORD PTR [edi+1756], eax
	mov eax, DWORD PTR [edi+1760]
	sbb eax, DWORD PTR [edi+1800]
	mov DWORD PTR [edi+1760], eax
	mov eax, DWORD PTR [edi+1764]
	sbb eax, DWORD PTR [edi+1804]
	mov DWORD PTR [edi+1764], eax
	mov eax, DWORD PTR [edi+1768]
	sbb eax, DWORD PTR [edi+1808]
	mov DWORD PTR [edi+1768], eax
	mov eax, DWORD PTR [edi+1772]
	sbb eax, DWORD PTR [edi+1812]
	mov DWORD PTR [edi+1772], eax
	mov eax, DWORD PTR [edi+1776]
	sbb eax, DWORD PTR [edi+1816]
	mov DWORD PTR [edi+1776], eax
	mov eax, DWORD PTR [edi+1840]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1572]
	and eax, ecx
	mov DWORD PTR [edi+1788], eax
	mov eax, DWORD PTR [edi+1576]
	and eax, ecx
	mov DWORD PTR [edi+1792], eax
	mov eax, DWORD PTR [edi+1580]
	and eax, ecx
	mov DWORD PTR [edi+1796], eax
	mov eax, DWORD PTR [edi+1584]
	and eax, ecx
	mov DWORD PTR [edi+1800], eax
	mov eax, DWORD PTR [edi+1588]
	and eax, ecx
	mov DWORD PTR [edi+1804], eax
	mov eax, DWORD PTR [edi+1592]
	and eax, ecx
	mov DWORD PTR [edi+1808], eax
	mov eax, DWORD PTR [edi+1596]
	and eax, ecx
	mov DWORD PTR [edi+1812], eax
	mov eax, DWORD PTR [edi+1600]
	and eax, ecx
	mov DWORD PTR [edi+1816], eax
	mov eax, DWORD PTR [edi+1748]
	sub eax, DWORD PTR [edi+1788]
	mov DWORD PTR [edi+1748], eax
	mov eax, DWORD PTR [edi+1752]
	sbb eax, DWORD PTR [edi+1792]
	mov DWORD PTR [edi+1752], eax
	mov eax, DWORD PTR [edi+1756]
	sbb eax, DWORD PTR [edi+1796]
	mov DWORD PTR [edi+1756], eax
	mov eax, DWORD PTR [edi+1760]
	sbb eax, DWORD PTR [edi+1800]
	mov DWORD PTR [edi+1760], eax
	mov eax, DWORD PTR [edi+1764]
	sbb eax, DWORD PTR [edi+1804]
	mov DWORD PTR [edi+1764], eax
	mov eax, DWORD PTR [edi+1768]
	sbb eax, DWORD PTR [edi+1808]
	mov DWORD PTR [edi+1768], eax
	mov eax, DWORD PTR [edi+1772]
	sbb eax, DWORD PTR [edi+1812]
	mov DWORD PTR [edi+1772], eax
	mov eax, DWORD PTR [edi+1776]
	sbb eax, DWORD PTR [edi+1816]
	mov DWORD PTR [edi+1776], eax
	mov eax, DWORD PTR [edi+1744]
	mov ebx, DWORD PTR [edi+1748]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1672], eax
	mov eax, DWORD PTR [edi+1748]
	mov ebx, DWORD PTR [edi+1752]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1676], eax
	mov eax, DWORD PTR [edi+1752]
	mov ebx, DWORD PTR [edi+1756]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1680], eax
	mov eax, DWORD PTR [edi+1756]
	mov ebx, DWORD PTR [edi+1760]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1684], eax
	mov eax, DWORD PTR [edi+1760]
	mov ebx, DWORD PTR [edi+1764]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1688], eax
	mov eax, DWORD PTR [edi+1764]
	mov ebx, DWORD PTR [edi+1768]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1692], eax
	mov eax, DWORD PTR [edi+1768]
	mov ebx, DWORD PTR [edi+1772]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1696], eax
	mov eax, DWORD PTR [edi+1772]
	mov ebx, DWORD PTR [edi+1776]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1700], eax
	mov eax, DWORD PTR [edi+1776]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1776]
	mov ebx, ecx
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1704], eax
	mov eax, 0
	mov DWORD PTR [edi+1744], eax
	mov DWORD PTR [edi+1748], eax
	mov DWORD PTR [edi+1752], eax
	mov DWORD PTR [edi+1756], eax
	mov DWORD PTR [edi+1760], eax
	mov DWORD PTR [edi+1764], eax
	mov DWORD PTR [edi+1768], eax
	mov DWORD PTR [edi+1772], eax
	mov DWORD PTR [edi+1776], eax
	mov DWORD PTR [edi+1780], eax
	mov DWORD PTR [edi+1784], eax
	mov ecx, DWORD PTR [edi+1844]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+1536]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1744]
	adc edx, 0
	mov DWORD PTR [ebp+1744], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1540]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1748]
	adc edx, 0
	mov DWORD PTR [ebp+1748], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1544]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1752]
	adc edx, 0
	mov DWORD PTR [ebp+1752], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1548]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1756]
	adc edx, 0
	mov DWORD PTR [ebp+1756], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1552]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1760]
	adc edx, 0
	mov DWORD PTR [ebp+1760], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1556]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1764]
	adc edx, 0
	mov DWORD PTR [ebp+1764], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1560]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1768]
	adc edx, 0
	mov DWORD PTR [ebp+1768], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1564]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1772]
	adc edx, 0
	mov DWORD PTR [ebp+1772], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1568]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1776]
	adc edx, 0
	mov DWORD PTR [ebp+1776], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+1780]
	add eax, ebx
	mov DWORD PTR [ebp+1780], eax
	mov eax, DWORD PTR [ebp+1784]
	adc eax, 0
	mov DWORD PTR [ebp+1784], eax
	mov ecx, DWORD PTR [edi+1848]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+1572]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1744]
	adc edx, 0
	mov DWORD PTR [ebp+1744], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1576]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1748]
	adc edx, 0
	mov DWORD PTR [ebp+1748], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1580]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1752]
	adc edx, 0
	mov DWORD PTR [ebp+1752], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1584]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1756]
	adc edx, 0
	mov DWORD PTR [ebp+1756], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1588]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1760]
	adc edx, 0
	mov DWORD PTR [ebp+1760], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1592]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1764]
	adc edx, 0
	mov DWORD PTR [ebp+1764], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1596]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1768]
	adc edx, 0
	mov DWORD PTR [ebp+1768], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1600]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1772]
	adc edx, 0
	mov DWORD PTR [ebp+1772], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1604]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1776]
	adc edx, 0
	mov DWORD PTR [ebp+1776], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+1780]
	add eax, ebx
	mov DWORD PTR [ebp+1780], eax
	mov eax, DWORD PTR [ebp+1784]
	adc eax, 0
	mov DWORD PTR [ebp+1784], eax
	mov eax, DWORD PTR [edi+1844]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1536]
	and eax, ecx
	mov DWORD PTR [edi+1788], eax
	mov eax, DWORD PTR [edi+1540]
	and eax, ecx
	mov DWORD PTR [edi+1792], eax
	mov eax, DWORD PTR [edi+1544]
	and eax, ecx
	mov DWORD PTR [edi+1796], eax
	mov eax, DWORD PTR [edi+1548]
	and eax, ecx
	mov DWORD PTR [edi+1800], eax
	mov eax, DWORD PTR [edi+1552]
	and eax, ecx
	mov DWORD PTR [edi+1804], eax
	mov eax, DWORD PTR [edi+1556]
	and eax, ecx
	mov DWORD PTR [edi+1808], eax
	mov eax, DWORD PTR [edi+1560]
	and eax, ecx
	mov DWORD PTR [edi+1812], eax
	mov eax, DWORD PTR [edi+1564]
	and eax, ecx
	mov DWORD PTR [edi+1816], eax
	mov eax, DWORD PTR [edi+1748]
	sub eax, DWORD PTR [edi+1788]
	mov DWORD PTR [edi+1748], eax
	mov eax, DWORD PTR [edi+1752]
	sbb eax, DWORD PTR [edi+1792]
	mov DWORD PTR [edi+1752], eax
	mov eax, DWORD PTR [edi+1756]
	sbb eax, DWORD PTR [edi+1796]
	mov DWORD PTR [edi+1756], eax
	mov eax, DWORD PTR [edi+1760]
	sbb eax, DWORD PTR [edi+1800]
	mov DWORD PTR [edi+1760], eax
	mov eax, DWORD PTR [edi+1764]
	sbb eax, DWORD PTR [edi+1804]
	mov DWORD PTR [edi+1764], eax
	mov eax, DWORD PTR [edi+1768]
	sbb eax, DWORD PTR [edi+1808]
	mov DWORD PTR [edi+1768], eax
	mov eax, DWORD PTR [edi+1772]
	sbb eax, DWORD PTR [edi+1812]
	mov DWORD PTR [edi+1772], eax
	mov eax, DWORD PTR [edi+1776]
	sbb eax, DWORD PTR [edi+1816]
	mov DWORD PTR [edi+1776], eax
	mov eax, DWORD PTR [edi+1848]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1572]
	and eax, ecx
	mov DWORD PTR [edi+1788], eax
	mov eax, DWORD PTR [edi+1576]
	and eax, ecx
	mov DWORD PTR [edi+1792], eax
	mov eax, DWORD PTR [edi+1580]
	and eax, ecx
	mov DWORD PTR [edi+1796], eax
	mov eax, DWORD PTR [edi+1584]
	and eax, ecx
	mov DWORD PTR [edi+1800], eax
	mov eax, DWORD PTR [edi+1588]
	and eax, ecx
	mov DWORD PTR [edi+1804], eax
	mov eax, DWORD PTR [edi+1592]
	and eax, ecx
	mov DWORD PTR [edi+1808], eax
	mov eax, DWORD PTR [edi+1596]
	and eax, ecx
	mov DWORD PTR [edi+1812], eax
	mov eax, DWORD PTR [edi+1600]
	and eax, ecx
	mov DWORD PTR [edi+1816], eax
	mov eax, DWORD PTR [edi+1748]
	sub eax, DWORD PTR [edi+1788]
	mov DWORD PTR [edi+1748], eax
	mov eax, DWORD PTR [edi+1752]
	sbb eax, DWORD PTR [edi+1792]
	mov DWORD PTR [edi+1752], eax
	mov eax, DWORD PTR [edi+1756]
	sbb eax, DWORD PTR [edi+1796]
	mov DWORD PTR [edi+1756], eax
	mov eax, DWORD PTR [edi+1760]
	sbb eax, DWORD PTR [edi+1800]
	mov DWORD PTR [edi+1760], eax
	mov eax, DWORD PTR [edi+1764]
	sbb eax, DWORD PTR [edi+1804]
	mov DWORD PTR [edi+1764], eax
	mov eax, DWORD PTR [edi+1768]
	sbb eax, DWORD PTR [edi+1808]
	mov DWORD PTR [edi+1768], eax
	mov eax, DWORD PTR [edi+1772]
	sbb eax, DWORD PTR [edi+1812]
	mov DWORD PTR [edi+1772], eax
	mov eax, DWORD PTR [edi+1776]
	sbb eax, DWORD PTR [edi+1816]
	mov DWORD PTR [edi+1776], eax
	mov eax, DWORD PTR [edi+1744]
	mov ebx, DWORD PTR [edi+1748]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1708], eax
	mov eax, DWORD PTR [edi+1748]
	mov ebx, DWORD PTR [edi+1752]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1712], eax
	mov eax, DWORD PTR [edi+1752]
	mov ebx, DWORD PTR [edi+1756]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1716], eax
	mov eax, DWORD PTR [edi+1756]
	mov ebx, DWORD PTR [edi+1760]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1720], eax
	mov eax, DWORD PTR [edi+1760]
	mov ebx, DWORD PTR [edi+1764]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1724], eax
	mov eax, DWORD PTR [edi+1764]
	mov ebx, DWORD PTR [edi+1768]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1728], eax
	mov eax, DWORD PTR [edi+1768]
	mov ebx, DWORD PTR [edi+1772]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1732], eax
	mov eax, DWORD PTR [edi+1772]
	mov ebx, DWORD PTR [edi+1776]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1736], eax
	mov eax, DWORD PTR [edi+1776]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1776]
	mov ebx, ecx
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1740], eax
	mov eax, DWORD PTR [edi+1672]
	mov DWORD PTR [edi+1536], eax
	mov eax, DWORD PTR [edi+1676]
	mov DWORD PTR [edi+1540], eax
	mov eax, DWORD PTR [edi+1680]
	mov DWORD PTR [edi+1544], eax
	mov eax, DWORD PTR [edi+1684]
	mov DWORD PTR [edi+1548], eax
	mov eax, DWORD PTR [edi+1688]
	mov DWORD PTR [edi+1552], eax
	mov eax, DWORD PTR [edi+1692]
	mov DWORD PTR [edi+1556], eax
	mov eax, DWORD PTR [edi+1696]
	mov DWORD PTR [edi+1560], eax
	mov eax, DWORD PTR [edi+1700]
	mov DWORD PTR [edi+1564], eax
	mov eax, DWORD PTR [edi+1704]
	mov DWORD PTR [edi+1568], eax
	mov eax, DWORD PTR [edi+1708]
	mov DWORD PTR [edi+1572], eax
	mov eax, DWORD PTR [edi+1712]
	mov DWORD PTR [edi+1576], eax
	mov eax, DWORD PTR [edi+1716]
	mov DWORD PTR [edi+1580], eax
	mov eax, DWORD PTR [edi+1720]
	mov DWORD PTR [edi+1584], eax
	mov eax, DWORD PTR [edi+1724]
	mov DWORD PTR [edi+1588], eax
	mov eax, DWORD PTR [edi+1728]
	mov DWORD PTR [edi+1592], eax
	mov eax, DWORD PTR [edi+1732]
	mov DWORD PTR [edi+1596], eax
	mov eax, DWORD PTR [edi+1736]
	mov DWORD PTR [edi+1600], eax
	mov eax, DWORD PTR [edi+1740]
	mov DWORD PTR [edi+1604], eax
	mov eax, 0
	mov DWORD PTR [edi+1744], eax
	mov DWORD PTR [edi+1748], eax
	mov DWORD PTR [edi+1752], eax
	mov DWORD PTR [edi+1756], eax
	mov DWORD PTR [edi+1760], eax
	mov DWORD PTR [edi+1764], eax
	mov DWORD PTR [edi+1768], eax
	mov DWORD PTR [edi+1772], eax
	mov DWORD PTR [edi+1776], eax
	mov DWORD PTR [edi+1780], eax
	mov ecx, DWORD PTR [edi+1836]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+1608]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1744]
	adc edx, 0
	mov DWORD PTR [ebp+1744], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1612]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1748]
	adc edx, 0
	mov DWORD PTR [ebp+1748], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1616]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1752]
	adc edx, 0
	mov DWORD PTR [ebp+1752], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1620]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1756]
	adc edx, 0
	mov DWORD PTR [ebp+1756], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1624]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1760]
	adc edx, 0
	mov DWORD PTR [ebp+1760], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1628]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1764]
	adc edx, 0
	mov DWORD PTR [ebp+1764], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1632]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1768]
	adc edx, 0
	mov DWORD PTR [ebp+1768], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1636]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1772]
	adc edx, 0
	mov DWORD PTR [ebp+1772], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+1776]
	add eax, ebx
	mov DWORD PTR [ebp+1776], eax
	mov eax, DWORD PTR [ebp+1780]
	adc eax, 0
	mov DWORD PTR [ebp+1780], eax
	mov ecx, DWORD PTR [edi+1840]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+1640]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1744]
	adc edx, 0
	mov DWORD PTR [ebp+1744], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1644]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1748]
	adc edx, 0
	mov DWORD PTR [ebp+1748], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1648]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1752]
	adc edx, 0
	mov DWORD PTR [ebp+1752], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1652]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1756]
	adc edx, 0
	mov DWORD PTR [ebp+1756], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1656]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1760]
	adc edx, 0
	mov DWORD PTR [ebp+1760], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1660]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1764]
	adc edx, 0
	mov DWORD PTR [ebp+1764], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1664]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1768]
	adc edx, 0
	mov DWORD PTR [ebp+1768], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1668]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1772]
	adc edx, 0
	mov DWORD PTR [ebp+1772], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+1776]
	add eax, ebx
	mov DWORD PTR [ebp+1776], eax
	mov eax, DWORD PTR [ebp+1780]
	adc eax, 0
	mov DWORD PTR [ebp+1780], eax
	mov eax, DWORD PTR [edi+1836]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1608]
	and eax, ecx
	mov DWORD PTR [edi+1788], eax
	mov eax, DWORD PTR [edi+1612]
	and eax, ecx
	mov DWORD PTR [edi+1792], eax
	mov eax, DWORD PTR [edi+1616]
	and eax, ecx
	mov DWORD PTR [edi+1796], eax
	mov eax, DWORD PTR [edi+1620]
	and eax, ecx
	mov DWORD PTR [edi+1800], eax
	mov eax, DWORD PTR [edi+1624]
	and eax, ecx
	mov DWORD PTR [edi+1804], eax
	mov eax, DWORD PTR [edi+1628]
	and eax, ecx
	mov DWORD PTR [edi+1808], eax
	mov eax, DWORD PTR [edi+1632]
	and eax, ecx
	mov DWORD PTR [edi+1812], eax
	mov eax, DWORD PTR [edi+1636]
	and eax, ecx
	mov DWORD PTR [edi+1816], eax
	mov eax, DWORD PTR [edi+1748]
	sub eax, DWORD PTR [edi+1788]
	mov DWORD PTR [edi+1748], eax
	mov eax, DWORD PTR [edi+1752]
	sbb eax, DWORD PTR [edi+1792]
	mov DWORD PTR [edi+1752], eax
	mov eax, DWORD PTR [edi+1756]
	sbb eax, DWORD PTR [edi+1796]
	mov DWORD PTR [edi+1756], eax
	mov eax, DWORD PTR [edi+1760]
	sbb eax, DWORD PTR [edi+1800]
	mov DWORD PTR [edi+1760], eax
	mov eax, DWORD PTR [edi+1764]
	sbb eax, DWORD PTR [edi+1804]
	mov DWORD PTR [edi+1764], eax
	mov eax, DWORD PTR [edi+1768]
	sbb eax, DWORD PTR [edi+1808]
	mov DWORD PTR [edi+1768], eax
	mov eax, DWORD PTR [edi+1772]
	sbb eax, DWORD PTR [edi+1812]
	mov DWORD PTR [edi+1772], eax
	mov eax, DWORD PTR [edi+1776]
	sbb eax, DWORD PTR [edi+1816]
	mov DWORD PTR [edi+1776], eax
	mov eax, DWORD PTR [edi+1840]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1640]
	and eax, ecx
	mov DWORD PTR [edi+1788], eax
	mov eax, DWORD PTR [edi+1644]
	and eax, ecx
	mov DWORD PTR [edi+1792], eax
	mov eax, DWORD PTR [edi+1648]
	and eax, ecx
	mov DWORD PTR [edi+1796], eax
	mov eax, DWORD PTR [edi+1652]
	and eax, ecx
	mov DWORD PTR [edi+1800], eax
	mov eax, DWORD PTR [edi+1656]
	and eax, ecx
	mov DWORD PTR [edi+1804], eax
	mov eax, DWORD PTR [edi+1660]
	and eax, ecx
	mov DWORD PTR [edi+1808], eax
	mov eax, DWORD PTR [edi+1664]
	and eax, ecx
	mov DWORD PTR [edi+1812], eax
	mov eax, DWORD PTR [edi+1668]
	and eax, ecx
	mov DWORD PTR [edi+1816], eax
	mov eax, DWORD PTR [edi+1748]
	sub eax, DWORD PTR [edi+1788]
	mov DWORD PTR [edi+1748], eax
	mov eax, DWORD PTR [edi+1752]
	sbb eax, DWORD PTR [edi+1792]
	mov DWORD PTR [edi+1752], eax
	mov eax, DWORD PTR [edi+1756]
	sbb eax, DWORD PTR [edi+1796]
	mov DWORD PTR [edi+1756], eax
	mov eax, DWORD PTR [edi+1760]
	sbb eax, DWORD PTR [edi+1800]
	mov DWORD PTR [edi+1760], eax
	mov eax, DWORD PTR [edi+1764]
	sbb eax, DWORD PTR [edi+1804]
	mov DWORD PTR [edi+1764], eax
	mov eax, DWORD PTR [edi+1768]
	sbb eax, DWORD PTR [edi+1808]
	mov DWORD PTR [edi+1768], eax
	mov eax, DWORD PTR [edi+1772]
	sbb eax, DWORD PTR [edi+1812]
	mov DWORD PTR [edi+1772], eax
	mov eax, DWORD PTR [edi+1776]
	sbb eax, DWORD PTR [edi+1816]
	mov DWORD PTR [edi+1776], eax
	mov eax, DWORD PTR [edi+1776]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov esi, ecx
	mov eax, 0
	mov DWORD PTR [edi+1780], eax
	mov eax, DWORD PTR [edi+1744]
	mov ecx, DWORD PTR [edi+1856]
	mul ecx
	mov DWORD PTR [edi+1788], eax
	mov ecx, DWORD PTR [edi+1788]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+16]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1744]
	adc edx, 0
	mov DWORD PTR [ebp+1744], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+20]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1748]
	adc edx, 0
	mov DWORD PTR [ebp+1748], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+24]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1752]
	adc edx, 0
	mov DWORD PTR [ebp+1752], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+28]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1756]
	adc edx, 0
	mov DWORD PTR [ebp+1756], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+32]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1760]
	adc edx, 0
	mov DWORD PTR [ebp+1760], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+36]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1764]
	adc edx, 0
	mov DWORD PTR [ebp+1764], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+40]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1768]
	adc edx, 0
	mov DWORD PTR [ebp+1768], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+44]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1772]
	adc edx, 0
	mov DWORD PTR [ebp+1772], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+1776]
	add eax, ebx
	mov DWORD PTR [ebp+1776], eax
	mov eax, DWORD PTR [ebp+1780]
	adc eax, 0
	mov DWORD PTR [ebp+1780], eax
	mov eax, DWORD PTR [edi+1780]
	add eax, esi
	mov DWORD PTR [edi+1780], eax
	mov eax, DWORD PTR [edi+1780]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+16]
	and eax, ecx
	mov DWORD PTR [edi+1788], eax
	mov eax, DWORD PTR [edi+20]
	and eax, ecx
	mov DWORD PTR [edi+1792], eax
	mov eax, DWORD PTR [edi+24]
	and eax, ecx
	mov DWORD PTR [edi+1796], eax
	mov eax, DWORD PTR [edi+28]
	and eax, ecx
	mov DWORD PTR [edi+1800], eax
	mov eax, DWORD PTR [edi+32]
	and eax, ecx
	mov DWORD PTR [edi+1804], eax
	mov eax, DWORD PTR [edi+36]
	and eax, ecx
	mov DWORD PTR [edi+1808], eax
	mov eax, DWORD PTR [edi+40]
	and eax, ecx
	mov DWORD PTR [edi+1812], eax
	mov eax, DWORD PTR [edi+44]
	and eax, ecx
	mov DWORD PTR [edi+1816], eax
	mov eax, 0
	mov DWORD PTR [edi+1820], eax
	mov eax, DWORD PTR [edi+1748]
	add eax, DWORD PTR [edi+1788]
	mov DWORD PTR [edi+1748], eax
	mov eax, DWORD PTR [edi+1752]
	adc eax, DWORD PTR [edi+1792]
	mov DWORD PTR [edi+1752], eax
	mov eax, DWORD PTR [edi+1756]
	adc eax, DWORD PTR [edi+1796]
	mov DWORD PTR [edi+1756], eax
	mov eax, DWORD PTR [edi+1760]
	adc eax, DWORD PTR [edi+1800]
	mov DWORD PTR [edi+1760], eax
	mov eax, DWORD PTR [edi+1764]
	adc eax, DWORD PTR [edi+1804]
	mov DWORD PTR [edi+1764], eax
	mov eax, DWORD PTR [edi+1768]
	adc eax, DWORD PTR [edi+1808]
	mov DWORD PTR [edi+1768], eax
	mov eax, DWORD PTR [edi+1772]
	adc eax, DWORD PTR [edi+1812]
	mov DWORD PTR [edi+1772], eax
	mov eax, DWORD PTR [edi+1776]
	adc eax, DWORD PTR [edi+1816]
	mov DWORD PTR [edi+1776], eax
	mov eax, DWORD PTR [edi+1780]
	adc eax, DWORD PTR [edi+1820]
	mov DWORD PTR [edi+1780], eax
	mov eax, DWORD PTR [edi+1748]
	sub eax, DWORD PTR [edi+16]
	mov DWORD PTR [edi+128], eax
	mov eax, DWORD PTR [edi+1752]
	sbb eax, DWORD PTR [edi+20]
	mov DWORD PTR [edi+132], eax
	mov eax, DWORD PTR [edi+1756]
	sbb eax, DWORD PTR [edi+24]
	mov DWORD PTR [edi+136], eax
	mov eax, DWORD PTR [edi+1760]
	sbb eax, DWORD PTR [edi+28]
	mov DWORD PTR [edi+140], eax
	mov eax, DWORD PTR [edi+1764]
	sbb eax, DWORD PTR [edi+32]
	mov DWORD PTR [edi+144], eax
	mov eax, DWORD PTR [edi+1768]
	sbb eax, DWORD PTR [edi+36]
	mov DWORD PTR [edi+148], eax
	mov eax, DWORD PTR [edi+1772]
	sbb eax, DWORD PTR [edi+40]
	mov DWORD PTR [edi+152], eax
	mov eax, DWORD PTR [edi+1776]
	sbb eax, DWORD PTR [edi+44]
	mov DWORD PTR [edi+156], eax
	mov eax, DWORD PTR [edi+1780]
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ebx, DWORD PTR [edi+1748]
	mov edx, DWORD PTR [edi+128]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1672], ebx
	mov ebx, DWORD PTR [edi+1752]
	mov edx, DWORD PTR [edi+132]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1676], ebx
	mov ebx, DWORD PTR [edi+1756]
	mov edx, DWORD PTR [edi+136]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1680], ebx
	mov ebx, DWORD PTR [edi+1760]
	mov edx, DWORD PTR [edi+140]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1684], ebx
	mov ebx, DWORD PTR [edi+1764]
	mov edx, DWORD PTR [edi+144]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1688], ebx
	mov ebx, DWORD PTR [edi+1768]
	mov edx, DWORD PTR [edi+148]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1692], ebx
	mov ebx, DWORD PTR [edi+1772]
	mov edx, DWORD PTR [edi+152]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1696], ebx
	mov ebx, DWORD PTR [edi+1776]
	mov edx, DWORD PTR [edi+156]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1700], ebx
	mov eax, 0
	mov DWORD PTR [edi+1744], eax
	mov DWORD PTR [edi+1748], eax
	mov DWORD PTR [edi+1752], eax
	mov DWORD PTR [edi+1756], eax
	mov DWORD PTR [edi+1760], eax
	mov DWORD PTR [edi+1764], eax
	mov DWORD PTR [edi+1768], eax
	mov DWORD PTR [edi+1772], eax
	mov DWORD PTR [edi+1776], eax
	mov DWORD PTR [edi+1780], eax
	mov ecx, DWORD PTR [edi+1844]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+1608]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1744]
	adc edx, 0
	mov DWORD PTR [ebp+1744], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1612]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1748]
	adc edx, 0
	mov DWORD PTR [ebp+1748], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1616]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1752]
	adc edx, 0
	mov DWORD PTR [ebp+1752], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1620]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1756]
	adc edx, 0
	mov DWORD PTR [ebp+1756], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1624]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1760]
	adc edx, 0
	mov DWORD PTR [ebp+1760], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1628]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1764]
	adc edx, 0
	mov DWORD PTR [ebp+1764], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1632]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1768]
	adc edx, 0
	mov DWORD PTR [ebp+1768], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1636]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1772]
	adc edx, 0
	mov DWORD PTR [ebp+1772], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+1776]
	add eax, ebx
	mov DWORD PTR [ebp+1776], eax
	mov eax, DWORD PTR [ebp+1780]
	adc eax, 0
	mov DWORD PTR [ebp+1780], eax
	mov ecx, DWORD PTR [edi+1848]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+1640]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1744]
	adc edx, 0
	mov DWORD PTR [ebp+1744], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1644]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1748]
	adc edx, 0
	mov DWORD PTR [ebp+1748], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1648]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1752]
	adc edx, 0
	mov DWORD PTR [ebp+1752], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1652]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1756]
	adc edx, 0
	mov DWORD PTR [ebp+1756], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1656]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1760]
	adc edx, 0
	mov DWORD PTR [ebp+1760], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1660]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1764]
	adc edx, 0
	mov DWORD PTR [ebp+1764], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1664]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1768]
	adc edx, 0
	mov DWORD PTR [ebp+1768], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1668]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1772]
	adc edx, 0
	mov DWORD PTR [ebp+1772], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+1776]
	add eax, ebx
	mov DWORD PTR [ebp+1776], eax
	mov eax, DWORD PTR [ebp+1780]
	adc eax, 0
	mov DWORD PTR [ebp+1780], eax
	mov eax, DWORD PTR [edi+1844]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1608]
	and eax, ecx
	mov DWORD PTR [edi+1788], eax
	mov eax, DWORD PTR [edi+1612]
	and eax, ecx
	mov DWORD PTR [edi+1792], eax
	mov eax, DWORD PTR [edi+1616]
	and eax, ecx
	mov DWORD PTR [edi+1796], eax
	mov eax, DWORD PTR [edi+1620]
	and eax, ecx
	mov DWORD PTR [edi+1800], eax
	mov eax, DWORD PTR [edi+1624]
	and eax, ecx
	mov DWORD PTR [edi+1804], eax
	mov eax, DWORD PTR [edi+1628]
	and eax, ecx
	mov DWORD PTR [edi+1808], eax
	mov eax, DWORD PTR [edi+1632]
	and eax, ecx
	mov DWORD PTR [edi+1812], eax
	mov eax, DWORD PTR [edi+1636]
	and eax, ecx
	mov DWORD PTR [edi+1816], eax
	mov eax, DWORD PTR [edi+1748]
	sub eax, DWORD PTR [edi+1788]
	mov DWORD PTR [edi+1748], eax
	mov eax, DWORD PTR [edi+1752]
	sbb eax, DWORD PTR [edi+1792]
	mov DWORD PTR [edi+1752], eax
	mov eax, DWORD PTR [edi+1756]
	sbb eax, DWORD PTR [edi+1796]
	mov DWORD PTR [edi+1756], eax
	mov eax, DWORD PTR [edi+1760]
	sbb eax, DWORD PTR [edi+1800]
	mov DWORD PTR [edi+1760], eax
	mov eax, DWORD PTR [edi+1764]
	sbb eax, DWORD PTR [edi+1804]
	mov DWORD PTR [edi+1764], eax
	mov eax, DWORD PTR [edi+1768]
	sbb eax, DWORD PTR [edi+1808]
	mov DWORD PTR [edi+1768], eax
	mov eax, DWORD PTR [edi+1772]
	sbb eax, DWORD PTR [edi+1812]
	mov DWORD PTR [edi+1772], eax
	mov eax, DWORD PTR [edi+1776]
	sbb eax, DWORD PTR [edi+1816]
	mov DWORD PTR [edi+1776], eax
	mov eax, DWORD PTR [edi+1848]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1640]
	and eax, ecx
	mov DWORD PTR [edi+1788], eax
	mov eax, DWORD PTR [edi+1644]
	and eax, ecx
	mov DWORD PTR [edi+1792], eax
	mov eax, DWORD PTR [edi+1648]
	and eax, ecx
	mov DWORD PTR [edi+1796], eax
	mov eax, DWORD PTR [edi+1652]
	and eax, ecx
	mov DWORD PTR [edi+1800], eax
	mov eax, DWORD PTR [edi+1656]
	and eax, ecx
	mov DWORD PTR [edi+1804], eax
	mov eax, DWORD PTR [edi+1660]
	and eax, ecx
	mov DWORD PTR [edi+1808], eax
	mov eax, DWORD PTR [edi+1664]
	and eax, ecx
	mov DWORD PTR [edi+1812], eax
	mov eax, DWORD PTR [edi+1668]
	and eax, ecx
	mov DWORD PTR [edi+1816], eax
	mov eax, DWORD PTR [edi+1748]
	sub eax, DWORD PTR [edi+1788]
	mov DWORD PTR [edi+1748], eax
	mov eax, DWORD PTR [edi+1752]
	sbb eax, DWORD PTR [edi+1792]
	mov DWORD PTR [edi+1752], eax
	mov eax, DWORD PTR [edi+1756]
	sbb eax, DWORD PTR [edi+1796]
	mov DWORD PTR [edi+1756], eax
	mov eax, DWORD PTR [edi+1760]
	sbb eax, DWORD PTR [edi+1800]
	mov DWORD PTR [edi+1760], eax
	mov eax, DWORD PTR [edi+1764]
	sbb eax, DWORD PTR [edi+1804]
	mov DWORD PTR [edi+1764], eax
	mov eax, DWORD PTR [edi+1768]
	sbb eax, DWORD PTR [edi+1808]
	mov DWORD PTR [edi+1768], eax
	mov eax, DWORD PTR [edi+1772]
	sbb eax, DWORD PTR [edi+1812]
	mov DWORD PTR [edi+1772], eax
	mov eax, DWORD PTR [edi+1776]
	sbb eax, DWORD PTR [edi+1816]
	mov DWORD PTR [edi+1776], eax
	mov eax, DWORD PTR [edi+1776]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov esi, ecx
	mov eax, 0
	mov DWORD PTR [edi+1780], eax
	mov eax, DWORD PTR [edi+1744]
	mov ecx, DWORD PTR [edi+1856]
	mul ecx
	mov DWORD PTR [edi+1788], eax
	mov ecx, DWORD PTR [edi+1788]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+16]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1744]
	adc edx, 0
	mov DWORD PTR [ebp+1744], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+20]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1748]
	adc edx, 0
	mov DWORD PTR [ebp+1748], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+24]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1752]
	adc edx, 0
	mov DWORD PTR [ebp+1752], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+28]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1756]
	adc edx, 0
	mov DWORD PTR [ebp+1756], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+32]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1760]
	adc edx, 0
	mov DWORD PTR [ebp+1760], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+36]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1764]
	adc edx, 0
	mov DWORD PTR [ebp+1764], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+40]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1768]
	adc edx, 0
	mov DWORD PTR [ebp+1768], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+44]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1772]
	adc edx, 0
	mov DWORD PTR [ebp+1772], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+1776]
	add eax, ebx
	mov DWORD PTR [ebp+1776], eax
	mov eax, DWORD PTR [ebp+1780]
	adc eax, 0
	mov DWORD PTR [ebp+1780], eax
	mov eax, DWORD PTR [edi+1780]
	add eax, esi
	mov DWORD PTR [edi+1780], eax
	mov eax, DWORD PTR [edi+1780]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+16]
	and eax, ecx
	mov DWORD PTR [edi+1788], eax
	mov eax, DWORD PTR [edi+20]
	and eax, ecx
	mov DWORD PTR [edi+1792], eax
	mov eax, DWORD PTR [edi+24]
	and eax, ecx
	mov DWORD PTR [edi+1796], eax
	mov eax, DWORD PTR [edi+28]
	and eax, ecx
	mov DWORD PTR [edi+1800], eax
	mov eax, DWORD PTR [edi+32]
	and eax, ecx
	mov DWORD PTR [edi+1804], eax
	mov eax, DWORD PTR [edi+36]
	and eax, ecx
	mov DWORD PTR [edi+1808], eax
	mov eax, DWORD PTR [edi+40]
	and eax, ecx
	mov DWORD PTR [edi+1812], eax
	mov eax, DWORD PTR [edi+44]
	and eax, ecx
	mov DWORD PTR [edi+1816], eax
	mov eax, 0
	mov DWORD PTR [edi+1820], eax
	mov eax, DWORD PTR [edi+1748]
	add eax, DWORD PTR [edi+1788]
	mov DWORD PTR [edi+1748], eax
	mov eax, DWORD PTR [edi+1752]
	adc eax, DWORD PTR [edi+1792]
	mov DWORD PTR [edi+1752], eax
	mov eax, DWORD PTR [edi+1756]
	adc eax, DWORD PTR [edi+1796]
	mov DWORD PTR [edi+1756], eax
	mov eax, DWORD PTR [edi+1760]
	adc eax, DWORD PTR [edi+1800]
	mov DWORD PTR [edi+1760], eax
	mov eax, DWORD PTR [edi+1764]
	adc eax, DWORD PTR [edi+1804]
	mov DWORD PTR [edi+1764], eax
	mov eax, DWORD PTR [edi+1768]
	adc eax, DWORD PTR [edi+1808]
	mov DWORD PTR [edi+1768], eax
	mov eax, DWORD PTR [edi+1772]
	adc eax, DWORD PTR [edi+1812]
	mov DWORD PTR [edi+1772], eax
	mov eax, DWORD PTR [edi+1776]
	adc eax, DWORD PTR [edi+1816]
	mov DWORD PTR [edi+1776], eax
	mov eax, DWORD PTR [edi+1780]
	adc eax, DWORD PTR [edi+1820]
	mov DWORD PTR [edi+1780], eax
	mov eax, DWORD PTR [edi+1748]
	sub eax, DWORD PTR [edi+16]
	mov DWORD PTR [edi+128], eax
	mov eax, DWORD PTR [edi+1752]
	sbb eax, DWORD PTR [edi+20]
	mov DWORD PTR [edi+132], eax
	mov eax, DWORD PTR [edi+1756]
	sbb eax, DWORD PTR [edi+24]
	mov DWORD PTR [edi+136], eax
	mov eax, DWORD PTR [edi+1760]
	sbb eax, DWORD PTR [edi+28]
	mov DWORD PTR [edi+140], eax
	mov eax, DWORD PTR [edi+1764]
	sbb eax, DWORD PTR [edi+32]
	mov DWORD PTR [edi+144], eax
	mov eax, DWORD PTR [edi+1768]
	sbb eax, DWORD PTR [edi+36]
	mov DWORD PTR [edi+148], eax
	mov eax, DWORD PTR [edi+1772]
	sbb eax, DWORD PTR [edi+40]
	mov DWORD PTR [edi+152], eax
	mov eax, DWORD PTR [edi+1776]
	sbb eax, DWORD PTR [edi+44]
	mov DWORD PTR [edi+156], eax
	mov eax, DWORD PTR [edi+1780]
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ebx, DWORD PTR [edi+1748]
	mov edx, DWORD PTR [edi+128]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1640], ebx
	mov ebx, DWORD PTR [edi+1752]
	mov edx, DWORD PTR [edi+132]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1644], ebx
	mov ebx, DWORD PTR [edi+1756]
	mov edx, DWORD PTR [edi+136]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1648], ebx
	mov ebx, DWORD PTR [edi+1760]
	mov edx, DWORD PTR [edi+140]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1652], ebx
	mov ebx, DWORD PTR [edi+1764]
	mov edx, DWORD PTR [edi+144]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1656], ebx
	mov ebx, DWORD PTR [edi+1768]
	mov edx, DWORD PTR [edi+148]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1660], ebx
	mov ebx, DWORD PTR [edi+1772]
	mov edx, DWORD PTR [edi+152]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1664], ebx
	mov ebx, DWORD PTR [edi+1776]
	mov edx, DWORD PTR [edi+156]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1668], ebx
	mov eax, DWORD PTR [edi+1672]
	mov DWORD PTR [edi+1608], eax
	mov eax, DWORD PTR [edi+1676]
	mov DWORD PTR [edi+1612], eax
	mov eax, DWORD PTR [edi+1680]
	mov DWORD PTR [edi+1616], eax
	mov eax, DWORD PTR [edi+1684]
	mov DWORD PTR [edi+1620], eax
	mov eax, DWORD PTR [edi+1688]
	mov DWORD PTR [edi+1624], eax
	mov eax, DWORD PTR [edi+1692]
	mov DWORD PTR [edi+1628], eax
	mov eax, DWORD PTR [edi+1696]
	mov DWORD PTR [edi+1632], eax
	mov eax, DWORD PTR [edi+1700]
	mov DWORD PTR [edi+1636], eax
	mov esi, DWORD PTR [edi+1852]
	sub esi, 1
	mov DWORD PTR [edi+1852], esi
	test esi, esi
	jne 20b
	mov eax, DWORD PTR [edi+1860]
	mov DWORD PTR [edi+1672], eax
	mov eax, DWORD PTR [edi+1864]
	mov DWORD PTR [edi+1676], eax
	mov eax, DWORD PTR [edi+1868]
	mov DWORD PTR [edi+1680], eax
	mov eax, DWORD PTR [edi+1872]
	mov DWORD PTR [edi+1684], eax
	mov eax, DWORD PTR [edi+1876]
	mov DWORD PTR [edi+1688], eax
	mov eax, DWORD PTR [edi+1880]
	mov DWORD PTR [edi+1692], eax
	mov eax, DWORD PTR [edi+1884]
	mov DWORD PTR [edi+1696], eax
	mov eax, DWORD PTR [edi+1888]
	mov DWORD PTR [edi+1700], eax
	mov eax, DWORD PTR [edi+1892]
	mov DWORD PTR [edi+1708], eax
	mov eax, DWORD PTR [edi+1896]
	mov DWORD PTR [edi+1712], eax
	mov eax, DWORD PTR [edi+1900]
	mov DWORD PTR [edi+1716], eax
	mov eax, DWORD PTR [edi+1904]
	mov DWORD PTR [edi+1720], eax
	mov eax, DWORD PTR [edi+1908]
	mov DWORD PTR [edi+1724], eax
	mov eax, DWORD PTR [edi+1912]
	mov DWORD PTR [edi+1728], eax
	mov eax, DWORD PTR [edi+1916]
	mov DWORD PTR [edi+1732], eax
	mov eax, DWORD PTR [edi+1920]
	mov DWORD PTR [edi+1736], eax
	mov eax, DWORD PTR [edi+1536]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1672]
	mov edx, DWORD PTR [edi+1708]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1672], eax
	mov eax, DWORD PTR [edi+1676]
	mov edx, DWORD PTR [edi+1712]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1676], eax
	mov eax, DWORD PTR [edi+1680]
	mov edx, DWORD PTR [edi+1716]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1680], eax
	mov eax, DWORD PTR [edi+1684]
	mov edx, DWORD PTR [edi+1720]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1684], eax
	mov eax, DWORD PTR [edi+1688]
	mov edx, DWORD PTR [edi+1724]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1688], eax
	mov eax, DWORD PTR [edi+1692]
	mov edx, DWORD PTR [edi+1728]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1692], eax
	mov eax, DWORD PTR [edi+1696]
	mov edx, DWORD PTR [edi+1732]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1696], eax
	mov eax, DWORD PTR [edi+1700]
	mov edx, DWORD PTR [edi+1736]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1700], eax
	ret
	.p2align 6
