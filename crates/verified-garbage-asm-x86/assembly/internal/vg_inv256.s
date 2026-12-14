// The functions of `src/internal/vg_inv256.rs` of `verified-garbage-asm-x86`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_inv256:
	mov eax, DWORD PTR [edi+1504]
	mov DWORD PTR [edi+1568], eax
	mov eax, DWORD PTR [edi+1508]
	mov DWORD PTR [edi+1572], eax
	mov eax, DWORD PTR [edi+1512]
	mov DWORD PTR [edi+1576], eax
	mov eax, DWORD PTR [edi+1516]
	mov DWORD PTR [edi+1580], eax
	mov eax, DWORD PTR [edi+1520]
	mov DWORD PTR [edi+1584], eax
	mov eax, DWORD PTR [edi+1524]
	mov DWORD PTR [edi+1588], eax
	mov eax, DWORD PTR [edi+1528]
	mov DWORD PTR [edi+1592], eax
	mov eax, DWORD PTR [edi+1532]
	mov DWORD PTR [edi+1596], eax
	mov eax, 0
	mov DWORD PTR [edi+1600], eax
	mov eax, DWORD PTR [edi+1536]
	mov DWORD PTR [edi+1604], eax
	mov eax, DWORD PTR [edi+1540]
	mov DWORD PTR [edi+1608], eax
	mov eax, DWORD PTR [edi+1544]
	mov DWORD PTR [edi+1612], eax
	mov eax, DWORD PTR [edi+1548]
	mov DWORD PTR [edi+1616], eax
	mov eax, DWORD PTR [edi+1552]
	mov DWORD PTR [edi+1620], eax
	mov eax, DWORD PTR [edi+1556]
	mov DWORD PTR [edi+1624], eax
	mov eax, DWORD PTR [edi+1560]
	mov DWORD PTR [edi+1628], eax
	mov eax, DWORD PTR [edi+1564]
	mov DWORD PTR [edi+1632], eax
	mov eax, 0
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
	mov eax, 0
	mov DWORD PTR [edi+1672], eax
	mov DWORD PTR [edi+1676], eax
	mov DWORD PTR [edi+1680], eax
	mov DWORD PTR [edi+1684], eax
	mov DWORD PTR [edi+1688], eax
	mov DWORD PTR [edi+1692], eax
	mov DWORD PTR [edi+1696], eax
	mov DWORD PTR [edi+1700], eax
	mov eax, 1
	mov DWORD PTR [edi+1672], eax
	mov eax, 1
	mov DWORD PTR [edi+1856], eax
	mov eax, 20
	mov DWORD PTR [edi+1884], eax
20:
	mov eax, DWORD PTR [edi+1568]
	mov DWORD PTR [edi+1860], eax
	mov eax, DWORD PTR [edi+1604]
	mov DWORD PTR [edi+1864], eax
	mov eax, 1
	mov DWORD PTR [edi+1868], eax
	mov eax, 0
	mov DWORD PTR [edi+1872], eax
	mov eax, 0
	mov DWORD PTR [edi+1876], eax
	mov eax, 1
	mov DWORD PTR [edi+1880], eax
	mov esi, 30
21:
	sub esi, 1
	mov eax, DWORD PTR [edi+1864]
	mov edx, DWORD PTR [edi+1856]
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
	mov DWORD PTR [edi+1856], eax
	mov ebx, DWORD PTR [edi+1860]
	mov eax, DWORD PTR [edi+1864]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	shr eax, 1
	mov DWORD PTR [edi+1860], ebx
	mov DWORD PTR [edi+1864], eax
	mov ebx, DWORD PTR [edi+1868]
	mov eax, DWORD PTR [edi+1876]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	add ebx, ebx
	mov DWORD PTR [edi+1868], ebx
	mov DWORD PTR [edi+1876], eax
	mov ebx, DWORD PTR [edi+1872]
	mov eax, DWORD PTR [edi+1880]
	mov ebp, ebx
	xor ebp, edx
	sub ebp, edx
	and ebp, ecx
	add eax, ebp
	mov ebp, eax
	and ebp, edx
	add ebx, ebp
	add ebx, ebx
	mov DWORD PTR [edi+1872], ebx
	mov DWORD PTR [edi+1880], eax
	test esi, esi
	jne 21b
	mov eax, 0
	mov DWORD PTR [edi+1776], eax
	mov DWORD PTR [edi+1780], eax
	mov DWORD PTR [edi+1784], eax
	mov DWORD PTR [edi+1788], eax
	mov DWORD PTR [edi+1792], eax
	mov DWORD PTR [edi+1796], eax
	mov DWORD PTR [edi+1800], eax
	mov DWORD PTR [edi+1804], eax
	mov DWORD PTR [edi+1808], eax
	mov DWORD PTR [edi+1812], eax
	mov DWORD PTR [edi+1816], eax
	mov ecx, DWORD PTR [edi+1868]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+1568]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1776]
	adc edx, 0
	mov DWORD PTR [ebp+1776], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1572]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1780]
	adc edx, 0
	mov DWORD PTR [ebp+1780], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1576]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1784]
	adc edx, 0
	mov DWORD PTR [ebp+1784], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1580]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1788]
	adc edx, 0
	mov DWORD PTR [ebp+1788], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1584]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1792]
	adc edx, 0
	mov DWORD PTR [ebp+1792], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1588]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1796]
	adc edx, 0
	mov DWORD PTR [ebp+1796], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1592]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1800]
	adc edx, 0
	mov DWORD PTR [ebp+1800], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1596]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1804]
	adc edx, 0
	mov DWORD PTR [ebp+1804], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1600]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1808]
	adc edx, 0
	mov DWORD PTR [ebp+1808], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+1812]
	add eax, ebx
	mov DWORD PTR [ebp+1812], eax
	mov eax, DWORD PTR [ebp+1816]
	adc eax, 0
	mov DWORD PTR [ebp+1816], eax
	mov ecx, DWORD PTR [edi+1872]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+1604]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1776]
	adc edx, 0
	mov DWORD PTR [ebp+1776], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1608]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1780]
	adc edx, 0
	mov DWORD PTR [ebp+1780], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1612]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1784]
	adc edx, 0
	mov DWORD PTR [ebp+1784], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1616]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1788]
	adc edx, 0
	mov DWORD PTR [ebp+1788], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1620]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1792]
	adc edx, 0
	mov DWORD PTR [ebp+1792], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1624]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1796]
	adc edx, 0
	mov DWORD PTR [ebp+1796], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1628]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1800]
	adc edx, 0
	mov DWORD PTR [ebp+1800], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1632]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1804]
	adc edx, 0
	mov DWORD PTR [ebp+1804], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1636]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1808]
	adc edx, 0
	mov DWORD PTR [ebp+1808], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+1812]
	add eax, ebx
	mov DWORD PTR [ebp+1812], eax
	mov eax, DWORD PTR [ebp+1816]
	adc eax, 0
	mov DWORD PTR [ebp+1816], eax
	mov eax, DWORD PTR [edi+1868]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1568]
	and eax, ecx
	mov DWORD PTR [edi+1820], eax
	mov eax, DWORD PTR [edi+1572]
	and eax, ecx
	mov DWORD PTR [edi+1824], eax
	mov eax, DWORD PTR [edi+1576]
	and eax, ecx
	mov DWORD PTR [edi+1828], eax
	mov eax, DWORD PTR [edi+1580]
	and eax, ecx
	mov DWORD PTR [edi+1832], eax
	mov eax, DWORD PTR [edi+1584]
	and eax, ecx
	mov DWORD PTR [edi+1836], eax
	mov eax, DWORD PTR [edi+1588]
	and eax, ecx
	mov DWORD PTR [edi+1840], eax
	mov eax, DWORD PTR [edi+1592]
	and eax, ecx
	mov DWORD PTR [edi+1844], eax
	mov eax, DWORD PTR [edi+1596]
	and eax, ecx
	mov DWORD PTR [edi+1848], eax
	mov eax, DWORD PTR [edi+1780]
	sub eax, DWORD PTR [edi+1820]
	mov DWORD PTR [edi+1780], eax
	mov eax, DWORD PTR [edi+1784]
	sbb eax, DWORD PTR [edi+1824]
	mov DWORD PTR [edi+1784], eax
	mov eax, DWORD PTR [edi+1788]
	sbb eax, DWORD PTR [edi+1828]
	mov DWORD PTR [edi+1788], eax
	mov eax, DWORD PTR [edi+1792]
	sbb eax, DWORD PTR [edi+1832]
	mov DWORD PTR [edi+1792], eax
	mov eax, DWORD PTR [edi+1796]
	sbb eax, DWORD PTR [edi+1836]
	mov DWORD PTR [edi+1796], eax
	mov eax, DWORD PTR [edi+1800]
	sbb eax, DWORD PTR [edi+1840]
	mov DWORD PTR [edi+1800], eax
	mov eax, DWORD PTR [edi+1804]
	sbb eax, DWORD PTR [edi+1844]
	mov DWORD PTR [edi+1804], eax
	mov eax, DWORD PTR [edi+1808]
	sbb eax, DWORD PTR [edi+1848]
	mov DWORD PTR [edi+1808], eax
	mov eax, DWORD PTR [edi+1872]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1604]
	and eax, ecx
	mov DWORD PTR [edi+1820], eax
	mov eax, DWORD PTR [edi+1608]
	and eax, ecx
	mov DWORD PTR [edi+1824], eax
	mov eax, DWORD PTR [edi+1612]
	and eax, ecx
	mov DWORD PTR [edi+1828], eax
	mov eax, DWORD PTR [edi+1616]
	and eax, ecx
	mov DWORD PTR [edi+1832], eax
	mov eax, DWORD PTR [edi+1620]
	and eax, ecx
	mov DWORD PTR [edi+1836], eax
	mov eax, DWORD PTR [edi+1624]
	and eax, ecx
	mov DWORD PTR [edi+1840], eax
	mov eax, DWORD PTR [edi+1628]
	and eax, ecx
	mov DWORD PTR [edi+1844], eax
	mov eax, DWORD PTR [edi+1632]
	and eax, ecx
	mov DWORD PTR [edi+1848], eax
	mov eax, DWORD PTR [edi+1780]
	sub eax, DWORD PTR [edi+1820]
	mov DWORD PTR [edi+1780], eax
	mov eax, DWORD PTR [edi+1784]
	sbb eax, DWORD PTR [edi+1824]
	mov DWORD PTR [edi+1784], eax
	mov eax, DWORD PTR [edi+1788]
	sbb eax, DWORD PTR [edi+1828]
	mov DWORD PTR [edi+1788], eax
	mov eax, DWORD PTR [edi+1792]
	sbb eax, DWORD PTR [edi+1832]
	mov DWORD PTR [edi+1792], eax
	mov eax, DWORD PTR [edi+1796]
	sbb eax, DWORD PTR [edi+1836]
	mov DWORD PTR [edi+1796], eax
	mov eax, DWORD PTR [edi+1800]
	sbb eax, DWORD PTR [edi+1840]
	mov DWORD PTR [edi+1800], eax
	mov eax, DWORD PTR [edi+1804]
	sbb eax, DWORD PTR [edi+1844]
	mov DWORD PTR [edi+1804], eax
	mov eax, DWORD PTR [edi+1808]
	sbb eax, DWORD PTR [edi+1848]
	mov DWORD PTR [edi+1808], eax
	mov eax, DWORD PTR [edi+1776]
	mov ebx, DWORD PTR [edi+1780]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1704], eax
	mov eax, DWORD PTR [edi+1780]
	mov ebx, DWORD PTR [edi+1784]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1708], eax
	mov eax, DWORD PTR [edi+1784]
	mov ebx, DWORD PTR [edi+1788]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1712], eax
	mov eax, DWORD PTR [edi+1788]
	mov ebx, DWORD PTR [edi+1792]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1716], eax
	mov eax, DWORD PTR [edi+1792]
	mov ebx, DWORD PTR [edi+1796]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1720], eax
	mov eax, DWORD PTR [edi+1796]
	mov ebx, DWORD PTR [edi+1800]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1724], eax
	mov eax, DWORD PTR [edi+1800]
	mov ebx, DWORD PTR [edi+1804]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1728], eax
	mov eax, DWORD PTR [edi+1804]
	mov ebx, DWORD PTR [edi+1808]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1732], eax
	mov eax, DWORD PTR [edi+1808]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1808]
	mov ebx, ecx
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1736], eax
	mov eax, 0
	mov DWORD PTR [edi+1776], eax
	mov DWORD PTR [edi+1780], eax
	mov DWORD PTR [edi+1784], eax
	mov DWORD PTR [edi+1788], eax
	mov DWORD PTR [edi+1792], eax
	mov DWORD PTR [edi+1796], eax
	mov DWORD PTR [edi+1800], eax
	mov DWORD PTR [edi+1804], eax
	mov DWORD PTR [edi+1808], eax
	mov DWORD PTR [edi+1812], eax
	mov DWORD PTR [edi+1816], eax
	mov ecx, DWORD PTR [edi+1876]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+1568]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1776]
	adc edx, 0
	mov DWORD PTR [ebp+1776], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1572]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1780]
	adc edx, 0
	mov DWORD PTR [ebp+1780], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1576]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1784]
	adc edx, 0
	mov DWORD PTR [ebp+1784], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1580]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1788]
	adc edx, 0
	mov DWORD PTR [ebp+1788], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1584]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1792]
	adc edx, 0
	mov DWORD PTR [ebp+1792], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1588]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1796]
	adc edx, 0
	mov DWORD PTR [ebp+1796], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1592]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1800]
	adc edx, 0
	mov DWORD PTR [ebp+1800], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1596]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1804]
	adc edx, 0
	mov DWORD PTR [ebp+1804], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1600]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1808]
	adc edx, 0
	mov DWORD PTR [ebp+1808], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+1812]
	add eax, ebx
	mov DWORD PTR [ebp+1812], eax
	mov eax, DWORD PTR [ebp+1816]
	adc eax, 0
	mov DWORD PTR [ebp+1816], eax
	mov ecx, DWORD PTR [edi+1880]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+1604]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1776]
	adc edx, 0
	mov DWORD PTR [ebp+1776], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1608]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1780]
	adc edx, 0
	mov DWORD PTR [ebp+1780], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1612]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1784]
	adc edx, 0
	mov DWORD PTR [ebp+1784], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1616]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1788]
	adc edx, 0
	mov DWORD PTR [ebp+1788], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1620]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1792]
	adc edx, 0
	mov DWORD PTR [ebp+1792], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1624]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1796]
	adc edx, 0
	mov DWORD PTR [ebp+1796], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1628]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1800]
	adc edx, 0
	mov DWORD PTR [ebp+1800], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1632]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1804]
	adc edx, 0
	mov DWORD PTR [ebp+1804], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1636]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1808]
	adc edx, 0
	mov DWORD PTR [ebp+1808], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+1812]
	add eax, ebx
	mov DWORD PTR [ebp+1812], eax
	mov eax, DWORD PTR [ebp+1816]
	adc eax, 0
	mov DWORD PTR [ebp+1816], eax
	mov eax, DWORD PTR [edi+1876]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1568]
	and eax, ecx
	mov DWORD PTR [edi+1820], eax
	mov eax, DWORD PTR [edi+1572]
	and eax, ecx
	mov DWORD PTR [edi+1824], eax
	mov eax, DWORD PTR [edi+1576]
	and eax, ecx
	mov DWORD PTR [edi+1828], eax
	mov eax, DWORD PTR [edi+1580]
	and eax, ecx
	mov DWORD PTR [edi+1832], eax
	mov eax, DWORD PTR [edi+1584]
	and eax, ecx
	mov DWORD PTR [edi+1836], eax
	mov eax, DWORD PTR [edi+1588]
	and eax, ecx
	mov DWORD PTR [edi+1840], eax
	mov eax, DWORD PTR [edi+1592]
	and eax, ecx
	mov DWORD PTR [edi+1844], eax
	mov eax, DWORD PTR [edi+1596]
	and eax, ecx
	mov DWORD PTR [edi+1848], eax
	mov eax, DWORD PTR [edi+1780]
	sub eax, DWORD PTR [edi+1820]
	mov DWORD PTR [edi+1780], eax
	mov eax, DWORD PTR [edi+1784]
	sbb eax, DWORD PTR [edi+1824]
	mov DWORD PTR [edi+1784], eax
	mov eax, DWORD PTR [edi+1788]
	sbb eax, DWORD PTR [edi+1828]
	mov DWORD PTR [edi+1788], eax
	mov eax, DWORD PTR [edi+1792]
	sbb eax, DWORD PTR [edi+1832]
	mov DWORD PTR [edi+1792], eax
	mov eax, DWORD PTR [edi+1796]
	sbb eax, DWORD PTR [edi+1836]
	mov DWORD PTR [edi+1796], eax
	mov eax, DWORD PTR [edi+1800]
	sbb eax, DWORD PTR [edi+1840]
	mov DWORD PTR [edi+1800], eax
	mov eax, DWORD PTR [edi+1804]
	sbb eax, DWORD PTR [edi+1844]
	mov DWORD PTR [edi+1804], eax
	mov eax, DWORD PTR [edi+1808]
	sbb eax, DWORD PTR [edi+1848]
	mov DWORD PTR [edi+1808], eax
	mov eax, DWORD PTR [edi+1880]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1604]
	and eax, ecx
	mov DWORD PTR [edi+1820], eax
	mov eax, DWORD PTR [edi+1608]
	and eax, ecx
	mov DWORD PTR [edi+1824], eax
	mov eax, DWORD PTR [edi+1612]
	and eax, ecx
	mov DWORD PTR [edi+1828], eax
	mov eax, DWORD PTR [edi+1616]
	and eax, ecx
	mov DWORD PTR [edi+1832], eax
	mov eax, DWORD PTR [edi+1620]
	and eax, ecx
	mov DWORD PTR [edi+1836], eax
	mov eax, DWORD PTR [edi+1624]
	and eax, ecx
	mov DWORD PTR [edi+1840], eax
	mov eax, DWORD PTR [edi+1628]
	and eax, ecx
	mov DWORD PTR [edi+1844], eax
	mov eax, DWORD PTR [edi+1632]
	and eax, ecx
	mov DWORD PTR [edi+1848], eax
	mov eax, DWORD PTR [edi+1780]
	sub eax, DWORD PTR [edi+1820]
	mov DWORD PTR [edi+1780], eax
	mov eax, DWORD PTR [edi+1784]
	sbb eax, DWORD PTR [edi+1824]
	mov DWORD PTR [edi+1784], eax
	mov eax, DWORD PTR [edi+1788]
	sbb eax, DWORD PTR [edi+1828]
	mov DWORD PTR [edi+1788], eax
	mov eax, DWORD PTR [edi+1792]
	sbb eax, DWORD PTR [edi+1832]
	mov DWORD PTR [edi+1792], eax
	mov eax, DWORD PTR [edi+1796]
	sbb eax, DWORD PTR [edi+1836]
	mov DWORD PTR [edi+1796], eax
	mov eax, DWORD PTR [edi+1800]
	sbb eax, DWORD PTR [edi+1840]
	mov DWORD PTR [edi+1800], eax
	mov eax, DWORD PTR [edi+1804]
	sbb eax, DWORD PTR [edi+1844]
	mov DWORD PTR [edi+1804], eax
	mov eax, DWORD PTR [edi+1808]
	sbb eax, DWORD PTR [edi+1848]
	mov DWORD PTR [edi+1808], eax
	mov eax, DWORD PTR [edi+1776]
	mov ebx, DWORD PTR [edi+1780]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1740], eax
	mov eax, DWORD PTR [edi+1780]
	mov ebx, DWORD PTR [edi+1784]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1744], eax
	mov eax, DWORD PTR [edi+1784]
	mov ebx, DWORD PTR [edi+1788]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1748], eax
	mov eax, DWORD PTR [edi+1788]
	mov ebx, DWORD PTR [edi+1792]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1752], eax
	mov eax, DWORD PTR [edi+1792]
	mov ebx, DWORD PTR [edi+1796]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1756], eax
	mov eax, DWORD PTR [edi+1796]
	mov ebx, DWORD PTR [edi+1800]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1760], eax
	mov eax, DWORD PTR [edi+1800]
	mov ebx, DWORD PTR [edi+1804]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1764], eax
	mov eax, DWORD PTR [edi+1804]
	mov ebx, DWORD PTR [edi+1808]
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1768], eax
	mov eax, DWORD PTR [edi+1808]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1808]
	mov ebx, ecx
	shr eax, 30
	add ebx, ebx
	add ebx, ebx
	add eax, ebx
	mov DWORD PTR [edi+1772], eax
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
	mov eax, DWORD PTR [edi+1744]
	mov DWORD PTR [edi+1608], eax
	mov eax, DWORD PTR [edi+1748]
	mov DWORD PTR [edi+1612], eax
	mov eax, DWORD PTR [edi+1752]
	mov DWORD PTR [edi+1616], eax
	mov eax, DWORD PTR [edi+1756]
	mov DWORD PTR [edi+1620], eax
	mov eax, DWORD PTR [edi+1760]
	mov DWORD PTR [edi+1624], eax
	mov eax, DWORD PTR [edi+1764]
	mov DWORD PTR [edi+1628], eax
	mov eax, DWORD PTR [edi+1768]
	mov DWORD PTR [edi+1632], eax
	mov eax, DWORD PTR [edi+1772]
	mov DWORD PTR [edi+1636], eax
	mov eax, 0
	mov DWORD PTR [edi+1776], eax
	mov DWORD PTR [edi+1780], eax
	mov DWORD PTR [edi+1784], eax
	mov DWORD PTR [edi+1788], eax
	mov DWORD PTR [edi+1792], eax
	mov DWORD PTR [edi+1796], eax
	mov DWORD PTR [edi+1800], eax
	mov DWORD PTR [edi+1804], eax
	mov DWORD PTR [edi+1808], eax
	mov DWORD PTR [edi+1812], eax
	mov ecx, DWORD PTR [edi+1868]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+1640]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1776]
	adc edx, 0
	mov DWORD PTR [ebp+1776], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1644]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1780]
	adc edx, 0
	mov DWORD PTR [ebp+1780], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1648]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1784]
	adc edx, 0
	mov DWORD PTR [ebp+1784], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1652]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1788]
	adc edx, 0
	mov DWORD PTR [ebp+1788], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1656]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1792]
	adc edx, 0
	mov DWORD PTR [ebp+1792], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1660]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1796]
	adc edx, 0
	mov DWORD PTR [ebp+1796], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1664]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1800]
	adc edx, 0
	mov DWORD PTR [ebp+1800], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1668]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1804]
	adc edx, 0
	mov DWORD PTR [ebp+1804], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+1808]
	add eax, ebx
	mov DWORD PTR [ebp+1808], eax
	mov eax, DWORD PTR [ebp+1812]
	adc eax, 0
	mov DWORD PTR [ebp+1812], eax
	mov ecx, DWORD PTR [edi+1872]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+1672]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1776]
	adc edx, 0
	mov DWORD PTR [ebp+1776], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1676]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1780]
	adc edx, 0
	mov DWORD PTR [ebp+1780], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1680]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1784]
	adc edx, 0
	mov DWORD PTR [ebp+1784], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1684]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1788]
	adc edx, 0
	mov DWORD PTR [ebp+1788], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1688]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1792]
	adc edx, 0
	mov DWORD PTR [ebp+1792], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1692]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1796]
	adc edx, 0
	mov DWORD PTR [ebp+1796], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1696]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1800]
	adc edx, 0
	mov DWORD PTR [ebp+1800], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1700]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1804]
	adc edx, 0
	mov DWORD PTR [ebp+1804], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+1808]
	add eax, ebx
	mov DWORD PTR [ebp+1808], eax
	mov eax, DWORD PTR [ebp+1812]
	adc eax, 0
	mov DWORD PTR [ebp+1812], eax
	mov eax, DWORD PTR [edi+1868]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1640]
	and eax, ecx
	mov DWORD PTR [edi+1820], eax
	mov eax, DWORD PTR [edi+1644]
	and eax, ecx
	mov DWORD PTR [edi+1824], eax
	mov eax, DWORD PTR [edi+1648]
	and eax, ecx
	mov DWORD PTR [edi+1828], eax
	mov eax, DWORD PTR [edi+1652]
	and eax, ecx
	mov DWORD PTR [edi+1832], eax
	mov eax, DWORD PTR [edi+1656]
	and eax, ecx
	mov DWORD PTR [edi+1836], eax
	mov eax, DWORD PTR [edi+1660]
	and eax, ecx
	mov DWORD PTR [edi+1840], eax
	mov eax, DWORD PTR [edi+1664]
	and eax, ecx
	mov DWORD PTR [edi+1844], eax
	mov eax, DWORD PTR [edi+1668]
	and eax, ecx
	mov DWORD PTR [edi+1848], eax
	mov eax, DWORD PTR [edi+1780]
	sub eax, DWORD PTR [edi+1820]
	mov DWORD PTR [edi+1780], eax
	mov eax, DWORD PTR [edi+1784]
	sbb eax, DWORD PTR [edi+1824]
	mov DWORD PTR [edi+1784], eax
	mov eax, DWORD PTR [edi+1788]
	sbb eax, DWORD PTR [edi+1828]
	mov DWORD PTR [edi+1788], eax
	mov eax, DWORD PTR [edi+1792]
	sbb eax, DWORD PTR [edi+1832]
	mov DWORD PTR [edi+1792], eax
	mov eax, DWORD PTR [edi+1796]
	sbb eax, DWORD PTR [edi+1836]
	mov DWORD PTR [edi+1796], eax
	mov eax, DWORD PTR [edi+1800]
	sbb eax, DWORD PTR [edi+1840]
	mov DWORD PTR [edi+1800], eax
	mov eax, DWORD PTR [edi+1804]
	sbb eax, DWORD PTR [edi+1844]
	mov DWORD PTR [edi+1804], eax
	mov eax, DWORD PTR [edi+1808]
	sbb eax, DWORD PTR [edi+1848]
	mov DWORD PTR [edi+1808], eax
	mov eax, DWORD PTR [edi+1872]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1672]
	and eax, ecx
	mov DWORD PTR [edi+1820], eax
	mov eax, DWORD PTR [edi+1676]
	and eax, ecx
	mov DWORD PTR [edi+1824], eax
	mov eax, DWORD PTR [edi+1680]
	and eax, ecx
	mov DWORD PTR [edi+1828], eax
	mov eax, DWORD PTR [edi+1684]
	and eax, ecx
	mov DWORD PTR [edi+1832], eax
	mov eax, DWORD PTR [edi+1688]
	and eax, ecx
	mov DWORD PTR [edi+1836], eax
	mov eax, DWORD PTR [edi+1692]
	and eax, ecx
	mov DWORD PTR [edi+1840], eax
	mov eax, DWORD PTR [edi+1696]
	and eax, ecx
	mov DWORD PTR [edi+1844], eax
	mov eax, DWORD PTR [edi+1700]
	and eax, ecx
	mov DWORD PTR [edi+1848], eax
	mov eax, DWORD PTR [edi+1780]
	sub eax, DWORD PTR [edi+1820]
	mov DWORD PTR [edi+1780], eax
	mov eax, DWORD PTR [edi+1784]
	sbb eax, DWORD PTR [edi+1824]
	mov DWORD PTR [edi+1784], eax
	mov eax, DWORD PTR [edi+1788]
	sbb eax, DWORD PTR [edi+1828]
	mov DWORD PTR [edi+1788], eax
	mov eax, DWORD PTR [edi+1792]
	sbb eax, DWORD PTR [edi+1832]
	mov DWORD PTR [edi+1792], eax
	mov eax, DWORD PTR [edi+1796]
	sbb eax, DWORD PTR [edi+1836]
	mov DWORD PTR [edi+1796], eax
	mov eax, DWORD PTR [edi+1800]
	sbb eax, DWORD PTR [edi+1840]
	mov DWORD PTR [edi+1800], eax
	mov eax, DWORD PTR [edi+1804]
	sbb eax, DWORD PTR [edi+1844]
	mov DWORD PTR [edi+1804], eax
	mov eax, DWORD PTR [edi+1808]
	sbb eax, DWORD PTR [edi+1848]
	mov DWORD PTR [edi+1808], eax
	mov eax, DWORD PTR [edi+1808]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov esi, ecx
	mov eax, 0
	mov DWORD PTR [edi+1812], eax
	mov eax, DWORD PTR [edi+1776]
	mov ecx, DWORD PTR [edi+1888]
	mul ecx
	mov DWORD PTR [edi+1820], eax
	mov ecx, DWORD PTR [edi+1820]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+1504]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1776]
	adc edx, 0
	mov DWORD PTR [ebp+1776], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1508]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1780]
	adc edx, 0
	mov DWORD PTR [ebp+1780], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1512]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1784]
	adc edx, 0
	mov DWORD PTR [ebp+1784], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1516]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1788]
	adc edx, 0
	mov DWORD PTR [ebp+1788], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1520]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1792]
	adc edx, 0
	mov DWORD PTR [ebp+1792], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1524]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1796]
	adc edx, 0
	mov DWORD PTR [ebp+1796], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1528]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1800]
	adc edx, 0
	mov DWORD PTR [ebp+1800], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1532]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1804]
	adc edx, 0
	mov DWORD PTR [ebp+1804], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+1808]
	add eax, ebx
	mov DWORD PTR [ebp+1808], eax
	mov eax, DWORD PTR [ebp+1812]
	adc eax, 0
	mov DWORD PTR [ebp+1812], eax
	mov eax, DWORD PTR [edi+1812]
	add eax, esi
	mov DWORD PTR [edi+1812], eax
	mov eax, DWORD PTR [edi+1812]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1504]
	and eax, ecx
	mov DWORD PTR [edi+1820], eax
	mov eax, DWORD PTR [edi+1508]
	and eax, ecx
	mov DWORD PTR [edi+1824], eax
	mov eax, DWORD PTR [edi+1512]
	and eax, ecx
	mov DWORD PTR [edi+1828], eax
	mov eax, DWORD PTR [edi+1516]
	and eax, ecx
	mov DWORD PTR [edi+1832], eax
	mov eax, DWORD PTR [edi+1520]
	and eax, ecx
	mov DWORD PTR [edi+1836], eax
	mov eax, DWORD PTR [edi+1524]
	and eax, ecx
	mov DWORD PTR [edi+1840], eax
	mov eax, DWORD PTR [edi+1528]
	and eax, ecx
	mov DWORD PTR [edi+1844], eax
	mov eax, DWORD PTR [edi+1532]
	and eax, ecx
	mov DWORD PTR [edi+1848], eax
	mov eax, 0
	mov DWORD PTR [edi+1852], eax
	mov eax, DWORD PTR [edi+1780]
	add eax, DWORD PTR [edi+1820]
	mov DWORD PTR [edi+1780], eax
	mov eax, DWORD PTR [edi+1784]
	adc eax, DWORD PTR [edi+1824]
	mov DWORD PTR [edi+1784], eax
	mov eax, DWORD PTR [edi+1788]
	adc eax, DWORD PTR [edi+1828]
	mov DWORD PTR [edi+1788], eax
	mov eax, DWORD PTR [edi+1792]
	adc eax, DWORD PTR [edi+1832]
	mov DWORD PTR [edi+1792], eax
	mov eax, DWORD PTR [edi+1796]
	adc eax, DWORD PTR [edi+1836]
	mov DWORD PTR [edi+1796], eax
	mov eax, DWORD PTR [edi+1800]
	adc eax, DWORD PTR [edi+1840]
	mov DWORD PTR [edi+1800], eax
	mov eax, DWORD PTR [edi+1804]
	adc eax, DWORD PTR [edi+1844]
	mov DWORD PTR [edi+1804], eax
	mov eax, DWORD PTR [edi+1808]
	adc eax, DWORD PTR [edi+1848]
	mov DWORD PTR [edi+1808], eax
	mov eax, DWORD PTR [edi+1812]
	adc eax, DWORD PTR [edi+1852]
	mov DWORD PTR [edi+1812], eax
	mov eax, DWORD PTR [edi+1780]
	sub eax, DWORD PTR [edi+1504]
	mov DWORD PTR [edi+128], eax
	mov eax, DWORD PTR [edi+1784]
	sbb eax, DWORD PTR [edi+1508]
	mov DWORD PTR [edi+132], eax
	mov eax, DWORD PTR [edi+1788]
	sbb eax, DWORD PTR [edi+1512]
	mov DWORD PTR [edi+136], eax
	mov eax, DWORD PTR [edi+1792]
	sbb eax, DWORD PTR [edi+1516]
	mov DWORD PTR [edi+140], eax
	mov eax, DWORD PTR [edi+1796]
	sbb eax, DWORD PTR [edi+1520]
	mov DWORD PTR [edi+144], eax
	mov eax, DWORD PTR [edi+1800]
	sbb eax, DWORD PTR [edi+1524]
	mov DWORD PTR [edi+148], eax
	mov eax, DWORD PTR [edi+1804]
	sbb eax, DWORD PTR [edi+1528]
	mov DWORD PTR [edi+152], eax
	mov eax, DWORD PTR [edi+1808]
	sbb eax, DWORD PTR [edi+1532]
	mov DWORD PTR [edi+156], eax
	mov eax, DWORD PTR [edi+1812]
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ebx, DWORD PTR [edi+1780]
	mov edx, DWORD PTR [edi+128]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1704], ebx
	mov ebx, DWORD PTR [edi+1784]
	mov edx, DWORD PTR [edi+132]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1708], ebx
	mov ebx, DWORD PTR [edi+1788]
	mov edx, DWORD PTR [edi+136]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1712], ebx
	mov ebx, DWORD PTR [edi+1792]
	mov edx, DWORD PTR [edi+140]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1716], ebx
	mov ebx, DWORD PTR [edi+1796]
	mov edx, DWORD PTR [edi+144]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1720], ebx
	mov ebx, DWORD PTR [edi+1800]
	mov edx, DWORD PTR [edi+148]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1724], ebx
	mov ebx, DWORD PTR [edi+1804]
	mov edx, DWORD PTR [edi+152]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1728], ebx
	mov ebx, DWORD PTR [edi+1808]
	mov edx, DWORD PTR [edi+156]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1732], ebx
	mov eax, 0
	mov DWORD PTR [edi+1776], eax
	mov DWORD PTR [edi+1780], eax
	mov DWORD PTR [edi+1784], eax
	mov DWORD PTR [edi+1788], eax
	mov DWORD PTR [edi+1792], eax
	mov DWORD PTR [edi+1796], eax
	mov DWORD PTR [edi+1800], eax
	mov DWORD PTR [edi+1804], eax
	mov DWORD PTR [edi+1808], eax
	mov DWORD PTR [edi+1812], eax
	mov ecx, DWORD PTR [edi+1876]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+1640]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1776]
	adc edx, 0
	mov DWORD PTR [ebp+1776], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1644]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1780]
	adc edx, 0
	mov DWORD PTR [ebp+1780], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1648]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1784]
	adc edx, 0
	mov DWORD PTR [ebp+1784], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1652]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1788]
	adc edx, 0
	mov DWORD PTR [ebp+1788], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1656]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1792]
	adc edx, 0
	mov DWORD PTR [ebp+1792], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1660]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1796]
	adc edx, 0
	mov DWORD PTR [ebp+1796], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1664]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1800]
	adc edx, 0
	mov DWORD PTR [ebp+1800], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1668]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1804]
	adc edx, 0
	mov DWORD PTR [ebp+1804], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+1808]
	add eax, ebx
	mov DWORD PTR [ebp+1808], eax
	mov eax, DWORD PTR [ebp+1812]
	adc eax, 0
	mov DWORD PTR [ebp+1812], eax
	mov ecx, DWORD PTR [edi+1880]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+1672]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1776]
	adc edx, 0
	mov DWORD PTR [ebp+1776], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1676]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1780]
	adc edx, 0
	mov DWORD PTR [ebp+1780], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1680]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1784]
	adc edx, 0
	mov DWORD PTR [ebp+1784], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1684]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1788]
	adc edx, 0
	mov DWORD PTR [ebp+1788], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1688]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1792]
	adc edx, 0
	mov DWORD PTR [ebp+1792], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1692]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1796]
	adc edx, 0
	mov DWORD PTR [ebp+1796], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1696]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1800]
	adc edx, 0
	mov DWORD PTR [ebp+1800], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1700]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1804]
	adc edx, 0
	mov DWORD PTR [ebp+1804], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+1808]
	add eax, ebx
	mov DWORD PTR [ebp+1808], eax
	mov eax, DWORD PTR [ebp+1812]
	adc eax, 0
	mov DWORD PTR [ebp+1812], eax
	mov eax, DWORD PTR [edi+1876]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1640]
	and eax, ecx
	mov DWORD PTR [edi+1820], eax
	mov eax, DWORD PTR [edi+1644]
	and eax, ecx
	mov DWORD PTR [edi+1824], eax
	mov eax, DWORD PTR [edi+1648]
	and eax, ecx
	mov DWORD PTR [edi+1828], eax
	mov eax, DWORD PTR [edi+1652]
	and eax, ecx
	mov DWORD PTR [edi+1832], eax
	mov eax, DWORD PTR [edi+1656]
	and eax, ecx
	mov DWORD PTR [edi+1836], eax
	mov eax, DWORD PTR [edi+1660]
	and eax, ecx
	mov DWORD PTR [edi+1840], eax
	mov eax, DWORD PTR [edi+1664]
	and eax, ecx
	mov DWORD PTR [edi+1844], eax
	mov eax, DWORD PTR [edi+1668]
	and eax, ecx
	mov DWORD PTR [edi+1848], eax
	mov eax, DWORD PTR [edi+1780]
	sub eax, DWORD PTR [edi+1820]
	mov DWORD PTR [edi+1780], eax
	mov eax, DWORD PTR [edi+1784]
	sbb eax, DWORD PTR [edi+1824]
	mov DWORD PTR [edi+1784], eax
	mov eax, DWORD PTR [edi+1788]
	sbb eax, DWORD PTR [edi+1828]
	mov DWORD PTR [edi+1788], eax
	mov eax, DWORD PTR [edi+1792]
	sbb eax, DWORD PTR [edi+1832]
	mov DWORD PTR [edi+1792], eax
	mov eax, DWORD PTR [edi+1796]
	sbb eax, DWORD PTR [edi+1836]
	mov DWORD PTR [edi+1796], eax
	mov eax, DWORD PTR [edi+1800]
	sbb eax, DWORD PTR [edi+1840]
	mov DWORD PTR [edi+1800], eax
	mov eax, DWORD PTR [edi+1804]
	sbb eax, DWORD PTR [edi+1844]
	mov DWORD PTR [edi+1804], eax
	mov eax, DWORD PTR [edi+1808]
	sbb eax, DWORD PTR [edi+1848]
	mov DWORD PTR [edi+1808], eax
	mov eax, DWORD PTR [edi+1880]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1672]
	and eax, ecx
	mov DWORD PTR [edi+1820], eax
	mov eax, DWORD PTR [edi+1676]
	and eax, ecx
	mov DWORD PTR [edi+1824], eax
	mov eax, DWORD PTR [edi+1680]
	and eax, ecx
	mov DWORD PTR [edi+1828], eax
	mov eax, DWORD PTR [edi+1684]
	and eax, ecx
	mov DWORD PTR [edi+1832], eax
	mov eax, DWORD PTR [edi+1688]
	and eax, ecx
	mov DWORD PTR [edi+1836], eax
	mov eax, DWORD PTR [edi+1692]
	and eax, ecx
	mov DWORD PTR [edi+1840], eax
	mov eax, DWORD PTR [edi+1696]
	and eax, ecx
	mov DWORD PTR [edi+1844], eax
	mov eax, DWORD PTR [edi+1700]
	and eax, ecx
	mov DWORD PTR [edi+1848], eax
	mov eax, DWORD PTR [edi+1780]
	sub eax, DWORD PTR [edi+1820]
	mov DWORD PTR [edi+1780], eax
	mov eax, DWORD PTR [edi+1784]
	sbb eax, DWORD PTR [edi+1824]
	mov DWORD PTR [edi+1784], eax
	mov eax, DWORD PTR [edi+1788]
	sbb eax, DWORD PTR [edi+1828]
	mov DWORD PTR [edi+1788], eax
	mov eax, DWORD PTR [edi+1792]
	sbb eax, DWORD PTR [edi+1832]
	mov DWORD PTR [edi+1792], eax
	mov eax, DWORD PTR [edi+1796]
	sbb eax, DWORD PTR [edi+1836]
	mov DWORD PTR [edi+1796], eax
	mov eax, DWORD PTR [edi+1800]
	sbb eax, DWORD PTR [edi+1840]
	mov DWORD PTR [edi+1800], eax
	mov eax, DWORD PTR [edi+1804]
	sbb eax, DWORD PTR [edi+1844]
	mov DWORD PTR [edi+1804], eax
	mov eax, DWORD PTR [edi+1808]
	sbb eax, DWORD PTR [edi+1848]
	mov DWORD PTR [edi+1808], eax
	mov eax, DWORD PTR [edi+1808]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov esi, ecx
	mov eax, 0
	mov DWORD PTR [edi+1812], eax
	mov eax, DWORD PTR [edi+1776]
	mov ecx, DWORD PTR [edi+1888]
	mul ecx
	mov DWORD PTR [edi+1820], eax
	mov ecx, DWORD PTR [edi+1820]
	mov ebp, edi
	mov ebx, 0
	mov eax, DWORD PTR [edi+1504]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1776]
	adc edx, 0
	mov DWORD PTR [ebp+1776], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1508]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1780]
	adc edx, 0
	mov DWORD PTR [ebp+1780], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1512]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1784]
	adc edx, 0
	mov DWORD PTR [ebp+1784], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1516]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1788]
	adc edx, 0
	mov DWORD PTR [ebp+1788], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1520]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1792]
	adc edx, 0
	mov DWORD PTR [ebp+1792], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1524]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1796]
	adc edx, 0
	mov DWORD PTR [ebp+1796], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1528]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1800]
	adc edx, 0
	mov DWORD PTR [ebp+1800], eax
	mov ebx, edx
	mov eax, DWORD PTR [edi+1532]
	mul ecx
	add eax, ebx
	adc edx, 0
	add eax, DWORD PTR [ebp+1804]
	adc edx, 0
	mov DWORD PTR [ebp+1804], eax
	mov ebx, edx
	mov eax, DWORD PTR [ebp+1808]
	add eax, ebx
	mov DWORD PTR [ebp+1808], eax
	mov eax, DWORD PTR [ebp+1812]
	adc eax, 0
	mov DWORD PTR [ebp+1812], eax
	mov eax, DWORD PTR [edi+1812]
	add eax, esi
	mov DWORD PTR [edi+1812], eax
	mov eax, DWORD PTR [edi+1812]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1504]
	and eax, ecx
	mov DWORD PTR [edi+1820], eax
	mov eax, DWORD PTR [edi+1508]
	and eax, ecx
	mov DWORD PTR [edi+1824], eax
	mov eax, DWORD PTR [edi+1512]
	and eax, ecx
	mov DWORD PTR [edi+1828], eax
	mov eax, DWORD PTR [edi+1516]
	and eax, ecx
	mov DWORD PTR [edi+1832], eax
	mov eax, DWORD PTR [edi+1520]
	and eax, ecx
	mov DWORD PTR [edi+1836], eax
	mov eax, DWORD PTR [edi+1524]
	and eax, ecx
	mov DWORD PTR [edi+1840], eax
	mov eax, DWORD PTR [edi+1528]
	and eax, ecx
	mov DWORD PTR [edi+1844], eax
	mov eax, DWORD PTR [edi+1532]
	and eax, ecx
	mov DWORD PTR [edi+1848], eax
	mov eax, 0
	mov DWORD PTR [edi+1852], eax
	mov eax, DWORD PTR [edi+1780]
	add eax, DWORD PTR [edi+1820]
	mov DWORD PTR [edi+1780], eax
	mov eax, DWORD PTR [edi+1784]
	adc eax, DWORD PTR [edi+1824]
	mov DWORD PTR [edi+1784], eax
	mov eax, DWORD PTR [edi+1788]
	adc eax, DWORD PTR [edi+1828]
	mov DWORD PTR [edi+1788], eax
	mov eax, DWORD PTR [edi+1792]
	adc eax, DWORD PTR [edi+1832]
	mov DWORD PTR [edi+1792], eax
	mov eax, DWORD PTR [edi+1796]
	adc eax, DWORD PTR [edi+1836]
	mov DWORD PTR [edi+1796], eax
	mov eax, DWORD PTR [edi+1800]
	adc eax, DWORD PTR [edi+1840]
	mov DWORD PTR [edi+1800], eax
	mov eax, DWORD PTR [edi+1804]
	adc eax, DWORD PTR [edi+1844]
	mov DWORD PTR [edi+1804], eax
	mov eax, DWORD PTR [edi+1808]
	adc eax, DWORD PTR [edi+1848]
	mov DWORD PTR [edi+1808], eax
	mov eax, DWORD PTR [edi+1812]
	adc eax, DWORD PTR [edi+1852]
	mov DWORD PTR [edi+1812], eax
	mov eax, DWORD PTR [edi+1780]
	sub eax, DWORD PTR [edi+1504]
	mov DWORD PTR [edi+128], eax
	mov eax, DWORD PTR [edi+1784]
	sbb eax, DWORD PTR [edi+1508]
	mov DWORD PTR [edi+132], eax
	mov eax, DWORD PTR [edi+1788]
	sbb eax, DWORD PTR [edi+1512]
	mov DWORD PTR [edi+136], eax
	mov eax, DWORD PTR [edi+1792]
	sbb eax, DWORD PTR [edi+1516]
	mov DWORD PTR [edi+140], eax
	mov eax, DWORD PTR [edi+1796]
	sbb eax, DWORD PTR [edi+1520]
	mov DWORD PTR [edi+144], eax
	mov eax, DWORD PTR [edi+1800]
	sbb eax, DWORD PTR [edi+1524]
	mov DWORD PTR [edi+148], eax
	mov eax, DWORD PTR [edi+1804]
	sbb eax, DWORD PTR [edi+1528]
	mov DWORD PTR [edi+152], eax
	mov eax, DWORD PTR [edi+1808]
	sbb eax, DWORD PTR [edi+1532]
	mov DWORD PTR [edi+156], eax
	mov eax, DWORD PTR [edi+1812]
	sbb eax, 0
	sbb eax, eax
	xor eax, -1
	mov ebx, DWORD PTR [edi+1780]
	mov edx, DWORD PTR [edi+128]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1672], ebx
	mov ebx, DWORD PTR [edi+1784]
	mov edx, DWORD PTR [edi+132]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1676], ebx
	mov ebx, DWORD PTR [edi+1788]
	mov edx, DWORD PTR [edi+136]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1680], ebx
	mov ebx, DWORD PTR [edi+1792]
	mov edx, DWORD PTR [edi+140]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1684], ebx
	mov ebx, DWORD PTR [edi+1796]
	mov edx, DWORD PTR [edi+144]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1688], ebx
	mov ebx, DWORD PTR [edi+1800]
	mov edx, DWORD PTR [edi+148]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1692], ebx
	mov ebx, DWORD PTR [edi+1804]
	mov edx, DWORD PTR [edi+152]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1696], ebx
	mov ebx, DWORD PTR [edi+1808]
	mov edx, DWORD PTR [edi+156]
	xor edx, ebx
	and edx, eax
	xor ebx, edx
	mov DWORD PTR [edi+1700], ebx
	mov eax, DWORD PTR [edi+1704]
	mov DWORD PTR [edi+1640], eax
	mov eax, DWORD PTR [edi+1708]
	mov DWORD PTR [edi+1644], eax
	mov eax, DWORD PTR [edi+1712]
	mov DWORD PTR [edi+1648], eax
	mov eax, DWORD PTR [edi+1716]
	mov DWORD PTR [edi+1652], eax
	mov eax, DWORD PTR [edi+1720]
	mov DWORD PTR [edi+1656], eax
	mov eax, DWORD PTR [edi+1724]
	mov DWORD PTR [edi+1660], eax
	mov eax, DWORD PTR [edi+1728]
	mov DWORD PTR [edi+1664], eax
	mov eax, DWORD PTR [edi+1732]
	mov DWORD PTR [edi+1668], eax
	mov esi, DWORD PTR [edi+1884]
	sub esi, 1
	mov DWORD PTR [edi+1884], esi
	test esi, esi
	jne 20b
	mov eax, DWORD PTR [edi+1892]
	mov DWORD PTR [edi+1704], eax
	mov eax, DWORD PTR [edi+1896]
	mov DWORD PTR [edi+1708], eax
	mov eax, DWORD PTR [edi+1900]
	mov DWORD PTR [edi+1712], eax
	mov eax, DWORD PTR [edi+1904]
	mov DWORD PTR [edi+1716], eax
	mov eax, DWORD PTR [edi+1908]
	mov DWORD PTR [edi+1720], eax
	mov eax, DWORD PTR [edi+1912]
	mov DWORD PTR [edi+1724], eax
	mov eax, DWORD PTR [edi+1916]
	mov DWORD PTR [edi+1728], eax
	mov eax, DWORD PTR [edi+1920]
	mov DWORD PTR [edi+1732], eax
	mov eax, DWORD PTR [edi+1924]
	mov DWORD PTR [edi+1740], eax
	mov eax, DWORD PTR [edi+1928]
	mov DWORD PTR [edi+1744], eax
	mov eax, DWORD PTR [edi+1932]
	mov DWORD PTR [edi+1748], eax
	mov eax, DWORD PTR [edi+1936]
	mov DWORD PTR [edi+1752], eax
	mov eax, DWORD PTR [edi+1940]
	mov DWORD PTR [edi+1756], eax
	mov eax, DWORD PTR [edi+1944]
	mov DWORD PTR [edi+1760], eax
	mov eax, DWORD PTR [edi+1948]
	mov DWORD PTR [edi+1764], eax
	mov eax, DWORD PTR [edi+1952]
	mov DWORD PTR [edi+1768], eax
	mov eax, DWORD PTR [edi+1568]
	shr eax, 31
	mov ecx, 0
	sub ecx, eax
	mov eax, DWORD PTR [edi+1704]
	mov edx, DWORD PTR [edi+1740]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1704], eax
	mov eax, DWORD PTR [edi+1708]
	mov edx, DWORD PTR [edi+1744]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1708], eax
	mov eax, DWORD PTR [edi+1712]
	mov edx, DWORD PTR [edi+1748]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1712], eax
	mov eax, DWORD PTR [edi+1716]
	mov edx, DWORD PTR [edi+1752]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1716], eax
	mov eax, DWORD PTR [edi+1720]
	mov edx, DWORD PTR [edi+1756]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1720], eax
	mov eax, DWORD PTR [edi+1724]
	mov edx, DWORD PTR [edi+1760]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1724], eax
	mov eax, DWORD PTR [edi+1728]
	mov edx, DWORD PTR [edi+1764]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1728], eax
	mov eax, DWORD PTR [edi+1732]
	mov edx, DWORD PTR [edi+1768]
	xor edx, eax
	and edx, ecx
	xor eax, edx
	mov DWORD PTR [edi+1732], eax
	ret
	.p2align 6
