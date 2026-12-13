// The functions of `src/internal/vg_ed25519_r16_point_from_table.rs` of `verified-garbage-asm-arm`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_ed25519_r16_point_from_table:
	mov r12, r1
	ldrb r3, [r12, #0]
	ldrb r2, [r12, #1]
	add r3, r3, r2, lsl #8
	str r3, [r0, #64]
	ldrb r3, [r12, #2]
	ldrb r2, [r12, #3]
	add r3, r3, r2, lsl #8
	str r3, [r0, #68]
	ldrb r3, [r12, #4]
	ldrb r2, [r12, #5]
	add r3, r3, r2, lsl #8
	str r3, [r0, #72]
	ldrb r3, [r12, #6]
	ldrb r2, [r12, #7]
	add r3, r3, r2, lsl #8
	str r3, [r0, #76]
	ldrb r3, [r12, #8]
	ldrb r2, [r12, #9]
	add r3, r3, r2, lsl #8
	str r3, [r0, #80]
	ldrb r3, [r12, #10]
	ldrb r2, [r12, #11]
	add r3, r3, r2, lsl #8
	str r3, [r0, #84]
	ldrb r3, [r12, #12]
	ldrb r2, [r12, #13]
	add r3, r3, r2, lsl #8
	str r3, [r0, #88]
	ldrb r3, [r12, #14]
	ldrb r2, [r12, #15]
	add r3, r3, r2, lsl #8
	str r3, [r0, #92]
	ldrb r3, [r12, #16]
	ldrb r2, [r12, #17]
	add r3, r3, r2, lsl #8
	str r3, [r0, #96]
	ldrb r3, [r12, #18]
	ldrb r2, [r12, #19]
	add r3, r3, r2, lsl #8
	str r3, [r0, #100]
	ldrb r3, [r12, #20]
	ldrb r2, [r12, #21]
	add r3, r3, r2, lsl #8
	str r3, [r0, #104]
	ldrb r3, [r12, #22]
	ldrb r2, [r12, #23]
	add r3, r3, r2, lsl #8
	str r3, [r0, #108]
	ldrb r3, [r12, #24]
	ldrb r2, [r12, #25]
	add r3, r3, r2, lsl #8
	str r3, [r0, #112]
	ldrb r3, [r12, #26]
	ldrb r2, [r12, #27]
	add r3, r3, r2, lsl #8
	str r3, [r0, #116]
	ldrb r3, [r12, #28]
	ldrb r2, [r12, #29]
	add r3, r3, r2, lsl #8
	str r3, [r0, #120]
	ldrb r3, [r12, #30]
	ldrb r2, [r12, #31]
	add r3, r3, r2, lsl #8
	str r3, [r0, #124]
	ldrb r3, [r12, #32]
	ldrb r2, [r12, #33]
	add r3, r3, r2, lsl #8
	str r3, [r0, #128]
	ldrb r3, [r12, #34]
	ldrb r2, [r12, #35]
	add r3, r3, r2, lsl #8
	str r3, [r0, #132]
	ldrb r3, [r12, #36]
	ldrb r2, [r12, #37]
	add r3, r3, r2, lsl #8
	str r3, [r0, #136]
	ldrb r3, [r12, #38]
	ldrb r2, [r12, #39]
	add r3, r3, r2, lsl #8
	str r3, [r0, #140]
	ldrb r3, [r12, #40]
	ldrb r2, [r12, #41]
	add r3, r3, r2, lsl #8
	str r3, [r0, #144]
	ldrb r3, [r12, #42]
	ldrb r2, [r12, #43]
	add r3, r3, r2, lsl #8
	str r3, [r0, #148]
	ldrb r3, [r12, #44]
	ldrb r2, [r12, #45]
	add r3, r3, r2, lsl #8
	str r3, [r0, #152]
	ldrb r3, [r12, #46]
	ldrb r2, [r12, #47]
	add r3, r3, r2, lsl #8
	str r3, [r0, #156]
	ldrb r3, [r12, #48]
	ldrb r2, [r12, #49]
	add r3, r3, r2, lsl #8
	str r3, [r0, #160]
	ldrb r3, [r12, #50]
	ldrb r2, [r12, #51]
	add r3, r3, r2, lsl #8
	str r3, [r0, #164]
	ldrb r3, [r12, #52]
	ldrb r2, [r12, #53]
	add r3, r3, r2, lsl #8
	str r3, [r0, #168]
	ldrb r3, [r12, #54]
	ldrb r2, [r12, #55]
	add r3, r3, r2, lsl #8
	str r3, [r0, #172]
	ldrb r3, [r12, #56]
	ldrb r2, [r12, #57]
	add r3, r3, r2, lsl #8
	str r3, [r0, #176]
	ldrb r3, [r12, #58]
	ldrb r2, [r12, #59]
	add r3, r3, r2, lsl #8
	str r3, [r0, #180]
	ldrb r3, [r12, #60]
	ldrb r2, [r12, #61]
	add r3, r3, r2, lsl #8
	str r3, [r0, #184]
	ldrb r3, [r12, #62]
	ldrb r2, [r12, #63]
	add r3, r3, r2, lsl #8
	str r3, [r0, #188]
	ldrb r3, [r12, #64]
	ldrb r2, [r12, #65]
	add r3, r3, r2, lsl #8
	str r3, [r0, #192]
	ldrb r3, [r12, #66]
	ldrb r2, [r12, #67]
	add r3, r3, r2, lsl #8
	str r3, [r0, #196]
	ldrb r3, [r12, #68]
	ldrb r2, [r12, #69]
	add r3, r3, r2, lsl #8
	str r3, [r0, #200]
	ldrb r3, [r12, #70]
	ldrb r2, [r12, #71]
	add r3, r3, r2, lsl #8
	str r3, [r0, #204]
	ldrb r3, [r12, #72]
	ldrb r2, [r12, #73]
	add r3, r3, r2, lsl #8
	str r3, [r0, #208]
	ldrb r3, [r12, #74]
	ldrb r2, [r12, #75]
	add r3, r3, r2, lsl #8
	str r3, [r0, #212]
	ldrb r3, [r12, #76]
	ldrb r2, [r12, #77]
	add r3, r3, r2, lsl #8
	str r3, [r0, #216]
	ldrb r3, [r12, #78]
	ldrb r2, [r12, #79]
	add r3, r3, r2, lsl #8
	str r3, [r0, #220]
	ldrb r3, [r12, #80]
	ldrb r2, [r12, #81]
	add r3, r3, r2, lsl #8
	str r3, [r0, #224]
	ldrb r3, [r12, #82]
	ldrb r2, [r12, #83]
	add r3, r3, r2, lsl #8
	str r3, [r0, #228]
	ldrb r3, [r12, #84]
	ldrb r2, [r12, #85]
	add r3, r3, r2, lsl #8
	str r3, [r0, #232]
	ldrb r3, [r12, #86]
	ldrb r2, [r12, #87]
	add r3, r3, r2, lsl #8
	str r3, [r0, #236]
	ldrb r3, [r12, #88]
	ldrb r2, [r12, #89]
	add r3, r3, r2, lsl #8
	str r3, [r0, #240]
	ldrb r3, [r12, #90]
	ldrb r2, [r12, #91]
	add r3, r3, r2, lsl #8
	str r3, [r0, #244]
	ldrb r3, [r12, #92]
	ldrb r2, [r12, #93]
	add r3, r3, r2, lsl #8
	str r3, [r0, #248]
	ldrb r3, [r12, #94]
	ldrb r2, [r12, #95]
	add r3, r3, r2, lsl #8
	str r3, [r0, #252]
	ldrb r3, [r12, #96]
	ldrb r2, [r12, #97]
	add r3, r3, r2, lsl #8
	str r3, [r0, #256]
	ldrb r3, [r12, #98]
	ldrb r2, [r12, #99]
	add r3, r3, r2, lsl #8
	str r3, [r0, #260]
	ldrb r3, [r12, #100]
	ldrb r2, [r12, #101]
	add r3, r3, r2, lsl #8
	str r3, [r0, #264]
	ldrb r3, [r12, #102]
	ldrb r2, [r12, #103]
	add r3, r3, r2, lsl #8
	str r3, [r0, #268]
	ldrb r3, [r12, #104]
	ldrb r2, [r12, #105]
	add r3, r3, r2, lsl #8
	str r3, [r0, #272]
	ldrb r3, [r12, #106]
	ldrb r2, [r12, #107]
	add r3, r3, r2, lsl #8
	str r3, [r0, #276]
	ldrb r3, [r12, #108]
	ldrb r2, [r12, #109]
	add r3, r3, r2, lsl #8
	str r3, [r0, #280]
	ldrb r3, [r12, #110]
	ldrb r2, [r12, #111]
	add r3, r3, r2, lsl #8
	str r3, [r0, #284]
	ldrb r3, [r12, #112]
	ldrb r2, [r12, #113]
	add r3, r3, r2, lsl #8
	str r3, [r0, #288]
	ldrb r3, [r12, #114]
	ldrb r2, [r12, #115]
	add r3, r3, r2, lsl #8
	str r3, [r0, #292]
	ldrb r3, [r12, #116]
	ldrb r2, [r12, #117]
	add r3, r3, r2, lsl #8
	str r3, [r0, #296]
	ldrb r3, [r12, #118]
	ldrb r2, [r12, #119]
	add r3, r3, r2, lsl #8
	str r3, [r0, #300]
	ldrb r3, [r12, #120]
	ldrb r2, [r12, #121]
	add r3, r3, r2, lsl #8
	str r3, [r0, #304]
	ldrb r3, [r12, #122]
	ldrb r2, [r12, #123]
	add r3, r3, r2, lsl #8
	str r3, [r0, #308]
	ldrb r3, [r12, #124]
	ldrb r2, [r12, #125]
	add r3, r3, r2, lsl #8
	str r3, [r0, #312]
	ldrb r3, [r12, #126]
	ldrb r2, [r12, #127]
	add r3, r3, r2, lsl #8
	str r3, [r0, #316]
	bx lr
	.p2align 6
