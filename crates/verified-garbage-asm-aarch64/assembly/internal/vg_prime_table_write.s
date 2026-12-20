// The functions of `src/internal/vg_prime_table_write.rs` of `verified-garbage-asm-aarch64`, as text: generated from
// Lean (`lean/VerifiedGarbage/TCB/Rust.lean`) with them, and not compiled.
// Each instruction the printer encodes is here as its text, and in
// `src/` as its machine code, which `lean/VerifiedGarbage/TCB/<ISA>/Encode.lean`
// gives.

vg_prime_table_write:
	stp x29, x30, [sp, #-16]!
	add x29, sp, #0
	add x2, x9, #0
	add x15, x30, #0
	movz x7, #15, lsl #0
	movk x7, #15, lsl #16
	movk x7, #15, lsl #32
	movk x7, #15, lsl #48
	movz x8, #1, lsl #0
	movk x8, #1, lsl #16
	movk x8, #1, lsl #32
	movk x8, #1, lsl #48
	movz x10, #2, lsl #0
	movk x10, #2, lsl #16
	movk x10, #2, lsl #32
	movk x10, #2, lsl #48
	add x5, x8, #0
	movz x3, #512, lsl #0
	movk x3, #4112, lsl #16
	movk x3, #8704, lsl #32
	movk x3, #8465, lsl #48
	bl {vg_prime_table_words}
	movz x3, #4384, lsl #0
	movk x3, #24594, lsl #16
	movk x3, #4385, lsl #32
	movk x3, #8240, lsl #48
	bl {vg_prime_table_words}
	movz x3, #32, lsl #0
	movk x3, #21524, lsl #16
	movk x3, #20512, lsl #32
	movk x3, #4386, lsl #48
	bl {vg_prime_table_words}
	movz x3, #16448, lsl #0
	movk x3, #25121, lsl #16
	movk x3, #4386, lsl #32
	movk x3, #32, lsl #48
	bl {vg_prime_table_words}
	movz x3, #12801, lsl #0
	movk x3, #4630, lsl #16
	movk x3, #12578, lsl #32
	movk x3, #16948, lsl #48
	bl {vg_prime_table_words}
	movz x3, #4112, lsl #0
	movk x3, #12580, lsl #16
	movk x3, #5424, lsl #32
	movk x3, #8978, lsl #48
	bl {vg_prime_table_words}
	movz x3, #581, lsl #0
	movk x3, #9248, lsl #16
	movk x3, #8744, lsl #32
	movk x3, #4610, lsl #48
	bl {vg_prime_table_words}
	movz x3, #17680, lsl #0
	movk x3, #12581, lsl #16
	movk x3, #16932, lsl #32
	movk x3, #13056, lsl #48
	bl {vg_prime_table_words}
	movz x3, #17954, lsl #0
	movk x3, #1042, lsl #16
	movk x3, #5425, lsl #32
	movk x3, #19, lsl #48
	bl {vg_prime_table_words}
	movz x3, #16660, lsl #0
	movk x3, #14694, lsl #16
	movk x3, #4369, lsl #32
	movk x3, #8960, lsl #48
	bl {vg_prime_table_words}
	movz x3, #290, lsl #0
	movk x3, #8758, lsl #16
	movk x3, #16417, lsl #32
	movk x3, #1106, lsl #48
	bl {vg_prime_table_words}
	movz x3, #41492, lsl #0
	movk x3, #768, lsl #16
	movk x3, #16914, lsl #32
	movk x3, #12840, lsl #48
	bl {vg_prime_table_words}
	movz x3, #32852, lsl #0
	movk x3, #530, lsl #16
	movk x3, #5410, lsl #32
	movk x3, #9251, lsl #48
	bl {vg_prime_table_words}
	movz x3, #36624, lsl #0
	movk x3, #16978, lsl #16
	movk x3, #25089, lsl #32
	movk x3, #4896, lsl #48
	bl {vg_prime_table_words}
	sub x2, x2, #16
	movz x5, #1329, lsl #0
	mul x5, x5, x8
	movz x3, #4239, lsl #0
	movk x3, #322, lsl #16
	movk x3, #8802, lsl #32
	movk x3, #21267, lsl #48
	bl {vg_prime_table_words}
	movz x3, #8980, lsl #0
	movk x3, #13600, lsl #16
	movk x3, #4689, lsl #32
	movk x3, #12624, lsl #48
	bl {vg_prime_table_words}
	movz x3, #4609, lsl #0
	movk x3, #1046, lsl #16
	movk x3, #47393, lsl #32
	movk x3, #4610, lsl #48
	bl {vg_prime_table_words}
	movz x3, #576, lsl #0
	movk x3, #22580, lsl #16
	movk x3, #16933, lsl #32
	movk x3, #20768, lsl #48
	bl {vg_prime_table_words}
	movz x3, #33811, lsl #0
	movk x3, #1287, lsl #16
	movk x3, #29206, lsl #32
	movk x3, #514, lsl #48
	bl {vg_prime_table_words}
	movz x3, #25114, lsl #0
	movk x3, #17410, lsl #16
	movk x3, #8211, lsl #32
	movk x3, #21554, lsl #48
	bl {vg_prime_table_words}
	movz x3, #12880, lsl #0
	movk x3, #33025, lsl #16
	movk x3, #45168, lsl #32
	movk x3, #5124, lsl #48
	bl {vg_prime_table_words}
	movz x3, #4370, lsl #0
	movk x3, #21299, lsl #16
	movk x3, #631, lsl #32
	movk x3, #41472, lsl #48
	bl {vg_prime_table_words}
	movz x3, #20514, lsl #0
	movk x3, #8800, lsl #16
	movk x3, #8482, lsl #32
	movk x3, #25105, lsl #48
	bl {vg_prime_table_words}
	movz x3, #1057, lsl #0
	movk x3, #8978, lsl #16
	movk x3, #41413, lsl #32
	movk x3, #21123, lsl #48
	bl {vg_prime_table_words}
	movz x3, #4432, lsl #0
	movk x3, #871, lsl #16
	movk x3, #4675, lsl #32
	movk x3, #8705, lsl #48
	bl {vg_prime_table_words}
	movz x3, #323, lsl #0
	movk x3, #9729, lsl #16
	movk x3, #5184, lsl #32
	movk x3, #1330, lsl #48
	bl {vg_prime_table_words}
	movz x3, #13111, lsl #0
	movk x3, #17446, lsl #16
	movk x3, #21009, lsl #32
	movk x3, #25218, lsl #48
	bl {vg_prime_table_words}
	movz x3, #20945, lsl #0
	movk x3, #9730, lsl #16
	movk x3, #20802, lsl #32
	movk x3, #4912, lsl #48
	bl {vg_prime_table_words}
	movz x3, #9586, lsl #0
	movk x3, #13001, lsl #16
	movk x3, #4372, lsl #32
	movk x3, #13568, lsl #48
	bl {vg_prime_table_words}
	movz x3, #602, lsl #0
	movk x3, #21200, lsl #16
	movk x3, #4353, lsl #32
	movk x3, #21024, lsl #48
	bl {vg_prime_table_words}
	movz x3, #5888, lsl #0
	movk x3, #884, lsl #16
	movk x3, #41248, lsl #32
	movk x3, #12439, lsl #48
	bl {vg_prime_table_words}
	movz x3, #1045, lsl #0
	movk x3, #16418, lsl #16
	movk x3, #25860, lsl #32
	movk x3, #9248, lsl #48
	bl {vg_prime_table_words}
	movz x3, #4129, lsl #0
	movk x3, #12658, lsl #16
	movk x3, #18003, lsl #32
	movk x3, #12802, lsl #48
	bl {vg_prime_table_words}
	sub x2, x2, #24
	movz x5, #3671, lsl #0
	mul x5, x5, x8
	movz x3, #3643, lsl #0
	movk x3, #3659, lsl #16
	movk x3, #3671, lsl #32
	movk x3, #3, lsl #48
	str x3, [x2, #0]
	add x2, x2, #8
	movz x3, #528, lsl #0
	movk x3, #16945, lsl #16
	movk x3, #27206, lsl #32
	movk x3, #4658, lsl #48
	bl {vg_prime_table_words}
	movz x3, #5730, lsl #0
	movk x3, #8472, lsl #16
	movk x3, #768, lsl #32
	movk x3, #6212, lsl #48
	bl {vg_prime_table_words}
	movz x3, #8594, lsl #0
	movk x3, #41632, lsl #16
	movk x3, #597, lsl #32
	movk x3, #8193, lsl #48
	bl {vg_prime_table_words}
	movz x3, #295, lsl #0
	movk x3, #33362, lsl #16
	movk x3, #46709, lsl #32
	movk x3, #16640, lsl #48
	bl {vg_prime_table_words}
	movz x3, #8258, lsl #0
	movk x3, #13312, lsl #16
	movk x3, #57412, lsl #32
	movk x3, #17440, lsl #48
	bl {vg_prime_table_words}
	movz x3, #5440, lsl #0
	movk x3, #8324, lsl #16
	movk x3, #10275, lsl #32
	movk x3, #33362, lsl #48
	bl {vg_prime_table_words}
	movz x3, #12304, lsl #0
	movk x3, #9476, lsl #16
	movk x3, #8726, lsl #32
	movk x3, #34738, lsl #48
	bl {vg_prime_table_words}
	movz x3, #519, lsl #0
	movk x3, #9504, lsl #16
	movk x3, #5409, lsl #32
	movk x3, #34882, lsl #48
	bl {vg_prime_table_words}
	movz x3, #8467, lsl #0
	movk x3, #22059, lsl #16
	movk x3, #28161, lsl #32
	movk x3, #9296, lsl #48
	bl {vg_prime_table_words}
	movz x3, #8228, lsl #0
	movk x3, #4405, lsl #16
	movk x3, #9760, lsl #32
	movk x3, #577, lsl #48
	bl {vg_prime_table_words}
	movz x3, #9524, lsl #0
	movk x3, #53376, lsl #16
	movk x3, #8727, lsl #32
	movk x3, #25125, lsl #48
	bl {vg_prime_table_words}
	movz x3, #337, lsl #0
	movk x3, #31619, lsl #16
	movk x3, #9492, lsl #32
	movk x3, #8707, lsl #48
	bl {vg_prime_table_words}
	movz x3, #21478, lsl #0
	movk x3, #8740, lsl #16
	movk x3, #4390, lsl #32
	movk x3, #33, lsl #48
	bl {vg_prime_table_words}
	movz x3, #50450, lsl #0
	movk x3, #8330, lsl #16
	movk x3, #8706, lsl #32
	movk x3, #4368, lsl #48
	bl {vg_prime_table_words}
	movz x3, #8451, lsl #0
	movk x3, #4132, lsl #16
	movk x3, #13343, lsl #32
	movk x3, #17927, lsl #48
	bl {vg_prime_table_words}
	movz x3, #9250, lsl #0
	movk x3, #21225, lsl #16
	movk x3, #4625, lsl #32
	movk x3, #9008, lsl #48
	bl {vg_prime_table_words}
	movz x3, #25088, lsl #0
	movk x3, #55618, lsl #16
	movk x3, #8449, lsl #32
	movk x3, #38258, lsl #48
	bl {vg_prime_table_words}
	movz x3, #21009, lsl #0
	movk x3, #13352, lsl #16
	movk x3, #16483, lsl #32
	movk x3, #1058, lsl #48
	bl {vg_prime_table_words}
	movz x3, #17076, lsl #0
	movk x3, #8451, lsl #16
	movk x3, #8981, lsl #32
	movk x3, #2100, lsl #48
	bl {vg_prime_table_words}
	movz x3, #834, lsl #0
	movk x3, #8740, lsl #16
	movk x3, #9253, lsl #32
	movk x3, #8736, lsl #48
	bl {vg_prime_table_words}
	movz x3, #33700, lsl #0
	movk x3, #5123, lsl #16
	movk x3, #3723, lsl #32
	movk x3, #17170, lsl #48
	bl {vg_prime_table_words}
	movz x3, #10114, lsl #0
	movk x3, #16944, lsl #16
	movk x3, #82, lsl #32
	movk x3, #17793, lsl #48
	bl {vg_prime_table_words}
	movz x3, #36880, lsl #0
	movk x3, #5298, lsl #16
	movk x3, #4, lsl #32
	movk x3, #5238, lsl #48
	bl {vg_prime_table_words}
	movz x3, #16643, lsl #0
	movk x3, #599, lsl #16
	movk x3, #11890, lsl #32
	movk x3, #4146, lsl #48
	bl {vg_prime_table_words}
	movz x3, #17682, lsl #0
	movk x3, #45394, lsl #16
	movk x3, #9763, lsl #32
	movk x3, #21810, lsl #48
	bl {vg_prime_table_words}
	movz x3, #12674, lsl #0
	movk x3, #8256, lsl #16
	movk x3, #4650, lsl #32
	movk x3, #9315, lsl #48
	bl {vg_prime_table_words}
	movz x3, #8286, lsl #0
	movk x3, #30790, lsl #16
	movk x3, #35588, lsl #32
	movk x3, #10352, lsl #48
	bl {vg_prime_table_words}
	movz x3, #8704, lsl #0
	movk x3, #584, lsl #16
	movk x3, #17201, lsl #32
	movk x3, #322, lsl #48
	bl {vg_prime_table_words}
	movz x3, #6149, lsl #0
	movk x3, #12625, lsl #16
	movk x3, #8722, lsl #32
	movk x3, #6498, lsl #48
	bl {vg_prime_table_words}
	movz x3, #8211, lsl #0
	movk x3, #11873, lsl #16
	movk x3, #20822, lsl #32
	movk x3, #23314, lsl #48
	bl {vg_prime_table_words}
	movz x3, #790, lsl #0
	movk x3, #21122, lsl #16
	movk x3, #57633, lsl #32
	movk x3, #30032, lsl #48
	bl {vg_prime_table_words}
	movz x3, #8224, lsl #0
	movk x3, #8514, lsl #16
	movk x3, #45914, lsl #32
	movk x3, #25638, lsl #48
	bl {vg_prime_table_words}
	add x30, x15, #0
	ldp x29, x30, [sp], #16
	ret
	.p2align 6
