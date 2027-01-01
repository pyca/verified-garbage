# Worked examples: using the ISA models in other projects

## lz4: existing assembly and the Go code that calls it

[lz4](https://github.com/pierrec/lz4) is a Go package whose decoder,
`decodeBlock`, is assembly that this project did not write. This example shows
how its proof turns that assembly into the models' instructions, and links the
result to the Go code, which [go2lean](https://github.com/kitproj/go2lean)
translates to Lean. It is about x86-64; lz4 does the same on arm64.

### 1. Generate a listing from the assembly

A script reads the assembly and writes each line as an instruction of
[`TCB/X86_64/Isa.lean`](VerifiedGarbage/TCB/X86_64/Isa.lean), or as a jump to a
label. Four lines from the start of `decodeBlock`:

| Go assembly | In the listing | Bytes |
|---|---|---|
| `TESTQ R8, R8` | `.alu .test .r8 (.reg .r8)` | `4d 85 c0` |
| `JEQ corrupt` | `.jcc .e .L_corrupt` | `0f 84`, offset |
| `ADDQ SI, R8` | `.alu .add .r8 (.reg .rsi)` | `49 01 f0` |
| `MOVQ AX, CX` | `.mov .rcx (.reg .rax)` | `48 89 c1` |

(lz4's [`gen.py`][gen] first writes steps that its two architectures share, and
[`Vg.lean`][vg] says which instructions each step is.)

### 2. Check the listing against the linked code

Nobody has to trust the script. `Instr.encode`, from
[`TCB/X86_64/Encode.lean`](VerifiedGarbage/TCB/X86_64/Encode.lean), gives the
bytes in the last column, and [`match.py`][match] compares them with the
function in the binary that Go links. For a jump it compares the condition and
the target.

### 3. Prove what the listing does

The model's `exec` runs each instruction. This project's own programs have no
jumps between labels, so lz4 adds [rules for those][cpu]. The
[theorem][theorem], shortened:

```lean
theorem decodeBlock_vg (p : FPre S (call v) dst src dict dlen slen klen) :
    Runs cpu listing (fun t => FDone S (call v) (call t) dst src dict dlen slen klen) entry v
```

From any state `v` that meets the precondition `FPre`, the listing runs to its
`RET` without a fault, and there the postcondition `FDone` holds.

### 4. Link it to the Go code

go2lean has no assembly support. The [Go declaration][decl] has a contract in
comments, and `//lean:trusted` tells go2lean to assume it:

```go
//lean:trusted
//lean:requires len(dst)+len(src)+len(dict) < space
//lean:ensures decoded(old(dst), old(src), old(dict), dst, src, dict, result)
func decodeBlock(dst, src, dict []byte) int
```

go2lean turns the comments into a Lean statement, `decodeBlock.spec`.
lz4 [proves it][contracts] from `decodeBlock_vg`:

```lean
theorem decodeBlock.contract (h : decodeBlock.IsAsm) : decodeBlock.spec
```

What is left to trust about the call is `IsAsm`: that calling `decodeBlock` in
Go runs the listing, with the arguments where Go puts them and `dst` apart from
`src` and `dict`.

go2lean also translates `UncompressBlock`, the Go function that calls
`decodeBlock`. [Its proof][block] shows that the call meets the `requires` line,
and uses the `ensures` line to prove that `UncompressBlock` writes what the
block decodes to, or returns an error.

lz4's README lists [everything it trusts][trust].

[gen]: https://github.com/pierrec/lz4/blob/1c27694d406901ea41ba051b700d7d6e9e6e1d33/proofs/check/gen.py
[vg]: https://github.com/pierrec/lz4/blob/1c27694d406901ea41ba051b700d7d6e9e6e1d33/proofs/Lz4/AMD64/Vg.lean
[match]: https://github.com/pierrec/lz4/blob/1c27694d406901ea41ba051b700d7d6e9e6e1d33/proofs/check/match.py
[cpu]: https://github.com/pierrec/lz4/blob/1c27694d406901ea41ba051b700d7d6e9e6e1d33/proofs/Lz4/TCB/Cpu.lean
[theorem]: https://github.com/pierrec/lz4/blob/1c27694d406901ea41ba051b700d7d6e9e6e1d33/proofs/Lz4/AMD64/Decode/Theorem.lean
[decl]: https://github.com/pierrec/lz4/blob/1c27694d406901ea41ba051b700d7d6e9e6e1d33/internal/lz4block/decode_asm.go
[contracts]: https://github.com/pierrec/lz4/blob/1c27694d406901ea41ba051b700d7d6e9e6e1d33/proofs/Lz4/Go/Contracts.lean
[block]: https://github.com/pierrec/lz4/blob/1c27694d406901ea41ba051b700d7d6e9e6e1d33/proofs/Lz4/Go/Block.lean
[trust]: https://github.com/pierrec/lz4/blob/1c27694d406901ea41ba051b700d7d6e9e6e1d33/proofs/README.md#what-to-trust
