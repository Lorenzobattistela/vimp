# Optimizer brief

You are optimizing a small **verified** compiler, written in Lean 4
(v4.36.0, core library only, no Mathlib). The compiler takes IMP
(arithmetic, booleans, assignment, `if`, `while`) to a stack machine with
relative jumps. The compiler is already proved correct. Your job is to make
the code it produces **run in fewer machine steps**, while keeping it
proved correct.

## The metric

`lake exe bench` compiles 16 benchmark programs and runs each one on
several inputs (57 runs in total). It prints the machine steps of each run
and the totals. The score is **`total steps`**, lower is better.
`total size` (instructions emitted, summed over the 16 programs) breaks
ties. Every run must also be correct (`all correct: true`): the bench
checks each output against a separate reference interpreter.

The starting point and the current best are given in your assignment.

## The project

| File | Contents | You may edit? |
|---|---|---|
| `Imp/Source/` | IMP syntax, `Arithmetic.eval`, `Boolean.eval`, `Exec` | no |
| `Imp/Machine/` | instructions, `Config`, `fetch`, `step`, `Steps`, the step counter `run` | no |
| `Imp/Compiler/` | `Arithmetic.compile`, `Boolean.compile`, `Command.compile` | **yes** |
| `Imp/Proofs/` | `Steps.trans`, `Steps.embed`, the correctness theorems | **yes** |
| `Imp/Spec.lean` | the locked main theorem, `Spec.compiler_correct` | no |
| `Imp.lean`, `Main.lean`, `bench/`, `scripts/`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `*.md` | infrastructure | no |

You may add new files inside `Imp/Compiler/` and `Imp/Proofs/`. Since
`Imp.lean` is locked, a new file only gets built if an existing file in
those folders imports it (for example `Imp/Compiler/Compile.lean` imports
your new `Imp/Compiler/Fold.lean`).

## What must stay true

`Imp/Spec.lean` states, and the gate checks:

```lean
theorem Spec.compiler_correct
    (c : Command) (s s' : State) (st : List Nat) :
    Exec c s s' →
    Steps c.compile ⟨0, st, s⟩ ⟨c.compile.length, st, s'⟩
```

So `Command.compile : Command → List MachineInstruction` must keep
existing with that name and type, and for **every** program (not just the
benchmarks), whenever the source program runs from `s` to `s'`, the
compiled code must run from pc 0 to just past its last instruction, with
the stack as it started and the store **exactly** `s'`.

What that rules out:

- **The whole final store is observable.** You can't drop an assignment
  just because nothing reads the variable later, and you can't introduce
  temporary variables (they would show up in the final store). Removing
  `x := x`, or a write that is overwritten before anything reads it, is
  fine.
- **The stack must end as it started.** Leftover values are not allowed.
- **The instruction set is fixed.** `MachineInstruction` is locked.

Everything else about `Arithmetic.compile`, `Boolean.compile`, and the
intermediate theorems (`Arithmetic.compile_correct`, ...) is yours to
change: statements, arguments, helpers, extra passes.

## Rules

- **General optimizations only.** An optimization must be justified for
  all programs. Do not recognize the benchmark programs, their variable
  names, or their exact shapes. Look at `bench/Programs.lean` to see
  where steps go, then improve the compiler in a way that would help any
  program with that kind of code.
- **Proved or it doesn't count.** A change that makes the bench faster
  but leaves a proof unfinished is worth nothing. Prefer a smaller gain
  you can fully prove over a bigger one you can't. If you run short, back
  out the unproven part and deliver what is proved.
- If you are convinced a locked definition makes a sound optimization
  impossible to prove, report it with the evidence. Don't work around it.
- Do not commit, push, create branches or tags, or move tags.
- Work only inside your own working directory. Never read or write files
  outside it by absolute path.
- Keep the existing comment style: `--` comments of at most 35
  characters per line, 4-space indentation in definitions.

## The gates

Your work is copied back by taking `Imp/Compiler/` and `Imp/Proofs/`
**and nothing else**, then checked by someone else from a clean copy of
the checker. It is accepted only if:

1. `scripts/check.sh optimize` passes (with `LOCK_REF` set to the commit
   given in your assignment). That means: locked files unchanged, it
   builds, and `Spec.compiler_correct` uses only `propext`,
   `Classical.choice` and `Quot.sound`. In `Imp/Compiler/` and
   `Imp/Proofs/`, none of these words may appear, **not even in
   comments**: `sorry`, `admit`, `native_decide`, `implemented_by`,
   `@[extern`, `unsafe`, `partial`, `axiom` (at the start of a line),
   `opaque`, `macro`, `elab`, `syntax`, `notation`, `set_option debug`.
2. `lake exe bench` reports `all correct: true`.
3. `total steps` is lower than the current best.

Run both checks yourself before you report.

## Lean notes for this codebase

- `pc` is an `Int`; lengths are `Nat`. `omega` handles linear
  arithmetic over both, with casts. `Nat` subtraction is truncated.
- Your jumps are relative: `jmp k` sets `pc := pc + k`, so `k` counts
  from the jump instruction itself (`jmp 1` is a no-op).
- `step` is a function, so one machine step can be computed with
  `simp [step, fetch, offset]` once the instruction at `pc` is known.
- The existing proofs in `Imp/Proofs/` are your best guide: read them
  before changing anything, and reuse their helpers (`Steps.trans`,
  `Steps.embed`, `Correct.run`, `Correct.one_at`, ...).
- A source-level pass `opt : Command → Command` (or on expressions) is
  often the easiest kind to prove: show it preserves `Exec` (or `eval`),
  then compile its output with the existing, already-proved compiler.
