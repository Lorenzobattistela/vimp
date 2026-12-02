# vimp

A verified compiler from IMP (arithmetic, booleans, assignment, `if`,
`while`) to a small stack machine with relative jumps, written and proved
correct in Lean 4 (core library only, no Mathlib).

The main theorem is in `Imp/Spec.lean`:

```lean
theorem Spec.compiler_correct
    (c : Command) (s s' : State) (st : List Nat) :
    Exec c s s' →
    Steps c.compile ⟨0, st, s⟩ ⟨c.compile.length, st, s'⟩
```

Whenever the source program runs from store `s` to `s'`, the compiled code
runs from its first instruction to just past its last one, leaving the stack
as it started and the store exactly `s'`.

## Branches

- [`main`](https://github.com/Lorenzobattistela/vimp/tree/main) is the base
  version: the straightforward compiler and its correctness proof.
- [`optimize`](https://github.com/Lorenzobattistela/vimp/tree/optimize) is the
  version optimized by AI. The compiler gained optimization passes over
  several rounds, each one accepted only if the same theorem still held. On
  the benchmark suite, the total went from 68080 machine steps to 13073.
  `OPTIMIZER.md` is the brief the AI worked from, and `bench/snapshots/` has
  the result of every round.

## Layout

| Path | Contents |
|---|---|
| `Imp/Source/` | IMP syntax and big-step semantics |
| `Imp/Machine/` | stack machine instructions and semantics |
| `Imp/Compiler/` | the compiler |
| `Imp/Proofs/` | the correctness proofs |
| `Imp/Spec.lean` | the main theorem |
| `bench/` | benchmark programs and a reference interpreter |
| `scripts/` | the checks a change must pass |

## Running

Needs [Lean 4](https://lean-lang.org/) (the version in `lean-toolchain`).

```sh
lake build        # builds and checks every proof
lake exe bench    # compiles and runs the benchmarks
```

## License

MIT
