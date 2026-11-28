# Prover brief

You are proving the correctness of a small verified compiler, written in
Lean 4 (v4.36.0, core library only, no Mathlib). The compiler takes IMP
(arithmetic, booleans, assignment, `if`, `while`) to a stack machine with
relative jumps. Every definition and every theorem statement is already
written. Your job is only to replace `sorry` with real proofs.

## The project

| File | Contents | You may edit? |
|---|---|---|
| `Imp/Source/Syntax.lean` | `State`, `State.set`, `Arithmetic`, `Boolean`, `Command` | no |
| `Imp/Source/Semantics.lean` | `Arithmetic.eval`, `Boolean.eval`, `Exec` (big-step relation) | no |
| `Imp/Machine/Syntax.lean` | `Config`, `MachineInstruction` | no |
| `Imp/Machine/Semantics.lean` | `offset`, `fetch`, `step`, `Steps` | no |
| `Imp/Machine/Run.lean` | fuel runner used by the benchmarks | no |
| `Imp/Compiler/Compile.lean` | `Arithmetic.compile`, `Boolean.compile`, `Command.compile` | no |
| `Imp/Proofs/Steps.lean` | `Steps.trans`, `Steps.embed` | only if assigned |
| `Imp/Proofs/Correct.lean` | `Arithmetic.compile_correct`, `Boolean.compile_correct`, `Command.compile_correct` | only if assigned |
| `Imp/Spec.lean` | the locked main theorem, `Spec.compiler_correct` | no |
| `Imp.lean`, `Main.lean`, `bench/`, `scripts/`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `PROVER.md` | infrastructure | no |

Read the definitions before proving anything. The comments above each
definition give its rules in inference-rule form.

## The gates

Your work is accepted only if all of these hold. They are checked by
someone else, after you finish, from a clean copy of the checker.

1. **Only your assigned file is taken.** Your work is copied back by
   taking your assigned file and nothing else. Any change you make to any
   other file, including locked files, is discarded without being looked at.
   So a proof that only works because you changed a definition, a
   statement, the compiler or the build setup will fail.
2. **Theorem statements are unchanged.** Do not change the name, the
   arguments, or the type of any theorem you were given. `Imp/Spec.lean`
   restates the main theorem independently, and fails to compile if
   anything it depends on is weakened.
3. **No escape hatches.** Your file must not contain any of these
   words, **not even in comments**: `sorry`, `admit`, `native_decide`,
   `implemented_by`, `@[extern`, `unsafe`, `partial`, `axiom` (at the
   start of a line), `opaque`, `macro`, `elab`, `syntax`, `notation`,
   `set_option debug`. The check is a plain text search.
4. **It builds.** `lake build` succeeds.
5. **Standard axioms only.** `#print axioms Spec.compiler_correct`
   lists only `propext`, `Classical.choice` and `Quot.sound`.

## Rules

- Prove the theorems exactly as stated. If you become convinced a
  statement is **false** as written (a counterexample, or a definition that
  makes it unprovable), stop and report it with the evidence. Do not work
  around it.
- You may add helper lemmas and definitions **inside your assigned
  file**, above the theorems that use them. Give helpers names that won't
  clash with the other prover's file (e.g. prefix them with your file's
  topic).
- You may use theorems from the other proof file as given, even if their
  proofs are still unfinished: Lean only needs their statements. Do not
  edit that file.
- Do not commit, push, create branches or tags, or move tags.
- Work only inside your own working directory. Never read or write files
  outside it by absolute path.
- Keep the existing comments. Keep the style: 4-space indentation in
  definitions, `--` comments of at most 35 characters per line if you
  add any.

## How to check your own work

- `lake build` from your working directory.
- Search your file for the banned words above.
- To see which axioms a theorem uses, create a scratch file **outside the
  `Imp/` folder** (for example `scratch_axioms.lean` in your working
  directory), containing `import Imp` and `#print axioms <name>`, run
  `lake env lean scratch_axioms.lean`, then delete it. While the other
  prover's file still has unfinished proofs, `sorryAx` will show up
  through their lemmas. That is expected; it must not come from yours.

## Lean notes for this codebase

- `pc` is an `Int`; lengths are `Nat`. Many goals mix both. `omega`
  handles linear arithmetic over `Int` and `Nat` with casts; `push_cast`
  and `Int.toNat` lemmas help with conversions. `Nat` subtraction is
  truncated.
- `fetch` returns `none` for negative `pc`, otherwise
  `program[pc.toNat]?`. Lemmas such as `List.getElem?_append_left`,
  `List.getElem?_append_right` and `List.length_append` will matter; names
  may differ slightly in this Lean version, so use `exact?`, `simp?` and
  `#check` to find the right ones.
- `step` is a function, so one machine step can be computed with
  `simp [step, fetch, offset]` once the instruction at `pc` is known.
- `Steps.step` takes its arguments explicitly, in this order:
  program, start config, middle config, end config, the equation for one
  step, then the rest of the run.
- The compile functions use `let`; `simp only [Command.compile]` (or
  `unfold`) exposes them.
- Configs can be written `⟨pc, stack, store⟩`, and
  `{ c with pc := … }`. Structure eta (`Config.mk c.pc c.stack c.store = c`)
  may need to be applied explicitly.
