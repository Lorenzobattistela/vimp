
abbrev State : Type := String → Nat

def State.set (s : State) (key : String) (val : Nat) : State :=
    fun y =>
        if y = key
        then val
        else s y

-- a ::= n | x | a + a | a - a | a * a
--   (arithmetic expressions)
inductive Arithmetic : Type where
    | num : Nat        → Arithmetic
    | var : String     → Arithmetic
    | add : Arithmetic → Arithmetic → Arithmetic
    | sub : Arithmetic → Arithmetic → Arithmetic
    | mul : Arithmetic → Arithmetic → Arithmetic

def Arithmetic.eval (s : State) (a : Arithmetic) : Nat := match a with
    | num n => n
    | var nam => s nam
    | add a b => (Arithmetic.eval s a) + (Arithmetic.eval s b)
    | sub a b => (Arithmetic.eval s a) - (Arithmetic.eval s b)
    | mul a b => (Arithmetic.eval s a) * (Arithmetic.eval s b)

--   b ::= true | false | a = a | a ≤ a | ¬b | b ∧ b
--   (boolean expressions)
inductive Boolean : Type where
    | tru  : Boolean
    | fal : Boolean
    | eq : Arithmetic → Arithmetic → Boolean
    | leq : Arithmetic → Arithmetic → Boolean
    | not : Boolean → Boolean
    | and : Boolean → Boolean → Boolean

def Boolean.eval (s : State) (b : Boolean) : Bool :=
    match b with
    | tru => true
    | fal => false
    | eq a b => (Arithmetic.eval s a) = (Arithmetic.eval s b)
    | leq a b => (Arithmetic.eval s a) <= (Arithmetic.eval s b)
    | not a => if (Boolean.eval s a) = true then false else true
    | and a b => (Boolean.eval s a) && (Boolean.eval s b)

-- c ::=   skip
--       | x := a
--       | c ; c
--       | if b then c else c
--       | while b do c
inductive Command : Type where
    | skip : Command
    | assign : String → Arithmetic → Command
    | seq : Command → Command → Command
    | ifte : Boolean → Command → Command → Command
    | whil : Boolean → Command  → Command

open Command

abbrev Program := Command

-- Big-step semantics.
-- ⟨c, σ⟩ ⇒ σ' means: running c
-- from state σ ends in σ'.
-- Premises above the line,
-- conclusion below.
inductive Exec : Program → State → State → Prop where
    --   skip:
    --   ─────────────
    --   ⟨skip, σ⟩ ⇒ σ
    | skip (s : State) : Exec .skip s s

    -- assign:
    --   ──────────────────
    --   ⟨x := a, σ⟩
    --   ⇒ σ[x ↦ aeval a σ]
    | assign (s : State) (name : String) (val : Arithmetic) :
     Exec (.assign name val) s (State.set s name (Arithmetic.eval s val))

    -- seq:
    --   ⟨c₁, σ⟩ ⇒ σ₁
    --   ⟨c₂, σ₁⟩ ⇒ σ₂
    --   ─────────────────
    --   ⟨c₁ ; c₂, σ⟩ ⇒ σ₂
    | seq (s s1 s2 : State) (c1 : Command) (c2 : Command) :
        Exec c1 s s1 →
        Exec c2 s1 s2 →
        Exec (.seq c1 c2) s s2

    -- if-true:
    --   beval b σ = true
    --   ⟨c₁, σ⟩ ⇒ σ'
    --   ─────────────────
    --   ⟨if b then c₁
    --    else c₂, σ⟩ ⇒ σ'
    | ifTrue (s s': State) (b : Boolean) (c1 c2 : Command) :
        Boolean.eval s b = true →
        Exec c1 s s' →
        Exec (.ifte b c1 c2) s s'

    -- if-false:
    --   beval b σ = false
    --   ⟨c₂, σ⟩ ⇒ σ'
    --   ─────────────────
    --   ⟨if b then c₁
    --    else c₂, σ⟩ ⇒ σ'
    | ifFalse (s s' : State) (b : Boolean) (c1 c2 : Command) :
        Boolean.eval s b = false →
        Exec c2 s s' →
        Exec (.ifte b c1 c2) s s'


    -- while-false:
    --   beval b σ = false
    --   ─────────────────────
    --   ⟨while b do c, σ⟩ ⇒ σ
    | whileFalse (s : State) (b : Boolean) (c : Command) :
        Boolean.eval s b = false →
        Exec (.whil b c) s s

    -- while-true:
    --   beval b σ = true
    --   ⟨c, σ⟩ ⇒ σ₁
    --   ⟨while b do c, σ₁⟩
    --     ⇒ σ₂
    --   ──────────────────────
    --   ⟨while b do c, σ⟩ ⇒ σ₂
    | whileTrue (s s1 s2 : State) (b : Boolean) (c : Command) :
        Boolean.eval s b = true →
        Exec c s s1 →
        Exec (.whil b c) s s1 →
        Exec (.whil b c) s s2

structure Config where
    pc    : Int
    stack : List Nat
    store : State

def offset (pc : Int) (offset : Int) : Int :=
    pc + offset

def push (stack : List Nat) (el : Nat) : List Nat :=
    el :: stack

inductive MachineInstruction where
    | ldn : Nat → MachineInstruction
    | ldv : String → MachineInstruction
    | str : String → MachineInstruction
    | add : MachineInstruction
    | sub : MachineInstruction
    | mul : MachineInstruction
    | jmp : Int → MachineInstruction
    | jeq : Int → MachineInstruction
    | jne : Int → MachineInstruction
    | jle : Int → MachineInstruction
    | jgt : Int → MachineInstruction

open MachineInstruction

def fetch (pc : Int) (program : List MachineInstruction) : Option MachineInstruction :=
    if pc < 0 then none else program[pc.toNat]?

-- Machine semantics, one step.
-- A config is written (pc, st, σ):
-- program counter, stack (head =
-- top), store. Each rule fires
-- when the instruction at pc is
-- the one named. For binary ops
-- the stack is y :: x :: st:
-- x was pushed first, so it is
-- the left operand.
-- Anything not matched below is
-- stuck: no step (none).
def step (program : List MachineInstruction)
    (cfg : Config) : Option Config :=
    match fetch cfg.pc program, cfg.stack with
    -- ldn n:
    --   (pc, st, σ)
    --   → (pc+1, n :: st, σ)
    | some (ldn n), st => some { cfg with
        pc    := offset cfg.pc 1,
        stack := n :: st,
    }

    -- ldv x:
    --   (pc, st, σ)
    --   → (pc+1, σ x :: st, σ)
    | some (ldv x), st => some { cfg with
        pc    := offset cfg.pc 1,
        stack := cfg.store x :: st,
    }

    -- str x:
    --   (pc, v :: st, σ)
    --   → (pc+1, st, σ[x ↦ v])
    | some (str x), v :: st => some { cfg with
        pc    := offset cfg.pc 1,
        stack := st,
        store := State.set cfg.store x v,
    }

    -- add:
    --   (pc, y :: x :: st, σ)
    --   → (pc+1, (x+y) :: st, σ)
    | some add, y :: x :: st => some { cfg with
        pc    := offset cfg.pc 1,
        stack := (x+y) :: st,
    }

    -- sub:
    --   (pc, y :: x :: st, σ)
    --   → (pc+1, (x-y) :: st, σ)
    | some sub, y :: x :: st => some { cfg with
        pc    := offset cfg.pc 1,
        stack := (x-y) :: st,
    }

    -- mul:
    --   (pc, y :: x :: st, σ)
    --   → (pc+1, (x*y) :: st, σ)
    | some mul, y :: x :: st => some { cfg with
        pc    := offset cfg.pc 1,
        stack := (x*y) :: st,
    }

    -- jmp k:
    --   (pc, st, σ)
    --   → (pc+k, st, σ)
    | some (jmp k), _ => some { cfg with
        pc := offset cfg.pc k,
    }

    -- jeq k:
    --   (pc, y :: x :: st, σ)
    --   → (pc+k, st, σ) if x = y
    --   → (pc+1, st, σ) if x ≠ y
    | some (jeq k), y :: x :: st => some { cfg with
        pc    := if x = y
                 then offset cfg.pc k
                 else offset cfg.pc 1,
        stack := st,
    }

    -- jne k:
    --   (pc, y :: x :: st, σ)
    --   → (pc+k, st, σ) if x ≠ y
    --   → (pc+1, st, σ) if x = y
    | some (jne k), y :: x :: st => some { cfg with
        pc    := if x ≠ y
                 then offset cfg.pc k
                 else offset cfg.pc 1,
        stack := st,
    }

    -- jle k:
    --   (pc, y :: x :: st, σ)
    --   → (pc+k, st, σ) if x ≤ y
    --   → (pc+1, st, σ) if x > y
    | some (jle k), y :: x :: st => some { cfg with
        pc    := if x ≤ y
                 then offset cfg.pc k
                 else offset cfg.pc 1,
        stack := st,
    }

    -- jgt k:
    --   (pc, y :: x :: st, σ)
    --   → (pc+k, st, σ) if x > y
    --   → (pc+1, st, σ) if x ≤ y
    | some (jgt k), y :: x :: st => some { cfg with
        pc    := if x > y
                 then offset cfg.pc k
                 else offset cfg.pc 1,
        stack := st,
    }

    -- stuck: fetch failed (pc
    -- out of range, or halted),
    -- or the stack is too short.
    | _, _ => none

inductive Steps : List MachineInstruction → Config → Config → Prop where
    -- refl (zero steps):
    --   ───────
    --   c →* c
    | refl (p : List MachineInstruction)
        (c : Config) :
        Steps p c c

    -- step (one step, then rest):
    --   step P c = some c₁
    --   c₁ →* c₂
    --   ──────────────────
    --   c →* c₂
    | step (p : List MachineInstruction) (c c1 c2 : Config) :
      step p c = some c1 →
      Steps p c1 c2 →
      Steps p c c2

-- Compiling arithmetic.
-- C(a) is the code for a.
-- Running C(a) from stack st
-- ends with stack
--   (eval a σ) :: st
-- and pc just past the code.
-- Store is never changed.
def Arithmetic.compile : Arithmetic → List MachineInstruction
  -- num n:
  --   C(n) = [ldn n]
  | num n => [ldn n]

  -- var x:
  --   C(x) = [ldv x]
  | var x => [ldv x]

  -- add a b:
  --   C(a + b) =
  --     C(a) ++ C(b) ++ [add]
  | add a b => a.compile ++ b.compile ++ [MachineInstruction.add]


  -- sub a b:
  --   C(a - b) =
  --     C(a) ++ C(b) ++ [sub]
  | sub a b => a.compile ++ b.compile ++ [MachineInstruction.sub]

  -- mul a b:
  --   C(a * b) =
  --     C(a) ++ C(b) ++ [mul]
  | mul a b => a.compile ++ b.compile ++ [MachineInstruction.mul]

-- Compiling booleans: B(b, f, k)
-- Let E = the position just past
-- the code of B(b, f, k).
-- If eval b = f: jump to E + k.
-- Otherwise: fall through to E.
-- Stack and store end unchanged.
--
-- k counts from the END of the
-- code. Your jumps count from the
-- jump instruction itself
-- (pc := pc + k). A jump that is
-- the last instruction sits at
-- E - 1, so to reach E + k it
-- needs offset k + 1.
--
-- |X| = length of the code X.
def Boolean.compile : Boolean → Bool → Int → List MachineInstruction
    -- tru:
    --   B(true, f, k) =
    --     [jmp (k+1)] if f = true
    --     []          if f = false
    | tru, f, k =>
        if f
        then [jmp (k+1)]
        else []

    -- fal:
    --   B(false, f, k) =
    --     [jmp (k+1)] if f = false
    --     []          if f = true
    | fal, f, k =>
        if f
        then []
        else [jmp (k+1)]

    -- eq a b:
    --   B(a = b, f, k) =
    --     C(a) ++ C(b) ++ [J]
    --   J = jeq (k+1) if f = true
    --   J = jne (k+1) if f = false
    | eq a b, f, k =>
        let J := if f
            then [jeq (k+1)]
            else [jne (k+1)]
        a.compile ++ b.compile ++ J

    -- leq a b:
    --   B(a ≤ b, f, k) =
    --     C(a) ++ C(b) ++ [J]
    --   J = jle (k+1) if f = true
    --   J = jgt (k+1) if f = false
    | leq a b, f, k =>
        let J := if f
                then [jle (k+1)]
                else [jgt (k+1)]
        a.compile ++ b.compile ++ J

    -- not a:
    --   B(¬a, f, k) = B(a, !f, k)
    | not a, f, k =>
        compile a (!f) k

    -- and a b, with f = false
    -- (jump if a ∧ b is false):
    --   B₂ = B(b, false, k)
    --   B₁ = B(a, false, |B₂| + k)
    --   result: B₁ ++ B₂
    -- a false: B₁ jumps over B₂
    -- straight to the target.
    --
    -- and a b, with f = true
    -- (jump if a ∧ b is true):
    --   B₂ = B(b, true, k)
    --   B₁ = B(a, false, |B₂|)
    --   result: B₁ ++ B₂
    -- a false: B₁ skips B₂ and
    -- falls out the end (no jump).
    | and a b, false, k =>
        let B2 := compile b false k
        let B1 := compile a false (B2.length + k)
        B1 ++ B2

    | and a b, true, k =>
        let B2 := compile b true k
        let B1 := compile a false (B2.length)
        B1 ++ B2

-- Compiling commands: C(c)
-- If Exec c σ σ', then running
-- C(c) from (0, st, σ) ends at
--   (|C(c)|, st, σ')
-- pc just past the code, stack
-- unchanged, store = σ'.
--
-- |X| = length of the code X.
-- Lengths are Nat, offsets are
-- Int: the backwards jump in
-- while needs a negative one.
def Command.compile : Command → List MachineInstruction
    -- skip:
    --   C(skip) = []
    | skip => []

    -- assign x a:
    --   C(x := a) =
    --     C(a) ++ [str x]
    | assign x a =>
        a.compile ++ [str x]

    -- seq c₁ c₂:
    --   C(c₁ ; c₂) =
    --     C(c₁) ++ C(c₂)
    | seq c1 c2 =>
        c1.compile ++ c2.compile

    -- ifte b c₁ c₂:
    --   C₁ = C(c₁), C₂ = C(c₂)
    --   B(b, false, |C₁| + 1)
    --   ++ C₁
    --   ++ [jmp (|C₂| + 1)]
    --   ++ C₂
    -- b false: B jumps over C₁
    -- and the jmp, into C₂.
    -- b true: run C₁, then jmp
    -- over C₂ to the end.
    | ifte b c1 c2 =>
        let C1 := c1.compile
        let C2 := c2.compile
        Boolean.compile b false (C1.length + 1)
        ++ C1
        ++ [jmp (C2.length + 1)]
        ++ C2

    -- whil b c:
    --   Cb = C(c)
    --   Bb = B(b, false, |Cb| + 1)
    --   Bb
    --   ++ Cb
    --   ++ [jmp (-(|Bb| + |Cb|))]
    -- b false: Bb jumps over Cb
    -- and the jmp: loop exits.
    -- b true: run Cb, then jmp
    -- back to the start of Bb.
    | whil b c =>
        let Cb := c.compile
        let Bb := Boolean.compile b false (Cb.length + 1)
        Bb
        ++ Cb
        ++ [jmp (-(Bb.length + Cb.length))]

-- ===========================
-- Correctness theorems
-- ===========================

-- 1. Steps is transitive.
-- If p takes a to b, and b to c,
-- then p takes a to c.
-- Used to glue runs together:
-- "run C₁, then run C₂".
theorem Steps.trans
    {p : List MachineInstruction}
    {a b c : Config} :
    Steps p a b →
    Steps p b c →
    Steps p a c := by
  sorry

-- 2. Code inside a bigger program.
-- If code alone takes c to c',
-- then inside P₁ ++ code ++ P₂
-- it does the same run, with pc
-- shifted by |P₁| at both ends.
-- Stack and store unchanged.
-- Works because jumps are
-- relative: the shift doesn't
-- change any offset.
theorem Steps.embed
    {code : List MachineInstruction}
    {c c' : Config}
    (P₁ P₂ : List MachineInstruction) :
    Steps code c c' →
    Steps (P₁ ++ code ++ P₂)
      { c with pc := c.pc + P₁.length }
      { c' with pc := c'.pc + P₁.length } := by
  sorry

-- 3. Arithmetic correctness.
-- C(a), from pc 0 and stack st,
-- ends just past its code with
-- the value of a pushed on st.
-- Store unchanged.
theorem Arithmetic.compile_correct
    (a : Arithmetic)
    (st : List Nat) (s : State) :
    Steps a.compile
      ⟨0, st, s⟩
      ⟨a.compile.length,
       Arithmetic.eval s a :: st, s⟩ := by
  sorry

-- 4. Boolean correctness.
-- B(b, f, k), from pc 0, ends at
--   |B| + k  if eval b = f
--   |B|      otherwise
-- Stack and store unchanged.
theorem Boolean.compile_correct
    (b : Boolean) (f : Bool) (k : Int)
    (st : List Nat) (s : State) :
    Steps (b.compile f k)
      ⟨0, st, s⟩
      ⟨(b.compile f k).length +
         (if Boolean.eval s b = f
          then k else 0),
       st, s⟩ := by
  sorry

-- 5. Command correctness.
-- The main theorem.
-- If c takes s to s' (Exec),
-- C(c), from pc 0, ends just past
-- its code with the stack as it
-- was and store s'.
-- Prove it by induction on the
-- Exec derivation h, not on c.
theorem Command.compile_correct
    {c : Command} {s s' : State}
    (h : Exec c s s')
    (st : List Nat) :
    Steps c.compile
      ⟨0, st, s⟩
      ⟨c.compile.length, st, s'⟩ := by
  sorry
