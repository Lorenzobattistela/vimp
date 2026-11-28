import Imp.Machine.Syntax

-- Machine semantics: fetching,
-- one step, and many steps.

def offset (pc : Int) (offset : Int) : Int :=
    pc + offset

def push (stack : List Nat) (el : Nat) : List Nat :=
    el :: stack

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
