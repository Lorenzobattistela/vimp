import Imp.Machine.Semantics

-- Running the machine, counting
-- steps. This is the metric the
-- optimizer is scored on, so it
-- stays locked.

-- How a run ended:
--   halted:    pc = |p|, the
--              normal end
--   stuck:     no step, but pc
--              is not |p|
--   outOfFuel: fuel ran out
--              first (maybe a
--              loop that never
--              ends)
inductive Status where
    | halted    : Status
    | stuck     : Status
    | outOfFuel : Status
    deriving Repr, BEq

-- The result of a run: the last
-- config, how many steps were
-- taken, and how it ended.
structure Result where
    final  : Config
    steps  : Nat
    status : Status

-- run p fuel cfg n:
-- step p from cfg until it
-- stops or fuel runs out.
-- n counts steps taken so far.
def run (p : List MachineInstruction) :
    Nat → Config → Nat → Result
    -- no fuel left:
    | 0, cfg, n => {
        final  := cfg,
        steps  := n,
        status := .outOfFuel,
    }

    -- fuel left: take one step,
    -- or stop if there is none.
    | fuel + 1, cfg, n =>
        match step p cfg with
        | some cfg' => run p fuel cfg' (n + 1)
        | none => {
            final  := cfg,
            steps  := n,
            status := if cfg.pc = p.length
                      then .halted
                      else .stuck,
        }
