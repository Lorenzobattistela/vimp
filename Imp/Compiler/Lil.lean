import Imp.Source.Syntax
import Imp.Compiler.Fold

-- Loops in a loop, a source
-- pass.
--
-- A loop whose body is one if:
--   while B do
--     if C then P else Q
-- becomes
--   while B do (
--     while B ∧ C do P ;
--     while B ∧ ¬C do Q)
-- Each inner loop runs its
-- branch while it keeps being
-- taken. Done only when both
-- inner tests come down to one
-- comparison:
--   a ≠ b ∧ a ≤ b   =>  ¬(b ≤ a)
--   a ≠ b ∧ ¬(a ≤ b) => ¬(a ≤ b)
-- (and a ≠ b with b ≤ a, ...).
-- The inner loops then test
-- once per run, and can unroll.

open Arithmetic Boolean Command

-- B ∧ C as one comparison, if
-- it is one.
def Boolean.fuse : Boolean → Boolean → Option Boolean
    | not (eq a b), leq c d =>
        if (a = c ∧ b = d) ∨ (a = d ∧ b = c)
        then some (not (leq d c)) else none
    | not (eq a b), not (leq c d) =>
        if (a = c ∧ b = d) ∨ (a = d ∧ b = c)
        then some (not (leq c d)) else none
    | _, _ => none

-- The pass, bottom-up.
def Command.lil : Command → Command
    | seq c1 c2 => seq c1.lil c2.lil
    | ifte b c1 c2 => ifte b c1.lil c2.lil
    | whil b c =>
        match c.lil with
        | ifte t p q =>
            match b.fuse t, b.fuse (not t) with
            | some b1, some b2 =>
                whil b (seq (whil b1 p) (whil b2 q))
            | _, _ => whil b (ifte t p q)
        | c' => whil b c'
    | c => c
