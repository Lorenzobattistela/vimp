import Imp.Source.Semantics
import Imp.Compiler.Compile
import Imp.Proofs.Steps

-- Compiler correctness.

-- Helpers.

-- One step is a run.
theorem Correct.one
    {p : List MachineInstruction}
    {c c₁ c' : Config}
    (h : step p c = some c₁)
    (he : c₁ = c') :
    Steps p c c' := by
  subst he
  exact Steps.step p c c₁ c₁ h (Steps.refl p c₁)

-- A run of code placed at offset
-- |P₁| inside a bigger program.
theorem Correct.run
    {p code : List MachineInstruction}
    (P₁ P₂ : List MachineInstruction)
    {pc pc' q q' : Int}
    {st st' : List Nat} {s s' : State}
    (hp : p = P₁ ++ code ++ P₂)
    (hq : q = pc + P₁.length)
    (hq' : q' = pc' + P₁.length)
    (h : Steps code ⟨pc, st, s⟩
      ⟨pc', st', s'⟩) :
    Steps p ⟨q, st, s⟩ ⟨q', st', s'⟩ := by
  subst hp hq hq'
  exact Steps.embed P₁ P₂ h

-- Fetch inside a program.
theorem Correct.fetch_at
    {p : List MachineInstruction}
    (P₁ P₂ : List MachineInstruction)
    (i : MachineInstruction) {q : Int}
    (hp : p = P₁ ++ i :: P₂)
    (hq : q = P₁.length) :
    fetch q p = some i := by
  subst hp hq
  simp [fetch]

-- One step at a known instruction.
theorem Correct.one_at
    {p : List MachineInstruction}
    (P₁ P₂ : List MachineInstruction)
    (i : MachineInstruction) {q : Int}
    {st : List Nat} {s : State} {c' : Config}
    (hp : p = P₁ ++ i :: P₂)
    (hq : q = P₁.length)
    (h : fetch q p = some i →
      step p ⟨q, st, s⟩ = some c') :
    Steps p ⟨q, st, s⟩ c' :=
  Correct.one (h (Correct.fetch_at P₁ P₂ i hp hq)) rfl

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
  induction a generalizing st with
  | num n =>
    exact Correct.one
      (by simp [Arithmetic.compile, Arithmetic.eval,
        step, fetch, offset]) rfl
  | var x =>
    exact Correct.one
      (by simp [Arithmetic.compile, Arithmetic.eval,
        step, fetch, offset]) rfl
  | add a b iha ihb =>
    simp only [Arithmetic.compile, Arithmetic.eval]
    refine Steps.trans (Correct.run [] (b.compile ++ [.add])
      (by simp) (by simp) rfl (iha st)) ?_
    refine Steps.trans (Correct.run a.compile [.add]
      (by simp) (by simp) rfl (ihb (Arithmetic.eval s a :: st))) ?_
    have hf : fetch
        (↑b.compile.length + ↑a.compile.length)
        (a.compile ++ b.compile ++ [.add]) =
        some .add :=
      Correct.fetch_at (a.compile ++ b.compile) []
        .add (by simp) (by simp; omega)
    refine Correct.one ?_ rfl
    simp only [step, hf]
    simp [offset]
    omega
  | sub a b iha ihb =>
    simp only [Arithmetic.compile, Arithmetic.eval]
    refine Steps.trans (Correct.run [] (b.compile ++ [.sub])
      (by simp) (by simp) rfl (iha st)) ?_
    refine Steps.trans (Correct.run a.compile [.sub]
      (by simp) (by simp) rfl (ihb (Arithmetic.eval s a :: st))) ?_
    have hf : fetch
        (↑b.compile.length + ↑a.compile.length)
        (a.compile ++ b.compile ++ [.sub]) =
        some .sub :=
      Correct.fetch_at (a.compile ++ b.compile) []
        .sub (by simp) (by simp; omega)
    refine Correct.one ?_ rfl
    simp only [step, hf]
    simp [offset]
    omega
  | mul a b iha ihb =>
    simp only [Arithmetic.compile, Arithmetic.eval]
    refine Steps.trans (Correct.run [] (b.compile ++ [.mul])
      (by simp) (by simp) rfl (iha st)) ?_
    refine Steps.trans (Correct.run a.compile [.mul]
      (by simp) (by simp) rfl (ihb (Arithmetic.eval s a :: st))) ?_
    have hf : fetch
        (↑b.compile.length + ↑a.compile.length)
        (a.compile ++ b.compile ++ [.mul]) =
        some .mul :=
      Correct.fetch_at (a.compile ++ b.compile) []
        .mul (by simp) (by simp; omega)
    refine Correct.one ?_ rfl
    simp only [step, hf]
    simp [offset]
    omega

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
  induction b generalizing f k st with
  | tru =>
    cases f
    · simp [Boolean.compile, Boolean.eval]
      exact Steps.refl _ _
    · refine Correct.one ?_ rfl
      simp [Boolean.compile, Boolean.eval, step,
        fetch, offset]
      omega
  | fal =>
    cases f
    · refine Correct.one ?_ rfl
      simp [Boolean.compile, Boolean.eval, step,
        fetch, offset]
      omega
    · simp [Boolean.compile, Boolean.eval]
      exact Steps.refl _ _
  | eq a b =>
    cases f
    ·
      simp only [Boolean.compile, Boolean.eval,
        Bool.false_eq_true, ↓reduceIte]
      refine Steps.trans (Correct.run [] (b.compile ++ [.jne (k+1)])
        (by simp) (by simp) rfl
        (Arithmetic.compile_correct a st s)) ?_
      refine Steps.trans (Correct.run a.compile [.jne (k+1)]
        (by simp) (by simp) rfl
        (Arithmetic.compile_correct b
          (Arithmetic.eval s a :: st) s)) ?_
      have hf : fetch
          (↑b.compile.length + ↑a.compile.length)
          (a.compile ++ b.compile ++ [.jne (k+1)]) =
          some (.jne (k+1)) :=
        Correct.fetch_at (a.compile ++ b.compile) []
          _ (by simp) (by simp; omega)
      refine Correct.one ?_ rfl
      simp only [step, hf]
      by_cases hxy : Arithmetic.eval s a = Arithmetic.eval s b <;>
        simp [offset, hxy] <;> omega
    ·
      simp only [Boolean.compile, Boolean.eval,
        ↓reduceIte]
      refine Steps.trans (Correct.run [] (b.compile ++ [.jeq (k+1)])
        (by simp) (by simp) rfl
        (Arithmetic.compile_correct a st s)) ?_
      refine Steps.trans (Correct.run a.compile [.jeq (k+1)]
        (by simp) (by simp) rfl
        (Arithmetic.compile_correct b
          (Arithmetic.eval s a :: st) s)) ?_
      have hf : fetch
          (↑b.compile.length + ↑a.compile.length)
          (a.compile ++ b.compile ++ [.jeq (k+1)]) =
          some (.jeq (k+1)) :=
        Correct.fetch_at (a.compile ++ b.compile) []
          _ (by simp) (by simp; omega)
      refine Correct.one ?_ rfl
      simp only [step, hf]
      by_cases hxy : Arithmetic.eval s a = Arithmetic.eval s b <;>
        simp [offset, hxy] <;> omega
  | leq a b =>
    cases f
    ·
      simp only [Boolean.compile, Boolean.eval,
        Bool.false_eq_true, ↓reduceIte]
      refine Steps.trans (Correct.run [] (b.compile ++ [.jgt (k+1)])
        (by simp) (by simp) rfl
        (Arithmetic.compile_correct a st s)) ?_
      refine Steps.trans (Correct.run a.compile [.jgt (k+1)]
        (by simp) (by simp) rfl
        (Arithmetic.compile_correct b
          (Arithmetic.eval s a :: st) s)) ?_
      have hf : fetch
          (↑b.compile.length + ↑a.compile.length)
          (a.compile ++ b.compile ++ [.jgt (k+1)]) =
          some (.jgt (k+1)) :=
        Correct.fetch_at (a.compile ++ b.compile) []
          _ (by simp) (by simp; omega)
      refine Correct.one ?_ rfl
      simp only [step, hf]
      by_cases hxy : Arithmetic.eval s a ≤ Arithmetic.eval s b <;>
        simp [offset, hxy] <;> omega
    ·
      simp only [Boolean.compile, Boolean.eval,
        ↓reduceIte]
      refine Steps.trans (Correct.run [] (b.compile ++ [.jle (k+1)])
        (by simp) (by simp) rfl
        (Arithmetic.compile_correct a st s)) ?_
      refine Steps.trans (Correct.run a.compile [.jle (k+1)]
        (by simp) (by simp) rfl
        (Arithmetic.compile_correct b
          (Arithmetic.eval s a :: st) s)) ?_
      have hf : fetch
          (↑b.compile.length + ↑a.compile.length)
          (a.compile ++ b.compile ++ [.jle (k+1)]) =
          some (.jle (k+1)) :=
        Correct.fetch_at (a.compile ++ b.compile) []
          _ (by simp) (by simp; omega)
      refine Correct.one ?_ rfl
      simp only [step, hf]
      by_cases hxy : Arithmetic.eval s a ≤ Arithmetic.eval s b <;>
        simp [offset, hxy] <;> omega
  | not a ih =>
    have h := ih (!f) k st
    have he : (if Boolean.eval s a.not = f
        then k else 0) =
        (if Boolean.eval s a = !f
        then k else 0) := by
      cases hb : Boolean.eval s a <;> cases f <;>
        simp [Boolean.eval, hb]
    simp only [Boolean.compile]
    rw [he]
    exact h
  | and a b iha ihb =>
    cases f
    · simp only [Boolean.compile]
      cases ha : Boolean.eval s a
      · exact Correct.run [] (b.compile false k)
          (by simp) (by simp)
          (by simp [Boolean.eval, ha] <;> omega)
          (iha false
            ((b.compile false k).length + k) st)
      · exact Steps.trans
          (Correct.run [] (b.compile false k)
            (by simp) (by simp) rfl
            (iha false
            ((b.compile false k).length + k) st))
          (Correct.run (a.compile false
              ((b.compile false k).length + k)) []
            (by simp) (by simp [ha])
            (by simp [Boolean.eval, ha] <;> omega)
            (ihb false k st))
    · simp only [Boolean.compile]
      cases ha : Boolean.eval s a
      · exact Correct.run [] (b.compile true k)
          (by simp) (by simp)
          (by simp [Boolean.eval, ha] <;> omega)
          (iha false
            (b.compile true k).length st)
      · exact Steps.trans
          (Correct.run [] (b.compile true k)
            (by simp) (by simp) rfl
            (iha false
            (b.compile true k).length st))
          (Correct.run (a.compile false
              (b.compile true k).length) []
            (by simp) (by simp [ha])
            (by simp [Boolean.eval, ha] <;> omega)
            (ihb true k st))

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
  induction h generalizing st with
  | skip s =>
    exact Steps.refl _ _
  | assign s x a =>
    simp only [Command.compile]
    refine Steps.trans (Correct.run [] [.str x]
      (by simp) (by simp) rfl
      (Arithmetic.compile_correct a st s)) ?_
    refine Correct.one_at a.compile [] (.str x)
      (by simp) (by simp) ?_
    intro hf
    simp only [step, hf]
    simp [offset]
  | seq s s1 s2 c1 c2 h1 h2 ih1 ih2 =>
    simp only [Command.compile]
    refine Steps.trans (Correct.run [] c2.compile
      (by simp) (by simp) rfl (ih1 st)) ?_
    exact Correct.run c1.compile []
      (by simp) (by simp) (by simp <;> omega) (ih2 st)
  | ifTrue s s' b c1 c2 hb h1 ih =>
    simp only [Command.compile]
    have hB := Boolean.compile_correct b false
      (c1.compile.length + 1) st s
    rw [hb] at hB
    refine Steps.trans (Correct.run []
      (c1.compile ++ [.jmp (c2.compile.length + 1)]
        ++ c2.compile)
      (by simp) (by simp) rfl hB) ?_
    refine Steps.trans (Correct.run
      (b.compile false (c1.compile.length + 1))
      ([.jmp (c2.compile.length + 1)] ++ c2.compile)
      (by simp) (by simp) rfl (ih st)) ?_
    refine Correct.one_at
      (b.compile false (c1.compile.length + 1)
        ++ c1.compile)
      c2.compile (.jmp (c2.compile.length + 1))
      (by simp) (by simp; omega) ?_
    intro hf
    simp only [step, hf]
    simp [offset]
    omega
  | ifFalse s s' b c1 c2 hb h2 ih =>
    simp only [Command.compile]
    have hB := Boolean.compile_correct b false
      (c1.compile.length + 1) st s
    rw [hb] at hB
    refine Steps.trans (Correct.run []
      (c1.compile ++ [.jmp (c2.compile.length + 1)]
        ++ c2.compile)
      (by simp) (by simp) rfl hB) ?_
    exact Correct.run
      (b.compile false (c1.compile.length + 1)
        ++ c1.compile
        ++ [.jmp (c2.compile.length + 1)]) []
      (by simp) (by simp <;> omega)
      (by simp <;> omega) (ih st)
  | whileFalse s b c hb =>
    simp only [Command.compile]
    have hB := Boolean.compile_correct b false
      (c.compile.length + 1) st s
    rw [hb] at hB
    exact Correct.run []
      (c.compile ++ [.jmp (-(↑(b.compile false
        (↑c.compile.length + 1)).length +
        ↑c.compile.length))])
      (by simp) (by simp)
      (by simp <;> omega) hB
  | whileTrue s s1 s2 b c hb h1 h2 ih1 ih2 =>
    have hB := Boolean.compile_correct b false
      (c.compile.length + 1) st s
    rw [hb] at hB
    refine Steps.trans (Correct.run []
      (c.compile ++ [.jmp (-(↑(b.compile false
        (↑c.compile.length + 1)).length +
        ↑c.compile.length))])
      (by simp [Command.compile]) (by simp) rfl hB) ?_
    refine Steps.trans (Correct.run
      (b.compile false (c.compile.length + 1))
      [.jmp (-(↑(b.compile false
        (↑c.compile.length + 1)).length +
        ↑c.compile.length))]
      (by simp [Command.compile]) (by simp) rfl
      (ih1 st)) ?_
    refine Steps.trans (Correct.one_at
      (b.compile false (c.compile.length + 1)
        ++ c.compile) []
      (.jmp (-(↑(b.compile false
        (↑c.compile.length + 1)).length +
        ↑c.compile.length)))
      (c' := ⟨0, st, s1⟩)
      (by simp [Command.compile]) (by simp; omega) ?_)
      (ih2 st)
    intro hf
    simp only [step, hf]
    simp [offset]
    omega
