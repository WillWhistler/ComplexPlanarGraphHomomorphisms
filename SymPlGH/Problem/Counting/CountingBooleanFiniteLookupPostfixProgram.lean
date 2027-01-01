module

public import SymPlGH.Problem.Counting.CountingBooleanPostfixDisjunction
public import SymPlGH.Problem.Counting.CountingBooleanExpressionFiniteLookup
public import SymPlGH.Complexity.Structured.FixedProgramList

/-!
# Physical postfix streams for fixed finite lookup tables

The finite control tables of a fixed verifier can be expanded at
construction time. Their numeric input wires may depend on the public
source dimensions; these are supplied by physical programs. The resulting
program prints the exact postfix stream of the typed finite lookup.
-/

@[expose] public section

namespace SymPlGH.Problem.BooleanExpression.FiniteLookupPostfixProgram

open SymPlGH.Complexity.Structured

abbrev CountingBooleanFiniteLookupPostfixProgram.N := natBitEncoding
open CountingBooleanFiniteLookupPostfixProgram
abbrev CountingBooleanFiniteLookupPostfixProgram.T := prodBitEncoding N N
abbrev CountingBooleanFiniteLookupPostfixProgram.L := listBitEncoding T

/-- A selected truth-table entry prints its physical input-wire token;
an unselected entry prints false. The selection is fixed when the
finite verifier table is constructed. -/
noncomputable def termProgram
    {Context : Type} {A B : Type*} [DecidableEq B]
    (contextEncoding : BitEncoding Context)
    (function : A → B) (target : B) (value : A)
    (wireProgram : A → Program Context ℕ contextEncoding N) :
    Program Context (List (ℕ × ℕ)) contextEncoding L :=
  if function value = target then
    (singletonFramedList T).comp
      ((constant contextEncoding N 2).fanout
        (wireProgram value))
  else constant contextEncoding L [(0, 0)]

/-- The term program writes the postfix tokens of a lookup term. -/
theorem termProgram_run
    {Context : Type} {A B : Type*} [DecidableEq B]
    (contextEncoding : BitEncoding Context)
    (function : A → B) (target : B) (value : A)
    (wireProgram : A → Program Context ℕ contextEncoding N)
    (context : Context) :
    (termProgram contextEncoding function target value
      wireProgram).run context =
      if function value = target then
        [(2, (wireProgram value).run context)]
      else [(0, 0)] := by
  by_cases h : function value = target <;>
    simp [termProgram, h]

/-- Physical printer for a fixed finite one-hot lookup table. Its
variable data is carried solely by the supplied wire programs. -/
noncomputable def program
    {Context : Type} {A B : Type*} [Fintype A] [DecidableEq B]
    (contextEncoding : BitEncoding Context)
    (function : A → B) (target : B)
    (wireProgram : A → Program Context ℕ contextEncoding N) :
    Program Context (List (ℕ × ℕ)) contextEncoding L :=
  PostfixDisjunction.program.comp
    (listFixedPrograms contextEncoding L
      ((Finset.univ : Finset A).toList.map
        (fun value => termProgram contextEncoding
          function target value wireProgram)))

/-- Exact printed tokens for the fixed table under a checked numeric
wire producer. No uniform enumeration of a variable-width type is used. -/
theorem program_finiteLookup
    {Context : Type} {A B : Type*} [Fintype A] [DecidableEq B]
    (contextEncoding : BitEncoding Context)
    (function : A → B) (target : B)
    (wireProgram : A → Program Context ℕ contextEncoding N)
    (inputs : Context → ℕ)
    (wire : ∀ context, A → Fin (inputs context))
    (hwire : ∀ value context,
      (wireProgram value).run context = (wire context value).val)
    (context : Context) :
    (program contextEncoding function target wireProgram).run context =
      (finiteLookup function target (wire context)).postfixTokens := by
  classical
  simp only [program, Program.comp_run,
    listFixedPrograms_run, List.map_map,
    PostfixDisjunction.program_run,
    finiteLookup, PostfixDisjunction.postfixTokens_bigOr]
  congr 1
  apply List.map_congr_left
  intro value _
  simp only [Function.comp_apply]
  rw [termProgram_run]
  by_cases h : function value = target <;>
    simp [finiteLookupTerm, h,
      BooleanExpression.postfixTokens, hwire value context]

/-- A selected row of a fixed two-input truth table emits two input
tokens and their conjunction. -/
noncomputable def pairTermProgram
    {Context : Type} {A B C : Type*} [DecidableEq C]
    (contextEncoding : BitEncoding Context)
    (function : A × B → C) (target : C) (pair : A × B)
    (firstWireProgram : A → Program Context ℕ contextEncoding N)
    (secondWireProgram : B → Program Context ℕ contextEncoding N) :
    Program Context (List (ℕ × ℕ)) contextEncoding L :=
  if function pair = target then
    listFixedPrograms contextEncoding T
      [((constant contextEncoding N 2).fanout
          (firstWireProgram pair.1)),
       ((constant contextEncoding N 2).fanout
          (secondWireProgram pair.2)),
       constant contextEncoding T (4, 0)]
  else constant contextEncoding L [(0, 0)]

/-- The pair term program writes the postfix tokens of a pair lookup term. -/
theorem pairTermProgram_run
    {Context : Type} {A B C : Type*} [DecidableEq C]
    (contextEncoding : BitEncoding Context)
    (function : A × B → C) (target : C) (pair : A × B)
    (firstWireProgram : A → Program Context ℕ contextEncoding N)
    (secondWireProgram : B → Program Context ℕ contextEncoding N)
    (context : Context) :
    (pairTermProgram contextEncoding function target pair
      firstWireProgram secondWireProgram).run context =
      if function pair = target then
        [(2, (firstWireProgram pair.1).run context),
         (2, (secondWireProgram pair.2).run context),
         (4, 0)]
      else [(0, 0)] := by
  by_cases h : function pair = target <;>
    simp [pairTermProgram, h]

/-- Physical postfix printer for a fixed lookup table on two
separately one-hot coded finite alphabets. -/
noncomputable def pairProgram
    {Context : Type} {A B C : Type*}
    [Fintype A] [Fintype B] [DecidableEq C]
    (contextEncoding : BitEncoding Context)
    (function : A × B → C) (target : C)
    (firstWireProgram : A → Program Context ℕ contextEncoding N)
    (secondWireProgram : B → Program Context ℕ contextEncoding N) :
    Program Context (List (ℕ × ℕ)) contextEncoding L :=
  PostfixDisjunction.program.comp
    (listFixedPrograms contextEncoding L
      ((Finset.univ : Finset (A × B)).toList.map
        (fun pair => pairTermProgram contextEncoding
          function target pair
          firstWireProgram secondWireProgram)))

end SymPlGH.Problem.BooleanExpression.FiniteLookupPostfixProgram
