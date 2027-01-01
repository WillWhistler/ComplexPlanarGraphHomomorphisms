module

public import SymPlGH.Reduction.OracleTM2ConfigurationSize

/-!
# Query safety on every answer history

A promised oracle reduction guarantees query validity during its actual
execution. A total adaptive next-round function also receives arbitrary
well-typed histories. This interface states the additional property needed
to return a promised query from every such history.
-/

@[expose] public section

namespace PlanarHom.Complexity.OracleTM2

open PlanarHom.Complexity

/-- Every request produced by bounded replay of arbitrary answer words is
in the oracle promise. This is an explicit resource hypothesis; a promise
for the actual run alone does not imply it. -/
def UniformQueryPromise
    (m : OracleTM2) (P : PromiseProblem)
    (fuel : Bits → ℕ) : Prop :=
  ∀ (input : Bits) (answers : List Bits)
    (cfg : m.Cfg) (query : Bits)
    (before : m.Cfg) (next : m.core.tm.Λ),
    m.replayAnswers (fuel input) (m.initial input) answers = some cfg →
    m.queryAtFuel (fuel input) cfg = some (query, before, next) →
    P.valid query

/-- The untyped raw request computed by replay and one further scan. -/
def rawNextQuery (m : OracleTM2) (fuel : Bits → ℕ)
    (input : Bits) (answers : List Bits) : Option Bits :=
  (m.replayAnswers (fuel input) (m.initial input) answers).bind fun cfg =>
    (m.queryAtFuel (fuel input) cfg).map Prod.fst

end PlanarHom.Complexity.OracleTM2
