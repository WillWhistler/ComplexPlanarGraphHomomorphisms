module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveBuiltCompleteTable

/-!
# Fixed reset for the source-paid adaptive search

The capped fold needs a fixed payload for an overflow branch. An
empty checked CSP and its empty source-paid packet stack provide a
canonical payload for every fixed language. The exact-state cap
theorem ensures that this branch is not used on certified inputs.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The zero-variable, zero-constraint code is well formed over any
fixed weighted language. -/
def sourcePaidAdaptiveEmptyCheckedCSP
    {d : ℕ} {K : Type*} (L : WeightedLanguage K d) :
    CheckedRawCSP L :=
  ⟨{ variableCount := 0, constraints := [] },
    ⟨by intro item h; cases h⟩⟩

/-- Its empty packet stack is source paid, with no record budget to
check. -/
def sourcePaidAdaptiveEmptySource
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    SourcePaidPacketStackSource P L fallback operation :=
  ⟨(sourcePaidAdaptiveEmptyCheckedCSP L, []),
    sourcePaidOriginalMarginalPacketStack_nil P L fallback
      operation (sourcePaidAdaptiveEmptyCheckedCSP L)⟩

/-- A fixed, input-independent reset for the capped physical search.
It requires only a fixed domain colour, already supplied as
`fallback` by the evaluator interface. -/
def sourcePaidAdaptiveFixedReset
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    SourcePaidAdaptivePhysicalFullState P L fallback operation :=
  ((sourcePaidAdaptiveEmptySource P L fallback operation,
      ([], [])),
    ([], (([], []), [])))

end SymPlGH.Problem.CaiChen
