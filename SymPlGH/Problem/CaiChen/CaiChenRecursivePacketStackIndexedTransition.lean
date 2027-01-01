module

public import SymPlGH.Problem.CaiChen.CaiChenRecursivePacketStackAppend
public import SymPlGH.Problem.CaiChenSource.CaiChenSourceBuiltPacketRecordExactRows
/-!
# Source-paid indexed packet-stack transition

A retained split at suffix `s` prints a lower source at suffix
`s+1`. Thus a stack of length `s+1` can append the lower record
at its next index. The transition preserves validity and the
original-CSP byte invariant under the physical descent resources.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Inductive packet validity and the uniform original-CSP record
budget, together with the physical depth restriction. -/
def IsSourcePaidOriginalMarginalPacketStack
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L) : Prop :=
  IsValidOriginalMarginalPacketStack P L fallback operation
    input stack ∧
  stack.length ≤ input.val.variableCount ∧
  ∀ record ∈ stack,
    (originalMarginalPacketRecordEncoding P L).size
      record ≤ completedPacketRecordSourceBudget P L
        ((checkedRawCSPBitEncoding L).size input)

/-- The empty packet stack is a source-paid original-marginal packet stack for every checked input. -/
theorem sourcePaidOriginalMarginalPacketStack_nil
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (input : CheckedRawCSP L) :
    IsSourcePaidOriginalMarginalPacketStack P L fallback
      operation input [] := by
  refine ⟨.nil, by simp, ?_⟩
  intro record hmem
  simp at hmem

end SymPlGH.Problem.CaiChen
