module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedZeroFactorBudget
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedTotalPlacedProgram

/-!
# Uniform item budget for a repeated-scope public factor

The costed total factor printer chooses the nullary or positive route.
Both routes obey the same explicit bound in the source's global and
occurrence widths. In particular, the budget applies to the physical
code emitted by the machine, not only to an abstract operator matrix.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The placed operator of a repeated scope has at most the repeated generator budget of items for
    its width and scope length. -/
theorem FixedActualCSPRoutingResources.publicRepeatedTotalPlaced_itemCount_le
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (input : PublicRepeatedScopeInput L) :
    (((R.publicRepeatedTotalPlacedProgram P
      signatureEncoding).run input).val.2).itemCount ≤
      R.repeatedGeneratorBudget
        (input.val.val.2 + 1)
        input.val.val.1.scope.length := by
  by_cases hzero : input.val.val.1.firstScope.length = 0
  · rw [R.publicRepeatedTotalPlacedProgram_run_zero
      P signatureEncoding input hzero]
    exact R.publicRepeatedZeroPlaced_itemCount_le P
      signatureEncoding ⟨input, hzero⟩
  · have hpositive : 0 < input.val.val.1.firstScope.length :=
      Nat.pos_of_ne_zero hzero
    rw [R.publicRepeatedTotalPlacedProgram_run_positive
      P signatureEncoding input hpositive]
    exact R.publicRepeatedPositivePlaced_itemCount_le P
      signatureEncoding ⟨input, hpositive⟩

end SymPlGH.Bridge
