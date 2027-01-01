module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedSourcePolynomial
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedTotalInstanceRow
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedInstanceSemanticWord

/-!
# Source-paid physical size of the unrestricted factor row

Every literal constraint, including nullary constraints and scopes
with repeated variable IDs, emits a physical code whose item count is
quartic in the complete public input length.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity

/-- Every factor of the repeated factor row has at most the repeated generator coefficient times
    the fourth power of one more than the source size items. -/
theorem FixedActualCSPRoutingResources.publicRepeatedFactorRow_itemCount_le
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L) :
    ∀ factor ∈ (R.publicRepeatedFactorRowProgram P
      signatureEncoding).run source,
      factor.val.2.itemCount ≤
        R.repeatedGeneratorCoefficient *
          ((publicRepeatedInstanceInputBitEncoding L).size source + 1) ^ 4 := by
  intro factor hfactor
  rw [R.publicRepeatedFactorRowProgram_run] at hfactor
  unfold FixedActualCSPRoutingResources.publicRepeatedFactorRow at hfactor
  obtain ⟨input, hinput, rfl⟩ := List.mem_map.mp hfactor
  have hcode := R.publicRepeatedTotalPlacedProgram_run
    P signatureEncoding input
  have hcount := R.publicRepeatedTotalPlaced_itemCount_le
    P signatureEncoding input
  rw [hcode] at hcount
  have hglobal := publicRepeatedInstanceCanonicalInputs_width_of_mem
    source input hinput
  rw [hglobal] at hcount
  have hgen := R.repeatedGeneratorBudget_le_sourceFourth
    source.val.variableCount input.val.val.1.scope.length
    ((publicRepeatedInstanceInputBitEncoding L).size source)
    (publicRepeated_global_width_le_source_size source)
    (publicRepeated_canonical_scope_length_le_source_size
      source input hinput)
  exact hcount.trans hgen

end SymPlGH.Bridge
