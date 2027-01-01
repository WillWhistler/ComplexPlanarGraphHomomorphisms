module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicRepeatedStructuredReduction

/-!
# Exact positive-width answer-list equation

This small intermediate theorem keeps the complete query and recovery
program definitions opaque when the zero-width and positive-width
public branches are later joined.
-/

@[expose] public section

namespace SymPlGH.Bridge

set_option maxRecDepth 4096

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Reduction.Exact

/-- The reduction for positive repeated instances is exact. -/
theorem FixedActualCSPRoutingResources.publicRepeatedPositiveReduction_exact
    {d : ℕ} (P : Presentation d)
    {L : WeightedLanguage P.K d}
    (R : FixedActualCSPRoutingResources P.palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature P.K d arity))
    (source : PublicRepeatedInstanceInput L) :
    (R.publicRepeatedAnswerListRecoveryProgram P signatureEncoding).run
      (source,
        ((R.publicRepeatedQueryListProgram P signatureEncoding).run
          source).map (planarHolantTarget P)) =
      (source.val.denoteWeighted L
        source.property.2).partitionFunction := by
  rw [R.publicRepeatedQueryListProgram_run,
    List.map_cons, List.map_nil,
    R.publicRepeatedAnswerListRecoveryProgram_run]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  exact R.publicRepeatedOfficialRecovery_exact P signatureEncoding source

end SymPlGH.Bridge
