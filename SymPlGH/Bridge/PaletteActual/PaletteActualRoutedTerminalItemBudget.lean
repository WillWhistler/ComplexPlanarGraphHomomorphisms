module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctFactorBudget
public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedTerminalProgram

/-!
# Structural item budget for the actual terminal sandwich

The terminal permutation client glues a direct fixed crossing route,
the supplied current gadget, and a fixed reciprocal route. Its item
count is bounded by the two checked route budgets plus the actual
input item count. No diagonal or matrix hypothesis is needed.
-/

@[expose] public section

namespace SymPlGH.Bridge


open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

/-- A terminal table at the current positive cable width adds at
most the two fixed-resource permutation-route item budgets. -/
theorem FixedActualCSPRoutingResources.routedTerminalTableProgram_itemCount_le
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (n : ℕ)
    (permutation : Equiv.Perm (Fin (n + 1)))
    (current : ActualPaletteFixedWidthOperator palette (n + 1)) :
    (((R.routedTerminalTableProgram signatureEncoding).run
      (current.asAnyWidth,
        ⟨n, (permutation : Fin (n + 1) → Fin (n + 1))⟩)).val.2).itemCount ≤
      actualTableRouteItemBound (n + 1) R.crossing.val.itemCount +
      current.val.itemCount +
      actualTableRouteItemBound (n + 1)
        R.inverseCrossing.val.itemCount := by
  let table : FinitePermutationTable :=
    ⟨n, (permutation : Fin (n + 1) → Fin (n + 1))⟩
  obtain ⟨route, hroute, hrouteCount⟩ :=
    actualPermutationTableDirectProgram_itemCount
      palette signatureEncoding n R.crossing.val.itemCount
      permutation R.crossing.val R.crossing.property le_rfl
  obtain ⟨inverse, hinverse, hinverseCount⟩ :=
    actualPermutationTableInverseWriter_itemCount
      palette signatureEncoding n R.inverseCrossing.val.itemCount
      permutation R.inverseCrossing.val
      R.inverseCrossing.property le_rfl
  have hrouteCode :
      ((actualPermutationTableDirectProgram palette
        signatureEncoding).run
          (((table, n + 1), R.crossing.asAnyWidth),
            R.crossing.val.itemCount)).2 = route.asAnyWidth :=
    congrArg Prod.snd hroute
  have hinverseCode :
      ((actualPermutationTableInverseWriter palette
        signatureEncoding R.inverseCrossing
        R.inverseCrossing.val.itemCount).run
          (table, n + 1)).2 = inverse.asAnyWidth :=
    congrArg Prod.snd hinverse
  have hcount :=
    actualPermutationTableDiagonalSandwichProgram_itemCount_le
      palette signatureEncoding (n + 1)
      (((table, n + 1), R.crossing.asAnyWidth),
        R.crossing.val.itemCount)
      route current inverse hrouteCode
  rw [R.routedTerminalTableProgram_run,
    R.routedLastPairSandwichProgram_run]
  rw [show current.asAnyWidth.val.1 = n + 1 from rfl,
    hinverseCode]
  have hrouteBound : route.val.itemCount ≤
      actualTableRouteItemBound (n + 1)
        R.crossing.val.itemCount := by
    simpa only [actualTableRouteItemBound,
      show n + 1 - 1 = n by omega]
      using hrouteCount
  have hinverseBound : inverse.val.itemCount ≤
      actualTableRouteItemBound (n + 1)
        R.inverseCrossing.val.itemCount := by
    simpa only [actualTableRouteItemBound,
      show n + 1 - 1 = n by omega]
      using hinverseCount
  calc
    _ ≤ route.val.itemCount + current.val.itemCount +
        inverse.val.itemCount := hcount
    _ ≤ actualTableRouteItemBound (n + 1)
          R.crossing.val.itemCount + current.val.itemCount +
          actualTableRouteItemBound (n + 1)
            R.inverseCrossing.val.itemCount := by omega

end SymPlGH.Bridge
