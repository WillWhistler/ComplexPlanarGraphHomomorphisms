module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPlacedFactorItemCount
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicDistinctScalarRow

/-!
# Uniform structural budget for a bare distinct-scope CSP factor

One fixed actual seed is padded, conjugated by a direct weighted route,
and conjugated back by a projective reciprocal route.  This file
composes the checked item-count inequalities for those three pieces.
No bound is inferred from the binary encoding of a circle count.
-/

@[expose] public section

namespace SymPlGH.Bridge


open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity

variable {F : Type} [Field F] {d : ℕ}

/-- A compact named bound for a permutation route on a cable of width
`width`, using one fixed local crossing with `localBudget` items. -/
def actualTableRouteItemBound (width localBudget : ℕ) : ℕ :=
  4 * width +
    (width * (2 * (width - 1) + 1)) *
      (4 * width + localBudget)

/-- The finite seed palette has one fixed maximum structural size. -/
noncomputable def FixedActualCSPRoutingResources.seedItemBudget
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L) : ℕ :=
  Finset.univ.sup fun label : Fin L.signatureCount =>
    (R.seed.seed label).val.itemCount

/-- The item count of a seed is bounded by the budget. -/
theorem FixedActualCSPRoutingResources.seed_itemCount_le_budget
    {palette : Palette F d} {L : WeightedLanguage F d}
    (R : FixedActualCSPRoutingResources palette L)
    (label : Fin L.signatureCount) :
    (R.seed.seed label).val.itemCount ≤ R.seedItemBudget := by
  change (R.seed.seed label).val.itemCount ≤
    Finset.univ.sup (fun label : Fin L.signatureCount =>
      (R.seed.seed label).val.itemCount)
  exact Finset.le_sup
    (f := fun label : Fin L.signatureCount =>
      (R.seed.seed label).val.itemCount)
    (Finset.mem_univ label)

end SymPlGH.Bridge
