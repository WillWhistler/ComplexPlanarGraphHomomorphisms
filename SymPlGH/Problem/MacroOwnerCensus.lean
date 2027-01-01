module

public import SymPlGH.Problem.Checkerboard.CheckerboardMacroPlacement
public import SymPlGH.Problem.Numbered.NumberedOwnerRecipeInstall

/-!
# The active coefficient owners in the written macro drawing
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

/-- Each live coefficient key occurs at exactly one written site.
The numerical roster lists those keys once at their own directory addresses. -/
structure CheckerboardMacroPlacement.ActiveOwnerCensus (layout : CheckerboardMacroPlacement)
    (owners : NumberedFoldedReplayOwners) : Prop where
  nodup : owners.2.Nodup
  bounded : ∀ key ∈ owners.2, key < owners.1.1.2.length
  atSite : ∀ key, key ∈ owners.2 ↔ ∃ site, layout.ownerKeyAt site = some key
  once : ∀ {key i j}, layout.ownerKeyAt i = some key → layout.ownerKeyAt j = some key → i = j

/-- Every printed owner key lies below the owner count. -/
theorem CheckerboardMacroPlacement.ownerKeyAt_lt {layout : CheckerboardMacroPlacement} {site key : ℕ}
    (printed : layout.ownerKeyAt site = some key) : site < layout.1.length := by
  by_contra outside
  rw [CheckerboardMacroPlacement.ownerKeyAt,List.getElem?_eq_none (Nat.le_of_not_gt outside)] at printed
  simp only [Option.join_none,Option.bind_none,reduceCtorEq] at printed

namespace CheckerboardMacroPlacement.ActiveOwnerCensus

end CheckerboardMacroPlacement.ActiveOwnerCensus

end SymPlGH.Record
