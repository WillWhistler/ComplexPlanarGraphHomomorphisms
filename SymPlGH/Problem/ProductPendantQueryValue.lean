module

public import SymPlGH.Problem.ProductPendantTemplate
public import SymPlGH.Problem.ProductPendantQuery
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryGauge

/-!
# Closed value of the rooted product reduction

Contract the private slots at the actual old colours. All vertices
of the input have the same scalar factor, including isolated ones.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ProductPendant.QueryMenus

open scoped Classical BigOperators

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {H : ProductRootResources P}
  (Z : Resources P R) (M : QueryMenus R H)

local notation "ProductPalette" => productOneTableResiduePalette P R H
local notation "ProductPresentation" => productOneTablePresentation P R H
local notation "scale" => ((q : P.field.K)^2)^M.width

end SymPlGH.TwoSorted.ProductPendant.QueryMenus
