module

public import SymPlGH.Problem.ProductPendantQueryValue
public import SymPlGH.Problem.TwoSorted.TwoSortedBalancedScalarFiniteQuery

/-!
# Costed recovery for the closed product-to-mark reduction

The transform is the singleton-mark macro writer. Recovery divides
its answer by a fixed power indexed by the declared vertex counts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ProductPendant

open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped Classical

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {H : ProductRootResources P}

local notation "ProductPalette" => productOneTableResiduePalette P R H
local notation "ProductPresentation" => productOneTablePresentation P R H
local notation "VBits" => valueBitEncoding P.field.toValueCodecPresentation

end SymPlGH.TwoSorted.ProductPendant
