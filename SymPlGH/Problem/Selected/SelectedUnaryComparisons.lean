module

public import SymPlGH.Problem.Selected.SelectedUnaryForwardQuery
public import SymPlGH.Problem.Selected.SelectedUnaryClosedQuery
public import SymPlGH.Problem.Placed.PlacedUnaryOpenRead

/-!
# Invariance under the selected unary augmentation

Relabelling preserves original gadgets exactly. For the reverse
comparison the actual ordered substitution changes a tensor by a
nonzero scalar. The closed languages also have reciprocal costed
comparisons in their fixed exact coefficient encoding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.SelectedUnaryBank

open SymPlGH.Bridge
open PlanarHom.Complexity (FP)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (B : SelectedUnaryBank R) (roots : ProductRootResources B.seed.presentation)

local notation "Q" => PlacedUnaryPalette.presentation (PlacedUnaryPalette.product (SelectedUnaryBank.seed B) roots)
local notation "S" => PlacedUnaryPalette.residuePalette (PlacedUnaryPalette.product (SelectedUnaryBank.seed B) roots)
local notation "Bits" => valueBitEncoding P.field.toValueCodecPresentation

end SymPlGH.TwoSorted.SelectedUnaryBank
