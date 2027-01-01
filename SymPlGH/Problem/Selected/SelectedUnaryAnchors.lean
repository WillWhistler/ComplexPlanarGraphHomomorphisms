module

public import SymPlGH.Problem.Selected.SelectedUnaryOperators
public import SymPlGH.Problem.Native.NativeUniformCodeModel
public import SymPlGH.Problem.Native.NativeProbePlacement

/-!
# Preserve the native anchored family and its chosen code

The inverse substitution multiplies every placed table by one
nonzero field element. This multiplier is absorbed by the
normalization. The code and probe on the original exact chart can
therefore be used unchanged in the augmented palette.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Matrix Classical

variable {l r a b n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {u : Fin a → Bool} {v : Fin b → Bool} {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}

namespace PlacedUnaryPalette

end PlacedUnaryPalette

namespace SelectedUnaryBank

variable (B : SelectedUnaryBank R) (roots : ProductRootResources B.seed.presentation)

local notation "Augmented" => PlacedUnaryPalette.product (SelectedUnaryBank.seed B) roots
local notation "Q" => PlacedUnaryPalette.presentation Augmented
local notation "S" => PlacedUnaryPalette.residuePalette Augmented

end SelectedUnaryBank
end SymPlGH.TwoSorted
