module

public import SymPlGH.Problem.NeutralCodeMapBank

/-!
# Exact closed pairings of marked ordinary states

The native conjugate labels and the shared neutral seam give
the exact Hermitian pairing in the coefficient field. A
supported chart removes the ambient colour sum by its
isometry. Only the two scales of the original placements enter
the value.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FramedProductData

open Matrix
open scoped Classical BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  (D : FramedProductData P R) {word : Fin n → Bool} {K : Type} [Field K]
  (coefficients : D.presentation.field.K →+* K) (embed : K →+* ℂ) (conjugate : K →+* K)
  (reads : ∀ z, embed (coefficients z) = D.presentation.field.complexEmbedding z)
  (compatible : ∀ z, embed (conjugate z) = star (embed z))

local notation "PlacedState[" bank "," row "]" =>
  MarkedRectangularOperator bank Fin.elim0 row Fin.elim0 (fun _ => 0)
local notation "PlacedScalar[" bank "]" =>
  MarkedRectangularOperator bank Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0

end SymPlGH.TwoSorted.FramedProductData
