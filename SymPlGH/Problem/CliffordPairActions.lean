module

public import SymPlGH.Problem.CliffordWordActions

/-!
# Adjacent flips in the Clifford word basis

At a consecutive pair the two prefix signs cancel. At the closing pair
of a four-port contour their product is the total parity sign.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open PlanarHom.Boolean (Cube)
open SymPlGH.Core
open scoped Classical BigOperators Matrix

variable {K : Type} [CommRing K] {n : ℕ}

/-- Flip at the two specified positions, in the given order. -/
def pairFlip (i j : Fin n) (s : Cube n) : Cube n :=
  PlanarHom.Boolean.flip (PlanarHom.Boolean.flip s i) j

/-- The unsigned operator induced by a two-position translation. -/
def pairFlipMatrix (i j : Fin n) : Matrix (Cube n) (Cube n) K :=
  signedPermutationMatrix (pairFlip i j) 1

/-- The pair flip matrix acts by flipping the pair of coordinates. -/
@[simp] theorem pairFlipMatrix_mulVec (i j : Fin n) (u : Cube n → K) (s : Cube n) :
    (pairFlipMatrix i j *ᵥ u) s = u (pairFlip i j s) := by
  rw [pairFlipMatrix, signedPermutationMatrix_mulVec]
  simp

end SymPlGH.SheetSelector
