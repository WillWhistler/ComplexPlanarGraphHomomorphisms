module

public import SymPlGH.Core.AffinePolynomialClosure

/-!
# Product collisions in a finite-generator Hadamard closure

Take the affine polynomial closure of all coordinatewise products of
nonnegative powers of a fixed finite family of binary tables. A target
point preserves every product equality that holds for each generator.
This is the algebraic collision invariant behind multi-label parallel
interpolation; it asserts no runtime basis selection or query program.
-/

@[expose] public section

noncomputable section
namespace SymPlGH

variable {I J K : Type} [Fintype J] [Field K]

/-- All coordinatewise monoid words in the finite generator family,
including the empty word. -/
def finiteHadamardPowers (generators : J → I → K) : Set (I → K) :=
  Set.range (fun powers : J → ℕ =>
    fun i => ∏ j : J, generators j i ^ powers j)

end SymPlGH
