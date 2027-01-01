module

public import SymPlGH.Problem.Flat.FlatPowerGramSaturation
public import SymPlGH.Problem.NumberFieldRoots
public import SymPlGH.Core.Finite.FiniteHadamardPowers

/-!
# Binary finite type from flat Grams and torsion unaries

The unary conditions describe row and column contractions of the
table, its powers, and the two nonnegative Gram constructions. Flat
Grams then give torsion ratios for all nonzero binary entries. A
fixed number field makes the projective frame of such binaries finite.
-/

@[expose] public section

namespace SymPlGH

open scoped Classical Matrix

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- All ratios between nonzero entries have finite multiplicative order. -/
def HasTorsionRatios {I K : Type*} [Field K] (f : I → K) : Prop :=
  ∀ i j, f i ≠ 0 → f j ≠ 0 → IsOfFinOrder (f i / f j)

/-- The unary contractions used in binary rigidity. -/
structure BinaryPowerUnaryTorsion (B : Matrix X Y ℂ) : Prop where
  rowMass : HasTorsionRatios (fun i => ∑ j, binaryModulusSquare B i j)
  colMass : HasTorsionRatios (fun j => ∑ i, binaryModulusSquare B i j)
  squaredRowMass : HasTorsionRatios (fun i => ∑ j, binaryModulusSquare B i j ^ 2)
  powerGramMass (n : ℕ) (positive : 0 < n) :
    HasTorsionRatios (fun i => ∑ j, binaryPoweredGramSquare B n i j)
  powerRows (n : ℕ) (positive : 0 < n) : HasTorsionRatios (fun i => ∑ j, B i j ^ n)
  powerCols (n : ℕ) (positive : 0 < n) : HasTorsionRatios (fun j => ∑ i, B i j ^ n)

end SymPlGH
