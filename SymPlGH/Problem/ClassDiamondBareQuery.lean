module

public import SymPlGH.Problem.Native.NativeColumnBareRestriction
public import SymPlGH.Problem.PhysicalClassDiamondQuery
public import SymPlGH.Problem.ClassDiamondValue
public import SymPlGH.Problem.ClassDiamondFactorization
public import SymPlGH.Problem.ClassDiamondAgreement
public import SymPlGH.Problem.NonnegativeConstantDiagonalForm
public import SymPlGH.Problem.RealizedWeightedPublicClass
public import SymPlGH.Problem.Twin.TwinSplitGramCertificate
public import SymPlGH.Problem.Ising.IsingTwinClassFiniteQuery
public import SymPlGH.Problem.Source.SourceMixedPublicFiniteQuery
public import SymPlGH.Problem.Public.PublicFiniteQueryDescent
public import Mathlib.Algebra.Algebra.Hom.Rat
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedEmptyFiniteQuery

/-!
# Paying a class diamond from its bare block

The four cross arms and the powered-column chord use only original
block edges. Their private field rows are empty. A paid bare block
therefore suffices to pay its class diamond through the unit-order
residue presentation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Complexity (numberFieldEncoding)
open SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical Matrix

private abbrev fieldBits {q r : ℕ} (P : Presentation r q) :=
  (numberFieldEncoding P.field.planarHomBasis).toFinEncoding

/-- A powered table whose columns are proportional within each
class and orthogonal across classes. -/
structure PoweredColumnClasses {L R : Type} [Fintype L]
    (H : Matrix L R ℂ) (power : ℕ) (W : Type) where
  classOf : R → W
  proportional : ∀ x y, classOf x = classOf y →
    ∃ u : ℂ, u ∈ unitary ℂ ∧ ∀ i, H i y ^ power = u * H i x ^ power
  orthogonal : ∀ x y, classOf x ≠ classOf y → poweredColumnPairing H power x y = 0

end SymPlGH.TwoSorted
