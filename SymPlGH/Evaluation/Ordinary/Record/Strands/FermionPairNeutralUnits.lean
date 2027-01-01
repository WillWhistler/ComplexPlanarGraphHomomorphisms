module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreNeutralVecUnits

/-!
# The matrix units of the neutral fibre on the fibre over the pairs

See Lemma 17.16.

On the fibre over the pairs, graded by the exponent (`pairPar`), let `μ`, `η` be an associative unital Frobenius
product of a letter, as matrices. The multiplications by the fibre at `(a, a)` are closed under the adjoint
(`pair_hstar`, through the cup `μ† η`) and graded by the exponent (`pair_hgr`), so the fibre at every label is a finite
`*`-superalgebra (`gradedNeutralAlg`). When its graded blocks are numbered by one set, of the dimension `B²`, with the
parity trace `(Σ_i (-1)^{π_i})²`, and the counit at every label is a trace, there are matrix-unit vectors of the degrees
`π_p + π_q` (`pair_exists_neutralVecUnits`), and their left and right multiplications on the letter are matrix units
resolving the identity, of these degrees (`pair_neutral_matrixUnitActs`, `pair_neutral_grading`): the fields `hmActA`
and `hmPar` on `A`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.SuperStar SymPlGH.Algebra.Super
open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon (MatrixUnitActs)
open scoped Kronecker BigOperators

namespace RegularFermionFibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFermionFibre F J₀)

/-- The generated maps are even for the exponent grading of the fibre over the pairs. -/
theorem pair_hparMap {X Y : Word L} (f : F.homSpan X Y) (a b : J₀) :
    R.pairFibre.map f a b * gradingOp (R.pairPar X a b) = gradingOp (R.pairPar Y a b) * R.pairFibre.map f a b := by
  rw [R.gradingOp_pairPar, R.gradingOp_pairPar]
  exact R.fermionMap_even f a b

/-- The tensor structure of the fibre over the pairs adds the exponent degrees. -/
theorem pair_hparJ (X Y : Word L) (a c b : J₀) (x : R.pairFibre.Idx X a b → ℂ) (y : R.pairFibre.Idx Y b c → ℂ)
    (s t : ℂ) (hx : gradingOp (R.pairPar X a b) *ᵥ x = s • x) (hy : gradingOp (R.pairPar Y b c) *ᵥ y = t • y) :
    gradingOp (R.pairPar (.tensor X Y) a c) *ᵥ (R.pairFibre.J X Y a c *ᵥ relTensorVec b x y) =
      (s * t) • (R.pairFibre.J X Y a c *ᵥ relTensorVec b x y) := by
  rw [R.gradingOp_pairPar] at hx hy ⊢
  exact R.fermionJ_even X Y a c b x y s t hx hy

variable {N : Word L} {μ : F.homSpan (.tensor N N) N} {η : F.homSpan .empty N}
  (hμ : μ.1 * (μ.1 ⊗ₖ (1 : Mat F.dim N N)) =
    μ.1 * ((1 : Mat F.dim N N) ⊗ₖ μ.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)))
  (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))
  (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))
  (hfrob : μ.1ᴴ * μ.1 = ((1 : Mat F.dim N N) ⊗ₖ μ.1) *
    (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)) * (μ.1ᴴ ⊗ₖ (1 : Mat F.dim N N))))

end RegularFermionFibre

end SymPlGH.Evaluation.Ordinary
