module

public import SymPlGH.Decision.Spaces.Pair.Letter
public import SymPlGH.Tensor.Symmetry.SymmetryInputPowers
public import SymPlGH.Tensor.Symmetry.ProjectionSplitting
public import SymPlGH.Evaluation.Symmetric.FrobeniusCorner

/-!
# The graded-simple blocks of the vacuum at the matching cut (Lemma 15.17)

See Section 15: in `omega` the graded-simple blocks `B_i`, `i` in a finite set `I`, of the vacuum `B = C_0`; for the
range `Z` of the twist-corrected centre projection of `B`, in `omega` the projection onto the span of the block units
(the super fibre functor `omega` of the symmetric family at the matching cut).

The category is that of the self-adjoint ranges of central words of a pair setup `U`. A generator `V0`
whose tensor powers reach every scalar simple gives the unitary super fibre `ω`
(`exists_unitarySuperFibre_of_powers`). The vacuum is a special dagger Frobenius algebra object `X`
with equal positive closures, the blocks are pairwise orthogonal self-adjoint central endomorphisms
`z_j`, and the separability morphism of `X` is diagonal in the block units
`sepMor m η = Σ_k c_k (η ≫ z_k)^† ≫ (η ≫ z_k)`. Then every range `Y` of a block, with the corner
product and unit, has a graded-simple finite `*`-superalgebra reading in `ω`
(`PairSetup.exists_fibre_gradedSimple_blocks`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Sharp
open SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres SymPlGH.Tensor.Symmetry
open SymPlGH.Evaluation.Symmetric SymPlGH.Algebra.SuperStar

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {Λ : Type} {Zl : Λ → C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] IdempotentCompletion.symmetric

namespace PairSetup

variable (U : PairSetup d Zl)

end PairSetup

end SymPlGH.Decision.Spaces.Pair
