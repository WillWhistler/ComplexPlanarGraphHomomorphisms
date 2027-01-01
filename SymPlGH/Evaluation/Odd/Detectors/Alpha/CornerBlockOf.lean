module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairClosure
public import SymPlGH.Evaluation.Odd.Structure.CornerBlockData

/-!
# The corner data of an algebra of the self-adjoint ranges of `Tc` at a simple-unit corner (Lemma 15.17)

Lemma 15.17 (the diagonal ideals give a block of dimension one, so every block has dimension one: `J` is even
and commutative in `omega`, hence braided commutative) and Section 15.

`detectorCornerBlockData`: for an algebra `B` of the self-adjoint ranges of `Tc` with central structure maps and
equal closures of its cup, its compression to a simple-unit corner, with a unitary super fibre of the pair setup of the
corner, the finitely many power rays of its diagram `G` and a nonzero central idempotent point with a braided
commutative ideal, is a `CornerBlockData`; its unit has the standard norm by `detector_cornerAlgebra_unitNorm`.
So the algebra of the corner is braided commutative (`CornerBlockData.braided_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory Idempotents SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair
  SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal IdempotentCompletion.symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {Ξ : Type} {Xs : Ξ → DetectorPassage d} {gens : Set (NaturalCat Xs)}

open SymPlGH.Evaluation.Frames

end SymPlGH.Evaluation.Odd.Detectors.Alpha
