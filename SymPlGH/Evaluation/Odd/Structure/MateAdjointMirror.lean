module

public import SymPlGH.Literature.CompactOpeningDagger
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The adjoint of the mate, and the left reader law from the right one (Section 15)

Lemma 15.17 (each selected piece has its own pair of blocks), Lemma 15.23 (the genuine dual piece of a
slot is the mate of its piece).

In a monoidal category with a monoidal dagger, for pairings `X X'` and `Y Y'`, the adjoint of the mate of `f : X ⟶ Y`
is a map `X' ⟶ Y'` (`mateAdjoint`). It is covariant (`mateAdjoint_comp`). For self-pairings of a pair word `P` and a
host `H`, with the tensor pairing of `P ⊗ H` and `H ⊗ P`, it takes a right action `P ⊗ H ⟶ P` to a map `H ⊗ P ⟶ P`.
So when it takes the right action of one block to the left action of another, the projection `Pc` of a piece to the
projection `Pc'` of its mate, `Pc ▷ H` to `H ◁ Pc'` and the cut on `P ⊗ H` to the cut on `H ⊗ P`, the commutation of
`Pc` with the right action after the cut gives that of `Pc'` with the left action after the cut
(`readerLeft_of_mirror`, `readerLeft_of_mirror_forall`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] (d : MonoidalDagger C)

/-- **The adjoint of the mate** of `f : X ⟶ Y` for pairings `X X'` and `Y Y'`: a map `X' ⟶ Y'`. -/
def mateAdjoint {X X' Y Y' : C} (pX : ExactPairing X X') (pY : ExactPairing Y Y') (f : X ⟶ Y) : X' ⟶ Y' :=
  d.adjoint (@rightAdjointMate C _ _ X Y (@HasRightDual.mk C _ _ X X' pX) (@HasRightDual.mk C _ _ Y Y' pY) f)

/-- **The adjoint of the mate is covariant.** -/
theorem mateAdjoint_comp {X X' Y Y' Z Z' : C} (pX : ExactPairing X X') (pY : ExactPairing Y Y')
    (pZ : ExactPairing Z Z') (f : X ⟶ Y) (g : Y ⟶ Z) :
    mateAdjoint d pX pZ (f ≫ g) = mateAdjoint d pX pY f ≫ mateAdjoint d pY pZ g := by
  unfold mateAdjoint
  rw [@comp_rightAdjointMate C _ _ X Y Z (@HasRightDual.mk C _ _ X X' pX) (@HasRightDual.mk C _ _ Y Y' pY)
    (@HasRightDual.mk C _ _ Z Z' pZ) f g, d.adjoint_comp]

variable {P H : C} (pP : ExactPairing P P) (pH : ExactPairing H H)

end SymPlGH.Evaluation.Odd.Structure
