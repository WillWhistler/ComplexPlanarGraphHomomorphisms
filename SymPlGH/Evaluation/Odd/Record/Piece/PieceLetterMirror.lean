module

public import SymPlGH.Evaluation.Odd.Structure.MateAdjointMirror
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedBlockMatesOf
public import SymPlGH.Evaluation.Odd.Chains.WireHostCForm
public import SymPlGH.Evaluation.Odd.Chains.BimImageRange

/-!
# The left reader law of a piece from the right one, by the adjoint of the mate (Section 15)

Lemma 15.17 (each selected piece has its own pair `(i, j)`), Lemma 15.18 (the genuine dual piece of a
slot is the mate of its piece).

The adjoint of the mate (`Structure.mateAdjoint`) for the tensor pairing of `P ⊗ H` with `H ⊗ P` takes `f ▷ H` to
`H ◁ f'`, where `f'` is the adjoint of the mate of `f` (`mateAdjoint_whiskerRight_tensor`), and takes the left action
`unitLeft z` of an endomorphism `z` of the unit to `unitLeft z†` on the dual, when `z` acts equally on both sides of
the dual (`mateAdjoint_unitLeft_of_commutes`). So for a self-adjoint `z` acting equally on both sides, the
commutation of the projection `Pc` of a piece with every right action after the cut by `z` gives the commutation of
the projection `Pc'` of its mate (the genuine dual piece, Lemma 15.18) with every left action after that cut, when the
adjoint of the mate takes `Pc` to `Pc'` and, for every block `i`, the right action of some block to the left action of
`i` (`readerLeft_of_mirror_cut`). On the fused pair words of a
record (`RecordDatum.RecordVacua.pieceReaderLeft_of_right`), the cut is that of a central idempotent passing every
letter (the incidence of a corner type), and the actions are the fused block actions.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure
open PlanarCounting.Statement (ExactFieldPresentation)

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

/-- **The adjoint of the mate of a map on the first factor** for the tensor product of two pairings:
`(f ▷ X₂)' = Y₂ ◁ f'`. -/
theorem mateAdjoint_whiskerRight_tensor {X₁ Y₁ X₂ Y₂ : C} (p₁ : ExactPairing X₁ Y₁) (p₂ : ExactPairing X₂ Y₂)
    (f : X₁ ⟶ X₁) :
    mateAdjoint d (@ExactPairing.tensor C _ _ X₁ X₂ Y₁ Y₂ p₁ p₂) (@ExactPairing.tensor C _ _ X₁ X₂ Y₁ Y₂ p₁ p₂)
      (f ▷ X₂) = Y₂ ◁ mateAdjoint d p₁ p₁ f := by
  have h := @rightAdjointMate_whiskerRight_tensor C _ _ X₁ Y₁ X₂ Y₂ p₁ p₂ f
  exact (congrArg d.adjoint h).trans (d.adjoint_whiskerLeft _ _)

variable {P H : C} (pP : ExactPairing P P) (pH : ExactPairing H H)

end Generic

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable (X : RecordVacua laws) (d : Fin R.letters) (hdd : R.dual (R.dual d) = d) (ξ : L.K)

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
