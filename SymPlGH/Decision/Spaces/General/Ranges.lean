module

public import SymPlGH.Evaluation.Symmetric.Rigid
public import SymPlGH.Evaluation.Symmetric.Ranges
public import SymPlGH.Decision.Spaces.Completion

/-!
# Sums and ranges of the generated maps of an alphabet with flips and letter duals

Section 43 (sums and ranges, the completion is rigid) and Lemma 43.1 (the category of
generated maps closed under ranges), for any alphabet whose letter swaps are generated
(`HasLetterFlips`) and whose letters have native duals (`LetterDuals`), bundled as a
`RangeAlphabet`. The objects of `Ranges A` are the words with a generated self-adjoint idempotent;
the morphisms are the generated maps between the ranges. It is a symmetric, right rigid, monoidal
dagger category, and the coordinate reading restricted to the ranges (`fibre`) is a faithful,
linear, braided monoidal functor. For `A.F = ordinary n G t` this is `Comp n G t`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.General

open CategoryTheory MonoidalCategory Idempotents ComplexDagger
open scoped Matrix Kronecker TensorProduct
open OrderedCoordinateMatrix Word

/-- An alphabet whose letter swaps are generated and whose letters have native duals. -/
structure RangeAlphabet (L : Type) where
  F : Alphabet L
  flips : F.HasLetterFlips
  duals : LetterDuals F

variable {L : Type} (A : RangeAlphabet L)

instance : SymmetricCategory (Obj A.F) := Obj.symmetric A.flips

instance : RightRigidCategory (Obj A.F) := Obj.rigidOfLetterDuals A.duals

instance : Linear ℂ (Karoubi (Obj A.F)) := karoubiLinear ℂ

instance : MonoidalCategory (Karoubi (Obj A.F)) := IdempotentCompletion.monoidal

instance : SymmetricCategory (Karoubi (Obj A.F)) := IdempotentCompletion.symmetric

instance : RightRigidCategory (Karoubi (Obj A.F)) := IdempotentCompletion.rightRigid

instance : MonoidalPreadditive (Karoubi (Obj A.F)) := CompactOpening.karoubi_monoidal_preadditive

instance : MonoidalLinear ℂ (Karoubi (Obj A.F)) := CompactOpening.karoubi_monoidal_linear

/-- The property `projectionProperty (Obj.complexDagger A.F)` contains the unit and is closed under
    the tensor product. -/
instance rangeMonoidal : (projectionProperty (Obj.complexDagger A.F)).IsMonoidal :=
  DaggerKaroubi.projection_monoidal (Obj.monoidalDagger A.F)

/-- **Ranges of the generated maps**: words with a generated self-adjoint idempotent. -/
abbrev Ranges := DaggerKaroubi (Obj.complexDagger A.F)

/-- The dual of a range satisfying the projection property satisfies it. -/
theorem range_dual (X : Karoubi (Obj A.F)) (h : projectionProperty (Obj.complexDagger A.F) X) :
    projectionProperty (Obj.complexDagger A.F) (Xᘁ) := by
  change Obj.adjoint ((X.p)ᘁ) = (X.p)ᘁ
  rw [Obj.adjoint_letterMate A.duals]
  exact congrArg (fun q : X.X ⟶ X.X => qᘁ) h

instance : RightRigidCategory (Ranges A) := fullRightRigid _ (range_dual A)

/-- The monoidal dagger of the ranges. -/
abbrev rangeDagger : MonoidalDagger (Ranges A) :=
  DaggerKaroubi.monoidalDagger (Obj.monoidalDagger A.F)

instance : (Obj.coordinateFibre A.F).Braided := Obj.coordinateBraided A.flips

instance : (physicalCornerRealization (Obj.coordinateFibre A.F)).Monoidal :=
  physicalCornerRealizationMonoidal _

instance : (physicalCornerRealization (Obj.coordinateFibre A.F)).Braided :=
  physicalCornerRealizationBraided _

instance : (physicalCornerRealization (Obj.coordinateFibre A.F)).Linear ℂ :=
  physicalCornerRealization_linear _

/-- **The coordinate fibre on ranges.** -/
abbrev fibre : Ranges A ⥤ ModuleCat.{0} ℂ :=
  (projectionProperty (Obj.complexDagger A.F)).ι ⋙
    physicalCornerRealization (Obj.coordinateFibre A.F)

example : (fibre A).Braided := inferInstance
example : (fibre A).Faithful := inferInstance
example : (fibre A).Additive := inferInstance
example : (fibre A).Linear ℂ := inferInstance
example : SymmetricCategory (Ranges A) := inferInstance
example : MonoidalLinear ℂ (Ranges A) := inferInstance

end SymPlGH.Decision.Spaces.General
