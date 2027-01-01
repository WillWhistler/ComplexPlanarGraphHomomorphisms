module

public import SymPlGH.Literature.CompactOpeningCompletedTensor
public import SymPlGH.Literature.CompactOpeningCompletedEnd
public import SymPlGH.Literature.CompactOpeningBounded
public import SymPlGH.Literature.CompactOpeningExpectState

/-!
# The maximal compact-opening completion

The coend bounds and faithful rows specialize the maximal norm.
The completed tensor and unit spectrum use the same category,
dagger and source inclusion as the algebraic opening.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory ComplexDagger

universe uS vS uC vC

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [BraidedCategory S]
  [Preadditive S] [Linear ℂ S] [RightRigidCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {dS : MonoidalDagger S} {d : MonoidalDagger C} {F : S ⥤ ModuleCat.{0} ℂ}
  [F.Braided] {J : S ⥤ Center C} [J.Braided]
variable (K : DaggerFibre dS d (centralImage J) F)

local notation "IC" => centralImage J

noncomputable local instance : MonoidalCategory (Opened (IC) F) := monoidalOpened J F
local instance : MonoidalPreadditive (Opened (IC) F) := monoidal_opened_preadditive J F
local instance : MonoidalLinear ℂ (Opened (IC) F) := monoidal_opened_linear J F

variable (passageUnitary : ∀ (A : S) (W : C), d.adjoint (centralPassage J A W).hom = (centralPassage J A W).inv)
  (sourceBounds : ∀ {X Y : C} (f : X ⟶ Y), ∃ r : ℝ, d.toComplexDagger.SquareBound f r)
  (fibrePositive : ∀ (A : S) (x : F.obj A), ∃ r : ℝ, 0 ≤ r ∧
      fibreCap (ε_ A (Aᘁ)) (K.vectors.conjugate A x) x = (r : ℂ))
  (rows : ∀ X : Opened (centralImage J) F, K.daggerOpened.RowState X)

/-- The maximal norm on the coend arrows, with the faithful rows
available from `expectRowState`. -/
noncomputable def maximalOpeningNorm : CStarNorm K.daggerOpened :=
  maximalCStarNorm K.daggerOpened (fun f => exists_openedSquareBound K passageUnitary sourceBounds fibrePositive f) rows

/-- The maximal norm admits the completed tensor on the same objects. -/
theorem maximalOpeningNorm_tensorContractive :
    (maximalOpeningNorm K passageUnitary sourceBounds fibrePositive rows).TensorContractive :=
  maximalCStarNorm_tensorContractive (daggerMonoidalOpened K passageUnitary)
    (fun f => exists_openedSquareBound K passageUnitary sourceBounds fibrePositive f) rows

/-- The algebraic opening embeds faithfully and strongly monoidally in its maximal completion. -/
@[instance_reducible]
noncomputable def maximalOpeningCompletionInclusion :
    let N := maximalOpeningNorm K passageUnitary sourceBounds fibrePositive rows
    letI := N.monoidalCompleted (maximalOpeningNorm_tensorContractive K passageUnitary sourceBounds fibrePositive rows)
    N.toCompleted.Monoidal :=
  let N := maximalOpeningNorm K passageUnitary sourceBounds fibrePositive rows
  N.monoidalToCompleted (maximalOpeningNorm_tensorContractive K passageUnitary sourceBounds fibrePositive rows)

variable (N : CStarNorm K.daggerOpened)

local notation "U" => 𝟙_ (Opened (IC) F)

/-- The unit algebra of the completed opening is a commutative C⋆-algebra. -/
@[instance_reducible]
noncomputable def openingUnitCStarAlgebra : CommCStarAlgebra (N.CompletedEnd U) :=
  N.completedEndCommCStarAlgebra U (fun f g => unit_comp_comm J F f g)

end SymPlGH.CompactOpening
