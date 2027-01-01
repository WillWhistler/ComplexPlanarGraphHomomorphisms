module

public import SymPlGH.Evaluation.Symmetric.Extension
public import SymPlGH.Evaluation.Symmetric.CodeOpening
public import SymPlGH.Literature.CompactOpeningFunctorMonoidal
public import SymPlGH.Tensor.Opening.NullQuotient

/-!
# The first opening inside the ambient with the extras

See Section 17. The code
sectors are central in the ranges with the extras: an extension of the first opening
(`CodeOpeningData.Extension`) is a braided central functor into those ranges whose image is the
inclusion of the image of the code category, with the half-braidings carried along, and its
conjugate fibre with unitary comparisons. The extended opening `Opened₂` receives the first opening
(`mapO`, the change of ambient), compatibly with the daggers. A component datum fixes a unit
character of the extended opening; the null quotient at it is the component with the extras
(`Component₂`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin)

attribute [local instance] openedMonoidal

/-- **An extension of the first opening by extras**: the code sectors are central in the ranges
with the extras, through the inclusion of the ranges, with unitary passages and a conjugate fibre,
and the change of ambient preserves the daggers. -/
structure Extension where
  E : Word Unit → Word Unit → Type
  t : ∀ {X Y : Word Unit}, E X Y → Word.Mat F₁.dim X Y
  J' : K.S ⥤ Center (ExtRanges (extendAlphabet F₁ E t))
  [J'_braided : J'.Braided]
  τ : centralImage J' ≅ centralImage K.J ⋙ rangeInclusion E t Φ
  [τ_monoidal : NatTrans.IsMonoidal τ.hom]
  passage : PreservesSectorPassage (K := rangeInclusion E t Φ) (J := K.J) (J' := J') τ
  preserves' : ∀ {A B : K.S} (f : A ⟶ B), (extRangeDagger (extendAlphabet F₁ E t)).adjoint
    ((centralImage J').map f) = (centralImage J').map (K.daggerS.adjoint f)
  unitUnitary' : (extRangeDagger (extendAlphabet F₁ E t)).adjoint
    (Functor.LaxMonoidal.ε (centralImage J')) = Functor.OplaxMonoidal.η (centralImage J')
  tensorUnitary' : ∀ A B : K.S, (extRangeDagger (extendAlphabet F₁ E t)).adjoint
    (Functor.OplaxMonoidal.δ (centralImage J') A B) = Functor.LaxMonoidal.μ (centralImage J') A B
  passage_unitary' : ∀ (A : K.S) (Z : ExtRanges (extendAlphabet F₁ E t)),
    (extRangeDagger (extendAlphabet F₁ E t)).adjoint (centralPassage J' A Z).hom =
      (centralPassage J' A Z).inv
  map_adjoint : letI := monoidalOpened J' K.fib
    ∀ {X Y : K.Opened₁} (f : X ⟶ Y),
      (mapOpened (centralImage K.J) (centralImage J') (rangeInclusion E t Φ) τ K.fib).map
          (K.openedDagger.adjoint f) =
        (daggerMonoidalOpened
          (⟨K.daggerFibre.vectors, preserves', unitUnitary', tensorUnitary',
            K.daggerFibre.doubleVector, K.daggerFibre.tensorVector⟩ :
            DaggerFibre K.daggerS (extRangeDagger (extendAlphabet F₁ E t)) (centralImage J') K.fib)
          passage_unitary').adjoint
          ((mapOpened (centralImage K.J) (centralImage J') (rangeInclusion E t Φ) τ K.fib).map f)

attribute [instance] Extension.J'_braided Extension.τ_monoidal

namespace Extension

variable {K} (X : K.Extension)

/-- The ranges with the extras. -/
abbrev Ambient : Type := ExtRanges (extendAlphabet F₁ X.E X.t)

/-- The extended opening. -/
abbrev Opened₂ : Type := Opened (centralImage X.J') K.fib

/-- The conjugate fibre of the extended opening: that of the first opening, with the unitary
comparisons of the extended central functor. -/
def daggerFibre' : DaggerFibre K.daggerS (extRangeDagger (extendAlphabet F₁ X.E X.t))
    (centralImage X.J') K.fib :=
  ⟨K.daggerFibre.vectors, X.preserves', X.unitUnitary', X.tensorUnitary',
    K.daggerFibre.doubleVector, K.daggerFibre.tensorVector⟩

/-- The monoidal structure of the extended opening. -/
@[instance_reducible]
def openedMonoidal₂ : MonoidalCategory X.Opened₂ := monoidalOpened X.J' K.fib

/-- The coend dagger of the extended opening. -/
def openedDagger₂ : @MonoidalDagger X.Opened₂ _ X.openedMonoidal₂ _ _ :=
  daggerMonoidalOpened X.daggerFibre' X.passage_unitary'

/-- Every arrow of the extended opening has an algebraic square bound. -/
theorem opened_square_bound₂ {Y Z : X.Opened₂} (f : Y ⟶ Z) :
    letI := X.openedMonoidal₂
    ∃ r : ℝ, X.openedDagger₂.toComplexDagger.SquareBound f r := by
  let _ := X.openedMonoidal₂
  exact exists_openedSquareBound X.daggerFibre' X.passage_unitary'
    (fun g => extRange_squareBound _ g) K.fibrePositive f

/-- The change of ambient from the first opening to the extended opening. -/
abbrev mapO : K.Opened₁ ⥤ X.Opened₂ :=
  mapOpened (centralImage K.J) (centralImage X.J') (rangeInclusion X.E X.t Φ) X.τ K.fib

/-- The change of ambient is monoidal. -/
@[instance_reducible]
def mapOMonoidal : letI := X.openedMonoidal₂; X.mapO.Monoidal :=
  mapOpenedMonoidal (rangeInclusion X.E X.t Φ) K.J X.J' K.fib X.τ X.passage

end Extension

/-- **A component datum**: an extension and a unit character of the extended opening. -/
structure ComponentDatum where
  ext : K.Extension
  char : letI := ext.openedMonoidal₂; UnitCharacter ext.openedDagger₂

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
