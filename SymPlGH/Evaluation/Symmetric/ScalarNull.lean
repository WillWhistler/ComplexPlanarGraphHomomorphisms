module

public import SymPlGH.Evaluation.Symmetric.CodeExtensionScalars
public import SymPlGH.Evaluation.Symmetric.NullCentral

/-!
# The scalars of the first opening are null at a component up to their value

See Section 13. A scalar of the first opening, read in the extended opening, passes every
object (`scalar₂_passes`), so it is a central scalar of the extended opening; minus its value at the
character of a component datum it is null there (`scalar₂_sub_value_null`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Opening
open scoped ComplexOrder

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  {K : CodeOpeningData Φ Kin}

section Generic

universe uS vS uC vC

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [BraidedCategory S]
  {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  (J : S ⥤ Center C) [J.Braided] (F : S ⥤ ModuleCat.{0} ℂ) [F.LaxBraided]

attribute [local instance] monoidal_opened_preadditive monoidal_opened_linear

/-- A scalar of an opening that passes every object, in coend form, is central. -/
theorem centralScalar_of_passes (s : Hom (centralImage J) F (𝟙_ C) (𝟙_ C))
    (h : ∀ Y : C, comp (comp (source (I := centralImage J) (F := F) (λ_ Y).inv) (rightWhisker Y s))
        (source (I := centralImage J) (F := F) (λ_ Y).hom) =
      comp (comp (source (I := centralImage J) (F := F) (ρ_ Y).inv) (leftWhisker J Y s))
        (source (I := centralImage J) (F := F) (ρ_ Y).hom)) :
    letI := monoidalOpened J F
    CentralScalar (C := Opened (centralImage J) F) s := by
  let _ := monoidalOpened J F
  exact fun Y => (comp_assoc _ _ _).symm.trans ((h Y).symm.trans (comp_assoc _ _ _))

end Generic

section Null

attribute [local instance] monoidal_opened_preadditive monoidal_opened_linear Extension.openedMonoidal₂

set_option maxHeartbeats 700000 in
/-- Every scalar of the first opening is central in the extended opening. -/
theorem scalar₂_central (X : K.Extension)
    (u : Hom (centralImage K.J) K.fib (𝟙_ Φ.Ranges) (𝟙_ Φ.Ranges)) :
    CentralScalar (C := X.Opened₂) (X.scalar₂ u) :=
  centralScalar_of_passes X.J' K.fib (X.scalar₂ u) (X.scalar₂_passes u)

/-- **A scalar of the first opening, read in the extended opening, minus its character value is
null at the character.** -/
theorem scalar₂_sub_value_null (χ : K.ComponentDatum)
    (u : Hom (centralImage K.J) K.fib (𝟙_ Φ.Ranges) (𝟙_ Φ.Ranges)) :
    IsNull ({χ.char} : Set (UnitCharacter χ.ext.openedDagger₂))
      (χ.ext.scalar₂ u - χ.char (χ.ext.scalar₂ u) • 𝟙 (𝟙_ χ.ext.Opened₂)) :=
  null_sub_value χ.char (scalar₂_central χ.ext u)

end Null

section Square

attribute [local instance] openedMonoidal Extension.openedMonoidal₂

set_option maxHeartbeats 1000000 in
/-- **The image of a square of the first opening is a square of the extended opening**: the change
of ambient is a functor commuting with the daggers. -/
theorem scalar₂_square_mem (X : K.Extension) {Y : K.Opened₁} (u : 𝟙_ K.Opened₁ ⟶ Y) :
    X.scalar₂ (u ≫ K.openedDagger.adjoint u) ∈
      X.openedDagger₂.toComplexDagger.squares (𝟙_ X.Opened₂) := by
  have hadj := X.map_adjoint u
  have hcomp := X.mapO.map_comp u (K.openedDagger.adjoint u)
  rw [hadj] at hcomp
  change X.mapO.map (u ≫ K.openedDagger.adjoint u) ∈ _
  rw [hcomp]
  exact X.openedDagger₂.toComplexDagger.square_mem (X.mapO.map u)

/-- A character of the extended opening is nonnegative on the image of a square. -/
theorem char_scalar₂_square_nonneg (χ : K.ComponentDatum) {Y : K.Opened₁} (u : 𝟙_ K.Opened₁ ⟶ Y) :
    0 ≤ χ.char (χ.ext.scalar₂ (u ≫ K.openedDagger.adjoint u)) :=
  χ.char.nonneg _ (scalar₂_square_mem χ.ext u)

end Square

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
