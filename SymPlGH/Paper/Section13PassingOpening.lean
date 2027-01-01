module

public import SymPlGH.Paper.Section13PassingRealization
public import SymPlGH.Tensor.Symmetry.RealOpening

/-!
# The opening of a realization that passes a calculus

The opening of Lemma 13.33 for a realization `R` of a range alphabet that passes a monoidal dagger
category `C`, which need not be symmetric (`PassingRealization`). The conjugate fibre of the ranges
comes from their orthonormal coordinates (`passingDaggerFibre`, `passingFibrePositive`); the coend
opening over the central realization `largeCentral R` has the coend dagger (`passingDagger`),
algebraic square bounds (`passingSquareBound`), faithful states (`passingRowState`), and
multiplicative functionals on the opened scalars, commuting with the adjoint, that separate them
(`exists_passingFunctional`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OneSided

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.General SymPlGH.CompactOpening
open SymPlGH.ComplexDagger SymPlGH.NeutralReconstruction SymPlGH.Tensor.Symmetry
open scoped ComplexOrder

universe u v

variable {L : Type} {A : RangeAlphabet L}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

attribute [local instance] karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger C} (R : PassingRealization A d)

/-- **The conjugate fibre of the coefficients of the realization**, from their orthonormal
coordinates. -/
def passingDaggerFibre : DaggerFibre (rangeDagger A) (largeDagger d)
    (centralImage (largeCentral R)) (General.fibre A) :=
  daggerFibreOfUnitaryCoordinates (rangeDagger A) (largeDagger d)
    (centralImage (largeCentral R)) (General.fibre A) General.fibreBasis
    (fun f => General.fibre_preserves f) General.fibre_unitaryTensor General.fibre_unitRead
    (largeCentral_preserves R) (largeCentral_unitUnitary R) (largeCentral_tensorUnitary R)

/-- The evaluation of a conjugated vector is its squared norm. -/
theorem passingFibrePositive (X : Ranges A) (x : (General.fibre A).obj X) :
    ∃ r : ℝ, 0 ≤ r ∧ fibreCap (F := General.fibre A) (ε_ X (Xᘁ))
      ((passingDaggerFibre R).vectors.conjugate X x) x = (r : ℂ) :=
  fibrePositive_of_unitaryCoordinates (rangeDagger A) (General.fibre A)
    General.fibreBasis (fun f => General.fibre_preserves f) General.fibre_unitaryTensor
    General.fibre_unitRead X x

/-! ## The opened category -/

variable (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))

/-- The opened category of the coefficients of the realization. -/
abbrev POpened := Opened (centralImage (largeCentral R)) (General.fibre A)

/-- Its tensor product. -/
@[instance_reducible]
def passingOpenedMonoidal : MonoidalCategory (POpened R) := monoidalOpened (largeCentral R) _

/-- **The coend dagger of the opening.** -/
def passingDagger : @MonoidalDagger (POpened R) _ (passingOpenedMonoidal R) _ _ :=
  daggerMonoidalOpened (passingDaggerFibre R) (largeCentral_passageUnitary R)

include rows fin in
/-- **Every arrow of the opening has an algebraic square bound.** -/
theorem passingSquareBound {X Y : POpened R} (f : X ⟶ Y) :
    letI := passingOpenedMonoidal R
    ∃ r : ℝ, (passingDagger R).toComplexDagger.SquareBound f r := by
  let _ := passingOpenedMonoidal R
  exact exists_openedSquareBound (passingDaggerFibre R) (largeCentral_passageUnitary R)
    (fun g => Fibres.range_squareBound rows fin g) (passingFibrePositive R) f

instance passingCentral_additive : (centralImage (largeCentral R)).Additive where
  map_add {X Y} {f g} := by
    apply DaggerKaroubi.underlying_injective d.toComplexDagger
    exact R.Φ.map_add

instance passingCentral_linear : (centralImage (largeCentral R)).Linear ℂ where
  map_smul {X Y} f c := by
    apply DaggerKaroubi.underlying_injective d.toComplexDagger
    exact R.Φ.map_smul _ _

/-- **The faithful state of the opening at an object**: the row state of `C` after the expectation
to the unit sector. -/
def passingRowState (X : LargeRanges d)
    (τ : (largeDagger d).toComplexDagger.RowState X) :
    (passingDaggerFibre R).daggerOpened.RowState (show POpened R from X) :=
  expectRowStateOfUnitaryCoordinates (rangeDagger A) (largeDagger d)
    (centralImage (largeCentral R)) (General.fibre A) General.fibreBasis
    (fun f => General.fibre_preserves f) General.fibre_unitaryTensor General.fibre_unitRead
    (largeCentral_preserves R) (largeCentral_unitUnitary R) (largeCentral_tensorUnitary R)
    realSectors (j := realUnitSector)
    (SimpleSector.ofScalarSimpleIso _ General.unit_scalarSimple).symm
    realSector_positive τ

/-- The coefficient arrows embed in the opening. -/
theorem passing_source_injective (X Y : LargeRanges d) :
    Function.Injective (source (I := centralImage (largeCentral R)) (F := General.fibre A)
      (X := X) (Y := Y)) :=
  source_injective (I := centralImage (largeCentral R)) (F := General.fibre A)
    (X := X) (Y := Y) realSectors (SimpleSector.ofScalarSimpleIso _ General.unit_scalarSimple).symm

include rows fin in
/-- **Multiplicative functionals on the opened scalars separate them**: for a nonzero opened scalar
`b` there is a unital multiplicative functional commuting with the adjoint and not vanishing at
`b`. -/
theorem exists_passingFunctional
    (b : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d))
      (𝟙_ (LargeRanges d)))
    (hb : b ≠ 0) :
    ∃ ψ : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d))
        (𝟙_ (LargeRanges d)) →ₗ[ℂ] ℂ,
      ψ (source (𝟙 (𝟙_ (LargeRanges d)))) = 1 ∧ (∀ a c, ψ (comp a c) = ψ a * ψ c) ∧
        (∀ a, ψ ((passingDaggerFibre R).daggerOpened.adjoint a) = star (ψ a)) ∧ ψ b ≠ 0 := by
  let τ := passingRowState R (𝟙_ (LargeRanges d))
    (Fibres.rangeRowState (𝟙_ (LargeRanges d)) (rows (𝟙_ C)))
  let e : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d))
      (𝟙_ (LargeRanges d)) →ₗ[ℂ] End (@MonoidalCategoryStruct.tensorUnit (POpened R) _
        (passingOpenedMonoidal R).toMonoidalCategoryStruct) :=
    { toFun := fun a => End.of (show (show POpened R from 𝟙_ (LargeRanges d)) ⟶
          (show POpened R from 𝟙_ (LargeRanges d)) from a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hne : e b ≠ e 0 := fun h => hb (congrArg End.asHom h)
  let _ := passingOpenedMonoidal R
  let _ : MonoidalPreadditive (POpened R) := monoidal_opened_preadditive (largeCentral R) _
  obtain ⟨χ, hstar, -, hχ⟩ := SymPlGH.Tensor.Opening.unit_characters_separate
    (passingDagger R) (fun f => passingSquareBound R rows fin f) τ hne
  refine ⟨χ.toLinearMap.comp e, χ.map_one, fun a c => ?_, fun a => hstar a, ?_⟩
  · change χ (e (comp a c)) = χ (e a) * χ (e c)
    rw [mul_comm, ← map_mul]
    rfl
  · intro h
    apply hχ
    rw [map_zero, map_zero]
    exact h

end SymPlGH.Paper.OneSided
