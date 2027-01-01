module

public import SymPlGH.Tensor.Symmetry.RealRealization
public import SymPlGH.Literature.CompactOpeningBounded
public import SymPlGH.Tensor.Opening.UnitCharacters

/-!
# The opening of a realization of ranges

Section 13 for a realization `R` of a range alphabet in a symmetric monoidal
dagger category: the conjugate fibre of the ranges comes from their orthonormal coordinates
(`realDaggerFibre`, `real_fibre_positive`); the coend opening has the coend dagger (`realDagger`),
algebraic square bounds (`realSquareBound`), faithful states (`realRowState`) and characters of
its scalars separating them (`exists_realCharacter`), read as multiplicative functionals on the
opened scalars commuting with the adjoint (`exists_realFunctional`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.General SymPlGH.CompactOpening
open SymPlGH.ComplexDagger SymPlGH.NeutralReconstruction
open scoped ComplexOrder

universe u v

variable {L : Type} {A : RangeAlphabet L}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : MonoidalDagger C} (R : StrictDaggerReal A d)

/-- **The conjugate fibre of the coefficients of the realization**, from their orthonormal coordinates. -/
def realDaggerFibre : DaggerFibre (rangeDagger (A)) (oldDagger d)
    (centralImage (realCentral R)) (General.fibre A) :=
  daggerFibreOfUnitaryCoordinates (rangeDagger (A)) (oldDagger d)
    (centralImage (realCentral R)) (General.fibre A) General.fibreBasis
    (fun f => General.fibre_preserves f) General.fibre_unitaryTensor General.fibre_unitRead
    (realCentral_preserves R) (realCentral_unitUnitary R) (realCentral_tensorUnitary R)

/-- The evaluation of a conjugated vector is its squared norm. -/
theorem real_fibre_positive (X : Ranges A) (x : (General.fibre A).obj X) :
    ∃ r : ℝ, 0 ≤ r ∧ fibreCap (F := General.fibre A) (ε_ X (Xᘁ))
      ((realDaggerFibre R).vectors.conjugate X x) x = (r : ℂ) :=
  fibrePositive_of_unitaryCoordinates (rangeDagger A) (General.fibre A)
    General.fibreBasis (fun f => General.fibre_preserves f) General.fibre_unitaryTensor
    General.fibre_unitRead X x

/-! ## The opened category -/

variable (unitary : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)
  (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))

/-- The opened category of the coefficients of the realization. -/
abbrev ROpened := Opened (centralImage (realCentral R)) (General.fibre A)

/-- Its tensor product. -/
@[instance_reducible]
def realOpenedMonoidal : MonoidalCategory (ROpened R) := monoidalOpened (realCentral R) _

include unitary in
/-- The passage of a coefficient is the symmetry, unitary. -/
theorem realPassage_unitary (A : Ranges (A)) (Z : OldRanges d) :
    (oldDagger d).adjoint (centralPassage (realCentral R) A Z).hom =
      (centralPassage (realCentral R) A Z).inv :=
  Fibres.range_braiding_unitary d unitary _ _

/-- **The coend dagger of the opening.** -/
def realDagger : @MonoidalDagger (ROpened R) _ (realOpenedMonoidal R) _ _ :=
  daggerMonoidalOpened (realDaggerFibre R) (realPassage_unitary R unitary)

include rows fin in
/-- **Every arrow of the opening has an algebraic square bound** (Lemma 13.33, first paragraph). -/
theorem realSquareBound {X Y : ROpened R} (f : X ⟶ Y) :
    letI := realOpenedMonoidal R
    ∃ r : ℝ, (realDagger R unitary).toComplexDagger.SquareBound f r := by
  let _ := realOpenedMonoidal R
  exact exists_openedSquareBound (realDaggerFibre R) (realPassage_unitary R unitary)
    (fun g => Fibres.range_squareBound rows fin g) (real_fibre_positive R) f

/-- The central image of the real central functor is additive. -/
instance realCentral_additive : (centralImage (realCentral R)).Additive where
  map_add {X Y} {f g} := by
    apply DaggerKaroubi.underlying_injective d.toComplexDagger
    exact R.Φ.map_add

/-- The central image of the real central functor is `ℂ`-linear. -/
instance realCentral_linear : (centralImage (realCentral R)).Linear ℂ where
  map_smul {X Y} f c := by
    apply DaggerKaroubi.underlying_injective d.toComplexDagger
    exact R.Φ.map_smul _ _

/-- The decomposition of the coefficients of the realization into simple sectors. -/
abbrev realSectors := (General.sectors (A := A)).toSectorDecomposition

/-- The unit sector. -/
abbrev realUnitSector : SimpleSector (Ranges (A)) :=
  SimpleSector.ofScalarSimple _ General.unit_scalarSimple

/-- Every real sector has positive fibre dimension. -/
theorem realSector_positive (k : SimpleSector (Ranges (A))) :
    0 < General.fibreDim k.obj :=
  fibreDimension_pos_of_id_ne_zero (General.fibre A) General.fibreBasis k.obj
    k.scalar_simple.id_ne_zero

/-- **The faithful state of the opening at an object**: the old row state after the expectation to
the unit sector (Section 13). -/
def realRowState (X : OldRanges d) (τ : (oldDagger d).toComplexDagger.RowState X) :
    (realDaggerFibre R).daggerOpened.RowState (show ROpened R from X) :=
  expectRowStateOfUnitaryCoordinates (rangeDagger (A)) (oldDagger d)
    (centralImage (realCentral R)) (General.fibre A) General.fibreBasis
    (fun f => General.fibre_preserves f) General.fibre_unitaryTensor General.fibre_unitRead
    (realCentral_preserves R) (realCentral_unitUnitary R) (realCentral_tensorUnitary R)
    realSectors (j := realUnitSector)
    (SimpleSector.ofScalarSimpleIso _ General.unit_scalarSimple).symm
    realSector_positive τ

include unitary rows fin in
/-- **A character of the opened scalars** (Lemma 13.33, character lemma): a unital homomorphism
`End 𝟙 → ℂ` commuting with the adjoint and nonnegative on adjoint squares. -/
theorem exists_realCharacter (unit : ScalarSimple (𝟙_ C)) :
    letI := realOpenedMonoidal R
    letI : MonoidalPreadditive (ROpened R) := monoidal_opened_preadditive (realCentral R) _
    ∃ χ : End (𝟙_ (ROpened R)) →ₐ[ℂ] ℂ,
      (∀ a : 𝟙_ (ROpened R) ⟶ 𝟙_ (ROpened R),
        χ (End.of ((realDagger R unitary).adjoint a)) = star (χ (End.of a))) ∧
      (∀ a : 𝟙_ (ROpened R) ⟶ 𝟙_ (ROpened R),
        a ∈ (realDagger R unitary).toComplexDagger.squares (𝟙_ (ROpened R)) →
          0 ≤ χ (End.of a)) := by
  let _ := realOpenedMonoidal R
  let _ : MonoidalPreadditive (ROpened R) := monoidal_opened_preadditive (realCentral R) _
  let τ := realRowState R (𝟙_ (OldRanges d))
    (Fibres.rangeRowState (𝟙_ (OldRanges d)) (rows (𝟙_ C)))
  have hne : (1 : End (𝟙_ (ROpened R))) ≠ 0 := by
    intro e
    have z : source (I := centralImage (realCentral R)) (F := General.fibre A)
        (0 : 𝟙_ (OldRanges d) ⟶ 𝟙_ (OldRanges d)) = 0 := by
      simpa using source_smul (I := centralImage (realCentral R)) (F := General.fibre A)
        (0 : ℂ) (𝟙 (𝟙_ (OldRanges d)))
    have e' : source (I := centralImage (realCentral R)) (F := General.fibre A)
        (𝟙 (𝟙_ (OldRanges d))) = source (0 : 𝟙_ (OldRanges d) ⟶ 𝟙_ (OldRanges d)) := by
      rw [z]
      exact congrArg End.asHom e
    have h0 : 𝟙 (𝟙_ (OldRanges d)) = 0 :=
      source_injective (I := centralImage (realCentral R)) (F := General.fibre A)
        (X := 𝟙_ (OldRanges d)) (Y := 𝟙_ (OldRanges d)) realSectors
        (SimpleSector.ofScalarSimpleIso _ General.unit_scalarSimple).symm e'
    exact (oldRanges_scalarSimple d unit).id_ne_zero h0
  obtain ⟨χ, hstar, hpos, -⟩ := SymPlGH.Tensor.Opening.unit_characters_separate
    (realDagger R unitary) (fun f => realSquareBound R unitary rows fin f) τ hne
  exact ⟨χ, hstar, hpos⟩

include unitary rows fin in
/-- **Multiplicative functionals on the opened scalars separate them** (Lemma 13.33): for a nonzero
opened scalar `b` there is a unital multiplicative functional commuting with the adjoint and not
vanishing at `b`. -/
theorem exists_realFunctional
    (b : Hom (centralImage (realCentral R)) (General.fibre A) (𝟙_ (OldRanges d)) (𝟙_ (OldRanges d)))
    (hb : b ≠ 0) :
    ∃ ψ : Hom (centralImage (realCentral R)) (General.fibre A) (𝟙_ (OldRanges d))
        (𝟙_ (OldRanges d)) →ₗ[ℂ] ℂ,
      ψ (source (𝟙 (𝟙_ (OldRanges d)))) = 1 ∧ (∀ a c, ψ (comp a c) = ψ a * ψ c) ∧
        (∀ a, ψ ((realDaggerFibre R).daggerOpened.adjoint a) = star (ψ a)) ∧ ψ b ≠ 0 := by
  let τ := realRowState R (𝟙_ (OldRanges d))
    (Fibres.rangeRowState (𝟙_ (OldRanges d)) (rows (𝟙_ C)))
  let e : Hom (centralImage (realCentral R)) (General.fibre A) (𝟙_ (OldRanges d))
      (𝟙_ (OldRanges d)) →ₗ[ℂ] End (@MonoidalCategoryStruct.tensorUnit (ROpened R) _
        (realOpenedMonoidal R).toMonoidalCategoryStruct) :=
    { toFun := fun a => End.of (show (show ROpened R from 𝟙_ (OldRanges d)) ⟶
          (show ROpened R from 𝟙_ (OldRanges d)) from a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hne : e b ≠ e 0 := fun h => hb (congrArg End.asHom h)
  let _ := realOpenedMonoidal R
  let _ : MonoidalPreadditive (ROpened R) := monoidal_opened_preadditive (realCentral R) _
  obtain ⟨χ, hstar, -, hχ⟩ := SymPlGH.Tensor.Opening.unit_characters_separate
    (realDagger R unitary) (fun f => realSquareBound R unitary rows fin f) τ hne
  refine ⟨χ.toLinearMap.comp e, χ.map_one, fun a c => ?_, fun a => hstar a, ?_⟩
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [mul_comm, ← map_mul]
    rfl
  · simpa [map_zero] using hχ

include unitary rows fin in
/-- A unital multiplicative functional on the opened scalars commuting with the adjoint. -/
theorem exists_realFunctional_unit (unit : ScalarSimple (𝟙_ C)) :
    ∃ ψ : Hom (centralImage (realCentral R)) (General.fibre A) (𝟙_ (OldRanges d))
        (𝟙_ (OldRanges d)) →ₗ[ℂ] ℂ,
      ψ (source (𝟙 (𝟙_ (OldRanges d)))) = 1 ∧ (∀ a c, ψ (comp a c) = ψ a * ψ c) ∧
        ∀ a, ψ ((realDaggerFibre R).daggerOpened.adjoint a) = star (ψ a) := by
  have hne : source (I := centralImage (realCentral R)) (F := General.fibre A)
      (𝟙 (𝟙_ (OldRanges d))) ≠ 0 := by
    intro e
    have z : source (I := centralImage (realCentral R)) (F := General.fibre A)
        (0 : 𝟙_ (OldRanges d) ⟶ 𝟙_ (OldRanges d)) = 0 := by
      simpa using source_smul (I := centralImage (realCentral R)) (F := General.fibre A)
        (0 : ℂ) (𝟙 (𝟙_ (OldRanges d)))
    have h0 : 𝟙 (𝟙_ (OldRanges d)) = 0 :=
      source_injective (I := centralImage (realCentral R)) (F := General.fibre A)
        (X := 𝟙_ (OldRanges d)) (Y := 𝟙_ (OldRanges d)) realSectors
        (SimpleSector.ofScalarSimpleIso _ General.unit_scalarSimple).symm (e.trans z.symm)
    exact (oldRanges_scalarSimple d unit).id_ne_zero h0
  obtain ⟨ψ, h1, h2, h3, -⟩ := exists_realFunctional R unitary rows fin _ hne
  exact ⟨ψ, h1, h2, h3⟩

end SymPlGH.Tensor.Symmetry
