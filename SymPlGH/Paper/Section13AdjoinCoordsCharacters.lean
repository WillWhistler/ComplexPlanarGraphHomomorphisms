module

public import SymPlGH.Paper.Section13PrintedBAdjoinedVectors

/-!
# Lemma 13.33(g): a character nonnegative on squares

Clause (g) of the lemma on adjoining ordinary coordinates, for a scalar calculus with ordinary
coordinates that passes a calculus which need not be symmetric: the closed diagrams of the result
form a commutative algebra with an adjoint whose characters separate its elements, and which has a
character that is nonnegative on the squares `a^* a` of the maps `a` of the result from the empty
string.

* `passing_characters_nonneg_squares`: for every nonzero closed diagram `b` of the result there is a
  character (a unital multiplicative functional that respects adjoints) that does not vanish at `b`
  and is nonnegative on every square `a^* a` of a map `a` from the empty string to a wire; so the
  characters given by the proof are all nonnegative on squares.
* `passing_exists_character_nonneg_squares`: if the closed diagrams of the result are not all zero
  (the identity of the empty string is not zero), there is a character nonnegative on the squares.
* `passingAdjoinedVectors_g`: clause (g) in full.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OneSided

open CategoryTheory MonoidalCategory Idempotents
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
variable (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))

set_option maxHeartbeats 1000000 in
include rows fin in
/-- **Characters nonnegative on squares separate the closed diagrams**: for every nonzero closed
diagram `b` of the result there is a unital multiplicative functional `ψ` on the closed diagrams that
respects adjoints, does not vanish at `b`, and is nonnegative on every square `a^* a`, `a` a map of
the result from the empty string to a wire `Y`. -/
theorem passing_characters_nonneg_squares
    (b : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d))
      (𝟙_ (LargeRanges d)))
    (hb : b ≠ 0) :
    ∃ ψ : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d))
        (𝟙_ (LargeRanges d)) →ₗ[ℂ] ℂ,
      ψ (source (𝟙 (𝟙_ (LargeRanges d)))) = 1 ∧ (∀ a c, ψ (comp a c) = ψ a * ψ c) ∧
        (∀ a, ψ ((passingDaggerFibre R).daggerOpened.adjoint a) = star (ψ a)) ∧ ψ b ≠ 0 ∧
        (∀ (Y : LargeRanges d)
          (a : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d)) Y),
          0 ≤ ψ (comp a ((passingDaggerFibre R).daggerOpened.adjoint a))) := by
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
  obtain ⟨χ, hstar, hsq, hχ⟩ := SymPlGH.Tensor.Opening.unit_characters_separate
    (passingDagger R) (fun f => passingSquareBound R rows fin f) τ hne
  refine ⟨χ.toLinearMap.comp e, χ.map_one, fun a c => ?_, fun a => hstar a, ?_, fun Y a => ?_⟩
  · change χ (e (comp a c)) = χ (e a) * χ (e c)
    rw [mul_comm, ← map_mul]
    rfl
  · intro h
    apply hχ
    rw [map_zero, map_zero]
    exact h
  · exact hsq _ ((passingDagger R).toComplexDagger.square_mem
      (show (show POpened R from 𝟙_ (LargeRanges d)) ⟶ (show POpened R from Y) from a))

include rows fin in
/-- **A character nonnegative on squares exists** when the closed diagrams of the result are not all
zero. -/
theorem passing_exists_character_nonneg_squares
    (nonzero : source (I := centralImage (largeCentral R)) (F := General.fibre A)
      (𝟙 (𝟙_ (LargeRanges d))) ≠ 0) :
    ∃ ψ : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d))
        (𝟙_ (LargeRanges d)) →ₗ[ℂ] ℂ,
      ψ (source (𝟙 (𝟙_ (LargeRanges d)))) = 1 ∧ (∀ a c, ψ (comp a c) = ψ a * ψ c) ∧
        (∀ a, ψ ((passingDaggerFibre R).daggerOpened.adjoint a) = star (ψ a)) ∧
        (∀ (Y : LargeRanges d)
          (a : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d)) Y),
          0 ≤ ψ (comp a ((passingDaggerFibre R).daggerOpened.adjoint a))) := by
  obtain ⟨ψ, h1, h2, h3, -, h5⟩ := passing_characters_nonneg_squares R rows fin _ nonzero
  exact ⟨ψ, h1, h2, h3, h5⟩

include rows fin in
/-- **Lemma 13.33(g)**: the closed diagrams of the result form a commutative algebra with an adjoint,
whose characters separate its elements (each nonzero closed diagram is detected by a character that
is nonnegative on squares), and which has a character that is nonnegative on the squares `a^* a` of
the maps `a` of the result from the empty string (when the closed diagrams are not all zero). -/
theorem passingAdjoinedVectors_g :
    (∀ a c : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d))
        (𝟙_ (LargeRanges d)), comp a c = comp c a) ∧
    (∀ b : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d))
        (𝟙_ (LargeRanges d)),
      b ≠ 0 → ∃ ψ : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d))
          (𝟙_ (LargeRanges d)) →ₗ[ℂ] ℂ,
        ψ (source (𝟙 (𝟙_ (LargeRanges d)))) = 1 ∧ (∀ a c, ψ (comp a c) = ψ a * ψ c) ∧
          (∀ a, ψ ((passingDaggerFibre R).daggerOpened.adjoint a) = star (ψ a)) ∧ ψ b ≠ 0 ∧
          (∀ (Y : LargeRanges d)
            (a : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d)) Y),
            0 ≤ ψ (comp a ((passingDaggerFibre R).daggerOpened.adjoint a)))) ∧
    (source (I := centralImage (largeCentral R)) (F := General.fibre A)
        (𝟙 (𝟙_ (LargeRanges d))) ≠ 0 →
      ∃ ψ : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d))
          (𝟙_ (LargeRanges d)) →ₗ[ℂ] ℂ,
        ψ (source (𝟙 (𝟙_ (LargeRanges d)))) = 1 ∧ (∀ a c, ψ (comp a c) = ψ a * ψ c) ∧
          (∀ a, ψ ((passingDaggerFibre R).daggerOpened.adjoint a) = star (ψ a)) ∧
          (∀ (Y : LargeRanges d)
            (a : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d)) Y),
            0 ≤ ψ (comp a ((passingDaggerFibre R).daggerOpened.adjoint a)))) :=
  ⟨(passingAdjoinedVectors_printed R rows fin).2.2.2.2.2.2.2.2.2.1,
    fun b hb => passing_characters_nonneg_squares R rows fin b hb,
    fun h => passing_exists_character_nonneg_squares R rows fin h⟩

end SymPlGH.Paper.OneSided
