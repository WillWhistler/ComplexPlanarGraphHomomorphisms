module

public import SymPlGH.Paper.Section13PassingAdjoinedVectors
public import SymPlGH.Core.ScalarCompComm

/-!
# Lemma 13.33(g): the closed diagrams of the enlarged calculus

For a scalar calculus with ordinary coordinates that passes a calculus `C`, which need not be
symmetric (`PassingRealization`), the closed diagrams of the enlarged calculus (the opening
`POpened R`) form a commutative algebra with an adjoint; its characters separate its elements, and
each of the separating characters is nonnegative on the squares `a^* a` of the maps `a` of the
enlarged calculus from the empty string. When the identity of the empty string of `C` is not zero,
there is a character nonnegative on the squares (`adjoinedClosedDiagrams`).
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
variable (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))

/-- The closed diagrams of the enlarged calculus. -/
abbrev PassingClosed :=
  Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d)) (𝟙_ (LargeRanges d))

/-- A character of the closed diagrams: a unital multiplicative functional that respects adjoints and is
nonnegative on the squares `a^* a` of the maps `a` from the empty string. -/
def IsPassingCharacter (ψ : PassingClosed R →ₗ[ℂ] ℂ) : Prop :=
  ψ (source (𝟙 (𝟙_ (LargeRanges d)))) = 1 ∧ (∀ a c, ψ (comp a c) = ψ a * ψ c) ∧
    (∀ a, ψ ((passingDaggerFibre R).daggerOpened.adjoint a) = star (ψ a)) ∧
    ∀ (Y : LargeRanges d) (a : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d)) Y),
      0 ≤ ψ (comp a ((passingDaggerFibre R).daggerOpened.adjoint a))

set_option maxHeartbeats 1000000 in
include rows fin in
/-- **The characters nonnegative on squares separate the closed diagrams**: for a nonzero closed
diagram `b` there is a character, nonnegative on the squares, that does not vanish at `b`. -/
theorem exists_passingCharacter_nonneg (b : PassingClosed R) (hb : b ≠ 0) :
    ∃ ψ : PassingClosed R →ₗ[ℂ] ℂ, IsPassingCharacter R ψ ∧ ψ b ≠ 0 := by
  let τ := passingRowState R (𝟙_ (LargeRanges d))
    (Fibres.rangeRowState (𝟙_ (LargeRanges d)) (rows (𝟙_ C)))
  let e : PassingClosed R →ₗ[ℂ] End (@MonoidalCategoryStruct.tensorUnit (POpened R) _
        (passingOpenedMonoidal R).toMonoidalCategoryStruct) :=
    { toFun := fun a => End.of (show (show POpened R from 𝟙_ (LargeRanges d)) ⟶
          (show POpened R from 𝟙_ (LargeRanges d)) from a)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hne : e b ≠ e 0 := fun h => hb (congrArg End.asHom h)
  let _ := passingOpenedMonoidal R
  let _ : MonoidalPreadditive (POpened R) := monoidal_opened_preadditive (largeCentral R) _
  obtain ⟨χ, hstar, hpos, hχ⟩ := SymPlGH.Tensor.Opening.unit_characters_separate
    (passingDagger R) (fun f => passingSquareBound R rows fin f) τ hne
  refine ⟨χ.toLinearMap.comp e, ⟨χ.map_one, fun a c => ?_, fun a => hstar a, fun Y a => ?_⟩, ?_⟩
  · change χ (e (comp a c)) = χ (e a) * χ (e c)
    rw [mul_comm, ← map_mul]
    rfl
  · have hm := (passingDagger R).toComplexDagger.square_mem
      (X := @MonoidalCategoryStruct.tensorUnit (POpened R) _
        (passingOpenedMonoidal R).toMonoidalCategoryStruct) (Y := (show POpened R from Y)) a
    change 0 ≤ χ (e (comp a ((passingDaggerFibre R).daggerOpened.adjoint a)))
    exact hpos (comp a ((passingDaggerFibre R).daggerOpened.adjoint a)) hm
  · intro h
    apply hχ
    rw [map_zero, map_zero]
    exact h

/-- **The closed diagrams commute.** -/
theorem passingClosed_comm (a c : PassingClosed R) : comp a c = comp c a :=
  @SymPlGH.MonoidalUnit.scalar_comp_comm (POpened R) _ (passingOpenedMonoidal R) a c

include rows fin in
/-- **Lemma 13.33(g).** The closed diagrams of the enlarged calculus form a commutative algebra with
an adjoint (the composite, the unit `1` and the adjoint of the opening); its characters, nonnegative on
the squares `a^* a` of the maps `a` from the empty string, separate its elements; and when the identity
of the empty string of the large calculus is not zero there is a character nonnegative on the
squares. -/
theorem adjoinedClosedDiagrams :
    (∀ a c : PassingClosed R, comp a c = comp c a) ∧
    (∀ a : PassingClosed R,
      (passingDaggerFibre R).daggerOpened.adjoint ((passingDaggerFibre R).daggerOpened.adjoint a) = a) ∧
    (∀ a c : PassingClosed R, (passingDaggerFibre R).daggerOpened.adjoint (comp a c) =
      comp ((passingDaggerFibre R).daggerOpened.adjoint c) ((passingDaggerFibre R).daggerOpened.adjoint a)) ∧
    (∀ b : PassingClosed R, b ≠ 0 → ∃ ψ : PassingClosed R →ₗ[ℂ] ℂ, IsPassingCharacter R ψ ∧ ψ b ≠ 0) ∧
    ((𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) ≠ 0 → ∃ ψ : PassingClosed R →ₗ[ℂ] ℂ, IsPassingCharacter R ψ) := by
  let _ := passingOpenedMonoidal R
  refine ⟨passingClosed_comm R, fun a => (passingDaggerFibre R).daggerOpened.adjoint_adjoint a,
    fun a c => (passingDaggerFibre R).daggerOpened.adjoint_comp a c,
    fun b hb => exists_passingCharacter_nonneg R rows fin b hb, fun hunit => ?_⟩
  have hne : source (I := centralImage (largeCentral R)) (F := General.fibre A)
      (𝟙 (𝟙_ (LargeRanges d))) ≠ 0 := by
    intro e
    have z : source (I := centralImage (largeCentral R)) (F := General.fibre A)
        (0 : 𝟙_ (LargeRanges d) ⟶ 𝟙_ (LargeRanges d)) = 0 := by
      simpa using source_smul (I := centralImage (largeCentral R)) (F := General.fibre A)
        (0 : ℂ) (𝟙 (𝟙_ (LargeRanges d)))
    have h0 : 𝟙 (𝟙_ (LargeRanges d)) = 0 :=
      passing_source_injective R _ _ (e.trans z.symm)
    exact hunit (congrArg (DaggerKaroubi.underlying d.toComplexDagger) h0)
  obtain ⟨ψ, hψ, -⟩ := exists_passingCharacter_nonneg R rows fin _ hne
  exact ⟨ψ, hψ⟩

end SymPlGH.Paper.OneSided
