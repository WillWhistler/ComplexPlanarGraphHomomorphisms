module

public import SymPlGH.Paper.Section13AdjoinedVectors
public import SymPlGH.Literature.CompactOpeningBraided

/-!
# The adjoined vectors pass every wire unchanged

The clause of 13.22 that completes `adjoinedVectors`. In the opening of a realization `R` of a range
alphabet, the passage of a range `X` of the family through a wire `Z` of the larger calculus is the
symmetry `β_ X Z` of that calculus (the central structure of `realCentral R` is the symmetry). The
adjoined vector `v_X(ξ)` (`sectorState X ξ`) passes every wire `Z` of the larger calculus unchanged,
in both directions: `v_X(ξ)` placed to the left of `Z` and then passed through `Z` is `Z` passed
through the empty wire followed by `v_X(ξ)` placed to the right of `Z`, and likewise from the right
(`adjoinedVector_pass_left`, `adjoinedVector_pass_right`, `adjoinedVectors_pass`). These are the
naturality laws of the symmetry of the opened calculus (`openedBraiding_naturality_left`,
`openedBraiding_naturality_right`) at the adjoined vectors. `adjoinedVectors_passing` states all
clauses of 13.22 together.
-/

@[expose] public section

noncomputable section


namespace SymPlGH.Paper.AdjoinedVectors

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.General SymPlGH.CompactOpening
open SymPlGH.ComplexDagger SymPlGH.NeutralReconstruction SymPlGH.Tensor.Symmetry
open scoped Matrix

universe u v

variable {L : Type} {A : RangeAlphabet L}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {d : MonoidalDagger C} (R : StrictDaggerReal A d)

/-- The passage of the realization through a wire is the symmetry of the larger calculus. -/
theorem realCentral_passage_hom (X : Ranges A) (Z : OldRanges d) :
    (centralPassage (realCentral R) X Z).hom =
      (β_ ((centralImage (realCentral R)).obj X) Z).hom := rfl

/-- The reverse passage of the realization through a wire is the symmetry in the other direction. -/
theorem realCentral_passage_inv (X : Ranges A) (Z : OldRanges d) :
    (centralPassage (realCentral R) X Z).inv = (β_ Z ((centralImage (realCentral R)).obj X)).hom :=
  reverseCentralPassage_of_trivialMonodromy (realCentral R) X Z (realCentral_passage_hom R X Z)
    (SymmetricCategory.symmetry _ _)

/-- **An adjoined vector passes a wire unchanged, from the left** (13.22): `v_X(ξ)` placed to the
left of a wire `Z` and passed through `Z` is `Z` passed through the empty wire followed by `v_X(ξ)`
placed to the right of `Z`. -/
theorem adjoinedVector_pass_left (X : Ranges A) (ξ : (General.fibre A).obj X) (Z : OldRanges d) :
    comp (rightWhisker Z (sectorState (I := centralImage (realCentral R)) X ξ))
        (source (I := centralImage (realCentral R)) (F := General.fibre A)
          (β_ ((centralImage (realCentral R)).obj X) Z).hom) =
      comp (source (I := centralImage (realCentral R)) (F := General.fibre A)
        (β_ (𝟙_ (OldRanges d)) Z).hom)
        (leftWhisker (realCentral R) Z (sectorState (I := centralImage (realCentral R)) X ξ)) := by
  have h := openedBraiding_naturality_left (realCentral R) (General.fibre A)
    (realCentral_passage_hom R)
    (sectorState (I := centralImage (realCentral R)) X ξ) Z
  exact h

/-- **An adjoined vector passes a wire unchanged, from the right** (13.22): `v_X(ξ)` placed to the
right of a wire `Z` and passed through `Z` is `Z` passed through the empty wire followed by `v_X(ξ)`
placed to the left of `Z`. -/
theorem adjoinedVector_pass_right (X : Ranges A) (ξ : (General.fibre A).obj X) (Z : OldRanges d) :
    comp (leftWhisker (realCentral R) Z (sectorState (I := centralImage (realCentral R)) X ξ))
        (source (I := centralImage (realCentral R)) (F := General.fibre A)
          (β_ Z ((centralImage (realCentral R)).obj X)).hom) =
      comp (source (I := centralImage (realCentral R)) (F := General.fibre A)
        (β_ Z (𝟙_ (OldRanges d))).hom)
        (rightWhisker Z (sectorState (I := centralImage (realCentral R)) X ξ)) := by
  have h := openedBraiding_naturality_right (realCentral R) (General.fibre A)
    (realCentral_passage_inv R) Z
    (sectorState (I := centralImage (realCentral R)) X ξ)
  exact h

/-- **The adjoined vectors pass every wire unchanged** (13.22): for every range `X` of the family,
every coordinate vector `ξ` of `X` and every wire `Z` of the larger calculus, the adjoined vector
`v_X(ξ)` placed beside `Z` commutes with the passage through `Z`, on either side. -/
theorem adjoinedVectors_pass (X : Ranges A) (ξ : (General.fibre A).obj X) (Z : OldRanges d) :
    comp (rightWhisker Z (sectorState (I := centralImage (realCentral R)) X ξ))
        (source (I := centralImage (realCentral R)) (F := General.fibre A)
          (β_ ((centralImage (realCentral R)).obj X) Z).hom) =
      comp (source (I := centralImage (realCentral R)) (F := General.fibre A)
        (β_ (𝟙_ (OldRanges d)) Z).hom)
        (leftWhisker (realCentral R) Z (sectorState (I := centralImage (realCentral R)) X ξ)) ∧
    comp (leftWhisker (realCentral R) Z (sectorState (I := centralImage (realCentral R)) X ξ))
        (source (I := centralImage (realCentral R)) (F := General.fibre A)
          (β_ Z ((centralImage (realCentral R)).obj X)).hom) =
      comp (source (I := centralImage (realCentral R)) (F := General.fibre A)
        (β_ Z (𝟙_ (OldRanges d))).hom)
        (rightWhisker Z (sectorState (I := centralImage (realCentral R)) X ξ)) :=
  ⟨adjoinedVector_pass_left R X ξ Z, adjoinedVector_pass_right R X ξ Z⟩

variable (unitary : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)
  (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))

include unitary rows fin in
/-- **Adjoining ordinary coordinates, with passing** (13.22): the clauses of `adjoinedVectors`
together with the passing of every wire by the adjoined vectors. -/
theorem adjoinedVectors_passing :
    (∀ (X : Ranges A) (ξ ζ : (General.fibre A).obj X),
      sectorState (I := centralImage (realCentral R)) X (ξ + ζ) =
        sectorState (I := centralImage (realCentral R)) X ξ +
          sectorState (I := centralImage (realCentral R)) X ζ) ∧
    (∀ (X : Ranges A) (c : ℂ) (ξ : (General.fibre A).obj X),
      sectorState (I := centralImage (realCentral R)) X (c • ξ) =
        c • sectorState (I := centralImage (realCentral R)) X ξ) ∧
    (∀ {X Y : Ranges A} (a : X ⟶ Y) (ξ : (General.fibre A).obj X),
      comp (sectorState (I := centralImage (realCentral R)) X ξ)
          (source ((centralImage (realCentral R)).map a)) =
        sectorState Y ((General.fibre A).map a ξ)) ∧
    (∀ (U W : Word L) (i : Word.Index A.F.dim U) (k : Word.Index A.F.dim W),
      comp (source (λ_ (𝟙_ (OldRanges d))).inv)
          (tensorArrow (realCentral R) (wordInto R U i) (wordInto R W k)) =
        comp (wordInto R (U.tensor W) (i, k)) (source (wordSplit R U W))) ∧
    (∀ (X : Ranges A) (ξ : (General.fibre A).obj X) (Z : OldRanges d),
      comp (rightWhisker Z (sectorState (I := centralImage (realCentral R)) X ξ))
          (source (I := centralImage (realCentral R)) (F := General.fibre A)
            (β_ ((centralImage (realCentral R)).obj X) Z).hom) =
        comp (source (I := centralImage (realCentral R)) (F := General.fibre A)
          (β_ (𝟙_ (OldRanges d)) Z).hom)
          (leftWhisker (realCentral R) Z (sectorState (I := centralImage (realCentral R)) X ξ)) ∧
      comp (leftWhisker (realCentral R) Z (sectorState (I := centralImage (realCentral R)) X ξ))
          (source (I := centralImage (realCentral R)) (F := General.fibre A)
            (β_ Z ((centralImage (realCentral R)).obj X)).hom) =
        comp (source (I := centralImage (realCentral R)) (F := General.fibre A)
          (β_ Z (𝟙_ (OldRanges d))).hom)
          (rightWhisker Z (sectorState (I := centralImage (realCentral R)) X ξ))) ∧
    (∀ (U : Word L) (i : Word.Index A.F.dim U),
      (realDaggerFibre R).daggerOpened.adjoint (wordInto R U i) = wordOut R U i) ∧
    (∀ (U : Word L) (i j : Word.Index A.F.dim U),
      comp (wordInto R U i) (wordOut R U j) =
        source ((if i = j then (1 : ℂ) else 0) • 𝟙 (𝟙_ (OldRanges d)))) ∧
    (∀ U : Word L, ∑ i, comp (wordOut R U i) (wordInto R U i) =
      source (𝟙 ((centralImage (realCentral R)).obj (wordRange A U)))) ∧
    (∀ X Y : OldRanges d, Function.Injective
      (source (I := centralImage (realCentral R)) (F := General.fibre A) (X := X) (Y := Y))) ∧
    (∀ b : Hom (centralImage (realCentral R)) (General.fibre A) (𝟙_ (OldRanges d))
      (𝟙_ (OldRanges d)),
      b ≠ 0 → ∃ ψ : Hom (centralImage (realCentral R)) (General.fibre A) (𝟙_ (OldRanges d))
          (𝟙_ (OldRanges d)) →ₗ[ℂ] ℂ,
        ψ (source (𝟙 (𝟙_ (OldRanges d)))) = 1 ∧ (∀ a c, ψ (comp a c) = ψ a * ψ c) ∧
          (∀ a, ψ ((realDaggerFibre R).daggerOpened.adjoint a) = star (ψ a)) ∧ ψ b ≠ 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := adjoinedVectors R unitary rows fin
  exact ⟨h1, h2, h3, h4, fun X ξ Z => adjoinedVectors_pass R X ξ Z, h5, h6, h7, h8, h9⟩

end SymPlGH.Paper.AdjoinedVectors
