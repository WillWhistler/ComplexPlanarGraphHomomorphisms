module

public import SymPlGH.Paper.Section13PassingAdjoinedVectors

/-!
# Lemma 13.33 as printed

Adjoining ordinary coordinates to a calculus that need not be symmetric, with all clauses of the
lemma: `passingAdjoinedVectors` together with clause (d) in the printed form, the adjoint of
`v_U(ξ)` is `r_U^* (v_{U*}(ξ̄) ⊗ 1)` for every range `U` and every coordinate vector `ξ`, and
clause (g) with the commutativity of the closed diagrams.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OneSided

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.General SymPlGH.CompactOpening
open SymPlGH.ComplexDagger SymPlGH.NeutralReconstruction SymPlGH.Tensor.Symmetry
open scoped Matrix

universe u v

variable {L : Type} {A : RangeAlphabet L}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

attribute [local instance] karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger C} (R : PassingRealization A d)

/-- **Clause (d) of Lemma 13.33**: the adjoint of the adjoined vector `v_X(ξ)` is the map
`r_X^* (v_{X*}(ξ̄) ⊗ 1)` from `X` to the empty string, with `r_X^*` the cap of `X`. -/
theorem passing_adjoint_sectorState (X : Ranges A) (ξ : (General.fibre A).obj X) :
    (passingDaggerFibre R).daggerOpened.adjoint (sectorState (I := centralImage (largeCentral R)) X ξ) =
      comp (comp (source (λ_ ((centralImage (largeCentral R)).obj X)).inv)
          (rightWhisker ((centralImage (largeCentral R)).obj X)
            (sectorState (I := centralImage (largeCentral R)) (Xᘁ)
              ((passingDaggerFibre R).vectors.conjugate X ξ))))
        (source (Functor.LaxMonoidal.μ (centralImage (largeCentral R)) (Xᘁ) X ≫
          (centralImage (largeCentral R)).map (ε_ X (Xᘁ)) ≫
            Functor.OplaxMonoidal.η (centralImage (largeCentral R)))) := by
  rw [of_factor_through_state]
  exact openedAdjoint_sectorState (passingDaggerFibre R) X ξ

variable (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))

set_option maxHeartbeats 400000 in
include rows fin in
/-- **Lemma 13.33 (adjoining ordinary coordinates)**, for a scalar calculus with ordinary
coordinates that passes a calculus which need not be symmetric. The adjoined vectors `v_X(ξ)` are
(a) linear in `ξ`; (b) carried by the maps of the small calculus as the coordinates prescribe;
(c) multiplicative on strings; (d) their adjoints are `r_U^* (v_{U*}(ξ̄) ⊗ 1)`, and on a word the
costate is the adjoint of the column; (e) the columns of every word are orthonormal and resolve its
identity; (f) the large calculus embeds; (g) the closed diagrams form a commutative algebra with an
adjoint, whose characters (unital multiplicative functionals commuting with the adjoint) separate
its elements; (h) the adjoined vectors pass every wire of the large calculus unchanged. -/
theorem passingAdjoinedVectors_printed :
    -- linear in the coordinate vector
    (∀ (X : Ranges A) (ξ ζ : (General.fibre A).obj X),
      sectorState (I := centralImage (largeCentral R)) X (ξ + ζ) =
        sectorState (I := centralImage (largeCentral R)) X ξ +
          sectorState (I := centralImage (largeCentral R)) X ζ) ∧
    (∀ (X : Ranges A) (c : ℂ) (ξ : (General.fibre A).obj X),
      sectorState (I := centralImage (largeCentral R)) X (c • ξ) =
        c • sectorState (I := centralImage (largeCentral R)) X ξ) ∧
    -- carried by the maps of the small calculus as the coordinates prescribe
    (∀ {X Y : Ranges A} (a : X ⟶ Y) (ξ : (General.fibre A).obj X),
      comp (sectorState (I := centralImage (largeCentral R)) X ξ)
          (source ((centralImage (largeCentral R)).map a)) =
        sectorState Y ((General.fibre A).map a ξ)) ∧
    -- multiplicative on strings
    (∀ (U W : Word L) (i : Word.Index A.F.dim U) (k : Word.Index A.F.dim W),
      comp (source (λ_ (𝟙_ (LargeRanges d))).inv)
          (tensorArrow (largeCentral R) (passingWordInto R U i) (passingWordInto R W k)) =
        comp (passingWordInto R (U.tensor W) (i, k)) (source (passingWordSplit R U W))) ∧
    -- the costate is the adjoint
    (∀ (U : Word L) (i : Word.Index A.F.dim U),
      (passingDaggerFibre R).daggerOpened.adjoint (passingWordInto R U i) = passingWordOut R U i) ∧
    -- (d) the adjoint is `r_U^* (v_{U*}(ξ̄) ⊗ 1)`, with the cap `r_U^*` of `U` the adjoint of its cup
    (∀ (X : Ranges A) (ξ : (General.fibre A).obj X),
      (passingDaggerFibre R).daggerOpened.adjoint (sectorState (I := centralImage (largeCentral R)) X ξ) =
        comp (comp (source (λ_ ((centralImage (largeCentral R)).obj X)).inv)
            (rightWhisker ((centralImage (largeCentral R)).obj X)
              (sectorState (I := centralImage (largeCentral R)) (Xᘁ)
                ((passingDaggerFibre R).vectors.conjugate X ξ))))
          (source (Functor.LaxMonoidal.μ (centralImage (largeCentral R)) (Xᘁ) X ≫
            (centralImage (largeCentral R)).map (ε_ X (Xᘁ)) ≫
              Functor.OplaxMonoidal.η (centralImage (largeCentral R))))) ∧
    -- orthonormal
    (∀ (U : Word L) (i j : Word.Index A.F.dim U),
      comp (passingWordInto R U i) (passingWordOut R U j) =
        source ((if i = j then (1 : ℂ) else 0) • 𝟙 (𝟙_ (LargeRanges d)))) ∧
    -- a resolution of the identity
    (∀ U : Word L, ∑ i, comp (passingWordOut R U i) (passingWordInto R U i) =
      source (𝟙 ((centralImage (largeCentral R)).obj (wordRange A U)))) ∧
    -- the large calculus embeds
    (∀ X Y : LargeRanges d, Function.Injective
      (source (I := centralImage (largeCentral R)) (F := General.fibre A) (X := X) (Y := Y))) ∧
    -- the closed diagrams form a commutative algebra
    (∀ a c : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d)) (𝟙_ (LargeRanges d)),
      comp a c = comp c a) ∧
    -- the closed diagrams are separated by characters
    (∀ b : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d)) (𝟙_ (LargeRanges d)),
      b ≠ 0 → ∃ ψ : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d))
          (𝟙_ (LargeRanges d)) →ₗ[ℂ] ℂ,
        ψ (source (𝟙 (𝟙_ (LargeRanges d)))) = 1 ∧ (∀ a c, ψ (comp a c) = ψ a * ψ c) ∧
          (∀ a, ψ ((passingDaggerFibre R).daggerOpened.adjoint a) = star (ψ a)) ∧ ψ b ≠ 0) ∧
    -- the adjoined vectors pass every wire of the large calculus unchanged
    (∀ (X : Ranges A) (ξ : (General.fibre A).obj X) (Z : LargeRanges d),
      comp (rightWhisker Z (sectorState (I := centralImage (largeCentral R)) X ξ))
          (source (I := centralImage (largeCentral R)) (F := General.fibre A)
            (centralPassage (largeCentral R) X Z).hom) =
        comp (source (I := centralImage (largeCentral R)) (F := General.fibre A) ((λ_ Z).hom ≫ (ρ_ Z).inv))
          (leftWhisker (largeCentral R) Z (sectorState (I := centralImage (largeCentral R)) X ξ))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := passingAdjoinedVectors R rows fin
  exact ⟨h1, h2, h3, h4, h5, passing_adjoint_sectorState R, h6, h7, h8,
    fun a c => unit_comp_comm (largeCentral R) (General.fibre A) a c, h9, h10⟩

end SymPlGH.Paper.OneSided

