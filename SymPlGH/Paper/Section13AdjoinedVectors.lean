module

public import SymPlGH.Tensor.Symmetry.RealColumnTensor

/-!
# The adjoined vectors of ordinary coordinates

Let `R` be a realization of a range alphabet `A` (a family with ordinary coordinates: every word `U`
has the space of coordinate vectors `ℂ^U`, the passage is the plain exchange, the cups are the
standard ones) inside a larger symmetric linear calculus `C` with adjoints and finite-dimensional
spaces of maps. The opening of `R` adjoins, for every range `X` of the family and every coordinate
vector `ξ` of `X`, a vector `v_X(ξ)` on `X` (`sectorState X ξ`); on a word `U` at the standard basis
vector `e_i` it is the column `v_U(e_i)` (`wordInto R U i`), with costate `w_U(e_i)`
(`wordOut R U i`).

The single statement `adjoinedVectors` collects what the adjoined vectors satisfy:

* `v_X(ξ)` is linear in `ξ`;
* the maps of the family carry them as the coordinates prescribe: `f ∘ v_X(ξ) = v_Y(ω(f) ξ)`;
* on strings they are multiplicative: `v_{UW}(e_i ⊗ e_k)` is `v_U(e_i) ⊗ v_W(e_k)`;
* the costate is the adjoint, `v_U(e_i)^* = w_U(e_i)`, the columns are orthonormal,
  `v_U(e_j)^* v_U(e_i) = δ_{ij}`, and they resolve the identity, `∑_i v_U(e_i) v_U(e_i)^* = 1_U`;
* the old calculus embeds in the enlarged one;
* the closed diagrams of the enlarged calculus are separated by unital multiplicative functionals
  that commute with the adjoint.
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

variable (unitary : ∀ X Y : C, d.adjoint (β_ X Y).hom = (β_ X Y).inv)
  (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))

include unitary rows fin in
/-- **Adjoining ordinary coordinates** (13.22): the adjoined vectors `v_X(ξ)` of the opening of a
realization are linear in `ξ`, carried by the maps of the family as the coordinates prescribe,
multiplicative on strings, with the costates as adjoints; the columns of every word are orthonormal
and resolve its identity; the old calculus embeds; and the closed diagrams are separated by unital
multiplicative functionals commuting with the adjoint. -/
theorem adjoinedVectors :
    -- linear in the coordinate vector
    (∀ (X : Ranges A) (ξ ζ : (General.fibre A).obj X),
      sectorState (I := centralImage (realCentral R)) X (ξ + ζ) =
        sectorState (I := centralImage (realCentral R)) X ξ +
          sectorState (I := centralImage (realCentral R)) X ζ) ∧
    (∀ (X : Ranges A) (c : ℂ) (ξ : (General.fibre A).obj X),
      sectorState (I := centralImage (realCentral R)) X (c • ξ) =
        c • sectorState (I := centralImage (realCentral R)) X ξ) ∧
    -- carried by the maps of the family as the coordinates prescribe
    (∀ {X Y : Ranges A} (a : X ⟶ Y) (ξ : (General.fibre A).obj X),
      comp (sectorState (I := centralImage (realCentral R)) X ξ)
          (source ((centralImage (realCentral R)).map a)) =
        sectorState Y ((General.fibre A).map a ξ)) ∧
    -- multiplicative on strings
    (∀ (U W : Word L) (i : Word.Index A.F.dim U) (k : Word.Index A.F.dim W),
      comp (source (λ_ (𝟙_ (OldRanges d))).inv)
          (tensorArrow (realCentral R) (wordInto R U i) (wordInto R W k)) =
        comp (wordInto R (U.tensor W) (i, k)) (source (wordSplit R U W))) ∧
    -- the costate is the adjoint
    (∀ (U : Word L) (i : Word.Index A.F.dim U),
      (realDaggerFibre R).daggerOpened.adjoint (wordInto R U i) = wordOut R U i) ∧
    -- orthonormal
    (∀ (U : Word L) (i j : Word.Index A.F.dim U),
      comp (wordInto R U i) (wordOut R U j) =
        source ((if i = j then (1 : ℂ) else 0) • 𝟙 (𝟙_ (OldRanges d)))) ∧
    -- a resolution of the identity
    (∀ U : Word L, ∑ i, comp (wordOut R U i) (wordInto R U i) =
      source (𝟙 ((centralImage (realCentral R)).obj (wordRange A U)))) ∧
    -- the old calculus embeds
    (∀ X Y : OldRanges d, Function.Injective
      (source (I := centralImage (realCentral R)) (F := General.fibre A) (X := X) (Y := Y))) ∧
    -- the closed diagrams are separated by characters
    (∀ b : Hom (centralImage (realCentral R)) (General.fibre A) (𝟙_ (OldRanges d))
      (𝟙_ (OldRanges d)),
      b ≠ 0 → ∃ ψ : Hom (centralImage (realCentral R)) (General.fibre A) (𝟙_ (OldRanges d))
          (𝟙_ (OldRanges d)) →ₗ[ℂ] ℂ,
        ψ (source (𝟙 (𝟙_ (OldRanges d)))) = 1 ∧ (∀ a c, ψ (comp a c) = ψ a * ψ c) ∧
          (∀ a, ψ ((realDaggerFibre R).daggerOpened.adjoint a) = star (ψ a)) ∧ ψ b ≠ 0) := by
  refine ⟨fun X ξ ζ => of_add_right _ _ _ _, fun X c ξ => of_smul_right _ _ _ _,
    fun a ξ => sectorState_comp_source_map R a ξ, fun U W i k => wordInto_tensor R U W i k,
    fun U i => daggerOpened_wordInto R U i, fun U i j => wordInto_comp_out R U i j,
    fun U => sum_wordOut_comp_into R U, fun X Y => ?_,
    fun b hb => exists_realFunctional R unitary rows fin b hb⟩
  exact source_injective (I := centralImage (realCentral R)) (F := General.fibre A)
    (X := X) (Y := Y) realSectors (SimpleSector.ofScalarSimpleIso _ General.unit_scalarSimple).symm

end SymPlGH.Paper.AdjoinedVectors
