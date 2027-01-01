module

public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreCorner
public import SymPlGH.Core.AdjointCompatibleSplitRepresentation
public import SymPlGH.Core.SplitMatrixBlockRepresentation
public import SymPlGH.Core.SupportedBlockMatrixUnits

@[expose] public section

attribute [local simp] Function.swap

/-!
# The centre factors of the tags of the strand from two families of minimal projections

Lemmas 17.8 and 17.19 (left and right multiplication by the unnormalised units give the two centre resolutions
on every wire), Theorem 17.23 (the two neutral even-centre readers), Lemma 17.27 (homogeneous matrix units).

A star subalgebra of endomorphisms of a read word in a pointed category with finite-dimensional morphism spaces is
determined by its fibres at the pairs of labels, so the diagonal matrix units of its fibres give a complete family of
orthogonal self-adjoint idempotents in it with one-dimensional corners (`exists_endProjections`, from
`exists_fibre_minimalProjections`). The same holds for the multiplications by the states of a subspace closed under
the products and the involution (`exists_stateProjections`). For the neutral states of the strand (the states fixed by
the neutral grade factor, `fixedStates`) this gives two families: left projections, self-adjoint for the involution
through the left leg of the cup (`exists_neutralProjectionsL`), and right projections, self-adjoint for the involution
through the right leg (`exists_neutralProjectionsR`). The two involutions agree when the counit is tracial on states,
and then one family serves both sides; in general they differ, so the two families are taken separately.

Products of a left and a right projection are centre factors of grade factors commuting with both families as soon as
the products with the grade factors have rank at most one at every pair of labels (`centreTagsA_of_projections`);
the corner argument supplies the rank bound when the grade-one fibres at the labels are neutral states beside the
labels (`exists_centreTagsA`). That holds at every label with a dual on both sides (`PointedLabels.HasDual`,
`PointedLabels.fixedFibre_eq_stateBeside`), whence the centre factors of the tags of `A`
(`exists_centreTagsA_of_dual`). The two families with their properties keep the row and the column of a corner apart
(`CentrePairsA`, `exists_centrePairsA`, `exists_centrePairsA_of_dual`); their products are the centre factors
(`CentrePairsA.centreTags`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-! ## Products of states as multiplications of states -/

/-- The product of two states is the second multiplied on the left by the first. -/
theorem prodStates_eq_comp_lmulA (z z' : 𝟙_ Q ⟶ R.w αA) :
    prodStates P words R z' z = z ≫ lmulA P words R z' := by
  rw [← unitReadA_lmulA P words R (prodStates P words R z' z), ← lmulA_comp, ← Category.assoc, unitReadA_lmulA]

/-- The product of two states is the first multiplied on the right by the second. -/
theorem prodStates_eq_comp_rmulA (z z' : 𝟙_ Q ⟶ R.w αA) :
    prodStates P words R z z' = z ≫ rmulA P words R z' := by
  rw [← unitReadA_rmulA P words R (prodStates P words R z z'), ← rmulA_comp, ← Category.assoc, unitReadA_rmulA]

/-- **Left multiplication as a linear map of the state.** -/
def lmulLinA : (𝟙_ Q ⟶ R.w αA) →ₗ[ℂ] (R.w αA ⟶ R.w αA) where
  toFun := lmulA P words R
  map_add' := lmulA_add P words R
  map_smul' := lmulA_smul P words R

/-- **Right multiplication as a linear map of the state.** -/
def rmulLinA : (𝟙_ Q ⟶ R.w αA) →ₗ[ℂ] (R.w αA ⟶ R.w αA) where
  toFun := rmulA P words R
  map_add' := rmulA_add P words R
  map_smul' := rmulA_smul P words R

section Projections

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {Lab : Type} [Fintype Lab] [DecidableEq Lab]
  (Pl : PointedLabels d Lab)

/-- **Two families of neutral projections for grade factors** (Lemma 17.19: left and right multiplication by the
unnormalised units give the two centre resolutions on every wire; Lemma 17.27): neutral states `e` whose left
multiplications and neutral states `f` whose right multiplications are complete families of orthogonal
self-adjoint idempotents, each with one-dimensional corners among the multiplications by neutral states
(`cornerL`, `cornerR`) and commuting with the grade factors, such that a grade factor followed by a left and a
right multiplication has rank at most one at every pair of labels (`rank`). The left index is the
row of a corner, the right index its column. -/
structure CentrePairsA {D : ℕ} (gr : Fin D → (R.w αA ⟶ R.w αA)) (t₀ : Fin D) {n m : ℕ}
    (e : Fin n → (𝟙_ Q ⟶ R.w αA)) (f : Fin m → (𝟙_ Q ⟶ R.w αA)) : Prop where
  neutralL : ∀ k, e k ≫ gr t₀ = e k
  idemL : ∀ k, lmulA P words R (e k) ≫ lmulA P words R (e k) = lmulA P words R (e k)
  orthL : ∀ k k', k ≠ k' → lmulA P words R (e k) ≫ lmulA P words R (e k') = 0
  adjL : ∀ k, d.adjoint (lmulA P words R (e k)) = lmulA P words R (e k)
  totalL : ∑ k, lmulA P words R (e k) = 𝟙 _
  cornerL : ∀ k s, s ≫ gr t₀ = s → ∃ c : ℂ,
    lmulA P words R (e k) ≫ lmulA P words R s ≫ lmulA P words R (e k) = c • lmulA P words R (e k)
  neutralR : ∀ k, f k ≫ gr t₀ = f k
  idemR : ∀ k, rmulA P words R (f k) ≫ rmulA P words R (f k) = rmulA P words R (f k)
  orthR : ∀ k k', k ≠ k' → rmulA P words R (f k) ≫ rmulA P words R (f k') = 0
  adjR : ∀ k, d.adjoint (rmulA P words R (f k)) = rmulA P words R (f k)
  totalR : ∑ k, rmulA P words R (f k) = 𝟙 _
  cornerR : ∀ k s, s ≫ gr t₀ = s → ∃ c : ℂ,
    rmulA P words R (f k) ≫ rmulA P words R s ≫ rmulA P words R (f k) = c • rmulA P words R (f k)
  commL : ∀ t k, gr t ≫ lmulA P words R (e k) = lmulA P words R (e k) ≫ gr t
  commR : ∀ t k, gr t ≫ rmulA P words R (f k) = rmulA P words R (f k) ≫ gr t
  rank : ∀ t k k' a b, (R.fibreMor Pl (gr t ≫ lmulA P words R (e k) ≫ rmulA P words R (f k')) a b).rank ≤ 1

end Projections

end SymPlGH.Evaluation.Ordinary.Palette
