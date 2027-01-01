module

public import SymPlGH.Evaluation.Odd.Detectors.AmbientSums
public import SymPlGH.Literature.CompactOpeningRegularRepresentation

/-!
# Positivity and finiteness of the ambient of the detectors (Section 44)

Section 44 (the natural category is a positive rigid dagger tensor category with finite-dimensional
Hom spaces, its arrows being finite-dimensional spaces of maps): the faithful positive
functionals and the finite dimension of the ambient Hom spaces restrict. The ambient of the odd
detectors (finite sums of chain words) inherits them from the opened category:

* `Words.rowState`, `Words.finiteDimensional`, `Words.unit_ne_zero`: on the chain words, the
  functionals, Hom spaces and unit of the opened category;
* `Envelope.rowState`: on a finite sum, the sum over the summands of the functionals at the
  diagonal blocks; positivity and faithfulness hold blockwise;
* `Envelope.finiteDimensional`, `Envelope.unit_ne_zero`;
* `ambient_rows`, `ambient_finiteDimensional`, `ambient_unit_ne_zero`: the decision side's
  section D obligations for `ChainData.Ambient`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.CompactOpening
open scoped Classical ComplexOrder

universe u v

namespace Envelope

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable (d : MonoidalDagger C)

/-- The diagonal block of a matrix, as a linear map. -/
def diagBlock {P : Mat_ C} (i : P.ι) : (P ⟶ P) →ₗ[ℂ] (P.X i ⟶ P.X i) where
  toFun a := a i i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A complex number equal to its conjugate is real. -/
theorem real_of_hermitian {z : ℂ} (h : z = star z) : z = (z.re : ℂ) := by
  apply Complex.ext
  · simp
  · have := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at this
    simp; linarith

/-- **The row states of a finite sum**: the sum of the row states of the summands at the diagonal
blocks. -/
def rowState (rows : ∀ X : C, d.toComplexDagger.RowState X) (P : Mat_ C) :
    (monoidalDagger d).toComplexDagger.RowState P where
  functional := ∑ i, (rows (P.X i)).functional ∘ₗ diagBlock i
  hermitian a := by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (rows (P.X i)).hermitian (a i i)
  positive X f := by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    change 0 ≤ ((rows (P.X i)).functional (∑ k, f i k ≫ d.adjoint (f i k))).re
    rw [map_sum, Complex.re_sum]
    exact Finset.sum_nonneg fun k _ => (rows (P.X i)).positive _ (f i k)
  faithful X f h := by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply] at h
    have term : ∀ i k, (rows (P.X i)).functional (f i k ≫ d.adjoint (f i k)) = 0 := by
      have nonneg : ∀ i k, 0 ≤ ((rows (P.X i)).functional (f i k ≫ d.adjoint (f i k))).re :=
        fun i k => (rows (P.X i)).positive _ (f i k)
      have hre := congrArg Complex.re h
      simp only [Complex.re_sum, Complex.zero_re] at hre
      change ∑ i, ((rows (P.X i)).functional (∑ k, f i k ≫ d.adjoint (f i k))).re = 0 at hre
      simp only [map_sum, Complex.re_sum] at hre
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun k _ => nonneg i k).mp hre
      intro i k
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => nonneg i k).mp
        (hi i (Finset.mem_univ _)) k (Finset.mem_univ _)
      have real : (rows (P.X i)).functional (f i k ≫ d.adjoint (f i k)) =
          star ((rows (P.X i)).functional (f i k ≫ d.adjoint (f i k))) := by
        rw [← (rows (P.X i)).hermitian, d.adjoint_comp, d.adjoint_adjoint]
      rw [real_of_hermitian real, hk, Complex.ofReal_zero]
    apply Mat_.hom_ext
    intro i k
    exact (rows (P.X i)).faithful _ (f i k) (term i k)

/-- Hom spaces of the matrix envelope are finite-dimensional when those of `C` are. -/
theorem finiteDimensional (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (X Y : Mat_ C) :
    FiniteDimensional ℂ (X ⟶ Y) := by
  change FiniteDimensional ℂ (∀ i j, X.X i ⟶ Y.X j)
  infer_instance

end Envelope

namespace Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- The row states of the chain words. -/
def rowState (rows : ∀ X : C, d.toComplexDagger.RowState X) (P : D.Words) :
    (monoidalDagger D).toComplexDagger.RowState P where
  functional := (rows (D.wordRead P)).functional ∘ₗ
    (InducedCategory.homLinearEquiv (R := ℂ)).toLinearMap
  hermitian a := (rows (D.wordRead P)).hermitian a.hom
  positive _X f := (rows (D.wordRead P)).positive _ f.hom
  faithful _X f h := InducedCategory.hom_ext ((rows (D.wordRead P)).faithful _ f.hom h)

/-- Hom spaces of the detector words are finite-dimensional when those of `C` are. -/
theorem finiteDimensional (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (X Y : D.Words) :
    FiniteDimensional ℂ (X ⟶ Y) :=
  LinearEquiv.finiteDimensional (InducedCategory.homLinearEquiv (R := ℂ)).symm

end Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

/-- **Finite dimension of the Hom spaces of the ambient.** -/
theorem ambient_finiteDimensional (D : ChainData d act)
    (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (X Y : D.Ambient) :
    FiniteDimensional ℂ (X ⟶ Y) :=
  Envelope.finiteDimensional (Words.finiteDimensional D fin) X Y

/-- **The unit of the ambient is nonzero.** -/
theorem ambient_unit_ne_zero (D : ChainData d act) (ne : 𝟙 (𝟙_ C) ≠ 0) :
    𝟙 (𝟙_ D.Ambient) ≠ 0 := by
  intro h
  apply ne
  have := congrArg (fun f : 𝟙_ D.Ambient ⟶ 𝟙_ D.Ambient => (f () ()).hom) h
  rw [Mat_.id_apply_self] at this
  exact this

end SymPlGH.Evaluation.Odd.Detectors
