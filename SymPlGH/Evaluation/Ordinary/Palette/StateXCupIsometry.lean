module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutUnitLawsCup

/-!
# The cup of an odd letter is an isometry

Lemma 17.20,
Theorem 17.23 (the cup of `X^∨ X` realizes `(j^∨ ⊗ j) Δ`).

In host coordinates the cup of an odd letter is COPY between the two charts (`stateExp_cupDiagS`). The charts are
isometries (`oddChartOf_iso`) and COPY is an isometry (`classCopy_iso`), so the cup is an isometry in the palette
(`cupDiagS_iso`) and at every reading (`cupReadX_iso`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

/-- **COPY is an isometry.** -/
theorem classCopy_iso {n : ℕ} : (classCopy (n := n))ᴴ * classCopy (n := n) = 1 := by
  ext C D
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, classCopy, Fintype.sum_prod_type, Matrix.one_apply]
  by_cases h : C = D
  · subst h
    rw [Finset.sum_eq_single C (fun x _ hx => by simp [hx]) (by simp)]
    rw [Finset.sum_eq_single C (fun x _ hx => by simp [hx]) (by simp)]
    simp
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hx : x = C
    · subst hx
      by_cases hy : y = x
      · subst hy; simp [h]
      · simp [hy]
    · simp [hx]

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M₀ x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- **The cup of an odd letter is an isometry in the palette.** -/
theorem cupDiagS_iso (o : Bool) :
    (statePalette P words).read' (.comp (cupDiagS P words o) (.adjoint (cupDiagS P words o))) =
      (statePalette P words).read' (.id _) := by
  apply stateExp_injective
  rw [stateExp_read'_comp, stateExp_read'_adjoint, stateExp_cupDiagS, stateExp_read'_id, stateRange_even]
  set C := classCopy (n := L.order)
  set J := oddChartOf P o ⊗ₖ oddChartOf P (!o)
  have hJ : Jᴴ * J = 1 := by
    simp only [J, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, oddChartOf_iso,
      Matrix.one_kronecker_one]
  calc (J * C)ᴴ * (J * C) = Cᴴ * (Jᴴ * J) * C := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hJ, Matrix.mul_one, classCopy_iso]

section Reading

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))

/-- **The cup of an odd letter is an isometry at every reading.** -/
theorem cupReadX_iso (o : Bool) : cupReadX P words R o ≫ d.adjoint (cupReadX P words R o) = 𝟙 _ := by
  have h := diag_eq_of_read' P words R (cupDiagS_iso P words o)
  simp only [GeneratedReading.diag] at h
  unfold cupReadX
  rw [d.adjoint_comp, R.e_unitary, Category.assoc, Iso.hom_inv_id_assoc]
  exact h

end Reading

end SymPlGH.Evaluation.Ordinary.Palette
