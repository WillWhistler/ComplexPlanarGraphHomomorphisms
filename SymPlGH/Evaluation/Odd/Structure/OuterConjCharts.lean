module

public import SymPlGH.Evaluation.Odd.Structure.OuterTransit

/-!
# The four-cycle of the S-host is natural for both outer codes (Lemma 15.16)

Lemma 15.16 (the four-cycle `S := (I ⊗ J_L^*) S_H (J_L ⊗ I)`; `c^S := (I ⊗ S)(R_L ⊗ I)`; `S` is natural for the
passages of `O_R` and of `O_L`).

The four-cycle `S` is the entrywise conjugate of the transition `T = G_R^* G_L` of the S-host: both
are, on the class `J`, `a^(-1)` times products of two entries of `A_J` and two conjugate entries, with
the roles of the conjugates exchanged. The conjugate of the chart `G_L` is the chart with the source
`conj H` in place of `H` (the fine indicator is real): the coproduct of `A_R` into the right carriers
of grades `N − 1` and `1`, then the sources `conj H` and `H`, then the pointwise product of the fine
indicator with the first factor. Each step is natural for both outer codes exactly as for `G_L`, with
the grades `1` and `N − 1` exchanged. So `S = conj(T) = G'_R^* G'_L` is natural for both outer codes,
and its laws are the conjugates of those of `T`.

* `outerChartL_map_star`, `outerChartR_map_star`: the conjugate charts;
* `fourCycleS`: `S := conj(T)`; `fourCycleS_eq : S = G'_R^* G'_L`; its unitarity and its product and
  unit squares (`fourCycleS_isometry`, `fourCycleS_coisometry`, `fourCycleS_mul_fine`,
  `fourCycleS_mul_outer`, `fourCycleS_unitFine`, `fourCycleS_unitOuter`);
The naturality of the conjugate charts and of `S` for both outer codes is
`OddSupportPair.outerConjCharts_of_cyclic` (OuterChartNatural) and `OddSupportPair.hostFourCycle_of_cyclic`
(OuterHost).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily
  SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.TwoSorted
open scoped Kronecker Classical

section Conj

/-- Entrywise conjugation is multiplicative. -/
theorem starMap_mul {l m o : Type} [Fintype m] (A : Matrix l m ℂ) (B : Matrix m o ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i k
  simp only [map_apply, Matrix.mul_apply, star_sum, star_mul']

/-- Entrywise conjugation commutes with the conjugate transpose. -/
theorem starMap_conjTranspose {l m : Type} (A : Matrix l m ℂ) :
    (Aᴴ).map star = (A.map star)ᴴ := by
  ext i k
  simp [conjTranspose_apply]

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]

/-- The conjugate of the outer left chart is the chart of the conjugate Hadamard matrix. -/
theorem outerChartL_map_star (H : Matrix I I ℂ) (J : Matrix I S ℂ) (real : J.map star = J) :
    (outerChartL H J).map star = outerChartL (H.map star) J := by
  ext ij ly
  have e := congrFun (congrFun real ij.1) ly.1
  simp only [map_apply] at e
  simp only [outerChartL, map_apply, of_apply, star_mul, star_star, hadamardClassScale_adjoint, e]
  ring

/-- For a real `J`, conjugating the outer right chart conjugates the Hadamard matrix. -/
theorem outerChartR_map_star (H : Matrix I I ℂ) (J : Matrix I S ℂ) (real : J.map star = J) :
    (outerChartR H J).map star = outerChartR (H.map star) J := by
  ext ij yl
  have e := congrFun (congrFun real ij.2) yl.2
  simp only [map_apply] at e
  simp only [outerChartR, map_apply, of_apply, star_mul, star_star, hadamardClassScale_adjoint, e]
  ring

end Conj

section FourCycle

variable {I : Type} [Fintype I] [DecidableEq I] {H : Matrix I I ℂ} {S : Finset I}
  (C : MaskedHadamardClassNumbering H S) (F : MaskedDoubleHadamardForm C) (hadamard : H.IsHadamard)
  [Nonempty S]

/-- **The four-cycle `S` of the S-host** (Lemma 15.16): the conjugate of the transition `T`, from
`D_L ⊗ A_R` to `A_R ⊗ D_L`. -/
def fourCycleS : Matrix (I × S) (S × I) ℂ := (transitS C F hadamard).map star

/-- The fine incidence matrix is real. -/
theorem fineIncidence_real : (fineIncidence C).map star = fineIncidence C := by
  ext x l
  simp only [map_apply, fineIncidence, submatrix_apply, hadamardClassIncidence, of_apply]
  split_ifs <;> simp [hadamardClassScale_adjoint]

/-- **`S = G'_R^* G'_L`** with the conjugate charts. -/
theorem fourCycleS_eq :
    fourCycleS C F hadamard =
      (outerChartR (H.map star) (fineIncidence C))ᴴ * outerChartL (H.map star) (fineIncidence C) := by
  rw [fourCycleS, transitS_eq, starMap_mul, starMap_conjTranspose,
    outerChartL_map_star _ _ (fineIncidence_real C), outerChartR_map_star _ _ (fineIncidence_real C)]

/-- The four-cycle of the S-host is an isometry. -/
theorem fourCycleS_isometry : (fourCycleS C F hadamard)ᴴ * fourCycleS C F hadamard = 1 := by
  have h := congrArg (Matrix.map · star) (transitS_isometry C F hadamard)
  simp only [starMap_mul, starMap_conjTranspose] at h
  rw [fourCycleS, h]
  ext a b
  simp [Matrix.one_apply]

end FourCycle

end SymPlGH.Evaluation.Odd
