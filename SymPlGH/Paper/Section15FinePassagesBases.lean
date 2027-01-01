module

public import SymPlGH.Paper.Section15StepsDoubled
public import SymPlGH.Problem.Masked.MaskedFineBanks

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 15.26 (ii): the two bases of the doubled wire and the passage as a compression of the four-cycle

At a support pair with its two charts, the maps `e_ψ ⊗ e_φ ↦ √f Q_ψ P_φ` (`doubledChart`) and
`e_φ ⊗ e_ψ ↦ √f P_φ Q_ψ` (`doubledChartL`) are unitaries from `F_R ⊗ F_L` and from `F_L ⊗ F_R` onto the algebra
`𝖢 = ⊕_{ℐ,𝒥} P_ℐ Q_𝒥 End(V) P_ℐ Q_𝒥` (`doubledChartL_isometry`, `doubledChartL_range`): the second is the first
read through the adjoint, `P_φ Q_ψ = (Q_ψ P_φ)^*` (`doubledChartL_eq`). The passage of `F_L` through `F_R` is the
compression of the four-cycle by the fine charts (`finePass_eq_compression`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd
open scoped Classical Matrix Kronecker

section Chart

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  (C : MaskedHadamardClassNumbering H S) (D : MaskedHadamardClassNumbering Hᵀ T)

/-- **The second chart**: `e_φ ⊗ e_ψ ↦ √f P_φ Q_ψ` on `F_L ⊗ F_R`. -/
def doubledChartL (w : Matrix (S × T) Unit ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  ((Real.sqrt (fnum S T) : ℝ) : ℂ) • ∑ u, w u () • (fineRowCorner C u.1 * fineColumnCorner D u.2)

/-- The conjugate of a vector of `F_L ⊗ F_R`, read on `F_R ⊗ F_L`. -/
def swapConj (w : Matrix (S × T) Unit ℂ) : Matrix (T × S) Unit ℂ := Matrix.of fun u _ => star (w (u.2, u.1) ())

theorem fineRowCorner_conjTranspose' (φ : S) : (fineRowCorner C φ)ᴴ = fineRowCorner C φ := by
  rw [fineRowCorner_diagonal C φ]; exact C.classDiagonal_conjTranspose φ

/-- **The second chart is the first read through the adjoint**: `χ_L(w) = χ(w̄ swapped)^*`. -/
theorem doubledChartL_eq (w : Matrix (S × T) Unit ℂ) :
    doubledChartL C D w = (doubledChart C D (swapConj w))ᴴ := by
  rw [doubledChart, fineHostRoot_eq_sqrt C D, fineHostMat, doubledChartL, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum]
  have hs : star (((Real.sqrt (fnum S T) : ℝ) : ℂ)) = ((Real.sqrt (fnum S T) : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [hs]
  congr 1
  refine Fintype.sum_equiv (Equiv.prodComm S T) _ _ fun u => ?_
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, fineRowCorner_conjTranspose' C,
    fineColumnCorner_conjTranspose]
  simp [swapConj]

variable (F : MaskedDoubleHadamardForm C) (G : MaskedDoubleHadamardForm D) (hadamard : H.IsHadamard)

include F G hadamard in
/-- **The second chart is an isometry**: `tr (χ_L(w)^* χ_L(v)) = ⟨w, v⟩`. -/
theorem doubledChartL_isometry (w v : Matrix (S × T) Unit ℂ) :
    ((doubledChartL C D w)ᴴ * doubledChartL C D v).trace = (wᴴ * v) () () := by
  rw [doubledChartL_eq, doubledChartL_eq, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm,
    doubledChart_isometry C D F G hadamard]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, swapConj, Matrix.of_apply, star_star]
  refine Fintype.sum_equiv (Equiv.prodComm T S) _ _ fun u => ?_
  simp only [Equiv.prodComm_apply, mul_comm]
  rfl

include F in
/-- `𝖢` is closed under adjoints. -/
theorem doubledAlgebra_conjTranspose_mem (hC : ∀ a b, (C.row a).2 = (C.row b).2 → (D.column a).1 = (D.column b).1)
    (hD : ∀ a b, (D.row a).2 = (D.row b).2 → (C.column a).1 = (C.column b).1) {Y : Matrix (Fin q) (Fin q) ℂ}
    (hY : Y ∈ doubledAlgebra C D) : Yᴴ ∈ doubledAlgebra C D := by
  change ∑ c, fineClassPair C D c * Yᴴ * fineClassPair C D c = Yᴴ
  have hY' : ∑ c, fineClassPair C D c * Y * fineClassPair C D c = Y := hY
  conv_rhs => rw [← hY']
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  simp only [fineClassPair_conjTranspose C D hC hD F, Matrix.mul_assoc]

include F G hadamard in
/-- **The second chart is onto `𝖢`.** -/
theorem doubledChartL_range (hC : ∀ a b, (C.row a).2 = (C.row b).2 → (D.column a).1 = (D.column b).1)
    (hD : ∀ a b, (D.row a).2 = (D.row b).2 → (C.column a).1 = (C.column b).1) (Y : Matrix (Fin q) (Fin q) ℂ) :
    Y ∈ doubledAlgebra C D ↔ ∃ w, doubledChartL C D w = Y := by
  constructor
  · intro hY
    obtain ⟨w', hw'⟩ := (doubledChart_range C D F G hadamard hC hD Yᴴ).1
      (doubledAlgebra_conjTranspose_mem C D F hC hD hY)
    refine ⟨Matrix.of fun u _ => star (w' (u.2, u.1) ()), ?_⟩
    rw [doubledChartL_eq]
    have : swapConj (Matrix.of fun (u : S × T) (_ : Unit) => star (w' (u.2, u.1) ())) = w' := by
      ext u x; simp [swapConj]
    rw [this, hw', Matrix.conjTranspose_conjTranspose]
  · rintro ⟨w, rfl⟩
    rw [doubledChartL_eq]
    exact doubledAlgebra_conjTranspose_mem C D F hC hD
      ((doubledChart_range C D F G hadamard hC hD _).2 ⟨_, rfl⟩)

end Chart

section Pair

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (pair : OddSupportPair R)
  (X : DoubleHadamardCharts P pair.rightSupport pair.leftSupport)

/-- **Lemma 15.26 (ii)**: at a support pair with its two charts, the maps `e_ψ ⊗ e_φ ↦ √f Q_ψ P_φ` and
`e_φ ⊗ e_ψ ↦ √f P_φ Q_ψ` are unitaries from `F_R ⊗ F_L` and from `F_L ⊗ F_R` onto the algebra
`𝖢 = ⊕_{ℐ,𝒥} P_ℐ Q_𝒥 End(V) P_ℐ Q_𝒥` (inner products kept, range `𝖢`); and the passage of `F_L` through `F_R` of
every fine code datum is the compression by the fine charts of the four-cycle (`fineTwist`, the conjugate of
`doubleFineFourCycle`, the four-cycle compressed by the fine charts of the two shores). -/
theorem lemma_15_26_ii (had : (core P).IsHadamard) :
    (∀ w v, ((doubledChart X.right X.left w)ᴴ * doubledChart X.right X.left v).trace = (wᴴ * v) () ()) ∧
    (∀ Y, Y ∈ doubledAlgebra X.right X.left ↔ ∃ w, doubledChart X.right X.left w = Y) ∧
    (∀ ψ φ, doubledChart X.right X.left (Matrix.of fun u (_ : Unit) => if u = (ψ, φ) then 1 else 0) =
      ((Real.sqrt (fnum pair.rightSupport pair.leftSupport) : ℝ) : ℂ) •
        (fineColumnCorner X.left ψ * fineRowCorner X.right φ)) ∧
    (∀ w v, ((doubledChartL X.right X.left w)ᴴ * doubledChartL X.right X.left v).trace = (wᴴ * v) () ()) ∧
    (∀ Y, Y ∈ doubledAlgebra X.right X.left ↔ ∃ w, doubledChartL X.right X.left w = Y) ∧
    (∀ (Xf : SupportFinePalette (core P) pair.rightSupport pair.leftSupport)
      (d : Fine.FineCodeData Xf X.right X.left), finePass d false true = fineTwist X.right X.left) := by
  obtain ⟨-, -, hC, hD, -, -⟩ := pair.classRefinement had X
  refine ⟨doubledChart_isometry X.right X.left X.rightForm X.leftForm had,
    doubledChart_range X.right X.left X.rightForm X.leftForm had hC hD, doubledChart_single X.right X.left,
    doubledChartL_isometry X.right X.left X.rightForm X.leftForm had,
    doubledChartL_range X.right X.left X.rightForm X.leftForm had hC hD,
    fun _ d => finePass_eq_fineTwist X.right X.left d⟩

end Pair

end SymPlGH.Paper.Section15Steps
