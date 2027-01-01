module

public import SymPlGH.Paper.Section15StepsLiftsReadout

/-!
# Section 15.11, group D8: the readout of a single fine letter (Lemma 15.46)

The action `ȷ : D → E_c` of a fine wire on the leg (Lemma 15.46, proof): for `F_L` the multiplication of the
leg `V` by the indicator function of a fine class of rows, a diagonal matrix of `V Vᵛ`; for `F_R` the same for
the fine classes of columns transported by the edge. With the lists adjoined, `ȷ(d)` is the vector `𝟙 ⊗ ȷ(d)`
cut by the place. The readout of a letter is `J = ε (1_H ⊗ ȷ ⊗ 1_M) : H ⊗ D ⊗ M → 𝒩 ⊗ Vᵛ V Vᵛ V`.

* `classDiag b φ`: the matrix on `V` of the fine class `φ` of the side `b`.
* `jmathVec l φ`: `ȷ(e_φ)` as a vector of `V Vᵛ`, the same for a dual letter (turned into a letter by the
  cups of the fine classes).
* `jmath l`: `ȷ : D → 𝒩 ⊗ V Vᵛ`, cut by the place.
* `letterReadout l`: `J = ε_{Vᵛ V Vᵛ, V} (ε_{Vᵛ, V Vᵛ} (1_H ⊗ ȷ) ⊗ 1_M)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  (M : pair.ShoreMatrices C finite charts) (d : FineCodeData M.X charts.right charts.left)
  {N : ℕ} (sort : Fin N → Bool) (pc : CodeFamily.Tup (shoreFamily M) sort → ℂ)

local notation "G" => CodeFamily.Tup (shoreFamily M) sort

/-- **The normalised edge** `q^{-1/2} H` of the presentation. -/
def normEdge : Matrix (Fin q) (Fin q) ℂ := ((Real.sqrt q : ℝ) : ℂ)⁻¹ • core D.presentation

/-- **The matrix of a fine class on the leg**: for the side `false` (`F_L`) the diagonal projection onto the
rows of the fine class `φ`; for the side `true` (`F_R`) the diagonal projection onto the columns of the fine
class, transported by the edge. -/
def classDiag : (b : Bool) → fineWire d b → Matrix (Fin q) (Fin q) ℂ
  | false, φ => Matrix.diagonal fun x => if (charts.right.row x).2 = φ then 1 else 0
  | true, ψ => normEdge (D := D) * Matrix.diagonal (fun x => if (charts.left.row x).2 = ψ then 1 else 0) *
      (normEdge (D := D))ᴴ

/-- **`ȷ(e_φ)` as a vector of `V Vᵛ`**: the matrix of the fine class, a tensor `y ⊗ η` of `V ⊗ Vᵛ` being the
matrix `y ηᵀ`. A dual letter is turned into a letter by the cups of the fine classes first (Lemma 15.46), so
it has the same vector. -/
def jmathVec (l : FineLetter) (φ : fineWire d l.1) : strType q [true, false] → ℂ := fun w =>
  classDiag M d l.1 φ w.1 w.2.1

/-- **The action `ȷ` of a fine letter on the leg**, with the lists adjoined: `𝟙 ⊗ ȷ(e_φ)` cut by the place,
a map `D → 𝒩 ⊗ V Vᵛ`. -/
def jmath (l : FineLetter) : Matrix (G × strType q [true, false]) (fineWire d l.1) ℂ :=
  returning (shoreKindCharts M) sort pc [true, false] *
    Matrix.of fun (z : G × strType q [true, false]) (φ : fineWire d l.1) =>
      (shoreFamily M).frameUnit sort z.1 * jmathVec M d l φ z.2

/-- **The readout of a single fine letter** `J = ε (1_H ⊗ ȷ ⊗ 1_M) : H ⊗ D ⊗ M → 𝒩 ⊗ Vᵛ V Vᵛ V`. -/
def letterReadout (l : FineLetter) :
    Matrix (G × strType q realString)
      ((G × strType q [false]) × (fineWire d l.1 × (G × strType q [true]))) ℂ :=
  (strConcatTo (shoreKindCharts M) sort [false, true, false] [true] realString rfl *
    ((strConcatTo (shoreKindCharts M) sort [false] [true, false] [false, true, false] rfl *
        ((1 : Matrix (G × strType q [false]) (G × strType q [false]) ℂ) ⊗ₖ jmath M d sort pc l)) ⊗ₖ
      (1 : Matrix (G × strType q [true]) (G × strType q [true]) ℂ))).submatrix id
    (Equiv.prodAssoc (G × strType q [false]) (fineWire d l.1) (G × strType q [true])).symm

/-- **The normalised edge is unitary**: `C̃ C̃^* = 1`. -/
theorem normEdge_mul_conjTranspose (had : (core D.presentation).IsHadamard) (positive : 0 < q) :
    normEdge (D := D) * (normEdge (D := D))ᴴ = 1 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast positive
  have hs : ((Real.sqrt q : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hq).ne'
  have hss : ((Real.sqrt q : ℝ) : ℂ) * ((Real.sqrt q : ℝ) : ℂ) = (q : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hq.le]; push_cast; rfl
  rw [normEdge, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, had.mul_conjTranspose, smul_smul,
    Fintype.card_fin]
  have hst : star (((Real.sqrt q : ℝ) : ℂ)⁻¹) = ((Real.sqrt q : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [hst, smul_smul]
  convert one_smul ℂ (1 : Matrix (Fin q) (Fin q) ℂ) using 2
  field_simp
  rw [pow_two, hss]

/-- **The matrices of the fine classes of a side add up to the identity of the leg.** -/
theorem classDiag_sum (had : (core D.presentation).IsHadamard) (positive : 0 < q) (b : Bool) :
    ∑ φ : fineWire d b, classDiag M d b φ = 1 := by
  cases b with
  | false =>
    ext x y
    simp only [classDiag, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : x = y
    · subst h; simp [Finset.sum_ite_eq']
    · simp [h]
  | true =>
    have hd : ∑ ψ : fineWire d true, Matrix.diagonal (fun x => if (charts.left.row x).2 = ψ then (1 : ℂ) else 0) = 1 := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases h : x = y
      · subst h; simp [Finset.sum_ite_eq']
      · simp [h]
    simp only [classDiag, ← Finset.sum_mul, ← Finset.mul_sum, hd, Matrix.mul_one]
    exact normEdge_mul_conjTranspose had positive

end SymPlGH.Paper.Section15Steps
