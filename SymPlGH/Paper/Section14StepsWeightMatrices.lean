module

public import SymPlGH.Paper.Section14StepsRuns

/-!
# The matrices of a weight (Section 14.6, Lemma 14.18, the part `The matrices of the weight')

Let `A = C^{∘a}` and `B = C^{∘b}` be Hadamard matrices of order `n` (rows the left colours, columns the
right colours), and `f` a weight of the right side. With `C̃^{(u)} = C^{∘u}/√n`,
`T = C̃^{(a)} diag(f) C̃^{(b)*} = n⁻¹ A diag(f) B^*` (`Tm`) and, for a right colour `y`,
`V_y(x, z) = T(x, z) ρ^{ab}_{xz}(y)` with `ρ^{ab}_{xz}(y) = conj A(x, y) B(z, y)` (`Vm`, `Vm_apply`).

* `Vm_mulVec_one`, `Vm_adj_mulVec_one`: `V_y 𝟙 = f_y 𝟙`, `V_y^* 𝟙 = conj(f_y) 𝟙`;
* `sum_Vm_mul_adj`, `sum_adj_mul_Vm`: `∑_y V_y V_y^* = n_f I = ∑_y V_y^* V_y`, `n_f = ∑_y |f_y|²` (`nf`);
* `crit_apply`: `∑_y conj(f_y) V_y(x, z) = n |T(x, z)|²`, the entries of `n_f` times the matrix of the
  criterion on parts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsWeight

open Matrix SymPlGH.Paper.StepsRuns
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "nn" => (Fintype.card ι : ℂ)

variable (A B : Matrix ι ι ℂ) (f : ι → ℂ)

/-- **`T = n⁻¹ A diag(f) B^*`.** -/
def Tm : Matrix ι ι ℂ := nn⁻¹ • (A * diagonal f * Bᴴ)

/-- **The matrices of the weight** `V_y = diag(conj A(·, y)) T diag(B(·, y))`. -/
def Vm (y : ι) : Matrix ι ι ℂ := diagonal (fun x => conj (A x y)) * Tm A B f * diagonal (fun z => B z y)

/-- `n_f = ∑_y |f_y|²`. -/
def nf : ℂ := ∑ y, conj (f y) * f y

theorem Tm_apply (x z : ι) : Tm A B f x z = nn⁻¹ * ∑ y', f y' * A x y' * conj (B z y') := by
  simp [Tm, Matrix.mul_apply, diagonal, mul_comm, mul_left_comm]

theorem Vm_apply (y x z : ι) : Vm A B f y x z = Tm A B f x z * (conj (A x y) * B z y) := by
  simp only [Vm, diagonal_mul, mul_diagonal]
  ring

variable {A B}

theorem Tm_mulVec_col (hB : B.IsHadamard) (y : ι) :
    Tm A B f *ᵥ (fun z => B z y) = f y • fun x => A x y := by
  have hn : nn ≠ 0 := card_ne_zero_of_had y
  have e : Bᴴ *ᵥ (fun z => B z y) = nn • Pi.single y 1 := by
    funext y'
    have := had_col hB y' y
    simp only [mulVec, dotProduct, conjTranspose_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [show (∑ x, star (B x y') * B x y) = ∑ x, conj (B x y') * B x y from rfl, this]
    split_ifs with h1 h2 h2 <;> simp_all
  simp only [Tm, smul_mulVec, ← mulVec_mulVec, e, mulVec_smul, smul_smul, inv_mul_cancel₀ hn, one_smul]
  funext x
  simp [mulVec, dotProduct, diagonal, Pi.single_apply, mul_comm]

/-- **`V_y 𝟙 = f_y 𝟙`.** -/
theorem Vm_mulVec_one (hA : A.IsHadamard) (hB : B.IsHadamard) (y : ι) :
    Vm A B f y *ᵥ (fun _ => (1 : ℂ)) = f y • fun _ => (1 : ℂ) := by
  have : diagonal (fun z => B z y) *ᵥ (fun _ => (1 : ℂ)) = fun z => B z y := by
    funext z; simp [mulVec_diagonal]
  rw [Vm, ← mulVec_mulVec, ← mulVec_mulVec, this, Tm_mulVec_col f hB, mulVec_smul]
  congr 1
  funext x
  rw [mulVec_diagonal]
  exact had_abs hA x y

theorem Tm_conjTranspose' : (Tm A B f)ᴴ = nn⁻¹ • (B * ((diagonal f)ᴴ * Aᴴ)) := by
  rw [Tm, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, star_inv₀,
    star_natCast]

theorem Tm_conjTranspose : (Tm A B f)ᴴ = Tm B A (fun y => conj (f y)) := by
  rw [Tm_conjTranspose', Tm, diagonal_conjTranspose, Matrix.mul_assoc]
  rfl

theorem Vm_conjTranspose (y : ι) : (Vm A B f y)ᴴ = Vm B A (fun y => conj (f y)) y := by
  rw [Vm, Vm, conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose, diagonal_conjTranspose,
    Tm_conjTranspose, Matrix.mul_assoc]
  have : star (fun x => conj (A x y)) = fun x => A x y := by funext x; simp
  rw [this]
  rfl

/-- **`V_y^* 𝟙 = conj(f_y) 𝟙`.** -/
theorem Vm_adj_mulVec_one (hA : A.IsHadamard) (hB : B.IsHadamard) (y : ι) :
    (Vm A B f y)ᴴ *ᵥ (fun _ => (1 : ℂ)) = conj (f y) • fun _ => (1 : ℂ) := by
  rw [Vm_conjTranspose]
  exact Vm_mulVec_one _ hB hA y

theorem inv_inv_mul (c : ℂ) : c⁻¹ * c⁻¹ * c = c⁻¹ := by
  by_cases h : c = 0
  · simp [h]
  · field_simp

theorem diag_mul_diag_conj (v : ι → ℂ) (hv : ∀ x, conj (v x) * v x = 1) :
    diagonal v * (diagonal v)ᴴ = 1 := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]
  rw [show (fun i => v i * star v i) = fun _ => (1 : ℂ) by
    funext i; rw [Pi.star_apply, mul_comm]; exact hv i]
  exact diagonal_one

theorem diag_conj_mul_diag (v : ι → ℂ) (hv : ∀ x, conj (v x) * v x = 1) :
    (diagonal v)ᴴ * diagonal v = 1 := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]
  rw [show (fun i => star v i * v i) = fun _ => (1 : ℂ) by funext i; exact hv i]
  exact diagonal_one

theorem Tm_mul_conjTranspose (hB : B.IsHadamard) :
    Tm A B f * (Tm A B f)ᴴ = nn⁻¹ • (A * diagonal (fun y => conj (f y) * f y) * Aᴴ) := by
  rw [Tm_conjTranspose', Tm, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have e : A * diagonal f * Bᴴ * (B * ((diagonal f)ᴴ * Aᴴ)) =
      A * diagonal f * (Bᴴ * B) * ((diagonal f)ᴴ * Aᴴ) := by simp only [Matrix.mul_assoc]
  rw [e, hB.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul, inv_inv_mul,
    diagonal_conjTranspose, ← Matrix.mul_assoc, Matrix.mul_assoc A, diagonal_mul_diagonal]
  congr 3
  funext y; simp [Pi.star_apply, mul_comm]

/-- **`∑_y V_y V_y^* = n_f I`.** -/
theorem sum_Vm_mul_adj (hA : A.IsHadamard) (hB : B.IsHadamard) :
    ∑ y, Vm A B f y * (Vm A B f y)ᴴ = nf f • 1 := by
  have one : ∀ y, Vm A B f y * (Vm A B f y)ᴴ =
      diagonal (fun x => conj (A x y)) * (Tm A B f * (Tm A B f)ᴴ) * (diagonal (fun x => conj (A x y)))ᴴ := by
    intro y
    have h2 := diag_mul_diag_conj (fun z => B z y) fun z => had_abs hB z y
    simp only [Vm, conjTranspose_mul]
    calc _ = diagonal (fun x => conj (A x y)) * Tm A B f *
          (diagonal (fun z => B z y) * (diagonal (fun z => B z y))ᴴ) * (Tm A B f)ᴴ *
          (diagonal (fun x => conj (A x y)))ᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  simp only [one]
  ext x x'
  have hn : nn ≠ 0 := card_ne_zero_of_had x
  set M := Tm A B f * (Tm A B f)ᴴ with hM
  have hD : ∀ y, (diagonal (fun x => conj (A x y)) * M * (diagonal (fun x => conj (A x y)))ᴴ) x x' =
      conj (A x y) * M x x' * A x' y := fun y => by
    rw [diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp
  rw [Matrix.sum_apply]
  simp only [hD]
  have e : ∑ y, conj (A x y) * M x x' * A x' y = M x x' * (if x' = x then nn else 0) := by
    rw [← had_row hA x' x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hx : x = x'
  · subst hx
    rw [if_pos rfl, if_pos rfl, hM, Tm_mul_conjTranspose f hB, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    simp only [Matrix.mul_diagonal, conjTranspose_apply]
    have : ∑ y, A x y * (conj (f y) * f y) * star (A x y) = nf f := by
      refine Finset.sum_congr rfl fun y _ => ?_
      have := had_abs hA x y
      rw [show star (A x y) = conj (A x y) from rfl]
      linear_combination (conj (f y) * f y) * this
    rw [this]
    field_simp
  · rw [if_neg (Ne.symm hx), if_neg hx]; simp

/-- **`∑_y V_y^* V_y = n_f I`.** -/
theorem sum_adj_mul_Vm (hA : A.IsHadamard) (hB : B.IsHadamard) :
    ∑ y, (Vm A B f y)ᴴ * Vm A B f y = nf f • 1 := by
  have e : ∀ y, (Vm A B f y)ᴴ * Vm A B f y =
      Vm B A (fun y => conj (f y)) y * (Vm B A (fun y => conj (f y)) y)ᴴ := fun y => by
    rw [← Vm_conjTranspose, conjTranspose_conjTranspose]
  simp only [e]
  rw [sum_Vm_mul_adj _ hB hA]
  congr 1
  simp only [nf, Complex.conj_conj]
  exact Finset.sum_congr rfl fun y _ => mul_comm _ _

/-- **The matrix of the criterion on parts**, times `n_f`: `∑_y conj(f_y) V_y(x, z) = n |T(x, z)|²`. -/
theorem crit_apply (x z : ι) :
    (∑ y, conj (f y) • Vm A B f y) x z = nn * (conj (Tm A B f x z) * Tm A B f x z) := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Vm_apply]
  have hc : conj (Tm A B f x z) = nn⁻¹ * ∑ y, conj (f y) * conj (A x y) * B z y := by
    rw [Tm_apply]
    simp only [map_mul, map_inv₀, map_sum, Complex.conj_natCast, Complex.conj_conj]
  by_cases hn : nn = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by exact_mod_cast hn)
    simp
  rw [hc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  field_simp

end SymPlGH.Paper.StepsWeight
