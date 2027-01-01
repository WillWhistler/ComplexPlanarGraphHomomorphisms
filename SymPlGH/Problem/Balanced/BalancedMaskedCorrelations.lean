module

public import SymPlGH.Problem.WeightedHadamardKernel

/-!
# The balanced four-column correlations

A fixed pair of balanced columns acts by diagonal multiplication
in the original row coordinates. In the Hadamard column basis
each such matrix is unitary. Masking the other pair of columns
gives the entry of a conjugated coordinate projection.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix
open scoped Classical Matrix BigOperators ComplexConjugate

variable {I : Type} [Fintype I]

/-- The two positive and two conjugate incidences at a balanced row. -/
def balancedCorrelation (H : Matrix I I ℂ) (i s j t : I) : ℂ :=
  (Fintype.card I : ℂ)⁻¹ * ∑ x, H x i * H x s * star (H x j) * star (H x t)

/-- The balanced correlation is symmetric in its first two indices: `balancedCorrelation H i s j t
    = balancedCorrelation H s i j t`. -/
theorem balancedCorrelation_swapPositive (H : Matrix I I ℂ) (i s j t : I) :
    balancedCorrelation H i s j t = balancedCorrelation H s i j t := by
  unfold balancedCorrelation
  refine congrArg ((Fintype.card I : ℂ)⁻¹ * ·) ?_
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- The balanced correlation is symmetric in its last two indices: `balancedCorrelation H i s j t =
    balancedCorrelation H i s t j`. -/
theorem balancedCorrelation_swapNegative (H : Matrix I I ℂ) (i s j t : I) :
    balancedCorrelation H i s j t = balancedCorrelation H i s t j := by
  unfold balancedCorrelation
  refine congrArg ((Fintype.card I : ℂ)⁻¹ * ·) ?_
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- The complex conjugate of the balanced correlation at `(i, s, j, t)` is the balanced correlation
    at `(j, t, i, s)`. -/
theorem balancedCorrelation_conjugate (H : Matrix I I ℂ) (i s j t : I) :
    star (balancedCorrelation H i s j t) = balancedCorrelation H j t i s := by
  simp only [balancedCorrelation,star_mul,star_inv₀,star_natCast,star_sum,star_star]
  refine (mul_comm _ _).trans (congrArg ((Fintype.card I : ℂ)⁻¹ * ·) ?_)
  apply Finset.sum_congr rfl
  intro x _
  ring

variable [DecidableEq I]

/-- Fix the second positive and conjugate columns. -/
def balancedCorrelationMatrix (H : Matrix I I ℂ) (s t : I) : Matrix I I ℂ :=
  Matrix.of fun i j => balancedCorrelation H i s j t

/-- The balanced correlation matrix of two columns is the normalized weighted Hadamard kernel of
    their pointwise product with conjugation. -/
theorem balancedCorrelationMatrix_eq_weightedColumn (H : Matrix I I ℂ) (s t : I) :
    balancedCorrelationMatrix H s t =
      (Fintype.card I : ℂ)⁻¹ • weightedHadamardKernel H (fun x => H x s * star (H x t)) := by
  ext i j
  simp only [balancedCorrelationMatrix,Matrix.of_apply,balancedCorrelation,Matrix.smul_apply,
    smul_eq_mul,weightedHadamardKernel_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Multiplication by a pointwise unit phase is unitary in the
normalized Hadamard basis. -/
theorem balancedCorrelationMatrix_mul_adjoint (H : Matrix I I ℂ) (hadamard : H.IsHadamard) (s t : I) :
    balancedCorrelationMatrix H s t * (balancedCorrelationMatrix H s t)ᴴ = 1 := by
  have qLive : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨s⟩).ne'
  have unit (x : I) : H x s * star (H x t) * star (H x s * star (H x t)) = 1 := by
    have left := Unitary.mul_star_self_of_mem (hadamard.apply_mem x s)
    have right := Unitary.mul_star_self_of_mem (hadamard.apply_mem x t)
    rw [star_mul,star_star]
    calc
      _ = (H x s * star (H x s)) * (H x t * star (H x t)) := by ring
      _ = _ := by rw [left,right,one_mul]
  rw [balancedCorrelationMatrix_eq_weightedColumn,Matrix.conjTranspose_smul,
    Matrix.smul_mul,Matrix.mul_smul,weightedHadamardKernel_mul_conjTranspose H hadamard _ unit]
  simp only [star_inv₀,star_natCast,smul_smul]
  have scale : (Fintype.card I : ℂ)⁻¹ * ((Fintype.card I : ℂ)⁻¹ * (Fintype.card I : ℂ)^2) = 1 := by
    field_simp
  rw [scale,one_smul]

/-- The matrix of squared correlations with the two varying
reference columns and a fixed mask on the intermediate column. -/
def maskedCorrelation (H : Matrix I I ℂ) (S : Finset I) (a b : I) : Matrix I I ℂ :=
  Matrix.of fun i j => ∑ s : S, balancedCorrelation H i s.val j a * star (balancedCorrelation H i s.val j b)

omit [DecidableEq I] in
/-- With fixed exterior columns the same four-index array is
the ordinary Gram of a subset of an explicitly based unitary. -/
theorem maskedCorrelation_eq_coordinate_gram (H : Matrix I I ℂ) (S : Finset I) (i j : I) :
    (Matrix.of fun a b => maskedCorrelation H S a b i j) =
      (Matrix.of fun (a : I) (s : S) => balancedCorrelationMatrix H i j s.val a) *
        (Matrix.of fun (a : I) (s : S) => balancedCorrelationMatrix H i j s.val a)ᴴ := by
  ext a b
  simp only [Matrix.of_apply,maskedCorrelation,balancedCorrelationMatrix,Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro s _
  rw [balancedCorrelation_swapPositive H i s.val j a,balancedCorrelation_swapNegative H s.val i j a,
    balancedCorrelation_swapPositive H i s.val j b,balancedCorrelation_swapNegative H s.val i j b]

def maskedColumns (H : Matrix I I ℂ) (S : Finset I) (i j : I) : Matrix I S ℂ :=
  Matrix.of fun a s => balancedCorrelationMatrix H i j s.val a

/-- Restricting to the marked columns preserves their
orthonormality in the fixed exterior-column chart. -/
theorem maskedColumns_adjoint_mul (H : Matrix I I ℂ) (hadamard : H.IsHadamard) (S : Finset I)
    (i j : I) : (maskedColumns H S i j)ᴴ * maskedColumns H S i j = 1 := by
  ext s t
  have h := congrArg (fun M : Matrix I I ℂ => M t.val s.val)
    (balancedCorrelationMatrix_mul_adjoint H hadamard i j)
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply] at h
  calc
    _ = ∑ a, balancedCorrelationMatrix H i j t.val a * star (balancedCorrelationMatrix H i j s.val a) := by
      simp only [maskedColumns,Matrix.conjTranspose_apply,Matrix.of_apply,mul_comm]
    _ = (1 : Matrix I I ℂ) t.val s.val := h
    _ = _ := by
      rw [Matrix.one_apply,Matrix.one_apply]
      by_cases same : s = t
      · subst t
        simp
      · have off : t.val ≠ s.val := fun eq => same (Subtype.ext eq.symm)
        simp [off,same]

/-- A fixed exterior pair gives the squared energy of a rank
`S.card` orthogonal projection, exactly. -/
theorem maskedCorrelation_fixedPair_energy (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (S : Finset I) (i j : I) : (∑ a, ∑ b, ‖maskedCorrelation H S a b i j‖^2) = (S.card : ℝ) := by
  let U := maskedColumns H S i j
  let E := U * Uᴴ
  have read (a b : I) : maskedCorrelation H S a b i j = E a b :=
    congrArg (fun M : Matrix I I ℂ => M a b) (maskedCorrelation_eq_coordinate_gram H S i j)
  have preserved : Uᴴ * U = 1 := maskedColumns_adjoint_mul H hadamard S i j
  have hermitian : Eᴴ = E := by simp [E,Matrix.conjTranspose_mul]
  have idempotent : E * E = E := by
    change (U * Uᴴ) * (U * Uᴴ) = _
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U Uᴴ,preserved,Matrix.one_mul]
  have traceRead : E.trace = (S.card : ℂ) := by
    change Matrix.trace (U * Uᴴ) = _
    rw [Matrix.trace_mul_comm,preserved,Matrix.trace_one,Fintype.card_coe]
  have sumRead : ((∑ a, ∑ b, ‖E a b‖^2 : ℝ) : ℂ) = (E * E).trace := by
    rw [Complex.ofReal_sum,Matrix.trace]
    apply Finset.sum_congr rfl
    intro a _
    rw [Complex.ofReal_sum]
    change (∑ b, ((‖E a b‖^2 : ℝ) : ℂ)) = (E * E) a a
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro b _
    have mate : E b a = star (E a b) :=
      (congrArg (fun M : Matrix I I ℂ => M b a) hermitian).symm
    rw [mate,Complex.ofReal_pow]
    exact (Complex.mul_conj' _).symm
  simp_rw [read]
  rw [idempotent,traceRead] at sumRead
  exact_mod_cast sumRead

end SymPlGH.TwoSorted
