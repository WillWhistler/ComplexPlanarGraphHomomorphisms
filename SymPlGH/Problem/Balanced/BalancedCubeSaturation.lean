module

public import SymPlGH.Problem.Balanced.BalancedCorrelationBound
public import SymPlGH.Problem.Balanced.BalancedAnnulusAmplitude
public import SymPlGH.Core.MaskedHadamardStarNorm
public import SymPlGH.Core.Matrix.MatrixTraceSaturation

/-!
# Annulus energy saturates the balanced cube

The sum of the ordinary Gram traces is fixed by the rank of
the column-mask projection. The annulus eigenvalue gives the
sum of squared Gram traces. At equality each normalized
correlation is a partial isometry.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false

namespace SymPlGH.TwoSorted

open Matrix SymPlGH
open scoped Classical Matrix Matrix.Norms.L2Operator BigOperators ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]

private abbrev order : ℂ := Fintype.card I

private theorem sum_maskedCorrelation_gramTraces (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (S : Finset I) :
    (∑ p : I × I, (maskedCorrelation H S p.1 p.2 * (maskedCorrelation H S p.1 p.2)ᴴ).trace) =
      (order (I := I))^2 * (S.card : ℂ) := by
  let term (p k : I × I) := maskedCorrelation H S p.1 p.2 k.1 k.2 *
    star (maskedCorrelation H S p.1 p.2 k.1 k.2)
  calc
    _ = ∑ p : I × I, ∑ k : I × I, term p k := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
        Fintype.sum_prod_type,term]
    _ = ∑ _ : I × I, (S.card : ℂ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      have entry (p : I × I) : term p k = ((‖maskedCorrelation H S p.1 p.2 k.1 k.2‖^2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow]
        exact Complex.mul_conj' _
      have read := congrArg Complex.ofReal (maskedCorrelation_fixedPair_energy H hadamard S k.1 k.2)
      simpa only [entry,Fintype.sum_prod_type,Complex.ofReal_sum,Complex.ofReal_natCast] using read
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,order,pow_two]

private theorem sum_maskedCorrelation_gramSquareTraces (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (S : Finset I) (nonempty : S.Nonempty)
    (stationary : maskedAnnulusGram H S *ᵥ alternatingFourStar H =
      ((order (I := I))^5 * (S.card : ℂ)^3) • alternatingFourStar H) :
    (∑ p : I × I, ((maskedCorrelation H S p.1 p.2 * (maskedCorrelation H S p.1 p.2)ᴴ)^2).trace) =
      (order (I := I))^2 * (S.card : ℂ)^3 := by
  obtain ⟨i,_⟩ := nonempty
  have live : order (I := I) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  have energy : star (alternatingFourStar H) ⬝ᵥ maskedAnnulusGram H S *ᵥ alternatingFourStar H =
      (order (I := I))^10 * (S.card : ℂ)^3 := by
    rw [stationary,dotProduct_smul,alternatingFourStar_normSquared H hadamard,smul_eq_mul]
    unfold order
    ring
  have traces := (annulusStarEnergy_eq_cubeTraces H S).symm.trans energy
  apply mul_left_cancel₀ (pow_ne_zero 8 live)
  calc
    _ = (order (I := I))^10 * (S.card : ℂ)^3 := by
      simpa only [Fintype.sum_prod_type,order] using traces
    _ = _ := by ring

/-- The partial-isometry conclusion in the original column
coordinates, at the literal cardinality scale of the mask. -/
theorem maskedCorrelation_scaled_partialIsometry (H : Matrix I I ℂ) (hadamard : H.IsHadamard)
    (S : Finset I) (nonempty : S.Nonempty)
    (stationary : maskedAnnulusGram H S *ᵥ alternatingFourStar H =
      (((Fintype.card I : ℕ) : ℂ)^5 * (S.card : ℂ)^3) • alternatingFourStar H) (a b : I) :
    let L := (S.card : ℂ)⁻¹ • maskedCorrelation H S a b
    L * Lᴴ * L = L := by
  let c := (S.card : ℂ)⁻¹
  let N (p : I × I) := maskedCorrelation H S p.1 p.2
  let A (p : I × I) := c • N p
  have live : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr nonempty).ne'
  have positive : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr nonempty)
  have bound (p : I × I) : ‖A p‖ ≤ 1 := by
    rw [show A p = c • N p from rfl,norm_smul,norm_inv,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (maskedCorrelation_norm_le H hadamard S p.1 p.2)
      (inv_nonneg.mpr positive.le)).trans_eq (inv_mul_cancel₀ positive.ne')
  have gram (p : I × I) : A p * (A p)ᴴ = c^2 • (N p * (N p)ᴴ) := by
    simp only [A,Matrix.conjTranspose_smul,c,star_inv₀,star_natCast,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,pow_two]
  have squareGram (p : I × I) : (A p * (A p)ᴴ)^2 = c^4 • (N p * (N p)ᴴ)^2 := by
    simp only [gram,pow_two,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    exact congrArg (· • (N p * (N p)ᴴ * (N p * (N p)ᴴ))) (by ring : c*c*(c*c) = c^4)
  have normal : (∑ p, (A p * (A p)ᴴ).trace) = c^2 * ((order (I := I))^2 * (S.card : ℂ)) := by
    simp_rw [gram,Matrix.trace_smul,smul_eq_mul,← Finset.mul_sum]
    exact congrArg (c^2 * ·) (sum_maskedCorrelation_gramTraces H hadamard S)
  have square : (∑ p, ((A p * (A p)ᴴ)^2).trace) = c^4 * ((order (I := I))^2 * (S.card : ℂ)^3) := by
    simp_rw [squareGram,Matrix.trace_smul,smul_eq_mul,← Finset.mul_sum]
    exact congrArg (c^4 * ·) (sum_maskedCorrelation_gramSquareTraces H hadamard S nonempty stationary)
  have same : (∑ p, ((A p * (A p)ᴴ)^2).trace) = ∑ p, (A p * (A p)ᴴ).trace := by
    rw [normal,square]
    dsimp only [c]
    field_simp
  exact mul_adjoint_mul_eq_of_traceSaturation A bound same (a,b)

end SymPlGH.TwoSorted
