module

public import SymPlGH.Problem.NativeField.NativeFieldOwnRange
public import SymPlGH.Problem.WeightedFieldCurrentNorms
public import Mathlib.Analysis.Complex.Order

/-!
# Normalization of the weighted original field anchor

The mixed kernel keeps its original powers and field entries.
Its squared moduli give the real nonnegative anchor, with unit
row and column sums at the original field mass.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.FieldReaderCycle

open Matrix
open scoped Matrix Classical ComplexOrder

variable {q mass : ℕ} {P : Presentation q q}
  (A B : Matrix (Fin q) (Fin q) P.field.K) (f : Fin q → P.field.K)

local notation "embed" => P.field.complexEmbedding
local notation "T" => fieldCurrentMiddle (A.map embed) (B.map embed) (embed ∘ f)
local notation "M" => fieldWeightedAnchor (mass := mass) A B f

private theorem fieldCurrentMiddle_adjoint_read {I : Type*} [Fintype I] [DecidableEq I]
    (H K : Matrix I I ℂ) (v : I → ℂ) :
    (fieldCurrentMiddle H K v)ᴴ = fieldCurrentMiddle K H (star v) := by
  rw [fieldCurrentMiddle,fieldCurrentMiddle,Matrix.conjTranspose_smul,star_inv₀,star_natCast,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose,Matrix.mul_assoc]

/-- The anchor reads the squared modulus of each original
kernel entry at its recorded field mass. -/
theorem fieldWeightedAnchor_realEntry (x z : Fin q) :
    M x z = ((((q : ℝ) / (mass : ℝ)) * ‖(T) x z‖^2 : ℝ) : ℂ) := by
  change ((q : ℂ) / (mass : ℂ)) * ((T) x z * star ((T) x z)) = _
  rw [show (T) x z * star ((T) x z) = (‖(T) x z‖ : ℂ)^2 from Complex.mul_conj' _,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast,Complex.ofReal_pow]

/-- For a live field and a nonempty original domain the anchor
has the literal support of the original mixed kernel. -/
theorem fieldWeightedAnchor_entry_ne_zero_iff (order : 0 < q) (positive : 0 < mass) (x z : Fin q) :
    M x z ≠ 0 ↔ (T) x z ≠ 0 := by
  change ((q : ℂ) / (mass : ℂ)) * ((T) x z * star ((T) x z)) ≠ 0 ↔ _
  have live : (q : ℂ) / (mass : ℂ) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr order.ne') (Nat.cast_ne_zero.mpr positive.ne')
  constructor
  · intro nonzero zero
    exact nonzero (by simp only [zero,zero_mul,mul_zero])
  · intro nonzero
    exact mul_ne_zero live (mul_ne_zero nonzero (star_ne_zero.mpr nonzero))

/-- The exact weighted anchor has stochastic rows and columns
under the original frozen-field normalization. -/
theorem fieldWeightedAnchor_rowCol (order : 0 < q) (positive : 0 < mass)
    (hA : (A.map embed).IsHadamard) (hB : (B.map embed).IsHadamard)
    (norm : (∑ y, embed (f y) * star (embed (f y))) = (mass : ℂ)) :
    (∀ x, ∑ z, M x z = 1) ∧ (∀ z, ∑ x, M x z = 1) := by
  let _ : Nonempty (Fin q) := ⟨⟨0,order⟩⟩
  let K := T
  have needed : ((q : ℂ) / (mass : ℂ)) * ((q : ℂ)⁻¹ * (mass : ℂ)) = 1 := by
    have qLive : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr order.ne'
    have mLive : (mass : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
    field_simp [qLive,mLive]
  have forward (x : Fin q) : (K * Kᴴ) x x = (q : ℂ)⁻¹ * (mass : ℂ) := by
    simpa only [K,Fintype.card_fin,Function.comp_apply,norm] using
      fieldCurrentMiddle_gram_diagonal (A.map embed) (B.map embed) (embed ∘ f) hA hB x
  have reversed (z : Fin q) : (Kᴴ * K) z z = (q : ℂ)⁻¹ * (mass : ℂ) := by
    have weight (y : Fin q) : (star (embed ∘ f)) y * star ((star (embed ∘ f)) y) =
        embed (f y) * star (embed (f y)) := by
      simp only [Pi.star_apply,Function.comp_apply,star_star,mul_comm]
    have read := fieldCurrentMiddle_gram_diagonal (B.map embed) (A.map embed) (star (embed ∘ f)) hB hA z
    rw [← fieldCurrentMiddle_adjoint_read,Matrix.conjTranspose_conjTranspose] at read
    simpa only [K,Fintype.card_fin,weight,norm] using read
  constructor
  · intro x
    change (∑ z, ((q : ℂ) / (mass : ℂ)) * (K x z * star (K x z))) = 1
    rw [← Finset.mul_sum]
    change ((q : ℂ) / (mass : ℂ)) * (K * Kᴴ) x x = 1
    rw [forward,needed]
  · intro z
    change (∑ x, ((q : ℂ) / (mass : ℂ)) * (K x z * star (K x z))) = 1
    rw [← Finset.mul_sum]
    have flip : (∑ x, K x z * star (K x z)) = (Kᴴ * K) z z := by
      simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,mul_comm]
    rw [flip,reversed,needed]

end SymPlGH.TwoSorted.FieldReaderCycle
