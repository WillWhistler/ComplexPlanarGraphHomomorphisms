module

public import SymPlGH.Problem.CrossKernelNormalization
public import SymPlGH.Problem.Directed.DirectedCubePathPolynomial

/-!
# Coherent Laurent parameters in one exact field

An integral functional positive on the coordinate exponents supplies
the weights of the Hamming kernel. The rational samples
`1 / (n + 2)` give infinitely many distinct parameters in the open
unit interval, all represented by units in the same coefficient field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

variable {J K : Type} [Fintype J] [Field K]

/-- The exponent after evaluation on a one-parameter Laurent family. -/
def laurentAlongWeight (ℓ : J → ℤ) (v : J → Multiplicative ℤ) : ℤ :=
  ∑ j, ℓ j * (v j).toAdd

/-- The Laurent value at `j ↦ τ ^ ℓ j` of a monomial `v` is `τ` to the weight of `v` along `ℓ`. -/
theorem laurentValue_monomial (ℓ : J → ℤ) (τ : Kˣ) (v : J → Multiplicative ℤ) :
    laurentValue (fun j => τ ^ ℓ j) v = (τ : K) ^ laurentAlongWeight ℓ v := by
  have prodPowers (s : Finset J) :
      (∏ j ∈ s, τ ^ (ℓ j * (v j).toAdd)) = τ ^ (∑ j ∈ s, ℓ j * (v j).toAdd) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s fresh ih =>
      rw [Finset.prod_insert fresh, Finset.sum_insert fresh, ih, zpow_add]
  calc
    _ = (↑(∏ j, (τ ^ ℓ j) ^ (v j).toAdd) : K) := by
      simp only [laurentValue, Units.coe_prod, Units.val_zpow_eq_zpow_val]
    _ = (↑(τ ^ laurentAlongWeight ℓ v) : K) := by
      simp only [← zpow_mul, laurentAlongWeight, prodPowers]
    _ = _ := Units.val_zpow_eq_zpow_val _ _

/-- The coordinate weights of coherent Laurent parameters. -/
def coherentCoordinateWeights {d : ℕ} (ℓ : J → ℤ) (β : Fin d → J → Multiplicative ℤ) :
    Fin d → ℕ :=
  fun i => (laurentAlongWeight ℓ (β i)).toNat

/-- The coherent coordinate weights are positive. -/
theorem coherentCoordinateWeights_pos {d : ℕ} (ℓ : J → ℤ) (β : Fin d → J → Multiplicative ℤ)
    (positive : ∀ i, 0 < laurentAlongWeight ℓ (β i)) (i : Fin d) :
    0 < coherentCoordinateWeights ℓ β i := by
  have h := positive i
  unfold coherentCoordinateWeights
  omega

/-- If every `β i` has positive weight along `ℓ`, the Laurent value of `β i` at `j ↦ τ ^ ℓ j` is
    `τ` to the `i`-th coherent coordinate weight. -/
theorem laurentValue_positiveMonomial {d : ℕ} (ℓ : J → ℤ) (β : Fin d → J → Multiplicative ℤ)
    (positive : ∀ i, 0 < laurentAlongWeight ℓ (β i)) (τ : Kˣ) (i : Fin d) :
    laurentValue (fun j => τ ^ ℓ j) (β i) = (τ : K) ^ coherentCoordinateWeights ℓ β i := by
  rw [laurentValue_monomial, ← Int.toNat_of_nonneg (positive i).le, zpow_natCast]
  rfl

/-- The one-parameter grid kernel uses the original Boolean coordinates. -/
theorem crossIsingKernel_monomial {d l r k₁ k₂ : ℕ}
    (eL : Fin l ≃ Fin k₁ × Cube d) (eR : Fin r ≃ Fin k₂ × Cube d)
    (ℓ : J → ℤ) (β : Fin d → J → Multiplicative ℤ)
    (positive : ∀ i, 0 < laurentAlongWeight ℓ (β i)) (τ : Kˣ) (x : Fin l) (y : Fin r) :
    crossIsingKernel eL eR β (fun j => τ ^ ℓ j) x y =
      (τ : K) ^ cubeWeightDistance (coherentCoordinateWeights ℓ β) (eL x).2 (eR y).2 := by
  unfold crossIsingKernel cubeWeightDistance
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  split_ifs
  · exact (pow_zero _).symm
  · exact laurentValue_positiveMonomial ℓ β positive τ i

/-- Sample values shared by every fixed exact field. -/
def coherentRealSample (n : ℕ) : ℝ :=
  ((n : ℝ) + 2)⁻¹

/-- The coherent real sample is injective. -/
theorem coherentRealSample_injective : Function.Injective coherentRealSample := by
  intro n m equal
  have h : (n : ℝ) + 2 = (m : ℝ) + 2 := inv_injective equal
  exact_mod_cast add_right_cancel h

/-- There are infinitely many coherent real samples. -/
theorem coherentRealSample_infinite : (Set.range coherentRealSample).Infinite :=
  Set.infinite_range_of_injective coherentRealSample_injective

/-- Every coherent real sample is positive. -/
theorem coherentRealSample_pos {t : ℝ} (member : t ∈ Set.range coherentRealSample) :
    0 < t := by
  obtain ⟨n, rfl⟩ := member
  unfold coherentRealSample
  positivity

/-- Coherent real samples are below one. -/
theorem coherentRealSample_lt_one {t : ℝ} (member : t ∈ Set.range coherentRealSample) :
    t < 1 := by
  obtain ⟨n, rfl⟩ := member
  apply inv_lt_one_of_one_lt₀
  have : 0 ≤ (n : ℝ) := by positivity
  linarith

/-- The rational parameter in the source field, using the sample
index to specify its exact value. -/
def coherentSampleUnit (K : Type) [Field K] [CharZero K] (t : ℝ) : Kˣ :=
  let n := Function.invFun coherentRealSample t
  Units.mk0 (((n + 2 : ℕ) : K)⁻¹) (inv_ne_zero
    (Nat.cast_ne_zero.mpr (by omega : n + 2 ≠ 0)))

/-- Coherent sample units are real. -/
theorem coherentSampleUnit_real [CharZero K] (embed : K →+* ℂ) {t : ℝ}
    (member : t ∈ Set.range coherentRealSample) :
    embed (coherentSampleUnit K t : K) = (t : ℂ) := by
  obtain ⟨n, rfl⟩ := member
  have read := Function.leftInverse_invFun coherentRealSample_injective n
  change embed (((Function.invFun coherentRealSample (coherentRealSample n) + 2 : ℕ) : K)⁻¹) =
    (coherentRealSample n : ℂ)
  rw [read, map_inv₀, map_natCast]
  simp only [coherentRealSample, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, Nat.cast_add, Nat.cast_ofNat]

end SymPlGH.TwoSorted
