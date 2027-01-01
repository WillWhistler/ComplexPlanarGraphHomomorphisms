module

public import SymPlGH.Problem.StarCubeMixedEnergy
public import SymPlGH.Problem.Binary.BinaryLeftOpenPowers
public import SymPlGH.Problem.ResidueParallelPowerRays
public import SymPlGH.Problem.Odd.OddSpectrumSweepLabels

/-!
# Mixed periodicity from the actual star cube

The equal-row entry has full normalized value. Every cube entry is
positive by its zero-increment term. Finiteness of the actual binary
rays therefore saturates each local mixed energy and gives the
third-side periodicity of the double difference.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.StarCube

open scoped BigOperators ComplexConjugate Classical

variable {A : Type*} [AddCommGroup A] [Fintype A]
variable {side₁ side₂ side₃ : AddSubgroup A}

/-- The actual star cube forces periodic mixed differences on its
third side when its rays are finite and the stated star slices are
present. -/
theorem mixedPeriodic_of_finite_rays {q : ℕ} {P : Presentation q q} (R : ResiduePalette P)
    (embed : P.field.K →+* ℂ) (H : Matrix (Fin q) (Fin q) ℂ)
    (entry : ∀ i j, embed (P.block i j) = H i j)
    (period : ℕ) (positive : 0 < period) (leftPeriod : R.leftOrder ∣ period)
    (rightPeriod : R.rightOrder ∣ period) (torsion : ∀ i j, H i j ^ period = 1)
    (anchor : Fin q)
    (anchor₁ : ∀ z, universalStar H anchor anchor z = if z = anchor then 1 else 0)
    (anchor₂ : ∀ u, universalStar H u anchor anchor = if u = anchor then 1 else 0)
    (anchor₃ : ∀ v, universalStar H anchor v anchor = if v = anchor then 1 else 0)
    (row₁ : side₁ ↪ Fin q) (row₂ : side₂ ↪ Fin q) (row₃ : side₃ ↪ Fin q)
    (support : CubeStarSupport (universalStar H) row₁ row₂ row₃) (w : A → ℂ) (scale : ℝ)
    (scaleSq : scale ^ 2 = (Fintype.card side₃ : ℝ)⁻¹)
    (values : ∀ a b c, universalStar H (row₁ a) (row₂ b) (row₃ c) =
      (scale : ℂ) * w (2 • b.val - a.val - c.val))
    (unit : ∀ u, ‖w u‖ = 1) (card₁ : Fintype.card side₁ = Fintype.card side₃)
    (card₂ : Fintype.card side₂ = Fintype.card side₃) (odd₂ : Odd (Nat.card side₂))
    (coverage : ∀ x : A, ∃ (a : side₁) (b : side₂) (c : side₃), x = 2 • b.val - a.val - c.val)
    (finite : (ResidueBoundaryGadget.rays R (fun _ : Fin 2 => false)).Finite) :
    ∀ (α : side₁) (β : side₂) (x : A) (h : side₃),
      mixedDifference w α.val β.val (x + h.val) = mixedDifference w α.val β.val x := by
  let G := residueGadget R period positive leftPeriod rightPeriod
  let U := universalStar H
  let pin (a b : Fin q) (i : Fin 2) : Fin q ⊕ Fin q := .inl ((![a, b] : Fin 2 → Fin q) i)
  let size := (Fintype.card side₃ : ℝ)
  have sizePos : 0 < size := by
    change (0 : ℝ) < Fintype.card side₃
    exact_mod_cast Fintype.card_pos (α := side₃)
  have qPos : (0 : ℝ) < q := by exact_mod_cast anchor.isLt.pos
  have normReadout (a b : Fin q) : ‖embed (G.tensor (pin a b))‖ = (q : ℝ) ^ 8 * gram U a b := by
    have read : embed (G.tensor (pin a b)) = (q : ℂ) ^ 8 * (gram U a b : ℂ) :=
      embed_tensor_eq_gram R embed H entry period positive leftPeriod rightPeriod torsion a b
    have nonnegative : 0 ≤ gram U a b := by unfold gram; positivity
    rw [read, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg nonnegative]
  have anchorValue : gram U anchor anchor = 1 := gram_same_eq_one U anchor anchor₁ anchor₂ anchor₃
  have live (a b : Fin q) (positiveGram : 0 < gram U a b) : G.tensor (pin a b) ≠ 0 := by
    intro zero
    have pos : 0 < ‖embed (G.tensor (pin a b))‖ := by
      rw [normReadout]
      exact mul_pos (pow_pos qPos _) positiveGram
    rw [zero, map_zero, norm_zero] at pos
    exact lt_irrefl _ pos
  have energy (a : side₁) (b : side₂) : mixedEnergy side₁ side₂ side₃ w a b = size ^ 4 := by
    have read : gram U (row₁ a) (row₂ b) = (size ^ 4)⁻¹ * mixedEnergy side₁ side₂ side₃ w a b :=
      gram_eq_normalized_mixedEnergy U row₁ row₂ row₃ support w scale scaleSq values a b
    have cubeLive : 0 < gram U (row₁ a) (row₂ b) := by
      rw [read]
      exact mul_pos (inv_pos.mpr (pow_pos sizePos _)) (mixedEnergy_positive w unit a b)
    have flat := G.equal_nonzero_moduli_of_finite_power_rays embed finite
      (G.exists_tensor_power_of_unmarked_left (fun _ => rfl) (fun _ => rfl))
      (live (row₁ a) (row₂ b) cubeLive) (live anchor anchor (anchorValue.symm ▸ zero_lt_one))
    rw [normReadout, normReadout, anchorValue, read] at flat
    have normalized := mul_left_cancel₀ (pow_ne_zero 8 qPos.ne') flat
    apply mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 4 sizePos.ne'))
    rw [normalized, inv_mul_cancel₀ (pow_ne_zero 4 sizePos.ne')]
  intro α β x h
  obtain ⟨a, b, z, covered⟩ := coverage x
  let u := a - α
  let v := b + (oddDouble odd₂).symm β
  let z' := z - h
  have first : a.val - u.val = α.val := by change a.val - (a.val - α.val) = _; abel
  have second : (2 : ℕ) • (v.val - b.val) = β.val := by
    change ((2 : ℕ) • (v - b)).val = _
    rw [show v - b = (oddDouble odd₂).symm β by unfold v; abel, double_oddDouble_symm]
  have shift : (2 : ℕ) • b.val - a.val - z'.val = x + h.val := by
    rw [covered]
    change (2 : ℕ) • b.val - a.val - (z.val - h.val) = _
    abel
  have same := mixedDifference_eq_of_full_energy w unit card₁ card₂ a b (energy a b) u v z' z
  rwa [first, second, shift, ← covered] at same

end SymPlGH.TwoSorted.StarCube
