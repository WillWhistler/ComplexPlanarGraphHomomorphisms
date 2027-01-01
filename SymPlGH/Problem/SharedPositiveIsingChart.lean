module

public import SymPlGH.Problem.GridMomentPositiveTieWeights
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# One cube chart from two strict positive probes

When the same cube relabelling describes two different powers of
a fixed strict probe multiplied by a positive table, their ratio
recovers a power of the probe. The common chart is therefore a
signed permutation of the probe's original coordinates.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube tensor tensor_mul tensor_pow tensor_pos tensor_unitBit unitBit W W_pos)
open scoped Classical BigOperators

variable {d : ℕ}

/-- With all parameters strictly between `0` and `1`, the Ising tensor at two distinct cube points
    is less than one. -/
theorem strictTensor_lt_one_of_ne
    (ρ : Fin d → ℝ) (strict : ∀ j, 0 < ρ j ∧ ρ j < 1) (x y : Cube d) (different : x ≠ y) :
    tensor ρ x y < 1 := by
  have weak (j : Fin d) : W (ρ j) (x j) (y j) ≤ 1 := by
    by_cases same : x j = y j <;> simp [W,same,(strict j).2.le]
  have all := Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : Fin d => (1 : ℝ))
    (fun j _ => (W_pos (strict j).1 (x j) (y j)).le) (fun j _ => weak j)
  have bound : tensor ρ x y ≤ 1 := by simpa only [tensor,Finset.prod_const_one] using all
  exact lt_of_le_of_ne bound (fun eq => different ((strictTensor_eq_one_iff ρ strict x y).mp eq))

private theorem tensor_div_parameters (ρ τ : Fin d → ℝ) (live : ∀ j, 0 < ρ j) (x y : Cube d) :
    tensor ρ x y * tensor (fun j => τ j / ρ j) x y = tensor τ x y := by
  rw [← tensor_mul]
  congr 1
  funext j
  rw [← mul_div_assoc]
  exact mul_div_cancel_left₀ (τ j) (live j).ne'

/-- Two exact samples with the same relabelling recover the target
tensor in the original coordinates. -/
theorem exists_tensor_of_two_positiveIsingSamples
    (ρ : Fin d → ℝ) (strict : ∀ j, 0 < ρ j ∧ ρ j < 1)
    (X : Cube d → Cube d → ℝ) (m n : ℕ) (earlier : m < n)
    (σ : Cube d ≃ Cube d) (u v : Fin d → ℝ)
    (uPositive : ∀ j, 0 < u j) (vPositive : ∀ j, 0 < v j)
    (sample₁ : ∀ x y, tensor ρ x y ^ m * X x y = tensor u (σ x) (σ y))
    (sample₂ : ∀ x y, tensor ρ x y ^ n * X x y = tensor v (σ x) (σ y)) :
    ∃ τ : Fin d → ℝ, (∀ j, 0 < τ j) ∧ ∀ x y, X x y = tensor τ x y := by
  let k := n - m
  have positiveK : 0 < k := Nat.sub_pos_of_lt earlier
  let R (j : Fin d) := ρ j ^ k
  let Z (j : Fin d) := v j / u j
  have strictR (j : Fin d) : 0 < R j ∧ R j < 1 :=
    ⟨pow_pos (strict j).1 _,pow_lt_one₀ (strict j).1.le (strict j).2 positiveK.ne'⟩
  have ratio (x y : Cube d) : tensor R x y = tensor Z (σ x) (σ y) := by
    apply mul_left_cancel₀ (tensor_pos uPositive (σ x) (σ y)).ne'
    calc
      _ = tensor ρ x y ^ (m + k) * X x y := by
        rw [← sample₁,show tensor R x y = tensor ρ x y ^ k from tensor_pow ρ k x y,pow_add]
        ring
      _ = tensor v (σ x) (σ y) := by
        rw [show m + k = n by omega]
        exact sample₂ x y
      _ = _ := (tensor_div_parameters u v uPositive (σ x) (σ y)).symm
  have strictZ (j : Fin d) : 0 < Z j ∧ Z j < 1 := by
    refine ⟨div_pos (vPositive j) (uPositive j),?_⟩
    let z : Cube d := fun _ => false
    let x := σ.symm z
    let y := σ.symm (unitBit j)
    have different : x ≠ y := by
      intro eq
      have same := congrFun (σ.symm.injective eq) j
      simp [z,unitBit] at same
    have same := ratio x y
    simp only [x,y,Equiv.apply_symm_apply,z,tensor_unitBit] at same
    rw [← same]
    exact strictTensor_lt_one_of_ne R strictR x y different
  obtain ⟨p,permutation⟩ := exists_signedCoordinates_of_tensor_equiv R Z strictR strictZ σ
    (fun x y => (ratio x y).symm)
  let τ (j : Fin d) := u (p j) / (ρ j ^ m)
  have moved (x y : Cube d) : tensor u (σ x) (σ y) = tensor (u ∘ p) x y :=
    tiedIsingTensor_of_signedCoordinates σ p _ permutation u id x y
  refine ⟨τ,fun j => div_pos (uPositive (p j)) (pow_pos (strict j).1 _),fun x y => ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero m (tensor_pos (fun j => (strict j).1) x y).ne')
  rw [sample₁,moved,← tensor_pow]
  exact (tensor_div_parameters (fun j => ρ j ^ m) (u ∘ p) (fun j => pow_pos (strict j).1 _) x y).symm

/-- Infinitely many fixed positive samples need only a finite set of
cube relabellings. Two unequal exponents share a relabelling. -/
theorem exists_tensor_of_eventually_positiveIsingSamples
    (ρ : Fin d → ℝ) (strict : ∀ j, 0 < ρ j ∧ ρ j < 1)
    (X : Cube d → Cube d → ℝ) (cutoff : ℕ)
    (samples : ∀ n ≥ cutoff, ∃ (σ : Cube d ≃ Cube d) (p : Fin d → ℝ),
      (∀ j, 0 < p j) ∧ ∀ x y, tensor ρ x y ^ n * X x y = tensor p (σ x) (σ y)) :
    ∃ τ : Fin d → ℝ, (∀ j, 0 < τ j) ∧ ∀ x y, X x y = tensor τ x y := by
  choose σ p positive read using fun n : ℕ => samples (cutoff+n) (Nat.le_add_right _ _)
  obtain ⟨m,n,different,same⟩ := Finite.exists_ne_map_eq_of_infinite σ
  rcases lt_or_gt_of_ne different with smaller | smaller
  · apply exists_tensor_of_two_positiveIsingSamples ρ strict X (cutoff+m) (cutoff+n)
      (Nat.add_lt_add_left smaller _) (σ m) (p m) (p n) (positive m) (positive n) (read m)
    simpa only [same] using read n
  · apply exists_tensor_of_two_positiveIsingSamples ρ strict X (cutoff+n) (cutoff+m)
      (Nat.add_lt_add_left smaller _) (σ n) (p n) (p m) (positive n) (positive m) (read n)
    simpa only [same] using read m

end SymPlGH.TwoSorted
