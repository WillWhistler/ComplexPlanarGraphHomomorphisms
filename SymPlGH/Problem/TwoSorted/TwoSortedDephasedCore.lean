module

public import SymPlGH.Problem.TwoSorted.TwoSortedTwinPhaseCompletion
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

/-!
# Dephasing a Hadamard twin quotient

Dephasing reads the cross ratio at a fixed pair of anchor colours.
The anchor phases move into the twin amplitudes, preserving the
expanded interaction and its finite phase period. The cross-ratio
test also gives the exact periods of the dephased quotient.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement
open scoped Matrix

/-- The multiplicative cross ratio with the specified four corners. -/
def coreCrossRatio {K : Type} [Field K] {l r : ℕ} (H : Fin l → Fin r → K)
    (i i' : Fin l) (j j' : Fin r) : K :=
  H i j * H i' j' / (H i j' * H i' j)

/-- One row and one column are rescaled to all ones. -/
def dephasedCore {K : Type} [Field K] {l r : ℕ} (H : Fin l → Fin r → K)
    (i₀ : Fin l) (j₀ : Fin r) : Fin l → Fin r → K :=
  gaugeCore H (fun i => (H i j₀)⁻¹) (fun j => H i₀ j₀ / H i₀ j)

/-- The dephased core entry is the cross ratio of the core with the anchors. -/
theorem dephasedCore_apply {K : Type} [Field K] {l r : ℕ} (H : Fin l → Fin r → K)
    (i₀ i : Fin l) (j₀ j : Fin r) :
    dephasedCore H i₀ j₀ i j = coreCrossRatio H i i₀ j j₀ := by
  simp only [dephasedCore, coreCrossRatio, gaugeCore, div_eq_mul_inv, mul_inv_rev]
  ring

/-- For a zero-free core, the dephased core is 1 on the anchor row and column. -/
theorem dephasedCore_anchor {K : Type} [Field K] {l r : ℕ} (H : Fin l → Fin r → K)
    (hnz : ∀ i j, H i j ≠ 0) (i₀ : Fin l) (j₀ : Fin r) :
    (∀ i, dephasedCore H i₀ j₀ i j₀ = 1) ∧ (∀ j, dephasedCore H i₀ j₀ i₀ j = 1) := by
  constructor
  · intro i
    rw [dephasedCore_apply, coreCrossRatio, div_self (mul_ne_zero (hnz _ _) (hnz _ _))]
  · intro j
    rw [dephasedCore_apply, coreCrossRatio, mul_comm (H i₀ j),
      div_self (mul_ne_zero (hnz _ _) (hnz _ _))]

/-- Gauging a supported table preserves all its cross ratios. -/
theorem coreCrossRatio_gaugeCore {K : Type} [Field K] {l r : ℕ}
    (H : Fin l → Fin r → K) (hnz : ∀ i j, H i j ≠ 0)
    (u : Fin l → K) (v : Fin r → K) (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0)
    (i i' : Fin l) (j j' : Fin r) :
    coreCrossRatio (gaugeCore H u v) i i' j j' = coreCrossRatio H i i' j j' := by
  unfold coreCrossRatio gaugeCore
  field_simp [hnz, hu, hv]

private theorem inv_mem_unitary_of_complex {z : ℂ} (h : z ∈ unitary ℂ) :
    z⁻¹ ∈ unitary ℂ := by
  rw [inv_eq_of_mul_eq_one_right (Unitary.mul_star_self_of_mem h)]
  exact Unitary.star_mem h

/-- Row and column gauges by unit phases preserve the Hadamard condition. -/
theorem gaugeCore_isHadamard {q : ℕ} (H : Matrix (Fin q) (Fin q) ℂ)
    (hadamard : H.IsHadamard) (positive : 0 < q) (u v : Fin q → ℂ)
    (hu : ∀ i, u i ∈ unitary ℂ) (hv : ∀ j, v j ∈ unitary ℂ) :
    (show Matrix (Fin q) (Fin q) ℂ from gaugeCore H u v).IsHadamard := by
  let A : Matrix (Fin q) (Fin q) ℂ := gaugeCore H u v
  have orderNonzero : (Fintype.card (Fin q) : ℂ) ≠ 0 := by
    simpa only [Fintype.card_fin, Nat.cast_ne_zero] using positive.ne'
  apply Matrix.IsHadamard.of_mul_conjTranspose
    (fun i j => mul_mem (mul_mem (hu i) (hadamard.apply_mem i j)) (hv j)) ?_
    (isRegular_iff_ne_zero.mpr orderNonzero)
  ext i j
  have rowGram : (A * Aᴴ) i j = u i * star (u j) * (H * Hᴴ) i j := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    simp only [Matrix.conjTranspose_apply]
    change (u i * H i c * v c) * star (u j * H j c * v c) =
      u i * star (u j) * (H i c * star (H j c))
    simp only [star_mul]
    calc
      _ = (v c * star (v c)) * ((u i * star (u j)) * (H i c * star (H j c))) := by ring
      _ = _ := by rw [Unitary.mul_star_self_of_mem (hv c), one_mul]
  change (A * Aᴴ) i j = _
  rw [rowGram, hadamard.mul_conjTranspose]
  by_cases h : i = j
  · subst j
    rw [Unitary.mul_star_self_of_mem (hu i), one_mul]
  · simp [Matrix.one_apply_ne h]

/-- Dephasing a complex Hadamard matrix preserves its two orthogonality
conditions and unitary entries. -/
theorem dephasedCore_isHadamard {q : ℕ} (H : Matrix (Fin q) (Fin q) ℂ)
    (hadamard : H.IsHadamard) (i₀ j₀ : Fin q) :
    (show Matrix (Fin q) (Fin q) ℂ from dephasedCore H i₀ j₀).IsHadamard := by
  apply gaugeCore_isHadamard H hadamard (Fin.pos i₀)
  · intro i
    exact inv_mem_unitary_of_complex (hadamard.apply_mem i j₀)
  · intro j
    rw [div_eq_mul_inv]
    exact mul_mem (hadamard.apply_mem i₀ j₀) (inv_mem_unitary_of_complex (hadamard.apply_mem i₀ j))

namespace TwinPhaseCompletionData

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)

/-- Move the removed anchor phases into the expanded colour amplitudes.
A supplied common period of the core and twin phases is preserved. -/
def dephased (i₀ : Fin c) (j₀ : Fin d)
    (corePeriod : ∀ i j, D.core i j ^ D.period = 1) : TwinPhaseCompletionData F l r c d :=
  { D with
    core := dephasedCore D.core i₀ j₀
    leftPhase := fun a => D.leftPhase a * D.core (D.leftClass a) j₀
    rightPhase := fun b => (D.core i₀ (D.rightClass b) / D.core i₀ j₀) * D.rightPhase b
    leftPhase_pow := fun a => by rw [mul_pow, D.leftPhase_pow, corePeriod, one_mul]
    rightPhase_pow := fun b => by rw [mul_pow, div_pow, corePeriod, corePeriod, D.rightPhase_pow,
                                      div_one, one_mul] }

end TwinPhaseCompletionData
end SymPlGH.TwoSorted
