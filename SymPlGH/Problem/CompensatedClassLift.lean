module

public import SymPlGH.Problem.UniformClassCompression
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionClassRowGram
public import SymPlGH.Problem.CompensatedCubeCurvature
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Compensated squares of uniform class lifts

The two middle phases cancel in the series product, leaving the
common fibre size. Entrywise compensation cancels the remaining
root phases. The resulting table depends only on the two quotient
classes, with an explicit scalar suitable for exact recovery.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Boolean (Cube)
open scoped Matrix Classical

/-- The normalized class table after a series square and entrywise
compensation by the inverse of the original phase. -/
def phaseCompensatedClassSquare {I : Type*} [Fintype I]
    (phase L : Matrix I I ℂ) : Matrix I I ℂ :=
  (phase.map Inv.inv) ⊙ ((phase ⊙ L) * (phase ⊙ L))

variable {X : Type*} [Fintype X]

private def phasedClassLift (S : Setoid X) (ρ : X → ℂ)
    (A : Matrix (Quotient S) (Quotient S) ℂ) : Matrix X X ℂ :=
  fun x y => (ρ x * star (ρ y)) * liftClassKernel S A x y

private theorem phasedClassLift_mul (S : Setoid X) (n : ℕ)
    (card : ∀ i : Quotient S, Fintype.card {x : X // Quotient.mk S x = i} = n)
    (ρ : X → ℂ) (unit : ∀ x, ‖ρ x‖ = 1)
    (A B : Matrix (Quotient S) (Quotient S) ℂ) :
    phasedClassLift S ρ A * phasedClassLift S ρ B = (n : ℂ) • phasedClassLift S ρ (A * B) := by
  ext x y
  let q := Quotient.mk S
  let path (c : Quotient S) := (ρ x * star (ρ y)) * (A (q x) c * B c (q y))
  change (∑ z : X, phasedClassLift S ρ A x z * phasedClassLift S ρ B z y) =
    (n : ℂ) * ((ρ x * star (ρ y)) * (∑ c : Quotient S, A (q x) c * B c (q y)))
  calc
    _ = ∑ z : X, path (q z) := by
      apply Finset.sum_congr rfl
      intro z _
      change ((ρ x * star (ρ z)) * A (q x) (q z)) *
        ((ρ z * star (ρ y)) * B (q z) (q y)) = _
      calc
        _ = (ρ z * star (ρ z)) * path (q z) := by unfold path; ac_rfl
        _ = _ := by rw [unitPhase_mul_star _ (unit z), one_mul]
    _ = (n : ℂ) * ∑ c : Quotient S, path c := SymPlGH.Core.sum_uniformQuotient S n card path
    _ = _ := by simp only [path, Finset.mul_sum]

/-- On one full positive component, compensation cancels the original
row and column phases. The resulting class lift has the common fibre
size as its only scalar. -/
theorem phasedClassLift_compensatedSquare
    (S : Setoid X) (n : ℕ)
    (card : ∀ i : Quotient S, Fintype.card {x : X // Quotient.mk S x = i} = n)
    (ρ : X → ℂ) (unit : ∀ x, ‖ρ x‖ = 1)
    (G : Matrix X X ℂ) (N T L : Matrix (Quotient S) (Quotient S) ℂ)
    (decompose : ∀ x y, G x y =
      (ρ x * star (ρ y)) * N (Quotient.mk S x) (Quotient.mk S y)) :
    let K := G ⊙ liftClassKernel S (L ⊙ T.map Inv.inv)
    (K * K) ⊙ (G.map Inv.inv ⊙ liftClassKernel S T) =
      (n : ℂ) • liftClassKernel S (phaseCompensatedClassSquare (N ⊙ T.map Inv.inv) L) := by
  let phase := N ⊙ T.map Inv.inv
  let q := Quotient.mk S
  let K := G ⊙ liftClassKernel S (L ⊙ T.map Inv.inv)
  change (K * K) ⊙ (G.map Inv.inv ⊙ liftClassKernel S T) =
    (n : ℂ) • liftClassKernel S (phaseCompensatedClassSquare phase L)
  have phaseLift : K = phasedClassLift S ρ (phase ⊙ L) := by
    ext x y
    simp only [K, phasedClassLift, phase, liftClassKernel, Matrix.hadamard_apply,
      Matrix.map_apply, decompose]
    ac_rfl
  rw [phaseLift, phasedClassLift_mul S n card ρ unit]
  ext x y
  let f := ρ x * star (ρ y)
  let i := q x
  let j := q y
  let A := phase ⊙ L
  have rhoLive (z : X) : ρ z ≠ 0 := by
    intro zero
    simpa [zero] using unit z
  have fLive : f ≠ 0 := mul_ne_zero (rhoLive x) (star_ne_zero.mpr (rhoLive y))
  have compensate : (G x y)⁻¹ * T i j = (f * phase i j)⁻¹ := by
    change (G x y)⁻¹ * T i j = (f * (N i j * (T i j)⁻¹))⁻¹
    rw [decompose x y]
    change (f * N i j)⁻¹ * T i j = (f * (N i j * (T i j)⁻¹))⁻¹
    rw [← mul_assoc, mul_inv_rev (f * N i j) ((T i j)⁻¹), inv_inv]
    exact mul_comm _ _
  change ((n : ℂ) * (f * (A * A) i j)) * ((G x y)⁻¹ * T i j) =
    (n : ℂ) * ((phase i j)⁻¹ * (A * A) i j)
  rw [compensate, mul_inv_rev]
  calc
    _ = (f * f⁻¹) * ((n : ℂ) * ((phase i j)⁻¹ * (A * A) i j)) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel₀ fLive, one_mul]

end SymPlGH.TwoSorted
