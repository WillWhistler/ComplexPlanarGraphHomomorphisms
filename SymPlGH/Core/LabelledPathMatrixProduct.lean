module

public import PlanarHom.PathPowerSemantics

/-!
# Finite labelled paths and ordered matrix products

Each path edge may carry its own matrix. Summing the colours of the
private path vertices gives the ordered product of those matrices,
including when the endpoint colours coincide.
-/

@[expose] public section

noncomputable section
namespace SymPlGH

open scoped BigOperators Matrix
open PlanarHom.PathPower

/-- The ordered product of the `n + 1` matrices on a path. -/
def labelledPathProduct {C R : Type*} [Fintype C] [CommSemiring R] :
    (n : ℕ) → (Fin (n + 1) → Matrix C C R) → Matrix C C R
  | 0, W => W 0
  | n + 1, W => W 0 * labelledPathProduct n (fun k => W k.succ)

/-- The edge product for one assignment to the private path vertices. -/
def labelledPathWeight {C R : Type*} [Fintype C] [CommSemiring R]
    (n : ℕ) (W : Fin (n + 1) → Matrix C C R)
    (x y : C) (τ : Fin n → C) : R :=
  ∏ k : Fin (n + 1),
    W k (sourceColor n x τ k) (targetColor n y τ k)

/-- A path of length zero has the weight of its single step. -/
@[simp] theorem labelledPathWeight_zero
    {C R : Type*} [Fintype C] [CommSemiring R]
    (W : Fin 1 → Matrix C C R) (x y : C) (τ : Fin 0 → C) :
    labelledPathWeight 0 W x y τ = W 0 x y := by
  simp [labelledPathWeight, sourceColor, targetColor]

/-- The weight of a longer path is the first step times the rest. -/
theorem labelledPathWeight_cons
    {C R : Type*} [Fintype C] [DecidableEq C] [CommSemiring R]
    (n : ℕ) (W : Fin (n + 2) → Matrix C C R)
    (x y z : C) (τ : Fin n → C) :
    labelledPathWeight (n + 1) W x y (Fin.cons z τ) =
      W 0 x z * labelledPathWeight n (fun k => W k.succ) z y τ := by
  rw [labelledPathWeight, Fin.prod_univ_succ]
  rw [show sourceColor (n + 1) x (Fin.cons z τ) 0 = x by rfl]
  rw [show targetColor (n + 1) y (Fin.cons z τ) 0 = z by rfl]
  congr 1
  unfold labelledPathWeight
  apply Finset.prod_congr rfl
  intro k _
  rw [sourceColor_cons, targetColor_cons]

/-- The sum over internal colours is the ordered product of the
individual edge matrices. -/
theorem sum_labelledPathWeight
    {C R : Type*} [Fintype C] [DecidableEq C] [CommSemiring R]
    (n : ℕ) (W : Fin (n + 1) → Matrix C C R) (x y : C) :
    (∑ τ : Fin n → C, labelledPathWeight n W x y τ) =
      (labelledPathProduct n W) x y := by
  induction n generalizing x with
  | zero => simp [labelledPathProduct]
  | succ n ih =>
    calc
      _ = ∑ p : C × (Fin n → C),
          labelledPathWeight (n + 1) W x y (Fin.cons p.1 p.2) := by
        apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => C)).symm
        intro τ
        simp
      _ = ∑ z : C, ∑ τ : Fin n → C,
          W 0 x z * labelledPathWeight n (fun k => W k.succ) z y τ := by
        rw [Fintype.sum_prod_type]
        simp only [labelledPathWeight_cons]
      _ = ∑ z : C, W 0 x z *
          (labelledPathProduct n (fun k => W k.succ)) z y := by
        simp only [← Finset.mul_sum, ih]
      _ = (labelledPathProduct (n + 1) W) x y := by
        rw [labelledPathProduct, Matrix.mul_apply]

end SymPlGH
