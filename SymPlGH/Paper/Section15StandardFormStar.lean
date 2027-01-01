module

public import SymPlGH.Paper.Section15StepsStandard
public import SymPlGH.Algebra.SuperStar.Basic

/-!
# Lemma 15.14: an algebra in standard form as a finite `*`-algebra with orthonormal coordinates

For an algebra `ℳ` in standard form on the coordinates `X` (`IsStandardForm m u`), the coordinates `Fin |X|`
(through `Fintype.equivFin X`) carry a finite `*`-algebra (`IsStandardForm.toStar`, trivial parity): the product
`m`, the unit `u`, the star `x ↦ x^♯` with `L_{x^♯} = L_x^*`, and the trace `τ(z) = ⟨1, z⟩ = Tr L_z`, for which the
coordinates are orthonormal, `τ(x^♯ y) = ⟨x, y⟩`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Algebra.SuperStar
open scoped Matrix Kronecker

variable {X : Type} [Fintype X] [DecidableEq X]

namespace IsStandardForm

variable {m : Matrix X (X × X) ℂ} {u : Matrix X Unit ℂ} (h : IsStandardForm m u)

/-- The coordinates of a vector of `ℳ` in `Fin |X|`. -/
def toVec (x : Matrix X Unit ℂ) : Fin (Fintype.card X) → ℂ := fun i => x ((Fintype.equivFin X).symm i) ()

/-- The vector of `ℳ` with given coordinates in `Fin |X|`. -/
def ofVec (v : Fin (Fintype.card X) → ℂ) : Matrix X Unit ℂ := Matrix.of fun x _ => v (Fintype.equivFin X x)

theorem toVec_ofVec (v : Fin (Fintype.card X) → ℂ) : toVec (ofVec v) = v := by
  funext i; simp [toVec, ofVec]

theorem ofVec_toVec (x : Matrix X Unit ℂ) : ofVec (toVec x) = x := by
  ext a b; cases b; simp [toVec, ofVec]

/-- The product in the coordinates `Fin |X|`. -/
def starMul (m : Matrix X (X × X) ℂ) : Matrix (Fin (Fintype.card X)) (Fin (Fintype.card X) × Fin (Fintype.card X)) ℂ :=
  fun i jk => m ((Fintype.equivFin X).symm i) ((Fintype.equivFin X).symm jk.1, (Fintype.equivFin X).symm jk.2)

/-- The star in the coordinates `Fin |X|`: `x^♯ = L_x^* 1`, antilinear. -/
def starMat (m : Matrix X (X × X) ℂ) (u : Matrix X Unit ℂ) : Matrix (Fin (Fintype.card X)) (Fin (Fintype.card X)) ℂ :=
  fun i s => ∑ j : X, star (m j ((Fintype.equivFin X).symm s, (Fintype.equivFin X).symm i)) * u j ()

theorem starMul_toVec (x y : Matrix X Unit ℂ) :
    starMul m *ᵥ vecTensor (toVec x) (toVec y) = toVec (frobeniusLeftAction m x * y) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, vecTensor, toVec, starMul, Fintype.sum_prod_type, Matrix.mul_apply,
    frobeniusLeftAction_apply, Finset.sum_mul]
  rw [← (Fintype.equivFin X).symm.sum_comp]
  simp only [← (Fintype.equivFin X).symm.sum_comp]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem starMat_toVec (x : Matrix X Unit ℂ) :
    starMat m u *ᵥ star (toVec x) = toVec (frobeniusPointAdjoint m u x) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, toVec, starMat, frobeniusPointAdjoint, Matrix.mul_apply,
    Matrix.conjTranspose_apply, frobeniusLeftAction_apply, Pi.star_apply, star_sum, star_mul', Finset.sum_mul]
  rw [Equiv.sum_comp (Fintype.equivFin X).symm (fun j : X => ∑ i2 : X,
    star (m i2 (j, (Fintype.equivFin X).symm i)) * u i2 () * star (x j ()))]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem dot_toVec (x y : Matrix X Unit ℂ) : star (toVec x) ⬝ᵥ toVec y = (xᴴ * y) () () := by
  simp only [dotProduct, toVec, Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact (Fintype.equivFin X).symm.sum_comp (fun j => star (x j ()) * y j ())

local notation "L" => frobeniusLeftAction m
local notation "pa" => frobeniusPointAdjoint m u

theorem starMul_vec (x y : Fin (Fintype.card X) → ℂ) :
    starMul m *ᵥ vecTensor x y = toVec (L (ofVec x) * ofVec y) := by
  rw [← starMul_toVec, toVec_ofVec, toVec_ofVec]

theorem starMat_vec (x : Fin (Fintype.card X) → ℂ) : starMat m u *ᵥ star x = toVec (pa (ofVec x)) := by
  rw [← starMat_toVec, toVec_ofVec]

include h in
theorem leftAction_unitVec : L u = 1 := h.leftUnit

include h in
theorem pa_mul (x y : Matrix X Unit ℂ) : pa (L x * y) = L (pa y) * pa x := by
  apply leftAction_injective h
  rw [← leftAction_conjTranspose h.toSdf, leftAction_leftAction h.toSdf, leftAction_leftAction h.toSdf,
    Matrix.conjTranspose_mul, leftAction_conjTranspose h.toSdf, leftAction_conjTranspose h.toSdf]

include h in
theorem unit_trace_comm (x y : Matrix X Unit ℂ) : (uᴴ * (L x * y)) () () = (uᴴ * (L y * x)) () () := by
  rw [h.unitValue_eq_trace, h.unitValue_eq_trace, leftAction_leftAction h.toSdf, leftAction_leftAction h.toSdf,
    Matrix.trace_mul_comm]

include h in
theorem unit_form (x y : Matrix X Unit ℂ) : (uᴴ * (L (pa x) * y)) () () = (xᴴ * y) () () := by
  rw [h.unitValue_eq_trace, leftAction_leftAction h.toSdf, ← leftAction_conjTranspose h.toSdf,
    h.inner_eq_trace]

/-- **An algebra in standard form as a finite `*`-algebra** with the trivial parity, in the orthonormal
coordinates `Fin |X|`: the product `m`, the unit `u`, the star `x^♯` and the trace `τ = ⟨1, ·⟩`. -/
abbrev toStar : FinSuperStarAlgebra where
  N := Fintype.card X
  γ := 1
  m := starMul m
  u := toVec u
  st := starMat m u
  γ_invol := Matrix.one_mul 1
  γ_herm := Matrix.conjTranspose_one
  assoc x y z := by
    rw [starMul_vec, starMul_vec, ofVec_toVec, starMul_vec, starMul_vec, ofVec_toVec, elem_assoc h]
  unit_left x := by
    rw [starMul_vec, ofVec_toVec, h.leftAction_unitVec, Matrix.one_mul, toVec_ofVec]
  unit_right x := by
    rw [starMul_vec, ofVec_toVec, leftAction_unit h.toSdf, toVec_ofVec]
  even x y := by simp only [Matrix.one_mulVec]
  star_mul x y := by
    rw [starMul_vec, starMat_vec, ofVec_toVec, h.pa_mul, starMat_vec, starMat_vec, starMul_vec, ofVec_toVec,
      ofVec_toVec]
  star_star x := by
    rw [starMat_vec, starMat_vec, ofVec_toVec, pointAdjoint_double h.toSdf, toVec_ofVec]
  star_even x := by simp only [Matrix.one_mulVec]
  trace x y := by
    rw [starMul_vec, starMul_vec, dot_toVec, dot_toVec, h.unit_trace_comm]
  form x y := by
    rw [starMat_vec, starMul_vec, ofVec_toVec, dot_toVec, h.unit_form, ← dot_toVec, toVec_ofVec, toVec_ofVec]

theorem toStar_mul (x y : Matrix X Unit ℂ) : h.toStar.mul (toVec x) (toVec y) = toVec (L x * y) :=
  starMul_toVec x y

theorem toStar_sstar (x : Matrix X Unit ℂ) : h.toStar.sstar (toVec x) = toVec (pa x) :=
  starMat_toVec x

theorem toStar_u : h.toStar.u = toVec u := rfl

theorem toStar_N : h.toStar.N = Fintype.card X := rfl

end IsStandardForm

end SymPlGH.Paper.Section15Steps
