module

public import SymPlGH.Evaluation.Odd.Record.RightLinClosure
public import SymPlGH.Evaluation.Odd.Record.PhaseSetup

/-!
# Adjoints of right-linear opened maps

Lemmas 13.19, 13.25 and 13.28 (the special dagger Frobenius reference, unitary passages).

* `adj_rightMul`: `R_z^* = R_{z^♯}` with `z^♯ = R_z^*(1)` (`rstar`), from the right Frobenius law;
  `rstar_rstar`: `♯` is an involution.
* `wordPassage_cinv_eq_adj`: the word passages are unitary.
* `adj_passRightAct`: the adjoint of the transported right action of `z` is that of `z^♯`.
* `olin_oadj`: the adjoint of a right-linear opened map is right-linear.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The record adjoint of a reindexed matrix is the adjoint reindexed with rows and columns
exchanged. -/
theorem adj_submatrix {m n m' n' : Type} (M : Matrix m n L.K) (r : m' → m) (c : n' → n) :
    R.adj (M.submatrix r c) = (R.adj M).submatrix c r := by
  ext i j
  simp [adj]

/-- **The adjoint of a right multiplication is left-linear**: `R_z^* m = m (I ⊗ R_z^*)`. -/
theorem adj_rightMul_mul (z : R.Reg → L.K) :
    R.adj (rightMulR (R.regAlgebra laws) z) * R.mul =
      R.mul * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ R.adj (rightMulR (R.regAlgebra laws) z)) := by
  have h := congrArg R.adj (R.comul_rightMul laws z)
  rw [R.adj_mul, R.adj_mul, R.adj_kronecker, R.adj_one] at h
  have hc : R.adj R.comul = R.mul := R.adj_adj laws R.mul
  rw [hc] at h
  exact h

/-- The right involution `z^♯ = R_z^*(1)`. -/
def rstar (z : R.Reg → L.K) : R.Reg → L.K :=
  fun i => ∑ j, R.adj (rightMulR (R.regAlgebra laws) z) i j * R.unit j

/-- **`R_z^* = R_{z^♯}`.** -/
theorem adj_rightMul (z : R.Reg → L.K) :
    R.adj (rightMulR (R.regAlgebra laws) z) = rightMulR (R.regAlgebra laws) (R.rstar laws z) := by
  set T := R.adj (rightMulR (R.regAlgebra laws) z)
  have hT := R.adj_rightMul_mul laws z
  ext i b
  have h1 : ∀ a c, ∑ t, T i t * R.mul t (a, c) = ∑ c', R.mul i (a, c') * T c' c := by
    intro a c
    have h := congrFun (congrFun hT i) (a, c)
    rw [Matrix.mul_apply, mul_one_kron_apply] at h
    exact h
  calc T i b = ∑ u, R.unit u * ∑ t, T i t * R.mul t (b, u) := by
        rw [sum_mul_sum_swap']
        calc T i b = ∑ t, T i t * ∑ u, R.unit u * R.mul t (b, u) := by
              simp only [laws.mul_unit, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
                Finset.mem_univ, ite_true]
          _ = _ := by
              refine Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ u, R.unit u * ∑ c', R.mul i (b, c') * T c' u := by simp only [h1]
    _ = ∑ c', R.mul i (b, c') * R.rstar laws z c' := by
        rw [sum_mul_sum_swap']
        refine Finset.sum_congr rfl fun c' _ => ?_
        simp only [rstar, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = rightMulR (R.regAlgebra laws) (R.rstar laws z) i b := rfl

/-- Right multiplication on the regular algebra is injective. -/
theorem rightMulR_injective {z w : R.Reg → L.K}
    (h : rightMulR (R.regAlgebra laws) z = rightMulR (R.regAlgebra laws) w) : z = w := by
  funext i
  have key : ∀ x : R.Reg → L.K, ∑ a, R.unit a * rightMulR (R.regAlgebra laws) x i a = x i := by
    intro x
    simp only [rightMulR, regAlgebra, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ b, ∑ a, R.unit a * (R.mul i (a, b) * x b) = ∑ b, (∑ a, R.unit a * R.mul i (a, b)) * x b := by
          refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = x i := by simp [laws.unit_mul]
  rw [← key z, ← key w, h]

/-- **`♯` is an involution.** -/
theorem rstar_rstar (z : R.Reg → L.K) : R.rstar laws (R.rstar laws z) = z := by
  apply R.rightMulR_injective laws
  rw [← R.adj_rightMul laws, ← R.adj_rightMul laws, R.adj_adj laws]

/-- A passage is unitary when its inverse is its adjoint. -/
def Unitary {Y : Type} [Fintype Y] [DecidableEq Y] (P : RefPassage R.Reg Y L.K) : Prop :=
  P.cinv = R.adj P.c

/-- The trivial passage is unitary. -/
theorem unitary_trivial : R.Unitary (RefPassage.trivial R.Reg L.K) := by
  ext p q
  simp only [RefPassage.trivial, adj, Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply]
  split_ifs <;> simp_all

/-- The cable of two unitary passages is unitary. -/
theorem unitary_cable {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    {P : RefPassage R.Reg Y L.K} {P' : RefPassage R.Reg Y' L.K} (h : R.Unitary P) (h' : R.Unitary P') :
    R.Unitary (P.cable P') := by
  unfold Unitary at h h' ⊢
  simp only [RefPassage.cable]
  rw [R.adj_mul, R.adj_submatrix, R.adj_submatrix, R.adj_kronecker, R.adj_kronecker, R.adj_one, R.adj_one,
    ← h, ← h']

/-- The passage of the reference through a letter is unitary. -/
theorem unitary_letter (a : Fin R.letters) : R.Unitary (R.refPassage laws a) := rfl

/-- **The word passages are unitary.** -/
theorem unitary_word : ∀ w : List (Fin R.letters), R.Unitary (wordPassage (R.refPassage laws) w)
  | [] => R.unitary_trivial
  | a :: w => R.unitary_cable (R.unitary_letter laws a) (unitary_word w)

/-- **The adjoint of the transported right action.** -/
theorem adj_passRightAct {Y : Type} [Fintype Y] [DecidableEq Y] (P : RefPassage R.Reg Y L.K)
    (hP : R.Unitary P) (z : R.Reg → L.K) :
    R.adj (passRightAct (R.regAlgebra laws) P z) = passRightAct (R.regAlgebra laws) P (R.rstar laws z) := by
  unfold Unitary at hP
  simp only [passRightAct]
  rw [R.adj_mul, R.adj_mul, R.adj_kronecker, R.adj_one, R.adj_rightMul laws, hP, R.adj_adj laws,
    Matrix.mul_assoc]

variable {laws} in
/-- **The adjoint of a right-linear opened map is right-linear.** -/
theorem olin_oadj {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.OLin laws f) :
    R.OLin laws (oadj laws f) := by
  unfold OLin at hf ⊢
  rw [oadj, atUnit_leftExtend]
  intro w
  have h := congrArg R.adj (hf (R.rstar laws w))
  rw [R.adj_mul, R.adj_mul, R.adj_passRightAct laws _ (R.unitary_word laws u),
    R.adj_passRightAct laws _ (R.unitary_word laws v), R.rstar_rstar laws] at h
  exact h.symm

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
