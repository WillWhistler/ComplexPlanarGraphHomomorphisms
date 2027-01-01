module

public import SymPlGH.Evaluation.Odd.Record.Completion

/-!
# One restriction at the root

The completion `f̂ = (m ⊗ 1)(1 ⊗ c_V⁻¹ (f ⊗ 1) c_Y)` of a map `f : Y → V` of the reference tree
(`completion`) is formed over an algebra with a unit (`RegAlgebra`), here the algebra of lists. Let
`p` be a projection of the lists that commutes with the product on either factor
(`m (p ⊗ 1) = p m = m (1 ⊗ p)`) and is carried unchanged across the passages
(`c_Y (p ⊗ 1) = (1 ⊗ p) c_Y`). Then

* `f̂ (p ⊗ 1 ⊗ 1) = (p ⊗ 1) f̂ = f̂ (1 ⊗ p ⊗ 1)` (`completion_projection_left`,
  `completion_projection_middle`), and
* for a splitting `ι κ = p`, `κ ι = 1` of `p` through the range `N`, the restriction of
  `(p ⊗ 1) f̂` to `N ⊗ N ⊗ Y` is the completion formed over the restricted algebra with the
  restricted passages (`restrict_completion`).

The restricted algebra is `restrictAlgebra` and the restricted passage `restrictPassage`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OneRestriction

open Matrix SymPlGH.Evaluation.Odd.Record
open scoped Kronecker BigOperators

variable {𝕜 : Type} [CommRing 𝕜] {Λ K : Type} [Fintype Λ] [DecidableEq Λ] [Fintype K]
  [DecidableEq K]
variable {Y V : Type} [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V]

/-- The left factor multiplied in by an arbitrary product matrix. -/
def extendBy {I A B T : Type} [Fintype T] (m : Matrix I (A × T) 𝕜) (X : Matrix (T × V) (B × Y) 𝕜) :
    Matrix (I × V) ((A × B) × Y) 𝕜 :=
  Matrix.of fun p q => ∑ t, m p.1 (q.1.1, t) * X (t, p.2) (q.1.2, q.2)

omit [Fintype Y] [DecidableEq Y] [Fintype V] [DecidableEq V] in
theorem leftExtend_eq_extendBy (A : RegAlgebra Λ 𝕜) (X : Matrix (Λ × V) (Λ × Y) 𝕜) :
    leftExtend A X = extendBy A.mul X := rfl

theorem extendBy_mul_kronecker {I A A' B B' T : Type} [Fintype T] [Fintype A] [Fintype B]
    [DecidableEq T] (m : Matrix I (A × T) 𝕜) (X : Matrix (T × V) (B × Y) 𝕜)
    (M : Matrix A A' 𝕜) (N : Matrix B B' 𝕜) :
    extendBy m X * ((M ⊗ₖ N) ⊗ₖ (1 : Matrix Y Y 𝕜)) =
      extendBy (m * (M ⊗ₖ (1 : Matrix T T 𝕜))) (X * (N ⊗ₖ (1 : Matrix Y Y 𝕜))) := by
  ext ⟨i, v⟩ ⟨⟨a, b⟩, y⟩
  simp only [extendBy, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, x1]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun t _ => ?_
  ring

theorem kronecker_mul_extendBy {I I' A B T : Type} [Fintype I] [Fintype T]
    (M : Matrix I' I 𝕜) (m : Matrix I (A × T) 𝕜) (X : Matrix (T × V) (B × Y) 𝕜) :
    (M ⊗ₖ (1 : Matrix V V 𝕜)) * extendBy m X = extendBy (M * m) X := by
  ext ⟨i, v⟩ ⟨⟨a, b⟩, y⟩
  simp only [extendBy, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => ?_
  ring

theorem extendBy_right {I A B T T' : Type} [Fintype T] [Fintype T'] [DecidableEq T] [Fintype A]
    [DecidableEq A] (m : Matrix I (A × T') 𝕜) (M : Matrix T' T 𝕜) (X : Matrix (T × V) (B × Y) 𝕜) :
    extendBy (m * ((1 : Matrix A A 𝕜) ⊗ₖ M)) X = extendBy m ((M ⊗ₖ (1 : Matrix V V 𝕜)) * X) := by
  ext ⟨i, v⟩ ⟨⟨a, b⟩, y⟩
  simp only [extendBy, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-! ## The restricted algebra and passages -/

variable (p : Matrix Λ Λ 𝕜) (ι : Matrix Λ K 𝕜) (κ : Matrix K Λ 𝕜)

/-- The product restricted to the range of a splitting `ι κ` of `p`. -/
def restrictMul (A : RegAlgebra Λ 𝕜) : Matrix K (K × K) 𝕜 := κ * A.mul * (ι ⊗ₖ ι)

/-- The unit restricted to the range of a splitting of `p`. -/
def restrictUnit (A : RegAlgebra Λ 𝕜) : K → 𝕜 := κ *ᵥ A.unit

variable {p ι κ}

/-- A function as a column. -/
def ucol {Λ : Type} (u : Λ → 𝕜) : Matrix Λ Unit 𝕜 := Matrix.of fun a _ => u a
/-- The unit law as a matrix identity: the entry at `(i, ((), b))` is `[i = b]`. -/
def unitE (Λ : Type) [DecidableEq Λ] : Matrix Λ (Unit × Λ) 𝕜 := Matrix.of fun i q => if i = q.2 then 1 else 0

omit [Fintype K] [DecidableEq K] in
theorem mul_ucol (A : RegAlgebra Λ 𝕜) : A.mul * (ucol A.unit ⊗ₖ (1 : Matrix Λ Λ 𝕜)) = unitE Λ := by
  ext i ⟨u, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, ucol, Matrix.of_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, unitE]
  rw [← A.unit_mul i b]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

omit [Fintype K] [DecidableEq K] in
theorem unit_law_of (mul : Matrix Λ (Λ × Λ) 𝕜) (unit : Λ → 𝕜)
    (h : mul * (ucol unit ⊗ₖ (1 : Matrix Λ Λ 𝕜)) = unitE Λ) (i b : Λ) :
    ∑ a, unit a * mul i (a, b) = if i = b then 1 else 0 := by
  have e := congrFun (congrFun h i) ((), b)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, ucol, Matrix.of_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, unitE] at e
  rw [← e]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem unitE_mul (ι : Matrix Λ K 𝕜) :
    unitE Λ * ((1 : Matrix Unit Unit 𝕜) ⊗ₖ ι) = ι * unitE K := by
  ext i ⟨u, k⟩
  simp [unitE, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply]

omit [DecidableEq Λ] [Fintype K] [DecidableEq K] in
theorem ucol_mulVec (κ : Matrix K Λ 𝕜) (u : Λ → 𝕜) : ucol (κ *ᵥ u) = κ * ucol u := by
  ext k x
  simp [ucol, Matrix.mulVec, dotProduct, Matrix.mul_apply]

theorem restrict_unit_matrix (A : RegAlgebra Λ 𝕜)
    (mulL : A.mul * (p ⊗ₖ (1 : Matrix Λ Λ 𝕜)) = p * A.mul)
    (split : ι * κ = p) (retract : κ * ι = 1) :
    (κ * A.mul * (ι ⊗ₖ ι)) * (ucol (κ *ᵥ A.unit) ⊗ₖ (1 : Matrix K K 𝕜)) = unitE K := by
  have inner : (ι ⊗ₖ ι) * ((κ * ucol A.unit) ⊗ₖ (1 : Matrix K K 𝕜)) =
      (p ⊗ₖ (1 : Matrix Λ Λ 𝕜)) * (ucol A.unit ⊗ₖ (1 : Matrix Λ Λ 𝕜)) *
        ((1 : Matrix Unit Unit 𝕜) ⊗ₖ ι) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_assoc, split, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  calc κ * A.mul * (ι ⊗ₖ ι) * (ucol (κ *ᵥ A.unit) ⊗ₖ (1 : Matrix K K 𝕜))
      = κ * (A.mul * (p ⊗ₖ (1 : Matrix Λ Λ 𝕜))) * (ucol A.unit ⊗ₖ (1 : Matrix Λ Λ 𝕜)) *
          ((1 : Matrix Unit Unit 𝕜) ⊗ₖ ι) := by
        rw [ucol_mulVec, Matrix.mul_assoc, inner]; simp only [Matrix.mul_assoc]
    _ = κ * p * (A.mul * (ucol A.unit ⊗ₖ (1 : Matrix Λ Λ 𝕜))) * ((1 : Matrix Unit Unit 𝕜) ⊗ₖ ι) := by
        rw [mulL]; simp only [Matrix.mul_assoc]
    _ = unitE K := by
        rw [mul_ucol, Matrix.mul_assoc, unitE_mul, ← split, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          retract, Matrix.one_mul, retract, Matrix.one_mul]

/-- **The restricted algebra.** If `p` commutes with the product on the left factor and splits as
`ι κ` with `κ ι = 1`, the product `κ m (ι ⊗ ι)` and the unit `κ η` on the range satisfy the unit
law. -/
def restrictAlgebra (A : RegAlgebra Λ 𝕜)
    (mulL : A.mul * (p ⊗ₖ (1 : Matrix Λ Λ 𝕜)) = p * A.mul)
    (split : ι * κ = p) (retract : κ * ι = 1) : RegAlgebra K 𝕜 where
  mul := restrictMul ι κ A
  unit := restrictUnit κ A
  unit_mul := unit_law_of _ _ (restrict_unit_matrix A mulL split retract)

theorem cinv_commute (P : RefPassage Λ Y 𝕜)
    (carry : P.c * (p ⊗ₖ (1 : Matrix Y Y 𝕜)) = ((1 : Matrix Y Y 𝕜) ⊗ₖ p) * P.c) :
    P.cinv * ((1 : Matrix Y Y 𝕜) ⊗ₖ p) = (p ⊗ₖ (1 : Matrix Y Y 𝕜)) * P.cinv := by
  calc P.cinv * ((1 : Matrix Y Y 𝕜) ⊗ₖ p)
      = P.cinv * ((1 : Matrix Y Y 𝕜) ⊗ₖ p) * (P.c * P.cinv) := by rw [P.c_cinv, Matrix.mul_one]
    _ = P.cinv * (((1 : Matrix Y Y 𝕜) ⊗ₖ p) * P.c) * P.cinv := by simp only [Matrix.mul_assoc]
    _ = (P.cinv * P.c) * (p ⊗ₖ (1 : Matrix Y Y 𝕜)) * P.cinv := by
        rw [← carry]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [P.cinv_c, Matrix.one_mul]

/-- **The restricted passage**: a passage that carries `p` unchanged restricts to the range of a
splitting of `p`. -/
def restrictPassage (P : RefPassage Λ Y 𝕜)
    (carry : P.c * (p ⊗ₖ (1 : Matrix Y Y 𝕜)) = ((1 : Matrix Y Y 𝕜) ⊗ₖ p) * P.c)
    (split : ι * κ = p) (retract : κ * ι = 1) : RefPassage K Y 𝕜 where
  c := ((1 : Matrix Y Y 𝕜) ⊗ₖ κ) * P.c * (ι ⊗ₖ (1 : Matrix Y Y 𝕜))
  cinv := (κ ⊗ₖ (1 : Matrix Y Y 𝕜)) * P.cinv * ((1 : Matrix Y Y 𝕜) ⊗ₖ ι)
  c_cinv := by
    have κp : κ * p = κ := by rw [← split, ← Matrix.mul_assoc, retract, Matrix.one_mul]
    have h1 : (ι ⊗ₖ (1 : Matrix Y Y 𝕜)) * (κ ⊗ₖ (1 : Matrix Y Y 𝕜)) = p ⊗ₖ (1 : Matrix Y Y 𝕜) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, split]
    have h2 : ((1 : Matrix Y Y 𝕜) ⊗ₖ κ) * ((1 : Matrix Y Y 𝕜) ⊗ₖ p) = (1 : Matrix Y Y 𝕜) ⊗ₖ κ := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, κp]
    have h3 : ((1 : Matrix Y Y 𝕜) ⊗ₖ κ) * ((1 : Matrix Y Y 𝕜) ⊗ₖ ι) = 1 := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, retract, Matrix.one_kronecker_one]
    calc ((1 : Matrix Y Y 𝕜) ⊗ₖ κ) * P.c * (ι ⊗ₖ (1 : Matrix Y Y 𝕜)) *
          ((κ ⊗ₖ (1 : Matrix Y Y 𝕜)) * P.cinv * ((1 : Matrix Y Y 𝕜) ⊗ₖ ι))
        = ((1 : Matrix Y Y 𝕜) ⊗ₖ κ) * (P.c * ((ι ⊗ₖ (1 : Matrix Y Y 𝕜)) *
            (κ ⊗ₖ (1 : Matrix Y Y 𝕜)))) * P.cinv * ((1 : Matrix Y Y 𝕜) ⊗ₖ ι) := by
          simp only [Matrix.mul_assoc]
      _ = (((1 : Matrix Y Y 𝕜) ⊗ₖ κ) * ((1 : Matrix Y Y 𝕜) ⊗ₖ p)) * (P.c * P.cinv) *
            ((1 : Matrix Y Y 𝕜) ⊗ₖ ι) := by
          rw [h1, carry]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h2, P.c_cinv, Matrix.mul_one, h3]
  cinv_c := by
    have κp : κ * p = κ := by rw [← split, ← Matrix.mul_assoc, retract, Matrix.one_mul]
    have back := cinv_commute P carry
    have h1 : ((1 : Matrix Y Y 𝕜) ⊗ₖ ι) * ((1 : Matrix Y Y 𝕜) ⊗ₖ κ) = (1 : Matrix Y Y 𝕜) ⊗ₖ p := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, split]
    have h2 : (κ ⊗ₖ (1 : Matrix Y Y 𝕜)) * (p ⊗ₖ (1 : Matrix Y Y 𝕜)) = κ ⊗ₖ (1 : Matrix Y Y 𝕜) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, κp]
    have h3 : (κ ⊗ₖ (1 : Matrix Y Y 𝕜)) * (ι ⊗ₖ (1 : Matrix Y Y 𝕜)) = 1 := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, retract, Matrix.one_kronecker_one]
    calc (κ ⊗ₖ (1 : Matrix Y Y 𝕜)) * P.cinv * ((1 : Matrix Y Y 𝕜) ⊗ₖ ι) *
          (((1 : Matrix Y Y 𝕜) ⊗ₖ κ) * P.c * (ι ⊗ₖ (1 : Matrix Y Y 𝕜)))
        = (κ ⊗ₖ (1 : Matrix Y Y 𝕜)) * (P.cinv * (((1 : Matrix Y Y 𝕜) ⊗ₖ ι) *
            ((1 : Matrix Y Y 𝕜) ⊗ₖ κ))) * P.c * (ι ⊗ₖ (1 : Matrix Y Y 𝕜)) := by
          simp only [Matrix.mul_assoc]
      _ = ((κ ⊗ₖ (1 : Matrix Y Y 𝕜)) * (p ⊗ₖ (1 : Matrix Y Y 𝕜))) * (P.cinv * P.c) *
            (ι ⊗ₖ (1 : Matrix Y Y 𝕜)) := by
          rw [h1, back]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h2, P.cinv_c, Matrix.mul_one, h3]

/-! ## The projection passes through the completion -/

variable (A : RegAlgebra Λ 𝕜) (PY : RefPassage Λ Y 𝕜) (PV : RefPassage Λ V 𝕜) (f : Matrix V Y 𝕜)

/-- The conjugate of a map by passages that carry `p` unchanged commutes with `p`. -/
theorem conjugate_projection
    (carryY : PY.c * (p ⊗ₖ (1 : Matrix Y Y 𝕜)) = ((1 : Matrix Y Y 𝕜) ⊗ₖ p) * PY.c)
    (carryV : PV.c * (p ⊗ₖ (1 : Matrix V V 𝕜)) = ((1 : Matrix V V 𝕜) ⊗ₖ p) * PV.c) :
    conjugate PY PV f * (p ⊗ₖ (1 : Matrix Y Y 𝕜)) = (p ⊗ₖ (1 : Matrix V V 𝕜)) * conjugate PY PV f := by
  have back := cinv_commute PV carryV
  unfold conjugate
  calc PV.cinv * (f ⊗ₖ (1 : Matrix Λ Λ 𝕜)) * PY.c * (p ⊗ₖ (1 : Matrix Y Y 𝕜))
      = PV.cinv * ((f ⊗ₖ (1 : Matrix Λ Λ 𝕜)) * ((1 : Matrix Y Y 𝕜) ⊗ₖ p)) * PY.c := by
        rw [Matrix.mul_assoc _ PY.c, carryY]; simp only [Matrix.mul_assoc]
    _ = PV.cinv * (((1 : Matrix V V 𝕜) ⊗ₖ p) * (f ⊗ₖ (1 : Matrix Λ Λ 𝕜))) * PY.c := by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
          Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, back]; simp only [Matrix.mul_assoc]

/-- **`f̂ (p ⊗ 1 ⊗ 1) = (p ⊗ 1) f̂`**: the projection on the first factor of the edge passes the
completion, since it commutes with the product on the left factor. -/
theorem completion_projection_left
    (mulL : A.mul * (p ⊗ₖ (1 : Matrix Λ Λ 𝕜)) = p * A.mul) :
    completion A PY PV f * ((p ⊗ₖ (1 : Matrix Λ Λ 𝕜)) ⊗ₖ (1 : Matrix Y Y 𝕜)) =
      (p ⊗ₖ (1 : Matrix V V 𝕜)) * completion A PY PV f := by
  rw [completion_eq_leftExtend, leftExtend_eq_extendBy, extendBy_mul_kronecker, Matrix.one_kronecker_one,
    Matrix.mul_one, mulL, ← kronecker_mul_extendBy]

/-- **`f̂ (1 ⊗ p ⊗ 1) = (p ⊗ 1) f̂`**: the projection on the second factor of the edge is carried
across the wires and then multiplied into the first factor. -/
theorem completion_projection_middle
    (mulR : A.mul * ((1 : Matrix Λ Λ 𝕜) ⊗ₖ p) = p * A.mul)
    (carryY : PY.c * (p ⊗ₖ (1 : Matrix Y Y 𝕜)) = ((1 : Matrix Y Y 𝕜) ⊗ₖ p) * PY.c)
    (carryV : PV.c * (p ⊗ₖ (1 : Matrix V V 𝕜)) = ((1 : Matrix V V 𝕜) ⊗ₖ p) * PV.c) :
    completion A PY PV f * (((1 : Matrix Λ Λ 𝕜) ⊗ₖ p) ⊗ₖ (1 : Matrix Y Y 𝕜)) =
      (p ⊗ₖ (1 : Matrix V V 𝕜)) * completion A PY PV f := by
  rw [completion_eq_leftExtend, leftExtend_eq_extendBy, extendBy_mul_kronecker,
    Matrix.one_kronecker_one, Matrix.mul_one, conjugate_projection PY PV f carryY carryV,
    ← extendBy_right, mulR, ← kronecker_mul_extendBy]

/-- **One restriction** (the display of the lemma): `f̂ (p ⊗ 1 ⊗ 1) = (p ⊗ 1) f̂ = f̂ (1 ⊗ p ⊗ 1)`
for the completion over the algebra of lists, when `p` commutes with the product on either factor
and is carried unchanged across the wires. -/
theorem completion_projection
    (mulL : A.mul * (p ⊗ₖ (1 : Matrix Λ Λ 𝕜)) = p * A.mul)
    (mulR : A.mul * ((1 : Matrix Λ Λ 𝕜) ⊗ₖ p) = p * A.mul)
    (carryY : PY.c * (p ⊗ₖ (1 : Matrix Y Y 𝕜)) = ((1 : Matrix Y Y 𝕜) ⊗ₖ p) * PY.c)
    (carryV : PV.c * (p ⊗ₖ (1 : Matrix V V 𝕜)) = ((1 : Matrix V V 𝕜) ⊗ₖ p) * PV.c) :
    completion A PY PV f * ((p ⊗ₖ (1 : Matrix Λ Λ 𝕜)) ⊗ₖ (1 : Matrix Y Y 𝕜)) =
      (p ⊗ₖ (1 : Matrix V V 𝕜)) * completion A PY PV f ∧
    (p ⊗ₖ (1 : Matrix V V 𝕜)) * completion A PY PV f =
      completion A PY PV f * (((1 : Matrix Λ Λ 𝕜) ⊗ₖ p) ⊗ₖ (1 : Matrix Y Y 𝕜)) :=
  ⟨completion_projection_left A PY PV f mulL,
    (completion_projection_middle A PY PV f mulR carryY carryV).symm⟩

/-- **The restriction of `(p ⊗ 1) f̂` to `N ⊗ N ⊗ Y` is the completion over `N`**: for a splitting
`ι κ = p`, `κ ι = 1` of `p` through the range `N`, compressing `(p ⊗ 1) f̂` by `κ` on the output
and `ι ⊗ ι` on the edge gives the completion of `f` formed with the restricted algebra and the
restricted passages. -/
theorem restrict_completion
    (mulL : A.mul * (p ⊗ₖ (1 : Matrix Λ Λ 𝕜)) = p * A.mul)
    (carryY : PY.c * (p ⊗ₖ (1 : Matrix Y Y 𝕜)) = ((1 : Matrix Y Y 𝕜) ⊗ₖ p) * PY.c)
    (carryV : PV.c * (p ⊗ₖ (1 : Matrix V V 𝕜)) = ((1 : Matrix V V 𝕜) ⊗ₖ p) * PV.c)
    (split : ι * κ = p) (retract : κ * ι = 1) :
    (κ ⊗ₖ (1 : Matrix V V 𝕜)) * ((p ⊗ₖ (1 : Matrix V V 𝕜)) * completion A PY PV f) *
        ((ι ⊗ₖ ι) ⊗ₖ (1 : Matrix Y Y 𝕜)) =
      completion (restrictAlgebra A mulL split retract) (restrictPassage PY carryY split retract)
        (restrictPassage PV carryV split retract) f := by
  have κp : κ * p = κ := by rw [← split, ← Matrix.mul_assoc, retract, Matrix.one_mul]
  have pι : p * ι = ι := by rw [← split, Matrix.mul_assoc, retract, Matrix.mul_one]
  -- the restricted conjugate
  have conjN : conjugate (restrictPassage PY carryY split retract) (restrictPassage PV carryV split retract) f =
      (κ ⊗ₖ (1 : Matrix V V 𝕜)) * conjugate PY PV f * (ι ⊗ₖ (1 : Matrix Y Y 𝕜)) := by
    unfold conjugate restrictPassage
    dsimp only
    have mid : ((1 : Matrix V V 𝕜) ⊗ₖ ι) * (f ⊗ₖ (1 : Matrix K K 𝕜)) * ((1 : Matrix Y Y 𝕜) ⊗ₖ κ) =
        (f ⊗ₖ (1 : Matrix Λ Λ 𝕜)) * ((1 : Matrix Y Y 𝕜) ⊗ₖ p) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      simp only [Matrix.one_mul, Matrix.mul_one, split]
    have mid' : ∀ X : Matrix (Y × Λ) (K × Y) 𝕜,
        ((1 : Matrix V V 𝕜) ⊗ₖ ι) * ((f ⊗ₖ (1 : Matrix K K 𝕜)) * (((1 : Matrix Y Y 𝕜) ⊗ₖ κ) * X)) =
          (f ⊗ₖ (1 : Matrix Λ Λ 𝕜)) * (((1 : Matrix Y Y 𝕜) ⊗ₖ p) * X) := by
      intro X
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mid, Matrix.mul_assoc]
    have tail : ((1 : Matrix Y Y 𝕜) ⊗ₖ p) * (PY.c * (ι ⊗ₖ (1 : Matrix Y Y 𝕜))) =
        PY.c * (ι ⊗ₖ (1 : Matrix Y Y 𝕜)) := by
      rw [← Matrix.mul_assoc, ← carryY, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        pι]
    simp only [Matrix.mul_assoc]
    rw [mid', tail]
  -- the left side as an extension
  have lhs : (κ ⊗ₖ (1 : Matrix V V 𝕜)) * ((p ⊗ₖ (1 : Matrix V V 𝕜)) * completion A PY PV f) *
        ((ι ⊗ₖ ι) ⊗ₖ (1 : Matrix Y Y 𝕜)) =
      extendBy (κ * A.mul * (ι ⊗ₖ (1 : Matrix Λ Λ 𝕜)))
        (conjugate PY PV f * (ι ⊗ₖ (1 : Matrix Y Y 𝕜))) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, κp, completion_eq_leftExtend,
      leftExtend_eq_extendBy, kronecker_mul_extendBy, extendBy_mul_kronecker]
  rw [lhs, completion_eq_leftExtend, leftExtend_eq_extendBy, conjN]
  change _ = extendBy (κ * A.mul * (ι ⊗ₖ ι)) _
  have split2 : ι ⊗ₖ ι = (ι ⊗ₖ (1 : Matrix Λ Λ 𝕜)) * ((1 : Matrix K K 𝕜) ⊗ₖ ι) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [split2, ← Matrix.mul_assoc, extendBy_right]
  congr 1
  calc conjugate PY PV f * (ι ⊗ₖ (1 : Matrix Y Y 𝕜))
      = conjugate PY PV f * ((p * ι) ⊗ₖ (1 : Matrix Y Y 𝕜)) := by rw [pι]
    _ = (conjugate PY PV f * (p ⊗ₖ (1 : Matrix Y Y 𝕜))) * (ι ⊗ₖ (1 : Matrix Y Y 𝕜)) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    _ = ((ι * κ) ⊗ₖ (1 : Matrix V V 𝕜)) * conjugate PY PV f * (ι ⊗ₖ (1 : Matrix Y Y 𝕜)) := by
        rw [conjugate_projection PY PV f carryY carryV, split]
    _ = _ := by
        simp only [← Matrix.mul_assoc]
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]

end SymPlGH.Paper.OneRestriction
