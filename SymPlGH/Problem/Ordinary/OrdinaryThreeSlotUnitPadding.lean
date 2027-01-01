module

public import SymPlGH.Problem.Ordinary.OrdinaryThreeSlotOperators

/-!
# The uniform unit in each three-slot position

An adjacent crossing moves a uniform slot across its neighbor.
A crossing avoiding that slot acts on the two occupied positions
in their original order. These are literal rectangular matrix
equations on the same three physical slots.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Matrix Classical Kronecker

variable {C : Type} [Fintype C] [DecidableEq C]

local notation "Pair" => C × C
local notation "Triple" => C × (C × C)
local notation "assoc" => Equiv.symm (Equiv.prodAssoc C C C)
local notation "I" => (1 : Matrix C C ℂ)

def headUnit : Matrix Pair C ℂ := fun p x => I p.2 x

def tailUnit : Matrix Pair C ℂ := fun p x => I p.1 x

private def uniformPoint : Matrix C Unit ℂ := fun _ _ => 1

/-- The original uniform vector in the first of three spaces. -/
def ordinaryFirstUnitPad : Matrix Triple Pair ℂ :=
  (headUnit ⊗ₖ I).submatrix assoc id

/-- The original uniform vector in the second of three spaces. -/
def ordinaryMiddleUnitPad : Matrix Triple Pair ℂ :=
  (tailUnit ⊗ₖ I).submatrix assoc id

/-- The original uniform vector in the third of three spaces. -/
def ordinaryLastUnitPad : Matrix Triple Pair ℂ :=
  I ⊗ₖ tailUnit

local notation "P₀" => ordinaryFirstUnitPad (C := C)
local notation "P₁" => ordinaryMiddleUnitPad (C := C)
local notation "P₂" => ordinaryLastUnitPad (C := C)

omit [Fintype C] in
/-- The first unit padding is the identity on the last two slots. -/
theorem ordinaryFirstUnitPad_apply (x : Triple) (y : Pair) :
    P₀ x y = (1 : Matrix Pair Pair ℂ) x.2 y :=
  congrFun (congrFun (Matrix.one_kronecker_one (α := ℂ) (m := C) (n := C)) x.2) y

omit [Fintype C] in
/-- The last unit padding is the identity on the first two slots. -/
theorem ordinaryLastUnitPad_apply (x : Triple) (y : Pair) :
    P₂ x y = (1 : Matrix Pair Pair ℂ) (x.1,x.2.1) y :=
  congrFun (congrFun (Matrix.one_kronecker_one (α := ℂ) (m := C) (n := C)) (x.1,x.2.1)) y

omit [Fintype C] in
private theorem middleUnitPad_eq : P₁ = (I ⊗ₖ (headUnit : Matrix Pair C ℂ)) := rfl

/-- The first unit padding sends a two-slot vector to the three-slot vector that ignores the first
    slot. -/
theorem ordinaryFirstUnitPad_mulVec (v : Pair → ℂ) :
    P₀ *ᵥ v = fun p => v p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, ordinaryFirstUnitPad_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The last unit padding sends a two-slot vector to the three-slot vector that ignores the last
    slot. -/
theorem ordinaryLastUnitPad_mulVec (v : Pair → ℂ) :
    P₂ *ᵥ v = fun p => v (p.1,p.2.1) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, ordinaryLastUnitPad_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable (R : Matrix (C × C) (C × C) ℂ)
  (first : ∀ b c d : C, (∑ a : C, R (c,d) (a,b)) = if b = c then 1 else 0)
  (last : ∀ a c d : C, (∑ b : C, R (c,d) (a,b)) = if a = d then 1 else 0)

include first in
private theorem crossing_headUnit :
    (R * (headUnit : Matrix (C × C) C ℂ) : Matrix (C × C) C ℂ) = tailUnit := by
  ext ⟨c,d⟩ b
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, headUnit, tailUnit,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, first]
  exact if_congr eq_comm rfl rfl

include last in
private theorem crossing_tailUnit :
    (R * (tailUnit : Matrix (C × C) C ℂ) : Matrix (C × C) C ℂ) = headUnit := by
  ext ⟨c,d⟩ a
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, headUnit, tailUnit,
    Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a]
  · simp [last, eq_comm]
  · intro i _ different
    simp [different]
  · simp

include first in
/-- Applying the first-two-slot operator after the first unit padding gives the middle unit
    padding. -/
theorem ordinaryFirstTwo_firstUnit : ordinaryFirstTwo R * P₀ = P₁ := by
  rw [ordinaryFirstTwo, ordinaryFirstUnitPad, ordinaryMiddleUnitPad, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, crossing_headUnit R first, Matrix.mul_one]

include last in
/-- Applying the first-two-slot operator after the middle unit padding gives the first unit
    padding. -/
theorem ordinaryFirstTwo_middleUnit : ordinaryFirstTwo R * P₁ = P₀ := by
  rw [ordinaryFirstTwo, ordinaryFirstUnitPad, ordinaryMiddleUnitPad, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, crossing_tailUnit R last, Matrix.mul_one]

include first in
/-- Applying the last-two-slot operator after the middle unit padding gives the last unit padding. -/
theorem ordinaryLastTwo_middleUnit : ordinaryLastTwo R * P₁ = P₂ := by
  rw [ordinaryLastTwo, middleUnitPad_eq, ordinaryLastUnitPad, ← Matrix.mul_kronecker_mul,
    crossing_headUnit R first, Matrix.one_mul]

include last in
/-- Applying the last-two-slot operator after the last unit padding gives the middle unit padding. -/
theorem ordinaryLastTwo_lastUnit : ordinaryLastTwo R * P₂ = P₁ := by
  rw [ordinaryLastTwo, ordinaryLastUnitPad, middleUnitPad_eq, ← Matrix.mul_kronecker_mul,
    crossing_tailUnit R last, Matrix.one_mul]

/-- The first-two-slot operator after the last unit padding equals the last unit padding followed
    by `R`. -/
theorem ordinaryFirstTwo_lastUnit : ordinaryFirstTwo R * P₂ = P₂ * R := by
  let e := (Equiv.prodUnique Pair Unit).symm
  have pad : P₂ = ((1 : Matrix Pair Pair ℂ) ⊗ₖ uniformPoint).submatrix assoc e := by
    ext x y
    rw [ordinaryLastUnitPad_apply]
    exact (mul_one _).symm
  have form : R = (R ⊗ₖ (1 : Matrix Unit Unit ℂ)).submatrix e e := by
    ext x y
    exact (mul_one _).symm
  rw [ordinaryFirstTwo, pad, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul]
  conv_rhs => rw [form, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- The last-two-slot operator after the first unit padding equals the first unit padding followed
    by `R`. -/
theorem ordinaryLastTwo_firstUnit : ordinaryLastTwo R * P₀ = P₀ * R := by
  let e := (Equiv.uniqueProd Pair Unit).symm
  have pad : P₀ = (uniformPoint ⊗ₖ (1 : Matrix Pair Pair ℂ)).submatrix (Equiv.refl Triple) e := by
    ext x y
    rw [ordinaryFirstUnitPad_apply]
    exact (one_mul _).symm
  have shape : ordinaryLastTwo R = ((I ⊗ₖ R).submatrix id (Equiv.refl Triple)) := rfl
  have form : R = ((1 : Matrix Unit Unit ℂ) ⊗ₖ R).submatrix e e := by
    ext x y
    exact (one_mul _).symm
  rw [shape, pad, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]
  conv_rhs => rw [form, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rfl

end SymPlGH
