module

public import SymPlGH.Problem.Ordinary.OrdinaryBraidDefectAlgebra
public import SymPlGH.Core.Physical.PhysicalDoubleCodePassage

/-!
# Conjugating a code action across two physical pairs

The last strand is retained when the action is transported across
the first three. The last crossing of the second pair commutes
with the original first-site action.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open SymPlGH CopyPartition
open scoped Matrix Classical Kronecker

variable {C : Type} [Fintype C] [DecidableEq C]

local notation "Pair" => C × C
local notation "Triple" => C × (C × C)
local notation "Quad" => (C × C) × (C × C)
local notation "I" => (1 : Matrix C C ℂ)
local notation "I₂" => (1 : Matrix Pair Pair ℂ)

def firstThreeOrder (C : Type) : ((C × C) × (C × C)) ≃ (C × (C × C)) × C where
  toFun p := ((p.1.1, (p.1.2, p.2.1)), p.2.2)
  invFun p := ((p.1.1, p.1.2.1), (p.1.2.2, p.2))
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype C] in
/-- Hold the last original site while acting on the first three. -/
def ordinaryFirstThree (T : Matrix Triple Triple ℂ) : Matrix Quad Quad ℂ :=
  (T ⊗ₖ I).submatrix (firstThreeOrder C) (firstThreeOrder C)

private theorem firstThree_mul (A B : Matrix Triple Triple ℂ) :
    ordinaryFirstThree (A*B) = ordinaryFirstThree A * ordinaryFirstThree B := by
  simp only [ordinaryFirstThree, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

omit [Fintype C] in
private theorem firstThree_adjoint (T : Matrix Triple Triple ℂ) :
    ordinaryFirstThree Tᴴ = (ordinaryFirstThree T)ᴴ := by
  simp only [ordinaryFirstThree, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

omit [Fintype C] in
private theorem firstThree_one : ordinaryFirstThree (1 : Matrix Triple Triple ℂ) = 1 := by
  simp only [ordinaryFirstThree, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

omit [Fintype C] in
private theorem firstThree_firstTwo (R : Matrix Pair Pair ℂ) :
    ordinaryFirstThree (ordinaryFirstTwo R) = R ⊗ₖ I₂ := by
  ext ⟨⟨a,b⟩,c,d⟩ ⟨⟨i,j⟩,k,l⟩
  change (R (a,b) (i,j) * I c k) * I d l = R (a,b) (i,j) * I₂ (c,d) (k,l)
  rw [← Matrix.one_kronecker_one (α := ℂ) (m := C) (n := C), Matrix.kronecker_apply, mul_assoc]

omit [Fintype C] in
private theorem firstThree_lastTwo (R : Matrix Pair Pair ℂ) :
    ordinaryFirstThree (ordinaryLastTwo R) = middlePairPassage R := by
  ext ⟨⟨a,b⟩,c,d⟩ ⟨⟨i,j⟩,k,l⟩
  rw [middlePairPassage_apply]
  change (I a i * R (b,c) (j,k)) * I d l = _
  by_cases first : a = i <;> by_cases last : d = l <;> simp [Matrix.one_apply, first, last]

omit [Fintype C] in
private theorem firstThree_firstSite (X : Matrix C C ℂ) :
    ordinaryFirstThree (X ⊗ₖ I₂) = (X ⊗ₖ I) ⊗ₖ I₂ := by
  ext ⟨⟨a,b⟩,c,d⟩ ⟨⟨i,j⟩,k,l⟩
  change (X a i * I₂ (b,c) (j,k)) * I d l = (X a i * I b j) * I₂ (c,d) (k,l)
  simp only [← Matrix.one_kronecker_one (α := ℂ) (m := C) (n := C), Matrix.kronecker_apply,
    mul_assoc]

/-- Conjugation by the paired cable transports the original
first-site matrix to the specified first-three-site matrix. -/
theorem ordinaryPairedPassage_conjugates_firstSite
    (R : Matrix Pair Pair ℂ) (X : Matrix C C ℂ) (iso : Rᴴ*R = 1) (coiso : R*Rᴴ = 1) :
    let U := successiveCablePassage R R
    let W := successiveCarrierPassage U U
    W * ((X ⊗ₖ I) ⊗ₖ I₂) = ordinaryFirstThree (ordinaryBraidDelta R X) * W := by
  intro U W
  let A := ordinaryFirstTwo R
  let B := ordinaryLastTwo R
  let A' := ordinaryFirstThree A
  let B' := ordinaryFirstThree B
  let D := I₂ ⊗ₖ R
  let Z := (X ⊗ₖ I) ⊗ₖ I₂
  let F := B' * A'
  let G := D * B'
  have aUnit : Aᴴ*A = 1 := (ordinaryFirstTwo_unitary R iso coiso).1
  have bUnit : Bᴴ*B = 1 := (ordinaryLastTwo_unitary R iso coiso).1
  have baUnit : (B*A)ᴴ*(B*A) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, bUnit,
      Matrix.one_mul, aUnit]
  have fLift : ordinaryFirstThree (B*A) = F := firstThree_mul B A
  have fUnit : Fᴴ*F = 1 := by
    rw [← fLift, ← firstThree_adjoint, ← firstThree_mul, baUnit, firstThree_one]
  have bZ : Commute B' Z := by
    change ordinaryFirstThree B * ((X ⊗ₖ I) ⊗ₖ I₂) = ((X ⊗ₖ I) ⊗ₖ I₂) * ordinaryFirstThree B
    rw [← firstThree_firstSite X, ← firstThree_mul, ← firstThree_mul,
      (ordinaryLastTwo_commutes_firstSite R X).eq]
  have dZ : Commute D Z := by
    change (I₂ ⊗ₖ R) * ((X ⊗ₖ I) ⊗ₖ I₂) = ((X ⊗ₖ I) ⊗ₖ I₂) * (I₂ ⊗ₖ R)
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have gZ : G*Z = Z*G := (dZ.mul_left bZ).eq
  have read : W = F*G := by
    have par : A'*D = R ⊗ₖ R := by
      change ordinaryFirstThree (ordinaryFirstTwo R) * D = _
      rw [firstThree_firstTwo]
      simp only [D, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    change W = ordinaryFirstThree (ordinaryLastTwo R) * A' * (D * ordinaryFirstThree (ordinaryLastTwo R))
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A', par, firstThree_lastTwo]
    exact successivePairPassage_eq_middleParallelMiddle R
  have delta : ordinaryFirstThree (ordinaryBraidDelta R X) = F * Z * Fᴴ := by
    change ordinaryFirstThree ((B*A)*(X ⊗ₖ I₂)*(B*A)ᴴ) = _
    rw [firstThree_mul, firstThree_mul, firstThree_adjoint, fLift, firstThree_firstSite]
  rw [read, delta]
  calc
    (F*G)*Z = F*(G*Z) := Matrix.mul_assoc _ _ _
    _ = F*(Z*G) := by rw [gZ]
    _ = (F*Z*Fᴴ)*(F*G) := by
      rw [Matrix.mul_assoc (F*Z), ← Matrix.mul_assoc Fᴴ, fUnit, Matrix.one_mul]
      exact (Matrix.mul_assoc F Z G).symm

/-- The neighboring carrier crossing commutes with the transported
matrix whenever the actual three-slot defect commutes with its action. -/
theorem ordinaryPairedPassageDelta_commutes
    (R : Matrix Pair Pair ℂ) (X : Matrix C C ℂ) (iso : Rᴴ * R = 1) (coiso : R*Rᴴ = 1)
    (defect : Commute (ordinaryBraidDefect R) (X ⊗ₖ I₂)) :
    Commute (R ⊗ₖ I₂) (ordinaryFirstThree (ordinaryBraidDelta R X)) := by
  change _ * _ = _ * _
  rw [← firstThree_firstTwo, ← firstThree_mul, ← firstThree_mul,
    (ordinaryBraidDelta_commutes R X iso coiso defect).eq]

end SymPlGH
