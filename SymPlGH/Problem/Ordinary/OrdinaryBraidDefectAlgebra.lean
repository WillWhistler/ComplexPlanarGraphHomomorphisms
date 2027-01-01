module

public import SymPlGH.Problem.Ordinary.OrdinaryThreeSlotDefect

/-!
# The original carrier crossing commutes with the conjugated code action

The relative triple product commutes with a first-site code
operator. Comparing the two conjugations moves that operator
past the ordinary crossing on the first pair of sites.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped Matrix Classical Kronecker

variable {C : Type} [Fintype C] [DecidableEq C]

local notation "Pair" => C × C
local notation "Triple" => C × (C × C)
local notation "I" => (1 : Matrix C C ℂ)
local notation "I₂" => (1 : Matrix Pair Pair ℂ)

/-- Move a first-site matrix with the last crossing after the
first crossing, keeping the three original addresses. -/
def ordinaryBraidDelta (R : Matrix Pair Pair ℂ) (X : Matrix C C ℂ) :
    Matrix Triple Triple ℂ :=
  let L := ordinaryLastTwo R * ordinaryFirstTwo R
  L * (X ⊗ₖ I₂) * Lᴴ

/-- The first site and the last pair have disjoint tensor supports. -/
theorem ordinaryLastTwo_commutes_firstSite (R : Matrix Pair Pair ℂ) (X : Matrix C C ℂ) :
    Commute (ordinaryLastTwo R) (X ⊗ₖ I₂) := by
  change (ordinaryLastTwo R) * (X ⊗ₖ I₂) = (X ⊗ₖ I₂) * (ordinaryLastTwo R)
  simp only [ordinaryLastTwo, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

private theorem triple_coisometry (A B : Matrix Triple Triple ℂ)
    (a : A*Aᴴ = 1) (b : B*Bᴴ = 1) :
    (A*B*A) * (A*B*A)ᴴ = 1 := by
  calc
    _ = A * (B * ((A*Aᴴ)*Bᴴ)) * Aᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = A * (B * Bᴴ) * Aᴴ := by rw [a, Matrix.one_mul]
    _ = _ := by rw [b, Matrix.mul_one, a]

/-- The relative triple passage's commutation gives the exact
carrier slide for the transported first-site code algebra. -/
theorem ordinaryBraidDelta_commutes
    (R : Matrix Pair Pair ℂ) (X : Matrix C C ℂ)
    (iso : Rᴴ*R = 1) (coiso : R*Rᴴ = 1)
    (defect : Commute (ordinaryBraidDefect R) (X ⊗ₖ I₂)) :
    Commute (ordinaryFirstTwo R) (ordinaryBraidDelta R X) := by
  let A := ordinaryFirstTwo R
  let B := ordinaryLastTwo R
  let Z := X ⊗ₖ I₂
  let L := A*B*A
  let W := B*A*B
  let Y := ordinaryBraidDelta R X
  have a := ordinaryFirstTwo_unitary R iso coiso
  have b := ordinaryLastTwo_unitary R iso coiso
  have lUnit : L*Lᴴ=1 := triple_coisometry A B a.2 b.2
  have wUnit : W*Wᴴ=1 := triple_coisometry B A b.2 a.2
  have edit : (Wᴴ*L)*Z = Z*(Wᴴ*L) := defect.eq
  have read : L*Z*Lᴴ = W*Z*Wᴴ := by
    calc
      _ = W * ((Wᴴ*L)*Z) * Lᴴ := by
        rw [← Matrix.mul_assoc W, ← Matrix.mul_assoc W, wUnit, Matrix.one_mul]
      _ = W * (Z*(Wᴴ*L)) * Lᴴ := by rw [edit]
      _ = W * Z * Wᴴ * (L*Lᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [lUnit, Matrix.mul_one]
  have left : L*Z*Lᴴ = A*Y*Aᴴ := by
    change L*Z*Lᴴ = A*((B*A)*Z*(B*A)ᴴ)*Aᴴ
    simp only [L, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have bUnit : B*Z*Bᴴ = Z := by
    rw [(ordinaryLastTwo_commutes_firstSite R X).eq, Matrix.mul_assoc, b.2, Matrix.mul_one]
  have right : W*Z*Wᴴ = Y := by
    calc
      _ = (B*A) * (B*Z*Bᴴ) * (B*A)ᴴ := by
        simp only [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [bUnit]; rfl
  have commute : A*Y*Aᴴ = Y := left.symm.trans (read.trans right)
  change A*Y = Y*A
  calc
    _ = (A*Y*Aᴴ)*A := by rw [Matrix.mul_assoc, a.1, Matrix.mul_one]
    _ = _ := by rw [commute]

end SymPlGH
