module

public import SymPlGH.Core.CableFrobeniusIntersection

/-!
# Partial counits of the two adjacent copied ranges

Removing the first or final block commutes with the test on
the other two blocks. The two orders of removing both outer
blocks agree by the tensor product of the scalar entries.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {X : Type*} [Fintype X] [DecidableEq X]

local notation "I₁" => (1 : Matrix X X ℂ)
local notation "I₂" => (1 : Matrix (X × X) (X × X) ℂ)
local notation "t" => (Equiv.symm (Equiv.prodAssoc X X X))
local notation "uL" => (Equiv.symm (Equiv.uniqueProd (X × X) Unit))
local notation "uR" => (Equiv.symm (Equiv.prodUnique (X × X) Unit))

/-- Copy the first block of a pair, right-associating the output
triple. -/
def copyFirstBlock (D : Matrix (X × X) X ℂ) :
    Matrix (X × (X × X)) (X × X) ℂ :=
  (multiplyFirstPair Dᴴ)ᴴ

omit [Fintype X] in
/-- The copy first block of `D` is `D ⊗ₖ I₁` with rows reindexed by `t`. -/
theorem copyFirstBlock_eq (D : Matrix (X × X) X ℂ) :
    copyFirstBlock D = (D ⊗ₖ I₁).submatrix t id := by
  simp only [copyFirstBlock, multiplyFirstPair, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]

private theorem multiplyFirstPair_copyFirstBlock (M : Matrix X (X × X) ℂ) (D : Matrix (X × X) X ℂ) :
    multiplyFirstPair M * copyFirstBlock D = (M * D) ⊗ₖ I₁ := by
  rw [multiplyFirstPair, copyFirstBlock_eq, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- The copy first block of `D` times its adjoint is `(D * Dᴴ) ⊗ₖ I₁` reindexed by `t` on both
    sides. -/
theorem copyFirstBlock_range (D : Matrix (X × X) X ℂ) :
    copyFirstBlock D * (copyFirstBlock D)ᴴ =
      ((D * Dᴴ) ⊗ₖ I₁).submatrix t t := by
  rw [copyFirstBlock_eq, Matrix.conjTranspose_submatrix]
  have eq := Matrix.submatrix_mul_equiv (D ⊗ₖ I₁) (D ⊗ₖ I₁)ᴴ t (Equiv.refl (X × X)) t
  simpa only [Equiv.coe_refl, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul] using eq

private def removeFirstCable (η : Matrix X Unit ℂ) :
    Matrix (X × X) (X × (X × X)) ℂ :=
  (ηᴴ ⊗ₖ I₂).submatrix uL id

private def removeLastCable (η : Matrix X Unit ℂ) :
    Matrix (X × X) (X × (X × X)) ℂ :=
  (I₂ ⊗ₖ ηᴴ).submatrix uR t

omit [Fintype X] in
private theorem removeFirstCable_eq (η : Matrix X Unit ℂ) :
    removeFirstCable η = multiplyFirstPair (insertLeftUnit η)ᴴ := by
  ext x y
  obtain ⟨a, b⟩ := x
  obtain ⟨i, j, k⟩ := y
  change (starRingEnd ℂ (η i ()) * I₂ (a, b) (j, k)) =
    starRingEnd ℂ (η i () * I₁ j a) * I₁ b k
  have reverse : j = a ↔ a = j := eq_comm
  by_cases h : a = j <;> by_cases h' : b = k <;>
    simp [Matrix.one_apply, reverse, h, h']

omit [Fintype X] in
private theorem removeLastCable_eq (η : Matrix X Unit ℂ) :
    removeLastCable η = I₁ ⊗ₖ (insertRightUnit η)ᴴ := by
  ext x y
  obtain ⟨a, b⟩ := x
  obtain ⟨i, j, k⟩ := y
  change (I₂ (a, b) (i, j) * starRingEnd ℂ (η k ())) =
    I₁ a i * starRingEnd ℂ (I₁ j b * η k ())
  have reverse : j = b ↔ b = j := eq_comm
  by_cases h : a = i <;> by_cases h' : b = j <;>
    simp [Matrix.one_apply, reverse, h, h']

private theorem removeFirstCable_intertwine (η : Matrix X Unit ℂ) (P : Matrix (X × X) (X × X) ℂ) :
    removeFirstCable η * (I₁ ⊗ₖ P) = P * removeFirstCable η := by
  have ident : P = ((1 : Matrix Unit Unit ℂ) ⊗ₖ P).submatrix uL uL := by
    ext x y
    change P x y = (1 : Matrix Unit Unit ℂ) () () * P x y
    simp
  have read : removeFirstCable η * (I₁ ⊗ₖ P) = (ηᴴ ⊗ₖ P).submatrix uL id := by
    have h := Matrix.submatrix_mul_equiv (ηᴴ ⊗ₖ I₂) (I₁ ⊗ₖ P) uL
      (Equiv.refl (X × (X × X))) id
    simpa only [removeFirstCable, Equiv.coe_refl, Matrix.submatrix_id_id,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul] using h
  calc
    _ = _ := read
    _ = ((1 : Matrix Unit Unit ℂ) ⊗ₖ P).submatrix uL uL *
        (ηᴴ ⊗ₖ I₂).submatrix uL id := by
      rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    _ = _ := congrArg (· * removeFirstCable η) ident.symm

private theorem removeLastCable_intertwine (η : Matrix X Unit ℂ) (P : Matrix (X × X) (X × X) ℂ) :
    removeLastCable η * (P ⊗ₖ I₁).submatrix t t = P * removeLastCable η := by
  have ident : P = (P ⊗ₖ (1 : Matrix Unit Unit ℂ)).submatrix uR uR := by
    ext x y
    change P x y = P x y * (1 : Matrix Unit Unit ℂ) () ()
    simp
  calc
    _ = (P ⊗ₖ ηᴴ).submatrix uR t := by
      rw [removeLastCable, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one]
    _ = (P ⊗ₖ (1 : Matrix Unit Unit ℂ)).submatrix uR uR *
        (I₂ ⊗ₖ ηᴴ).submatrix uR t := by
      rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    _ = _ := congrArg (· * removeLastCable η) ident.symm

private theorem removeOuterCables_eq (η : Matrix X Unit ℂ) :
    (insertRightUnit η)ᴴ * removeFirstCable η =
      (insertLeftUnit η)ᴴ * removeLastCable η := by
  ext a i
  obtain ⟨i, j, k⟩ := i
  change (∑ w : X × X, (insertRightUnit η)ᴴ a w *
      (starRingEnd ℂ (η i ()) * I₂ w (j, k))) =
    ∑ w : X × X, (insertLeftUnit η)ᴴ a w *
      (I₂ w (i, j) * starRingEnd ℂ (η k ()))
  simp only [Matrix.one_apply]
  simp only [mul_ite, ite_mul, mul_one, mul_zero, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.conjTranspose_apply, insertLeftUnit, insertRightUnit,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases same : j = a <;> simp [same, mul_comm]

/-- A physical copier is special dagger Frobenius once the
projections of the two adjacent copies commute and their
intersection has the single-cable trace. -/
theorem specialDaggerFrobeniusMatrix_of_copyRanges
    (D : Matrix (X × X) X ℂ) (η : Matrix X Unit ℂ)
    (isometry : Dᴴ * D = I₁)
    (left : Dᴴ * insertLeftUnit η = I₁) (right : Dᴴ * insertRightUnit η = I₁)
    (commute : (copyFirstBlock D * (copyFirstBlock D)ᴴ) * ((I₁ ⊗ₖ D) * (I₁ ⊗ₖ D)ᴴ) =
      ((I₁ ⊗ₖ D) * (I₁ ⊗ₖ D)ᴴ) * (copyFirstBlock D * (copyFirstBlock D)ᴴ))
    (trace : ((copyFirstBlock D * (copyFirstBlock D)ᴴ) * ((I₁ ⊗ₖ D) * (I₁ ⊗ₖ D)ᴴ)).trace = Matrix.trace I₁) :
    SpecialDaggerFrobeniusMatrix Dᴴ η I₁ := by
  let A := copyFirstBlock D
  let B := I₁ ⊗ₖ D
  have adjA : Aᴴ = multiplyFirstPair Dᴴ := Matrix.conjTranspose_conjTranspose _
  have isoA : Aᴴ * A = I₂ := by
    rw [adjA, multiplyFirstPair_copyFirstBlock, isometry, Matrix.one_kronecker_one]
  have isoB : Bᴴ * B = I₂ := by
    simp only [B, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, isometry, Matrix.one_kronecker_one]
  have rangeB : B * Bᴴ = I₁ ⊗ₖ (D * Dᴴ) := by
    simp only [B, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have leftAdj : (insertLeftUnit η)ᴴ * D = I₁ := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose left
  have rightAdj : (insertRightUnit η)ᴴ * D = I₁ := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose right
  have first : removeFirstCable η * A = I₂ := by
    rw [removeFirstCable_eq, multiplyFirstPair_copyFirstBlock, leftAdj, Matrix.one_kronecker_one]
  have last : removeLastCable η * B = I₂ := by
    rw [removeLastCable_eq, ← Matrix.mul_kronecker_mul, Matrix.one_mul, rightAdj,
      Matrix.one_kronecker_one]
  have acrossFirst : removeFirstCable η * (B * Bᴴ) = (D * Dᴴ) * removeFirstCable η := by
    rw [rangeB, removeFirstCable_intertwine]
  have acrossLast : removeLastCable η * (A * Aᴴ) = (D * Dᴴ) * removeLastCable η := by
    rw [copyFirstBlock_range, removeLastCable_intertwine]
  let cap := (insertRightUnit η)ᴴ * removeFirstCable η
  have capFirst : cap * (A * D) = I₁ := by
    rw [show cap = (insertRightUnit η)ᴴ * removeFirstCable η from rfl,
      Matrix.mul_assoc, ← Matrix.mul_assoc (removeFirstCable η), first, Matrix.one_mul, rightAdj]
  have capLast : cap * (B * D) = I₁ := by
    rw [show cap = (insertRightUnit η)ᴴ * removeFirstCable η from rfl, removeOuterCables_eq,
      Matrix.mul_assoc, ← Matrix.mul_assoc (removeLastCable η), last, Matrix.one_mul, leftAdj]
  obtain ⟨coassoc, frobenius⟩ := cableFrobenius_of_copyIntersection D A B isometry isoA isoB
    commute trace _ _ first last acrossFirst acrossLast cap capFirst capLast
  refine ⟨left, right, ?_, ?_, ?_⟩
  · simpa only [Matrix.conjTranspose_mul, adjA, B, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose coassoc
  · simpa only [Matrix.conjTranspose_conjTranspose] using isometry
  · rw [Matrix.conjTranspose_conjTranspose]
    simpa only [adjA, B, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose] using frobenius.symm

end SymPlGH.CopyPartition
