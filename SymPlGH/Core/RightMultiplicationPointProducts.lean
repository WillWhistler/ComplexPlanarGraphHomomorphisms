module

public import SymPlGH.Core.SupportedFrobeniusProduct

/-!
# Right multiplication by points in matrix coordinates

The associativity equation can be restricted at two point
columns. Right multiplication by their product is then the
composition of the two right multiplications in reverse order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix Equiv
open scoped Classical Kronecker

variable {X : Type*} [Fintype X] [DecidableEq X]

local notation "I" => (1 : Matrix X X ℂ)

/-- The right multiplication operators of an associative
product compose in the opposite order. -/
theorem rightMultiplicationPoint_product
    (m : Matrix X (X × X) ℂ) (p q : Matrix X Unit ℂ)
    (assoc : m * multiplyFirstPair m = m * (I ⊗ₖ m)) :
    (m * insertRightUnit q) * (m * insertRightUnit p) =
      m * insertRightUnit (m * (p ⊗ₖ q).submatrix id (fun _ => ((), ()))) := by
  let r : X ≃ X × Unit := (Equiv.prodUnique X Unit).symm
  let swap := (Equiv.prodAssoc X X X).symm
  let V : Matrix (X × (X × X)) X ℂ :=
    ((I ⊗ₖ p) ⊗ₖ q).submatrix swap (fun x => ((x, ()), ()))
  have regroup : V = (I ⊗ₖ (p ⊗ₖ q)).submatrix id (fun x => (x, ((), ()))) := by
    ext ⟨x, y, z⟩ w
    change (I x w * p y ()) * q z () = I x w * (p y () * q z ())
    exact mul_assoc _ _ _
  let M := m * (I ⊗ₖ p)
  have column : M.submatrix id r = m * insertRightUnit p := by
    change M.submatrix id r = m * (I ⊗ₖ p).submatrix id r
    have read := Matrix.submatrix_mul_equiv m (I ⊗ₖ p) id (Equiv.refl (X × X)) r
    simpa only [Equiv.coe_refl, Matrix.submatrix_id_id] using read.symm
  have left : multiplyFirstPair m * V = insertRightUnit q * (m * insertRightUnit p) := by
    change (m ⊗ₖ I).submatrix id swap *
      ((I ⊗ₖ p) ⊗ₖ q).submatrix swap (fun x => ((x, ()), ())) = _
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ← column]
    change (M ⊗ₖ q).submatrix id (fun x => ((x, ()), ())) =
      (I ⊗ₖ q).submatrix id r * M.submatrix id r
    let I₀ : Matrix Unit Unit ℂ := 1
    have read := Matrix.submatrix_mul_equiv (I ⊗ₖ q) (M ⊗ₖ I₀) id r
      ((Equiv.prodUnique (X × Unit) Unit).symm ∘ r)
    have project : (M ⊗ₖ I₀).submatrix r ((Equiv.prodUnique (X × Unit) Unit).symm ∘ r) =
        M.submatrix id r := by
      ext i j
      change M i (j, ()) * I₀ () () = M i (j, ())
      rw [show I₀ () () = 1 from rfl, mul_one]
    simp only [project, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      show q * I₀ = q from Matrix.mul_one q] at read
    exact read.symm
  have right : (I ⊗ₖ m) * V = insertRightUnit (m * (p ⊗ₖ q).submatrix id (fun _ => ((), ()))) := by
    rw [regroup]
    let s (_ : Unit) : Unit × Unit := ((), ())
    have first := Matrix.submatrix_mul_equiv (I ⊗ₖ m) (I ⊗ₖ (p ⊗ₖ q)) id
      (Equiv.refl (X × (X × X))) (fun x : X => (x, ((), ())))
    simp only [Equiv.coe_refl, Matrix.submatrix_id_id, ← Matrix.mul_kronecker_mul, Matrix.one_mul] at first
    rw [first]
    have second := Matrix.submatrix_mul_equiv m (p ⊗ₖ q) id (Equiv.refl (X × X)) s
    simp only [Equiv.coe_refl, Matrix.submatrix_id_id] at second
    rw [second, insertRightUnit]
    rfl
  have equality := congrArg (fun A : Matrix X (X × (X × X)) ℂ => A * V) assoc
  simpa only [Matrix.mul_assoc, left, right] using equality

end SymPlGH.CopyPartition
