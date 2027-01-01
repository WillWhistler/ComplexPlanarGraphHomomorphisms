module

public import SymPlGH.Core.Matrix.MatrixColumnTensor
public import SymPlGH.Core.Physical.PhysicalRegularCentralPoints

/-!
# Passing the two units on supported carriers

Naturality from the empty cable moves a unit through the
passage. The inverse projected passage applies this law
while retaining the regular base projection on its input.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open Matrix
open scoped Classical Kronecker

variable {U X : Type*} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X]

local notation "IU" => (1 : Matrix U U ℂ)
local notation "IX" => (1 : Matrix X X ℂ)
local notation "I₀" => (1 : Matrix Unit Unit ℂ)

omit [Fintype U] [DecidableEq U] in
private theorem unitCarrierPassage_mul_column (x : Matrix X Unit ℂ) :
    unitCarrierPassage * columnTensor I₀ x = columnTensor x I₀ := by
  ext ⟨i, a⟩ b
  cases a
  cases b
  change (∑ j : Unit × X, IX i j.2 * (I₀ j.1 () * x j.2 ())) = x i () * I₀ () ()
  simp [Fintype.sum_prod_type, Matrix.one_apply, ite_mul]

omit [DecidableEq U] in
/-- A natural unit passes the other factor on every column. -/
theorem matrixPassNatural_unit_column
    (pass : Matrix (X × U) (U × X) ℂ) (e : Matrix U Unit ℂ)
    (natural : MatrixPassNatural unitCarrierPassage pass e) (x : Matrix X Unit ℂ) :
    pass * columnTensor e x = columnTensor x e := by
  let J : Matrix (X × Unit) (Unit × X) ℂ := unitCarrierPassage
  have through : pass * (e ⊗ₖ IX) = (IX ⊗ₖ e) * J := natural
  have empty : J * columnTensor I₀ x = columnTensor x I₀ := unitCarrierPassage_mul_column x
  calc
    _ = pass * ((e ⊗ₖ IX) * columnTensor I₀ x) := by
      rw [kronecker_mul_columnTensor, Matrix.mul_one, Matrix.one_mul]
    _ = ((IX ⊗ₖ e) * J) * columnTensor I₀ x := by rw [← Matrix.mul_assoc, through]
    _ = _ := by
      rw [Matrix.mul_assoc, empty, kronecker_mul_columnTensor, Matrix.one_mul, Matrix.mul_one]

end SymPlGH.CopyPartition
