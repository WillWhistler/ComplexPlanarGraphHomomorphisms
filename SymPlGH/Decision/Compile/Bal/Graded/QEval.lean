module

public import SymPlGH.Decision.Compile.Bal.Graded.BrBase

/-!
# Further identities at `1 × 1` rational data

Section 43. When every listed
matrix used by a token list is a `1 × 1` matrix with a rational entry, the stack machine of further
identities computes with rational numbers (`qres`): products, Kronecker products and adjoints of `1 × 1`
matrices are products and the entry itself, identities of size one are `1`, sums are sums. If both sides of
an identity evaluate to the same rational `1 × 1` value, the identity holds (`idHolds_of_qres`). This is a
decision procedure for the further identities of a certificate whose data are rational scalars.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal

/-- The `1 × 1` matrix with entry `x`. -/
def single (x : ℂ) : FM := fun i j => if i = 0 ∧ j = 0 then x else 0

section Correct

variable {mat : ℕ → FM} {rows cols : ℕ → ℕ} {q : ℕ → ℚ}

/-- The flat product of two `1 × 1` matrices holds the product of their entries. -/
theorem single_mul (x y : ℂ) : fmul 1 1 1 (single x) (single y) = single (x * y) := by
  funext i j; simp [fmul, single]; split_ifs <;> simp_all

/-- The sum of two `1 × 1` matrices, boxed, holds the sum of their entries. -/
theorem single_add (x y : ℂ) : fbox 1 1 (single x + single y) = single (x + y) := by
  funext i j; simp [fbox, single]; split_ifs <;> simp_all

/-- The negative of a `1 × 1` matrix, boxed, holds the negated entry. -/
theorem single_neg (x : ℂ) : fbox 1 1 (-single x) = single (-x) := by
  funext i j; simp [fbox, single]; split_ifs <;> simp_all

/-- The relation between the stacks. -/
def StackRel (a : ℕ × ℕ × FM) (b : ℕ × ℕ × ℚ) : Prop := a.1 = 1 ∧ a.2.1 = 1 ∧ b.1 = 1 ∧ b.2.1 = 1 ∧ a.2.2 = single b.2.2

end Correct

end SymPlGH.Decision.Compile.Bal.Graded
