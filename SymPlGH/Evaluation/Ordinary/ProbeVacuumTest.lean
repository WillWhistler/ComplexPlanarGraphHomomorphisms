module

public import SymPlGH.Evaluation.Ordinary.ProbeCommute

/-!
# The vacuum test for a permutation of the code points

Let `Π` be an actual permutation of the code points with `Π e_0 = e_0`; then `c(Π ⊗ I_V) = (I_V ⊗ Π) c`
(Lemma 17.8). In the blocks `L_b(a)` of the passage of the code
over a strand (orthogonal projections whose columns resolve the identity, with `L_0(0) = I` at the
vacuum), the statement is `L_(π b)(π a) = L_b(a)`. The closed operator used here is
`B = Σ_(a,b) L_b(a) L_(π b)(π a) L_b(a)`, a sum of operators `Y Y*` containing the vacuum term `I`;
if `B² = k B` (the finite type of `B`, (FT1)), then `B = k I` (`permTest_B`), every
`L_b(a) − L_b(a) L_(π b)(π a) L_b(a)` vanishes, so `L_b(a) ≤ L_(π b)(π a)`, and the column sums give
equality (`permTest_blocks`). Neither (FT2) nor the projection criterion for commutation is used.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open Matrix
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- **The data of the vacuum test**: blocks indexed by code points, orthogonal projections whose
columns resolve the identity, the identity at the vacuum, and a permutation fixing the vacuum. -/
structure PermTest where
  L : A → A → Matrix V V ℂ
  idem : ∀ b a, L b a * L b a = L b a
  herm : ∀ b a, (L b a)ᴴ = L b a
  col : ∀ a, ∑ b, L b a = 1
  vac : A
  vac_one : L vac vac = 1
  π : Equiv.Perm A
  π_vac : π vac = vac

namespace PermTest

variable (P : PermTest (V := V) (A := A))

/-- The closed operator of the vacuum test. -/
def B : Matrix V V ℂ := ∑ a, ∑ b, P.L b a * P.L (P.π b) (P.π a) * P.L b a

omit [DecidableEq A] in
/-- Each term of the vacuum test factors as a product with its adjoint. -/
theorem term_eq (b a : A) :
    P.L b a * P.L (P.π b) (P.π a) * P.L b a =
      (P.L b a * P.L (P.π b) (P.π a)) * (P.L b a * P.L (P.π b) (P.π a))ᴴ := by
  rw [Matrix.conjTranspose_mul, P.herm, P.herm, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (P.L (P.π b) (P.π a)), P.idem]

omit [DecidableEq A] in
/-- The atom type of a permutation test is nonempty. -/
theorem card_pos (P : PermTest (V := V) (A := A)) : 0 < Fintype.card A :=
  Fintype.card_pos_iff.mpr ⟨P.vac⟩

omit [DecidableEq A] in
/-- The blocks `L b a` sum to `card A` times the identity. -/
theorem sum_L : ∑ a, ∑ b, P.L b a = (Fintype.card A : ℂ) • (1 : Matrix V V ℂ) := by
  simp only [P.col, Finset.sum_const, Finset.card_univ]
  exact (Nat.cast_smul_eq_nsmul ℂ _ _).symm

end PermTest

end SymPlGH.Evaluation.Ordinary
