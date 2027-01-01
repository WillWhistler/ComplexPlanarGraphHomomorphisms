module

public import SymPlGH.Core.AffinePolynomialNoetherian

/-!
# Dense subsets meet finite relatively closed partition cells

The final finite-coset step in an algebraic-group argument needs a
dense subgroup to meet every component coset. The result below is the
elementary finite-partition principle behind that inference, stated
for the library's polynomial closure and relative closedness.
-/

@[expose] public section

namespace SymPlGH

variable {ι K : Type*} [Field K] [Finite ι]

omit [Finite ι] in
/-- The polynomial closure of the empty set is empty. -/
theorem polynomialClosure_empty :
    polynomialClosure (∅ : Set (ι → K)) = ∅ := by
  ext x
  constructor
  · intro hx
    have hone : MvPolynomial.eval x (1 : MvPolynomial ι K) = 0 :=
      hx 1 (by intro y hy; exact False.elim hy)
    simp at hone
  · intro hx
    exact False.elim hx

end SymPlGH
