module

public import SymPlGH.Core.PositiveIntegerPolynomialAvoidance

/-!
# A fixed polynomial matrix preserving row-minor tests

If the symbolic cross minors of a polynomial matrix vanish exactly
where those of a fixed source matrix vanish, one positive-integer
specialization preserves every cross-minor test at once. Its entries
can also be required nonzero. This is a finite genericity lemma; it
does not construct a polynomial matrix from a gadget palette.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

variable {K τ : Type*} [Field K] [CharZero K] {q : ℕ}

/-- The symbolic two-by-two minor of a polynomial row table. -/
def polynomialRowCrossMinor
    (B : Fin q → Fin q → MvPolynomial τ K)
    (i j a b : Fin q) : MvPolynomial τ K :=
  B i a * B j b - B i b * B j a

end SymPlGH
