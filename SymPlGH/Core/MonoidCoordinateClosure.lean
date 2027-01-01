module

public import SymPlGH.Core.AffinePolynomialClosure
public import SymPlGH.Core.MonoidCharacterClassTransfer

/-!
# Monomial-character criterion for affine closure

The affine closure of a monoid coordinate image is determined by the
binomial relations among its coordinate characters. This uses
Dedekind independence of distinct monoid homomorphisms and holds over
any field; it does not require an algebraic-group construction.
-/

@[expose] public section

namespace SymPlGH

open scoped BigOperators Classical

variable {C M K : Type*} [Fintype C] [Monoid M] [Field K]

/-- The coordinate character indexed by one finite exponent vector. -/
noncomputable def coordinateMonomialCharacter
    (coordinate : C → M →* K) (exponent : C →₀ ℕ) : M →* K :=
  ∏ c : C, coordinate c ^ exponent c

/-- The coordinate monomial character at `x` is the product over `c` of `coordinate c x ^ exponent
    c`. -/
@[simp] theorem coordinateMonomialCharacter_apply
    (coordinate : C → M →* K) (exponent : C →₀ ℕ) (x : M) :
    coordinateMonomialCharacter coordinate exponent x =
      ∏ c : C, coordinate c x ^ exponent c := by
  simp [coordinateMonomialCharacter]

end SymPlGH
