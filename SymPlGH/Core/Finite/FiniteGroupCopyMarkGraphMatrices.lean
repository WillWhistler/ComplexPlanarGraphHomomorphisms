module

public import SymPlGH.Core.Finite.FiniteGroupCopyMarkGramCriterion

/-!
# Exact full-cable matrix tables of a group-copy mark

The copying contraction makes any mark a diagonal matrix, including
zero entries and zero-arity marks. The first translated Gram uses the
nonnegative squared modulus profile. The second derivative Gram is
formed on the full cable alphabet before restricting to a support
subgroup; its off-subgroup rows and columns vanish for any coset-
supported mark. These are finite-table identities. An actual palette
gadget or an oracle simulation of conjugation is a separate resource.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped BigOperators Classical

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Copy a finite alphabet state into two visible slots, evaluate one
mark at the copied state, and sum the internal state. -/
def groupCopyMarkDiagonalContraction
    {K : Type*} [CommSemiring K] (mark : A → K)
    (output input : A) : K :=
  ∑ state : A,
    (if output = state then (1 : K) else 0) *
      mark state * (if state = input then 1 else 0)

variable [AddCommGroup A]

end SymPlGH.Core
