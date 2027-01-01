module

public import SymPlGH.Core.PortOrder

/-!
# Fock state bases

A family of `q` modes has `2^q` basis states, indexed by occupation
masks. The basis identifies those masks with the states of the
corresponding wire sort and preserves occupation parity.
-/

@[expose] public section

namespace SymPlGH.Core.Gaussian

open SymPlGH.Statement

/-- Parity of a Fock occupation mask, computed from its first `q`
binary digits. -/
def occupationOdd (q : ℕ) (mask : Fin (2 ^ q)) : Bool :=
  decide (((Finset.range q).filter
    (fun bit => Nat.testBit mask.val bit = true)).card % 2 = 1)

/-- One supplied Fock basis per actual wire sort. The equivalence
certifies that the states of sort `c` are exactly the occupation
masks for its specified mode count. -/
structure CommonFockBases {d : ℕ} (Γ : Grading d) where
  modeCount : Fin Γ.sortCount → ℕ
  stateBasis : ∀ c : Fin Γ.sortCount,
    Fin (2 ^ modeCount c) ≃
      {state : Fin d // Γ.sortOf state = c}
  occupationParity : ∀ c mask,
    Γ.odd ((stateBasis c mask).val) =
      occupationOdd (modeCount c) mask

end SymPlGH.Core.Gaussian
