module

public import SymPlGH.Core.Finite.FiniteGroupSignedChargeChain
public import Mathlib.Tactic

/-!
# Signed charge chains on numbered CSP variables

The list-valued chain theorem fixes every intermediate gate value.
This module states the same fact on the numbered variables printed by
the raw CSP compiler. The first fresh variable is equated to an
existing start variable, one gate relates each adjacent pair, and the
last fresh variable is compared with an existing target variable.
-/

@[expose] public section

namespace SymPlGH.Core

namespace RankedRootedTree

variable {V G : Type} [Group G]

/-- Extend an assignment by the deterministic chain values on one
fresh interval, leaving every other variable unchanged. -/
def indexedSignedChargeExtension
    (charge : V → G) (outside : ℕ → G)
    (fresh start : ℕ) (word : List (V × Bool))
    (position : ℕ) : G :=
  if h : fresh ≤ position ∧
      position ≤ fresh + word.length then
    (signedChargeChain charge (outside start) word).getD
      (position - fresh) 1
  else outside position

/-- The indexed extension at a fresh index is the signed charge chain. -/
@[simp] theorem indexedSignedChargeExtension_at
    (charge : V → G) (outside : ℕ → G)
    (fresh start : ℕ) (word : List (V × Bool))
    (index : ℕ) (hindex : index ≤ word.length) :
    indexedSignedChargeExtension
        charge outside fresh start word (fresh + index) =
      (signedChargeChain charge (outside start) word)[index]'(by
        rw [signedChargeChain_length]
        omega) := by
  simp [indexedSignedChargeExtension, hindex,
    List.getD_eq_getElem]

end RankedRootedTree

end SymPlGH.Core
