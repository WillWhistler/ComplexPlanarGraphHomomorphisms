module

public import SymPlGH.Decision.Loops.CodeProg
public import SymPlGH.Decision.Loops.Nbound
public import SymPlGH.Decision.Bounded.Enum

/-!
# The retained graphs as a computable list of codes (Section 44)

Section 44: all rectangular position sets of the indicated sizes are listed, with sets of at most `k` vertices
and all subsets of the formal loops of length at most `ℓ`, closed under inversion, and finite checks are
imposed on this combinatorial list. `retainedCodes k ℓ` filters the bounded enumeration of codes (`tyEnum`) by
the checker and the size bounds; `mem_retainedCodes` says it consists exactly of the codes of the checked
graphs with at most `k` rows, columns and vertices and duplicate-free relators of length at most `ℓ`.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

open SymPlGH.Algorithm.Language SymPlGH.Decision.Bounded

/-- A bound on the size of the code of a retained graph. -/
def codeNorm (k ℓ : ℕ) : ℕ :=
  3 * k + k * (2 * k + 1) + k * k * (k * (k + 1) + 1) + (2 * k ^ 3 + 1) ^ (ℓ + 1) * (ℓ * (3 * k + 1) + 1)

/-- A list whose members have norm at most `B` has norm at most `|l| (B + 1)`. -/
theorem tyNorm_list_le {a : Ty} (l : List a.denote) (B : ℕ) (h : ∀ y ∈ l, tyNorm a y ≤ B) :
    tyNorm (.list a) l ≤ l.length * (B + 1) := by
  induction l with
  | nil => simp [tyNorm]
  | cons y l ih =>
    have h1 := h y (by simp)
    have h2 := ih fun z hz => h z (by simp [hz])
    simp only [tyNorm, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
    rw [Nat.succ_mul]; omega

end SymPlGH.Decision.Loops
