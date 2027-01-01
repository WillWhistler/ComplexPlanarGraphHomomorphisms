module

public import SymPlGH.Decision.Replica
public import SymPlGH.Decision.Compile.FMat

/-!
# Native replica diagrams pass the replica tests

Theorem 41.3 (at finite type some candidate passes all identities and these linear tests ...
Each completeness proof constructs data whose tested spaces are spanned by diagrams on which the tests
vanish), Theorem 43.9 (the synchronized replica of the ordinary case passes the linear test, and so does the native
span) and Theorem 44.4 (every vector of the rows is in the span of
native diagrams at the given boundary ... Thus the answers are sharp and pass the linear test) and
Theorem 42.2 (the certified space lies in the native span at the neutral left pair and passes the linear test).

A family of tables is `N`-flat when the nonzero values of each table share one `N`th power (`FlatFamily`).
On the replica of degree `N + 2` of an `N`-flat table the coordinates of `(x^{N+1}, y)` and `(x, y^{N+1})`
agree: their difference is `τ x · τ y · (τ x ^ N - τ y ^ N)` (`pairFunctional_replica`), zero by flatness
(`pair_vanish_iff`). The difference is linear, so it vanishes on the span of the replicas
(`pass_of_replicaSpan`), and on every vector of a module whose reading at the replica tuples lies in that span
(`pass_of_read`). For flat matrices read at the positions `pos` of the replica tuples this is
`pass_of_flatSpan`, with the replica readings `replicaReads`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Replica

open SymPlGH.Decision.Compile

variable {Col : Type*}

/-- **An `N`-flat family of tables**: the nonzero values of each table share one `N`th power. -/
def FlatFamily (N : ℕ) (S : Set (Col → ℂ)) : Prop :=
  ∀ τ ∈ S, ∀ x y, τ x ≠ 0 → τ y ≠ 0 → τ x ^ N = τ y ^ N

/-- The reading of a flat matrix at the positions `pos` of the replica tuples. -/
def posRead (N : ℕ) (pos : (Fin (N + 2) → Col) → ℕ × ℕ) : FM →ₗ[ℂ] ((Fin (N + 2) → Col) → ℂ) where
  toFun v w := v (pos w).1 (pos w).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end SymPlGH.Decision.Replica
