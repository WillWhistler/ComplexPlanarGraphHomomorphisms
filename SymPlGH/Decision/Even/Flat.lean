module

public import SymPlGH.Decision.Mixed.Flat

/-!
# The linear test of the even branch gives flat tables

Theorem 41.3 (`L_{x,y}=0` is checked on a **basis** for each space, and all tests vanish on the replica of a
diagram exactly when its original table is flat) and Theorem 42.1 (these are the two terms of the output space, so
vanishing on their sum suffices).

The tested space of the even branch is a space of matrices on the colours of the two marks of the mixed replica of
`p + 1` digits, whose colours are tuples `Fin (p + 1) → C`. A replica table on pairs of colours is read as such a
matrix by `zipL` (unzipping a tuple of pairs into a pair of tuples). If every vector of a spanning set of the tested
space takes equal values at the head and the tail tuples, and a nonzero multiple of the mixed replica of a table with
values in `ℚ(ζ_N)` lies in the tested space, the table has torsion ratios (`hasTorsionRatios_of_tests`).
-/

@[expose] public section

namespace SymPlGH.Decision.Even

open SymPlGH.Decision.Replica SymPlGH.Decision.Arithmetic

variable {K : Type*} [Field K] {C : Type*}

/-- A matrix on pairs of replica colours, read as a table on tuples of pairs. -/
def zipL (d : ℕ) : Matrix (Fin d → C) (Fin d → C) K →ₗ[K] ((Fin d → C × C) → K) where
  toFun t w := t (fun i => (w i).1) (fun i => (w i).2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Flatness from the mixed tests** (Theorem 41.3): if every vector of a set spanning the tested space `T`
takes equal values at the head and the tail tuples of every pair of colour pairs, and the reading of a vector of `T`
is a nonzero multiple of the mixed replica, at digit exponents detecting torsion, of a table `g` with values in
`ℚ(ζ_N)`, then `g` has torsion ratios. -/
theorem hasTorsionRatios_of_tests {N p : ℕ} {lam : Fin (p + 1) → ℕ} (hlam : DetectsTorsion N lam)
    (T : Submodule ℂ (Matrix (Fin (p + 1) → C) (Fin (p + 1) → C) ℂ))
    (S : Set (Matrix (Fin (p + 1) → C) (Fin (p + 1) → C) ℂ)) (hT : T ≤ Submodule.span ℂ S)
    (tests : ∀ v ∈ S, ∀ x y, zipL (p + 1) v (replicaHead p x y) = zipL (p + 1) v (replicaTail p x y))
    (g : C × C → cycField N) {c : ℂ} (hc : c ≠ 0) (t : Matrix (Fin (p + 1) → C) (Fin (p + 1) → C) ℂ)
    (ht : t ∈ T) (read : zipL (p + 1) t = c • mixedReplica N lam g) : SymPlGH.HasTorsionRatios g :=
  hasTorsionRatios_of_mixedSpan hlam (zipL (p + 1)) tests (hT ht) g hc read

end SymPlGH.Decision.Even
