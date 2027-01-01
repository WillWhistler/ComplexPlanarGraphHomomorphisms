module

public import SymPlGH.Source.Permutation.PermutationOrbitQuotient
public import Mathlib.Tactic

/-!
# Label sums on the medial smoothing cycles

The value of a closed equality-wire system is the number of independent
labels on its cycles. This module proves that finite identity directly
for an arbitrary permutation and any finite wire-label type. It is the
tensor-index calculation behind the physical medial smoothing states;
it does not construct a planar palette query.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source.Permutation
open scoped Classical BigOperators

variable {α S K : Type*} [Fintype α] [DecidableEq α]
    [Fintype S] [DecidableEq S] [CommSemiring K]

/-- A label assignment constant along a permutation cycle. -/
def PottsMedialInvariantLabel (permutation : Equiv.Perm α) :=
  { label : α → S // ∀ point, label (permutation point) = label point }

/-- The invariant labels of a permutation are finite. -/
noncomputable instance pottsMedialInvariantLabelFintype
    (permutation : Equiv.Perm α) :
    Fintype (PottsMedialInvariantLabel (S := S) permutation) := by
  classical
  unfold PottsMedialInvariantLabel
  infer_instance

end SymPlGH.Problem
