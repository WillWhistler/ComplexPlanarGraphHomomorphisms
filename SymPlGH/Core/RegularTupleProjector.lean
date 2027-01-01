module

public import SymPlGH.Core.PartitionInvariantTensors

/-!
# The idempotent for the regular tuple algebra

The product of the complements of all equality tests removes
precisely the tuples with a repeated entry. For a full tuple,
the surviving assignments carry the regular action by relabelling.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.CopyPartition

open scoped Classical

variable {I : Type*}

section Projection

variable {A : Type*} [Fintype I] [CommRing A]

/-- The projection given by requiring distinct colours at all
different positions. This product uses linear differences of
equality tests. -/
def distinctTupleProjection (E : I → I → A) : A :=
  ∏ ij ∈ Finset.univ.filter (fun ij : I × I => ij.1 ≠ ij.2), (1 - E ij.1 ij.2)

/-- The distinct tuple projection is idempotent. -/
theorem distinctTupleProjection_idempotent (E : I → I → A)
    (idem : ∀ i j, E i j * E i j = E i j) :
    distinctTupleProjection E * distinctTupleProjection E = distinctTupleProjection E := by
  unfold distinctTupleProjection
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro ij _
  rw [sub_mul, one_mul, mul_sub, mul_one, idem, sub_self, sub_zero]

end Projection

variable {C K : Type*} [Field K]

/-- In the coordinate calculus the distinct-tuple projection is
multiplication by the injective-tuple indicator. -/
theorem distinctTupleProjection_read [Fintype I] (x : I → C) :
    distinctTupleProjection
      (fun (i j : I) (v : I → C) => if v i = v j then (1 : K) else 0) x =
      if Function.Injective x then (1 : K) else 0 := by
  classical
  simp only [distinctTupleProjection, Finset.prod_apply, Pi.sub_apply, Pi.one_apply]
  by_cases h : Function.Injective x
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro ij hij
    have ne : x ij.1 ≠ x ij.2 := fun eq => (Finset.mem_filter.mp hij).2 (h eq)
    simp [ne]
  · rw [ite_eq_right h]
    obtain ⟨i, j, eq, ne⟩ := Function.not_injective_iff.mp h
    exact Finset.prod_eq_zero (i := (i, j))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩) (by simp [eq])

end SymPlGH.CopyPartition
