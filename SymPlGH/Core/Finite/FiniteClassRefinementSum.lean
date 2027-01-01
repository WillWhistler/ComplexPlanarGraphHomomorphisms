module

public import Mathlib

/-!
# Summing zero fibres across a coarser partition

If a predicate is constant on every fibre of a finite class map, a
zero sum on each fibre gives a zero sum on the predicate's subfamily.
This permits one magnitude partition to refine another without
choosing an ordering of the distinct magnitude values.
-/

@[expose] public section

namespace SymPlGH

open scoped BigOperators

/-- If the terms sum to zero on every class of a finer partition, they sum to zero on any union of
    classes. -/
theorem sum_eq_zero_on_union_of_zero_classes
    {ι κ M : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [AddCommMonoid M]
    (classOf : ι → κ) (selected : ι → Prop)
    [DecidablePred selected]
    (term : ι → M)
    (hconstant : ∀ i j,
      classOf i = classOf j →
        (selected i ↔ selected j))
    (hzero : ∀ classId : κ,
      (∑ i : ι,
        if classOf i = classId then term i else 0) = 0) :
    (∑ i : ι, if selected i then term i else 0) = 0 := by
  classical
  let classes : Finset κ := Finset.univ.filter
    (fun classId => ∃ i : ι,
      classOf i = classId ∧ selected i)
  have hmembership (i : ι) :
      classOf i ∈ classes ↔ selected i := by
    simp only [classes, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨j, hclass, hj⟩
      exact (hconstant j i hclass).mp hj
    · intro hi
      exact ⟨i, rfl, hi⟩
  calc
    (∑ i : ι, if selected i then term i else 0) =
        ∑ i ∈ Finset.univ with classOf i ∈ classes,
          term i := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hs : selected i
      · have hc := (hmembership i).mpr hs
        simp [hs, hc]
      · have hc : classOf i ∉ classes := by
          intro hmem
          exact hs ((hmembership i).mp hmem)
        simp [hs, hc]
    _ = ∑ classId ∈ classes,
          ∑ i ∈ Finset.univ with classOf i = classId,
            term i := by
      exact (Finset.sum_fiberwise_eq_sum_filter
        Finset.univ classes classOf term).symm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro classId _
      simpa only [Finset.sum_filter] using hzero classId

end SymPlGH
