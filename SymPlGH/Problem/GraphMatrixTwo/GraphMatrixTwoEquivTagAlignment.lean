module

public import SymPlGH.Problem.GraphMatrixTwo.GraphMatrixTwoEquivPublicCodeProgram

/-!
# Tagged root-rank alignment

The public packet writer uses even numeric tags for left roots and
odd tags for right roots. These elementary index laws identify its
physical `idxOf` ranks with the finite root indices of the semantic
class graph. They also make the two shores disjoint without a
nonzero-entry assumption on the interaction matrix.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Problem.CSP

private theorem idxOf_map_injective
    {α β : Type*} [BEq α] [LawfulBEq α]
    [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f)
    (entries : List α) (target : α) :
    (entries.map f).idxOf (f target) =
      entries.idxOf target := by
  induction entries with
  | nil => rfl
  | cons head tail ih =>
      by_cases h : head = target
      · subst head
        simp
      · have hf : f head ≠ f target :=
          fun hsame => h (hinj hsame)
        rw [List.map_cons,
          List.idxOf_cons_ne _ hf,
          List.idxOf_cons_ne _ h,
          ih]

end SymPlGH.Problem.GraphMatrix
