module

public import SymPlGH.Problem.CaiChen.CaiChenFirstClassObservedProgram
public import SymPlGH.Problem.CaiChen.CaiChenPinnedChildTypes

/-!
# One supported child retaining a specified class

The prefix-type union identity ensures that a class present at a
supported prefix survives in at least one next-coordinate child.
The source-paid pinned-frame scanner physically lists that child's
colour.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- A class present at a prefix survives in a colour listed by the
source-paid pinned next-value scanner. No class-fibre frame is
assumed. -/
theorem pinnedFrameNextValues_has_class_child
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : PreservesRelation operation relation)
    (label : (Fin n → Fin d) → Fin d)
    (target : Fin n → Fin d)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (index : Fin n) (classId : Fin d)
    (hclass : classId ∈ prefixType relation label
      ((List.ofFn target).take index.val)) :
    ∃ colour : Fin d,
      colour ∈
        (pinnedFrameNextValuesProgram d default
          operation).run
            ((markers, rows),
              (index.val, List.ofFn target)) ∧
      classId ∈ prefixType relation label
        ((List.ofFn target).take index.val ++
          [colour]) := by
  let pre := (List.ofFn target).take index.val
  have hpreLength : pre.length < n := by
    simp [pre, index.isLt.le]
  have hchildren := prefixType_eq_childUnion
    relation label pre hpreLength
  rw [hchildren] at hclass
  obtain ⟨colour, _, hchild⟩ :=
    Finset.mem_biUnion.mp hclass
  refine ⟨colour, ?_, hchild⟩
  exact (pinnedFrameNextValuesProgram_childTypes
    default operation hmalTsev relation
    hpreserves label target markers hlen rows
    hrows hframe index colour).2
      ⟨classId, hchild⟩

end SymPlGH.Problem.CaiChen
