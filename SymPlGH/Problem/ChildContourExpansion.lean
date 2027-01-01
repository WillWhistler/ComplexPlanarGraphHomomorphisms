module

public import PlanarHom.RootedOccurrenceTreeLookup

/-!
# Expanding a rotation row by its child contours

The child lookup replaces a dart by the child's ordered residual
word. A dart without a child keeps its original position.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom.MultiGraph.Kasteleyn

variable {E B : Type} [DecidableEq E]

/-- The block of a dart: the contour words of its children inserted after it. -/
def childContourBlock (children : List (E × B)) (words : E × B → List (Dart E))
    (dart : Dart E) : List (Dart E) :=
  ((children.map fun c => (c.1,words c)).lookup dart.1).getD [dart]

/-- The expansion of a rotation row by the child contours. -/
def childContourExpansion (children : List (E × B)) (words : E × B → List (Dart E))
    (row : List (Dart E)) : List (Dart E) :=
  row.flatMap (childContourBlock children words)

/-- With no children, the child contour block of an entry is the entry itself. -/
@[simp] theorem childContourBlock_nil (words : E × B → List (Dart E)) (a : Dart E) :
    childContourBlock [] words a = [a] := rfl

/-- Expanding a row by the empty list of children returns the row. -/
@[simp] theorem childContourExpansion_nil (words : E × B → List (Dart E)) (row : List (Dart E)) :
    childContourExpansion [] words row = row := by
  induction row with
  | nil => rfl
  | cons a row ih =>
    change [a] ++ childContourExpansion [] words row = a :: row
    rw [ih]
    rfl

/-- If the dart `a` has the edge of the first child, its child contour block is that child's word. -/
theorem childContourBlock_cons_same (head : E × B) (tail : List (E × B))
    (words : E × B → List (Dart E)) (a : Dart E) (same : a.1 = head.1) :
    childContourBlock (head :: tail) words a = words head := by
  simp [childContourBlock,same]

/-- A child list entry for a different dart does not affect the child contour block. -/
theorem childContourBlock_cons_other (head : E × B) (tail : List (E × B))
    (words : E × B → List (Dart E)) (a : Dart E) (other : a.1 ≠ head.1) :
    childContourBlock (head :: tail) words a = childContourBlock tail words a := by
  have test : (a.1 == head.1) = false := by
    cases eq : a.1 == head.1
    · rfl
    · exact (other (eq_of_beq eq)).elim
  simp [childContourBlock,List.lookup,test]

/-- If no child is attached at the edge of a dart, its child contour block is the dart alone. -/
theorem childContourBlock_absent (children : List (E × B)) (words : E × B → List (Dart E))
    (a : Dart E) (absent : ∀ c ∈ children, a.1 ≠ c.1) :
    childContourBlock children words a = [a] := by
  induction children with
  | nil => rfl
  | cons head tail ih =>
    rw [childContourBlock_cons_other head tail words a (absent head (by simp))]
    exact ih (fun c hc => absent c (List.mem_cons_of_mem _ hc))

/-- If the children have distinct edges and `a` has the edge of the child `c`, the child contour
    block of `a` is the word of `c`. -/
theorem childContourBlock_of_member (children : List (E × B)) (words : E × B → List (Dart E))
    (distinct : (children.map Prod.fst).Nodup) (a : Dart E) (c : E × B)
    (member : c ∈ children) (key : a.1 = c.1) : childContourBlock children words a = words c := by
  induction children with
  | nil => exact (List.not_mem_nil member).elim
  | cons head tail ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact childContourBlock_cons_same _ _ _ _ key
    · have split := List.nodup_cons.mp (show (head.1 :: tail.map Prod.fst).Nodup from distinct)
      have other : a.1 ≠ head.1 := by
        intro same
        exact split.1 (List.mem_map.mpr ⟨c,later,key.symm.trans same⟩)
      rw [childContourBlock_cons_other _ _ _ _ other]
      exact ih split.2 later

/-- If no dart of the row has the edge of the first child, expanding by the children equals
    expanding by the remaining children. -/
theorem childContourExpansion_cons_other (head : E × B) (tail : List (E × B))
    (words : E × B → List (Dart E)) (row : List (Dart E))
    (other : ∀ a ∈ row, a.1 ≠ head.1) :
    childContourExpansion (head :: tail) words row = childContourExpansion tail words row := by
  unfold childContourExpansion
  induction row with
  | nil => rfl
  | cons a row ih =>
    simp only [List.flatMap_cons,childContourBlock_cons_other head tail words a
      (other a (List.mem_cons_self ..)), ih (fun c hc => other c (List.mem_cons_of_mem _ hc))]

/-- Every dart of the child contour expansion lies in the row or in the word of some child. -/
theorem mem_childContourExpansion (children : List (E × B)) (words : E × B → List (Dart E))
    (row : List (Dart E)) {a : Dart E} (member : a ∈ childContourExpansion children words row) :
    a ∈ row ∨ ∃ c ∈ children, a ∈ words c := by
  obtain ⟨b,hb,block⟩ := List.mem_flatMap.mp member
  let entries := children.map fun c => (c.1,words c)
  cases read : entries.lookup b.1 with
  | none =>
    change a ∈ (entries.lookup b.1).getD [b] at block
    rw [read,Option.getD_none,List.mem_singleton] at block
    exact Or.inl (block.symm ▸ hb)
  | some word =>
    change a ∈ (entries.lookup b.1).getD [b] at block
    rw [read,Option.getD_some] at block
    have inEntries : (b.1,word) ∈ entries := by
      obtain ⟨left,right,shape,_⟩ := List.lookup_eq_some_iff.mp read
      rw [shape]
      simp
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp inEntries
    have same : words c = word := congrArg Prod.snd eq
    exact Or.inr ⟨c,hc,same.symm ▸ block⟩

end SymPlGH
