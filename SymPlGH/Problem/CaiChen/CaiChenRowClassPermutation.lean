module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalClassFrameFromSupport
public import SymPlGH.Problem.CaiChen.CaiChenRowClassTypePartition

/-!
# Class-preserving coordinate transport

Exchanging prefix coordinates commutes with the coordinatewise
Mal'tsev operation. This proves Type Partition for the moved rows
used by the class splitter and preservation of each actual fibre.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core

private theorem inverseTypedSwapSequence_pointwise {d n : ℕ}
    (operation : Fin d → Fin d → Fin d → Fin d)
    (positions : List (Fin n × Fin n)) (first second third : Fin n → Fin d) :
    inverseTypedSwapSequence positions (fun i => operation (first i) (second i) (third i)) =
      fun i => operation (inverseTypedSwapSequence positions first i)
        (inverseTypedSwapSequence positions second i) (inverseTypedSwapSequence positions third i) := by
  induction positions with
  | nil => rfl
  | cons pair rest ih =>
    simp only [inverseTypedSwapSequence, ih, swapTuple, Function.comp_apply]
    rfl

/-- If the same-class pair relation is preserved, it remains
preserved after applying the same coordinate permutation to each row. -/
theorem preserves_rowClassPairRelation_swapSequence {d n : ℕ} {Class : Type*}
    (support : (Fin n → Fin d) → Prop) (classOf : (Fin n → Fin d) → Class)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (preserves : PreservesRelation operation (RowClassPairRelation support classOf))
    (positions : List (Fin n × Fin n)) :
    PreservesRelation operation
      (RowClassPairRelation (AdjacentSwapRelationSequence support positions)
        (fun tuple => classOf (inverseTypedSwapSequence positions tuple))) := by
  let moved := inverseTypedSwapSequence (d := d) positions
  let transform (pair : Fin (n + n) → Fin d) :=
    Fin.append (moved (pair ∘ Fin.castAdd n)) (moved (pair ∘ Fin.natAdd n))
  have same (pair : Fin (n + n) → Fin d) :
      RowClassPairRelation (AdjacentSwapRelationSequence support positions) (classOf ∘ moved) pair ↔
        RowClassPairRelation support classOf (transform pair) := by
    rw [show transform pair = Fin.append (moved (pair ∘ Fin.castAdd n)) (moved (pair ∘ Fin.natAdd n)) from rfl,
      rowClassPairRelation_append]
    simp only [RowClassPairRelation, adjacentSwapRelationSequence_iff_inverse, Function.comp_apply, moved]
  intro first second third ha hb hc
  apply (same _).mpr
  have result := preserves _ _ _ ((same _).mp ha) ((same _).mp hb) ((same _).mp hc)
  have commute :
      transform (fun i => operation (first i) (second i) (third i)) =
        fun i => operation (transform first i) (transform second i) (transform third i) := by
    funext index
    cases index using Fin.addCases with
    | left index =>
        simp only [transform, Fin.append_left, moved]
        exact congrFun (inverseTypedSwapSequence_pointwise operation positions
          (first ∘ Fin.castAdd n) (second ∘ Fin.castAdd n) (third ∘ Fin.castAdd n)) index
    | right index =>
        simp only [transform, Fin.append_right, moved]
        exact congrFun (inverseTypedSwapSequence_pointwise operation positions
          (first ∘ Fin.natAdd n) (second ∘ Fin.natAdd n) (third ∘ Fin.natAdd n)) index
  rw [commute]
  exact result

/-- The moved Type Partition uses the original same-class names and
requires no extra independently supplied cache or recognizer. -/
theorem isPrefixTypePartition_of_rowClasses_swapSequence {d n : ℕ} {Class : Type*}
    (support : (Fin n → Fin d) → Prop) (classOf : (Fin n → Fin d) → Class)
    (label : (Fin n → Fin d) → Fin d)
    (faithful : ∀ first second, support first → support second →
      (label first = label second ↔ classOf first = classOf second))
    (operation : Fin d → Fin d → Fin d → Fin d) (malTsev : IsMalTsev operation)
    (preserves : PreservesRelation operation (RowClassPairRelation support classOf))
    (positions : List (Fin n × Fin n)) :
    IsPrefixTypePartition (AdjacentSwapRelationSequence support positions)
      (fun tuple => label (inverseTypedSwapSequence positions tuple)) := by
  refine isPrefixTypePartition_of_malTsev_rowClasses _
    (fun tuple => classOf (inverseTypedSwapSequence positions tuple)) _ ?_ operation malTsev ?_
  · intro first second hfirst hsecond
    exact faithful _ _ ((adjacentSwapRelationSequence_iff_inverse _ _ _).mp hfirst)
      ((adjacentSwapRelationSequence_iff_inverse _ _ _).mp hsecond)
  · exact preserves_rowClassPairRelation_swapSequence support classOf operation preserves positions

end SymPlGH.Problem.CaiChen
