module

public import SymPlGH.Core.MalTsevRowClassTypes
public import SymPlGH.Problem.CaiChenClass.CaiChenClassPartitionLabelTransfer
public import SymPlGH.Encoding.Table

/-!
# Type Partition from a preserved row-class relation

This converts the finite-tuple form of Liu–Meng Lemma 9.1 to the
list-prefix and numeric-label interface used by the Cai–Chen
evaluator. The numeric labels must faithfully name the active row
classes; no method for finding such labels is assumed here.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open scoped Classical

/-- The class set of a physical prefix is the class set of its typed
suffix extensions. -/
theorem prefixStructuralClasses_ofFn_eq_prefixRowClasses
    {d front suffix : ℕ} {J : Type*}
    (support : (Fin (front + suffix) → Fin d) → Prop)
    (classOf : (Fin (front + suffix) → Fin d) → J)
    (pre : Fin front → Fin d) :
    prefixStructuralClasses support classOf (List.ofFn pre) =
      prefixRowClasses support classOf pre := by
  ext classId
  constructor
  · rintro ⟨row, hsupport, hprefix, hclass⟩
    let first : Fin front → Fin d :=
      fun i => row (Fin.castAdd suffix i)
    let tail : Fin suffix → Fin d :=
      fun i => row (Fin.natAdd front i)
    have hsplit : Fin.append first tail = row :=
      Fin.append_castAdd_natAdd
    have hfirst : first = pre := by
      apply List.ofFn_injective
      have hprefix' := hprefix
      rw [← hsplit, List.ofFn_fin_append] at hprefix'
      simpa [first, List.take_append] using hprefix'
    refine ⟨tail, ?_, ?_⟩
    · simpa only [← hfirst, hsplit] using hsupport
    · simpa only [← hfirst, hsplit] using hclass
  · rintro ⟨tail, hsupport, hclass⟩
    refine ⟨Fin.append pre tail, hsupport, ?_, hclass⟩
    simp [List.ofFn_fin_append]

/-- A Mal'tsev operation preserving the relation of active rows in
the same class gives the exact numeric-label Type Partition premise
used by the evaluator. The label may be supplied by a separate
costed program. -/
theorem isPrefixTypePartition_of_malTsev_rowClasses
    {d n : ℕ} {J : Type*}
    (support : (Fin n → Fin d) → Prop)
    (classOf : (Fin n → Fin d) → J)
    (label : (Fin n → Fin d) → Fin d)
    (hlabel : ∀ first second,
      support first → support second →
        (label first = label second ↔
          classOf first = classOf second))
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmal : IsMalTsev operation)
    (hpreserves : PreservesRelation operation
      (RowClassPairRelation support classOf)) :
    IsPrefixTypePartition support label := by
  apply isPrefixTypePartition_of_structuralClasses
    support classOf label hlabel
  intro left right hlength
  have hempty (pre : List (Fin d))
      (hlarge : n < pre.length) :
      prefixStructuralClasses support classOf pre = ∅ := by
    ext classId
    constructor
    · rintro ⟨row, _, hprefix, _⟩
      have hlen := congrArg List.length hprefix
      simp only [List.length_take, List.length_ofFn,
        Nat.min_eq_right (Nat.le_of_lt hlarge)] at hlen
      omega
    · simp
  by_cases hlarge : n < left.length
  · left
    rw [hempty left hlarge,
      hempty right (by omega)]
  · have hle : left.length ≤ n := by omega
    set front := left.length with hfront
    generalize hs : n - front = suffix at *
    have hn : n = front + suffix := by omega
    cases hn
    let a : Fin front → Fin d :=
      Encoding.Table.entry left hfront.symm
    let b : Fin front → Fin d :=
      Encoding.Table.entry right
        (hlength.symm.trans hfront.symm)
    have ha : List.ofFn a = left :=
      Encoding.Table.ofFn_entry _ _
    have hb : List.ofFn b = right :=
      Encoding.Table.ofFn_entry _ _
    have hstruct := rowClassTypes_equal_or_disjoint_of_malTsev
      support classOf operation hmal hpreserves a b
    rw [← prefixStructuralClasses_ofFn_eq_prefixRowClasses
          support classOf a,
        ← prefixStructuralClasses_ofFn_eq_prefixRowClasses
          support classOf b] at hstruct
    simpa only [ha, hb] using hstruct

end SymPlGH.Problem.CaiChen
