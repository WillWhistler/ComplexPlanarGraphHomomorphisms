module

public import SymPlGH.Problem.CaiChen.CaiChenTypeSplitInterface

/-!
# Transferring projective class partition to numeric class labels

A class-label oracle names the structural classes correctly only
when two supported tuples receive the same numeric label exactly
when they belong to the same structural class. This module records
that semantic requirement independently of the class construction.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH

/-- Structural classes attained by supported full tuples extending
one physical prefix. -/
def prefixStructuralClasses
    {d n : ℕ} {J : Type*}
    (support : (Fin n → Fin d) → Prop)
    (classOf : (Fin n → Fin d) → J)
    (pre : List (Fin d)) : Set J :=
  {classId | ∃ tuple : Fin n → Fin d,
    support tuple ∧
      (List.ofFn tuple).take pre.length = pre ∧
      classOf tuple = classId}

/-- A faithful numeric naming of the supported structural classes
transfers equal-or-disjoint prefix sets to the `Fin d` type cache. -/
theorem isPrefixTypePartition_of_structuralClasses
    {d n : ℕ} {J : Type*}
    (support : (Fin n → Fin d) → Prop)
    (classOf : (Fin n → Fin d) → J)
    (label : (Fin n → Fin d) → Fin d)
    (hlabel : ∀ first second,
      support first → support second →
        (label first = label second ↔
          classOf first = classOf second))
    (hclasses : ∀ left right : List (Fin d),
      left.length = right.length →
        prefixStructuralClasses support classOf left =
            prefixStructuralClasses support classOf right ∨
          Disjoint
            (prefixStructuralClasses support classOf left)
            (prefixStructuralClasses support classOf right)) :
    IsPrefixTypePartition support label := by
  intro left right hlength
  rcases hclasses left right hlength with hequal | hdisjoint
  · left
    ext classId
    constructor
    · intro hmember
      obtain ⟨first, hfirst, hpreFirst, hname⟩ :=
        (mem_prefixType_iff support label
          left classId).mp hmember
      have hclassFirst : classOf first ∈
          prefixStructuralClasses support classOf left :=
        ⟨first, hfirst, hpreFirst, rfl⟩
      rw [hequal] at hclassFirst
      obtain ⟨second, hsecond, hpreSecond,
        hclassSecond⟩ := hclassFirst
      have hsame : label first = label second :=
        (hlabel first second hfirst hsecond).2
          hclassSecond.symm
      exact (mem_prefixType_iff support label
        right classId).mpr
          ⟨second, hsecond, hpreSecond,
            hsame.symm.trans hname⟩
    · intro hmember
      obtain ⟨second, hsecond, hpreSecond,
        hname⟩ :=
        (mem_prefixType_iff support label
          right classId).mp hmember
      have hclassSecond : classOf second ∈
          prefixStructuralClasses support classOf right :=
        ⟨second, hsecond, hpreSecond, rfl⟩
      rw [← hequal] at hclassSecond
      obtain ⟨first, hfirst, hpreFirst,
        hclassFirst⟩ := hclassSecond
      have hsame : label second = label first :=
        (hlabel second first hsecond hfirst).2
          hclassFirst.symm
      exact (mem_prefixType_iff support label
        left classId).mpr
          ⟨first, hfirst, hpreFirst,
            hsame.symm.trans hname⟩
  · right
    apply Finset.disjoint_left.mpr
    intro classId hleft hright
    obtain ⟨first, hfirst, hpreFirst, hnameFirst⟩ :=
      (mem_prefixType_iff support label
        left classId).mp hleft
    obtain ⟨second, hsecond, hpreSecond,
      hnameSecond⟩ :=
      (mem_prefixType_iff support label
        right classId).mp hright
    have hsame : classOf first = classOf second :=
      (hlabel first second hfirst hsecond).1
        (hnameFirst.trans hnameSecond.symm)
    have hclassLeft : classOf first ∈
        prefixStructuralClasses support classOf left :=
      ⟨first, hfirst, hpreFirst, rfl⟩
    have hclassRight : classOf first ∈
        prefixStructuralClasses support classOf right :=
      ⟨second, hsecond, hpreSecond, hsame.symm⟩
    exact (Set.disjoint_left.mp hdisjoint)
      hclassLeft hclassRight

/-- A faithful numeric naming also transfers Type Partition back to
the underlying structural classes. -/
theorem structuralClasses_partition_of_faithful_label
    {d n : ℕ} {J : Type*}
    (support : (Fin n → Fin d) → Prop)
    (classOf : (Fin n → Fin d) → J)
    (label : (Fin n → Fin d) → Fin d)
    (hlabel : ∀ first second,
      support first → support second →
        (label first = label second ↔
          classOf first = classOf second))
    (hpartition : IsPrefixTypePartition support label)
    (left right : List (Fin d))
    (hlength : left.length = right.length) :
    prefixStructuralClasses support classOf left =
        prefixStructuralClasses support classOf right ∨
      Disjoint
        (prefixStructuralClasses support classOf left)
        (prefixStructuralClasses support classOf right) := by
  rcases hpartition left right hlength with hequal | hdisjoint
  · left
    ext classId
    constructor
    · rintro ⟨tuple, hsupport, hpre, rfl⟩
      have hmem : label tuple ∈
          prefixType support label left :=
        label_mem_prefixType support label left tuple
          hsupport hpre
      rw [hequal] at hmem
      obtain ⟨other, hother, hotherPre, hsame⟩ :=
        (mem_prefixType_iff support label right _).mp hmem
      exact ⟨other, hother, hotherPre,
        (hlabel other tuple hother hsupport).mp
          hsame⟩
    · rintro ⟨tuple, hsupport, hpre, rfl⟩
      have hmem : label tuple ∈
          prefixType support label right :=
        label_mem_prefixType support label right tuple
          hsupport hpre
      rw [← hequal] at hmem
      obtain ⟨other, hother, hotherPre, hsame⟩ :=
        (mem_prefixType_iff support label left _).mp hmem
      exact ⟨other, hother, hotherPre,
        (hlabel other tuple hother hsupport).mp
          hsame⟩
  · right
    apply Set.disjoint_left.mpr
    intro classId hleft hright
    obtain ⟨first, hfirst, hpreFirst, hclassFirst⟩ := hleft
    obtain ⟨second, hsecond, hpreSecond,
      hclassSecond⟩ := hright
    have hlabelEq : label first = label second :=
      (hlabel first second hfirst hsecond).mpr
        (hclassFirst.trans hclassSecond.symm)
    have hlabelLeft : label first ∈
        prefixType support label left :=
      label_mem_prefixType support label left first
        hfirst hpreFirst
    have hlabelRight : label first ∈
        prefixType support label right := by
      rw [hlabelEq]
      exact label_mem_prefixType support label right
        second hsecond hpreSecond
    exact (Finset.disjoint_left.mp hdisjoint)
      hlabelLeft hlabelRight

end SymPlGH.Problem.CaiChen
