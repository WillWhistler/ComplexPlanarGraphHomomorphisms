module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSecondWholeInsideBlockAssembly

/-!
# Arity shrink from incompatible primitive type

For nonzero signatures with geometrically compatible primitive
partitions, presentation-independent type failure yields a bad
common block. Its outside-support witness has two distinct physical
ports. At arity above two a third port is either in that block or
outside it. The checked inside- and outside-block theorems then
produce one of three unary contractions of incompatible type.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- The compatible-geometry, incompatible-support branch of
Cai–Fu Theorem 3.5: one of three normalized unary contractions at
a selected third physical port preserves incompatible nonzero
primitive type. -/
theorem CaiFuCompatibleType.failure_threeWeightShrink
    {K Port : Type} [Field K] [Fintype Port]
    {firstTable secondTable : (Port → Fin 2) → K}
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hfirstNonzero : ∃ bits, firstTable bits ≠ 0)
    (hsecondNonzero : ∃ bits, secondTable bits ≠ 0)
    (hgeometry : CaiFuPrimitivePartitionsCompatible
      firstP.partition secondP.partition)
    (hfailure : ¬ CaiFuCompatibleType
      firstTable secondTable)
    (hcard : 2 < Fintype.card Port)
    (first second third : K)
    (hfirstSecond : first ≠ second)
    (hfirstThird : first ≠ third)
    (hsecondThird : second ≠ third) :
    ∃ removed : Port, ∃ weight : K,
      (weight = first ∨ weight = second ∨
        weight = third) ∧
      (∃ bits, caiFuDeletePortUnary firstTable removed
        weight bits ≠ 0) ∧
      (∃ bits, caiFuDeletePortUnary secondTable removed
        weight bits ≠ 0) ∧
      ¬ CaiFuCompatibleType
        (caiFuDeletePortUnary firstTable removed weight)
        (caiFuDeletePortUnary secondTable removed weight) := by
  classical
  let common := caiFuCommonTwoPrimitivePartitions
    firstP.partition secondP.partition hgeometry
  let firstContains : ∀ {a b : Port},
      firstP.partition.r a b → common.r a b :=
    fun {_ _} h => caiFuCommonTwo_containsFirst
      firstP.partition secondP.partition hgeometry h
  let secondContains : ∀ {a b : Port},
      secondP.partition.r a b → common.r a b :=
    fun {_ _} h => caiFuCommonTwo_containsSecond
      firstP.partition secondP.partition hgeometry h
  obtain ⟨block, hbad, hcases⟩ :=
    CaiFuCompatibleType.failure_outsideWitness
      firstP secondP hfirstNonzero hsecondNonzero
      hgeometry hfailure
  obtain ⟨anchor, hrep⟩ := Quotient.exists_rep block
  cases hrep
  rcases hcases with
      ⟨hfirstWhole, hfirstCert⟩ |
      ⟨hsecondWhole, hsecondCert⟩
  · obtain ⟨w⟩ := hfirstCert.has_witness
      (caiFuGroupedPartitionFactor firstP.partition
        common firstContains firstP.factor
        (Quotient.mk common anchor))
      (caiFuGroupedPartitionFactor secondP.partition
        common secondContains secondP.factor
        (Quotient.mk common anchor))
    rcases caiFu_third_port_inside_or_outside
      common (Quotient.mk common anchor) hcard
      w.same w.different w.distinct with
        ⟨removedLocal, hremovedSame, hremovedDifferent⟩ |
        ⟨removed, hother⟩
    · let removed := removedLocal.val
      have hsame : w.same.val ≠ removed := by
        intro h
        apply hremovedSame
        apply Subtype.ext
        exact h.symm
      have hdifferent : w.different.val ≠ removed := by
        intro h
        apply hremovedDifferent
        apply Subtype.ext
        exact h.symm
      obtain ⟨weight, hchoice, hincompatible⟩ :=
        caiFuFirstWholeInsideBlock_threeWeight
          firstP secondP hfirstNonzero hsecondNonzero
          hgeometry (Quotient.mk common anchor)
          hfirstWhole w removed
          removedLocal.property hsame hdifferent
          first second third
          hfirstSecond hfirstThird hsecondThird
      exact ⟨removed, weight, hchoice, hincompatible⟩
    · have hanchor : CaiFuAntipodalTwoPointAnchor
          (caiFuGroupedPartitionFactor firstP.partition
            common firstContains firstP.factor
            (Quotient.mk common anchor)) :=
        caiFuWholeFineBlock_antipodalAnchor_of_nontrivial
          firstP.partition common firstContains
          firstP.factor (Quotient.mk common anchor)
          hfirstWhole hbad.1 firstP.nontrivial_anchor
      have hnoPair := hfirstCert.noPair_of_anchor
        (caiFuGroupedPartitionFactor firstP.partition
          common firstContains firstP.factor
          (Quotient.mk common anchor))
        (caiFuGroupedPartitionFactor secondP.partition
          common secondContains secondP.factor
          (Quotient.mk common anchor))
        hanchor.to_two_point_anchor
      obtain ⟨weight, hchoice, hincompatible⟩ :=
        caiFuOtherBlock_threeWeight
          firstP secondP hfirstNonzero hsecondNonzero
          hgeometry removed anchor (Ne.symm hother)
          hnoPair first second third
          hfirstSecond hfirstThird hsecondThird
      exact ⟨removed, weight, hchoice, hincompatible⟩
  · obtain ⟨w⟩ := hsecondCert.has_witness
      (caiFuGroupedPartitionFactor secondP.partition
        common secondContains secondP.factor
        (Quotient.mk common anchor))
      (caiFuGroupedPartitionFactor firstP.partition
        common firstContains firstP.factor
        (Quotient.mk common anchor))
    rcases caiFu_third_port_inside_or_outside
      common (Quotient.mk common anchor) hcard
      w.same w.different w.distinct with
        ⟨removedLocal, hremovedSame, hremovedDifferent⟩ |
        ⟨removed, hother⟩
    · let removed := removedLocal.val
      have hsame : w.same.val ≠ removed := by
        intro h
        apply hremovedSame
        apply Subtype.ext
        exact h.symm
      have hdifferent : w.different.val ≠ removed := by
        intro h
        apply hremovedDifferent
        apply Subtype.ext
        exact h.symm
      obtain ⟨weight, hchoice, hincompatible⟩ :=
        caiFuSecondWholeInsideBlock_threeWeight
          firstP secondP hfirstNonzero hsecondNonzero
          hgeometry (Quotient.mk common anchor)
          hsecondWhole w removed
          removedLocal.property hsame hdifferent
          first second third
          hfirstSecond hfirstThird hsecondThird
      exact ⟨removed, weight, hchoice, hincompatible⟩
    · have hanchor : CaiFuAntipodalTwoPointAnchor
          (caiFuGroupedPartitionFactor secondP.partition
            common secondContains secondP.factor
            (Quotient.mk common anchor)) :=
        caiFuWholeFineBlock_antipodalAnchor_of_nontrivial
          secondP.partition common secondContains
          secondP.factor (Quotient.mk common anchor)
          hsecondWhole hbad.1 secondP.nontrivial_anchor
      have hnoPairRev := hsecondCert.noPair_of_anchor
        (caiFuGroupedPartitionFactor secondP.partition
          common secondContains secondP.factor
          (Quotient.mk common anchor))
        (caiFuGroupedPartitionFactor firstP.partition
          common firstContains firstP.factor
          (Quotient.mk common anchor))
        hanchor.to_two_point_anchor
      have hnoPair : ¬ CaiFuPairSupport
          (caiFuGroupedPartitionFactor firstP.partition
            common firstContains firstP.factor
            (Quotient.mk common anchor))
          (caiFuGroupedPartitionFactor secondP.partition
            common secondContains secondP.factor
            (Quotient.mk common anchor)) := by
        intro hpair
        exact hnoPairRev hpair.symm
      obtain ⟨weight, hchoice, hincompatible⟩ :=
        caiFuOtherBlock_threeWeight
          firstP secondP hfirstNonzero hsecondNonzero
          hgeometry removed anchor (Ne.symm hother)
          hnoPair first second third
          hfirstSecond hfirstThird hsecondThird
      exact ⟨removed, weight, hchoice, hincompatible⟩

end SymPlGH.Bridge
