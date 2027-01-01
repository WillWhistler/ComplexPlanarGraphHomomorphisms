module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOutsideCertificateMismatch

/-!
# Source-facing inside-block arity reduction

A concrete outside-support witness on a whole common block chooses
two physical ports to retain. If the deleted third port lies in that
block, the other primitive partition is either whole or discrete,
and the corresponding checked local theorem gives a nonzero
incompatible contraction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- A whole first source block and an outside-support witness force
one of the three unary contractions to preserve incompatible type
when the deleted third port lies inside the same common block. -/
theorem caiFuFirstWholeInsideBlock_threeWeight
    {K Port : Type} [Field K] [Fintype Port]
    {firstTable secondTable : (Port → Fin 2) → K}
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hfirstNonzero : ∃ bits, firstTable bits ≠ 0)
    (hsecondNonzero : ∃ bits, secondTable bits ≠ 0)
    (hgeometry : CaiFuPrimitivePartitionsCompatible
      firstP.partition secondP.partition)
    (block : Quotient
      (caiFuCommonTwoPrimitivePartitions
        firstP.partition secondP.partition hgeometry))
    (hwhole : CaiFuWholeFineBlock firstP.partition
      (caiFuCommonTwoPrimitivePartitions
        firstP.partition secondP.partition hgeometry)
      (caiFuCommonTwo_containsFirst
        firstP.partition secondP.partition hgeometry) block)
    (w : CaiFuOutsideSupportWitness
      (caiFuGroupedPartitionFactor firstP.partition
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        (caiFuCommonTwo_containsFirst
          firstP.partition secondP.partition hgeometry)
        firstP.factor block)
      (caiFuGroupedPartitionFactor secondP.partition
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        (caiFuCommonTwo_containsSecond
          firstP.partition secondP.partition hgeometry)
        secondP.factor block))
    (removed : Port)
    (hblock : Quotient.mk
      (caiFuCommonTwoPrimitivePartitions
        firstP.partition secondP.partition hgeometry)
      removed = block)
    (hsameRemoved : w.same.val ≠ removed)
    (hdifferentRemoved : w.different.val ≠ removed)
    (first second third : K)
    (hfirstSecond : first ≠ second)
    (hfirstThird : first ≠ third)
    (hsecondThird : second ≠ third) :
    ∃ weight : K,
      (weight = first ∨ weight = second ∨
        weight = third) ∧
      (∃ bits, caiFuDeletePortUnary firstTable removed
        weight bits ≠ 0) ∧
      (∃ bits, caiFuDeletePortUnary secondTable removed
        weight bits ≠ 0) ∧
      ¬ CaiFuCompatibleType
        (caiFuDeletePortUnary firstTable removed weight)
        (caiFuDeletePortUnary secondTable removed weight) := by
  cases hblock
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
  have hfirstRelated : firstP.partition.r
      w.same.val removed :=
    caiFuWholeFineBlock_related_of_sameBlock
      firstP.partition common firstContains
      removed w.same.val hwhole w.same.property
  have hsameLocal : w.same ≠
      (⟨removed, rfl⟩ : caiFuPartitionPorts common
        (Quotient.mk common removed)) := by
    intro h
    exact hsameRemoved (congrArg Subtype.val h)
  have hdifferentLocal : w.different ≠
      (⟨removed, rfl⟩ : caiFuPartitionPorts common
        (Quotient.mk common removed)) := by
    intro h
    exact hdifferentRemoved (congrArg Subtype.val h)
  rcases caiFuCommonTwo_second_wholeOrDiscrete
    firstP.partition secondP.partition hgeometry
    (Quotient.mk common removed) with
      hsecondWhole | hsecondDiscrete
  · have hsecondRelated : secondP.partition.r
        w.same.val removed :=
      caiFuWholeFineBlock_related_of_sameBlock
        secondP.partition common secondContains
        removed w.same.val hsecondWhole w.same.property
    have hsecondAnchor : CaiFuAntipodalTwoPointAnchor
        (caiFuGroupedPartitionFactor secondP.partition
          common secondContains secondP.factor
          (Quotient.mk common removed)) :=
      caiFuWholeFineBlock_antipodalAnchor_of_nontrivial
        secondP.partition common secondContains
        secondP.factor (Quotient.mk common removed)
        hsecondWhole ⟨w.same, w.different, w.distinct⟩
        secondP.nontrivial_anchor
    exact caiFuWholeWhole_threeWeight
      firstP secondP hfirstNonzero hsecondNonzero
      hgeometry removed w.same.val hsameRemoved
      hfirstRelated hsecondRelated hwhole hsecondWhole
      ⟨w.alpha, w.antipode, w.outside,
        w.antipodal, w.first_support,
        hsecondAnchor, w.second_value,
        w.same, w.different, w.same_match,
        w.different_mismatch,
        hsameLocal, hdifferentLocal⟩
      first second third
      hfirstSecond hfirstThird hsecondThird
  · exact caiFuThreeWeight_nontrivialPair_of_factors
      firstP secondP hfirstNonzero hsecondNonzero
      hgeometry removed w.same.val hsameRemoved
      hfirstRelated
      (fun weight hweight =>
        caiFuWholeDiscreteDeleted_primitiveFactors_incompatible
          firstP secondP hgeometry removed w.same.val
          hsameRemoved hfirstRelated hwhole hsecondDiscrete
          w.alpha w.antipode w.outside
          w.antipodal w.first_support w.second_value
          w.same w.different w.same_match
          w.different_mismatch hsameLocal hdifferentLocal
          weight hweight)
      first second third hfirstSecond hfirstThird
      hsecondThird

end SymPlGH.Bridge
