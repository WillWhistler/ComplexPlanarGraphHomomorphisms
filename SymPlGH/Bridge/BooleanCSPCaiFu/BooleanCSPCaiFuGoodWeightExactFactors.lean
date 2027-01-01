module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOtherBlockDeletionMismatch
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGeneralDeleteWeight

/-!
# Good-weight contraction with the exact retained factors

The uniform noncancelling-weight selector produces either a
singleton or a nontrivial block deletion. Both constructors use the
same explicit retained factor family.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

/-- A good weight yields a nonzero contracted table and a primitive
presentation whose factors are exactly the explicit deleted factors. -/
theorem CaiFuPrimitivePresentation.goodWeight_contract_exactFactors
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port)
    (hnonzero : ∃ bits, table bits ≠ 0)
    (weight : K)
    (hgood : caiFuUnaryWeightValue
      (presentation.goodWeightUnary removed) weight ≠ 0) :
    ∃ contracted : CaiFuPrimitivePresentation
        (caiFuDeletePortUnary table removed weight),
      contracted.partition =
        caiFuRestrictedPartition
          presentation.partition removed ∧
      HEq contracted.factor
        (presentation.deletedFactor removed weight) ∧
      ∃ bits, caiFuDeletePortUnary table removed weight
        bits ≠ 0 := by
  classical
  by_cases hsingleton : ∀ port : Port,
      presentation.partition.r removed port →
        port = removed
  · have hscalar : presentation.singletonDeletedScalar
        removed weight ≠ 0 := by
      rw [presentation.singletonDeletedScalar_eq_weightValue]
      rw [presentation.goodWeightUnary_of_singleton
        removed hsingleton] at hgood
      exact hgood
    exact ⟨presentation.deleteSingletonPort
        removed hsingleton weight, rfl, HEq.rfl,
      presentation.deleteSingletonPort_nonzero
        removed hsingleton weight hscalar hnonzero⟩
  · have hweight : weight ≠ 0 := by
      rw [presentation.goodWeightUnary_of_nontrivial
        removed hsingleton] at hgood
      simpa [caiFuUnaryWeightValue] using hgood
    have hexists : ∃ survivor : Port,
        presentation.partition.r removed survivor ∧
          survivor ≠ removed := by
      push Not at hsingleton
      exact hsingleton
    obtain ⟨survivor, hrelated, hsurvivor⟩ := hexists
    have hreverse : presentation.partition.r
        survivor removed :=
      presentation.partition.iseqv.symm hrelated
    exact ⟨presentation.deletePort removed survivor
        hsurvivor hreverse weight hweight,
      rfl, HEq.rfl,
      presentation.deletePort_nonzero removed survivor
        hsurvivor hreverse weight hweight hnonzero⟩


/-- Any mismatch between the explicit deleted factor families
descends to presentation-independent incompatible type at a weight
that preserves both whole tables. -/
theorem caiFuGoodWeight_incompatibleType
    {K Port : Type} [Field K] [Fintype Port]
    {firstTable secondTable : (Port → Fin 2) → K}
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hfirstNonzero : ∃ bits, firstTable bits ≠ 0)
    (hsecondNonzero : ∃ bits, secondTable bits ≠ 0)
    (hgeometry : CaiFuPrimitivePartitionsCompatible
      firstP.partition secondP.partition)
    (removed : Port) (weight : K)
    (hfirstGood : caiFuUnaryWeightValue
      (firstP.goodWeightUnary removed) weight ≠ 0)
    (hsecondGood : caiFuUnaryWeightValue
      (secondP.goodWeightUnary removed) weight ≠ 0)
    (hincompatible : ¬ CaiFuPrimitiveFactorPairCompatible
      (caiFuRestrictedPartition firstP.partition removed)
      (caiFuRestrictedPartition secondP.partition removed)
      (cai_fu_restricted_partitions_compatible
        firstP.partition secondP.partition hgeometry removed)
      (firstP.deletedFactor removed weight)
      (secondP.deletedFactor removed weight)) :
    ¬ CaiFuCompatibleType
      (caiFuDeletePortUnary firstTable removed weight)
      (caiFuDeletePortUnary secondTable removed weight) := by
  obtain ⟨firstContracted, hfirstPartition,
    hfirstFactors, hfirstValue⟩ :=
    firstP.goodWeight_contract_exactFactors
      removed hfirstNonzero weight hfirstGood
  obtain ⟨secondContracted, hsecondPartition,
    hsecondFactors, hsecondValue⟩ :=
    secondP.goodWeight_contract_exactFactors
      removed hsecondNonzero weight hsecondGood
  intro hcompatible
  obtain ⟨hnewGeometry, hnewType⟩ :=
    CaiFuCompatibleType.on_presentations
      (caiFuDeletePortUnary firstTable removed weight)
      (caiFuDeletePortUnary secondTable removed weight)
      hfirstValue hsecondValue hcompatible
      firstContracted secondContracted
  rcases firstContracted with
    ⟨firstPartition, firstScalar, firstFactor,
      firstTableEq, firstAnchor⟩
  rcases secondContracted with
    ⟨secondPartition, secondScalar, secondFactor,
      secondTableEq, secondAnchor⟩
  change firstPartition = _ at hfirstPartition
  change secondPartition = _ at hsecondPartition
  subst firstPartition
  subst secondPartition
  cases hfirstFactors
  cases hsecondFactors
  exact hincompatible hnewType


/-- Three distinct weights preserve both tables and any primitive
factor mismatch that holds at every nonzero weight, when the first
deleted block has a surviving port. -/
theorem caiFuThreeWeight_nontrivialPair_of_factors
    {K Port : Type} [Field K] [Fintype Port]
    {firstTable secondTable : (Port → Fin 2) → K}
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hfirstNonzero : ∃ bits, firstTable bits ≠ 0)
    (hsecondNonzero : ∃ bits, secondTable bits ≠ 0)
    (hgeometry : CaiFuPrimitivePartitionsCompatible
      firstP.partition secondP.partition)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hfirstRelated : firstP.partition.r survivor removed)
    (hincompatible : ∀ weight : K, weight ≠ 0 →
      ¬ CaiFuPrimitiveFactorPairCompatible
        (caiFuRestrictedPartition firstP.partition removed)
        (caiFuRestrictedPartition secondP.partition removed)
        (cai_fu_restricted_partitions_compatible
          firstP.partition secondP.partition hgeometry removed)
        (firstP.deletedFactor removed weight)
        (secondP.deletedFactor removed weight))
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
  have hfirstNontrivial : ¬ ∀ port : Port,
      firstP.partition.r removed port →
        port = removed := by
    intro hsingleton
    exact hsurvivor
      (hsingleton survivor
        (firstP.partition.iseqv.symm hfirstRelated))
  obtain ⟨weight, hchoice, hfirstGood, hsecondGood⟩ :=
    caiFuUnaryWeightValue_choose_three_for_two
      (firstP.goodWeightUnary removed)
      (secondP.goodWeightUnary removed)
      (firstP.goodWeightUnary_nonzero
        removed hfirstNonzero)
      (secondP.goodWeightUnary_nonzero
        removed hsecondNonzero)
      first second third hfirstSecond hfirstThird
      hsecondThird
  have hweight : weight ≠ 0 := by
    rw [firstP.goodWeightUnary_of_nontrivial
      removed hfirstNontrivial] at hfirstGood
    simpa [caiFuUnaryWeightValue] using hfirstGood
  obtain ⟨_, _, _, hfirstValue⟩ :=
    firstP.goodWeight_contract_exactFactors
      removed hfirstNonzero weight hfirstGood
  obtain ⟨_, _, _, hsecondValue⟩ :=
    secondP.goodWeight_contract_exactFactors
      removed hsecondNonzero weight hsecondGood
  exact ⟨weight, hchoice, hfirstValue, hsecondValue,
    caiFuGoodWeight_incompatibleType
      firstP secondP hfirstNonzero hsecondNonzero
      hgeometry removed weight hfirstGood hsecondGood
      (hincompatible weight hweight)⟩


/-- Symmetric form of the three-weight factor obstruction: the
second deleted primitive block has a surviving port. -/
theorem caiFuThreeWeight_secondNontrivialPair_of_factors
    {K Port : Type} [Field K] [Fintype Port]
    {firstTable secondTable : (Port → Fin 2) → K}
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hfirstNonzero : ∃ bits, firstTable bits ≠ 0)
    (hsecondNonzero : ∃ bits, secondTable bits ≠ 0)
    (hgeometry : CaiFuPrimitivePartitionsCompatible
      firstP.partition secondP.partition)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hsecondRelated : secondP.partition.r survivor removed)
    (hincompatible : ∀ weight : K, weight ≠ 0 →
      ¬ CaiFuPrimitiveFactorPairCompatible
        (caiFuRestrictedPartition firstP.partition removed)
        (caiFuRestrictedPartition secondP.partition removed)
        (cai_fu_restricted_partitions_compatible
          firstP.partition secondP.partition hgeometry removed)
        (firstP.deletedFactor removed weight)
        (secondP.deletedFactor removed weight))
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
  have hsecondNontrivial : ¬ ∀ port : Port,
      secondP.partition.r removed port →
        port = removed := by
    intro hsingleton
    exact hsurvivor
      (hsingleton survivor
        (secondP.partition.iseqv.symm hsecondRelated))
  obtain ⟨weight, hchoice, hfirstGood, hsecondGood⟩ :=
    caiFuUnaryWeightValue_choose_three_for_two
      (firstP.goodWeightUnary removed)
      (secondP.goodWeightUnary removed)
      (firstP.goodWeightUnary_nonzero
        removed hfirstNonzero)
      (secondP.goodWeightUnary_nonzero
        removed hsecondNonzero)
      first second third hfirstSecond hfirstThird
      hsecondThird
  have hweight : weight ≠ 0 := by
    rw [secondP.goodWeightUnary_of_nontrivial
      removed hsecondNontrivial] at hsecondGood
    simpa [caiFuUnaryWeightValue] using hsecondGood
  obtain ⟨_, _, _, hfirstValue⟩ :=
    firstP.goodWeight_contract_exactFactors
      removed hfirstNonzero weight hfirstGood
  obtain ⟨_, _, _, hsecondValue⟩ :=
    secondP.goodWeight_contract_exactFactors
      removed hsecondNonzero weight hsecondGood
  exact ⟨weight, hchoice, hfirstValue, hsecondValue,
    caiFuGoodWeight_incompatibleType
      firstP secondP hfirstNonzero hsecondNonzero
      hgeometry removed weight hfirstGood hsecondGood
      (hincompatible weight hweight)⟩

/-- Three distinct normalized unary weights contain one preserving
both nonzero tables and their incompatible common-block support,
when the deleted port lies in another common block. -/
theorem caiFuOtherBlock_threeWeight
    {K Port : Type} [Field K] [Fintype Port]
    {firstTable secondTable : (Port → Fin 2) → K}
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hfirstNonzero : ∃ bits, firstTable bits ≠ 0)
    (hsecondNonzero : ∃ bits, secondTable bits ≠ 0)
    (hgeometry : CaiFuPrimitivePartitionsCompatible
      firstP.partition secondP.partition)
    (removed anchor : Port)
    (hother : Quotient.mk
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        anchor ≠
      Quotient.mk
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        removed)
    (hnoPair : ¬ CaiFuPairSupport
      (caiFuGroupedPartitionFactor firstP.partition
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        (caiFuCommonTwo_containsFirst
          firstP.partition secondP.partition hgeometry)
        firstP.factor
        (Quotient.mk
          (caiFuCommonTwoPrimitivePartitions
            firstP.partition secondP.partition hgeometry)
          anchor))
      (caiFuGroupedPartitionFactor secondP.partition
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        (caiFuCommonTwo_containsSecond
          firstP.partition secondP.partition hgeometry)
        secondP.factor
        (Quotient.mk
          (caiFuCommonTwoPrimitivePartitions
            firstP.partition secondP.partition hgeometry)
          anchor)))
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
  obtain ⟨weight, hchoice, hfirstGood, hsecondGood⟩ :=
    caiFuUnaryWeightValue_choose_three_for_two
      (firstP.goodWeightUnary removed)
      (secondP.goodWeightUnary removed)
      (firstP.goodWeightUnary_nonzero
        removed hfirstNonzero)
      (secondP.goodWeightUnary_nonzero
        removed hsecondNonzero)
      first second third hfirstSecond hfirstThird
      hsecondThird
  obtain ⟨_, _, _, hfirstValue⟩ :=
    firstP.goodWeight_contract_exactFactors
      removed hfirstNonzero weight hfirstGood
  obtain ⟨_, _, _, hsecondValue⟩ :=
    secondP.goodWeight_contract_exactFactors
      removed hsecondNonzero weight hsecondGood
  exact ⟨weight, hchoice, hfirstValue, hsecondValue,
    caiFuGoodWeight_incompatibleType
      firstP secondP hfirstNonzero hsecondNonzero
      hgeometry removed weight hfirstGood hsecondGood
      (caiFuOtherBlockDeleted_primitiveFactors_incompatible
        firstP secondP hgeometry removed anchor
        hother hnoPair weight)⟩

end SymPlGH.Bridge
