module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuThirdPortSelection

/-!
# Whole blocks on both sides of an inside-block deletion

The second whole antipodal grouped factor remains nonzero at its
projected supported point after contracting a different physical
port. This pairs with the zero theorem for the
first factor at an outside point.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Every nonzero support point of an antipodal two-point table
survives a nonzero unary contraction when another port remains. -/
theorem caiFuDeletePortUnary_supported_nonzero
    {K Port : Type} [Field K]
    (factor : (Port → Fin 2) → K)
    (hanchor : CaiFuAntipodalTwoPointAnchor factor)
    (outside : Port → Fin 2)
    (houtside : factor outside ≠ 0)
    (removed retained : Port)
    (hretained : retained ≠ removed)
    (weight : K) (hweight : weight ≠ 0) :
    caiFuDeletePortUnary factor removed weight
      (caiFuWithoutPort removed outside) ≠ 0 := by
  obtain ⟨alpha, beta, hantipodal, _,
    _, _, hsupport⟩ := hanchor
  rcases hsupport outside houtside with h | h
  · subst outside
    exact caiFuDeletePortUnary_atAntipode_nonzero
      factor alpha beta removed retained hretained
      hantipodal hsupport weight hweight houtside
  · subst outside
    exact caiFuDeletePortUnary_atAntipode_nonzero
      factor beta alpha removed retained hretained
      (fun port => (hantipodal port).symm)
      (fun bits hbits => (hsupport bits hbits).symm)
      weight hweight houtside

/-- The whole grouped factor on the supported side remains nonzero
at the projected old support point after the port is deleted. -/
theorem CaiFuPrimitivePresentation.wholeDeletedGroupedFactor_supported_nonzero
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      presentation.partition.r first second →
        coarse.r first second)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hrelated : presentation.partition.r survivor removed)
    (hwhole : CaiFuWholeFineBlock presentation.partition
      coarse hcontains (Quotient.mk coarse removed))
    (weight : K) (hweight : weight ≠ 0)
    (outside : caiFuPartitionPorts coarse
      (Quotient.mk coarse removed) → Fin 2)
    (hanchor : CaiFuAntipodalTwoPointAnchor
      (caiFuGroupedPartitionFactor presentation.partition
        coarse hcontains presentation.factor
        (Quotient.mk coarse removed)))
    (houtside : caiFuGroupedPartitionFactor
      presentation.partition coarse hcontains
      presentation.factor
      (Quotient.mk coarse removed) outside ≠ 0)
    (retained : caiFuPartitionPorts coarse
      (Quotient.mk coarse removed))
    (hretained : retained ≠ ⟨removed, rfl⟩) :
    caiFuGroupedPartitionFactor
        (caiFuRestrictedPartition presentation.partition removed)
        (caiFuRestrictedPartition coarse removed)
        (fun {_ _} h => hcontains h)
        (presentation.deletedFactor removed weight)
        (Quotient.mk
          (caiFuRestrictedPartition coarse removed)
            ⟨survivor, hsurvivor⟩)
        (fun port => outside
          (caiFuDeletedSelectedCoarsePortToOld coarse
            removed survivor hsurvivor
            (hcontains hrelated) port)) ≠ 0 := by
  classical
  rw [presentation.wholeDeletedGroupedFactor_value
    coarse hcontains removed survivor hsurvivor
    hrelated hwhole weight]
  let coarseNew := caiFuRestrictedPartition coarse removed
  let newBlock : Quotient coarseNew :=
    Quotient.mk coarseNew ⟨survivor, hsurvivor⟩
  let coarseSelected := caiFuRestrictedSelectedPortEquiv
    coarse removed newBlock
      (Quotient.sound (hcontains hrelated))
  have hremaining :
      (fun oldPort => outside
        (caiFuDeletedSelectedCoarsePortToOld coarse
          removed survivor hsurvivor (hcontains hrelated)
          (coarseSelected.symm oldPort))) =
      caiFuWithoutPort
        (⟨removed, rfl⟩ : caiFuPartitionPorts coarse
          (Quotient.mk coarse removed)) outside := by
    funext oldPort
    apply congrArg outside
    apply Subtype.ext
    simp only [caiFuDeletedSelectedCoarsePortToOld_val]
    exact caiFuRestrictedSelectedPortEquiv_symm_val
      coarse removed newBlock
      (Quotient.sound (hcontains hrelated)) oldPort
  rw [hremaining]
  exact caiFuDeletePortUnary_supported_nonzero
    (caiFuGroupedPartitionFactor presentation.partition
      coarse hcontains presentation.factor
      (Quotient.mk coarse removed))
    hanchor outside houtside
    ⟨removed, rfl⟩ retained hretained
    weight hweight


/-- A whole antipodal bad block on both sides retains a support
mismatch after deleting a third port inside it. -/
theorem caiFuWholeWholeDeleted_primitiveFactors_incompatible
    {K Port : Type} [Field K] [Fintype Port]
    {firstTable secondTable : (Port → Fin 2) → K}
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hgeometry : CaiFuPrimitivePartitionsCompatible
      firstP.partition secondP.partition)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hfirstRelated : firstP.partition.r survivor removed)
    (hsecondRelated : secondP.partition.r survivor removed)
    (hfirstWhole : CaiFuWholeFineBlock firstP.partition
      (caiFuCommonTwoPrimitivePartitions
        firstP.partition secondP.partition hgeometry)
      (caiFuCommonTwo_containsFirst
        firstP.partition secondP.partition hgeometry)
      (Quotient.mk
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        removed))
    (hsecondWhole : CaiFuWholeFineBlock secondP.partition
      (caiFuCommonTwoPrimitivePartitions
        firstP.partition secondP.partition hgeometry)
      (caiFuCommonTwo_containsSecond
        firstP.partition secondP.partition hgeometry)
      (Quotient.mk
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        removed))
    (alpha antipode outside : caiFuPartitionPorts
      (caiFuCommonTwoPrimitivePartitions
        firstP.partition secondP.partition hgeometry)
      (Quotient.mk
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        removed) → Fin 2)
    (hantipodal : ∀ port, alpha port ≠ antipode port)
    (hfirstSupport : ∀ bits,
      caiFuGroupedPartitionFactor firstP.partition
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        (caiFuCommonTwo_containsFirst
          firstP.partition secondP.partition hgeometry)
        firstP.factor
        (Quotient.mk
          (caiFuCommonTwoPrimitivePartitions
            firstP.partition secondP.partition hgeometry)
          removed) bits ≠ 0 →
      bits = alpha ∨ bits = antipode)
    (hsecondAnchor : CaiFuAntipodalTwoPointAnchor
      (caiFuGroupedPartitionFactor secondP.partition
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        (caiFuCommonTwo_containsSecond
          firstP.partition secondP.partition hgeometry)
        secondP.factor
        (Quotient.mk
          (caiFuCommonTwoPrimitivePartitions
            firstP.partition secondP.partition hgeometry)
          removed)))
    (hsecondOutside : caiFuGroupedPartitionFactor
      secondP.partition
      (caiFuCommonTwoPrimitivePartitions
        firstP.partition secondP.partition hgeometry)
      (caiFuCommonTwo_containsSecond
        firstP.partition secondP.partition hgeometry)
      secondP.factor
      (Quotient.mk
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        removed) outside ≠ 0)
    (same different : caiFuPartitionPorts
      (caiFuCommonTwoPrimitivePartitions
        firstP.partition secondP.partition hgeometry)
      (Quotient.mk
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        removed))
    (hsame : alpha same = outside same)
    (hdifferent : alpha different ≠ outside different)
    (hsameRemoved : same ≠ ⟨removed, rfl⟩)
    (hdifferentRemoved : different ≠ ⟨removed, rfl⟩)
    (weight : K) (hweight : weight ≠ 0) :
    ¬ CaiFuPrimitiveFactorPairCompatible
      (caiFuRestrictedPartition firstP.partition removed)
      (caiFuRestrictedPartition secondP.partition removed)
      (cai_fu_restricted_partitions_compatible
        firstP.partition secondP.partition hgeometry removed)
      (firstP.deletedFactor removed weight)
      (secondP.deletedFactor removed weight) := by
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
  have hcommonRelated : common.r survivor removed :=
    firstContains hfirstRelated
  let firstNew := caiFuRestrictedPartition firstP.partition removed
  let secondNew := caiFuRestrictedPartition secondP.partition removed
  let hgeometryNew := cai_fu_restricted_partitions_compatible
    firstP.partition secondP.partition hgeometry removed
  let commonNew := caiFuCommonTwoPrimitivePartitions
    firstNew secondNew hgeometryNew
  let newBlock : Quotient commonNew :=
    Quotient.mk commonNew ⟨survivor, hsurvivor⟩
  let newOutside : caiFuPartitionPorts commonNew newBlock → Fin 2 :=
    fun port => outside
      (caiFuDeletedSelectedCoarsePortToOld common
        removed survivor hsurvivor hcommonRelated port)
  let firstNewP := firstP.deletePort removed survivor
    hsurvivor hfirstRelated weight hweight
  have hfirstWholeNew : CaiFuWholeFineBlock firstNew commonNew
      (caiFuCommonTwo_containsFirst firstNew secondNew
        hgeometryNew) newBlock :=
    caiFuWholeFineBlock_restrict firstP.partition common
      firstContains removed survivor hsurvivor
      hfirstRelated hfirstWhole
  have hfirstZero :
      caiFuGroupedPartitionFactor firstNew commonNew
        (caiFuCommonTwo_containsFirst firstNew secondNew
          hgeometryNew)
        (firstP.deletedFactor removed weight)
        newBlock newOutside = 0 :=
    firstP.wholeDeletedGroupedFactor_outside_zero
      common firstContains removed survivor hsurvivor
      hfirstRelated hfirstWhole weight
      alpha antipode outside hantipodal hfirstSupport
      same different hsame hdifferent
      hsameRemoved hdifferentRemoved
  have hsecondValue :
      caiFuGroupedPartitionFactor secondNew commonNew
        (caiFuCommonTwo_containsSecond firstNew secondNew
          hgeometryNew)
        (secondP.deletedFactor removed weight)
        newBlock newOutside ≠ 0 :=
    secondP.wholeDeletedGroupedFactor_supported_nonzero
      common secondContains removed survivor hsurvivor
      hsecondRelated hsecondWhole weight hweight
      outside hsecondAnchor hsecondOutside
      same hsameRemoved
  have hsameDifferent : same ≠ different := by
    intro h
    exact hdifferent (by simpa [h] using hsame)
  let coarseSelected := caiFuRestrictedSelectedPortEquiv
    common removed newBlock
      (Quotient.sound hcommonRelated)
  have hnewPorts : ∃ first second :
      caiFuPartitionPorts commonNew newBlock,
      first ≠ second := by
    refine ⟨coarseSelected.symm ⟨same, hsameRemoved⟩,
      coarseSelected.symm ⟨different, hdifferentRemoved⟩,
      ?_⟩
    intro h
    have hselected := congrArg coarseSelected h
    have hsub :
        (⟨same, hsameRemoved⟩ :
          {port : caiFuPartitionPorts common
            (Quotient.mk common removed) //
              port ≠ ⟨removed, rfl⟩}) =
        ⟨different, hdifferentRemoved⟩ := by
      simpa only [coarseSelected.apply_symm_apply]
        using hselected
    exact hsameDifferent (congrArg Subtype.val hsub)
  have hanchorNew : CaiFuTwoPointAnchor
      (caiFuGroupedPartitionFactor firstNew commonNew
        (caiFuCommonTwo_containsFirst firstNew secondNew
          hgeometryNew)
        (firstP.deletedFactor removed weight)
        newBlock) :=
    caiFuWholeFineBlock_anchor_of_nontrivial
      firstNew commonNew
      (caiFuCommonTwo_containsFirst firstNew secondNew
        hgeometryNew)
      (firstP.deletedFactor removed weight)
      newBlock hfirstWholeNew hnewPorts
      (by
        intro block hports
        exact (firstNewP.nontrivial_anchor block
          hports).to_two_point_anchor)
  intro htype
  have hpair :=
    caiFuPrimitiveFactorPairCompatible_groupedSupport
      firstNew secondNew hgeometryNew
      (firstP.deletedFactor removed weight)
      (secondP.deletedFactor removed weight)
      htype newBlock
  exact (caiFuPairSupport_false_of_twoPoint_outside
    (caiFuGroupedPartitionFactor firstNew commonNew
      (caiFuCommonTwo_containsFirst firstNew secondNew
        hgeometryNew)
      (firstP.deletedFactor removed weight) newBlock)
    (caiFuGroupedPartitionFactor secondNew commonNew
      (caiFuCommonTwo_containsSecond firstNew secondNew
        hgeometryNew)
      (secondP.deletedFactor removed weight) newBlock)
    hanchorNew newOutside hfirstZero hsecondValue) hpair


/-- A third port deleted from two whole primitive blocks admits one
of three unary weights that preserves their incompatible nonzero
semantic types. The local certificate records the two surviving
physical witness ports. -/
theorem caiFuWholeWhole_threeWeight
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
    (hsecondRelated : secondP.partition.r survivor removed)
    (hfirstWhole : CaiFuWholeFineBlock firstP.partition
      (caiFuCommonTwoPrimitivePartitions
        firstP.partition secondP.partition hgeometry)
      (caiFuCommonTwo_containsFirst
        firstP.partition secondP.partition hgeometry)
      (Quotient.mk
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        removed))
    (hsecondWhole : CaiFuWholeFineBlock secondP.partition
      (caiFuCommonTwoPrimitivePartitions
        firstP.partition secondP.partition hgeometry)
      (caiFuCommonTwo_containsSecond
        firstP.partition secondP.partition hgeometry)
      (Quotient.mk
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        removed))
    (hwitness : ∃ alpha antipode outside :
      caiFuPartitionPorts
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        (Quotient.mk
          (caiFuCommonTwoPrimitivePartitions
            firstP.partition secondP.partition hgeometry)
          removed) → Fin 2,
      (∀ port, alpha port ≠ antipode port) ∧
      (∀ bits,
        caiFuGroupedPartitionFactor firstP.partition
          (caiFuCommonTwoPrimitivePartitions
            firstP.partition secondP.partition hgeometry)
          (caiFuCommonTwo_containsFirst
            firstP.partition secondP.partition hgeometry)
          firstP.factor
          (Quotient.mk
            (caiFuCommonTwoPrimitivePartitions
              firstP.partition secondP.partition hgeometry)
            removed) bits ≠ 0 →
        bits = alpha ∨ bits = antipode) ∧
      CaiFuAntipodalTwoPointAnchor
        (caiFuGroupedPartitionFactor secondP.partition
          (caiFuCommonTwoPrimitivePartitions
            firstP.partition secondP.partition hgeometry)
          (caiFuCommonTwo_containsSecond
            firstP.partition secondP.partition hgeometry)
          secondP.factor
          (Quotient.mk
            (caiFuCommonTwoPrimitivePartitions
              firstP.partition secondP.partition hgeometry)
            removed)) ∧
      caiFuGroupedPartitionFactor secondP.partition
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        (caiFuCommonTwo_containsSecond
          firstP.partition secondP.partition hgeometry)
        secondP.factor
        (Quotient.mk
          (caiFuCommonTwoPrimitivePartitions
            firstP.partition secondP.partition hgeometry)
          removed) outside ≠ 0 ∧
      ∃ same different : caiFuPartitionPorts
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        (Quotient.mk
          (caiFuCommonTwoPrimitivePartitions
            firstP.partition secondP.partition hgeometry)
          removed),
        alpha same = outside same ∧
        alpha different ≠ outside different ∧
        same ≠ ⟨removed, rfl⟩ ∧
        different ≠ ⟨removed, rfl⟩)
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
  obtain ⟨alpha, antipode, outside, hantipodal,
    hfirstSupport, hsecondAnchor, hsecondOutside,
    same, different, hsame, hdifferent,
    hsameRemoved, hdifferentRemoved⟩ := hwitness
  exact caiFuThreeWeight_nontrivialPair_of_factors
    firstP secondP hfirstNonzero hsecondNonzero
    hgeometry removed survivor hsurvivor hfirstRelated
    (fun weight hweight =>
      caiFuWholeWholeDeleted_primitiveFactors_incompatible
        firstP secondP hgeometry removed survivor
        hsurvivor hfirstRelated hsecondRelated
        hfirstWhole hsecondWhole
        alpha antipode outside
        hantipodal hfirstSupport hsecondAnchor
        hsecondOutside same different
        hsame hdifferent hsameRemoved hdifferentRemoved
        weight hweight)
    first second third hfirstSecond hfirstThird
    hsecondThird

end SymPlGH.Bridge
