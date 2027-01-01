module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuInsideBadBlockAssembly

/-!
# Second-whole support mismatch against a first whole block

This is the remaining orientation of the whole/whole inside-block
deletion case. The second side vanishes at a projected outside point;
the first whole side survives there under a nonzero unary weight.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- The reversed whole-versus-singletons bad block remains
incompatible after deleting a third port from its whole side. -/
theorem caiFuSecondWholeWholeDeleted_primitiveFactors_incompatible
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
    (hwhole : CaiFuWholeFineBlock secondP.partition
      (caiFuCommonTwoPrimitivePartitions
        firstP.partition secondP.partition hgeometry)
      (caiFuCommonTwo_containsSecond
        firstP.partition secondP.partition hgeometry)
      (Quotient.mk
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        removed))
    (hfirstAnchor : CaiFuAntipodalTwoPointAnchor
      (caiFuGroupedPartitionFactor firstP.partition
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        (caiFuCommonTwo_containsFirst
          firstP.partition secondP.partition hgeometry)
        firstP.factor
        (Quotient.mk
          (caiFuCommonTwoPrimitivePartitions
            firstP.partition secondP.partition hgeometry)
          removed)))
    (alpha antipode outside : caiFuPartitionPorts
      (caiFuCommonTwoPrimitivePartitions
        firstP.partition secondP.partition hgeometry)
      (Quotient.mk
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        removed) → Fin 2)
    (hantipodal : ∀ port, alpha port ≠ antipode port)
    (hsecondSupport : ∀ bits,
      caiFuGroupedPartitionFactor secondP.partition
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        (caiFuCommonTwo_containsSecond
          firstP.partition secondP.partition hgeometry)
        secondP.factor
        (Quotient.mk
          (caiFuCommonTwoPrimitivePartitions
            firstP.partition secondP.partition hgeometry)
          removed) bits ≠ 0 →
      bits = alpha ∨ bits = antipode)
    (hfirstOutside :
      caiFuGroupedPartitionFactor firstP.partition
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        (caiFuCommonTwo_containsFirst
          firstP.partition secondP.partition hgeometry)
        firstP.factor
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
    secondContains hsecondRelated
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
  let secondNewP := secondP.deletePort removed survivor
    hsurvivor hsecondRelated weight hweight
  have hsecondWholeNew : CaiFuWholeFineBlock secondNew commonNew
      (caiFuCommonTwo_containsSecond firstNew secondNew
        hgeometryNew) newBlock :=
    caiFuWholeFineBlock_restrict secondP.partition common
      secondContains removed survivor hsurvivor
      hsecondRelated hwhole
  have hsecondZero :
      caiFuGroupedPartitionFactor secondNew commonNew
        (caiFuCommonTwo_containsSecond firstNew secondNew
          hgeometryNew)
        (secondP.deletedFactor removed weight)
        newBlock newOutside = 0 :=
    secondP.wholeDeletedGroupedFactor_outside_zero
      common secondContains removed survivor hsurvivor
      hsecondRelated hwhole weight
      alpha antipode outside hantipodal hsecondSupport
      same different hsame hdifferent
      hsameRemoved hdifferentRemoved
  have hfirstValue :
      caiFuGroupedPartitionFactor firstNew commonNew
        (caiFuCommonTwo_containsFirst firstNew secondNew
          hgeometryNew)
        (firstP.deletedFactor removed weight)
        newBlock newOutside ≠ 0 :=
    firstP.wholeDeletedGroupedFactor_supported_nonzero
      common firstContains removed survivor hsurvivor
      hfirstRelated hfirstWhole weight hweight
      outside hfirstAnchor hfirstOutside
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
      (caiFuGroupedPartitionFactor secondNew commonNew
        (caiFuCommonTwo_containsSecond firstNew secondNew
          hgeometryNew)
        (secondP.deletedFactor removed weight)
        newBlock) :=
    caiFuWholeFineBlock_anchor_of_nontrivial
      secondNew commonNew
      (caiFuCommonTwo_containsSecond firstNew secondNew
        hgeometryNew)
      (secondP.deletedFactor removed weight)
      newBlock hsecondWholeNew hnewPorts
      (by
        intro block hports
        exact (secondNewP.nontrivial_anchor block
          hports).to_two_point_anchor)
  intro htype
  have hpair :=
    caiFuPrimitiveFactorPairCompatible_groupedSupport
      firstNew secondNew hgeometryNew
      (firstP.deletedFactor removed weight)
      (secondP.deletedFactor removed weight)
      htype newBlock
  exact (caiFuPairSupport_false_of_twoPoint_outside
    (caiFuGroupedPartitionFactor secondNew commonNew
      (caiFuCommonTwo_containsSecond firstNew secondNew
        hgeometryNew)
      (secondP.deletedFactor removed weight) newBlock)
    (caiFuGroupedPartitionFactor firstNew commonNew
      (caiFuCommonTwo_containsFirst firstNew secondNew
        hgeometryNew)
      (firstP.deletedFactor removed weight) newBlock)
    hanchorNew newOutside hsecondZero hfirstValue)
    hpair.symm


end SymPlGH.Bridge
