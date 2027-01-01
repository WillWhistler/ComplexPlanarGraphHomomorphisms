module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuWholeDeletedGroupedFactor

/-!
# Whole-block versus singleton-factor mismatch after deletion

This is Cai–Fu Theorem 3.5's remaining compatible-geometry,
incompatible-support case at the primitive-factor level. A whole
antipodal block has zero value at a projected outside assignment,
while the grouped singleton factors retain a nonzero value there.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Deleting a third port from a whole antipodal block versus a
discrete collection of primitive unaries preserves their
incompatible primitive factor types. -/
theorem caiFuWholeDiscreteDeleted_primitiveFactors_incompatible
    {K Port : Type} [Field K] [Fintype Port]
    {firstTable secondTable : (Port → Fin 2) → K}
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hgeometry : CaiFuPrimitivePartitionsCompatible
      firstP.partition secondP.partition)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hfirstRelated : firstP.partition.r survivor removed)
    (hwhole : CaiFuWholeFineBlock firstP.partition
      (caiFuCommonTwoPrimitivePartitions
        firstP.partition secondP.partition hgeometry)
      (caiFuCommonTwo_containsFirst
        firstP.partition secondP.partition hgeometry)
      (Quotient.mk
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        removed))
    (hdiscrete : ∀ first second : Port,
      Quotient.mk
          (caiFuCommonTwoPrimitivePartitions
            firstP.partition secondP.partition hgeometry)
          first =
        Quotient.mk
          (caiFuCommonTwoPrimitivePartitions
            firstP.partition secondP.partition hgeometry)
          removed →
      secondP.partition.r first second → first = second)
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
    (hsecondOutside :
      caiFuGroupedPartitionFactor secondP.partition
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
  have hwholeNew : CaiFuWholeFineBlock firstNew commonNew
      (caiFuCommonTwo_containsFirst firstNew secondNew
        hgeometryNew) newBlock :=
    caiFuWholeFineBlock_restrict firstP.partition common
      firstContains removed survivor hsurvivor
      hfirstRelated hwhole
  have hfirstZero :
      caiFuGroupedPartitionFactor firstNew commonNew
        (caiFuCommonTwo_containsFirst firstNew secondNew
          hgeometryNew)
        (firstP.deletedFactor removed weight)
        newBlock newOutside = 0 :=
    firstP.wholeDeletedGroupedFactor_outside_zero
      common firstContains removed survivor hsurvivor
      hfirstRelated hwhole weight alpha antipode outside
      hantipodal hfirstSupport same different hsame
      hdifferent hsameRemoved hdifferentRemoved
  have hsecondNonzero :
      caiFuGroupedPartitionFactor secondNew commonNew
        (caiFuCommonTwo_containsSecond firstNew secondNew
          hgeometryNew)
        (secondP.deletedFactor removed weight)
        newBlock newOutside ≠ 0 :=
    secondP.discreteDeletedGroupedFactor_nonzero
      common secondContains removed survivor hsurvivor
      hcommonRelated hdiscrete weight outside hsecondOutside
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
  have hanchor : CaiFuTwoPointAnchor
      (caiFuGroupedPartitionFactor firstNew commonNew
        (caiFuCommonTwo_containsFirst firstNew secondNew
          hgeometryNew)
        (firstP.deletedFactor removed weight) newBlock) :=
    caiFuWholeFineBlock_anchor_of_nontrivial
      firstNew commonNew
      (caiFuCommonTwo_containsFirst firstNew secondNew
        hgeometryNew)
      (firstP.deletedFactor removed weight)
      newBlock hwholeNew hnewPorts
      (by
        intro block hports
        exact (firstNewP.nontrivial_anchor block
          hports).to_two_point_anchor)
  intro htype
  have hsupportNew :=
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
    hanchor newOutside hfirstZero hsecondNonzero)
    hsupportNew

end SymPlGH.Bridge
