module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOtherBlockGroupedFactor

/-!
# Incompatible support survives deletion in another common block

An exact grouped-factor reindexing transports a support pair on the
restricted block back to the original block.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- A bad common block keeps its support mismatch when a physical
port in another common block is deleted. -/
theorem caiFuOtherBlockDeleted_primitiveFactors_incompatible
    {K Port : Type} [Field K] [Fintype Port]
    {firstTable secondTable : (Port → Fin 2) → K}
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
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
    (weight : K) :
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
  let firstNew := caiFuRestrictedPartition firstP.partition removed
  let secondNew := caiFuRestrictedPartition secondP.partition removed
  let commonNew := caiFuRestrictedPartition common removed
  let hanchor := caiFuOtherCoarseBlock_anchor_ne_removed
    common removed anchor hother
  let oldBlock : Quotient common := Quotient.mk common anchor
  let newBlock : Quotient commonNew :=
    Quotient.mk commonNew ⟨anchor, hanchor⟩
  have hcoarseOther : caiFuRestrictedQuotientMap common
      removed newBlock ≠ Quotient.mk common removed := by
    change Quotient.mk common anchor ≠
      Quotient.mk common removed
    exact hother
  let coarseEquiv := caiFuRestrictedOtherBlockPortEquiv
    common removed newBlock hcoarseOther
  have hcoarseRoundtrip
      (oldPort : caiFuPartitionPorts common oldBlock) :
      coarseEquiv
        ((caiFuRestrictedOtherBlockPortEquiv common removed
          (Quotient.mk
            (caiFuRestrictedPartition common removed)
            ⟨anchor, caiFuOtherCoarseBlock_anchor_ne_removed
              common removed anchor hother⟩)
          (by simpa only [caiFuRestrictedQuotientMap_mk]
            using hother)).symm oldPort) = oldPort := by
    change coarseEquiv (coarseEquiv.symm oldPort) = oldPort
    exact coarseEquiv.apply_symm_apply oldPort
  intro htype
  have hpairNew :=
    caiFuPrimitiveFactorPairCompatible_groupedSupport
      firstNew secondNew
      (cai_fu_restricted_partitions_compatible
        firstP.partition secondP.partition hgeometry removed)
      (firstP.deletedFactor removed weight)
      (secondP.deletedFactor removed weight)
      htype newBlock
  have hfirst : ∀ oldBits : caiFuPartitionPorts common
      oldBlock → Fin 2,
      caiFuGroupedPartitionFactor firstP.partition common
        firstContains firstP.factor oldBlock oldBits =
      caiFuGroupedPartitionFactor firstNew commonNew
        (fun {_ _} h => firstContains h)
        (firstP.deletedFactor removed weight) newBlock
        (fun port => oldBits (coarseEquiv port)) := by
    intro oldBits
    have hvalue := firstP.otherDeletedGroupedFactor_value
      common firstContains removed anchor hother weight
      (fun port => oldBits (coarseEquiv port))
    simpa only [hcoarseRoundtrip] using hvalue.symm
  have hsecond : ∀ oldBits : caiFuPartitionPorts common
      oldBlock → Fin 2,
      caiFuGroupedPartitionFactor secondP.partition common
        secondContains secondP.factor oldBlock oldBits =
      caiFuGroupedPartitionFactor secondNew commonNew
        (fun {_ _} h => secondContains h)
        (secondP.deletedFactor removed weight) newBlock
        (fun port => oldBits (coarseEquiv port)) := by
    intro oldBits
    have hvalue := secondP.otherDeletedGroupedFactor_value
      common secondContains removed anchor hother weight
      (fun port => oldBits (coarseEquiv port))
    simpa only [hcoarseRoundtrip] using hvalue.symm
  have hpairOld := CaiFuPairSupport.transport_equiv
    coarseEquiv
    (caiFuGroupedPartitionFactor firstNew commonNew
      (fun {_ _} h => firstContains h)
      (firstP.deletedFactor removed weight) newBlock)
    (caiFuGroupedPartitionFactor secondNew commonNew
      (fun {_ _} h => secondContains h)
      (secondP.deletedFactor removed weight) newBlock)
    (caiFuGroupedPartitionFactor firstP.partition common
      firstContains firstP.factor oldBlock)
    (caiFuGroupedPartitionFactor secondP.partition common
      secondContains secondP.factor oldBlock)
    hfirst hsecond hpairNew
  exact hnoPair hpairOld

end SymPlGH.Bridge
