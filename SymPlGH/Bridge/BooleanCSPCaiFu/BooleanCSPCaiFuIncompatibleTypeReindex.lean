module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuGroupedFactorReindex
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBadBlockPairSupportExtraction

/-!
# Incompatible primitive type under port renaming

The incompatible-type branch of Cai–Fu's induction must survive a
canonical equivalence between two finite types of retained ports.
An incompatible common-block support certificate transports across
this equivalence because regrouped factor values are invariant.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

/-- Reindexing both nonzero primitive tables along a physical port
bijection preserves failure of Cai–Fu compatible type. -/
theorem CaiFuCompatibleType.failure_reindex
    {K Old New : Type} [Field K]
    [Fintype Old] [Fintype New]
    (portEquiv : New ≃ Old)
    {firstTable secondTable : (Old → Fin 2) → K}
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hfirstNonzero : ∃ bits, firstTable bits ≠ 0)
    (hsecondNonzero : ∃ bits, secondTable bits ≠ 0)
    (hfailure : ¬ CaiFuCompatibleType
      firstTable secondTable) :
    ¬ CaiFuCompatibleType
      (fun bits : New → Fin 2 =>
        firstTable (fun port => bits
          (portEquiv.symm port)))
      (fun bits : New → Fin 2 =>
        secondTable (fun port => bits
          (portEquiv.symm port))) := by
  classical
  let reindexedFirst : (New → Fin 2) → K :=
    fun bits => firstTable
      (fun port => bits (portEquiv.symm port))
  let reindexedSecond : (New → Fin 2) → K :=
    fun bits => secondTable
      (fun port => bits (portEquiv.symm port))
  let firstNewP := firstP.reindex portEquiv
  let secondNewP := secondP.reindex portEquiv
  have hfirstNewNonzero : ∃ bits,
      reindexedFirst bits ≠ 0 := by
    obtain ⟨bits, hbits⟩ := hfirstNonzero
    refine ⟨fun port => bits (portEquiv port), ?_⟩
    simpa [reindexedFirst] using hbits
  have hsecondNewNonzero : ∃ bits,
      reindexedSecond bits ≠ 0 := by
    obtain ⟨bits, hbits⟩ := hsecondNonzero
    refine ⟨fun port => bits (portEquiv port), ?_⟩
    simpa [reindexedSecond] using hbits
  intro hnewCompatible
  obtain ⟨hnewGeometry, hnewType⟩ :=
    CaiFuCompatibleType.on_presentations
      reindexedFirst reindexedSecond
      hfirstNewNonzero hsecondNewNonzero
      hnewCompatible firstNewP secondNewP
  have holdGeometry : CaiFuPrimitivePartitionsCompatible
      firstP.partition secondP.partition :=
    (caiFuPrimitivePartitionsCompatible_reindex_iff
      portEquiv firstP.partition
      secondP.partition).mp hnewGeometry
  obtain ⟨badBlock, _, hnoOldPair⟩ :=
    CaiFuCompatibleType.failure_groupedPairSupport
      firstP secondP hfirstNonzero hsecondNonzero
      holdGeometry hfailure
  let oldCommon := caiFuCommonTwoPrimitivePartitions
    firstP.partition secondP.partition holdGeometry
  let newBlock :=
    (caiFuReindexBlockEquiv portEquiv oldCommon).symm
      badBlock
  have hnewPair : CaiFuPairSupport
      (caiFuGroupedPartitionFactor
        (caiFuReindexPartition portEquiv
          firstP.partition)
        (caiFuReindexPartition portEquiv oldCommon)
        (fun h => caiFuCommonTwo_containsFirst
          firstP.partition secondP.partition
          holdGeometry h)
        (caiFuReindexedPartitionFactor portEquiv
          firstP.partition firstP.factor) newBlock)
      (caiFuGroupedPartitionFactor
        (caiFuReindexPartition portEquiv
          secondP.partition)
        (caiFuReindexPartition portEquiv oldCommon)
        (fun h => caiFuCommonTwo_containsSecond
          firstP.partition secondP.partition
          holdGeometry h)
        (caiFuReindexedPartitionFactor portEquiv
          secondP.partition secondP.factor) newBlock) := by
    have hcommon :
        caiFuCommonTwoPrimitivePartitions
          firstNewP.partition secondNewP.partition
          hnewGeometry =
        caiFuReindexPartition portEquiv oldCommon := by
      exact caiFuCommonTwo_reindex_eq_comap
        portEquiv firstP.partition secondP.partition
          holdGeometry
    have hpairActual :
        ∀ block : Quotient
            (caiFuCommonTwoPrimitivePartitions
              firstNewP.partition secondNewP.partition
                hnewGeometry),
          CaiFuPairSupport
            (caiFuGroupedPartitionFactor
              firstNewP.partition
              (caiFuCommonTwoPrimitivePartitions
                firstNewP.partition secondNewP.partition
                  hnewGeometry)
              (caiFuCommonTwo_containsFirst
                firstNewP.partition secondNewP.partition
                  hnewGeometry)
              firstNewP.factor block)
            (caiFuGroupedPartitionFactor
              secondNewP.partition
              (caiFuCommonTwoPrimitivePartitions
                firstNewP.partition secondNewP.partition
                  hnewGeometry)
              (caiFuCommonTwo_containsSecond
                firstNewP.partition secondNewP.partition
                  hnewGeometry)
              secondNewP.factor block) := by
      intro block
      exact caiFuPrimitiveFactorPairCompatible_groupedSupport
        firstNewP.partition secondNewP.partition
        hnewGeometry firstNewP.factor secondNewP.factor
        hnewType block
    cases hcommon
    exact hpairActual newBlock
  exact hnoOldPair
    (caiFuReindexedGroupedPairSupport_to_original
      portEquiv firstP.partition secondP.partition
      oldCommon
      (caiFuCommonTwo_containsFirst
        firstP.partition secondP.partition holdGeometry)
      (caiFuCommonTwo_containsSecond
        firstP.partition secondP.partition holdGeometry)
      firstP.factor secondP.factor badBlock hnewPair)

end SymPlGH.Bridge
