module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPairSupportOutsideExtraction

/-!
# From grouped support back to a whole primitive factor

The regrouped table of a whole primitive block is its local factor
under a physical-port equivalence. Any two-point support envelope
of the grouped table therefore satisfies the whole-factor clause
of Cai–Fu Definition 2.24.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- On a whole coarse block, grouped two-point support gives the
fine primitive factor's exact whole-block compatibility clause. -/
theorem caiFuFineFactorPairCompatible_whole_of_groupedSupport
    {K Port : Type} [Field K] [Fintype Port]
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (factor : (block : Quotient fine) →
      (caiFuPartitionPorts fine block → Fin 2) → K)
    (coarseBlock : Quotient coarse)
    (hwhole : CaiFuWholeFineBlock fine coarse
      hcontains coarseBlock)
    (alpha beta : caiFuPartitionPorts coarse
      coarseBlock → Fin 2)
    (hsupport : ∀ bits,
      caiFuGroupedPartitionFactor fine coarse hcontains
        factor coarseBlock bits ≠ 0 →
      bits = alpha ∨ bits = beta) :
    CaiFuFineFactorPairCompatible fine coarse hcontains
      factor coarseBlock alpha beta := by
  classical
  obtain ⟨wholeBlock, hmap, hunique⟩ := hwhole
  right
  refine ⟨wholeBlock, hmap, hunique, ?_⟩
  intro fineBits hvalue
  let equiv := caiFuWholeFinePortEquiv fine coarse hcontains
    coarseBlock wholeBlock hmap hunique
  let coarseBits : caiFuPartitionPorts coarse
      coarseBlock → Fin 2 := fun port => fineBits (equiv.symm port)
  have hgrouped :
      caiFuGroupedPartitionFactor fine coarse hcontains
        factor coarseBlock coarseBits =
      factor wholeBlock fineBits := by
    rw [caiFuGroupedPartitionFactor_eq_comp_wholePortEquiv
      fine coarse hcontains factor coarseBlock wholeBlock
      hmap hunique]
    congr 1
  have hnonzero : caiFuGroupedPartitionFactor fine coarse
      hcontains factor coarseBlock coarseBits ≠ 0 := by
    rw [hgrouped]
    exact hvalue
  rcases hsupport coarseBits hnonzero with hfirst | hsecond
  · left
    funext port
    have h := congrFun hfirst (equiv port)
    change fineBits (equiv.symm (equiv port)) =
      alpha (equiv port) at h
    rw [equiv.symm_apply_apply] at h
    exact h
  · right
    funext port
    have h := congrFun hsecond (equiv port)
    change fineBits (equiv.symm (equiv port)) =
      beta (equiv port) at h
    rw [equiv.symm_apply_apply] at h
    exact h

/-- Any shared two-point support envelope of an anchored antipodal
factor is itself an antipodal pair. -/
theorem caiFuPairSupport_antipodalEnvelope_of_anchor
    {K Port : Type} [Zero K]
    (first second : (Port → Fin 2) → K)
    (hanchor : CaiFuAntipodalTwoPointAnchor first)
    (hpair : CaiFuPairSupport first second) :
    ∃ alpha beta : Port → Fin 2,
      (∀ port, alpha port ≠ beta port) ∧
      (∀ bits, first bits ≠ 0 →
        bits = alpha ∨ bits = beta) ∧
      (∀ bits, second bits ≠ 0 →
        bits = alpha ∨ bits = beta) := by
  obtain ⟨firstAlpha, firstBeta, hantipodal,
    hdistinct, hfirstAlpha, hfirstBeta, _⟩ := hanchor
  obtain ⟨alpha, beta, hfirstSupport,
    hsecondSupport⟩ := hpair
  have hα := hfirstSupport firstAlpha hfirstAlpha
  have hβ := hfirstSupport firstBeta hfirstBeta
  have hpairAntipodal : ∀ port,
      alpha port ≠ beta port := by
    intro port
    rcases hα with hαγ | hαδ
    · rcases hβ with hβγ | hβδ
      · exact False.elim
          (hdistinct (hαγ.trans hβγ.symm))
      · simpa [← hαγ, ← hβδ] using
          hantipodal port
    · rcases hβ with hβγ | hβδ
      · simpa [← hβγ, ← hαδ] using
          (Ne.symm (hantipodal port))
      · exact False.elim
          (hdistinct (hαδ.trans hβδ.symm))
  exact ⟨alpha, beta, hpairAntipodal,
    hfirstSupport, hsecondSupport⟩

/-- On a bad common block that is whole in both primitive
partitions, the grouped factors cannot admit any shared support
pair. The first antipodal anchor ensures every candidate pair has
the polarity required by Definition 2.24. -/
theorem caiFuIncompatibleCommonBlock_bothWhole_noPairSupport
    {K Port : Type} [Field K] [Fintype Port]
    (first second : Setoid Port)
    (hgeometry : CaiFuPrimitivePartitionsCompatible
      first second)
    (firstFactor : (block : Quotient first) →
      (caiFuPartitionPorts first block → Fin 2) → K)
    (secondFactor : (block : Quotient second) →
      (caiFuPartitionPorts second block → Fin 2) → K)
    (block : Quotient
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry))
    (hbad : CaiFuIncompatibleCommonBlock first second
      hgeometry firstFactor secondFactor block)
    (hfirstWhole : CaiFuWholeFineBlock first
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry)
      (caiFuCommonTwo_containsFirst
        first second hgeometry) block)
    (hsecondWhole : CaiFuWholeFineBlock second
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry)
      (caiFuCommonTwo_containsSecond
        first second hgeometry) block)
    (hfirstAnchor : CaiFuAntipodalTwoPointAnchor
      (caiFuGroupedPartitionFactor first
        (caiFuCommonTwoPrimitivePartitions
          first second hgeometry)
        (caiFuCommonTwo_containsFirst
          first second hgeometry)
        firstFactor block)) :
    ¬ CaiFuPairSupport
      (caiFuGroupedPartitionFactor first
        (caiFuCommonTwoPrimitivePartitions
          first second hgeometry)
        (caiFuCommonTwo_containsFirst
          first second hgeometry)
        firstFactor block)
      (caiFuGroupedPartitionFactor second
        (caiFuCommonTwoPrimitivePartitions
          first second hgeometry)
        (caiFuCommonTwo_containsSecond
          first second hgeometry)
        secondFactor block) := by
  intro hpair
  obtain ⟨alpha, beta, hantipodal,
    hfirstSupport, hsecondSupport⟩ :=
    caiFuPairSupport_antipodalEnvelope_of_anchor
      (caiFuGroupedPartitionFactor first
        (caiFuCommonTwoPrimitivePartitions
          first second hgeometry)
        (caiFuCommonTwo_containsFirst
          first second hgeometry)
        firstFactor block)
      (caiFuGroupedPartitionFactor second
        (caiFuCommonTwoPrimitivePartitions
          first second hgeometry)
        (caiFuCommonTwo_containsSecond
          first second hgeometry)
        secondFactor block)
      hfirstAnchor hpair
  apply hbad.2
  refine ⟨alpha, beta, hantipodal, ?_, ?_⟩
  · exact caiFuFineFactorPairCompatible_whole_of_groupedSupport
      first
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry)
      (caiFuCommonTwo_containsFirst
        first second hgeometry)
      firstFactor block hfirstWhole alpha beta
      hfirstSupport
  · exact caiFuFineFactorPairCompatible_whole_of_groupedSupport
      second
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry)
      (caiFuCommonTwo_containsSecond
        first second hgeometry)
      secondFactor block hsecondWhole alpha beta
      hsecondSupport

/-- For actual primitive presentations, a bad block whole on both
sides has no shared grouped support pair; the required anchor comes
from the first presentation's nontrivial primitive block. -/
theorem CaiFuIncompatibleCommonBlock.bothWhole_noPairSupport
    {K Port : Type} [Field K] [Fintype Port]
    {firstTable secondTable : (Port → Fin 2) → K}
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hgeometry : CaiFuPrimitivePartitionsCompatible
      firstP.partition secondP.partition)
    (block : Quotient
      (caiFuCommonTwoPrimitivePartitions
        firstP.partition secondP.partition hgeometry))
    (hbad : CaiFuIncompatibleCommonBlock
      firstP.partition secondP.partition hgeometry
      firstP.factor secondP.factor block)
    (hfirstWhole : CaiFuWholeFineBlock firstP.partition
      (caiFuCommonTwoPrimitivePartitions
        firstP.partition secondP.partition hgeometry)
      (caiFuCommonTwo_containsFirst
        firstP.partition secondP.partition hgeometry) block)
    (hsecondWhole : CaiFuWholeFineBlock secondP.partition
      (caiFuCommonTwoPrimitivePartitions
        firstP.partition secondP.partition hgeometry)
      (caiFuCommonTwo_containsSecond
        firstP.partition secondP.partition hgeometry) block) :
    ¬ CaiFuPairSupport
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
        secondP.factor block) := by
  have hanchor : CaiFuAntipodalTwoPointAnchor
      (caiFuGroupedPartitionFactor firstP.partition
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        (caiFuCommonTwo_containsFirst
          firstP.partition secondP.partition hgeometry)
        firstP.factor block) :=
    caiFuWholeFineBlock_antipodalAnchor_of_nontrivial
      firstP.partition
      (caiFuCommonTwoPrimitivePartitions
        firstP.partition secondP.partition hgeometry)
      (caiFuCommonTwo_containsFirst
        firstP.partition secondP.partition hgeometry)
      firstP.factor block hfirstWhole hbad.1
      firstP.nontrivial_anchor
  exact caiFuIncompatibleCommonBlock_bothWhole_noPairSupport
    firstP.partition secondP.partition hgeometry
    firstP.factor secondP.factor block hbad
    hfirstWhole hsecondWhole hanchor

end SymPlGH.Bridge
