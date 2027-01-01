module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDiscreteFactorSupportConverse

/-!
# Bad primitive blocks force grouped support failure

With nonzero source tables, a bad common primitive block cannot
admit a shared two-point support envelope. The whole-factor
support converse handles the whole side; the Cartesian-support
pinning theorem handles a discrete singleton side.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- A bad block whole on the first side and discrete on the second
has no shared grouped support pair when the second whole table is
nonzero. -/
theorem CaiFuIncompatibleCommonBlock.wholeDiscrete_noPairSupport
    {K Port : Type} [Field K] [Fintype Port]
    {firstTable secondTable : (Port → Fin 2) → K}
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hsecondNonzero : ∃ bits, secondTable bits ≠ 0)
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
    (hsecondDiscrete : CaiFuDiscreteOnBlock secondP.partition
      (caiFuCommonTwoPrimitivePartitions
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
  have hfirstAnchor : CaiFuAntipodalTwoPointAnchor
      (caiFuGroupedPartitionFactor firstP.partition
        common firstContains firstP.factor block) :=
    caiFuWholeFineBlock_antipodalAnchor_of_nontrivial
      firstP.partition common firstContains
      firstP.factor block hfirstWhole hbad.1
      firstP.nontrivial_anchor
  have hsecondValue := secondP.groupedFactor_nonzero
    common secondContains hsecondNonzero block
  intro hpair
  obtain ⟨alpha, beta, hantipodal,
    hfirstSupport, hsecondSupport⟩ :=
    caiFuPairSupport_antipodalEnvelope_of_anchor
      (caiFuGroupedPartitionFactor firstP.partition
        common firstContains firstP.factor block)
      (caiFuGroupedPartitionFactor secondP.partition
        common secondContains secondP.factor block)
      hfirstAnchor hpair
  apply hbad.2
  refine ⟨alpha, beta, hantipodal, ?_, ?_⟩
  · exact caiFuFineFactorPairCompatible_whole_of_groupedSupport
      firstP.partition common firstContains firstP.factor
      block hfirstWhole alpha beta hfirstSupport
  · exact caiFuFineFactorPairCompatible_discrete_of_groupedSupport
      secondP.partition common secondContains
      secondP.factor block hsecondDiscrete hbad.1
      alpha beta hantipodal hsecondSupport hsecondValue

/-- The symmetric bad-block shape, discrete on the first side and
whole on the second, also forbids shared grouped support. -/
theorem CaiFuIncompatibleCommonBlock.discreteWhole_noPairSupport
    {K Port : Type} [Field K] [Fintype Port]
    {firstTable secondTable : (Port → Fin 2) → K}
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hfirstNonzero : ∃ bits, firstTable bits ≠ 0)
    (hgeometry : CaiFuPrimitivePartitionsCompatible
      firstP.partition secondP.partition)
    (block : Quotient
      (caiFuCommonTwoPrimitivePartitions
        firstP.partition secondP.partition hgeometry))
    (hbad : CaiFuIncompatibleCommonBlock
      firstP.partition secondP.partition hgeometry
      firstP.factor secondP.factor block)
    (hfirstDiscrete : CaiFuDiscreteOnBlock firstP.partition
      (caiFuCommonTwoPrimitivePartitions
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
  have hsecondAnchor : CaiFuAntipodalTwoPointAnchor
      (caiFuGroupedPartitionFactor secondP.partition
        common secondContains secondP.factor block) :=
    caiFuWholeFineBlock_antipodalAnchor_of_nontrivial
      secondP.partition common secondContains
      secondP.factor block hsecondWhole hbad.1
      secondP.nontrivial_anchor
  have hfirstValue := firstP.groupedFactor_nonzero
    common firstContains hfirstNonzero block
  intro hpair
  obtain ⟨alpha, beta, hantipodal,
    hsecondSupport, hfirstSupport⟩ :=
    caiFuPairSupport_antipodalEnvelope_of_anchor
      (caiFuGroupedPartitionFactor secondP.partition
        common secondContains secondP.factor block)
      (caiFuGroupedPartitionFactor firstP.partition
        common firstContains firstP.factor block)
      hsecondAnchor hpair.symm
  apply hbad.2
  refine ⟨alpha, beta, hantipodal, ?_, ?_⟩
  · exact caiFuFineFactorPairCompatible_discrete_of_groupedSupport
      firstP.partition common firstContains
      firstP.factor block hfirstDiscrete hbad.1
      alpha beta hantipodal hfirstSupport hfirstValue
  · exact caiFuFineFactorPairCompatible_whole_of_groupedSupport
      secondP.partition common secondContains secondP.factor
      block hsecondWhole alpha beta hsecondSupport

/-- For two nonzero primitive tables with compatible partition
geometry, presentation-independent type incompatibility yields a
nontrivial common block whose grouped factors have no shared
two-point support envelope. -/
theorem CaiFuCompatibleType.failure_groupedPairSupport
    {K Port : Type} [Field K] [Fintype Port]
    {firstTable secondTable : (Port → Fin 2) → K}
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hfirstNonzero : ∃ bits, firstTable bits ≠ 0)
    (hsecondNonzero : ∃ bits, secondTable bits ≠ 0)
    (hgeometry : CaiFuPrimitivePartitionsCompatible
      firstP.partition secondP.partition)
    (hfailure : ¬ CaiFuCompatibleType
      firstTable secondTable) :
    ∃ block : Quotient
      (caiFuCommonTwoPrimitivePartitions
        firstP.partition secondP.partition hgeometry),
      CaiFuIncompatibleCommonBlock
        firstP.partition secondP.partition hgeometry
        firstP.factor secondP.factor block ∧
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
  obtain ⟨block, hbad, hshape⟩ :=
    CaiFuCompatibleType.failure_commonBlockShape
      firstP secondP hgeometry hfailure
  refine ⟨block, hbad, ?_⟩
  rcases hshape with
    ⟨hfirstWhole, hsecondWhole⟩ |
    ⟨hfirstWhole, hsecondDiscrete⟩ |
    ⟨hfirstDiscrete, hsecondWhole⟩
  · exact hbad.bothWhole_noPairSupport
      firstP secondP hgeometry block
      hfirstWhole hsecondWhole
  · exact hbad.wholeDiscrete_noPairSupport
      firstP secondP hsecondNonzero hgeometry block
      hfirstWhole hsecondDiscrete
  · exact hbad.discreteWhole_noPairSupport
      firstP secondP hfirstNonzero hgeometry block
      hfirstDiscrete hsecondWhole

/-- An antipodal first factor and a second nonzero point outside its
support, with matching and differing physical witness ports. -/
def CaiFuOutsideSupportCertificate
    {K Port : Type} [Zero K]
    (first second : (Port → Fin 2) → K) : Prop :=
  ∃ alpha antipode outside : Port → Fin 2,
    (∀ port, alpha port ≠ antipode port) ∧
    (∀ bits, first bits ≠ 0 →
      bits = alpha ∨ bits = antipode) ∧
    second outside ≠ 0 ∧
    ∃ same different : Port,
      same ≠ different ∧
      alpha same = outside same ∧
      alpha different ≠ outside different

/-- From two nonzero incompatible primitive tables with compatible
geometry, extract a common block, a whole antipodal side, an outside
assignment of the other side, and matching/differing physical ports.
The disjunction records which input supplies the whole factor. -/
theorem CaiFuCompatibleType.failure_outsideWitness
    {K Port : Type} [Field K] [Fintype Port]
    {firstTable secondTable : (Port → Fin 2) → K}
    (firstP : CaiFuPrimitivePresentation firstTable)
    (secondP : CaiFuPrimitivePresentation secondTable)
    (hfirstNonzero : ∃ bits, firstTable bits ≠ 0)
    (hsecondNonzero : ∃ bits, secondTable bits ≠ 0)
    (hgeometry : CaiFuPrimitivePartitionsCompatible
      firstP.partition secondP.partition)
    (hfailure : ¬ CaiFuCompatibleType
      firstTable secondTable) :
    ∃ block : Quotient
      (caiFuCommonTwoPrimitivePartitions
        firstP.partition secondP.partition hgeometry),
      CaiFuIncompatibleCommonBlock
        firstP.partition secondP.partition hgeometry
        firstP.factor secondP.factor block ∧
      ((CaiFuWholeFineBlock firstP.partition
          (caiFuCommonTwoPrimitivePartitions
            firstP.partition secondP.partition hgeometry)
          (caiFuCommonTwo_containsFirst
            firstP.partition secondP.partition hgeometry)
          block ∧
        CaiFuOutsideSupportCertificate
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
            secondP.factor block)) ∨
      (CaiFuWholeFineBlock secondP.partition
          (caiFuCommonTwoPrimitivePartitions
            firstP.partition secondP.partition hgeometry)
          (caiFuCommonTwo_containsSecond
            firstP.partition secondP.partition hgeometry)
          block ∧
        CaiFuOutsideSupportCertificate
          (caiFuGroupedPartitionFactor secondP.partition
            (caiFuCommonTwoPrimitivePartitions
              firstP.partition secondP.partition hgeometry)
            (caiFuCommonTwo_containsSecond
              firstP.partition secondP.partition hgeometry)
            secondP.factor block)
          (caiFuGroupedPartitionFactor firstP.partition
            (caiFuCommonTwoPrimitivePartitions
              firstP.partition secondP.partition hgeometry)
            (caiFuCommonTwo_containsFirst
              firstP.partition secondP.partition hgeometry)
            firstP.factor block))) := by
  obtain ⟨block, hbad, hnoPair⟩ :=
    CaiFuCompatibleType.failure_groupedPairSupport
      firstP secondP hfirstNonzero hsecondNonzero
      hgeometry hfailure
  refine ⟨block, hbad, ?_⟩
  rcases caiFuCommonTwo_nontrivialBlock_hasWholeSource
    firstP.partition secondP.partition hgeometry
    block hbad.1 with hfirstWhole | hsecondWhole
  · have hanchor : CaiFuAntipodalTwoPointAnchor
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
    exact Or.inl ⟨hfirstWhole,
      caiFuPairSupport_failure_extractOutside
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
          secondP.factor block)
        hanchor hnoPair⟩
  · have hanchor : CaiFuAntipodalTwoPointAnchor
        (caiFuGroupedPartitionFactor secondP.partition
          (caiFuCommonTwoPrimitivePartitions
            firstP.partition secondP.partition hgeometry)
          (caiFuCommonTwo_containsSecond
            firstP.partition secondP.partition hgeometry)
          secondP.factor block) :=
      caiFuWholeFineBlock_antipodalAnchor_of_nontrivial
        secondP.partition
        (caiFuCommonTwoPrimitivePartitions
          firstP.partition secondP.partition hgeometry)
        (caiFuCommonTwo_containsSecond
          firstP.partition secondP.partition hgeometry)
        secondP.factor block hsecondWhole hbad.1
        secondP.nontrivial_anchor
    exact Or.inr ⟨hsecondWhole,
      caiFuPairSupport_failure_extractOutside
        (caiFuGroupedPartitionFactor secondP.partition
          (caiFuCommonTwoPrimitivePartitions
            firstP.partition secondP.partition hgeometry)
          (caiFuCommonTwo_containsSecond
            firstP.partition secondP.partition hgeometry)
          secondP.factor block)
        (caiFuGroupedPartitionFactor firstP.partition
          (caiFuCommonTwoPrimitivePartitions
            firstP.partition secondP.partition hgeometry)
          (caiFuCommonTwo_containsFirst
            firstP.partition secondP.partition hgeometry)
          firstP.factor block)
        hanchor (by
          intro hpair
          exact hnoPair hpair.symm)⟩

end SymPlGH.Bridge
