module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuContractionSquare
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuWholeFactorSupportConverse
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPrimitivePresentationProductType

/-!
# Compatibility of primitive decompositions on one partition

When two factor families use the same primitive partition and each
pair of local factors shares one antipodal support envelope, their
primitive types satisfy Cai–Fu Definition 2.24. This is the global
assembly step for the nonzero-weight case of Lemma 3.4.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical

/-- Shared antipodal support on each block of one partition gives
pairwise compatible primitive factor type. -/
theorem caiFuPrimitiveFactorPairCompatible_samePartition_of_envelopes
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (first second : (block : Quotient partition) →
      (caiFuPartitionPorts partition block → Fin 2) → K)
    (henvelope : ∀ block : Quotient partition,
      ∃ alpha beta :
          caiFuPartitionPorts partition block → Fin 2,
        (∀ port, alpha port ≠ beta port) ∧
        (∀ bits, first block bits ≠ 0 →
          bits = alpha ∨ bits = beta) ∧
        (∀ bits, second block bits ≠ 0 →
          bits = alpha ∨ bits = beta)) :
    CaiFuPrimitiveFactorPairCompatible
      partition partition
      (caiFuPrimitivePartitionsCompatible_refl partition)
      first second := by
  classical
  let geometry :=
    caiFuPrimitivePartitionsCompatible_refl partition
  let common :=
    caiFuCommonTwoPrimitivePartitions partition partition
      geometry
  let contains : ∀ {start finish : Port},
      partition.r start finish → common.r start finish :=
    fun h => caiFuCommonTwo_containsFirst
      partition partition geometry h
  have hinjective : Function.Injective
      (caiFuPartitionQuotientMap
        partition common contains) :=
    caiFuCommonSelfQuotientMap_injective partition
  intro coarseBlock
  obtain ⟨fineBlock, hmap⟩ :=
    caiFuPartitionQuotientMap_surjective
      partition common contains coarseBlock
  have hunique : ∀ other : Quotient partition,
      caiFuPartitionQuotientMap partition common
        contains other = coarseBlock →
        other = fineBlock := by
    intro other hother
    exact hinjective (hother.trans hmap.symm)
  let portEquiv := caiFuWholeFinePortEquiv
    partition common contains coarseBlock fineBlock
      hmap hunique
  obtain ⟨alpha, beta, hantipodal,
    hfirstSupport, hsecondSupport⟩ :=
    henvelope fineBlock
  let coarseAlpha : caiFuPartitionPorts common
      coarseBlock → Fin 2 :=
    fun port => alpha (portEquiv.symm port)
  let coarseBeta : caiFuPartitionPorts common
      coarseBlock → Fin 2 :=
    fun port => beta (portEquiv.symm port)
  have hgroupedFirst : ∀ bits,
      caiFuGroupedPartitionFactor partition common
        contains first coarseBlock bits ≠ 0 →
      bits = coarseAlpha ∨ bits = coarseBeta := by
    intro bits hvalue
    have hfactor := caiFuGroupedPartitionFactor_eq_comp_wholePortEquiv
      partition common contains first coarseBlock
      fineBlock hmap hunique bits
    rw [hfactor] at hvalue
    rcases hfirstSupport
        (fun port => bits (portEquiv port)) hvalue with
      hfirst | hsecond
    · left
      funext port
      have h := congrFun hfirst (portEquiv.symm port)
      simpa [coarseAlpha] using h
    · right
      funext port
      have h := congrFun hsecond (portEquiv.symm port)
      simpa [coarseBeta] using h
  have hgroupedSecond : ∀ bits,
      caiFuGroupedPartitionFactor partition common
        contains second coarseBlock bits ≠ 0 →
      bits = coarseAlpha ∨ bits = coarseBeta := by
    intro bits hvalue
    have hfactor := caiFuGroupedPartitionFactor_eq_comp_wholePortEquiv
      partition common contains second coarseBlock
      fineBlock hmap hunique bits
    rw [hfactor] at hvalue
    rcases hsecondSupport
        (fun port => bits (portEquiv port)) hvalue with
      hfirst | hsecond
    · left
      funext port
      have h := congrFun hfirst (portEquiv.symm port)
      simpa [coarseAlpha] using h
    · right
      funext port
      have h := congrFun hsecond (portEquiv.symm port)
      simpa [coarseBeta] using h
  refine ⟨coarseAlpha, coarseBeta, ?_, ?_, ?_⟩
  · intro port
    exact hantipodal (portEquiv.symm port)
  · exact caiFuFineFactorPairCompatible_whole_of_groupedSupport
      partition common contains first coarseBlock
      ⟨fineBlock, hmap, hunique⟩
      coarseAlpha coarseBeta hgroupedFirst
  · exact caiFuFineFactorPairCompatible_whole_of_groupedSupport
      partition common contains second coarseBlock
      ⟨fineBlock, hmap, hunique⟩
      coarseAlpha coarseBeta hgroupedSecond

/-- The explicit restricted factors obtained from two unary weights
on one primitive presentation share an antipodal envelope on every
restricted block. This also covers zero weights, for which the
contracted factor may lose one of its two supported values. -/
theorem CaiFuPrimitivePresentation.deletedFactor_pairEnvelope
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port) (firstWeight secondWeight : K)
    (block : Quotient
      (caiFuRestrictedPartition
        presentation.partition removed)) :
    ∃ alpha beta : caiFuPartitionPorts
        (caiFuRestrictedPartition
          presentation.partition removed) block → Fin 2,
      (∀ port, alpha port ≠ beta port) ∧
      (∀ bits, presentation.deletedFactor removed
        firstWeight block bits ≠ 0 →
        bits = alpha ∨ bits = beta) ∧
      (∀ bits, presentation.deletedFactor removed
        secondWeight block bits ≠ 0 →
        bits = alpha ∨ bits = beta) := by
  classical
  by_cases hselected : caiFuRestrictedQuotientMap
      presentation.partition removed block =
        Quotient.mk presentation.partition removed
  · let oldBlock :=
      Quotient.mk presentation.partition removed
    let oldRemoved : caiFuPartitionPorts
        presentation.partition oldBlock :=
      ⟨removed, rfl⟩
    let localEquiv := caiFuRestrictedSelectedPortEquiv
      presentation.partition removed block hselected
    letI : Nonempty (caiFuPartitionPorts
        (caiFuRestrictedPartition
          presentation.partition removed) block) :=
      caiFuPartitionPorts_nonempty _ _
    let survivor : caiFuPartitionPorts
        (caiFuRestrictedPartition
          presentation.partition removed) block :=
      Classical.choice inferInstance
    have hmultiple : ∃ firstPort secondPort :
        caiFuPartitionPorts presentation.partition oldBlock,
        firstPort ≠ secondPort :=
      ⟨oldRemoved, (localEquiv survivor).val,
        (localEquiv survivor).property.symm⟩
    obtain ⟨oldAlpha, oldBeta, holdAntipodal,
      _, _, _, holdSupport⟩ :=
      presentation.nontrivial_anchor oldBlock hmultiple
    obtain ⟨projectedAlpha, projectedBeta,
      hprojectedAntipodal, hfirstSupport,
      hsecondSupport⟩ :=
      caiFuDeletePortUnary_pairEnvelope
        (presentation.factor oldBlock)
        oldAlpha oldBeta oldRemoved
        holdAntipodal holdSupport
        firstWeight secondWeight
    let alpha : caiFuPartitionPorts
        (caiFuRestrictedPartition
          presentation.partition removed) block → Fin 2 :=
      fun port => projectedAlpha (localEquiv port)
    let beta : caiFuPartitionPorts
        (caiFuRestrictedPartition
          presentation.partition removed) block → Fin 2 :=
      fun port => projectedBeta (localEquiv port)
    refine ⟨alpha, beta, ?_, ?_, ?_⟩
    · intro port
      exact hprojectedAntipodal (localEquiv port)
    · intro bits hvalue
      have hlocal : caiFuDeletePortUnary
          (presentation.factor oldBlock) oldRemoved
          firstWeight
          (fun oldPort => bits
            (localEquiv.symm oldPort)) ≠ 0 := by
        simpa [CaiFuPrimitivePresentation.deletedFactor,
          hselected, oldBlock, oldRemoved, localEquiv]
          using hvalue
      rcases hfirstSupport _ hlocal with hfirst | hsecond
      · left
        funext port
        have h := congrFun hfirst (localEquiv port)
        simpa [alpha] using h
      · right
        funext port
        have h := congrFun hsecond (localEquiv port)
        simpa [beta] using h
    · intro bits hvalue
      have hlocal : caiFuDeletePortUnary
          (presentation.factor oldBlock) oldRemoved
          secondWeight
          (fun oldPort => bits
            (localEquiv.symm oldPort)) ≠ 0 := by
        simpa [CaiFuPrimitivePresentation.deletedFactor,
          hselected, oldBlock, oldRemoved, localEquiv]
          using hvalue
      rcases hsecondSupport _ hlocal with hfirst | hsecond
      · left
        funext port
        have h := congrFun hfirst (localEquiv port)
        simpa [alpha] using h
      · right
        funext port
        have h := congrFun hsecond (localEquiv port)
        simpa [beta] using h
  · let oldBlock := caiFuRestrictedQuotientMap
      presentation.partition removed block
    let localEquiv := caiFuRestrictedOtherBlockPortEquiv
      presentation.partition removed block hselected
    obtain ⟨oldAlpha, oldBeta, holdAntipodal,
      holdSupport⟩ :=
      presentation.factor_antipodal_envelope oldBlock
    let alpha : caiFuPartitionPorts
        (caiFuRestrictedPartition
          presentation.partition removed) block → Fin 2 :=
      fun port => oldAlpha (localEquiv port)
    let beta : caiFuPartitionPorts
        (caiFuRestrictedPartition
          presentation.partition removed) block → Fin 2 :=
      fun port => oldBeta (localEquiv port)
    have hsupport : ∀ weight bits,
        presentation.deletedFactor removed weight
          block bits ≠ 0 →
        bits = alpha ∨ bits = beta := by
      intro weight bits hvalue
      have hlocal : presentation.factor oldBlock
          (fun oldPort => bits
            (localEquiv.symm oldPort)) ≠ 0 := by
        simpa [CaiFuPrimitivePresentation.deletedFactor,
          hselected, oldBlock, localEquiv]
          using hvalue
      rcases holdSupport _ hlocal with hfirst | hsecond
      · left
        funext port
        have h := congrFun hfirst (localEquiv port)
        simpa [alpha] using h
      · right
        funext port
        have h := congrFun hsecond (localEquiv port)
        simpa [beta] using h
    exact ⟨alpha, beta,
      (fun port => holdAntipodal (localEquiv port)),
      hsupport firstWeight, hsupport secondWeight⟩

/-- Two good unary weights on one nonzero primitive table produce
nonzero contractions of compatible Cai–Fu type. The good-weight
conditions are exactly those needed for the restricted factorization
to remain primitive. -/
theorem CaiFuPrimitivePresentation.goodWeights_compatibleType
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (hnonzero : ∃ bits, table bits ≠ 0)
    (removed : Port) (firstWeight secondWeight : K)
    (hfirstGood : caiFuUnaryWeightValue
      (presentation.goodWeightUnary removed)
      firstWeight ≠ 0)
    (hsecondGood : caiFuUnaryWeightValue
      (presentation.goodWeightUnary removed)
      secondWeight ≠ 0) :
    CaiFuCompatibleType
      (caiFuDeletePortUnary table removed firstWeight)
      (caiFuDeletePortUnary table removed secondWeight) := by
  obtain ⟨firstContracted, hfirstPartition,
    hfirstFactors, _⟩ :=
    presentation.goodWeight_contract_exactFactors
      removed hnonzero firstWeight hfirstGood
  obtain ⟨secondContracted, hsecondPartition,
    hsecondFactors, _⟩ :=
    presentation.goodWeight_contract_exactFactors
      removed hnonzero secondWeight hsecondGood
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
  refine ⟨{
      partition := caiFuRestrictedPartition
        presentation.partition removed
      scalar := firstScalar
      factor := presentation.deletedFactor removed firstWeight
      table_eq := firstTableEq
      nontrivial_anchor := firstAnchor
    }, {
      partition := caiFuRestrictedPartition
        presentation.partition removed
      scalar := secondScalar
      factor := presentation.deletedFactor removed secondWeight
      table_eq := secondTableEq
      nontrivial_anchor := secondAnchor
    }, caiFuPrimitivePartitionsCompatible_refl _, ?_⟩
  exact caiFuPrimitiveFactorPairCompatible_samePartition_of_envelopes
    (caiFuRestrictedPartition presentation.partition removed)
    (presentation.deletedFactor removed firstWeight)
    (presentation.deletedFactor removed secondWeight)
    (presentation.deletedFactor_pairEnvelope
      removed firstWeight secondWeight)

/-- A nonzero contracted whole table has a good weight whenever the
normalized weight itself is nonzero. For a singleton selected block,
this uses the exact deleted-scalar tensor identity to exclude
cancellation. -/
theorem CaiFuPrimitivePresentation.goodWeight_of_nonzeroContraction
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port) (weight : K)
    (hweight : weight ≠ 0)
    (hcontract : ∃ bits,
      caiFuDeletePortUnary table removed weight bits ≠ 0) :
    caiFuUnaryWeightValue
      (presentation.goodWeightUnary removed) weight ≠ 0 := by
  by_cases hsingleton : ∀ port : Port,
      presentation.partition.r removed port →
        port = removed
  · rw [presentation.goodWeightUnary_of_singleton
      removed hsingleton,
      ← presentation.singletonDeletedScalar_eq_weightValue]
    intro hzero
    obtain ⟨bits, hbits⟩ := hcontract
    rw [presentation.deletePort_tensorIdentity
      removed weight bits,
      presentation.singletonDeletedScalar_eq_sum
        removed hsingleton weight bits,
      hzero] at hbits
    simp at hbits
  · rw [presentation.goodWeightUnary_of_nontrivial
      removed hsingleton]
    simpa [caiFuUnaryWeightValue] using hweight

/-- The nonzero-weight branch of Cai–Fu Lemma 3.4: two nonzero
unary contractions of a nonzero primitive product-type table have
compatible type. -/
theorem CaiFuPrimitivePresentation.nonzeroWeights_compatibleType
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (hnonzero : ∃ bits, table bits ≠ 0)
    (removed : Port) (firstWeight secondWeight : K)
    (hfirstWeight : firstWeight ≠ 0)
    (hsecondWeight : secondWeight ≠ 0)
    (hfirstValue : ∃ bits,
      caiFuDeletePortUnary table removed
        firstWeight bits ≠ 0)
    (hsecondValue : ∃ bits,
      caiFuDeletePortUnary table removed
        secondWeight bits ≠ 0) :
    CaiFuCompatibleType
      (caiFuDeletePortUnary table removed firstWeight)
      (caiFuDeletePortUnary table removed secondWeight) := by
  exact presentation.goodWeights_compatibleType
    hnonzero removed firstWeight secondWeight
    (presentation.goodWeight_of_nonzeroContraction
      removed firstWeight hfirstWeight hfirstValue)
    (presentation.goodWeight_of_nonzeroContraction
      removed secondWeight hsecondWeight hsecondValue)

end SymPlGH.Bridge
