module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPortReindex

/-!
# Regrouped primitive factors under port reindexing

Regrouping a primitive partition inside a coarser partition is a
finite product. A physical port bijection reindexes that product
without changing its value, including each factor's local assignment.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- A grouped factor is invariant under a bijection of physical port
names and the induced bijections on fine and coarse blocks. -/
theorem caiFuGroupedPartitionFactor_reindex
    {K Old New : Type} [Field K]
    [Fintype Old] [Fintype New]
    (portEquiv : New ≃ Old)
    (fine coarse : Setoid Old)
    (hcontains : ∀ {first second : Old},
      fine.r first second → coarse.r first second)
    (factor : (block : Quotient fine) →
      (caiFuPartitionPorts fine block → Fin 2) → K)
    (coarseBlock : Quotient
      (caiFuReindexPartition portEquiv coarse))
    (bits : caiFuPartitionPorts
      (caiFuReindexPartition portEquiv coarse)
        coarseBlock → Fin 2) :
    caiFuGroupedPartitionFactor
        (caiFuReindexPartition portEquiv fine)
        (caiFuReindexPartition portEquiv coarse)
        (fun h => hcontains h)
        (caiFuReindexedPartitionFactor portEquiv
          fine factor) coarseBlock bits =
      caiFuGroupedPartitionFactor fine coarse hcontains
        factor
        (caiFuReindexBlockEquiv portEquiv coarse
          coarseBlock)
        (fun oldPort => bits
          ((caiFuReindexLocalPortEquiv portEquiv
            coarse coarseBlock).symm oldPort)) := by
  classical
  let newFine := caiFuReindexPartition portEquiv fine
  let newCoarse := caiFuReindexPartition portEquiv coarse
  let newContains : ∀ {first second : New},
      newFine.r first second →
        newCoarse.r first second :=
    fun h => hcontains h
  let blockEquiv := caiFuReindexBlockEquiv
    portEquiv fine
  let coarseEquiv := caiFuReindexBlockEquiv
    portEquiv coarse
  let coarsePortEquiv := caiFuReindexLocalPortEquiv
    portEquiv coarse coarseBlock
  change
    (∏ newBlock : Quotient newFine,
      if hnew : caiFuPartitionQuotientMap
          newFine newCoarse newContains
          newBlock = coarseBlock then
        caiFuReindexedPartitionFactor portEquiv
          fine factor newBlock
          (fun port => bits
            (caiFuFinePortToCoarsePort
              newFine newCoarse newContains
              newBlock coarseBlock hnew port))
      else 1) =
    (∏ oldBlock : Quotient fine,
      if hold : caiFuPartitionQuotientMap
          fine coarse hcontains oldBlock =
          coarseEquiv coarseBlock then
        factor oldBlock
          (fun port => bits
            (coarsePortEquiv.symm
              (caiFuFinePortToCoarsePort
                fine coarse hcontains oldBlock
                (coarseEquiv coarseBlock)
                  hold port)))
      else 1)
  apply Fintype.prod_equiv blockEquiv
  intro newBlock
  by_cases hnew : caiFuPartitionQuotientMap
      newFine newCoarse newContains newBlock =
        coarseBlock
  · have hold : caiFuPartitionQuotientMap
        fine coarse hcontains
        (blockEquiv newBlock) =
          coarseEquiv coarseBlock := by
      rw [← caiFuReindexQuotientMap_commute
        portEquiv fine coarse hcontains newBlock,
        hnew]
    simp only [dite_eq_left hnew, dite_eq_left hold]
    unfold caiFuReindexedPartitionFactor
    congr 1
  · have hold : ¬ caiFuPartitionQuotientMap
        fine coarse hcontains
        (blockEquiv newBlock) =
          coarseEquiv coarseBlock := by
      intro h
      apply hnew
      apply coarseEquiv.injective
      rw [caiFuReindexQuotientMap_commute
        portEquiv fine coarse hcontains newBlock]
      exact h
    simp [hnew, hold]

/-- A common support-pair certificate for two reindexed grouped
factors transports back to the original physical port names. -/
theorem caiFuReindexedGroupedPairSupport_to_original
    {K Old New : Type} [Field K]
    [Fintype Old] [Fintype New]
    (portEquiv : New ≃ Old)
    (first second coarse : Setoid Old)
    (hfirstContains : ∀ {start finish : Old},
      first.r start finish → coarse.r start finish)
    (hsecondContains : ∀ {start finish : Old},
      second.r start finish → coarse.r start finish)
    (firstFactor : (block : Quotient first) →
      (caiFuPartitionPorts first block → Fin 2) → K)
    (secondFactor : (block : Quotient second) →
      (caiFuPartitionPorts second block → Fin 2) → K)
    (oldBlock : Quotient coarse)
    (hnewPair :
      let newBlock :=
        (caiFuReindexBlockEquiv portEquiv coarse).symm
          oldBlock
      CaiFuPairSupport
        (caiFuGroupedPartitionFactor
          (caiFuReindexPartition portEquiv first)
          (caiFuReindexPartition portEquiv coarse)
          (fun h => hfirstContains h)
          (caiFuReindexedPartitionFactor portEquiv
            first firstFactor) newBlock)
        (caiFuGroupedPartitionFactor
          (caiFuReindexPartition portEquiv second)
          (caiFuReindexPartition portEquiv coarse)
          (fun h => hsecondContains h)
          (caiFuReindexedPartitionFactor portEquiv
            second secondFactor) newBlock)) :
    CaiFuPairSupport
      (caiFuGroupedPartitionFactor first coarse
        hfirstContains firstFactor oldBlock)
      (caiFuGroupedPartitionFactor second coarse
        hsecondContains secondFactor oldBlock) := by
  let newBlock :=
    (caiFuReindexBlockEquiv portEquiv coarse).symm
      oldBlock
  let localEquiv := caiFuReindexLocalPortEquiv
    portEquiv coarse newBlock
  have hblock :
      caiFuReindexBlockEquiv portEquiv coarse
        newBlock = oldBlock :=
    (caiFuReindexBlockEquiv portEquiv coarse).apply_symm_apply
      oldBlock
  have hpairOld : CaiFuPairSupport
      (caiFuGroupedPartitionFactor first coarse
        hfirstContains firstFactor
        (caiFuReindexBlockEquiv portEquiv coarse newBlock))
      (caiFuGroupedPartitionFactor second coarse
        hsecondContains secondFactor
        (caiFuReindexBlockEquiv portEquiv coarse newBlock)) := by
    apply CaiFuPairSupport.transport_equiv
      localEquiv
      (caiFuGroupedPartitionFactor
        (caiFuReindexPartition portEquiv first)
        (caiFuReindexPartition portEquiv coarse)
        (fun h => hfirstContains h)
        (caiFuReindexedPartitionFactor portEquiv
          first firstFactor) newBlock)
      (caiFuGroupedPartitionFactor
        (caiFuReindexPartition portEquiv second)
        (caiFuReindexPartition portEquiv coarse)
        (fun h => hsecondContains h)
        (caiFuReindexedPartitionFactor portEquiv
          second secondFactor) newBlock)
      (caiFuGroupedPartitionFactor first coarse
        hfirstContains firstFactor
        (caiFuReindexBlockEquiv portEquiv coarse newBlock))
      (caiFuGroupedPartitionFactor second coarse
        hsecondContains secondFactor
        (caiFuReindexBlockEquiv portEquiv coarse newBlock))
    · intro bits
      have h := caiFuGroupedPartitionFactor_reindex
        portEquiv first coarse hfirstContains
        firstFactor newBlock
        (fun newPort => bits (localEquiv newPort))
      simpa [localEquiv] using h.symm
    · intro bits
      have h := caiFuGroupedPartitionFactor_reindex
        portEquiv second coarse hsecondContains
        secondFactor newBlock
        (fun newPort => bits (localEquiv newPort))
      simpa [localEquiv] using h.symm
    · exact hnewPair
  rw [hblock] at hpairOld
  exact hpairOld

end SymPlGH.Bridge
