module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCommonDeletionGeometry

/-!
# Grouped singleton factors after deletion

When the fine primitive partition is discrete on a coarse block,
deleting one port removes exactly its singleton primitive factor.
Every surviving fine factor on that coarse block keeps its original
unary table. This is the local factor identity needed for the
finer-singleton case of Cai–Fu Theorem 3.5.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- A deleted primitive presentation has precisely the old unary
product over the surviving physical ports of a discrete coarse
block. -/
theorem CaiFuPrimitivePresentation.discreteDeletedGroupedFactor_value
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      presentation.partition.r first second →
        coarse.r first second)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hrelated : coarse.r survivor removed)
    (hdiscrete : ∀ first second : Port,
      Quotient.mk coarse first =
        Quotient.mk coarse removed →
      presentation.partition.r first second → first = second)
    (weight : K)
    (newBits : caiFuPartitionPorts
      (caiFuRestrictedPartition coarse removed)
      (Quotient.mk
        (caiFuRestrictedPartition coarse removed)
          ⟨survivor, hsurvivor⟩) → Fin 2) :
    caiFuGroupedPartitionFactor
        (caiFuRestrictedPartition presentation.partition removed)
        (caiFuRestrictedPartition coarse removed)
        (fun {_ _} h => hcontains h)
        (presentation.deletedFactor removed weight)
        (Quotient.mk
          (caiFuRestrictedPartition coarse removed)
            ⟨survivor, hsurvivor⟩)
        newBits =
      ∏ port : caiFuPartitionPorts
          (caiFuRestrictedPartition coarse removed)
          (Quotient.mk
            (caiFuRestrictedPartition coarse removed)
              ⟨survivor, hsurvivor⟩),
        presentation.factor
          (Quotient.mk presentation.partition port.val.val)
          (fun _ => newBits port) := by
  classical
  let firstNew := caiFuRestrictedPartition
    presentation.partition removed
  let coarseNew := caiFuRestrictedPartition coarse removed
  let newBlock : Quotient coarseNew :=
    Quotient.mk coarseNew ⟨survivor, hsurvivor⟩
  have hnewDiscrete : ∀ first second :
      {port : Port // port ≠ removed},
      Quotient.mk coarseNew first = newBlock →
      firstNew.r first second → first = second :=
    caiFuDiscreteBlock_restrict
      presentation.partition coarse removed survivor
      hsurvivor hrelated hdiscrete
  rw [caiFuGroupedPartitionFactor_eq_singletonProduct
    firstNew coarseNew (fun {_ _} h => hcontains h)
      (presentation.deletedFactor removed weight)
      newBlock hnewDiscrete]
  unfold caiFuSingletonFactorProduct
  apply Finset.prod_congr rfl
  intro port _
  have hsingleton : ∀ current : Port,
      presentation.partition.r removed current →
        current = removed :=
    caiFuDiscreteBlock_removedSingleton
      presentation.partition coarse removed hdiscrete
  have hother :
      caiFuRestrictedQuotientMap
        presentation.partition removed
          (Quotient.mk firstNew port.val) ≠
      Quotient.mk presentation.partition removed :=
    caiFuRestrictedQuotientMap_ne_singletonRemoved
      presentation.partition removed hsingleton
        (Quotient.mk firstNew port.val)
  have hother' :
      Quotient.mk presentation.partition port.val.val ≠
        Quotient.mk presentation.partition removed := by
    exact hother
  simp [CaiFuPrimitivePresentation.deletedFactor,
    hother', firstNew]

/-- A nonzero assignment of the old discrete grouped factor remains
nonzero on the surviving coarse block of the deleted primitive
presentation. The unary scalar of the removed fine block is carried
by the whole-table presentation, not by this grouped factor. -/
theorem CaiFuPrimitivePresentation.discreteDeletedGroupedFactor_nonzero
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      presentation.partition.r first second →
        coarse.r first second)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hrelated : coarse.r survivor removed)
    (hdiscrete : ∀ first second : Port,
      Quotient.mk coarse first =
        Quotient.mk coarse removed →
      presentation.partition.r first second → first = second)
    (weight : K)
    (outside : caiFuPartitionPorts coarse
      (Quotient.mk coarse removed) → Fin 2)
    (houtside : caiFuGroupedPartitionFactor
      presentation.partition coarse hcontains
        presentation.factor
        (Quotient.mk coarse removed) outside ≠ 0) :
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
            removed survivor hsurvivor hrelated port)) ≠ 0 := by
  classical
  have holdProduct :
      caiFuSingletonFactorProduct
        (fun port state =>
          presentation.factor
            (Quotient.mk presentation.partition port.val)
            (fun _ => state)) outside ≠ 0 := by
    rw [← caiFuGroupedPartitionFactor_eq_singletonProduct
      presentation.partition coarse hcontains
        presentation.factor (Quotient.mk coarse removed)
        hdiscrete outside]
    exact houtside
  rw [presentation.discreteDeletedGroupedFactor_value
    coarse hcontains removed survivor hsurvivor hrelated
    hdiscrete weight]
  apply Finset.prod_ne_zero_iff.mpr
  intro port _
  let oldPort := caiFuDeletedSelectedCoarsePortToOld
    coarse removed survivor hsurvivor hrelated port
  have hfactor := (Finset.prod_ne_zero_iff.mp holdProduct)
    oldPort (Finset.mem_univ oldPort)
  simpa [caiFuSingletonFactorProduct, oldPort] using hfactor

end SymPlGH.Bridge
