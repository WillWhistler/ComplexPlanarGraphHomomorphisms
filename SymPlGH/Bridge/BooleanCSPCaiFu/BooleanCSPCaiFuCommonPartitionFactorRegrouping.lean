module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCompatiblePrimitivePartitions

/-!
# Regrouping factors along a common port partition

Cai–Fu Lemma 2.25 constructs a common coarsening of three primitive
partitions and groups the factors belonging to each common block.
This module proves the value identity for any refinement of finite
port partitions. Each grouped factor is a genuine function of only
the ports in its coarse block. Support alignment is a later step.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- The physical ports in one block of a setoid partition. -/
abbrev caiFuPartitionPorts
    {Port : Type} (partition : Setoid Port)
    (block : Quotient partition) :=
  {port : Port // Quotient.mk partition port = block}

/-- A fine-block port is also in the coarse block to which that fine
block maps. -/
def caiFuFinePortToCoarsePort
    {Port : Type} (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (fineBlock : Quotient fine)
    (coarseBlock : Quotient coarse)
    (hblock : caiFuPartitionQuotientMap
      fine coarse hcontains fineBlock = coarseBlock)
    (port : caiFuPartitionPorts fine fineBlock) :
    caiFuPartitionPorts coarse coarseBlock :=
  ⟨port.val, by
    calc
      Quotient.mk coarse port.val =
          caiFuPartitionQuotientMap fine coarse hcontains
            (Quotient.mk fine port.val) := rfl
      _ = caiFuPartitionQuotientMap
            fine coarse hcontains fineBlock := by
          rw [port.property]
      _ = coarseBlock := hblock⟩

/-- Multiply all fine factors that lie inside one coarse block.
Only the assignment to that coarse block is needed to evaluate it. -/
noncomputable def caiFuGroupedPartitionFactor
    {K Port : Type} [Field K] [Fintype Port]
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (factor : (block : Quotient fine) →
      (caiFuPartitionPorts fine block → Fin 2) → K)
    (coarseBlock : Quotient coarse)
    (localBits : caiFuPartitionPorts coarse coarseBlock → Fin 2) : K := by
  classical
  letI : Fintype (Quotient fine) := Quotient.fintype fine
  exact ∏ fineBlock : Quotient fine,
    if hblock : caiFuPartitionQuotientMap
        fine coarse hcontains fineBlock = coarseBlock then
      factor fineBlock
        (fun port =>
          localBits (caiFuFinePortToCoarsePort
            fine coarse hcontains fineBlock coarseBlock
              hblock port))
    else 1

/-- Grouping factors does not change their full product. This is
the exact tensor-value part of the common-partition construction in
Cai–Fu Lemma 2.25. -/
theorem caiFuGroupedPartitionFactor_product
    {K Port : Type} [Field K] [Fintype Port]
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (factor : (block : Quotient fine) →
      (caiFuPartitionPorts fine block → Fin 2) → K)
    (bits : Port → Fin 2) :
    (∏ coarseBlock : Quotient coarse,
      caiFuGroupedPartitionFactor fine coarse hcontains
        factor coarseBlock
        (fun port => bits port.val)) =
      ∏ fineBlock : Quotient fine,
        factor fineBlock (fun port => bits port.val) := by
  classical
  letI : Fintype (Quotient fine) := Quotient.fintype fine
  letI : Fintype (Quotient coarse) := Quotient.fintype coarse
  letI : DecidableEq (Quotient coarse) := Classical.decEq _
  unfold caiFuGroupedPartitionFactor
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro fineBlock _
  rw [Finset.prod_eq_single
    (caiFuPartitionQuotientMap fine coarse hcontains fineBlock)]
  · simp [caiFuFinePortToCoarsePort]
  · intro coarseBlock _ hneq
    simp [Ne.symm hneq]
  · simp

/-- Any table already factored over a fine port partition acquires
an exactly equal factorization over a coarser partition by grouping
its fine factors. Applied separately to three signatures, this is
the tensor-value part of Cai–Fu Lemma 2.25. -/
theorem caiFuRegroupedPartitionFactorization_eq
    {K Port : Type} [Field K] [Fintype Port]
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (table : (Port → Fin 2) → K)
    (scalar : K)
    (factor : (block : Quotient fine) →
      (caiFuPartitionPorts fine block → Fin 2) → K)
    (hfactor : ∀ bits : Port → Fin 2,
      table bits = scalar *
        ∏ block : Quotient fine,
          factor block (fun port => bits port.val))
    (bits : Port → Fin 2) :
    table bits = scalar *
      ∏ block : Quotient coarse,
        caiFuGroupedPartitionFactor fine coarse hcontains
          factor block (fun port => bits port.val) := by
  rw [hfactor bits, caiFuGroupedPartitionFactor_product]

end SymPlGH.Bridge
