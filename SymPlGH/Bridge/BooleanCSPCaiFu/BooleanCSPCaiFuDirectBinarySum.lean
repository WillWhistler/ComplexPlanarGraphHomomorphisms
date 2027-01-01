module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuPhysicalBinaryCore

/-!
# A single assignment sum for the physical binary core

The compatible-case binary core is a sum over the original tail
variables with one local unary weight on each closed port. This
normal form exposes the CSP star gadget represented by the nested
common-block contraction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Contribution of every common block except the one that retains
one open port, evaluated on a physical tail assignment. -/
noncomputable def caiFuOtherBlockAssignmentWeight
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → K)
    (bits : Port → Fin 2) : K :=
  ∏ block : Quotient partition,
    if block = retained then 1 else
      (if bits (anchor block).val = 0 then 1 else final block) *
        caiFuFiniteBlockTailWeight (anchor block)
          (initial block) (fun port => bits port.val)

/-- The two selected stages of unary closure on a block are exactly
one normalized `[1,w]` factor at each physical port. -/
theorem caiFuFiniteBlockFullUnaryWeight_eq_portProduct
    {K Port : Type} [Field K] [Fintype Port]
    (bits : Port → Fin 2)
    (anchor : Port) (initial final : K) :
    (if bits anchor = 0 then 1 else final) *
      caiFuFiniteBlockTailWeight anchor initial bits =
    ∏ port : Port,
      if bits port = 0 then 1
      else if port = anchor then final else initial := by
  classical
  let localWeight : Port → K := fun port =>
    if bits port = 0 then 1
    else if port = anchor then final else initial
  rw [caiFuProduct_splitOne localWeight anchor]
  have hanchor : localWeight anchor =
      (if bits anchor = 0 then 1 else final) := by
    simp [localWeight]
  rw [hanchor]
  congr 1
  unfold caiFuFiniteBlockTailWeight
  apply Finset.prod_congr rfl
  intro port _
  by_cases hport : port = anchor
  · simp [hport]
  · simp [localWeight, hport]

/-- Every non-retained common block contributes a product of literal
normalized unary tables chosen by its initial and final weights. -/
theorem caiFuOtherBlockAssignmentWeight_eq_unaryProducts
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → K)
    (bits : Port → Fin 2) :
    caiFuOtherBlockAssignmentWeight partition retained
        anchor initial final bits =
      ∏ block : Quotient partition,
        if block = retained then 1 else
          ∏ port : caiFuPartitionPorts partition block,
            if bits port.val = 0 then 1
            else if port = anchor block then
              final block else initial block := by
  classical
  unfold caiFuOtherBlockAssignmentWeight
  apply Finset.prod_congr rfl
  intro block _
  by_cases hblock : block = retained
  · simp [hblock]
  · simp only [hblock, ite_false]
    refine (caiFuFiniteBlockFullUnaryWeight_eq_portProduct
      (fun port : caiFuPartitionPorts partition block =>
        bits port.val) (anchor block)
      (initial block) (final block)).trans ?_
    apply Finset.prod_congr rfl
    intro port _
    by_cases hbit : bits port.val = 0
    · simp [hbit]
    by_cases hport : port = anchor block
    · simp [hport]
    · simp [hbit, hport]

/-- The original table with the first port and one selected tail
port open, all other ports carrying their selected unary weights. -/
noncomputable def caiFuDirectBinarySum
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (original : Fin 2 → (Port → Fin 2) → K)
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → K)
    (firstBit retainedBit : Fin 2) : K :=
  ∑ bits : Port → Fin 2,
    (if bits (anchor retained).val = retainedBit then 1 else 0) *
      caiFuFiniteBlockTailWeight (anchor retained)
        1 (fun port => bits port.val) *
      caiFuOtherBlockAssignmentWeight partition retained
        anchor initial final bits *
      original firstBit bits

/-- The retained-block pin is the only dependence of the full
common-block unary product on the selected local assignment. -/
theorem caiFuRetainedBlockUnaryWeight_physicalProduct
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → K)
    (selected : caiFuPartitionPorts partition retained → Fin 2)
    (bits : Port → Fin 2) :
    (∏ block : Quotient partition,
      caiFuRetainedBlockUnaryWeight partition retained
        (caiFuRetainedBlockTarget partition retained selected)
        anchor initial final block
        (fun port => bits port.val)) =
      (if (fun port : caiFuPartitionPorts partition retained =>
        bits port.val) = selected then 1 else 0) *
        caiFuOtherBlockAssignmentWeight partition retained
          anchor initial final bits := by
  classical
  rw [caiFuProduct_splitOne
    (fun block : Quotient partition =>
      caiFuRetainedBlockUnaryWeight partition retained
        (caiFuRetainedBlockTarget partition retained selected)
        anchor initial final block
        (fun port => bits port.val)) retained]
  rw [show caiFuRetainedBlockUnaryWeight partition retained
        (caiFuRetainedBlockTarget partition retained selected)
        anchor initial final retained
        (fun port => bits port.val) =
      (if (fun port : caiFuPartitionPorts partition retained =>
        bits port.val) = selected then 1 else 0) by
      simp [caiFuRetainedBlockUnaryWeight]]
  congr 1
  unfold caiFuOtherBlockAssignmentWeight
  apply Finset.prod_congr rfl
  intro block _
  by_cases hblock : block = retained
  · simp [hblock]
  · simp [hblock, caiFuRetainedBlockUnaryWeight]

/-- The one-block contraction is an ordinary sum over the physical
tail assignment with exactly one retained-block pin. -/
theorem caiFuOneBlockContractedTable_eq_physicalSum
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (table : (Port → Fin 2) → K)
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → K)
    (selected : caiFuPartitionPorts partition retained → Fin 2) :
    caiFuOneBlockContractedTable partition table retained
        anchor initial final selected =
      ∑ bits : Port → Fin 2,
        (if (fun port : caiFuPartitionPorts partition retained =>
          bits port.val) = selected then 1 else 0) *
          caiFuOtherBlockAssignmentWeight partition retained
            anchor initial final bits * table bits := by
  classical
  unfold caiFuOneBlockContractedTable
  rw [caiFuPartitionWeightedContraction_eq_physicalSum]
  simp_rw [caiFuRetainedBlockUnaryWeight_physicalProduct]

/-- The two-stage compatible-case binary extraction is one sum over
physical assignments of the original signature, with all closed
ports weighted and the retained anchor fixed to its boundary bit. -/
theorem caiFuPhysicalBinaryCore_eq_directSum
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (original : Fin 2 → (Port → Fin 2) → K)
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → K)
    (firstBit retainedBit : Fin 2) :
    caiFuPhysicalBinaryCore partition original retained
        anchor initial final firstBit retainedBit =
      caiFuDirectBinarySum partition original retained
        anchor initial final firstBit retainedBit := by
  classical
  unfold caiFuPhysicalBinaryCore
    caiFuFiniteBlockTailUnary caiFuDirectBinarySum
  simp_rw [caiFuOneBlockContractedTable_eq_physicalSum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro bits _
  let projected : caiFuPartitionPorts partition retained →
      Fin 2 := fun port => bits port.val
  rw [Finset.sum_eq_single projected]
  · simp [projected]
    split_ifs <;> ring
  · intro selected _ hneq
    have hne : (fun port : caiFuPartitionPorts
        partition retained => bits port.val) ≠ selected :=
      hneq.symm
    simp [hne]
  · simp

end SymPlGH.Bridge
