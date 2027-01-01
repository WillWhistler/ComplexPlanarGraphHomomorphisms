module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFiniteBlockShrink

/-!
# Cai–Fu Theorem 3.5: weighted common-block contraction

An exact product factorization over a partition is preserved by
independent unary weights on the blocks. The global sum over physical
port assignments becomes the product of local block contractions.
This is the value equation needed after choosing the nonzero unary
shrink weights on every block except the unique independent block.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- A weighted sum of a factorized physical Boolean table, written
using a dependent family of local block assignments. -/
noncomputable def caiFuPartitionWeightedContraction
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (table : (Port → Fin 2) → K)
    (weight : (block : Quotient partition) →
      (caiFuPartitionPorts partition block → Fin 2) → K) : K :=
  ∑ localBits : (block : Quotient partition) →
      caiFuPartitionPorts partition block → Fin 2,
    (∏ block : Quotient partition,
      weight block (localBits block)) *
      table ((caiFuPartitionAssignmentEquiv partition).symm
        localBits)

/-- The dependent block sum is the same sum over ordinary physical
port assignments, with the block weights read from their physical
subassignments. -/
theorem caiFuPartitionWeightedContraction_eq_physicalSum
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (table : (Port → Fin 2) → K)
    (weight : (block : Quotient partition) →
      (caiFuPartitionPorts partition block → Fin 2) → K) :
    caiFuPartitionWeightedContraction
        partition table weight =
      ∑ bits : Port → Fin 2,
        (∏ block : Quotient partition,
          weight block (fun port => bits port.val)) *
          table bits := by
  classical
  unfold caiFuPartitionWeightedContraction
  apply Fintype.sum_equiv
    (caiFuPartitionAssignmentEquiv partition).symm
  intro localBits
  congr 1
  apply Finset.prod_congr rfl
  intro block _
  congr 1
  funext port
  have h := congrFun
    (congrFun
      ((caiFuPartitionAssignmentEquiv partition).apply_symm_apply
        localBits) block) port
  simpa using h.symm

/-- The global weighted contraction is exactly the scalar times
the product of the local weighted contractions. -/
theorem caiFuPartitionWeightedContraction_eq_product
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (table : (Port → Fin 2) → K)
    (scalar : K)
    (factor : (block : Quotient partition) →
      (caiFuPartitionPorts partition block → Fin 2) → K)
    (hfactor : ∀ bits : Port → Fin 2,
      table bits = scalar *
        ∏ block : Quotient partition,
          factor block (fun port => bits port.val))
    (weight : (block : Quotient partition) →
      (caiFuPartitionPorts partition block → Fin 2) → K) :
    caiFuPartitionWeightedContraction
        partition table weight =
      scalar *
        ∏ block : Quotient partition,
          ∑ localBits : caiFuPartitionPorts
              partition block → Fin 2,
            weight block localBits *
              factor block localBits := by
  classical
  unfold caiFuPartitionWeightedContraction
  calc
    (∑ localBits : (block : Quotient partition) →
        caiFuPartitionPorts partition block → Fin 2,
      (∏ block : Quotient partition,
        weight block (localBits block)) *
        table ((caiFuPartitionAssignmentEquiv partition).symm
          localBits)) =
      ∑ localBits : (block : Quotient partition) →
          caiFuPartitionPorts partition block → Fin 2,
        scalar *
          ∏ block : Quotient partition,
            weight block (localBits block) *
              factor block (localBits block) := by
            apply Finset.sum_congr rfl
            intro localBits _
            rw [caiFuPartitionFactorization_onLocalAssignments
              partition table scalar factor hfactor]
            rw [Finset.prod_mul_distrib]
            ring
    _ = scalar *
        ∑ localBits : (block : Quotient partition) →
          caiFuPartitionPorts partition block → Fin 2,
          ∏ block : Quotient partition,
            weight block (localBits block) *
              factor block (localBits block) := by
            rw [Finset.mul_sum]
    _ = scalar *
        ∏ block : Quotient partition,
          ∑ localBits : caiFuPartitionPorts
              partition block → Fin 2,
            weight block localBits *
              factor block localBits := by
            rw [Fintype.prod_sum]

/-- Pin one common block to a selected local assignment and put the
two chosen unary weights on every port of every other block. -/
noncomputable def caiFuRetainedBlockUnaryWeight
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (retained : Quotient partition)
    (target : (block : Quotient partition) →
      caiFuPartitionPorts partition block → Fin 2)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → K)
    (block : Quotient partition)
    (bits : caiFuPartitionPorts partition block → Fin 2) : K :=
  if block = retained then
    if bits = target block then 1 else 0
  else
    (if bits (anchor block) = 0 then 1 else final block) *
      caiFuFiniteBlockTailWeight
        (anchor block) (initial block) bits

/-- A single factor can be separated from a finite product while
keeping all other factors in an ordinary product. -/
theorem caiFuProduct_splitOne
    {K Index : Type} [CommMonoid K] [Fintype Index]
    (factor : Index → K) (retained : Index) :
    (∏ index : Index, factor index) =
      factor retained *
        ∏ index : Index,
          if index = retained then 1 else factor index := by
  classical
  calc
    (∏ index : Index, factor index) =
      ∏ index : Index,
        (if index = retained then factor index else 1) *
          (if index = retained then 1 else factor index) := by
        apply Finset.prod_congr rfl
        intro index _
        by_cases h : index = retained <;> simp [h]
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp

/-- The local sum at the retained block is its selected factor
entry; on another block it is the full physical unary contraction. -/
theorem caiFuRetainedBlockUnaryWeight_localSum
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (factor : (block : Quotient partition) →
      (caiFuPartitionPorts partition block → Fin 2) → K)
    (retained : Quotient partition)
    (target : (block : Quotient partition) →
      caiFuPartitionPorts partition block → Fin 2)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → K)
    (block : Quotient partition) :
    (∑ bits : caiFuPartitionPorts partition block → Fin 2,
      caiFuRetainedBlockUnaryWeight partition retained
        target anchor initial final block bits *
        factor block bits) =
      if block = retained then
        factor block (target block)
      else caiFuFiniteBlockFullUnaryContraction
        (factor block) (anchor block)
          (initial block) (final block) := by
  classical
  by_cases hretained : block = retained
  · simp [caiFuRetainedBlockUnaryWeight, hretained]
  · unfold caiFuFiniteBlockFullUnaryContraction
    simp only [caiFuRetainedBlockUnaryWeight,
      hretained, ite_false]
    apply Finset.sum_congr (by ext bits; simp)
    intro bits _
    rfl

/-- Closing every block except one gives the retained local factor
times the product of all other physical unary contractions. This is
the exact global value equation used before binary extraction in
Cai–Fu Theorem 3.5. -/
theorem caiFuPartitionWeightedContraction_retainedBlock
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (table : (Port → Fin 2) → K)
    (scalar : K)
    (factor : (block : Quotient partition) →
      (caiFuPartitionPorts partition block → Fin 2) → K)
    (hfactor : ∀ bits : Port → Fin 2,
      table bits = scalar *
        ∏ block : Quotient partition,
          factor block (fun port => bits port.val))
    (retained : Quotient partition)
    (target : (block : Quotient partition) →
      caiFuPartitionPorts partition block → Fin 2)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → K) :
    caiFuPartitionWeightedContraction partition table
      (caiFuRetainedBlockUnaryWeight partition retained
        target anchor initial final) =
      scalar * factor retained (target retained) *
        caiFuOtherBlockShrinkScalar partition factor
          retained anchor initial final := by
  classical
  rw [caiFuPartitionWeightedContraction_eq_product
    partition table scalar factor hfactor]
  have hlocal : ∀ block : Quotient partition,
      (∑ bits : caiFuPartitionPorts partition block → Fin 2,
        caiFuRetainedBlockUnaryWeight partition retained
          target anchor initial final block bits *
          factor block bits) =
        if block = retained then
          factor block (target block)
        else caiFuFiniteBlockFullUnaryContraction
          (factor block) (anchor block)
            (initial block) (final block) := by
    intro block
    exact caiFuRetainedBlockUnaryWeight_localSum
      partition factor retained target
        anchor initial final block
  simp_rw [hlocal]
  rw [caiFuProduct_splitOne
    (fun block : Quotient partition =>
      if block = retained then factor block (target block)
      else caiFuFiniteBlockFullUnaryContraction
        (factor block) (anchor block)
          (initial block) (final block)) retained]
  simp only [ite_true]
  unfold caiFuOtherBlockShrinkScalar
  conv_lhs => rw [← mul_assoc]
  apply congrArg (fun value : K =>
    scalar * factor retained (target retained) * value)
  apply Finset.prod_congr (by ext block; simp)
  intro block _
  by_cases h : block = retained <;> simp [h]

/-- Supply arbitrary assignments on the other blocks while fixing
the target assignment on the one retained block. The arbitrary
choices do not affect the weighted contraction because those blocks
receive ordinary unary weights rather than pins. -/
noncomputable def caiFuRetainedBlockTarget
    {Port : Type} (partition : Setoid Port)
    (retained : Quotient partition)
    (retainedBits : caiFuPartitionPorts
      partition retained → Fin 2)
    (block : Quotient partition) :
    caiFuPartitionPorts partition block → Fin 2 := by
  classical
  by_cases h : block = retained
  · exact h.symm ▸ retainedBits
  · exact fun _ => 0

/-- The retained block target on the retained block is the retained bits. -/
@[simp] theorem caiFuRetainedBlockTarget_retained
    {Port : Type} (partition : Setoid Port)
    (retained : Quotient partition)
    (retainedBits : caiFuPartitionPorts
      partition retained → Fin 2) :
    caiFuRetainedBlockTarget partition retained
      retainedBits retained = retainedBits := by
  classical
  simp [caiFuRetainedBlockTarget]

/-- The actual table obtained by pinning one block's assignment and
closing every port in all other blocks with physical unary weights. -/
noncomputable def caiFuOneBlockContractedTable
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (table : (Port → Fin 2) → K)
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → K)
    (retainedBits : caiFuPartitionPorts
      partition retained → Fin 2) : K :=
  caiFuPartitionWeightedContraction partition table
    (caiFuRetainedBlockUnaryWeight partition retained
      (caiFuRetainedBlockTarget partition retained
        retainedBits) anchor initial final)

/-- An actual one-block contraction of a factorized table is
exactly its retained factor times the scalar contributions from
all other blocks. -/
theorem caiFuOneBlockContractedTable_eq_factor
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (table : (Port → Fin 2) → K)
    (scalar : K)
    (factor : (block : Quotient partition) →
      (caiFuPartitionPorts partition block → Fin 2) → K)
    (hfactor : ∀ bits : Port → Fin 2,
      table bits = scalar *
        ∏ block : Quotient partition,
          factor block (fun port => bits port.val))
    (retained : Quotient partition)
    (anchor : (block : Quotient partition) →
      caiFuPartitionPorts partition block)
    (initial final : Quotient partition → K)
    (retainedBits : caiFuPartitionPorts
      partition retained → Fin 2) :
    caiFuOneBlockContractedTable partition table
        retained anchor initial final retainedBits =
      scalar * factor retained retainedBits *
        caiFuOtherBlockShrinkScalar partition factor
          retained anchor initial final := by
  unfold caiFuOneBlockContractedTable
  rw [caiFuPartitionWeightedContraction_retainedBlock
    partition table scalar factor hfactor retained
    (caiFuRetainedBlockTarget partition retained
      retainedBits) anchor initial final]
  simp

end SymPlGH.Bridge
