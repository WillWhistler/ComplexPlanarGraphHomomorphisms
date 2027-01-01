module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSingletonDeletedPartition

/-!
# Primitive presentation after deleting a singleton block

If the deleted port is its whole primitive block, its unary
contraction becomes one scalar and every other factor is merely
reindexed. The quotient equivalence with the removed block omitted
gives the exact global product equation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- The scalar contributed by deleting an entire singleton
primitive block with a normalized unary. -/
noncomputable def CaiFuPrimitivePresentation.singletonDeletedScalar
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port) (weight : K) : K :=
  ∑ state : Fin 2,
    (if state = 0 then (1 : K) else weight) *
      presentation.factor
        (Quotient.mk presentation.partition removed)
        (fun _ => state)

/-- On a singleton selected block, every old local port is the
removed physical port. -/
theorem caiFuSingletonSelectedPort_eq
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    (hsingleton : ∀ port : Port,
      partition.r removed port → port = removed)
    (port : caiFuPartitionPorts partition
      (Quotient.mk partition removed)) :
    port.val = removed := by
  apply hsingleton
  exact Quotient.exact port.property.symm

/-- The selected local sum in the global tensor identity is exactly
the fixed singleton scalar, independent of the surviving assignment. -/
theorem CaiFuPrimitivePresentation.singletonDeletedScalar_eq_sum
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port)
    (hsingleton : ∀ port : Port,
      presentation.partition.r removed port →
        port = removed)
    (weight : K)
    (remaining : {port : Port // port ≠ removed} → Fin 2) :
    (∑ state : Fin 2,
      (if state = 0 then (1 : K) else weight) *
        presentation.factor
          (Quotient.mk presentation.partition removed)
          (fun port => caiFuFillRemovedPort removed state
            remaining port.val)) =
      presentation.singletonDeletedScalar removed weight := by
  classical
  unfold CaiFuPrimitivePresentation.singletonDeletedScalar
  apply Finset.sum_congr rfl
  intro state _
  congr 1
  apply congrArg
    (presentation.factor
      (Quotient.mk presentation.partition removed))
  funext port
  rw [caiFuSingletonSelectedPort_eq
    presentation.partition removed hsingleton port]
  simp

/-- The product of all surviving restricted factors is precisely the
old product with the singleton selected block omitted. -/
theorem CaiFuPrimitivePresentation.singletonDeletedFactor_product
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port)
    (hsingleton : ∀ port : Port,
      presentation.partition.r removed port →
        port = removed)
    (weight : K)
    (remaining : {port : Port // port ≠ removed} → Fin 2) :
    (∏ block : Quotient
        (caiFuRestrictedPartition
          presentation.partition removed),
      presentation.deletedFactor removed weight block
        (fun port => remaining port.val)) =
      caiFuOtherBlockFactorProduct
        presentation.partition presentation.factor
        (Quotient.mk presentation.partition removed)
        (caiFuFillRemovedPort removed 0 remaining) := by
  classical
  let selected : Quotient presentation.partition :=
    Quotient.mk presentation.partition removed
  let baseline := caiFuFillRemovedPort removed 0 remaining
  let equiv := caiFuRestrictedSingletonQuotientEquiv
    presentation.partition removed hsingleton
  let oldFactor : Quotient presentation.partition → K :=
    fun block => presentation.factor block
      (fun port => baseline port.val)
  let restrictedFactor :
      {block : Quotient presentation.partition //
        block ≠ selected} → K :=
    fun block => oldFactor block.val
  have hother :
      caiFuOtherBlockFactorProduct
        presentation.partition presentation.factor
        selected baseline =
      ∏ block ∈ (Finset.univ.erase selected),
        oldFactor block := by
    unfold caiFuOtherBlockFactorProduct
    calc
      (∏ block : Quotient presentation.partition,
        if block = selected then (1 : K)
        else oldFactor block) =
          ∏ block ∈ (Finset.univ.erase selected),
            if block = selected then (1 : K)
            else oldFactor block := by
          exact (Finset.prod_erase
            (s := Finset.univ)
            (f := fun block : Quotient presentation.partition =>
              if block = selected then (1 : K)
              else oldFactor block)
            (a := selected) (by simp)).symm
      _ = ∏ block ∈ (Finset.univ.erase selected),
            oldFactor block := by
          apply Finset.prod_congr rfl
          intro block hblock
          have hne : block ≠ selected := by
            simpa using hblock
          simp [hne]
  calc
    (∏ block : Quotient
      (caiFuRestrictedPartition
        presentation.partition removed),
      presentation.deletedFactor removed weight block
        (fun port => remaining port.val)) =
      ∏ block : Quotient
        (caiFuRestrictedPartition
          presentation.partition removed),
        restrictedFactor (equiv block) := by
          apply Finset.prod_congr rfl
          intro block _
          exact presentation.deletedFactor_other_value
            removed weight block
            (caiFuRestrictedQuotientMap_ne_singletonRemoved
              presentation.partition removed hsingleton block)
            remaining
    _ = ∏ block :
        {block : Quotient presentation.partition //
          block ≠ selected},
        restrictedFactor block :=
          Equiv.prod_comp equiv restrictedFactor
    _ = ∏ block ∈ (Finset.univ.erase selected),
        oldFactor block := by
          exact (Finset.prod_subtype
            (Finset.univ.erase selected)
            (by intro block; simp)
            oldFactor).symm
    _ = _ := hother.symm

/-- Exact primitive presentation after contracting a singleton old
block. Its scalar absorbs the unary contraction of that block;
surviving blocks keep their old factors and antipodal anchors. The
construction remains valid when the new whole table is zero, while
later compatibility arguments require a nonzero scalar choice. -/
noncomputable def CaiFuPrimitivePresentation.deleteSingletonPort
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port)
    (hsingleton : ∀ port : Port,
      presentation.partition.r removed port →
        port = removed)
    (weight : K) :
    CaiFuPrimitivePresentation
      (caiFuDeletePortUnary table removed weight) where
  partition := caiFuRestrictedPartition
    presentation.partition removed
  scalar := presentation.scalar *
    presentation.singletonDeletedScalar removed weight
  factor := presentation.deletedFactor removed weight
  table_eq := by
    intro remaining
    rw [presentation.deletePort_tensorIdentity
      removed weight remaining]
    rw [presentation.singletonDeletedScalar_eq_sum
      removed hsingleton weight remaining,
      presentation.singletonDeletedFactor_product
        removed hsingleton weight remaining]
  nontrivial_anchor := by
    intro block hnontrivial
    have hother :=
      caiFuRestrictedQuotientMap_ne_singletonRemoved
        presentation.partition removed hsingleton block
    simpa [CaiFuPrimitivePresentation.deletedFactor,
      hother] using
      presentation.otherDeletedFactor_anchor
        removed block hother hnontrivial

/-- The old singleton block is an ordinary two-entry unary table. -/
noncomputable def CaiFuPrimitivePresentation.singletonUnary
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port) : Fin 2 → K :=
  fun state => presentation.factor
    (Quotient.mk presentation.partition removed)
    (fun _ => state)

/-- The scalar absorbed after a singleton deletion is precisely
the normalized unary pairing used in the three-weight lemma. -/
theorem CaiFuPrimitivePresentation.singletonDeletedScalar_eq_weightValue
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port) (weight : K) :
    presentation.singletonDeletedScalar removed weight =
      caiFuUnaryWeightValue
        (presentation.singletonUnary removed) weight := by
  simp [CaiFuPrimitivePresentation.singletonDeletedScalar,
    CaiFuPrimitivePresentation.singletonUnary,
    caiFuUnaryWeightValue, Fin.sum_univ_two]

/-- A nonzero whole table has a nonzero unary factor at its old
singleton selected block. -/
theorem CaiFuPrimitivePresentation.singletonUnary_nonzero
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port)
    (hsingleton : ∀ port : Port,
      presentation.partition.r removed port →
        port = removed)
    (hnonzero : ∃ bits, table bits ≠ 0) :
    ∃ state : Fin 2,
      presentation.singletonUnary removed state ≠ 0 := by
  classical
  obtain ⟨bits, hbits⟩ := hnonzero
  let selected : Quotient presentation.partition :=
    Quotient.mk presentation.partition removed
  have hsplit : table bits =
      presentation.scalar *
        (presentation.factor selected
          (fun port => bits port.val) *
          caiFuOtherBlockFactorProduct
            presentation.partition presentation.factor
            selected bits) := by
    rw [presentation.table_eq,
      caiFuPartitionFactorProduct_splitOne]
  have hselected : presentation.factor selected
      (fun port => bits port.val) ≠ 0 := by
    have hproduct : presentation.scalar *
        (presentation.factor selected
          (fun port => bits port.val) *
          caiFuOtherBlockFactorProduct
            presentation.partition presentation.factor
            selected bits) ≠ 0 := by
      simpa only [← hsplit] using hbits
    exact (mul_ne_zero_iff.mp
      (mul_ne_zero_iff.mp hproduct).2).1
  refine ⟨bits removed, ?_⟩
  change presentation.factor selected
    (fun _ => bits removed) ≠ 0
  have hlocal :
      (fun port : caiFuPartitionPorts
        presentation.partition selected => bits port.val) =
      fun _ => bits removed := by
    funext port
    rw [caiFuSingletonSelectedPort_eq
      presentation.partition removed hsingleton port]
  simpa only [hlocal] using hselected

/-- A noncancelling unary weight at the removed singleton block
preserves a nonzero value of the whole primitive table. -/
theorem CaiFuPrimitivePresentation.deleteSingletonPort_nonzero
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port)
    (hsingleton : ∀ port : Port,
      presentation.partition.r removed port →
        port = removed)
    (weight : K)
    (hweight : presentation.singletonDeletedScalar
      removed weight ≠ 0)
    (hnonzero : ∃ bits, table bits ≠ 0) :
    ∃ remaining : {port : Port // port ≠ removed} → Fin 2,
      caiFuDeletePortUnary table removed weight
        remaining ≠ 0 := by
  classical
  obtain ⟨bits, hbits⟩ := hnonzero
  let selected : Quotient presentation.partition :=
    Quotient.mk presentation.partition removed
  let otherProduct := caiFuOtherBlockFactorProduct
    presentation.partition presentation.factor selected bits
  have hsplit : table bits =
      presentation.scalar *
        (presentation.factor selected
          (fun port => bits port.val) *
          otherProduct) := by
    rw [presentation.table_eq,
      caiFuPartitionFactorProduct_splitOne]
  have hproduct : presentation.scalar *
      (presentation.factor selected
        (fun port => bits port.val) *
        otherProduct) ≠ 0 := by
    simpa only [← hsplit] using hbits
  have horiginalScalar : presentation.scalar ≠ 0 :=
    (mul_ne_zero_iff.mp hproduct).1
  have hother : otherProduct ≠ 0 :=
    (mul_ne_zero_iff.mp
      (mul_ne_zero_iff.mp hproduct).2).2
  let remaining := caiFuWithoutPort removed bits
  refine ⟨remaining, ?_⟩
  rw [presentation.deletePort_tensorIdentity
    removed weight remaining]
  rw [presentation.singletonDeletedScalar_eq_sum
    removed hsingleton weight remaining]
  have hotherBaseline :
      caiFuOtherBlockFactorProduct
        presentation.partition presentation.factor selected
        (caiFuFillRemovedPort removed 0 remaining) =
      otherProduct := by
    change caiFuOtherBlockFactorProduct
        presentation.partition presentation.factor selected
        (caiFuFillRemovedPort removed 0 remaining) =
      caiFuOtherBlockFactorProduct
        presentation.partition presentation.factor selected bits
    calc
      _ = caiFuOtherBlockFactorProduct
          presentation.partition presentation.factor selected
          (caiFuFillRemovedPort removed (bits removed)
            remaining) := by
            exact caiFuOtherBlockFactorProduct_fillRemovedPort
              presentation.partition presentation.factor
              removed 0 (bits removed) remaining
      _ = _ := by simp [remaining]
  rw [hotherBaseline]
  exact mul_ne_zero (mul_ne_zero
    horiginalScalar hweight) hother

end SymPlGH.Bridge
