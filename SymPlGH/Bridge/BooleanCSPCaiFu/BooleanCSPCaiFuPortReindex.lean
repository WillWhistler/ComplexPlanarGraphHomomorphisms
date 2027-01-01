module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSamePartitionCompatibility

/-!
# Primitive decomposition under a physical port equivalence

Cai–Fu's induction changes the finite type used to name physical
ports. The exact primitive decomposition, including its scalar and
two-point anchors, must survive this change of names.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Pull back a physical primitive partition through a bijection of
port names. -/
def caiFuReindexPartition
    {Old New : Type} (portEquiv : New ≃ Old)
    (partition : Setoid Old) : Setoid New :=
  Setoid.comap portEquiv partition

/-- Geometric compatibility of primitive partitions is independent
of the bijective naming of physical ports. -/
theorem caiFuPrimitivePartitionsCompatible_reindex_iff
    {Old New : Type} (portEquiv : New ≃ Old)
    (first second : Setoid Old) :
    CaiFuPrimitivePartitionsCompatible
      (caiFuReindexPartition portEquiv first)
      (caiFuReindexPartition portEquiv second) ↔
    CaiFuPrimitivePartitionsCompatible first second := by
  constructor
  · intro hcompatible anchor firstWitness
      secondWitness hfirstDistinct hsecondDistinct
      hfirstRel hsecondRel testPort
    have hfirstNew :
        (caiFuReindexPartition portEquiv first).r
          (portEquiv.symm anchor)
          (portEquiv.symm firstWitness) := by
      change first.r
        (portEquiv (portEquiv.symm anchor))
        (portEquiv (portEquiv.symm firstWitness))
      simpa using hfirstRel
    have hsecondNew :
        (caiFuReindexPartition portEquiv second).r
          (portEquiv.symm anchor)
          (portEquiv.symm secondWitness) := by
      change second.r
        (portEquiv (portEquiv.symm anchor))
        (portEquiv (portEquiv.symm secondWitness))
      simpa using hsecondRel
    have hnew := hcompatible
      (portEquiv.symm anchor)
      (portEquiv.symm firstWitness)
      (portEquiv.symm secondWitness)
      (portEquiv.symm.injective.ne hfirstDistinct)
      (portEquiv.symm.injective.ne hsecondDistinct)
      hfirstNew hsecondNew (portEquiv.symm testPort)
    change first.r
        (portEquiv (portEquiv.symm anchor))
        (portEquiv (portEquiv.symm testPort)) ↔
      second.r
        (portEquiv (portEquiv.symm anchor))
        (portEquiv (portEquiv.symm testPort)) at hnew
    simpa using hnew
  · intro hcompatible anchor firstWitness
      secondWitness hfirstDistinct hsecondDistinct
      hfirstRel hsecondRel testPort
    have hold := hcompatible
      (portEquiv anchor)
      (portEquiv firstWitness)
      (portEquiv secondWitness)
      (portEquiv.injective.ne hfirstDistinct)
      (portEquiv.injective.ne hsecondDistinct)
      hfirstRel hsecondRel (portEquiv testPort)
    exact hold

/-- Pulling back a compatible common partition is the common
partition of the pulled-back primitive partitions. -/
theorem caiFuCommonTwo_reindex_eq_comap
    {Old New : Type} (portEquiv : New ≃ Old)
    (first second : Setoid Old)
    (hgeometry : CaiFuPrimitivePartitionsCompatible
      first second) :
    caiFuCommonTwoPrimitivePartitions
      (caiFuReindexPartition portEquiv first)
      (caiFuReindexPartition portEquiv second)
      ((caiFuPrimitivePartitionsCompatible_reindex_iff
        portEquiv first second).mpr hgeometry) =
    caiFuReindexPartition portEquiv
      (caiFuCommonTwoPrimitivePartitions
        first second hgeometry) := by
  apply Setoid.ext
  intro start finish
  rfl

/-- The two quotient block sets under a port bijection have the
same physical blocks. -/
def caiFuReindexBlockEquiv
    {Old New : Type} (portEquiv : New ≃ Old)
    (partition : Setoid Old) :
    Quotient (caiFuReindexPartition portEquiv partition) ≃
      Quotient partition where
  toFun := Quotient.map portEquiv (by
    intro first second h
    exact h)
  invFun := Quotient.map portEquiv.symm (by
    intro first second h
    change partition.r
      (portEquiv (portEquiv.symm first))
      (portEquiv (portEquiv.symm second))
    simpa using h)
  left_inv := by
    intro block
    induction block using Quotient.inductionOn with
    | _ port =>
      change Quotient.mk _
        (portEquiv.symm (portEquiv port)) =
          Quotient.mk _ port
      simp
  right_inv := by
    intro block
    induction block using Quotient.inductionOn with
    | _ port =>
      change Quotient.mk _
        (portEquiv (portEquiv.symm port)) =
          Quotient.mk _ port
      simp

/-- The block equivalence of a port reindexing sends the class of a port to the class of its
    preimage. -/
@[simp] theorem caiFuReindexBlockEquiv_mk
    {Old New : Type} (portEquiv : New ≃ Old)
    (partition : Setoid Old) (port : New) :
    caiFuReindexBlockEquiv portEquiv partition
        (Quotient.mk
          (caiFuReindexPartition portEquiv partition)
          port) =
      Quotient.mk partition (portEquiv port) := rfl

/-- The ports of corresponding primitive blocks are equivalent,
with the physical port bijection as underlying map. -/
def caiFuReindexLocalPortEquiv
    {Old New : Type} (portEquiv : New ≃ Old)
    (partition : Setoid Old)
    (block : Quotient
      (caiFuReindexPartition portEquiv partition)) :
    caiFuPartitionPorts
        (caiFuReindexPartition portEquiv partition) block ≃
      caiFuPartitionPorts partition
        (caiFuReindexBlockEquiv portEquiv partition block) where
  toFun port := ⟨portEquiv port.val, by
    simpa only [← caiFuReindexBlockEquiv_mk] using
      congrArg (caiFuReindexBlockEquiv portEquiv partition)
        port.property⟩
  invFun port := ⟨portEquiv.symm port.val, by
    apply (caiFuReindexBlockEquiv portEquiv partition).injective
    simpa only [caiFuReindexBlockEquiv_mk,
      portEquiv.apply_symm_apply] using port.property⟩
  left_inv := by
    intro port
    apply Subtype.ext
    exact portEquiv.symm_apply_apply _
  right_inv := by
    intro port
    apply Subtype.ext
    exact portEquiv.apply_symm_apply _

/-- The local port equivalence of a reindexing acts by the port equivalence. -/
@[simp] theorem caiFuReindexLocalPortEquiv_val
    {Old New : Type} (portEquiv : New ≃ Old)
    (partition : Setoid Old)
    (block : Quotient
      (caiFuReindexPartition portEquiv partition))
    (port : caiFuPartitionPorts
      (caiFuReindexPartition portEquiv partition) block) :
    (caiFuReindexLocalPortEquiv portEquiv
      partition block port).val =
      portEquiv port.val := rfl

/-- The map from a finer primitive block to its coarse block
commutes with a physical port renaming. -/
theorem caiFuReindexQuotientMap_commute
    {Old New : Type} (portEquiv : New ≃ Old)
    (fine coarse : Setoid Old)
    (hcontains : ∀ {first second : Old},
      fine.r first second → coarse.r first second)
    (block : Quotient
      (caiFuReindexPartition portEquiv fine)) :
    let newContains : ∀ {first second : New},
        (caiFuReindexPartition portEquiv fine).r
          first second →
        (caiFuReindexPartition portEquiv coarse).r
          first second := fun h => hcontains h
    caiFuReindexBlockEquiv portEquiv coarse
        (caiFuPartitionQuotientMap
          (caiFuReindexPartition portEquiv fine)
          (caiFuReindexPartition portEquiv coarse)
          newContains block) =
      caiFuPartitionQuotientMap fine coarse hcontains
        (caiFuReindexBlockEquiv portEquiv fine block) := by
  induction block using Quotient.inductionOn with
  | _ port => rfl

/-- Reindex a family of primitive factors on their corresponding
physical blocks. -/
noncomputable def caiFuReindexedPartitionFactor
    {K Old New : Type} [Field K]
    (portEquiv : New ≃ Old)
    (partition : Setoid Old)
    (factor : (block : Quotient partition) →
      (caiFuPartitionPorts partition block → Fin 2) → K)
    (block : Quotient
      (caiFuReindexPartition portEquiv partition)) :
    (caiFuPartitionPorts
      (caiFuReindexPartition portEquiv partition)
        block → Fin 2) → K :=
  fun bits =>
    factor
      (caiFuReindexBlockEquiv portEquiv partition block)
      (fun oldPort => bits
        ((caiFuReindexLocalPortEquiv portEquiv
          partition block).symm oldPort))

/-- Reindex the factor family of one primitive presentation. -/
noncomputable def CaiFuPrimitivePresentation.reindexedFactor
    {K Old New : Type} [Field K]
    [Fintype Old] [Fintype New]
    {table : (Old → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (portEquiv : New ≃ Old) :=
  caiFuReindexedPartitionFactor portEquiv
    presentation.partition presentation.factor

/-- An exact primitive decomposition remains exact after any
bijection of its physical ports. -/
noncomputable def CaiFuPrimitivePresentation.reindex
    {K Old New : Type} [Field K]
    [Fintype Old] [Fintype New]
    {table : (Old → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (portEquiv : New ≃ Old) :
    CaiFuPrimitivePresentation
      (fun bits : New → Fin 2 =>
        table (fun oldPort => bits
          (portEquiv.symm oldPort))) where
  partition := caiFuReindexPartition portEquiv
    presentation.partition
  scalar := presentation.scalar
  factor := presentation.reindexedFactor portEquiv
  table_eq := by
    intro bits
    rw [presentation.table_eq]
    congr 1
    symm
    apply Fintype.prod_equiv
      (caiFuReindexBlockEquiv portEquiv
        presentation.partition)
      (fun block => presentation.reindexedFactor
        portEquiv block (fun port => bits port.val))
      (fun block => presentation.factor block
        (fun port => bits
          (portEquiv.symm port.val)))
    intro block
    simp only [CaiFuPrimitivePresentation.reindexedFactor]
    congr 1
  nontrivial_anchor := by
    intro block hmultiple
    let localEquiv := caiFuReindexLocalPortEquiv
      portEquiv presentation.partition block
    obtain ⟨firstPort, secondPort, hdistinct⟩ :=
      hmultiple
    have holdMultiple : ∃ firstPort secondPort :
        caiFuPartitionPorts presentation.partition
          (caiFuReindexBlockEquiv portEquiv
            presentation.partition block),
        firstPort ≠ secondPort :=
      ⟨localEquiv firstPort, localEquiv secondPort,
        localEquiv.injective.ne hdistinct⟩
    exact caiFuAntipodalAnchor_reindex
      localEquiv
      (presentation.factor
        (caiFuReindexBlockEquiv portEquiv
          presentation.partition block))
      (presentation.nontrivial_anchor _ holdMultiple)

/-- At every finite physical port type and every chosen ordering,
nonzero product type is equivalent to having an intrinsic Cai–Fu
primitive decomposition. -/
theorem caiFuPortOrderProductType_iff_primitivePresentation
    (P : SymPlGH.Statement.Presentation 2)
    {Port : Type} [Fintype Port]
    {n : ℕ} (order : Fin n ≃ Port)
    (table : (Port → Fin 2) → P.K)
    (hnonzero : ∃ bits, table bits ≠ 0) :
    FixedLanguageProductType P
      (caiFuOneTableLanguage
        (caiFuReindexedTable order table)) ↔
      Nonempty (CaiFuPrimitivePresentation table) := by
  constructor
  · intro hproduct
    have horderedNonzero : ∃ bits,
        caiFuReindexedTable order table bits ≠ 0 := by
      obtain ⟨bits, hbits⟩ := hnonzero
      refine ⟨fun port => bits (order port), ?_⟩
      simpa [caiFuReindexedTable] using hbits
    obtain ⟨orderedPresentation⟩ :=
      (caiFuNonzeroProductType_iff_primitivePresentation
        P (caiFuReindexedTable order table)
        horderedNonzero).mp hproduct
    have htable :
        (fun bits : Port → Fin 2 =>
          caiFuReindexedTable order table
            (fun oldPort => bits
              ((order.symm).symm oldPort))) =
        table := by
      funext bits
      simp [caiFuReindexedTable]
    have hreindexed := orderedPresentation.reindex
      order.symm
    rw [htable] at hreindexed
    exact ⟨hreindexed⟩
  · rintro ⟨presentation⟩
    exact presentation.reindexed_product_type P order

end SymPlGH.Bridge
