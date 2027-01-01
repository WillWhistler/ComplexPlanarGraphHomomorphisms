module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuZeroPinnedFactor

/-!
# Quotient fibers of the zero-pin split

The selected restricted block splits into one quotient block per
surviving physical port. Every other restricted block has exactly
one quotient preimage. These equivalences supply the finite-product
reindexing needed for the zero-weight primitive presentation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- The fine blocks above the selected coarse block correspond
exactly to its surviving physical ports. -/
noncomputable def caiFuZeroPinnedSelectedBlocksEquiv
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    (block : Quotient
      (caiFuRestrictedPartition partition removed))
    (hselected : caiFuRestrictedQuotientMap
      partition removed block =
        Quotient.mk partition removed) :
    caiFuPartitionPorts
      (caiFuRestrictedPartition partition removed) block ≃
    {fineBlock : Quotient
        (caiFuZeroPinnedPartition partition removed) //
      caiFuPartitionQuotientMap
        (caiFuZeroPinnedPartition partition removed)
        (caiFuRestrictedPartition partition removed)
        (caiFuZeroPinnedPartition_refines_restricted
          partition removed) fineBlock = block} := by
  let fine := caiFuZeroPinnedPartition partition removed
  let coarse := caiFuRestrictedPartition partition removed
  let hcontains : ∀ {first second : {port : Port //
      port ≠ removed}}, fine.r first second →
        coarse.r first second :=
    fun {_ _} h =>
      caiFuZeroPinnedPartition_refines_restricted
        partition removed h
  refine Equiv.ofBijective
    (fun port : caiFuPartitionPorts coarse block =>
      (⟨Quotient.mk fine port.val, port.property⟩ :
        {fineBlock : Quotient fine //
          caiFuPartitionQuotientMap fine coarse hcontains
            fineBlock = block})) ?_
  constructor
  · intro first second hblock
    have hrel : fine.r first.val second.val :=
      Quotient.exact (congrArg Subtype.val hblock)
    have hfirstSelected : partition.r removed first.val.val := by
      have hq := congrArg
        (caiFuRestrictedQuotientMap partition removed)
        first.property
      have hq' : Quotient.mk partition first.val.val =
          Quotient.mk partition removed := by
        simpa only [caiFuRestrictedQuotientMap_mk,
          hselected] using hq
      exact partition.iseqv.symm (Quotient.exact hq')
    exact Subtype.ext
      (caiFuZeroPinnedPartition_selected_singleton
        partition removed first.val hfirstSelected
        second.val hrel).symm
  · rintro ⟨fineBlock, hmap⟩
    induction fineBlock using Quotient.inductionOn with
    | _ port =>
        refine ⟨⟨port, ?_⟩, ?_⟩
        · simpa only [caiFuPartitionQuotientMap_mk]
            using hmap
        · apply Subtype.ext
          rfl

/-- The selected fiber product can be reindexed over physical
surviving ports of the old selected block. -/
theorem caiFuZeroPinnedSelectedBlocks_prod
    {K Port : Type} [CommMonoid K] [Fintype Port]
    (partition : Setoid Port)
    (removed : Port)
    (block : Quotient
      (caiFuRestrictedPartition partition removed))
    (hselected : caiFuRestrictedQuotientMap
      partition removed block =
        Quotient.mk partition removed)
    (factor : {fineBlock : Quotient
        (caiFuZeroPinnedPartition partition removed) //
      caiFuPartitionQuotientMap
        (caiFuZeroPinnedPartition partition removed)
        (caiFuRestrictedPartition partition removed)
        (caiFuZeroPinnedPartition_refines_restricted
          partition removed) fineBlock = block} → K) :
    (∏ fineBlock, factor fineBlock) =
      ∏ port : caiFuPartitionPorts
        (caiFuRestrictedPartition partition removed) block,
        factor (caiFuZeroPinnedSelectedBlocksEquiv
          partition removed block hselected port) := by
  exact (Equiv.prod_comp
    (caiFuZeroPinnedSelectedBlocksEquiv
      partition removed block hselected) factor).symm

/-- Outside the selected block, the split quotient and the
restricted quotient have the same block indices. -/
noncomputable def caiFuZeroPinnedOutsideBlocksEquiv
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    (selected : Quotient
      (caiFuRestrictedPartition partition removed))
    (hselected : caiFuRestrictedQuotientMap
      partition removed selected =
        Quotient.mk partition removed) :
    {fineBlock : Quotient
        (caiFuZeroPinnedPartition partition removed) //
      caiFuPartitionQuotientMap
        (caiFuZeroPinnedPartition partition removed)
        (caiFuRestrictedPartition partition removed)
        (caiFuZeroPinnedPartition_refines_restricted
          partition removed) fineBlock ≠ selected} ≃
    {coarseBlock : Quotient
        (caiFuRestrictedPartition partition removed) //
      coarseBlock ≠ selected} := by
  let fine := caiFuZeroPinnedPartition partition removed
  let coarse := caiFuRestrictedPartition partition removed
  let hcontains : ∀ {first second : {port : Port //
      port ≠ removed}}, fine.r first second →
        coarse.r first second :=
    fun {_ _} h =>
      caiFuZeroPinnedPartition_refines_restricted
        partition removed h
  let map := caiFuPartitionQuotientMap fine coarse hcontains
  refine Equiv.ofBijective
    (fun fineBlock : {fineBlock : Quotient fine //
        map fineBlock ≠ selected} =>
      (⟨map fineBlock.val, fineBlock.property⟩ :
        {coarseBlock : Quotient coarse //
          coarseBlock ≠ selected})) ?_
  constructor
  · intro first second heq
    have hcoarse : map first.val = map second.val :=
      congrArg Subtype.val heq
    have hother : caiFuRestrictedQuotientMap
        partition removed (map first.val) ≠
          Quotient.mk partition removed := by
      intro hsame
      apply first.property
      apply caiFuRestrictedQuotientMap_injective
        partition removed
      exact hsame.trans hselected.symm
    obtain ⟨whole, _, hunique⟩ :=
      caiFuZeroPinnedPartition_outside_whole
        partition removed (map first.val) hother
    apply Subtype.ext
    exact (hunique first.val rfl).trans
      (hunique second.val hcoarse.symm).symm
  · rintro ⟨coarseBlock, hother⟩
    obtain ⟨fineBlock, hmap⟩ :=
      caiFuPartitionQuotientMap_surjective
        fine coarse hcontains coarseBlock
    refine ⟨⟨fineBlock, ?_⟩, ?_⟩
    · have hmap' : map fineBlock = coarseBlock := hmap
      intro heq
      exact hother (hmap'.symm.trans heq)
    · apply Subtype.ext
      exact hmap

/-- The product over all unaffected fine blocks can be reindexed
over unaffected restricted blocks, without multiplicity. -/
theorem caiFuZeroPinnedOutsideBlocks_prod
    {K Port : Type} [CommMonoid K] [Fintype Port]
    (partition : Setoid Port)
    (removed : Port)
    (selected : Quotient
      (caiFuRestrictedPartition partition removed))
    (hselected : caiFuRestrictedQuotientMap
      partition removed selected =
        Quotient.mk partition removed)
    (factor : {coarseBlock : Quotient
        (caiFuRestrictedPartition partition removed) //
      coarseBlock ≠ selected} → K) :
    (∏ fineBlock : {fineBlock : Quotient
        (caiFuZeroPinnedPartition partition removed) //
      caiFuPartitionQuotientMap
        (caiFuZeroPinnedPartition partition removed)
        (caiFuRestrictedPartition partition removed)
        (caiFuZeroPinnedPartition_refines_restricted
          partition removed) fineBlock ≠ selected},
      factor (caiFuZeroPinnedOutsideBlocksEquiv
        partition removed selected hselected fineBlock)) =
      ∏ coarseBlock, factor coarseBlock := by
  exact Equiv.prod_comp
    (caiFuZeroPinnedOutsideBlocksEquiv
      partition removed selected hselected) factor

/-- Exact decomposition of a product over split primitive blocks
into the selected singleton fiber and all unaffected blocks. -/
theorem caiFuZeroPinnedQuotient_prod_split
    {K Port : Type} [CommMonoid K] [Fintype Port]
    (partition : Setoid Port)
    (removed : Port)
    (selected : Quotient
      (caiFuRestrictedPartition partition removed))
    (factor : Quotient
      (caiFuZeroPinnedPartition partition removed) → K) :
    (∏ block, factor block) =
      (∏ block : {block : Quotient
          (caiFuZeroPinnedPartition partition removed) //
        caiFuPartitionQuotientMap
          (caiFuZeroPinnedPartition partition removed)
          (caiFuRestrictedPartition partition removed)
          (caiFuZeroPinnedPartition_refines_restricted
            partition removed) block = selected},
        factor block.val) *
      ∏ block : {block : Quotient
          (caiFuZeroPinnedPartition partition removed) //
        caiFuPartitionQuotientMap
          (caiFuZeroPinnedPartition partition removed)
          (caiFuRestrictedPartition partition removed)
          (caiFuZeroPinnedPartition_refines_restricted
            partition removed) block ≠ selected},
        factor block.val := by
  classical
  let fine := caiFuZeroPinnedPartition partition removed
  let coarse := caiFuRestrictedPartition partition removed
  let hcontains : ∀ {first second : {port : Port //
      port ≠ removed}}, fine.r first second →
        coarse.r first second :=
    fun {_ _} h =>
      caiFuZeroPinnedPartition_refines_restricted
        partition removed h
  let map := caiFuPartitionQuotientMap fine coarse hcontains
  have hselected :
      (∏ block : {block : Quotient fine //
        map block = selected}, factor block.val) =
      ∏ block : Quotient fine,
        if map block = selected then factor block else 1 := by
    simpa using (Fintype.prod_dite
      (p := fun block : Quotient fine =>
        map block = selected)
      (f := fun block _ => factor block)
      (g := fun _ _ => (1 : K))).symm
  have houtside :
      (∏ block : {block : Quotient fine //
        map block ≠ selected}, factor block.val) =
      ∏ block : Quotient fine,
        if map block = selected then 1 else factor block := by
    simpa using (Fintype.prod_dite
      (p := fun block : Quotient fine =>
        map block = selected)
      (f := fun _ _ => (1 : K))
      (g := fun block _ => factor block)).symm
  change (∏ block : Quotient fine, factor block) = _
  rw [hselected, houtside, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro block _
  by_cases hblock : map block = selected <;>
    simp [hblock]

end SymPlGH.Bridge
