module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuZeroPinnedPresentation

/-!
# Exact products of the zero-pin split factors

The selected quotient fiber contributes exactly one pin per
surviving physical port. The outside fiber contributes the old
restricted factors. These identities assemble the global tensor
equation for the zero-weight primitive presentation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- At the fine singleton block for one selected port, the split
factor evaluates to exactly that port's unary pin. -/
theorem caiFuZeroPinnedSplitFactor_selected_at_port
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (removed : Port)
    (selected : Quotient
      (caiFuRestrictedPartition partition removed))
    (hselected : caiFuRestrictedQuotientMap
      partition removed selected =
        Quotient.mk partition removed)
    (coarseFactor : (block : Quotient
      (caiFuRestrictedPartition partition removed)) →
      (caiFuPartitionPorts
        (caiFuRestrictedPartition partition removed)
          block → Fin 2) → K)
    (pinned : caiFuPartitionPorts
      (caiFuRestrictedPartition partition removed)
        selected → Fin 2)
    (remaining : {port : Port // port ≠ removed} → Fin 2)
    (port : caiFuPartitionPorts
      (caiFuRestrictedPartition partition removed)
        selected) :
    caiFuZeroPinnedSplitFactor partition removed
      selected hselected coarseFactor pinned
      (caiFuZeroPinnedSelectedBlocksEquiv
        partition removed selected hselected port).val
      (fun localPort => remaining localPort.val) =
        (if remaining port.val = pinned port then
          (1 : K) else 0) := by
  classical
  let fine := caiFuZeroPinnedPartition partition removed
  let fineBlock : Quotient fine :=
    (caiFuZeroPinnedSelectedBlocksEquiv
      partition removed selected hselected port).val
  have hblock : caiFuPartitionQuotientMap fine
      (caiFuRestrictedPartition partition removed)
      (caiFuZeroPinnedPartition_refines_restricted
        partition removed) fineBlock = selected :=
    (caiFuZeroPinnedSelectedBlocksEquiv
      partition removed selected hselected port).property
  rw [caiFuZeroPinnedSplitFactor_selected_value
    partition removed selected hselected
    coarseFactor pinned fineBlock hblock]
  have hfineBlock : Quotient.mk fine port.val =
      fineBlock := rfl
  let pivot : caiFuPartitionPorts fine fineBlock :=
    ⟨port.val, hfineBlock⟩
  letI : Unique (caiFuPartitionPorts fine fineBlock) :=
    { default := pivot
      uniq := by
        intro other
        exact caiFuZeroPinnedSelectedBlock_singleton
          partition removed selected hselected
          fineBlock hblock other pivot }
  simp only [Fintype.prod_unique]
  have hpivot : caiFuFinePortToCoarsePort
      fine (caiFuRestrictedPartition partition removed)
      (caiFuZeroPinnedPartition_refines_restricted
        partition removed)
      fineBlock selected hblock pivot = port :=
    Subtype.ext rfl
  change (if remaining pivot.val = pinned
      (caiFuFinePortToCoarsePort fine
        (caiFuRestrictedPartition partition removed)
        (caiFuZeroPinnedPartition_refines_restricted
          partition removed) fineBlock selected hblock
          pivot) then (1 : K) else 0) =
    (if remaining port.val = pinned port
      then (1 : K) else 0)
  rw [hpivot]

/-- The whole selected fiber product is exactly the physical
unary-pin product from the zero-slice factor identity. -/
theorem caiFuZeroPinnedSplitFactor_selected_product
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (removed : Port)
    (selected : Quotient
      (caiFuRestrictedPartition partition removed))
    (hselected : caiFuRestrictedQuotientMap
      partition removed selected =
        Quotient.mk partition removed)
    (coarseFactor : (block : Quotient
      (caiFuRestrictedPartition partition removed)) →
      (caiFuPartitionPorts
        (caiFuRestrictedPartition partition removed)
          block → Fin 2) → K)
    (pinned : caiFuPartitionPorts
      (caiFuRestrictedPartition partition removed)
        selected → Fin 2)
    (remaining : {port : Port // port ≠ removed} → Fin 2) :
    (∏ fineBlock : {fineBlock : Quotient
        (caiFuZeroPinnedPartition partition removed) //
      caiFuPartitionQuotientMap
        (caiFuZeroPinnedPartition partition removed)
        (caiFuRestrictedPartition partition removed)
        (caiFuZeroPinnedPartition_refines_restricted
          partition removed) fineBlock = selected},
      caiFuZeroPinnedSplitFactor partition removed
        selected hselected coarseFactor pinned
        fineBlock.val
        (fun port => remaining port.val)) =
    ∏ port : caiFuPartitionPorts
        (caiFuRestrictedPartition partition removed)
          selected,
      if remaining port.val = pinned port then
        (1 : K) else 0 := by
  rw [caiFuZeroPinnedSelectedBlocks_prod
    partition removed selected hselected
      (fun fineBlock =>
        caiFuZeroPinnedSplitFactor partition removed
          selected hselected coarseFactor pinned
          fineBlock.val
          (fun port => remaining port.val))]
  apply Finset.prod_congr rfl
  intro port _
  exact caiFuZeroPinnedSplitFactor_selected_at_port
    partition removed selected hselected
    coarseFactor pinned remaining port

/-- Every outside fine factor has exactly the value of its
restricted coarse factor at the same physical assignment. -/
theorem caiFuZeroPinnedSplitFactor_other_physical_value
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (removed : Port)
    (selected : Quotient
      (caiFuRestrictedPartition partition removed))
    (hselected : caiFuRestrictedQuotientMap
      partition removed selected =
        Quotient.mk partition removed)
    (coarseFactor : (block : Quotient
      (caiFuRestrictedPartition partition removed)) →
      (caiFuPartitionPorts
        (caiFuRestrictedPartition partition removed)
          block → Fin 2) → K)
    (pinned : caiFuPartitionPorts
      (caiFuRestrictedPartition partition removed)
        selected → Fin 2)
    (remaining : {port : Port // port ≠ removed} → Fin 2)
    (fineBlock : Quotient
      (caiFuZeroPinnedPartition partition removed))
    (hother : caiFuPartitionQuotientMap
      (caiFuZeroPinnedPartition partition removed)
      (caiFuRestrictedPartition partition removed)
      (caiFuZeroPinnedPartition_refines_restricted
        partition removed) fineBlock ≠ selected) :
    caiFuZeroPinnedSplitFactor partition removed
      selected hselected coarseFactor pinned fineBlock
      (fun port => remaining port.val) =
    coarseFactor
      (caiFuPartitionQuotientMap
        (caiFuZeroPinnedPartition partition removed)
        (caiFuRestrictedPartition partition removed)
        (caiFuZeroPinnedPartition_refines_restricted
          partition removed) fineBlock)
      (fun port => remaining port.val) := by
  rw [caiFuZeroPinnedSplitFactor_other_value
    partition removed selected hselected
    coarseFactor pinned fineBlock hother]
  apply congrArg (coarseFactor _)
  funext port
  let equiv := caiFuZeroPinnedOutsidePortEquiv
    partition removed selected hselected fineBlock hother
  have hvalue := caiFuZeroPinnedOutsidePortEquiv_val
    partition removed selected hselected
    fineBlock hother (equiv.symm port)
  have hsymm : (equiv.symm port).val = port.val := by
    change (equiv (equiv.symm port)).val =
      (equiv.symm port).val at hvalue
    rw [equiv.apply_symm_apply] at hvalue
    exact hvalue.symm
  exact congrArg remaining hsymm

/-- The complete outside fiber product is exactly the product of
unchanged restricted factors on every unaffected coarse block. -/
theorem caiFuZeroPinnedSplitFactor_outside_product
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (removed : Port)
    (selected : Quotient
      (caiFuRestrictedPartition partition removed))
    (hselected : caiFuRestrictedQuotientMap
      partition removed selected =
        Quotient.mk partition removed)
    (coarseFactor : (block : Quotient
      (caiFuRestrictedPartition partition removed)) →
      (caiFuPartitionPorts
        (caiFuRestrictedPartition partition removed)
          block → Fin 2) → K)
    (pinned : caiFuPartitionPorts
      (caiFuRestrictedPartition partition removed)
        selected → Fin 2)
    (remaining : {port : Port // port ≠ removed} → Fin 2) :
    (∏ fineBlock : {fineBlock : Quotient
        (caiFuZeroPinnedPartition partition removed) //
      caiFuPartitionQuotientMap
        (caiFuZeroPinnedPartition partition removed)
        (caiFuRestrictedPartition partition removed)
        (caiFuZeroPinnedPartition_refines_restricted
          partition removed) fineBlock ≠ selected},
      caiFuZeroPinnedSplitFactor partition removed
        selected hselected coarseFactor pinned
        fineBlock.val
        (fun port => remaining port.val)) =
    ∏ coarseBlock : {coarseBlock : Quotient
        (caiFuRestrictedPartition partition removed) //
      coarseBlock ≠ selected},
      coarseFactor coarseBlock.val
        (fun port => remaining port.val) := by
  rw [← caiFuZeroPinnedOutsideBlocks_prod
    partition removed selected hselected
      (fun coarseBlock => coarseFactor coarseBlock.val
        (fun port => remaining port.val))]
  apply Finset.prod_congr rfl
  intro fineBlock _
  exact caiFuZeroPinnedSplitFactor_other_physical_value
    partition removed selected hselected
    coarseFactor pinned remaining
    fineBlock.val fineBlock.property

/-- Replacing one one-supported coarse factor by unary pins on its
split fine blocks preserves the full product after extracting that
factor's nonzero scalar. -/
theorem caiFuZeroPinnedSplitFactor_product
    {K Port : Type} [Field K] [Fintype Port]
    (partition : Setoid Port)
    (removed : Port)
    (selected : Quotient
      (caiFuRestrictedPartition partition removed))
    (hselected : caiFuRestrictedQuotientMap
      partition removed selected =
        Quotient.mk partition removed)
    (coarseFactor : (block : Quotient
      (caiFuRestrictedPartition partition removed)) →
      (caiFuPartitionPorts
        (caiFuRestrictedPartition partition removed)
          block → Fin 2) → K)
    (pinned : caiFuPartitionPorts
      (caiFuRestrictedPartition partition removed)
        selected → Fin 2)
    (hpinProduct : ∀ bits,
      coarseFactor selected bits =
        coarseFactor selected pinned *
          ∏ port,
            if bits port = pinned port then (1 : K) else 0)
    (remaining : {port : Port // port ≠ removed} → Fin 2) :
    coarseFactor selected pinned *
      (∏ fineBlock : Quotient
        (caiFuZeroPinnedPartition partition removed),
        caiFuZeroPinnedSplitFactor partition removed
          selected hselected coarseFactor pinned fineBlock
          (fun port => remaining port.val)) =
      ∏ coarseBlock : Quotient
        (caiFuRestrictedPartition partition removed),
        coarseFactor coarseBlock
          (fun port => remaining port.val) := by
  classical
  let coarse := caiFuRestrictedPartition partition removed
  let factorAt : Quotient coarse → K :=
    fun block => coarseFactor block
      (fun port => remaining port.val)
  have houtside :
      (∏ block : {block : Quotient coarse //
        block ≠ selected}, factorAt block.val) =
      ∏ block : Quotient coarse,
        if block = selected then 1 else factorAt block := by
    simpa using (Fintype.prod_dite
      (p := fun block : Quotient coarse =>
        block = selected)
      (f := fun _ _ => (1 : K))
      (g := fun block _ => factorAt block)).symm
  have hcoarseSplit :
      (∏ block : Quotient coarse, factorAt block) =
        factorAt selected *
          ∏ block : {block : Quotient coarse //
            block ≠ selected}, factorAt block.val := by
    rw [houtside]
    exact caiFuPartitionFactorProduct_splitOne
      coarse coarseFactor selected remaining
  rw [caiFuZeroPinnedQuotient_prod_split
    partition removed selected
      (fun fineBlock => caiFuZeroPinnedSplitFactor
        partition removed selected hselected
        coarseFactor pinned fineBlock
        (fun port => remaining port.val))]
  rw [caiFuZeroPinnedSplitFactor_selected_product
    partition removed selected hselected
    coarseFactor pinned remaining]
  rw [caiFuZeroPinnedSplitFactor_outside_product
    partition removed selected hselected
    coarseFactor pinned remaining]
  change _ = ∏ block : Quotient coarse, factorAt block
  rw [hcoarseSplit]
  change _ = coarseFactor selected
    (fun port => remaining port.val) * _
  rw [hpinProduct (fun port => remaining port.val)]
  ring

end SymPlGH.Bridge
