module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOtherBlockFiberTransport

/-!
# Exact grouped-factor transport outside the deleted block

Over a common block that does not contain the deleted physical port,
each primitive factor and its physical argument survives unchanged.
The fiber equivalence reindexes the finite product of these factors.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- The fine block underlying an unaffected new coarse fiber is
different from the fine block containing the removed port. -/
theorem caiFuRestrictedOtherFiber_fine_ne_removed
    {Port : Type}
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (removed anchor : Port)
    (hother : Quotient.mk coarse anchor ≠
      Quotient.mk coarse removed)
    (block : {block : Quotient
        (caiFuRestrictedPartition fine removed) //
      caiFuPartitionQuotientMap
        (caiFuRestrictedPartition fine removed)
        (caiFuRestrictedPartition coarse removed)
        (fun {_ _} h => hcontains h) block =
          Quotient.mk (caiFuRestrictedPartition coarse removed)
            ⟨anchor, caiFuOtherCoarseBlock_anchor_ne_removed
              coarse removed anchor hother⟩}) :
    caiFuRestrictedQuotientMap fine removed block.val ≠
      Quotient.mk fine removed := by
  intro heq
  apply hother
  have h := congrArg
    (caiFuPartitionQuotientMap fine coarse hcontains) heq
  have hmap := caiFuRestrictedQuotientMap_naturality
    fine coarse hcontains removed block.val
  rw [← hmap, block.property] at h
  simp only [caiFuRestrictedQuotientMap_mk,
    caiFuPartitionQuotientMap_mk] at h
  exact h

/-- The fine-to-coarse square commutes on a physical port inside an
unaffected coarse fiber. -/
theorem caiFuRestrictedOtherFiber_port_square
    {Port : Type}
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (removed anchor : Port)
    (hother : Quotient.mk coarse anchor ≠
      Quotient.mk coarse removed)
    (block : {block : Quotient
        (caiFuRestrictedPartition fine removed) //
      caiFuPartitionQuotientMap
        (caiFuRestrictedPartition fine removed)
        (caiFuRestrictedPartition coarse removed)
        (fun {_ _} h => hcontains h) block =
          Quotient.mk (caiFuRestrictedPartition coarse removed)
            ⟨anchor, caiFuOtherCoarseBlock_anchor_ne_removed
              coarse removed anchor hother⟩})
    (port : caiFuPartitionPorts
      (caiFuRestrictedPartition fine removed) block.val) :
    let hne := caiFuRestrictedOtherFiber_fine_ne_removed
      fine coarse hcontains removed anchor hother block
    let fineEquiv := caiFuRestrictedOtherBlockPortEquiv
      fine removed block.val hne
    let coarseEquiv := caiFuRestrictedOtherBlockPortEquiv
      coarse removed
        (Quotient.mk (caiFuRestrictedPartition coarse removed)
          ⟨anchor, caiFuOtherCoarseBlock_anchor_ne_removed
            coarse removed anchor hother⟩)
        (by simpa only [caiFuRestrictedQuotientMap_mk] using hother)
    coarseEquiv
      (caiFuFinePortToCoarsePort
        (caiFuRestrictedPartition fine removed)
        (caiFuRestrictedPartition coarse removed)
        (fun {_ _} h => hcontains h)
        block.val _ block.property port) =
      caiFuFinePortToCoarsePort fine coarse hcontains
        (caiFuRestrictedQuotientMap fine removed block.val)
        (Quotient.mk coarse anchor)
        (caiFuRestrictedOtherFiberEquiv fine coarse hcontains
          removed anchor hother block).property
        (fineEquiv port) := by
  apply Subtype.ext
  rfl

/-- On an unaffected common block, deletion leaves the grouped
factor exactly equal after the canonical local-port reindexing. -/
theorem CaiFuPrimitivePresentation.otherDeletedGroupedFactor_value
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      presentation.partition.r first second →
        coarse.r first second)
    (removed anchor : Port)
    (hother : Quotient.mk coarse anchor ≠
      Quotient.mk coarse removed)
    (weight : K)
    (newBits : caiFuPartitionPorts
      (caiFuRestrictedPartition coarse removed)
      (Quotient.mk (caiFuRestrictedPartition coarse removed)
        ⟨anchor, caiFuOtherCoarseBlock_anchor_ne_removed
          coarse removed anchor hother⟩) → Fin 2) :
    caiFuGroupedPartitionFactor
        (caiFuRestrictedPartition presentation.partition removed)
        (caiFuRestrictedPartition coarse removed)
        (fun {_ _} h => hcontains h)
        (presentation.deletedFactor removed weight)
        (Quotient.mk
          (caiFuRestrictedPartition coarse removed)
          ⟨anchor, caiFuOtherCoarseBlock_anchor_ne_removed
            coarse removed anchor hother⟩) newBits =
      caiFuGroupedPartitionFactor presentation.partition
        coarse hcontains presentation.factor
        (Quotient.mk coarse anchor)
        (fun oldPort => newBits
          ((caiFuRestrictedOtherBlockPortEquiv coarse removed
            (Quotient.mk
              (caiFuRestrictedPartition coarse removed)
              ⟨anchor, caiFuOtherCoarseBlock_anchor_ne_removed
                coarse removed anchor hother⟩)
            (by simpa only [caiFuRestrictedQuotientMap_mk]
              using hother)).symm oldPort)) := by
  classical
  let fine := presentation.partition
  let fineNew := caiFuRestrictedPartition fine removed
  let coarseNew := caiFuRestrictedPartition coarse removed
  let hanchor := caiFuOtherCoarseBlock_anchor_ne_removed
    coarse removed anchor hother
  let oldBlock : Quotient coarse := Quotient.mk coarse anchor
  let newBlock : Quotient coarseNew :=
    Quotient.mk coarseNew ⟨anchor, hanchor⟩
  have hcoarseOther : caiFuRestrictedQuotientMap coarse
      removed newBlock ≠ Quotient.mk coarse removed := by
    change Quotient.mk coarse anchor ≠
      Quotient.mk coarse removed
    exact hother
  let coarseEquiv := caiFuRestrictedOtherBlockPortEquiv
    coarse removed newBlock hcoarseOther
  let fiberEquiv := caiFuRestrictedOtherFiberEquiv
    fine coarse hcontains removed anchor hother
  conv_lhs =>
    rw [caiFuGroupedPartitionFactor_eq_subtypeProduct
      fineNew coarseNew (fun {_ _} h => hcontains h)
      (presentation.deletedFactor removed weight)
      newBlock newBits]
  conv_rhs =>
    rw [caiFuGroupedPartitionFactor_eq_subtypeProduct
      fine coarse hcontains presentation.factor oldBlock _]
  change
    (∏ block : {block : Quotient fineNew //
        caiFuPartitionQuotientMap fineNew coarseNew
          (fun {_ _} h => hcontains h) block = newBlock},
      presentation.deletedFactor removed weight block.val
        (fun port => newBits
          (caiFuFinePortToCoarsePort fineNew coarseNew
            (fun {_ _} h => hcontains h)
            block.val newBlock block.property port))) =
    ∏ block : {block : Quotient fine //
        caiFuPartitionQuotientMap fine coarse hcontains block =
          oldBlock},
      presentation.factor block.val
        (fun port => newBits (coarseEquiv.symm
          (caiFuFinePortToCoarsePort fine coarse hcontains
            block.val oldBlock block.property port)))
  rw [← Equiv.prod_comp fiberEquiv]
  apply Finset.prod_congr rfl
  intro block _
  let hne := caiFuRestrictedOtherFiber_fine_ne_removed
    fine coarse hcontains removed anchor hother block
  let fineEquiv := caiFuRestrictedOtherBlockPortEquiv
    fine removed block.val hne
  simp only [CaiFuPrimitivePresentation.deletedFactor]
  split_ifs with hselected
  · exact False.elim (hne hselected)
  change presentation.factor
      (caiFuRestrictedQuotientMap fine removed block.val)
      (fun oldPort => newBits
        (caiFuFinePortToCoarsePort fineNew coarseNew
          (fun {_ _} h => hcontains h)
          block.val newBlock block.property
          (fineEquiv.symm oldPort))) = _
  apply congrArg (presentation.factor
    (caiFuRestrictedQuotientMap fine removed block.val))
  funext oldPort
  apply congrArg newBits
  apply coarseEquiv.injective
  have hsquare := caiFuRestrictedOtherFiber_port_square
    fine coarse hcontains removed anchor hother block
      (fineEquiv.symm oldPort)
  change coarseEquiv
      (caiFuFinePortToCoarsePort fineNew coarseNew
        (fun {_ _} h => hcontains h)
        block.val newBlock block.property
        (fineEquiv.symm oldPort)) =
    caiFuFinePortToCoarsePort fine coarse hcontains
      (caiFuRestrictedQuotientMap fine removed block.val)
      oldBlock (fiberEquiv block).property
      (fineEquiv (fineEquiv.symm oldPort)) at hsquare
  have hsquare' : coarseEquiv
      (caiFuFinePortToCoarsePort fineNew coarseNew
        (fun {_ _} h => hcontains h)
        block.val newBlock block.property
        (fineEquiv.symm oldPort)) =
    caiFuFinePortToCoarsePort fine coarse hcontains
      (caiFuRestrictedQuotientMap fine removed block.val)
      oldBlock (fiberEquiv block).property oldPort := by
    simpa only [fineEquiv.apply_symm_apply] using hsquare
  have hright := coarseEquiv.apply_symm_apply
    (caiFuFinePortToCoarsePort fine coarse hcontains
      (caiFuRestrictedQuotientMap fine removed block.val)
      oldBlock (fiberEquiv block).property oldPort)
  exact hsquare'.trans hright.symm

end SymPlGH.Bridge
