module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOtherBlockDeletionGeometry

/-!
# Fine-block fibers outside a deleted coarse block

Deletion of a port does not change the fine-block fiber over another
coarse block. The equivalence here is the index transport needed to
compare the corresponding grouped tensor factors exactly.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Fine blocks over an unaffected coarse block are unchanged by
physical port deletion. -/
noncomputable def caiFuRestrictedOtherFiberEquiv
    {Port : Type}
    (fine coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      fine.r first second → coarse.r first second)
    (removed anchor : Port)
    (hother : Quotient.mk coarse anchor ≠
      Quotient.mk coarse removed) :
    {block : Quotient (caiFuRestrictedPartition fine removed) //
      caiFuPartitionQuotientMap
        (caiFuRestrictedPartition fine removed)
        (caiFuRestrictedPartition coarse removed)
        (fun {_ _} h => hcontains h) block =
        Quotient.mk (caiFuRestrictedPartition coarse removed)
          ⟨anchor, caiFuOtherCoarseBlock_anchor_ne_removed
            coarse removed anchor hother⟩} ≃
    {block : Quotient fine //
      caiFuPartitionQuotientMap fine coarse hcontains block =
        Quotient.mk coarse anchor} := by
  classical
  let hanchor := caiFuOtherCoarseBlock_anchor_ne_removed
    coarse removed anchor hother
  let forward :
      {block : Quotient (caiFuRestrictedPartition fine removed) //
        caiFuPartitionQuotientMap
          (caiFuRestrictedPartition fine removed)
          (caiFuRestrictedPartition coarse removed)
          (fun {_ _} h => hcontains h) block =
          Quotient.mk (caiFuRestrictedPartition coarse removed)
            ⟨anchor, hanchor⟩} →
      {block : Quotient fine //
        caiFuPartitionQuotientMap fine coarse hcontains block =
          Quotient.mk coarse anchor} :=
    fun block => ⟨caiFuRestrictedQuotientMap fine removed block.val,
      by
        have h := congrArg
          (caiFuRestrictedQuotientMap coarse removed)
          block.property
        simpa only [caiFuRestrictedQuotientMap_naturality,
          caiFuRestrictedQuotientMap_mk] using h⟩
  apply Equiv.ofBijective forward
  constructor
  · intro first second h
    apply Subtype.ext
    apply caiFuRestrictedQuotientMap_injective fine removed
    exact congrArg Subtype.val h
  · intro oldBlock
    obtain ⟨representative, hrep⟩ :=
      Quotient.exists_rep oldBlock.val
    have hcoarse : Quotient.mk coarse representative =
        Quotient.mk coarse anchor := by
      change caiFuPartitionQuotientMap fine coarse hcontains
        (Quotient.mk fine representative) =
          Quotient.mk coarse anchor
      rw [hrep]
      exact oldBlock.property
    have hne : representative ≠ removed := by
      intro heq
      apply hother
      simpa [heq] using hcoarse.symm
    let newPort : {port : Port // port ≠ removed} :=
      ⟨representative, hne⟩
    have hnewCoarse :
        Quotient.mk (caiFuRestrictedPartition coarse removed)
          newPort =
        Quotient.mk (caiFuRestrictedPartition coarse removed)
          ⟨anchor, hanchor⟩ :=
      Quotient.sound (Quotient.exact hcoarse :
        coarse.r representative anchor)
    refine ⟨⟨Quotient.mk
      (caiFuRestrictedPartition fine removed) newPort,
        hnewCoarse⟩, ?_⟩
    apply Subtype.ext
    exact hrep

/-- The restricted fibre equivalence on another block acts by restriction. -/
@[simp] theorem caiFuRestrictedOtherFiberEquiv_val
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
    (caiFuRestrictedOtherFiberEquiv fine coarse hcontains
      removed anchor hother block).val =
      caiFuRestrictedQuotientMap fine removed block.val := rfl

end SymPlGH.Bridge
