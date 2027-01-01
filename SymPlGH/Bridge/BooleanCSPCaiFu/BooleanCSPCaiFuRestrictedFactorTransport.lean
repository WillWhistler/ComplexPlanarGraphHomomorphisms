module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuRestrictedPartition

/-!
# Primitive factor anchors under restricted port equivalences

After a port is deleted, the selected block's local port set is the
old local set with that port removed. Reindexing a table along a
finite equivalence preserves its exact two-point antipodal anchor.
This carries the support part of the selected primitive factor into
the restricted quotient presentation.
-/

@[expose] public section

namespace SymPlGH.Bridge

/-- Reindexing a genuine two-point antipodal table along a port
equivalence preserves its two nonzero support points. -/
theorem caiFuAntipodalAnchor_reindex
    {K Old New : Type} [Zero K]
    (equiv : New ≃ Old)
    (factor : (Old → Fin 2) → K)
    (hanchor : CaiFuAntipodalTwoPointAnchor factor) :
    CaiFuAntipodalTwoPointAnchor
      (fun bits : New → Fin 2 =>
        factor (fun old => bits (equiv.symm old))) := by
  obtain ⟨alpha, beta, hantipodal,
    hdistinct, halpha, hbeta, hsupport⟩ :=
    hanchor
  let alphaNew : New → Fin 2 :=
    fun port => alpha (equiv port)
  let betaNew : New → Fin 2 :=
    fun port => beta (equiv port)
  have hα :
      (fun old => alphaNew (equiv.symm old)) =
        alpha := by
    funext old
    simp [alphaNew]
  have hβ :
      (fun old => betaNew (equiv.symm old)) =
        beta := by
    funext old
    simp [betaNew]
  refine ⟨alphaNew, betaNew,
    (fun port => hantipodal (equiv port)),
    ?_, ?_, ?_, ?_⟩
  · intro heq
    apply hdistinct
    funext old
    have hvalue := congrFun heq (equiv.symm old)
    simpa [alphaNew, betaNew] using hvalue
  · simpa only [hα] using halpha
  · simpa only [hβ] using hbeta
  · intro bits hvalue
    rcases hsupport
      (fun old => bits (equiv.symm old)) hvalue with
      hfirst | hsecond
    · left
      funext port
      have hport := congrFun hfirst (equiv port)
      simpa [alphaNew] using hport
    · right
      funext port
      have hport := congrFun hsecond (equiv port)
      simpa [betaNew] using hport

/-- Two forms of excluding the selected old local port: inequality
of underlying physical ports and inequality in the local subtype. -/
def caiFuSelectedPortExclusionEquiv
    {Port : Type} (partition : Setoid Port)
    (removed : Port) :
    {port : caiFuPartitionPorts partition
      (Quotient.mk partition removed) //
      port.val ≠ removed} ≃
    {port : caiFuPartitionPorts partition
      (Quotient.mk partition removed) //
      port ≠ ⟨removed, rfl⟩} where
  toFun port := ⟨port.val, by
    intro heq
    exact port.property (congrArg Subtype.val heq)⟩
  invFun port := ⟨port.val, by
    intro heq
    apply port.property
    apply Subtype.ext
    exact heq⟩
  left_inv := by intro port; rfl
  right_inv := by intro port; rfl

/-- The selected restricted local block is equivalent to the old
local block with its deleted port removed, in exactly the type used
by `caiFuDeletePortUnary`. -/
noncomputable def caiFuRestrictedSelectedPortEquiv
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    (block : Quotient
      (caiFuRestrictedPartition partition removed))
    (hselected : caiFuRestrictedQuotientMap
      partition removed block =
        Quotient.mk partition removed) :
    caiFuPartitionPorts
        (caiFuRestrictedPartition partition removed) block ≃
      {port : caiFuPartitionPorts partition
        (Quotient.mk partition removed) //
        port ≠ ⟨removed, rfl⟩} :=
  (caiFuRestrictedSelectedBlockPortEquiv
    partition removed block hselected).trans
      (caiFuSelectedPortExclusionEquiv
        partition removed)

/-- The restricted selected port equivalence keeps the underlying port. -/
@[simp] theorem caiFuRestrictedSelectedPortEquiv_val
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    (block : Quotient
      (caiFuRestrictedPartition partition removed))
    (hselected : caiFuRestrictedQuotientMap
      partition removed block =
        Quotient.mk partition removed)
    (port : caiFuPartitionPorts
      (caiFuRestrictedPartition partition removed) block) :
    ((caiFuRestrictedSelectedPortEquiv
      partition removed block hselected port).val.val) =
        port.val.val := rfl

/-- The inverse of the restricted port equivalence of a selected block sends a surviving port to
    itself. -/
@[simp] theorem caiFuRestrictedSelectedPortEquiv_symm_val
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    (block : Quotient
      (caiFuRestrictedPartition partition removed))
    (hselected : caiFuRestrictedQuotientMap
      partition removed block =
        Quotient.mk partition removed)
    (port : {port : caiFuPartitionPorts partition
      (Quotient.mk partition removed) //
      port ≠ ⟨removed, rfl⟩}) :
    ((caiFuRestrictedSelectedPortEquiv
      partition removed block hselected).symm port).val.val =
        port.val.val := by
  have h := congrArg (fun current => current.val.val)
    ((caiFuRestrictedSelectedPortEquiv
      partition removed block hselected).apply_symm_apply port)
  simpa only [caiFuRestrictedSelectedPortEquiv_val]
    using h

/-- After deleting one port of a nontrivial primitive block with a
nonzero unary weight, the selected factor remains a genuine
two-point antipodal factor on its new restricted local port type. -/
theorem CaiFuPrimitivePresentation.selectedDeletedFactor_anchor
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hrelated : presentation.partition.r
      survivor removed)
    (weight : K) (hweight : weight ≠ 0)
    (block : Quotient
      (caiFuRestrictedPartition
        presentation.partition removed))
    (hselected : caiFuRestrictedQuotientMap
      presentation.partition removed block =
        Quotient.mk presentation.partition removed) :
    let oldRemoved : caiFuPartitionPorts
        presentation.partition
          (Quotient.mk presentation.partition removed) :=
      ⟨removed, rfl⟩
    let localEquiv := caiFuRestrictedSelectedPortEquiv
      presentation.partition removed block hselected
    CaiFuAntipodalTwoPointAnchor
      (fun bits : caiFuPartitionPorts
          (caiFuRestrictedPartition
            presentation.partition removed) block → Fin 2 =>
        caiFuDeletePortUnary
          (presentation.factor
            (Quotient.mk presentation.partition removed))
          oldRemoved weight
          (fun oldPort => bits
            (localEquiv.symm oldPort))) := by
  let selected : Quotient presentation.partition :=
    Quotient.mk presentation.partition removed
  let oldRemoved :
      caiFuPartitionPorts presentation.partition selected :=
    ⟨removed, rfl⟩
  let oldSurvivor :
      caiFuPartitionPorts presentation.partition selected :=
    ⟨survivor, Quotient.sound hrelated⟩
  have hdistinct : oldSurvivor ≠ oldRemoved := by
    intro heq
    exact hsurvivor (congrArg Subtype.val heq)
  obtain ⟨alpha, beta, hantipodal,
    _, halpha, hbeta, hsupport⟩ :=
    presentation.nontrivial_anchor selected
      ⟨oldSurvivor, oldRemoved, hdistinct⟩
  have hcontracted :=
    caiFuDeletePortUnary_antipodalAnchor
      (presentation.factor selected)
      alpha beta oldRemoved oldSurvivor
      hdistinct hantipodal hsupport
      halpha hbeta weight hweight
  exact caiFuAntipodalAnchor_reindex
    (caiFuRestrictedSelectedPortEquiv
      presentation.partition removed block hselected)
    (caiFuDeletePortUnary
      (presentation.factor selected)
      oldRemoved weight) hcontracted

/-- The anchor of an unaffected primitive block transports along
its exact old-to-new local port equivalence. -/
theorem CaiFuPrimitivePresentation.otherDeletedFactor_anchor
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port)
    (block : Quotient
      (caiFuRestrictedPartition
        presentation.partition removed))
    (hother : caiFuRestrictedQuotientMap
      presentation.partition removed block ≠
        Quotient.mk presentation.partition removed)
    (hnontrivial :
      ∃ firstPort secondPort : caiFuPartitionPorts
          (caiFuRestrictedPartition
            presentation.partition removed) block,
        firstPort ≠ secondPort) :
    let localEquiv := caiFuRestrictedOtherBlockPortEquiv
      presentation.partition removed block hother
    CaiFuAntipodalTwoPointAnchor
      (fun bits : caiFuPartitionPorts
          (caiFuRestrictedPartition
            presentation.partition removed) block → Fin 2 =>
        presentation.factor
          (caiFuRestrictedQuotientMap
            presentation.partition removed block)
          (fun oldPort => bits
            (localEquiv.symm oldPort))) := by
  let localEquiv := caiFuRestrictedOtherBlockPortEquiv
    presentation.partition removed block hother
  obtain ⟨firstPort, secondPort, hdistinct⟩ :=
    hnontrivial
  have hsourceNontrivial :
      ∃ firstPort secondPort : caiFuPartitionPorts
          presentation.partition
            (caiFuRestrictedQuotientMap
              presentation.partition removed block),
        firstPort ≠ secondPort :=
    ⟨localEquiv firstPort, localEquiv secondPort,
      fun heq => hdistinct (localEquiv.injective heq)⟩
  exact caiFuAntipodalAnchor_reindex
    localEquiv
    (presentation.factor
      (caiFuRestrictedQuotientMap
        presentation.partition removed block))
    (presentation.nontrivial_anchor _
      hsourceNontrivial)

end SymPlGH.Bridge
