module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuZeroPinnedQuotient

/-!
# Candidate primitive factors after a zero pin

On the selected restricted block, the zero slice is a product of
unary pins, so each split fine block receives its own pin. Every
outside block is whole and receives the unchanged deleted factor
through the canonical local-port equivalence. The exact product and
anchor proofs follow from this definition.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- The canonical physical-port equivalence on an unaffected
zero-pin block. The selected old block is the only one that splits.
-/
noncomputable def caiFuZeroPinnedOutsidePortEquiv
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    (selected : Quotient
      (caiFuRestrictedPartition partition removed))
    (hselected : caiFuRestrictedQuotientMap
      partition removed selected =
        Quotient.mk partition removed)
    (fineBlock : Quotient
      (caiFuZeroPinnedPartition partition removed))
    (hother : caiFuPartitionQuotientMap
      (caiFuZeroPinnedPartition partition removed)
      (caiFuRestrictedPartition partition removed)
      (caiFuZeroPinnedPartition_refines_restricted
        partition removed) fineBlock ≠ selected) :
    caiFuPartitionPorts
      (caiFuZeroPinnedPartition partition removed)
        fineBlock ≃
    caiFuPartitionPorts
      (caiFuRestrictedPartition partition removed)
      (caiFuPartitionQuotientMap
        (caiFuZeroPinnedPartition partition removed)
        (caiFuRestrictedPartition partition removed)
        (caiFuZeroPinnedPartition_refines_restricted
          partition removed) fineBlock) := by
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
  let coarseBlock := map fineBlock
  have hotherOld : caiFuRestrictedQuotientMap
      partition removed coarseBlock ≠
        Quotient.mk partition removed := by
    intro heq
    exact hother
      ((caiFuRestrictedQuotientMap_injective
        partition removed) (heq.trans hselected.symm))
  let hwhole :=
    caiFuZeroPinnedPartition_outside_whole
      partition removed coarseBlock hotherOld
  let wholeBlock := Classical.choose hwhole
  have hunique := (Classical.choose_spec hwhole).2
  have hwholeHere : ∀ other : Quotient fine,
      map other = coarseBlock → other = fineBlock := by
    intro other hmap
    exact (hunique other hmap).trans
      (hunique fineBlock rfl).symm
  exact caiFuWholeFinePortEquiv
    fine coarse hcontains coarseBlock fineBlock
      rfl hwholeHere

/-- The port equivalence for a zero-pinned block outside the selected block is the identity on
    underlying ports. -/
@[simp] theorem caiFuZeroPinnedOutsidePortEquiv_val
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    (selected : Quotient
      (caiFuRestrictedPartition partition removed))
    (hselected : caiFuRestrictedQuotientMap
      partition removed selected =
        Quotient.mk partition removed)
    (fineBlock : Quotient
      (caiFuZeroPinnedPartition partition removed))
    (hother : caiFuPartitionQuotientMap
      (caiFuZeroPinnedPartition partition removed)
      (caiFuRestrictedPartition partition removed)
      (caiFuZeroPinnedPartition_refines_restricted
        partition removed) fineBlock ≠ selected)
    (port : caiFuPartitionPorts
      (caiFuZeroPinnedPartition partition removed)
        fineBlock) :
    (caiFuZeroPinnedOutsidePortEquiv partition removed
      selected hselected fineBlock hother port).val =
        port.val := by
  simp only [caiFuZeroPinnedOutsidePortEquiv,
    caiFuWholeFinePortEquiv, caiFuFinePortToCoarsePort]
  rfl

/-- Candidate primitive factor on one block of the zero-pin split.
The selected fine blocks carry unary pins; outside fine blocks carry
the corresponding restricted factor without changing its values. -/
noncomputable def caiFuZeroPinnedSplitFactor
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
    (fineBlock : Quotient
      (caiFuZeroPinnedPartition partition removed)) :
    (caiFuPartitionPorts
      (caiFuZeroPinnedPartition partition removed)
        fineBlock → Fin 2) → K := by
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
  by_cases hblock : map fineBlock = selected
  · exact fun bits =>
      ∏ port : caiFuPartitionPorts fine fineBlock,
        if bits port = pinned
            (caiFuFinePortToCoarsePort fine coarse
              hcontains fineBlock selected hblock port)
        then 1 else 0
  · let coarseBlock := map fineBlock
    let localEquiv := caiFuZeroPinnedOutsidePortEquiv
      partition removed selected hselected fineBlock hblock
    exact fun bits => coarseFactor coarseBlock
      (fun port => bits (localEquiv.symm port))

/-- On any selected fine block, the candidate factor is exactly
the unary pin product on that singleton block. -/
theorem caiFuZeroPinnedSplitFactor_selected_value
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
    (fineBlock : Quotient
      (caiFuZeroPinnedPartition partition removed))
    (hblock : caiFuPartitionQuotientMap
      (caiFuZeroPinnedPartition partition removed)
      (caiFuRestrictedPartition partition removed)
      (caiFuZeroPinnedPartition_refines_restricted
        partition removed) fineBlock = selected)
    (bits : caiFuPartitionPorts
      (caiFuZeroPinnedPartition partition removed)
        fineBlock → Fin 2) :
    caiFuZeroPinnedSplitFactor partition removed
      selected hselected coarseFactor pinned fineBlock bits =
      ∏ port : caiFuPartitionPorts
          (caiFuZeroPinnedPartition partition removed)
            fineBlock,
        if bits port = pinned
            (caiFuFinePortToCoarsePort
              (caiFuZeroPinnedPartition partition removed)
              (caiFuRestrictedPartition partition removed)
              (caiFuZeroPinnedPartition_refines_restricted
                partition removed)
              fineBlock selected hblock port)
        then 1 else 0 := by
  simp only [caiFuZeroPinnedSplitFactor, hblock,
    dite_true]

/-- Nonzero value of a selected singleton factor forces its port
to the selected zero-slice pin. -/
theorem caiFuZeroPinnedSplitFactor_selected_pins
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
    (fineBlock : Quotient
      (caiFuZeroPinnedPartition partition removed))
    (hblock : caiFuPartitionQuotientMap
      (caiFuZeroPinnedPartition partition removed)
      (caiFuRestrictedPartition partition removed)
      (caiFuZeroPinnedPartition_refines_restricted
        partition removed) fineBlock = selected)
    (bits : caiFuPartitionPorts
      (caiFuZeroPinnedPartition partition removed)
        fineBlock → Fin 2)
    (hvalue : caiFuZeroPinnedSplitFactor partition removed
      selected hselected coarseFactor pinned fineBlock
        bits ≠ 0)
    (port : caiFuPartitionPorts
      (caiFuZeroPinnedPartition partition removed)
        fineBlock) :
    bits port = pinned
      (caiFuFinePortToCoarsePort
        (caiFuZeroPinnedPartition partition removed)
        (caiFuRestrictedPartition partition removed)
        (caiFuZeroPinnedPartition_refines_restricted
          partition removed)
        fineBlock selected hblock port) := by
  rw [caiFuZeroPinnedSplitFactor_selected_value
    partition removed selected hselected
    coarseFactor pinned fineBlock hblock] at hvalue
  by_contra hbad
  apply hvalue
  exact Finset.prod_eq_zero (Finset.mem_univ port)
    (ite_eq_right hbad)

/-- The selected split factors satisfy Cai–Fu's coherent-pin
alternative whenever the pin is one of the chosen antipodal pair.
-/
theorem caiFuZeroPinnedSplitFactor_selected_compatible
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
    (pinned alpha beta : caiFuPartitionPorts
      (caiFuRestrictedPartition partition removed)
        selected → Fin 2)
    (hpair : pinned = alpha ∨ pinned = beta) :
    CaiFuFineFactorPairCompatible
      (caiFuZeroPinnedPartition partition removed)
      (caiFuRestrictedPartition partition removed)
      (caiFuZeroPinnedPartition_refines_restricted
        partition removed)
      (caiFuZeroPinnedSplitFactor partition removed
        selected hselected coarseFactor pinned)
      selected alpha beta := by
  left
  refine ⟨pinned, hpair, ?_⟩
  intro fineBlock hblock bits hvalue port
  exact caiFuZeroPinnedSplitFactor_selected_pins
    partition removed selected hselected
    coarseFactor pinned fineBlock hblock
    bits hvalue port

/-- On an unaffected fine block, the candidate factor is the old
restricted factor pulled back along the physical-port equivalence.
-/
theorem caiFuZeroPinnedSplitFactor_other_value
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
    (fineBlock : Quotient
      (caiFuZeroPinnedPartition partition removed))
    (hother : caiFuPartitionQuotientMap
      (caiFuZeroPinnedPartition partition removed)
      (caiFuRestrictedPartition partition removed)
      (caiFuZeroPinnedPartition_refines_restricted
        partition removed) fineBlock ≠ selected)
    (bits : caiFuPartitionPorts
      (caiFuZeroPinnedPartition partition removed)
        fineBlock → Fin 2) :
    caiFuZeroPinnedSplitFactor partition removed
      selected hselected coarseFactor pinned fineBlock bits =
    coarseFactor
      (caiFuPartitionQuotientMap
        (caiFuZeroPinnedPartition partition removed)
        (caiFuRestrictedPartition partition removed)
        (caiFuZeroPinnedPartition_refines_restricted
          partition removed) fineBlock)
      (fun port => bits
        ((caiFuZeroPinnedOutsidePortEquiv
          partition removed selected hselected
          fineBlock hother).symm port)) := by
  simp only [caiFuZeroPinnedSplitFactor, hother,
    dite_false]

/-- A selected fine quotient block has only one physical port.
Consequently it never owes a two-point primitive anchor. -/
theorem caiFuZeroPinnedSelectedBlock_singleton
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    (selected : Quotient
      (caiFuRestrictedPartition partition removed))
    (hselected : caiFuRestrictedQuotientMap
      partition removed selected =
        Quotient.mk partition removed)
    (fineBlock : Quotient
      (caiFuZeroPinnedPartition partition removed))
    (hblock : caiFuPartitionQuotientMap
      (caiFuZeroPinnedPartition partition removed)
      (caiFuRestrictedPartition partition removed)
      (caiFuZeroPinnedPartition_refines_restricted
        partition removed) fineBlock = selected)
    (first second : caiFuPartitionPorts
      (caiFuZeroPinnedPartition partition removed)
        fineBlock) :
    first = second := by
  have hcoarse : Quotient.mk
      (caiFuRestrictedPartition partition removed)
        first.val = selected := by
    calc
      Quotient.mk
          (caiFuRestrictedPartition partition removed)
            first.val =
          caiFuPartitionQuotientMap
            (caiFuZeroPinnedPartition partition removed)
            (caiFuRestrictedPartition partition removed)
            (caiFuZeroPinnedPartition_refines_restricted
              partition removed)
            (Quotient.mk
              (caiFuZeroPinnedPartition partition removed)
                first.val) := rfl
      _ = caiFuPartitionQuotientMap
            (caiFuZeroPinnedPartition partition removed)
            (caiFuRestrictedPartition partition removed)
            (caiFuZeroPinnedPartition_refines_restricted
              partition removed) fineBlock := by
          rw [first.property]
      _ = selected := hblock
  have hrelated : (caiFuZeroPinnedPartition
      partition removed).r first.val second.val :=
    Quotient.exact
      (first.property.trans second.property.symm)
  exact Subtype.ext
    (caiFuZeroPinnedPartition_selected_discrete
      partition removed selected hselected
      first.val second.val hcoarse hrelated)

/-- An outside candidate factor inherits its genuine antipodal
anchor from the corresponding unchanged restricted factor. -/
theorem caiFuZeroPinnedSplitFactor_other_anchor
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
    (fineBlock : Quotient
      (caiFuZeroPinnedPartition partition removed))
    (hother : caiFuPartitionQuotientMap
      (caiFuZeroPinnedPartition partition removed)
      (caiFuRestrictedPartition partition removed)
      (caiFuZeroPinnedPartition_refines_restricted
        partition removed) fineBlock ≠ selected)
    (hanchor : CaiFuAntipodalTwoPointAnchor
      (coarseFactor
        (caiFuPartitionQuotientMap
          (caiFuZeroPinnedPartition partition removed)
          (caiFuRestrictedPartition partition removed)
          (caiFuZeroPinnedPartition_refines_restricted
            partition removed) fineBlock))) :
    CaiFuAntipodalTwoPointAnchor
      (caiFuZeroPinnedSplitFactor partition removed
        selected hselected coarseFactor pinned fineBlock) := by
  let equiv := caiFuZeroPinnedOutsidePortEquiv
    partition removed selected hselected fineBlock hother
  have hreindexed := caiFuAntipodalAnchor_reindex
    equiv
    (coarseFactor
      (caiFuPartitionQuotientMap
        (caiFuZeroPinnedPartition partition removed)
        (caiFuRestrictedPartition partition removed)
        (caiFuZeroPinnedPartition_refines_restricted
          partition removed) fineBlock))
    hanchor
  have htable : caiFuZeroPinnedSplitFactor
      partition removed selected hselected
        coarseFactor pinned fineBlock =
      (fun bits => coarseFactor
        (caiFuPartitionQuotientMap
          (caiFuZeroPinnedPartition partition removed)
          (caiFuRestrictedPartition partition removed)
          (caiFuZeroPinnedPartition_refines_restricted
            partition removed) fineBlock)
        (fun port => bits (equiv.symm port))) := by
    funext bits
    exact caiFuZeroPinnedSplitFactor_other_value
      partition removed selected hselected
      coarseFactor pinned fineBlock hother bits
  rw [htable]
  exact hreindexed

/-- Every non-singleton candidate split factor has an antipodal
anchor. Selected fine blocks are singleton; outside blocks inherit
the anchor of their unchanged old primitive factor. -/
theorem CaiFuPrimitivePresentation.zeroPinnedSplitFactor_anchor
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port)
    (selected : Quotient
      (caiFuRestrictedPartition
        presentation.partition removed))
    (hselected : caiFuRestrictedQuotientMap
      presentation.partition removed selected =
        Quotient.mk presentation.partition removed)
    (pinned : caiFuPartitionPorts
      (caiFuRestrictedPartition
        presentation.partition removed) selected → Fin 2)
    (fineBlock : Quotient
      (caiFuZeroPinnedPartition
        presentation.partition removed))
    (hnontrivial : ∃ firstPort secondPort :
      caiFuPartitionPorts
        (caiFuZeroPinnedPartition
          presentation.partition removed) fineBlock,
        firstPort ≠ secondPort) :
    CaiFuAntipodalTwoPointAnchor
      (caiFuZeroPinnedSplitFactor
        presentation.partition removed selected hselected
        (presentation.deletedFactor removed 0)
        pinned fineBlock) := by
  classical
  let fine := caiFuZeroPinnedPartition
    presentation.partition removed
  let coarse := caiFuRestrictedPartition
    presentation.partition removed
  let hcontains : ∀ {first second : {port : Port //
      port ≠ removed}}, fine.r first second →
        coarse.r first second :=
    fun {_ _} h =>
      caiFuZeroPinnedPartition_refines_restricted
        presentation.partition removed h
  let map := caiFuPartitionQuotientMap fine coarse hcontains
  by_cases hblock : map fineBlock = selected
  · obtain ⟨first, second, hne⟩ := hnontrivial
    exact False.elim (hne
      (caiFuZeroPinnedSelectedBlock_singleton
        presentation.partition removed selected
        hselected fineBlock hblock first second))
  · let coarseBlock := map fineBlock
    have hotherOld : caiFuRestrictedQuotientMap
        presentation.partition removed coarseBlock ≠
          Quotient.mk presentation.partition removed := by
      intro heq
      exact hblock
        ((caiFuRestrictedQuotientMap_injective
          presentation.partition removed)
          (heq.trans hselected.symm))
    let equiv := caiFuZeroPinnedOutsidePortEquiv
      presentation.partition removed selected
      hselected fineBlock hblock
    obtain ⟨first, second, hne⟩ := hnontrivial
    have hcoarseNontrivial :
        ∃ firstPort secondPort :
          caiFuPartitionPorts coarse coarseBlock,
          firstPort ≠ secondPort :=
      ⟨equiv first, equiv second,
        fun heq => hne (equiv.injective heq)⟩
    have hanchor : CaiFuAntipodalTwoPointAnchor
        (presentation.deletedFactor removed 0 coarseBlock) := by
      simpa only [CaiFuPrimitivePresentation.deletedFactor,
        hotherOld, dite_false] using
        presentation.otherDeletedFactor_anchor
          removed coarseBlock hotherOld
          hcoarseNontrivial
    exact caiFuZeroPinnedSplitFactor_other_anchor
      presentation.partition removed selected hselected
      (presentation.deletedFactor removed 0)
      pinned fineBlock hblock hanchor

end SymPlGH.Bridge
