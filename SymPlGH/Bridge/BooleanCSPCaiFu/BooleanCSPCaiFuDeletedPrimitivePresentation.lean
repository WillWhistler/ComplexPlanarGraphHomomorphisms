module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuRestrictedFactorTransport

/-!
# Primitive presentation after one-port unary contraction

The selected quotient block becomes its actual unary contraction.
Every other block keeps its old factor after an exact local-port
reindexing. The quotient and anchor transports
provide the ingredients for a primitive presentation of the whole
contracted table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- The explicit factor attached to each restricted primitive block
after one physical port receives `[1, weight]`. -/
noncomputable def CaiFuPrimitivePresentation.deletedFactor
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port) (weight : K)
    (block : Quotient
      (caiFuRestrictedPartition
        presentation.partition removed)) :
    (caiFuPartitionPorts
      (caiFuRestrictedPartition
        presentation.partition removed) block → Fin 2) → K := by
  classical
  by_cases hselected :
      caiFuRestrictedQuotientMap
        presentation.partition removed block =
          Quotient.mk presentation.partition removed
  · let oldRemoved : caiFuPartitionPorts
        presentation.partition
          (Quotient.mk presentation.partition removed) :=
      ⟨removed, rfl⟩
    let localEquiv := caiFuRestrictedSelectedPortEquiv
      presentation.partition removed block hselected
    exact fun bits =>
      caiFuDeletePortUnary
        (presentation.factor
          (Quotient.mk presentation.partition removed))
        oldRemoved weight
        (fun oldPort => bits (localEquiv.symm oldPort))
  · let localEquiv := caiFuRestrictedOtherBlockPortEquiv
      presentation.partition removed block hselected
    exact fun bits =>
      presentation.factor
        (caiFuRestrictedQuotientMap
          presentation.partition removed block)
        (fun oldPort => bits (localEquiv.symm oldPort))

/-- Every nontrivial restricted block of the explicit deleted
presentation retains a genuine antipodal two-point anchor. -/
theorem CaiFuPrimitivePresentation.deletedFactor_anchor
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
    (hnontrivial :
      ∃ firstPort secondPort : caiFuPartitionPorts
          (caiFuRestrictedPartition
            presentation.partition removed) block,
        firstPort ≠ secondPort) :
    CaiFuAntipodalTwoPointAnchor
      (presentation.deletedFactor
        removed weight block) := by
  classical
  by_cases hselected :
      caiFuRestrictedQuotientMap
        presentation.partition removed block =
          Quotient.mk presentation.partition removed
  · simpa [CaiFuPrimitivePresentation.deletedFactor,
      hselected] using
      presentation.selectedDeletedFactor_anchor
        removed survivor hsurvivor hrelated
        weight hweight block hselected
  · simpa [CaiFuPrimitivePresentation.deletedFactor,
      hselected] using
      presentation.otherDeletedFactor_anchor
        removed block hselected hnontrivial

/-- Filling the removed position inside the selected old local
block agrees with filling that physical position globally and then
restricting to the old block. -/
theorem caiFuDeletedSelectedAssignment_eq
    {Port : Type} (partition : Setoid Port)
    (removed : Port)
    (block : Quotient
      (caiFuRestrictedPartition partition removed))
    (hselected : caiFuRestrictedQuotientMap
      partition removed block =
        Quotient.mk partition removed)
    (remaining : {port : Port // port ≠ removed} → Fin 2)
    (state : Fin 2)
    (oldPort : caiFuPartitionPorts partition
      (Quotient.mk partition removed)) :
    let oldRemoved : caiFuPartitionPorts partition
      (Quotient.mk partition removed) := ⟨removed, rfl⟩
    let localEquiv := caiFuRestrictedSelectedPortEquiv
      partition removed block hselected
    caiFuFillRemovedPort oldRemoved state
      (fun oldRest => remaining
        (localEquiv.symm oldRest).val) oldPort =
      caiFuFillRemovedPort removed state remaining
        oldPort.val := by
  classical
  let oldRemoved : caiFuPartitionPorts partition
      (Quotient.mk partition removed) := ⟨removed, rfl⟩
  let localEquiv := caiFuRestrictedSelectedPortEquiv
    partition removed block hselected
  by_cases hport : oldPort = oldRemoved
  · subst oldPort
    simp [oldRemoved]
  · have hval : oldPort.val ≠ removed := by
      intro heq
      apply hport
      apply Subtype.ext
      exact heq
    have hlocalValue :
        (localEquiv.symm ⟨oldPort, hport⟩).val =
          (⟨oldPort.val, hval⟩ :
            {port : Port // port ≠ removed}) := by
      apply Subtype.ext
      exact caiFuRestrictedSelectedPortEquiv_symm_val
        partition removed block hselected
        ⟨oldPort, hport⟩
    change caiFuFillRemovedPort oldRemoved state
        (fun oldRest => remaining
          (localEquiv.symm oldRest).val) oldPort =
      caiFuFillRemovedPort removed state remaining
        oldPort.val
    rw [caiFuFillRemovedPort_other
      oldRemoved oldPort state _ hport,
      caiFuFillRemovedPort_other
        removed oldPort.val state remaining hval]
    exact congrArg remaining hlocalValue

/-- On the selected restricted block, the new factor evaluated at
the physical remaining assignment is exactly the local unary sum
appearing in the global tensor identity. -/
theorem CaiFuPrimitivePresentation.deletedFactor_selected_value
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port) (weight : K)
    (block : Quotient
      (caiFuRestrictedPartition
        presentation.partition removed))
    (hselected : caiFuRestrictedQuotientMap
      presentation.partition removed block =
        Quotient.mk presentation.partition removed)
    (remaining : {port : Port // port ≠ removed} → Fin 2) :
    presentation.deletedFactor removed weight block
        (fun port => remaining port.val) =
      ∑ state : Fin 2,
        (if state = 0 then (1 : K) else weight) *
          presentation.factor
            (Quotient.mk presentation.partition removed)
            (fun oldPort =>
              caiFuFillRemovedPort removed state
                remaining oldPort.val) := by
  classical
  simp only [CaiFuPrimitivePresentation.deletedFactor,
    hselected, dite_true, caiFuDeletePortUnary]
  apply Finset.sum_congr rfl
  intro state _
  congr 1
  apply congrArg
    (presentation.factor
      (Quotient.mk presentation.partition removed))
  funext oldPort
  exact caiFuDeletedSelectedAssignment_eq
    presentation.partition removed block hselected
    remaining state oldPort

/-- An unaffected restricted factor has exactly its old value at
the baseline physical assignment, with no unary contraction. -/
theorem CaiFuPrimitivePresentation.deletedFactor_other_value
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed : Port) (weight : K)
    (block : Quotient
      (caiFuRestrictedPartition
        presentation.partition removed))
    (hother : caiFuRestrictedQuotientMap
      presentation.partition removed block ≠
        Quotient.mk presentation.partition removed)
    (remaining : {port : Port // port ≠ removed} → Fin 2) :
    presentation.deletedFactor removed weight block
        (fun port => remaining port.val) =
      presentation.factor
        (caiFuRestrictedQuotientMap
          presentation.partition removed block)
        (fun oldPort =>
          caiFuFillRemovedPort removed 0 remaining
            oldPort.val) := by
  classical
  simp only [CaiFuPrimitivePresentation.deletedFactor,
    hother, dite_false]
  apply congrArg
    (presentation.factor
      (caiFuRestrictedQuotientMap
        presentation.partition removed block))
  funext oldPort
  have hval : oldPort.val ≠ removed := by
    intro heq
    apply hother
    simpa [heq] using oldPort.property.symm
  let localEquiv := caiFuRestrictedOtherBlockPortEquiv
    presentation.partition removed block hother
  have hlocalValue :
      (localEquiv.symm oldPort).val =
        (⟨oldPort.val, hval⟩ :
          {port : Port // port ≠ removed}) := by
    apply Subtype.ext
    exact caiFuRestrictedOtherBlockPortEquiv_symm_val
      presentation.partition removed block hother
      oldPort
  rw [caiFuFillRemovedPort_other
    removed oldPort.val 0 remaining hval]
  exact congrArg remaining hlocalValue

/-- The exact quotient tensor product after deletion, before the
outer scalar is applied. The selected block contributes the unary
sum, while every other block retains its baseline factor. -/
theorem CaiFuPrimitivePresentation.deletedFactor_product
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hrelated : presentation.partition.r survivor removed)
    (weight : K)
    (remaining : {port : Port // port ≠ removed} → Fin 2) :
    (∏ block : Quotient
        (caiFuRestrictedPartition
          presentation.partition removed),
      presentation.deletedFactor removed weight block
        (fun port => remaining port.val)) =
      (∑ state : Fin 2,
        (if state = 0 then (1 : K) else weight) *
          presentation.factor
            (Quotient.mk presentation.partition removed)
            (fun port => caiFuFillRemovedPort removed state
              remaining port.val)) *
        caiFuOtherBlockFactorProduct
          presentation.partition presentation.factor
          (Quotient.mk presentation.partition removed)
          (caiFuFillRemovedPort removed 0 remaining) := by
  classical
  let restricted := caiFuRestrictedPartition
    presentation.partition removed
  let selected : Quotient presentation.partition :=
    Quotient.mk presentation.partition removed
  let selectedNew : Quotient restricted :=
    Quotient.mk restricted ⟨survivor, hsurvivor⟩
  let equivalence := caiFuRestrictedQuotientEquiv
    presentation.partition removed survivor
    hsurvivor hrelated
  have hselected : caiFuRestrictedQuotientMap
      presentation.partition removed selectedNew = selected := by
    change Quotient.mk presentation.partition survivor =
      Quotient.mk presentation.partition removed
    exact Quotient.sound hrelated
  have hselected_iff (block : Quotient restricted) :
      block = selectedNew ↔
        caiFuRestrictedQuotientMap
          presentation.partition removed block = selected := by
    constructor
    · intro h; exact h ▸ hselected
    · intro h
      exact caiFuRestrictedQuotientMap_injective
        presentation.partition removed (h.trans hselected.symm)
  calc
    (∏ block : Quotient restricted,
      presentation.deletedFactor removed weight block
        (fun port => remaining port.val)) =
      presentation.deletedFactor removed weight selectedNew
          (fun port => remaining port.val) *
        caiFuOtherBlockFactorProduct restricted
          (presentation.deletedFactor removed weight)
          selectedNew remaining := by
        exact caiFuPartitionFactorProduct_splitOne restricted
          (presentation.deletedFactor removed weight)
          selectedNew remaining
    _ = _ := by
      rw [presentation.deletedFactor_selected_value
        removed weight selectedNew hselected remaining]
      congr 1
      unfold caiFuOtherBlockFactorProduct
      calc
        (∏ block : Quotient restricted,
          if block = selectedNew then (1 : K) else
            presentation.deletedFactor removed weight block
              (fun port => remaining port.val)) =
          ∏ block : Quotient restricted,
            if caiFuRestrictedQuotientMap
                presentation.partition removed block = selected
            then (1 : K) else
              presentation.factor
                (caiFuRestrictedQuotientMap
                  presentation.partition removed block)
                (fun port => caiFuFillRemovedPort removed 0
                  remaining port.val) := by
            apply Finset.prod_congr rfl
            intro block _
            by_cases hblock : block = selectedNew
            · simp [hblock, hselected]
            · have hother : caiFuRestrictedQuotientMap
                  presentation.partition removed block ≠ selected := by
                intro h
                exact hblock ((hselected_iff block).mpr h)
              simp only [hblock, hother, ite_false]
              exact presentation.deletedFactor_other_value
                removed weight block hother remaining
        _ = ∏ block : Quotient presentation.partition,
            if block = selected then (1 : K) else
              presentation.factor block
                (fun port => caiFuFillRemovedPort removed 0
                  remaining port.val) := by
            exact Equiv.prod_comp equivalence
              (fun block : Quotient presentation.partition =>
                if block = selected then (1 : K) else
                  presentation.factor block
                    (fun port => caiFuFillRemovedPort removed 0
                      remaining port.val))

/-- Exact primitive presentation of the whole contracted signature
when the deleted port's block has a survivor. The two-point anchor
on the selected factor needs a nonzero unary weight. -/
noncomputable def CaiFuPrimitivePresentation.deletePort
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hrelated : presentation.partition.r survivor removed)
    (weight : K) (hweight : weight ≠ 0) :
    CaiFuPrimitivePresentation
      (caiFuDeletePortUnary table removed weight) where
  partition := caiFuRestrictedPartition
    presentation.partition removed
  scalar := presentation.scalar
  factor := presentation.deletedFactor removed weight
  table_eq := by
    intro remaining
    rw [presentation.deletePort_tensorIdentity removed weight
      remaining]
    rw [presentation.deletedFactor_product removed survivor
      hsurvivor hrelated weight remaining]
    ring
  nontrivial_anchor := by
    intro block hnontrivial
    exact presentation.deletedFactor_anchor
      removed survivor hsurvivor hrelated
      weight hweight block hnontrivial

end SymPlGH.Bridge
