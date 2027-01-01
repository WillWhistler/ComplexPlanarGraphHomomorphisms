module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMiddleStarAssignmentEquiv
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMiddleStarFlatValue
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuStarInternalSum

/-!
# Read the original Cai–Fu table on the physical middle-star fill

The planar collar schedule's literal physical assignment reads the
distinguished first bit, the selected survivor bit, and exactly one
colour on every other tail port. The closed-port assignment
equivalence transfers it to the compatible-case binary-core sum.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- The physical filled assignment reads the selected survivor and
all closed tail ports exactly as `caiFuFillRemovedPort` does. -/
theorem middleStarPhysicalTail_eq_fillRemoved
    (before after : ℕ)
    (boundary : Fin 2 → Fin 2)
    (beforeBits : Fin before → Fin 2)
    (afterBits : Fin after → Fin 2) :
    (fun tail =>
      middleStarPhysicalFill before after boundary
        beforeBits afterBits
          (middleStarTailSlot before after tail)) =
      caiFuFillRemovedPort
        (middleStarTailSurvivor before after)
        (boundary 1)
        (middleStarClosedAssignmentEquiv before after
          (beforeBits, afterBits)) := by
  funext tail
  let survivor := middleStarTailSurvivor before after
  let slotEquiv := middleStarClosedSlotEquiv before after
  let assignment := middleStarClosedAssignmentEquiv
    before after (beforeBits, afterBits)
  by_cases hsurvivor : tail = survivor
  · subst tail
    rw [middleStarTailSlot_survivor,
      ← middleStarFill_eq_physical,
      middleStarFill_survivor,
      caiFuFillRemovedPort_removed]
  · obtain ⟨slot, hslot⟩ :=
      slotEquiv.surjective ⟨tail, hsurvivor⟩
    cases slot with
    | inl j =>
        have htail : middleStarTailBefore before after j =
            tail :=
          (middleStarClosedSlotEquiv_before before after j).symm.trans
            (congrArg Subtype.val hslot)
        subst tail
        have hne : middleStarTailBefore before after j ≠
            survivor := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [middleStarTailBefore,
            middleStarTailSurvivor] at hv
          omega
        have hslot' : slotEquiv (Sum.inl j) =
            (⟨middleStarTailBefore before after j, hne⟩ :
              {tail : Fin (middleStarTailCount before after) //
                tail ≠ survivor}) := by
          apply Subtype.ext
          exact middleStarClosedSlotEquiv_before before after j
        rw [middleStarTailSlot_before,
          ← middleStarFill_eq_physical,
          middleStarFill_before,
          caiFuFillRemovedPort_other]
        change beforeBits j = assignment
          ⟨middleStarTailBefore before after j, hne⟩
        rw [← hslot']
        exact (middleStarClosedAssignmentEquiv_before
          before after beforeBits afterBits j).symm
    | inr j =>
        have htail : middleStarTailAfter before after j =
            tail :=
          (middleStarClosedSlotEquiv_after before after j).symm.trans
            (congrArg Subtype.val hslot)
        subst tail
        have hne : middleStarTailAfter before after j ≠
            survivor := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [middleStarTailAfter,
            middleStarTailSurvivor] at hv
          omega
        have hslot' : slotEquiv (Sum.inr j) =
            (⟨middleStarTailAfter before after j, hne⟩ :
              {tail : Fin (middleStarTailCount before after) //
                tail ≠ survivor}) := by
          apply Subtype.ext
          exact middleStarClosedSlotEquiv_after before after j
        rw [middleStarTailSlot_after,
          ← middleStarFill_eq_physical,
          middleStarFill_after,
          caiFuFillRemovedPort_other]
        change afterBits j = assignment
          ⟨middleStarTailAfter before after j, hne⟩
        rw [← hslot']
        exact (middleStarClosedAssignmentEquiv_after
          before after beforeBits afterBits j).symm

/-- The original constraint in the physical collar sum is exactly
the compatible-case original table with a pinned survivor bit. -/
theorem middleStarStandardSource_physicalFill
    {K : Type} [Field K]
    (before after : ℕ)
    (original : Fin 2 →
      (Fin (middleStarTailCount before after) → Fin 2) → K)
    (boundary : Fin 2 → Fin 2)
    (beforeBits : Fin before → Fin 2)
    (afterBits : Fin after → Fin 2) :
    middleStarStandardSource before after original
        (middleStarPhysicalFill before after boundary
          beforeBits afterBits) =
      original (boundary 0)
        (caiFuFillRemovedPort
          (middleStarTailSurvivor before after)
          (boundary 1)
          (middleStarClosedAssignmentEquiv before after
            (beforeBits, afterBits))) := by
  have hfirst :
      middleStarPhysicalFill before after boundary
          beforeBits afterBits
          (middleStarFirst before after) = boundary 0 := by
    rw [← middleStarFill_eq_physical,
      middleStarFill_first]
  simp only [middleStarStandardSource, hfirst]
  rw [middleStarPhysicalTail_eq_fillRemoved]

/-- The two physical unary-product blocks are the product over every
closed tail port, with the same normalized `[1,w]` factor. -/
theorem middleStarProbeProduct_eq_closedProduct
    {K : Type} [Field K]
    (before after : ℕ)
    (weight : Fin (middleStarTailCount before after) → K)
    (beforeBits : Fin before → Fin 2)
    (afterBits : Fin after → Fin 2) :
    (∏ j : Fin before,
      middleStarBeforeProbe before after weight j
        (beforeBits j)) *
      (∏ j : Fin after,
        middleStarAfterProbe before after weight j
          (afterBits j)) =
      ∏ port :
          {tail : Fin (middleStarTailCount before after) //
            tail ≠ middleStarTailSurvivor before after},
        if (middleStarClosedAssignmentEquiv before after
              (beforeBits, afterBits)) port = 0 then
          1 else weight port.val := by
  classical
  let slotEquiv := middleStarClosedSlotEquiv before after
  let assignment := middleStarClosedAssignmentEquiv
    before after (beforeBits, afterBits)
  let factor : Fin before ⊕ Fin after → K
    | .inl j => middleStarBeforeProbe before after weight j
        (beforeBits j)
    | .inr j => middleStarAfterProbe before after weight j
        (afterBits j)
  have hfactor (slot : Fin before ⊕ Fin after) :
      factor slot =
        if assignment (slotEquiv slot) = 0 then 1 else
          weight (slotEquiv slot).val := by
    cases slot with
    | inl j =>
        simp [factor, assignment, slotEquiv,
          middleStarBeforeProbe,
          middleStarClosedAssignmentEquiv_before,
          middleStarClosedSlotEquiv_before]
    | inr j =>
        simp [factor, assignment, slotEquiv,
          middleStarAfterProbe,
          middleStarClosedAssignmentEquiv_after,
          middleStarClosedSlotEquiv_after]
  calc
    _ = ∏ slot : Fin before ⊕ Fin after,
          factor slot := by
        rw [Fintype.prod_sum_type]
    _ = _ := Fintype.prod_equiv slotEquiv factor
      (fun port => if assignment port = 0 then 1 else
        weight port.val) hfactor

/-- The physical before/after collar sum is the internal-port sum
used by the compatible-case binary star, with the exact original
table at its two retained boundary bits. -/
theorem middleStarContract_eq_internalStar
    {K : Type} [Field K]
    (before after : ℕ)
    (original : Fin 2 →
      (Fin (middleStarTailCount before after) → Fin 2) → K)
    (weight : Fin (middleStarTailCount before after) → K)
    (boundary : Fin 2 → Fin 2) :
    middleStarContract before after
        (middleStarStandardSource before after original)
        (middleStarBeforeProbe before after weight)
        (middleStarAfterProbe before after weight)
        boundary =
      ∑ internal :
          ({tail : Fin (middleStarTailCount before after) //
            tail ≠ middleStarTailSurvivor before after} → Fin 2),
        (∏ port :
            {tail : Fin (middleStarTailCount before after) //
              tail ≠ middleStarTailSurvivor before after},
            if internal port = 0 then 1 else weight port.val) *
          original (boundary 0)
            (caiFuFillRemovedPort
              (middleStarTailSurvivor before after)
              (boundary 1) internal) := by
  classical
  rw [middleStarContract_eq_physicalSum]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    (middleStarClosedAssignmentEquiv before after)
    (fun pair =>
      ((∏ j : Fin before,
        middleStarBeforeProbe before after weight j
          (pair.1 j)) *
        (∏ j : Fin after,
          middleStarAfterProbe before after weight j
            (pair.2 j))) *
        middleStarStandardSource before after original
          (middleStarPhysicalFill before after boundary
            pair.1 pair.2))
    (fun internal =>
      (∏ port :
          {tail : Fin (middleStarTailCount before after) //
            tail ≠ middleStarTailSurvivor before after},
          if internal port = 0 then 1 else weight port.val) *
        original (boundary 0)
          (caiFuFillRemovedPort
            (middleStarTailSurvivor before after)
            (boundary 1) internal))
    (by
      intro pair
      rcases pair with ⟨beforeBits, afterBits⟩
      rw [middleStarProbeProduct_eq_closedProduct,
        middleStarStandardSource_physicalFill])

end SymPlGH.Bridge
