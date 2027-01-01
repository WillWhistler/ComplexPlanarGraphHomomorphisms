module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDiscreteDeletedGroupedFactor

/-!
# Whole grouped factor after deletion

When a primitive block occupies an entire common block, grouping
commutes exactly with unary contraction after the canonical
physical-port reindexing. This transports the zero side of Cai–Fu
Theorem 3.5's whole-versus-singletons support mismatch.
-/

@[expose] public section

namespace SymPlGH.Bridge

open scoped Classical BigOperators

/-- Unary contraction of a whole primitive common block is the
grouped factor of the actual deleted primitive presentation. -/
theorem CaiFuPrimitivePresentation.wholeDeletedGroupedFactor_value
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      presentation.partition.r first second →
        coarse.r first second)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hrelated : presentation.partition.r survivor removed)
    (hwhole : CaiFuWholeFineBlock presentation.partition
      coarse hcontains (Quotient.mk coarse removed))
    (weight : K)
    (newBits : caiFuPartitionPorts
      (caiFuRestrictedPartition coarse removed)
      (Quotient.mk
        (caiFuRestrictedPartition coarse removed)
          ⟨survivor, hsurvivor⟩) → Fin 2) :
    caiFuGroupedPartitionFactor
        (caiFuRestrictedPartition presentation.partition removed)
        (caiFuRestrictedPartition coarse removed)
        (fun {_ _} h => hcontains h)
        (presentation.deletedFactor removed weight)
        (Quotient.mk
          (caiFuRestrictedPartition coarse removed)
            ⟨survivor, hsurvivor⟩)
        newBits =
      caiFuDeletePortUnary
        (caiFuGroupedPartitionFactor presentation.partition
          coarse hcontains presentation.factor
          (Quotient.mk coarse removed))
        (⟨removed, rfl⟩ : caiFuPartitionPorts coarse
          (Quotient.mk coarse removed)) weight
        (fun oldPort => newBits
          ((caiFuRestrictedSelectedPortEquiv coarse removed
            (Quotient.mk
              (caiFuRestrictedPartition coarse removed)
                ⟨survivor, hsurvivor⟩)
            (Quotient.sound (hcontains hrelated))).symm oldPort)) := by
  classical
  let fine := presentation.partition
  let fineNew := caiFuRestrictedPartition fine removed
  let coarseNew := caiFuRestrictedPartition coarse removed
  let newFineBlock : Quotient fineNew :=
    Quotient.mk fineNew ⟨survivor, hsurvivor⟩
  let newCoarseBlock : Quotient coarseNew :=
    Quotient.mk coarseNew ⟨survivor, hsurvivor⟩
  have hwholeNew : CaiFuWholeFineBlock fineNew coarseNew
      (fun {_ _} h => hcontains h) newCoarseBlock :=
    caiFuWholeFineBlock_restrict fine coarse hcontains
      removed survivor hsurvivor hrelated hwhole
  let oldEquiv := caiFuWholeFinePortEquivAt
    fine coarse hcontains removed hwhole
  let newEquiv := caiFuWholeFinePortEquivAt
    fineNew coarseNew (fun {_ _} h => hcontains h)
      ⟨survivor, hsurvivor⟩ hwholeNew
  let fineSelected := caiFuRestrictedSelectedPortEquiv
    fine removed newFineBlock (Quotient.sound hrelated)
  let coarseSelected := caiFuRestrictedSelectedPortEquiv
    coarse removed newCoarseBlock
      (Quotient.sound (hcontains hrelated))
  have hnewGrouped :
      caiFuGroupedPartitionFactor fineNew coarseNew
          (fun {_ _} h => hcontains h)
          (presentation.deletedFactor removed weight)
          newCoarseBlock newBits =
        presentation.deletedFactor removed weight
          newFineBlock
          (fun port => newBits (newEquiv port)) := by
    exact caiFuGroupedPartitionFactor_eq_comp_wholePortEquiv
      fineNew coarseNew (fun {_ _} h => hcontains h)
      (presentation.deletedFactor removed weight)
      newCoarseBlock newFineBlock rfl
      (caiFuWholeFineBlock_selected_unique
        fineNew coarseNew (fun {_ _} h => hcontains h)
        ⟨survivor, hsurvivor⟩ hwholeNew) newBits
  have holdGrouped :
      caiFuGroupedPartitionFactor fine coarse hcontains
        presentation.factor (Quotient.mk coarse removed) =
      fun bits => presentation.factor
        (Quotient.mk fine removed)
        (fun port => bits (oldEquiv port)) := by
    funext bits
    exact caiFuGroupedPartitionFactor_eq_comp_wholePortEquiv
      fine coarse hcontains presentation.factor
      (Quotient.mk coarse removed)
      (Quotient.mk fine removed) rfl
      (caiFuWholeFineBlock_selected_unique
        fine coarse hcontains removed hwhole) bits
  rw [hnewGrouped, holdGrouped]
  have hselectedFine :
      caiFuRestrictedQuotientMap fine removed newFineBlock =
        Quotient.mk fine removed := Quotient.sound hrelated
  have hselectedFine' :
      caiFuRestrictedQuotientMap presentation.partition
        removed newFineBlock =
          Quotient.mk presentation.partition removed :=
    hselectedFine
  simp only [CaiFuPrimitivePresentation.deletedFactor,
    hselectedFine', dite_true]
  unfold caiFuDeletePortUnary
  apply Finset.sum_congr rfl
  intro state _
  congr 1
  apply congrArg (presentation.factor
    (Quotient.mk fine removed))
  funext oldPort
  let fineRemoved : caiFuPartitionPorts fine
      (Quotient.mk fine removed) := ⟨removed, rfl⟩
  let coarseRemoved : caiFuPartitionPorts coarse
      (Quotient.mk coarse removed) := ⟨removed, rfl⟩
  have hremovedMap : oldEquiv fineRemoved =
      coarseRemoved := Subtype.ext rfl
  by_cases hport : oldPort = fineRemoved
  · subst oldPort
    rw [caiFuFillRemovedPort_removed,
      hremovedMap, caiFuFillRemovedPort_removed]
  · have hcoarseNe : oldEquiv oldPort ≠
        coarseRemoved := by
      intro h
      exact hport (oldEquiv.injective
        (h.trans hremovedMap.symm))
    rw [caiFuFillRemovedPort_other
      fineRemoved oldPort state _ hport,
      caiFuFillRemovedPort_other
        coarseRemoved (oldEquiv oldPort) state _ hcoarseNe]
    change newBits (newEquiv
        (fineSelected.symm ⟨oldPort, hport⟩)) =
      newBits (coarseSelected.symm
        ⟨oldEquiv oldPort, hcoarseNe⟩)
    apply congrArg newBits
    apply coarseSelected.injective
    let newPort := fineSelected.symm ⟨oldPort, hport⟩
    have hsquare := caiFuWholeDeletedPort_square
      fine coarse hcontains removed survivor hsurvivor
      hrelated hwhole hwholeNew newPort
    have hfirst : (fineSelected newPort).val =
        oldPort := by
      exact congrArg Subtype.val
        (fineSelected.apply_symm_apply ⟨oldPort, hport⟩)
    have hmap :
        (coarseSelected (newEquiv newPort)).val =
          oldEquiv oldPort := by
      rw [← hfirst]
      exact hsquare.symm
    have hsubtype :
        coarseSelected (newEquiv newPort) =
          (⟨oldEquiv oldPort, hcoarseNe⟩ :
            {port : caiFuPartitionPorts coarse
              (Quotient.mk coarse removed) //
              port ≠ coarseRemoved}) :=
      Subtype.ext hmap
    simpa only [coarseSelected.apply_symm_apply]
      using hsubtype

/-- The contracted whole grouped factor vanishes at the projected
outside assignment as soon as its matching and differing witness
ports both survive the deletion. -/
theorem CaiFuPrimitivePresentation.wholeDeletedGroupedFactor_outside_zero
    {K Port : Type} [Field K] [Fintype Port]
    {table : (Port → Fin 2) → K}
    (presentation : CaiFuPrimitivePresentation table)
    (coarse : Setoid Port)
    (hcontains : ∀ {first second : Port},
      presentation.partition.r first second →
        coarse.r first second)
    (removed survivor : Port)
    (hsurvivor : survivor ≠ removed)
    (hrelated : presentation.partition.r survivor removed)
    (hwhole : CaiFuWholeFineBlock presentation.partition
      coarse hcontains (Quotient.mk coarse removed))
    (weight : K)
    (alpha antipode outside : caiFuPartitionPorts coarse
      (Quotient.mk coarse removed) → Fin 2)
    (hantipodal : ∀ port,
      alpha port ≠ antipode port)
    (hsupport : ∀ bits,
      caiFuGroupedPartitionFactor presentation.partition
        coarse hcontains presentation.factor
        (Quotient.mk coarse removed) bits ≠ 0 →
      bits = alpha ∨ bits = antipode)
    (same different : caiFuPartitionPorts coarse
      (Quotient.mk coarse removed))
    (hsame : alpha same = outside same)
    (hdifferent : alpha different ≠ outside different)
    (hsameRemoved : same ≠ ⟨removed, rfl⟩)
    (hdifferentRemoved : different ≠ ⟨removed, rfl⟩) :
    caiFuGroupedPartitionFactor
        (caiFuRestrictedPartition presentation.partition removed)
        (caiFuRestrictedPartition coarse removed)
        (fun {_ _} h => hcontains h)
        (presentation.deletedFactor removed weight)
        (Quotient.mk
          (caiFuRestrictedPartition coarse removed)
            ⟨survivor, hsurvivor⟩)
        (fun port => outside
          (caiFuDeletedSelectedCoarsePortToOld coarse
            removed survivor hsurvivor
            (hcontains hrelated) port)) = 0 := by
  classical
  rw [presentation.wholeDeletedGroupedFactor_value
    coarse hcontains removed survivor hsurvivor
      hrelated hwhole weight]
  let coarseNew := caiFuRestrictedPartition coarse removed
  let newBlock : Quotient coarseNew :=
    Quotient.mk coarseNew ⟨survivor, hsurvivor⟩
  let coarseSelected := caiFuRestrictedSelectedPortEquiv
    coarse removed newBlock
      (Quotient.sound (hcontains hrelated))
  have hremaining :
      (fun oldPort => outside
        (caiFuDeletedSelectedCoarsePortToOld coarse
          removed survivor hsurvivor (hcontains hrelated)
          (coarseSelected.symm oldPort))) =
      caiFuWithoutPort
        (⟨removed, rfl⟩ : caiFuPartitionPorts coarse
          (Quotient.mk coarse removed)) outside := by
    funext oldPort
    apply congrArg outside
    apply Subtype.ext
    simp only [caiFuDeletedSelectedCoarsePortToOld_val]
    exact caiFuRestrictedSelectedPortEquiv_symm_val
      coarse removed newBlock
      (Quotient.sound (hcontains hrelated)) oldPort
  rw [hremaining]
  exact caiFuDeletePortUnary_outsideAntipodal_zero
    (caiFuGroupedPartitionFactor presentation.partition
      coarse hcontains presentation.factor
      (Quotient.mk coarse removed))
    alpha antipode outside hantipodal hsupport
    same different ⟨removed, rfl⟩ hsame hdifferent
    hsameRemoved hdifferentRemoved weight

end SymPlGH.Bridge
