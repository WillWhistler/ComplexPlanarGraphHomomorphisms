module

public import SymPlGH.Bridge.PaletteActual.PaletteActualRoutedLastPairScheduleItemCount
public import SymPlGH.Bridge.PaletteActual.PaletteActualAnyWidthWordCapBound

/-!
# Every genuine routed-fold prefix fits a polynomial size cap

The typed schedule supplies each decreasing-width permutation. An
induction on the consumed prefix retains a complete actual diagonal at
some width no greater than the source width. Its physical item count
is bounded by the initial count plus one uniform source-width budget
per consumed route table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {F : Type} [Field F] {d : ℕ}
variable {palette : Palette F d} {L : WeightedLanguage F d}

/-- A genuine consumed prefix ends at a bounded dependent width with
linear structural growth. -/
theorem FixedActualCSPRoutingResources.routedSchedule_prefix_itemCount_le
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target)
    (table : (Fin source → Domain d) → F)
    (initial : ActualPaletteFixedWidthOperator palette source)
    (hdiagonal : initial.val.operatorMatrix = Matrix.diagonal table)
    (sourceWidth : ℕ)
    (hsource : source ≤ sourceWidth)
    (consumed remaining : List FinitePermutationTable)
    (hsplit : schedule.stepRouteTables = consumed ++ remaining) :
    ∃ width : ℕ,
      ∃ state : ActualPaletteFixedWidthOperator palette width,
        stateAfter
          (R.routedLastPairTableStepProgram signatureEncoding).run
          initial.asAnyWidth consumed = state.asAnyWidth ∧
        width ≤ sourceWidth ∧
        state.val.itemCount ≤ initial.val.itemCount +
          consumed.length *
            R.routedUniformItemBudget sourceWidth := by
  induction schedule generalizing consumed remaining with
  | done width =>
      cases consumed with
      | nil =>
          exact ⟨width, initial, rfl, hsource, by simp⟩
      | cons head rest =>
          simp [DiagonalIdentificationSchedule.stepRouteTables]
            at hsplit
  | relabel n permutation =>
      cases consumed with
      | nil =>
          exact ⟨n + 1, initial, rfl, hsource, by simp⟩
      | cons head rest =>
          simp [DiagonalIdentificationSchedule.stepRouteTables]
            at hsplit
  | step permutation tail ih =>
      rename_i left target
      cases consumed with
      | nil =>
          exact ⟨left + 2, initial, rfl, hsource, by simp⟩
      | cons head rest =>
          have hcons :
              (⟨left + 1,
                (permutation : Fin (left + 2) →
                  Fin (left + 2))⟩ : FinitePermutationTable) ::
                tail.stepRouteTables =
                  head :: (rest ++ remaining) := by
            simpa only [DiagonalIdentificationSchedule.stepRouteTables,
              List.cons_append] using hsplit
          obtain ⟨hhead, htail⟩ := List.cons.inj hcons
          subst head
          obtain ⟨next, hstep, hnextDiagonal, hnextCount⟩ :=
            R.routedLastPairTableStepProgram_diagonal_itemCount_le
              signatureEncoding left permutation table initial
                hdiagonal
          have hnextWidth : left + 1 ≤ sourceWidth := by
            omega
          obtain ⟨width, state, hstate, hwidth, hcount⟩ :=
            ih (R.routedIdentifyStepTable left permutation table)
              next hnextDiagonal hnextWidth rest remaining htail
          refine ⟨width, state, ?_, hwidth, ?_⟩
          · simpa only [stateAfter, List.foldl_cons,
              hstep] using hstate
          · have hbudget :=
              R.routedStepItemBudget_le_uniform left
                sourceWidth hsource
            simp only [List.length_cons, add_mul, one_mul]
            omega

/-- The polynomial encoded-size cap covers every genuine
prefix of the physical routed schedule when the initial structural
budget is supplied. -/
theorem FixedActualCSPRoutingResources.routedWordPrefixCap_covers_schedule
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target)
    (table : (Fin source → Domain d) → F)
    (initial : ActualPaletteFixedWidthOperator palette source)
    (hdiagonal : initial.val.operatorMatrix = Matrix.diagonal table)
    (initialBudget : ℕ)
    (hinitial : initial.val.itemCount ≤ initialBudget)
    (consumed remaining : List FinitePermutationTable)
    (hsplit : schedule.stepRouteTables = consumed ++ remaining) :
    (actualPaletteAnyWidthOperatorBitEncoding palette
      signatureEncoding).size
        (stateAfter
          (R.routedLastPairTableStepProgram signatureEncoding).run
          initial.asAnyWidth consumed) ≤
      actualPaletteWordPrefixCap palette signatureEncoding
        source initialBudget
        (R.routedUniformItemBudget source)
        schedule.identificationCount := by
  have hlength : consumed.length ≤
      schedule.identificationCount := by
    have h := congrArg List.length hsplit
    rw [schedule.stepRouteTables_length] at h
    simp only [List.length_append] at h
    omega
  obtain ⟨width, state, hstate, hwidth, hcount⟩ :=
    R.routedSchedule_prefix_itemCount_le signatureEncoding
      schedule table initial hdiagonal source (le_refl _)
      consumed remaining hsplit
  have hitem : state.val.itemCount ≤
      initialBudget + schedule.identificationCount *
        R.routedUniformItemBudget source := by
    have hmul := Nat.mul_le_mul_right
      (R.routedUniformItemBudget source) hlength
    omega
  have hsize := actualPaletteFixedWidthOperator_encodedSize_le
    palette signatureEncoding width state
  rw [hstate]
  unfold actualPaletteWordPrefixCap
  exact hsize.trans (by gcongr)

/-- With that source-paid cap, the actual costed fold returns the
uncapped dependent-width diagonal of the typed schedule. -/
theorem FixedActualCSPRoutingResources.routedLastPairCappedScheduleFold_exact_of_budgets
    (R : FixedActualCSPRoutingResources palette L)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    {source target : ℕ}
    (schedule : DiagonalIdentificationSchedule source target)
    (table : (Fin source → Domain d) → F)
    (initial : ActualPaletteFixedWidthOperator palette source)
    (hdiagonal : initial.val.operatorMatrix = Matrix.diagonal table)
    (initialBudget : ℕ)
    (hinitial : initial.val.itemCount ≤ initialBudget) :
    let cap := actualPaletteWordPrefixCap palette
      signatureEncoding source initialBudget
        (R.routedUniformItemBudget source)
        schedule.identificationCount
    ∃ final : ActualPaletteFixedWidthOperator palette target,
      (R.routedLastPairCappedFoldProgram signatureEncoding).run
        ((cap, initial.asAnyWidth), schedule.stepRouteTables) =
          (cap, final.asAnyWidth) ∧
      final.val.operatorMatrix =
        Matrix.diagonal (schedule.physicalStepTable R table) := by
  dsimp only
  apply R.routedLastPairCappedScheduleFold_diagonal
    signatureEncoding schedule table initial hdiagonal
      (actualPaletteWordPrefixCap palette signatureEncoding
        source initialBudget (R.routedUniformItemBudget source)
        schedule.identificationCount)
  intro consumed remaining hsplit
  exact R.routedWordPrefixCap_covers_schedule
    signatureEncoding schedule table initial hdiagonal
      initialBudget hinitial consumed remaining hsplit

end SymPlGH.Bridge
