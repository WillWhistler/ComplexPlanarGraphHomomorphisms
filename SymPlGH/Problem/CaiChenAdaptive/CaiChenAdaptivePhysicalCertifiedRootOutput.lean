module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedCompletion

/-!
# Exact root output of the certified physical search

The certified cache invariant records exact completed rows, but an
empty stack alone does not identify the last returned row. The root
condition below records that identification separately.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- If the physical call stack has finished, its printed registry
and last row name the complete weighted type at the empty prefix. -/
def IsExactAdaptivePhysicalRootOutput
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (state : PublicAdaptivePhysicalFullState P L) : Prop :=
  state.2.2.1.1 = [] →
    ∃ registry : ActualMarginalRayRegistry P
        (originalSplitMarginal P L base hcount),
      state.2.1 = registry.rows.map List.ofFn ∧
      IsExactAdaptiveTypeRow P
        (originalSplitMarginal P L base hcount)
        registry [] state.2.2.2

/-- The empty-frame initializer already returns the empty root type.
For a nonempty frame, the root call has not yet returned. -/
theorem publicAdaptivePhysicalInitialStateProgram_rootExact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (hframe : MalTsevFrame
      (OriginalMarginalRowSupported P L base)
      (fun tuple => List.ofFn tuple ∈ rows)) :
    IsExactAdaptivePhysicalRootOutput P L base hcount
      ((publicAdaptivePhysicalInitialStateProgram
        P L).run (base, (markers, rows))) := by
  rw [publicAdaptivePhysicalInitialStateProgram_run]
  cases rows with
  | nil =>
      intro _
      let registry := ActualMarginalRayRegistry.empty P
        (originalSplitMarginal P L base hcount)
      refine ⟨registry, rfl, ?_⟩
      apply adaptiveUnsupportedType_exact
      intro tuple _
      by_contra hnonzero
      have hsupport : OriginalMarginalRowSupported
          P L base tuple := by
        change originalMarginalRowValue P L base tuple ≠ 0
        rw [originalSplitMarginal_row P L base hcount tuple]
        exact hnonzero
      obtain ⟨witness, hwitness⟩ :=
        hframe.nonempty_of_nonempty tuple hsupport
      cases hwitness
  | cons row rest =>
      simp [IsExactAdaptivePhysicalRootOutput]

/-- A literal physical action cannot empty a stack that still has a
parent below its top frame. -/
theorem AdaptivePhysicalAction.parent_remains
    {d n : ℕ}
    (frame parent : PhysicalTypeStackFrame d)
    (tail : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (after : PhysicalTypeSearchState d)
    (calls misses : ℕ)
    (haction : AdaptivePhysicalAction d n
      ((frame :: parent :: tail, cache), lastRow)
      after calls misses) :
    after.1.1 ≠ [] := by
  cases haction with
  | enter => simp
  | schedule => simp
  | returnWithoutInsert =>
      simp [physicalTypeStackReturnProgram_run]
  | terminal =>
      simp [physicalTypeStackReturnProgram_run]
  | finalize =>
      simp [physicalTypeStackReturnProgram_run]

/-- A physical singleton return carrying an exact row identifies the
root output; the updated cache can differ between hit and insertion
branches. -/
theorem exactAdaptivePhysicalRootOutput_of_return
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (source : (CheckedRawCSP L × ℕ) ×
      (List Unit × List (List (Fin d))))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (cache : List (List (List (Fin d))))
    (row : List (Fin d))
    (hrow : IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L base hcount)
      registry [] row) :
    IsExactAdaptivePhysicalRootOutput P L base hcount
      (source, (registry.rows.map List.ofFn,
        (((physicalTypeStackReturnProgram d).run
          ([], row), cache), row))) := by
  intro _
  exact ⟨registry, rfl, hrow⟩

/-- An entered singleton root can return only after every scanner
child has supplied an exact weighted row. Its final union is the
complete root type. -/
theorem publicAdaptivePhysicalStepProgram_entered_singleton_rootExact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (hpreserves : PreservesRelation operation
      (OriginalMarginalRowSupported P L base))
    (markers : List Unit)
    (hlen : markers.length =
      originalMarginalPrefixArity P L base)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = originalMarginalPrefixArity P L base)
    (hframe : MalTsevFrame
      (OriginalMarginalRowSupported P L base)
      (fun tuple => List.ofFn tuple ∈ rows))
    (printed : List (List P.K))
    (frame : PhysicalTypeStackFrame d)
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hstate : IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        ((base, (markers, rows)),
          (printed, (([frame], cache), lastRow))))
    (hentered : frame.1 = true)
    (hempty :
      ((publicAdaptivePhysicalStepProgram
        P L default operation scalar).run
          ((base, (markers, rows)),
            (printed, (([frame], cache), lastRow)))).2.2.1.1 = []) :
    IsExactAdaptivePhysicalRootOutput P L base hcount
      ((publicAdaptivePhysicalStepProgram
        P L default operation scalar).run
          ((base, (markers, rows)),
            (printed, (([frame], cache), lastRow)))) := by
  obtain ⟨_, registry, hexact, _, haligned,
    hdepth, hnonterminal, _⟩ := hstate
  have hprinted : printed =
      registry.rows.map List.ofFn := hexact.1
  subst printed
  have hpre : frame.2.1 = [] := by
    have hlenPre : frame.2.1.length = 0 := by
      simp only [IsDepthExactPhysicalTypeStack,
        List.length_singleton] at hdepth
      omega
    exact List.length_eq_zero_iff.mp hlenPre
  rw [publicAdaptivePhysicalStepProgram_run_entered
    P L default operation scalar
      (base, (markers, rows))
      (registry.rows.map List.ofFn)
      frame [] cache lastRow hentered] at hempty ⊢
  cases hpending : frame.2.2.1 with
  | nil =>
      have hpreLength : frame.2.1.length <
          originalMarginalPrefixArity P L base :=
        hnonterminal frame (by simp) hentered
      have hchildren : AreExactAdaptiveChildRows P
          (originalSplitMarginal P L base hcount)
          registry frame.2.1
          ((physicalPinnedNextValuesProgram
            d default operation).run
              ((markers, rows), frame.2.1))
          frame.2.2.2 :=
        alignedAdaptivePhysicalTypeFrame_final_children
          P (originalSplitMarginal P L base hcount)
          registry
          (fun pre =>
            (physicalPinnedNextValuesProgram
              d default operation).run
                ((markers, rows), pre))
          frame hentered hpending haligned.1
      have hrow :=
        (originalMarginalSparseTypeUnion_exact
          P L default operation hmalTsev base hcount
          hpreserves markers hlen rows hrows hframe
          registry frame.2.1 hpreLength
          frame.2.2.2 hchildren).1
      intro _
      refine ⟨registry, ?_, ?_⟩
      · simp [publicAdaptivePhysicalEnteredStepProgram_run]
      · rw [publicAdaptivePhysicalEnteredStepProgram_run,
          physicalTypeEnteredStepProgram_run_final
            d default frame [] hpending cache lastRow,
          physicalTypeStackFinalizeProgram_run]
        simpa only [hpre] using hrow
  | cons value remaining =>
      rw [publicAdaptivePhysicalEnteredStepProgram_run,
        physicalTypeEnteredStepProgram_run_pending
          d default frame [] value remaining
            hpending cache lastRow] at hempty
      simp [physicalTypeStackScheduleChildProgram_run,
        hpending] at hempty

/-- An exact guarded nonterminal answer returned from a singleton
root frame is the exact root row. -/
theorem publicAdaptivePhysicalStepProgram_nonterminal_singleton_return_rootExact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (old updated : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (frame : PhysicalTypeStackFrame d)
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hflag : frame.1 = false)
    (hnotterminal : frame.2.1.length ≠ markers.length)
    (full : Option (List (Fin d)))
    (name : ℕ)
    (hit : Option (List (Fin d)))
    (hreturn : full = none ∨ hit.isSome = true)
    (hquery :
      (publicAdaptiveGuardedPrefixQueryProgram
        P L default operation scalar).run
          (((base, ((markers, rows), frame.2.1)),
              cache), old.rows.map List.ofFn) =
        (full, (updated.rows.map List.ofFn,
          (name, hit))))
    (hrow : IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L base hcount)
      updated [] (hit.getD [])) :
    IsExactAdaptivePhysicalRootOutput P L base hcount
      ((publicAdaptivePhysicalStepProgram
        P L default operation scalar).run
          ((base, (markers, rows)),
            (old.rows.map List.ofFn,
              (([frame], cache), lastRow)))) := by
  let source :=
    (((base, ((markers, rows), frame.2.1)), cache),
      old.rows.map List.ofFn)
  let row := hit.getD []
  have hnonterminalRun :
      (publicAdaptivePhysicalNonterminalStepProgram
        P L default operation scalar).run
          (source, ([frame], lastRow)) =
        (updated.rows.map List.ofFn,
          (((physicalTypeStackReturnProgram d).run
            ([], row), cache), row)) := by
    rw [publicAdaptivePhysicalNonterminalStepProgram_run,
      hquery]
    rcases hreturn with hnone | hhit
    · subst full
      simp [row, source]
    · cases hit with
      | none => cases hhit
      | some names =>
          cases full with
          | none => simp [row, source]
          | some fullRow => simp [row, source]
  rw [publicAdaptivePhysicalStepProgram_run_unentered
    P L default operation scalar
      (base, (markers, rows))
      (old.rows.map List.ofFn) frame []
      cache lastRow hflag,
    publicAdaptivePhysicalUnenteredStepProgram_run_top]
  simp only [hnotterminal, decide_false]
  rw [hnonterminalRun]
  exact exactAdaptivePhysicalRootOutput_of_return
    P L base hcount (base, (markers, rows))
    updated cache row (by simpa [row] using hrow)

/-- A resolved terminal singleton return carrying an exact row is
the complete root type. -/
theorem publicAdaptivePhysicalStepProgram_terminal_singleton_return_rootExact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (old updated : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (frame : PhysicalTypeStackFrame d)
    (cache cache' : List (List (List (Fin d))))
    (lastRow row : List (Fin d))
    (hflag : frame.1 = false)
    (hterminal : frame.2.1.length = markers.length)
    (hresolved :
      (publicAdaptiveTerminalGuardedProgram
        P L default operation scalar).run
          (((base, ((markers, rows), frame.2.1)),
            cache), old.rows.map List.ofFn) =
        (updated.rows.map List.ofFn, (cache', row)))
    (hrow : IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L base hcount)
      updated [] row) :
    IsExactAdaptivePhysicalRootOutput P L base hcount
      ((publicAdaptivePhysicalStepProgram
        P L default operation scalar).run
          ((base, (markers, rows)),
            (old.rows.map List.ofFn,
              (([frame], cache), lastRow)))) := by
  rw [publicAdaptivePhysicalStepProgram_run_unentered
    P L default operation scalar
      (base, (markers, rows))
      (old.rows.map List.ofFn) frame []
      cache lastRow hflag,
    publicAdaptivePhysicalUnenteredStepProgram_run_top]
  simp only [hterminal, decide_true]
  rw [publicAdaptivePhysicalTerminalStepProgram_run,
    hresolved]
  exact exactAdaptivePhysicalRootOutput_of_return
    P L base hcount (base, (markers, rows))
    updated cache' row hrow

end SymPlGH.Problem.CaiChen
