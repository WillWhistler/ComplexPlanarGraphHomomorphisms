module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedEnteredFinal

/-!
# Certified return of one exact weighted type row

The terminal and nonterminal hit branches share the same physical
return. An exact duplicate-free child row is appended to the active
parent. Append-only registry growth preserves completed cache rows,
ancestor miss witnesses, and already returned child types. The
source scanner's distinct values provide one free parent slot.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement

/-- Exact return of one child type preserves every mutable component
of the combined fold invariant. The premise that `row` is exact is
supplied by the selected guarded or terminal query branch. -/
theorem certified_adaptive_physical_return
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (old updated : ActualMarginalRayRegistry P f)
    (hprefix : old.rows <+: updated.rows)
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (row : List (Fin d))
    (hcache : IsExactAdaptiveTypeCache P f
      old cache)
    (hstack : IsBoundedPhysicalTypeStack d n
      (frame :: rest))
    (hfresh : AreEnteredAdaptiveFramesFresh P f
      old cache (frame :: rest))
    (haligned : IsAlignedAdaptivePhysicalStack
      P f old
        (fun pre =>
          (physicalPinnedNextValuesProgram
            d default operation).run
              ((markers, rows), pre))
        (frame :: rest))
    (hdepth : IsDepthExactPhysicalTypeStack
      (frame :: rest))
    (hnonterminal : AreEnteredPhysicalFramesNonterminal
      n (frame :: rest))
    (hrowExact : IsExactAdaptiveTypeRow P f updated
      frame.2.1 row)
    (hrowNodup : row.Nodup) :
    let result : AdaptivePhysicalSearchState P :=
      (updated.rows.map List.ofFn,
        (((physicalTypeStackReturnProgram d).run
          (rest, row), cache), row))
    IsExactAdaptivePhysicalSearchState P f updated
      result ∧
    AreEnteredAdaptiveFramesFresh P f updated
      result.2.1.2 result.2.1.1 ∧
    IsAlignedAdaptivePhysicalStack P f updated
      (fun pre =>
        (physicalPinnedNextValuesProgram
          d default operation).run
            ((markers, rows), pre))
      result.2.1.1 ∧
    IsDepthExactPhysicalTypeStack
      result.2.1.1 ∧
    AreEnteredPhysicalFramesNonterminal n
      result.2.1.1 ∧
    result.2.2.Nodup := by
  let nextValues : List (Fin d) → List (Fin d) :=
    fun pre =>
      (physicalPinnedNextValuesProgram
        d default operation).run
          ((markers, rows), pre)
  have hcacheUpdated : IsExactAdaptiveTypeCache
      P f updated cache :=
    hcache.of_registry_prefix P f old updated
      hprefix cache
  have halignedUpdated : IsAlignedAdaptivePhysicalStack
      P f updated nextValues (frame :: rest) :=
    haligned.of_registry_prefix P f old updated
      hprefix nextValues none (frame :: rest)
  have hroom : ∀ parent tail,
      (frame :: rest).drop 1 = parent :: tail →
        parent.2.2.2.length < d := by
    intro parent tail hrest
    simp only [List.drop_one,
      List.tail_cons] at hrest
    subst rest
    exact alignedAdaptivePhysicalStack_parent_room
      P f old nextValues frame parent tail
      haligned
      (physicalPinnedNextValuesProgram_nodup
        d default operation markers rows
        parent.2.1)
  have hstack' : IsBoundedPhysicalTypeStack d n
      ((physicalTypeStackReturnProgram d).run
        (rest, row)) := by
    simpa [physicalTypeStackPopReturnProgram_run] using
      physicalTypeStackPopReturnProgram_preserves_bounded
        d n (frame :: rest) row hstack
        hrowNodup hroom
  have htailFresh : AreEnteredAdaptiveFramesFresh
      P f updated cache rest := by
    have hupdated := hfresh.of_registry_prefix
      P f old updated hprefix cache (frame :: rest)
    intro current hcurrent hentered
    exact hupdated current (by simp [hcurrent])
      hentered
  have hfresh' : AreEnteredAdaptiveFramesFresh
      P f updated cache
        ((physicalTypeStackReturnProgram d).run
          (rest, row)) :=
    htailFresh.of_return P f updated cache rest row
  have haligned' : IsAlignedAdaptivePhysicalStack
      P f updated nextValues
        ((physicalTypeStackReturnProgram d).run
          (rest, row)) :=
    alignedAdaptivePhysicalStack_return_exact_row
      P f updated nextValues frame rest
      halignedUpdated row hrowExact
  have hdepth' : IsDepthExactPhysicalTypeStack
      ((physicalTypeStackReturnProgram d).run
        (rest, row)) := by
    simpa [physicalTypeStackPopReturnProgram_run] using
      physicalTypeStackPopReturnProgram_preserves_depthExact_adaptive
        P f old nextValues frame rest
        haligned hdepth row
  have hnonterminal' :
      AreEnteredPhysicalFramesNonterminal n
        ((physicalTypeStackReturnProgram d).run
          (rest, row)) := by
    simpa [physicalTypeStackPopReturnProgram_run] using
      physicalTypeStackPopReturnProgram_preserves_nonterminal
        (frame :: rest) row hnonterminal
  exact ⟨⟨rfl, hcacheUpdated, hstack'⟩,
    hfresh', haligned', hdepth',
    hnonterminal', hrowNodup⟩

end SymPlGH.Problem.CaiChen
