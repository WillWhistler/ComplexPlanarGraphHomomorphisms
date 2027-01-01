module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorPrefixQuery
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidSuccessorAdaptiveRayQuery

/-!
# Stack-aware supported-prefix query under paper BO

Mal'tsev completion produces a supported full tuple, and paper-BO
registration assigns its physical ray name.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under the paper's Block Orthogonality, the supported-prefix query returns a correctly typed
    answer. -/
theorem sourcePaidSuccessorPrefixQueryProgram_typed_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (hmalTsev : IsMalTsev operation)
    (capConstant capExponent : ℕ)
    (hexact : ∀ (source : SourcePaidPacketStackSource P L
          fallback operation)
        (pre : List (Fin d)),
      (pre.length + 1) + source.val.2.length =
        source.val.1.val.variableCount →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run (source, pre) =
        List.ofFn (fun colour : Fin d =>
          suffixMarginal (rawListWeight L source.val.1)
            source.val.2.length (pre ++ [colour])))
    (source : SourcePaidPacketStackSource P L fallback operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source + 1) + source.val.2.length =
          source.val.1.val.variableCount)
    (hpreserves : PreservesRelation operation
      (SourcePaidSuccessorRowSupported P L fallback operation
        source))
    (markers : List Unit)
    (hlen : markers.length =
      sourcePaidSuccessorPrefixArity P L fallback operation
        source)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = sourcePaidSuccessorPrefixArity P L fallback
        operation source)
    (hframe : MalTsevFrame
      (SourcePaidSuccessorRowSupported P L fallback operation
        source)
      (fun tuple => List.ofFn tuple ∈ rows))
    (pre : List (Fin d))
    (target : Fin (sourcePaidSuccessorPrefixArity P L fallback
      operation source) → Fin d)
    (hsupported : SourcePaidSuccessorRowSupported P L
      fallback operation source target)
    (hpre : (List.ofFn target).take pre.length = pre)
    (cache : List (List (List (Fin d))))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)) :
    ∃ fullRow : List (Fin d),
      ∃ tuple : Fin (sourcePaidSuccessorPrefixArity P L
        fallback operation source) → Fin d,
      ∃ htuple : nonplanarRowVector
        (originalSplitMarginal P L
          (source.val.1, source.val.2.length) hcount)
        tuple ≠ 0,
        let updated := registry.registerOfPaperBO P L hBO
          (originalSplitMarginal P L
            (source.val.1, source.val.2.length) hcount)
          (originalSplitMarginal_realizable P L
            (source.val.1, source.val.2.length) hcount)
          tuple htuple
        (sourcePaidSuccessorPrefixQueryProgram P L fallback
          operation default capConstant capExponent).run
            (((source, ((markers, rows), pre)), cache),
              registry.rows.map List.ofFn) =
          (some fullRow,
            (updated.1.rows.map List.ofFn,
              (updated.2.val,
                (firstCachedTypeProgram d).run
                  (updated.2,
                    cache[pre.length]?.getD [])))) ∧
        List.ofFn tuple = fullRow ∧
        fullRow.take pre.length = pre := by
  obtain ⟨fullRow, hfullRow⟩ :=
    prefixExtensionProgram_complete default operation
      hmalTsev
      (SourcePaidSuccessorRowSupported P L fallback operation
        source)
      hpreserves markers hlen rows hrows hframe
      pre target hsupported hpre
  obtain ⟨hrowLength, hsupport, hrowPrefix⟩ :=
    prefixExtensionProgram_sound default operation
      hmalTsev
      (SourcePaidSuccessorRowSupported P L fallback operation
        source)
      hpreserves markers hlen rows hrows hframe
      pre target hpre fullRow hfullRow
  let tuple := malTsevRowTuple default
    (sourcePaidSuccessorPrefixArity P L fallback operation
      source) fullRow
  have hprinted : List.ofFn tuple = fullRow :=
    malTsevRowTuple_ofFn default fullRow hrowLength
  have hnonzero : nonplanarRowVector
      (originalSplitMarginal P L
        (source.val.1, source.val.2.length) hcount)
      tuple ≠ 0 := by
    change sourcePaidSuccessorRowValue P L fallback operation
      source tuple ≠ 0 at hsupport
    exact (originalSplitMarginal_row P L
      (source.val.1, source.val.2.length) hcount tuple).symm ▸
        hsupport
  refine ⟨fullRow, tuple, hnonzero, ?_, hprinted,
    hrowPrefix⟩
  simp only [sourcePaidSuccessorPrefixQueryProgram_run,
    hfullRow, Option.getD_some]
  rw [← hprinted]
  exact congrArg (fun result =>
      (some (List.ofFn tuple), result))
    (sourcePaidSuccessorAdaptiveRayQueryProgram_typed_of_paperBO
      P L hBO fallback operation default capConstant
      capExponent hexact source hcount registry tuple
      hnonzero (cache[pre.length]?.getD []))


end SymPlGH.Problem.CaiChen
