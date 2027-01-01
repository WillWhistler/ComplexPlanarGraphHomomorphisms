module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveEnteredCertified
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidAdaptiveCertifiedState

/-!
# Certified source-paid physical-only branches

Empty and entered stacks avoid the weighted successor query. Their
physical transitions preserve the projected certified fold state.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The source-paid step is the identity after the physical stack
has returned to empty. -/
theorem sourcePaidAdaptivePhysicalStepProgram_certified_empty
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (source : SourcePaidPacketStackSource P L fallback operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        source + 1) + source.val.2.length =
          source.val.1.val.variableCount)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (printed : List (List P.K))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hstate : IsCertifiedSourcePaidAdaptiveFoldState P L fallback
      operation source hcount markers rows default
        ((source, (markers, rows)),
          (printed, (([], cache), lastRow)))) :
    IsCertifiedSourcePaidAdaptiveFoldState P L fallback
      operation source hcount markers rows default
        ((sourcePaidAdaptivePhysicalStepProgram P L fallback
          operation default capConstant capExponent).run
            ((source, (markers, rows)),
              (printed, (([], cache), lastRow)))) := by
  simpa only [sourcePaidAdaptivePhysicalStepProgram_run,
    List.head?_nil, Option.isSome_none,
    Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, publicAdaptivePhysicalEnteredStepProgram_run,
    physicalTypeEnteredStepProgram_run_empty]
    using hstate

/-- An entered top frame takes only the physical continuation. -/
theorem sourcePaidAdaptivePhysicalStepProgram_certified_entered
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (hmalTsev : IsMalTsev operation)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (capConstant capExponent : ℕ)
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
      sourcePaidSuccessorPrefixArity P L fallback operation source)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = sourcePaidSuccessorPrefixArity P L fallback
        operation source)
    (hframe : MalTsevFrame
      (SourcePaidSuccessorRowSupported P L fallback operation
        source)
      (fun tuple => List.ofFn tuple ∈ rows))
    (printed : List (List P.K))
    (frame : PhysicalTypeStackFrame d)
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hstate : IsCertifiedSourcePaidAdaptiveFoldState P L fallback
      operation source hcount markers rows default
        ((source, (markers, rows)),
          (printed, ((frame :: rest, cache), lastRow))))
    (hentered : frame.1 = true) :
    IsCertifiedSourcePaidAdaptiveFoldState P L fallback
      operation source hcount markers rows default
        ((sourcePaidAdaptivePhysicalStepProgram P L fallback
          operation default capConstant capExponent).run
            ((source, (markers, rows)),
              (printed, ((frame :: rest, cache), lastRow)))) := by
  have hOld := hstate.2
  have henteredOld :=
    publicAdaptivePhysicalEnteredStepProgram_certified
      P L default operation hmalTsev scalar
      (source.val.1, source.val.2.length) hcount
      hpreserves markers hlen rows hrows hframe
      printed frame rest cache lastRow hOld hentered
  rw [sourcePaidAdaptivePhysicalStepProgram_run]
  simp only [List.head?_cons, Option.isSome_some,
    Option.getD_some, hentered, Bool.not_true,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  exact ⟨rfl, henteredOld⟩

end SymPlGH.Problem.CaiChen
