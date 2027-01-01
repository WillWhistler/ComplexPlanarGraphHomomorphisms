module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedEnteredFinal

/-!
# Certified physical-only entered action

An entered frame advances by physical stack operations. Its
transition does not inspect the weighted scalar query, so the
entered-frame theorems apply to the source-paid controller.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The physical-only entered transition preserves the projected
certified fold state. The scalar program is used solely to invoke
the entered-branch lemmas; its values are never queried. -/
theorem publicAdaptivePhysicalEnteredStepProgram_certified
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
    (rest : List (PhysicalTypeStackFrame d))
    (cache : List (List (List (Fin d))))
    (lastRow : List (Fin d))
    (hstate : IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        ((base, (markers, rows)),
          (printed, ((frame :: rest, cache), lastRow))))
    (hentered : frame.1 = true) :
    IsCertifiedAdaptivePhysicalFoldState
      P L base hcount markers rows default operation
        ((base, (markers, rows)),
          (publicAdaptivePhysicalEnteredStepProgram P default).run
            (printed, ((frame :: rest, cache), lastRow))) := by
  cases hpending : frame.2.2.1 with
  | nil =>
      have h :=
        publicAdaptivePhysicalStepProgram_certified_entered_final
          P L default operation hmalTsev scalar
          base hcount hpreserves markers hlen rows
          hrows hframe printed frame rest cache
          lastRow hstate hentered hpending
      rw [publicAdaptivePhysicalStepProgram_run_entered
        P L default operation scalar
          (base, (markers, rows)) printed frame rest
          cache lastRow hentered] at h
      exact h
  | cons value remaining =>
      have h :=
        publicAdaptivePhysicalStepProgram_certified_entered_pending
          P L default operation scalar base hcount
          markers rows printed frame rest cache lastRow
          hstate hentered value remaining hpending
      rw [publicAdaptivePhysicalStepProgram_run_entered
        P L default operation scalar
          (base, (markers, rows)) printed frame rest
          cache lastRow hentered] at h
      exact h

end SymPlGH.Problem.CaiChen
