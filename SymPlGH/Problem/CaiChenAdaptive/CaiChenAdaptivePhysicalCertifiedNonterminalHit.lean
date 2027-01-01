module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedNonterminalReturn

/-!
# Certified supported nonterminal cache hit

A physical extension supplies a supported tuple for the checked
Mal'tsev frame. An exact partial-cache hit then supplies the complete
weighted type at the current append-only registry. No completeness
assumption is made about other cache entries.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- A selected physical extension is a supported full row matching
the queried prefix. The prefix-length hypothesis is a stack-shape
resource; the typed witness itself carries no support assertion. -/
theorem publicAdaptivePhysicalExtensionProgram_supported_target
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (base : CheckedRawCSP L × ℕ)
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
    (pre : List (Fin d))
    (hle : pre.length ≤
      originalMarginalPrefixArity P L base)
    (cache : List (List (List (Fin d))))
    (printed : List (List P.K))
    (hsome : (publicAdaptivePhysicalExtensionProgram
      P L default operation).run
        (((base, ((markers, rows), pre)), cache),
          printed) ≠ none) :
    ∃ target : Fin
        (originalMarginalPrefixArity P L base) → Fin d,
      OriginalMarginalRowSupported P L base target ∧
        (List.ofFn target).take pre.length = pre := by
  let n := originalMarginalPrefixArity P L base
  let typedRow :=
    pre ++ List.replicate (n - pre.length) default
  have htypedLength : typedRow.length = n := by
    simp only [typedRow, List.length_append,
      List.length_replicate]
    omega
  let typedTarget := malTsevRowTuple default n typedRow
  have htypedPre :
      (List.ofFn typedTarget).take pre.length = pre := by
    rw [malTsevRowTuple_ofFn default typedRow
      htypedLength]
    simp only [typedRow, List.take_append_of_le_length
      (le_refl pre.length), List.take_length]
  cases houtput : (publicAdaptivePhysicalExtensionProgram
      P L default operation).run
        (((base, ((markers, rows), pre)), cache),
          printed) with
  | none => exact False.elim (hsome houtput)
  | some fullRow =>
      have hphysical :
          (prefixExtensionProgram d default operation).run
            ((markers, rows), pre) = some fullRow := by
        simpa only [publicAdaptivePhysicalExtensionProgram_run]
          using houtput
      obtain ⟨hrowLength, hsupport, hprefix⟩ :=
        prefixExtensionProgram_sound default operation
          hmalTsev
          (OriginalMarginalRowSupported P L base)
          hpreserves markers hlen rows hrows hframe
          pre typedTarget htypedPre fullRow hphysical
      refine ⟨malTsevRowTuple default n fullRow,
        hsupport, ?_⟩
      rw [malTsevRowTuple_ofFn default fullRow
        hrowLength]
      exact hprefix

end SymPlGH.Problem.CaiChen
