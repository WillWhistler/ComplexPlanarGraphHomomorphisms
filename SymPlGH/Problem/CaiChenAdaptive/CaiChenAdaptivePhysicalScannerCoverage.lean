module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveSparseTypeUnion
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalPinnedScanner
public import SymPlGH.Problem.Nonplanar.NonplanarCSPMarginalTypedRayRegistry

/-!
# Physical scanner coverage of weighted continuations

The Mal'tsev scanner is built from support only. A nonzero weighted
row is supported, so its next domain value appears in the scanner's
physical list. This is the coverage premise needed by sparse
weighted-ray union at an exhausted stack frame.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement

/-- Every actual nonzero row extending a nonterminal prefix has its
next domain value in the source-paid physical scanner output. No
weighted class-label oracle is needed for this support fact. -/
theorem originalMarginalPinnedScanner_covers_nonzero
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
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
    (pre : List (Fin d))
    (hpreLength : pre.length <
      originalMarginalPrefixArity P L base)
    (tuple : Fin
      (originalMarginalPrefixArity P L base) → Fin d)
    (hnonzero : nonplanarRowVector
      (originalSplitMarginal P L base hcount)
        tuple ≠ 0)
    (hpre : (List.ofFn tuple).take
      pre.length = pre) :
    tuple ⟨pre.length, hpreLength⟩ ∈
      (physicalPinnedNextValuesProgram
        d default operation).run
          ((markers, rows), pre) := by
  have hsupported : OriginalMarginalRowSupported
      P L base tuple := by
    change originalMarginalRowValue P L base tuple ≠ 0
    rw [originalSplitMarginal_row P L base hcount tuple]
    exact hnonzero
  let value := tuple ⟨pre.length, hpreLength⟩
  have hchildPrefix :
      (List.ofFn tuple).take
        (pre ++ [value]).length =
          pre ++ [value] := by
    have htake := List.take_succ_eq_append_getElem
      (l := List.ofFn tuple)
      (i := pre.length)
      (by simpa using hpreLength)
    simpa [value, hpre] using htake
  have hmem := label_mem_prefixType
    (OriginalMarginalRowSupported P L base)
    (fun _ => default) (pre ++ [value])
    tuple hsupported hchildPrefix
  have hscan :=
    (physicalPinnedNextValuesProgram_childTypes
      default operation hmalTsev
      (OriginalMarginalRowSupported P L base)
      hpreserves (fun _ => default)
      markers hlen rows hrows hframe pre
      hpreLength tuple hsupported hpre value).2
        ⟨default, hmem⟩
  exact hscan

/-- Scanner-aligned exact weighted child rows have an exact parent
union. Coverage is discharged by the support frame and nonzero-row
semantics of the fixed public marginal. -/
theorem originalMarginalSparseTypeUnion_exact
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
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
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (pre : List (Fin d))
    (hpreLength : pre.length <
      originalMarginalPrefixArity P L base)
    (childRows : List (List (Fin d)))
    (haligned : AreExactAdaptiveChildRows P
      (originalSplitMarginal P L base hcount)
      registry pre
      ((physicalPinnedNextValuesProgram
        d default operation).run
          ((markers, rows), pre)) childRows) :
    IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L base hcount)
      registry pre
      ((typeUnionProgram d).run childRows) ∧
    ((typeUnionProgram d).run childRows).length ≤ d := by
  exact adaptiveSparseTypeUnionProgram_exact_parent
    P (originalSplitMarginal P L base hcount)
      registry pre hpreLength
      ((physicalPinnedNextValuesProgram
        d default operation).run
          ((markers, rows), pre)) childRows
      haligned
      (fun tuple hnonzero hpre =>
        originalMarginalPinnedScanner_covers_nonzero
          P L default operation hmalTsev
          base hcount hpreserves markers hlen
          rows hrows hframe pre hpreLength
          tuple hnonzero hpre)

end SymPlGH.Problem.CaiChen
