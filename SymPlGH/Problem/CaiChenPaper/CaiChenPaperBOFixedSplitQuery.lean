module

public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitScalarQuery
public import SymPlGH.Problem.CaiChen.CaiChenRayBoundRegistryTransition

/-!
# Split-local physical marginal queries under paper BO

An exact scalar client at one valid split prints the semantic row of
that split. Paper Block Orthogonality bounds its nonzero rays, so the
physical registry update and prefix cache query receive typed names
without a finite-frame certificate or correctness at other splits.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under block orthogonality, the incremental ray label program on a nonzero typed prefix returns
    the registry after registering the prefix and the label it receives. -/
theorem originalMarginalIncrementalRayLabelProgram_typedAt_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) + base.2 =
        base.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt P L scalar base)
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (pre : Fin (originalMarginalPrefixArity P L base) → Fin d)
    (hnonzero : nonplanarRowVector
      (originalSplitMarginal P L base hcount) pre ≠ 0) :
    (originalMarginalIncrementalRayLabelProgram P L scalar).run
      ((base, registry.rows.map List.ofFn), List.ofFn pre) =
    (((registry.registerOfPaperBO P L hBO
      (originalSplitMarginal P L base hcount)
      (originalSplitMarginal_realizable P L base hcount)
      pre hnonzero).1.rows.map List.ofFn),
      (registry.registerOfPaperBO P L hBO
        (originalSplitMarginal P L base hcount)
        (originalSplitMarginal_realizable P L base hcount)
        pre hnonzero).2.val) := by
  rw [originalMarginalIncrementalRayLabelProgram_exactAt
    P L scalar base hcount hscalar]
  rw [originalSplitMarginal_row P L base hcount]
  exact registry.registerOfPaperBO_run P L hBO
    (originalSplitMarginal P L base hcount)
    (originalSplitMarginal_realizable P L base hcount)
    pre hnonzero



/-- The source-carrying cache query uses only the fixed split's
scalar coordinates to register one supported marginal row. -/
theorem adaptiveMarginalTypeQueryProgram_typedAt_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (default : Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) + base.2 =
        base.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt P L scalar base)
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (pre : Fin (originalMarginalPrefixArity P L base) → Fin d)
    (hnonzero : nonplanarRowVector
      (originalSplitMarginal P L base hcount) pre ≠ 0)
    (known : List (List (Fin d))) :
    let updated := registry.registerOfPaperBO P L hBO
      (originalSplitMarginal P L base hcount)
      (originalSplitMarginal_realizable P L base hcount)
      pre hnonzero
    (adaptiveMarginalTypeQueryProgram P L default scalar).run
      ((((base, registry.rows.map List.ofFn),
        List.ofFn pre), known)) =
      (updated.1.rows.map List.ofFn,
        (updated.2.val,
          (firstCachedTypeProgram d).run
            (updated.2, known))) := by
  rw [adaptiveMarginalTypeQueryProgram_run]
  rw [originalMarginalIncrementalRayLabelProgram_typedAt_of_paperBO
    P L hBO scalar base hcount hscalar registry pre hnonzero]
  simp only [boundedLabelProgram_of_fin,
    Option.getD_some]

/-- The source-built prefix extension registers an exact ray using
only scalar correctness at this one marginal split. -/
theorem adaptiveMarginalPrefixTypeQueryProgram_typedAt_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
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
      (originalMarginalPrefixArity P L base + 1) + base.2 =
        base.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt P L scalar base)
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
    (target : Fin (originalMarginalPrefixArity P L base) → Fin d)
    (hsupported : OriginalMarginalRowSupported P L base target)
    (hpre : (List.ofFn target).take pre.length = pre)
    (cache : List (List (List (Fin d))))
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount)) :
    ∃ fullRow : List (Fin d),
      ∃ tuple : Fin (originalMarginalPrefixArity P L base) → Fin d,
      ∃ htuple : nonplanarRowVector
        (originalSplitMarginal P L base hcount) tuple ≠ 0,
        let updated := registry.registerOfPaperBO P L hBO
          (originalSplitMarginal P L base hcount)
          (originalSplitMarginal_realizable P L base hcount)
          tuple htuple
        (adaptiveMarginalPrefixTypeQueryProgram P L default
          operation scalar).run
            (((base, ((markers, rows), pre)), cache),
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
      hmalTsev (OriginalMarginalRowSupported P L base)
      hpreserves markers hlen rows hrows hframe
      pre target hsupported hpre
  obtain ⟨hrowLength, hsupport, hrowPrefix⟩ :=
    prefixExtensionProgram_sound default operation
      hmalTsev (OriginalMarginalRowSupported P L base)
      hpreserves markers hlen rows hrows hframe
      pre target hpre fullRow hfullRow
  let tuple := malTsevRowTuple default
    (originalMarginalPrefixArity P L base) fullRow
  have hprinted : List.ofFn tuple = fullRow :=
    malTsevRowTuple_ofFn default fullRow hrowLength
  have hnonzero : nonplanarRowVector
      (originalSplitMarginal P L base hcount) tuple ≠ 0 := by
    change originalMarginalRowValue P L base tuple ≠ 0 at hsupport
    rw [originalSplitMarginal_row P L base hcount tuple]
      at hsupport
    exact hsupport
  refine ⟨fullRow, tuple, hnonzero, ?_,
    hprinted, hrowPrefix⟩
  simp only [adaptiveMarginalPrefixTypeQueryProgram_run,
    hfullRow, Option.getD_some]
  rw [← hprinted]
  exact congrArg (fun result => (some (List.ofFn tuple), result))
    (adaptiveMarginalTypeQueryProgram_typedAt_of_paperBO
      P L hBO default scalar base hcount hscalar
      registry tuple hnonzero
      (cache[pre.length]?.getD []))

end SymPlGH.Problem.CaiChen
