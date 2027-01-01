module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveRootRayTable
public import SymPlGH.Problem.CaiChenFixed.CaiChenFixedSplitCappedRoot
public import SymPlGH.Problem.CaiChen.CaiChenOriginalMarginalUnaryRayFrame
public import SymPlGH.Complexity.Structured.ProofErasedSubtype

/-!
# Complete physical ray table at one original marginal split

The source-capped adaptive controller prints the complete table from
a physical Mal'tsev support frame and a scalar client exact at the
active split. The source contains no ray table or class frame.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The split-local scalar premise suffices for the physical ray
table. No scalar exactness at other marginals is used. -/
theorem publicAdaptivePhysicalRayTableProgram_complete_at
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (scalarConstant exponent : ℕ)
    (houtput : ∀ input :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size (scalar.run input) ≤
        scalarConstant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size input + 1) ^
          exponent)
    (reset : PublicAdaptivePhysicalFullState P L)
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt
      P L scalar base)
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
      (fun tuple => List.ofFn tuple ∈ rows)) :
    IsCompleteRayClassTable P
      (originalMarginalPrefixArity P L)
      (OriginalMarginalRowSupported P L)
      (originalMarginalRowValue P L)
      ((publicAdaptivePhysicalRayTableProgram P L default
        operation scalar scalarConstant exponent reset).run
          (base, (markers, rows))) := by
  rw [publicAdaptivePhysicalRayTableProgram_run]
  obtain ⟨registry, hprinted, hroot⟩ :=
    publicAdaptivePhysicalSourceCappedFoldProgram_exact_root_at
      P L hfinite default operation hmalTsev scalar
      scalarConstant exponent houtput reset
      base hcount hscalar hpreserves markers hlen rows
      hrows hframe
  rw [hprinted]
  exact originalMarginalRegistry_completeTable_of_exactRoot
    P L hfinite base hcount registry _ hroot

/-- All semantic and physical preconditions for one source-built
ray-table query. The certificate has zero encoded payload. -/
def IsValidPhysicalRayTableSource
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (source : (CheckedRawCSP L × ℕ) ×
      (List Unit × List (List (Fin d)))) : Prop :=
  let base := source.1
  let markers := source.2.1
  let rows := source.2.2
  ((originalMarginalPrefixArity P L base + 1) +
      base.2 = base.1.val.variableCount) ∧
    IsExactOriginalMarginalScalarAt P L scalar base ∧
    PreservesRelation operation
      (OriginalMarginalRowSupported P L base) ∧
    markers.length = originalMarginalPrefixArity P L base ∧
    (∀ row ∈ rows,
      row.length = originalMarginalPrefixArity P L base) ∧
    MalTsevFrame
      (OriginalMarginalRowSupported P L base)
      (fun tuple => List.ofFn tuple ∈ rows)

/-- A standard-TM2 program prints the certified complete table from
the encoded higher support-frame source. Its runtime and output-size
polynomials are inherited from the source-capped controller. -/
noncomputable def certifiedPhysicalRayTableSourceProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (scalarConstant exponent : ℕ)
    (houtput : ∀ input :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size (scalar.run input) ≤
        scalarConstant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size input + 1) ^
          exponent)
    (reset : PublicAdaptivePhysicalFullState P L) :
    Program
      {source : (CheckedRawCSP L × ℕ) ×
        (List Unit × List (List (Fin d))) //
          IsValidPhysicalRayTableSource
            P L operation scalar source}
      (OriginalRaySource P L)
      (BitEncoding.restrict
        (prodBitEncoding
          (prodBitEncoding
            (checkedRawCSPBitEncoding L) natBitEncoding)
          (physicalTypeSearchSourceEncoding d))
        (IsValidPhysicalRayTableSource
          P L operation scalar))
      (originalRaySourceEncoding P L) := by
  let raw := publicAdaptivePhysicalRayTableProgram
    P L default operation scalar scalarConstant exponent reset
  let restricted := raw.restrictInput
    (predicate := IsValidPhysicalRayTableSource
      P L operation scalar)
  apply restricted.certifyOutput
  intro source
  obtain ⟨hcount, hscalar, hpreserves,
    hlen, hrows, hframe⟩ := source.property
  exact publicAdaptivePhysicalRayTableProgram_complete_at
    P L hfinite default operation hmalTsev scalar
    scalarConstant exponent houtput reset
    source.val.1 hcount hscalar hpreserves
    source.val.2.1 hlen source.val.2.2 hrows hframe

/-- On a valid source, the certified ray table source program agrees with the public adaptive
    physical ray table program. -/
@[simp] theorem certifiedPhysicalRayTableSourceProgram_run_val
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (scalarConstant exponent : ℕ)
    (houtput : ∀ input :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size (scalar.run input) ≤
        scalarConstant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size input + 1) ^
          exponent)
    (reset : PublicAdaptivePhysicalFullState P L)
    (source : {source : (CheckedRawCSP L × ℕ) ×
        (List Unit × List (List (Fin d))) //
      IsValidPhysicalRayTableSource P L operation scalar
        source}) :
    ((certifiedPhysicalRayTableSourceProgram P L hfinite
      default operation hmalTsev scalar scalarConstant
      exponent houtput reset).run source).val =
      (publicAdaptivePhysicalRayTableProgram P L default
        operation scalar scalarConstant exponent reset).run
          source.val := by
  rfl

end SymPlGH.Problem.CaiChen
