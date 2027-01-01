module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedRootOutput
public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptivePhysicalCertifiedTerminalMiss
public import SymPlGH.Problem.CaiChen.CaiChenTerminalMarginalScalarProgram

/-!
# Complete ray table from an exact adaptive root type

The source-capped type search stores a physical row whenever it first
encounters a projective ray. Its exact root type covers every supported
prefix, so the printed registry itself is a complete ray table. This
conversion does not query a table-derived class label.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Project the original split and physical ray registry from the
source-capped search. The fixed presentation encodes every field row. -/
noncomputable def publicAdaptivePhysicalRayTableProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (scalarConstant exponent : ℕ)
    (reset : PublicAdaptivePhysicalFullState P L) :
    Program
      ((CheckedRawCSP L × ℕ) ×
        (List Unit × List (List (Fin d))))
      (RayClassTableContext P (CheckedRawCSP L × ℕ))
      (prodBitEncoding
        (prodBitEncoding
          (checkedRawCSPBitEncoding L) natBitEncoding)
        (physicalTypeSearchSourceEncoding d))
      (rayClassTableContextEncoding P
        (prodBitEncoding
          (checkedRawCSPBitEncoding L) natBitEncoding)) := by
  let Base := prodBitEncoding
    (checkedRawCSPBitEncoding L) natBitEncoding
  let Frame := physicalTypeSearchSourceEncoding d
  let Source := prodBitEncoding Base Frame
  let Registry := listBitEncoding
    (listBitEncoding P.bitEncoding)
  let Physical := physicalTypeSearchStateEncoding d
  let Mutable := adaptivePhysicalSearchStateEncoding P
  let State := publicAdaptivePhysicalFullStateEncoding P L
  let Finished := cappedThreadStateEncoding State
  let base : Program _ (CheckedRawCSP L × ℕ)
      Source Base := projectFirst Base Frame
  let finished : Program _ (ℕ × PublicAdaptivePhysicalFullState P L)
      Source Finished :=
    publicAdaptivePhysicalSourceCappedFoldProgram
      P L default operation scalar scalarConstant
        exponent reset
  let state : Program _ (PublicAdaptivePhysicalFullState P L)
      Source State :=
    (projectSecond unaryNatBitEncoding State).comp finished
  let mutable : Program _ (AdaptivePhysicalSearchState P)
      Source Mutable :=
    (projectSecond Source Mutable).comp state
  let registry : Program _ (List (List P.K))
      Source Registry :=
    (projectFirst Registry Physical).comp mutable
  exact base.fanout registry

/-- The ray table program returns the base instance together with the ray table component of the
    state reached by the source-capped adaptive physical fold on the markers and rows. -/
@[simp] theorem publicAdaptivePhysicalRayTableProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (scalarConstant exponent : ℕ)
    (reset : PublicAdaptivePhysicalFullState P L)
    (base : CheckedRawCSP L × ℕ)
    (markers : List Unit)
    (rows : List (List (Fin d))) :
    (publicAdaptivePhysicalRayTableProgram P L default
      operation scalar scalarConstant exponent reset).run
        (base, (markers, rows)) =
      (base,
        ((publicAdaptivePhysicalSourceCappedFoldProgram
          P L default operation scalar scalarConstant
            exponent reset).run
              (base, (markers, rows))).2.2.1) := by
  rfl

/-- Exhaustiveness of the root type turns the already printed
registry into a complete physical projective-ray table. -/
theorem originalMarginalRegistry_completeTable_of_exactRoot
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (base : CheckedRawCSP L × ℕ)
    (hcount :
      (originalMarginalPrefixArity P L base + 1) +
        base.2 = base.1.val.variableCount)
    (registry : ActualMarginalRayRegistry P
      (originalSplitMarginal P L base hcount))
    (names : List (Fin d))
    (hexact : IsExactAdaptiveTypeRow P
      (originalSplitMarginal P L base hcount)
      registry [] names) :
    IsCompleteRayClassTable P
      (originalMarginalPrefixArity P L)
      (OriginalMarginalRowSupported P L)
      (originalMarginalRowValue P L)
      (base, registry.rows.map List.ofFn) := by
  refine ⟨registry.rows, rfl,
    registry.length_le_domain P L hfinite
      (originalSplitMarginal P L base hcount)
      (originalSplitMarginal_realizable P L base hcount), ?_⟩
  intro tuple hsupport
  have hnonzero : nonplanarRowVector
      (originalSplitMarginal P L base hcount) tuple ≠ 0 := by
    rw [← originalSplitMarginal_row P L base hcount]
    exact hsupport
  obtain ⟨name, _, hindex, hray⟩ :=
    hexact.2 tuple hnonzero (by simp)
  have hmember : registry.rows[name.val]'hindex ∈
      registry.rows := List.getElem_mem hindex
  obtain ⟨_, _, hrepresentativeNonzero⟩ :=
    registry.actual _ hmember
  refine ⟨registry.rows[name.val]'hindex, hmember,
    hsupport, hrepresentativeNonzero, ?_⟩
  rw [originalSplitMarginal_row P L base hcount]
  exact hray

/-- For two-variable inputs, the `d` possible row prefixes can be
enumerated directly and evaluated by the source-paid terminal scalar
client. This is a fixed-domain base case of physical ray discovery. -/
noncomputable def twoVariableTerminalRayTableProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) (fallback : Fin d) :
    Program (CheckedRawCSP L)
      (RayClassTableContext P (CheckedRawCSP L × ℕ))
      (checkedRawCSPBitEncoding L)
      (rayClassTableContextEncoding P
        (prodBitEncoding
          (checkedRawCSPBitEncoding L) natBitEncoding)) := by
  let C := checkedRawCSPBitEncoding L
  let N := natBitEncoding
  let Base := prodBitEncoding C N
  let Prefixes := listBitEncoding
    (listBitEncoding (finBitEncoding d))
  let base : Program _ (CheckedRawCSP L × ℕ)
      C Base :=
    (Program.identity C).fanout (constant C N 0)
  let candidates : Program _ (List (List (Fin d)))
      C Prefixes :=
    constant C Prefixes
      ((List.finRange d).map fun colour => [colour])
  let rows : Program _ (List (List P.K)) C
      (listBitEncoding (listBitEncoding P.bitEncoding)) :=
    (originalMarginalRepresentativeRowsProgram P L
      (terminalMarginalScalarProgram P L fallback)).comp
        (base.fanout candidates)
  exact base.fanout rows

/-- The two-variable terminal ray table program lists one ray per colour. -/
@[simp] theorem twoVariableTerminalRayTableProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d) (fallback : Fin d)
    (input : CheckedRawCSP L) :
    (twoVariableTerminalRayTableProgram P L fallback).run input =
      ((input, 0),
        ((List.finRange d).map fun colour =>
          (terminalMarginalCoordinateRowProgram
            P L fallback).run ((input, 0), [colour]))) := by
  simp [twoVariableTerminalRayTableProgram,
    originalMarginalRepresentativeRowsProgram_run,
    terminalMarginalCoordinateRowProgram]

end SymPlGH.Problem.CaiChen
