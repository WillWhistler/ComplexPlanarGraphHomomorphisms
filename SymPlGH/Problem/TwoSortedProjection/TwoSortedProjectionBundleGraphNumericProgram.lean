module

public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleRawAlignment
public import SymPlGH.Problem.TwoSorted.TwoSortedNumericWriter
public import SymPlGH.Complexity.Structured.Natural

/-!
# Source-paid numeric graph of the root-order bundle

The checked source code prints every physical edge after undoing the
ordinary one-shore offset. The output retains the old vertex count,
twice the source edge count for private centres, and the exact edge
order of the typed planar bundle.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix

abbrev N_twoSortedProjectionBundleGraphNumericProgram := natBitEncoding
abbrev U_twoSortedProjectionBundleGraphNumericProgram := unaryNatBitEncoding
abbrev NN_twoSortedProjectionBundleGraphNumericProgram := prodBitEncoding N_twoSortedProjectionBundleGraphNumericProgram N_twoSortedProjectionBundleGraphNumericProgram
abbrev C_twoSortedProjectionBundleGraphNumericProgram := RawConstraint.bitEncoding
abbrev CList_twoSortedProjectionBundleGraphNumericProgram := listBitEncoding C_twoSortedProjectionBundleGraphNumericProgram
abbrev TwoSortedProjectionBundleGraphNumericProgram.LNN := listBitEncoding NN_twoSortedProjectionBundleGraphNumericProgram
open TwoSortedProjectionBundleGraphNumericProgram
abbrev RawSource_twoSortedProjectionBundleGraphNumericProgram := RawInstance.complexityBitEncoding
private abbrev Fields := prodBitEncoding U_twoSortedProjectionBundleGraphNumericProgram CList_twoSortedProjectionBundleGraphNumericProgram
abbrev GraphFields := prodBitEncoding U_twoSortedProjectionBundleGraphNumericProgram (prodBitEncoding U_twoSortedProjectionBundleGraphNumericProgram LNN)

/-- Undo the left-shore offset in one numeric edge record. -/
def rootBundleNumericToGraphEdge (n : ℕ)
    (row : RawConstraint) : ℕ × ℕ :=
  (row.scope[0]?.getD 0, row.scope[1]?.getD 0 - n)

/-- The polynomial-time program sending `(n,row)` to `rootBundleNumericToGraphEdge n row`. -/
noncomputable def rootBundleNumericToGraphEdgeProgram :
    Program (ℕ × RawConstraint) (ℕ × ℕ)
      (prodBitEncoding N_twoSortedProjectionBundleGraphNumericProgram C_twoSortedProjectionBundleGraphNumericProgram) NN_twoSortedProjectionBundleGraphNumericProgram := by
  let offset := projectFirst N_twoSortedProjectionBundleGraphNumericProgram C_twoSortedProjectionBundleGraphNumericProgram
  let row := projectSecond N_twoSortedProjectionBundleGraphNumericProgram C_twoSortedProjectionBundleGraphNumericProgram
  let first := (rawEndpointProgram 0).comp row
  let second := (rawEndpointProgram 1).comp row
  let right := subtract.comp (second.fanout offset)
  exact (first.fanout right).transport
    (fun input => rootBundleNumericToGraphEdge input.1 input.2)
    (by intro input; rfl)

/-- Running `rootBundleNumericToGraphEdgeProgram` on `(n,row)` returns
    `rootBundleNumericToGraphEdge n row`. -/
@[simp] theorem rootBundleNumericToGraphEdgeProgram_run
    (n : ℕ) (row : RawConstraint) :
    rootBundleNumericToGraphEdgeProgram.run (n,row) =
      rootBundleNumericToGraphEdge n row := rfl

/-- Read the physical root-bundle rows as ordered two-shore edges. -/
noncomputable def rootBundleGraphEdgesProgram :
    Program (ℕ × List RawConstraint) (List (ℕ × ℕ))
      (prodBitEncoding N_twoSortedProjectionBundleGraphNumericProgram CList_twoSortedProjectionBundleGraphNumericProgram) LNN :=
  retainedWordRow rootBundleNumericToGraphEdgeProgram

/-- Running `rootBundleGraphEdgesProgram` on `(n,rows)` returns `rows.map
    (rootBundleNumericToGraphEdge n)`. -/
@[simp] theorem rootBundleGraphEdgesProgram_run
    (n : ℕ) (rows : List RawConstraint) :
    rootBundleGraphEdgesProgram.run (n,rows) =
      rows.map (rootBundleNumericToGraphEdge n) := by
  simp [rootBundleGraphEdgesProgram]

/-- The source-only machine outputs both shore counts and every
ordered physical edge of the root-order bundle. -/
noncomputable def rawRootBundleGraphFieldsProgram (k : ℕ) :
    Program RawInstance (ℕ × (ℕ × List (ℕ × ℕ)))
      RawSource_twoSortedProjectionBundleGraphNumericProgram GraphFields := by
  let fields := rawIndependentSetSourceFieldsProgram
  let n := (projectFirst U_twoSortedProjectionBundleGraphNumericProgram CList_twoSortedProjectionBundleGraphNumericProgram).comp fields
  let constraints := (projectSecond U_twoSortedProjectionBundleGraphNumericProgram CList_twoSortedProjectionBundleGraphNumericProgram).comp fields
  let m := (framedListLengthUnary C_twoSortedProjectionBundleGraphNumericProgram).comp constraints
  let twice := addUnary.comp (m.fanout m)
  let rows := (rawRootBundleConstraintsProgram k).comp
    (n.fanout constraints)
  let edges := rootBundleGraphEdgesProgram.comp
    ((unaryToBinary.comp n).fanout rows)
  exact n.fanout (twice.fanout edges)

/-- The bundle graph fields program writes the vertex counts and the numeric bundle constraints. -/
@[simp] theorem rawRootBundleGraphFieldsProgram_run
    (k : ℕ) (raw : RawInstance) :
    (rawRootBundleGraphFieldsProgram k).run raw =
      (raw.variableCount,
        (2 * raw.constraints.length,
          (rawRootBundleConstraints k raw.variableCount
            raw.constraints).map
              (rootBundleNumericToGraphEdge raw.variableCount))) := by
  simp [rawRootBundleGraphFieldsProgram]
  omega

/-- The numeric graph fields equal the typed root-bundle graph,
including all old isolates and every source edge occurrence. -/
theorem rawRootBundleGraphFieldsProgram_eq_typed
    (source : Code) (k : ℕ) :
    (rawRootBundleGraphFieldsProgram k).run source.val =
      let g := graphCodeOfTypedLabelledEdges
        (expandConjugateBundleTypedEdges k
          (gramTwoCentreTypedEdges source))
      (g.leftVertices, (g.rightVertices, g.edges)) := by
  rw [rawRootBundleGraphFieldsProgram_run,
    rawRootBundleConstraints_eq_typed]
  simp [graphCodeOfTypedLabelledEdges,
    rootBundleNumericToGraphEdge,
    rootBundleNumericTypedEdge,
    List.map_map, Function.comp_def,
    edgesOfCode_length]
  omega


/-- The exact typed-graph target, with its drawing witness erased. -/
def rootBundleTypedGraph (source : Code) (k : ℕ) : GraphCode :=
  graphCodeOfTypedLabelledEdges
    (expandConjugateBundleTypedEdges k
      (gramTwoCentreTypedEdges source))

/-- Source-paid standard-TM2 construction of the numeric two-shore
graph record. -/
noncomputable def rootBundleGraphNumericProgram (k : ℕ) :
    Program Code GraphCode bitEncoding graphNumericEncoding := by
  have hpoly : PolytimeComputable bitEncoding graphNumericEncoding
      (fun source : Code => rootBundleTypedGraph source k) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := Subtype.val)
      (function := fun source : Code => rootBundleTypedGraph source k)
      (raw := (rawRootBundleGraphFieldsProgram k).polytime)
    · intro source
      rfl
    · intro source
      rw [rawRootBundleGraphFieldsProgram_eq_typed]
      rfl
  exact Program.ofPolytime _ _ _ hpoly

/-- Running `rootBundleGraphNumericProgram` on `source` returns `rootBundleTypedGraph source k`. -/
@[simp] theorem rootBundleGraphNumericProgram_run
    (source : Code) (k : ℕ) :
    (rootBundleGraphNumericProgram k).run source =
      rootBundleTypedGraph source k := rfl

end SymPlGH.TwoSorted
