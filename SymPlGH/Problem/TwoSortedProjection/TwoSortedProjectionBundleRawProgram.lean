module

public import SymPlGH.Problem.TwoSorted.TwoSortedGramGadgetRawProgram
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleExpansion

/-!
# Source-paid numeric root-bundle row printer

For a fixed order, each source edge prints two ordinary constraints and
two fixed-length parallel bundles using only the base-table label. The
private centres retain the existing occurrence-major numbering.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix

abbrev N_twoSortedProjectionBundleRawProgram := natBitEncoding
abbrev U_twoSortedProjectionBundleRawProgram := unaryNatBitEncoding
abbrev C_twoSortedProjectionBundleRawProgram := RawConstraint.bitEncoding
abbrev CList_twoSortedProjectionBundleRawProgram := listBitEncoding C_twoSortedProjectionBundleRawProgram
abbrev RawSource_twoSortedProjectionBundleRawProgram := RawInstance.complexityBitEncoding
abbrev RawFields_twoSortedProjectionBundleRawProgram := prodBitEncoding U_twoSortedProjectionBundleRawProgram CList_twoSortedProjectionBundleRawProgram
abbrev EntryInput_twoSortedProjectionBundleRawProgram := prodBitEncoding U_twoSortedProjectionBundleRawProgram (prodBitEncoding N_twoSortedProjectionBundleRawProgram C_twoSortedProjectionBundleRawProgram)

/-- Physical base-table records replacing one ordered source edge. -/
def rawRootBundlePair (k n index : ℕ)
    (constraint : RawConstraint) : List RawConstraint :=
  let first := constraint.scope[0]?.getD 0
  let second := constraint.scope[1]?.getD 0
  let centre₀ := n + 2 * index
  let centre₁ := centre₀ + 1
  [{ label := 0, scope := [first, centre₀] }] ++
    List.replicate (k - 1)
      { label := 0, scope := [second, centre₀] } ++
    List.replicate (k - 1)
      { label := 0, scope := [first, centre₁] } ++
  [{ label := 0, scope := [second, centre₁] }]

/-- The fixed root order supplies a fixed source-independent row of
physical edge printers. -/
noncomputable def rawRootBundlePairProgram (k : ℕ) :
    Program (ℕ × (ℕ × RawConstraint)) (List RawConstraint)
      EntryInput_twoSortedProjectionBundleRawProgram CList_twoSortedProjectionBundleRawProgram := by
  let n := projectFirst U_twoSortedProjectionBundleRawProgram (prodBitEncoding N_twoSortedProjectionBundleRawProgram C_twoSortedProjectionBundleRawProgram)
  let entry := projectSecond U_twoSortedProjectionBundleRawProgram (prodBitEncoding N_twoSortedProjectionBundleRawProgram C_twoSortedProjectionBundleRawProgram)
  let index := (projectFirst N_twoSortedProjectionBundleRawProgram C_twoSortedProjectionBundleRawProgram).comp entry
  let constraint := (projectSecond N_twoSortedProjectionBundleRawProgram C_twoSortedProjectionBundleRawProgram).comp entry
  let twice := add.comp (index.fanout index)
  let centre₀ := add.comp ((unaryToBinary.comp n).fanout twice)
  let centre₁ := add.comp
    (centre₀.fanout (constant EntryInput_twoSortedProjectionBundleRawProgram N_twoSortedProjectionBundleRawProgram 1))
  let first := (rawEndpointProgram 0).comp constraint
  let second := (rawEndpointProgram 1).comp constraint
  let slot₀ := (rawFixedLabelEdgeProgram 0).comp
    (first.fanout centre₀)
  let slot₁ := (rawFixedLabelEdgeProgram 0).comp
    (second.fanout centre₀)
  let slot₂ := (rawFixedLabelEdgeProgram 0).comp
    (first.fanout centre₁)
  let slot₃ := (rawFixedLabelEdgeProgram 0).comp
    (second.fanout centre₁)
  let rows := [slot₀] ++ List.replicate (k - 1) slot₁ ++
    List.replicate (k - 1) slot₂ ++ [slot₃]
  exact (listFixedPrograms EntryInput_twoSortedProjectionBundleRawProgram C_twoSortedProjectionBundleRawProgram rows).transport
    (fun input => rawRootBundlePair k input.1 input.2.1 input.2.2)
    (by
      rintro ⟨vertices, position, edge⟩
      simp [rawRootBundlePair, rows, n, entry, index, constraint,
        twice, centre₀, centre₁, first, second,
        slot₀, slot₁, slot₂, slot₃]
      constructor
      · omega
      · have h : position + position = 2 * position := by omega
        rw [h])

/-- Running `rawRootBundlePairProgram` on `(n, (index, constraint))` returns `rawRootBundlePair k n
    index constraint`. -/
@[simp] theorem rawRootBundlePairProgram_run
    (k n index : ℕ) (constraint : RawConstraint) :
    (rawRootBundlePairProgram k).run (n, (index, constraint)) =
      rawRootBundlePair k n index constraint := rfl

/-- Complete source occurrence list for the root-bundle graph. -/
def rawRootBundleConstraints (k n : ℕ)
    (constraints : List RawConstraint) : List RawConstraint :=
  (constraints.mapIdx fun index constraint =>
    rawRootBundlePair k n index constraint).flatten

/-- The polynomial-time program sending `(n, constraints)` to `rawRootBundleConstraints k n
    constraints`. -/
noncomputable def rawRootBundleConstraintsProgram (k : ℕ) :
    Program (ℕ × List RawConstraint) (List RawConstraint)
      (prodBitEncoding U_twoSortedProjectionBundleRawProgram CList_twoSortedProjectionBundleRawProgram) CList_twoSortedProjectionBundleRawProgram :=
  (flattenFramedList C_twoSortedProjectionBundleRawProgram).comp
    (indexedRetainedWordRow (rawRootBundlePairProgram k))

/-- Running `rawRootBundleConstraintsProgram` on `(n, constraints)` returns
    `rawRootBundleConstraints k n constraints`. -/
@[simp] theorem rawRootBundleConstraintsProgram_run
    (k n : ℕ) (constraints : List RawConstraint) :
    (rawRootBundleConstraintsProgram k).run (n, constraints) =
      rawRootBundleConstraints k n constraints := by
  simp [rawRootBundleConstraintsProgram, rawRootBundleConstraints]

/-- Source-paid vertex count and physical base-table edge records. -/
noncomputable def rawRootBundleFieldsProgram (k : ℕ) :
    Program RawInstance (ℕ × List RawConstraint)
      RawSource_twoSortedProjectionBundleRawProgram RawFields_twoSortedProjectionBundleRawProgram := by
  let fields := rawIndependentSetSourceFieldsProgram
  let n := (projectFirst U_twoSortedProjectionBundleRawProgram CList_twoSortedProjectionBundleRawProgram).comp fields
  let constraints := (projectSecond U_twoSortedProjectionBundleRawProgram CList_twoSortedProjectionBundleRawProgram).comp fields
  let m := (framedListLengthUnary C_twoSortedProjectionBundleRawProgram).comp constraints
  let twice := addUnary.comp (m.fanout m)
  let total := addUnary.comp (n.fanout twice)
  let edges := (rawRootBundleConstraintsProgram k).comp
    (n.fanout constraints)
  exact total.fanout edges

/-- The raw root bundle program returns the variable count plus twice the constraint count, and the
    root bundle constraints. -/
@[simp] theorem rawRootBundleFieldsProgram_run
    (k : ℕ) (raw : RawInstance) :
    (rawRootBundleFieldsProgram k).run raw =
      (raw.variableCount + 2 * raw.constraints.length,
        rawRootBundleConstraints k raw.variableCount raw.constraints) := by
  simp [rawRootBundleFieldsProgram]
  omega

end SymPlGH.TwoSorted
