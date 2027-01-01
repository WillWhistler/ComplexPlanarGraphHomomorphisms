module

public import SymPlGH.Problem.TwoSorted.TwoSortedGramGadgetConjugatePresentation
public import SymPlGH.Problem.TwoSorted.TwoSortedGramGadgetOfficialSize
public import SymPlGH.Problem.GraphMatrix.GraphMatrixActiveCompactCodeProgram
public import SymPlGH.Bridge.Challenge.ChallengeFramedEncoding
public import SymPlGH.Problem.GraphMatrix.GraphMatrixGramSubdivisionQueryProgram

/-!
# Source-paid numeric four-edge Gram query writer

The source graph stores one binary constraint per edge occurrence. This
standard-TM2 program numbers two private centres per occurrence and
prints four ordered constraints with the literal table labels `0,1,1,0`.
The public binary-CSP alphabet serializer is a separate program.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix

abbrev N_twoSortedGramGadgetRawProgram := natBitEncoding
abbrev U_twoSortedGramGadgetRawProgram := unaryNatBitEncoding
abbrev Pair_twoSortedGramGadgetRawProgram := prodBitEncoding N_twoSortedGramGadgetRawProgram N_twoSortedGramGadgetRawProgram
abbrev C_twoSortedGramGadgetRawProgram := RawConstraint.bitEncoding
abbrev CList_twoSortedGramGadgetRawProgram := listBitEncoding C_twoSortedGramGadgetRawProgram
abbrev RawSource_twoSortedGramGadgetRawProgram := RawInstance.complexityBitEncoding
abbrev RawFields_twoSortedGramGadgetRawProgram := prodBitEncoding U_twoSortedGramGadgetRawProgram CList_twoSortedGramGadgetRawProgram
abbrev EntryInput_twoSortedGramGadgetRawProgram := prodBitEncoding U_twoSortedGramGadgetRawProgram (prodBitEncoding N_twoSortedGramGadgetRawProgram C_twoSortedGramGadgetRawProgram)

/-- Print a binary constraint with one compile-time palette label. -/
noncomputable def rawFixedLabelEdgeProgram (label : ℕ) :
    Program (ℕ × ℕ) RawConstraint Pair_twoSortedGramGadgetRawProgram C_twoSortedGramGadgetRawProgram := by
  let first : Program (ℕ × ℕ) ℕ Pair_twoSortedGramGadgetRawProgram N_twoSortedGramGadgetRawProgram := projectFirst N_twoSortedGramGadgetRawProgram N_twoSortedGramGadgetRawProgram
  let second : Program (ℕ × ℕ) ℕ Pair_twoSortedGramGadgetRawProgram N_twoSortedGramGadgetRawProgram := projectSecond N_twoSortedGramGadgetRawProgram N_twoSortedGramGadgetRawProgram
  let scope := listFixedPrograms Pair_twoSortedGramGadgetRawProgram N_twoSortedGramGadgetRawProgram [first, second]
  let fields := (constant Pair_twoSortedGramGadgetRawProgram N_twoSortedGramGadgetRawProgram label).fanout scope
  let edge : ℕ × ℕ → RawConstraint := fun endpoints =>
    { label := label, scope := [endpoints.1, endpoints.2] }
  refine {
    run := edge
    outputSize := ?_
    polytime := ?_
  }
  · apply PolynomialOutputSize.transport_encoding
      (inputMap := id) (function := edge)
      (raw := fields.outputSize)
    · intro _; rfl
    · intro endpoints
      change (prodBitEncoding N_twoSortedGramGadgetRawProgram (listBitEncoding N_twoSortedGramGadgetRawProgram)).encode
        (fields.run endpoints) = C_twoSortedGramGadgetRawProgram.encode (edge endpoints)
      simp [fields, scope, first, second, edge]
      rfl
  · apply PolytimeComputable.transport_encoding
      (inputMap := id) (function := edge)
      (raw := fields.polytime)
    · intro _; rfl
    · intro endpoints
      change (prodBitEncoding N_twoSortedGramGadgetRawProgram (listBitEncoding N_twoSortedGramGadgetRawProgram)).encode
        (fields.run endpoints) = C_twoSortedGramGadgetRawProgram.encode (edge endpoints)
      simp [fields, scope, first, second, edge]
      rfl

/-- The program returns the constraint with the fixed label and scope `[first, second]`. -/
@[simp] theorem rawFixedLabelEdgeProgram_run
    (label first second : ℕ) :
    (rawFixedLabelEdgeProgram label).run (first, second) =
      ({ label := label, scope := [first, second] } : RawConstraint) := rfl

/-- Four numeric records for a numbered physical source occurrence.
Absent source scope positions use zero, so this is total on raw input. -/
def rawTwoCentrePair (n index : ℕ)
    (constraint : RawConstraint) : List RawConstraint :=
  let first := constraint.scope[0]?.getD 0
  let second := constraint.scope[1]?.getD 0
  let centre₀ := n + 2 * index
  let centre₁ := centre₀ + 1
  [{ label := 0, scope := [first, centre₀] },
   { label := 1, scope := [second, centre₀] },
   { label := 1, scope := [first, centre₁] },
   { label := 0, scope := [second, centre₁] }]

/-- A standard-TM2 program for one four-constraint row. -/
noncomputable def rawTwoCentrePairProgram :
    Program (ℕ × (ℕ × RawConstraint)) (List RawConstraint)
      EntryInput_twoSortedGramGadgetRawProgram CList_twoSortedGramGadgetRawProgram := by
  let n := projectFirst U_twoSortedGramGadgetRawProgram (prodBitEncoding N_twoSortedGramGadgetRawProgram C_twoSortedGramGadgetRawProgram)
  let entry := projectSecond U_twoSortedGramGadgetRawProgram (prodBitEncoding N_twoSortedGramGadgetRawProgram C_twoSortedGramGadgetRawProgram)
  let index := (projectFirst N_twoSortedGramGadgetRawProgram C_twoSortedGramGadgetRawProgram).comp entry
  let constraint := (projectSecond N_twoSortedGramGadgetRawProgram C_twoSortedGramGadgetRawProgram).comp entry
  let twice := add.comp (index.fanout index)
  let centre₀ := add.comp ((unaryToBinary.comp n).fanout twice)
  let centre₁ := add.comp
    (centre₀.fanout (constant EntryInput_twoSortedGramGadgetRawProgram N_twoSortedGramGadgetRawProgram 1))
  let first := (rawEndpointProgram 0).comp constraint
  let second := (rawEndpointProgram 1).comp constraint
  let slot₀ := (rawFixedLabelEdgeProgram 0).comp
    (first.fanout centre₀)
  let slot₁ := (rawFixedLabelEdgeProgram 1).comp
    (second.fanout centre₀)
  let slot₂ := (rawFixedLabelEdgeProgram 1).comp
    (first.fanout centre₁)
  let slot₃ := (rawFixedLabelEdgeProgram 0).comp
    (second.fanout centre₁)
  exact (listFixedPrograms EntryInput_twoSortedGramGadgetRawProgram C_twoSortedGramGadgetRawProgram
    [slot₀, slot₁, slot₂, slot₃]).transport
      (fun input => rawTwoCentrePair input.1 input.2.1 input.2.2)
      (by
        rintro ⟨vertices, position, edge⟩
        simp [rawTwoCentrePair, n, entry, index, constraint,
          twice, centre₀, centre₁, first, second,
          slot₀, slot₁, slot₂, slot₃]
        omega)

/-- Running `rawTwoCentrePairProgram` on `(n, (index, constraint))` returns `rawTwoCentrePair n
    index constraint`. -/
@[simp] theorem rawTwoCentrePairProgram_run
    (n index : ℕ) (constraint : RawConstraint) :
    rawTwoCentrePairProgram.run (n, (index, constraint)) =
      rawTwoCentrePair n index constraint := rfl

/-- Occurrence-major concatenation of all four-edge rows. -/
def rawTwoCentreConstraints (n : ℕ)
    (constraints : List RawConstraint) : List RawConstraint :=
  (constraints.mapIdx fun index constraint =>
    rawTwoCentrePair n index constraint).flatten

/-- Source-paid writer for the complete numeric occurrence list. -/
noncomputable def rawTwoCentreConstraintsProgram :
    Program (ℕ × List RawConstraint) (List RawConstraint)
      (prodBitEncoding U_twoSortedGramGadgetRawProgram CList_twoSortedGramGadgetRawProgram) CList_twoSortedGramGadgetRawProgram :=
  (flattenFramedList C_twoSortedGramGadgetRawProgram).comp
    (indexedRetainedWordRow rawTwoCentrePairProgram)

/-- Running `rawTwoCentreConstraintsProgram` on `(n, constraints)` returns `rawTwoCentreConstraints
    n constraints`. -/
@[simp] theorem rawTwoCentreConstraintsProgram_run
    (n : ℕ) (constraints : List RawConstraint) :
    rawTwoCentreConstraintsProgram.run (n, constraints) =
      rawTwoCentreConstraints n constraints := by
  simp [rawTwoCentreConstraintsProgram, rawTwoCentreConstraints]

/-- The raw vertex count and the numeric four-edge row. -/
noncomputable def rawTwoCentreFieldsProgram :
    Program RawInstance (ℕ × List RawConstraint)
      RawSource_twoSortedGramGadgetRawProgram RawFields_twoSortedGramGadgetRawProgram := by
  let fields := rawIndependentSetSourceFieldsProgram
  let n := (projectFirst U_twoSortedGramGadgetRawProgram CList_twoSortedGramGadgetRawProgram).comp fields
  let constraints := (projectSecond U_twoSortedGramGadgetRawProgram CList_twoSortedGramGadgetRawProgram).comp fields
  let m := (framedListLengthUnary C_twoSortedGramGadgetRawProgram).comp constraints
  let twice := addUnary.comp (m.fanout m)
  let total := addUnary.comp (n.fanout twice)
  let edges := rawTwoCentreConstraintsProgram.comp
    (n.fanout constraints)
  exact total.fanout edges

/-- The raw two-centre program returns the variable count plus twice the constraint count, and the
    two-centre constraints. -/
@[simp] theorem rawTwoCentreFieldsProgram_run
    (raw : RawInstance) :
    rawTwoCentreFieldsProgram.run raw =
      (raw.variableCount + 2 * raw.constraints.length,
        rawTwoCentreConstraints raw.variableCount raw.constraints) := by
  simp [rawTwoCentreFieldsProgram]
  omega

end SymPlGH.TwoSorted
