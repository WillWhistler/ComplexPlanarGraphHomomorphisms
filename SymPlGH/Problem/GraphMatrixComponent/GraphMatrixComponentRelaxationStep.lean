module

public import SymPlGH.Problem.GraphMatrixComponent.GraphMatrixComponentInitialLabels
public import SymPlGH.Complexity.Structured.IndexRemovalTwo
public import SymPlGH.Complexity.Structured.FramedListSet
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# One costed edge relaxation of component labels

The checked two-tape program reads one binary graph-edge occurrence,
looks up the labels of its two endpoints, and replaces both by their
minimum. It is total on arbitrary rows and malformed edge scopes.
The full edge-list sweep and repeated-round termination are separate.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev GraphMatrixComponentRelaxationStep.labelsEncoding := listBitEncoding natBitEncoding
open GraphMatrixComponentRelaxationStep
abbrev GraphMatrixComponentRelaxationStep.fieldsEncoding :=
  prodBitEncoding natBitEncoding labelsEncoding
abbrev labelsFieldsEncoding :=
  prodBitEncoding labelsEncoding fieldsEncoding
abbrev labelsEdgeEncoding :=
  prodBitEncoding labelsEncoding RawConstraint.bitEncoding

/-- Total semantic step, with invalid indices defaulting to zero. -/
def relaxComponentLabels (labels : List ℕ)
    (edge : RawConstraint) : List ℕ :=
  let first := edge.scope[0]?.getD 0
  let second := edge.scope[1]?.getD 0
  let minimum := min (labels[first]?.getD 0)
    (labels[second]?.getD 0)
  (labels.set first minimum).set second minimum

/-- The core structured program uses the raw occurrence's field-pair
encoding and the framed label row. -/
noncomputable def relaxFieldsProgram :
    Program (List ℕ × (ℕ × List ℕ)) (List ℕ)
      labelsFieldsEncoding labelsEncoding := by
  let labels := projectFirst labelsEncoding fieldsEncoding
  let fields := projectSecond labelsEncoding fieldsEncoding
  let scope := (projectSecond natBitEncoding labelsEncoding).comp fields
  let zero := constant labelsFieldsEncoding natBitEncoding 0
  let one := constant labelsFieldsEncoding natBitEncoding 1
  let first := (selectFramedListGetD natBitEncoding 0).comp
    (zero.fanout scope)
  let second := (selectFramedListGetD natBitEncoding 0).comp
    (one.fanout scope)
  let firstLabel := (selectFramedListGetD natBitEncoding 0).comp
    (first.fanout labels)
  let secondLabel := (selectFramedListGetD natBitEncoding 0).comp
    (second.fanout labels)
  let minimum := minNatural.comp (firstLabel.fanout secondLabel)
  let updatedFirst := (setFramedList natBitEncoding).comp
    ((first.fanout minimum).fanout labels)
  exact (setFramedList natBitEncoding).comp
    ((second.fanout minimum).fanout updatedFirst)

/-- The actual edge-step program uses `RawConstraint.bitEncoding`.
Its proof transports the pair-field program through the exact
constraint serializer. -/
noncomputable def relaxComponentLabelsProgram :
    Program (List ℕ × RawConstraint) (List ℕ)
      labelsEdgeEncoding labelsEncoding := by
  let fields := relaxFieldsProgram
  have hpoly : PolytimeComputable labelsEdgeEncoding
      labelsEncoding
      (fun input : List ℕ × RawConstraint =>
        relaxComponentLabels input.1 input.2) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : List ℕ × RawConstraint =>
        (input.1, input.2.serialise))
      (function := fun input : List ℕ × RawConstraint =>
        relaxComponentLabels input.1 input.2)
      (raw := fields.polytime)
    · intro _; rfl
    · intro input
      rcases input with ⟨labels, edge⟩
      simp [fields, relaxFieldsProgram, relaxComponentLabels,
        RawConstraint.serialise]
  exact Program.ofPolytime labelsEdgeEncoding labelsEncoding
    (fun input : List ℕ × RawConstraint =>
      relaxComponentLabels input.1 input.2) hpoly

/-- `relaxComponentLabelsProgram` computes `relaxComponentLabels`. -/
@[simp] theorem relaxComponentLabelsProgram_run
    (labels : List ℕ) (edge : RawConstraint) :
    relaxComponentLabelsProgram.run (labels, edge) =
      relaxComponentLabels labels edge := rfl

/-- Relaxing along an edge keeps the label count. -/
theorem relaxComponentLabels_length
    (labels : List ℕ) (edge : RawConstraint) :
    (relaxComponentLabels labels edge).length = labels.length := by
  simp [relaxComponentLabels]

end SymPlGH.Problem.GraphMatrix
