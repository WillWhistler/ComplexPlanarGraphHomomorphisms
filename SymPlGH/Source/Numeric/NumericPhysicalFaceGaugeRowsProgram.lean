module

public import SymPlGH.Source.Numeric.NumericPhysicalFaceGaugeScopesProgram
public import SymPlGH.Problem.CSPEncoding
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Source-paid labelled face-gauge rows

The physical scope printer supplies one ordered host scope per
canonical vertex. A separately supplied row of fixed-language labels
selects its face function. On malformed label rows a missing label is
zero; the comparison theorem for valid inputs supplies the exact
canonical label row.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

abbrev NumericPhysicalFaceGaugeRowsProgram.N := natBitEncoding
open NumericPhysicalFaceGaugeRowsProgram
abbrev NumericPhysicalFaceGaugeRowsProgram.LN := listBitEncoding N
abbrev NumericPhysicalFaceGaugeRowsProgram.LLN := listBitEncoding LN
abbrev NumericPhysicalFaceGaugeRowsProgram.Header := (List ℕ × List ℕ) × ℕ
abbrev NumericPhysicalFaceGaugeRowsProgram.HeaderEncoding :=
  prodBitEncoding (prodBitEncoding LN LN) N
abbrev NumericPhysicalFaceGaugeRowsProgram.SourceInput := Header × List ℕ
abbrev NumericPhysicalFaceGaugeRowsProgram.SourceEncoding := prodBitEncoding HeaderEncoding LN
abbrev NumericPhysicalFaceGaugeRowsProgram.Input := SourceInput × List ℕ
abbrev NumericPhysicalFaceGaugeRowsProgram.InputEncoding := prodBitEncoding SourceEncoding LN

/-- Turn a physical scope and its fixed-language label into the raw
constraint record, with the same framed encoded fields. -/
noncomputable def numericFaceGaugeRowFromScopeLabelProgram :
    Program (List ℕ × ℕ) RawConstraint
      (prodBitEncoding LN N) RawConstraint.bitEncoding := by
  let source : Program (List ℕ × ℕ) (ℕ × List ℕ)
      (prodBitEncoding LN N) (prodBitEncoding N LN) :=
    swapProduct LN N
  exact {
    run := fun input => RawConstraint.deserialise (source.run input)
    outputSize := PolynomialOutputSize.transport_encoding
      (rawInputEncoding := prodBitEncoding LN N)
      (rawOutputEncoding := prodBitEncoding N LN)
      (inputEncoding := prodBitEncoding LN N)
      (outputEncoding := RawConstraint.bitEncoding)
      (rawFunction := source.run)
      id (fun input => RawConstraint.deserialise (source.run input))
      (fun _ => rfl) (fun _ => rfl) source.outputSize
    polytime := PolytimeComputable.transport_encoding
      (rawInputEncoding := prodBitEncoding LN N)
      (rawOutputEncoding := prodBitEncoding N LN)
      (inputEncoding := prodBitEncoding LN N)
      (outputEncoding := RawConstraint.bitEncoding)
      (rawFunction := source.run)
      id (fun input => RawConstraint.deserialise (source.run input))
      (fun _ => rfl) (fun _ => rfl) source.polytime }

/-- Running `numericFaceGaugeRowFromScopeLabelProgram` on `(scope, label)` returns `⟨label,
    scope⟩`. -/
@[simp] theorem numericFaceGaugeRowFromScopeLabelProgram_run
    (scope : List ℕ) (label : ℕ) :
    numericFaceGaugeRowFromScopeLabelProgram.run
      (scope, label) = ⟨label, scope⟩ :=
  rfl

/-- Pair every printed scope with the corresponding canonical label.
The number of rows is controlled by the scope list. -/
noncomputable def numericFaceGaugeRowsFromLabelsProgram :
    Program (List (List ℕ) × List ℕ) (List RawConstraint)
      (prodBitEncoding LLN LN)
      (listBitEncoding RawConstraint.bitEncoding) :=
  (mapFramedList numericFaceGaugeRowFromScopeLabelProgram).comp
    (zipFramedListsWithDefault LN N 0)

/-- Running `numericFaceGaugeRowsFromLabelsProgram` on `(scopes, labels)` returns `scopes.mapIdx
    (fun index scope => ⟨labels[index]?.getD 0, scope⟩)`. -/
@[simp] theorem numericFaceGaugeRowsFromLabelsProgram_run
    (scopes : List (List ℕ)) (labels : List ℕ) :
    numericFaceGaugeRowsFromLabelsProgram.run
      (scopes, labels) =
      scopes.mapIdx (fun index scope =>
        ⟨labels[index]?.getD 0, scope⟩) := by
  simp [numericFaceGaugeRowsFromLabelsProgram,
    List.mapIdx_eq_ofFn, List.map_ofFn,
    Function.comp_def]

/-- Print complete labelled face-gauge rows from public map tables,
selected-parent data and a canonical fixed-language label row. -/
noncomputable def numericPhysicalFaceGaugeRowsProgram :
    Program Input (List RawConstraint) InputEncoding
      (listBitEncoding RawConstraint.bitEncoding) := by
  let source : Program _ _ InputEncoding SourceEncoding :=
    projectFirst SourceEncoding LN
  let labels : Program _ _ InputEncoding LN :=
    projectSecond SourceEncoding LN
  let scopes : Program _ _ InputEncoding LLN :=
    numericPhysicalFaceGaugeScopesProgram.comp source
  exact numericFaceGaugeRowsFromLabelsProgram.comp
    (scopes.fanout labels)

/-- The face gauge rows pair each scope with its label. -/
@[simp] theorem numericPhysicalFaceGaugeRowsProgram_run
    (source : SourceInput) (labels : List ℕ) :
    numericPhysicalFaceGaugeRowsProgram.run
      (source, labels) =
      (numericPhysicalFaceGaugeScopesProgram.run source).mapIdx
        (fun index scope =>
          ⟨labels[index]?.getD 0, scope⟩) := by
  simp [numericPhysicalFaceGaugeRowsProgram]

end SymPlGH.Source
