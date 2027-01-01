module

public import SymPlGH.Bridge.FiniteNetworkAffine.FiniteNetworkAffinePortPinsProgram
public import SymPlGH.Bridge.Challenge.ChallengeClosedLabelsUniform
public import SymPlGH.Bridge.Challenge.ChallengeClosedOfficialEncoding
public import SymPlGH.Complexity.Structured.RetainedFramedFilter

/-!
# Fixed-palette non-affine occurrence filter

Two fixed Boolean tables classify the actual signature indices on
the left and right shores. The source-paid filter reads each selected
row's occurrence label from the official input. Out-of-range row
indices are rejected.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Diagram
open SymPlGH.Complexity SymPlGH.Complexity.Structured
open FiniteNetworkPalettePairTemplate
open FiniteNetworkPalettePairTriangleMap

abbrev N_finiteNetworkFixedNonAffineRowsProgram := natBitEncoding
abbrev B_finiteNetworkFixedNonAffineRowsProgram := boolBitEncoding
abbrev FiniteNetworkFixedNonAffineRowsProgram.LB := listBitEncoding B_finiteNetworkFixedNonAffineRowsProgram
open FiniteNetworkFixedNonAffineRowsProgram
abbrev FiniteNetworkFixedNonAffineRowsProgram.LN := listBitEncoding N_finiteNetworkFixedNonAffineRowsProgram
abbrev Row_finiteNetworkFixedNonAffineRowsProgram := prodBitEncoding N_finiteNetworkFixedNonAffineRowsProgram LN
abbrev Rows_finiteNetworkFixedNonAffineRowsProgram := listBitEncoding Row_finiteNetworkFixedNonAffineRowsProgram
abbrev FiniteNetworkFixedNonAffineRowsProgram.Label := prodBitEncoding B_finiteNetworkFixedNonAffineRowsProgram N_finiteNetworkFixedNonAffineRowsProgram
abbrev FiniteNetworkFixedNonAffineRowsProgram.Labels := listBitEncoding Label
abbrev QL_finiteNetworkFixedNonAffineRowsProgram := listBitEncoding ratBitEncoding

/-- Fixed-table Boolean classification of one physical shore and
palette-signature index. Missing table entries are false. -/
def finiteNetworkFixedNonAffineAt
    (leftMask rightMask : List Bool)
    (label : Bool × ℕ) : Bool :=
  ((if label.1 then rightMask else leftMask)[label.2]?).getD false

/-- A standard-TM2 lookup in the two fixed classification tables. -/
noncomputable def finiteNetworkFixedNonAffineLookupProgram
    (leftMask rightMask : List Bool) :
    Program (Bool × ℕ) Bool Label B_finiteNetworkFixedNonAffineRowsProgram := by
  let side : Program _ Bool Label B_finiteNetworkFixedNonAffineRowsProgram := projectFirst B_finiteNetworkFixedNonAffineRowsProgram N_finiteNetworkFixedNonAffineRowsProgram
  let index : Program _ ℕ Label N_finiteNetworkFixedNonAffineRowsProgram := projectSecond B_finiteNetworkFixedNonAffineRowsProgram N_finiteNetworkFixedNonAffineRowsProgram
  let left : Program _ (List Bool) Label LB :=
    constant Label LB leftMask
  let right : Program _ (List Bool) Label LB :=
    constant Label LB rightMask
  let chosen : Program _ (List Bool) Label LB :=
    (selectByBool LB).comp (side.fanout (right.fanout left))
  exact (selectFramedListGetD B_finiteNetworkFixedNonAffineRowsProgram false).comp
    (index.fanout chosen)

/-- The non-affine lookup program tests whether a label is non-affine. -/
@[simp] theorem finiteNetworkFixedNonAffineLookupProgram_run
    (leftMask rightMask : List Bool)
    (label : Bool × ℕ) :
    (finiteNetworkFixedNonAffineLookupProgram
      leftMask rightMask).run label =
      finiteNetworkFixedNonAffineAt leftMask rightMask label := by
  simp [finiteNetworkFixedNonAffineLookupProgram,
    finiteNetworkFixedNonAffineAt]

/-- Read a row's physical signature label from the official input,
then apply the fixed classification tables. The artificial default
label has index `leftMask.length`, so it always classifies false. -/
noncomputable def finiteNetworkFixedNonAffineRowPredicateProgram
    {d : ℕ} (P : Presentation d)
    (leftMask rightMask : List Bool) :
    Program ((PlaneInput P × List (ℕ × List ℕ)) ×
      (ℕ × List ℕ)) Bool
      (prodBitEncoding
        (prodBitEncoding (planeInputBitEncoding P) Rows_finiteNetworkFixedNonAffineRowsProgram) Row_finiteNetworkFixedNonAffineRowsProgram) B_finiteNetworkFixedNonAffineRowsProgram := by
  let In := prodBitEncoding
    (prodBitEncoding (planeInputBitEncoding P) Rows_finiteNetworkFixedNonAffineRowsProgram) Row_finiteNetworkFixedNonAffineRowsProgram
  let retained : Program _ (PlaneInput P × List (ℕ × List ℕ))
      In (prodBitEncoding (planeInputBitEncoding P) Rows_finiteNetworkFixedNonAffineRowsProgram) :=
    projectFirst (prodBitEncoding (planeInputBitEncoding P) Rows_finiteNetworkFixedNonAffineRowsProgram) Row_finiteNetworkFixedNonAffineRowsProgram
  let plane : Program _ (PlaneInput P) In (planeInputBitEncoding P) :=
    (projectFirst (planeInputBitEncoding P) Rows_finiteNetworkFixedNonAffineRowsProgram).comp retained
  let row : Program _ (ℕ × List ℕ) In Row_finiteNetworkFixedNonAffineRowsProgram :=
    projectSecond (prodBitEncoding (planeInputBitEncoding P) Rows_finiteNetworkFixedNonAffineRowsProgram) Row_finiteNetworkFixedNonAffineRowsProgram
  let vertex : Program _ ℕ In N_finiteNetworkFixedNonAffineRowsProgram :=
    (projectFirst N_finiteNetworkFixedNonAffineRowsProgram LN).comp row
  let erase : Program (PlaneInput P) RawCode
      (planeInputBitEncoding P) rawCodeBitEncoding :=
    { run := Subtype.val
      outputSize := ClosedOfficialEncoding.planeInput_rawCode_outputSize P
      polytime := ClosedOfficialEncoding.planeInput_rawCode_polytime P }
  let labels : Program _ (List (Bool × ℕ)) In Labels :=
    (ClosedLabelsUniform.program.comp erase).comp plane
  let label : Program _ (Bool × ℕ) In Label :=
    (selectFramedListGetD Label (false, leftMask.length)).comp
      (vertex.fanout labels)
  exact (finiteNetworkFixedNonAffineLookupProgram
    leftMask rightMask).comp label

/-- The non-affine row predicate tests whether a row is non-affine. -/
@[simp] theorem finiteNetworkFixedNonAffineRowPredicateProgram_run
    {d : ℕ} (P : Presentation d)
    (leftMask rightMask : List Bool)
    (input : PlaneInput P)
    (rows : List (ℕ × List ℕ))
    (row : ℕ × List ℕ) :
    (finiteNetworkFixedNonAffineRowPredicateProgram
      P leftMask rightMask).run ((input, rows), row) =
      finiteNetworkFixedNonAffineAt leftMask rightMask
        ((closedRawLabelRows input.val)[row.1]?.getD
          (false, leftMask.length)) := by
  rfl

/-- Filter a supplied physical row list using the official occurrence
labels and the two fixed Boolean classification tables. -/
noncomputable def finiteNetworkFixedNonAffineRowsProgram
    {d : ℕ} (P : Presentation d)
    (leftMask rightMask : List Bool) :
    Program (PlaneInput P × List (ℕ × List ℕ))
      (List (ℕ × List ℕ))
      (prodBitEncoding (planeInputBitEncoding P) Rows_finiteNetworkFixedNonAffineRowsProgram) Rows_finiteNetworkFixedNonAffineRowsProgram :=
  retainedFramedFilter
    (prodBitEncoding (planeInputBitEncoding P) Rows_finiteNetworkFixedNonAffineRowsProgram) Row_finiteNetworkFixedNonAffineRowsProgram
    (projectSecond (planeInputBitEncoding P) Rows_finiteNetworkFixedNonAffineRowsProgram)
    (finiteNetworkFixedNonAffineRowPredicateProgram
      P leftMask rightMask)

/-- The non-affine rows program keeps the occurrence rows whose palette label is marked non-affine. -/
@[simp] theorem finiteNetworkFixedNonAffineRowsProgram_run
    {d : ℕ} (P : Presentation d)
    (leftMask rightMask : List Bool)
    (input : PlaneInput P)
    (rows : List (ℕ × List ℕ)) :
    (finiteNetworkFixedNonAffineRowsProgram
      P leftMask rightMask).run (input, rows) =
      rows.filter fun row =>
        finiteNetworkFixedNonAffineAt leftMask rightMask
          ((closedRawLabelRows input.val)[row.1]?.getD
            (false, leftMask.length)) := by
  rw [finiteNetworkFixedNonAffineRowsProgram,
    retainedFramedFilter_run]
  simp

/-- Cup mass-one rows filtered to the actual signature indices marked
non-affine by two fixed Boolean tables. -/
noncomputable def finiteNetworkOfficialCupNonAffineRowsProgram
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool) :
    Program (PlaneInput P × List ℚ)
      (List (ℕ × List ℕ))
      (prodBitEncoding (planeInputBitEncoding P) QL_finiteNetworkFixedNonAffineRowsProgram) Rows_finiteNetworkFixedNonAffineRowsProgram :=
  (finiteNetworkFixedNonAffineRowsProgram P leftMask rightMask).comp
    (finiteNetworkOfficialCupAffineRowsProgram P tables)

/-- The official cup non-affine rows program keeps the non-affine occurrence rows of the input. -/
@[simp] theorem finiteNetworkOfficialCupNonAffineRowsProgram_run
    {d : ℕ} (P : Presentation d)
    (tables : FiniteNetworkPaletteDomains)
    (leftMask rightMask : List Bool)
    (input : PlaneInput P) (witness : List ℚ) :
    (finiteNetworkOfficialCupNonAffineRowsProgram
      P tables leftMask rightMask).run (input, witness) =
      (finiteNetworkFixedNonAffineRowsProgram
        P leftMask rightMask).run
          ((finiteNetworkOfficialCupAffineRowsProgram P tables).run
            (input, witness)) := by
  simp only [finiteNetworkOfficialCupNonAffineRowsProgram,
    Program.comp_run]

end SymPlGH.Bridge
