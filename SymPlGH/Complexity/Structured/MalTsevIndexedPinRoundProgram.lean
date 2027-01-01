module

public import SymPlGH.Complexity.Structured.MalTsevIndexedPinAvailableProgram

/-!
# Source-paid one-round printer for a physically supplied pin

The pin index and value are carried in the input. The program
appends the original and available full rows, runs one complete
ternary round keyed by all physically marked coordinates, and
filters to the requested pin value.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev MalTsevIndexedPinRoundProgram.F (d : ℕ) := finBitEncoding d
open MalTsevIndexedPinRoundProgram
abbrev MalTsevIndexedPinRoundProgram.Row (d : ℕ) := listBitEncoding (F d)
abbrev MalTsevIndexedPinRoundProgram.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevIndexedPinRoundProgram.Markers := listBitEncoding unitBitEncoding
abbrev MalTsevIndexedPinRoundProgram.Indices := listBitEncoding natBitEncoding
abbrev MalTsevIndexedPinRoundProgram.Pin (d : ℕ) :=
  prodBitEncoding natBitEncoding (F d)
abbrev MalTsevIndexedPinRoundProgram.Input (d : ℕ) :=
  prodBitEncoding (Pin d)
    (prodBitEncoding Markers
      (prodBitEncoding (Rows d) (Rows d)))

/-- The rows of one pinning round with a supplied pin. -/
noncomputable def malTsevIndexedPinRoundRows
    {d : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (pinIndex : ℕ) (value : Fin d)
    (markers : List Unit)
    (frames available : List (List (Fin d))) :
    List (List (Fin d)) :=
  malTsevFilterProjectedWitnesses default
    [pinIndex] [[value]]
    (malTsevProjectedWitnessRound default operation
      (malTsevMarkerIndices markers)
        (frames ++ available))

/-- The polynomial-time program sending `((pinIndex, value), (markers, (frames, available)))` to
    `malTsevIndexedPinRoundRows default operation pinIndex value markers frames available`. -/
noncomputable def malTsevIndexedPinRoundProgram
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((ℕ × Fin d) ×
        (List Unit ×
          (List (List (Fin d)) ×
            List (List (Fin d)))))
      (List (List (Fin d)))
      (Input d) (Rows d) := by
  let F := F d
  let R := Row d
  let Rs := Rows d
  let M := Markers
  let I := Indices
  let P := Pin d
  let In := Input d
  let payloadEncoding :=
    prodBitEncoding M (prodBitEncoding Rs Rs)
  let pin : Program _ (ℕ × Fin d) In P :=
    projectFirst P payloadEncoding
  let pinIndex : Program _ ℕ In natBitEncoding :=
    (projectFirst natBitEncoding F).comp pin
  let value : Program _ (Fin d) In F :=
    (projectSecond natBitEncoding F).comp pin
  let payload : Program _
      (List Unit × (List (List (Fin d)) ×
        List (List (Fin d))))
      In payloadEncoding :=
    projectSecond P payloadEncoding
  let markers : Program _ (List Unit) In M :=
    (projectFirst M (prodBitEncoding Rs Rs)).comp
      payload
  let rowPair : Program _
      (List (List (Fin d)) ×
        List (List (Fin d)))
      In (prodBitEncoding Rs Rs) :=
    (projectSecond M (prodBitEncoding Rs Rs)).comp
      payload
  let seed : Program _ (List (List (Fin d))) In Rs :=
    (appendFramedList R).comp rowPair
  let indices : Program _ (List ℕ) In I :=
    ((mapFramedList
      (projectFirst natBitEncoding unitBitEncoding)).comp
        (enumerateFramedList unitBitEncoding)).comp
          markers
  let round : Program _ (List (List (Fin d))) In Rs :=
    (malTsevProjectedWitnessRoundProgram d
      default operation).comp
        (indices.fanout seed)
  let pinIndexList : Program _ (List ℕ) In I :=
    (singletonFramedList natBitEncoding).comp
      pinIndex
  let allowed : Program _ (List (List (Fin d))) In Rs :=
    (singletonFramedList R).comp
      ((singletonFramedList F).comp value)
  let filterContext : Program _
      (List ℕ × List (List (Fin d))) In
      (prodBitEncoding I Rs) :=
    pinIndexList.fanout allowed
  exact (malTsevFilterProjectedWitnessesProgram d
    default).comp (filterContext.fanout round)

/-- The program computes one indexed-pin round. -/
@[simp] theorem malTsevIndexedPinRoundProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (pinIndex : ℕ) (value : Fin d)
    (markers : List Unit)
    (frames available : List (List (Fin d))) :
    (malTsevIndexedPinRoundProgram d default
      operation).run
        ((pinIndex, value),
          (markers, (frames, available))) =
      malTsevIndexedPinRoundRows default operation
        pinIndex value markers frames available := by
  have hproj :
      (projectFirst natBitEncoding
        unitBitEncoding).run =
        (Prod.fst : (ℕ × Unit) → ℕ) := by
    funext pair
    rfl
  simp [malTsevIndexedPinRoundProgram,
    malTsevIndexedPinRoundRows,
    malTsevMarkerIndices, hproj]

end SymPlGH.Complexity.Structured
