module

public import SymPlGH.Complexity.Structured.MalTsevIndexedPinCompressedProgram
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Encoding.FinListUniformSize

/-!
# Source-paid client for prefix pinning

Each physically framed (index,value) entry pins one coordinate,
immediately compresses to at most n*d full rows, and retains the
unchanged marker list. The client is total on malformed entries;
the later semantic theorem restricts to canonical consecutive
prefix indices.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

abbrev MalTsevPrefixPinFoldClient.F (d : ℕ) := finBitEncoding d
open MalTsevPrefixPinFoldClient
abbrev MalTsevPrefixPinFoldClient.Row (d : ℕ) := listBitEncoding (F d)
abbrev MalTsevPrefixPinFoldClient.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevPrefixPinFoldClient.Markers := listBitEncoding unitBitEncoding
abbrev MalTsevPrefixPinFoldClient.State (d : ℕ) :=
  prodBitEncoding Markers (Rows d)
abbrev MalTsevPrefixPinFoldClient.Entry (d : ℕ) :=
  prodBitEncoding natBitEncoding (F d)
abbrev MalTsevPrefixPinFoldClient.Input (d : ℕ) :=
  prodBitEncoding (State d) (Entry d)

/-- One step of prefix pinning: pin the next index to its value. -/
noncomputable def malTsevPrefixPinStep
    {d : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (state : List Unit × List (List (Fin d)))
    (entry : ℕ × Fin d) :
    List Unit × List (List (Fin d)) :=
  (state.1,
    (malTsevIndexedPinCompressedProgram d default
      operation).run (entry, state))

/-- The polynomial-time program sending `(state, entry)` to `malTsevPrefixPinStep default operation
    state entry`. -/
noncomputable def malTsevPrefixPinFoldClient
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List Unit × List (List (Fin d))) ×
        (ℕ × Fin d))
      (List Unit × List (List (Fin d)))
      (Input d) (State d) := by
  let S := State d
  let E := Entry d
  let In := Input d
  let old : Program _
      (List Unit × List (List (Fin d))) In S :=
    projectFirst S E
  let entry : Program _ (ℕ × Fin d) In E :=
    projectSecond S E
  let markers : Program _ (List Unit) In Markers :=
    (projectFirst Markers (Rows d)).comp old
  let pinned : Program _ (List (List (Fin d)))
      In (Rows d) :=
    (malTsevIndexedPinCompressedProgram d default
      operation).comp (entry.fanout old)
  exact markers.fanout pinned

/-- The client performs one prefix-pin step on the state. -/
@[simp] theorem malTsevPrefixPinFoldClient_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (state : List Unit × List (List (Fin d)))
    (entry : ℕ × Fin d) :
    (malTsevPrefixPinFoldClient d default
      operation).run (state, entry) =
        malTsevPrefixPinStep default operation
          state entry := by
  simp [malTsevPrefixPinFoldClient,
    malTsevPrefixPinStep]

/-- Folding prefix pins leaves the marker list unchanged. -/
theorem malTsevPrefixPin_stateAfter_markers
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (initial : List Unit × List (List (Fin d)))
    (consumed : List (ℕ × Fin d)) :
    (stateAfter
      (malTsevPrefixPinFoldClient d default
        operation).run initial consumed).1 =
      initial.1 := by
  induction consumed generalizing initial with
  | nil => rfl
  | cons entry rest ih =>
      change
        (stateAfter
          (malTsevPrefixPinFoldClient d default
            operation).run
          ((malTsevPrefixPinFoldClient d default
            operation).run (initial, entry))
          rest).1 = initial.1
      rw [ih]
      simp [malTsevPrefixPinStep]

/-- After at least one prefix pin, the frame has at most `n * d` rows, where `n` is the number of
    markers. -/
theorem malTsevPrefixPin_stateAfter_rowCount
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (initial : List Unit × List (List (Fin d)))
    (consumed : List (ℕ × Fin d))
    (hne : consumed ≠ []) :
    (stateAfter
      (malTsevPrefixPinFoldClient d default
        operation).run initial consumed).2.length ≤
      initial.1.length * d := by
  induction consumed generalizing initial with
  | nil => contradiction
  | cons entry rest ih =>
      let next :=
        (malTsevPrefixPinFoldClient d default
          operation).run (initial, entry)
      change
        (stateAfter
          (malTsevPrefixPinFoldClient d default
            operation).run next rest).2.length ≤
          initial.1.length * d
      by_cases hrest : rest = []
      · subst rest
        change next.2.length ≤ initial.1.length * d
        change
          ((malTsevIndexedPinCompressedProgram d default
            operation).run
              (entry, initial)).length ≤
            initial.1.length * d
        exact malTsevIndexedPinCompressedProgram_rowCount_le
          d default operation entry.1 entry.2
            initial.1 initial.2
      · have htail := ih next hrest
        have hnextMarkers : next.1 = initial.1 := by
          simp [next, malTsevPrefixPinStep]
        rw [hnextMarkers] at htail
        exact htail

/-- After at least one prefix pin, every frame row has length the number of markers. -/
theorem malTsevPrefixPin_stateAfter_rowLength
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (initial : List Unit × List (List (Fin d)))
    (consumed : List (ℕ × Fin d))
    (hne : consumed ≠ [])
    (row : List (Fin d))
    (hrow : row ∈
      (stateAfter
        (malTsevPrefixPinFoldClient d default
          operation).run initial consumed).2) :
    row.length = initial.1.length := by
  induction consumed generalizing initial with
  | nil => contradiction
  | cons entry rest ih =>
      let next :=
        (malTsevPrefixPinFoldClient d default
          operation).run (initial, entry)
      change row ∈
        (stateAfter
          (malTsevPrefixPinFoldClient d default
            operation).run next rest).2 at hrow
      by_cases hrest : rest = []
      · subst rest
        change row ∈ next.2 at hrow
        change row.length = initial.1.length
        exact malTsevIndexedPinCompressedProgram_row_length
          default operation entry.1 entry.2
            initial.1 initial.2 row hrow
      · have htail := ih next hrest hrow
        have hmarkers : next.1 = initial.1 := by
          simp [next, malTsevPrefixPinStep]
        rw [hmarkers] at htail
        exact htail

end SymPlGH.Complexity.Structured
