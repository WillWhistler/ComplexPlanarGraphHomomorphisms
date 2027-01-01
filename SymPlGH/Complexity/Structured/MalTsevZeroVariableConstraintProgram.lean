module

public import SymPlGH.Complexity.Structured.MalTsevConstraintSupportPreservation
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.Conditional

/-!
# The zero-variable CSP branch

There is one empty assignment. A support-table constraint with no
indices accepts it exactly when its printed table contains the empty
row. This program checks that the supplied initial frame contains
the empty row and that every physically listed constraint accepts
it, then prints either `[[]]` or `[]`. Its output is constant size.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

abbrev MalTsevZeroVariableConstraintProgram.F (d : ℕ) := finBitEncoding d
open MalTsevZeroVariableConstraintProgram
abbrev MalTsevZeroVariableConstraintProgram.Row (d : ℕ) := listBitEncoding (F d)
abbrev MalTsevZeroVariableConstraintProgram.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevZeroVariableConstraintProgram.Markers := listBitEncoding unitBitEncoding
abbrev MalTsevZeroVariableConstraintProgram.Indices := listBitEncoding natBitEncoding
abbrev MalTsevZeroVariableConstraintProgram.State (d : ℕ) :=
  prodBitEncoding Markers (Rows d)
abbrev MalTsevZeroVariableConstraintProgram.Constraint (d : ℕ) :=
  prodBitEncoding Indices (Rows d)
abbrev MalTsevZeroVariableConstraintProgram.Input (d : ℕ) :=
  prodBitEncoding (State d)
    (listBitEncoding (Constraint d))

noncomputable def malTsevZeroConstraintAcceptedProgram
    (d : ℕ) (default : Fin d) :
    Program
      (List ℕ × List (List (Fin d))) Bool
      (Constraint d) boolBitEncoding := by
  let C := Constraint d
  let empty : Program _ (List (Fin d)) C
      (Row d) :=
    constant C (Row d) []
  exact (malTsevProjectedWitnessAllowedProgram d
    default).comp
      ((Program.identity C).fanout empty)

@[simp] theorem malTsevZeroConstraintAcceptedProgram_run
    (d : ℕ) (default : Fin d)
    (indices : List ℕ)
    (allowed : List (List (Fin d))) :
    (malTsevZeroConstraintAcceptedProgram d
      default).run (indices, allowed) =
      decide (malTsevProjectedKey default indices
        [] ∈ allowed) := by
  simp [malTsevZeroConstraintAcceptedProgram]

/-- The program handling the CSP instances with no variables. -/
noncomputable def malTsevZeroVariableConstraintProgram
    (d : ℕ) (default : Fin d) :
    Program
      ((List Unit × List (List (Fin d))) ×
        List (List ℕ × List (List (Fin d))))
      (List (List (Fin d)))
      (Input d) (Rows d) := by
  let M := Markers
  let Rs := Rows d
  let S := State d
  let C := Constraint d
  let In := Input d
  let state : Program _
      (List Unit × List (List (Fin d))) In S :=
    projectFirst S (listBitEncoding C)
  let entries : Program _
      (List (List ℕ × List (List (Fin d))))
      In (listBitEncoding C) :=
    projectSecond S (listBitEncoding C)
  let rows : Program _
      (List (List (Fin d))) In Rs :=
    (projectSecond M Rs).comp state
  let emptyIndices : Program _ (List ℕ) In
      Indices :=
    constant In Indices []
  let emptyRow : Program _ (List (Fin d)) In
      (Row d) :=
    constant In (Row d) []
  let initialAccepted : Program _ Bool In
      boolBitEncoding :=
    (malTsevProjectedWitnessAllowedProgram d
      default).comp
        ((emptyIndices.fanout rows).fanout
          emptyRow)
  let entryBits : Program _ (List Bool) In
      (listBitEncoding boolBitEncoding) :=
    (mapFramedList
      (malTsevZeroConstraintAcceptedProgram d
        default)).comp entries
  let allAccepted : Program _ Bool In
      boolBitEncoding :=
    allBoolFramedListProgram.comp entryBits
  let accept : Program _ Bool In
      boolBitEncoding :=
    andBoolProgram.comp
      (initialAccepted.fanout allAccepted)
  let yes : Program _ (List (List (Fin d)))
      In Rs :=
    constant In Rs [[]]
  let no : Program _ (List (List (Fin d)))
      In Rs :=
    constant In Rs []
  exact (selectByBool Rs).comp
    (accept.fanout (yes.fanout no))

/-- With no variables, the program returns the single empty row exactly when the initial frame and
    every constraint accept the empty assignment. -/
@[simp] theorem malTsevZeroVariableConstraintProgram_run
    (d : ℕ) (default : Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (entries : List (List ℕ × List (List (Fin d)))) :
    (malTsevZeroVariableConstraintProgram d
      default).run ((markers, rows), entries) =
      if decide ([] ∈ rows) &&
          (entries.map fun entry =>
            decide (malTsevProjectedKey default
              entry.1 [] ∈ entry.2)).foldl
            (fun accumulator value =>
              accumulator && value) true
      then [[]] else [] := by
  have hbits :
      entries.map
          (malTsevZeroConstraintAcceptedProgram d
            default).run =
        entries.map (fun entry =>
          decide (malTsevProjectedKey default
            entry.1 [] ∈ entry.2)) := by
    apply List.map_congr_left
    intro entry _
    rcases entry with ⟨indices, allowed⟩
    exact malTsevZeroConstraintAcceptedProgram_run
      d default indices allowed
  simp [malTsevZeroVariableConstraintProgram,
    malTsevProjectedKey, hbits]

/-- The constant-size zero-variable machine prints a frame for the
exact conjunction. Valid constraints have no variable indices;
their support tables may be empty or contain the empty row. -/
theorem malTsevZeroVariableConstraintProgram_isFrame
    {d : ℕ} (default : Fin d)
    (relation : (Fin 0 → Fin d) → Prop)
    (rows : List (List (Fin d)))
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (entries : List (List ℕ × List (List (Fin d))))
    (hindices : ∀ entry ∈ entries,
      entry.1 = []) :
    MalTsevFrame
      (MalTsevConstraintConjunction default relation entries)
      (fun tuple => List.ofFn tuple ∈
        (malTsevZeroVariableConstraintProgram d
          default).run (([], rows), entries)) := by
  let bits := entries.map fun entry =>
    decide (malTsevProjectedKey default
      entry.1 [] ∈ entry.2)
  let accepted := decide ([] ∈ rows) &&
    bits.foldl (fun accumulator value =>
      accumulator && value) true
  have hbits : bits.foldl
      (fun accumulator value =>
        accumulator && value) true = true ↔
      ∀ entry ∈ entries,
        malTsevProjectedKey default entry.1
          [] ∈ entry.2 := by
    rw [← allBoolFramedListProgram_run,
      allBoolFramedListProgram_eq_true_iff]
    constructor
    · intro h entry hentry
      have hbit := h
        (decide (malTsevProjectedKey default
          entry.1 [] ∈ entry.2))
        (List.mem_map.mpr ⟨entry, hentry, rfl⟩)
      exact of_decide_eq_true hbit
    · intro h value hvalue
      obtain ⟨entry, hentry, rfl⟩ :=
        List.mem_map.mp hvalue
      exact decide_eq_true (h entry hentry)
  have haccept (tuple : Fin 0 → Fin d) :
      accepted = true ↔
        MalTsevConstraintConjunction default
          relation entries tuple := by
    have hrowIff : [] ∈ rows ↔ relation tuple := by
      constructor
      · intro hrow
        exact hframe.subset tuple (by simpa using hrow)
      · intro htuple
        obtain ⟨witness, hwitness⟩ :=
          hframe.nonempty_of_nonempty tuple htuple
        simpa using hwitness
    simp only [accepted, Bool.and_eq_true,
      decide_eq_true_eq, hbits,
      MalTsevConstraintConjunction]
    constructor
    · rintro ⟨hrow, hall⟩
      refine ⟨hrowIff.mp hrow, ?_⟩
      intro entry hentry
      have hempty := hindices entry hentry
      simpa [MalTsevConstraintSatisfied,
        hempty, malTsevProjectedKey]
        using hall entry hentry
    · rintro ⟨htuple, hall⟩
      refine ⟨hrowIff.mpr htuple, ?_⟩
      intro entry hentry
      have hempty := hindices entry hentry
      have h := hall entry hentry
      simpa [MalTsevConstraintSatisfied,
        hempty, malTsevProjectedKey] using h
  have hrun :
      (malTsevZeroVariableConstraintProgram d
        default).run (([], rows), entries) =
      if accepted then [[]] else [] :=
    malTsevZeroVariableConstraintProgram_run
      d default [] rows entries
  rw [hrun]
  refine ⟨?_, ?_, ?_⟩
  · intro tuple htuple
    have htrue : accepted = true := by
      by_cases h : accepted = true
      · exact h
      · cases accepted <;> simp_all
    exact (haccept tuple).mp htrue
  · intro tuple htuple
    have htrue := (haccept tuple).mpr htuple
    refine ⟨tuple, ?_⟩
    simp [htrue]
  · intro coordinate
    exact coordinate.elim0

end SymPlGH.Complexity.Structured
