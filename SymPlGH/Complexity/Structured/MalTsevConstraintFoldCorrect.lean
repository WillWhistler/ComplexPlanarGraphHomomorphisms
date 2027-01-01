module

public import SymPlGH.Complexity.Structured.MalTsevConstraintFoldProgram

/-!
# A frame for a conjunction of physically supplied constraints

For fixed constraint arity, the source-paid fold starts from a
supplied frame and inserts each physically framed constraint. The
invariant retains the exact conjunction relation, full row arity,
and Mal'tsev preservation. Support preservation and valid indices
are explicit per-entry hypotheses; the fold program itself is total
on arbitrary input streams.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core
open SymPlGH.Complexity.TM2ThreadedListFold

/-- Satisfaction of one support-table constraint by a full tuple. -/
def MalTsevConstraintSatisfied
    {d n : ℕ} (default : Fin d)
    (entry : List ℕ × List (List (Fin d)))
    (tuple : Fin n → Fin d) : Prop :=
  malTsevProjectedKey default entry.1
    (List.ofFn tuple) ∈ entry.2

/-- The relation after inserting a displayed list of constraints. -/
def MalTsevConstraintConjunction
    {d n : ℕ} (default : Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (entries : List (List ℕ × List (List (Fin d))))
    (tuple : Fin n → Fin d) : Prop :=
  relation tuple ∧
    ∀ entry ∈ entries,
      MalTsevConstraintSatisfied default entry tuple

/-- A fixed-arity entry has valid variable positions and its
support predicate is preserved by the supplied Mal'tsev operation. -/
def MalTsevConstraintEntrySpec
    {d : ℕ} (n : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (constraintArity : ℕ)
    (entry : List ℕ × List (List (Fin d))) : Prop :=
  entry.1.length = constraintArity ∧
  (∀ index ∈ entry.1, index < n) ∧
  SymPlGH.PreservesRelation operation
    (MalTsevConstraintSatisfied (n := n)
      default entry)

/-- The conjunction with `entry :: rest` is the conjunction with `rest` of the relation restricted
    by `entry`. -/
theorem malTsevConstraintConjunction_cons
    {d n : ℕ} (default : Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (entry : List ℕ × List (List (Fin d)))
    (rest : List (List ℕ × List (List (Fin d)))) :
    MalTsevConstraintConjunction default relation
      (entry :: rest) =
    MalTsevConstraintConjunction default
      (fun tuple => relation tuple ∧
        MalTsevConstraintSatisfied default entry tuple)
      rest := by
  funext tuple
  simp [MalTsevConstraintConjunction, and_assoc]

/-- If the relation and every supplied constraint are preserved by the operation, so is their
    conjunction. -/
theorem malTsevConstraintConjunction_preserves
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (entries : List (List ℕ × List (List (Fin d))))
    (hsupport : ∀ entry ∈ entries,
      SymPlGH.PreservesRelation operation
        (MalTsevConstraintSatisfied (n := n)
          default entry)) :
    SymPlGH.PreservesRelation operation
      (MalTsevConstraintConjunction default relation
        entries) := by
  intro first second third hfirst hsecond hthird
  refine ⟨hpreserves first second third
    hfirst.1 hsecond.1 hthird.1, ?_⟩
  intro entry hentry
  exact (hsupport entry hentry) first second third
    (hfirst.2 entry hentry)
    (hsecond.2 entry hentry)
    (hthird.2 entry hentry)

/-- Every prefix of the source-paid constraint fold prints a frame
for exactly the conjunction consumed so far. The current theorem
uses positive variable arity, as does the checked small-frame
compressor; the zero-variable case is a separate finite branch. -/
theorem malTsevConstraintFold_stateAfter_isFrame
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (constraintArity : ℕ)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (hn : 0 < n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (entries : List (List ℕ × List (List (Fin d))))
    (hentries : ∀ entry ∈ entries,
      MalTsevConstraintEntrySpec n default operation
        constraintArity entry) :
    MalTsevFrame
      (MalTsevConstraintConjunction default relation entries)
      (fun tuple => List.ofFn tuple ∈
        (stateAfter
          (malTsevConstraintFoldClient d
            constraintArity default operation).run
            (markers, rows) entries).2) := by
  induction entries generalizing relation rows with
  | nil =>
      have hrelation :
          MalTsevConstraintConjunction default relation
            [] = relation := by
        funext tuple
        simp [MalTsevConstraintConjunction]
      rw [hrelation]
      simpa [stateAfter] using hframe
  | cons entry rest ih =>
      have hspec := hentries entry (by simp)
      have htail : ∀ next ∈ rest,
          MalTsevConstraintEntrySpec n default operation
            constraintArity next := by
        intro next hnext
        exact hentries next (by simp [hnext])
      let updated : (Fin n → Fin d) → Prop :=
        fun tuple => relation tuple ∧
          MalTsevConstraintSatisfied default entry tuple
      have hupdatedPreserves :
          SymPlGH.PreservesRelation
            operation updated :=
        hpreserves.inter hspec.2.2
      let nextRows :=
        (malTsevConstraintFrameCompressedProgram d
          constraintArity default operation).run
            ((markers, rows), entry)
      have hnextFrame : MalTsevFrame updated
          (fun tuple => List.ofFn tuple ∈ nextRows) := by
        have hstep :=
          malTsevConstraintFrameCompressedProgram_isFrame
            default operation hmalTsev relation
            hpreserves markers hlen hn rows hrows
            hframe entry.1 hspec.2.1 entry.2
            hupdatedPreserves
        rw [hspec.1] at hstep
        exact hstep
      have hnextRows : ∀ row ∈ nextRows,
          row.length = n := by
        intro row hrow
        exact
          (malTsevConstraintFrameCompressedProgram_row_length
            constraintArity default operation
              markers rows entry.1 entry.2 row hrow).trans
                hlen
      have hresult :=
        ih updated hupdatedPreserves nextRows
          hnextRows hnextFrame htail
      rw [malTsevConstraintConjunction_cons default
        relation entry rest]
      change MalTsevFrame
        (MalTsevConstraintConjunction default
          updated rest)
        (fun tuple => List.ofFn tuple ∈
          (stateAfter
            (malTsevConstraintFoldClient d
              constraintArity default operation).run
              (markers, rows) (entry :: rest)).2)
      change MalTsevFrame
        (MalTsevConstraintConjunction default
          updated rest)
        (fun tuple => List.ofFn tuple ∈
          (stateAfter
            (malTsevConstraintFoldClient d
              constraintArity default operation).run
              (markers, nextRows) rest).2)
      exact hresult

/-- The standard-TM2 fixed-arity fold's exact output frame. -/
theorem malTsevConstraintFoldProgram_isFrame
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (constraintArity : ℕ)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (markers : List Unit) (hlen : markers.length = n)
    (hn : 0 < n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (entries : List (List ℕ × List (List (Fin d))))
    (hentries : ∀ entry ∈ entries,
      MalTsevConstraintEntrySpec n default operation
        constraintArity entry) :
    MalTsevFrame
      (MalTsevConstraintConjunction default relation entries)
      (fun tuple => List.ofFn tuple ∈
        ((malTsevConstraintFoldProgram d
          constraintArity default operation).run
            ((markers, rows), entries)).2) := by
  rw [malTsevConstraintFoldProgram_run]
  exact malTsevConstraintFold_stateAfter_isFrame
    default operation hmalTsev constraintArity
      relation hpreserves markers hlen hn
      rows hrows hframe entries hentries

/-- Folding constraints into a frame of rows of length `n` keeps every row of length `n`. -/
theorem malTsevConstraintFoldProgram_row_length
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (constraintArity : ℕ)
    (markers : List Unit) (hlen : markers.length = n)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (entries : List (List ℕ × List (List (Fin d))))
    (row : List (Fin d))
    (hrow : row ∈
      ((malTsevConstraintFoldProgram d
        constraintArity default operation).run
          ((markers, rows), entries)).2) :
    row.length = n := by
  rw [malTsevConstraintFoldProgram_run]
    at hrow
  by_cases hempty : entries = []
  · subst entries
    exact hrows row hrow
  · exact
      (malTsevConstraintFold_stateAfter_rowLength
        d constraintArity default operation
          (markers, rows) entries hempty
            row hrow).trans hlen

/-- The constraint fold program leaves the marker list unchanged. -/
theorem malTsevConstraintFoldProgram_markers
    {d : ℕ} (constraintArity : ℕ)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (entries : List (List ℕ × List (List (Fin d)))) :
    ((malTsevConstraintFoldProgram d
      constraintArity default operation).run
        ((markers, rows), entries)).1 =
      markers := by
  rw [malTsevConstraintFoldProgram_run]
  exact malTsevConstraintFold_stateAfter_markers
    d constraintArity default operation
      (markers, rows) entries

end SymPlGH.Complexity.Structured
