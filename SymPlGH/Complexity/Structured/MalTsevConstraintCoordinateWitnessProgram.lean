module

public import SymPlGH.Complexity.Structured.MalTsevConstraintProjectedWitnessProgram
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Constraint witnesses with one extra coordinate

For a constraint on coordinates `I`, a frame insertion needs full
witnesses for the projection on `I ++ [i]`. The physical closure uses
that extended index list; the final filter checks the constraint on
`I`. Repeated indices in `I` are allowed. The projected arity is a
fixed program parameter, while the coordinate `i`, support table,
and input rows are physically supplied.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

abbrev MalTsevConstraintCoordinateWitnessProgram.F (d : ℕ) := finBitEncoding d
open MalTsevConstraintCoordinateWitnessProgram
abbrev MalTsevConstraintCoordinateWitnessProgram.Row (d : ℕ) := listBitEncoding (F d)
abbrev MalTsevConstraintCoordinateWitnessProgram.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevConstraintCoordinateWitnessProgram.Indices := listBitEncoding natBitEncoding
abbrev MalTsevConstraintCoordinateWitnessProgram.Context (d : ℕ) :=
  prodBitEncoding Indices (Rows d)
abbrev MalTsevConstraintCoordinateWitnessProgram.Payload (d : ℕ) :=
  prodBitEncoding natBitEncoding (Rows d)
abbrev MalTsevConstraintCoordinateWitnessProgram.Input (d : ℕ) :=
  prodBitEncoding (Context d) (Payload d)

/-- The program printing the constraint witnesses with one extra coordinate. -/
noncomputable def malTsevConstraintCoordinateWitnessProgram
    (d constraintArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((List ℕ × List (List (Fin d))) ×
        (ℕ × List (List (Fin d))))
      (List (List (Fin d)))
      (Input d) (Rows d) := by
  let I := Indices
  let Rs := Rows d
  let C := Context d
  let P := Payload d
  let In := Input d
  let context : Program _
      (List ℕ × List (List (Fin d))) In C :=
    projectFirst C P
  let payload : Program _
      (ℕ × List (List (Fin d))) In P :=
    projectSecond C P
  let indices : Program _ (List ℕ) In I :=
    (projectFirst I Rs).comp context
  let coordinate : Program _ ℕ In natBitEncoding :=
    (projectFirst natBitEncoding Rs).comp payload
  let rows : Program _
      (List (List (Fin d))) In Rs :=
    (projectSecond natBitEncoding Rs).comp payload
  let extended : Program _ (List ℕ) In I :=
    (appendFramedList natBitEncoding).comp
      (indices.fanout
        ((singletonFramedList natBitEncoding).comp
          coordinate))
  let closure : Program _
      (List (List (Fin d))) In Rs :=
    (malTsevProjectedWitnessBoundedProgram d
      (constraintArity + 1) default operation).comp
        (extended.fanout rows)
  exact (malTsevFilterProjectedWitnessesProgram
    d default).comp (context.fanout closure)

/-- The program filters the bounded projected witnesses on the constraint indices extended by the
    coordinate. -/
@[simp] theorem malTsevConstraintCoordinateWitnessProgram_run
    (d constraintArity : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (indices : List ℕ) (allowed : List (List (Fin d)))
    (coordinate : ℕ) (rows : List (List (Fin d))) :
    (malTsevConstraintCoordinateWitnessProgram d
      constraintArity default operation).run
        ((indices, allowed), (coordinate, rows)) =
      malTsevFilterProjectedWitnesses default
        indices allowed
        ((malTsevProjectedWitnessBoundedProgram d
          (constraintArity + 1) default operation).run
            (indices ++ [coordinate], rows)) := by
  simp [malTsevConstraintCoordinateWitnessProgram]

private theorem projectedKey_take_extended
    {d : ℕ} (default : Fin d)
    (indices : List ℕ) (coordinate : ℕ)
    (row : List (Fin d)) :
    (malTsevProjectedKey default
      (indices ++ [coordinate]) row).take indices.length =
      malTsevProjectedKey default indices row := by
  simp [malTsevProjectedKey]

/-- All printed rows are full witnesses in the updated relation. -/
theorem malTsevConstraintCoordinateWitnessProgram_sound
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hsubset : ∀ tuple : Fin n → Fin d,
      List.ofFn tuple ∈ rows → relation tuple)
    (indices : List ℕ) (allowed : List (List (Fin d)))
    (coordinate : ℕ) (row : List (Fin d))
    (hrow : row ∈
      (malTsevConstraintCoordinateWitnessProgram d
        indices.length default operation).run
          ((indices, allowed), (coordinate, rows))) :
    ∃ tuple : Fin n → Fin d,
      row = List.ofFn tuple ∧ relation tuple ∧
        malTsevProjectedKey default indices row ∈
          allowed := by
  rw [malTsevConstraintCoordinateWitnessProgram_run,
    malTsevFilterProjectedWitnesses] at hrow
  obtain ⟨hprinted, haccept⟩ :=
    List.mem_filter.mp hrow
  have hsource : ∀ source ∈ rows,
      ∃ tuple : Fin n → Fin d,
        source = List.ofFn tuple ∧ relation tuple := by
    intro source hsource
    have hlength := hrows source hsource
    let tuple := malTsevRowTuple default n source
    have htupleMem : List.ofFn tuple ∈ rows := by
      change List.ofFn
        (malTsevRowTuple default n source) ∈ rows
      rw [malTsevRowTuple_ofFn default source hlength]
      exact hsource
    exact ⟨tuple,
      (malTsevRowTuple_ofFn default source hlength).symm,
      hsubset tuple htupleMem⟩
  obtain ⟨tuple, hsame, hrelation⟩ :=
    malTsevProjectedWitnessRounds_sound default
      operation relation hpreserves
      (indices ++ [coordinate])
      (d ^ (indices.length + 1)) rows hsource row
      (by simpa only
        [malTsevProjectedWitnessBoundedProgram_run]
          using hprinted)
  exact ⟨tuple, hsame, hrelation,
    of_decide_eq_true haccept⟩

/-- Every solution of the updated relation has its `I ++ [i]`
projection represented by a printed full row. -/
theorem malTsevConstraintCoordinateWitnessProgram_covers
    {d n : ℕ} (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (relation : (Fin n → Fin d) → Prop)
    (hpreserves : SymPlGH.PreservesRelation
      operation relation)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = n)
    (hframe : MalTsevFrame relation
      (fun tuple => List.ofFn tuple ∈ rows))
    (indices : List ℕ)
    (hindices : ∀ index ∈ indices, index < n)
    (allowed : List (List (Fin d)))
    (coordinate : Fin n)
    (target : Fin n → Fin d)
    (htarget : relation target)
    (hallowed : malTsevProjectedKey default indices
      (List.ofFn target) ∈ allowed) :
    malTsevProjectedKey default
        (indices ++ [coordinate.val])
        (List.ofFn target) ∈
      ((malTsevConstraintCoordinateWitnessProgram d
        indices.length default operation).run
          ((indices, allowed),
            (coordinate.val, rows))).map
        (malTsevProjectedKey default
          (indices ++ [coordinate.val])) := by
  let extended := indices ++ [coordinate.val]
  have hextended : ∀ index ∈ extended,
      index < n := by
    intro index hindex
    rcases List.mem_append.mp hindex with
      hsource | hcoordinate
    · exact hindices index hsource
    · simp only [List.mem_singleton] at hcoordinate
      subst index
      exact coordinate.isLt
  have htyped : MalTsevFrame relation
      (fun tuple => tuple ∈
        malTsevTypedRows default n rows) :=
    malTsevFrame_typedRows default relation rows
      hrows hframe
  have hcover :=
    projectedWitnessBounded_covers_relation
      default operation hmalTsev relation hpreserves
      (malTsevTypedRows default n rows)
      htyped extended hextended target htarget
  rw [malTsevTypedRows_map_ofFn default rows hrows]
    at hcover
  obtain ⟨row, hrow, hkey⟩ :=
    List.mem_map.mp hcover
  have hlength : extended.length = indices.length + 1 := by
    simp [extended]
  rw [hlength] at hrow
  have hrowAllowed : malTsevProjectedKey default
      indices row ∈ allowed := by
    have hkeyI : malTsevProjectedKey default
        indices row = malTsevProjectedKey default
          indices (List.ofFn target) := by
      have htake := congrArg
        (fun key : List (Fin d) =>
          key.take indices.length) hkey
      simpa only [extended, projectedKey_take_extended]
        using htake
    exact hkeyI.symm ▸ hallowed
  rw [malTsevConstraintCoordinateWitnessProgram_run]
  exact List.mem_map.mpr
    ⟨row, List.mem_filter.mpr
      ⟨hrow, decide_eq_true hrowAllowed⟩, hkey⟩

end SymPlGH.Complexity.Structured
