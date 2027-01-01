module

public import SymPlGH.Statement.FieldQuadraticGramRowProgram
public import SymPlGH.Complexity.Structured.FramedFixedWidthGridReshape
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Framed Smith phase triples to quadratic field tables

The official Smith printer supplies the phase triples in left-major
generator-pair order. This machine pays for the field polarization,
square row boundaries, and one normalized phase per generator. The
generator-word list is a physical width witness; the two outputs are
kept separately because even-order quadratic functions need more
than their polarization table.
-/

@[expose] public section

namespace SymPlGH.Statement

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {d : ℕ} (P : Presentation d)

abbrev PresentedQuadraticSmithPhaseTableProgram.N := natBitEncoding
open PresentedQuadraticSmithPhaseTableProgram
abbrev PresentedQuadraticSmithPhaseTableProgram.Word := listBitEncoding N
abbrev PresentedQuadraticSmithPhaseTableProgram.Words := listBitEncoding Word
noncomputable abbrev PresentedQuadraticSmithPhaseTableProgram.E (P : Presentation d) := P.bitEncoding
noncomputable abbrev PresentedQuadraticSmithPhaseTableProgram.Triple (P : Presentation d) :=
  prodBitEncoding (E P) (prodBitEncoding (E P) (E P))
noncomputable abbrev PresentedQuadraticSmithPhaseTableProgram.Triples (P : Presentation d) :=
  listBitEncoding (Triple P)
noncomputable abbrev PresentedQuadraticSmithPhaseTableProgram.FieldRow (P : Presentation d) :=
  listBitEncoding (E P)
noncomputable abbrev PresentedQuadraticSmithPhaseTableProgram.FieldRows (P : Presentation d) :=
  listBitEncoding (FieldRow P)
noncomputable abbrev PresentedQuadraticSmithPhaseTableProgram.Source (P : Presentation d) :=
  prodBitEncoding Words (Triples P)
noncomputable abbrev PresentedQuadraticSmithPhaseTableProgram.Target (P : Presentation d) :=
  prodBitEncoding (FieldRows P) (FieldRow P)

/-- Read the second generator's normalized phase from one source
triple. The first row of a complete left-major square lists every
generator once in its second coordinate. -/
noncomputable def Presentation.quadraticSmithSecondPhaseProgram :
    Program (P.K × (P.K × P.K)) P.K
      (Triple P) (E P) :=
  (projectSecond (E P) (E P)).comp
    (projectSecond (E P)
      (prodBitEncoding (E P) (E P)))

/-- The second phase program returns the third component of a triple. -/
@[simp] theorem Presentation.quadraticSmithSecondPhaseProgram_run
    (triple : P.K × (P.K × P.K)) :
    P.quadraticSmithSecondPhaseProgram.run triple =
      triple.2.2 := rfl

/-- A complete flat field Gram row is reshaped to the square whose
height and width are the number of physically printed generators. -/
noncomputable def Presentation.quadraticSmithPolarRowsProgram :
    Program (List (List ℕ) × List (P.K × (P.K × P.K)))
      (List (List P.K)) (Source P) (FieldRows P) := by
  let markers : Program _ (List (List ℕ)) (Source P) Words :=
    projectFirst Words (Triples P)
  let triples : Program _ (List (P.K × (P.K × P.K)))
      (Source P) (Triples P) :=
    projectSecond Words (Triples P)
  let polar : Program _ (List P.K) (Source P) (FieldRow P) :=
    P.fieldQuadraticGramRowProgram.comp triples
  exact (framedFixedWidthGridReshape Word Word (E P)).comp
    ((markers.fanout markers).fanout polar)

/-- The polar rows program splits the quotients `q / (r * s)` of the triples into as many rows as
    there are generators, each of that length. -/
@[simp] theorem Presentation.quadraticSmithPolarRowsProgram_run
    (generators : List (List ℕ))
    (triples : List (P.K × (P.K × P.K))) :
    P.quadraticSmithPolarRowsProgram.run
        (generators, triples) =
      (List.replicate generators.length generators.length).splitLengths
        (triples.map fun triple =>
          triple.1 / (triple.2.1 * triple.2.2)) := by
  simp [Presentation.quadraticSmithPolarRowsProgram]

/-- The first physical square row supplies the second-coordinate
normalized phase of each generator. A missing triple yields a short
row rather than an invented field value. -/
noncomputable def Presentation.quadraticSmithGeneratorPhaseRowProgram :
    Program (List (List ℕ) × List (P.K × (P.K × P.K)))
      (List P.K) (Source P) (FieldRow P) := by
  let markers : Program _ (List (List ℕ)) (Source P) Words :=
    projectFirst Words (Triples P)
  let triples : Program _ (List (P.K × (P.K × P.K)))
      (Source P) (Triples P) :=
    projectSecond Words (Triples P)
  let count : Program _ ℕ (Source P) N :=
    (lengthFramedList Word).comp markers
  let first : Program _ (List (P.K × (P.K × P.K)))
      (Source P) (Triples P) :=
    (takeFramedList (Triple P)).comp (count.fanout triples)
  exact (mapFramedList P.quadraticSmithSecondPhaseProgram).comp first

/-- The generator phase row program reads the generator phases from the triples. -/
@[simp] theorem Presentation.quadraticSmithGeneratorPhaseRowProgram_run
    (generators : List (List ℕ))
    (triples : List (P.K × (P.K × P.K))) :
    P.quadraticSmithGeneratorPhaseRowProgram.run
        (generators, triples) =
      (triples.take generators.length).map fun triple =>
        triple.2.2 := by
  have hphase : P.quadraticSmithSecondPhaseProgram.run =
      fun triple : P.K × (P.K × P.K) => triple.2.2 := by
    funext triple
    rfl
  simp [Presentation.quadraticSmithGeneratorPhaseRowProgram,
    List.map_take, hphase]

/-- The paired, costed input table for the homogeneous finite-group
quadratic block machine. -/
noncomputable def Presentation.quadraticSmithPhaseTableProgram :
    Program (List (List ℕ) × List (P.K × (P.K × P.K)))
      (List (List P.K) × List P.K)
      (Source P) (Target P) :=
  P.quadraticSmithPolarRowsProgram.fanout
    P.quadraticSmithGeneratorPhaseRowProgram

/-- The Smith phase table program computes the phase table. -/
@[simp] theorem Presentation.quadraticSmithPhaseTableProgram_run
    (generators : List (List ℕ))
    (triples : List (P.K × (P.K × P.K))) :
    P.quadraticSmithPhaseTableProgram.run
        (generators, triples) =
      ((List.replicate generators.length generators.length).splitLengths
          (triples.map fun triple =>
            triple.1 / (triple.2.1 * triple.2.2)),
        (triples.take generators.length).map fun triple =>
          triple.2.2) := by
  simp [Presentation.quadraticSmithPhaseTableProgram]

/-- A complete pair square produces a square field polarization
matrix and an equally long normalized generator-phase row. -/
theorem Presentation.quadraticSmithPhaseTableProgram_shape
    (generators : List (List ℕ))
    (triples : List (P.K × (P.K × P.K)))
    (hcomplete : triples.length =
      generators.length * generators.length) :
    let output :=
      P.quadraticSmithPhaseTableProgram.run
        (generators, triples)
    output.1.length = generators.length ∧
      (∀ row ∈ output.1,
        row.length = generators.length) ∧
      output.2.length = generators.length := by
  let n := generators.length
  let cells := triples.map fun triple =>
    triple.1 / (triple.2.1 * triple.2.2)
  have hcells : cells.length = n * n := by
    simp [cells, n, hcomplete]
  have hsum : (List.replicate n n).sum ≤ cells.length := by
    simp [hcells]
  have hrowLength := List.map_splitLengths_length
    cells (List.replicate n n) hsum
  have hn : n ≤ n * n := by
    cases n with
    | zero => simp
    | succ k => nlinarith
  rw [P.quadraticSmithPhaseTableProgram_run]
  refine ⟨by simp, ?_, ?_⟩
  · intro row hrow
    have hmem : row.length ∈
        ((List.replicate n n).splitLengths cells).map
          List.length :=
      List.mem_map.mpr ⟨row, hrow, rfl⟩
    rw [hrowLength] at hmem
    exact (List.mem_replicate.mp hmem).2
  · simp [List.length_take, n, hcomplete,
      Nat.min_eq_left hn]

private theorem quadraticSmithFirstRow_phases
    (n : ℕ) (sumPhase : Fin n → Fin n → P.K)
    (phase : Fin n → P.K) :
    (((List.finRange n).flatMap fun first =>
        (List.finRange n).map fun second =>
          (sumPhase first second,
            (phase first, phase second))).take n).map
              (fun triple => triple.2.2) =
      (List.finRange n).map phase := by
  cases hindices : List.finRange n with
  | nil =>
      have hn : n = 0 := by
        have hlength := congrArg List.length hindices
        simpa using hlength
      subst n
      simp
  | cons first rest =>
      have hfirstLength :
          ((first :: rest).map fun second =>
            (sumPhase first second,
              (phase first, phase second))).length = n := by
        have hlength := congrArg List.length hindices
        simpa using hlength.symm
      let firstRow := (first :: rest).map fun second =>
        (sumPhase first second,
          (phase first, phase second))
      let restRows := rest.flatMap fun first' =>
        (first :: rest).map fun second =>
          (sumPhase first' second,
            (phase first', phase second))
      have htake : (firstRow ++ restRows).take n =
          firstRow := by
        have hlen : firstRow.length = n := by
          simpa [firstRow] using hfirstLength
        simpa only [hlen] using
          (List.take_append_length
            (l₁ := firstRow) (l₂ := restRows))
      change ((firstRow ++ restRows).take n).map
          (fun triple => triple.2.2) =
        (first :: rest).map phase
      rw [htake]
      simp [firstRow, List.map_map, Function.comp_def]

/-- Complete left-major phase triples yield the expected field
polarization square and the normalized phase of each generator.
This includes the empty generator square. -/
theorem Presentation.quadraticSmithPhaseTableProgram_leftMajor_exact
    (n : ℕ) (generators : List (List ℕ))
    (hgenerators : generators.length = n)
    (sumPhase : Fin n → Fin n → P.K)
    (phase : Fin n → P.K) :
    P.quadraticSmithPhaseTableProgram.run
        (generators,
          (List.finRange n).flatMap fun first =>
            (List.finRange n).map fun second =>
              (sumPhase first second,
                (phase first, phase second))) =
      ((List.finRange n).map fun first =>
          (List.finRange n).map fun second =>
            sumPhase first second /
              (phase first * phase second),
        (List.finRange n).map phase) := by
  let polarRows : List (List P.K) :=
    (List.finRange n).map fun first =>
      (List.finRange n).map fun second =>
        sumPhase first second /
          (phase first * phase second)
  have hpolarWidth : ∀ row ∈ polarRows,
      row.length = n := by
    intro row hrow
    obtain ⟨first, _, rfl⟩ := List.mem_map.mp hrow
    simp
  have hpolarFlat :
      (((List.finRange n).flatMap fun first =>
        (List.finRange n).map fun second =>
          (sumPhase first second,
            (phase first, phase second))).map fun triple =>
              triple.1 / (triple.2.1 * triple.2.2)) =
        polarRows.flatten := by
    simp [polarRows, List.map_map,
      List.flatMap_def, Function.comp_def]
  rw [P.quadraticSmithPhaseTableProgram_run,
    hgenerators, hpolarFlat]
  have hsplit := fixedWidth_splitLengths_flatten
    polarRows n hpolarWidth
  have hpolarLength : polarRows.length = n := by
    simp [polarRows]
  have hsplit' :
      (List.replicate n n).splitLengths polarRows.flatten =
        polarRows := by
    simpa [hpolarLength] using hsplit
  rw [hsplit']
  exact congrArg (fun row => (polarRows, row))
    (quadraticSmithFirstRow_phases P n sumPhase phase)

end SymPlGH.Statement
