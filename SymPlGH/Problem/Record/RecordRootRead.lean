module

public import SymPlGH.Problem.Record.RecordPreorderStep
public import SymPlGH.Statement.FieldFirstNonzeroIndexProgram

/-!
# Recovering one nonzero completion from a root roster

The root read is a fixed linear functional. A first-nonzero scan returns
the existing witness word at that row, with exact field zero tests.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Statement SymPlGH.Complexity.Structured
open scoped BigOperators

variable {d width : ℕ} (P : Presentation d)
variable (root : (Fin width → P.K) →ₗ[P.K] P.K)

local notation "VectorBits" => homogeneousFinitePiEncoding P.bitEncoding width

theorem read_eq_sum (vector : Fin width → P.K) :
    root vector = ∑ i, vector i * root (Pi.single i 1) := by
  have split : (∑ i, vector i • Pi.single i (1 : P.K)) = vector := by
    simpa only [← Pi.single_smul, smul_eq_mul, mul_one] using Finset.univ_sum_single vector
  conv_lhs => rw [← split]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- Read a fixed linear functional of the finitely many message coordinates. -/
def rootReadProgram : Program (Fin width → P.K) P.K VectorBits P.bitEncoding := by
  let term (i : Fin width) := P.multiplicationProgram.comp
    ((finitePiGet (fun _ => P.bitEncoding) i).fanout
      (constant VectorBits P.bitEncoding (root (Pi.single i 1))))
  let read := P.fieldListSum.comp (listFixedPrograms VectorBits P.bitEncoding (List.ofFn term))
  refine read.transport root ?_
  intro vector
  rw [read_eq_sum P root]
  simp only [read, Program.comp_run, Presentation.fieldListSum_run,
    listFixedPrograms_run, List.map_ofFn, List.sum_ofFn]
  rfl

/-- The root read program applies the root map to a vector. -/
@[simp] theorem rootReadProgram_run (vector : Fin width → P.K) :
    (rootReadProgram P root).run vector = root vector := rfl

variable {Local : Type} (localBits : BitEncoding Local)

local notation "WitnessBits" => listBitEncoding localBits
local notation "RowBits" => prodBitEncoding WitnessBits VectorBits
local notation "Roster" => List (WitnessMessage P.K (List Local) width)
local notation "RosterBits" => listBitEncoding RowBits

/-- Equality on `P.K` is decidable. -/
local instance recordRootReadDecidableEq : DecidableEq P.K := Classical.decEq _

private def rootWitnessIndex (rows : Roster) : ℕ :=
  P.fieldFirstNonzeroIndexProgram.run (rows.map fun row => root row.2)

/-- The polynomial-time program sending `rows` to `(rows[rootWitnessIndex P root rows]?).map
    Prod.fst`. -/
def rootWitnessReadProgram : Program Roster (Option (List Local)) RosterBits (optionBitEncoding WitnessBits) := by
  let message := (rootReadProgram P root).comp (projectSecond WitnessBits VectorBits)
  let index := P.fieldFirstNonzeroIndexProgram.comp (mapFramedList message)
  let words := mapFramedList (projectFirst WitnessBits VectorBits)
  exact (selectOptionalFramedList WitnessBits).comp (index.fanout words)

private theorem rootWitnessReadProgram_run (rows : Roster) :
    (rootWitnessReadProgram P root localBits).run rows =
      (rows[rootWitnessIndex P root rows]?).map Prod.fst := by
  simp only [rootWitnessReadProgram, Program.comp_run, Program.fanout_run,
    selectOptionalFramedList_run, mapFramedList_run, List.getElem?_map]
  rfl

/-- If the root witness program selects a word from a completion roster, it is the word of an
    assignment with nonzero root value. -/
theorem rootWitnessReadProgram_some {Assignment : Type}
    (word : Assignment → List Local) (message : Assignment → Fin width → P.K)
    (rows : Roster) (roster : CompletionRoster word message rows) {chosen : List Local}
    (selected : (rootWitnessReadProgram P root localBits).run rows = some chosen) :
    ∃ assignment, chosen = word assignment ∧ root (message assignment) ≠ 0 := by
  rw [rootWitnessReadProgram_run] at selected
  obtain ⟨row, present, equal⟩ := Option.map_eq_some_iff.mp selected
  obtain ⟨indexBound, get⟩ := List.getElem?_eq_some_iff.mp present
  obtain ⟨assignment, actual⟩ := roster.realizes row (List.mem_of_getElem? present)
  let values := rows.map fun row => root row.2
  have valueBound : rootWitnessIndex P root rows < values.length := by
    rw [show values = rows.map (fun row => root row.2) from rfl, List.length_map]
    exact indexBound
  have nonzero := P.fieldFirstNonzeroIndex_get_ne_zero values (by exact valueBound)
  change values[rootWitnessIndex P root rows] ≠ 0 at nonzero
  have nonzeroRow : root row.2 ≠ 0 := by
    simpa only [values, List.getElem_map, get] using nonzero
  rw [actual] at equal nonzeroRow
  exact ⟨assignment, equal.symm, nonzeroRow⟩

/-- An absent result means every individual completion has zero root read. -/
theorem rootWitnessReadProgram_none_iff {Assignment : Type}
    (word : Assignment → List Local) (message : Assignment → Fin width → P.K)
    (rows : Roster) (roster : CompletionRoster word message rows) :
    (rootWitnessReadProgram P root localBits).run rows = none ↔
      ∀ assignment, root (message assignment) = 0 := by
  constructor
  · intro absent assignment
    have outside : ¬ rootWitnessIndex P root rows < rows.length := by
      intro inside
      simp [rootWitnessReadProgram_run, List.getElem?_eq_getElem inside] at absent
    have ker : sampleVectorSpan Prod.snd rows ≤ root.ker := by
      apply Submodule.span_le.mpr
      rintro vector ⟨row, member, rfl⟩
      apply LinearMap.mem_ker.mpr
      by_contra nonzero
      apply outside
      have inside := (P.fieldFirstNonzeroIndex_lt_iff (rows.map fun row => root row.2)).mpr
        ⟨root row.2, List.mem_map.mpr ⟨row, member, rfl⟩, nonzero⟩
      rw [List.length_map] at inside
      exact inside
    apply LinearMap.mem_ker.mp
    apply ker
    rw [roster.spans]
    exact Submodule.subset_span (Set.mem_range_self assignment)
  · intro zeros
    cases h : (rootWitnessReadProgram P root localBits).run rows with
    | none => rfl
    | some chosen =>
        obtain ⟨assignment, _, nonzero⟩ := rootWitnessReadProgram_some P root localBits word message rows roster h
        exact (nonzero (zeros assignment)).elim

end SymPlGH.Record
