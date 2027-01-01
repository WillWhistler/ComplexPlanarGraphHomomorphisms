module

public import SymPlGH.Bridge.Numeric.NumericMapFaceFirstArrivalProgram
public import SymPlGH.Bridge.Numeric.NumericMapFaceCrossingIndexedProgram
public import SymPlGH.Complexity.Structured.RetainedFramedFilter
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import Mathlib.Tactic

/-!
# Source-paid original dual parent-dart selection

The input contains complete original map tables, a root face ID and a
target face ID. The machine prints the numbered dual crossing row,
retains entries pointing to the target from a face of strictly smaller
first-arrival rank, and selects the first such dart. Every rank call is
paid for by the same complete numeric tables.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Source

abbrev N_numericMapFaceParentDartProgram := natBitEncoding
abbrev NumericMapFaceParentDartProgram.Row := listBitEncoding N_numericMapFaceParentDartProgram
open NumericMapFaceParentDartProgram
abbrev NumericMapFaceParentDartProgram.Tables := prodBitEncoding Row Row
abbrev NumericMapFaceParentDartProgram.RootInput := prodBitEncoding Tables N_numericMapFaceParentDartProgram
abbrev NumericMapFaceParentDartProgram.Input := prodBitEncoding RootInput N_numericMapFaceParentDartProgram
abbrev NumericMapFaceParentDartProgram.Edge := prodBitEncoding N_numericMapFaceParentDartProgram N_numericMapFaceParentDartProgram
abbrev NumericMapFaceParentDartProgram.Indexed := prodBitEncoding N_numericMapFaceParentDartProgram Edge
abbrev NumericMapFaceParentDartProgram.IndexedList := listBitEncoding Indexed
abbrev NumericMapFaceParentDartProgram.Client := prodBitEncoding Input Indexed

/-- A numbered crossing is a parent candidate when it points to the
selected face from a strictly lower-ranked original face. -/
noncomputable def numericMapFaceParentCandidate
    (tables : List ℕ × List ℕ) (root face : ℕ)
    (item : ℕ × (ℕ × ℕ)) : Bool :=
  decide (item.2.2 = face) &&
    decide (numericMapFaceFirstArrivalProgram.run
      ((tables, root), item.2.1) <
      numericMapFaceFirstArrivalProgram.run
        ((tables, root), face))

/-- One costed rank-decreasing parent test. -/
noncomputable def numericMapFaceParentCandidateProgram :
    Program (((((List ℕ × List ℕ) × ℕ) × ℕ) ×
      (ℕ × (ℕ × ℕ)))) Bool Client boolBitEncoding := by
  let input : Program _ _ Client Input :=
    projectFirst Input Indexed
  let rootInput : Program _ _ Client RootInput :=
    (projectFirst RootInput N_numericMapFaceParentDartProgram).comp input
  let face : Program _ _ Client N_numericMapFaceParentDartProgram :=
    (projectSecond RootInput N_numericMapFaceParentDartProgram).comp input
  let item : Program _ _ Client Indexed :=
    projectSecond Input Indexed
  let edge : Program _ _ Client Edge :=
    (projectSecond N_numericMapFaceParentDartProgram Edge).comp item
  let before : Program _ _ Client N_numericMapFaceParentDartProgram :=
    (projectFirst N_numericMapFaceParentDartProgram N_numericMapFaceParentDartProgram).comp edge
  let after : Program _ _ Client N_numericMapFaceParentDartProgram :=
    (projectSecond N_numericMapFaceParentDartProgram N_numericMapFaceParentDartProgram).comp edge
  let targetMatch : Program _ _ Client boolBitEncoding :=
    equal.comp (after.fanout face)
  let beforeRank : Program _ _ Client N_numericMapFaceParentDartProgram :=
    numericMapFaceFirstArrivalProgram.comp
      (rootInput.fanout before)
  let faceRank : Program _ _ Client N_numericMapFaceParentDartProgram :=
    numericMapFaceFirstArrivalProgram.comp
      (rootInput.fanout face)
  let decreases : Program _ _ Client boolBitEncoding :=
    lessThan.comp (beforeRank.fanout faceRank)
  exact andBoolProgram.comp (targetMatch.fanout decreases)

@[simp] theorem numericMapFaceParentCandidateProgram_run
    (tables : List ℕ × List ℕ) (root face : ℕ)
    (item : ℕ × (ℕ × ℕ)) :
    numericMapFaceParentCandidateProgram.run
      (((tables, root), face), item) =
        numericMapFaceParentCandidate tables root face item := by
  simp [numericMapFaceParentCandidateProgram,
    numericMapFaceParentCandidate]

/-- The first numbered original crossing that points to the selected
face and decreases its original dual first-arrival rank. -/
noncomputable def numericMapFaceParentDartProgram :
    Program (((List ℕ × List ℕ) × ℕ) × ℕ)
      (Option (ℕ × (ℕ × ℕ))) Input
      (optionBitEncoding Indexed) := by
  let rootInput : Program _ _ Input RootInput :=
    projectFirst RootInput N_numericMapFaceParentDartProgram
  let tables : Program _ _ Input Tables :=
    (projectFirst Tables N_numericMapFaceParentDartProgram).comp rootInput
  let indexed : Program _ _ Input IndexedList :=
    numericMapFaceCrossingIndexedProgram.comp tables
  let filtered := retainedFramedFilter Input Indexed
    indexed numericMapFaceParentCandidateProgram
  let zero : Program _ _ Input N_numericMapFaceParentDartProgram := constant Input N_numericMapFaceParentDartProgram 0
  exact (selectOptionalFramedList Indexed).comp
    (zero.fanout filtered)

@[simp] theorem numericMapFaceParentDartProgram_run
    (tables : List ℕ × List ℕ) (root face : ℕ) :
    numericMapFaceParentDartProgram.run
      ((tables, root), face) =
      (((numericMapFaceCrossingIndexedProgram.run tables).filter
        (numericMapFaceParentCandidate tables root face))[0]?) := by
  simp [numericMapFaceParentDartProgram]

/-- A successful selection is an actual numbered crossing entry and
its original-face rank strictly decreases. -/
theorem numericMapFaceParentDartProgram_some
    (tables : List ℕ × List ℕ) (root face : ℕ)
    (dart before after : ℕ)
    (hfound : numericMapFaceParentDartProgram.run
      ((tables, root), face) = some (dart, (before, after))) :
    (dart, (before, after)) ∈
        numericMapFaceCrossingIndexedProgram.run tables ∧
      after = face ∧
      numericMapFaceFirstArrivalProgram.run
        ((tables, root), before) <
        numericMapFaceFirstArrivalProgram.run
          ((tables, root), face) := by
  rw [numericMapFaceParentDartProgram_run] at hfound
  have hmem := List.mem_of_getElem? hfound
  obtain ⟨hindexed, hcandidate⟩ := List.mem_filter.mp hmem
  simp only [numericMapFaceParentCandidate,
    Bool.and_eq_true, decide_eq_true_eq] at hcandidate
  exact ⟨hindexed, hcandidate.1, hcandidate.2⟩

end SymPlGH.Bridge
