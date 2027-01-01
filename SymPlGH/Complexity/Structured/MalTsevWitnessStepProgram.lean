module

public import SymPlGH.Complexity.Structured.MalTsevWitnessQueryProgram
public import SymPlGH.Complexity.Structured.MalTsevPointwiseProgram
public import SymPlGH.Complexity.Structured.FramedListPrefixEqual

/-!
# One encoded Mal'tsev witness-membership update

This source-paid program receives a current tuple, a coordinate and the
two values to query. It looks up both stored witness tuples, checks their
common prefix, and applies the fixed pointwise Mal'tsev operation. Its
validity bit rejects an out-of-range coordinate and malformed or absent
witness rows. The caller must
still compute the two queried values from the current and target tuples
and iterate this step over physical target frames.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev MalTsevWitnessStepProgram.D (d : ℕ) := finBitEncoding d
open MalTsevWitnessStepProgram
abbrev MalTsevWitnessStepProgram.Row (d : ℕ) := listBitEncoding (D d)
abbrev MalTsevWitnessStepProgram.Key (d : ℕ) := prodBitEncoding natBitEncoding (D d)
abbrev MalTsevWitnessStepProgram.Keys (d : ℕ) := listBitEncoding (Key d)
abbrev MalTsevWitnessStepProgram.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevWitnessStepProgram.Table (d : ℕ) := prodBitEncoding (Keys d) (Rows d)
abbrev MalTsevWitnessStepProgram.Values (d : ℕ) := prodBitEncoding (D d) (D d)
abbrev MalTsevWitnessStepProgram.State (d : ℕ) := prodBitEncoding (Values d) (Row d)
abbrev MalTsevWitnessStepProgram.Data (d : ℕ) := prodBitEncoding (State d) (Table d)
abbrev MalTsevWitnessStepProgram.Input (d : ℕ) :=
  prodBitEncoding natBitEncoding
    (prodBitEncoding natBitEncoding (Data d))

/-- One checked update of a physically supplied witness table. The two
queried coordinate values are input fields; a later wrapper will obtain
them by source-paid selection from current and target tuples. -/
noncomputable def malTsevWitnessStepProgram (d : ℕ)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      (ℕ × (ℕ × (((Fin d × Fin d) × List (Fin d)) ×
        (List (ℕ × Fin d) × List (List (Fin d))))))
      (Bool × List (Fin d)) (Input d)
      (prodBitEncoding boolBitEncoding (Row d)) := by
  let restEncoding := prodBitEncoding natBitEncoding (Data d)
  let expected : Program _ ℕ (Input d) natBitEncoding :=
    projectFirst natBitEncoding restEncoding
  let rest : Program _ (ℕ × (((Fin d × Fin d) × List (Fin d)) ×
      (List (ℕ × Fin d) × List (List (Fin d)))))
      (Input d) restEncoding :=
    projectSecond natBitEncoding restEncoding
  let index : Program _ ℕ (Input d) natBitEncoding :=
    (projectFirst natBitEncoding (Data d)).comp rest
  let inRange : Program _ Bool (Input d) boolBitEncoding :=
    lessThan.comp (index.fanout expected)
  let data : Program _ (((Fin d × Fin d) × List (Fin d)) ×
      (List (ℕ × Fin d) × List (List (Fin d))))
      (Input d) (Data d) :=
    (projectSecond natBitEncoding (Data d)).comp rest
  let state : Program _ ((Fin d × Fin d) × List (Fin d))
      (Input d) (State d) :=
    (projectFirst (State d) (Table d)).comp data
  let table : Program _ (List (ℕ × Fin d) ×
      List (List (Fin d))) (Input d) (Table d) :=
    (projectSecond (State d) (Table d)).comp data
  let values : Program _ (Fin d × Fin d) (Input d) (Values d) :=
    (projectFirst (Values d) (Row d)).comp state
  let current : Program _ (List (Fin d)) (Input d) (Row d) :=
    (projectSecond (Values d) (Row d)).comp state
  let currentValue : Program _ (Fin d) (Input d) (D d) :=
    (projectFirst (D d) (D d)).comp values
  let targetValue : Program _ (Fin d) (Input d) (D d) :=
    (projectSecond (D d) (D d)).comp values
  let firstQuery : Program _ (Bool × List (Fin d)) (Input d)
      (prodBitEncoding boolBitEncoding (Row d)) :=
    (malTsevWitnessQueryProgram d).comp
      (expected.fanout
        ((index.fanout currentValue).fanout table))
  let secondQuery : Program _ (Bool × List (Fin d)) (Input d)
      (prodBitEncoding boolBitEncoding (Row d)) :=
    (malTsevWitnessQueryProgram d).comp
      (expected.fanout
        ((index.fanout targetValue).fanout table))
  let firstValid : Program _ Bool (Input d) boolBitEncoding :=
    (projectFirst boolBitEncoding (Row d)).comp firstQuery
  let secondValid : Program _ Bool (Input d) boolBitEncoding :=
    (projectFirst boolBitEncoding (Row d)).comp secondQuery
  let firstWitness : Program _ (List (Fin d)) (Input d) (Row d) :=
    (projectSecond boolBitEncoding (Row d)).comp firstQuery
  let secondWitness : Program _ (List (Fin d)) (Input d) (Row d) :=
    (projectSecond boolBitEncoding (Row d)).comp secondQuery
  let prefixesEqual : Program _ Bool (Input d) boolBitEncoding :=
    (equalFramedPrefixes (D d)).comp
      (index.fanout (firstWitness.fanout secondWitness))
  let pointwise : Program _ (Bool × List (Fin d)) (Input d)
      (prodBitEncoding boolBitEncoding (Row d)) :=
    (malTsevPointwiseCheckedProgram d default operation).comp
      ((current.fanout firstWitness).fanout secondWitness)
  let pointValid : Program _ Bool (Input d) boolBitEncoding :=
    (projectFirst boolBitEncoding (Row d)).comp pointwise
  let next : Program _ (List (Fin d)) (Input d) (Row d) :=
    (projectSecond boolBitEncoding (Row d)).comp pointwise
  let all : Program (Bool × (Bool × (Bool × (Bool × Bool)))) Bool
      (prodBitEncoding boolBitEncoding
        (prodBitEncoding boolBitEncoding
          (prodBitEncoding boolBitEncoding
            (prodBitEncoding boolBitEncoding boolBitEncoding))))
      boolBitEncoding :=
    ofFiniteDomain _ boolBitEncoding
      (fun flags =>
        flags.1 && flags.2.1 && flags.2.2.1 &&
          flags.2.2.2.1 && flags.2.2.2.2)
  let valid : Program _ Bool (Input d) boolBitEncoding :=
    all.comp (inRange.fanout (firstValid.fanout
      (secondValid.fanout (prefixesEqual.fanout pointValid))))
  exact valid.fanout next

/-- Exact semantics of the costed update. Its flag is the conjunction
of the coordinate-range test, both valid stored-witness queries, the
common-prefix test, and the three-row length guard; its row is the
pointwise operation result. -/
theorem malTsevWitnessStepProgram_run (d n index : ℕ)
    (default currentValue targetValue : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (current : List (Fin d))
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d))) :
    let first := (malTsevWitnessQueryProgram d).run
      (n, ((index, currentValue), (keys, rows)))
    let second := (malTsevWitnessQueryProgram d).run
      (n, ((index, targetValue), (keys, rows)))
    let next :=
      (malTsevPointwiseCheckedProgram d default operation).run
        ((current, first.2), second.2)
    (malTsevWitnessStepProgram d default operation).run
      (n, (index, (((currentValue, targetValue), current),
        (keys, rows)))) =
      (decide (index < n) && first.1 && second.1 &&
        (first.2.take index == second.2.take index) && next.1,
        next.2) := by
  simp [malTsevWitnessStepProgram, Bool.and_assoc]

/-- The success bit certifies exactly the range, both stored-witness
queries, their common prefix and the three tuple lengths. -/
theorem malTsevWitnessStepProgram_valid_iff (d n index : ℕ)
    (default currentValue targetValue : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (current : List (Fin d))
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d))) :
    let first := (malTsevWitnessQueryProgram d).run
      (n, ((index, currentValue), (keys, rows)))
    let second := (malTsevWitnessQueryProgram d).run
      (n, ((index, targetValue), (keys, rows)))
    ((malTsevWitnessStepProgram d default operation).run
      (n, (index, (((currentValue, targetValue), current),
        (keys, rows))))).1 = true ↔
      index < n ∧ first.1 = true ∧ second.1 = true ∧
        first.2.take index = second.2.take index ∧
        current.length = first.2.length ∧
        current.length = second.2.length := by
  simp [malTsevWitnessStepProgram_run,
    Bool.and_eq_true, and_assoc]

end SymPlGH.Complexity.Structured
