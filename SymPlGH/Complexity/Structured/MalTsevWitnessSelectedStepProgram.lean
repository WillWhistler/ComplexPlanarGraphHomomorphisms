module

public import SymPlGH.Complexity.Structured.MalTsevWitnessStepProgram
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# One source-paid witness update with physical tuple selection

The coordinate values consumed by `malTsevWitnessStepProgram` are read
from the current and target tuple frames. The target's length is checked
against the declared arity. The inner step checks the current and queried
witness lengths, so a successful result uses genuine in-range coordinates
of two full-length tuples.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev MalTsevWitnessSelectedStepProgram.D (d : ℕ) := finBitEncoding d
open MalTsevWitnessSelectedStepProgram
abbrev MalTsevWitnessSelectedStepProgram.Row (d : ℕ) := listBitEncoding (D d)
abbrev MalTsevWitnessSelectedStepProgram.Key (d : ℕ) := prodBitEncoding natBitEncoding (D d)
abbrev MalTsevWitnessSelectedStepProgram.Keys (d : ℕ) := listBitEncoding (Key d)
abbrev MalTsevWitnessSelectedStepProgram.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevWitnessSelectedStepProgram.Table (d : ℕ) := prodBitEncoding (Keys d) (Rows d)
abbrev MalTsevWitnessSelectedStepProgram.Pair (d : ℕ) := prodBitEncoding (Row d) (Row d)
abbrev MalTsevWitnessSelectedStepProgram.Data (d : ℕ) := prodBitEncoding (Pair d) (Table d)
abbrev Rest (d : ℕ) := prodBitEncoding natBitEncoding (Data d)
abbrev MalTsevWitnessSelectedStepProgram.Input (d : ℕ) := prodBitEncoding natBitEncoding (Rest d)

/-- Read both requested coordinates from the physically framed tuples,
then run one checked Mal'tsev witness update. -/
noncomputable def malTsevWitnessSelectedStepProgram (d : ℕ)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      (ℕ × (ℕ × ((List (Fin d) × List (Fin d)) ×
        (List (ℕ × Fin d) × List (List (Fin d))))))
      (Bool × List (Fin d)) (Input d)
      (prodBitEncoding boolBitEncoding (Row d)) := by
  let expected : Program _ ℕ (Input d) natBitEncoding :=
    projectFirst natBitEncoding (Rest d)
  let rest : Program _ (ℕ × ((List (Fin d) × List (Fin d)) ×
      (List (ℕ × Fin d) × List (List (Fin d)))))
      (Input d) (Rest d) :=
    projectSecond natBitEncoding (Rest d)
  let index : Program _ ℕ (Input d) natBitEncoding :=
    (projectFirst natBitEncoding (Data d)).comp rest
  let data : Program _ ((List (Fin d) × List (Fin d)) ×
      (List (ℕ × Fin d) × List (List (Fin d))))
      (Input d) (Data d) :=
    (projectSecond natBitEncoding (Data d)).comp rest
  let pair : Program _ (List (Fin d) × List (Fin d))
      (Input d) (Pair d) :=
    (projectFirst (Pair d) (Table d)).comp data
  let target : Program _ (List (Fin d)) (Input d) (Row d) :=
    (projectFirst (Row d) (Row d)).comp pair
  let current : Program _ (List (Fin d)) (Input d) (Row d) :=
    (projectSecond (Row d) (Row d)).comp pair
  let table : Program _ (List (ℕ × Fin d) ×
      List (List (Fin d))) (Input d) (Table d) :=
    (projectSecond (Pair d) (Table d)).comp data
  let currentValue : Program _ (Fin d) (Input d) (D d) :=
    (selectFramedListGetD (D d) default).comp
      (index.fanout current)
  let targetValue : Program _ (Fin d) (Input d) (D d) :=
    (selectFramedListGetD (D d) default).comp
      (index.fanout target)
  let step : Program _ (Bool × List (Fin d)) (Input d)
      (prodBitEncoding boolBitEncoding (Row d)) :=
    (malTsevWitnessStepProgram d default operation).comp
      (expected.fanout
        (index.fanout
          (((currentValue.fanout targetValue).fanout current).fanout
            table)))
  let stepValid : Program _ Bool (Input d) boolBitEncoding :=
    (projectFirst boolBitEncoding (Row d)).comp step
  let next : Program _ (List (Fin d)) (Input d) (Row d) :=
    (projectSecond boolBitEncoding (Row d)).comp step
  let targetLength : Program _ ℕ (Input d) natBitEncoding :=
    (lengthFramedList (D d)).comp target
  let targetFull : Program _ Bool (Input d) boolBitEncoding :=
    equal.comp (targetLength.fanout expected)
  let both : Program (Bool × Bool) Bool
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      boolBitEncoding :=
    ofFiniteDomain _ boolBitEncoding (fun flags => flags.1 && flags.2)
  exact (both.comp (targetFull.fanout stepValid)).fanout next

/-- The output flag adds exactly the physical target-length check to
the witness step. -/
theorem malTsevWitnessSelectedStepProgram_run
    (d n index : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target current : List (Fin d))
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d))) :
    let step := (malTsevWitnessStepProgram d default operation).run
      (n, (index, (((current[index]?.getD default,
          target[index]?.getD default), current), (keys, rows))))
    (malTsevWitnessSelectedStepProgram d default operation).run
      (n, (index, ((target, current), (keys, rows)))) =
      (decide (target.length = n) && step.1, step.2) := by
  simp [malTsevWitnessSelectedStepProgram]

/-- The exact acceptance criterion, including the physically selected
values. No absent key or short stored row can pass it. -/
theorem malTsevWitnessSelectedStepProgram_valid_iff
    (d n index : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target current : List (Fin d))
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d))) :
    let first := (malTsevWitnessQueryProgram d).run
      (n, ((index, current[index]?.getD default), (keys, rows)))
    let second := (malTsevWitnessQueryProgram d).run
      (n, ((index, target[index]?.getD default), (keys, rows)))
    ((malTsevWitnessSelectedStepProgram d default operation).run
      (n, (index, ((target, current), (keys, rows))))).1 = true ↔
      target.length = n ∧ index < n ∧
        first.1 = true ∧ second.1 = true ∧
        first.2.take index = second.2.take index ∧
        current.length = first.2.length ∧
        current.length = second.2.length := by
  rw [malTsevWitnessSelectedStepProgram_run]
  change (decide (target.length = n) &&
      ((malTsevWitnessStepProgram d default operation).run
        (n, (index, (((current[index]?.getD default,
          target[index]?.getD default), current), (keys, rows))))).1) = true ↔ _
  constructor
  · intro h
    have hp : target.length = n ∧
        ((malTsevWitnessStepProgram d default operation).run
          (n, (index, (((current[index]?.getD default,
            target[index]?.getD default), current), (keys, rows))))).1 = true := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using h
    exact ⟨hp.1, (malTsevWitnessStepProgram_valid_iff
      d n index default
      (current[index]?.getD default)
      (target[index]?.getD default)
      operation current keys rows).mp hp.2⟩
  · rintro ⟨ht, hstep⟩
    have hp := (malTsevWitnessStepProgram_valid_iff
      d n index default
      (current[index]?.getD default)
      (target[index]?.getD default)
      operation current keys rows).mpr hstep
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using
      And.intro ht hp

/-- The printed next tuple is exactly the pointwise operation on the
current row and the two physically queried witness rows. -/
theorem malTsevWitnessSelectedStepProgram_next
    (d n index : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target current : List (Fin d))
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d))) :
    let first := (malTsevWitnessQueryProgram d).run
      (n, ((index, current[index]?.getD default), (keys, rows)))
    let second := (malTsevWitnessQueryProgram d).run
      (n, ((index, target[index]?.getD default), (keys, rows)))
    ((malTsevWitnessSelectedStepProgram d default operation).run
      (n, (index, ((target, current), (keys, rows))))).2 =
        (malTsevPointwiseProgram d default operation).run
          ((current, first.2), second.2) := by
  simp [malTsevWitnessSelectedStepProgram_run,
    malTsevWitnessStepProgram_run,
    malTsevPointwiseCheckedProgram_run]

/-- Every printed next row has the current row's physical length,
including on rejected and malformed inputs. -/
theorem malTsevWitnessSelectedStepProgram_next_length
    (d n index : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target current : List (Fin d))
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d))) :
    (((malTsevWitnessSelectedStepProgram d default operation).run
      (n, (index, ((target, current), (keys, rows))))).2).length =
        current.length := by
  rw [malTsevWitnessSelectedStepProgram_next]
  exact malTsevPointwiseProgram_length d default operation
    current _ _

end SymPlGH.Complexity.Structured
