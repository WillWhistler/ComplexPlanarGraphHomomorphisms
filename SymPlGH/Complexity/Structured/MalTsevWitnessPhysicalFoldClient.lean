module

public import SymPlGH.Complexity.Structured.MalTsevWitnessSelectedStepProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import SymPlGH.Encoding.FinListUniformSize
public import Mathlib.Tactic

/-!
# Source-paid client for the physical witness-membership fold

The immutable context is a declared arity, a physically framed target,
and parallel witness key and row lists. The mutable payload is a validity
bit and a current tuple. One generated target-frame index drives one
checked witness step. The entry's value is deliberately ignored: the
checked step reads the target coordinate from the physical target frame.

The next row has the current row's length on every input, including
malformed tables and an already-false validity bit. This is the
all-input size invariant needed by the later threaded-list host.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

abbrev MalTsevWitnessPhysicalFoldClient.D (d : ℕ) := finBitEncoding d
open MalTsevWitnessPhysicalFoldClient
abbrev MalTsevWitnessPhysicalFoldClient.Row (d : ℕ) := listBitEncoding (D d)
abbrev MalTsevWitnessPhysicalFoldClient.Key (d : ℕ) := prodBitEncoding natBitEncoding (D d)
abbrev MalTsevWitnessPhysicalFoldClient.Keys (d : ℕ) := listBitEncoding (Key d)
abbrev MalTsevWitnessPhysicalFoldClient.Rows (d : ℕ) := listBitEncoding (Row d)
abbrev MalTsevWitnessPhysicalFoldClient.Table (d : ℕ) := prodBitEncoding (Keys d) (Rows d)
abbrev TargetTable (d : ℕ) := prodBitEncoding (Row d) (Table d)
abbrev MalTsevWitnessPhysicalFoldClient.Context (d : ℕ) :=
  prodBitEncoding natBitEncoding (TargetTable d)
abbrev MalTsevWitnessPhysicalFoldClient.Payload (d : ℕ) := prodBitEncoding boolBitEncoding (Row d)
abbrev MalTsevWitnessPhysicalFoldClient.State (d : ℕ) := prodBitEncoding (Context d) (Payload d)
abbrev MalTsevWitnessPhysicalFoldClient.Entry (d : ℕ) := prodBitEncoding natBitEncoding (D d)
abbrev MalTsevWitnessPhysicalFoldClient.Input (d : ℕ) := prodBitEncoding (State d) (Entry d)

/-- One costed update of the immutable context and mutable validity/row
payload. The supplied entry index will later come from `enumerateFramedList`.
-/
noncomputable def malTsevWitnessPhysicalFoldClient (d : ℕ)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      (((ℕ × (List (Fin d) ×
        (List (ℕ × Fin d) × List (List (Fin d))))) ×
          (Bool × List (Fin d))) × (ℕ × Fin d))
      ((ℕ × (List (Fin d) ×
        (List (ℕ × Fin d) × List (List (Fin d))))) ×
          (Bool × List (Fin d)))
      (Input d) (State d) := by
  let old : Program _ _ (Input d) (State d) :=
    projectFirst (State d) (Entry d)
  let entry : Program _ _ (Input d) (Entry d) :=
    projectSecond (State d) (Entry d)
  let context : Program _ _ (Input d) (Context d) :=
    (projectFirst (Context d) (Payload d)).comp old
  let payload : Program _ _ (Input d) (Payload d) :=
    (projectSecond (Context d) (Payload d)).comp old
  let arity : Program _ ℕ (Input d) natBitEncoding :=
    (projectFirst natBitEncoding (TargetTable d)).comp context
  let targetTable : Program _ _ (Input d) (TargetTable d) :=
    (projectSecond natBitEncoding (TargetTable d)).comp context
  let target : Program _ _ (Input d) (Row d) :=
    (projectFirst (Row d) (Table d)).comp targetTable
  let table : Program _ _ (Input d) (Table d) :=
    (projectSecond (Row d) (Table d)).comp targetTable
  let flag : Program _ Bool (Input d) boolBitEncoding :=
    (projectFirst boolBitEncoding (Row d)).comp payload
  let current : Program _ _ (Input d) (Row d) :=
    (projectSecond boolBitEncoding (Row d)).comp payload
  let index : Program _ ℕ (Input d) natBitEncoding :=
    (projectFirst natBitEncoding (D d)).comp entry
  let step : Program _ _ (Input d) (Payload d) :=
    (malTsevWitnessSelectedStepProgram d default operation).comp
      (arity.fanout
        (index.fanout ((target.fanout current).fanout table)))
  let stepFlag : Program _ Bool (Input d) boolBitEncoding :=
    (projectFirst boolBitEncoding (Row d)).comp step
  let nextRow : Program _ _ (Input d) (Row d) :=
    (projectSecond boolBitEncoding (Row d)).comp step
  let both : Program _ Bool
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      boolBitEncoding :=
    ofFiniteDomain _ boolBitEncoding
      (fun flags => flags.1 && flags.2)
  exact context.fanout ((both.comp (flag.fanout stepFlag)).fanout nextRow)

/-- The physical client copies its context and conjoins the old and
new validity bits. The row is printed even after rejection. -/
@[simp] theorem malTsevWitnessPhysicalFoldClient_run
    (d n index : ℕ) (default value : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target current : List (Fin d))
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d))) (flag : Bool) :
    let step := (malTsevWitnessSelectedStepProgram d default operation).run
      (n, (index, ((target, current), (keys, rows))))
    (malTsevWitnessPhysicalFoldClient d default operation).run
      (((n, (target, (keys, rows))), (flag, current)),
        (index, value)) =
      ((n, (target, (keys, rows))), (flag && step.1, step.2)) := by
  rfl

/-- The mutable row's physical length is an invariant for **all**
client inputs; no validity or well-formedness premise is required. -/
theorem malTsevWitnessPhysicalFoldClient_row_length
    (d n index : ℕ) (default value : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target current : List (Fin d))
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d))) (flag : Bool) :
    (((malTsevWitnessPhysicalFoldClient d default operation).run
      (((n, (target, (keys, rows))), (flag, current)),
        (index, value))).2.2).length = current.length := by
  rw [malTsevWitnessPhysicalFoldClient_run]
  exact malTsevWitnessSelectedStepProgram_next_length
    d n index default operation target current keys rows

/-- Every physical prefix keeps the original context and row length.
This remains true for an arbitrary list of supplied indices, and is
therefore strong enough for the all-input folded-state size proof. -/
theorem malTsevWitnessPhysicalFoldClient_stateAfter
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (initial :
      (ℕ × (List (Fin d) ×
        (List (ℕ × Fin d) × List (List (Fin d))))) ×
          (Bool × List (Fin d)))
    (entries : List (ℕ × Fin d)) :
    (stateAfter
      (malTsevWitnessPhysicalFoldClient d default operation).run
      initial entries).1 = initial.1 ∧
    (stateAfter
      (malTsevWitnessPhysicalFoldClient d default operation).run
      initial entries).2.2.length = initial.2.2.length := by
  induction entries generalizing initial with
  | nil => simp [stateAfter]
  | cons entry entries ih =>
      rcases initial with ⟨⟨n, ⟨target, ⟨keys, rows⟩⟩⟩,
        ⟨flag, current⟩⟩
      rcases entry with ⟨index, value⟩
      let next := (malTsevWitnessPhysicalFoldClient
        d default operation).run
          (((n, (target, (keys, rows))), (flag, current)),
            (index, value))
      have htail := ih next
      have hstep := malTsevWitnessPhysicalFoldClient_row_length
        d n index default value operation target current
          keys rows flag
      constructor
      · change (stateAfter
            (malTsevWitnessPhysicalFoldClient
              d default operation).run next entries).1 =
            (n, (target, (keys, rows)))
        rw [htail.1]
        simp [next, malTsevWitnessPhysicalFoldClient_run]
      · change (stateAfter
            (malTsevWitnessPhysicalFoldClient
              d default operation).run next entries).2.2.length =
            current.length
        rw [htail.2]
        exact hstep

private theorem physicalFoldState_size
    (d : ℕ)
    (state :
      (ℕ × (List (Fin d) ×
        (List (ℕ × Fin d) × List (List (Fin d))))) ×
          (Bool × List (Fin d))) :
    (State d).size state =
      2 * (Context d).size state.1 + 4 +
        (Row d).size state.2.2 := by
  rcases state with ⟨context, ⟨flag, row⟩⟩
  simp only [State, Payload, prodBitEncoding_size,
    boolBitEncoding_size]
  omega

/-- The client has a uniform input-paid linear bound after every
physical prefix. Its context is unchanged and its row length never
grows, even on malformed inputs. -/
theorem malTsevWitnessPhysicalFoldClient_prefixBound
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    IntermediateStateSizeBound
      (State d) (Entry d)
      (malTsevWitnessPhysicalFoldClient d default operation).run
      (SymPlGH.Complexity.monomialMajorant
        (8 * (finBitEncodingUniformBound d + 2)) 1) := by
  intro initial entries consumed remaining _
  let final := stateAfter
    (malTsevWitnessPhysicalFoldClient d default operation).run
      initial consumed
  let inputSize := (inputEncoding (State d) (Entry d)).size
    (initial, entries)
  have hprefix := malTsevWitnessPhysicalFoldClient_stateAfter
    d default operation initial consumed
  have hcontext : final.1 = initial.1 := hprefix.1
  have hlength : final.2.2.length = initial.2.2.length :=
    hprefix.2
  have hinitial : (State d).size initial ≤ inputSize := by
    simp only [inputSize, prodBitEncoding_size]
    omega
  have hstateSize := physicalFoldState_size d initial
  have hcontextSize : (Context d).size initial.1 ≤ inputSize := by
    omega
  have hrowSize : (Row d).size initial.2.2 ≤ inputSize := by
    omega
  have hrowLength := length_le_listBitEncodingSize
    (finBitEncoding d) initial.2.2
  change initial.2.2.length ≤
    (Row d).size initial.2.2 at hrowLength
  have hlengthInput : initial.2.2.length ≤ inputSize := by
    omega
  have hmul := Nat.mul_le_mul_right
    (finBitEncodingUniformBound d + 1) hlengthInput
  have hnextRow := finListBitEncoding_size_le_uniformBound
    d final.2.2
  rw [hlength] at hnextRow
  have hfinalSize := physicalFoldState_size d final
  rw [hcontext] at hfinalSize
  change (State d).size final ≤
    (SymPlGH.Complexity.monomialMajorant
      (8 * (finBitEncodingUniformBound d + 2)) 1).eval
      inputSize
  rw [hfinalSize]
  simp only [SymPlGH.Complexity.monomialMajorant_eval,
    pow_one]
  nlinarith

/-- The source-paid standard-TM2 fold over an explicitly framed list of
physical target indices. Its all-input prefix bound is proved above. -/
noncomputable def malTsevWitnessPhysicalFoldProgram (d : ℕ)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      (((ℕ × (List (Fin d) ×
        (List (ℕ × Fin d) × List (List (Fin d))))) ×
          (Bool × List (Fin d))) × List (ℕ × Fin d))
      ((ℕ × (List (Fin d) ×
        (List (ℕ × Fin d) × List (List (Fin d))))) ×
          (Bool × List (Fin d)))
      (inputEncoding (State d) (Entry d)) (State d) :=
  threadedListFold (State d) (Entry d)
    (malTsevWitnessPhysicalFoldClient d default operation)
    (8 * (finBitEncodingUniformBound d + 2)) 1
    (malTsevWitnessPhysicalFoldClient_prefixBound d default operation)

/-- The fold program computes the state after all witness entries. -/
@[simp] theorem malTsevWitnessPhysicalFoldProgram_run
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (initial :
      (ℕ × (List (Fin d) ×
        (List (ℕ × Fin d) × List (List (Fin d))))) ×
          (Bool × List (Fin d)))
    (entries : List (ℕ × Fin d)) :
    (malTsevWitnessPhysicalFoldProgram d default operation).run
      (initial, entries) =
      stateAfter
        (malTsevWitnessPhysicalFoldClient d default operation).run
        initial entries := by
  rfl

/-- Evaluate the physical witness scan by generating the index stream
from the target's actual frames. A final arity check handles an empty
target with a nonzero declared arity. The input's initial validity bit
and current row are deliberately explicit resources. -/
noncomputable def malTsevWitnessPhysicalScanProgram (d : ℕ)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :
    Program
      ((ℕ × (List (Fin d) ×
        (List (ℕ × Fin d) × List (List (Fin d))))) ×
          (Bool × List (Fin d)))
      Bool (State d) boolBitEncoding := by
  let S := State d
  let context : Program _ _ S (Context d) :=
    projectFirst (Context d) (Payload d)
  let arity : Program _ ℕ S natBitEncoding :=
    (projectFirst natBitEncoding (TargetTable d)).comp context
  let targetTable : Program _ _ S (TargetTable d) :=
    (projectSecond natBitEncoding (TargetTable d)).comp context
  let target : Program _ _ S (Row d) :=
    (projectFirst (Row d) (Table d)).comp targetTable
  let targetLength : Program _ ℕ S natBitEncoding :=
    (lengthFramedList (D d)).comp target
  let correctLength : Program _ Bool S boolBitEncoding :=
    equal.comp (targetLength.fanout arity)
  let entries : Program _ _ S (listBitEncoding (Entry d)) :=
    (enumerateFramedList (D d)).comp target
  let folded : Program _ _ S S :=
    (malTsevWitnessPhysicalFoldProgram d default operation).comp
      ((Program.identity S).fanout entries)
  let payload : Program _ _ S (Payload d) :=
    (projectSecond (Context d) (Payload d)).comp folded
  let finalFlag : Program _ Bool S boolBitEncoding :=
    (projectFirst boolBitEncoding (Row d)).comp payload
  let both : Program _ Bool
      (prodBitEncoding boolBitEncoding boolBitEncoding)
      boolBitEncoding :=
    ofFiniteDomain _ boolBitEncoding
      (fun flags => flags.1 && flags.2)
  exact both.comp (correctLength.fanout finalFlag)

/-- The scan program checks that the target has length `n` and that the witness fold along the
    target accepts. -/
@[simp] theorem malTsevWitnessPhysicalScanProgram_run
    (d n : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (target current : List (Fin d))
    (keys : List (ℕ × Fin d))
    (rows : List (List (Fin d))) (flag : Bool) :
    (malTsevWitnessPhysicalScanProgram d default operation).run
      ((n, (target, (keys, rows))), (flag, current)) =
      (decide (target.length = n) &&
        (stateAfter
          (malTsevWitnessPhysicalFoldClient d default operation).run
          ((n, (target, (keys, rows))), (flag, current))
          (target.mapIdx fun index value => (index, value))).2.1) := by
  simp [malTsevWitnessPhysicalScanProgram]

end SymPlGH.Complexity.Structured
