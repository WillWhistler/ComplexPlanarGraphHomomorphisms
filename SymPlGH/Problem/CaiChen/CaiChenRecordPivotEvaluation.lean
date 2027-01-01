module

public import SymPlGH.Problem.CaiChen.CaiChenEntryOracleMarginalStep
public import SymPlGH.Problem.CaiChen.CaiChenEntryPivotPath
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Statement.FieldListProductProgram

/-!
# Evaluating a record along its selected pivot sequence

Successive matrix row packets determine one complete
assignment. Reading that entry and multiplying the row
sums yields the marginal. The number of selected steps
is taken from the supplied physical suffix markers.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH SymPlGH.Complexity.Structured PlanarCounting.Statement
open SymPlGH.Complexity.TM2ThreadedListFold

variable {Context : Type} {d : ℕ}
variable (F : ExactFieldPresentation) (contextBits : BitEncoding Context) (fallback : Fin d)
variable (packet : Program (RecordEntryQuery Context d) (EntryRowPacket F.K d)
  (recordEntryQueryBits contextBits) (entryRowPacketBits F d))
variable (entry : Program (RecordEntryQuery Context d) F.K
  (recordEntryQueryBits contextBits) F.toValueCodecPresentation.bitEncoding)

local notation "D" => finBitEncoding d
local notation "A" => listBitEncoding D
local notation "H" => listBitEncoding A
local notation "Q" => recordEntryQueryBits (d := d) contextBits
local notation "E" => F.toValueCodecPresentation.bitEncoding
local notation "V" => listBitEncoding E
local notation "M" => listBitEncoding unitBitEncoding
local notation "S" => recordPivotPathBits contextBits d

def recordFilledRowProgram :
    Program (RecordEntryQuery Context d) (Fin d × List F.K) Q (prodBitEncoding D V) :=
  (optionGetD (prodBitEncoding D V) (fallback, [])).comp packet

def recordPivotSelectionProgram : Program (RecordEntryQuery Context d) (Fin d) Q D :=
  (projectFirst D V).comp (recordFilledRowProgram F contextBits fallback packet)

def recordRowFactorProgram : Program (RecordEntryQuery Context d) F.K Q E :=
  F.toValueCodecPresentation.fieldListSum.comp
    ((projectSecond D V).comp (recordFilledRowProgram F contextBits fallback packet))

private theorem recordRowFactorProgram_run (input : Context) (pre : List (Fin d)) :
    (recordRowFactorProgram F contextBits fallback packet).run (input, pre) =
      ((packet.run (input, pre)).getD (fallback, [])).2.sum := by
  change F.toValueCodecPresentation.fieldListSum.run _ = _
  exact SymPlGH.Statement.Presentation.fieldListSum_run F.toValueCodecPresentation _

local notation "choose" => Program.run (recordPivotSelectionProgram F contextBits fallback packet)
local notation "factor" => Program.run (recordRowFactorProgram F contextBits fallback packet)

/-- Multiply the pivot value by the sum of the selected row
coefficients, with zero for an absent row. -/
def recordPacketSum {K : Type} [CommSemiring K] {d : ℕ}
    (row : Fin d → K) (packet : EntryRowPacket K d) : K :=
  packet.elim 0 (fun selected => row selected.1 * selected.2.sum)

/-- The local sum equation for the prefix rows already available to
the sweep. A starting row only needs selectors from its own length
up to the last proper prefix. -/
def IsRecordRowSumLaw {K : Type} [CommSemiring K] {d : ℕ}
    (entry : List (Fin d) → K) (packet : List (Fin d) → EntryRowPacket K d)
    (arity minimum : ℕ) : Prop :=
  ∀ (pre : List (Fin d)) (suffix : ℕ), minimum ≤ pre.length →
    pre.length + suffix + 1 = arity →
    suffixMarginal entry (suffix + 1) pre =
      recordPacketSum (fun pivot => suffixMarginal entry suffix (pre ++ [pivot])) (packet pre)

/-- Execute the prefix sweep, read the original entry at the
selected assignment, and multiply the recorded row sums. -/
def recordMarginalFromSelectorsProgram :
    Program (RecordEntryQuery Context d × List Unit) F.K (prodBitEncoding Q M) E := by
  let input := prodBitEncoding Q M
  let query := projectFirst Q M
  let code := (projectFirst contextBits A).comp query
  let pre := (projectSecond contextBits A).comp query
  let seed := code.fanout (pre.fanout (constant input H []))
  let path := (recordPivotPathProgram contextBits
    (recordPivotSelectionProgram F contextBits fallback packet)).comp
      (seed.fanout (projectSecond Q M))
  let pathCode := (projectFirst contextBits (prodBitEncoding A H)).comp path
  let pathRows := (projectSecond contextBits (prodBitEncoding A H)).comp path
  let pathEnd := (projectFirst A H).comp pathRows
  let history := (projectSecond A H).comp pathRows
  let answer := entry.comp (pathCode.fanout pathEnd)
  let factors := (retainedWordRow (recordRowFactorProgram F contextBits fallback packet)).comp
    (pathCode.fanout history)
  exact F.toValueCodecPresentation.multiplicationProgram.comp
    (answer.fanout (F.toValueCodecPresentation.fieldListProduct.comp factors))

/-- The marginal from selectors program runs the pivot path steps and returns the entry value of
    the final state times the product of the factors of the collected pivots. -/
theorem recordMarginalFromSelectorsProgram_run (input : Context) (pre : List (Fin d)) (steps : List Unit) :
    (recordMarginalFromSelectorsProgram F contextBits fallback packet entry).run ((input, pre), steps) =
      let result := stateAfter (recordPivotPathStep choose) (input, (pre, [])) steps
      entry.run (result.1, result.2.1) * (result.2.2.map fun p => factor (result.1, p)).prod := by
  let result := stateAfter (recordPivotPathStep choose) (input, (pre, [])) steps
  change F.toValueCodecPresentation.multiplicationProgram.run
    (entry.run (result.1, result.2.1), F.toValueCodecPresentation.fieldListProduct.run
      (result.2.2.map fun p => factor (result.1, p))) = _
  let product : F.K :=
    F.toValueCodecPresentation.fieldListProduct.run (result.2.2.map fun p => factor (result.1, p))
  calc
    _ = entry.run (result.1, result.2.1) * product :=
      SymPlGH.Statement.Presentation.multiplicationProgram_run F.toValueCodecPresentation _ _
    _ = _ := congrArg (fun x : F.K => entry.run (result.1, result.2.1) * x)
      (SymPlGH.Statement.Presentation.fieldListProduct_run F.toValueCodecPresentation _)

private theorem recordPivotPath_value
    {n minimum : ℕ} (input : Context)
    (sums : IsRecordRowSumLaw (fun a => entry.run (input, a)) (fun pre => packet.run (input, pre))
      n minimum)
    (steps : List Unit) (pre : List (Fin d)) (history : List (List (Fin d)))
    (large : minimum ≤ pre.length) (aligned : pre.length + steps.length = n) :
    let result := stateAfter (recordPivotPathStep choose) (input, (pre, history)) steps
    entry.run (result.1, result.2.1) * (result.2.2.map fun p => factor (result.1, p)).prod =
      (history.map fun p => factor (input, p)).prod *
        suffixMarginal (fun a => entry.run (input, a)) steps.length pre := by
  induction steps generalizing pre history with
  | nil => simp [stateAfter, suffixMarginal, mul_comm]
  | cons token steps ih =>
    let q := ((packet.run (input, pre)).getD (fallback, []))
    let advanced := pre ++ [q.1]
    have advanceLarge : minimum ≤ advanced.length := by
      simp only [advanced, List.length_append, List.length_singleton]
      omega
    have advanceLength : advanced.length + steps.length = n := by
      change (pre ++ [q.1]).length + steps.length = n
      simp only [List.length_append, List.length_cons, List.length_nil] at aligned ⊢
      omega
    have tail := ih advanced (history ++ [pre]) advanceLarge advanceLength
    rw [show stateAfter (recordPivotPathStep choose) (input, (pre, history)) (token :: steps) =
        stateAfter (recordPivotPathStep choose) (input, (advanced, history ++ [pre])) steps from rfl]
    dsimp only
    rw [tail]
    simp only [List.length_cons, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
    rw [mul_assoc (List.map _ history).prod]
    congr 1
    rw [recordRowFactorProgram_run]
    have step := sums pre steps.length large
      (by simp only [List.length_cons] at aligned; omega)
    dsimp only at step
    rw [step]
    unfold advanced q
    cases packet.run (input, pre) with
    | none => simp [recordPacketSum]
    | some value =>
      rcases value with ⟨pivot, vector⟩
      simp only [Option.getD_some, recordPacketSum, Option.elim_some]
      exact mul_comm _ _

/-- With the sum law, the marginal program computes the exact marginal. -/
theorem recordMarginalFromSelectorsProgram_exact_of_sumLaw
    {n minimum : ℕ} (input : Context)
    (sums : IsRecordRowSumLaw (fun a => entry.run (input, a)) (fun pre => packet.run (input, pre))
      n minimum)
    (pre : List (Fin d)) (steps : List Unit)
    (large : minimum ≤ pre.length) (aligned : pre.length + steps.length = n) :
    (recordMarginalFromSelectorsProgram F contextBits fallback packet entry).run ((input, pre), steps) =
      suffixMarginal (fun a => entry.run (input, a)) steps.length pre := by
  rw [recordMarginalFromSelectorsProgram_run]
  simpa only [List.map_nil, List.prod_nil, one_mul] using
    recordPivotPath_value F contextBits fallback packet entry input sums steps pre [] large aligned

end SymPlGH.Problem.CaiChen
