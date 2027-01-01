module

public import SymPlGH.Problem.Record.RecordFirstExtendible
public import SymPlGH.Complexity.Structured.OptionMapWithRetained
public import SymPlGH.Complexity.Structured.OptionMap
public import SymPlGH.Complexity.Structured.FramedList
public import SymPlGH.Complexity.Structured.ThreadedListFold

/-!
# A source-paid scan with retained pin context

The context is retained for each supplied support and label query.
The physical address list determines the visit order. The original pins
stay as the suffix of the current pin list. Each successful step adds one
letter to the output and one pin to the state, with a linear bit budget.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {Context D : Type} (valueBits : BitEncoding D) (contextBits : BitEncoding Context)

local notation "PinBits" => cornerPinBits valueBits
local notation "PinsBits" => listBitEncoding PinBits
local notation "WordBits" => listBitEncoding valueBits
local notation "ChartBits" => listBitEncoding cornerAddressBits
local notation "OptWordBits" => optionBitEncoding WordBits
local notation "Payload" => List (CornerPin D) × List D
local notation "PayloadBits" => prodBitEncoding PinsBits WordBits
local notation "OptionalBits" => optionBitEncoding PayloadBits
local notation "ScanState" => Context × Option Payload
local notation "StateBits" => prodBitEncoding contextBits OptionalBits
local notation "SourceBits" => prodBitEncoding (prodBitEncoding contextBits PinsBits) ChartBits

variable (supported : Program (Context × List (CornerPin D)) Bool
  (prodBitEncoding contextBits (listBitEncoding (cornerPinBits valueBits))) boolBitEncoding)
variable (pick : Program ((Context × List (CornerPin D)) × CornerAddress) (Option D)
  (prodBitEncoding (prodBitEncoding contextBits (listBitEncoding (cornerPinBits valueBits)))
    cornerAddressBits) (optionBitEncoding valueBits))

def addLetterProgram : Program (D × (Payload × CornerAddress)) Payload
    (prodBitEncoding valueBits (prodBitEncoding PayloadBits cornerAddressBits)) PayloadBits := by
  let rest := prodBitEncoding PayloadBits cornerAddressBits
  let chosen := projectFirst valueBits rest
  let kept := projectSecond valueBits rest
  let payload := (projectFirst PayloadBits cornerAddressBits).comp kept
  let address := (projectSecond PayloadBits cornerAddressBits).comp kept
  let node := (projectFirst natBitEncoding natBitEncoding).comp address
  let slot := (projectSecond natBitEncoding natBitEncoding).comp address
  let old_pins := (projectFirst PinsBits WordBits).comp payload
  let oldWord := (projectSecond PinsBits WordBits).comp payload
  let pin := node.fanout (slot.fanout chosen)
  exact ((consFramedList PinBits).comp (pin.fanout old_pins)).fanout
    ((consFramedList valueBits).comp (chosen.fanout oldWord))

def chartStepProgram (fallback : D) : Program (ScanState × CornerAddress) ScanState
    (prodBitEncoding StateBits cornerAddressBits) StateBits := by
  let input := prodBitEncoding StateBits cornerAddressBits
  let state := projectFirst StateBits cornerAddressBits
  let address := projectSecond StateBits cornerAddressBits
  let context := (projectFirst contextBits OptionalBits).comp state
  let old := (projectSecond contextBits OptionalBits).comp state
  let payload := (optionGetD PayloadBits ([], [])).comp old
  let pins := (projectFirst PinsBits WordBits).comp payload
  let first := (pick).comp ((context.fanout pins).fanout address)
  let add := (mapOptionWithRetained (addLetterProgram valueBits) fallback).comp
    (first.fanout (payload.fanout address))
  let next := (mapOptionProgram (projectSecond valueBits PayloadBits) (fallback, ([], []))).comp add
  let update := (selectByBool OptionalBits).comp
    (((optionIsSome PayloadBits).comp old).fanout (next.fanout (constant input OptionalBits none)))
  exact context.fanout update

private theorem chartStepProgram_run (fallback : D) (context : Context)
    (state : Option Payload) (address : CornerAddress) :
    (chartStepProgram valueBits contextBits pick fallback).run
      ((context, state), address) = (context, state.bind fun old =>
        ((pick).run ((context, old.1), address)).map (fun d => (address.pin d :: old.1, d :: old.2))) := by
  cases state with
  | none => simp [chartStepProgram]
  | some old =>
      simp [chartStepProgram, addLetterProgram, CornerAddress.pin, Option.map_map]
      rfl

variable [Fintype D]

def chartLetterSize : ℕ := (Finset.univ : Finset D).sup valueBits.size

private theorem chartLetterSize_ge (d : D) : valueBits.size d ≤ chartLetterSize valueBits :=
  Finset.le_sup (f := valueBits.size) (Finset.mem_univ d)

def chartStepBudget : ℕ := 8 + 6 * chartLetterSize valueBits

private theorem chartStepBudget_pos : 1 ≤ chartStepBudget valueBits := by
  unfold chartStepBudget
  omega

omit [Fintype D] in
private theorem pinSize_le (address : CornerAddress) (d : D) :
    BitEncoding.size PinBits (address.pin d) ≤ 2 * cornerAddressBits.size address + valueBits.size d := by
  rcases address with ⟨node, slot⟩
  simp only [cornerPinBits, CornerAddress.pin, cornerAddressBits, prodBitEncoding_size]
  omega

private theorem chartStep_growth (fallback : D) (state : ScanState) (address : CornerAddress) :
    BitEncoding.size StateBits ((chartStepProgram valueBits contextBits pick fallback).run (state, address)) ≤ BitEncoding.size StateBits state +
        chartStepBudget valueBits * (cornerAddressBits.size address + 1) := by
  rcases state with ⟨context, old⟩
  rw [chartStepProgram_run]
  cases old with
  | none => simp
  | some old =>
      rcases old with ⟨pins, word⟩
      simp only [Option.bind_some]
      cases choose : (pick).run ((context, pins), address) with
      | none =>
          simp only [Option.map_none, prodBitEncoding_size, optionBitEncoding_size_none, optionBitEncoding_size_some]
          omega
      | some d =>
          have hpin := pinSize_le valueBits address d
          have hvalue := chartLetterSize_ge valueBits d
          have hstep : 8 * cornerAddressBits.size address + 6 * chartLetterSize valueBits + 6 ≤
              chartStepBudget valueBits * (cornerAddressBits.size address + 1) := by
            rw [chartStepBudget, Nat.add_mul, Nat.mul_add 8]
            have more := Nat.le_mul_of_pos_right (6 * chartLetterSize valueBits)
              (show 0 < cornerAddressBits.size address + 1 by omega)
            omega
          change BitEncoding.size StateBits (context, some (address.pin d :: pins, d :: word)) ≤ _
          simp only [prodBitEncoding_size, optionBitEncoding_size_some, listBitEncoding_size, listEncodingTokenCount]
          omega

private theorem chartPrefix_growth (fallback : D) (initial : ScanState) (consumed : List CornerAddress) :
    BitEncoding.size StateBits (stateAfter
      (chartStepProgram valueBits contextBits pick fallback).run
      initial consumed) ≤ BitEncoding.size StateBits initial + chartStepBudget valueBits * BitEncoding.size ChartBits consumed := by
  let step := chartStepProgram valueBits contextBits pick fallback
  induction consumed generalizing initial with
  | nil => simp
  | cons address remaining ih =>
      change BitEncoding.size StateBits (stateAfter step.run (step.run (initial, address)) remaining) ≤ _
      calc
        _ ≤ BitEncoding.size StateBits (step.run (initial, address)) + chartStepBudget valueBits * BitEncoding.size ChartBits remaining :=
          ih _
        _ ≤ BitEncoding.size StateBits initial + chartStepBudget valueBits * (cornerAddressBits.size address + 1) +
            chartStepBudget valueBits * BitEncoding.size ChartBits remaining :=
          Nat.add_le_add_right (chartStep_growth valueBits contextBits pick fallback initial address) _
        _ = BitEncoding.size StateBits initial + chartStepBudget valueBits *
            (cornerAddressBits.size address + 1 + BitEncoding.size ChartBits remaining) := by
          simp only [Nat.mul_add, Nat.add_assoc]
        _ ≤ _ := by
          apply Nat.add_le_add_left
          apply Nat.mul_le_mul_left
          simp only [listBitEncoding_size, listEncodingTokenCount]
          omega

theorem chartFold_bound (fallback : D) : IntermediateStateSizeBound StateBits cornerAddressBits
    (chartStepProgram valueBits contextBits pick fallback).run
    (Complexity.monomialMajorant (chartStepBudget valueBits) 1) := by
  intro initial chart consumed remaining split
  have paid : BitEncoding.size ChartBits consumed ≤ BitEncoding.size ChartBits chart := by
    rw [split]
    have h := listBitEncoding_size_append cornerAddressBits consumed remaining
    have sz : 2 ≤ BitEncoding.size ChartBits remaining := by
      cases remaining with
      | nil => rfl
      | cons entry rest =>
          simp only [listBitEncoding_size, listEncodingTokenCount]
          omega
    omega
  have init : BitEncoding.size StateBits initial ≤ chartStepBudget valueBits * BitEncoding.size StateBits initial :=
    Nat.le_mul_of_pos_left _ (chartStepBudget_pos valueBits)
  refine (chartPrefix_growth valueBits contextBits pick fallback
    initial consumed).trans ?_
  rw [Complexity.monomialMajorant_eval, pow_one]
  refine (Nat.add_le_add init (Nat.mul_le_mul_left _ paid)).trans ?_
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  simp only [inputEncoding, prodBitEncoding_size]
  omega

def chartFinishProgram : Program ScanState (Option (List D)) StateBits OptWordBits := by
  let context := projectFirst contextBits OptionalBits
  let optional := projectSecond contextBits OptionalBits
  let kept := (optionGetD PayloadBits ([], [])).comp optional
  let pins := (projectFirst PinsBits WordBits).comp kept
  let check := (supported).comp
    (context.fanout pins)
  let word := (reverseFramedList valueBits).comp (projectSecond PinsBits WordBits)
  let output := (mapOptionProgram word ([], [])).comp optional
  exact (selectByBool OptWordBits).comp (check.fanout (output.fanout (constant StateBits OptWordBits none)))

omit [Fintype D] in
private theorem chartFinishProgram_run (context : Context) (old : Option Payload) :
    (chartFinishProgram valueBits contextBits supported).run (context, old) =
      old.bind fun state =>
        if (supported).run
          (context, state.1) then some state.2.reverse else none := by
  cases old with
  | none => simp [chartFinishProgram]
  | some state => simp [chartFinishProgram]

/-- Scan the supplied chart using the paid pin and label programs. -/
def addressedCornerScanProgram (fallback : D) : Program
    ((Context × List (CornerPin D)) × List CornerAddress) (Option (List D))
    SourceBits OptWordBits := by
  let input := prodBitEncoding contextBits PinsBits
  let payload := (projectSecond contextBits PinsBits).fanout (constant input WordBits [])
  let initial := (projectFirst contextBits PinsBits).fanout ((optionSome PayloadBits).comp payload)
  let scan := threadedListFold StateBits cornerAddressBits
    (chartStepProgram valueBits contextBits pick fallback)
    (chartStepBudget valueBits) 1
    (chartFold_bound valueBits contextBits pick fallback)
  exact (chartFinishProgram valueBits contextBits supported).comp
    (scan.comp (initial.mapFirst ChartBits))

/-- The same retained-context scan with the final support test, including the empty chart. -/
def addressedCornerSearch (context : Context) (pins : List (CornerPin D)) :
    List CornerAddress → Option (List D)
  | [] => if (supported).run
      (context, pins) then some [] else none
  | address :: rest =>
      ((pick).run ((context, pins), address)).bind fun d =>
        (addressedCornerSearch context (address.pin d :: pins) rest).map (d :: ·)

private theorem stateAfter_cons {S A : Type} (step : S × A → S)
    (state : S) (entry : A) (rest : List A) :
    stateAfter step state (entry :: rest) = stateAfter step (step (state, entry)) rest := rfl

omit [Fintype D] in
private theorem chartFinish_after_none (fallback : D) (context : Context) (chart : List CornerAddress) :
    stateAfter
      (chartStepProgram valueBits contextBits pick fallback).run
      (context, none) chart = (context, none) := by
  induction chart with
  | nil => rfl
  | cons address rest ih =>
      rw [stateAfter_cons, chartStepProgram_run]
      exact ih

omit [Fintype D] in
private theorem chartFold_search (fallback : D) (context : Context)
    (pins : List (CornerPin D)) (before : List D) (chart : List CornerAddress) :
    (chartFinishProgram valueBits contextBits supported).run
      (stateAfter
        (chartStepProgram valueBits contextBits pick fallback).run
        (context, some (pins, before)) chart) =
      (addressedCornerSearch valueBits contextBits supported pick context pins chart).map (before.reverse ++ ·) := by
  induction chart generalizing pins before with
  | nil =>
      rw [stateAfter_nil, chartFinishProgram_run, addressedCornerSearch]
      split <;> simp_all
  | cons address rest ih =>
      rw [stateAfter_cons, chartStepProgram_run, Option.bind_some, addressedCornerSearch]
      cases h : (pick).run ((context, pins), address) with
      | none =>
          simp only [Option.map_none, Option.bind_none]
          rw [chartFinish_after_none, chartFinishProgram_run]
          rfl
      | some d =>
          simp only [Option.map_some, Option.bind_some]
          rw [ih]
          simp [Option.map_map, Function.comp_def, List.append_assoc]

/-- The addressed corner scan program computes the addressed corner search. -/
theorem addressedCornerScanProgram_run (fallback : D) (context : Context)
    (pins : List (CornerPin D)) (chart : List CornerAddress) :
    (addressedCornerScanProgram valueBits contextBits supported pick fallback).run ((context, pins), chart) =
      addressedCornerSearch valueBits contextBits supported pick context pins chart := by
  simp only [addressedCornerScanProgram, Program.comp_run, threadedListFold_run, Program.mapFirst_run,
    Program.fanout_run, projectFirst_run, projectSecond_run, constant_run, optionSome_run,
    foldWords_eq_stateAfter, chartFold_search, List.reverse_nil, List.nil_append]
  simp

end SymPlGH.Record
