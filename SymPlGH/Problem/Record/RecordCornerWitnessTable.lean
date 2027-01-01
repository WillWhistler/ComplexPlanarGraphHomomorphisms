module

public import SymPlGH.Problem.Record.RecordCornerWitnessTableProgram
public import SymPlGH.Problem.Record.RecordCornerChartCorrect
public import SymPlGH.Problem.Record.RecordLexPrefix
public import SymPlGH.Core.MalTsevWitnessFrame

/-!
# A checked Cai–Chen witness table for a supplied record tree

The scan supplies least rows of the coordinate fibres in the chosen
chart order. Their common-prefix property uses the shared Mal'tsev
operation on the support relation. The printed table stores these exact
rows and retains the base query even for an empty chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured
open PlanarCounting.Statement

def optionalChartTuple {D : Type} (n : ℕ) (row : Option (List D)) : Option (Fin n → D) :=
  row.bind fun word =>
    if h : word.length = n then some (Encoding.Table.entry word h) else none

theorem optionalChartTuple_eq_some_iff {D : Type} {n : ℕ} (row : Option (List D)) (tuple : Fin n → D) :
    optionalChartTuple n row = some tuple ↔ row = some (List.ofFn tuple) := by
  cases row with
  | none => simp [optionalChartTuple]
  | some word =>
      by_cases len : word.length = n
      · simp only [optionalChartTuple, Option.bind_some, dite_eq_left len, Option.some.injEq]
        constructor
        · intro h
          rw [← h, Encoding.Table.ofFn_entry]
        · intro h
          subst word
          funext i
          exact Encoding.Table.entry_ofFn tuple len i
      · simp only [optionalChartTuple, Option.bind_some, dite_eq_right len, reduceCtorEq, Option.some.injEq, false_iff]
        intro h
        apply len
        simp [h]

variable {Local Leaf Unary Binary : Type} {slots d width : ℕ}
variable (decode : RecordStencilTag Leaf Unary Binary → Local → Fin slots → Option (Fin d))

/-- The exact support relation on the numbered chart coordinates. -/
def CornerChartSupport {K : Type} [Field K] (tables : FixedRecordTables K Local Leaf Unary Binary width)
    (root : (Fin width → K) →ₗ[K] K) (alphabet : List (Fin d))
    (tree : FixedRecordTree Local Leaf Unary Binary) (pins : List (CornerPin (Fin d)))
    (chart : List CornerAddress) (tuple : Fin chart.length → Fin d) : Prop :=
  tree.SupportedChartWord decode tables root alphabet pins chart (List.ofFn tuple)

private theorem satisfiesCornerPins_cons_read (tree : FixedRecordTree Local Leaf Unary Binary)
    (a : tree.Completion) (extra : CornerPin (Fin d)) (pins : List (CornerPin (Fin d))) :
    tree.SatisfiesCornerPins decode a (extra :: pins) ↔
      tree.SatisfiesCornerPins decode a [extra] ∧ tree.SatisfiesCornerPins decode a pins := by
  simp [FixedRecordTree.SatisfiesCornerPins]

/-- Adding a pin at chart position `i` to a support condition adds the condition that the tuple has
    that value at `i`. -/
theorem cornerChartSupport_pin_iff {K : Type} [Field K]
    (tables : FixedRecordTables K Local Leaf Unary Binary width) (root : (Fin width → K) →ₗ[K] K)
    (alphabet : List (Fin d)) (tree : FixedRecordTree Local Leaf Unary Binary) (pins : List (CornerPin (Fin d)))
    (chart : List CornerAddress) (i : Fin chart.length) (value : Fin d) (tuple : Fin chart.length → Fin d) :
    CornerChartSupport decode tables root alphabet tree (chart[i.val].pin value :: pins) chart tuple ↔
      CornerChartSupport decode tables root alphabet tree pins chart tuple ∧ tuple i = value := by
  let address := chart[i.val]
  have coordinateRead (a : tree.Completion)
      (reads : List.Forall₂ (fun addr letter => letter ∈ alphabet ∧
        tree.SatisfiesCornerPins decode a [addr.pin letter]) chart (List.ofFn tuple)) :
      tree.SatisfiesCornerPins decode a [address.pin (tuple i)] := by
    have h := (reads.get i.isLt (by simp)).2
    simpa [address] using h
  constructor
  · rintro ⟨a, pinsHeld, nonzero, reads⟩
    obtain ⟨atValue, original⟩ := (satisfiesCornerPins_cons_read decode tree a (address.pin value) pins).mp pinsHeld
    refine ⟨⟨a, original, nonzero, reads⟩, ?_⟩
    have both : tree.SatisfiesCornerPins decode a [address.pin (tuple i), address.pin value] :=
      (satisfiesCornerPins_cons_read decode tree a _ _).mpr ⟨coordinateRead a reads, atValue⟩
    exact both.value_eq_at_same_slot decode (node := address.1) (slot := address.2)
      (by simp [CornerAddress.pin]) (by simp [CornerAddress.pin])
  · rintro ⟨⟨a, original, nonzero, reads⟩, equal⟩
    have atValue := coordinateRead a reads
    rw [equal] at atValue
    exact ⟨a, (satisfiesCornerPins_cons_read decode tree a _ _).mpr ⟨atValue, original⟩, nonzero, reads⟩

variable [DecidableEq Local] [Fintype Local] [Fintype Leaf] [Fintype Unary] [Fintype Binary]
variable (F : ExactFieldPresentation) (localBits : BitEncoding Local) (leafBits : BitEncoding Leaf)
variable (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary)
variable (tables : FixedRecordTables F.K Local Leaf Unary Binary width)
variable (root : (Fin width → F.K) →ₗ[F.K] F.K)
variable (alphabet : List (Fin d)) (fallback : Fin d)
variable (tree : FixedRecordTree Local Leaf Unary Binary) (pins : List (CornerPin (Fin d)))
variable (chart : List CornerAddress)

local notation "ChartWitness" => cornerChartWitnessProgram decode F (finBitEncoding d) localBits leafBits unaryBits binaryBits
  tables root alphabet fallback
local notation "Relation" => CornerChartSupport decode tables root alphabet tree pins chart
local notation "LexLess" => List.Lex (fun a b => alphabet.idxOf a < alphabet.idxOf b)

def typedCornerQuery (i : Fin chart.length) (letter : Fin d) : Option (Fin chart.length → Fin d) :=
  optionalChartTuple chart.length (Program.run ChartWitness ((tree.postorder, chart[i.val].pin letter :: pins), chart))

theorem typedCornerQuery_least (i : Fin chart.length) (letter : Fin d) (tuple : Fin chart.length → Fin d)
    (selected : typedCornerQuery decode F localBits leafBits unaryBits binaryBits tables root alphabet fallback tree pins
      chart i letter = some tuple) :
    Relation tuple ∧ tuple i = letter ∧ ∀ other, Relation other → other i = letter →
      List.ofFn tuple = List.ofFn other ∨ LexLess (List.ofFn tuple) (List.ofFn other) := by
  have found := (optionalChartTuple_eq_some_iff _ tuple).mp selected
  obtain ⟨related, least⟩ := cornerChartWitnessProgram_sound_and_least decode F (finBitEncoding d) localBits leafBits
    unaryBits binaryBits tables root alphabet tree fallback (chart[i.val].pin letter :: pins) chart _ found
  have fibre := cornerChartSupport_pin_iff decode tables root alphabet tree pins chart i letter
  obtain ⟨support, value⟩ := (fibre tuple).mp related
  exact ⟨support, value, fun other supported value => least _ ((fibre other).mpr ⟨supported, value⟩)⟩

theorem supportedChart_output_exists (readable : tree.ChartReadable decode alphabet chart)
    (supported : tree.PinnedSupport decode tables root pins) :
    ∃ tuple : Fin chart.length → Fin d, Program.run ChartWitness ((tree.postorder, pins), chart) = some (List.ofFn tuple) := by
  obtain ⟨word, found⟩ := cornerChartSearch_complete decode F (finBitEncoding d) localBits leafBits unaryBits binaryBits
    tables root alphabet tree pins chart readable supported
  have emitted : Program.run ChartWitness ((tree.postorder, pins), chart) = some word := by
    rw [cornerChartWitnessProgram_run, found]
  obtain ⟨⟨_, _, _, alignment⟩, _⟩ := cornerChartWitnessProgram_sound_and_least decode F (finBitEncoding d) localBits
    leafBits unaryBits binaryBits tables root alphabet tree fallback pins chart word emitted
  refine ⟨Encoding.Table.entry word alignment.length_eq.symm, ?_⟩
  simpa using emitted

/-- The chart scan populates the standard finite-index witness interface. -/
def cornerChartMalTsevWitnessTable (readable : tree.ChartReadable decode alphabet chart)
    (operation : Fin d → Fin d → Fin d → Fin d) (malTsev : IsMalTsev operation)
    (preserves : PreservesRelation operation Relation) : MalTsevWitnessTable Relation where
  query := typedCornerQuery decode F localBits leafBits unaryBits binaryBits tables root alphabet fallback tree pins chart
  sound i letter tuple found := by
    have stated := typedCornerQuery_least decode F localBits leafBits unaryBits binaryBits tables root alphabet fallback
      tree pins chart i letter tuple found
    exact ⟨stated.1, stated.2.1⟩
  complete i tuple related := by
    have pinned := (cornerChartSupport_pin_iff decode tables root alphabet tree pins chart i (tuple i) tuple).mpr
      ⟨related, rfl⟩
    obtain ⟨a, allowed, nonzero, _⟩ := pinned
    obtain ⟨witness, emitted⟩ := supportedChart_output_exists decode F localBits leafBits unaryBits binaryBits tables
      root alphabet fallback tree (chart[i.val].pin (tuple i) :: pins) chart readable ⟨a, allowed, nonzero⟩
    exact ⟨witness, (optionalChartTuple_eq_some_iff _ _).mpr emitted⟩
  commonPrefix i a b left right hleft hright connected := by
    obtain ⟨leftRelated, leftValue, leftLeast⟩ := typedCornerQuery_least decode F localBits leafBits unaryBits binaryBits
      tables root alphabet fallback tree pins chart i a left hleft
    obtain ⟨rightRelated, rightValue, rightLeast⟩ := typedCornerQuery_least decode F localBits leafBits unaryBits binaryBits
      tables root alphabet fallback tree pins chart i b right hright
    exact lexLeast_commonPrefix alphabet.idxOf operation malTsev Relation preserves i connected left right
      leftRelated rightRelated leftValue rightValue leftLeast rightLeast
  base := optionalChartTuple chart.length (Program.run ChartWitness ((tree.postorder, pins), chart))
  base_sound tuple found := by
    have word := (optionalChartTuple_eq_some_iff _ tuple).mp found
    exact (cornerChartWitnessProgram_sound_and_least decode F (finBitEncoding d) localBits leafBits unaryBits binaryBits
      tables root alphabet tree fallback pins chart _ word).1
  base_complete tuple related := by
    obtain ⟨a, allowed, nonzero, _⟩ := related
    obtain ⟨witness, emitted⟩ := supportedChart_output_exists decode F localBits leafBits unaryBits binaryBits
      tables root alphabet fallback tree pins chart readable ⟨a, allowed, nonzero⟩
    exact ⟨witness, (optionalChartTuple_eq_some_iff _ _).mpr emitted⟩

local notation "Printed" => Program.run
  (cornerWitnessTableProgram decode F localBits leafBits unaryBits binaryBits tables root alphabet fallback)
  ((tree.postorder, pins), chart)

end SymPlGH.Record
