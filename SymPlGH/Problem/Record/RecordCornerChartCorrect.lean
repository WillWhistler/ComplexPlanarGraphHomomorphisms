module

public import SymPlGH.Problem.Record.RecordCornerChartProgram
public import Mathlib.Data.List.Forall2

/-!
# Exact support and lexicographic order for a corner chart

A returned word belongs to one nonzero completion satisfying the original
pins. It is least in the supplied alphabet order. Completeness uses the
condition that every chart address reads an alphabet letter at every
completion.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured
open PlanarCounting.Statement

variable {Local Leaf Unary Binary D : Type} {slots : ℕ}
variable (decode : RecordStencilTag Leaf Unary Binary → Local → Fin slots → Option D)
variable {K : Type} [Field K] {width : ℕ}

/-- A chart word is supported when some completion satisfying its corner pins has a nonzero root
    message. -/
def FixedRecordTree.SupportedChartWord (tree : FixedRecordTree Local Leaf Unary Binary)
    (tables : FixedRecordTables K Local Leaf Unary Binary width) (root : (Fin width → K) →ₗ[K] K)
    (alphabet : List D) (pins : List (CornerPin D)) (chart : List CornerAddress) (word : List D) : Prop :=
  ∃ a : tree.Completion, tree.SatisfiesCornerPins decode a pins ∧ root (tree.message tables a) ≠ 0 ∧
    List.Forall₂ (fun addr value => value ∈ alphabet ∧ tree.SatisfiesCornerPins decode a [addr.pin value]) chart word

/-- Every address in the chart reads an alphabet letter at each completion. -/
def FixedRecordTree.ChartReadable (tree : FixedRecordTree Local Leaf Unary Binary)
    (alphabet : List D) (chart : List CornerAddress) : Prop :=
  ∀ a : tree.Completion, ∀ addr ∈ chart, ∃ value ∈ alphabet, tree.SatisfiesCornerPins decode a [addr.pin value]

private theorem satisfiesCornerPins_cons_iff (tree : FixedRecordTree Local Leaf Unary Binary)
    (a : tree.Completion) (pin : CornerPin D) (pins : List (CornerPin D)) :
    tree.SatisfiesCornerPins decode a (pin :: pins) ↔
      tree.SatisfiesCornerPins decode a [pin] ∧ tree.SatisfiesCornerPins decode a pins := by
  simp [FixedRecordTree.SatisfiesCornerPins]

private theorem supportedChartWord_cons_iff (tree : FixedRecordTree Local Leaf Unary Binary)
    (tables : FixedRecordTables K Local Leaf Unary Binary width) (root : (Fin width → K) →ₗ[K] K)
    (alphabet : List D) (pins : List (CornerPin D)) (address : CornerAddress) (chart : List CornerAddress)
    (value : D) (word : List D) :
    tree.SupportedChartWord decode tables root alphabet pins (address :: chart) (value :: word) ↔
      value ∈ alphabet ∧ tree.SupportedChartWord decode tables root alphabet (address.pin value :: pins) chart word := by
  constructor
  · rintro ⟨a, supplied, nonzero, reads⟩
    cases reads with
    | cons first rest =>
        exact ⟨first.1, a, (satisfiesCornerPins_cons_iff decode tree a _ _).mpr ⟨first.2, supplied⟩, nonzero, rest⟩
  · rintro ⟨member, a, supplied, nonzero, reads⟩
    obtain ⟨read, supplied⟩ := (satisfiesCornerPins_cons_iff decode tree a _ _).mp supplied
    exact ⟨a, supplied, nonzero, .cons ⟨member, read⟩ reads⟩

variable [DecidableEq D] [DecidableEq Local]
variable [Fintype Local] [Fintype Leaf] [Fintype Unary] [Fintype Binary]
variable (F : ExactFieldPresentation) (valueBits : BitEncoding D) (localBits : BitEncoding Local)
variable (leafBits : BitEncoding Leaf) (unaryBits : BitEncoding Unary) (binaryBits : BitEncoding Binary)
variable (tables : FixedRecordTables F.K Local Leaf Unary Binary width) (root : (Fin width → F.K) →ₗ[F.K] F.K)
variable (alphabet : List D) (tree : FixedRecordTree Local Leaf Unary Binary)

local notation "Search" => cornerChartSearch decode F valueBits localBits leafBits unaryBits binaryBits tables root alphabet
  tree.postorder
local notation "Select" => Program.run (firstExtendibleCornerLetterProgram decode F valueBits localBits leafBits
  unaryBits binaryBits tables root alphabet)
local notation "Support" => tree.PinnedSupport decode tables root
local notation "ChartWord" => tree.SupportedChartWord decode tables root alphabet
local notation "Earlier" => fun a b => alphabet.idxOf a < alphabet.idxOf b

private theorem firstLetter_idxOf_lt (pins : List (CornerPin D)) (address : CornerAddress) {chosen other : D}
    (picked : Select ((tree.postorder, pins), address) = some chosen)
    (alternative : Support (address.pin other :: pins)) (different : chosen ≠ other) :
    Earlier chosen other := by
  obtain ⟨canExtend, before, after, split, earlier⟩ :=
    (firstExtendibleCornerLetterProgram_eq_some_iff decode F valueBits localBits leafBits unaryBits binaryBits
      tables root alphabet tree pins address chosen).mp picked
  have chosenOutside : chosen ∉ before := fun h => earlier chosen h canExtend
  have otherOutside : other ∉ before := fun h => earlier other h alternative
  change alphabet.idxOf chosen < alphabet.idxOf other
  rw [split, List.idxOf_append, List.idxOf_append, ite_eq_right chosenOutside, ite_eq_right otherOutside,
    List.idxOf_cons_self]
  simp only [List.idxOf_cons, beq_iff_eq, ite_eq_right different]
  omega

/-- The chart search returns a chart word that is least in lexicographic order. -/
theorem cornerChartSearch_sound_and_least (pins : List (CornerPin D)) (chart : List CornerAddress) (word : List D)
    (found : Search pins chart = some word) :
    ChartWord pins chart word ∧ ∀ alternative, ChartWord pins chart alternative →
      word = alternative ∨ List.Lex Earlier word alternative := by
  induction chart generalizing pins word with
  | nil =>
      rw [cornerChartSearch] at found
      split at found
      next h =>
        cases found
        obtain ⟨assignment, marked, nonzero⟩ :=
          (cornerPinsSupportedProgram_true_iff decode F valueBits localBits leafBits unaryBits binaryBits
            tables root tree pins).mp h
        refine ⟨⟨assignment, marked, nonzero, .nil⟩, ?_⟩
        rintro other ⟨a, _, _, aligned⟩
        cases aligned
        exact Or.inl rfl
      next h => simp at found
  | cons address chart ih =>
      rw [cornerChartSearch] at found
      obtain ⟨value, picked, tail⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨suffix, continuation, rfl⟩ := Option.map_eq_some_iff.mp tail
      obtain ⟨valid, least⟩ := ih _ _ continuation
      obtain ⟨_, before, after, split, _⟩ :=
        (firstExtendibleCornerLetterProgram_eq_some_iff decode F valueBits localBits leafBits unaryBits binaryBits
          tables root alphabet tree pins address value).mp picked
      refine ⟨(supportedChartWord_cons_iff decode tree tables root alphabet pins address chart value suffix).mpr
        ⟨by rw [split]; simp, valid⟩, ?_⟩
      intro other competing
      cases other with
      | nil =>
          obtain ⟨a, _, _, aligned⟩ := competing
          cases aligned
      | cons competitor tail =>
          obtain ⟨_, continued⟩ :=
            (supportedChartWord_cons_iff decode tree tables root alphabet pins address chart competitor tail).mp competing
          by_cases same : value = competitor
          · subst competitor
            rcases least tail continued with equal | earlier
            · exact Or.inl (congrArg (value :: ·) equal)
            · exact Or.inr (.cons earlier)
          · obtain ⟨a, supplied, nonzero, _⟩ := continued
            exact Or.inr (.rel (firstLetter_idxOf_lt decode F valueBits localBits leafBits unaryBits binaryBits
              tables root alphabet tree pins address picked ⟨a, supplied, nonzero⟩ same))

/-- For a readable chart and supported pins, the corner chart search finds a word. -/
theorem cornerChartSearch_complete (pins : List (CornerPin D)) (chart : List CornerAddress)
    (readable : tree.ChartReadable decode alphabet chart) (supported : Support pins) :
    ∃ word, Search pins chart = some word := by
  induction chart generalizing pins with
  | nil =>
      refine ⟨[], ?_⟩
      rw [cornerChartSearch, ite_eq_left]
      exact (cornerPinsSupportedProgram_true_iff decode F valueBits localBits leafBits unaryBits binaryBits
        tables root tree pins).mpr supported
  | cons address chart ih =>
      cases step : Select ((tree.postorder, pins), address) with
      | none =>
          obtain ⟨a, allowed, nonzero⟩ := supported
          obtain ⟨value, member, read⟩ := readable a address List.mem_cons_self
          have impossible := (firstExtendibleCornerLetterProgram_eq_none_iff decode F valueBits localBits leafBits
            unaryBits binaryBits tables root alphabet tree pins address).mp step value member
          exact (impossible ⟨a, (satisfiesCornerPins_cons_iff decode tree a _ _).mpr ⟨read, allowed⟩, nonzero⟩).elim
      | some d =>
          have remains := (firstExtendibleCornerLetterProgram_eq_some_iff decode F valueBits localBits leafBits unaryBits
            binaryBits tables root alphabet tree pins address d).mp step |>.1
          obtain ⟨suffix, found⟩ := ih _ (fun a addr h => readable a addr (List.mem_cons_of_mem _ h)) remains
          exact ⟨d :: suffix, by simp [cornerChartSearch, step, found]⟩

variable [Fintype D]

/-- The full standard-TM2 witness extends the supplied pins and is
lexicographically least among all supported words of the same chart. -/
theorem cornerChartWitnessProgram_sound_and_least (fallback : D) (pins : List (CornerPin D))
    (chart : List CornerAddress) (word : List D)
    (found : (cornerChartWitnessProgram decode F valueBits localBits leafBits unaryBits binaryBits tables root alphabet
      fallback).run ((tree.postorder, pins), chart) = some word) :
    ChartWord pins chart word ∧ ∀ alternative, ChartWord pins chart alternative →
      word = alternative ∨ List.Lex Earlier word alternative := by
  rw [cornerChartWitnessProgram_run] at found
  exact cornerChartSearch_sound_and_least decode F valueBits localBits leafBits unaryBits binaryBits
    tables root alphabet tree pins chart word found

end SymPlGH.Record
