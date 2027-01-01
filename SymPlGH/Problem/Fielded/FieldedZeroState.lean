module

public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedTypedRecord
public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedReduction
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.FramedListAllBool
public import SymPlGH.Complexity.Structured.FramedListAnyBool
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Finite
public import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Detect a zero fielded state at an original vertex

For any fixed colour, a coordinate product is nonzero exactly when
every original mark is nonzero there. The fixed palette supplies
the support bits, and the public mark words supply the scan.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity.Structured
open scoped Classical BigOperators

abbrev FieldedZeroState.N := natBitEncoding
open FieldedZeroState
abbrev B_fieldedZeroState := boolBitEncoding
abbrev FieldedZeroState.L := listBitEncoding N
abbrev FieldedZeroState.Rows := listBitEncoding L

def colourSupport {q : ℕ} {K : Type} [Field K] (fields : List (Fin q → K)) (x : Fin q) :
    Program ℕ Bool N B_fieldedZeroState :=
  let table := fields.map (fun f => decide (f x ≠ 0))
  (selectFramedListGetD B_fieldedZeroState false).comp ((Program.identity N).fanout (constant N (listBitEncoding B_fieldedZeroState) table))

private theorem colourSupport_read {q : ℕ} {K : Type} [Field K] (fields : List (Fin q → K))
    (x : Fin q) (mark : Fin fields.length) :
    (colourSupport fields x).run mark.val = true ↔ fields.get mark x ≠ 0 := by
  have within : mark.val < (fields.map (fun f => decide (f x ≠ 0))).length := by
    simpa only [List.length_map] using mark.isLt
  change ((fields.map (fun f => decide (f x ≠ 0)))[mark.val]?.getD false = true) ↔ _
  rw [List.getElem?_eq_getElem within]
  simp only [Option.getD_some,List.getElem_map,List.get_eq_getElem,decide_eq_true_eq]

def colourSurvives {q : ℕ} {K : Type} [Field K] (fields : List (Fin q → K)) (x : Fin q) :
    Program (List ℕ) Bool L B_fieldedZeroState :=
  allBoolFramedListProgram.comp (mapFramedList (colourSupport fields x))

private theorem colourSurvives_read {q : ℕ} {K : Type} [Field K] (fields : List (Fin q → K))
    (x : Fin q) (marks : List (Fin fields.length)) :
    (colourSurvives fields x).run (marks.map Fin.val) = true ↔
      (marks.map fun a => fields.get a x).prod ≠ 0 := by
  change allBoolFramedListProgram.run ((marks.map Fin.val).map (colourSupport fields x).run) = true ↔ _
  rw [allBoolFramedListProgram_eq_true_iff,List.map_map,List.forall_mem_map]
  simp only [Function.comp_apply,colourSupport_read]
  simp [List.prod_eq_zero_iff,List.mem_map]

def rowHasSupport {q : ℕ} {K : Type} [Field K] (fields : List (Fin q → K)) :
    Program (List ℕ) Bool L B_fieldedZeroState :=
  anyBoolFramedListProgram.comp (listFixedPrograms L B_fieldedZeroState (List.ofFn (colourSurvives fields)))

private theorem rowHasSupport_read {q : ℕ} {K : Type} [Field K] (fields : List (Fin q → K))
    (marks : List (Fin fields.length)) :
    (rowHasSupport fields).run (marks.map Fin.val) = true ↔
      ∃ x : Fin q, (marks.map (fun a => fields.get a x)).prod ≠ 0 := by
  change anyBoolFramedListProgram.run ((listFixedPrograms L B_fieldedZeroState (List.ofFn (colourSurvives fields))).run
    (marks.map Fin.val)) = true ↔ _
  rw [anyBoolFramedListProgram_eq_true_iff,listFixedPrograms_run,List.map_ofFn]
  simp only [List.mem_ofFn,Function.comp_apply]
  constructor
  · rintro ⟨b,⟨i,rfl⟩,h⟩
    exact ⟨i,(colourSurvives_read fields i marks).mp h⟩
  · rintro ⟨i,h⟩
    exact ⟨true,⟨i,(colourSurvives_read fields i marks).mpr h⟩,rfl⟩

def shoreHasSupport {q : ℕ} {K : Type} [Field K] (fields : List (Fin q → K)) :
    Program MarkRows Bool Rows B_fieldedZeroState :=
  allBoolFramedListProgram.comp (mapFramedList (rowHasSupport fields))

private theorem shoreHasSupport_read {q n : ℕ} {K : Type} [Field K] (fields : List (Fin q → K))
    (marks : Fin n → List (Fin fields.length)) :
    (shoreHasSupport fields).run (List.ofFn (fun i => (marks i).map Fin.val)) = true ↔
      ∀ i, ∃ x : Fin q, ((marks i).map (fun a => fields.get a x)).prod ≠ 0 := by
  change allBoolFramedListProgram.run ((List.ofFn (fun i => (marks i).map Fin.val)).map
    (rowHasSupport fields).run) = true ↔ _
  rw [allBoolFramedListProgram_eq_true_iff,List.map_ofFn,List.forall_mem_ofFn_iff]
  exact forall_congr' (fun i => rowHasSupport_read fields (marks i))

variable {l r : ℕ} {P : Presentation l r}

/-- Some original vertex has a zero coordinate-product mark. -/
def FieldedInput.HasZeroMarkState (input : FieldedInput P) : Prop :=
  (∃ v, ∀ x, ((input.leftMarks v).map (fun a => P.leftFields.get a x)).prod = 0) ∨
  (∃ v, ∀ x, ((input.rightMarks v).map (fun a => P.rightFields.get a x)).prod = 0)

/-- The support test reads the literal original public mark rows. -/
def fieldedZeroStateProgram (P : Presentation l r) :
    Program (FieldedInput P) Bool (fieldedInputBits P) B_fieldedZeroState := by
  let marks := (projectSecond publicInputBits (prodBitEncoding Rows Rows)).comp (fieldedCanonicalRecordProgram P)
  let checked := ((shoreHasSupport P.leftFields).parallel (shoreHasSupport P.rightFields)).comp marks
  let someZero := ofFiniteDomain (prodBitEncoding B_fieldedZeroState B_fieldedZeroState) B_fieldedZeroState (fun s => !(s.1 && s.2))
  exact someZero.comp checked

/-- The zero-state program accepts exactly the inputs whose state is zero. -/
theorem fieldedZeroStateProgram_exact (input : FieldedInput P) :
    (fieldedZeroStateProgram P).run input = true ↔ input.HasZeroMarkState := by
  let a := (shoreHasSupport P.leftFields).run (List.ofFn (fun i => (input.leftMarks i).map Fin.val))
  let b := (shoreHasSupport P.rightFields).run (List.ofFn (fun i => (input.rightMarks i).map Fin.val))
  have readLeft := shoreHasSupport_read P.leftFields input.leftMarks
  have readRight := shoreHasSupport_read P.rightFields input.rightMarks
  change (!(a && b)) = true ↔ _
  have bits : (!(a && b)) = true ↔ ¬(a = true ∧ b = true) := by
    cases a <;> cases b <;> decide
  rw [bits,show a = true ↔ _ from readLeft,show b = true ↔ _ from readRight]
  rw [not_and_or]
  simp [FieldedInput.HasZeroMarkState]

/-- A zero original state annihilates the exact fielded sum. -/
theorem fieldedValue_eq_zero_of_zeroMarkState (input : FieldedInput P) (zero : input.HasZeroMarkState) :
    fieldedValue P input = 0 := by
  unfold fieldedValue
  dsimp only
  apply Finset.sum_eq_zero
  intro left _
  apply Finset.sum_eq_zero
  intro right _
  rcases zero with ⟨v,atV⟩ | ⟨v,atV⟩
  · have product : (∏ u, ((input.leftMarks u).map (fun a => P.leftFields.get a (left u))).prod) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (atV (left v))
    rw [product,mul_zero,zero_mul]
  · have product : (∏ u, ((input.rightMarks u).map (fun a => P.rightFields.get a (right u))).prod) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (atV (right v))
    rw [product,mul_zero]

end SymPlGH.TwoSorted
