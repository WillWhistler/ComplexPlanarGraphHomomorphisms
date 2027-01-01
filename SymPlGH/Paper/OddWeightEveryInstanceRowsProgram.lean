module

public import SymPlGH.Paper.OddWeightEveryInstanceFrames
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListSet
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.FramedListAnyBool
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListCons
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.Constant
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# The product rows are computed in polynomial time

`productRowsProgram` computes the rows of the frame of a product (`productRows`) from the list of
the row lists of the factors (`productRowsProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.OddWeightEveryInstance

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

variable {α : Type} (A : BitEncoding α)

abbrev L1 := listBitEncoding A
abbrev L2 := listBitEncoding (listBitEncoding A)
abbrev L3 := listBitEncoding (listBitEncoding (listBitEncoding A))
abbrev OddWeightEveryInstanceRowsProgram.NB := natBitEncoding
open OddWeightEveryInstanceRowsProgram

/-- The first row of a list of rows, or the empty row. -/
def headRowProgram : Program (List (List α)) (List α) (L2 A) (L1 A) :=
  (flattenFramedList A).comp ((takeFramedList (L1 A)).comp
    ((constant (L2 A) NB 1).fanout (Program.identity (L2 A))))

theorem headRowProgram_run (W : List (List α)) : (headRowProgram A).run W = W.headD [] := by
  change ((W.take 1)).flatten = _
  cases W <;> simp

/-- Whether a list of rows is empty. -/
def isEmptyProgram : Program (List (List α)) Bool (L2 A) boolBitEncoding :=
  equal.comp ((lengthFramedList (L1 A)).fanout (constant (L2 A) NB 0))

theorem isEmptyProgram_run (W : List (List α)) : (isEmptyProgram A).run W = decide (W = []) := by
  change decide ((lengthFramedList (L1 A)).run W = 0) = _
  rw [lengthFramedList_run]
  simp [List.length_eq_zero_iff]

/-- A row with one place changed, concatenated. -/
def setRowProgram :
    Program (List α × (ℕ × List (List α))) (List α)
      (prodBitEncoding (L1 A) (prodBitEncoding NB (L2 A))) (L1 A) :=
  let rest := projectSecond (L1 A) (prodBitEncoding NB (L2 A))
  let index := (projectFirst NB (L2 A)).comp rest
  let bases := (projectSecond NB (L2 A)).comp rest
  let row := projectFirst (L1 A) (prodBitEncoding NB (L2 A))
  (flattenFramedList A).comp ((setFramedList (L1 A)).comp ((index.fanout row).fanout bases))

theorem setRowProgram_run (r : List α) (i : ℕ) (bases : List (List α)) :
    (setRowProgram A).run (r, (i, bases)) = (bases.set i r).flatten := rfl

/-- The rows of one factor, each placed among the first rows of the others. -/
def groupProgram :
    Program ((ℕ × List (List α)) × List (List α)) (List (List α))
      (prodBitEncoding (prodBitEncoding NB (L2 A)) (L2 A)) (L2 A) :=
  let first := projectFirst (prodBitEncoding NB (L2 A)) (L2 A)
  let rows := (projectSecond NB (L2 A)).comp first
  let index := (projectFirst NB (L2 A)).comp first
  let bases := projectSecond (prodBitEncoding NB (L2 A)) (L2 A)
  (mapFramedList (setRowProgram A)).comp
    ((attachRetainedToFramedList (L1 A) (prodBitEncoding NB (L2 A))).comp (rows.fanout (index.fanout bases)))

theorem groupProgram_run (i : ℕ) (rows bases : List (List α)) :
    (groupProgram A).run ((i, rows), bases) = rows.map fun r => (bases.set i r).flatten := by
  change ((rows.map fun r => (r, (i, bases))).map (setRowProgram A).run) = _
  rw [List.map_map]
  rfl

/-- **The program of the product rows.** -/
def productRowsProgram : Program (List (List (List α))) (List (List α)) (L3 A) (L2 A) :=
  let bases := mapFramedList (headRowProgram A)
  let baseRow := (flattenFramedList A).comp bases
  let groups := (flattenFramedList (L1 A)).comp ((mapFramedList (groupProgram A)).comp
    ((attachRetainedToFramedList (prodBitEncoding NB (L2 A)) (L2 A)).comp
      ((enumerateFramedList (L2 A)).fanout bases)))
  let full := (consFramedList (L1 A)).comp (baseRow.fanout groups)
  let empty := anyBoolFramedListProgram.comp (mapFramedList (isEmptyProgram A))
  (selectByBool (L2 A)).comp (empty.fanout ((constant (L3 A) (L2 A) []).fanout full))

theorem mapIdx_ofFn' {β γ : Type} {m : ℕ} (f : Fin m → β) (g : ℕ → β → γ) :
    (List.ofFn f).mapIdx g = List.ofFn fun i => g i.val (f i) := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp

theorem set_ofFn {β : Type} {m : ℕ} (f : Fin m → β) (i : Fin m) (r : β) :
    (List.ofFn f).set i.val r = List.ofFn fun i' => if i' = i then r else f i' := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  rw [List.getElem_set, List.getElem_ofFn, List.getElem_ofFn]
  by_cases h : i.val = k
  · rw [ite_eq_left h, ite_eq_left (Fin.ext h.symm)]
  · rw [ite_eq_right h, ite_eq_right (fun e => h (by rw [← e]))]

/-- The program computes the product rows. -/
theorem productRowsProgram_run {m : ℕ} (R : Fin m → List (List α)) :
    (productRowsProgram A).run (List.ofFn R) = productRows R := by
  have hbases : (List.ofFn R).map (headRowProgram A).run = List.ofFn fun i => (R i).headD [] := by
    rw [List.map_ofFn]; congr 1; funext i; exact headRowProgram_run A (R i)
  have hempty : anyBoolFramedListProgram.run ((List.ofFn R).map (isEmptyProgram A).run) = true ↔
      ∃ i, R i = [] := by
    rw [anyBoolFramedListProgram_eq_true_iff, List.map_ofFn]
    simp [isEmptyProgram_run, List.mem_ofFn]
  simp only [productRowsProgram, Program.comp_run, Program.fanout_run, selectByBool_run, constant_run,
    consFramedList_run, flattenFramedList_run, mapFramedList_run, attachRetainedToFramedList_run,
    enumerateFramedList_run]
  unfold productRows
  by_cases h : ∃ i, R i = []
  · rw [ite_eq_left (hempty.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun e => h (hempty.mp e)), ite_eq_right h, hbases, mapIdx_ofFn', List.map_ofFn, List.map_ofFn]
    congr 2
    apply congrArg List.ofFn
    funext i
    simp only [Function.comp_apply, groupProgram_run, set_ofFn]

end SymPlGH.Paper.OddWeightEveryInstance
