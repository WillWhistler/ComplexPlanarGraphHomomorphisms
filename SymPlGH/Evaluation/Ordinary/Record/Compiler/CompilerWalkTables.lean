module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerWalkPrograms
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.OptionTag

/-!
# Programs for the positions and vertices of the walk

Theorem 17.23: costed programs for the per-position and per-vertex functions of the
walk in `CompilerScan` (`childAt`, `legIndex`, `legCount`, `degreeAt`, `legPos`, `upOf`,
`downInto`), on the context of the steps and their vertices.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Geometry Strand

/-- The context of the walk: the steps and the vertex before every step. -/
abbrev WCtx := List WalkStep × List ℕ

/-- Bits of the context. -/
abbrev wctxBits : BitEncoding WCtx := prodBitEncoding (listBitEncoding stepCodeBits) natsBits

/-- The context of a walk. -/
def wctxOf (steps : List WalkStep) : WCtx := (steps, walkVertices steps)

/-- The context program. -/
def wctxProgram : Program (List WalkStep) WCtx (listBitEncoding stepCodeBits) wctxBits :=
  (Program.identity _).fanout walkVerticesProgram

/-- The context program computes the walk context of the steps. -/
theorem wctxProgram_run (steps : List WalkStep) : wctxProgram.run steps = wctxOf steps := by
  simp [wctxProgram, wctxOf, walkVerticesProgram_run]

/-! ## Counting and searching over positions -/

/-- Mapping with the index over a list is mapping over its range of positions. -/
theorem mapIdx_eq_map_range {α β : Type} (l : List α) (f : ℕ → α → β) (z : α) :
    l.mapIdx f = (List.range l.length).map fun j => f j (l.getD j z) := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < l.length by simpa using h1)]

/-- Counting `true` in `l.map g` is counting the entries satisfying `g`. -/
theorem filter_id_length_map {α : Type} (l : List α) (g : α → Bool) :
    ((l.map g).filter id).length = (l.filter g).length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : g x <;> simp [h, ih]

/-- The index of the first `true` in `l.map g` is the first index where `g` holds. -/
theorem idxOf_true_map {α : Type} (l : List α) (g : α → Bool) :
    (l.map g).idxOf true = l.findIdx g := by
  simp only [List.idxOf, List.findIdx_map]
  congr 1

variable {R : Type} {rbits : BitEncoding R}

/-- **The number of positions satisfying a test** given on the step and its vertex. -/
def countPositions
    (test : Program ((R × WCtx) × (ℕ × WalkStep)) Bool
      (prodBitEncoding (prodBitEncoding rbits wctxBits) (prodBitEncoding natBitEncoding stepCodeBits))
      boolBitEncoding) :
    Program (R × WCtx) ℕ (prodBitEncoding rbits wctxBits) natBitEncoding :=
  (lengthFramedList boolBitEncoding).comp ((filterFramedList (Program.identity boolBitEncoding)).comp
    ((indexedRetainedWordRow test).comp ((Program.identity _).fanout
      ((projectFirst _ natsBits).comp (projectSecond rbits wctxBits)))))

/-- The counting program counts the positions passing the test. -/
theorem countPositions_run
    (test : Program ((R × WCtx) × (ℕ × WalkStep)) Bool
      (prodBitEncoding (prodBitEncoding rbits wctxBits) (prodBitEncoding natBitEncoding stepCodeBits))
      boolBitEncoding) (r : R) (c : WCtx) :
    (countPositions test).run (r, c) =
      ((List.range c.1.length).filter fun j => test.run ((r, c), (j, c.1.getD j (0, 0)))).length := by
  simp only [countPositions, Program.comp_run, Program.fanout_run, Program.identity_run,
    projectFirst_run, projectSecond_run, indexedRetainedWordRow_run, filterFramedList_run,
    lengthFramedList_run]
  rw [mapIdx_eq_map_range _ _ (0, 0)]
  exact filter_id_length_map _ _

/-- **The first position satisfying a test** (the number of steps if there is none). -/
def findPosition
    (test : Program ((R × WCtx) × (ℕ × WalkStep)) Bool
      (prodBitEncoding (prodBitEncoding rbits wctxBits) (prodBitEncoding natBitEncoding stepCodeBits))
      boolBitEncoding) :
    Program (R × WCtx) ℕ (prodBitEncoding rbits wctxBits) natBitEncoding :=
  (firstIndexFramedList boolBitEncoding).comp ((constant _ boolBitEncoding true).fanout
    ((indexedRetainedWordRow test).comp ((Program.identity _).fanout
      ((projectFirst _ natsBits).comp (projectSecond rbits wctxBits)))))

/-- The search program finds the first position passing the test. -/
theorem findPosition_run
    (test : Program ((R × WCtx) × (ℕ × WalkStep)) Bool
      (prodBitEncoding (prodBitEncoding rbits wctxBits) (prodBitEncoding natBitEncoding stepCodeBits))
      boolBitEncoding) (r : R) (c : WCtx) :
    (findPosition test).run (r, c) =
      (List.range c.1.length).findIdx fun j => test.run ((r, c), (j, c.1.getD j (0, 0))) := by
  simp only [findPosition, Program.comp_run, Program.fanout_run, Program.identity_run,
    projectFirst_run, projectSecond_run, indexedRetainedWordRow_run, firstIndexFramedList_run,
    constant_run]
  rw [mapIdx_eq_map_range _ _ (0, 0), idxOf_true_map]

/-- Counting `j < n` with `j < k` and `P j` is counting `j < k` with `P j`, for `k ≤ n`. -/
theorem filter_range_lt (n k : ℕ) (hk : k ≤ n) (P : ℕ → Bool) :
    ((List.range n).filter fun j => decide (j < k) && P j).length = ((List.range k).filter P).length := by
  obtain ⟨t, rfl⟩ : ∃ t, n = k + t := ⟨n - k, by omega⟩
  rw [List.range_add, List.filter_append, List.length_append]
  have h1 : (List.range k).filter (fun j => decide (j < k) && P j) = (List.range k).filter P := by
    apply List.filter_congr; intro j hj; simp [List.mem_range.mp hj]
  have h2 : ((List.range t).map (k + ·)).filter (fun j => decide (j < k) && P j) = [] := by
    rw [List.filter_eq_nil_iff]; intro j hj; simp at hj; obtain ⟨a, -, rfl⟩ := hj; simp
  rw [h1, h2]; rfl

/-! ## The functions of the walk -/

/-- Test reading the parameter, the context, the position and the step. -/
abbrev WTest := Program ((ℕ × WCtx) × (ℕ × WalkStep)) Bool
  (prodBitEncoding (prodBitEncoding natBitEncoding wctxBits) (prodBitEncoding natBitEncoding stepCodeBits))
  boolBitEncoding

section Parts

abbrev CompilerWalkTables.TI := prodBitEncoding (prodBitEncoding natBitEncoding wctxBits)
  (prodBitEncoding natBitEncoding stepCodeBits)
open CompilerWalkTables

/-- The parameter. -/
def tParam : Program ((ℕ × WCtx) × (ℕ × WalkStep)) ℕ TI natBitEncoding :=
  (projectFirst _ _).comp (projectFirst _ (prodBitEncoding natBitEncoding stepCodeBits))

/-- The context. -/
def tCtx : Program ((ℕ × WCtx) × (ℕ × WalkStep)) WCtx TI wctxBits :=
  (projectSecond natBitEncoding wctxBits).comp (projectFirst _ (prodBitEncoding natBitEncoding stepCodeBits))

/-- The position. -/
def tPos : Program ((ℕ × WCtx) × (ℕ × WalkStep)) ℕ TI natBitEncoding :=
  (projectFirst _ _).comp (projectSecond (prodBitEncoding natBitEncoding wctxBits) _)

/-- The tag of the step. -/
def tTag : Program ((ℕ × WCtx) × (ℕ × WalkStep)) ℕ TI natBitEncoding :=
  (projectFirst natBitEncoding natBitEncoding).comp ((projectSecond natBitEncoding stepCodeBits).comp
    (projectSecond (prodBitEncoding natBitEncoding wctxBits) _))

/-- The vertex of the position. -/
def tVert : Program ((ℕ × WCtx) × (ℕ × WalkStep)) ℕ TI natBitEncoding :=
  (selectFramedListGetD natBitEncoding 0).comp (tPos.fanout ((projectSecond _ natsBits).comp tCtx))

/-- The vertex of the parameter position. -/
def tVertParam : Program ((ℕ × WCtx) × (ℕ × WalkStep)) ℕ TI natBitEncoding :=
  (selectFramedListGetD natBitEncoding 0).comp (tParam.fanout ((projectSecond _ natsBits).comp tCtx))

/-- The parameter projection of the test input. -/
@[simp] theorem tParam_run (x : ℕ) (c : WCtx) (j : ℕ) (s : WalkStep) : tParam.run ((x, c), (j, s)) = x := rfl
/-- The context projection of the test input. -/
@[simp] theorem tCtx_run (x : ℕ) (c : WCtx) (j : ℕ) (s : WalkStep) : tCtx.run ((x, c), (j, s)) = c := rfl
/-- The position projection of the test input. -/
@[simp] theorem tPos_run (x : ℕ) (c : WCtx) (j : ℕ) (s : WalkStep) : tPos.run ((x, c), (j, s)) = j := rfl
/-- The tag projection of the test input. -/
@[simp] theorem tTag_run (x : ℕ) (c : WCtx) (j : ℕ) (s : WalkStep) : tTag.run ((x, c), (j, s)) = s.1 := rfl
/-- The vertex of step `j` read from the context. -/
@[simp] theorem tVert_run (x : ℕ) (c : WCtx) (j : ℕ) (s : WalkStep) :
    tVert.run ((x, c), (j, s)) = c.2.getD j 0 := by
  simp [tVert, List.getD_eq_getElem?_getD]
/-- The vertex of the parameter step read from the context. -/
@[simp] theorem tVertParam_run (x : ℕ) (c : WCtx) (j : ℕ) (s : WalkStep) :
    tVertParam.run ((x, c), (j, s)) = c.2.getD x 0 := by
  simp [tVertParam, List.getD_eq_getElem?_getD]

end Parts

/-- `childAt`. -/
def childAtProgram : Program (ℕ × WCtx) ℕ (prodBitEncoding natBitEncoding wctxBits) natBitEncoding :=
  successor.comp (countPositions (andBoolProgram.comp ((lessThan.comp (tPos.fanout tParam)).fanout
    (equal.comp (tTag.fanout (constant _ natBitEncoding 0))))))

/-- The tag of step `j` is the first component of that step. -/
theorem tagAt_eq (steps : List WalkStep) (j : ℕ) : tagAt steps j = (steps.getD j (0, 0)).1 := rfl

/-- The child counter program computes the child counter at step `k`. -/
theorem childAtProgram_run (steps : List WalkStep) (k : ℕ) (hk : k ≤ steps.length) :
    childAtProgram.run (k, wctxOf steps) = childAt steps k := by
  simp only [childAtProgram, Program.comp_run, successor_run, countPositions_run]
  simp only [Program.comp_run, Program.fanout_run, andBoolProgram_run, lessThan_run, equal_run,
    constant_run, tPos_run, tParam_run, tTag_run, wctxOf]
  rw [filter_range_lt _ _ hk (fun j => decide ((steps.getD j (0, 0)).1 = 0))]
  simp [childAt, tagAt_eq, Nat.add_comm]

/-- `legIndex`. -/
def legIndexProgram : Program (ℕ × WCtx) ℕ (prodBitEncoding natBitEncoding wctxBits) natBitEncoding :=
  countPositions (andBoolProgram.comp ((lessThan.comp (tPos.fanout tParam)).fanout
    (andBoolProgram.comp ((equal.comp (tVert.fanout tVertParam)).fanout
      ((ofFiniteDomain boolBitEncoding boolBitEncoding (!·)).comp
        (equal.comp (tTag.fanout (constant _ natBitEncoding 1))))))))

/-- The leg index program computes the leg index of step `k`. -/
theorem legIndexProgram_run (steps : List WalkStep) (k : ℕ) (hk : k ≤ steps.length) :
    legIndexProgram.run (k, wctxOf steps) = legIndex steps k := by
  simp only [legIndexProgram, countPositions_run]
  simp only [Program.comp_run, Program.fanout_run, andBoolProgram_run, lessThan_run, equal_run,
    constant_run, tPos_run, tParam_run, tTag_run, tVert_run, tVertParam_run, ofFiniteDomain_run, wctxOf]
  rw [filter_range_lt _ _ hk (fun j => decide ((walkVertices steps).getD j 0 = (walkVertices steps).getD k 0) &&
    !decide ((steps.getD j (0, 0)).1 = 1))]
  simp [legIndex, vertexAt, isLegAt, tagAt_eq]

/-- `legCount`. -/
def legCountProgram : Program (ℕ × WCtx) ℕ (prodBitEncoding natBitEncoding wctxBits) natBitEncoding :=
  countPositions (andBoolProgram.comp ((equal.comp (tVert.fanout tParam)).fanout
    ((ofFiniteDomain boolBitEncoding boolBitEncoding (!·)).comp
      (equal.comp (tTag.fanout (constant _ natBitEncoding 1))))))

/-- The leg count program computes the number of legs of a vertex. -/
theorem legCountProgram_run (steps : List WalkStep) (u : ℕ) :
    legCountProgram.run (u, wctxOf steps) = legCount steps u := by
  simp only [legCountProgram, countPositions_run]
  simp [Program.comp_run, Program.fanout_run, legCount, vertexAt, isLegAt, tagAt_eq, wctxOf]

/-- `degreeAt`. -/
def degreeAtProgram : Program (ℕ × WCtx) ℕ (prodBitEncoding natBitEncoding wctxBits) natBitEncoding :=
  countPositions (equal.comp (tVert.fanout tParam))

/-- The degree program computes the degree of a vertex. -/
theorem degreeAtProgram_run (steps : List WalkStep) (u : ℕ) :
    degreeAtProgram.run (u, wctxOf steps) = degreeAt steps u := by
  simp only [degreeAtProgram, countPositions_run]
  simp [Program.comp_run, Program.fanout_run, degreeAt, vertexAt, wctxOf]

/-- `upOf`. -/
def upOfProgram : Program (ℕ × WCtx) ℕ (prodBitEncoding natBitEncoding wctxBits) natBitEncoding :=
  findPosition (andBoolProgram.comp ((equal.comp (tVert.fanout tParam)).fanout
    (equal.comp (tTag.fanout (constant _ natBitEncoding 1)))))

/-- The up-step program computes the up step leaving a vertex. -/
theorem upOfProgram_run (steps : List WalkStep) (u : ℕ) :
    upOfProgram.run (u, wctxOf steps) = upOf steps u := by
  simp only [upOfProgram, findPosition_run]
  simp [Program.comp_run, Program.fanout_run, upOf, vertexAt, tagAt_eq, wctxOf]

/-- `findIdx` depends only on the values of the predicate on the list. -/
theorem findIdx_congr_mem {α : Type} (l : List α) (P Q : α → Bool) (h : ∀ x ∈ l, P x = Q x) :
    l.findIdx P = l.findIdx Q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.findIdx_cons, List.findIdx_cons, h x List.mem_cons_self,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- `downInto`. -/
def downIntoProgram : Program (ℕ × WCtx) ℕ (prodBitEncoding natBitEncoding wctxBits) natBitEncoding :=
  findPosition (andBoolProgram.comp ((equal.comp (tTag.fanout (constant _ natBitEncoding 0))).fanout
    (equal.comp ((childAtProgram.comp (tPos.fanout tCtx)).fanout tParam))))

/-- The down-step program computes the down step entering a vertex. -/
theorem downIntoProgram_run (steps : List WalkStep) (u : ℕ) :
    downIntoProgram.run (u, wctxOf steps) = downInto steps u := by
  simp only [downIntoProgram, findPosition_run]
  unfold downInto
  apply findIdx_congr_mem
  intro j hj
  have hj' : j ≤ steps.length := (List.mem_range.mp hj).le
  simp only [Program.comp_run, Program.fanout_run, andBoolProgram_run, equal_run, constant_run,
    tTag_run, tPos_run, tCtx_run, tParam_run]
  rw [show (wctxOf steps).1 = steps from rfl, childAtProgram_run steps j hj']
  simp [tagAt_eq]

/-! ## Pair parameters -/

section PairParts

abbrev CompilerWalkTables.NN := prodBitEncoding natBitEncoding natBitEncoding
open CompilerWalkTables
abbrev CompilerWalkTables.PI := prodBitEncoding (prodBitEncoding NN wctxBits) (prodBitEncoding natBitEncoding stepCodeBits)

/-- The first parameter. -/
def qFst : Program (((ℕ × ℕ) × WCtx) × (ℕ × WalkStep)) ℕ PI natBitEncoding :=
  (projectFirst natBitEncoding natBitEncoding).comp ((projectFirst NN wctxBits).comp
    (projectFirst _ (prodBitEncoding natBitEncoding stepCodeBits)))

/-- The second parameter. -/
def qSnd : Program (((ℕ × ℕ) × WCtx) × (ℕ × WalkStep)) ℕ PI natBitEncoding :=
  (projectSecond natBitEncoding natBitEncoding).comp ((projectFirst NN wctxBits).comp
    (projectFirst _ (prodBitEncoding natBitEncoding stepCodeBits)))

/-- The context. -/
def qCtx : Program (((ℕ × ℕ) × WCtx) × (ℕ × WalkStep)) WCtx PI wctxBits :=
  (projectSecond NN wctxBits).comp (projectFirst _ (prodBitEncoding natBitEncoding stepCodeBits))

/-- The position. -/
def qPos : Program (((ℕ × ℕ) × WCtx) × (ℕ × WalkStep)) ℕ PI natBitEncoding :=
  (projectFirst _ _).comp (projectSecond (prodBitEncoding NN wctxBits) _)

/-- The tag. -/
def qTag : Program (((ℕ × ℕ) × WCtx) × (ℕ × WalkStep)) ℕ PI natBitEncoding :=
  (projectFirst natBitEncoding natBitEncoding).comp ((projectSecond natBitEncoding stepCodeBits).comp
    (projectSecond (prodBitEncoding NN wctxBits) _))

/-- The vertex of the position. -/
def qVert : Program (((ℕ × ℕ) × WCtx) × (ℕ × WalkStep)) ℕ PI natBitEncoding :=
  (selectFramedListGetD natBitEncoding 0).comp (qPos.fanout ((projectSecond _ natsBits).comp qCtx))

/-- The vertex projection of the leg query. -/
@[simp] theorem qFst_run (u i : ℕ) (c : WCtx) (j : ℕ) (s : WalkStep) : qFst.run (((u, i), c), (j, s)) = u := rfl
/-- The leg projection of the leg query. -/
@[simp] theorem qSnd_run (u i : ℕ) (c : WCtx) (j : ℕ) (s : WalkStep) : qSnd.run (((u, i), c), (j, s)) = i := rfl
/-- The context projection of the leg query. -/
@[simp] theorem qCtx_run (u i : ℕ) (c : WCtx) (j : ℕ) (s : WalkStep) : qCtx.run (((u, i), c), (j, s)) = c := rfl
/-- The position projection of the leg query. -/
@[simp] theorem qPos_run (u i : ℕ) (c : WCtx) (j : ℕ) (s : WalkStep) : qPos.run (((u, i), c), (j, s)) = j := rfl
/-- The tag projection of the leg query. -/
@[simp] theorem qTag_run (u i : ℕ) (c : WCtx) (j : ℕ) (s : WalkStep) :
    qTag.run (((u, i), c), (j, s)) = s.1 := rfl
/-- The vertex of step `j` in the leg query. -/
@[simp] theorem qVert_run (u i : ℕ) (c : WCtx) (j : ℕ) (s : WalkStep) :
    qVert.run (((u, i), c), (j, s)) = c.2.getD j 0 := by
  simp [qVert, List.getD_eq_getElem?_getD]

end PairParts

/-- `legPos`. -/
def legPosProgram : Program ((ℕ × ℕ) × WCtx) ℕ (prodBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
    wctxBits) natBitEncoding :=
  findPosition (andBoolProgram.comp ((equal.comp (qVert.fanout qFst)).fanout
    (andBoolProgram.comp (((ofFiniteDomain boolBitEncoding boolBitEncoding (!·)).comp
      (equal.comp (qTag.fanout (constant _ natBitEncoding 1)))).fanout
      (equal.comp ((legIndexProgram.comp (qPos.fanout qCtx)).fanout qSnd))))))

/-- The leg position program computes the position of the `i`th leg of a vertex. -/
theorem legPosProgram_run (steps : List WalkStep) (u i : ℕ) :
    legPosProgram.run ((u, i), wctxOf steps) = legPos steps u i := by
  simp only [legPosProgram, findPosition_run]
  unfold legPos
  apply findIdx_congr_mem
  intro j hj
  have hj' : j ≤ steps.length := (List.mem_range.mp hj).le
  simp only [Program.comp_run, Program.fanout_run, andBoolProgram_run, equal_run, constant_run,
    qTag_run, qPos_run, qCtx_run, qFst_run, qSnd_run, qVert_run, ofFiniteDomain_run]
  rw [show (wctxOf steps).1 = steps from rfl, legIndexProgram_run steps j hj']
  simp [vertexAt, isLegAt, tagAt_eq, wctxOf]

/-! ## The pairing inside a vertex -/

section Sigma

abbrev CompilerWalkTables.KI := prodBitEncoding natBitEncoding wctxBits
open CompilerWalkTables
abbrev CompilerWalkTables.ON := optionBitEncoding natBitEncoding

/-- The position parameter. -/
def kPos : Program (ℕ × WCtx) ℕ KI natBitEncoding := projectFirst _ _
/-- The context. -/
def kCtx : Program (ℕ × WCtx) WCtx KI wctxBits := projectSecond _ _
/-- The vertex of the position. -/
def kVert : Program (ℕ × WCtx) ℕ KI natBitEncoding :=
  (selectFramedListGetD natBitEncoding 0).comp (kPos.fanout ((projectSecond _ natsBits).comp kCtx))
/-- The step of the position. -/
def kStep : Program (ℕ × WCtx) WalkStep KI stepCodeBits :=
  (selectFramedListGetD stepCodeBits (0, 0)).comp (kPos.fanout ((projectFirst _ natsBits).comp kCtx))

/-- The position projection of the step input. -/
@[simp] theorem kPos_run (k : ℕ) (c : WCtx) : kPos.run (k, c) = k := rfl
/-- The context projection of the step input. -/
@[simp] theorem kCtx_run (k : ℕ) (c : WCtx) : kCtx.run (k, c) = c := rfl
/-- The vertex of step `k` read from the context. -/
@[simp] theorem kVert_run (k : ℕ) (c : WCtx) : kVert.run (k, c) = c.2.getD k 0 := by
  simp [kVert, List.getD_eq_getElem?_getD]
/-- Step `k` read from the context. -/
@[simp] theorem kStep_run (k : ℕ) (c : WCtx) : kStep.run (k, c) = c.1.getD k (0, 0) := by
  simp [kStep, List.getD_eq_getElem?_getD]

/-- `sigmaPart`. -/
def sigmaPartProgram : Program (ℕ × WCtx) (Option ℕ) KI ON := by
  let u := kVert
  let tag := (projectFirst natBitEncoding natBitEncoding).comp kStep
  let lc := legCountProgram.comp (u.fanout kCtx)
  let i := legIndexProgram.comp (kPos.fanout kCtx)
  let lp := fun (x : Program (ℕ × WCtx) ℕ KI natBitEncoding) => legPosProgram.comp ((u.fanout x).fanout kCtx)
  let up := upOfProgram.comp (u.fanout kCtx)
  let none' := constant KI ON none
  let some' := fun (x : Program (ℕ × WCtx) ℕ KI natBitEncoding) => (optionSome natBitEncoding).comp x
  let sel := fun (b : Program (ℕ × WCtx) Bool KI boolBitEncoding) (x y : Program (ℕ × WCtx) (Option ℕ) KI ON) =>
    (selectByBool ON).comp (b.fanout (x.fanout y))
  let i1 := successor.comp i
  let im1 := subtract.comp (i.fanout (constant KI natBitEncoding 1))
  let odd := parity.comp i
  let even := (ofFiniteDomain boolBitEncoding boolBitEncoding (!·)).comp odd
  let nextOk := lessThan.comp (i1.fanout lc)
  let isUp := equal.comp (tag.fanout (constant KI natBitEncoding 1))
  let isRoot := equal.comp (u.fanout (constant KI natBitEncoding 0))
  let isZero := equal.comp (i.fanout (constant KI natBitEncoding 0))
  let upCase := sel (lessThan.comp ((constant KI natBitEncoding 0).fanout lc)) (some' (lp (constant KI natBitEncoding 0))) none'
  let rootCase := sel even (sel nextOk (some' (lp i1)) none') (some' (lp im1))
  let otherCase := sel isZero (some' up) (sel odd (sel nextOk (some' (lp i1)) none') (some' (lp im1)))
  exact sel isUp upCase (sel isRoot rootCase otherCase)

/-- The `σ` partner program computes the `σ` partner of step `k`. -/
theorem sigmaPartProgram_run (steps : List WalkStep) (k : ℕ) (hk : k ≤ steps.length) :
    sigmaPartProgram.run (k, wctxOf steps) = sigmaPart steps k := by
  have hc : (wctxOf steps).1 = steps := rfl
  simp only [sigmaPartProgram, Program.comp_run, Program.fanout_run, selectByBool_run, constant_run,
    kVert_run, kStep_run, kPos_run, kCtx_run, optionSome_run, equal_run, lessThan_run, successor_run,
    subtract_run, parity_run, ofFiniteDomain_run]
  rw [legIndexProgram_run steps k hk]
  simp only [hc, legCountProgram_run, legPosProgram_run, upOfProgram_run]
  unfold sigmaPart
  simp only [vertexAt, tagAt_eq, wctxOf]
  by_cases h1 : (steps.getD k (0, 0)).1 = 1
  · simp only [h1, ↓reduceIte]
    split_ifs <;> simp_all
  · simp only [h1, ↓reduceIte]
    split_ifs <;> simp_all

end Sigma

end SymPlGH.Evaluation.Ordinary.TypedRecord
