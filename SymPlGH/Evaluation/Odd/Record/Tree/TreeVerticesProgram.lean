module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeVerticesFold
public import SymPlGH.Evaluation.Odd.Record.PostfixLabelsProgram
public import SymPlGH.Complexity.Structured.OptionBindWithRetained
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FixedProgramList

/-!
# The vertices of a tree state as a program

See Section 15.

Every step of the stack reading `TreeFold.foldStep` is a structured program over framed lists:
the operations on coded vertices (`moveXBy`, `closeProgram`, `transportXProgram` with the twists
`twistProgram`, `readProgram`, `freshXProgram`), the step of a composition (`stepVertsProgram`, which
tests the table of the coupons with empty input), the descriptors (`tensorDescProgram`,
`leafDescProgram`) and the token step (`foldStepProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace TreeFold

open SymPlGH.Complexity SymPlGH.Complexity.Structured

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding
local notation "PB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "OB" => optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "OL" => listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))
local notation "VB" => prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))))

/-- Map every output of a coded vertex by a client on present outputs with a retained context. -/
def mapOutputs {Ctx : Type} {CE : BitEncoding Ctx}
    (client : Program ((ℕ × List ℕ) × Ctx) (Option (ℕ × List ℕ)) (prodBitEncoding PB CE) OB) :
    Program (VCode × Ctx) VCode (prodBitEncoding VB CE) VB := by
  let I := prodBitEncoding VB CE
  let x : Program (VCode × Ctx) VCode I VB := projectFirst VB CE
  let k := (projectFirst NB (prodBitEncoding NL OL)).comp x
  let labs := (projectFirst NL OL).comp ((projectSecond NB (prodBitEncoding NL OL)).comp x)
  let outs := (projectSecond NL OL).comp ((projectSecond NB (prodBitEncoding NL OL)).comp x)
  let ctx : Program (VCode × Ctx) Ctx I CE := projectSecond VB CE
  exact k.fanout (labs.fanout ((mapFramedList (bindOptionWithRetained client (0, []))).comp
    ((attachRetainedToFramedList OB CE).comp (outs.fanout ctx))))

/-- Running `mapOutputs` maps the client over the outputs. -/
theorem mapOutputs_run {Ctx : Type} {CE : BitEncoding Ctx}
    (client : Program ((ℕ × List ℕ) × Ctx) (Option (ℕ × List ℕ)) (prodBitEncoding PB CE) OB)
    (x : VCode) (c : Ctx) :
    (mapOutputs client).run (x, c) =
      (x.1, (x.2.1, x.2.2.map fun o => o.bind fun y => client.run (y, c))) := by
  simp (config := { zetaDelta := true }) only [mapOutputs, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map,
    Function.comp_def, bindOptionWithRetained_run]

/-- A client that maps present outputs. -/
def someOf {Ctx : Type} {CE : BitEncoding Ctx} (f : Program ((ℕ × List ℕ) × Ctx) (ℕ × List ℕ) (prodBitEncoding PB CE) PB) :
    Program ((ℕ × List ℕ) × Ctx) (Option (ℕ × List ℕ)) (prodBitEncoding PB CE) OB :=
  (optionSome PB).comp f

/-- Running `someOf` wraps the result. -/
@[simp] theorem someOf_run {Ctx : Type} {CE : BitEncoding Ctx}
    (f : Program ((ℕ × List ℕ) × Ctx) (ℕ × List ℕ) (prodBitEncoding PB CE) PB) (y : ℕ × List ℕ) (c : Ctx) :
    (someOf f).run (y, c) = some (f.run (y, c)) := by
  simp [someOf]

local notation "NN" => prodBitEncoding natBitEncoding natBitEncoding

/-- `(y, p) ↦ none` at `p`, `some y` elsewhere. -/
def closeOut : Program ((ℕ × List ℕ) × ℕ) (Option (ℕ × List ℕ)) (prodBitEncoding PB NB) OB :=
  (selectByBool OB).comp ((equal.comp (((projectFirst NB NL).comp (projectFirst PB NB)).fanout
    (projectSecond PB NB))).fanout ((constant _ OB none).fanout ((optionSome PB).comp (projectFirst PB NB))))

/-- Running `closeOut` drops the output at `p`. -/
@[simp] theorem closeOut_run (y : ℕ × List ℕ) (p : ℕ) :
    closeOut.run (y, p) = if y.1 = p then none else some y := by
  simp [closeOut, equal_run]

/-- **Close the output at a position.** -/
def closeProgram : Program (VCode × ℕ) VCode (prodBitEncoding VB NB) VB := mapOutputs closeOut

/-- Running `closeProgram` closes a position. -/
theorem closeProgram_run (x : VCode) (p : ℕ) : closeProgram.run (x, p) = closeC p x := by
  rw [closeProgram, mapOutputs_run]
  simp only [closeOut_run, closeC]

/-- `(y, (p, i)) ↦` the slot `i` appended at `p`. -/
def readOut : Program ((ℕ × List ℕ) × (ℕ × ℕ)) (ℕ × List ℕ) (prodBitEncoding PB NN) PB := by
  let I := prodBitEncoding PB NN
  let y : Program ((ℕ × List ℕ) × (ℕ × ℕ)) (ℕ × List ℕ) I PB := projectFirst PB NN
  let q := (projectFirst NB NL).comp y
  let rs := (projectSecond NB NL).comp y
  let p : Program ((ℕ × List ℕ) × (ℕ × ℕ)) ℕ I NB := (projectFirst NB NB).comp (projectSecond PB NN)
  let i : Program ((ℕ × List ℕ) × (ℕ × ℕ)) ℕ I NB := (projectSecond NB NB).comp (projectSecond PB NN)
  let appended := q.fanout ((appendFramedList NB).comp (rs.fanout ((singletonFramedList NB).comp i)))
  exact (selectByBool PB).comp ((equal.comp (q.fanout p)).fanout (appended.fanout y))

/-- Running `readOut` appends the reader at `p`. -/
@[simp] theorem readOut_run (y : ℕ × List ℕ) (p i : ℕ) :
    readOut.run (y, (p, i)) = if y.1 = p then (y.1, y.2 ++ [i]) else y := by
  simp (config := { zetaDelta := true }) [readOut, equal_run, appendFramedList_run, singletonFramedList_run]

/-- **Record a reader slot.** -/
def readProgram : Program (VCode × (ℕ × ℕ)) VCode (prodBitEncoding VB NN) VB := mapOutputs (someOf readOut)

/-- Running `readProgram` reads at a position. -/
theorem readProgram_run (x : VCode) (p i : ℕ) : readProgram.run (x, (p, i)) = readC p i x := by
  first | rw [readProgram, mapOutputs_run] | (rw [readProgram]; dsimp only; rw [mapOutputs_run])
  simp only [someOf_run, readOut_run, readC]
  congr 3
  funext o
  cases o <;> rfl

local notation "KE" => prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)

variable (T : FoldTables)

/-- The entry of the output table at a coupon code. -/
def lettersProgram : Program ℕ (List ℕ) NB NL :=
  (selectFramedListGetD NL []).comp ((Program.identity NB).fanout (constant NB (listBitEncoding NL) T.outTable))

/-- Running `lettersProgram` gives the output letters. -/
@[simp] theorem lettersProgram_run (k : ℕ) : (lettersProgram T).run k = T.outLetters k := by
  simp [lettersProgram, selectFramedListGetD_run, FoldTables.outLetters, List.getD_eq_getElem?_getD]

/-- Looking up a key in a table built from the keys reads `f` there, else the default. -/
theorem lookup_table {α β : Type} [BEq α] [LawfulBEq α] (keys : List α) (f : α → β) (d : β) (k : α) :
    (keys.map f)[keys.idxOf k]?.getD d = if k ∈ keys then f k else d := by
  split_ifs with h
  · have hl := List.idxOf_lt_length_of_mem h
    rw [List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some, List.getElem_idxOf]
  · rw [List.idxOf_eq_length h, List.getElem?_eq_none (by simp)]
    rfl

/-- `(i, (c, a)) ↦` the slot action of the label code `c` on the slot `i` of the letter `a`. -/
def actProgram : Program (ℕ × (ℕ × ℕ)) ℕ KE NB := by
  let key : Program (ℕ × (ℕ × ℕ)) (ℕ × (ℕ × ℕ)) KE KE :=
    ((projectFirst NB NB).comp (projectSecond NB NN)).fanout
      (((projectSecond NB NB).comp (projectSecond NB NN)).fanout (projectFirst NB NN))
  let mem := lessThan.comp (((firstIndexFramedList KE).comp (key.fanout (constant KE (listBitEncoding KE) T.actKeys))).fanout
    (constant KE NB T.actKeys.length))
  let val := (fixedFiniteValueTableProgram KE NB T.actKeys T.actVal 0).comp key
  exact (selectByBool NB).comp (mem.fanout (val.fanout (projectFirst NB NN)))

/-- Running `actProgram` computes the action. -/
theorem actProgram_run (i c a : ℕ) : (actProgram T).run (i, (c, a)) = T.actNat c a i := by
  simp (config := { zetaDelta := true }) only [actProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, constant_run, firstIndexFramedList_run, lessThan_run,
    fixedFiniteValueTableProgram_run, selectByBool_run, lookup_table, FoldTables.actNat]
  by_cases h : (c, (a, i)) ∈ T.actKeys
  · simp [h, List.idxOf_lt_length_of_mem h]
  · simp [h]

local notation "TC" => prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding
  (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))

/-- `(y, (j, (L, (c, letters))))` ↦ the slots of `y` transported when `y.1 < L` and `j` is an output. -/
def transOut : Program ((ℕ × List ℕ) × (ℕ × (ℕ × (ℕ × List ℕ)))) (ℕ × List ℕ) (prodBitEncoding PB TC) PB := by
  let I := prodBitEncoding PB TC
  let y : Program ((ℕ × List ℕ) × (ℕ × (ℕ × (ℕ × List ℕ)))) (ℕ × List ℕ) I PB := projectFirst PB TC
  let q := (projectFirst NB NL).comp y
  let rs := (projectSecond NB NL).comp y
  let ctx : Program ((ℕ × List ℕ) × (ℕ × (ℕ × (ℕ × List ℕ)))) (ℕ × (ℕ × (ℕ × List ℕ))) I TC :=
    projectSecond PB TC
  let j := (projectFirst NB _).comp ctx
  let L := (projectFirst NB _).comp ((projectSecond NB _).comp ctx)
  let c := (projectFirst NB NL).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ctx))
  let letters := (projectSecond NB NL).comp ((projectSecond NB _).comp ((projectSecond NB _).comp ctx))
  let a := (selectFramedListGetD NB 0).comp (j.fanout letters)
  let cond := andBoolProgram.comp ((lessThan.comp (q.fanout L)).fanout
    (lessThan.comp (j.fanout ((lengthFramedList NB).comp letters))))
  let slots := (mapFramedList (actProgram T)).comp ((attachRetainedToFramedList NB NN).comp (rs.fanout (c.fanout a)))
  exact (selectByBool PB).comp (cond.fanout ((q.fanout slots).fanout y))

/-- Running `transOut` transports an output. -/
theorem transOut_run (y : ℕ × List ℕ) (j L c : ℕ) (letters : List ℕ) :
    (transOut T).run (y, (j, (L, (c, letters)))) =
      if y.1 < L ∧ j < letters.length then (y.1, y.2.map (T.actNat c (letters.getD j 0))) else y := by
  simp (config := { zetaDelta := true }) only [transOut, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, selectFramedListGetD_run, lessThan_run, lengthFramedList_run,
    andBoolProgram_run, attachRetainedToFramedList_run, mapFramedList_run, List.map_map, selectByBool_run,
    Bool.and_eq_true, decide_eq_true_eq]
  split_ifs
  · congr 1
    refine List.map_congr_left fun i _ => ?_
    simp [actProgram_run, List.getD_eq_getElem?_getD]
  · rfl

/-- **Transport the slots of a coded vertex** before `L` by the label code `c`. -/
def transportProgram : Program (VCode × (ℕ × ℕ)) VCode (prodBitEncoding VB NN) VB := by
  let I := prodBitEncoding VB NN
  let x : Program (VCode × (ℕ × ℕ)) VCode I VB := projectFirst VB NN
  let k := (projectFirst NB (prodBitEncoding NL OL)).comp x
  let labs := (projectFirst NL OL).comp ((projectSecond NB (prodBitEncoding NL OL)).comp x)
  let outs := (projectSecond NL OL).comp ((projectSecond NB (prodBitEncoding NL OL)).comp x)
  let L : Program (VCode × (ℕ × ℕ)) ℕ I NB := (projectFirst NB NB).comp (projectSecond VB NN)
  let c : Program (VCode × (ℕ × ℕ)) ℕ I NB := (projectSecond NB NB).comp (projectSecond VB NN)
  let letters := (lettersProgram T).comp k
  let rest := L.fanout (c.fanout letters)
  let entry : Program ((ℕ × Option (ℕ × List ℕ)) × (ℕ × (ℕ × List ℕ))) (Option (ℕ × List ℕ))
      (prodBitEncoding (prodBitEncoding NB OB) (prodBitEncoding NB (prodBitEncoding NB NL))) OB :=
    (bindOptionWithRetained (someOf (transOut T)) (0, [])).comp
      (((projectSecond NB OB).comp (projectFirst _ _)).fanout
        (((projectFirst NB OB).comp (projectFirst _ _)).fanout (projectSecond _ _)))
  exact k.fanout (labs.fanout ((mapFramedList entry).comp
    ((attachRetainedToFramedList (prodBitEncoding NB OB) _).comp
      (((enumerateFramedList OB).comp outs).fanout rest))))

/-- Matching on a list read is reading with a default. -/
theorem match_getElem? {α β : Type} (l : List α) (j : ℕ) (A : α → β) (y : β) [Inhabited α] (d : α) :
    (match l[j]? with
      | some a => A a
      | none => y) = if j < l.length then A (l.getD j d) else y := by
  split_ifs with h
  · rw [List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]
  · rw [List.getElem?_eq_none (by omega)]

/-- Running `transportProgram` transports a vertex. -/
theorem transportProgram_run (x : VCode) (L c : ℕ) :
    (transportProgram T).run (x, (L, c)) = transportC T L c x := by
  simp (config := { zetaDelta := true }) only [transportProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, lettersProgram_run, enumerateFramedList_run,
    attachRetainedToFramedList_run, mapFramedList_run, List.map_map]
  unfold transportC
  congr 2
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_mapIdx, Function.comp_apply, Program.comp_run,
      Program.fanout_run, projectFirst_run, projectSecond_run, bindOptionWithRetained_run, someOf_run]
    have hjx : j < x.2.2.length := by simpa using h1
    cases hx : x.2.2[j]'hjx with
    | none => simp
    | some y =>
      simp only [Option.bind_some, Option.map_some, transOut_run]
      by_cases hy : y.1 < L
      · by_cases hj : j < (T.outLetters x.1).length
        · simp [hy, hj]
        · simp [hy, hj]
      · simp [hy]

local notation "VL" => listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
local notation "DB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)

/-- `(j, p) ↦ some (p + j, [])`. -/
def freshOut : Program (ℕ × ℕ) (Option (ℕ × List ℕ)) NN OB :=
  (optionSome PB).comp ((add.comp ((projectSecond NB NB).fanout (projectFirst NB NB))).fanout
    (constant NN NL []))

/-- Running `freshOut` gives a fresh output. -/
@[simp] theorem freshOut_run (j p : ℕ) : freshOut.run (j, p) = some (p + j, []) := by
  simp [freshOut, add_run]

/-- **A fresh vertex** of the coupon code `k` with labels, at position `p`. -/
def freshProgram : Program (ℕ × (List ℕ × ℕ)) VCode (prodBitEncoding NB (prodBitEncoding NL NB)) VB := by
  let I := prodBitEncoding NB (prodBitEncoding NL NB)
  let k : Program (ℕ × (List ℕ × ℕ)) ℕ I NB := projectFirst NB _
  let labs : Program (ℕ × (List ℕ × ℕ)) (List ℕ) I NL := (projectFirst NL NB).comp (projectSecond NB _)
  let p : Program (ℕ × (List ℕ × ℕ)) ℕ I NB := (projectSecond NL NB).comp (projectSecond NB _)
  let letters := (lettersProgram T).comp k
  let idx := (framedPrefixRange NB).comp (((lengthFramedList NB).comp letters).fanout letters)
  exact k.fanout (labs.fanout ((mapFramedList freshOut).comp ((attachRetainedToFramedList NB NB).comp
    (idx.fanout p))))

/-- Running `freshProgram` builds a fresh vertex. -/
theorem freshProgram_run (k : ℕ) (labs : List ℕ) (p : ℕ) :
    (freshProgram T).run (k, (labs, p)) = freshC k labs p (T.outLetters k).length := by
  simp (config := { zetaDelta := true }) only [freshProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, lettersProgram_run, lengthFramedList_run, framedPrefixRange_run,
    attachRetainedToFramedList_run, mapFramedList_run, List.map_map, min_self, freshC]
  congr 3

/-- The entry of a descriptor list at a fixed index. -/
def dAt {I : Type} {IE : BitEncoding I} (i : ℕ) (d : Program I (List ℕ) IE NL) : Program I ℕ IE NB :=
  (selectFramedListGetD NB 0).comp ((constant IE NB i).fanout d)

/-- Running `dAt` reads a description entry. -/
@[simp] theorem dAt_run {I : Type} {IE : BitEncoding I} (i : ℕ) (d : Program I (List ℕ) IE NL) (x : I) :
    (dAt i d).run x = (d.run x).getD i 0 := by
  simp [dAt, selectFramedListGetD_run, List.getD_eq_getElem?_getD]

local notation "TDI" => prodBitEncoding natBitEncoding (prodBitEncoding
  (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
  (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))

/-- **The descriptor of a tensor product** as a program. -/
def tensorDescProgram : Program (ℕ × (Desc × Desc)) Desc TDI DB := by
  let c : Program (ℕ × (Desc × Desc)) ℕ TDI NB := projectFirst NB _
  let df : Program (ℕ × (Desc × Desc)) Desc TDI DB := (projectFirst DB DB).comp (projectSecond NB _)
  let dg : Program (ℕ × (Desc × Desc)) Desc TDI DB := (projectSecond DB DB).comp (projectSecond NB _)
  let tf := (projectFirst NB NL).comp df
  let tg := (projectFirst NB NL).comp dg
  let lf := (projectSecond NB NL).comp df
  let lg := (projectSecond NB NL).comp dg
  let isP := fun (t : Program (ℕ × (Desc × Desc)) ℕ TDI NB) (v : ℕ) => equal.comp (t.fanout (constant TDI NB v))
  let both := fun (a b : ℕ) => andBoolProgram.comp ((isP tf a).fanout (isP tg b))
  let mk := fun (tag : ℕ) (xs : List (Program (ℕ × (Desc × Desc)) ℕ TDI NB)) =>
    (constant TDI NB tag).fanout (listFixedPrograms TDI NB xs)
  let r5 := mk 5 [dAt 0 lf, dAt 0 lg, c, dAt 1 lf, dAt 1 lg]
  let r6 := mk 6 [dAt 0 lf, dAt 0 lg]
  let r7 := mk 7 [dAt 0 lf, dAt 1 lf, c, dAt 2 lf, dAt 3 lf, dAt 4 lf, dAt 1 lg]
  let r8 := mk 8 [dAt 0 lf, dAt 1 lf]
  let r4 := mk 4 []
  let sel := selectByBool DB
  exact sel.comp ((both 1 0).fanout (r5.fanout (sel.comp ((both 1 2).fanout (r6.fanout
    (sel.comp ((both 5 1).fanout (r7.fanout (sel.comp ((both 6 1).fanout (r8.fanout r4)))))))))))

/-- Running `tensorDescProgram` computes the tensor description. -/
theorem tensorDescProgram_run (c : ℕ) (df dg : Desc) :
    tensorDescProgram.run (c, (df, dg)) = tensorDesc c df dg := by
  simp (config := { zetaDelta := true }) only [tensorDescProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, dAt_run, constant_run, listFixedPrograms_run, List.map_cons,
    List.map_nil, equal_run, andBoolProgram_run, selectByBool_run, tensorDesc, Bool.and_eq_true,
    decide_eq_true_eq]

local notation "TLB" => prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
  (listBitEncoding natBitEncoding)

/-- **The descriptor of a leaf token** as a program. -/
def leafDescProgram : Program (ExprToken × List ℕ) Desc TLB DB := by
  let tok : Program (ExprToken × List ℕ) ExprToken TLB PB := projectFirst PB NL
  let labs : Program (ExprToken × List ℕ) (List ℕ) TLB NL := projectSecond PB NL
  let tag := (projectFirst NB NL).comp tok
  let pl := (projectSecond NB NL).comp tok
  let is := fun v : ℕ => equal.comp (tag.fanout (constant TLB NB v))
  let mk := fun (t : ℕ) (xs : List (Program (ExprToken × List ℕ) ℕ TLB NB)) =>
    (constant TLB NB t).fanout (listFixedPrograms TLB NB xs)
  let r0 := mk 0 [dAt 0 pl, dAt 0 labs]
  let r1 := mk 1 [(lengthFramedList NB).comp pl, dAt 0 labs]
  let r2 := mk 2 [dAt 1 labs]
  let r9 := mk 9 []
  let sel := selectByBool DB
  exact sel.comp ((is 0).fanout (r0.fanout (sel.comp ((is 1).fanout (r1.fanout
    (sel.comp ((is 2).fanout (r2.fanout r9))))))))

/-- Running `leafDescProgram` computes the leaf description. -/
theorem leafDescProgram_run (tok : ExprToken) (labs : List ℕ) :
    leafDescProgram.run (tok, labs) = leafDesc tok labs := by
  simp (config := { zetaDelta := true }) only [leafDescProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, dAt_run, constant_run, listFixedPrograms_run, List.map_cons,
    List.map_nil, equal_run, lengthFramedList_run, selectByBool_run, leafDesc, decide_eq_true_eq]

/-! ## Coded vertices with grow positions and twists -/

local notation "ON" => optionBitEncoding natBitEncoding
local notation "NLL" => listBitEncoding (listBitEncoding natBitEncoding)
local notation "GB" => prodBitEncoding (optionBitEncoding natBitEncoding)
  (listBitEncoding (listBitEncoding natBitEncoding))
local notation "XB" => prodBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
  (prodBitEncoding (optionBitEncoding natBitEncoding) (listBitEncoding (listBitEncoding natBitEncoding)))
local notation "XL" => listBitEncoding (prodBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
  (prodBitEncoding (optionBitEncoding natBitEncoding) (listBitEncoding (listBitEncoding natBitEncoding))))

/-- `(y, c) ↦ (f (y.1, c), y.2)`. -/
def posBy {Ctx : Type} {CE : BitEncoding Ctx} (f : Program (ℕ × Ctx) ℕ (prodBitEncoding NB CE) NB) :
    Program ((ℕ × List ℕ) × Ctx) (ℕ × List ℕ) (prodBitEncoding PB CE) PB :=
  (f.comp (((projectFirst NB NL).comp (projectFirst PB CE)).fanout (projectSecond PB CE))).fanout
    ((projectSecond NB NL).comp (projectFirst PB CE))

/-- Running `posBy` maps the position. -/
@[simp] theorem posBy_run {Ctx : Type} {CE : BitEncoding Ctx}
    (f : Program (ℕ × Ctx) ℕ (prodBitEncoding NB CE) NB) (y : ℕ × List ℕ) (c : Ctx) :
    (posBy f).run (y, c) = (f.run (y.1, c), y.2) := by
  simp [posBy]

/-- `(g, c) ↦ g.map (f (·, c))`. -/
def optBy {Ctx : Type} {CE : BitEncoding Ctx} (f : Program (ℕ × Ctx) ℕ (prodBitEncoding NB CE) NB) :
    Program (Option ℕ × Ctx) (Option ℕ) (prodBitEncoding ON CE) ON :=
  bindOptionWithRetained ((optionSome NB).comp f) 0

/-- Running `optBy` maps the option. -/
@[simp] theorem optBy_run {Ctx : Type} {CE : BitEncoding Ctx}
    (f : Program (ℕ × Ctx) ℕ (prodBitEncoding NB CE) NB) (g : Option ℕ) (c : Ctx) :
    (optBy f).run (g, c) = g.map fun q => f.run (q, c) := by
  cases g <;> simp [optBy]

/-- **Move the positions and the grow position of a coded vertex** by a position map with a
retained context. -/
def moveXBy {Ctx : Type} {CE : BitEncoding Ctx} (f : Program (ℕ × Ctx) ℕ (prodBitEncoding NB CE) NB) :
    Program (XCode × Ctx) XCode (prodBitEncoding XB CE) XB :=
  let x : Program (XCode × Ctx) XCode (prodBitEncoding XB CE) XB := projectFirst XB CE
  let ctx : Program (XCode × Ctx) Ctx (prodBitEncoding XB CE) CE := projectSecond XB CE
  let core := (mapOutputs (someOf (posBy f))).comp (((projectFirst VB GB).comp x).fanout ctx)
  let g := (optBy f).comp (((projectFirst ON NLL).comp ((projectSecond VB GB).comp x)).fanout ctx)
  let tws := (projectSecond ON NLL).comp ((projectSecond VB GB).comp x)
  core.fanout (g.fanout tws)

/-- Running `moveXBy` moves the positions. -/
theorem moveXBy_run {Ctx : Type} {CE : BitEncoding Ctx}
    (f : Program (ℕ × Ctx) ℕ (prodBitEncoding NB CE) NB) (x : XCode) (c : Ctx) :
    (moveXBy f).run (x, c) = moveX (fun q => f.run (q, c)) x := by
  simp (config := { zetaDelta := true }) only [moveXBy, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, mapOutputs_run, optBy_run, moveX, moveC]
  congr 3
  refine List.map_congr_left fun o _ => ?_
  cases o <;> simp

/-- Apply a program on the coded vertex without its grow position and twists. -/
def liftX {Ctx : Type} {CE : BitEncoding Ctx} (p : Program (VCode × Ctx) VCode (prodBitEncoding VB CE) VB) :
    Program (XCode × Ctx) XCode (prodBitEncoding XB CE) XB :=
  (p.comp (((projectFirst VB GB).comp (projectFirst XB CE)).fanout (projectSecond XB CE))).fanout
    ((projectSecond VB GB).comp (projectFirst XB CE))

/-- Running `liftX` maps the first component. -/
@[simp] theorem liftX_run {Ctx : Type} {CE : BitEncoding Ctx}
    (p : Program (VCode × Ctx) VCode (prodBitEncoding VB CE) VB) (x : XCode) (c : Ctx) :
    (liftX p).run (x, c) = (p.run (x.1, c), x.2) := by
  simp [liftX]

/-- `(q, (l, m)) ↦ if l ≤ q then q + m else q`. -/
def insertPos : Program (ℕ × (ℕ × ℕ)) ℕ (prodBitEncoding NB NN) NB := by
  let I := prodBitEncoding NB NN
  let q : Program (ℕ × (ℕ × ℕ)) ℕ I NB := projectFirst NB NN
  let l : Program (ℕ × (ℕ × ℕ)) ℕ I NB := (projectFirst NB NB).comp (projectSecond NB NN)
  let m : Program (ℕ × (ℕ × ℕ)) ℕ I NB := (projectSecond NB NB).comp (projectSecond NB NN)
  exact (selectByBool NB).comp ((lessThan.comp (q.fanout l)).fanout (q.fanout (add.comp (q.fanout m))))

/-- Running `insertPos` shifts positions at or after `l`. -/
@[simp] theorem insertPos_run (q l m : ℕ) :
    insertPos.run (q, (l, m)) = if l ≤ q then q + m else q := by
  simp (config := { zetaDelta := true }) only [insertPos, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, lessThan_run, add_run, selectByBool_run]
  by_cases h : q < l
  · simp [h, show ¬ l ≤ q by omega]
  · simp [h, show l ≤ q by omega]

/-- `(q, (l, m)) ↦ if l < q then q + m - 1 else q`. -/
def growPos : Program (ℕ × (ℕ × ℕ)) ℕ (prodBitEncoding NB NN) NB := by
  let I := prodBitEncoding NB NN
  let q : Program (ℕ × (ℕ × ℕ)) ℕ I NB := projectFirst NB NN
  let l : Program (ℕ × (ℕ × ℕ)) ℕ I NB := (projectFirst NB NB).comp (projectSecond NB NN)
  let m : Program (ℕ × (ℕ × ℕ)) ℕ I NB := (projectSecond NB NB).comp (projectSecond NB NN)
  let moved := subtract.comp ((add.comp (q.fanout m)).fanout (constant I NB 1))
  exact (selectByBool NB).comp ((lessThan.comp (l.fanout q)).fanout (moved.fanout q))

/-- Running `growPos` shifts positions after `l`. -/
@[simp] theorem growPos_run (q l m : ℕ) :
    growPos.run (q, (l, m)) = if l < q then q + m - 1 else q := by
  simp (config := { zetaDelta := true }) [growPos, add_run, subtract_run, lessThan_run]

/-- `((j, tw), (outs, (L, c)))` ↦ `tw ++ [c]` when the output `j` lies before `L`, else `tw`. -/
def twistOut : Program ((ℕ × List ℕ) × (List (Option (ℕ × List ℕ)) × (ℕ × ℕ))) (List ℕ)
    (prodBitEncoding PB (prodBitEncoding OL NN)) NL := by
  let I := prodBitEncoding PB (prodBitEncoding OL NN)
  let j : Program ((ℕ × List ℕ) × (List (Option (ℕ × List ℕ)) × (ℕ × ℕ))) ℕ I NB :=
    (projectFirst NB NL).comp (projectFirst PB _)
  let tw : Program ((ℕ × List ℕ) × (List (Option (ℕ × List ℕ)) × (ℕ × ℕ))) (List ℕ) I NL :=
    (projectSecond NB NL).comp (projectFirst PB _)
  let outs := (projectFirst OL NN).comp (projectSecond PB _)
  let L := (projectFirst NB NB).comp ((projectSecond OL NN).comp (projectSecond PB _))
  let c := (projectSecond NB NB).comp ((projectSecond OL NN).comp (projectSecond PB _))
  let o := (selectFramedListGetD OB none).comp (j.fanout outs)
  let before : Program ((ℕ × List ℕ) × ℕ) (Option Bool) (prodBitEncoding PB NB) (optionBitEncoding BB) :=
    (optionSome BB).comp (lessThan.comp (((projectFirst NB NL).comp (projectFirst PB NB)).fanout
      (projectSecond PB NB)))
  let cond := (optionGetD BB false).comp ((bindOptionWithRetained before (0, [])).comp (o.fanout L))
  let appended := (appendFramedList NB).comp (tw.fanout ((singletonFramedList NB).comp c))
  exact (selectByBool NL).comp (cond.fanout (appended.fanout tw))

/-- Running `twistOut` appends the twist to outputs before `L`. -/
theorem twistOut_run (j : ℕ) (tw : List ℕ) (outs : List (Option (ℕ × List ℕ))) (L c : ℕ) :
    twistOut.run ((j, tw), (outs, (L, c))) =
      if ((outs.getD j none).map fun y => decide (y.1 < L)).getD false then tw ++ [c] else tw := by
  simp (config := { zetaDelta := true }) only [twistOut, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, selectFramedListGetD_run, bindOptionWithRetained_run,
    optionGetD_run, appendFramedList_run, singletonFramedList_run, selectByBool_run,
    List.getD_eq_getElem?_getD]
  cases (outs[j]?.getD none) <;> simp [lessThan_run]

/-- **The twists of a coded vertex** past a coupon at `L` with label code `c`. -/
def twistProgram : Program (List (Option (ℕ × List ℕ)) × (List (List ℕ) × (ℕ × ℕ))) (List (List ℕ))
    (prodBitEncoding OL (prodBitEncoding NLL NN)) NLL := by
  let I := prodBitEncoding OL (prodBitEncoding NLL NN)
  let outs : Program (List (Option (ℕ × List ℕ)) × (List (List ℕ) × (ℕ × ℕ))) (List (Option (ℕ × List ℕ)))
    I OL := projectFirst OL _
  let tws := (projectFirst NLL NN).comp (projectSecond OL _)
  let Lc := (projectSecond NLL NN).comp (projectSecond OL _)
  exact (mapFramedList twistOut).comp ((attachRetainedToFramedList PB (prodBitEncoding OL NN)).comp
    (((enumerateFramedList NL).comp tws).fanout (outs.fanout Lc)))

/-- Running `twistProgram` computes the twists. -/
theorem twistProgram_run (outs : List (Option (ℕ × List ℕ))) (tws : List (List ℕ)) (L c : ℕ) :
    twistProgram.run (outs, (tws, (L, c))) = twistC L c outs tws := by
  simp (config := { zetaDelta := true }) only [twistProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, enumerateFramedList_run, attachRetainedToFramedList_run,
    mapFramedList_run, List.map_map]
  unfold twistC
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp [twistOut_run]

variable (X : XTables)

/-- **Transport a coded vertex** past a coupon at `L` with label code `c`. -/
def transportXProgram : Program (XCode × (ℕ × ℕ)) XCode (prodBitEncoding XB NN) XB := by
  let I := prodBitEncoding XB NN
  let x : Program (XCode × (ℕ × ℕ)) XCode I XB := projectFirst XB NN
  let Lc : Program (XCode × (ℕ × ℕ)) (ℕ × ℕ) I NN := projectSecond XB NN
  let core := (projectFirst VB GB).comp x
  let core' := (transportProgram X.toFoldTables).comp (core.fanout Lc)
  let outs := (projectSecond NL OL).comp ((projectSecond NB (prodBitEncoding NL OL)).comp core)
  let g := (projectFirst ON NLL).comp ((projectSecond VB GB).comp x)
  let tws := (projectSecond ON NLL).comp ((projectSecond VB GB).comp x)
  exact core'.fanout (g.fanout (twistProgram.comp (outs.fanout (tws.fanout Lc))))

/-- Running `transportXProgram` transports an extended vertex. -/
theorem transportXProgram_run (x : XCode) (L c : ℕ) :
    (transportXProgram X).run (x, (L, c)) = transportX X L c x := by
  simp (config := { zetaDelta := true }) only [transportXProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, transportProgram_run, twistProgram_run, transportX]

/-- **A fresh coded vertex** of the coupon code `k` with labels at position `p` with grow position
`g`. -/
def freshXProgram : Program (ℕ × (List ℕ × (ℕ × Option ℕ))) XCode
    (prodBitEncoding NB (prodBitEncoding NL (prodBitEncoding NB ON))) XB := by
  let I := prodBitEncoding NB (prodBitEncoding NL (prodBitEncoding NB ON))
  let k : Program (ℕ × (List ℕ × (ℕ × Option ℕ))) ℕ I NB := projectFirst NB _
  let labs : Program (ℕ × (List ℕ × (ℕ × Option ℕ))) (List ℕ) I NL := (projectFirst NL _).comp (projectSecond NB _)
  let p : Program (ℕ × (List ℕ × (ℕ × Option ℕ))) ℕ I NB :=
    (projectFirst NB ON).comp ((projectSecond NL _).comp (projectSecond NB _))
  let g : Program (ℕ × (List ℕ × (ℕ × Option ℕ))) (Option ℕ) I ON :=
    (projectSecond NB ON).comp ((projectSecond NL _).comp (projectSecond NB _))
  let letters := (lettersProgram X.toFoldTables).comp k
  let idx := (framedPrefixRange NB).comp (((lengthFramedList NB).comp letters).fanout letters)
  let reps := (mapFramedList (constant NB NL [])).comp idx
  exact ((freshProgram X.toFoldTables).comp (k.fanout (labs.fanout p))).fanout (g.fanout reps)

/-- Running `freshXProgram` builds a fresh extended vertex. -/
theorem freshXProgram_run (k : ℕ) (labs : List ℕ) (p : ℕ) (g : Option ℕ) :
    (freshXProgram X).run (k, (labs, (p, g))) = freshX k labs p (X.outLetters k).length g := by
  simp (config := { zetaDelta := true }) only [freshXProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, lettersProgram_run, lengthFramedList_run, framedPrefixRange_run,
    mapFramedList_run, freshProgram_run, min_self, freshX]
  congr 2
  apply List.ext_getElem <;> simp [constant_run]

/-- `(x, (l, (m, c)))` ↦ the vertex `x` past the coupon with empty input inserted at `l`. -/
def insertVertex : Program (XCode × (ℕ × (ℕ × ℕ))) XCode (prodBitEncoding XB (prodBitEncoding NB NN)) XB := by
  let I := prodBitEncoding XB (prodBitEncoding NB NN)
  let x : Program (XCode × (ℕ × (ℕ × ℕ))) XCode I XB := projectFirst XB _
  let l : Program (XCode × (ℕ × (ℕ × ℕ))) ℕ I NB := (projectFirst NB NN).comp (projectSecond XB _)
  let m : Program (XCode × (ℕ × (ℕ × ℕ))) ℕ I NB :=
    (projectFirst NB NB).comp ((projectSecond NB NN).comp (projectSecond XB _))
  let c : Program (XCode × (ℕ × (ℕ × ℕ))) ℕ I NB :=
    (projectSecond NB NB).comp ((projectSecond NB NN).comp (projectSecond XB _))
  let tr := (transportXProgram X).comp (x.fanout (l.fanout c))
  exact (moveXBy insertPos).comp (tr.fanout (l.fanout m))

/-- Running `insertVertex` transports and shifts. -/
theorem insertVertex_run (x : XCode) (l m c : ℕ) :
    (insertVertex X).run (x, (l, (m, c))) =
      moveX (fun q => if l ≤ q then q + m else q) (transportX X l c x) := by
  simp (config := { zetaDelta := true }) only [insertVertex, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, transportXProgram_run, moveXBy_run, insertPos_run]

/-- `(x, (l, (m, c)))` ↦ the vertex `x` past the coupon attached at the letter at `l`. -/
def growVertex : Program (XCode × (ℕ × (ℕ × ℕ))) XCode (prodBitEncoding XB (prodBitEncoding NB NN)) XB := by
  let I := prodBitEncoding XB (prodBitEncoding NB NN)
  let x : Program (XCode × (ℕ × (ℕ × ℕ))) XCode I XB := projectFirst XB _
  let l : Program (XCode × (ℕ × (ℕ × ℕ))) ℕ I NB := (projectFirst NB NN).comp (projectSecond XB _)
  let m : Program (XCode × (ℕ × (ℕ × ℕ))) ℕ I NB :=
    (projectFirst NB NB).comp ((projectSecond NB NN).comp (projectSecond XB _))
  let c : Program (XCode × (ℕ × (ℕ × ℕ))) ℕ I NB :=
    (projectSecond NB NB).comp ((projectSecond NB NN).comp (projectSecond XB _))
  let tr := (transportXProgram X).comp (x.fanout (l.fanout c))
  let cl := (liftX closeProgram).comp (tr.fanout l)
  exact (moveXBy growPos).comp (cl.fanout (l.fanout m))

/-- Running `growVertex` transports, closes and shifts. -/
theorem growVertex_run (x : XCode) (l m c : ℕ) :
    (growVertex X).run (x, (l, (m, c))) =
      moveX (fun q => if l < q then q + m - 1 else q) (closeX l (transportX X l c x)) := by
  simp (config := { zetaDelta := true }) only [growVertex, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, transportXProgram_run, liftX_run, closeProgram_run, moveXBy_run,
    growPos_run, closeX]

local notation "SVI" => prodBitEncoding XL (prodBitEncoding NB DB)

/-- **The step of a composition on coded vertices** as a program. -/
def stepVertsProgram : Program (List XCode × (ℕ × Desc)) (List XCode) SVI XL := by
  let vs : Program (List XCode × (ℕ × Desc)) (List XCode) SVI XL := projectFirst XL _
  let g₃ : Program (List XCode × (ℕ × Desc)) ℕ SVI NB := (projectFirst NB DB).comp (projectSecond XL _)
  let d : Program (List XCode × (ℕ × Desc)) Desc SVI DB := (projectSecond NB DB).comp (projectSecond XL _)
  let tag := (projectFirst NB NL).comp d
  let dl := (projectSecond NB NL).comp d
  let l := dAt 0 dl
  let k := dAt 1 dl
  let c := dAt 5 dl
  let m := (lengthFramedList NB).comp ((lettersProgram X.toFoldTables).comp k)
  let ctx := l.fanout (m.fanout c)
  let inserted := (mapFramedList (insertVertex X)).comp
    ((attachRetainedToFramedList XB (prodBitEncoding NB NN)).comp (vs.fanout ctx))
  let grown := (mapFramedList (growVertex X)).comp
    ((attachRetainedToFramedList XB (prodBitEncoding NB NN)).comp (vs.fanout ctx))
  let labs := listFixedPrograms SVI NB [g₃, dAt 2 dl, dAt 3 dl, dAt 4 dl, dAt 6 dl, dAt 5 dl]
  let freshI := (freshXProgram X).comp (k.fanout (labs.fanout (l.fanout (constant SVI ON none))))
  let freshG := (freshXProgram X).comp (k.fanout (labs.fanout (l.fanout ((optionSome NB).comp l))))
  let resI := (appendFramedList XB).comp (inserted.fanout ((singletonFramedList XB).comp freshI))
  let resG := (appendFramedList XB).comp (grown.fanout ((singletonFramedList XB).comp freshG))
  let isEmpty := lessThan.comp (((firstIndexFramedList NB).comp (k.fanout (constant SVI NL X.emptyIn))).fanout
    (constant SVI NB X.emptyIn.length))
  let res7 := (selectByBool XL).comp (isEmpty.fanout (resI.fanout resG))
  let res8 := (mapFramedList (liftX readProgram)).comp ((attachRetainedToFramedList XB NN).comp
    (vs.fanout ((dAt 0 dl).fanout (dAt 1 dl))))
  let is7 := equal.comp (tag.fanout (constant SVI NB 7))
  let is8 := equal.comp (tag.fanout (constant SVI NB 8))
  exact (selectByBool XL).comp (is7.fanout (res7.fanout ((selectByBool XL).comp (is8.fanout (res8.fanout vs)))))

/-- Running `stepVertsProgram` computes the step vertices. -/
theorem stepVertsProgram_run (vs : List XCode) (g₃ : ℕ) (d : Desc) :
    (stepVertsProgram X).run (vs, (g₃, d)) = stepVerts X vs g₃ d := by
  simp (config := { zetaDelta := true }) only [stepVertsProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, dAt_run, lengthFramedList_run, lettersProgram_run,
    attachRetainedToFramedList_run, mapFramedList_run, List.map_map, listFixedPrograms_run, List.map_cons,
    List.map_nil, freshXProgram_run, appendFramedList_run, singletonFramedList_run, equal_run, constant_run,
    selectByBool_run, firstIndexFramedList_run, lessThan_run, optionSome_run, stepVerts]
  by_cases h7 : d.1 = 7
  · simp only [h7, decide_true, ↓reduceIte]
    by_cases hk : d.2.getD 1 0 ∈ X.emptyIn
    · simp only [List.idxOf_lt_length_of_mem hk, decide_true, ↓reduceIte, hk]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      simp [insertVertex_run]
    · simp only [List.idxOf_eq_length hk, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, hk]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      simp [growVertex_run]
  · by_cases h8 : d.1 = 8
    · simp only [h8, decide_true, ↓reduceIte]
      refine List.map_congr_left fun x _ => ?_
      simp [readProgram_run, readX]
    · simp [h7, h8]

local notation "XEnB" => prodBitEncoding natBitEncoding (prodBitEncoding
  (listBitEncoding (prodBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding
    (listBitEncoding natBitEncoding)
    (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
    (prodBitEncoding (optionBitEncoding natBitEncoding) (listBitEncoding (listBitEncoding natBitEncoding)))))
  (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))
local notation "XStB" => listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding
  (listBitEncoding (prodBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding
    (listBitEncoding natBitEncoding)
    (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
    (prodBitEncoding (optionBitEncoding natBitEncoding) (listBitEncoding (listBitEncoding natBitEncoding)))))
  (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))

/-- **One token of the stack reading** as a program. -/
def foldStepProgram : Program (List XEntry × (ExprToken × List ℕ)) (List XEntry) (prodBitEncoding XStB TLB) XStB := by
  let I := prodBitEncoding XStB TLB
  let st : Program (List XEntry × (ExprToken × List ℕ)) (List XEntry) I XStB := projectFirst XStB TLB
  let tl : Program (List XEntry × (ExprToken × List ℕ)) (ExprToken × List ℕ) I TLB := projectSecond XStB TLB
  let tok := (projectFirst PB NL).comp tl
  let labs := (projectSecond PB NL).comp tl
  let tag := (projectFirst NB NL).comp tok
  let pl := (projectSecond NB NL).comp tok
  let c := dAt 0 labs
  let e0 := (selectFramedListGetD XEnB (0, ([], (0, [])))).comp ((constant I NB 0).fanout st)
  let e1 := (selectFramedListGetD XEnB (0, ([], (0, [])))).comp ((constant I NB 1).fanout st)
  let v0 := (projectFirst NB _).comp e0
  let v1 := (projectFirst NB _).comp e1
  let vs0 := (projectFirst XL DB).comp ((projectSecond NB _).comp e0)
  let vs1 := (projectFirst XL DB).comp ((projectSecond NB _).comp e1)
  let d0 := (projectSecond XL DB).comp ((projectSecond NB _).comp e0)
  let d1 := (projectSecond XL DB).comp ((projectSecond NB _).comp e1)
  let rest := (dropVariableFramedList XEnB).comp ((constant I NB 2).fanout st)
  let compE := v0.fanout (((stepVertsProgram X).comp (vs1.fanout (c.fanout d0))).fanout (constant I DB (3, [])))
  let shifted := (mapFramedList (moveXBy add)).comp ((attachRetainedToFramedList XB NB).comp (vs0.fanout v1))
  let tensE := (add.comp (v1.fanout v0)).fanout (((appendFramedList XB).comp (vs1.fanout shifted)).fanout
    (tensorDescProgram.comp (c.fanout (d1.fanout d0))))
  let k := dAt 0 pl
  let desc := leafDescProgram.comp tl
  let coupE := ((lengthFramedList NB).comp ((lettersProgram X.toFoldTables).comp k)).fanout
    (((singletonFramedList XB).comp ((freshXProgram X).comp (k.fanout
      (((singletonFramedList NB).comp c).fanout ((constant I NB 0).fanout (constant I ON none)))))).fanout desc)
  let idE := ((lengthFramedList NB).comp pl).fanout ((constant I XL []).fanout desc)
  let otherE := (constant I NB 1).fanout ((constant I XL []).fanout desc)
  let push := fun (e : Program (List XEntry × (ExprToken × List ℕ)) XEntry I XEnB) =>
    (consFramedList XEnB).comp (e.fanout st)
  let join := fun (e : Program (List XEntry × (ExprToken × List ℕ)) XEntry I XEnB) =>
    (consFramedList XEnB).comp (e.fanout rest)
  let is := fun v : ℕ => equal.comp (tag.fanout (constant I NB v))
  let sel := selectByBool XStB
  exact sel.comp ((is 3).fanout ((join compE).fanout (sel.comp ((is 4).fanout ((join tensE).fanout
    (sel.comp ((is 0).fanout ((push coupE).fanout (sel.comp ((is 1).fanout ((push idE).fanout
      (push otherE))))))))))))

/-- Running `foldStepProgram` performs the fold step. -/
theorem foldStepProgram_run (st : List XEntry) (tok : ExprToken) (labs : List ℕ) :
    (foldStepProgram X).run (st, (tok, labs)) = foldStep X st (tok, labs) := by
  simp (config := { zetaDelta := true }) only [foldStepProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, dAt_run, constant_run, selectFramedListGetD_run,
    dropVariableFramedList_run, stepVertsProgram_run, attachRetainedToFramedList_run, mapFramedList_run,
    List.map_map, appendFramedList_run, tensorDescProgram_run, add_run, lettersProgram_run,
    lengthFramedList_run, singletonFramedList_run, freshXProgram_run, leafDescProgram_run,
    consFramedList_run, equal_run, selectByBool_run, decide_eq_true_eq]
  unfold foldStep
  by_cases h3 : tok.1 = 3
  · simp [h3, List.getD_eq_getElem?_getD]
  · by_cases h4 : tok.1 = 4
    · simp only [h4, ↓reduceIte]
      simp [List.getD_eq_getElem?_getD, Function.comp_def, moveXBy_run, add_run]
    · by_cases h0 : tok.1 = 0
      · simp [h0, List.getD_eq_getElem?_getD]
      · by_cases h1 : tok.1 = 1
        · simp [h1]
        · simp [h0, h1, h3, h4]

end TreeFold

end SymPlGH.Evaluation.Odd.Record
