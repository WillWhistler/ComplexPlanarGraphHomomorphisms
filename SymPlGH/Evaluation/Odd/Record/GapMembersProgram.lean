module

public import SymPlGH.Evaluation.Odd.Record.GapMembersFold
public import SymPlGH.Complexity.Structured.FramedListNatMember
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# The member readings as programs

Lemma 15.24.

Every step of the member readings `GapFold.gapStep` and `GapFold.capStepG` is a structured program over framed lists
(`gapStepProgram`, `capStepGProgram`, with the step of a composition `stepCodesProgram` and the table lookups of the
moved map codes); with the size envelopes of `GapMembersFold` they lift to folds over the tokens with their labels
(`gapFoldProgram`, `capFoldGProgram`). From the token word of an expression and its label word, `treeCodesProgram`
prints the map codes at its vertices (`gapCodes`) and `capCodesProgram` the map codes at its coupons in the order of
the tokens from the identity (`capRun`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace GapFold

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open TreeFold (Desc Entry VCode)

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "NN" => prodBitEncoding natBitEncoding natBitEncoding
local notation "PB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "OL" =>
  listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))
local notation "VB" => prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))))
local notation "VL" => listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))))
local notation "DB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "EnB" => prodBitEncoding natBitEncoding (prodBitEncoding
  (listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
    (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))))))
  (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))
local notation "StB" => listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding
  (listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
    (listBitEncoding (optionBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))))))
  (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))))
local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "TLB" => prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
  (listBitEncoding natBitEncoding)
local notation "TLP" =>
  prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))
    (listBitEncoding natBitEncoding)
local notation "dflt" => ((0, ([], (0, []))) : Entry)

/-- A map code as a coded vertex, as a program. -/
def vcProgram : Program ℕ VCode NB VB :=
  (Program.identity NB).fanout ((constant NB NL []).fanout (constant NB OL []))

/-- The vertex code program returns the vertex code. -/
@[simp] theorem vcProgram_run (f : ℕ) : vcProgram.run f = vc f := by
  simp [vcProgram, vc]

variable (T : GTables)

/-- `(x, c) ↦` the map code of `x` precomposed with the move by the inverse of the label `c`, as a coded vertex. -/
def backVProgram : Program (VCode × ℕ) VCode (prodBitEncoding VB NB) VB := by
  let I := prodBitEncoding VB NB
  let f : Program (VCode × ℕ) ℕ I NB := (projectFirst NB (prodBitEncoding NL OL)).comp (projectFirst VB NB)
  let c : Program (VCode × ℕ) ℕ I NB := projectSecond VB NB
  exact vcProgram.comp ((fixedFiniteValueTableProgram NN NB T.keys T.backVal 0).comp (c.fanout f))

/-- The backward program returns the vertex code of the backward member. -/
theorem backVProgram_run (x : VCode) (c : ℕ) : (backVProgram T).run (x, c) = vc (T.back c x.1) := by
  simp only [backVProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    fixedFiniteValueTableProgram_run, TreeFold.lookup_table, vcProgram_run, GTables.back]

local notation "SCI" => prodBitEncoding VL DB

/-- **The step of a composition on the map codes** as a program. -/
def stepCodesProgram : Program (List VCode × Desc) (List VCode) SCI VL := by
  let vs : Program (List VCode × Desc) (List VCode) SCI VL := projectFirst VL DB
  let d : Program (List VCode × Desc) Desc SCI DB := projectSecond VL DB
  let tag := (projectFirst NB NL).comp d
  let dl := (projectSecond NB NL).comp d
  let k := TreeFold.dAt 1 dl
  let c := TreeFold.dAt 5 dl
  let moved := (mapFramedList (backVProgram T)).comp ((attachRetainedToFramedList VB NB).comp (vs.fanout c))
  let isEmpty := natMemberProgram.comp (k.fanout (constant SCI NL T.emptyIn))
  let base := (selectByBool VL).comp (isEmpty.fanout (moved.fanout vs))
  let res7 := (appendFramedList VB).comp (base.fanout ((singletonFramedList VB).comp
    (constant SCI VB (vc T.idCode))))
  let is7 := equal.comp (tag.fanout (constant SCI NB 7))
  exact (selectByBool VL).comp (is7.fanout (res7.fanout vs))

/-- The step program of the codes returns `stepCodes`. -/
theorem stepCodesProgram_run (vs : List VCode) (dd : Desc) :
    (stepCodesProgram T).run (vs, dd) = stepCodes T vs dd := by
  have hb : ∀ c : ℕ, ((backVProgram T).run ∘ fun entry : VCode => (entry, c)) = fun x => vc (T.back c x.1) :=
    fun c => funext fun x => backVProgram_run T x c
  simp (config := { zetaDelta := true }) only [stepCodesProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, TreeFold.dAt_run, attachRetainedToFramedList_run, mapFramedList_run,
    List.map_map, natMemberProgram_run, constant_run, selectByBool_run, appendFramedList_run,
    singletonFramedList_run, equal_run, stepCodes, hb]
  by_cases h7 : dd.1 = 7
  · simp [h7]
  · simp [h7]

/-- **One token of the member reading of a tree state** as a program. -/
def gapStepProgram : Program (List Entry × (ExprToken × List ℕ)) (List Entry) (prodBitEncoding StB TLB) StB := by
  let I := prodBitEncoding StB TLB
  let st : Program (List Entry × (ExprToken × List ℕ)) (List Entry) I StB := projectFirst StB TLB
  let tl : Program (List Entry × (ExprToken × List ℕ)) (ExprToken × List ℕ) I TLB := projectSecond StB TLB
  let tok := (projectFirst PB NL).comp tl
  let labs := (projectSecond PB NL).comp tl
  let tag := (projectFirst NB NL).comp tok
  let c := TreeFold.dAt 0 labs
  let e0 := (selectFramedListGetD EnB dflt).comp ((constant I NB 0).fanout st)
  let e1 := (selectFramedListGetD EnB dflt).comp ((constant I NB 1).fanout st)
  let vs0 := (projectFirst VL DB).comp ((projectSecond NB _).comp e0)
  let vs1 := (projectFirst VL DB).comp ((projectSecond NB _).comp e1)
  let d0 := (projectSecond VL DB).comp ((projectSecond NB _).comp e0)
  let d1 := (projectSecond VL DB).comp ((projectSecond NB _).comp e1)
  let rest := (dropVariableFramedList EnB).comp ((constant I NB 2).fanout st)
  let compE := (constant I NB 0).fanout (((stepCodesProgram T).comp (vs1.fanout d0)).fanout
    (constant I DB (3, [])))
  let tensE := (constant I NB 0).fanout (((appendFramedList VB).comp (vs1.fanout vs0)).fanout
    (TreeFold.tensorDescProgram.comp (c.fanout (d1.fanout d0))))
  let desc := TreeFold.leafDescProgram.comp tl
  let coupE := (constant I NB 0).fanout ((constant I VL [vc T.idCode]).fanout desc)
  let otherE := (constant I NB 0).fanout ((constant I VL []).fanout desc)
  let push := fun (e : Program (List Entry × (ExprToken × List ℕ)) Entry I EnB) =>
    (consFramedList EnB).comp (e.fanout st)
  let join := fun (e : Program (List Entry × (ExprToken × List ℕ)) Entry I EnB) =>
    (consFramedList EnB).comp (e.fanout rest)
  let is := fun v : ℕ => equal.comp (tag.fanout (constant I NB v))
  let sel := selectByBool StB
  exact sel.comp ((is 3).fanout ((join compE).fanout (sel.comp ((is 4).fanout ((join tensE).fanout
    (sel.comp ((is 0).fanout ((push coupE).fanout (push otherE)))))))))

/-- The step program of the gap reading returns `gapStep`. -/
theorem gapStepProgram_run (st : List Entry) (tok : ExprToken) (labs : List ℕ) :
    (gapStepProgram T).run (st, (tok, labs)) = gapStep T st (tok, labs) := by
  simp (config := { zetaDelta := true }) only [gapStepProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, TreeFold.dAt_run, constant_run, selectFramedListGetD_run,
    dropVariableFramedList_run, stepCodesProgram_run, appendFramedList_run, TreeFold.tensorDescProgram_run,
    TreeFold.leafDescProgram_run, consFramedList_run, equal_run, selectByBool_run, decide_eq_true_eq]
  unfold gapStep
  by_cases h3 : tok.1 = 3
  · simp [h3]
  · by_cases h4 : tok.1 = 4
    · simp [h4, List.getD_eq_getElem?_getD]
    · by_cases h0 : tok.1 = 0
      · simp [h0]
      · simp [h0, h3, h4]

variable {T}

end GapFold

end SymPlGH.Evaluation.Odd.Record
