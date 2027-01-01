module

public import SymPlGH.Evaluation.Odd.Record.Legs.RecordTokens
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListCons

/-!
# The printer of the record expression after the leg expansion

See Section 15.

`expandRecordTokensN` is a structured program (`expandRecordTokensProgram`): the token map is a map over the token
word paired with itself shifted by two places, and the insertion of the readers uses the position of the last reader
token. The words of the letters are a fixed table, so the printed word has length at most a constant multiple of the
input: every letter is replaced by a word of bounded length.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.Legs

open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record.BentFold

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "TT" => prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
  (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "IT" => prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

variable (wordT : List (List ℕ))

/-- The expanded word of a word of letter codes, as a program. -/
def flatNProgram : Program (List ℕ) (List ℕ) NL NL :=
  (flattenFramedList NB).comp (mapFramedList (listTable wordT))

theorem flatNProgram_run (w : List ℕ) : (flatNProgram wordT).run w = flatN wordT w := by
  simp only [flatNProgram, Program.comp_run, mapFramedList_run, flattenFramedList_run, flatN, List.flatMap_def]
  congr 1

/-- The token map, on a token and the token two places before it. -/
def tokMapProgram : Program (ExprToken × ExprToken) ExprToken TT TKB := by
  let t : Program (ExprToken × ExprToken) ExprToken TT TKB := projectFirst TKB TKB
  let p2 : Program (ExprToken × ExprToken) ExprToken TT TKB := projectSecond TKB TKB
  let tag := (projectFirst NB NL).comp t
  let pay := (projectSecond NB NL).comp t
  let ptag := (projectFirst NB NL).comp p2
  let pay0 := (selectFramedListGetD NB 0).comp ((constant TT NB 0).fanout pay)
  let ppay0 := (selectFramedListGetD NB 0).comp ((constant TT NB 0).fanout ((projectSecond NB NL).comp p2))
  let restP := (dropFirstFramedList NB).comp ((listTable wordT).comp ppay0)
  let pre := (selectByBool NL).comp ((equal.comp (ptag.fanout (constant TT NB 2))).fanout
    (restP.fanout (constant TT NL [])))
  let idTok := (constant TT NB 1).fanout ((appendFramedList NB).comp (pre.fanout ((flatNProgram wordT).comp pay)))
  let rdTok := (constant TT NB 2).fanout ((singletonFramedList NB).comp
    ((selectFramedListGetD NB 0).comp ((constant TT NB 0).fanout ((listTable wordT).comp pay0))))
  let other := (selectByBool TKB).comp ((equal.comp (tag.fanout (constant TT NB 2))).fanout (rdTok.fanout t))
  exact (selectByBool TKB).comp ((equal.comp (tag.fanout (constant TT NB 1))).fanout (idTok.fanout other))

theorem tokMapProgram_run (t p2 : ExprToken) : (tokMapProgram wordT).run (t, p2) = tokMap wordT p2 t := by
  rcases t with ⟨tt, tl⟩
  rcases p2 with ⟨pt, pl⟩
  simp (config := { zetaDelta := true }) only [tokMapProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, constant_run, selectFramedListGetD_run, equal_run, selectByBool_run,
    appendFramedList_run, singletonFramedList_run, dropFirstFramedList_run, listTable_run, flatNProgram_run]
  unfold tokMap
  by_cases h1 : tt = 1
  · subst h1
    by_cases h2 : pt = 2
    · subst h2; simp [List.getD_eq_getElem?_getD, List.drop_one]
    · simp [h2]
  · by_cases h3 : tt = 2
    · subst h3; simp [List.getD_eq_getElem?_getD]
    · simp [h1, h3]

/-- The token map along a token word, as a program. -/
def ptNProgram : Program (List ExprToken) (List ExprToken) TKL TKL :=
  (mapFramedList (tokMapProgram wordT)).comp ((zipFramedListsWithDefault TKB TKB dTok).comp
    ((Program.identity TKL).fanout ((consFramedList TKB).comp ((constant TKL TKB dTok).fanout
      ((consFramedList TKB).comp ((constant TKL TKB dTok).fanout (Program.identity TKL)))))))

theorem ptNProgram_run (toks : List ExprToken) : (ptNProgram wordT).run toks = ptN wordT toks := by
  simp only [ptNProgram, Program.comp_run, Program.fanout_run, Program.identity_run, constant_run,
    consFramedList_run, zipFramedListsWithDefault_run, mapFramedList_run, ptN]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_mapIdx, tokMapProgram_run]

/-- The reader tokens with their positions, as a program. -/
def readIdxProgram : Program (List ExprToken) (List (ℕ × ExprToken)) TKL (listBitEncoding IT) :=
  (filterFramedList (equal.comp (((projectFirst NB NL).comp (projectSecond NB TKB)).fanout
    (constant IT NB 2)))).comp (enumerateFramedList TKB)

theorem readIdxProgram_run (toks : List ExprToken) : (readIdxProgram).run toks = readIdx toks := by
  simp only [readIdxProgram, Program.comp_run, enumerateFramedList_run, filterFramedList_run, readIdx]
  congr 1

/-- **The printer of the record expression after the leg expansion.** -/
def expandRecordTokensProgram : Program (List ExprToken) (List ExprToken) TKL TKL := by
  let rs := readIdxProgram
  let len := (lengthFramedList IT).comp rs
  let p := (projectFirst NB TKB).comp ((selectFramedListGetD IT (0, dTok)).comp
    ((subtract.comp (len.fanout (constant TKL NB 1))).fanout rs))
  let none := equal.comp (len.fanout (constant TKL NB 0))
  let tokAt := fun (i : Program (List ExprToken) ℕ TKL NB) =>
    (selectFramedListGetD TKB dTok).comp (i.fanout (Program.identity TKL))
  let b := (selectByBool NB).comp (none.fanout ((constant TKL NB 0).fanout (add.comp (p.fanout (constant TKL NB 5)))))
  let w1 := (projectSecond NB NL).comp (tokAt (subtract.comp (p.fanout (constant TKL NB 1))))
  let w2 := (singletonFramedList NB).comp ((selectFramedListGetD NB 0).comp ((constant TKL NB 0).fanout
    ((projectSecond NB NL).comp (tokAt p))))
  let w3 := (projectSecond NB NL).comp (tokAt (add.comp (p.fanout (constant TKL NB 2))))
  let wsome := (appendFramedList NB).comp (((appendFramedList NB).comp (w1.fanout w2)).fanout w3)
  let w := (selectByBool NL).comp (none.fanout ((constant TKL NL []).fanout wsome))
  let pt := ptNProgram wordT
  let reads := readAllProgram.comp ((flatNProgram wordT).comp w)
  let app := fun (x y : Program (List ExprToken) (List ExprToken) TKL TKL) => (appendFramedList TKB).comp (x.fanout y)
  exact app (app ((takeFramedList TKB).comp (b.fanout pt)) reads) ((dropVariableFramedList TKB).comp (b.fanout pt))

theorem expandRecordTokensProgram_run (toks : List ExprToken) :
    (expandRecordTokensProgram wordT).run toks = expandRecordTokensN wordT toks := by
  simp (config := { zetaDelta := true }) only [expandRecordTokensProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, constant_run, selectFramedListGetD_run, equal_run, selectByBool_run,
    appendFramedList_run, singletonFramedList_run, lengthFramedList_run, subtract_run, add_run,
    Program.identity_run, takeFramedList_run, dropVariableFramedList_run, readIdxProgram_run, ptNProgram_run,
    readAllProgram_run, flatNProgram_run]
  unfold expandRecordTokensN readEnd readWordN lastReadPos
  by_cases h : (readIdx toks).length = 0
  · simp [h]
  · simp [h, List.getD_eq_getElem?_getD]

end SymPlGH.Evaluation.Odd.Record.Legs
