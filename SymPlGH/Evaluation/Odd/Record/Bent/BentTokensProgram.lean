module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentTokensFold
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeVerticesProgram
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListDropPrefix
public import SymPlGH.Complexity.Structured.FramedListDropLast

/-!
# The steps of the bent printer as programs

See Section 15.

Every step of the stack reading `BentFold.bstep` is a structured program over framed lists: the
words of gaps (`pairsWordProgram`, `gapWordProgram`, `prefixGapProgram`, `attachProgram`), the gap
steps, the bent data of a state, a grow, a read and a juxtaposition (`growDProgram`, `readDProgram`,
`juxDProgram`), the descriptors (`leafBProgram`, `tensBProgram`) and the token step
(`bstepProgram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

namespace BentFold

open SymPlGH.Complexity SymPlGH.Complexity.Structured

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "NN" => prodBitEncoding natBitEncoding natBitEncoding
local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "TL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
local notation "GP" => prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding
local notation "GE" => listBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding)
local notation "GF" => prodBitEncoding (listBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  natBitEncoding)) (listBitEncoding natBitEncoding)
local notation "DE" => prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding
  (listBitEncoding natBitEncoding))) (prodBitEncoding (listBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding) natBitEncoding)) (listBitEncoding natBitEncoding))
local notation "DB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)

/-- `k ↦ T.getD k 0`. -/
def natTable (T : List ℕ) : Program ℕ ℕ NB NB :=
  (selectFramedListGetD NB 0).comp ((Program.identity NB).fanout (constant NB NL T))

/-- A table program returns the entry of the table, or `0` past its end. -/
@[simp] theorem natTable_run (T : List ℕ) (k : ℕ) : (natTable T).run k = T.getD k 0 := by
  simp [natTable, selectFramedListGetD_run, List.getD_eq_getElem?_getD]

/-- `k ↦ T.getD k []`. -/
def listTable (T : List (List ℕ)) : Program ℕ (List ℕ) NB NL :=
  (selectFramedListGetD NL []).comp ((Program.identity NB).fanout (constant NB (listBitEncoding NL) T))

/-- A list table program returns the entry of the table, or `[]` past its end. -/
@[simp] theorem listTable_run (T : List (List ℕ)) (k : ℕ) : (listTable T).run k = T.getD k [] := by
  simp [listTable, selectFramedListGetD_run, List.getD_eq_getElem?_getD]

variable (X : BTables)

/-- The input letter of a coupon as a program. -/
def inAProgram : Program ℕ ℕ NB NB :=
  (selectFramedListGetD NB 0).comp ((constant NB NB 0).fanout (listTable X.inT))

/-- The input-letter program reads the input letter of a coupon. -/
@[simp] theorem inAProgram_run (k : ℕ) : (inAProgram X).run k = X.inA k := by
  simp [inAProgram, selectFramedListGetD_run, BTables.inA, List.getD_eq_getElem?_getD]

/-- **The letters of pairs** as a program. -/
def pairsWordProgram : Program (List ℕ) (List ℕ) NL NL :=
  (flattenFramedList NB).comp (mapFramedList (listFixedPrograms NB NB [Program.identity NB, natTable X.dualT]))

/-- The pair-word program computes the numeric pair word. -/
@[simp] theorem pairsWordProgram_run (ps : List ℕ) : (pairsWordProgram X).run ps = pairsWordN X ps := by
  simp only [pairsWordProgram, Program.comp_run, mapFramedList_run, flattenFramedList_run, pairsWordN,
    List.flatMap_def]
  congr 1

/-- **The word of a gapped word** as a program. -/
def gapWordProgram : Program (Gaps × List ℕ) (List ℕ) GF NL := by
  let G : Program (Gaps × List ℕ) Gaps GF GE := projectFirst GE NL
  let fin : Program (Gaps × List ℕ) (List ℕ) GF NL := projectSecond GE NL
  let entry : Program (List ℕ × ℕ) (List ℕ) GP NL :=
    (appendFramedList NB).comp (((pairsWordProgram X).comp (projectFirst NL NB)).fanout
      ((singletonFramedList NB).comp (projectSecond NL NB)))
  exact (appendFramedList NB).comp (((flattenFramedList NB).comp ((mapFramedList entry).comp G)).fanout
    ((pairsWordProgram X).comp fin))

/-- The gap-word program computes the numeric gap word. -/
@[simp] theorem gapWordProgram_run (G : Gaps) (fin : List ℕ) :
    (gapWordProgram X).run (G, fin) = gapWordN X G fin := by
  simp (config := { zetaDelta := true }) only [gapWordProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, mapFramedList_run, flattenFramedList_run, appendFramedList_run,
    pairsWordProgram_run, gapWordN, List.flatMap_def]
  congr 2

local notation "PGI" => prodBitEncoding (listBitEncoding natBitEncoding) (prodBitEncoding
  (listBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding))
  (listBitEncoding natBitEncoding))

/-- **Pairs in front of the first gap** as a program. -/
def prefixGapProgram : Program (List ℕ × (Gaps × List ℕ)) (Gaps × List ℕ) PGI GF := by
  let ps : Program (List ℕ × (Gaps × List ℕ)) (List ℕ) PGI NL := projectFirst NL GF
  let G : Program (List ℕ × (Gaps × List ℕ)) Gaps PGI GE := (projectFirst GE NL).comp (projectSecond NL GF)
  let fin : Program (List ℕ × (Gaps × List ℕ)) (List ℕ) PGI NL := (projectSecond GE NL).comp (projectSecond NL GF)
  let hd := (selectFramedListGetD GP ([], 0)).comp ((constant PGI NB 0).fanout G)
  let newHd := ((appendFramedList NB).comp (ps.fanout ((projectFirst NL NB).comp hd))).fanout
    ((projectSecond NL NB).comp hd)
  let nonEmpty := ((consFramedList GP).comp (newHd.fanout ((dropFirstFramedList GP).comp G))).fanout fin
  let empty := (constant PGI GE []).fanout ((appendFramedList NB).comp (ps.fanout fin))
  exact (selectByBool GF).comp ((lessThan.comp (((lengthFramedList GP).comp G).fanout (constant PGI NB 1))).fanout
    (empty.fanout nonEmpty))

/-- The prefix program computes the numeric prefix of the first gap. -/
@[simp] theorem prefixGapProgram_run (ps : List ℕ) (G : Gaps) (fin : List ℕ) :
    (prefixGapProgram).run (ps, (G, fin)) = prefixGapN ps G fin := by
  cases G with
  | nil =>
    simp (config := { zetaDelta := true }) [prefixGapProgram, lessThan_run, appendFramedList_run,
      lengthFramedList_run, prefixGapN]
  | cons e G =>
    obtain ⟨q, x⟩ := e
    simp (config := { zetaDelta := true }) [prefixGapProgram, lessThan_run, appendFramedList_run,
      lengthFramedList_run, selectFramedListGetD_run, prefixGapN]

/-- The prefix program computes the numeric prefix, on a packed gap list. -/
theorem prefixGapProgram_run' (ps : List ℕ) (Gf : Gaps × List ℕ) :
    (prefixGapProgram).run (ps, Gf) = prefixGapN ps Gf.1 Gf.2 := by
  rcases Gf with ⟨G, fin⟩
  exact prefixGapProgram_run ps G fin

local notation "ATI" => prodBitEncoding (listBitEncoding natBitEncoding) (prodBitEncoding
  (listBitEncoding natBitEncoding) (prodBitEncoding
  (listBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding))
  (listBitEncoding natBitEncoding)))

/-- **Letters with a gap before the first** as a program. -/
def attachProgram : Program (List ℕ × (List ℕ × (Gaps × List ℕ))) (Gaps × List ℕ) ATI GF := by
  let ps : Program (List ℕ × (List ℕ × (Gaps × List ℕ))) (List ℕ) ATI NL := projectFirst NL _
  let V : Program (List ℕ × (List ℕ × (Gaps × List ℕ))) (List ℕ) ATI NL :=
    (projectFirst NL GF).comp (projectSecond NL _)
  let Gf : Program (List ℕ × (List ℕ × (Gaps × List ℕ))) (Gaps × List ℕ) ATI GF :=
    (projectSecond NL GF).comp (projectSecond NL _)
  let G := (projectFirst GE NL).comp Gf
  let fin := (projectSecond GE NL).comp Gf
  let v := (selectFramedListGetD NB 0).comp ((constant ATI NB 0).fanout V)
  let others := (mapFramedList ((constant NB NL []).fanout (Program.identity NB))).comp
    ((dropFirstFramedList NB).comp V)
  let nonEmpty := ((consFramedList GP).comp ((ps.fanout v).fanout
    ((appendFramedList GP).comp (others.fanout G)))).fanout fin
  let empty := prefixGapProgram.comp (ps.fanout Gf)
  exact (selectByBool GF).comp ((lessThan.comp (((lengthFramedList NB).comp V).fanout (constant ATI NB 1))).fanout
    (empty.fanout nonEmpty))

/-- The attach program computes the numeric attachment of letters. -/
@[simp] theorem attachProgram_run (ps V : List ℕ) (G : Gaps) (fin : List ℕ) :
    (attachProgram).run (ps, (V, (G, fin))) = attachN ps V G fin := by
  cases V with
  | nil =>
    simp (config := { zetaDelta := true }) [attachProgram, lessThan_run, lengthFramedList_run, attachN]
  | cons v V =>
    simp (config := { zetaDelta := true }) [attachProgram, lessThan_run, lengthFramedList_run,
      selectFramedListGetD_run, appendFramedList_run, attachN]

local notation "GSI" => prodBitEncoding (listBitEncoding natBitEncoding) (prodBitEncoding
  (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)) (listBitEncoding natBitEncoding))

/-- **The tokens of a gap step** as a program. -/
def gapStepProgram : Program (List ℕ × (ExprToken × List ℕ)) (List ExprToken) GSI TL := by
  let l : Program (List ℕ × (ExprToken × List ℕ)) (List ℕ) GSI NL := projectFirst NL _
  let mid : Program (List ℕ × (ExprToken × List ℕ)) ExprToken GSI TKB :=
    (projectFirst TKB NL).comp (projectSecond NL _)
  let r : Program (List ℕ × (ExprToken × List ℕ)) (List ℕ) GSI NL :=
    (projectSecond TKB NL).comp (projectSecond NL _)
  let tok := fun (t : ℕ) (w : Program (List ℕ × (ExprToken × List ℕ)) (List ℕ) GSI NL) =>
    (constant GSI NB t).fanout w
  exact listFixedPrograms GSI TKB [tok 1 l, mid, tok 4 (constant GSI NL []), tok 1 r, tok 4 (constant GSI NL [])]

/-- The gap-step program computes one gap step. -/
@[simp] theorem gapStepProgram_run (l : List ℕ) (mid : ExprToken) (r : List ℕ) :
    gapStepProgram.run (l, (mid, r)) = gapStepN l mid r := by
  simp (config := { zetaDelta := true }) [gapStepProgram, gapStepN]

/-- **The bent data of a state** as a program. -/
def stateDProgram : Program ℕ BData NB DE :=
  ((singletonFramedList TKB).comp ((constant NB NB 0).fanout ((singletonFramedList NB).comp
    (natTable X.embT)))).fanout
    (((mapFramedList ((constant NB NL []).fanout (Program.identity NB))).comp (listTable X.outT)).fanout
      (constant NB NL []))

/-- The state program computes the stack data of a state coupon. -/
@[simp] theorem stateDProgram_run (k : ℕ) : (stateDProgram X).run k = stateD X k := by
  simp [stateDProgram, singletonFramedList_run, stateD, BTables.embN, BTables.outN]

local notation "DLK" => prodBitEncoding (prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding
  (listBitEncoding natBitEncoding))) (prodBitEncoding (listBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding) natBitEncoding)) (listBitEncoding natBitEncoding)))
  (prodBitEncoding natBitEncoding natBitEncoding)

/-- The pair letters of the head gap after dropping `l` are those of the `l`-th gap. -/
theorem headD_fst (G : Gaps) (l a : ℕ) : ((G.drop l).headD ([], a)).1 = (G[l]?.getD ([], 0)).1 := by
  rw [List.headD_eq_head?_getD, List.head?_drop]
  cases G[l]? <;> rfl

/-- **The bent data of a grow step** as a program. -/
def growDProgram : Program (BData × (ℕ × ℕ)) BData DLK DE := by
  let D : Program (BData × (ℕ × ℕ)) BData DLK DE := projectFirst DE NN
  let l : Program (BData × (ℕ × ℕ)) ℕ DLK NB := (projectFirst NB NB).comp (projectSecond DE NN)
  let k : Program (BData × (ℕ × ℕ)) ℕ DLK NB := (projectSecond NB NB).comp (projectSecond DE NN)
  let toks := (projectFirst TL GF).comp D
  let G := (projectFirst GE NL).comp ((projectSecond TL GF).comp D)
  let fin := (projectSecond GE NL).comp ((projectSecond TL GF).comp D)
  let a := (inAProgram X).comp k
  let da := (natTable X.dualT).comp a
  let out := (listTable X.outT).comp k
  let ps := (projectFirst NL NB).comp ((selectFramedListGetD GP ([], 0)).comp (l.fanout G))
  let pre := (takeFramedList GP).comp (l.fanout G)
  let rest := (dropVariableFramedList GP).comp ((add.comp (l.fanout (constant DLK NB 1))).fanout G)
  let L' := (appendFramedList NB).comp (((gapWordProgram X).comp (pre.fanout (constant DLK NL []))).fanout
    ((pairsWordProgram X).comp ps))
  let R' := (gapWordProgram X).comp (rest.fanout fin)
  let La := (appendFramedList NB).comp (L'.fanout ((singletonFramedList NB).comp a))
  let app := fun (p q : Program (BData × (ℕ × ℕ)) (List ℕ) DLK NL) => (appendFramedList NB).comp (p.fanout q)
  let appT := fun (p q : Program (BData × (ℕ × ℕ)) (List ExprToken) DLK TL) =>
    (appendFramedList TKB).comp (p.fanout q)
  let tok := fun (t : ℕ) (w : Program (BData × (ℕ × ℕ)) (List ℕ) DLK NL) => (constant DLK NB t).fanout w
  let three : Program (BData × (ℕ × ℕ)) (List ExprToken) DLK TL := constant DLK TL [(3, [])]
  let step := fun (p : Program (BData × (ℕ × ℕ)) (List ℕ) DLK NL)
      (m : Program (BData × (ℕ × ℕ)) ExprToken DLK TKB) (q : Program (BData × (ℕ × ℕ)) (List ℕ) DLK NL) =>
    gapStepProgram.comp (p.fanout (m.fanout q))
  let g1 := step La (tok 0 ((singletonFramedList NB).comp ((natTable X.bentT).comp k))) R'
  let g2 := step L' (tok 2 ((singletonFramedList NB).comp a))
    (app ((singletonFramedList NB).comp da) (app out R'))
  let g3 := step La (tok 2 ((singletonFramedList NB).comp da)) (app out R')
  let toks' := appT (appT (appT (appT (appT (appT toks g1) three) g2) three) g3) three
  let A := attachProgram.comp ((app ps ((singletonFramedList NB).comp a)).fanout (out.fanout (rest.fanout fin)))
  exact toks'.fanout (((appendFramedList GP).comp (pre.fanout ((projectFirst GE NL).comp A))).fanout
    ((projectSecond GE NL).comp A))

/-- The grow program computes one growth of the stack data. -/
theorem growDProgram_run (D : BData) (l k : ℕ) : (growDProgram X).run (D, (l, k)) = growD X D l k := by
  simp (config := { zetaDelta := true }) only [growDProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, inAProgram_run, natTable_run, listTable_run,
    selectFramedListGetD_run, takeFramedList_run, dropVariableFramedList_run, add_run, constant_run,
    gapWordProgram_run, pairsWordProgram_run, appendFramedList_run, singletonFramedList_run,
    gapStepProgram_run, attachProgram_run]
  simp only [growD, headD_fst, BTables.dualN, BTables.outN, BTables.bentN, List.append_assoc,
    List.cons_append]

local notation "DLA" => prodBitEncoding (prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding
  (listBitEncoding natBitEncoding))) (prodBitEncoding (listBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding) natBitEncoding)) (listBitEncoding natBitEncoding)))
  (prodBitEncoding natBitEncoding natBitEncoding)

/-- **The bent data of a read step** as a program. -/
def readDProgram : Program (BData × (ℕ × ℕ)) BData DLA DE := by
  let D : Program (BData × (ℕ × ℕ)) BData DLA DE := projectFirst DE NN
  let l : Program (BData × (ℕ × ℕ)) ℕ DLA NB := (projectFirst NB NB).comp (projectSecond DE NN)
  let a : Program (BData × (ℕ × ℕ)) ℕ DLA NB := (projectSecond NB NB).comp (projectSecond DE NN)
  let toks := (projectFirst TL GF).comp D
  let Gf := (projectSecond TL GF).comp D
  let G := (projectFirst GE NL).comp Gf
  let fin := (projectSecond GE NL).comp Gf
  let ps := (projectFirst NL NB).comp ((selectFramedListGetD GP ([], 0)).comp (l.fanout G))
  let pre := (takeFramedList GP).comp (l.fanout G)
  let rest := (dropVariableFramedList GP).comp ((add.comp (l.fanout (constant DLA NB 1))).fanout G)
  let L' := (appendFramedList NB).comp (((gapWordProgram X).comp (pre.fanout (constant DLA NL []))).fanout
    ((pairsWordProgram X).comp ps))
  let R' := (gapWordProgram X).comp (rest.fanout fin)
  let g := gapStepProgram.comp (L'.fanout (((constant DLA NB 2).fanout ((singletonFramedList NB).comp a)).fanout R'))
  let toks' := (appendFramedList TKB).comp (((appendFramedList TKB).comp (toks.fanout g)).fanout
    (constant DLA TL [(3, [])]))
  exact toks'.fanout Gf

/-- The read program computes one reading of the stack data. -/
theorem readDProgram_run (D : BData) (l a : ℕ) : (readDProgram X).run (D, (l, a)) = readD X D l a := by
  simp (config := { zetaDelta := true }) only [readDProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, selectFramedListGetD_run, takeFramedList_run,
    dropVariableFramedList_run, add_run, constant_run, gapWordProgram_run, pairsWordProgram_run,
    appendFramedList_run, singletonFramedList_run, gapStepProgram_run]
  simp only [readD, headD_fst, List.append_assoc]

local notation "DD" => prodBitEncoding (prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding
  (listBitEncoding natBitEncoding))) (prodBitEncoding (listBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding) natBitEncoding)) (listBitEncoding natBitEncoding)))
  (prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding
  (listBitEncoding natBitEncoding))) (prodBitEncoding (listBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding) natBitEncoding)) (listBitEncoding natBitEncoding)))

/-- **The bent data of a juxtaposition** as a program. -/
def juxDProgram : Program (BData × BData) BData DD DE := by
  let D : Program (BData × BData) BData DD DE := projectFirst DE DE
  let D' : Program (BData × BData) BData DD DE := projectSecond DE DE
  let pg := prefixGapProgram.comp (((projectSecond GE NL).comp ((projectSecond TL GF).comp D)).fanout
    ((projectSecond TL GF).comp D'))
  let toks := (appendFramedList TKB).comp (((appendFramedList TKB).comp (((projectFirst TL GF).comp D).fanout
    ((projectFirst TL GF).comp D'))).fanout (constant DD TL [(4, [])]))
  exact toks.fanout (((appendFramedList GP).comp (((projectFirst GE NL).comp ((projectSecond TL GF).comp D)).fanout
    ((projectFirst GE NL).comp pg))).fanout ((projectSecond GE NL).comp pg))

/-- The juxtaposition program computes the juxtaposition of stack data. -/
theorem juxDProgram_run (D D' : BData) : juxDProgram.run (D, D') = juxD D D' := by
  simp (config := { zetaDelta := true }) only [juxDProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, prefixGapProgram_run', appendFramedList_run, constant_run]
  rfl

local notation "DDs" => prodBitEncoding (prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding
  (listBitEncoding natBitEncoding))) (prodBitEncoding (listBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding) natBitEncoding)) (listBitEncoding natBitEncoding)))
  (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

/-- The entry of a descriptor list at a fixed index. -/
def dAtB {I : Type} {IE : BitEncoding I} (i : ℕ) (d : Program I (List ℕ) IE NL) : Program I ℕ IE NB :=
  (selectFramedListGetD NB 0).comp ((constant IE NB i).fanout d)

/-- The program `dAtB i d` returns the `i`-th entry of the output of `d`, with default `0`. -/
@[simp] theorem dAtB_run {I : Type} {IE : BitEncoding I} (i : ℕ) (d : Program I (List ℕ) IE NL) (x : I) :
    (dAtB i d).run x = (d.run x).getD i 0 := by
  simp [dAtB, selectFramedListGetD_run, List.getD_eq_getElem?_getD]

/-- **The bent data of a composition** as a program. -/
def compDProgram : Program (BData × BDesc) BData DDs DE := by
  let D : Program (BData × BDesc) BData DDs DE := projectFirst DE DB
  let tag : Program (BData × BDesc) ℕ DDs NB := (projectFirst NB NL).comp (projectSecond DE DB)
  let dl : Program (BData × BDesc) (List ℕ) DDs NL := (projectSecond NB NL).comp (projectSecond DE DB)
  let args := (dAtB 0 dl).fanout (dAtB 1 dl)
  let g := (growDProgram X).comp (D.fanout args)
  let r := (readDProgram X).comp (D.fanout args)
  let is := fun v : ℕ => equal.comp (tag.fanout (constant DDs NB v))
  exact (selectByBool DE).comp ((is 7).fanout (g.fanout ((selectByBool DE).comp ((is 8).fanout (r.fanout D)))))

/-- The composition program computes the composition of stack data. -/
theorem compDProgram_run (D : BData) (d : BDesc) : (compDProgram X).run (D, d) = compD X D d := by
  simp (config := { zetaDelta := true }) only [compDProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, dAtB_run, growDProgram_run, readDProgram_run, equal_run,
    constant_run, selectByBool_run, compD, decide_eq_true_eq]

local notation "DB2" => prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
  (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

/-- **The descriptor of a tensor product** as a program. -/
def tensBProgram : Program (BDesc × BDesc) BDesc DB2 DB := by
  let df : Program (BDesc × BDesc) BDesc DB2 DB := projectFirst DB DB
  let dg : Program (BDesc × BDesc) BDesc DB2 DB := projectSecond DB DB
  let tf := (projectFirst NB NL).comp df
  let tg := (projectFirst NB NL).comp dg
  let lf := (projectSecond NB NL).comp df
  let lg := (projectSecond NB NL).comp dg
  let isP := fun (t : Program (BDesc × BDesc) ℕ DB2 NB) (v : ℕ) => equal.comp (t.fanout (constant DB2 NB v))
  let both := fun (a b : ℕ) => andBoolProgram.comp ((isP tf a).fanout (isP tg b))
  let mk := fun (tag : ℕ) (xs : List (Program (BDesc × BDesc) ℕ DB2 NB)) =>
    (constant DB2 NB tag).fanout (listFixedPrograms DB2 NB xs)
  let sel := selectByBool DB
  let c8 := sel.comp ((both 6 1).fanout ((mk 8 [dAtB 0 lf, dAtB 1 lf]).fanout (mk 4 [])))
  let c7 := sel.comp ((both 5 1).fanout ((mk 7 [dAtB 0 lf, dAtB 1 lf]).fanout c8))
  let c6 := sel.comp ((both 1 2).fanout ((mk 6 [dAtB 0 lf, dAtB 0 lg]).fanout c7))
  exact sel.comp ((both 1 0).fanout ((mk 5 [dAtB 0 lf, dAtB 0 lg]).fanout c6))

/-- The tensor program computes the tensor of descriptions. -/
theorem tensBProgram_run (df dg : BDesc) : tensBProgram.run (df, dg) = tensB df dg := by
  simp (config := { zetaDelta := true }) only [tensBProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, dAtB_run, constant_run, listFixedPrograms_run, List.map_cons,
    List.map_nil, equal_run, andBoolProgram_run, selectByBool_run, tensB, Bool.and_eq_true,
    decide_eq_true_eq]

/-- **The descriptor of a leaf token** as a program. -/
def leafBProgram : Program ExprToken BDesc TKB DB := by
  let tag : Program ExprToken ℕ TKB NB := projectFirst NB NL
  let pl : Program ExprToken (List ℕ) TKB NL := projectSecond NB NL
  let is := fun v : ℕ => equal.comp (tag.fanout (constant TKB NB v))
  let mk := fun (t : ℕ) (xs : List (Program ExprToken ℕ TKB NB)) =>
    (constant TKB NB t).fanout (listFixedPrograms TKB NB xs)
  let sel := selectByBool DB
  exact sel.comp ((is 0).fanout ((mk 0 [dAtB 0 pl]).fanout (sel.comp ((is 1).fanout
    ((mk 1 [(lengthFramedList NB).comp pl]).fanout (sel.comp ((is 2).fanout ((mk 2 [dAtB 0 pl]).fanout
      (mk 9 [])))))))))

/-- The leaf program computes the description of a token. -/
theorem leafBProgram_run (tok : ExprToken) : leafBProgram.run tok = leafB tok := by
  simp (config := { zetaDelta := true }) only [leafBProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, dAtB_run, constant_run, listFixedPrograms_run, List.map_cons,
    List.map_nil, equal_run, lengthFramedList_run, selectByBool_run, leafB, decide_eq_true_eq]

local notation "EB" => prodBitEncoding (prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding
  (listBitEncoding natBitEncoding))) (prodBitEncoding (listBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding) natBitEncoding)) (listBitEncoding natBitEncoding)))
  (prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)) natBitEncoding)
local notation "SB" => listBitEncoding (prodBitEncoding (prodBitEncoding (listBitEncoding (prodBitEncoding
  natBitEncoding (listBitEncoding natBitEncoding))) (prodBitEncoding (listBitEncoding (prodBitEncoding
  (listBitEncoding natBitEncoding) natBitEncoding)) (listBitEncoding natBitEncoding)))
  (prodBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)) natBitEncoding))

/-- **One token of the bent printer** as a program. -/
def bstepProgram : Program (List BEntry × ExprToken) (List BEntry) (prodBitEncoding SB TKB) SB := by
  let I := prodBitEncoding SB TKB
  let st : Program (List BEntry × ExprToken) (List BEntry) I SB := projectFirst SB TKB
  let tok : Program (List BEntry × ExprToken) ExprToken I TKB := projectSecond SB TKB
  let tag := (projectFirst NB NL).comp tok
  let e0 := (selectFramedListGetD EB emptyE).comp ((constant I NB 0).fanout st)
  let e1 := (selectFramedListGetD EB emptyE).comp ((constant I NB 1).fanout st)
  let D0 := (projectFirst DE (prodBitEncoding DB NB)).comp e0
  let D1 := (projectFirst DE (prodBitEncoding DB NB)).comp e1
  let d0 := (projectFirst DB NB).comp ((projectSecond DE (prodBitEncoding DB NB)).comp e0)
  let d1 := (projectFirst DB NB).comp ((projectSecond DE (prodBitEncoding DB NB)).comp e1)
  let n0 := (projectSecond DB NB).comp ((projectSecond DE (prodBitEncoding DB NB)).comp e0)
  let n1 := (projectSecond DB NB).comp ((projectSecond DE (prodBitEncoding DB NB)).comp e1)
  let rest := (dropVariableFramedList EB).comp ((constant I NB 2).fanout st)
  let cnt := add.comp ((add.comp (n1.fanout n0)).fanout (constant I NB 1))
  let compE := ((compDProgram X).comp (D1.fanout d0)).fanout
    (((constant I NB 3).fanout ((singletonFramedList NB).comp n1)).fanout cnt)
  let tensE := (juxDProgram.comp (D1.fanout D0)).fanout ((tensBProgram.comp (d1.fanout d0)).fanout cnt)
  let leafD := leafBProgram.comp tok
  let stateE := ((stateDProgram X).comp (dAtB 0 ((projectSecond NB NL).comp tok))).fanout
    (leafD.fanout (constant I NB 1))
  let otherE := (constant I DE ([], ([], []))).fanout (leafD.fanout (constant I NB 1))
  let push := fun (e : Program (List BEntry × ExprToken) BEntry I EB) => (consFramedList EB).comp (e.fanout st)
  let join := fun (e : Program (List BEntry × ExprToken) BEntry I EB) => (consFramedList EB).comp (e.fanout rest)
  let is := fun v : ℕ => equal.comp (tag.fanout (constant I NB v))
  let sel := selectByBool SB
  exact sel.comp ((is 3).fanout ((join compE).fanout (sel.comp ((is 4).fanout ((join tensE).fanout
    (sel.comp ((is 0).fanout ((push stateE).fanout (push otherE)))))))))

/-- The step program computes one step of the stack reading. -/
theorem bstepProgram_run (st : List BEntry) (tok : ExprToken) :
    (bstepProgram X).run (st, tok) = bstep X st tok := by
  simp (config := { zetaDelta := true }) only [bstepProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, dAtB_run, constant_run, selectFramedListGetD_run,
    dropVariableFramedList_run, compDProgram_run, juxDProgram_run, tensBProgram_run, leafBProgram_run,
    stateDProgram_run, add_run, singletonFramedList_run, consFramedList_run, equal_run, selectByBool_run,
    decide_eq_true_eq]
  unfold bstep
  by_cases h3 : tok.1 = 3
  · simp [h3]
  · by_cases h4 : tok.1 = 4
    · simp [h4]
    · by_cases h0 : tok.1 = 0
      · simp [h0]
      · simp [h0, h3, h4]

end BentFold

end SymPlGH.Evaluation.Odd.Record
