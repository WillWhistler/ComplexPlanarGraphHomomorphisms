module

public import SymPlGH.Even.Direct.DerivedExprTablesEq
public import SymPlGH.Even.Direct.TrackNodesExprProg
public import SymPlGH.Even.Direct.DerivedCutsProgram

/-!
# The tables of the expressions of the decorated replay as a program

See Section 14. The tables of the expressions of the decorated replay (`derivedExprTables`) are
computed from the state and
the cuts of the recipe datum (`derivedExprTablesProgram`): the windows from the windows of the word program of the
drawing, of the drawing with its strand starts cut and of the drawing with the cuts of the recipe datum; the nodes and
the spines of the copies from the word program of the drawing and the sizes of its trees; the ends from the replay of
the starts with its wrappers; the addresses, the cuts and the strand starts as before (`derivedExprTablesProgram_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct.TrackW

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (WInfo WIB wIsB winfo tableAddr windowsOf windowsOf_getD windowsProgram
  windowsProgram_run NB BB PB tableB sSB CodeB EndsB cutsProgram cutsProgram_run drawingProgProgram
  drawingProgProgram_run drawingAddrProgram drawingAddrProgram_run tableAddr_drawingAddrTable labelStartsProgram
  labelStartsProgram_run eraseProgram eraseProgram_run endsProgram endsProgram_run spineProgram spineProgram_run
  wordNodeCodeProgram wordNodeCodeProgram_run ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run zipP zipP_run flatMapWithProgram flatMapWithProgram_run lookupDP lookupDP_run enumProgram enumProgram_run takeP takeP_run)
open SymPlGH.Record.Direct.DerivedProg (SCB stP cutsInProgram derivedLenProgram derivedLenProgram_run
  derivedStartsProgram derivedStartsProgram_run derivedCutsTableProgram derivedCutsTable_eq wordsP wordsP_run
  ribbonsP ribbonsP_run recipeAddrsProgram recipeAddrsProgram_run derivedRaTableProgram derivedRa_program
  wrapperTableProgram treeSizesProgram treeSizesProgram_run ribbonShadowProgram ribbonShadowProgram_run shadowCutsProgram
  shadowCutsProgram_run derivedCutTriplesProgram derivedCutTriplesProgram_run raTableProgram raTableProgram_run)
open SymPlGH.Record.Direct.CompileProg (spineProgram spineProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run addP addP_run subP subP_run appP appP_run ltP ltP_run)
open SymPlGH.Complexity.Structured (encodeAsBits encodeAsBits_run)

/-! ## The programs on the drawing -/

/-- The word program of the drawing of the input. -/
def wsIn : Program (MacroState × List StrandStart) WordProgram SCB (listBitEncoding wordNodeBits) := wordsP.comp stP

/-- The windows of the word program of the drawing. -/
def drawWinsProgram (b : ℕ) : Program (MacroState × List StrandStart) (List WInfo) SCB wIsB := (windowsProgram b).comp wsIn

/-- **The drawing with its strand starts cut.** -/
def drawStartsCutProgram : Program (MacroState × List StrandStart) (DecoProgram × List (ℕ × ℕ × ℕ)) SCB
    CompileProg.cutOutB :=
  let ps : Program _ DecoProgram SCB decoProgramBits :=
    appP (drawingProgProgram.comp stP) (constant _ decoProgramBits [DecoNode.empty])
  cutsProgram.comp (ps.fanout ((drawingAddrProgram.comp stP).fanout ((labelStartsProgram.comp stP).fanout
    (lengthProgram (drawingProgProgram.comp stP)))))

/-- Running the program `drawStartsCutProgram` on `x` returns the value of `cutStarts` given in the
statement. -/
theorem drawStartsCutProgram_run (x : MacroState × List StrandStart) :
    drawStartsCutProgram.run x = cutStarts (drawingProg x.1).length (drawingAddr x.1)
      (drawingProg x.1 ++ [DecoNode.empty]) (labelStarts x.1) := by
  have haddr : tableAddr (CompileProg.drawingAddrTable x.1) = drawingAddr x.1 :=
    funext fun r => by rw [tableAddr_drawingAddrTable]; rfl
  simp only [drawStartsCutProgram, Program.comp_run, Program.fanout_run, appP_run, constant_run, cutsProgram_run,
    drawingProgProgram_run, drawingAddrProgram_run, labelStartsProgram_run, lengthProgram_run, stP, projectFirst_run, haddr]
  rfl

/-- **The replay of the starts with its wrappers and an empty word, cut at the strand starts** (`shadowStartsCut`). -/
def shadowStartsCutProgram : Program (MacroState × List StrandStart) (DecoProgram × List (ℕ × ℕ × ℕ)) SCB
    CompileProg.cutOutB :=
  let ps : Program _ DecoProgram SCB decoProgramBits :=
    appP (ribbonShadowProgram.comp stP) (constant _ decoProgramBits [DecoNode.empty])
  cutsProgram.comp (ps.fanout ((wrapperTableProgram.comp stP).fanout ((labelStartsProgram.comp stP).fanout
    (lengthProgram (ribbonShadowProgram.comp stP)))))

/-- Running the program `shadowStartsCutProgram` on `x` returns `shadowStartsCut x.1`. -/
theorem shadowStartsCutProgram_run (x : MacroState × List StrandStart) : shadowStartsCutProgram.run x = shadowStartsCut x.1 := by
  simp only [shadowStartsCutProgram, Program.comp_run, Program.fanout_run, appP_run, constant_run, cutsProgram_run,
    ribbonShadowProgram_run, labelStartsProgram_run, lengthProgram_run, stP, projectFirst_run,
    ← DerivedProg.wrapperAddr_program]

/-! ## The windows -/

section Fields

variable (b : ℕ)

/-- The input of the programs of the tables. -/
abbrev XIn := MacroState × List StrandStart

section Lifted

variable {J : Type} {eJ : BitEncoding J} (x : Program J XIn eJ SCB)

/-- The address of the copy of a recipe word, by the table of the copies. -/
def raCP (t : Program J ℕ eJ NB) : Program J ℕ eJ NB :=
  CompileProg.tableAddrProgram.comp (t.fanout (derivedRaTableProgram.comp (stP.comp x)))

/-- Running the program `raCP x t` on `j` returns `derivedRa dd (x.run j).1 (t.run j)`. -/
theorem raCP_run (dd : MacroState → RecipeDatum) (t : Program J ℕ eJ NB) (j : J) :
    (raCP x t).run j = derivedRa dd (x.run j).1 (t.run j) := by
  simp only [raCP, Program.comp_run, Program.fanout_run, CompileProg.tableAddrProgram_run, stP, projectFirst_run]
  rw [derivedRa_program dd]

/-- The window of the drawing at a computed address. -/
def wwinProgram (j : Program J ℕ eJ NB) : Program J WInfo eJ WIB := getDP j ((drawWinsProgram b).comp x) (winfo b [])

/-- Running the program `wwinProgram b x j` on `i` returns `wwin b (x.run i).1 (j.run i)`. -/
theorem wwinProgram_run (j : Program J ℕ eJ NB) (i : J) : (wwinProgram b x j).run i = wwin b (x.run i).1 (j.run i) := by
  simp [wwinProgram, drawWinsProgram, wsIn, wordsP_run, stP, windowsProgram_run]

end Lifted

/-- **The windows at the wrappers of the ribbons**, from the windows of the drawing at the ribbons. -/
def winsWrapProgram : Program XIn (List (ℕ × WInfo)) SCB wTB :=
  let names : Program XIn (List ℕ) SCB CoreProg.nsB := (mapFramedList (projectFirst NB NB)).comp (ribbonsP.comp stP)
  let E := prodBitEncoding NB SCB
  let e : Program (ℕ × XIn) ℕ E NB := entProgram NB
  mapWithProgram names ((CompileProg.tableAddrProgram.comp (e.fanout (inProgram (wrapperTableProgram.comp stP)))).fanout
    (wwinProgram b (inProgram (Program.identity SCB)) (CompileProg.tableAddrProgram.comp (e.fanout (inProgram (ribbonsP.comp stP))))))

/-- Running the wrapper windows program returns the windows of the ribbon words at their wrapper
addresses. -/
theorem winsWrapProgram_run (x : XIn) :
    (winsWrapProgram b).run x = (x.1.1.2.1.map Prod.fst).map fun e => (wrapperAddr x.1 e, wwin b x.1 (x.1.1.address e)) := by
  simp only [winsWrapProgram, mapWithProgram_run, Program.comp_run, mapFramedList_run, ribbonsP_run, stP, projectFirst_run,
    Program.fanout_run, CompileProg.tableAddrProgram_run, entProgram_run, inProgram_run, wwinProgram_run, Program.identity_run,
    List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply, ← DerivedProg.wrapperAddr_program]
  rfl

/-- **The windows at the copies of the recipe words**, from the windows of the drawing at the words. -/
def winsRootProgram : Program XIn (List (ℕ × WInfo)) SCB wTB :=
  mapWithProgram (recipeAddrsProgram.comp stP)
    ((raCP (inProgram (Program.identity SCB)) (entProgram NB)).fanout (wwinProgram b (inProgram (Program.identity SCB)) (entProgram NB)))

/-- Running the program `winsRootProgram b` on `x` returns `(recipeAddrs x.1).map fun t => (derivedRa dd
x.1 t, wwin b x.1 t)`. -/
theorem winsRootProgram_run (dd : MacroState → RecipeDatum) (x : XIn) :
    (winsRootProgram b).run x = (recipeAddrs x.1).map fun t => (derivedRa dd x.1 t, wwin b x.1 t) := by
  simp only [winsRootProgram, mapWithProgram_run, Program.comp_run, recipeAddrsProgram_run, stP, projectFirst_run,
    Program.fanout_run, raCP_run _ dd, wwinProgram_run, entProgram_run, inProgram_run, Program.identity_run]

/-- The node of the drawing at a recipe address. -/
def nodeInProgram : Program (ℕ × XIn) (WordNode ℕ ℕ) (prodBitEncoding NB SCB) wordNodeBits :=
  getDP (entProgram NB) (inProgram wsIn) WordNode.empty

/-- Running the program `nodeInProgram` on `(t, x)` returns `x.1.1.1.getD t .empty`. -/
theorem nodeInProgram_run (t : ℕ) (x : XIn) : nodeInProgram.run (t, x) = x.1.1.1.getD t .empty := by
  rw [nodeInProgram, getDP_run]
  rfl

/-- The entry of the window at the leg of the copy of a recipe word: at a concatenation with an earlier last child. -/
def legEntry (ws : WordProgram) (ra : ℕ → ℕ) (win : ℕ → WInfo) (t : ℕ) : Option (ℕ × WInfo) :=
  match ws.getD t .empty with
  | .cat _ r => if r < t then some (ra t - 1, win r) else none
  | _ => none

/-- **The windows at the legs of the copies of the recipe words**, from the windows of the drawing at the legs. -/
def winsLegProgram : Program XIn (List (ℕ × WInfo)) SCB wTB :=
  let E := prodBitEncoding NB SCB
  let t : Program (ℕ × XIn) ℕ E NB := entProgram NB
  let code : Program (ℕ × XIn) (ℕ × ℕ × ℕ) E CodeB := wordNodeCodeProgram.comp nodeInProgram
  let r : Program (ℕ × XIn) ℕ E NB := (projectSecond NB NB).comp ((projectSecond NB _).comp code)
  let isCat : Program (ℕ × XIn) Bool E BB := equal.comp (((projectFirst NB _).comp code).fanout (natProgram 3))
  let entry : Program (ℕ × XIn) (Option (ℕ × WInfo)) E (optionBitEncoding (prodBitEncoding NB WIB)) :=
    ifProgram (CompileProg.andP isCat (ltP r t))
      ((optionSome _).comp ((subP (raCP (inProgram (Program.identity SCB)) t) (natProgram 1)).fanout
        (wwinProgram b (inProgram (Program.identity SCB)) r)))
      (constant _ _ none)
  (compactOptionFramedList (prodBitEncoding NB WIB) (0, winfo b [])).comp (mapWithProgram (recipeAddrsProgram.comp stP) entry)

/-- Running the program `winsLegProgram b` on `x` returns `(recipeAddrs x.1).filterMap (legEntry x.1.1.1
(derivedRa dd x.1) (wwin b x.1))`. -/
theorem winsLegProgram_run (dd : MacroState → RecipeDatum) (x : XIn) :
    (winsLegProgram b).run x = (recipeAddrs x.1).filterMap (legEntry x.1.1.1 (derivedRa dd x.1) (wwin b x.1)) := by
  simp only [winsLegProgram, Program.comp_run, compactOptionFramedList_run, mapWithProgram_run, recipeAddrsProgram_run, stP,
    projectFirst_run, List.filterMap_map]
  apply List.filterMap_congr rfl
  intro t _
  simp only [Function.comp_apply, id, ifProgram_run, CompileProg.andP_run, Program.comp_run, Program.fanout_run,
    equal_run, natProgram_run, ltP_run, wordNodeCodeProgram_run, nodeInProgram_run, inProgram_run, entProgram_run,
    projectFirst_run, projectSecond_run, optionSome_run, subP_run, raCP_run _ dd, wwinProgram_run, Program.identity_run,
    constant_run]
  unfold legEntry
  cases x.1.1.1.getD t .empty with
  | cat c r => by_cases h : r < t <;> simp [wordNodeCode, h]
  | empty => simp [wordNodeCode]
  | letter a d => cases d <;> simp [wordNodeCode]
  | dual a => simp [wordNodeCode]

/-! ## The spines of the copies -/

/-- **The pieces of the spine of a word of the drawing**, none off the program (`origSpine`). -/
def origSpineProgram : Program (ℕ × XIn) (List ℕ) (prodBitEncoding NB SCB) (listBitEncoding NB) :=
  ifProgram (ltP (entProgram NB) (lengthProgram (inProgram wsIn))) (spineProgram.comp ((inProgram wsIn).fanout (entProgram NB))) (constant _ _ [])

/-- Running the program `origSpineProgram` on `(t, x)` returns `origSpine x.1.1.1 t`. -/
theorem origSpineProgram_run (t : ℕ) (x : XIn) : origSpineProgram.run (t, x) = origSpine x.1.1.1 t := by
  unfold origSpine
  by_cases h : t < x.1.1.1.length
  · simp [origSpineProgram, wsIn, wordsP_run, stP, spineProgram_run, h]
  · simp [origSpineProgram, wsIn, wordsP_run, stP, h]

/-- The sizes of the trees of the drawing. -/
def sizesIn : Program XIn (List ℕ) SCB (listBitEncoding NB) := treeSizesProgram.comp wsIn

/-- Running the program `sizesIn` on `x` returns `treeSizes x.1.1.1`. -/
theorem sizesIn_run (x : XIn) : sizesIn.run x = treeSizes x.1.1.1 := by
  simp [sizesIn, wsIn, wordsP_run, stP, treeSizesProgram_run]

/-- **The pieces of the spine of the copy of a recipe word**: the prefix sums of the sizes of the trees of the pieces of
the spine of the word, from the first address of the copy (`copySpineT`). -/
def copySpineProgram : Program (ℕ × XIn) (List ℕ) (prodBitEncoding NB SCB) (listBitEncoding NB) :=
  let E := prodBitEncoding NB SCB
  let t : Program (ℕ × XIn) ℕ E NB := entProgram NB
  let x : Program (ℕ × XIn) XIn E SCB := projectSecond NB SCB
  let base : Program (ℕ × XIn) ℕ E NB := subP (addP (raCP x t) (natProgram 1)) (getDP t (sizesIn.comp x) 1)
  let ts : Program (ℕ × XIn) (List ℕ) E (listBitEncoding NB) :=
    mapWithProgram origSpineProgram (getDP (entProgram NB) (inProgram (sizesIn.comp x)) 1)
  let k : Program ((ℕ × ℕ) × (ℕ × XIn)) ℕ (prodBitEncoding (prodBitEncoding NB NB) E) NB :=
    (projectFirst NB NB).comp (entProgram (prodBitEncoding NB NB))
  mapWithProgram (enumProgram origSpineProgram) (subP (addP (inProgram base) (CoreProg.sumNP (takeP (addP k (natProgram 1)) (inProgram ts)))) (natProgram 1))

/-- Running the program `copySpineProgram` on `(t, x)` returns `copySpineT dd x.1 t`. -/
theorem copySpineProgram_run (dd : MacroState → RecipeDatum) (t : ℕ) (x : XIn) :
    copySpineProgram.run (t, x) = copySpineT dd x.1 t := by
  simp only [copySpineProgram, mapWithProgram_run, enumProgram_run, Program.comp_run, Program.fanout_run, subP_run, addP_run,
    inProgram_run, entProgram_run, natProgram_run, CoreProg.sumNP_run, takeP_run, projectFirst_run, projectSecond_run, getDP_run,
    raCP_run _ dd, origSpineProgram_run, sizesIn_run]
  rw [CoreProg.map_mapIdx_eq]
  unfold copySpineT
  simp only [getD_treeSizes, map_getD_treeSizes, List.map_take]

/-- **The windows along the spine of the copy of a recipe word**, from the windows of the drawing along the spine. -/
def spineWinsProgram : Program (ℕ × XIn) (List (ℕ × WInfo)) (prodBitEncoding NB SCB) wTB :=
  let F := prodBitEncoding (prodBitEncoding NB NB) (prodBitEncoding NB SCB)
  let q : Program ((ℕ × ℕ) × (ℕ × XIn)) (ℕ × ℕ) F (prodBitEncoding NB NB) := entProgram (prodBitEncoding NB NB)
  mapWithProgram (zipP 0 copySpineProgram origSpineProgram) (((projectFirst NB NB).comp q).fanout
    (wwinProgram b ((projectSecond NB SCB).comp (inProgram (Program.identity _))) ((projectSecond NB NB).comp q)))

/-- Running the spine windows program pairs the copied spine with the windows of the original spine. -/
theorem spineWinsProgram_run (dd : MacroState → RecipeDatum) (t : ℕ) (x : XIn) :
    (spineWinsProgram b).run (t, x) =
      ((copySpineT dd x.1 t).zip (origSpine x.1.1.1 t)).map fun q => (q.1, wwin b x.1 q.2) := by
  simp only [spineWinsProgram, mapWithProgram_run, zipP_run, copySpineProgram_run dd, origSpineProgram_run, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run, entProgram_run, wwinProgram_run, inProgram_run, Program.identity_run]

/-- **The windows along the spines of the copies of the recipe words.** -/
def winsSpineProgram : Program XIn (List (ℕ × WInfo)) SCB wTB := flatMapWithProgram (recipeAddrsProgram.comp stP) (spineWinsProgram b)

/-- Running the windows spine program collects the spine windows of all recipe addresses. -/
theorem winsSpineProgram_run (dd : MacroState → RecipeDatum) (x : XIn) :
    (winsSpineProgram b).run x = (recipeAddrs x.1).flatMap fun t =>
      ((copySpineT dd x.1 t).zip (origSpine x.1.1.1 t)).map fun q => (q.1, wwin b x.1 q.2) := by
  simp only [winsSpineProgram, flatMapWithProgram_run, Program.comp_run, recipeAddrsProgram_run, stP, projectFirst_run,
    spineWinsProgram_run _ dd]

/-! ## The windows at the letter pieces and the ends -/

/-- A strand start with the pieces of its letter. -/
abbrev sPB : BitEncoding (StrandStart × (ℕ × ℕ × ℕ)) := prodBitEncoding sSB CodeB

/-- The address of the letter piece of a strand start, or of a cut. -/
def pieceP {J : Type} {eJ : BitEncoding J} (t : Program J (ℕ × ℕ × ℕ) eJ CodeB) : Program J ℕ eJ NB :=
  (projectFirst NB NB).comp ((projectSecond NB (prodBitEncoding NB NB)).comp t)

/-- Running the program `pieceP t` on `j` returns `(t.run j).2.1`. -/
@[simp] theorem pieceP_run {J : Type} {eJ : BitEncoding J} (t : Program J (ℕ × ℕ × ℕ) eJ CodeB) (j : J) :
    (pieceP t).run j = (t.run j).2.1 := rfl

/-- The pair of two entries of a zip. -/
abbrev PairB : BitEncoding ((StrandStart × (ℕ × ℕ × ℕ)) × (StrandStart × (ℕ × ℕ × ℕ))) := prodBitEncoding sPB sPB

/-- The strand starts of the drawing with the pieces of their letters (`startPieces` of the drawing). -/
def drawStartPiecesProgram : Program XIn (List (StrandStart × (ℕ × ℕ × ℕ))) SCB (listBitEncoding sPB) :=
  zipP (0, 0, 0) (labelStartsProgram.comp stP) ((projectSecond _ _).comp drawStartsCutProgram)

/-- Running the program `drawStartPiecesProgram` on `x` returns `startPieces (fun q => drawingProg q)
drawingAddr x.1`. -/
theorem drawStartPiecesProgram_run (x : XIn) :
    drawStartPiecesProgram.run x = startPieces (fun q => drawingProg q) drawingAddr x.1 := by
  simp only [drawStartPiecesProgram, zipP_run, Program.comp_run, labelStartsProgram_run, stP, projectFirst_run,
    projectSecond_run, drawStartsCutProgram_run]
  rfl

/-- The windows of the drawing cut at its strand starts. -/
def startWinsProgram : Program XIn (List WInfo) SCB wIsB :=
  (windowsProgram b).comp (eraseProgram.comp ((projectFirst _ _).comp drawStartsCutProgram))

/-- Running the program `startWinsProgram b` on `x` returns `windowsOf b (compressWords (fun q =>
drawingProg q) drawingAddr x.1)`. -/
theorem startWinsProgram_run (x : XIn) :
    (startWinsProgram b).run x = windowsOf b (compressWords (fun q => drawingProg q) drawingAddr x.1) := by
  simp only [startWinsProgram, Program.comp_run, windowsProgram_run, eraseProgram_run, projectFirst_run, drawStartsCutProgram_run]
  rfl

/-- **The windows at the letter pieces of the strand starts**, from the windows of the drawing cut at its starts. -/
def winsStartProgram : Program XIn (List (ℕ × WInfo)) SCB wTB :=
  let q : Program (((StrandStart × (ℕ × ℕ × ℕ)) × (StrandStart × (ℕ × ℕ × ℕ))) × XIn) _
      (prodBitEncoding PairB SCB) PairB := entProgram PairB
  mapWithProgram (zipP ((0, 0), (0, 0, 0)) derivedStartsProgram drawStartPiecesProgram)
    ((pieceP ((projectSecond sSB CodeB).comp ((projectFirst sPB sPB).comp q))).fanout
      (getDP (pieceP ((projectSecond sSB CodeB).comp ((projectSecond sPB sPB).comp q))) (inProgram (startWinsProgram b))
        (winfo b [])))

/-- Running the start windows program returns the windows of the start pieces. -/
theorem winsStartProgram_run (x : XIn) :
    (winsStartProgram b).run x = ((derivedStartsProgram.run x).zip (startPieces (fun q => drawingProg q) drawingAddr x.1)).map
      fun q => (q.1.2.2.1, winfo b ((compressWords (fun q => drawingProg q) drawingAddr x.1).word q.2.2.2.1)) := by
  simp only [winsStartProgram, mapWithProgram_run, zipP_run, drawStartPiecesProgram_run, Program.fanout_run, Program.comp_run,
    pieceP_run, projectFirst_run, projectSecond_run, entProgram_run, getDP_run, inProgram_run, startWinsProgram_run]
  apply List.map_congr_left
  intro q _
  rw [windowsOf_getD]

/-- The windows of the drawing cut at the cuts of the recipe datum. -/
def capWinsProgram : Program XIn (List WInfo) SCB wIsB :=
  (windowsProgram b).comp (eraseProgram.comp ((projectFirst _ _).comp shadowCutsProgram))

/-- **The windows at the letter pieces of the cuts**, from the windows of the drawing cut at the cuts. -/
def winsCapProgram : Program XIn (List (ℕ × WInfo)) SCB wTB :=
  let q : Program (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × XIn) _ (prodBitEncoding (prodBitEncoding CodeB CodeB) SCB)
      (prodBitEncoding CodeB CodeB) := entProgram (prodBitEncoding CodeB CodeB)
  mapWithProgram (zipP (0, 0, 0) derivedCutTriplesProgram ((projectSecond _ _).comp shadowCutsProgram))
    ((pieceP ((projectFirst CodeB CodeB).comp q)).fanout
      (getDP (pieceP ((projectSecond CodeB CodeB).comp q)) (inProgram (capWinsProgram b)) (winfo b [])))

/-- Running the cap windows program returns the windows of the cut caps. -/
theorem winsCapProgram_run (x : XIn) :
    (winsCapProgram b).run x = ((derivedCutTriplesProgram.run x).zip (shadowCutsProgram.run x).2).map
      fun q => (q.1.2.1, winfo b ((eraseDecorated (shadowCutsProgram.run x).1).word q.2.2.1)) := by
  simp only [winsCapProgram, mapWithProgram_run, zipP_run, Program.fanout_run, Program.comp_run, pieceP_run, projectFirst_run,
    projectSecond_run, entProgram_run, getDP_run, inProgram_run, capWinsProgram, windowsProgram_run, eraseProgram_run]
  apply List.map_congr_left
  intro q _
  rw [windowsOf_getD]

/-- The ends of the replay of the starts with its wrappers, cut at the strand starts. -/
def shadowEndsProgram : Program XIn (List (Bool × Bool)) SCB EndsB :=
  endsProgram.comp (eraseProgram.comp ((projectFirst _ _).comp shadowStartsCutProgram))

/-- **The ends of the letter pieces of the strand starts**, from the replay of the starts with its wrappers. -/
def endsTP : Program XIn (List (ℕ × Bool)) SCB eTB :=
  let q : Program (((StrandStart × (ℕ × ℕ × ℕ)) × (StrandStart × (ℕ × ℕ × ℕ))) × XIn) _
      (prodBitEncoding PairB SCB) PairB := entProgram PairB
  mapWithProgram (zipP ((0, 0), (0, 0, 0)) derivedStartsProgram
      (zipP (0, 0, 0) (labelStartsProgram.comp stP) ((projectSecond _ _).comp shadowStartsCutProgram)))
    ((pieceP ((projectSecond sSB CodeB).comp ((projectFirst sPB sPB).comp q))).fanout
      ((projectFirst BB BB).comp (getDP (pieceP ((projectSecond sSB CodeB).comp ((projectSecond sPB sPB).comp q)))
        (inProgram shadowEndsProgram) (false, false))))

/-- Running the ends program returns the read ends of the starts. -/
theorem endsTP_run (x : XIn) :
    endsTP.run x = ((derivedStartsProgram.run x).zip ((labelStarts x.1).zip (shadowStartsCut x.1).2)).map
      fun q => (q.1.2.2.1, readEnd (shadowStartsCut x.1).1 q.2.2.2.1) := by
  simp only [endsTP, mapWithProgram_run, zipP_run, Program.fanout_run, Program.comp_run, pieceP_run, projectFirst_run,
    projectSecond_run, entProgram_run, getDP_run, inProgram_run, shadowEndsProgram, endsProgram_run, eraseProgram_run,
    labelStartsProgram_run, stP, shadowStartsCutProgram_run]
  apply List.map_congr_left
  intro q _
  rw [endsOf_readEnd]

/-! ## The nodes and the spines at the copies -/

/-- **The code of the node at the root of the copy of a recipe word** (`copyRootNode`). -/
def copyRootCodeProgram : Program (ℕ × XIn) (ℕ × ℕ × ℕ) (prodBitEncoding NB SCB) CodeB :=
  let E := prodBitEncoding NB SCB
  let t : Program (ℕ × XIn) ℕ E NB := entProgram NB
  let code : Program (ℕ × XIn) (ℕ × ℕ × ℕ) E CodeB := wordNodeCodeProgram.comp nodeInProgram
  let k : Program (ℕ × XIn) ℕ E NB := (projectFirst NB _).comp code
  let u : Program (ℕ × XIn) ℕ E NB := (projectFirst NB NB).comp ((projectSecond NB _).comp code)
  let w : Program (ℕ × XIn) ℕ E NB := (projectSecond NB NB).comp ((projectSecond NB _).comp code)
  let R : Program (ℕ × XIn) ℕ E NB := raCP (projectSecond NB SCB) t
  let R1 : Program (ℕ × XIn) ℕ E NB := subP R (natProgram 1)
  let Tw : Program (ℕ × XIn) ℕ E NB := getDP w (sizesIn.comp (projectSecond NB SCB)) 1
  let isCat : Program (ℕ × XIn) Bool E BB := equal.comp (k.fanout (natProgram 3))
  let isDual : Program (ℕ × XIn) Bool E BB := equal.comp (k.fanout (natProgram 4))
  k.fanout ((ifProgram isCat (ifProgram (ltP u t) (ifProgram (ltP w t) (subP R1 Tw) R1) R) (ifProgram isDual (ifProgram (ltP u t) R1 R) u)).fanout
    (ifProgram isCat (ifProgram (ltP w t) R1 R) w))

/-- Running the program `copyRootCodeProgram` on `(t, x)` returns the value of `wordNodeCode` given in the
statement. -/
theorem copyRootCodeProgram_run (t : ℕ) (x : XIn) :
    copyRootCodeProgram.run (t, x) =
      wordNodeCode (copyRootNode x.1.1.1 t (tableAddr (derivedRaTableProgram.run x.1) t)) := by
  simp only [copyRootCodeProgram, Program.comp_run, Program.fanout_run, ifProgram_run, equal_run, natProgram_run, ltP_run, subP_run,
    getDP_run, wordNodeCodeProgram_run, nodeInProgram_run, projectFirst_run, projectSecond_run, entProgram_run, raCP,
    CompileProg.tableAddrProgram_run, stP, sizesIn_run]
  unfold copyRootNode
  simp only [getD_treeSizes]
  cases x.1.1.1.getD t .empty with
  | cat c r => by_cases hc : c < t <;> by_cases hr : r < t <;> simp [wordNodeCode, hc, hr]
  | empty => simp [wordNodeCode]
  | letter a d => cases d <;> simp [wordNodeCode]
  | dual a => by_cases ha : a < t <;> simp [wordNodeCode, ha]

/-- **The node at the root of the copy of a recipe word.** -/
def copyRootNodeProgram : Program (ℕ × XIn) (WordNode ℕ ℕ) (prodBitEncoding NB SCB) wordNodeBits :=
  CoreProg.nodeOfCodeProgram copyRootCodeProgram
    (fun i => copyRootNode i.2.1.1.1 i.1 (tableAddr (derivedRaTableProgram.run i.2.1) i.1))
    fun i => copyRootCodeProgram_run i.1 i.2

/-- Running the program `copyRootNodeProgram` on `(t, x)` returns `copyRootNode x.1.1.1 t (derivedRa dd
x.1 t)`. -/
theorem copyRootNodeProgram_run (dd : MacroState → RecipeDatum) (t : ℕ) (x : XIn) :
    copyRootNodeProgram.run (t, x) = copyRootNode x.1.1.1 t (derivedRa dd x.1 t) := by
  rw [derivedRa_program dd]
  rfl

/-- **The nodes at the copies of the recipe words.** -/
def nodesTP : Program XIn (List (ℕ × WordNode ℕ ℕ)) SCB nTB :=
  mapWithProgram (recipeAddrsProgram.comp stP) ((raCP (projectSecond NB SCB) (entProgram NB)).fanout copyRootNodeProgram)

/-- Running the nodes program returns the copy root nodes of the recipe addresses. -/
theorem nodesTP_run (dd : MacroState → RecipeDatum) (x : XIn) :
    nodesTP.run x =
      (recipeAddrs x.1).map fun t => (derivedRa dd x.1 t, copyRootNode x.1.1.1 t (derivedRa dd x.1 t)) := by
  simp only [nodesTP, mapWithProgram_run, Program.comp_run, recipeAddrsProgram_run, stP, projectFirst_run,
    Program.fanout_run, raCP_run _ dd, copyRootNodeProgram_run dd, entProgram_run, projectSecond_run]

/-- **The spines at the copies of the recipe words.** -/
def spinesTP : Program XIn (List (ℕ × List ℕ)) SCB STB :=
  mapWithProgram (recipeAddrsProgram.comp stP) ((raCP (projectSecond NB SCB) (entProgram NB)).fanout copySpineProgram)

/-- Running the program `spinesTP` on `x` returns `(recipeAddrs x.1).map fun t => (derivedRa dd x.1
t, copySpineT dd x.1 t)`. -/
theorem spinesTP_run (dd : MacroState → RecipeDatum) (x : XIn) :
    spinesTP.run x = (recipeAddrs x.1).map fun t => (derivedRa dd x.1 t, copySpineT dd x.1 t) := by
  simp only [spinesTP, mapWithProgram_run, Program.comp_run, recipeAddrsProgram_run, stP, projectFirst_run,
    Program.fanout_run, raCP_run _ dd, copySpineProgram_run dd, entProgram_run, projectSecond_run]

/-! ## The tables -/

/-- **The windows at the addresses read by the expressions**: at the wrappers, the copies, their legs and spines, and
the letter pieces of the strand starts and of the cuts. -/
def winsTP : Program XIn (List (ℕ × WInfo)) SCB wTB :=
  appP (appP (appP (appP (appP (winsWrapProgram b) (winsRootProgram b)) (winsLegProgram b)) (winsSpineProgram b)) (winsStartProgram b)) (winsCapProgram b)

/-- The tables from their fields. -/
def ExprTables.ofTuple (t : ETupleT) : ExprTables :=
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2⟩

/-- The fields of the tables of the expressions of the decorated replay. -/
def exprTupleProgram : Program XIn ETupleT SCB eTupleBits :=
  derivedLenProgram.fanout ((wrapperTableProgram.comp stP).fanout ((derivedRaTableProgram.comp stP).fanout
    ((winsTP b).fanout (nodesTP.fanout (spinesTP.fanout (derivedCutsTableProgram.fanout
      (derivedStartsProgram.fanout endsTP)))))))

/-- The encoding of expression tables from their tuple is the encoding of the tuple. -/
theorem encode_ofTuple (t : ETupleT) : exprTablesBits.encode (ExprTables.ofTuple t) = eTupleBits.encode t := rfl

/-- **The tables of the expressions of the decorated replay**, from the state and the cuts of the recipe datum. -/
def derivedExprTablesProgram : Program XIn ExprTables SCB exprTablesBits :=
  Program.ofEncodedWord exprTablesBits ((encodeAsBits eTupleBits).comp (exprTupleProgram b))
    (fun x => ExprTables.ofTuple ((exprTupleProgram b).run x)) fun x => by
      rw [Program.comp_run, encodeAsBits_run, encode_ofTuple]

end Fields

/-! ## The program computes the tables -/

/-- Zipping a list with a related list and reading the pairs through the relation. -/
theorem map_zip_of_forall₂ {α β γ : Type} {R : α → β → Prop} {g : α → β → γ} {h : α → γ}
    {l₁ : List α} {l₂ : List β} (hR : List.Forall₂ R l₁ l₂) (H : ∀ x y, R x y → g x y = h x) :
    (l₁.zip l₂).map (fun q => g q.1 q.2) = l₁.map h := by
  induction hR with
  | nil => rfl
  | cons hxy _ ih => simp only [List.zip_cons_cons, List.map_cons, H _ _ hxy, ih]

variable (dd : MacroState → RecipeDatum) (b : ℕ) (p : MacroState)

/-- **The windows of the program are the windows of the decorated replay at the addresses read**, when the replay of
the starts reproduces the ribbons and the cuts lie on recipe words. -/
theorem winsTP_run (hist : p.StartsHistory) (hcuts : ∀ s ∈ (dd p).cuts, s.1 ∈ recipeAddrs p) :
    (winsTP b).run (p, (dd p).cuts) = (derivedExprTables dd b p).wins := by
  unfold winsTP derivedExprTables derivedWinAddrs
  simp only [appP_run, List.map_append]
  refine congrArg₂ (· ++ ·)
    (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_) ?_) ?_) ?_
  · rw [winsWrapProgram_run]
    dsimp only
    simp only [List.map_map]
    apply List.map_congr_left
    intro r hr
    simp only [Function.comp_apply]
    rw [win_wrapper dd b p hist (List.mem_map_of_mem hr)]
  · rw [winsRootProgram_run b dd, List.map_map]
    dsimp only
    apply List.map_congr_left
    intro t ht
    simp only [Function.comp_apply]
    rw [win_root dd b p ht]
  · rw [winsLegProgram_run b dd, derivedLegAddrs, List.map_filterMap]
    dsimp only
    apply List.filterMap_congr rfl
    intro t ht
    unfold legEntry
    rcases hn : p.1.1.getD t .empty with _ | ⟨a, o⟩ | ⟨c, r⟩ | y
    · rfl
    · rfl
    · by_cases hr : r < t
      · simp only [hr, ite_true, Option.map_some]
        rw [win_leg dd b p ht hn hr]
      · simp only [hr, ite_false, Option.map_none]
    · rfl
  · rw [winsSpineProgram_run b dd, List.map_flatMap]
    dsimp only
    apply List.flatMap_congr
    intro t ht
    rw [spinePieces_derived dd p ht]
    exact map_zip_of_forall₂ (g := fun a j => (a, wwin b p j)) (h := fun a => (a, winfo b ((derivedWords dd p).word a)))
      (win_spine dd b p ht).flip fun a j h => by rw [h]
  · rw [winsStartProgram_run, derivedStartsProgram_run dd p hcuts, List.map_map]
    dsimp only
    exact map_zip_of_forall₂
      (g := fun x y => (x.2.2.1, winfo b ((compressWords (fun q => drawingProg q) drawingAddr p).word y.2.2.1)))
      (h := fun x => (x.2.2.1, winfo b ((derivedWords dd p).word x.2.2.1))) (word_startLetter dd p hist)
      fun x y h => by rw [h]
  · rw [winsCapProgram_run, derivedCutTriplesProgram_run dd p hcuts, shadowCutsProgram_run, List.map_map]
    exact map_zip_of_forall₂
      (g := fun x y => (x.2.1, winfo b ((eraseDecorated (shadowCut p (dd p).cuts)).word y.2.1)))
      (h := fun x => (x.2.1, winfo b ((derivedWords dd p).word x.2.1))) (word_capLetter dd p hcuts)
      fun x y h => by rw [h]

/-- Running the program `DerivedProg.wrapperTableProgram` on `p` returns `idxTable (realProgram
p).length (p.1.2.1.map Prod.fst)`. -/
theorem wrapperTable_run :
    DerivedProg.wrapperTableProgram.run p = idxTable (realProgram p).length (p.1.2.1.map Prod.fst) := by
  rw [DerivedProg.wrapperTableProgram, DerivedProg.idxTableProgram_run, DerivedProg.realLenProgram_run]
  simp only [Program.comp_run, mapFramedList_run, ribbonsP_run]
  rfl

/-- Running the program `derivedRaTableProgram` on `p` returns `raTable (ribbonProgram p).length
(treeSizes p.1.1) (recipeAddrs p)`. -/
theorem derivedRaTable_run :
    derivedRaTableProgram.run p = raTable (ribbonProgram p).length (treeSizes p.1.1) (recipeAddrs p) := by
  rw [derivedRaTableProgram, raTableProgram_run, DerivedProg.ribbonLenProgram_run, Program.comp_run, treeSizesProgram_run,
    wordsP_run, recipeAddrsProgram_run]

/-- **The table of the cuts of the program is the table of the cuts of the decorated replay.** -/
theorem derivedCutsTable_run (hcuts : ∀ s ∈ (dd p).cuts, s.1 ∈ recipeAddrs p) :
    derivedCutsTableProgram.run (p, (dd p).cuts) = (derivedExprTables dd b p).cuts := by
  have hrun : derivedCutsTableProgram.run (p, (dd p).cuts) = (dd p).cuts.map fun s =>
      (s.1, (((dd p).cuts.zip (cutStarts 0 (derivedRa dd p) (derivedChains p (dd p)).1 (dd p).cuts).2).filter
        fun c => decide (c.1.1 = s.1)).map Prod.snd) := by
    simp only [derivedCutsTableProgram, mapWithProgram_run, DerivedProg.cutsOfWordProgram_run, inProgram_run, zipP_run, entProgram_run,
      Program.comp_run, Program.fanout_run, projectFirst_run, cutsInProgram, projectSecond_run,
      derivedCutTriplesProgram_run dd p hcuts]
    rfl
  rw [hrun]
  dsimp only [derivedExprTables, derivedCutsAt]
  rw [List.map_map]
  apply List.map_congr_left
  intro s _
  simp only [Function.comp_apply, DerivedProg.filter_zip_map_snd]

/-- **The program computes the tables of the expressions of the decorated replay** (Lemma 14.34), when the replay of
the starts reproduces the ribbons and the cuts lie on recipe words. -/
theorem derivedExprTablesProgram_run (hist : p.StartsHistory) (hcuts : ∀ s ∈ (dd p).cuts, s.1 ∈ recipeAddrs p) :
    (derivedExprTablesProgram b).run (p, (dd p).cuts) = derivedExprTables dd b p := by
  have hnodes : nodesTP.run (p, (dd p).cuts) = (derivedExprTables dd b p).nodes := by
    rw [nodesTP_run dd]
    dsimp only [derivedExprTables]
    rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    simp only [Function.comp_apply]
    rw [getD_derived_root dd p ht]
  have hspines : spinesTP.run (p, (dd p).cuts) = (derivedExprTables dd b p).spines := by
    rw [spinesTP_run dd]
    dsimp only [derivedExprTables]
    rw [List.map_map]
    apply List.map_congr_left
    intro t ht
    simp only [Function.comp_apply]
    rw [spinePieces_derived dd p ht]
  have hends : endsTP.run (p, (dd p).cuts) = (derivedExprTables dd b p).ends := by
    rw [endsTP_run, derivedStartsProgram_run dd p hcuts]
    dsimp only [derivedExprTables]
    rw [List.map_map]
    exact map_zip_of_forall₂ (g := fun x y => (x.2.2.1, readEnd (shadowStartsCut p).1 y.2.2.1))
      (h := fun x => (x.2.2.1, readEnd (compressDeco (derivedProg dd) wrapperAddr p) x.2.2.1))
      (readEnd_startLetter dd p) fun x y h => by rw [h]
  rw [derivedExprTablesProgram, Program.ofEncodedWord_run]
  simp only [exprTupleProgram, Program.fanout_run, Program.comp_run, ExprTables.ofTuple, stP, projectFirst_run]
  rw [derivedLenProgram_run dd p hcuts, wrapperTable_run, derivedRaTable_run, winsTP_run dd b p hist hcuts, hnodes,
    hspines, derivedCutsTable_run dd b p hcuts, derivedStartsProgram_run dd p hcuts, hends]
  rfl

end SymPlGH.Record.Direct.TrackW
