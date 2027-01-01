module

public import SymPlGH.Even.Direct.CompactSourcesProgram
public import SymPlGH.Even.Direct.CompactNodesProgram
public import SymPlGH.Even.Direct.CompactTerminal
public import SymPlGH.Even.Direct.Route.RouteDeco
public import SymPlGH.Even.Direct.PositionsFarSizes
public import SymPlGH.Even.Direct.DerivedCutsProgram
public import SymPlGH.Even.Direct.CircleCutsProgram

/-!
# The compressed decorated program and its address map as a program

Lemma 14.23 (the strings are stored by reference; the program has polynomial size and is
computed in polynomial time) and Lemma 14.37 (no word is expanded).

From a budget of letters, a state and the cuts of its circles, one program computes the compressed decorated program and
the table of its address map (`compactDecoP`): the straight-line program of the keys (a program `keyP` of the budget
and the state, the budget also bounding the identifiers of the orbits the keys are read from), the sources
(`slpSourcesP`), the images of its nodes (`transNodesP`), the roots of the recipe words (`slpChainsProgram`), the
cuts of the circles and the cuts at the representative starts (`cutsProgram`), and the pairs of addresses of the table
(`phiTable`), the addresses of the decorated replay read off the shadows of its program (`derivedRaTableProgram`,
`derivedCutTriplesProgram`, `derivedLenProgram`, `derivedStartsProgram`). When the budget covers the intervals of copies
and every interval lies in a recipe word, its run is the compressed program and the table (`compactDecoP_run`); at the
respelled terminal state of the route, with a straight-line program of the keys of the recipe words, the compressed
program carries at every address the compilation reads the decorated word of the decorated replay of the route
(`routeCompactDecoP_word`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace KeyRuns

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (NB BB tableB CodeB cutOutB tableAddr tableAddrProgram tableAddrProgram_run
  cutsProgram cutsProgram_run labelStartsProgram labelStartsProgram_run length_cutStarts)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram lengthProgram_run
  flatMapWithProgram flatMapWithProgram_run zipP zipP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run consP consP_run)

/-- The input of the compressed program: a budget of letters, a state and the cuts of its circles. -/
abbrev PcIn := List Unit × (MacroState × List (ℕ × ℕ))

/-- The bit encoding of the input of the compression. -/
abbrev pcInB : BitEncoding PcIn := prodBitEncoding (listBitEncoding unitBitEncoding) (prodBitEncoding macroStateBits
  tableB)

/-- The bit encoding of the compression state. -/
abbrev cStateB : BitEncoding CState := prodBitEncoding decoProgramBits tableB

/-! ## The written recipe words -/

/-- **The written recipe words of the compressed program** as a program: the sources, the images of the nodes of the
straight-line program `keyP` of the budget and the state, and the image of the root of every recipe word. -/
def slpChainsProgram (keyP : Program (List Unit × MacroState) KeySLP circleInB keySLPBits) :
    Program PcIn CState pcInB cStateB :=
  let I := pcInB
  let B : Program _ (List Unit) I (listBitEncoding unitBitEncoding) := projectFirst _ _
  let p : Program _ MacroState I macroStateBits := (projectFirst _ _).comp (projectSecond _ _)
  let S : Program _ KeySLP I keySLPBits := keyP.comp (B.fanout p)
  let nodes : Program _ (List KNode) I (listBitEncoding knodeBits) := (projectFirst _ _).comp S
  let reps : Program _ (List (ℕ × ℕ × ℕ)) I RepsB := (projectFirst _ _).comp ((projectSecond _ _).comp S)
  let roots : Program _ (List (ℕ × ℕ)) I tableB := (projectSecond _ _).comp ((projectSecond _ _).comp S)
  let src : Program _ (DecoProgram × (ℕ × ℕ × ℕ × ℕ)) I (prodBitEncoding decoProgramBits SrcB) :=
    slpSourcesP.comp (B.fanout (p.fanout reps))
  let t : Program _ (DecoProgram × List ℕ) I tStB :=
    transNodesP.comp (((projectFirst _ _).comp src).fanout (((projectSecond _ _).comp src).fanout nodes))
  let body : Program ((ℕ × ℕ) × PcIn) (ℕ × ℕ) (prodBitEncoding (prodBitEncoding NB NB) I) (prodBitEncoding NB NB) :=
    ((projectFirst NB NB).comp (entProgram _)).fanout (getDP ((projectSecond NB NB).comp (entProgram _))
      (inProgram ((projectSecond _ _).comp t)) 0)
  ((projectFirst _ _).comp t).fanout (mapWithProgram roots body)

/-- **The program computes the written recipe words** when the budget covers the intervals of copies and every interval
lies in a recipe word. -/
theorem slpChainsProgram_run (keyP : Program (List Unit × MacroState) KeySLP circleInB keySLPBits) (B : List Unit)
    (p : MacroState) (cuts : List (ℕ × ℕ))
    (hreps : ∀ r ∈ (keyP.run (B, p)).2.1, r.1 ∈ recipeAddrs p ∧ r.2.1 + r.2.2 ≤ (p.1.1.word r.1).length)
    (hB : ((keyP.run (B, p)).2.1.map fun r => r.2.2).sum ≤ B.length) :
    (slpChainsProgram keyP).run (B, (p, cuts)) = slpChains p (keyP.run (B, p)) := by
  simp only [slpChainsProgram, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, mapWithProgram_run,
    entProgram_run, inProgram_run, getDP_run, slpSourcesProgram_run B p _ hreps hB, transNodesProgram_run]
  rfl

/-! ## The table of the addresses -/

/-- The pairs of the components of two lists of triples, as a program. -/
def triplePairsProgram {J : Type} {eJ : BitEncoding J} (ts ts' : Program J (List (ℕ × ℕ × ℕ)) eJ (listBitEncoding CodeB)) :
    Program J (List (ℕ × ℕ)) eJ tableB :=
  let c : Program (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × J) ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))
      (prodBitEncoding (prodBitEncoding CodeB CodeB) eJ) (prodBitEncoding CodeB CodeB) := entProgram _
  let x : Program _ (ℕ × ℕ × ℕ) _ CodeB := (projectFirst _ _).comp c
  let y : Program _ (ℕ × ℕ × ℕ) _ CodeB := (projectSecond _ _).comp c
  let f1 (t : Program (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × J) (ℕ × ℕ × ℕ) (prodBitEncoding (prodBitEncoding CodeB CodeB) eJ)
      CodeB) : Program _ ℕ _ NB := (projectFirst NB _).comp t
  let f2 (t : Program (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × J) (ℕ × ℕ × ℕ) (prodBitEncoding (prodBitEncoding CodeB CodeB) eJ)
      CodeB) : Program _ ℕ _ NB := (projectFirst NB NB).comp ((projectSecond NB _).comp t)
  let f3 (t : Program (((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) × J) (ℕ × ℕ × ℕ) (prodBitEncoding (prodBitEncoding CodeB CodeB) eJ)
      CodeB) : Program _ ℕ _ NB := (projectSecond NB NB).comp ((projectSecond NB _).comp t)
  flatMapWithProgram (zipP (0, 0, 0) ts ts')
    (consP ((f1 x).fanout (f1 y)) (consP ((f2 x).fanout (f2 y)) (singleProgram ((f3 x).fanout (f3 y)))))

/-- Running the program `triplePairsProgram ts ts'` on `j` returns `triplePairs (ts.run j) (ts'.run j)`. -/
@[simp] theorem triplePairsProgram_run {J : Type} {eJ : BitEncoding J}
    (ts ts' : Program J (List (ℕ × ℕ × ℕ)) eJ (listBitEncoding CodeB)) (j : J) :
    (triplePairsProgram ts ts').run j = triplePairs (ts.run j) (ts'.run j) := by
  simp [triplePairsProgram, triplePairs]

/-! ## The compressed program -/

/-- **The compressed decorated program and the table of its address map** as a program (Lemma 14.34), input
`(budget, (state, cuts))`, from a program `keyP` of the straight-line program of the keys from the budget and the
state. -/
def compactDecoP (keyP : Program (List Unit × MacroState) KeySLP circleInB keySLPBits) :
    Program PcIn (DecoProgram × List (ℕ × ℕ)) pcInB (prodBitEncoding decoProgramBits tableB) :=
  let I := pcInB
  let p : Program _ MacroState I macroStateBits := (projectFirst _ _).comp (projectSecond _ _)
  let cuts : Program _ (List (ℕ × ℕ)) I tableB := (projectSecond _ _).comp (projectSecond _ _)
  let C : Program _ CState I cStateB := slpChainsProgram keyP
  let cut1 : Program _ (DecoProgram × List (ℕ × ℕ × ℕ)) I cutOutB :=
    cutsProgram.comp (((projectFirst _ _).comp C).fanout (((projectSecond _ _).comp C).fanout (cuts.fanout (natProgram 0))))
  let P1 : Program _ DecoProgram I decoProgramBits := (projectFirst _ _).comp cut1
  let cut2 : Program _ (DecoProgram × List (ℕ × ℕ × ℕ)) I cutOutB :=
    cutsProgram.comp ((appP P1 (singleProgram (constant I decoNodeBits DecoNode.empty))).fanout
      ((DerivedProg.wrapperTableProgram.comp p).fanout ((labelStartsProgram.comp p).fanout (lengthProgram P1))))
  let pc : Program _ (MacroState × List StrandStart) I (prodBitEncoding macroStateBits tableB) := p.fanout cuts
  let ras : Program _ (List (ℕ × ℕ)) I tableB :=
    mapWithProgram (DerivedProg.recipeAddrsProgram.comp p)
      ((tableAddrProgram.comp ((entProgram NB).fanout (inProgram (DerivedProg.derivedRaTableProgram.comp p)))).fanout
        (tableAddrProgram.comp ((entProgram NB).fanout (inProgram ((projectSecond _ _).comp C)))))
  let dstarts : Program _ (List (ℕ × ℕ × ℕ)) I (listBitEncoding CodeB) :=
    (mapFramedList (projectSecond _ _)).comp (DerivedProg.derivedStartsProgram.comp pc)
  let tbl : Program _ (List (ℕ × ℕ)) I tableB :=
    appP (appP (appP ras (triplePairsProgram (DerivedProg.derivedCutTriplesProgram.comp pc) ((projectSecond _ _).comp cut1)))
      (singleProgram ((DerivedProg.derivedLenProgram.comp pc).fanout (lengthProgram P1))))
      (triplePairsProgram dstarts ((projectSecond _ _).comp cut2))
  ((projectFirst _ _).comp cut2).fanout tbl

/-- **The compressed decorated program** as a program. -/
def compactPcProgram (keyP : Program (List Unit × MacroState) KeySLP circleInB keySLPBits) :
    Program PcIn DecoProgram pcInB decoProgramBits :=
  (projectFirst _ _).comp (compactDecoP keyP)

/-- **The table of the address map** as a program. -/
def compactPhiProgram (keyP : Program (List Unit × MacroState) KeySLP circleInB keySLPBits) :
    Program PcIn (List (ℕ × ℕ)) pcInB tableB :=
  (projectSecond _ _).comp (compactDecoP keyP)

/-- **The program computes the compressed decorated program and the table of its address map** (Lemma 14.34), when the
budget covers the intervals of copies, every interval lies in a recipe word and the cuts of the circles lie on recipe
words. -/
theorem compactDecoP_run (keyP : Program (List Unit × MacroState) KeySLP circleInB keySLPBits)
    (dd : MacroState → RecipeDatum) (B : List Unit) (p : MacroState)
    (hreps : ∀ r ∈ (keyP.run (B, p)).2.1, r.1 ∈ recipeAddrs p ∧ r.2.1 + r.2.2 ≤ (p.1.1.word r.1).length)
    (hB : ((keyP.run (B, p)).2.1.map fun r => r.2.2).sum ≤ B.length)
    (hcuts : ∀ s ∈ (dd p).cuts, s.1 ∈ recipeAddrs p) :
    (compactDecoP keyP).run (B, (p, (dd p).cuts)) =
      (compactDeco p (slpChains p (keyP.run (B, p))) (dd p).cuts,
        phiTable dd p (slpChains p (keyP.run (B, p))) (dd p).cuts) := by
  have hC := slpChainsProgram_run keyP B p (dd p).cuts hreps hB
  have hstarts : (startPieces (derivedProg dd) wrapperAddr p).map (projectSecond CompileProg.sSB CodeB).run =
      derivedStartTriples dd p := by
    show (startPieces (derivedProg dd) wrapperAddr p).map Prod.snd = _
    unfold startPieces derivedStartTriples
    exact List.map_snd_zip (by rw [length_cutStarts])
  have hwa : tableAddr (DerivedProg.wrapperTableProgram.run p) = wrapperAddr p :=
    (DerivedProg.wrapperAddr_program p).symm
  have hra : tableAddr (DerivedProg.derivedRaTableProgram.run p) = derivedRa dd p :=
    (DerivedProg.derivedRa_program dd p).symm
  simp only [compactDecoP, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, hC,
    cutsProgram_run, appP_run, singleProgram_run, constant_run, lengthProgram_run, natProgram_run, labelStartsProgram_run, hwa,
    mapWithProgram_run, entProgram_run, inProgram_run, tableAddrProgram_run, hra, DerivedProg.recipeAddrsProgram_run,
    DerivedProg.derivedCutTriplesProgram_run dd p hcuts, DerivedProg.derivedLenProgram_run dd p hcuts,
    DerivedProg.derivedStartsProgram_run dd p hcuts, mapFramedList_run, hstarts, triplePairsProgram_run]
  rfl

/-! ## The route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

end Route

end KeyRuns

end SymPlGH.Record.Direct
