module

public import SymPlGH.Even.Direct.CompactPhiW
public import SymPlGH.Even.Direct.CompactDecoProgram
public import SymPlGH.Even.Direct.DerivedExprTablesProgram
public import SymPlGH.Even.Direct.Core.CoreWordLens

/-!
# The compressed program with the pieces as a program

Lemma 14.23 (the strings are stored by reference; the program has polynomial size and is
computed in polynomial time) and Lemma 14.37 (no word is expanded).

From a budget of letters, a state and the cuts of its circles, one program computes the compressed program with the
pieces and the table of its address map (`compactDecoWP`): the compressed program and its table (`compactDecoP`), the
pieces of the written recipe words (`pieceEntriesProgram`: the leg of a concatenation and the pieces of the spine, read off
the lengths of the words of the drawing, `legPiecesProgram`, `spineOffsetsProgram`), their slice nodes by the fold of the images
started at the written words (`slicesP`, the client and the size bound of `transNodesP`), and the copies of the pieces
in the decorated replay (`pieceKeysProgram`: the address before the copy of a concatenation and the pieces of the copy of its
spine, `legAddrsProgram`, `copySpineProgram`). There are at most as many pieces of a recipe word as the length of the drawing plus
two (`length_pieceEntries_le`). When the budget covers the intervals of copies and every interval lies in a recipe
word, its run is the compressed program with the pieces and its table (`compactDecoWP_run`); at the route, the program
computed at a straight-line program of the keys carries at every address the expressions read the decorated word of
the decorated replay of the route (`routeCompactDecoWP_ports`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace KeyRuns

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (NB BB tableB CodeB ifProgram ifProgram_run wordNodeCodeProgram wordNodeCodeProgram_run)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run natProgram natProgram_run lengthProgram
  lengthProgram_run flatMapWithProgram flatMapWithProgram_run zipP zipP_run enumProgram enumProgram_run takeP takeP_run dropP dropP_run wordLensProgram
  wordLensProgram_run word_length sumNP sumNP_run)
open SymPlGH.Record.Direct.DerivedProg (SCB)
open SymPlGH.Record.Direct.TrackW (XIn wsIn nodeInProgram nodeInProgram_run origSpineProgram origSpineProgram_run copySpineProgram
  copySpineProgram_run raCP raCP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run subP subP_run ltP ltP_run appP appP_run singleProgram
  singleProgram_run)

/-! ## The number of pieces -/

/-! ## The nodes of the slices -/

/-- **The node of an interval of an earlier node** as a program. -/
def knodeSubProgram {I : Type} {eI : BitEncoding I} (u k l : Program I ℕ eI NB) : Program I KNode eI knodeBits :=
  Program.ofEncodedWord knodeBits ((encodeAsBits knodeCodeBits).comp ((natProgram 2).fanout (u.fanout (k.fanout l))))
    (fun i => .sub (u.run i) (k.run i) (l.run i)) fun i => by
      simp only [Program.comp_run, Program.fanout_run, natProgram_run, encodeAsBits_run]
      rfl

/-- Running the program `knodeSubProgram u k l` on `i` returns `.sub (u.run i) (k.run i) (l.run i)`. -/
@[simp] theorem knodeSubProgram_run {I : Type} {eI : BitEncoding I} (u k l : Program I ℕ eI NB) (i : I) :
    (knodeSubProgram u k l).run i = .sub (u.run i) (k.run i) (l.run i) := rfl

/-- **The fold of the images over the slice nodes** of a list of intervals, from given images: the slices of the
intervals. -/
theorem sliceFoldP_run (Q : DecoProgram) (imgs : List ℕ) (es : List (ℕ × (ℕ × ℕ))) :
    (threadedListFold tStB tEntB transStepClient transConstant 4 trans_prefixBound).run
      ((Q, imgs), (es.mapIdx fun k a => (k, a)).map fun q =>
        (KNode.sub q.1 q.2.2.1 q.2.2.2, ((0, 0, 0, 0) : ℕ × ℕ × ℕ × ℕ))) = sliceRun 0 es (Q, imgs) := by
  have h : ((es.mapIdx fun k a => (k, a)).map fun q =>
      (KNode.sub q.1 q.2.2.1 q.2.2.2, ((0, 0, 0, 0) : ℕ × ℕ × ℕ × ℕ))).foldl (fun s e => transStep e.2 s e.1)
        (Q, imgs) = sliceRun 0 es (Q, imgs) := by
    have hn : (es.mapIdx fun j x => KNode.sub (0 + j) x.2.1 x.2.2) =
        (es.mapIdx fun k a => (k, a)).map fun q => KNode.sub q.1 q.2.2.1 q.2.2.2 := by
      rw [CoreProg.map_mapIdx_eq]
      simp only [Nat.zero_add]
    unfold sliceRun
    rw [hn, List.foldl_map, List.foldl_map]
  exact h

/-! ## The pieces of the recipe words -/

/-- **The leg of a recipe word** as a program (`legPieces`): its offset and its length, read off the lengths of the
words of the drawing. -/
def legPiecesProgram : Program (ℕ × XIn) (List (ℕ × ℕ)) (prodBitEncoding NB SCB) tableB :=
  let E := prodBitEncoding NB SCB
  let t : Program (ℕ × XIn) ℕ E NB := entProgram NB
  let code : Program (ℕ × XIn) (ℕ × ℕ × ℕ) E CodeB := wordNodeCodeProgram.comp nodeInProgram
  let r : Program (ℕ × XIn) ℕ E NB := (projectSecond NB NB).comp ((projectSecond NB _).comp code)
  let isCat : Program (ℕ × XIn) Bool E BB := equal.comp (((projectFirst NB _).comp code).fanout (natProgram 3))
  let lens : Program (ℕ × XIn) (List ℕ) E (listBitEncoding NB) := wordLensProgram.comp (inProgram wsIn)
  ifProgram (CompileProg.andP isCat (ltP r t))
    (singleProgram ((subP (getDP t lens 0) (getDP r lens 0)).fanout (getDP r lens 0))) (constant _ _ [])

/-- Running the program `legPiecesProgram` on `(t, x)` returns `legPieces x.1.1.1 t`. -/
theorem legPiecesProgram_run (t : ℕ) (x : XIn) : legPiecesProgram.run (t, x) = legPieces x.1.1.1 t := by
  simp only [legPiecesProgram, ifProgram_run, CompileProg.andP_run, Program.comp_run, Program.fanout_run, equal_run, natProgram_run,
    ltP_run, wordNodeCodeProgram_run, nodeInProgram_run, entProgram_run, inProgram_run, projectFirst_run, projectSecond_run,
    singleProgram_run, subP_run, getDP_run, wordLensProgram_run, constant_run, wsIn, DerivedProg.wordsP_run, DerivedProg.stP]
  unfold legPieces
  cases x.1.1.1.getD t .empty with
  | cat c r => by_cases h : r < t <;> simp [wordNodeCode, h, word_length]
  | empty => simp [wordNodeCode]
  | letter a d => cases d <;> simp [wordNodeCode]
  | dual a => simp [wordNodeCode]

/-- **The pieces of the spine of a recipe word** as a program (`spineOffsets`): each with the sum of the lengths of the
earlier pieces and its length. -/
def spineOffsetsProgram : Program (ℕ × XIn) (List (ℕ × ℕ)) (prodBitEncoding NB SCB) tableB :=
  let E := prodBitEncoding NB SCB
  let lens : Program (ℕ × XIn) (List ℕ) E (listBitEncoding NB) := wordLensProgram.comp (inProgram wsIn)
  let ls : Program (ℕ × XIn) (List ℕ) E (listBitEncoding NB) := mapWithProgram origSpineProgram (getDP (entProgram NB) (inProgram lens) 0)
  let F := prodBitEncoding (prodBitEncoding NB NB) E
  let k : Program ((ℕ × ℕ) × (ℕ × XIn)) ℕ F NB := (projectFirst NB NB).comp (entProgram (prodBitEncoding NB NB))
  let y : Program ((ℕ × ℕ) × (ℕ × XIn)) ℕ F NB := (projectSecond NB NB).comp (entProgram (prodBitEncoding NB NB))
  mapWithProgram (enumProgram origSpineProgram) ((sumNP (takeP k (inProgram ls))).fanout (getDP y (inProgram lens) 0))

/-- Running the program `spineOffsetsProgram` on `(t, x)` returns `spineOffsets x.1.1.1 t`. -/
theorem spineOffsetsProgram_run (t : ℕ) (x : XIn) : spineOffsetsProgram.run (t, x) = spineOffsets x.1.1.1 t := by
  simp only [spineOffsetsProgram, mapWithProgram_run, enumProgram_run, Program.comp_run, Program.fanout_run, sumNP_run, takeP_run,
    inProgram_run, entProgram_run, projectFirst_run, projectSecond_run, getDP_run, wordLensProgram_run, origSpineProgram_run, wsIn,
    DerivedProg.wordsP_run, DerivedProg.stP]
  rw [CoreProg.map_mapIdx_eq]
  unfold spineOffsets
  simp only [word_length, List.map_take]

/-- **The pieces of a recipe word** as a program (`wordPieces`). -/
def wordPiecesProgram : Program (ℕ × XIn) (List (ℕ × ℕ)) (prodBitEncoding NB SCB) tableB :=
  appP legPiecesProgram spineOffsetsProgram

/-- Running the program `wordPiecesProgram` on `(t, x)` returns `wordPieces x.1.1.1 t`. -/
theorem wordPiecesProgram_run (t : ℕ) (x : XIn) : wordPiecesProgram.run (t, x) = wordPieces x.1.1.1 t := by
  simp only [wordPiecesProgram, appP_run, legPiecesProgram_run, spineOffsetsProgram_run]
  rfl

/-- **The address of the copy of the leg of a recipe word** as a program (`legAddrs`): the address before its copy. -/
def legAddrsProgram : Program (ℕ × XIn) (List ℕ) (prodBitEncoding NB SCB) (listBitEncoding NB) :=
  let E := prodBitEncoding NB SCB
  let t : Program (ℕ × XIn) ℕ E NB := entProgram NB
  let code : Program (ℕ × XIn) (ℕ × ℕ × ℕ) E CodeB := wordNodeCodeProgram.comp nodeInProgram
  let r : Program (ℕ × XIn) ℕ E NB := (projectSecond NB NB).comp ((projectSecond NB _).comp code)
  let isCat : Program (ℕ × XIn) Bool E BB := equal.comp (((projectFirst NB _).comp code).fanout (natProgram 3))
  ifProgram (CompileProg.andP isCat (ltP r t)) (singleProgram (subP (raCP (projectSecond NB SCB) t) (natProgram 1)))
    (constant _ _ [])

/-- Running the program `legAddrsProgram` on `(t, x)` returns `legAddrs dd x.1 t`. -/
theorem legAddrsProgram_run (dd : MacroState → RecipeDatum) (t : ℕ) (x : XIn) :
    legAddrsProgram.run (t, x) = legAddrs dd x.1 t := by
  simp only [legAddrsProgram, ifProgram_run, CompileProg.andP_run, Program.comp_run, Program.fanout_run, equal_run, natProgram_run,
    ltP_run, wordNodeCodeProgram_run, nodeInProgram_run, entProgram_run, projectFirst_run, projectSecond_run, singleProgram_run,
    subP_run, raCP_run _ dd, constant_run]
  unfold legAddrs
  cases x.1.1.1.getD t .empty with
  | cat c r => by_cases h : r < t <;> simp [wordNodeCode, h]
  | empty => simp [wordNodeCode]
  | letter a d => cases d <;> simp [wordNodeCode]
  | dual a => simp [wordNodeCode]

/-- **The addresses of the copies of the pieces of a recipe word** as a program (`pieceAddrs`). -/
def pieceAddrsProgram : Program (ℕ × XIn) (List ℕ) (prodBitEncoding NB SCB) (listBitEncoding NB) :=
  appP legAddrsProgram copySpineProgram

/-- Running the program `pieceAddrsProgram` on `(t, x)` returns `pieceAddrs dd x.1 t`. -/
theorem pieceAddrsProgram_run (dd : MacroState → RecipeDatum) (t : ℕ) (x : XIn) :
    pieceAddrsProgram.run (t, x) = pieceAddrs dd x.1 t := by
  simp only [pieceAddrsProgram, appP_run, legAddrsProgram_run dd, copySpineProgram_run dd]
  rfl

/-! ## The program -/

/-- The state and the cuts of the input. -/
def stateCutsProgram : Program PcIn XIn pcInB SCB :=
  ((projectFirst _ _).comp (projectSecond _ _)).fanout ((projectSecond _ _).comp (projectSecond _ _))

/-- Running the program `stateCutsProgram` on `(B, (p, cuts))` returns `(p, cuts)`. -/
@[simp] theorem stateCutsProgram_run (B : List Unit) (p : MacroState) (cuts : List (ℕ × ℕ)) :
    stateCutsProgram.run (B, (p, cuts)) = (p, cuts) := rfl

/-- **The pieces of the written recipe words** as a program (`pieceEntries`): the address of the written word and the
interval of every piece. -/
def pieceEntriesProgram (keyP : Program (List Unit × MacroState) KeySLP circleInB keySLPBits) :
    Program PcIn (List (ℕ × (ℕ × ℕ))) pcInB (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB))) :=
  let F := prodBitEncoding (prodBitEncoding NB NB) pcInB
  let e : Program ((ℕ × ℕ) × PcIn) (ℕ × ℕ) F (prodBitEncoding NB NB) := entProgram _
  let pair : Program ((ℕ × ℕ) × ((ℕ × ℕ) × PcIn)) (ℕ × (ℕ × ℕ)) (prodBitEncoding (prodBitEncoding NB NB) F)
      (prodBitEncoding NB (prodBitEncoding NB NB)) :=
    (inProgram ((projectSecond NB NB).comp e)).fanout (entProgram _)
  flatMapWithProgram ((projectSecond _ _).comp (slpChainsProgram keyP))
    (mapWithProgram (wordPiecesProgram.comp (((projectFirst NB NB).comp e).fanout (inProgram stateCutsProgram))) pair)

/-- For in-range representatives, running the piece entries program returns the piece entries of the
state. -/
theorem pieceEntriesProgram_run (keyP : Program (List Unit × MacroState) KeySLP circleInB keySLPBits) (B : List Unit)
    (p : MacroState) (cuts : List (ℕ × ℕ))
    (hreps : ∀ r ∈ (keyP.run (B, p)).2.1, r.1 ∈ recipeAddrs p ∧ r.2.1 + r.2.2 ≤ (p.1.1.word r.1).length)
    (hB : ((keyP.run (B, p)).2.1.map fun r => r.2.2).sum ≤ B.length) :
    (pieceEntriesProgram keyP).run (B, (p, cuts)) = pieceEntries p (slpChains p (keyP.run (B, p))) := by
  simp only [pieceEntriesProgram, flatMapWithProgram_run, mapWithProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, entProgram_run, inProgram_run, stateCutsProgram_run, wordPiecesProgram_run, slpChainsProgram_run keyP B p cuts hreps hB]
  rfl

/-- **The copies of the pieces of the written recipe words** as a program (`pieceKeys`). -/
def pieceKeysProgram (keyP : Program (List Unit × MacroState) KeySLP circleInB keySLPBits) :
    Program PcIn (List ℕ) pcInB (listBitEncoding NB) :=
  let F := prodBitEncoding (prodBitEncoding NB NB) pcInB
  let e : Program ((ℕ × ℕ) × PcIn) (ℕ × ℕ) F (prodBitEncoding NB NB) := entProgram _
  flatMapWithProgram ((projectSecond _ _).comp (slpChainsProgram keyP))
    (pieceAddrsProgram.comp (((projectFirst NB NB).comp e).fanout (inProgram stateCutsProgram)))

/-- For in-range representatives, running the piece keys program returns the piece keys of the
state. -/
theorem pieceKeysProgram_run (keyP : Program (List Unit × MacroState) KeySLP circleInB keySLPBits)
    (dd : MacroState → RecipeDatum) (B : List Unit) (p : MacroState) (cuts : List (ℕ × ℕ))
    (hreps : ∀ r ∈ (keyP.run (B, p)).2.1, r.1 ∈ recipeAddrs p ∧ r.2.1 + r.2.2 ≤ (p.1.1.word r.1).length)
    (hB : ((keyP.run (B, p)).2.1.map fun r => r.2.2).sum ≤ B.length) :
    (pieceKeysProgram keyP).run (B, (p, cuts)) = pieceKeys dd p (slpChains p (keyP.run (B, p))) := by
  simp only [pieceKeysProgram, flatMapWithProgram_run, Program.comp_run, Program.fanout_run, projectFirst_run,
    projectSecond_run, entProgram_run, inProgram_run, stateCutsProgram_run, pieceAddrsProgram_run dd, slpChainsProgram_run keyP B p cuts hreps hB]
  rfl

/-- **The slice nodes of the pieces** as a program: the fold of the images over the slice nodes of the pieces, from
the compressed program and the addresses of the written words. -/
def slicesP (keyP : Program (List Unit × MacroState) KeySLP circleInB keySLPBits) :
    Program PcIn (DecoProgram × List ℕ) pcInB tStB :=
  let es : Program PcIn (List (ℕ × (ℕ × ℕ))) pcInB (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB NB))) :=
    pieceEntriesProgram keyP
  let H := prodBitEncoding (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) pcInB
  let q : Program ((ℕ × (ℕ × (ℕ × ℕ))) × PcIn) (ℕ × (ℕ × (ℕ × ℕ))) H
      (prodBitEncoding NB (prodBitEncoding NB (prodBitEncoding NB NB))) := entProgram _
  let kn : Program ((ℕ × (ℕ × (ℕ × ℕ))) × PcIn) (ℕ × ℕ) H (prodBitEncoding NB NB) :=
    (projectSecond NB _).comp ((projectSecond NB _).comp q)
  let node : Program ((ℕ × (ℕ × (ℕ × ℕ))) × PcIn) (KNode × (ℕ × ℕ × ℕ × ℕ)) H tEntB :=
    (knodeSubProgram ((projectFirst NB _).comp q) ((projectFirst NB NB).comp kn) ((projectSecond NB NB).comp kn)).fanout
      (constant _ SrcB (0, 0, 0, 0))
  let imgs0 : Program PcIn (List ℕ) pcInB (listBitEncoding NB) :=
    mapWithProgram es ((projectFirst NB _).comp (entProgram (prodBitEncoding NB (prodBitEncoding NB NB))))
  (threadedListFold tStB tEntB transStepClient transConstant 4 trans_prefixBound).comp
    (((compactPcProgram keyP).fanout imgs0).fanout (mapWithProgram (enumProgram es) node))

/-- For in-range representatives, running the slices program returns the slices of the state. -/
theorem slicesP_run (keyP : Program (List Unit × MacroState) KeySLP circleInB keySLPBits)
    (dd : MacroState → RecipeDatum) (B : List Unit) (p : MacroState)
    (hreps : ∀ r ∈ (keyP.run (B, p)).2.1, r.1 ∈ recipeAddrs p ∧ r.2.1 + r.2.2 ≤ (p.1.1.word r.1).length)
    (hB : ((keyP.run (B, p)).2.1.map fun r => r.2.2).sum ≤ B.length)
    (hcuts : ∀ s ∈ (dd p).cuts, s.1 ∈ recipeAddrs p) :
    (slicesP keyP).run (B, (p, (dd p).cuts)) = sliceFold (compactDeco p (slpChains p (keyP.run (B, p))) (dd p).cuts)
      (pieceEntries p (slpChains p (keyP.run (B, p)))) := by
  have hPc : (compactPcProgram keyP).run (B, (p, (dd p).cuts)) =
      compactDeco p (slpChains p (keyP.run (B, p))) (dd p).cuts := by
    simp only [compactPcProgram, Program.comp_run, projectFirst_run, compactDecoP_run keyP dd B p hreps hB hcuts]
  simp only [slicesP, Program.comp_run, Program.fanout_run, mapWithProgram_run, enumProgram_run, entProgram_run, projectFirst_run,
    projectSecond_run, knodeSubProgram_run, constant_run, hPc, pieceEntriesProgram_run keyP B p (dd p).cuts hreps hB]
  unfold sliceFold
  exact sliceFoldP_run _ _ _

/-- **The compressed program with the pieces and the table of its address map** as a program (Lemma 14.34), input
`(budget, (state, cuts))`: the slice nodes of the pieces after the compressed program, and the table of
`compactDecoP` followed by the copies of the pieces paired with their slice nodes. -/
def compactDecoWP (keyP : Program (List Unit × MacroState) KeySLP circleInB keySLPBits) :
    Program PcIn (DecoProgram × List (ℕ × ℕ)) pcInB (prodBitEncoding decoProgramBits tableB) :=
  let t : Program PcIn (DecoProgram × List ℕ) pcInB tStB := slicesP keyP
  ((projectFirst _ _).comp t).fanout (appP (compactPhiProgram keyP)
    (zipP 0 (pieceKeysProgram keyP) (dropP (lengthProgram (pieceEntriesProgram keyP)) ((projectSecond _ _).comp t))))

/-- **The compressed program with the pieces** as a program. -/
def compactPcWP (keyP : Program (List Unit × MacroState) KeySLP circleInB keySLPBits) :
    Program PcIn DecoProgram pcInB decoProgramBits :=
  (projectFirst _ _).comp (compactDecoWP keyP)

/-- **The table of the address map with the pieces** as a program. -/
def compactPhiWP (keyP : Program (List Unit × MacroState) KeySLP circleInB keySLPBits) :
    Program PcIn (List (ℕ × ℕ)) pcInB tableB :=
  (projectSecond _ _).comp (compactDecoWP keyP)

/-- **The program computes the compressed program with the pieces and the table of its address map** (Lemma 14.34),
when the budget covers the intervals of copies, every interval lies in a recipe word and the cuts of the circles lie on
recipe words. -/
theorem compactDecoWP_run (keyP : Program (List Unit × MacroState) KeySLP circleInB keySLPBits)
    (dd : MacroState → RecipeDatum) (B : List Unit) (p : MacroState)
    (hreps : ∀ r ∈ (keyP.run (B, p)).2.1, r.1 ∈ recipeAddrs p ∧ r.2.1 + r.2.2 ≤ (p.1.1.word r.1).length)
    (hB : ((keyP.run (B, p)).2.1.map fun r => r.2.2).sum ≤ B.length)
    (hcuts : ∀ s ∈ (dd p).cuts, s.1 ∈ recipeAddrs p) :
    (compactDecoWP keyP).run (B, (p, (dd p).cuts)) =
      (compactDecoW p (slpChains p (keyP.run (B, p))) (dd p).cuts,
        phiTableW dd p (slpChains p (keyP.run (B, p))) (dd p).cuts) := by
  have hPhi : (compactPhiProgram keyP).run (B, (p, (dd p).cuts)) =
      phiTable dd p (slpChains p (keyP.run (B, p))) (dd p).cuts := by
    simp only [compactPhiProgram, Program.comp_run, projectSecond_run, compactDecoP_run keyP dd B p hreps hB hcuts]
  simp only [compactDecoWP, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run, appP_run,
    zipP_run, dropP_run, lengthProgram_run, hPhi, slicesP_run keyP dd B p hreps hB hcuts,
    pieceKeysProgram_run keyP dd B p (dd p).cuts hreps hB, pieceEntriesProgram_run keyP B p (dd p).cuts hreps hB]
  rfl

/-! ## The route -/

section Route

open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

/-- **At the route the program computes the compressed program with the pieces and its table** at the straight-line
program of the keys it computes from the budget, the budget covering its intervals of copies. -/
theorem routeCompactDecoWP_run {p : MacroState} (keyP : Program (List Unit × MacroState) KeySLP circleInB keySLPBits)
    (B : List Unit)
    (hS : KeySLPOK (respellState p) (termKey (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p))
      (keyP.run (B, respellState p)))
    (hB : ((keyP.run (B, respellState p)).2.1.map fun r => r.2.2).sum ≤ B.length) :
    (compactDecoWP keyP).run (B, (respellState p, (routeRecipeDatum X p).cuts)) =
      (compactDecoW (respellState p) (slpChains (respellState p) (keyP.run (B, respellState p)))
          (routeRecipeDatum X p).cuts,
        phiTableW (fun _ => routeRecipeDatum X p) (respellState p)
          (slpChains (respellState p) (keyP.run (B, respellState p))) (routeRecipeDatum X p).cuts) := by
  have hreps : ∀ r ∈ (keyP.run (B, respellState p)).2.1, r.1 ∈ recipeAddrs (respellState p) ∧
      r.2.1 + r.2.2 ≤ ((respellState p).1.1.word r.1).length := fun r hr => by
    obtain ⟨v, hv, e, he, hw, hle, -⟩ := hS.reps r hr
    exact ⟨recipeAddrs_of_owner hv he hw, hle⟩
  exact compactDecoWP_run keyP (fun _ => routeRecipeDatum X p) B (respellState p) hreps hB
    (routeCuts_recipeAddrs X p)

/-- **At the route the program moves every address the expressions read with its decorated word** (Lemma 14.34): at
the respelled terminal state of a typed terminal state with its owner labels and label components, for a program
`keyP` of a straight-line program of the keys of the recipe words from a budget and the state, the budget covering its
intervals of copies, the address map of the table computed from the budget, the state and the cuts of the circles
moves every address of `TrackW.derivedWinAddrs`, every piece of a cut and of a start, the empty word and every ribbon
address to an address of the computed program with the decorated word of the decorated replay of the route there. -/
theorem routeCompactDecoWP_ports {p : MacroState} (hT : TerminalState (routeTable X (routeTyping X)) p)
    (hprobes : ∀ q ∈ p.probes, q.Within p.1.1.length)
    (typed : p.RouteTyped (routeTable X (routeTyping X)) (routeTyping X))
    (hlabels : OwnerLabels (routeTableSide X).NT.listOne (letterSrcAt (routeTable X (routeTyping X)).transportLabel
      (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (hLC : LabelComponents (routeTable X (routeTyping X)) (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) p)
    (keyP : Program (List Unit × MacroState) KeySLP circleInB keySLPBits) (B : List Unit)
    (hS : KeySLPOK (respellState p) (termKey (routeTableSide X).NT.listOne
      (letterSrcAt (routeTable X (routeTyping X)).transportLabel
        (routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel)) (respellState p))
      (keyP.run (B, respellState p)))
    (hB : ((keyP.run (B, respellState p)).2.1.map fun r => r.2.2).sum ≤ B.length) :
    ∀ a, (a ∈ TrackW.derivedWinAddrs (fun _ => routeRecipeDatum X p) (respellState p) ∨
      a ∈ (derivedCutTriples (fun _ => routeRecipeDatum X p) (respellState p)).flatMap
        (fun t => [t.1, t.2.1, t.2.2]) ∨
      a ∈ (derivedStartTriples (fun _ => routeRecipeDatum X p) (respellState p)).flatMap
        (fun t => [t.1, t.2.1, t.2.2]) ∨
      a = (derivedProg (fun _ => routeRecipeDatum X p) (respellState p)).length ∨
      a < (ribbonProgram (respellState p)).length) →
      a < (compressDeco (derivedProg fun _ => routeRecipeDatum X p) wrapperAddr (respellState p)).length ∧
        phiOf ((compactPhiWP keyP).run (B, (respellState p, (routeRecipeDatum X p).cuts))) a <
          ((compactPcWP keyP).run (B, (respellState p, (routeRecipeDatum X p).cuts))).length ∧
        ((compactPcWP keyP).run (B, (respellState p, (routeRecipeDatum X p).cuts))).word
            (phiOf ((compactPhiWP keyP).run (B, (respellState p, (routeRecipeDatum X p).cuts))) a) =
          (compressDeco (derivedProg fun _ => routeRecipeDatum X p) wrapperAddr (respellState p)).word a := by
  simp only [compactPcWP, compactPhiWP, Program.comp_run, projectFirst_run, projectSecond_run]
  rw [routeCompactDecoWP_run X keyP B hS hB]
  exact routePhiOfW_ports X hT hprobes typed hlabels hLC hS

end Route

end KeyRuns

end SymPlGH.Record.Direct
