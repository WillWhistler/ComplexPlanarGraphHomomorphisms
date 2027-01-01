module

public import SymPlGH.Paper.Section14RecordProgramWBClearTrees
public import SymPlGH.Paper.Section14RecordProgramOpsM2Core
public import SymPlGH.Paper.Section14RecordProgramLeafFace
public import SymPlGH.Paper.Section14RecordProgramShadedStrings
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvParts

/-!
# The pass of a deleted corner by a machine (proof of Theorem 14.10, `Clearing`)

`passRecP` computes the pass of the deleted corner at a dart across the stretch after it (`Record.passRec`) on every
record and dart (`passRecP_run`), part by part (`Record.passRec_of_ne`): the string of the moved stretch written piece
by piece (`writePiecesP`), the crossing of the pass (`passCrossingP`), the trees with the crossing above the corner leaf
extended or a new one (`setNodeP`, `substCornerP`), the moved stretch (`moveStretchP`), the entries of every face
(`passEntryP`), and the nested cups in the content of the face of the corner and in the map of its form (`chainGP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run flattenProgram flattenProgram_run takeP takeP_run
  dropP dropP_run idxOfProgram idxOfProgram_run memP memP_run eqP eqP_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run
  flatMapWithProgram flatMapWithProgram_run revProgram revProgram_run wordLens wordLensProgram wordLensProgram_run word_length bandProgram bandProgram_run lookupDP
  lookupDP_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run addP addP_run
  subP subP_run isNatProgram isNatProgram_run)

/-! ## Generic parts -/

section Generic

variable {I : Type} {eI : BitEncoding I}

/-- **The program with the string of the pieces, and its node** (`writePieces`), by a machine. -/
def writePiecesP (ws : Program I WordProgram eI programBits) (ps : Program I (List (ℕ × Bool)) eI piecesBits) :
    Program I (WordProgram × ℕ) eI (prodBitEncoding programBits NB) :=
  ifProgram (isNatProgram (lengthProgram ps) 0)
    ((appP ws (singleProgram (constant _ wordNodeBits .empty))).fanout (lengthProgram ws)) (m2WriteP ws ps)

@[simp] theorem writePiecesP_run (ws : Program I WordProgram eI programBits)
    (ps : Program I (List (ℕ × Bool)) eI piecesBits) (i : I) :
    (writePiecesP ws ps).run i = writePieces (ws.run i) (ps.run i) := by
  rcases h : ps.run i with _ | ⟨x, l⟩
  · simp [writePiecesP, h, writePieces]
  · have := m2WriteP_run ws ps i
    rw [h] at this
    simp only [writePiecesP, ifProgram_run, isNatProgram_run, lengthProgram_run, h, List.length_cons, Nat.add_one_ne_zero,
      decide_false, Bool.false_eq_true, if_false, this, m2Write, reduceCtorEq]

/-- The encoding of the result of the crossing of a pass. -/
abbrev pcBits : BitEncoding (WordProgram × ℕ × ℕ × Bool) := prodBitEncoding programBits (prodBitEncoding NB (prodBitEncoding NB BB))

/-- **The crossing of the pass** (`passCrossing`), by a machine. -/
def passCrossingP (ws : Program I WordProgram eI programBits) (Y K' : Program I ℕ eI NB)
    (found : Program I (Option (ℕ × ℕ × Bool)) eI (optionBitEncoding crEntryBits)) :
    Program I (WordProgram × ℕ × ℕ × Bool) eI pcBits :=
  let e := (optionGetD crEntryBits (0, 0, false)).comp found
  let κ := (projectFirst NB _).comp e
  let p := (projectFirst NB BB).comp ((projectSecond NB _).comp e)
  let inv := (projectSecond NB BB).comp ((projectSecond NB _).comp e)
  ifProgram ((optionIsSome crEntryBits).comp found)
    (ifProgram inv ((appP ws (singleProgram (catNodeP p Y))).fanout (κ.fanout ((lengthProgram ws).fanout (constant _ BB false))))
      ((appP ws (appP (singleProgram (dualNodeP Y)) (singleProgram (catNodeP (lengthProgram ws) p)))).fanout
        (κ.fanout ((addP (lengthProgram ws) (natProgram 1)).fanout (constant _ BB false)))))
    (ws.fanout (K'.fanout (Y.fanout (constant _ BB true))))

@[simp] theorem passCrossingP_run (ws : Program I WordProgram eI programBits) (Y K' : Program I ℕ eI NB)
    (found : Program I (Option (ℕ × ℕ × Bool)) eI (optionBitEncoding crEntryBits)) (i : I) :
    (passCrossingP ws Y K' found).run i = passCrossing (ws.run i) (Y.run i) (K'.run i) (found.run i) := by
  rcases h : found.run i with _ | ⟨κ, p, _ | _⟩ <;>
    simp [passCrossingP, h, passCrossing]

/-- **The nested cups of the pieces `pn`** on the node `a`, at the letter `pos`, the further ones written from `n`
(`cupChain`), the lengths of the words read off `lens`. -/
def chainGP (lens pn : Program I (List ℕ) eI LNB) (a pos n : Program I ℕ eI NB) :
    Program I (List ENode) eI (listBitEncoding enodeBits) :=
  let j : Program (ℕ × I) ℕ (prodBitEncoding NB eI) NB := entProgram NB
  let p := getDP j (inProgram pn) 0
  let a' := ifProgram (isNatProgram j 0) (inProgram a) (subP (addP (inProgram n) j) (natProgram 1))
  let i' := addP (inProgram pos) (sumP (mapWithProgram (takeP j (inProgram pn)) (getDP (entProgram NB) (inProgram (inProgram lens)) 0)))
  mapWithProgram (indicesP pn) (enodeP ((natProgram 3).fanout ((SymPlGH.Evaluation.Odd.Record.EvenProg.consP p
    (SymPlGH.Evaluation.Odd.Record.EvenProg.consP a' (singleProgram i'))).fanout
    ((constant _ LNB []).fanout ((constant _ LNB []).fanout (constant _ (optionBitEncoding rtreeBits) none)))))
    (fun y => .placeCup (p.run y) (a'.run y) (i'.run y)) fun _ => rfl)

theorem chainGP_run (ws : WordProgram) (lens pn : Program I (List ℕ) eI LNB) (a pos n : Program I ℕ eI NB) (i : I)
    (hl : lens.run i = wordLens ws) :
    (chainGP lens pn a pos n).run i = cupChain ws (pn.run i) (a.run i) (pos.run i) (n.run i) := by
  rw [cupChain_eq]
  simp only [chainGP, mapWithProgram_run, indicesP_run, enodeP_run, getDP_run, entProgram_run, inProgram_run, ifProgram_run,
    isNatProgram_run, subP_run, addP_run, natProgram_run, sumP_run, takeP_run, hl, word_length, decide_eq_true_eq]
  rfl

/-- The top of a chain of cups of the pieces `pn` on `a` written from `n` (`cupChainTop`). -/
def chainTopGP (pn : Program I (List ℕ) eI LNB) (a n : Program I ℕ eI NB) : Program I ℕ eI NB :=
  ifProgram (isNatProgram (lengthProgram pn) 0) a (subP (addP n (lengthProgram pn)) (natProgram 1))

@[simp] theorem chainTopGP_run (pn : Program I (List ℕ) eI LNB) (a n : Program I ℕ eI NB) (i : I) :
    (chainTopGP pn a n).run i = cupChainTop (pn.run i) (a.run i) (n.run i) := by
  simp only [chainTopGP, ifProgram_run, isNatProgram_run, lengthProgram_run, subP_run, addP_run, natProgram_run, cupChainTop,
    List.length_eq_zero_iff, decide_eq_true_eq]

/-- **The trees of the stretch of `src` moved to the end of the stretch of `dst`** (`moveStretch`), by a machine. -/
def moveStretchP (ss : Program I (List (ℕ × List (Bool × RTree))) eI (listBitEncoding stretchBits))
    (src dst : Program I ℕ eI NB) : Program I (List (ℕ × List (Bool × RTree))) eI (listBitEncoding stretchBits) :=
  let e := entProgram (eI := eI) stretchBits
  let fst := (projectFirst NB _).comp e
  let snd := (projectSecond NB _).comp e
  let mv := lookupDP src ss (constant _ _ [])
  appP (mapWithProgram ss (fst.fanout (ifProgram (eqP fst (inProgram src)) (constant _ _ [])
      (appP snd (ifProgram (eqP fst (inProgram dst)) (inProgram mv) (constant _ _ []))))))
    (ifProgram (memP dst ((mapFramedList (projectFirst NB _)).comp ss)) (constant _ _ []) (singleProgram (dst.fanout mv)))

@[simp] theorem moveStretchP_run (ss : Program I (List (ℕ × List (Bool × RTree))) eI (listBitEncoding stretchBits))
    (src dst : Program I ℕ eI NB) (i : I) :
    (moveStretchP ss src dst).run i = moveStretch (ss.run i) (src.run i) (dst.run i) := by
  have hm : ((mapFramedList (projectFirst NB (listBitEncoding (prodBitEncoding BB rtreeBits)))).comp ss).run i =
      (ss.run i).map Prod.fst := by
    simp only [Program.comp_run, Function.comp_apply, mapFramedList_run]; rfl
  simp only [moveStretchP, appP_run, mapWithProgram_run, Program.fanout_run, Program.comp_run, Function.comp_apply,
    projectFirst_run, projectSecond_run, entProgram_run, ifProgram_run, eqP_run, inProgram_run, constant_run, lookupDP_run,
    singleProgram_run, moveStretch, decide_eq_true_eq]
  rw [memP_run, hm]
  congr 1
  · apply List.map_congr_left; intro s _
    by_cases h1 : s.1 = src.run i <;> by_cases h2 : s.1 = dst.run i <;> simp [h1, h2]
  · by_cases h : dst.run i ∈ (ss.run i).map Prod.fst <;> simp [h]

end Generic

/-! ## The parts of the pass -/

namespace PassP

open M2 (m2rP dP gP stretchItemsP stretchItemsP_run lettersP lettersP_run formOfP formOfP_run formsWithoutP
  formsWithoutP_run)

/-- The edge `L k` of the moved stretch. -/
def lkP : Program M2In ℕ rdBits NB := LP gP dP
/-- The dart `a = R (L k)`. -/
def passAP : Program M2In ℕ rdBits NB := RP gP lkP
/-- The dart `b = L (L k)`. -/
def passBP : Program M2In ℕ rdBits NB := LP gP lkP
/-- The dart `R k`. -/
def rkP : Program M2In ℕ rdBits NB := RP gP dP
/-- The moved stretch. -/
def fzP : Program M2In (List (Bool × RTree)) rdBits (listBitEncoding (prodBitEncoding BB rtreeBits)) :=
  stretchOfP m2rP lkP
/-- The pieces of the moved stretch. -/
def passPsP : Program M2In (List (ℕ × Bool)) rdBits piecesBits :=
  flattenProgram ((mapFramedList (piecesP.comp (projectSecond BB rtreeBits))).comp fzP)
/-- The items of the moved stretch. -/
def passMovedP : Program M2In (List RItem) rdBits (listBitEncoding ritemBits) :=
  flattenProgram ((mapFramedList (ritemsP.comp (projectSecond BB rtreeBits))).comp fzP)
/-- The string of the moved stretch. -/
def passWyP : Program M2In (WordProgram × ℕ) rdBits (prodBitEncoding programBits NB) := writePiecesP (programP m2rP) passPsP
/-- The corner name of `k`. -/
def cnP : Program M2In ℕ rdBits NB := getDP dP (cornerNamesListP m2rP) 0
/-- The crossings directly above the corner leaf of `k`, tree by tree. -/
def foundsP : Program M2In (List (ℕ × ℕ × Bool)) rdBits (listBitEncoding crEntryBits) :=
  let o : Program ((ℕ × RTree) × M2In) (Option (ℕ × ℕ × Bool)) (prodBitEncoding vtreeBits rdBits)
      (optionBitEncoding crEntryBits) :=
    crossAtProgram.comp (((projectSecond NB rtreeBits).comp (entProgram vtreeBits)).fanout (inProgram cnP))
  flatMapWithProgram (vertexTreesP m2rP) (ifProgram ((optionIsSome crEntryBits).comp o)
    (singleProgram ((optionGetD crEntryBits (0, 0, false)).comp o)) (constant _ _ []))
/-- The crossing directly above the corner leaf of `k`. -/
def foundP : Program M2In (Option (ℕ × ℕ × Bool)) rdBits (optionBitEncoding crEntryBits) :=
  ifProgram (isNatProgram (lengthProgram foundsP) 0) (constant _ _ none)
    ((optionSome crEntryBits).comp (getDP (natProgram 0) foundsP (0, 0, false)))
/-- The crossing of the pass. -/
def pcP : Program M2In (WordProgram × ℕ × ℕ × Bool) rdBits pcBits :=
  passCrossingP ((projectFirst programBits NB).comp passWyP) ((projectSecond programBits NB).comp passWyP) (keyBoundP m2rP)
    foundP
/-- The program after the pass. -/
def passWsP : Program M2In WordProgram rdBits programBits := (projectFirst programBits _).comp pcP
/-- The key of the crossing of the pass. -/
def passKeyP : Program M2In ℕ rdBits NB := (projectFirst NB _).comp ((projectSecond programBits _).comp pcP)
/-- The node of the crossing of the pass. -/
def nodeP : Program M2In ℕ rdBits NB :=
  (projectFirst NB BB).comp ((projectSecond NB _).comp ((projectSecond programBits _).comp pcP))
/-- Whether the crossing of the pass is new. -/
def freshP : Program M2In Bool rdBits BB :=
  (projectSecond NB BB).comp ((projectSecond NB _).comp ((projectSecond programBits _).comp pcP))

variable (x : M2In)

@[simp] theorem lkP_run : lkP.run x = x.1.graph.L x.2 := by simp [lkP]
@[simp] theorem passAP_run : passAP.run x = x.1.passA x.2 := by simp [passAP, Record.passA]
@[simp] theorem passBP_run : passBP.run x = x.1.passB x.2 := by simp [passBP, Record.passB]
@[simp] theorem rkP_run : rkP.run x = x.1.graph.R x.2 := by simp [rkP]
@[simp] theorem fzP_run : fzP.run x = x.1.passFz x.2 := by simp [fzP, Record.passFz]
@[simp] theorem passPsP_run : passPsP.run x = intervalPieces (x.1.passFz x.2) := by
  simp only [passPsP, flattenProgram_run, Program.comp_run, Function.comp_apply, mapFramedList_run, fzP_run, M2.progComp_fun,
    projectSecond_run, piecesP_run, intervalPieces, List.flatMap_def]
@[simp] theorem passMovedP_run : passMovedP.run x = x.1.passMoved x.2 := by
  simp only [passMovedP, flattenProgram_run, Program.comp_run, Function.comp_apply, mapFramedList_run, fzP_run,
    M2.progComp_fun, projectSecond_run, ritemsP_run, Record.passMoved, intervalItems, List.flatMap_def]
@[simp] theorem passWyP_run : passWyP.run x = x.1.passWy x.2 := by simp [passWyP, Record.passWy]
@[simp] theorem cnP_run : cnP.run x = x.1.passCn x.2 := by simp [cnP, Record.passCn]

theorem foundsP_run : foundsP.run x = (x.1.vertexTrees.map fun v => v.2.cornerCrossing (x.1.passCn x.2)).filterMap id := by
  simp only [foundsP, flatMapWithProgram_run, ifProgram_run, Program.comp_run, Function.comp_apply, optionIsSome_run,
    Program.fanout_run, projectSecond_run, entProgram_run, inProgram_run, cnP_run, crossAtProgram_run, singleProgram_run, optionGetD_run,
    constant_run, vertexTreesP_run, M2.m2rP, projectFirst_run]
  induction x.1.vertexTrees with
  | nil => rfl
  | cons v l ih =>
      rw [List.flatMap_cons, ih, List.map_cons, List.filterMap_cons, cornerCrossing_eq_crossAt]
      rcases v.2.crossAt (x.1.passCn x.2) with _ | c <;> simp

theorem ifLen_head {α : Type} (d : α) (L : List α) :
    (if decide (L.length = 0) = true then none else some (L.getD 0 d)) = L.head? := by
  cases L <;> simp

@[simp] theorem foundP_run : foundP.run x = x.1.passFound x.2 := by
  have h := foundsP_run x
  simp only [foundP, ifProgram_run, isNatProgram_run, lengthProgram_run, h, constant_run, Program.comp_run, Function.comp_apply,
    getDP_run, natProgram_run, optionSome_run, Record.passFound]
  rw [ifLen_head, List.head?_filterMap]

@[simp] theorem pcP_run : pcP.run x = x.1.passPc x.2 := by
  simp [pcP, Record.passPc]
@[simp] theorem passWsP_run : passWsP.run x = x.1.passWs x.2 := by simp [passWsP, Record.passWs]
@[simp] theorem passKeyP_run : passKeyP.run x = x.1.passKey x.2 := by simp [passKeyP, Record.passKey]
@[simp] theorem nodeP_run : nodeP.run x = x.1.passNode x.2 := by simp [nodeP, Record.passNode]
@[simp] theorem freshP_run : freshP.run x = x.1.passFresh x.2 := by simp [freshP, Record.passFresh]

/-! ## The trees and the stretches -/

/-- The tree of the new crossing above the corner leaf. -/
def newTreeP : Program ((ℕ × RTree) × M2In) RTree (prodBitEncoding vtreeBits rdBits) rtreeBits :=
  rtreeP (numsP [natProgram 1, inProgram passKeyP, inProgram nodeP, natProgram 1, natProgram 3, inProgram cnP])
    (fun z => .crossing (passKeyP.run z.2) (nodeP.run z.2) true (.corner (cnP.run z.2))) fun z => by
      rw [numsP_run]; rfl

/-- The tree of a vertex after the pass. -/
def treeFP : Program ((ℕ × RTree) × M2In) RTree (prodBitEncoding vtreeBits rdBits) rtreeBits :=
  let t := (projectSecond NB rtreeBits).comp (entProgram vtreeBits)
  ifProgram (inProgram freshP) (substCornerP.comp ((t.fanout (inProgram cnP)).fanout newTreeP)) (setNodeP t (inProgram passKeyP) (inProgram nodeP))

theorem treeFP_run (v : ℕ × RTree) : treeFP.run (v, x) = x.1.passTree x.2 v.2 := by
  simp only [treeFP, ifProgram_run, inProgram_run, freshP_run, Program.comp_run, Function.comp_apply, Program.fanout_run,
    projectSecond_run, entProgram_run, cnP_run, substCornerP_run, newTreeP, rtreeP_run, passKeyP_run, nodeP_run,
    setNodeP_run, Record.passTree, substCorner_eq_sb]

/-- The vertex trees after the pass. -/
def passVtreesP : Program M2In (List (ℕ × RTree)) rdBits (listBitEncoding vtreeBits) :=
  mapWithProgram (vertexTreesP m2rP) (((projectFirst NB rtreeBits).comp (entProgram vtreeBits)).fanout treeFP)

theorem passVtreesP_run : passVtreesP.run x = x.1.vertexTrees.map fun v => (v.1, x.1.passTree x.2 v.2) := by
  simp only [passVtreesP, mapWithProgram_run, vertexTreesP_run, M2.m2rP, projectFirst_run, Program.fanout_run,
    Program.comp_run, Function.comp_apply, entProgram_run, treeFP_run]

/-- The stretches after the pass. -/
def passStretchesNewP : Program M2In (List (ℕ × List (Bool × RTree))) rdBits (listBitEncoding stretchBits) :=
  moveStretchP (stretchesP m2rP) lkP rkP

theorem passStretchesNewP_run : passStretchesNewP.run x = moveStretch x.1.stretches (x.1.graph.L x.2) (x.1.graph.R x.2) := by
  simp [passStretchesNewP]

/-- The number of items of the stretch of `R k`. -/
def nRP : Program M2In ℕ rdBits NB := lengthProgram (stretchItemsP rkP)
/-- The number of moved items. -/
def nFP : Program M2In ℕ rdBits NB := lengthProgram passMovedP

@[simp] theorem nRP_run : nRP.run x = x.1.passNR x.2 := by
  simp [nRP, stretchItemsP_run, Record.passNR]
@[simp] theorem nFP_run : nFP.run x = (x.1.passMoved x.2).length := by simp [nFP]

/-! ## The entries of the faces -/

/-- A dart, a face and the record and dart of the pass. -/
abbrev EIn := ℕ × M2Face × M2In
/-- The encoding of a dart, a face and the record and dart of the pass. -/
abbrev eInBits : BitEncoding EIn := prodBitEncoding NB (prodBitEncoding faceBits rdBits)

/-- The dart. -/
def iE : Program EIn ℕ eInBits NB := entProgram NB
/-- The face. -/
def fE : Program EIn M2Face eInBits faceBits := (projectFirst faceBits rdBits).comp (projectSecond NB _)
/-- A datum of the pass. -/
def upE {X : Type} {eX : BitEncoding X} (p : Program M2In X rdBits eX) : Program EIn X eInBits eX :=
  p.comp ((projectSecond faceBits rdBits).comp (projectSecond NB _))

@[simp] theorem iE_run (y : EIn) : iE.run y = y.1 := rfl
@[simp] theorem fE_run (y : EIn) : fE.run y = y.2.1 := rfl
@[simp] theorem upE_run {X : Type} {eX : BitEncoding X} (p : Program M2In X rdBits eX) (y : EIn) :
    (upE p).run y = p.run y.2.2 := rfl

/-- The old items of the dart. -/
def oldE : Program EIn (List RItem) eInBits (listBitEncoding ritemBits) :=
  getDP (idxOfProgram iE (faceDartsP fE)) (faceEntriesP fE) []

/-- An item of a side of the crossing of the pass reads its node. -/
def relE : Program (RItem × EIn) RItem (prodBitEncoding ritemBits eInBits) ritemBits :=
  let it := entProgram ritemBits
  ifProgram (bandProgram (eqP (itKeyP it) (inProgram (upE passKeyP))) ((optionIsSome BB).comp (itSideP it)))
    (ritemP (itKeyP it) (itSideP it) (inProgram (upE nodeP))) it

/-- The old items, renamed. -/
def oE : Program EIn (List RItem) eInBits (listBitEncoding ritemBits) := mapWithProgram oldE relE

/-- The far side of a new crossing. -/
def farE : Program EIn (List RItem) eInBits (listBitEncoding ritemBits) :=
  ifProgram (upE freshP) (singleProgram (ritemP (upE passKeyP) (constant _ _ (some true)) (upE nodeP))) (constant _ _ [])

/-- The items before the near side. -/
def baseE : Program EIn (List RItem) eInBits (listBitEncoding ritemBits) :=
  ifProgram (eqP iE (upE dP)) (appP (appP (appP (takeP (upE nRP) oE) (upE passMovedP)) farE) (dropP (upE nRP) oE)) oE

/-- The items with the near side. -/
def base'E : Program EIn (List RItem) eInBits (listBitEncoding ritemBits) :=
  ifProgram (bandProgram (upE freshP) (eqP iE (upE passBP)))
    (appP baseE (singleProgram (ritemP (upE passKeyP) (constant _ _ (some false)) (upE nodeP)))) baseE

/-- **The items of a dart after the pass** (`passEntry`), by a machine. -/
def passEntryP : Program EIn (List RItem) eInBits (listBitEncoding ritemBits) :=
  ifProgram (eqP iE (upE passAP)) (dropP (upE nFP) base'E) base'E

theorem passEntryP_run (i : ℕ) (f : M2Face) : passEntryP.run (i, f, x) = x.1.passE x.2 f i := by
  have hrel : ∀ it : RItem, relE.run (it, i, f, x) =
      if it.key = x.1.passKey x.2 ∧ it.side.isSome then ⟨it.key, it.side, x.1.passNode x.2⟩ else it := by
    intro it
    simp only [relE, ifProgram_run, bandProgram_run, eqP_run, itKeyP_run, entProgram_run, inProgram_run, upE_run, passKeyP_run,
      Program.comp_run, Function.comp_apply, optionIsSome_run, itSideP_run, ritemP_run, nodeP_run]
    by_cases h1 : it.key = x.1.passKey x.2 <;> cases h2 : it.side.isSome <;> simp [h1, h2]
  have ho : oE.run (i, f, x) = (faceItems f i).map fun it =>
      if it.key = x.1.passKey x.2 ∧ it.side.isSome then ⟨it.key, it.side, x.1.passNode x.2⟩ else it := by
    simp only [oE, mapWithProgram_run, hrel]
    rfl
  unfold Record.passE passEntry
  simp only [passEntryP, base'E, baseE, farE, ifProgram_run, eqP_run, iE_run, upE_run, passAP_run, passBP_run, M2.dP,
    projectSecond_run, dropP_run, nFP_run, bandProgram_run, freshP_run, appP_run, takeP_run, nRP_run, passMovedP_run,
    singleProgram_run, ritemP_run, passKeyP_run, nodeP_run, constant_run, ho]
  by_cases ha : i = x.1.passA x.2 <;> by_cases hb : i = x.1.passB x.2 <;> by_cases hk : i = x.2 <;>
    cases hfr : x.1.passFresh x.2 <;> simp [ha, hb, hk]

/-! ## The faces -/

/-- The nodes of the pieces. -/
def passPnP : Program M2In (List ℕ) rdBits LNB := pieceNodesP (programP m2rP) passPsP
/-- The expressions before the pass. -/
def passN₀P : Program M2In ℕ rdBits NB := lengthProgram (exprsP m2rP)
/-- The expressions before the second chain of cups. -/
def passN₁P : Program M2In ℕ rdBits NB := addP passN₀P (lengthProgram passPnP)

@[simp] theorem passPnP_run : passPnP.run x = x.1.passPn x.2 := by simp [passPnP, pieceNodesP_run, Record.passPn]
@[simp] theorem passN₀P_run : passN₀P.run x = x.1.exprs.length := by simp [passN₀P]
@[simp] theorem passN₁P_run : passN₁P.run x = x.1.exprs.length + (x.1.passPn x.2).length := by simp [passN₁P]

/-- A face after the pass. -/
def faceFP : Program (M2Face × M2In) M2Face (prodBitEncoding faceBits rdBits) faceBits :=
  let fc := entProgram (eI := rdBits) faceBits
  (faceDartsP fc).fanout ((mapWithProgram (faceDartsP fc) passEntryP).fanout
    (ifProgram (memP (inProgram dP) (faceDartsP fc)) (chainTopGP (inProgram passPnP) (faceContentP fc) (inProgram passN₀P)) (faceContentP fc)))

theorem faceFP_run (f : M2Face) : faceFP.run (f, x) =
    (f.1, f.1.map (x.1.passE x.2 f), if x.2 ∈ f.1 then cupChainTop (x.1.passPn x.2) f.2.2 x.1.exprs.length
      else f.2.2) := by
  simp only [faceFP, Program.fanout_run, faceDartsP_run, entProgram_run, mapWithProgram_run, passEntryP_run, ifProgram_run,
    memP_run, inProgram_run, M2.dP, projectSecond_run, chainTopGP_run, passPnP_run, faceContentP_run, passN₀P_run]
  by_cases h : x.2 ∈ f.1 <;> simp [h]

/-- The faces after the pass. -/
def facesNewP : Program M2In (List M2Face) rdBits (listBitEncoding faceBits) := mapWithProgram (facesP m2rP) faceFP

theorem facesNewP_run : facesNewP.run x = x.1.faces.map fun f =>
    (f.1, f.1.map (x.1.passE x.2 f), if x.2 ∈ f.1 then cupChainTop (x.1.passPn x.2) f.2.2 x.1.exprs.length
      else f.2.2) := by
  simp only [facesNewP, mapWithProgram_run, facesP_run, M2.m2rP, projectFirst_run, faceFP_run]

/-- The face of `k`. -/
def passCupFaceP : Program M2In M2Face rdBits faceBits :=
  let m := flatMapWithProgram (facesP m2rP) (ifProgram (memP (inProgram dP) (faceDartsP (entProgram faceBits))) (singleProgram (entProgram faceBits))
    (constant _ (listBitEncoding faceBits) []))
  ifProgram (isNatProgram (lengthProgram m) 0) (constant _ faceBits ([], [], 0)) (getDP (natProgram 0) m ([], [], 0))

@[simp] theorem passCupFaceP_run : passCupFaceP.run x = x.1.passCupFace x.2 := by
  have hm : (flatMapWithProgram (facesP m2rP) (ifProgram (memP (inProgram dP) (faceDartsP (entProgram faceBits))) (singleProgram (entProgram faceBits))
      (constant _ (listBitEncoding faceBits) []))).run x = x.1.faces.filter fun f => decide (x.2 ∈ f.1) := by
    simp only [flatMapWithProgram_run, ifProgram_run, memP_run, inProgram_run, faceDartsP_run, entProgram_run, singleProgram_run,
      constant_run, facesP_run, M2.m2rP, M2.dP, projectFirst_run, projectSecond_run]
    exact M2Close.flatMap_ite_eq_filter_gen _ _
  rw [Record.passCupFace, M2Close.find?_eq_filter_head]
  simp only [passCupFaceP, ifProgram_run, isNatProgram_run, lengthProgram_run, hm, constant_run, getDP_run, natProgram_run,
    decide_eq_true_eq]

/-- The lengths of the words of the program after the pass. -/
def passLensP : Program M2In (List ℕ) rdBits LNB := wordLensProgram.comp passWsP

theorem passLensP_run : passLensP.run x = wordLens (x.1.passWs x.2) := by
  simp only [passLensP, Program.comp_run, Function.comp_apply, wordLensProgram_run, passWsP_run]

/-- The dart, the face of `k` and the record and dart. -/
def atCupP : Program (ℕ × M2In) EIn (prodBitEncoding NB rdBits) eInBits :=
  (entProgram NB).fanout ((inProgram passCupFaceP).fanout (projectSecond NB rdBits))

/-- **The letter at which the cups are placed.** -/
def passPosP : Program M2In ℕ rdBits NB :=
  addP (lettersP passLensP (flatMapWithProgram (revProgram (dropP (addP (idxOfProgram dP (faceDartsP passCupFaceP)) (natProgram 1))
      (faceDartsP passCupFaceP))) (passEntryP.comp atCupP)))
    (lettersP passLensP (takeP nRP (getDP (idxOfProgram dP (faceDartsP passCupFaceP)) (faceEntriesP passCupFaceP) [])))

theorem passPosP_run : passPosP.run x = x.1.passPos x.2 := by
  simp only [passPosP, addP_run]
  rw [lettersP_run (x.1.passWs x.2) _ _ x (passLensP_run x), lettersP_run (x.1.passWs x.2) _ _ x (passLensP_run x)]
  simp only [flatMapWithProgram_run, revProgram_run, dropP_run, addP_run, idxOfProgram_run, M2.dP, projectSecond_run,
    faceDartsP_run, passCupFaceP_run, natProgram_run, Program.comp_run, Function.comp_apply, atCupP, Program.fanout_run,
    entProgram_run, inProgram_run, passEntryP_run, takeP_run, nRP_run, getDP_run, faceEntriesP_run, Record.passPos,
    faceItems]

/-- The form of the content of the face of `k`. -/
def formP : Program M2In BVForm rdBits bvformBits := formOfP (faceContentP passCupFaceP) (formsP m2rP)

@[simp] theorem formP_run : formP.run x = x.1.passForm x.2 := by
  simp only [formP, formOfP_run, formsP_run, M2.m2rP, projectFirst_run, faceContentP_run, passCupFaceP_run,
    Record.passForm]

/-! ## The record after the pass -/

/-- The expressions after the pass. -/
def passExprsNewP : Program M2In (List ENode) rdBits (listBitEncoding enodeBits) :=
  appP (appP (exprsP m2rP) (chainGP passLensP passPnP (faceContentP passCupFaceP) passPosP passN₀P))
    (chainGP passLensP passPnP (M2Close.clFMapP formP) passPosP passN₁P)

theorem passExprsNewP_run : passExprsNewP.run x =
    x.1.exprs ++ cupChain (x.1.passWs x.2) (x.1.passPn x.2) (x.1.passCupFace x.2).2.2 (x.1.passPos x.2)
      x.1.exprs.length ++ cupChain (x.1.passWs x.2) (x.1.passPn x.2) (x.1.passForm x.2).map (x.1.passPos x.2)
        (x.1.exprs.length + (x.1.passPn x.2).length) := by
  simp only [passExprsNewP, appP_run, exprsP_run, M2.m2rP, projectFirst_run,
    chainGP_run (x.1.passWs x.2) _ _ _ _ _ x (passLensP_run x), passPnP_run, faceContentP_run, passCupFaceP_run, passPosP_run,
    passN₀P_run, M2Close.clFMapP_run, formP_run, passN₁P_run]

/-- The forms after the pass. -/
def passFormsNewP : Program M2In (List BVForm) rdBits (listBitEncoding bvformBits) :=
  appP (formsWithoutP (faceContentP passCupFaceP) (formsP m2rP))
    (singleProgram (M2Close.clMkFormP (chainTopGP passPnP (faceContentP passCupFaceP) passN₀P) (M2Close.clFRightP formP)
      (M2Close.clFLeftP formP) (chainTopGP passPnP (M2Close.clFMapP formP) passN₁P)))

theorem passFormsNewP_run : passFormsNewP.run x =
    x.1.forms.filter (fun fm => fm.node ≠ (x.1.passCupFace x.2).2.2) ++
      [⟨cupChainTop (x.1.passPn x.2) (x.1.passCupFace x.2).2.2 x.1.exprs.length, (x.1.passForm x.2).right,
        (x.1.passForm x.2).left,
        cupChainTop (x.1.passPn x.2) (x.1.passForm x.2).map (x.1.exprs.length + (x.1.passPn x.2).length)⟩] := by
  simp only [passFormsNewP, appP_run, formsWithoutP_run, faceContentP_run, passCupFaceP_run, formsP_run, M2.m2rP,
    projectFirst_run, singleProgram_run, M2Close.clMkFormP_run, chainTopGP_run, passPnP_run, passN₀P_run, M2Close.clFRightP_run,
    formP_run, M2Close.clFLeftP_run, M2Close.clFMapP_run, passN₁P_run]

end PassP

open PassP in
/-- **The pass of the deleted corner at a dart** across the stretch after it (`Record.passRec`), by a machine on the
record and the dart. -/
def passRecP : Program M2In Record rdBits recordData :=
  ifProgram (isNatProgram (lengthProgram fzP) 0) M2.m2rP
    (recordP M2.gP passVtreesP passStretchesNewP facesNewP passWsP passExprsNewP passFormsNewP (qP M2.m2rP))

/-- **The machine computes the pass** on every record and dart. -/
theorem passRecP_run (x : M2In) : passRecP.run x = x.1.passRec x.2 := by
  by_cases h : x.1.passFz x.2 = []
  · rw [passRec_of_eq _ _ h]
    simp [passRecP, h]
  · rw [passRec_of_ne _ _ h]
    simp only [passRecP, ifProgram_run, isNatProgram_run, lengthProgram_run, PassP.fzP_run, List.length_eq_zero_iff, h,
      decide_false, Bool.false_eq_true, ite_false, recordP_run, graphP_run, M2.gP, M2.m2rP, projectFirst_run,
      PassP.passVtreesP_run, PassP.passStretchesNewP_run, PassP.facesNewP_run, PassP.passWsP_run, PassP.passExprsNewP_run,
      PassP.passFormsNewP_run, qProgram_run]

section Gen

variable {J : Type} {eJ : BitEncoding J}

/-- **The pass of the deleted corner at `k`**, by a machine on programs of the record and the dart. -/
def passRecGP (r : Program J Record eJ recordData) (k : Program J ℕ eJ NB) : Program J Record eJ recordData :=
  passRecP.comp (r.fanout k)

@[simp] theorem passRecGP_run (r : Program J Record eJ recordData) (k : Program J ℕ eJ NB) (j : J) :
    (passRecGP r k).run j = (r.run j).passRec (k.run j) := by
  simp [passRecGP, passRecP_run]

end Gen

end SymPlGH.Paper.Section14Record
