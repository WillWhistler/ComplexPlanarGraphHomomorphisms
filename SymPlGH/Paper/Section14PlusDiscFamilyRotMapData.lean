module

public import SymPlGH.Paper.Section14PlusDiscFamilyRotMapSideProg

/-!
# The data of the disc of the map of a rotated form, every part computed (Lemma 14.36)

The data of the disc of the map of a rotated form besides the disc of the map of the form (`rotMapData`): the items
of the three nodes and their cuts, computed with their defaults, and the two sides from the references of the first
items, the lengths and the first letters of their strings (`rotMapDataE`, `rotMapDataE_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite SymPlGH.Record.Direct
  SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (TB RB PB ifProgram ifProgram_run andP andP_run WInfo wIsB winfo windowsOf
  windowsOf_getD)
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run
  wordLens word_length flatMapWithProgram flatMapWithProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run subP subP_run)

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

/-- Items where there are none. -/
def noLegs : List Item × List Item := ([], [])

/-- **The data of the disc of the map of a rotated form, every part computed.** -/
def rotMapDataE (K : RecordKit) (legs : ℕ → Option (List Item × List Item)) (tR tL j k i : ℕ) :
    Option (Option (SRotSide P) × Option (SRotSide P) × List Item × List Item) :=
  let lR := (legs tR).getD noLegs
  let lL := (legs tL).getD noLegs
  let lJ := (legs j).getD noLegs
  let oJ := splitItems ws k lJ.2
  let oR := splitItems ws ((itemsWord ws lR.1).length - k) lR.1
  let oL := splitItems ws ((itemsWord ws lL.1).length - k) lL.1
  let oLt := splitItems ws k lL.2
  let oRt := splitItems ws k lR.2
  let cJ := oJ.getD noLegs
  let cR := oR.getD noLegs
  let cL := oL.getD noLegs
  let cLt := oLt.getD noLegs
  let cRt := oRt.getD noLegs
  let sR := sideE Cat ws leg K i 0 3 (cJ.1.map itemRef) (itemsWord ws cR.1).length (itemsWord ws cRt.2).length
    (shortWord ws cR.1) (shortWord ws cRt.2)
  let sL := sideE Cat ws leg K i 1 2 (cJ.1.map itemRef) (itemsWord ws cL.1).length (itemsWord ws cLt.2).length
    (shortWord ws cL.1) (shortWord ws cLt.2)
  if (legs tR).isSome ∧ (legs tL).isSome ∧ (legs j).isSome ∧ oJ.isSome ∧ oR.isSome ∧ oL.isSome ∧ oLt.isSome ∧
      oRt.isSome ∧ cJ.1.all (itemIsNode ws) = true ∧ sR.isSome ∧ sL.isSome then
    some (sR.getD none, sL.getD none, cJ.1, cJ.2)
  else none

variable {Cat ws}

theorem sideE_items (CP : Cat.Programs) (K : RecordKit) (i ji ja : ℕ) (cJ : List Item) (h : cJ.all (itemIsNode ws) = true)
    (lS lT : List Item) :
    sideE Cat ws leg K i ji ja (cJ.map itemRef) (itemsWord ws lS).length (itemsWord ws lT).length (shortWord ws lS)
        (shortWord ws lT) =
      (rotSidePieces Cat ws leg K i ji ja (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ))) (itemsWord ws lS)
        (itemsWord ws lT)).map (Option.map (sRotSideOf Cat ws)) := by
  rw [sideE_eq, sideS_eq, rotSidePieces_eq leg CP K i ji ja cJ h]

/-- **The data of the disc of the map of a rotated form is computed part by part.** -/
theorem rotMapDataE_eq (CP : Cat.Programs) (K : RecordKit) (legs : ℕ → Option (List Item × List Item))
    (tR tL j k i : ℕ) :
    rotMapDataE Cat ws leg K legs tR tL j k i = rotMapData Cat ws leg K legs tR tL j k i := by
  unfold rotMapDataE rotMapData
  rcases legs tR with _ | lR
  · simp
  rcases legs tL with _ | lL
  · simp
  rcases legs j with _ | lJ
  · simp
  simp only [Option.getD_some, Option.isSome_some, true_and]
  rcases hJ : splitItems ws k lJ.2 with _ | cJ
  · simp
  rcases hR : splitItems ws ((itemsWord ws lR.1).length - k) lR.1 with _ | cR
  · simp
  rcases hL : splitItems ws ((itemsWord ws lL.1).length - k) lL.1 with _ | cL
  · simp
  rcases hLt : splitItems ws k lL.2 with _ | cLt
  · simp
  rcases hRt : splitItems ws k lR.2 with _ | cRt
  · simp
  simp only [Option.getD_some, Option.isSome_some, true_and]
  by_cases hn : cJ.1.all (itemIsNode ws) = true
  · rw [sideE_items leg CP K i 0 3 cJ.1 hn, sideE_items leg CP K i 1 2 cJ.1 hn]
    simp only [hn, if_true, true_and]
    rcases rotSidePieces Cat ws leg K i 0 3 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1))) (itemsWord ws cR.1)
        (itemsWord ws cRt.2) with _ | oR <;>
      rcases rotSidePieces Cat ws leg K i 1 2 (WordNode.dualWord (Cat.pws ws (Cat.ports ws cJ.1))) (itemsWord ws cL.1)
        (itemsWord ws cLt.2) with _ | oL <;> simp
  · simp [hn]

/-! ## The program -/

section Prog

variable (CP : Cat.Programs) {K : RecordKit} (isWire : Program Letter Bool PB BB)
  (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)
  {Y : Type} {eY : BitEncoding Y} (wsP : Program Y WordProgram eY programBits) (rP : Program Y Record eY recordData)
  (iP : Program Y ℕ eY NB) (winsP : Program Y (List WInfo) eY wIsB) (lensP : Program Y (List ℕ) eY LNB)

/-- The first letter of the word of an item, from the windows of one letter. -/
def itemTake1P : Program (Item × Y) Word (prodBitEncoding itemBits eY) WB :=
  let fl := itemFieldsP (entProgram (eI := eY) itemBits)
  let num := (projectFirst NB BB).comp ((projectSecond BB _).comp fl)
  let flag := (projectSecond NB BB).comp ((projectSecond BB _).comp fl)
  let win := getDP num (inProgram winsP) (winfo 1 [])
  ifProgram ((projectFirst BB _).comp fl) (singleProgram (num.fanout flag))
    (ifProgram flag (mapWithProgram ((projectFirst (listBitEncoding PB) _).comp ((projectSecond (listBitEncoding PB) _).comp win))
        (dualPortP (entProgram PB)))
      ((projectFirst (listBitEncoding PB) _).comp win))

theorem itemTake1P_run (it : Item) (y : Y) (hw : winsP.run y = windowsOf 1 (wsP.run y)) :
    (itemTake1P winsP).run (it, y) = itemTake1 (wsP.run y) it := by
  cases it with
  | wire a => simp [itemTake1P, itemTake1, ifProgram_run, Item.toFields, Item.word]
  | node n b =>
      have hg := windowsOf_getD 1 (wsP.run y) n
      rw [List.getD_eq_getElem?_getD] at hg
      simp only [winfo, List.take_nil, List.reverse_nil, List.length_nil, zero_le, decide_true] at hg
      cases b <;> simp [itemTake1P, itemTake1, ifProgram_run, Item.toFields, Item.word, hw, hg, winfo,
        WordNode.dualWord, List.map_reverse, List.map_take]

/-- **The first letters of the words of a list of items**, as a program. -/
def sShortWordP (l : Program Y (List Item) eY ItemsB) : Program Y Word eY WB := flatMapWithProgram l (itemTake1P winsP)

theorem sShortWordP_run (l : Program Y (List Item) eY ItemsB) (y : Y) (hw : winsP.run y = windowsOf 1 (wsP.run y)) :
    (sShortWordP winsP l).run y = shortWord (wsP.run y) (l.run y) := by
  simp only [sShortWordP, flatMapWithProgram_run, shortWord]
  exact List.flatMap_congr fun it _ => itemTake1P_run wsP winsP it y hw

end Prog

section DataProg

variable (CP : Cat.Programs) {K : RecordKit} (isWire : Program Letter Bool PB BB)
  (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)
  {Y : Type} {eY : BitEncoding Y} (wsP : Program Y WordProgram eY programBits) (rP : Program Y Record eY recordData)
  (iP : Program Y ℕ eY NB) (winsP : Program Y (List WInfo) eY wIsB) (lensP : Program Y (List ℕ) eY LNB)
  (legsLP : Program Y (List (Option (List Item × List Item))) eY LAccB) (tRP tLP jP kP : Program Y ℕ eY NB)

/-- The encoding of the data of the disc of the map of a rotated form. -/
abbrev RotDataB (P : PlusData) : BitEncoding (Option (SRotSide P) × Option (SRotSide P) × List Item × List Item) :=
  prodBitEncoding (optionBitEncoding (srotSideBits P)) (prodBitEncoding (optionBitEncoding (srotSideBits P))
    (prodBitEncoding ItemsB ItemsB))

/-- The items of a node, or none. -/
def legsAtP (nP : Program Y ℕ eY NB) : Program Y (Option (List Item × List Item)) eY OLegsB := getDP nP legsLP none

/-- The items of a node, or no items. -/
def legsOrP (nP : Program Y ℕ eY NB) : Program Y (List Item × List Item) eY LegsB :=
  (optionGetD LegsB noLegs).comp (legsAtP legsLP nP)

/-- The first of a pair of lists of items. -/
abbrev fstIt (p : Program Y (List Item × List Item) eY LegsB) : Program Y (List Item) eY ItemsB :=
  (projectFirst ItemsB ItemsB).comp p

/-- The second of a pair of lists of items. -/
abbrev sndIt (p : Program Y (List Item × List Item) eY LegsB) : Program Y (List Item) eY ItemsB :=
  (projectSecond ItemsB ItemsB).comp p

/-- The cuts of the items of the three nodes. -/
def cutJP : Program Y (Option (List Item × List Item)) eY OLegsB := splitP lensP kP (sndIt (legsOrP legsLP jP))
def cutRP : Program Y (Option (List Item × List Item)) eY OLegsB :=
  splitP lensP (subP (sumLenP lensP (fstIt (legsOrP legsLP tRP))) kP) (fstIt (legsOrP legsLP tRP))
def cutLP : Program Y (Option (List Item × List Item)) eY OLegsB :=
  splitP lensP (subP (sumLenP lensP (fstIt (legsOrP legsLP tLP))) kP) (fstIt (legsOrP legsLP tLP))
def cutLtP : Program Y (Option (List Item × List Item)) eY OLegsB := splitP lensP kP (sndIt (legsOrP legsLP tLP))
def cutRtP : Program Y (Option (List Item × List Item)) eY OLegsB := splitP lensP kP (sndIt (legsOrP legsLP tRP))

/-- A cut, or no items. -/
abbrev orNo (o : Program Y (Option (List Item × List Item)) eY OLegsB) : Program Y (List Item × List Item) eY LegsB :=
  (optionGetD LegsB noLegs).comp o

/-- The right side. -/
def sideRP : Program Y (Option (Option (SRotSide P))) eY (optionBitEncoding (optionBitEncoding (srotSideBits P))) :=
  sideEP CP isWire legP legOf hleg wsP rP iP 0 3 (refsP (fstIt (orNo (cutJP lensP legsLP jP kP))))
    (sumLenP lensP (fstIt (orNo (cutRP lensP legsLP tRP kP)))) (sumLenP lensP (sndIt (orNo (cutRtP lensP legsLP tRP kP))))
    (sShortWordP winsP (fstIt (orNo (cutRP lensP legsLP tRP kP)))) (sShortWordP winsP (sndIt (orNo (cutRtP lensP legsLP tRP kP))))

/-- The left side. -/
def sideLP : Program Y (Option (Option (SRotSide P))) eY (optionBitEncoding (optionBitEncoding (srotSideBits P))) :=
  sideEP CP isWire legP legOf hleg wsP rP iP 1 2 (refsP (fstIt (orNo (cutJP lensP legsLP jP kP))))
    (sumLenP lensP (fstIt (orNo (cutLP lensP legsLP tLP kP)))) (sumLenP lensP (sndIt (orNo (cutLtP lensP legsLP tLP kP))))
    (sShortWordP winsP (fstIt (orNo (cutLP lensP legsLP tLP kP)))) (sShortWordP winsP (sndIt (orNo (cutLtP lensP legsLP tLP kP))))

/-- **The data of the disc of the map of a rotated form, as a program.** -/
def rotDataP : Program Y (Option (Option (SRotSide P) × Option (SRotSide P) × List Item × List Item)) eY
    (optionBitEncoding (RotDataB P)) :=
  let isS := fun {A : Type} {eA : BitEncoding A} (o : Program Y (Option A) eY (optionBitEncoding eA)) =>
    (optionIsSome eA).comp o
  let sR := sideRP CP isWire legP legOf hleg wsP rP iP winsP lensP legsLP tRP jP kP
  let sL := sideLP CP isWire legP legOf hleg wsP rP iP winsP lensP legsLP tLP jP kP
  let cJ := orNo (cutJP lensP legsLP jP kP)
  ifProgram (andP (isS (legsAtP legsLP tRP)) (andP (isS (legsAtP legsLP tLP)) (andP (isS (legsAtP legsLP jP))
      (andP (isS (cutJP lensP legsLP jP kP)) (andP (isS (cutRP lensP legsLP tRP kP)) (andP (isS (cutLP lensP legsLP tLP kP))
        (andP (isS (cutLtP lensP legsLP tLP kP)) (andP (isS (cutRtP lensP legsLP tRP kP))
          (andP (allNodesP wsP (fstIt cJ)) (andP (isS sR) (isS sL)))))))))))
    ((optionSome (RotDataB P)).comp (((optionGetD (optionBitEncoding (srotSideBits P)) none).comp sR).fanout
      (((optionGetD (optionBitEncoding (srotSideBits P)) none).comp sL).fanout ((fstIt cJ).fanout (sndIt cJ)))))
    (constant eY (optionBitEncoding (RotDataB P)) none)

open Classical in
theorem rotDataP_run (hW : ∀ a, isWire.run a = decide (∃ w, a = K.wire w)) (y : Y)
    (hw : winsP.run y = windowsOf 1 (wsP.run y)) (hl : lensP.run y = wordLens (wsP.run y)) :
    (rotDataP CP isWire legP legOf hleg wsP rP iP winsP lensP legsLP tRP tLP jP kP).run y =
      rotMapDataE Cat (wsP.run y) (legOf (rP.run y)) K (fun n => (legsLP.run y).getD n none) (tRP.run y) (tLP.run y)
        (jP.run y) (kP.run y) (iP.run y) := by
  unfold rotDataP rotMapDataE sideRP sideLP cutJP cutRP cutLP cutLtP cutRtP legsOrP legsAtP
  simp only [ifProgram_run, andP_run, Program.comp_run, Program.fanout_run, optionIsSome_run, getDP_run,
    optionGetD_run, splitP_run, subP_run, sumLenP_run, hl, ← splitItems_eq, ← itemsWord_length, refsP_run,
    allNodesP_run, sideEP_run CP isWire legP legOf hleg wsP rP iP _ _ _ _ _ _ _ hW, sShortWordP_run wsP winsP _ y hw,
    projectFirst_run, projectSecond_run, optionSome_run, constant_run, Bool.and_eq_true]

end DataProg

end SymPlGH.Paper.Section14Record
