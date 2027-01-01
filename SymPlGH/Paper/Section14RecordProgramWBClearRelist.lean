module

public import SymPlGH.Paper.Section14RecordProgramWBClearPass
public import SymPlGH.Paper.Section14RecordProgramRotFace
public import SymPlGH.Paper.Section14RecordProgramOpsM2Rot
public import SymPlGH.Paper.Section14RecordProgramLeafOpParts
public import SymPlGH.Paper.Section14RecordMoveWBClearRelistFix
public import SymPlGH.Paper.Section14RecordMoveWBClearWrapPass

/-!
# A face listed from another dart by machines (proof of Theorem 14.10, `Clearing`)

Machines for the listing of a face of a record from another of its darts: the face at an index (`faceGetP`), the items
read first (`relistFrontP`) and their letters (`relistLettersP`), the face rotated with its content rotated and its
form set aside (`relistPlainP`) or with its content kept (`relistKeepP`), the dual pieces of the items read first
(`relistXsP`), the program extended (`pushWordsP`), the rotated content given its form (`wrapFixP`, from machines for
the rotations of the kit), the node for the dual of a string after the pieces (`frontDualP`), and the face listed
from its `j`-th dart either way (`relistAutoP`). Each computes its record function on every input.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run flattenProgram flattenProgram_run takeP takeP_run
  dropP dropP_run eqP eqP_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram inProgram_run revProgram revProgram_run wordLens wordLensProgram
  wordLensProgram_run word_length)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run appP appP_run singleProgram singleProgram_run addP addP_run
  subP subP_run isNatProgram isNatProgram_run notP notP_run)

section Relist

variable {J : Type} {eJ : BitEncoding J} (r : Program J Record eJ recordData) (fi jx : Program J ℕ eJ NB)

/-- **The face at an index** (`Record.faceGet`). -/
def faceGetP : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits := getDP fi (facesP r) ([], [], 0)

@[simp] theorem faceGetP_run (y : J) : (faceGetP r fi).run y = (r.run y).faceGet (fi.run y) := by
  simp [faceGetP, Record.faceGet]

/-- **The items read first** (`Record.relistFront`). -/
def relistFrontP : Program J (List RItem) eJ (listBitEncoding ritemBits) :=
  flattenProgram (revProgram (dropP jx (faceEntriesP (faceGetP r fi))))

@[simp] theorem relistFrontP_run (y : J) : (relistFrontP r fi jx).run y = (r.run y).relistFront (fi.run y) (jx.run y) := by
  simp [relistFrontP, Record.relistFront]

/-- The letters of the items read first (`Record.relistLetters`). -/
def relistLettersP : Program J ℕ eJ NB := M2.lettersP (wordLensProgram.comp (programP r)) (relistFrontP r fi jx)

@[simp] theorem relistLettersP_run (y : J) :
    (relistLettersP r fi jx).run y = (r.run y).relistLetters (fi.run y) (jx.run y) := by
  rw [relistLettersP, M2.lettersP_run (r.run y).program _ _ y (by simp [wordLensProgram_run]), Record.relistLetters,
    relist_length_flatMap_itemWord, relistFrontP_run]
  rfl

/-- The node of the rotated content (`Record.relistNode`). -/
def relistNodeP : Program J ENode eJ enodeBits := rotateP (faceContentP (faceGetP r fi)) (relistLettersP r fi jx)

@[simp] theorem relistNodeP_run (y : J) : (relistNodeP r fi jx).run y = (r.run y).relistNode (fi.run y) (jx.run y) := by
  simp [relistNodeP, Record.relistNode]

/-- The face `fi` listed from its `j`-th dart with the content `n` (`Record.relistFace`). -/
def relistFaceP (n : Program J ℕ eJ NB) : Program J (List ℕ × List (List RItem) × ℕ) eJ faceBits :=
  (rotateListP (faceDartsP (faceGetP r fi)) jx).fanout ((rotateListP (faceEntriesP (faceGetP r fi)) jx).fanout n)

@[simp] theorem relistFaceP_run (n : Program J ℕ eJ NB) (y : J) :
    (relistFaceP r fi jx n).run y = (r.run y).relistFace (fi.run y) (jx.run y) (n.run y) := by
  simp [relistFaceP, Record.relistFace]

/-- **The face `fi` listed from its `j`-th dart**, its content rotated (`Record.relistPlain`). -/
def relistPlainP : Program J Record eJ recordData :=
  recordP (graphP r) (vertexTreesP r) (stretchesP r)
    (setAtP (facesP r) fi (relistFaceP r fi jx (lengthProgram (exprsP r)))) (programP r)
    (appP (exprsP r) (singleProgram (relistNodeP r fi jx))) (M2.formsWithoutP (faceContentP (faceGetP r fi)) (formsP r))
    (qP r)

@[simp] theorem relistPlainP_run (y : J) :
    (relistPlainP r fi jx).run y = (r.run y).relistPlain (fi.run y) (jx.run y) := by
  simp only [relistPlainP, recordP_run, graphP_run, vertexTreesP_run, stretchesP_run, setAtP_run, facesP_run,
    relistFaceP_run, lengthProgram_run, exprsP_run, programP_run, appP_run, singleProgram_run, relistNodeP_run,
    M2.formsWithoutP_run, faceContentP_run, faceGetP_run, formsP_run, qProgram_run]
  rfl

/-- **The face `fi` listed from its `j`-th dart**, its content kept (`Record.relistKeep`). -/
def relistKeepP : Program J Record eJ recordData :=
  recordP (graphP r) (vertexTreesP r) (stretchesP r)
    (setAtP (facesP r) fi (relistFaceP r fi jx (faceContentP (faceGetP r fi)))) (programP r) (exprsP r) (formsP r)
    (qP r)

@[simp] theorem relistKeepP_run (y : J) :
    (relistKeepP r fi jx).run y = (r.run y).relistKeep (fi.run y) (jx.run y) := by
  simp only [relistKeepP, recordP_run, graphP_run, vertexTreesP_run, stretchesP_run, setAtP_run, facesP_run,
    relistFaceP_run, faceContentP_run, faceGetP_run, programP_run, exprsP_run, formsP_run, qProgram_run]
  rfl

/-- The items turned and read backwards (`wlpDualPairs` of the item pairs). -/
def dualPairsP (l : Program J (List RItem) eJ (listBitEncoding ritemBits)) :
    Program J (List (ℕ × Bool)) eJ piecesBits :=
  mapWithProgram (revProgram (mapWithProgram l (itemPairP (inProgram r) (entProgram ritemBits))))
    (((projectFirst NB BB).comp (entProgram _)).fanout (notP ((projectSecond NB BB).comp (entProgram _))))

@[simp] theorem dualPairsP_run (l : Program J (List RItem) eJ (listBitEncoding ritemBits)) (y : J) :
    (dualPairsP r l).run y = wlpDualPairs ((l.run y).map (r.run y).wlpItemPair) := by
  simp only [dualPairsP, mapWithProgram_run, revProgram_run, itemPairP_run, inProgram_run, entProgram_run, Program.fanout_run,
    Program.comp_run, Function.comp_apply, projectFirst_run, projectSecond_run, notP_run, wlpDualPairs,
    List.map_reverse]

/-- The dual pieces of the items read first (`Record.relistXs`). -/
def relistXsP : Program J (List (ℕ × Bool)) eJ piecesBits := dualPairsP r (relistFrontP r fi jx)

@[simp] theorem relistXsP_run (y : J) : (relistXsP r fi jx).run y = (r.run y).relistXs (fi.run y) (jx.run y) := by
  simp [relistXsP, Record.relistXs]

/-- The form of the content of the face `fi`, set aside (`Record.wrapOldForm`). -/
def wrapOldFormP : Program J BVForm eJ bvformBits :=
  let l := formsOfNodeP r (faceContentP (faceGetP r fi))
  ifProgram (isNatProgram (lengthProgram l) 0) (constant _ _ ⟨0, none, none, 0⟩) (getDP (natProgram 0) l ⟨0, none, none, 0⟩)

@[simp] theorem wrapOldFormP_run (y : J) : (wrapOldFormP r fi).run y = (r.run y).wrapOldForm (fi.run y) := by
  rw [Record.wrapOldForm, formOfNode_eq]
  simp only [wrapOldFormP, ifProgram_run, isNatProgram_run, lengthProgram_run, formsOfNodeP_run, faceContentP_run, faceGetP_run,
    constant_run, getDP_run, natProgram_run, decide_eq_true_eq]
  split_ifs <;> rfl

end Relist

section Push

variable {J : Type} {eJ : BitEncoding J}

/-- **The program of a record extended** (`Record.pushWords`). -/
def pushWordsP (s : Program J Record eJ recordData) (more : Program J WordProgram eJ programBits) :
    Program J Record eJ recordData :=
  recordP (graphP s) (vertexTreesP s) (stretchesP s) (facesP s) (appP (programP s) more) (exprsP s) (formsP s) (qP s)

@[simp] theorem pushWordsP_run (s : Program J Record eJ recordData) (more : Program J WordProgram eJ programBits)
    (y : J) : (pushWordsP s more).run y = (s.run y).pushWords (more.run y) := by
  simp only [pushWordsP, recordP_run, graphP_run, vertexTreesP_run, stretchesP_run, facesP_run, appP_run,
    programP_run, exprsP_run, formsP_run, qProgram_run]
  rfl

/-- **The node for the dual of the string of `w` after the pieces `xs`** (`frontDual`), by a machine. -/
def frontDualP (ws : Program J WordProgram eJ programBits) (w : Program J ℕ eJ NB)
    (xs : Program J (List (ℕ × Bool)) eJ piecesBits) : Program J (WordProgram × ℕ) eJ (prodBitEncoding programBits NB) :=
  let W := writePiecesP ws xs
  let W1 := (projectFirst programBits NB).comp W
  let W2 := (projectSecond programBits NB).comp W
  ifProgram (isNatProgram (lengthProgram xs) 0) ((appP ws (singleProgram (dualNodeP w))).fanout (lengthProgram ws))
    ((appP W1 (appP (singleProgram (dualNodeP w)) (singleProgram (catNodeP W2 (lengthProgram W1))))).fanout
      (addP (lengthProgram W1) (natProgram 1)))

@[simp] theorem frontDualP_run (ws : Program J WordProgram eJ programBits) (w : Program J ℕ eJ NB)
    (xs : Program J (List (ℕ × Bool)) eJ piecesBits) (y : J) :
    (frontDualP ws w xs).run y = frontDual (ws.run y) (w.run y) (xs.run y) := by
  rcases h : xs.run y with _ | ⟨x, l⟩
  · simp [frontDualP, h, frontDual]
  · simp [frontDualP, h, frontDual]

end Push

section Fix

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ}
variable {ops : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)}
  (M : RotMachines ops)
variable {J : Type} {eJ : BitEncoding J}

/-- **The rotated content `n` given its form** across the string of the node `p` (`Record.wrapFix`), by a
machine. -/
def wrapFixP (s : Program J Record eJ recordData) (fm : Program J BVForm eJ bvformBits) (n p : Program J ℕ eJ NB) :
    Program J Record eJ recordData :=
  recordP (graphP s) (vertexTreesP s) (stretchesP s) (facesP s) (programP s)
    (appP (exprsP s) (takeP (natProgram 4) (M.rotateNodesP s fm p (getDP p (wordLensProgram.comp (programP s)) 0))))
    (appP (formsP s) (singleProgram (bvformP n (fRightP (M.rotateFormP s fm p)) (fLeftP (M.rotateFormP s fm p))
      (fMapP (M.rotateFormP s fm p)))))
    (qP s)

@[simp] theorem wrapFixP_run (s : Program J Record eJ recordData) (fm : Program J BVForm eJ bvformBits)
    (n p : Program J ℕ eJ NB) (y : J) :
    (wrapFixP M s fm n p).run y = (s.run y).wrapFix ops (fm.run y) (n.run y) (p.run y) := by
  simp only [wrapFixP, recordP_run, graphP_run, vertexTreesP_run, stretchesP_run, facesP_run, programP_run,
    appP_run, exprsP_run, takeP_run, natProgram_run, RotMachines.rotateNodesP_run, getDP_run, Program.comp_run,
    Function.comp_apply, wordLensProgram_run, ← word_length, formsP_run, singleProgram_run, bvformP_run, fRightP_run,
    fLeftP_run, fMapP_run, RotMachines.rotateFormP_run, qProgram_run]
  rfl

variable (r : Program J Record eJ recordData) (fi jx : Program J ℕ eJ NB)

/-- **The face listed from its `j`-th dart, its rotated content with its form** (`Record.relistFix`). -/
def relistFixP : Program J Record eJ recordData :=
  let W := writePiecesP (programP r) (relistXsP r fi jx)
  wrapFixP M (pushWordsP (relistPlainP r fi jx) (dropP (lengthProgram (programP r)) ((projectFirst programBits NB).comp W)))
    (wrapOldFormP r fi) (lengthProgram (exprsP r)) ((projectSecond programBits NB).comp W)

@[simp] theorem relistFixP_run (y : J) :
    (relistFixP M r fi jx).run y = (r.run y).relistFix ops (fi.run y) (jx.run y) := by
  simp [relistFixP, Record.relistFix]

/-- **The face `fi` listed from its `j`-th dart** either way (`Record.relistAuto`), by a machine. -/
def relistAutoP : Program J Record eJ recordData :=
  ifProgram (isNatProgram (lengthProgram (relistFrontP r fi jx)) 0) (relistKeepP r fi jx) (relistFixP M r fi jx)

@[simp] theorem relistAutoP_run (y : J) :
    (relistAutoP M r fi jx).run y = (r.run y).relistAuto ops (fi.run y) (jx.run y) := by
  unfold Record.relistAuto
  by_cases h : (r.run y).relistFront (fi.run y) (jx.run y) = []
  · simp [relistAutoP, h]
  · simp [relistAutoP, h]

end Fix

end SymPlGH.Paper.Section14Record
