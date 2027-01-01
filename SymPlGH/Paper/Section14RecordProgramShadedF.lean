module

public import SymPlGH.Paper.Section14RecordProgramShadedJuxt
public import SymPlGH.Paper.Section14RecordProgramShadedPieces

/-!
# The machine of the shaded bigon with the stored forms (Lemma 14.9(a), proof of Lemma 14.23)

The shaded bigon on records with the stored forms (`Record.sbF`) is computed by a machine (`sbFP`) from the machines of
the operations of the kit on forms (`LeafMachines`), on every record of the shape of the run (`sbFP_run`): the record
after the move (`sbRecordP`), and the mergedFaceP content written on the scratch record (`Record.sbPipe`) by the rotations
by items (`RotMachines.rotItemsP`), the nested cups (`sbCupsPP`), the juxtaposition (`sbJuxtP`) and the closings of
the removed crossings (`sbClosesP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run eqP eqP_run takeP takeP_run dropP dropP_run idxOfProgram idxOfProgram_run revProgram revProgram_run
  flattenProgram flattenProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run appP appP_run addP addP_run
  subP subP_run notP notP_run)
open LeafOp (slRP slDP slRP_run slDP_run)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

namespace SbF

variable {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale) (Wb : ℕ)

/-- The first face across the bigon. -/
def F₁ : Program MoveIn (List ℕ × List (List RItem) × ℕ) moveInBits faceBits := leafFaceAtP slRP SbRec.i₁
/-- The second face across the bigon. -/
def F₂ : Program MoveIn (List ℕ × List (List RItem) × ℕ) moveInBits faceBits := leafFaceAtP slRP SbRec.i₂

/-- The other faces. -/
def restFaces : Program MoveIn (List (List ℕ × List (List RItem) × ℕ)) moveInBits (listBitEncoding faceBits) :=
  let k : Program (ℕ × MoveIn) ℕ (prodBitEncoding NB moveInBits) NB := entProgram NB
  mapWithProgram (filterWithProgram (indicesP (facesP slRP)) (notP (slOrP (eqP k (inProgram SbRec.i₁)) (eqP k (inProgram SbRec.i₂)))))
    (getDP k (facesP (inProgram slRP)) ([], [], 0))

/-- The scratch record. -/
def scratchP : Program MoveIn Record moveInBits recordData :=
  recordP (graphP slRP) (vertexTreesP slRP) (stretchesP slRP)
    (SymPlGH.Evaluation.Odd.Record.EvenProg.consP F₁ (SymPlGH.Evaluation.Odd.Record.EvenProg.consP F₂ restFaces))
    (programP sbRecordP) (exprsP slRP) (formsP slRP) (qP slRP)

/-- The items of a list of items of a reading. -/
def readItems (l : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits)) :
    Program MoveIn (List Item) moveInBits (listBitEncoding itemBits) :=
  mapWithProgram l (itemOfP (inProgram slRP) (entProgram ritemBits))

/-- The items past which the first content is rotated. -/
def rot₁ : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits) :=
  let idx := idxOfProgram SbRec.Q (faceDartsP F₁)
  appP (flattenProgram (revProgram (dropP (addP idx (natProgram 1)) (faceEntriesP F₁))))
    (takeP (lengthProgram SbRec.itI) (getDP idx (faceEntriesP F₁) []))
/-- The items past which the second content is rotated. -/
def rot₂ : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits) :=
  let idx := idxOfProgram SbRec.P (faceDartsP F₂)
  appP (flattenProgram (revProgram (dropP (addP idx (natProgram 1)) (faceEntriesP F₂))))
    (takeP (lengthProgram SbRec.itJ) (getDP idx (faceEntriesP F₂) []))
/-- The rest of the entry of `P_x`. -/
def rest₂ : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits) :=
  dropP (lengthProgram SbRec.itJ) (getDP (idxOfProgram SbRec.P (faceDartsP F₂)) (faceEntriesP F₂) [])

/-- A rotation of the content of a face by items. -/
def rotI (rec : Program MoveIn Record moveInBits recordData) (fi : ℕ)
    (its : Program MoveIn (List Item) moveInBits (listBitEncoding itemBits)) : Program MoveIn Record moveInBits recordData :=
  (M.rot.rotItemsP Wb).comp (rec.fanout ((natProgram fi).fanout its))

/-- The cup of a string wrapped around the content of a face (`Record.sbWrapF`). -/
def wrap (rec : Program MoveIn Record moveInBits recordData) (fi : ℕ)
    (l : Program MoveIn (List ℕ) moveInBits LNB) (o : Program MoveIn (Option ℕ) moveInBits optNB) :
    Program MoveIn Record moveInBits recordData :=
  ifProgram ((optionIsSome NB).comp o)
    (rotI M Wb (sbCupsPP rec (natProgram fi) (natProgram 0) (programP rec) l) fi (singleProgram (nodeItemP ((optionGetD NB 0).comp o) false)))
    rec

/-- The record after the rotations, the cups and the juxtaposition. -/
def r₅ : Program MoveIn Record moveInBits recordData :=
  let r₁ := rotI M Wb scratchP 0 (readItems rot₁)
  let r₂ := rotI M Wb r₁ 1 (readItems rot₂)
  let r₃ := wrap M Wb r₂ 0 (sbLeftPiecesP slRP slDP) (sbSLL1P slRP slDP)
  let r₄ := wrap M Wb r₃ 1 (sbIPiecesP slRP slDP) (sbSI1P slRP slDP)
  dropFaceP (sbJuxtP M r₄ (natProgram 1) (natProgram 0)) (natProgram 0)

/-- **The mergedFaceP content written on the scratch record** (`Record.sbPipe`). -/
def pipe : Program MoveIn Record moveInBits recordData :=
  let its₆ := appP (ifProgram ((optionIsSome NB).comp (sbSI1P slRP slDP))
      (singleProgram (nodeItemP ((optionGetD NB 0).comp (sbSI1P slRP slDP)) true)) (constant _ _ [])) (readItems rest₂)
  sbClosesP (rotI M Wb (r₅ M Wb) 0 its₆) (programP sbRecordP) (natProgram 0) SbRec.stubs SbRec.reading

end SbF

open SbF in
/-- **The machine of the shaded bigon with the stored forms.** -/
def sbFP {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale) (Wb : ℕ) :
    Program MoveIn Record moveInBits recordData :=
  let idx := ifProgram (slOrP (eqP SbRec.i₁ (natProgram 0)) (eqP SbRec.i₂ (natProgram 0))) (natProgram 0)
    (subP (lengthProgram (facesP sbRecordP)) (natProgram 1))
  recordP (graphP sbRecordP) (vertexTreesP sbRecordP) (stretchesP sbRecordP)
    (setContentFacesP sbRecordP idx (contentOfP (pipe M Wb) (natProgram 0))) (programP (pipe M Wb)) (exprsP (pipe M Wb))
    (formsP (pipe M Wb)) (qP sbRecordP)

end SymPlGH.Paper.Section14Record
