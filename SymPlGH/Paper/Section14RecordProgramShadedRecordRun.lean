module

public import SymPlGH.Paper.Section14RecordProgramShadedRecord
public import SymPlGH.Paper.Section14RecordProgramLeafOpRun

/-!
# The machine of the record after the shaded bigon (Lemma 14.9(a), proof of Lemma 14.23)

`sbRecordP` computes the record after the shaded bigon (`Record.sb`) on every record of the shape of the run
(`sbRecordP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run eqP eqP_run memP memP_run takeP takeP_run dropP dropP_run enumProgram enumProgram_run
  revProgram revProgram_run flattenProgram flattenProgram_run idxOfProgram idxOfProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run appP appP_run addP addP_run
  subP subP_run notP notP_run)
open LeafOp (slRP slDP slRP_run slDP_run)

namespace SbRec

/-- The corner `P_x`. -/
def P : Program MoveIn ℕ moveInBits NB := sbPP slRP slDP
/-- The corner `Q_y`. -/
def Q : Program MoveIn ℕ moveInBits NB := sbQP slRP slDP
/-- The face of `Q_y`. -/
def i₁ : Program MoveIn ℕ moveInBits NB := faceOfP slRP Q
/-- The face of `P_x`. -/
def i₂ : Program MoveIn ℕ moveInBits NB := faceOfP slRP P
/-- The first face listed to end at `Q_y`. -/
def g₁ : Program MoveIn (List ℕ × List (List RItem) × ℕ × ℕ) moveInBits endBits :=
  endAtP (programP slRP) (leafFaceAtP slRP i₁) Q
/-- The second face listed to end at `P_x`. -/
def g₂ : Program MoveIn (List ℕ × List (List RItem) × ℕ × ℕ) moveInBits endBits :=
  endAtP (programP slRP) (leafFaceAtP slRP i₂) P

/-- The darts of a face listed to end at a dart. -/
def gDarts (g : Program MoveIn (List ℕ × List (List RItem) × ℕ × ℕ) moveInBits endBits) :
    Program MoveIn (List ℕ) moveInBits LNB := (projectFirst LNB _).comp g
/-- The entries of a face listed to end at a dart. -/
def gEntries (g : Program MoveIn (List ℕ × List (List RItem) × ℕ × ℕ) moveInBits endBits) :
    Program MoveIn (List (List RItem)) moveInBits (listBitEncoding (listBitEncoding ritemBits)) :=
  (projectFirst _ (prodBitEncoding NB NB)).comp ((projectSecond LNB _).comp g)
/-- The content of a face listed to end at a dart. -/
def gContent (g : Program MoveIn (List ℕ × List (List RItem) × ℕ × ℕ) moveInBits endBits) :
    Program MoveIn ℕ moveInBits NB :=
  (projectFirst NB NB).comp ((projectSecond _ (prodBitEncoding NB NB)).comp ((projectSecond LNB _).comp g))
/-- The rotation of a face listed to end at a dart. -/
def gRot (g : Program MoveIn (List ℕ × List (List RItem) × ℕ × ℕ) moveInBits endBits) :
    Program MoveIn ℕ moveInBits NB :=
  (projectSecond NB NB).comp ((projectSecond _ (prodBitEncoding NB NB)).comp ((projectSecond LNB _).comp g))

@[simp] theorem gDarts_run (g : Program MoveIn (List ℕ × List (List RItem) × ℕ × ℕ) moveInBits endBits) (x : MoveIn) :
    (gDarts g).run x = (g.run x).1 := rfl
@[simp] theorem gEntries_run (g : Program MoveIn (List ℕ × List (List RItem) × ℕ × ℕ) moveInBits endBits)
    (x : MoveIn) : (gEntries g).run x = (g.run x).2.1 := rfl
@[simp] theorem gContent_run (g : Program MoveIn (List ℕ × List (List RItem) × ℕ × ℕ) moveInBits endBits)
    (x : MoveIn) : (gContent g).run x = (g.run x).2.2.1 := rfl
@[simp] theorem gRot_run (g : Program MoveIn (List ℕ × List (List RItem) × ℕ × ℕ) moveInBits endBits) (x : MoveIn) :
    (gRot g).run x = (g.run x).2.2.2 := rfl

/-- The items of `I`. -/
def itI : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits) := stretchItemsOfP (sbIP slRP slDP)
/-- The items of `J`. -/
def itJ : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits) := stretchItemsOfP (sbJP slRP slDP)

/-- The new entries of the first face. -/
def e₁' : Program MoveIn (List (List RItem)) moveInBits (listBitEncoding (listBitEncoding ritemBits)) :=
  SymPlGH.Evaluation.Odd.Record.EvenProg.consP
    (appP (appP (headLP (gEntries g₁)) (ritemsP.comp (sbXgP slRP slDP))) (dropP (lengthProgram itJ) (lastLP (gEntries g₂))))
    (dropLastProgram (dropP (natProgram 1) (gEntries g₁)))
/-- The new entries of the second face. -/
def e₂' : Program MoveIn (List (List RItem)) moveInBits (listBitEncoding (listBitEncoding ritemBits)) :=
  SymPlGH.Evaluation.Odd.Record.EvenProg.consP
    (appP (appP (headLP (gEntries g₂)) (ritemsP.comp (sbYgP slRP slDP))) (dropP (lengthProgram itI) (lastLP (gEntries g₁))))
    (dropLastProgram (dropP (natProgram 1) (gEntries g₂)))

/-- The darts of the mergedFaceP face. -/
def mdarts : Program MoveIn (List ℕ) moveInBits LNB := appP (dropLastProgram (gDarts g₁)) (dropLastProgram (gDarts g₂))

/-- The bound of the keys. -/
def b : Program MoveIn ℕ moveInBits NB := keyBoundP slRP
/-- The keys of the path of the right end. -/
def ky : Program MoveIn (List ℕ) moveInBits LNB := (projectSecond vtreeBits LNB).comp (sbVyP slRP slDP)
/-- The keys of the path of the left end. -/
def kx : Program MoveIn (List ℕ) moveInBits LNB := (projectSecond vtreeBits LNB).comp (sbVxP slRP slDP)
/-- The steps of the normal forms. -/
def normSteps : Program MoveIn (List NormStep) moveInBits (listBitEncoding normStepBits) :=
  appP ((projectSecond normSBits _).comp ((projectSecond rtreeBits _).comp (sbNxP slRP slDP)))
    ((projectSecond normSBits _).comp ((projectSecond rtreeBits _).comp (sbNyP slRP slDP)))
/-- The program after the normal forms. -/
def ws : Program MoveIn WordProgram moveInBits programBits :=
  (projectFirst programBits NB).comp ((projectFirst normSBits _).comp ((projectSecond rtreeBits _).comp
    (sbNyP slRP slDP)))
/-- The removed crossings. -/
def stubs : Program MoveIn (List (ℕ × ℕ × Bool)) moveInBits chainBits := stubsP normSteps

/-- An entry re-rooted. -/
def rrE (e : Program (List RItem × MoveIn) (List RItem) (prodBitEncoding (listBitEncoding ritemBits) moveInBits)
    (listBitEncoding ritemBits)) :
    Program (List RItem × MoveIn) (List RItem) (prodBitEncoding (listBitEncoding ritemBits) moveInBits)
      (listBitEncoding ritemBits) :=
  mapWithProgram e (rerootItemP (inProgram (inProgram b)) (inProgram (inProgram kx)) (rerootItemP (inProgram (inProgram b)) (inProgram (inProgram ky)) (entProgram ritemBits)))

/-- The entries of the mergedFaceP face after the move. -/
def ments : Program MoveIn (List (List RItem)) moveInBits (listBitEncoding (listBitEncoding ritemBits)) :=
  mapWithProgram (appP e₁' e₂') (entryAfterP (inProgram b) (inProgram ky) (inProgram kx) (inProgram normSteps) (entProgram _))

/-- The number of expressions. -/
def nExprs : Program MoveIn ℕ moveInBits NB := lengthProgram (exprsP slRP)

/-- The letters of the string of `I`. -/
def lI : Program MoveIn ℕ moveInBits NB := slLettersP (programP slRP) (stretchContourP (sbIP slRP slDP))
/-- The letters of the string of the trees of the left side. -/
def lL : Program MoveIn ℕ moveInBits NB :=
  slLettersP (programP slRP) (stretchContourP (filterWithProgram (sbJIP slRP slDP) (notP (hgSideP (entProgram hangBits)))))

/-- The nodes of the content of the mergedFaceP face. -/
def mnodes : Program MoveIn (List ENode) moveInBits (listBitEncoding enodeBits) :=
  mergedNodesP nExprs (gContent g₁) (addP (gRot g₁) (itemsLenP (programP slRP) itI)) (gContent g₂)
    (addP (gRot g₂) (itemsLenP (programP slRP) itJ)) (sbSLL1P slRP slDP) (sbSI1P slRP slDP) lL lI
    (addP lI (itemsLenP (programP slRP) (dropP (lengthProgram itJ) (lastLP (gEntries g₂)))))

/-- The reading of the mergedFaceP face before the steps. -/
def reading : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits) :=
  flattenProgram (revProgram (mapWithProgram (appP e₁' e₂') (rrE (entProgram _))))

/-- The closings of the removed crossings. -/
def cl : Program MoveIn (List ENode) moveInBits (listBitEncoding enodeBits) :=
  sbStubClosesP ws stubs reading (addP nExprs (natProgram 7)) (addP nExprs (natProgram 8))

/-- The node of the content of the mergedFaceP face. -/
def clLast : Program MoveIn ℕ moveInBits NB :=
  ifProgram (eqP (lengthProgram stubs) (natProgram 0)) (addP nExprs (natProgram 7)) (subP (addP (addP nExprs (natProgram 8)) (lengthProgram stubs)) (natProgram 1))

/-- The entries of the mergedFaceP face without the removed items. -/
def ments' : Program MoveIn (List (List RItem)) moveInBits (listBitEncoding (listBitEncoding ritemBits)) :=
  mapWithProgram ments (filterWithProgram (entProgram _) (notP (memP (itKeyP (entProgram ritemBits))
    (inProgram (inProgram (mapWithProgram stubs (chFstP (entProgram chainEntryBits))))))))

/-- The mergedFaceP face. -/
def mergedFaceP : Program MoveIn (List ℕ × List (List RItem) × ℕ) moveInBits faceBits :=
  renumberFaceP slRP slDP (mdarts.fanout (ments'.fanout clLast))

/-- The other faces. -/
def others : Program MoveIn (List (List ℕ × List (List RItem) × ℕ)) moveInBits (listBitEncoding faceBits) :=
  let k : Program (ℕ × MoveIn) ℕ (prodBitEncoding NB moveInBits) NB := entProgram NB
  let f := getDP k (facesP (inProgram slRP)) ([], [], 0)
  mapWithProgram (filterWithProgram (indicesP (facesP slRP)) (slOrP (eqP k (inProgram i₁)) (eqP k (inProgram i₂)) |> notP))
    (renumberFaceP (inProgram slRP) (inProgram slDP) ((faceDartsP f).fanout ((mapWithProgram (faceEntriesP f)
      (entryAfterP (inProgram (inProgram b)) (inProgram (inProgram ky)) (inProgram (inProgram kx)) (inProgram (inProgram normSteps)) (entProgram _))).fanout (faceContentP f))))

/-- The faces after the move. -/
def faces : Program MoveIn (List (List ℕ × List (List RItem) × ℕ)) moveInBits (listBitEncoding faceBits) :=
  ifProgram (slOrP (eqP i₁ (natProgram 0)) (eqP i₂ (natProgram 0)))
    (SymPlGH.Evaluation.Odd.Record.EvenProg.consP mergedFaceP others) (appP others (singleProgram mergedFaceP))

/-- The vertex trees after the move. -/
def vtrees : Program MoveIn (List (ℕ × RTree)) moveInBits (listBitEncoding vtreeBits) :=
  let vx := sbVxP slRP slDP
  let vy := sbVyP slRP slDP
  let dart (v : Program MoveIn ((ℕ × RTree) × List ℕ) moveInBits rvBits) : Program MoveIn ℕ moveInBits NB :=
    (projectFirst NB rtreeBits).comp ((projectFirst vtreeBits LNB).comp v)
  mapWithProgram (setAtP (setAtP (vertexTreesP slRP) (vertexIdxP slRP (sbE₁P slRP slDP))
      ((dart vx).fanout ((projectFirst rtreeBits _).comp (sbNxP slRP slDP))))
      (vertexIdxP slRP (sbE₂P slRP slDP)) ((dart vy).fanout ((projectFirst rtreeBits _).comp (sbNyP slRP slDP))))
    ((ubRankP (inProgram slRP) (inProgram slDP) ((projectFirst NB rtreeBits).comp (entProgram vtreeBits))).fanout
      ((projectSecond NB rtreeBits).comp (entProgram vtreeBits)))

end SbRec

open SbRec in
/-- **The machine of the record after the shaded bigon.** -/
def sbRecordP : Program MoveIn Record moveInBits recordData :=
  recordP (ubCodeP slRP slDP) vtrees (stretchesAfterP slRP slDP) faces ws (appP (appP (exprsP slRP) mnodes) cl)
    (formsP slRP) (subP (qP slRP) (natProgram 1))

open SbRec in
/-- **The machine computes the record after the shaded bigon** on every record of the shape of the run. -/
theorem sbRecordP_run (x : MoveIn) (hs : x.1.graph.count ≤ x.1.graph.left.length + 1) :
    sbRecordP.run x = x.1.sb x.2 := by
  have hSI := sbSI_run slRP slDP x
  have hSL := sbSL_run slRP slDP x
  have hSLL := sbSLL_run slRP slDP x
  simp only [Prod.ext_iff] at hSI hSL hSLL
  simp only [slRP_run, slDP_run] at hSI hSL hSLL
  simp only [Record.sb, Record.shadedBigon, Option.get_some, sbRecordP, recordP_run, ubCodeP_run slRP slDP x hs,
    slRP_run, slDP_run, vtrees, mapWithProgram_run, setAtP_run, vertexTreesP_run, vertexIdxP_run, sbE₁P_run, sbE₂P_run,
    Program.fanout_run, Program.comp_run, Function.comp_apply, projectFirst_run, projectSecond_run,
    sbVxP_run slRP slDP x hs, sbVyP_run slRP slDP x hs, sbNxP_run slRP slDP x hs, sbNyP_run slRP slDP x hs,
    ubRankP_run, inProgram_run, entProgram_run, stretchesAfterP_run, faces, ifProgram_run, slOrP_run, eqP_run, i₁, i₂, faceOfP_run,
    P, Q, sbPP_run, sbQP_run, natProgram_run, SymPlGH.Evaluation.Odd.Record.EvenProg.consP_run, appP_run, singleProgram_run,
    mergedFaceP, renumberFaceP_run, mdarts, dropLastProgram_run, gDarts_run, g₁, g₂, endAtP_run, programP_run, leafFaceAtP_run,
    ments', ments, e₁', e₂', headLP_run, lastLP_run, gEntries_run, ritemsP_run, sbXgP_run, sbYgP_run, dropP_run,
    lengthProgram_run, itI, itJ, stretchItemsOfP_run, sbIP_run, sbJP_run, entryAfterP_run, b, keyBoundP_run, ky, kx,
    normSteps, clLast, stubs, stubsP_run, filterWithProgram_run, notP_run, memP_run, itKeyP_run, chFstP_run, others,
    indicesP_run, facesP_run, getDP_run, faceDartsP_run, faceEntriesP_run, faceContentP_run, ws, exprsP_run, mnodes,
    mergedNodesP_run, nExprs, gContent_run, gRot_run, addP_run, itemsLenP_run, hSI.1, hSLL.1, lL, lI, slLettersP_run,
    stretchContourP_run, sbJIP, hgSideP_run, cl, sbStubClosesP_run, reading, flattenProgram_run, revProgram_run, rrE,
    rerootItemP_run, formsP_run, qProgram_run, subP_run, stubCloses_eq, sbKeyBound_eq_keyBound, Prod.mk.eta,
    decide_not, decide_eq_true_eq]
  congr 1 <;> try rfl
  all_goals
    have hp : ∀ a : ℕ, (!(decide (a = faceOf x.1 (x.1.graph.sbQ x.2)) || decide (a = faceOf x.1 (x.1.graph.sbP x.2))))
        = decide (a ≠ faceOf x.1 (x.1.graph.sbQ x.2) ∧ a ≠ faceOf x.1 (x.1.graph.sbP x.2)) := by
      intro a; by_cases h1 : a = faceOf x.1 (x.1.graph.sbQ x.2) <;>
        by_cases h2 : a = faceOf x.1 (x.1.graph.sbP x.2) <;> simp [h1, h2]
    simp only [hp, Bool.or_eq_true, decide_eq_true_eq, sbCloseNode]
    rfl

end SymPlGH.Paper.Section14Record
