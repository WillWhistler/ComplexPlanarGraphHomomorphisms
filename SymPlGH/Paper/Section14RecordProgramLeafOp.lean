module

public import SymPlGH.Paper.Section14RecordProgramLeafOpParts
public import SymPlGH.Paper.Section14RecordProgramOpsGuard

/-!
# The machine of the shaded doubled leaf (Lemma 14.9(b), proof of Lemma 14.23)

The shaded doubled leaf on a record (`shadedLeafOp`) is computed by a machine (`shadedLeafOpP`), from the machines of
the operations of the kit on forms (`LeafMachines`) and a machine for the box test of a closed tree, on every record
of the shape of the run (`shadedLeafOpP_run`). Guarded by the shape (`shapedOp`), it is computed on every input
(`shapedLeafOpP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.NativeOwner
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Decision.Even.Open
open SymPlGH.Record.Direct.CompileProg (ifProgram ifProgram_run)
open SymPlGH.Record.Direct.CoreProg (natProgram natProgram_run lengthProgram lengthProgram_run mapWithProgram mapWithProgram_run entProgram entProgram_run inProgram
  inProgram_run flatMapWithProgram flatMapWithProgram_run eqP eqP_run memP memP_run takeP takeP_run dropP dropP_run enumProgram enumProgram_run
  revProgram revProgram_run flattenProgram flattenProgram_run idxOfProgram idxOfProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (getDP getDP_run singleProgram singleProgram_run appP appP_run addP addP_run
  subP subP_run notP notP_run isNatProgram isNatProgram_run)

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

/-- The input of a move: a record and a dart. -/
abbrev MoveIn := Record × ℕ

/-- The encoding of the input of a move. -/
abbrev moveInBits : BitEncoding MoveIn := prodBitEncoding recordData NB

/-- The encoding of the input of the box test. -/
abbrev testInBits : BitEncoding (Bool × RTree × WordProgram) := prodBitEncoding BB (prodBitEncoding rtreeBits programBits)

theorem getLastD_eq_getD {α : Type} (l : List α) (a : α) : l.getLastD a = l.getD (l.length - 1) a := by
  rcases l.eq_nil_or_concat with rfl | ⟨l', x, rfl⟩
  · rfl
  · simp

theorem dropLast_eq_take {α : Type} (l : List α) : l.dropLast = l.take (l.length - 1) := List.dropLast_eq_take

namespace LeafOp

variable {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale) (Wb : ℕ)
  (T : Program (Bool × RTree × WordProgram) (Option ℕ) testInBits optNB)

/-- The record. -/
def slRP : Program MoveIn Record moveInBits recordData := projectFirst recordData NB
/-- The dart. -/
def slDP : Program MoveIn ℕ moveInBits NB := projectSecond recordData NB

@[simp] theorem slRP_run (x : MoveIn) : slRP.run x = x.1 := rfl
@[simp] theorem slDP_run (x : MoveIn) : slDP.run x = x.2 := rfl

/-- The side of the leaf. -/
def slSP : Program MoveIn Bool moveInBits BB := slSideP slRP slDP

/-- The first part of a normal form. -/
def nfTree (n : Program MoveIn (RTree × NormS × List NormStep) moveInBits normOutBits) :
    Program MoveIn RTree moveInBits rtreeBits := (projectFirst rtreeBits _).comp n
/-- The program after a normal form. -/
def nfProg (n : Program MoveIn (RTree × NormS × List NormStep) moveInBits normOutBits) :
    Program MoveIn WordProgram moveInBits programBits :=
  (projectFirst programBits NB).comp ((projectFirst normSBits _).comp ((projectSecond rtreeBits _).comp n))
/-- The steps of a normal form. -/
def nfSteps (n : Program MoveIn (RTree × NormS × List NormStep) moveInBits normOutBits) :
    Program MoveIn (List NormStep) moveInBits (listBitEncoding normStepBits) :=
  (projectSecond normSBits _).comp ((projectSecond rtreeBits _).comp n)

/-- The closed tree of the leaf. -/
def tuP : Program MoveIn RTree moveInBits rtreeBits := ifProgram slSP (nfTree (slNyP slRP slDP)) (nfTree (slNxP slRP slDP))
/-- The tree of the hub. -/
def thP : Program MoveIn RTree moveInBits rtreeBits := ifProgram slSP (nfTree (slNxP slRP slDP)) (nfTree (slNyP slRP slDP))
/-- The program after the normal forms. -/
def slWsP : Program MoveIn WordProgram moveInBits programBits := nfProg (slNyP slRP slDP)
/-- The steps of the normal forms. -/
def slStepsP : Program MoveIn (List NormStep) moveInBits (listBitEncoding normStepBits) :=
  appP (nfSteps (slNxP slRP slDP)) (nfSteps (slNyP slRP slDP))

/-- The re-rooted tree of the end of the leaf. -/
def vuP : Program MoveIn ((ℕ × RTree) × List ℕ) moveInBits rvBits := ifProgram slSP (sbVyP slRP slDP) (sbVxP slRP slDP)
/-- The re-rooted tree of the end of the hub. -/
def vhP : Program MoveIn ((ℕ × RTree) × List ℕ) moveInBits rvBits := ifProgram slSP (sbVxP slRP slDP) (sbVyP slRP slDP)
/-- The graft at the leaf. -/
def guP : Program MoveIn RTree moveInBits rtreeBits := ifProgram slSP (sbYgP slRP slDP) (sbXgP slRP slDP)
/-- The graft at the hub. -/
def ghP : Program MoveIn RTree moveInBits rtreeBits := ifProgram slSP (sbXgP slRP slDP) (sbYgP slRP slDP)

/-- The tree of a re-rooted vertex tree. -/
def rvTree (v : Program MoveIn ((ℕ × RTree) × List ℕ) moveInBits rvBits) : Program MoveIn RTree moveInBits rtreeBits :=
  (projectSecond NB rtreeBits).comp ((projectFirst vtreeBits LNB).comp v)
/-- The keys of the path of a re-rooted vertex tree. -/
def rvKeys (v : Program MoveIn ((ℕ × RTree) × List ℕ) moveInBits rvBits) : Program MoveIn (List ℕ) moveInBits LNB :=
  (projectSecond vtreeBits LNB).comp v
/-- The dart of a re-rooted vertex tree. -/
def rvDart (v : Program MoveIn ((ℕ × RTree) × List ℕ) moveInBits rvBits) : Program MoveIn ℕ moveInBits NB :=
  (projectFirst NB rtreeBits).comp ((projectFirst vtreeBits LNB).comp v)

/-- The closed tree of the leaf before its normal form. -/
def tu₀P : Program MoveIn RTree moveInBits rtreeBits := closedWithP (rvTree vuP) guP
/-- The closed tree of the hub before its normal form. -/
def th₀P : Program MoveIn RTree moveInBits rtreeBits := closedWithP (rvTree vhP) ghP

/-- The dart `L d`. -/
def LdP : Program MoveIn ℕ moveInBits NB := LP (graphP slRP) slDP
/-- The index of the face `W`. -/
def iWP : Program MoveIn ℕ moveInBits NB := faceOfP slRP LdP
/-- The face `W`. -/
def fP : Program MoveIn (List ℕ × List (List RItem) × ℕ) moveInBits faceBits := leafFaceAtP slRP iWP
/-- The face `W` listed to end at `L d`. -/
def slGP : Program MoveIn (List ℕ × List (List RItem) × ℕ × ℕ) moveInBits endBits := endAtP (programP slRP) fP LdP
/-- The entries of the face listed to end at `L d`. -/
def enP : Program MoveIn (List (List RItem)) moveInBits (listBitEncoding (listBitEncoding ritemBits)) :=
  (projectFirst _ (prodBitEncoding NB NB)).comp ((projectSecond LNB _).comp slGP)
/-- The darts of the face listed to end at `L d`. -/
def gDartsP : Program MoveIn (List ℕ) moveInBits LNB := (projectFirst LNB _).comp slGP
/-- The items of the stretch on the edge of `L d`. -/
def AP : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits) := leafStretchItemsP slRP (RP (graphP slRP) LdP)
/-- The items of the stretch on the edge of `d`. -/
def BsP : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits) := leafStretchItemsP slRP slDP
/-- The rest of the last entry. -/
def segUP : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits) :=
  dropP (lengthProgram AP) (getDP (subP (lengthProgram enP) (natProgram 1)) enP [])
/-- The rest of the entry before the last. -/
def segRP : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits) :=
  dropP (lengthProgram BsP) (getDP (subP (lengthProgram enP) (natProgram 2)) enP [])
/-- The items of the other entries. -/
def slRestItemsP : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits) :=
  flattenProgram (revProgram (takeP (subP (lengthProgram enP) (natProgram 2)) enP))

/-- The items flagged. -/
def flP (l : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits)) :
    Program MoveIn (List (ℕ × Bool)) moveInBits itemsBits :=
  mapWithProgram l (itemFlagP (inProgram (crossAllP slRP)) (entProgram ritemBits))

/-- The letters of the rest of the reading. -/
def nXP : Program MoveIn ℕ moveInBits NB := slLettersP (programP slRP) (flP (appP (appP segRP slRestItemsP) AP))
/-- The items of the face after `L d`. -/
def Y₀P : Program MoveIn (List RItem) moveInBits (listBitEncoding ritemBits) :=
  flattenProgram (revProgram (dropP (addP (idxOfProgram LdP (faceDartsP fP)) (natProgram 1)) (faceEntriesP fP)))

/-- The content of `W` with its form, on the program of the move. -/
def rf₀P : Program MoveIn (Record × BVForm) moveInBits rfBits :=
  (withProgramP slRP slWsP).fanout (slFormOfP slRP (faceContentP fP))

/-- The content rotated to `V S_h ρ A`. -/
def rf₂P : Program MoveIn (Record × BVForm) moveInBits rfBits :=
  let rf₁ := slRotItemsP M Wb (flP Y₀P) ((projectFirst recordData bvformBits).comp rf₀P)
    ((projectSecond recordData bvformBits).comp rf₀P)
  slRotItemsP M Wb (flP AP) ((projectFirst recordData bvformBits).comp rf₁)
    ((projectSecond recordData bvformBits).comp rf₁)

/-- The items of the graft at `Q_y` read before the block ends. -/
def cntUP : Program MoveIn ℕ moveInBits NB :=
  addP (lengthProgram (piecesP.comp (rvTree vuP)))
    (ifProgram slSP (ygNearCountP (sbJP slRP slDP) (sbSL1P slRP slDP))
      (ifProgram ((optionIsSome NB).comp (sbSI1P slRP slDP)) (natProgram 1) (natProgram 0)))

/-- The block of the closed tree of the leaf: the first `cntU` items of the contour of its tree. -/
def VP : Program MoveIn (List (ℕ × Bool)) moveInBits itemsBits := takeP cntUP (piecesP.comp tu₀P)

/-- The forms of the other contents. -/
def forms₀P : Program MoveIn (List BVForm) moveInBits (listBitEncoding bvformBits) := formsOtherP slRP (faceContentP fP)

/-- The box test of the closed tree of the leaf. -/
def NP : Program MoveIn (Option ℕ) moveInBits optNB := T.comp (slSP.fanout (tuP.fanout slWsP))
/-- The box test of the tree of the hub. -/
def N'P : Program MoveIn (Option ℕ) moveInBits optNB := T.comp ((notP slSP).fanout (thP.fanout slWsP))

/-- The removed crossings. -/
def stubsLP : Program MoveIn (List (ℕ × ℕ × Bool)) moveInBits chainBits := stubsP slStepsP

/-- The output list of the box of the closed tree of the leaf: the strings of the stretches and of the trees of the
left side, entry by entry. -/
def cfineP : Program MoveIn (List (ℕ × Bool)) moveInBits itemsBits :=
  let lc := stretchContourP (filterWithProgram (sbJIP slRP slDP) (notP (hgSideP (entProgram hangBits))))
  let ci := stretchContourP (sbIP slRP slDP)
  ifProgram slSP (appP lc (dualListP ci)) (appP ci (dualListP lc))

/-- The closed tree of the leaf retired. -/
def rf₃P : Program MoveIn (Record × BVForm) moveInBits rfBits :=
  slRetireP M Wb slSP tuP tu₀P ((optionGetD NB 0).comp (NP T)) stubsLP VP nXP ((optionSome itemsBits).comp cfineP)
    ((projectFirst recordData bvformBits).comp (rf₂P M Wb)) ((projectSecond recordData bvformBits).comp (rf₂P M Wb))

/-- **The record after the move in the final digon.** -/
def finalP : Program MoveIn Record moveInBits recordData :=
  let V₂ := piecesP.comp th₀P
  let rf₄ := slRetireP M Wb (notP slSP) thP th₀P ((optionGetD NB 0).comp (N'P T)) stubsLP V₂ (natProgram 0)
    (constant _ (optionBitEncoding itemsBits) none)
    ((projectFirst recordData bvformBits).comp (rf₃P M Wb T)) ((projectSecond recordData bvformBits).comp (rf₃P M Wb T))
  let r₄ := (projectFirst recordData bvformBits).comp rf₄
  let f₄ := (projectSecond recordData bvformBits).comp rf₄
  recordP (ubCodeP slRP slDP) (constant _ _ []) (constant _ _ [])
    (singleProgram ((constant _ LNB []).fanout ((constant _ (listBitEncoding (listBitEncoding ritemBits)) []).fanout
      (fNodeP f₄))))
    (programP r₄) (exprsP r₄) (appP forms₀P (singleProgram f₄)) (subP (qP slRP) (natProgram 1))

/-- **The record after the move otherwise.** -/
def nonFinalP : Program MoveIn Record moveInBits recordData :=
  let rf₄ := slRotItemsP M Wb (flP segRP) ((projectFirst recordData bvformBits).comp (rf₃P M Wb T))
    ((projectSecond recordData bvformBits).comp (rf₃P M Wb T))
  let b := keyBoundP slRP
  let ky := rvKeys (sbVyP slRP slDP)
  let kx := rvKeys (sbVxP slRP slDP)
  let e₁' := appP (appP (getDP (natProgram 0) enP []) (ritemsP.comp ghP)) segRP
  let rests := takeP (subP (lengthProgram (dropP (natProgram 1) enP)) (natProgram 2)) (dropP (natProgram 1) enP)
  let ments := mapWithProgram (SymPlGH.Evaluation.Odd.Record.EvenProg.consP e₁' rests)
    (entryAfterP (inProgram b) (inProgram ky) (inProgram kx) (inProgram slStepsP) (entProgram _))
  let darts := takeP (subP (lengthProgram gDartsP) (natProgram 2)) gDartsP
  let stubsH := filterWithProgram stubsLP (notP (memP (chFstP (entProgram chainEntryBits)) (inProgram (keysProgram.comp tu₀P))))
  let ments₀ := mapWithProgram (SymPlGH.Evaluation.Odd.Record.EvenProg.consP e₁' rests)
    (mapWithProgram (entProgram (listBitEncoding ritemBits))
      (rerootItemP (inProgram (inProgram b)) (inProgram (inProgram kx)) (rerootItemP (inProgram (inProgram b)) (inProgram (inProgram ky)) (entProgram ritemBits))))
  let cl := stubClosesP stubsH (flattenProgram (revProgram ments₀)) ((projectFirst recordData bvformBits).comp rf₄)
    ((projectSecond recordData bvformBits).comp rf₄)
  let clR := (projectFirst recordData _).comp cl
  let clF := (projectFirst bvformBits _).comp ((projectSecond recordData _).comp cl)
  let stubKeys := mapWithProgram stubsH (chFstP (entProgram chainEntryBits))
  let ments' := mapWithProgram ments (filterWithProgram (entProgram _) (notP (memP (itKeyP (entProgram ritemBits)) (inProgram (inProgram stubKeys)))))
  let merged := renumberFaceP slRP slDP (darts.fanout (ments'.fanout (fNodeP clF)))
  let fe : Program ((ℕ × (List ℕ × List (List RItem) × ℕ)) × MoveIn) (List ℕ × List (List RItem) × ℕ)
      (prodBitEncoding (prodBitEncoding NB faceBits) moveInBits) faceBits :=
    (projectSecond NB faceBits).comp (entProgram _)
  let fi := renumberFaceP (inProgram slRP) (inProgram slDP) ((faceDartsP fe).fanout
    ((mapWithProgram (faceEntriesP fe) (entryAfterP (inProgram (inProgram b)) (inProgram (inProgram ky)) (inProgram (inProgram kx)) (inProgram (inProgram slStepsP))
      (entProgram _))).fanout (faceContentP fe)))
  let faces := mapWithProgram (enumProgram (facesP slRP)) (ifProgram (eqP ((projectFirst NB faceBits).comp (entProgram _)) (inProgram iWP))
    (inProgram merged) fi)
  let iu := ifProgram slSP (vertexIdxP slRP (sbE₂P slRP slDP)) (vertexIdxP slRP (sbE₁P slRP slDP))
  let ih := ifProgram slSP (vertexIdxP slRP (sbE₁P slRP slDP)) (vertexIdxP slRP (sbE₂P slRP slDP))
  recordP (ubCodeP slRP slDP)
    (vertexTreesAfterP slRP slDP ih iu ((rvDart vhP).fanout thP))
    (stretchesAfterP slRP slDP) faces (programP clR) (exprsP clR) (appP forms₀P (singleProgram clF)) (subP (qP slRP) (natProgram 1))

end LeafOp

open LeafOp in
/-- **The machine of the shaded doubled leaf.** -/
def shadedLeafOpP {ops : KitFormOps K Kt letters bank Gen} {scale : ℕ → ℕ} (M : LeafMachines ops scale) (Wb : ℕ)
    (T : Program (Bool × RTree × WordProgram) (Option ℕ) testInBits optNB) :
    Program MoveIn (Option Record) moveInBits (optionBitEncoding recordData) :=
  ifProgram ((optionIsSome NB).comp (NP T))
    (ifProgram (slFinalP slRP slDP)
      (ifProgram ((optionIsSome NB).comp (N'P T)) ((optionSome recordData).comp (finalP M Wb T))
        (constant _ _ none))
      ((optionSome recordData).comp (nonFinalP M Wb T)))
    (constant _ _ none)

end SymPlGH.Paper.Section14Record
