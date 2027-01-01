module

public import SymPlGH.Paper.Section14PlusDiscFamilyDupCup

/-! Token programs for the branching of a detached disc (Lemma 14.36). -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Paper.Section14Composite
open SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Record.Direct.CompileProg (PB TB ifProgram ifProgram_run)
open SymPlGH.Evaluation.Odd.Record.EvenProg (singleProgram singleProgram_run appP appP_run
  addP addP_run)

variable {P : PlusData} {Cat : PlusCatalogue P}
    (CP : Cat.Programs) {I : Type} {eI : BitEncoding I}
    (ws : Program I WordProgram eI programBits) (s : Program I Bool eI BB)

variable (dup : Program I (CExpr P.R.signature) eI compressBits)
    (dr dt : Program I (TD P) eI (TDB P))

/-- The two subdiscs in construction C1, in the order rest then first.
The outer `localTP` supplies the initial disc tag and the closing nil. -/
def detTwoTP : Program I (TD P) eI (TDB P) :=
  (appP ((projectFirst (dtoksBits P) NB).comp dr)
    (consP (constant eI (dtokBits P) tokBodyDisc) ((projectFirst (dtoksBits P) NB).comp dt))).fanout
    (addP ((projectSecond (dtoksBits P) NB).comp dr) ((projectSecond (dtoksBits P) NB).comp dt))

def sEqDiscTP : Program I (TD P) eI (TDB P) :=
  let dual := sLetP CP ws (sColourLetterP (Cat := Cat) s true)
  let col := sLetP CP ws (sColourLetterP (Cat := Cat) s false)
  let a := sDupCupPieceP CP ws s dup
  localTP (sDetPortP CP ws s) (tensToksP (identToksP (singleProgram dual))
    (tensToksP (atomToksP a) (identToksP (singleProgram col)))) (pieceLocalsP a) (detTwoTP dr dt)

theorem sEqDiscTP_run (x : I) (Dr Dt : SDisc P)
    (hr : dr.run x = tdOf Cat (ws.run x) Dr) (ht : dt.run x = tdOf Cat (ws.run x) Dt) :
    (sEqDiscTP CP ws s dup dr dt).run x =
      tdOf Cat (ws.run x) (sEqDisc Cat (ws.run x) (s.run x) (dup.run x) Dr Dt) := by
  let l : STerm P := .tensor (.ident (sLets Cat (ws.run x) [Cat.colourLetter (s.run x) true]))
    (.tensor (.atom (sDupCupPiece Cat (ws.run x) (s.run x) (dup.run x)))
      (.ident (sLets Cat (ws.run x) [Cat.colourLetter (s.run x) false])))
  unfold sEqDiscTP
  refine (localTP_run _ _ _ _ x l ?_ ?_).trans ?_
  · simp [l, stoks_tensor, sLets]
  · simp [l, sTermLocals, pieceLocals]
  · simp [detTwoTP, consP_run, appP_run, hr, ht, sDetPortP_run, localT, l, sEqDisc, tdOf, Disc.stoks,
      Body.stoks, sFrontLen, sBodyFrontLen, tokBodyDisc, tokBodyNil]


end SymPlGH.Paper.Section14Record
