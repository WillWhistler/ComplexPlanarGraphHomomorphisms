module

public import SymPlGH.Paper.Section14PlusDiscFamilyDupCup

/-! Token programs for the outer tensor of a detached disc (Lemma 14.36). -/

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

variable (m : Program I Letter eI PB) (incl one two : Program I (CExpr P.R.signature) eI compressBits)

/-- The expression at the root, joining the two ends of the loop. -/
def detTopExprP : Program I (CExpr P.R.signature) eI compressBits :=
  let a := detColourPortP CP ws s false
  let b := detColourPortP CP ws s true
  ofTokensP (compT (toTokensP incl)
    (compT (tensT (idT b) (tensT (toTokensP one) (idT a)))
      (tensT (compT (tensT (idT b) (cupT a)) (tensT (toTokensP two) (idT b)))
        (tensT (idT a) (idT a)))))
    (fun x => (topPiece Cat (ws.run x) (s.run x) (Cat.wl (m.run x))
      (incl.run x) (one.run x) (two.run x)).expr)
    (by intro x; simp [a, b, topPiece, CExpr.tokens])

def sTopPieceP : Program I (SPiece P) eI (spieceBits P) :=
  spieceP .local ((optionSome compressBits).comp (detTopExprP CP ws s m incl one two))
    (sLetsP CP ws (CP.wl.comp m)) (sDetPortP CP ws s)

@[simp] theorem sTopPieceP_run (x : I) :
    (sTopPieceP CP ws s m incl one two).run x =
      sTopPiece Cat (ws.run x) (s.run x) (m.run x) (incl.run x) (one.run x) (two.run x) := by
  simp [sTopPieceP, detTopExprP, optionSome_run, CP.wl_run, sDetPortP_run]
  rfl

variable (td : Program I (TD P) eI (TDB P))

def sDetTopTP : Program I (TD P) eI (TDB P) :=
  let a := sTopPieceP CP ws s m incl one two
  localTP (sLetsP CP ws (CP.wl.comp m)) (atomToksP a) (pieceLocalsP a) td

theorem sDetTopTP_run (x : I) (D : SDisc P) (hD : td.run x = tdOf Cat (ws.run x) D) :
    (sDetTopTP CP ws s m incl one two td).run x =
      tdOf Cat (ws.run x) (.local (sLets Cat (ws.run x) (Cat.wl (m.run x)))
        (some (.atom (sTopPiece Cat (ws.run x) (s.run x) (m.run x) (incl.run x) (one.run x) (two.run x))))
        (.disc D .nil)) := by
  rw [sDetTopTP, tdOf_local]
  refine (localTP_run _ _ _ _ x (.atom ((sTopPieceP CP ws s m incl one two).run x)) ?_ ?_).trans ?_
  · simp
  · simp [sTermLocals_atom]
  · simp [CP.wl_run, hD]


end SymPlGH.Paper.Section14Record
