module

public import SymPlGH.Paper.Section14PlusDiscFamilyCrossChi

/-! Token programs for the two local tensors of a branching detached disc (Lemma 14.36). -/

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

/-- The colour port at a variable side. -/
def detColourPortP (c : Bool) : Program I (ℕ × Bool) eI PB :=
  ifProgram s (colourPortP CP ws true c) (colourPortP CP ws false c)

@[simp] theorem detColourPortP_run (c : Bool) (x : I) :
    (detColourPortP CP ws s c).run x = Cat.colourPort (ws.run x) (s.run x) c := by
  cases hs : s.run x <;> simp [detColourPortP, ifProgram_run, hs]

variable (dup : Program I (CExpr P.R.signature) eI compressBits)

/-- The expression at an equality, including the cup between its legs. -/
def dupCupExprP : Program I (CExpr P.R.signature) eI compressBits :=
  let a := detColourPortP CP ws s false
  ofTokensP (compT (toTokensP dup) (tensT (idT a) (tensT (cupT a) (idT a))))
    (fun x => (dupCupPiece Cat (ws.run x) (s.run x) (dup.run x)).expr)
    (by intro x; simp [a, dupCupPiece, CExpr.tokens])

def sDupCupPieceP : Program I (SPiece P) eI (spieceBits P) :=
  let u := sLetP CP ws (sColourLetterP (Cat := Cat) s false)
  let v := sLetP CP ws (sColourLetterP (Cat := Cat) s true)
  spieceP .local ((optionSome compressBits).comp (dupCupExprP CP ws s dup)) (singleProgram u)
    (consP u (consP u (consP v (singleProgram u))))

@[simp] theorem sDupCupPieceP_run (x : I) :
    (sDupCupPieceP CP ws s dup).run x =
      sDupCupPiece Cat (ws.run x) (s.run x) (dup.run x) := by
  simp [sDupCupPieceP, dupCupExprP, optionSome_run, consP_run, singleProgram_run]
  rfl


end SymPlGH.Paper.Section14Record
