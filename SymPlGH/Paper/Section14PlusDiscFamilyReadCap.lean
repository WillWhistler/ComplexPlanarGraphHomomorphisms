module

public import SymPlGH.Paper.Section14PlusDiscFamilyDupCup

/-! Token programs for the readout followed by its colour cap (Lemma 14.36). -/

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

variable (k p : Program I ℕ eI NB) (e : Program I (CExpr P.R.signature) eI compressBits)

def detPassT : Program I (List CToken) eI TB :=
  let w := singleProgram (portP (flatAddrP CP ws p) true)
  ifProgram s (crossLeftTP CP ws true false w) (crossLeftTP CP ws false false w)

@[simp] theorem detPassT_run (x : I) :
    (detPassT CP ws s p).run x =
      (Cat.crossLeft (ws.run x) (s.run x) false [(Cat.flatAddr (ws.run x) (p.run x), true)]).tokens := by
  cases hs : s.run x <;> simp [detPassT, ifProgram_run, hs, singleProgram_run, tokens_crossLeft]

/-- At depth zero the readout and the cap together make one local tensor. -/
def detReadCapExprP : Program I (CExpr P.R.signature) eI compressBits :=
  let a := detColourPortP CP ws s false
  let b := detColourPortP CP ws s true
  let w := portP (flatAddrP CP ws p) true
  ofTokensP (compT (tensT (idT b) (compT (tensT (toTokensP e) (idT a)) (detPassT CP ws s p)))
      (tensT (capT a) (idT w)))
    (fun x => (readCapPiece Cat (ws.run x) (s.run x) (k.run x) (p.run x) (e.run x)).expr)
    (by intro x; simp [a, b, w, readCapPiece, Section14Composite.readPiece, CExpr.tokens])

def detWireP : Program I Word eI WB :=
  CP.wl.comp (CP.readoutWire.comp (s.fanout k))

@[simp] theorem detWireP_run (x : I) :
    (detWireP CP s k).run x = Cat.wl (Cat.readoutWire (s.run x) (k.run x)) := by
  simp [detWireP, CP.wl_run, CP.readoutWire_run]

def sReadCapPieceP : Program I (SPiece P) eI (spieceBits P) :=
  spieceP .local ((optionSome compressBits).comp (detReadCapExprP CP ws s k p e))
    (sDetPortP CP ws s) (sLetsP CP ws (detWireP CP s k))

@[simp] theorem sReadCapPieceP_run (x : I) :
    (sReadCapPieceP CP ws s k p e).run x =
      sReadCapPiece Cat (ws.run x) (s.run x) (k.run x) (p.run x) (e.run x) := by
  simp [sReadCapPieceP, detReadCapExprP, optionSome_run, sDetPortP_run]
  rfl


end SymPlGH.Paper.Section14Record
