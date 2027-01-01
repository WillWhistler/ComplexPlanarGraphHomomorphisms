module

public import SymPlGH.Paper.Section14PlusDiscTextGeometryDetKeys
public import SymPlGH.Paper.Section14PlusWrapLeafTableProgram
public import SymPlGH.Paper.Section14PlusDiscFamilyOcc

/-! Tree counters and leaf counts on the input type of the detached key traversal. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct SymPlGH.NativeOwner
open SymPlGH.Paper.Section14Record SymPlGH.Paper.Decorations
open SymPlGH.Record.Direct.CompileProg (TB)

variable {P : PlusData} {Cat : PlusCatalogue P} (CP : Cat.Programs)
  (legR : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (List CToken) LegCtxB TB)
  {I : Type} {eI : BitEncoding I} (recP : Program I Record eI recordData)

/-- The stack stores the input with its node and side, then supplies the subtree and counter. -/
def keyTreeArgP (eI : BitEncoding I) :
    Program ((I × (ℕ × Bool)) × (RTree × ℕ)) (I × (ℕ × (Bool × (RTree × ℕ))))
      (prodBitEncoding (prodBitEncoding eI (prodBitEncoding NB BB)) (prodBitEncoding rtreeBits NB))
      (prodBitEncoding eI treeArgBits) :=
  let u := projectFirst (prodBitEncoding eI (prodBitEncoding NB BB)) (prodBitEncoding rtreeBits NB)
  let ctx := (projectFirst eI _).comp u
  let node := (projectSecond eI _).comp u
  let i := (projectFirst NB BB).comp node
  let s := (projectSecond NB BB).comp node
  ctx.fanout (i.fanout (s.fanout (projectSecond _ (prodBitEncoding rtreeBits NB))))

theorem keyTreeArgP_run (eI : BitEncoding I) (x : I) (i : ℕ) (s : Bool) (t : RTree) (c : ℕ) :
    (keyTreeArgP eI).run ((x, (i, s)), (t, c)) = (x, (i, (s, (t, c)))) := by
  simp only [keyTreeArgP, Program.fanout_run, Program.comp_run, projectFirst_run, projectSecond_run]

def keyCntP : Program ((I × (ℕ × Bool)) × (RTree × ℕ)) ℕ
    (prodBitEncoding (prodBitEncoding eI (prodBitEncoding NB BB)) (prodBitEncoding rtreeBits NB)) NB :=
  (treeCntP CP legR recP).comp (keyTreeArgP eI)

theorem keyCntP_run (K : RecordKit) (x : I)
    (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), recP.run x) =
      (Cat.stdLegS (recP.run x).program (Record.fwdOut Cat K (recP.run x))
        (Record.runStarts Cat K (recP.run x)) i j o a).tokens)
    (hb : Backward (recP.run x).program) (i : ℕ) (s : Bool) (t : RTree) (c : ℕ) :
    (keyCntP CP legR recP).run ((x, (i, s)), (t, c)) = Record.dCnt Cat K (recP.run x) i s t c := by
  rw [keyCntP, Program.comp_run, keyTreeArgP_run]
  exact treeCntP_run CP legR recP
    (fun r => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r))
    x hleg hb i s t c

def keyLcP : Program ((I × (ℕ × Bool)) × (RTree × ℕ)) ℕ
    (prodBitEncoding (prodBitEncoding eI (prodBitEncoding NB BB)) (prodBitEncoding rtreeBits NB)) NB :=
  (forestLcP CP legR recP).comp (keyTreeArgP eI)

theorem keyLcP_run (K : RecordKit) (x : I)
    (hleg : ∀ i j o a, legR.run ((i, (j, (o, a))), recP.run x) =
      (Cat.stdLegS (recP.run x).program (Record.fwdOut Cat K (recP.run x))
        (Record.runStarts Cat K (recP.run x)) i j o a).tokens)
    (hb : Backward (recP.run x).program) (i : ℕ) (s : Bool) (t : RTree) (c : ℕ) :
    (keyLcP CP legR recP).run ((x, (i, s)), (t, c)) = Record.dLc Cat K (recP.run x) i s t c := by
  rw [keyLcP, Program.comp_run, keyTreeArgP_run]
  exact forestLcP_run CP legR recP
    (fun r => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r))
    x hleg hb i s t c

/-- The token hypothesis for both counters from a compressed leg program at the record. -/
theorem keyLegTokens_run (Cat : PlusCatalogue P) (K : RecordKit)
    (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
    (r : Record) (hleg : ∀ i j o a, legP.run ((i, (j, (o, a))), r) =
      Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i j o a) :
    ∀ i j o a, (toTokensP legP).run ((i, (j, (o, a))), r) =
      (Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r) i j o a).tokens := by
  intro i j o a
  rw [toTokensP_run, hleg]


end SymPlGH.Paper.Section14Composite
