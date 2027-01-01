module

public import SymPlGH.Paper.Section14PlusCrossOwnDetAll
public import SymPlGH.Paper.Section14PlusDetachedCrossEntries
public import SymPlGH.Paper.Section14PlusDiscNodeSimRoot

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐀" => Section14Composite.Piece P
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)


/-- The original cup and its exact letter image at every prefix of the detached disc. -/
def Record.DetCupImg (tm : CExpr P.R.signature) (o : ℕ) (D : Disc Letter 𝐀)
    (im : List Step → ℕ × ℕ → Option DImg) (e : GeomEntry) : Prop :=
  let x := bandKeyStart Cat K r e.2.2
  ∃ q : ℕ × Bool, (x.1, CExpr.cup q) ∈ leavesFrom tm o ∧ q.1 < Cat.n0 r.program ∧
    isAtomB ((D.term 𝐊).sub (e.1 ++ [Step.compL, Step.tens_r])) = true ∧
    ∀ j < e.2.1.length, (portWordAt 𝐖 q)[x.2 + j]? = e.2.1[j]? ∧
      ∀ pre, im pre (x.1, x.2 + j) = some (pre ++ e.1 ++ [Step.compL, Step.tens_r], 2*j, 0)

def Record.DetPartCup (tm : CExpr P.R.signature) (D : Disc Letter 𝐀) (o : ℕ)
    (im : List Step → ℕ × ℕ → Option DImg) (es : List GeomEntry) : Prop :=
  ∀ e ∈ es, Record.DetCupImg Cat K r tm o D im e

def Record.DetTreeCup (i : ℕ) (s : Bool) (t : RTree) (j o : ℕ) (G : List ℕ) : Prop :=
  ∀ tm jt D jd, Cat.treeMap r.program rleg i s t j = some (tm, jt) →
    detTree Cat r.program leg i s t j G = some (D, jd) →
    Record.DetPartCup Cat K r tm D o (detTreeImg Cat r.program rleg i s t j o G)
      (Record.detTreeE Cat K r i s t j o G)

def Record.DetForestCup (i : ℕ) (s : Bool) (cs : RForest) (j o : ℕ) (G : List ℕ) : Prop :=
  ∀ tm jt D jd, Cat.forestMap r.program rleg i s cs j = some (tm, jt) →
    detForest Cat r.program leg i s cs j G = some (D, jd) →
    Record.DetPartCup Cat K r tm D o (detForestImg Cat r.program rleg i s cs j o G)
      (Record.detForestE Cat K r i s cs j o G)

end SymPlGH.Paper.Section14Record
