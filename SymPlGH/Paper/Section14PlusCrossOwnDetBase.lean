module

public import SymPlGH.Paper.Section14PlusWrapOwnIH
public import SymPlGH.Paper.Section14PlusDetachedCrossLaws
public import SymPlGH.Paper.Section14PlusDetachedCrossLevels

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐊" => plusKinds Cat r.program
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐎" => outPC T P.X 𝐖
local notation "𝐀" => Section14Composite.Piece P
local notation "𝐅" => (fun w : Word => wordPerm T.σ (w.map P.X.letterOf))
local notation "𝐨" => (fun a : Term Letter 𝐀 => outPC T P.X 𝐖 (flatten Cat r.program a))
local notation "rleg" => Cat.stdLegS r.program (Record.fwdOut Cat K r) (Record.runStarts Cat K r)

/-- At each crossing, the station of the wrap comes from the start of the
corresponding block in a cup of the record. -/
def Record.DetCrossLift (d : Term Letter 𝐀) (es : List GeomEntry) (l : H) : Prop :=
  ∀ e ∈ es, bandTLift Cat K r T (bandKeyStart Cat K r e.2.2).1
    (bandKeyStart Cat K r e.2.2).2 (tLift 𝐨 d e.1 l)

/-- The output permutation is carried along so that the lift of the left
child of an equality tensor can be read past its right child. -/
def Record.DetPartLift (tm : CExpr P.R.signature) (D : Disc Letter 𝐀) (o : ℕ)
    (es : List GeomEntry) : Prop :=
  ∀ iT vbT lT, PosAtL 𝐎 1 (Record.plusD Cat K r) tm o iT vbT lT →
    𝐎 tm = 𝐨 (D.term 𝐊) ∧ Record.DetCrossLift Cat K r T (D.term 𝐊) es lT

/-- The lift invariant for a detached tree. -/
def Record.DetTreeLift (i : ℕ) (s : Bool) (t : RTree) (j o : ℕ) (G : List ℕ) : Prop :=
  ∀ tm jt D jd, Cat.treeMap r.program rleg i s t j = some (tm, jt) →
    detTree Cat r.program leg i s t j G = some (D, jd) →
    Record.DetPartLift Cat K r T tm D o (Record.detTreeE Cat K r i s t j o G)

/-- The lift invariant for the remaining legs of an equality tensor. -/
def Record.DetForestLift (i : ℕ) (s : Bool) (cs : RForest) (j o : ℕ) (G : List ℕ) : Prop :=
  ∀ tm jt D jd, Cat.forestMap r.program rleg i s cs j = some (tm, jt) →
    detForest Cat r.program leg i s cs j G = some (D, jd) →
    Record.DetPartLift Cat K r T tm D o (Record.detForestE Cat K r i s cs j o G)

end SymPlGH.Paper.Section14Record
