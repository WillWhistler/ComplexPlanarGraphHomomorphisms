module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoExprP
public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoInputs
public import SymPlGH.Paper.Section14RecordPlusEntryTransportInputsPrinter

/-!
# The printer of the private expression with its decorated program and the input references (Lemma 14.37)

The printer of the evaluation expression of a record with the decorated program of its walk with the copies of its
island entries (`privExprDecoP`), followed
by the input nodes of its transports (`withInputsP`), prints the evaluation expression with the decorated program with
the input references (`privExprDecoInP`, `privExprDecoInP_run`), when the label programs give the labels of the fresh
letters (`Record.privInLab`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (PB WPB)

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (wl : ℕ → Word) (K : RecordKit)
  (starts : ℕ → ℕ → ℕ → Bool) (varOf : ℕ → ℕ)
  (cP : Program Record (CExpr P.R.signature) recordData compressBits)
  (labP : Program (EX Record) (ℕ × ℕ) (EXB recordData) LabB)
  (PdP : Program Record DecoProgram recordData decoProgramBits) (islP wsP : Program Record WordProgram recordData WPB)
  (lab0P labYP : Program (EX Record) (ℕ × ℕ) (EXB recordData) LabB)
  (csP : Program Record (List (ℕ × Word)) recordData CsB)
  (clabP : Program ((ℕ × ℕ) × Record) (ℕ × ℕ) (prodBitEncoding (prodBitEncoding NB NB) recordData) LabB)
  (ssP : Program Record (List (ℕ × (ℕ × Bool))) recordData (listBitEncoding SsB))
  (slL dlL : ℕ → Bool)

/-- **The printer of the private expression with the input references.** -/
def privExprDecoInP : Program Record (CExpr P.R.signature × DecoProgram) recordData
    (prodBitEncoding compressBits decoProgramBits) :=
  withInputsP (privExprDecoP cP labP PdP islP wsP csP clabP ssP) Cat.transLabel lab0P labYP

theorem privExprDecoInP_run (r : Record)
    (hc : cP.run r = (Record.evalWith Cat Ev K starts r).2)
    (hPd : PdP.run r = Record.privPlusDeco Cat wl K varOf r) (hisl : islP.run r = Record.privIsl Cat Ev K r)
    (hws : wsP.run r = Record.evalProgram Cat Ev K r)
    (hlab : ∀ e ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0,
      labP.run ((e.1, e.2.1, nodeTok e.2.2), r) = Record.privExtraLab Cat Ev K starts varOf r e)
    (hcs : csP.run r = Record.privCores Cat Ev K starts slL dlL r)
    (hclab : ∀ cw ∈ Record.privCores Cat Ev K starts slL dlL r, ∀ k < cw.2.length,
      clabP.run ((cw.1, k), r) = Record.privCopyLab Cat Ev wl K starts slL dlL varOf r cw.1 k)
    (hss : ssP.run r = Record.privStripCores Cat Ev K starts slL r)
    (h0 : ∀ e ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0,
      lab0P.run ((e.1, e.2.1, nodeTok e.2.2), r) = Record.privInLab Cat Ev wl K starts varOf r e.1 e.2.1 0)
    (hY : ∀ e ∈ wordNodesFrom (Record.evalWith Cat Ev K starts r).2 0 0, ∀ a b,
      (eraseDecorated (Record.privP0C Cat Ev wl K starts slL dlL varOf r)).getD (nodeTok e.2.2).2.2.1.1 .empty = .cat a b →
        labYP.run ((e.1, e.2.1, nodeTok e.2.2), r) = Record.privInLab Cat Ev wl K starts varOf r e.1 e.2.1
          ((eraseDecorated (Record.privP0C Cat Ev wl K starts slL dlL varOf r)).word a).length) :
    (privExprDecoInP Cat cP labP PdP islP wsP lab0P labYP csP clabP ssP).run r =
      ((Record.evalWith Cat Ev K starts r).2,
        Record.privP0I Cat Ev wl K starts slL dlL varOf r) := by
  have he := privExprDecoP_run Cat Ev wl K starts varOf cP labP slL dlL PdP islP wsP csP
    clabP ssP r hc hPd hisl hws hlab hcs hclab hss
  unfold privExprDecoInP Record.privP0I
  rw [withInputsP_run _ _ lab0P labYP (Record.privInLab Cat Ev wl K starts varOf r) r (by rw [he]; exact h0)
    (by rw [he]; exact hY), he]

end SymPlGH.Paper.Section14Record
