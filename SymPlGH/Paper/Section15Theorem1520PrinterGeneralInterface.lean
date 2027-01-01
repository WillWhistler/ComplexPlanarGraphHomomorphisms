module

public import SymPlGH.Paper.Section15Theorem1520PrinterGeneralCovers
public import SymPlGH.Paper.Section15Theorem1520TreeMapsProgram

/-!
# The input of the printer of Theorem 15.20

See Section 15 (Theorem 15.20, Step 7).

The input of the printer at a bound `N` of the nodes (`printInterface`): the dictionaries of node tensors in the
datum with the wire, those covering the nodes of size at most `N`, and the printer input of a tree map at a dictionary
(`printInput`). Some dictionary covers the nodes when the values of the states on every word of at most `N` letters
lie on finitely many rays (`exists_coverDict`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EntryForm

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The input of the printer at the bound `N`** (Theorem 15.20, Step 7): the dictionaries of node tensors in the
datum with the wire, covering the nodes of size at most `N`, and the tree of a tree map with its tensors and labels. -/
def printInterface (laws : R.Laws) (W : R.WireLetters) (hW : W.Laws) (N : ℕ)
    (hray : ∀ w : List (Fin R.letters), w.length ≤ N →
      (SymPlGH.projectiveRay ℂ '' (cplx '' {f : R.OMap [] w |
        ∃ (e : Expr R.signature [] w) (ℓ : Expr.Labels R.Perms R.readerCount e),
          f = SymPlGH.Evaluation.Odd.Record.termOf R laws e ℓ})).Finite) : PrintInterface R N where
  Dict := PrintDict R W
  Covers := PrintDict.Covers laws hW N
  exists_covers := exists_coverDict laws W hW N hray
  input := fun pd _ u => printInput W laws hW pd u

/-- The covering dictionaries of the printer input are the dictionaries covering the nodes. -/
theorem printInterface_covers (laws : R.Laws) (W : R.WireLetters) (hW : W.Laws) (N : ℕ) (hray) (pd : PrintDict R W) :
    (printInterface laws W hW N hray).Covers pd ↔ pd.Covers laws hW N := Iff.rfl

/-- The printer input of a tree map. -/
theorem printInterface_input (laws : R.Laws) (W : R.WireLetters) (hW : W.Laws) (N : ℕ) (hray) (pd : PrintDict R W)
    {word : List (Fin R.letters)} (u : PrintedTreeMap R N word) :
    (printInterface laws W hW N hray).input pd u = printInput W laws hW pd u := rfl

end SymPlGH.Paper.EntryForm
