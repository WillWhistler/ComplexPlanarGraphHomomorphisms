module

public import SymPlGH.Even.Direct.Route.RouteLiftTables
public import SymPlGH.Evaluation.Odd.Record.StrandTurnCoords

/-!
# The word coordinates of an expression over two tables agreeing at its table nodes

Lemmas 14.34 and 14.37: the turn coordinates and the word coordinates of an expression depend on the
table of the expansion only at the words of its table nodes. So two expansions with unread rail caps that differ only in
their tables, agreeing at the words of the table nodes of an expression, give it the same word coordinates
(`wordCoords_turnCoords_congr_tables`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Tables

variable {L : ExactFieldPresentation} {R : RecordDatum L} (lo : Letter → Fin R.letters)
  (hd : ∀ a, lo (dualLetter a) = R.dual (lo a)) (rail : Letter → Bool)
  (table table' : ℕ → (u v : Word) → Option (OExpr R.signature (u.map lo) (v.map lo))) (ws : WordProgram)

/-- **The word coordinates of an expression over two tables agreeing at its table nodes are equal**: the turn
coordinates of every node read the table only at the words of the node, and the arities of the first arms are those of
the expansions, which agree (`expandVars_congr_tables`). -/
theorem wordCoords_turnCoords_congr_tables :
    ∀ c : CExpr R.signature,
      c.TablesAll (fun l s t => table' l (portWordAt ws s) (portWordAt ws t) =
        table l (portWordAt ws s) (portWordAt ws t)) →
      wordCoords ws (datumExpansionAt lo hd rail table')
          (turnCoords (datumExpansionAt lo hd rail table') (letterCupOf lo hd) ws) c =
        wordCoords ws (datumExpansionAt lo hd rail table)
          (turnCoords (datumExpansionAt lo hd rail table) (letterCupOf lo hd) ws) c
  | .table l s t, h => by
      have h' : table' l (portWordAt ws s) (portWordAt ws t) = table l (portWordAt ws s) (portWordAt ws t) := h
      simp only [wordCoords, turnCoords, datumExpansionAt, h']
      cases table l (portWordAt ws s) (portWordAt ws t) <;> rfl
  | .comp f g, h => by
      simp only [wordCoords, arityC, wordCoords_turnCoords_congr_tables f h.1,
        wordCoords_turnCoords_congr_tables g h.2, expandVars_congr_tables lo hd rail table table' ws f h.1]
  | .tensor f g, h => by
      simp only [wordCoords, arityC, wordCoords_turnCoords_congr_tables f h.1,
        wordCoords_turnCoords_congr_tables g h.2, expandVars_congr_tables lo hd rail table table' ws f h.1]
  | .occ _, _ => rfl
  | .read _, _ => rfl
  | .identity _, _ => rfl
  | .cup _, _ => rfl
  | .cap _, _ => rfl
  | .select _, _ => rfl

end Tables

end SymPlGH.Record.Direct
