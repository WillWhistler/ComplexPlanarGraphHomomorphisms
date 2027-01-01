module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivDecoTurns
public import SymPlGH.Even.Direct.Route.RouteNormKinds

/-!
# The kinds of the turn coordinates of the evaluation expression

The oracle table of the evaluation expression fits the kinds of the turn coordinates at every word node
(`kindsFitC_privTurns`): its letters fit the turn coordinates (`hlet_privTurns`), its values at the leaves have
references of one letter (`hone_privTurns`, the leaves being no strips), and every word node reads its lifts along the
letters of its value, a leaf its leaf lifts (`routeNodeLifts_route`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L}

/-- **The oracle table of the evaluation expression fits the kinds of the turn coordinates** at every word node (the
hypothesis `KindsFitC` of the fit of the oracle), when the expression expands, the cups are read cups, the caps read
caps off the rail words, the table entries read `islReads` of their targets, one run off the leaves and the leaf lifts
at the leaves, no leaf is a strip, and the letters of the island entries have their nodes. -/
theorem kindsFitC_privTurns {RT : RecordDatum L} {H : Type} [Group H] [Fintype H] (T : LiftedLetters RT R₀.letters H)
    (X : CompressedExpansion R₀.signature)
    {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
    {letterCap : ∀ a : Letter, OExpr R₀.signature [X.letterOf (dualLetter a), X.letterOf a] []}
    (ws : WordProgram) (rail : Letter → Bool) (trL : ℕ) (slL dlL : ℕ → Bool) (cb : ℕ → ℕ)
    (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
    (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (val : ℕ → RT.Perms)
    (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x))
    (hcupX : ∀ w, X.cup w = some (readCup X.letterOf letterCup w)) (hcup_r : ∀ a, readSlots (letterCup a) = [])
    (hcapX : ∀ w, X.cap w = some (wordCapAt X.letterOf letterCap rail w)) (hcapR : ∀ a, readSlots (letterCap a) = [])
    (hcapP : ∀ w, wordPerm T.σ ((WordNode.dualWord w ++ w).map X.letterOf) = 1)
    (htabL : ∀ l u v e, X.table l u v = some e →
      (dlL l = false → ReadsInRunAt T e) ∧ (dlL l = true → ∃ Z, LeafReads T X.letterOf e Z))
    (hleafS : ∀ l, dlL l = true → slL l = false)
    (Pd : DecoProgram) (lab : NodeLab R₀) (c : CExpr R₀.signature) (Q : DecoProgram)
    (hPd : eraseDecorated Pd = ws) (hports : c.PortsBelow ws.length)
    (htab : ∀ l s t, ∀ (E : Σ u v, OExpr R₀.signature u v) (ps : List ℕ),
      CExpr.expandVars X ws (.table l s t) = some (E, ps) →
        Expr.readLetters E.2.2 = islReads trL slL dlL X.letterOf l (portWordAt ws t))
    (hlp : ∀ e ∈ wordNodesFrom c 0 0, ∀ l s t, e.2.2 = .table l s t → l ≠ trL →
      IslNodes ws slL dlL cb (Pd ++ wordExtras ws lab c ++ Q) e.1 l t)
    {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ}
    (hE : CExpr.expandVars X (eraseDecorated (Pd ++ wordExtras ws lab c ++ Q)) c = some (E, ps)) :
    KindsFitC T X (eraseDecorated (Pd ++ wordExtras ws lab c ++ Q))
      (turnCoords X letterCup (eraseDecorated (Pd ++ wordExtras ws lab c ++ Q))) tl loT hreaders₀
      (privTurns ws rail trL slL dlL cb Pd.length c) (Pd ++ wordExtras ws lab c ++ Q) 1 c 0 := by
  have hlet := hlet_privTurns rail trL slL dlL cb X T hcupX hcup_r hcapX hcapR Pd lab c Q hPd hports htab hlp 1
  have hone0 := hone_privTurns ws rail trL slL dlL cb T X (eraseDecorated (Pd ++ wordExtras ws lab c ++ Q)) Pd lab c Q
    hlp 1
  have hone : WordNodesFit T X (eraseDecorated (Pd ++ wordExtras ws lab c ++ Q)) (fun _ J o => leafFlagOf dlL J = true →
      RefsOneLetter (Pd ++ wordExtras ws lab c ++ Q)
        (((privTurns ws rail trL slL dlL cb Pd.length c).lookup o).getD (.lit []))) 1 c 0 := by
    refine WordNodesFit.mono (fun ρ J o h hf => ?_) 1 c 0 hone0
    cases J with
    | table l s t => exact h l s t rfl (hleafS l hf)
    | _ => simp [leafFlagOf] at hf
  have hex := wordNodesFit_expands T X (eraseDecorated (Pd ++ wordExtras ws lab c ++ Q)) c 1 0 hE
  have hnl : WordNodesFit T X (eraseDecorated (Pd ++ wordExtras ws lab c ++ Q))
      (RouteNodeLifts T X (eraseDecorated (Pd ++ wordExtras ws lab c ++ Q))
        (turnCoords X letterCup (eraseDecorated (Pd ++ wordExtras ws lab c ++ Q))) (Pd ++ wordExtras ws lab c ++ Q)
        (privTurns ws rail trL slL dlL cb Pd.length c) val dlL) 1 c 0 :=
    WordNodesFit.mono (fun ρ J o h => routeNodeLifts_route (T := T) (X := X)
        (ws := eraseDecorated (Pd ++ wordExtras ws lab c ++ Q)) (P := Pd ++ wordExtras ws lab c ++ Q)
        (turns := privTurns ws rail trL slL dlL cb Pd.length c) (val := val) (isLeaf := dlL)
        (letterCup := letterCup) (letterCap := letterCap) (rail := rail) hcupX hcapX hcup_r hcapR hcapP htabL ρ J o
        h.1.1 h.1.2 h.2) 1 c 0
      (WordNodesFit.and 1 c 0 (WordNodesFit.and 1 c 0 hex hlet) hone)
  exact kindsFitC_of_nodeLifts T X (eraseDecorated (Pd ++ wordExtras ws lab c ++ Q))
    (turnCoords X letterCup (eraseDecorated (Pd ++ wordExtras ws lab c ++ Q))) (privTurns ws rail trL slL dlL cb Pd.length c)
    (Pd ++ wordExtras ws lab c ++ Q) val dlL tl loT hreaders₀ hmate hdual hlo c 1 hE hlet hone hnl

end SymPlGH.Paper.Section14Record
