module

public import SymPlGH.Even.Direct.TD.TDRouteLifts
public import SymPlGH.Even.Direct.Route.RouteNormP
public import SymPlGH.Even.Direct.Route.RouteSlotKinds

/-!
# The kinds of the turn coordinates from the lifts of the word nodes

Lemma 14.37 (decision of the split at the letter midpoint), read at the typed datum of
Section 13 and Lemma 14.37.

At a word node whose turn coordinates carry the readers of the letters of its value, the value follows the lifts of
the turn coordinates when the lifts of the node run along its letters from the left lift of its output and, at a leaf,
its references have at most one letter (`nodeLiftsFollow_of_nodeLifts`). Hence the kinds of the turn coordinates fit
the typed letters at every word node (`kindsFitC_of_nodeLifts`, from `kindsFitC_of_follow`). A table split by the
kinds of the word nodes keeps the values at the leaves when the leaves are no strips
(`wordNodesFit_leafRefs_normTurns`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Follow

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ) (turns : List (ℕ × DecoSel R₀ ℕ)) (P : DecoProgram) (val : ℕ → RT.Perms)
  (isLeaf : ℕ → Bool)

/-- **The value of a word node follows the lifts of its turn coordinates** (Lemma 13.25): off the leaves the lifts
run along its letters from the left lift of the output; at a leaf its references have at most one letter, the turn
coordinates carrying the readers of its letters. -/
theorem nodeLiftsFollow_of_nodeLifts {ρ : H} {J : CExpr R₀.signature} {off : ℕ}
    (hex : ∃ E ps, CExpr.expandVars X ws J = some (E, ps)) (hlet : NodeLetterFit X ws wp turns P J off)
    (hone : leafFlagOf isLeaf J = true → RefsOneLetter P ((turns.lookup off).getD (.lit [])))
    (hnl : RouteNodeLifts T X ws wp P turns val isLeaf ρ J off) : NodeLiftsFollow T X ws wp turns P ρ J off := by
  cases hf : leafFlagOf isLeaf J
  · unfold NodeLiftsFollow
    exact selLiftsFollow_of_run T X.letterOf P _ _ _ (hnl.2 hf)
  · obtain ⟨E, ps, hE⟩ := hex
    exact nodeLiftsFollow_of_oneLetter hE hlet (hone hf)

variable [Fintype H] (tl : Letter → H → Letter) (loT : Letter → Fin RT.letters)
  (hreaders₀ : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a)

/-- **The kinds of the turn coordinates fit the typed letters** (Section 13 and Lemma 14.37; the hypothesis `hfit` of
`rwTurnValues`): at an expression with an expansion whose turn coordinates carry the readers of the letters of the
values of the table, when the lifts of every word node run along the letters of its value from the left lift of the
output, the leaves reading references of at most one letter. -/
theorem kindsFitC_of_nodeLifts (hmate : ∀ x, T.σ (X.letterOf (dualLetter x)) = (T.σ (X.letterOf x))⁻¹)
    (hdual : ∀ x l, tl (dualLetter x) (T.σ (X.letterOf x) * l) = dualLetter (tl x l))
    (hlo : ∀ x l, loT (tl x l) = T.lo l (X.letterOf x)) (c : CExpr R₀.signature) (ρ : H)
    {E : Σ u v, OExpr R₀.signature u v} {ps : List ℕ} (hE : CExpr.expandVars X ws c = some (E, ps))
    (hlet : WordNodesFit T X ws (fun _ J o => NodeLetterFit X ws wp turns P J o) ρ c 0)
    (hone : WordNodesFit T X ws (fun _ J o => leafFlagOf isLeaf J = true →
      RefsOneLetter P ((turns.lookup o).getD (.lit []))) ρ c 0)
    (hnl : WordNodesFit T X ws (RouteNodeLifts T X ws wp P turns val isLeaf) ρ c 0) :
    KindsFitC T X ws wp tl loT hreaders₀ turns P ρ c 0 :=
  kindsFitC_of_follow T X ws wp turns P tl loT hreaders₀ hmate hdual hlo ρ c 0 hlet
    (WordNodesFit.mono (fun _ _ _ h => nodeLiftsFollow_of_nodeLifts T X ws wp turns P val isLeaf h.1.1.1 h.1.1.2
      h.1.2 h.2) ρ c 0
      (WordNodesFit.and ρ c 0 (WordNodesFit.and ρ c 0 (WordNodesFit.and ρ c 0
        (wordNodesFit_expands T X ws c ρ 0 hE) hlet) hone) hnl))

end Follow

section Leaves

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (turns : List (ℕ × DecoSel R₀ ℕ)) (P : DecoProgram) (isLeaf stripL : ℕ → Bool) (trLabel : ℕ)

/-- **A table split by the kinds of the word nodes keeps the values at the leaves** when no leaf is a strip: a leaf
table has kind `0`. -/
theorem wordNodesFit_leafRefs_normTurns (hleaf : ∀ l, isLeaf l = true → stripL l = false) (c : CExpr R₀.signature)
    (ρ : H)
    (hone : WordNodesFit T X ws (fun _ J o => leafFlagOf isLeaf J = true →
      RefsOneLetter P ((turns.lookup o).getD (.lit []))) ρ c 0) :
    WordNodesFit T X ws (fun _ J o => leafFlagOf isLeaf J = true →
      RefsOneLetter P (((normTurns P.len (wordKinds stripL trLabel c) turns).lookup o).getD (.lit []))) ρ c 0 := by
  refine WordNodesFit.mono (fun _ J o h hJ => ?_) ρ c 0
    (WordNodesFit.and ρ c 0 hone (wordNodesFit_kinds_self stripL trLabel T X ws ρ c))
  obtain ⟨h1, hk⟩ := h
  rw [getD_lookup_normTurns, hk]
  cases J
  case table l s t =>
    have hs : stripL l = false := hleaf l hJ
    have h0 : (wordKinds stripL trLabel (CExpr.table l s t : CExpr R₀.signature)).getD 0 0 = 0 := by
      simp [wordKinds, hs]
    rw [h0, normAt_zero]
    exact h1 hJ
  all_goals simp [leafFlagOf] at hJ

end Leaves

end SymPlGH.Record.Direct
