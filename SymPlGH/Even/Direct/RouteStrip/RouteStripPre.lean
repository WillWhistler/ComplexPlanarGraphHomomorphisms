module

public import SymPlGH.Even.Direct.RouteStrip.RouteStripLetters
public import SymPlGH.Even.Direct.TD.TDRouteLifts

/-!
# The value of a strip of the route at its letters and its lifts

See Lemma 14.37 (the letter fit), at the lifts of the letters (Lemmas 13.25 and 14.37).

At a strip node whose entry reads a word `W` of good letters followed by its reversed dual word, with output word the
read gate at a leg port: the letters of its value are those read letters (`decoSelLetters_of_nodeLetterFit`), and
the lifts of its turn coordinates, running from the left lift of the output word (`RouteNodeLifts`, the strip being no
leaf), run from its right lift (`leftLift_readFoldOut`). These are the hypotheses `hpre` of `wordNodesFit_stripOracle`
at one strip (`stripPre_at`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Pre

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)
  (wp : CExpr R₀.signature → List ℕ) (P : DecoProgram) (turns : List (ℕ × DecoSel R₀ ℕ)) (val : ℕ → RT.Perms)
  (isLeaf : ℕ → Bool)

/-- **The letters and the lifts of the value of a strip** (Lemma 14.37): at a strip node,
no leaf, whose entry `e'` reads a word `W` of good letters followed by its reversed dual word and has as output word the
read gate at a leg port `Q`, where the turn coordinates are the reader slots of the entry, carry the readers of the
letters of the value and have the lifts of the route, the letters of the value are `W` followed by its reversed dual
word, and the lifts of the turn coordinates run from the right lift along them. -/
theorem stripPre_at {leg : List (Fin R₀.letters) → Prop} {good : Fin R₀.letters → Prop}
    {lineT : Fin RT.letters → Bool} {far dualL : Fin R₀.letters → Fin R₀.letters}
    {nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters)}
    {gate : ∀ (a : Fin R₀.letters) (Q : List (Fin R₀.letters)),
      OExpr R₀.signature Q ([far a] ++ (nextPort a Q ++ [dualL a]))}
    (laws : TypedGateLaws T leg good lineT far dualL nextPort gate) {l : ℕ} {a b : ℕ × Bool} {off : ℕ} {ρ : H}
    {W Q : List (Fin R₀.letters)} (hW : ∀ x ∈ W, good x) (hQ : leg Q)
    {e' : OExpr R₀.signature ((portWordAt ws a).map X.letterOf) ((portWordAt ws b).map X.letterOf)}
    (he : X.table l (portWordAt ws a) (portWordAt ws b) = some e')
    (hread : Expr.readLetters e' = W ++ (W.map dualL).reverse)
    (hout : (portWordAt ws b).map X.letterOf = W.map far ++ (innerPort nextPort W Q ++ (W.map dualL).reverse))
    (hwp : wp (.table l a b) = readSlots e') (hleaf : isLeaf l = false)
    (hfit : NodeLetterFit X ws wp turns P (.table l a b) off)
    (hnl : RouteNodeLifts T X ws wp P turns val isLeaf ρ (.table l a b) off) :
    decoSelLetters X.letterOf P ((turns.lookup off).getD (.lit [])) = W ++ (W.map dualL).reverse ∧
      (nodeSlotLifts T X ws wp ρ (.table l a b)).take
          (decoSelLetters X.letterOf P ((turns.lookup off).getD (.lit []))).length =
        runLifts ρ ((decoSelLetters X.letterOf P ((turns.lookup off).getD (.lit []))).map T.σ) := by
  have hE : CExpr.expandVars X ws (.table l a b) = some (⟨_, _, e'⟩, []) := by
    simp only [CExpr.expandVars, he, Option.map_some]
  have hlet : decoSelLetters X.letterOf P ((turns.lookup off).getD (.lit [])) = W ++ (W.map dualL).reverse :=
    (decoSelLetters_of_nodeLetterFit X ws wp turns P hfit hE hwp).trans hread
  refine ⟨hlet, ?_⟩
  have h := hnl.2 hleaf
  have hρ : leftLift T.σ (outLettersC X ws (.table l a b)) ρ = ρ := by
    show leftLift T.σ ((portWordAt ws b).map X.letterOf) ρ = ρ
    rw [hout]
    exact leftLift_readFoldOut T laws hW hQ ρ
  rwa [hρ] at h

end Pre

end SymPlGH.Record.Direct
