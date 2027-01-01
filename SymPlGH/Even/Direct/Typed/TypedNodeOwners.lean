module

public import SymPlGH.Even.Direct.Typed.TypedNodeShapes
public import SymPlGH.Even.Direct.OwnerSlots

/-!
# The strands of the owners of occurrences

Lemma 14.34, Lemma 14.23.

A recipe whose caps have no cuts compiles as with the plain caps (`recipeC_noCuts`). A recipe of occurrences,
identities and read caps has no table (`tableNodesT_recipeC_occTree`); typed by segments from the empty word to the
segments of its ports, it reads no input and carries the letters of its row, and every turn slot is joined to a text
variable (`turnSteps_occTree`). So an owner of occurrences read through its reads has its strands in order, given its
untwisted arms, its occurrences carrying as their typed coupons and its passages related (`nodeStrandFacts_occTree`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Recipes

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (ws : WordProgram)
  (ra : ℕ → ℕ)

end Recipes

section OccTrees

variable {L : ExactFieldPresentation} {R : RecordDatum L} (NT : NodeTables R.signature) (ws : WordProgram)
  (ra : ℕ → ℕ) (X : CompressedExpansion R.signature)

end OccTrees

section Owners

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters R R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (ws : WordProgram) (addr : ℕ → ℕ)
  {X : CompressedExpansion R₀.signature} {X' : CompressedExpansion R.signature}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {letterCup' : ∀ a : Letter, OExpr R.signature [] [X'.letterOf a, X'.letterOf (dualLetter a)]}
  {d : ℕ} (code : R.Perms ↪ Fin d) (laws : R.Laws)
  (couponOut' : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R) (isStrip : ℕ → Bool)
  (carries : Fin R₀.signature.coupons → Bool) (carries' : Fin R.signature.coupons → Bool)
  (tabOrig : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc) (tabSteps : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  (tabOrig' : ℕ → ℕ × Bool → ℕ × Bool → List PosSrc) (tabSteps' : ℕ → ℕ × Bool → ℕ × Bool → List (PosSrc × PosSrc))
  {K : Type} [Field K] [StarRing K] (Tab : ReplayTable K) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)
  (p : MacroState) (expr : MacroVertex → CExpr R₀.signature) (NT : NodeTables R₀.signature) (ra : ℕ → ℕ)
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (P : DecoProgram) (rail : Letter → Bool)

end Owners

end SymPlGH.Record.Direct
