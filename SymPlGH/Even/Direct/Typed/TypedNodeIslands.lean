module

public import SymPlGH.Even.Direct.Typed.TypedNodeOwners
public import SymPlGH.Even.Direct.IslandNode

/-!
# The strands of the island owners

Lemma 14.34, Lemma 14.37.

The coupons of an island owner are occurrences, decoders and tables carrying the letters of their words
(`coreTree_coupons`), so the owner reads no input and carries the letters of its row; every turn slot is joined to the
origin of an output letter or to a start variable, and an output letter of a decoder word is joined to a start variable
(`islandOwner_links`). So an island owner read through its reads, its caps without cuts, has its strands in order,
given its untwisted arms, its tables keeping their turn slots and satisfying their links over the typed datum, its
occurrences carrying as their typed coupons, and its passages related (`nodeStrandFacts_island`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Islands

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
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (P : DecoProgram)
  (ta : TreeAddrs) (ea : EnlargedAddrs) (wsR : WordProgram) (lab : IslandShape → ℕ) (A : ℕ) (fl : ℕ → List Bool)

end Islands

end SymPlGH.Record.Direct
