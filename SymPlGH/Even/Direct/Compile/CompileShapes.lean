module

public import SymPlGH.Even.Direct.RecordCompressed
public import SymPlGH.Even.Direct.PassageTable

/-!
# Typed owner recipes and the leaves of island owners

Lemma 14.20 (an owner is read as a state of its port words),
Lemma 14.34 (every owner of the program is expanded into its recipe) and Lemma 14.22
(the child of an island completion is the completed map of an actual filled
old-output state, whose leaves are completed coupons on old letters).

* `Expr.Typed`, `RecipeTyped`, `Macro.OwnersTyped`: an owner recipe is a state (empty source) whose
  target is the concatenation of the words at its ports, and every composition inside it joins equal
  words. These are the owners that the compiled expression reads constructor by constructor.
* `ReplayTable.physicalLabel`, `ReplayTable.physicalLetter`: the physical coupons (COPY, the two
  corners, the two strips, the decoders of both shores) and the physical letters (`A_L`, `A_R`, the
  host).
* `ReplayTable.islandLeaves`: the coupons of the record expression of an owner. For an island
  owner (a recipe containing a physical coupon) these are its old coupons, each with the old letters
  of its ports (the physical gadgets of the island tree are not coupons of the record expression);
  for every other owner they are the coupons of its recipe (`recipeCoupons`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- Every composition inside a recipe joins equal words (for Lemma 14.13). -/
def Expr.Typed (ws : WordProgram) : Expr → Prop
  | .coupon _ _ _ => True
  | .identity _ => True
  | .cup _ => True
  | .cap _ => True
  | .comp f g => f.Typed ws ∧ g.Typed ws ∧ f.tgt ws = g.src ws
  | .tensor f g => f.Typed ws ∧ g.Typed ws

/-- **A typed owner recipe** (for Lemma 14.13): a state of the word `ports` (the concatenation of the words
at the ports of its node), every composition joining equal words. -/
def RecipeTyped (ws : WordProgram) (recipe : Expr) (ports : Word) : Prop :=
  recipe.Typed ws ∧ recipe.src ws = [] ∧ recipe.tgt ws = ports

/-- Every owner of a drawing is typed on the words at its ports. -/
def Macro.OwnersTyped (m : Macro) : Prop :=
  ∀ v ∈ m.2.2, ∀ recipe, v.1 = .inr recipe → RecipeTyped m.1 recipe (v.2.flatMap (portWord (macroWord m)))

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The physical coupons: COPY, the two corners, the two strips and the decoders of both shores. -/
def physicalLabel (l : ℕ) : Bool :=
  l == T.L.copy || l == T.L.cornerP || l == T.L.cornerQ || l == T.strip false || l == T.strip true ||
    (T.decoders false).contains l || (T.decoders true).contains l

end ReplayTable

end SymPlGH.Record.Direct
