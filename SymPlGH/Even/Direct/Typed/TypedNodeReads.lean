module

public import SymPlGH.Even.Direct.Typed.TypedElimination
public import SymPlGH.Even.Direct.Compile.CompileReads

/-!
# The typed reads and recipes of the nodes

Lemmas 13.25 and 14.34 (types by recursion on the expression). At ribbon
lifts fitting the row of a node, the typed node of a read layer is the read layer of the typed row
(`typedCExpr_readLayer`), and the typed node of the read of a strand start is the read of its typed start at the right
lift of its port (`typedStart`, `portLift`, `typedCExpr_readPieceOf`); so the typed node of a node with its reads is the
typed node with the typed reads (`typedCExpr_withReads`). An owner recipe is typed at a right lift: every address at the
lift before its word, a cup at the right lift itself, a composite keeping the right lift, and in a tensor product the
first arm at the right lift after the output of the second (`typedRecipe`). The typed node of a recipe is the typed
recipe when the typed nodes of its coupons and of its compiled caps are the typed coupons and caps
(`typedCExpr_translateRecipeCut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section ReadLayers

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

variable (e0 : ℕ) (addr : ℕ → ℕ)

end ReadLayers

/-! ## The typed read pieces -/

section ReadPieces

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters) (lo' : Letter → Fin R.letters)
  (tl : Letter → H → Letter)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- The untyped address of a typed address. -/
def untypedAddr (m : ℕ) : ℕ := (m - 1) / Fintype.card H

/-- The untyped address of a typed address is the address. -/
theorem untypedAddr_typedAddr (i : ℕ) (l : H) : untypedAddr (H := H) (typedAddr i l) = i := typedAddr_div i l

end ReadPieces

/-! ## The typed reads of a node -/

section Reads

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters) (lo' : Letter → Fin R.letters)
  (tl : Letter → H → Letter)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (X : CompressedExpansion R₀.signature) (ws : WordProgram) (addr : ℕ → ℕ)

variable (e0 : ℕ) (endOf : ℕ → Bool)

end Reads

/-! ## The typed recipes -/

section Recipes

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters R R₀.letters H) (lo : Letter → Fin R₀.letters)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (X : CompressedExpansion R₀.signature) (ws : WordProgram) (ra : ℕ → ℕ)

variable (outR : Recipe → H)
/-- The typed copy of a local address of a recipe at a right lift: the lift before the word of its global address. -/
def recipeAddrT (a : ℕ) (ρ : H) : ℕ := typedAddr a (leftLift T.σ ((ws.word (ra a)).map lo) ρ)

/-- **The typed recipe at a right lift** (Lemma 13.25 on owner recipes): every address typed at the lift before its
word, a cup at the right lift itself, a composite keeping the right lift, and in a tensor product the first arm at the
right lift after the output of the second arm, `outR` being the permutation of the output of a recipe. -/
def typedRecipe : H → Recipe → Recipe
  | ρ, .coupon l s t => .coupon l (recipeAddrT T lo ws ra s ρ) (recipeAddrT T lo ws ra t ρ)
  | ρ, .identity w => .identity (recipeAddrT T lo ws ra w ρ)
  | ρ, .cup w => .cup (typedAddr w ρ)
  | ρ, .cap w => .cap (recipeAddrT T lo ws ra w ρ)
  | ρ, .comp f g => .comp (typedRecipe ρ f) (typedRecipe ρ g)
  | ρ, .tensor f g => .tensor (typedRecipe ((outR g)⁻¹ * ρ) f) (typedRecipe ρ g)


end Recipes

end SymPlGH.Record.Direct
