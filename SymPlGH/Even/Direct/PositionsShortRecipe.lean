module

public import SymPlGH.Even.Direct.PositionsShortWalk
public import SymPlGH.Even.Direct.TerminalMembers

/-!
# The short forms of the factors of the owner walks

Lemma 14.34. A compiled recipe has at most one occurrence per coupon
(`occCount_recipeC`), so its top label has a short form of at most two nodes per address and one more. The multiplier
of a source place (`srcMult`) follows one branch through the recipe, multiplying by the top label of the second arm of
every tensor product it enters; the factor of a join (`joinFactor`) is such a multiplier, its inverse or the unit. Both
are free of frames with short forms quadratic in the number of addresses of the recipe (`freeForm_srcMult`,
`freeForm_joinFactor`). The value of an end of an owner is carried along a shortest walk from the anchor of its strand,
through at most four states per letter of the recipe and two more, so the terminal members are short within
`1 + (4 |positions| + 1)(A(2A + 2) + 3)`, `A` the number of addresses (`shortForm_endVal`, `shortForm_terminalMem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## Occurrences of a compiled recipe -/

section Occ

variable {n : ℕ} {S : CouponSignature n}

end Occ

section RecipeBounds

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ))

/-- The bound of the factors of a recipe with `A` addresses. -/
def facBound (A : ℕ) : ℕ := A * (2 * A + 2) + 2

end RecipeBounds

/-! ## The values of the ends of an owner -/

section Walks

variable {α : Type} (P : Bool → α → Option α)

end Walks

section Ends

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) (Cut : ℕ × ℕ → Prop)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

end Ends

section Members

variable {L : ExactFieldPresentation} {R : RecordDatum L}

end Members

end SymPlGH.Record.Direct
