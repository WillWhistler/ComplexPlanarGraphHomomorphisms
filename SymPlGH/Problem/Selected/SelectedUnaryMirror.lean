module

public import SymPlGH.Problem.Selected.SelectedUnarySeed
public import SymPlGH.Problem.Placed.PlacedUnaryProduct
public import SymPlGH.Problem.Cyclic.CyclicFieldConditions
public import SymPlGH.Problem.Marked.MarkedMirror
public import SymPlGH.Problem.CycleKernelAlgebra

/-!
# Literal conjugates and selected even marks in the augmented palette

The closed product roster supplies each conjugate by a positive
pointwise power at the opposite grade. A selected unary retains
its own normalized table when used as a new official label.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

namespace PlacedUnaryPalette

variable (A : PlacedUnaryPalette R) (roots : ProductRootResources A.presentation)

local notation "Q" => PlacedUnaryPalette.presentation (PlacedUnaryPalette.product A roots)
local notation "S" => PlacedUnaryPalette.residuePalette (PlacedUnaryPalette.product A roots)
local notation "embed" => P.field.complexEmbedding

private theorem pow_period {K : Type*} [Field K] {x : K} {a b : ℕ}
    (root : x^a=1) (divides : a ∣ b) : x^b=1 := by
  obtain ⟨m,rfl⟩ := divides
  rw [pow_mul,root,one_pow]

end PlacedUnaryPalette

namespace SelectedUnaryBank

variable (B : SelectedUnaryBank R) (roots : ProductRootResources B.seed.presentation)

local notation "Q" => PlacedUnaryPalette.presentation (PlacedUnaryPalette.product (SelectedUnaryBank.seed B) roots)
local notation "S" => PlacedUnaryPalette.residuePalette (PlacedUnaryPalette.product (SelectedUnaryBank.seed B) roots)
local notation "embed" => P.field.complexEmbedding

end SelectedUnaryBank
end SymPlGH.TwoSorted
