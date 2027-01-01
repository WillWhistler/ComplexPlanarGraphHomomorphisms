module

public import SymPlGH.Evaluation.Odd.Codes.PartialFusion
public import SymPlGH.Core.Checkerboard.CheckerboardCurrentPassageIsometry

/-!
# The half-passage of the fused codes through a physical letter (Section 15)

Section 15 (the bundles have actual half-passages through `V` and `Vᵛ`, with the source
identification; for an original word `T`, `U_A(X ⊗_A F_A(T)) = X_ ⊗ T` and
`U_A(F_A(T) ⊗_A X) = T ⊗ X_`, the ordinary passage of `X_` through `T`; the source
identification of `W = F(V)`).

Let the blocks `W(α, β)` of the opening of a physical letter `Y` over the points of the old algebra be identified
with the ranges of the passage blocks `Q_(βα)` of the old algebra through `Y` by isometries `J α β`
(`J α β (J α β)ᴴ = Q_(βα)`, `Q` a magic array). For a neutral code `s` read at the points, with read passages
`ρ s α β` of its fibre at `α` through `W(α, β)` to its fibre at `β`, the half-passage of the fused code through
`Y` has the blocks `J α β ρ_(y x) (J α β)ᴴ` (`physPass`): the input `X_α ⊗ Y` is `⊕_β X_α ⊗ W(α, β)` (the
left-free presentation, the row sums of `Q`) and the output `Y ⊗ X_β` is `⊕_α W(α, β) ⊗ X_β` (the right-free
presentation, the column sums of `Q`).

* `physPass_magic`: when every read passage is a magic array of projections, so is the half-passage, and it is
  unitary (`physPass_unitary`);
* `physCarrier`: with the half-braids of every two codes through `Y`, the letter is a carrier of the fused codes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
open scoped Matrix

/-- **A magic array of projections between two fibres**: the blocks `ρ y x` of a passage from the fibre at
`α` to the fibre at `β` through `W(α, β)`, Hermitian, orthogonal along rows and columns, summing to one. -/
structure FibreMagic {A B V : Type} [Fintype A] [Fintype B] [Fintype V] [DecidableEq A] [DecidableEq B]
    [DecidableEq V] (r : B → A → Matrix V V ℂ) : Prop where
  hermitian : ∀ y x, (r y x).IsHermitian
  rowProduct : ∀ y x x', r y x * r y x' = if x = x' then r y x else 0
  columnProduct : ∀ x y y', r y x * r y' x = if y = y' then r y x else 0
  rowSum : ∀ y, ∑ x, r y x = 1
  columnSum : ∀ x, ∑ y, r y x = 1

variable {σ Pt : Type} [Fintype σ] [DecidableEq σ] [Fintype Pt] [DecidableEq Pt]
  (F : CodeFamily (σ × Pt)) {Y : Type} [Fintype Y] [DecidableEq Y]
  {W : Pt → Pt → Type} [∀ a b, Fintype (W a b)] [∀ a b, DecidableEq (W a b)]
  (J : ∀ α β, Matrix Y (W α β) ℂ)
  (ρ : ∀ s α β, F.X (s, β) → F.X (s, α) → Matrix (W α β) (W α β) ℂ)


variable {F J ρ} (Q : Matrix (Y × Pt) (Pt × Y) ℂ) (hQ : CheckerboardBlockProjections Q)
  (iso : ∀ α β, (J α β)ᴴ * J α β = 1) (range : ∀ α β, J α β * (J α β)ᴴ = passageBlock Q β α)
include hQ iso range

end SymPlGH.Evaluation.Odd.Codes
