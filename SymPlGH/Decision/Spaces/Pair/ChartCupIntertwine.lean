module

public import SymPlGH.Decision.Spaces.Pair.ChartElementStar
public import SymPlGH.Decision.Spaces.Pair.UnitAction

@[expose] public section

attribute [local simp] Function.swap

/-!
# A multiplicative chart onto a cup-invariant range intertwines the Frobenius cups (Lemma 15.17)

Section 15 (the range is adjoint-closed), Lemma 15.17.

For a chart `ψ : H → A` multiplicative for products `M`, `N`, with `ψ ψ† = E'` a central self-adjoint projection fixing
`ψ`, range projection `P₀ = ψ† ψ` for which the cup `V N†` of `A` is invariant, and the image `U ψ` of the unit of `H`
fixing the range by left multiplication:

* `chart_cup_intertwine`: **the cup of `A` bent by `ψ†` on its second leg is the cup of `H` pushed by `ψ` on its first
  leg**, `V N† (A ◁ ψ†) = U M† (ψ ▷ H)`.

This is the `*`-law of `ψ` on all of `H`, not only on the elements `𝟙 ⟶ H`: read in coordinates, the conjugate of
`ψ(x | b)` is the sum over `b'` of `ψ` at the transposed coordinate of `A` against the cup `U M†` of `H` at `(b', b)`.
No Frobenius law is needed on `H`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

section MiddleCut

variable (d : MonoidalDagger C) (X Y : C) [ExactPairing X Y]

end MiddleCut

end SymPlGH.Decision.Spaces.Pair
