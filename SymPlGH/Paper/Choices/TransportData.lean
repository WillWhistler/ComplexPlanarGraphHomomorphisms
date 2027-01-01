module

public import SymPlGH.Paper.Choices.Defs
public import SymPlGH.Paper.Formula.Transport

/-!
# The multiplicative comparison of two purifications

Section 47. Let `B` and `B̃` be two purifications
of one table. The positive moduli of the entries of `B` generate a subgroup
`J` of the positive rationals, and

  `Δ(|B(x, y)|) = B̃(x, y) / (B(x, y) / |B(x, y)|)`

is a well-defined homomorphism on `J`: a relation among the moduli of `B`
makes the corresponding product of entries a root of unity, and then the
products for `B` and `B̃` agree. Every value of `Δ` is a root of unity times
a positive real, and `|Δ|` is injective.

`RelationTransport B B̃` packages such a comparison in the form of the map
`transport π γ` (`Paper.Formula.Transport`): a group `U` with an injective
positive map `π` to the rationals carrying every entry of `B` as a root of
unity times `π u`, and a map `γ` with `transport π γ (B x y) = B' x y`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.Choices

open SymPlGH.Paper.Formula

variable {l r : ℕ}

/-- A multiplicative comparison from `B` to `B'` (Section 47): the
entries of `B` are roots of unity times values of an injective positive map
`π : U →* ℚˣ`, the map `J(ζ π(u)) = ζ γ(u)` sends `B` to `B'` entrywise,
every `γ u` is a root of unity times a positive real, and `|γ u| = 1` only
at `u = 1`. -/
structure RelationTransport (B B' : Fin l → Fin r → ℂ) where
  U : Type
  [group : CommGroup U]
  π : U →* ℚˣ
  γ : U →* ℂˣ
  injective : Function.Injective π
  positive : ∀ u, 0 < ((π u : ℚˣ) : ℚ)
  purified : ∀ x y, IsPurified π (B x y)
  entry : ∀ x y, transport π γ (B x y) = B' x y
  phase_torsion : ∀ u, IsOfFinOrder (((γ u : ℂˣ) : ℂ) / (‖((γ u : ℂˣ) : ℂ)‖ : ℂ))
  norm_eq_one : ∀ u, ‖((γ u : ℂˣ) : ℂ)‖ = 1 → u = 1

attribute [instance] RelationTransport.group

end SymPlGH.Paper.Choices
