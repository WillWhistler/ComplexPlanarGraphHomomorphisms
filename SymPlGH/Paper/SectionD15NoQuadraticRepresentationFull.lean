module

public import SymPlGH.Paper.TwistedQuadRepresentation

/-!
# Theorem D.15 in full

`twistedQuad_no_quadraticRepresentation_full`: if `g` has a monomial of degree at least four,
`Q_g` has no quadratic representation, even with two bijections for the rows and the columns; in
particular no permutation of the colours carries `Q_g` to `Q_0`.
-/

@[expose] public section

namespace SymPlGH.Paper

open TwistedQuad

/-- **Theorem D.15 (no quadratic representation), in full.** If some monomial of `g` has degree
at least four, then there are no bijections `ρ, ρ' : 𝔽₂^(2r) ≃ 𝔽₂^r × 𝔽₂^r` and no polynomial `p`
of degree at most two with `Q_g(ρ u, ρ' v) = (-1)^p(u, v)` for all `u, v`; in particular no
permutation `π` of the colours satisfies `Q_g(π x, π x') = Q_0(x, x')` for all `x, x'`. -/
theorem twistedQuad_no_quadraticRepresentation_full {r : ℕ} {g : (Fin r → ZMod 2) → ZMod 2}
    (hdeg : ∃ T : Finset (Fin r), 4 ≤ T.card ∧ anfCoeff g T ≠ 0) :
    (¬ ∃ (ρ ρ' : (Fin (2 * r) → ZMod 2) ≃ Col r)
        (p : (Fin (2 * r) ⊕ Fin (2 * r) → ZMod 2) → ZMod 2),
        IsQuadraticPoly p ∧ ∀ u v, twistedQuad r g (ρ u) (ρ' v) = (-1) ^ (p (Sum.elim u v)).val) ∧
      ¬ ∃ π : Col r ≃ Col r, ∀ x y, twistedQuad r g (π x) (π y) = twistedQuad r 0 x y :=
  ⟨twistedQuad_no_quadraticRepresentation_core hdeg, twistedQuad_not_relabel_zero hdeg⟩

/-- **Theorem 50.15 (no quadratic representation).** The printed statement: `twistedQuad_no_quadraticRepresentation_full`. -/
alias twistedQuad_no_quadraticRepresentation := twistedQuad_no_quadraticRepresentation_full

end SymPlGH.Paper
