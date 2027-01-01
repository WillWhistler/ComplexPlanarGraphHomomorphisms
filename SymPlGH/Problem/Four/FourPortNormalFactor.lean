module

public import Mathlib.Algebra.MvPolynomial.Funext
public import SymPlGH.Problem.Four.FourPortTernarySew
/-!
# Normal factors for a tied four-port table

The residual vanishes on group-constant legs and under all the
even adjacent ternary tests. Pinned products and the decomposed
ternary reads give this condition at a common glued factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.SheetSelector

open PlanarHom.Boolean (Cube)
open scoped BigOperators Classical

variable {G K : Type} [Field K] {d : ℕ}

/-- The residual equations for the tied four-port normal form. -/
structure IsFourPortNormalResidual (group : Fin d → G) (v : (Fin d → Cube 4) → K) : Prop where
  pinned : ∀ j, VanishesAtTiedFourPortLeg group j v
  sewn : ∀ j (test : G → Cube 3 → K), (∀ g x, ternaryOdd x = true → test g x = 0) →
    ∀ s, fourPortTernarySew group j test v s = 0

/-- The common factor has even support, and all the residual tests
annihilate the difference from its tied product. -/
structure IsFourPortNormalFactor (group : Fin d → G) (table : (Fin d → Cube 4) → K)
    (factor : G → Cube 4 → K) : Prop where
  even : ∀ g (s : FourPortParityWord true), factor g s.val = 0
  residual : IsFourPortNormalResidual group (table - fourPortTiedProduct group factor)

/-- Two normal factors of the same tied four-port table, the first nonzero on all even words, have
    the same tied product over the group. -/
theorem IsFourPortNormalFactor.product_eq (group : Fin d → G)
    (onto : Function.Surjective group) {table : (Fin d → Cube 4) → K} {p p' : G → Cube 4 → K}
    (left : IsFourPortNormalFactor group table p) (right : IsFourPortNormalFactor group table p')
    (live : ∀ g (s : FourPortParityWord false), p g s.val ≠ 0) :
    fourPortTiedProduct group p = fourPortTiedProduct group p' := by
  apply fourPortTiedProduct_eq_of_two_tiedLegs group onto p p' 0 1 (by decide) live
  have atPin (j : Fin 4) (s : Fin d → Cube 4) (pin : IsTiedFourPortLeg group j s) :
      fourPortTiedProduct group p s = fourPortTiedProduct group p' s := by
    exact (sub_eq_zero.mp (left.residual.pinned j s pin)).symm.trans
      (sub_eq_zero.mp (right.residual.pinned j s pin))
  rintro s (pinned | pinned)
  · exact atPin 0 s pinned
  · exact atPin 1 s pinned

end SymPlGH.SheetSelector
