module

public import SymPlGH.Paper.Section4ValueEveryPart

/-!
# Theorem 4.1 in full

Theorem 4.1 (the value of a block in normal form) for every Hadamard part `D` of the normal form
of `A`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Grid
open scoped BigOperators

variable {K : Type} [Field K]

namespace NormalForm

variable {X : Type} {A : X → X → K} (F : NormalForm A)

/-- **Theorem 4.1** (the value of a block in normal form). Let
`D(y, y') = ψ_y ψ_{y'} H(a_y, a_{y'})` be a Hadamard part of the normal form of `A`: its sums of
powers of phases are `∑_{a_y = a} ψ_y^d = p_D(d) ε_a(d)` for every index `a` and every degree
`d`, with `p_D(d) ≠ 0` unless `d` is a vanishing degree. Let `λ(d) = p(d) / p_D(d)` be the
quotient of the two power sums, `p(d) = ∑_ρ ρ^d π(d)_ρ`, with `λ(d) = 0` at a vanishing degree.
Then for every graph `G`,
`Z_A(G) = c^{|E|} ∏_v λ(deg v) ∏_j I(G, S_j; κ_j) · Z_D(G)`,
with `S_j` the set of vertices `v` with `b(deg v)_j = 1`. -/
theorem homSum_eq_full [Fintype X] {Y : Type} [Fintype Y] {D : Matrix Y Y K}
    {index : Y → Fin F.order} {ψ : Y → K}
    (entry : ∀ y y', D y y' = ψ y * ψ y' * F.hadamard (index y) (index y'))
    {pD : ℕ → K} (hpD : ∀ d, d ∉ vanishingDegrees F.phase F.magnitude → pD d ≠ 0)
    (hsum : ∀ a d, indexPowerSum index ψ a d = pD d * F.profileLaw.multiplier a d)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : MultiGraph V E) :
    homSum G A = F.scale ^ Fintype.card E *
      (∏ v, explicitFactor F.phase F.magnitude F.profileLaw.vector pD (G.degree v)) *
      (∏ j, siteInsertedIsingSum G (fun _ => F.coupling j) (fun v => F.signVector (G.degree v) j)) *
      homSum G D :=
  F.theorem_4_1 entry hpD hsum G

/-- **Theorem 4.1 (the value of a block in normal form).** The printed statement: `homSum_eq_full`. -/
alias homSum_eq := homSum_eq_full

end NormalForm

end SymPlGH.Paper
