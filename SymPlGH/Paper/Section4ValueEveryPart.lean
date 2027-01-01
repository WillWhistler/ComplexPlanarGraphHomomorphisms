module

public import SymPlGH.Paper.NormalForm.ValueExplicit
public import SymPlGH.Paper.NormalForm.TypesForm

/-!
# The value of a block in normal form, for every Hadamard part (Theorem 4.1, Lemma 4.5(ii))

Let `A` be a block in normal form `F`, with Hadamard factor `H`, scalar `c`, couplings `κ_j`, sign
vectors `b(d)` and profile law `π(d)_a = ε_a(d) π(d)`. A Hadamard part of the normal form is a
matrix `D(y, y') = ψ_y ψ_{y'} H(a_y, a_{y'})` whose sums of powers of phases are
`∑_{a_y = a} ψ_y^d = p_D(d) ε_a(d)`, with `p_D(d) ≠ 0` unless `d` is a vanishing degree. With the
local factor `λ(d) = p(d) / p_D(d)`, `p(d) = ∑_ρ ρ^d π(d)_ρ`, and `λ(d) = 0` at a vanishing
degree, the value of `A` on every graph is `c^{|E|} ∏_v λ(deg v) ∏_j I(G, S_j; κ_j) Z_D(G)`.

* `NormalForm.value_of_scaled_hadamardPart`: Lemma 4.5(ii), the formula for `μ D` with `c/μ`.
* `NormalForm.theorem_4_1`: Theorem 4.1, for every Hadamard part.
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

/-- **Lemma 4.5(ii).** Let `D(y, y') = ψ_y ψ_{y'} H(a_y, a_{y'})` be a Hadamard part of the normal
form, with factors `p_D(d)`: `∑_{a_y = a} ψ_y^d = p_D(d) ε_a(d)` for every index `a` and degree `d`,
and `p_D(d) ≠ 0` unless `d` is a vanishing degree. For every number `μ ≠ 0` the formula of
Theorem 4.1 holds with `μ D` in the place of `D` and `c/μ` in the place of `c`: on every finite
multigraph `G`,
`Z_A(G) = (c/μ)^{|E|} ∏_v λ(deg v) ∏_j I(G, S_j; κ_j) · Z_{μD}(G)`, with
`λ(d) = (∑_ρ ρ^d π(d)_ρ) / p_D(d)`, and `λ(d) = 0` at a vanishing degree. -/
theorem value_of_scaled_hadamardPart [Fintype X] {Y : Type} [Fintype Y] {D : Matrix Y Y K}
    {index : Y → Fin F.order} {ψ : Y → K}
    (entry : ∀ y y', D y y' = ψ y * ψ y' * F.hadamard (index y) (index y'))
    {pD : ℕ → K} (hpD : ∀ d, d ∉ vanishingDegrees F.phase F.magnitude → pD d ≠ 0)
    (hsum : ∀ a d, indexPowerSum index ψ a d = pD d * F.profileLaw.multiplier a d)
    {μ : K} (hμ : μ ≠ 0)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : MultiGraph V E) :
    homSum G A = (F.scale / μ) ^ Fintype.card E *
      (∏ v, explicitFactor F.phase F.magnitude F.profileLaw.vector pD (G.degree v)) *
      (∏ j, siteInsertedIsingSum G (fun _ => F.coupling j) (fun v => F.signVector (G.degree v) j)) *
      homSum G (μ • D) := by
  rw [homSum_eq_explicit (F := F) (D := μ • D) (index := index) (ψ := ψ) hμ
    (fun y y' => by rw [Matrix.smul_apply, entry, smul_eq_mul]; ring)
    (ε := F.profileLaw.multiplier) (π := F.profileLaw.vector) (c := pD)
    (Z := vanishingDegrees F.phase F.magnitude) (fun a d => F.profileLaw.profile_eq a d)
    (fun d hd a => hd a) hpD hsum F.signVector
    (fun d s a => profileSignVector_spec F.signLaw d s a) G]
  ring

/-- **Theorem 4.1** (the value of a block in normal form), for every Hadamard part. Let
`D(y, y') = ψ_y ψ_{y'} H(a_y, a_{y'})` be a Hadamard part of the normal form of `A`, with factors
`p_D(d)`: `∑_{a_y = a} ψ_y^d = p_D(d) ε_a(d)` for every index `a` and degree `d`, and `p_D(d) ≠ 0`
unless `d` is a vanishing degree; let `λ(d) = p(d) / p_D(d)` be the quotient of the two power
sums, `p(d) = ∑_ρ ρ^d π(d)_ρ`, with `λ(d) = 0` at a vanishing degree. Then for every finite
multigraph `G`,
`Z_A(G) = c^{|E|} ∏_v λ(deg v) ∏_j I(G, S_j; κ_j) · Z_D(G)`,
with `S_j` the set of vertices `v` with `b(deg v)_j = 1`. -/
theorem theorem_4_1 [Fintype X] {Y : Type} [Fintype Y] {D : Matrix Y Y K}
    {index : Y → Fin F.order} {ψ : Y → K}
    (entry : ∀ y y', D y y' = ψ y * ψ y' * F.hadamard (index y) (index y'))
    {pD : ℕ → K} (hpD : ∀ d, d ∉ vanishingDegrees F.phase F.magnitude → pD d ≠ 0)
    (hsum : ∀ a d, indexPowerSum index ψ a d = pD d * F.profileLaw.multiplier a d)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : MultiGraph V E) :
    homSum G A = F.scale ^ Fintype.card E *
      (∏ v, explicitFactor F.phase F.magnitude F.profileLaw.vector pD (G.degree v)) *
      (∏ j, siteInsertedIsingSum G (fun _ => F.coupling j) (fun v => F.signVector (G.degree v) j)) *
      homSum G D := by
  have h := F.value_of_scaled_hadamardPart entry hpD hsum one_ne_zero G
  rwa [div_one, one_smul] at h

end NormalForm

end SymPlGH.Paper
