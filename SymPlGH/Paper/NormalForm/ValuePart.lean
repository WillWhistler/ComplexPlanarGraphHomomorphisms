module

public import SymPlGH.Paper.NormalForm.Value

/-!
# The value formula with any Hadamard part

A Hadamard part of a normal form is a matrix `D(y, y') = μ ψ_y ψ_{y'} H(a_y, a_{y'})`
with root-of-unity phases whose power sums `∑_{a_y = a} ψ_y^d` are `c(d) ε_a(d)`,
where `ε_a(d)` are the multipliers of the profile law (`π_{0,a}(d) = ε_a(d) π(d)`),
`c(d) ≠ 0` at every degree at which some class does not vanish, and the power sums
vanish at the other degrees. For every such `D` and every finite multigraph,

  `Z_A(G) = (λ/μ)^{|E|} ∏_v r(deg v) · Z_D(G) · ∏_j I(G, S_j; κ_j)`

with the local factor read off `D`:
`r(d) = ∑_k (ρ_k θ_{(0,a,k)})^d / ∑_{a_y = a} ψ_y^d` at any index `a` where the
denominator is not zero, and `r(d) = 0` if there is none. With `μ = 1` and the
phases at bit vector `0` (each colour once, when no power sum cancels) this is
the formula of the display.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Grid
open scoped BigOperators

variable {K : Type} [Field K]

/-- The power sum `∑_{a_y = a} ψ_y^d` of the twins of index `a`. -/
def indexPowerSum {Y I : Type} [Fintype Y] [DecidableEq I] (index : Y → I) (ψ : Y → K) (a : I)
    (d : ℕ) : K :=
  ∑ y ∈ Finset.univ.filter (index · = a), ψ y ^ d

namespace NormalForm

variable {X : Type} {A : X → X → K} (F : NormalForm A)

open Classical in
/-- **The local factor read off a Hadamard part**:
`r(d) = ∑_k (ρ_k θ_{(0,a,k)})^d / ∑_{a_y = a} ψ_y^d` at an index `a` whose power
sum at `d` is not zero, and zero if every power sum at `d` vanishes. -/
def partFactor {Y : Type} [Fintype Y] (index : Y → Fin F.order) (ψ : Y → K) (d : ℕ) : K :=
  if h : ∃ a, indexPowerSum index ψ a d ≠ 0 then
    (∑ k, (F.magnitude k * F.phase 0 (Classical.choose h) k) ^ d) /
      indexPowerSum index ψ (Classical.choose h) d
  else 0

variable {F}

open Classical in
/-- The twin sum of a class with bit vector `0` is its multiplier times one
number `P(d)`. -/
theorem twinSum_multiplier {ε : Fin F.order → ℕ → K} {π : ℕ → K → K}
    (hprof : ∀ a d, phaseProfile F.phase F.magnitude 0 a d = ε a d • π d)
    (a : Fin F.order) (d : ℕ) :
    ∑ k, (F.magnitude k * F.phase 0 a k) ^ d =
      ε a d * ∑ r ∈ Finset.univ.image F.magnitude, r ^ d * π d r := by
  simp only [mul_pow]
  have h := sum_magnitudeWeight F.phase F.magnitude (fun r => r ^ d) 0 a d
  refine h.trans ?_
  rw [hprof, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **The twin sums against a Hadamard part**: at every class with bit vector
`0`, the twin sum is the local factor times the power sum of the Hadamard part. -/
theorem twinSum_partFactor {Y : Type} [Fintype Y] {index : Y → Fin F.order} {ψ : Y → K}
    {ε : Fin F.order → ℕ → K} {π : ℕ → K → K} {c : ℕ → K} {Z : Set ℕ}
    (hprof : ∀ a d, phaseProfile F.phase F.magnitude 0 a d = ε a d • π d)
    (hZdef : ∀ d ∈ Z, ∀ a, phaseProfile F.phase F.magnitude 0 a d = 0)
    (hc : ∀ d, d ∉ Z → c d ≠ 0) (hμ : ∀ a d, indexPowerSum index ψ a d = c d * ε a d)
    (a : Fin F.order) (d : ℕ) :
    ∑ k, (F.magnitude k * F.phase 0 a k) ^ d = F.partFactor index ψ d * indexPowerSum
      index ψ a d := by
  by_cases h : ∃ a, indexPowerSum index ψ a d ≠ 0
  · have h₀ := Classical.choose_spec h
    rw [hμ] at h₀
    have hc₀ : c d ≠ 0 := left_ne_zero_of_mul h₀
    have hε₀ : ε (Classical.choose h) d ≠ 0 := right_ne_zero_of_mul h₀
    unfold partFactor
    rw [dite_eq_left h, twinSum_multiplier hprof, twinSum_multiplier hprof, hμ, hμ]
    field_simp
  · unfold partFactor
    rw [dite_eq_right h, zero_mul]
    by_cases hd : d ∈ Z
    · have h0 : phaseProfile F.phase F.magnitude 0 a d = (0 : K) • phaseProfile F.phase
        F.magnitude 0 a d := by
        rw [hZdef d hd a, smul_zero]
      rw [twinSum_of_profile F.phase F.magnitude h0, zero_mul]
    · push Not at h
      have hε : ε a d = 0 := by
        have := h a
        rw [hμ] at this
        exact (mul_eq_zero.1 this).resolve_left (hc d hd)
      rw [twinSum_multiplier hprof, hε, zero_mul]

/-- The value formula with any Hadamard part, for any choice of the vectors
`b(d)` of the sign law. -/
theorem homSum_eq_of_part_signs [Fintype X] {Y : Type} [Fintype Y] {D : Matrix Y Y K}
    {index : Y → Fin F.order} {ψ : Y → K} {μ : K} (hμ0 : μ ≠ 0)
    (entry : ∀ y y', D y y' = μ * ψ y * ψ y' * F.hadamard (index y) (index y'))
    {ε : Fin F.order → ℕ → K} {π : ℕ → K → K} {c : ℕ → K} {Z : Set ℕ}
    (hprof : ∀ a d, phaseProfile F.phase F.magnitude 0 a d = ε a d • π d)
    (hZdef : ∀ d ∈ Z, ∀ a, phaseProfile F.phase F.magnitude 0 a d = 0)
    (hc : ∀ d, d ∉ Z → c d ≠ 0) (hμ : ∀ a d, indexPowerSum index ψ a d = c d * ε a d)
    (b : ℕ → Fin F.bits → Bool)
    (hb : ∀ d s a, phaseProfile F.phase F.magnitude s a d =
      signCharacter (K := K) (b d) s • phaseProfile F.phase F.magnitude 0 a d)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : MultiGraph V E) :
    homSum G A = (F.scale / μ) ^ Fintype.card E * (∏ v, F.partFactor index ψ (G.degree v)) *
      homSum G D *
      ∏ j, siteInsertedIsingSum G (fun _ => F.coupling j) (fun v => b (G.degree v) j) := by
  let T := (Fin F.bits → Fin 2) × Fin F.order × Fin F.twins
  let φ : T → K := fun p => F.magnitude p.2.2 * F.phase p.1 p.2.1 p.2.2
  have h1 : homSum G A = ∑ σ : V → T, ∏ ε, F.scale * φ (σ (G.src ε)) * φ (σ (G.dst ε)) *
      F.hadamard (σ (G.src ε)).2.1 (σ (G.dst ε)).2.1 *
      gridFactor F.coupling (σ (G.src ε)).1 (σ (G.dst ε)).1 := by
    unfold homSum
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl V) F.colour) _ _ fun σ => ?_
    refine Finset.prod_congr rfl fun ε _ => ?_
    simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply,
      id_eq, F.entry_apply, φ]
    ring
  have h2 := gridSum_factor (K := K) G (C := fun _ => T) (fun _ p => p.2.1) (fun _ p => p.1)
    (fun _ p => φ p) F.scale F.hadamard F.coupling
    (fun _ a l => F.partFactor index ψ l * indexPowerSum index ψ a l) (fun _ l => b l)
    (fun _ a l s => by
      refine (sum_filter_triple (fun p => φ p ^ l) a s).trans ?_
      refine (twinSum_of_profile F.phase F.magnitude (hb l s a)).trans ?_
      rw [twinSum_partFactor hprof hZdef hc hμ a l]
      ring)
  have h3 : homSum G D =
      ∑ a : V → Fin F.order, (∏ ε, μ * F.hadamard (a (G.src ε)) (a (G.dst ε))) *
        ∏ v, indexPowerSum index ψ (a v) (G.degree v) := by
    have h := coreSum_eq (K := K) G (C := fun _ => Y) (fun _ y => index y) (fun _ y => ψ y) μ
      F.hadamard (fun _ a l => indexPowerSum index ψ a l) (fun _ a l => rfl)
    refine Eq.trans ?_ h
    unfold homSum
    simp only [entry]
  rw [h1]
  refine h2.trans ?_
  rw [h3]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, div_pow]
  field_simp


/-- **The value of a block in normal form, with any Hadamard part** (Theorem 4.1 and Lemma 4.3). Let
`D(y, y') = μ ψ_y ψ_{y'} H(a_y, a_{y'})` with power sums
`c(d) ε_a(d)` against the multipliers `ε` of the profile law, `c(d) ≠ 0` off the
set `Z` of degrees at which every class vanishes. On every finite multigraph
the value of the block is `(λ/μ)^{|E|}`, times the local factor `r(deg v)`
read off `D` at every vertex, times the value of `D` on the same graph, times
for every Ising bit `j` the Ising sum with coupling `κ_j` and a sign at the
vertices `v` with `b_j(deg v) = 1`. -/
theorem homSum_eq_of_part [Fintype X] {Y : Type} [Fintype Y] {D : Matrix Y Y K}
    {index : Y → Fin F.order} {ψ : Y → K} {μ : K} (hμ0 : μ ≠ 0)
    (entry : ∀ y y', D y y' = μ * ψ y * ψ y' * F.hadamard (index y) (index y'))
    {ε : Fin F.order → ℕ → K} {π : ℕ → K → K} {c : ℕ → K} {Z : Set ℕ}
    (hprof : ∀ a d, phaseProfile F.phase F.magnitude 0 a d = ε a d • π d)
    (hZdef : ∀ d ∈ Z, ∀ a, phaseProfile F.phase F.magnitude 0 a d = 0)
    (hc : ∀ d, d ∉ Z → c d ≠ 0) (hμ : ∀ a d, indexPowerSum index ψ a d = c d * ε a d)
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : MultiGraph V E) :
    homSum G A = (F.scale / μ) ^ Fintype.card E * (∏ v, F.partFactor index ψ (G.degree v)) *
      homSum G D *
      ∏ j, siteInsertedIsingSum G (fun _ => F.coupling j) (fun v => F.signVector (G.degree v) j) :=
  homSum_eq_of_part_signs hμ0 entry hprof hZdef hc hμ F.signVector
    (fun d s a => profileSignVector_spec F.signLaw d s a) G

end NormalForm

end SymPlGH.Paper
