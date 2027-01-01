module

public import SymPlGH.Paper.NormalForm.ValuePartBipartite

/-!
# The value formula with the local factor in closed form

For a Hadamard part whose power sums are `c(d) ε_a(d)` against the multipliers
`ε` and the vectors `π(d)` of the profile law, the local factor is
`r(d) = (∑_ρ ρ^d π(d)_ρ) / c(d)`, the sum over the distinct magnitudes, at a
degree where some class does not vanish, and `r(d) = 0` at a degree where every
class vanishes (`explicitFactor`). This is the local factor read off the
Hadamard part (`sidePartFactor_eq_explicitFactor`), so the value formula holds
with it for every Hadamard part, nonbipartite and bipartite
(`NormalForm.homSum_eq_explicit`, `BipartiteNormalForm.bipartiteSum_eq_explicit`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Grid
open scoped BigOperators

variable {K : Type} [Field K] {e m t : ℕ}

open Classical in
/-- **The local factor in closed form**: `(∑_ρ ρ^d π(d)_ρ) / c(d)` over the
distinct magnitudes, and zero at a degree where every class with bit vector `0`
vanishes. -/
def explicitFactor (θ : (Fin e → Fin 2) → Fin m → Fin t → K) (ρ : Fin t → K) (π : ℕ → K → K)
    (c : ℕ → K) (d : ℕ) : K :=
  if ∀ a, phaseProfile θ ρ 0 a d = 0 then 0
  else (∑ r ∈ Finset.univ.image ρ, r ^ d * π d r) / c d

/-- The local factor read off a Hadamard part is the local factor in closed
form. -/
theorem sidePartFactor_eq_explicitFactor {θ : (Fin e → Fin 2) → Fin m → Fin t → K}
    {ρ : Fin t → K} {Y : Type} [Fintype Y] {index : Y → Fin m} {ψ : Y → K}
    {ε : Fin m → ℕ → K} {π : ℕ → K → K} {c : ℕ → K} {Z : Set ℕ}
    (hprof : ∀ a d, phaseProfile θ ρ 0 a d = ε a d • π d)
    (hZdef : ∀ d ∈ Z, ∀ a, phaseProfile θ ρ 0 a d = 0)
    (hc : ∀ d, d ∉ Z → c d ≠ 0) (hμ : ∀ a d, indexPowerSum index ψ a d = c d * ε a d) (d : ℕ) :
    sidePartFactor θ ρ index ψ d = explicitFactor θ ρ π c d := by
  classical
  unfold explicitFactor
  by_cases hv : ∀ a, phaseProfile θ ρ 0 a d = 0
  · rw [ite_eq_left hv]
    unfold sidePartFactor
    split_ifs with h
    · have h0 : phaseProfile θ ρ 0 (Classical.choose h) d =
          (0 : K) • phaseProfile θ ρ 0 (Classical.choose h) d := by
        rw [hv, smul_zero]
      rw [twinSum_of_profile θ ρ h0, zero_mul, zero_div]
    · rfl
  · rw [ite_eq_right hv]
    push Not at hv
    obtain ⟨a₀, ha₀⟩ := hv
    have hd : d ∉ Z := fun hZ => ha₀ (hZdef d hZ a₀)
    have hε₀ : ε a₀ d ≠ 0 := fun h0 => ha₀ (by rw [hprof, h0, zero_smul])
    have hex : ∃ a, indexPowerSum index ψ a d ≠ 0 :=
      ⟨a₀, by rw [hμ]; exact mul_ne_zero (hc d hd) hε₀⟩
    unfold sidePartFactor
    rw [dite_eq_left hex]
    have hps := Classical.choose_spec hex
    rw [hμ] at hps ⊢
    have hε : ε (Classical.choose hex) d ≠ 0 := right_ne_zero_of_mul hps
    rw [twinSum_multiplier_side hprof]
    field_simp [hc d hd]

namespace NormalForm

variable {X : Type} {A : X → X → K} (F : NormalForm A)

theorem partFactor_eq_sidePartFactor {Y : Type} [Fintype Y] (index : Y → Fin F.order) (ψ : Y → K)
    (d : ℕ) : F.partFactor index ψ d = sidePartFactor F.phase F.magnitude index ψ d := rfl

/-- **The value of a block in normal form, with any Hadamard part and the
local factor in closed form.** On every finite multigraph the value of the
block is `(λ/μ)^{|E|}`, times `r(deg v)` at every vertex with
`r(d) = (∑_ρ ρ^d π(d)_ρ) / c(d)` (zero at a degree where every class vanishes),
times the value of the Hadamard part, times for every Ising bit `j` the Ising
sum with coupling `κ_j` and a sign at the vertices `v` with `b_j(deg v) = 1`. -/
theorem homSum_eq_explicit [Fintype X] {Y : Type} [Fintype Y] {D : Matrix Y Y K}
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
    homSum G A = (F.scale / μ) ^ Fintype.card E *
      (∏ v, explicitFactor F.phase F.magnitude π c (G.degree v)) * homSum G D *
      ∏ j, siteInsertedIsingSum G (fun _ => F.coupling j) (fun v => b (G.degree v) j) := by
  rw [homSum_eq_of_part_signs (F := F) hμ0 entry hprof hZdef hc hμ b hb G]
  simp only [partFactor_eq_sidePartFactor, sidePartFactor_eq_explicitFactor hprof hZdef hc hμ]

end NormalForm

namespace BipartiteNormalForm

variable {L R : Type} {B : L → R → K} (F : BipartiteNormalForm B)

/-- **The value of a bipartite block in normal form, with any Hadamard part and
the local factors in closed form** on each side. -/
theorem bipartiteSum_eq_explicit [Fintype L] [Fintype R] {Y Y' : Type} [Fintype Y] [Fintype Y']
    {D : Matrix Y Y' K} {index : Y → Fin F.order} {index' : Y' → Fin F.order} {ψ : Y → K}
    {ψ' : Y' → K} {μ : K} (hμ0 : μ ≠ 0)
    (entry : ∀ y y', D y y' = μ * ψ y * ψ' y' * F.hadamard (index y) (index' y'))
    {ε : Fin F.order → ℕ → K} {π : ℕ → K → K} {c : ℕ → K} {Z : Set ℕ}
    (hprof : ∀ a d, phaseProfile F.rowPhase F.rowMagnitude 0 a d = ε a d • π d)
    (hZdef : ∀ d ∈ Z, ∀ a, phaseProfile F.rowPhase F.rowMagnitude 0 a d = 0)
    (hc : ∀ d, d ∉ Z → c d ≠ 0) (hμ : ∀ a d, indexPowerSum index ψ a d = c d * ε a d)
    {ε' : Fin F.order → ℕ → K} {π' : ℕ → K → K} {c' : ℕ → K} {Z' : Set ℕ}
    (hprof' : ∀ a d, phaseProfile F.colPhase F.colMagnitude 0 a d = ε' a d • π' d)
    (hZdef' : ∀ d ∈ Z', ∀ a, phaseProfile F.colPhase F.colMagnitude 0 a d = 0)
    (hc' : ∀ d, d ∉ Z' → c' d ≠ 0) (hμ' : ∀ a d, indexPowerSum index' ψ' a d = c' d * ε' a d)
    (b b' : ℕ → Fin F.bits → Bool)
    (hb : ∀ d s a, phaseProfile F.rowPhase F.rowMagnitude s a d =
      signCharacter (K := K) (b d) s • phaseProfile F.rowPhase F.rowMagnitude 0 a d)
    (hb' : ∀ d s a, phaseProfile F.colPhase F.colMagnitude s a d =
      signCharacter (K := K) (b' d) s • phaseProfile F.colPhase F.colMagnitude 0 a d)
    {VL VR E : Type} [Fintype VL] [Fintype VR] [Fintype E] [DecidableEq VL] [DecidableEq VR]
    [DecidableEq E] (left : E → VL) (right : E → VR) :
    bipartiteSum left right B =
      (F.scale / μ) ^ Fintype.card E *
        (∏ u, explicitFactor F.rowPhase F.rowMagnitude π c
          ((bipartiteGraph left right).degree (.inl u))) *
        (∏ w, explicitFactor F.colPhase F.colMagnitude π' c'
          ((bipartiteGraph left right).degree (.inr w))) *
        bipartiteSum left right D *
        ∏ j, siteInsertedIsingSum (bipartiteGraph left right) (fun _ => F.coupling j)
          (fun v => Sum.elim (fun _ => b) (fun _ => b') v
            ((bipartiteGraph left right).degree v) j) := by
  rw [F.bipartiteSum_eq_of_part hμ0 entry hprof hZdef hc hμ hprof' hZdef' hc' hμ' b b' hb hb' left
    right]
  simp only [sidePartFactor_eq_explicitFactor hprof hZdef hc hμ,
    sidePartFactor_eq_explicitFactor hprof' hZdef' hc' hμ']

end BipartiteNormalForm

end SymPlGH.Paper
