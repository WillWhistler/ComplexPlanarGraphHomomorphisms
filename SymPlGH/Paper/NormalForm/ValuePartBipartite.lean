module

public import SymPlGH.Paper.NormalForm.ValuePart
public import SymPlGH.Paper.NormalForm.ValueBipartite

/-!
# The value of a bipartite block in normal form, with any Hadamard part

A Hadamard part of a bipartite normal form is a rectangular matrix
`D(y, y') = μ ψ_y ψ'_{y'} H(a_y, a'_{y'})` whose power sums on each side are
`c(d) ε_a(d)` against the multipliers of the profile law of that side, with
`c(d) ≠ 0` at the degrees where some class of that side does not vanish. For
every such `D` and every bipartite multigraph,

  `Z_B(G) = (λ/μ)^{|E|} ∏_{v ∈ V_L} r(deg v) ∏_{v ∈ V_R} r'(deg v) · Z_D(G) · ∏_j I(G, S_j; κ_j)`

with the local factors read off `D` on each side.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Structure.Grid
open scoped BigOperators

variable {K : Type} [Field K] {e m t : ℕ}

section Data

variable (θ : (Fin e → Fin 2) → Fin m → Fin t → K) (ρ : Fin t → K)

open Classical in
/-- The local factor of one side read off the power sums `∑_{a_y = a} ψ_y^d`:
`r(d) = ∑_k (ρ_k θ_{(0,a,k)})^d / ∑_{a_y = a} ψ_y^d` at an index `a` where the
denominator is not zero, and zero if there is none. -/
def sidePartFactor {Y : Type} [Fintype Y] (index : Y → Fin m) (ψ : Y → K) (d : ℕ) : K :=
  if h : ∃ a, indexPowerSum index ψ a d ≠ 0 then
    (∑ k, (ρ k * θ 0 (Classical.choose h) k) ^ d) / indexPowerSum index ψ (Classical.choose h) d
  else 0

variable {θ ρ}

open Classical in
theorem twinSum_multiplier_side {ε : Fin m → ℕ → K} {π : ℕ → K → K}
    (hprof : ∀ a d, phaseProfile θ ρ 0 a d = ε a d • π d) (a : Fin m) (d : ℕ) :
    ∑ k, (ρ k * θ 0 a k) ^ d = ε a d * ∑ r ∈ Finset.univ.image ρ, r ^ d * π d r := by
  simp only [mul_pow]
  have h := sum_magnitudeWeight θ ρ (fun r => r ^ d) 0 a d
  refine h.trans ?_
  rw [hprof, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **The twin sums of one side against a Hadamard part.** -/
theorem twinSum_sidePartFactor {Y : Type} [Fintype Y] {index : Y → Fin m} {ψ : Y → K}
    {ε : Fin m → ℕ → K} {π : ℕ → K → K} {c : ℕ → K} {Z : Set ℕ}
    (hprof : ∀ a d, phaseProfile θ ρ 0 a d = ε a d • π d)
    (hZdef : ∀ d ∈ Z, ∀ a, phaseProfile θ ρ 0 a d = 0)
    (hc : ∀ d, d ∉ Z → c d ≠ 0) (hμ : ∀ a d, indexPowerSum index ψ a d = c d * ε a d)
    (a : Fin m) (d : ℕ) :
    ∑ k, (ρ k * θ 0 a k) ^ d = sidePartFactor θ ρ index ψ d * indexPowerSum index ψ a d := by
  by_cases h : ∃ a, indexPowerSum index ψ a d ≠ 0
  · have h₀ := Classical.choose_spec h
    rw [hμ] at h₀
    have hc₀ : c d ≠ 0 := left_ne_zero_of_mul h₀
    have hε₀ : ε (Classical.choose h) d ≠ 0 := right_ne_zero_of_mul h₀
    unfold sidePartFactor
    rw [dite_eq_left h, twinSum_multiplier_side hprof, twinSum_multiplier_side hprof, hμ, hμ]
    field_simp
  · unfold sidePartFactor
    rw [dite_eq_right h, zero_mul]
    by_cases hd : d ∈ Z
    · have h0 : phaseProfile θ ρ 0 a d = (0 : K) • phaseProfile θ ρ 0 a d := by
        rw [hZdef d hd a, smul_zero]
      rw [twinSum_of_profile θ ρ h0, zero_mul]
    · push Not at h
      have hε : ε a d = 0 := by
        have := h a
        rw [hμ] at this
        exact (mul_eq_zero.1 this).resolve_left (hc d hd)
      rw [twinSum_multiplier_side hprof, hε, zero_mul]

end Data

namespace BipartiteNormalForm

variable {L R : Type} {B : L → R → K} (F : BipartiteNormalForm B)

/-- **The value of a bipartite block in normal form, with any Hadamard part**
(Theorems 22.8 and 23.3), for any choice of the vectors of the sign laws of the two
sides. -/
theorem bipartiteSum_eq_of_part [Fintype L] [Fintype R] {Y Y' : Type} [Fintype Y] [Fintype Y']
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
        (∏ u, sidePartFactor F.rowPhase F.rowMagnitude index ψ
          ((bipartiteGraph left right).degree (.inl u))) *
        (∏ w, sidePartFactor F.colPhase F.colMagnitude index' ψ'
          ((bipartiteGraph left right).degree (.inr w))) *
        bipartiteSum left right D *
        ∏ j, siteInsertedIsingSum (bipartiteGraph left right) (fun _ => F.coupling j)
          (fun v => Sum.elim (fun _ => b) (fun _ => b') v
            ((bipartiteGraph left right).degree v) j) := by
  let TL := (Fin F.bits → Fin 2) × Fin F.order × Fin F.rowTwins
  let TR := (Fin F.bits → Fin 2) × Fin F.order × Fin F.colTwins
  set G := bipartiteGraph left right with hG
  let φL : TL → K := fun p => F.rowMagnitude p.2.2 * F.rowPhase p.1 p.2.1 p.2.2
  let φR : TR → K := fun p => F.colMagnitude p.2.2 * F.colPhase p.1 p.2.1 p.2.2
  have h1 : bipartiteSum left right B =
      ∑ σ : (∀ v, sideColours VL VR TL TR v), ∏ ε, F.scale *
        sideRec φL φR _ (σ (G.src ε)) * sideRec φL φR _ (σ (G.dst ε)) *
        F.hadamard (sideRec (fun p : TL => p.2.1) (fun p : TR => p.2.1) _ (σ (G.src ε)))
          (sideRec (fun p : TL => p.2.1) (fun p : TR => p.2.1) _ (σ (G.dst ε))) *
        gridFactor F.coupling (sideRec (fun p : TL => p.1) (fun p : TR => p.1) _ (σ (G.src ε)))
          (sideRec (fun p : TL => p.1) (fun p : TR => p.1) _ (σ (G.dst ε))) := by
    rw [bipartiteSum_equiv left right B F.rowColour F.colColour, bipartiteSum_eq_pi]
    refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun ε _ => ?_
    change B (F.rowColour.symm (σ (.inl (left ε)))) (F.colColour.symm (σ (.inr (right ε)))) =
      F.scale * φL (σ (.inl (left ε))) * φR (σ (.inr (right ε))) *
        F.hadamard (σ (.inl (left ε)) : TL).2.1 (σ (.inr (right ε)) : TR).2.1 *
        gridFactor F.coupling (σ (.inl (left ε)) : TL).1 (σ (.inr (right ε)) : TR).1
    refine (F.entry_symm _ _).trans ?_
    simp only [φL, φR]
    ring
  have h2 := gridSum_factor (K := K) G (C := sideColours VL VR TL TR)
    (sideRec (fun p : TL => p.2.1) (fun p : TR => p.2.1))
    (sideRec (fun p : TL => p.1) (fun p : TR => p.1)) (sideRec φL φR) F.scale F.hadamard F.coupling
    (Sum.elim (fun _ a l => sidePartFactor F.rowPhase F.rowMagnitude index ψ l *
        indexPowerSum index ψ a l)
      (fun _ a l => sidePartFactor F.colPhase F.colMagnitude index' ψ' l *
        indexPowerSum index' ψ' a l))
    (Sum.elim (fun _ => b) (fun _ => b'))
    (fun v a l s => by
      cases v with
      | inl u =>
        refine (sum_filter_triple (fun p : TL => φL p ^ l) a s).trans ?_
        refine (twinSum_of_profile F.rowPhase F.rowMagnitude (hb l s a)).trans ?_
        rw [twinSum_sidePartFactor hprof hZdef hc hμ a l]
        simp only [Sum.elim_inl]
        ring
      | inr w =>
        refine (sum_filter_triple (fun p : TR => φR p ^ l) a s).trans ?_
        refine (twinSum_of_profile F.colPhase F.colMagnitude (hb' l s a)).trans ?_
        rw [twinSum_sidePartFactor hprof' hZdef' hc' hμ' a l]
        simp only [Sum.elim_inr]
        ring)
  have h3 : bipartiteSum left right D =
      ∑ a : VL ⊕ VR → Fin F.order, (∏ ε, μ * F.hadamard (a (G.src ε)) (a (G.dst ε))) *
        ∏ v, (Sum.elim (fun _ a l => indexPowerSum index ψ a l)
          (fun _ a l => indexPowerSum index' ψ' a l) : VL ⊕ VR → Fin F.order → ℕ → K)
            v (a v) (G.degree v) := by
    have h := coreSum_eq (K := K) G (C := sideColours VL VR Y Y')
      (sideRec index index') (sideRec ψ ψ') μ F.hadamard
      (Sum.elim (fun _ a l => indexPowerSum index ψ a l)
        (fun _ a l => indexPowerSum index' ψ' a l))
      (fun v a l => by
        cases v with
        | inl u => rfl
        | inr w => rfl)
    refine Eq.trans ?_ h
    refine Eq.trans (bipartiteSum_eq_pi left right (fun x y => D x y)) ?_
    refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun ε _ => ?_
    exact entry _ _
  rw [h1]
  refine h2.trans ?_
  rw [h3]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, div_pow]
  field_simp

end BipartiteNormalForm

end SymPlGH.Paper
