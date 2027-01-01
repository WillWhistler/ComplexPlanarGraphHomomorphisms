module

public import SymPlGH.Paper.PrintedFirstA

/-!
# Lemmas 4.5 and 6.2 in full

* `lemma_4_5_printed_full`: Lemma 4.5 with (i) stated at the Hadamard part's own expansion: scalar
  `1`, the index of a colour `(a, (k, i))` is `a` and its phase is `θ_{(0,a,k)}`, and the sums of
  powers of these phases are `p_D(d) ε_a(d)` with `p_D(d) = ∑_ρ n_ρ π(d)_ρ`.
* `lemma_6_2_printed_full`: Lemma 6.2 in both kinds; in the bipartite kind a bundle of `k` edges
  between a left and a right terminal (in either order) has the value `B(x, y)^k`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstA

/-! ### Lemma 4.5 -/

section PartValueFull

open PlanarCounting.Statement SymPlGH.Paper SymPlGH.GHStatement SymPlGH.Structure.Grid
open scoped BigOperators

/-- **Lemma 4.5 (Hadamard parts by property)**, in full. (i) For admissible multiplicities `n`,
the Hadamard part by these multiplicities is a Hadamard part; its own expansion has the Hadamard
factor `H`, the scalar `1`, the index `a` and the phase `θ_{(0,a,k)}` at the colour `(a, (k, i))`,
and with these phases the factor is `p_D(d) = ∑_ρ n_ρ π(d)_ρ`: `p_D(d) ≠ 0` off the vanishing
degrees, the power sums vanish at the vanishing degrees, and `∑_{a_x = a} θ_x^d = p_D(d) ε_a(d)`.
(ii) For every Hadamard part `D(y, y') = ψ_y ψ_{y'} H(a_y, a_{y'})` with factor `p_D` and every
`μ ≠ 0`, the formula of Theorem 4.1 holds with `μ D` in the place of `D` and `c/μ` in the place
of `c`. -/
theorem lemma_4_5_printed_full :
    -- (i)
    (∀ {K : Type} [Field K] {X : Type} {A : X → X → K} (F : NormalForm A) {n : Fin F.twins → ℕ}
      (hn : F.Admissible n),
      F.IsHadamardPartOf (F.hadamardPart n) ∧
      ((F.cellExpansion 0 n hn.1 : TwinnedExpansion F.hadamard (F.hadamardPart n)).scale = 1 ∧
        ∀ x : F.PartColour n, (F.cellExpansion 0 n hn.1).index x = x.1 ∧
          (F.cellExpansion 0 n hn.1).phase x = F.phase 0 x.1 x.2.1) ∧
      (∀ d, d ∉ vanishingDegrees F.phase F.magnitude → F.hadamardPartFactor n d ≠ 0) ∧
      (∀ d ∈ vanishingDegrees F.phase F.magnitude, ∀ a,
        (F.cellExpansion 0 n hn.1 : TwinnedExpansion F.hadamard (F.hadamardPart n)).powerSum a d
          = 0) ∧
      (∀ a d, (F.cellExpansion 0 n hn.1 : TwinnedExpansion F.hadamard (F.hadamardPart n)).powerSum
          a d = ∑ k, (n k : K) * F.phase 0 a k ^ d) ∧
      ∀ a d, (F.cellExpansion 0 n hn.1 : TwinnedExpansion F.hadamard (F.hadamardPart n)).powerSum
          a d = F.hadamardPartFactor n d * F.profileLaw.multiplier a d) ∧
    -- (ii)
    (∀ {K : Type} [Field K] {X : Type} {A : X → X → K} (F : NormalForm A) [Fintype X] {Y : Type}
      [Fintype Y] {D : Matrix Y Y K} {index : Y → Fin F.order} {ψ : Y → K},
      (∀ y y', D y y' = ψ y * ψ y' * F.hadamard (index y) (index y')) →
      ∀ {pD : ℕ → K}, (∀ d, d ∉ vanishingDegrees F.phase F.magnitude → pD d ≠ 0) →
      (∀ a d, indexPowerSum index ψ a d = pD d * F.profileLaw.multiplier a d) →
      ∀ {μ : K}, μ ≠ 0 →
      ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : MultiGraph V E),
        homSum G A = (F.scale / μ) ^ Fintype.card E *
          (∏ v, explicitFactor F.phase F.magnitude F.profileLaw.vector pD (G.degree v)) *
          (∏ j, siteInsertedIsingSum G (fun _ => F.coupling j)
            (fun v => F.signVector (G.degree v) j)) *
          homSum G (μ • D)) := by
  refine ⟨fun F n hn => ?_, lemma_4_5_printed_core.2⟩
  obtain ⟨h1, h2, h3⟩ := F.hadamardPart_isHadamardPart_explicit hn
  exact ⟨F.isHadamardPartOf_hadamardPart hn, ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, h1, h2,
    F.cellExpansion_powerSum 0 n hn.1, h3⟩

/-- **Lemma 4.5 (Hadamard parts by property).** The printed statement: `lemma_4_5_printed_full`. -/
alias lemma_4_5_printed := lemma_4_5_printed_full

end PartValueFull

/-! ### Lemma 6.2 -/

section BundlesFull

open PlanarCounting.Statement SymPlGH.Paper SymPlGH.FiniteType

/-- **Lemma 6.2 (bundles; the conjugate edge)**, in full, in either kind. A bundle of `k` edges
between two terminals has the value `M^{∘k}`, with entries `M(x, y)^k` (nonbipartite kind), and
`B(x, y)^k` at the row `x` and the column `y` when one terminal is on the left and the other on the
right, in either order (bipartite kind); it adds `k` to the degree of each end; and for every
period `ℓ` of a twinned Hadamard matrix, of either kind, `M^{∘(ℓ-1)} = (c^(ℓ-1) / conj c) conj M`
under every complex embedding. -/
theorem lemma_6_2_printed_full :
    -- nonbipartite bundle
    (∀ {K C : Type} [CommRing K] [Fintype C] (M : Matrix C C K) (k : ℕ) (x : Fin 2 → C),
      gadgetValue M (bundle k) x = M (x 0) (x 1) ^ k) ∧
    -- bipartite bundle
    (∀ {K L R : Type} [CommRing K] [Fintype L] [Fintype R] (B : Matrix L R K) (k : ℕ)
      (sort : (Gad.edges k).I → Fin 2) (x : L) (y : R),
      blockGadgetValue B (bundle k) (Sum.elim ![0, 1] sort) ![.inl x, .inr y] = B x y ^ k ∧
      blockGadgetValue B (bundle k) (Sum.elim ![1, 0] sort) ![.inr y, .inl x] = B x y ^ k) ∧
    (∀ (k : ℕ) (i : Fin 2), vertexDegree (bundle k) (.inl i) = k) ∧
    -- nonbipartite conjugate edge
    (∀ {q : ℕ} {M : Fin q → Fin q → Qbar} {T : TwinnedHadamard M} {ℓ : ℕ}, T.IsPeriod ℓ →
      ∀ (ι : Qbar →+* ℂ) (x y : Fin q),
        ι (M x y ^ (ℓ - 1)) = ι T.scale ^ (ℓ - 1) / star (ι T.scale) * star (ι (M x y))) ∧
    -- bipartite conjugate edge
    (∀ {l r : ℕ} {B : Fin l → Fin r → Qbar} {T : TwinnedHadamardBlock B} {ℓ : ℕ}, T.IsPeriod ℓ →
      ∀ (ι : Qbar →+* ℂ) (x : Fin l) (y : Fin r),
        ι (B x y ^ (ℓ - 1)) = ι T.scale ^ (ℓ - 1) / star (ι T.scale) * star (ι (B x y))) :=
  ⟨lemma_6_2_printed_core.1,
    fun B k sort x y => ⟨blockGadgetValue_bundle_inl_inr B k sort x y,
      blockGadgetValue_bundle_inr_inl B k sort x y⟩,
    lemma_6_2_printed_core.2.1, lemma_6_2_printed_core.2.2.1, lemma_6_2_printed_core.2.2.2⟩

/-- **Lemma 6.2 (bundles; the conjugate edge).** The printed statement: `lemma_6_2_printed_full`. -/
alias lemma_6_2_printed := lemma_6_2_printed_full

end BundlesFull

end SymPlGH.Paper.PrintedFirstA
