module

public import SymPlGH.Paper.EvenWeightsH2Identity
public import SymPlGH.Paper.Section13EvenWeightsPrinted

/-!
# Lemma 13.7 (even weights), both parts

* `commutant_eq_scalars`: for the even `H₂`, every matrix that commutes with the range of a
  realisable expectation on the colour wire is a multiple of the identity, and every projection
  among them is `0` or `1`: the algebra `𝒜` consists of the multiples of the identity, and the
  colour wire has one label.
* `lemma_13_7_a`: **Lemma 13.7(a)**: every realisable tensor at legs of the colour wire of a side is
  a multiple of the indicator of the functions constant on the blocks of a partition of the legs
  (`value_eq_partition`); the least expectation is the identity map (`realisableExpectation_iff`);
  and `𝒜` consists of the multiples of the identity, with one label (`commutant_eq_scalars`).
* `lemma_13_7`: **Lemma 13.7**, parts (a) and (b) (`lemma_13_7_a`, `lemma_13_7_b`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.EvenWeights

open PlanarCounting.Statement SymPlGH.Paper
open scoped BigOperators

variable {W : WeightedHadamard 2 2}

/-- A matrix that commutes with every matrix is a multiple of the identity. -/
theorem eq_smul_one_of_commute_all {X : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ Y : Matrix (Fin 2) (Fin 2) ℂ, X * Y = Y * X) : ∃ c : ℂ, X = c • 1 := by
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single (M := X)
    (fun i j _ => (h (Matrix.single i j 1)).symm)
  exact ⟨c, by rw [← hc, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩

/-- **The algebra `𝒜` of the colour wire of the even `H₂` consists of the multiples of the
identity, and there is one label**: for a realisable expectation on the colour wire, a matrix that
commutes with every matrix in its range is a multiple of the identity, and a projection that does
is `0` or `1`. -/
theorem commutant_eq_scalars (hW : IsEvenH2 W) (Ψ : WeightedGadget W 4) (s : Fin 2) (lam : ℂ)
    (hE : IsRealisableExpectation Ψ s lam) :
    (∀ X : Matrix (Fin 2) (Fin 2) ℂ, (∀ Y, X * legMap Ψ lam Y = legMap Ψ lam Y * X) →
      ∃ c : ℂ, X = c • 1) ∧
    ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (∀ Y, X * legMap Ψ lam Y = legMap Ψ lam Y * X) →
      X * X = X → X = 0 ∨ X = 1 := by
  have scal : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (∀ Y, X * legMap Ψ lam Y = legMap Ψ lam Y * X) →
      ∃ c : ℂ, X = c • 1 := by
    intro X hX
    refine eq_smul_one_of_commute_all fun Y => ?_
    have := hX Y
    rwa [realisableExpectation_eq_id hW Ψ s lam hE Y] at this
  refine ⟨scal, fun X hX hidem => ?_⟩
  obtain ⟨c, rfl⟩ := scal X hX
  have hc : c * c = c := by
    have := congrFun (congrFun hidem 0) 0
    simpa [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] using this
  have h0 : c * (c - 1) = 0 := by linear_combination hc
  rcases mul_eq_zero.mp h0 with h | h
  · exact Or.inl (by rw [h, zero_smul])
  · exact Or.inr (by rw [show c = 1 by linear_combination h, one_smul])

open scoped Classical in
/-- **Lemma 13.7(a) (even weights).** For the matrix `H₂` with sides, of period `2`, with the weight
`1` at the degree class `0` and no weight at the class `1`:
* every realisable tensor at legs of the colour wire of a side (a plane gadget whose edges join the
  two sides and whose terminals are rows of that side of even degree) is a nonzero multiple of the
  indicator of the functions that are constant on the blocks of a partition of the legs;
* the least expectation of that colour wire is the identity map: the identity is a realisable
  expectation, and every realisable expectation is the identity;
* the algebra `𝒜` consists of the multiples of the identity, and the colour wire has one label. -/
theorem lemma_13_7_a (hW : IsEvenH2 W) (s : Fin 2) :
    (∀ {k : ℕ} (Ψ : WeightedGadget W k),
      (∀ e, Ψ.side (Ψ.graph.src e) ≠ Ψ.side (Ψ.graph.dst e)) → (∀ t, Ψ.side (.inl t) = s) →
      (∀ t, Even (vertexDegree Ψ.graph (.inl t))) →
      ∃ (r : Setoid (Fin k)) (c : ℂ), c ≠ 0 ∧
        ∀ α, Ψ.value α = if ∀ i j, r i j → α i = α j then c else 0) ∧
    ((∃ (Ψ : WeightedGadget W 4) (lam : ℂ), IsRealisableExpectation Ψ s lam) ∧
      ∀ (Ψ : WeightedGadget W 4) (lam : ℂ), IsRealisableExpectation Ψ s lam →
        ∀ Y, legMap Ψ lam Y = Y) ∧
    ∀ (Ψ : WeightedGadget W 4) (lam : ℂ), IsRealisableExpectation Ψ s lam →
      (∀ X : Matrix (Fin 2) (Fin 2) ℂ, (∀ Y, X * legMap Ψ lam Y = legMap Ψ lam Y * X) →
        ∃ c : ℂ, X = c • 1) ∧
      ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (∀ Y, X * legMap Ψ lam Y = legMap Ψ lam Y * X) →
        X * X = X → X = 0 ∨ X = 1 :=
  ⟨fun Ψ hbip hterm hleg => value_eq_partition hW Ψ s hbip hterm hleg,
    realisableExpectation_iff hW s,
    fun Ψ lam hE => commutant_eq_scalars hW Ψ s lam hE⟩

/-- **Lemma 13.7 (even weights)**: part (a) for the even `H₂` (`lemma_13_7_a`) and part (b) for
`C = (i^{xy})` on `ℤ/4` with sides, of period `8` (`lemma_13_7_b`). -/
theorem lemma_13_7 : type_of% @lemma_13_7_a ∧ type_of% @lemma_13_7_b :=
  ⟨@lemma_13_7_a, @lemma_13_7_b⟩

end SymPlGH.Paper.EvenWeights
