module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuUnaryTensorProductType

/-!
# Cai–Fu Theorem 3.5: the rank-two tensor obstruction

In the common-partition case of Cai–Fu Theorem 3.5, two independent
factors of `P` and `Q` survive the unary contractions. Equation (3.12)
then expresses a simple tensor as a nonzero linear combination of the
two tensor products. The two selected `2 × 2` minors show that this is
impossible. The statement below permits arbitrary index types and
also covers a zero left-hand simple tensor.
-/

@[expose] public section

namespace SymPlGH.Bridge

/-- The two-by-two minor of the sum of two simple tensors is the
product of the coefficient pair and the minors of the two factors.
This is the matrix calculation used in Cai–Fu Theorem 3.5. -/
theorem caiFuTwoTensor_minor
    {K I J : Type} [Field K]
    (p₁ q₁ : I → K) (p₂ q₂ : J → K) (α β : K)
    (i₀ i₁ : I) (j₀ j₁ : J) :
    let entry := fun i j => α * p₁ i * p₂ j + β * q₁ i * q₂ j
    entry i₀ j₀ * entry i₁ j₁ -
        entry i₀ j₁ * entry i₁ j₀ =
      (α * β) *
        (p₁ i₀ * q₁ i₁ - p₁ i₁ * q₁ i₀) *
        (p₂ j₀ * q₂ j₁ - p₂ j₁ * q₂ j₀) := by
  dsimp
  ring

/-- A nonzero combination of two tensor products with independent
factors on each side cannot be a single tensor product. The minor
witnesses are the concrete form of the linear-independence premises. -/
theorem caiFuTwoTensor_notSimple
    {K I J : Type} [Field K]
    (p₁ q₁ : I → K) (p₂ q₂ : J → K) (α β : K)
    (i₀ i₁ : I) (j₀ j₁ : J)
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (hfirst : p₁ i₀ * q₁ i₁ - p₁ i₁ * q₁ i₀ ≠ 0)
    (hsecond : p₂ j₀ * q₂ j₁ - p₂ j₁ * q₂ j₀ ≠ 0) :
    ¬ ∃ (r₁ : I → K) (r₂ : J → K),
        ∀ i j, α * p₁ i * p₂ j + β * q₁ i * q₂ j =
          r₁ i * r₂ j := by
  rintro ⟨r₁, r₂, hfactor⟩
  have hnonzero :
      (α * β) *
          (p₁ i₀ * q₁ i₁ - p₁ i₁ * q₁ i₀) *
          (p₂ j₀ * q₂ j₁ - p₂ j₁ * q₂ j₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hα hβ) hfirst) hsecond
  have hminor := caiFuTwoTensor_minor p₁ q₁ p₂ q₂ α β i₀ i₁ j₀ j₁
  dsimp at hminor
  rw [hfactor i₀ j₀, hfactor i₁ j₁,
    hfactor i₀ j₁, hfactor i₁ j₀] at hminor
  have hzero :
      r₁ i₀ * r₂ j₀ * (r₁ i₁ * r₂ j₁) -
          r₁ i₀ * r₂ j₁ * (r₁ i₁ * r₂ j₀) = 0 := by ring
  exact hnonzero (hminor.symm.trans hzero)

/-- Linear independence of two tables, stated entrywise, supplies a
nonzero two-by-two minor. This version does not need a basis or an
enumeration of the assignment domain. -/
theorem caiFuIndependentTables_haveMinor
    {K I : Type} [Field K] (p q : I → K)
    (hindependent : ∀ a b : K,
      (∀ i, a * p i + b * q i = 0) → a = 0 ∧ b = 0) :
    ∃ i₀ i₁ : I, p i₀ * q i₁ - p i₁ * q i₀ ≠ 0 := by
  have hpivot : ∃ i₀ : I, p i₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hlinear : ∀ i, (1 : K) * p i + 0 * q i = 0 := by
      intro i
      simp [hnone i]
    exact one_ne_zero ((hindependent 1 0 hlinear).1)
  obtain ⟨i₀, hp₀⟩ := hpivot
  by_contra hnone
  push Not at hnone
  have hlinear : ∀ i, q i₀ * p i + (-p i₀) * q i = 0 := by
    intro i
    have hminor := hnone i₀ i
    calc
      q i₀ * p i + (-p i₀) * q i =
          -(p i₀ * q i - p i * q i₀) := by ring
      _ = 0 := by rw [hminor]; ring
  have hzero := (hindependent (q i₀) (-p i₀) hlinear).2
  exact hp₀ (neg_eq_zero.mp hzero)

/-- The contradiction in the two-independent-block branch of
Cai–Fu Theorem 3.5: a scalar multiple of `R₁ ⊗ R₂` cannot equal the
specified nonzero combination of `P₁ ⊗ P₂` and `Q₁ ⊗ Q₂`. -/
theorem caiFuIndependentPair_contradiction
    {K I J : Type} [Field K]
    (p₁ q₁ r₁ : I → K) (p₂ q₂ r₂ : J → K)
    (cP cQ cR : K) (i₀ i₁ : I) (j₀ j₁ : J)
    (hcP : cP ≠ 0) (hcQ : cQ ≠ 0)
    (hfirst : p₁ i₀ * q₁ i₁ - p₁ i₁ * q₁ i₀ ≠ 0)
    (hsecond : p₂ j₀ * q₂ j₁ - p₂ j₁ * q₂ j₀ ≠ 0)
    (heq : ∀ i j,
      cR * r₁ i * r₂ j =
        cP * p₁ i * p₂ j + cQ * q₁ i * q₂ j) : False := by
  apply caiFuTwoTensor_notSimple p₁ q₁ p₂ q₂ cP cQ
    i₀ i₁ j₀ j₁ hcP hcQ hfirst hsecond
  exact ⟨fun i => cR * r₁ i, r₂, fun i j => (heq i j).symm⟩

/-- Cai–Fu's common-partition rank argument under its actual
linear-independence hypotheses for the two surviving pairs of
factors. The other factors have already been contracted into the
nonzero scalars `cP` and `cQ`. -/
theorem caiFuTwoIndependentPairs_contradiction
    {K I J : Type} [Field K]
    (p₁ q₁ r₁ : I → K) (p₂ q₂ r₂ : J → K)
    (cP cQ cR : K)
    (hcP : cP ≠ 0) (hcQ : cQ ≠ 0)
    (hfirst : ∀ a b : K,
      (∀ i, a * p₁ i + b * q₁ i = 0) → a = 0 ∧ b = 0)
    (hsecond : ∀ a b : K,
      (∀ j, a * p₂ j + b * q₂ j = 0) → a = 0 ∧ b = 0)
    (heq : ∀ i j,
      cR * r₁ i * r₂ j =
        cP * p₁ i * p₂ j + cQ * q₁ i * q₂ j) : False := by
  obtain ⟨i₀, i₁, hminor₁⟩ :=
    caiFuIndependentTables_haveMinor p₁ q₁ hfirst
  obtain ⟨j₀, j₁, hminor₂⟩ :=
    caiFuIndependentTables_haveMinor p₂ q₂ hsecond
  exact caiFuIndependentPair_contradiction p₁ q₁ r₁ p₂ q₂ r₂
    cP cQ cR i₀ i₁ j₀ j₁ hcP hcQ hminor₁ hminor₂ heq

end SymPlGH.Bridge
