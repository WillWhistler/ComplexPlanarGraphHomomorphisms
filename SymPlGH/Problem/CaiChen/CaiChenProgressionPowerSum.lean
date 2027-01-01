module

public import SymPlGH.Problem.CaiChen.CaiChenPowerSumNonvanishing

/-!
# Nonvanishing on a prescribed power progression

Character independence proves nonvanishing on the progression
`1 + step * t` when raising to `step` does not merge the roots in the
finite family. A uniform root-of-unity exponent makes that condition
hold for its powers. This applies to the dependent-row sums in the
row-equivalence detector of Liu–Meng, arXiv:2608.14845, Theorem 8.4.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open scoped BigOperators Classical

variable {F : Type*} [Field F] [CharZero F]

/-- If the `step` powers distinguish the values occurring among the
roots, arbitrarily late exponents on `1 + step * t` have nonzero
power sum. Repeated roots are allowed. -/
theorem powerSum_nonzero_on_progression
    {J : Type*} [Fintype J] [Nonempty J]
    (roots : J → F) (hnonzero : ∀ j, roots j ≠ 0)
    (step : ℕ)
    (hdistinct : ∀ i j, roots i ^ step = roots j ^ step →
      roots i = roots j)
    (lower : ℕ) :
    ∃ t : ℕ, lower ≤ t ∧
      (∑ j : J, roots j ^ (1 + step * t)) ≠ 0 := by
  classical
  let selected : J := Classical.choice inferInstance
  let selectedRoot := roots selected
  let fiber : Finset J :=
    Finset.univ.filter (fun j => roots j = selectedRoot)
  have hclassNonempty : fiber.Nonempty := by
    refine ⟨selected, ?_⟩
    simp [fiber, selectedRoot]
  have hclassCard : (fiber.card : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr
      (Nat.ne_of_gt (Finset.card_pos.mpr hclassNonempty))
  have hcharacter (j : J) :
      powerCharacter (roots j ^ step) =
          powerCharacter (selectedRoot ^ step) ↔
        roots j = selectedRoot := by
    constructor
    · intro heq
      have hone := congrArg
        (fun character : Multiplicative ℕ →* F =>
          character (Multiplicative.ofAdd 1)) heq
      exact hdistinct j selected (by simpa using hone)
    · intro heq
      rw [heq]
  have hcoefficient :
      characterClassCoefficient
        (fun j => powerCharacter (roots j ^ step))
        (fun j => roots j ^ (1 + step * lower))
        (powerCharacter (selectedRoot ^ step)) =
          (fiber.card : F) *
            selectedRoot ^ (1 + step * lower) := by
    unfold characterClassCoefficient
    have hfilter :
        (Finset.univ.filter (fun j : J =>
          powerCharacter (roots j ^ step) =
            powerCharacter (selectedRoot ^ step))) = fiber := by
      ext j
      simp [fiber, hcharacter]
    rw [hfilter]
    calc
      (∑ j ∈ fiber, roots j ^ (1 + step * lower)) =
          ∑ _j ∈ fiber,
            selectedRoot ^ (1 + step * lower) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [(Finset.mem_filter.mp hj).2]
      _ = (fiber.card : F) *
          selectedRoot ^ (1 + step * lower) := by simp
  have hclassNonzero :
      characterClassCoefficient
        (fun j => powerCharacter (roots j ^ step))
        (fun j => roots j ^ (1 + step * lower))
        (powerCharacter (selectedRoot ^ step)) ≠ 0 := by
    rw [hcoefficient]
    exact mul_ne_zero hclassCard
      (pow_ne_zero _ (hnonzero selected))
  obtain ⟨exponent, hsum⟩ :=
    exists_characterSum_ne_zero_of_classCoefficient_ne_zero
      (fun j => powerCharacter (roots j ^ step))
      (fun j => roots j ^ (1 + step * lower))
      ⟨powerCharacter (selectedRoot ^ step), hclassNonzero⟩
  let t := lower + Multiplicative.toAdd exponent
  refine ⟨t, by omega, ?_⟩
  have hpow (j : J) :
      roots j ^ (1 + step * t) =
        roots j ^ (1 + step * lower) *
          (roots j ^ step) ^
            Multiplicative.toAdd exponent := by
    rw [← pow_mul, ← pow_add]
    congr 1
    simp [t, Nat.mul_add, Nat.add_assoc]
  change (∑ j : J,
    roots j ^ (1 + step * lower) *
      (roots j ^ step) ^
        Multiplicative.toAdd exponent) ≠ 0 at hsum
  simpa only [hpow] using hsum

/-- If `rootExponent` kills every root of unity, taking a further
positive power cannot identify two nonzero `rootExponent` powers
unless they were already equal. -/
theorem rootExponentPowers_injective_under_positive_power
    (rootExponent step : ℕ)
    (hrootPositive : 0 < rootExponent)
    (hstepPositive : 0 < step)
    (hroot : ∀ z : F,
      (∃ order : ℕ, 0 < order ∧ z ^ order = 1) →
        z ^ rootExponent = 1)
    (first second : F)
    (hfirst : first ≠ 0) (hsecond : second ≠ 0)
    (heq : (first ^ rootExponent) ^ step =
      (second ^ rootExponent) ^ step) :
    first ^ rootExponent = second ^ rootExponent := by
  have hratio :
      (first / second) ^ (rootExponent * step) = 1 := by
    rw [pow_mul, div_pow, div_pow, heq]
    exact div_self (pow_ne_zero step
      (pow_ne_zero rootExponent hsecond))
  have hrootRatio :
      (first / second) ^ rootExponent = 1 :=
    hroot _ ⟨rootExponent * step,
      Nat.mul_pos hrootPositive hstepPositive, hratio⟩
  rw [div_pow] at hrootRatio
  exact (div_eq_one_iff_eq
    (pow_ne_zero rootExponent hsecond)).mp hrootRatio

/-- A fixed root-of-unity exponent permits simultaneous nonvanishing
for finitely many nonempty power sums on one arithmetic progression.
The exponent has the form `rootExponent * (1 + step * t)`, with `t`
arbitrarily large. This is the simultaneous dependent-row
nonvanishing step used by the row-equivalence detector. -/
theorem simultaneous_powerSums_nonzero_on_root_progression
    {I : Type*} [Fintype I]
    {J : I → Type*} [∀ i, Fintype (J i)]
    [∀ i, Nonempty (J i)]
    (roots : (i : I) → J i → F)
    (hnonzero : ∀ i j, roots i j ≠ 0)
    (rootExponent step : ℕ)
    (hrootPositive : 0 < rootExponent)
    (hstepPositive : 0 < step)
    (hroot : ∀ z : F,
      (∃ order : ℕ, 0 < order ∧ z ^ order = 1) →
        z ^ rootExponent = 1)
    (lower : ℕ) :
    ∃ t : ℕ, lower ≤ t ∧
      ∀ i : I,
        (∑ j : J i,
          roots i j ^
            (rootExponent * (1 + step * t))) ≠ 0 := by
  classical
  let choiceRoots : ((i : I) → J i) → F :=
    fun choice => ∏ i, roots i (choice i)
  have hchoice : Nonempty ((i : I) → J i) :=
    ⟨fun i => Classical.choice (inferInstance : Nonempty (J i))⟩
  have hchoiceNonzero (choice : (i : I) → J i) :
      choiceRoots choice ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact hnonzero i (choice i)
  let poweredChoiceRoots : ((i : I) → J i) → F :=
    fun choice => choiceRoots choice ^ rootExponent
  have hpoweredNonzero (choice : (i : I) → J i) :
      poweredChoiceRoots choice ≠ 0 :=
    pow_ne_zero _ (hchoiceNonzero choice)
  have hdistinct (first second : (i : I) → J i)
      (heq : poweredChoiceRoots first ^ step =
        poweredChoiceRoots second ^ step) :
      poweredChoiceRoots first = poweredChoiceRoots second := by
    exact rootExponentPowers_injective_under_positive_power
      rootExponent step hrootPositive hstepPositive hroot
      (choiceRoots first) (choiceRoots second)
      (hchoiceNonzero first) (hchoiceNonzero second) heq
  obtain ⟨t, hlarge, hsum⟩ :=
    powerSum_nonzero_on_progression
      poweredChoiceRoots hpoweredNonzero step hdistinct lower
  refine ⟨t, hlarge, ?_⟩
  have hproduct :
      (∏ i : I,
        ∑ j : J i,
          roots i j ^
            (rootExponent * (1 + step * t))) =
        ∑ choice : (i : I) → J i,
          poweredChoiceRoots choice ^ (1 + step * t) := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro choice _
    simp only [poweredChoiceRoots, choiceRoots,
      pow_mul, Finset.prod_pow]
  have hproductNonzero :
      (∏ i : I,
        ∑ j : J i,
          roots i j ^
            (rootExponent * (1 + step * t))) ≠ 0 := by
    rw [hproduct]
    exact hsum
  intro i
  exact (Finset.prod_ne_zero_iff.mp hproductNonzero)
    i (Finset.mem_univ i)

end SymPlGH.Problem.CaiChen
