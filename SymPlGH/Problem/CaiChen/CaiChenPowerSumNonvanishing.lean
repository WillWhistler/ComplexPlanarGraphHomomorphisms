module

public import SymPlGH.Problem.CaiChen.CaiChenMonoidCharacterIdentity
public import Mathlib.Data.Fintype.Pi

/-!
# Simultaneous nonvanishing of finite power sums

Liu–Meng, arXiv:2608.14845, Lemma 7.1 needs arbitrarily large
positive exponents at which finitely many nonempty power sums of
nonzero algebraic numbers are all nonzero. The existence conclusion
holds over any characteristic-zero field. A finite character identity
proves it directly: the product of the sums is itself a finite power
sum, and its character class at any selected root has a nonzero
positive-integer multiplicity.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open scoped BigOperators Classical

variable {F : Type*} [Field F] [CharZero F]

/-- The sequence `n ↦ base ^ n` is a character of the additive
natural numbers, written as a multiplicative monoid. -/
def powerCharacter (base : F) : Multiplicative ℕ →* F where
  toFun exponent := base ^ Multiplicative.toAdd exponent
  map_one' := by simp
  map_mul' := by
    intro first second
    simp [pow_add]

/-- The power character sends `exponent` to `base ^ exponent`. -/
@[simp] theorem powerCharacter_apply
    (base : F) (exponent : ℕ) :
    powerCharacter base (Multiplicative.ofAdd exponent) =
      base ^ exponent := rfl

/-- A nonempty finite sum of powers of nonzero field elements is
nonzero at some positive exponent beyond any prescribed bound. -/
theorem finite_powerSum_nonzero_arbitrarily_late
    {J : Type*} [Fintype J] [Nonempty J]
    (roots : J → F) (hnonzero : ∀ j, roots j ≠ 0)
    (lower : ℕ) :
    ∃ exponent : ℕ, lower ≤ exponent ∧ 0 < exponent ∧
      (∑ j : J, roots j ^ exponent) ≠ 0 := by
  classical
  let start := lower + 1
  let selected : J := Classical.choice inferInstance
  let selectedRoot := roots selected
  let fiber : Finset J :=
    Finset.univ.filter (fun j => roots j = selectedRoot)
  have hclassNonempty : fiber.Nonempty := by
    refine ⟨selected, ?_⟩
    simp [fiber, selectedRoot]
  have hclassCard : (fiber.card : F) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr
      (Nat.ne_of_gt (Finset.card_pos.mpr hclassNonempty))
  have hcharacter (j : J) :
      powerCharacter (roots j) = powerCharacter selectedRoot ↔
        roots j = selectedRoot := by
    constructor
    · intro heq
      have hone := congrArg
        (fun character : Multiplicative ℕ →* F =>
          character (Multiplicative.ofAdd 1)) heq
      simpa using hone
    · intro heq
      rw [heq]
  have hcoefficient :
      characterClassCoefficient
        (fun j => powerCharacter (roots j))
        (fun j => roots j ^ start)
        (powerCharacter selectedRoot) =
          (fiber.card : F) * selectedRoot ^ start := by
    unfold characterClassCoefficient
    have hfilter :
        (Finset.univ.filter (fun j : J =>
          powerCharacter (roots j) =
            powerCharacter selectedRoot)) = fiber := by
      ext j
      simp [fiber, hcharacter]
    rw [hfilter]
    calc
      (∑ j ∈ fiber, roots j ^ start) =
          ∑ _j ∈ fiber, selectedRoot ^ start := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [(Finset.mem_filter.mp hj).2]
      _ = (fiber.card : F) * selectedRoot ^ start := by simp
  have hclassNonzero :
      characterClassCoefficient
        (fun j => powerCharacter (roots j))
        (fun j => roots j ^ start)
        (powerCharacter selectedRoot) ≠ 0 := by
    rw [hcoefficient]
    exact mul_ne_zero hclassCard
      (pow_ne_zero _ (hnonzero selected))
  obtain ⟨exponent, hsum⟩ :=
    exists_characterSum_ne_zero_of_classCoefficient_ne_zero
      (fun j => powerCharacter (roots j))
      (fun j => roots j ^ start)
      ⟨powerCharacter selectedRoot, hclassNonzero⟩
  refine ⟨start + Multiplicative.toAdd exponent, ?_, ?_, ?_⟩
  · omega
  · omega
  · change (∑ j, roots j ^ start *
        roots j ^ Multiplicative.toAdd exponent) ≠ 0 at hsum
    simpa only [← pow_add] using hsum

/-- Finitely many nonempty power sums share arbitrarily large
positive exponents at which none vanishes. Repeated roots are allowed
because each family is indexed by an arbitrary finite type. -/
theorem simultaneous_powerSums_nonzero_arbitrarily_late
    {I : Type*} [Fintype I]
    {J : I → Type*} [∀ i, Fintype (J i)]
    [∀ i, Nonempty (J i)]
    (roots : (i : I) → J i → F)
    (hnonzero : ∀ i j, roots i j ≠ 0)
    (lower : ℕ) :
    ∃ exponent : ℕ, lower ≤ exponent ∧ 0 < exponent ∧
      ∀ i : I, (∑ j : J i, roots i j ^ exponent) ≠ 0 := by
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
  obtain ⟨exponent, hlarge, hpositive, hsum⟩ :=
    finite_powerSum_nonzero_arbitrarily_late
      choiceRoots hchoiceNonzero lower
  refine ⟨exponent, hlarge, hpositive, ?_⟩
  have hproduct :
      (∏ i : I, ∑ j : J i, roots i j ^ exponent) =
        ∑ choice : (i : I) → J i,
          choiceRoots choice ^ exponent := by
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro choice _
    exact Finset.prod_pow Finset.univ exponent
      (fun i => roots i (choice i))
  have hproductNonzero :
      (∏ i : I, ∑ j : J i,
        roots i j ^ exponent) ≠ 0 := by
    rw [hproduct]
    exact hsum
  intro i
  exact (Finset.prod_ne_zero_iff.mp hproductNonzero)
    i (Finset.mem_univ i)

end SymPlGH.Problem.CaiChen
