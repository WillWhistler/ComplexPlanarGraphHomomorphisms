module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixRootedObservationalPadding
public import SymPlGH.Problem.GraphMatrix.GraphMatrixRootedClassPinningPublic

/-!
# Nonuniform observational-class averaging

For one fixed matrix, each quotient class of colours has a nonzero
finite size. Dividing its intersection size with a support block by
that class size yields the exact mass needed by connected block pinning.
Finite rooted tests represent this class-constant weight. The test
family is selected nonuniformly with the fixed matrix.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

universe u v

/-- The colours of a rooted class. -/
noncomputable def rootedClassFiber {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K)
    (c : RootedObservationalClass M) : Finset (Fin d) :=
  Finset.univ.filter fun a => rootedClassOf M a = c

/-- The colours of a rooted class in a block. -/
noncomputable def rootedClassBlockFiber
    {K : Type u} [Field K] {d : ℕ}
    {κ : Type v} [DecidableEq κ]
    (M : Fin d → Fin d → K)
    (block : Fin d → κ) (k : κ)
    (c : RootedObservationalClass M) : Finset (Fin d) :=
  Finset.univ.filter fun a =>
    rootedClassOf M a = c ∧ block a = k

/-- Every rooted class has a state. -/
theorem rootedClassFiber_nonempty {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K)
    (c : RootedObservationalClass M) :
    (rootedClassFiber M c).Nonempty := by
  classical
  refine ⟨Quotient.out c, ?_⟩
  simp [rootedClassFiber]

/-- Every rooted class fibre has positive cardinality. -/
theorem rootedClassFiber_card_pos {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K)
    (c : RootedObservationalClass M) :
    0 < (rootedClassFiber M c).card :=
  Finset.card_pos.mpr (rootedClassFiber_nonempty M c)

/-- The cardinality of a rooted class fibre is nonzero in the field. -/
theorem rootedClassFiber_card_cast_ne_zero
    {K : Type u} [Field K] [CharZero K] {d : ℕ}
    (M : Fin d → Fin d → K)
    (c : RootedObservationalClass M) :
    ((rootedClassFiber M c).card : K) ≠ 0 := by
  exact_mod_cast (Nat.ne_of_gt (rootedClassFiber_card_pos M c))

/-- A block's fraction of an observational class. -/
noncomputable def rootedClassAverageWeight
    {K : Type u} [Field K] {d : ℕ}
    {κ : Type v} [DecidableEq κ]
    (M : Fin d → Fin d → K)
    (block : Fin d → κ) (k : κ)
    (a : Fin d) : K :=
  ((rootedClassBlockFiber M block k (rootedClassOf M a)).card : K) /
    ((rootedClassFiber M (rootedClassOf M a)).card : K)

/-- On a class fibre the average weight is the block fibre size divided by the class fibre size. -/
theorem rootedClassAverageWeight_on_fiber
    {K : Type u} [Field K] {d : ℕ}
    {κ : Type v} [DecidableEq κ]
    (M : Fin d → Fin d → K) (block : Fin d → κ) (k : κ)
    (c : RootedObservationalClass M)
    {a : Fin d} (ha : a ∈ rootedClassFiber M c) :
    rootedClassAverageWeight M block k a =
      ((rootedClassBlockFiber M block k c).card : K) /
        ((rootedClassFiber M c).card : K) := by
  have hac : rootedClassOf M a = c :=
    (Finset.mem_filter.mp ha).2
  simp [rootedClassAverageWeight, hac]

/-- The average weight gives each class the block mass of that class. -/
theorem rootedClassAverageWeight_mass
    {K : Type u} [Field K] [CharZero K] {d : ℕ}
    {κ : Type v} [DecidableEq κ]
    (M : Fin d → Fin d → K) (block : Fin d → κ) (k : κ)
    (c : RootedObservationalClass M) :
    rootedClassMass (rootedClassOf M)
        (rootedClassAverageWeight M block k) c =
      rootedClassBlockMass (rootedClassOf M) block k c := by
  classical
  have hleft : rootedClassMass (rootedClassOf M)
      (rootedClassAverageWeight M block k) c =
      ((rootedClassFiber M c).card : K) *
        (((rootedClassBlockFiber M block k c).card : K) /
          ((rootedClassFiber M c).card : K)) := by
    rw [rootedClassMass]
    calc
      (∑ a : Fin d,
        if rootedClassOf M a = c then
          rootedClassAverageWeight M block k a else 0) =
          ∑ a ∈ rootedClassFiber M c,
            rootedClassAverageWeight M block k a := by
              simpa [rootedClassFiber] using
                (Finset.sum_filter
                  (s := Finset.univ)
                  (p := fun a : Fin d => rootedClassOf M a = c)
                  (f := rootedClassAverageWeight M block k)).symm
      _ = ∑ _a ∈ rootedClassFiber M c,
            (((rootedClassBlockFiber M block k c).card : K) /
              ((rootedClassFiber M c).card : K)) := by
          apply Finset.sum_congr rfl
          intro a ha
          exact rootedClassAverageWeight_on_fiber M block k c ha
      _ = _ := by simp
  have hright : rootedClassBlockMass (rootedClassOf M)
      block k c = ((rootedClassBlockFiber M block k c).card : K) := by
    rw [rootedClassBlockMass]
    calc
      (∑ a : Fin d,
        if rootedClassOf M a = c ∧ block a = k then
          (1 : K) else 0) =
          ∑ _a ∈ rootedClassBlockFiber M block k c, (1 : K) := by
              simpa [rootedClassBlockFiber] using
                (Finset.sum_filter
                  (s := Finset.univ)
                  (p := fun a : Fin d =>
                    rootedClassOf M a = c ∧ block a = k)
                  (f := fun _ : Fin d => (1 : K))).symm
      _ = _ := by simp
  rw [hleft, hright]
  exact mul_div_cancel₀ _ (rootedClassFiber_card_cast_ne_zero M c)

/-- The canonical quotient and explicit fraction weight satisfy the
connected-block mass interface. The rooted-test constancy follows
from the definition of observational equality. -/
theorem rooted_observational_class_average
    {K : Type u} [Field K] [CharZero K] {d : ℕ}
    {κ : Type v} [DecidableEq κ]
    (M : Fin d → Fin d → K) (block : Fin d → κ) (k : κ) :
    letI : Fintype (RootedObservationalClass M) := Fintype.ofFinite _
    RootedClassAverage M block k (rootedClassOf M)
      (rootedClassAverageWeight M block k) := by
  classical
  letI : Fintype (RootedObservationalClass M) := Fintype.ofFinite _
  refine ⟨?_, ?_, ?_⟩
  · intro c
    exact ⟨Quotient.out c, rootedClassOf_out M c⟩
  · intro n edges _ a b hclass
    have hv := rootedTestValue_eq_of_class_eq M hclass
      (⟨n + 1, by omega, edges⟩ : RootedTest)
    simpa only [RootedTest.vector,
      rootedValueAtZero_eq_rootedValue] using hv
  · exact rootedClassAverageWeight_mass M block k

private theorem exists_rootedClassWeightedIndicatorSum
    {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K)
    (scalar : RootedObservationalClass M → K)
    (s : Finset (RootedObservationalClass M)) :
    ∃ combination : RootedCombination K,
      ∀ a : Fin d,
        combination.value M a =
          ∑ c ∈ s, scalar c *
            (if rootedClassOf M a = c then 1 else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨RootedCombination.scale 0 RootedCombination.unit, ?_⟩
      intro a
      simp
  | @insert c s hc ih =>
      obtain ⟨previous, hprevious⟩ := ih
      obtain ⟨indicator, hindicator⟩ :=
        exists_rootedClassIndicatorCombination M c
      refine ⟨RootedCombination.add
        (RootedCombination.scale (scalar c) indicator) previous, ?_⟩
      intro a
      simp [RootedCombination.value_add,
        RootedCombination.value_scale, hindicator a,
        hprevious a, Finset.sum_insert hc]

/-- The class-average weight itself is a finite combination of actual
rooted graph vectors. Tests are chosen nonuniformly with the matrix. -/
theorem exists_rootedClassAverageCombination
    {K : Type u} [Field K] {d : ℕ}
    {κ : Type v} [DecidableEq κ]
    (M : Fin d → Fin d → K) (block : Fin d → κ) (k : κ) :
    ∃ combination : RootedCombination K,
      ∀ a : Fin d,
        combination.value M a =
          rootedClassAverageWeight M block k a := by
  classical
  letI : Fintype (RootedObservationalClass M) := Fintype.ofFinite _
  let scalar : RootedObservationalClass M → K := fun c =>
    ((rootedClassBlockFiber M block k c).card : K) /
      ((rootedClassFiber M c).card : K)
  obtain ⟨combination, hvalue⟩ :=
    exists_rootedClassWeightedIndicatorSum M scalar Finset.univ
  refine ⟨combination, ?_⟩
  intro a
  rw [hvalue]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_ite_eq]
  rfl

/-- Equal-size actual rooted tests representing the class-mass
average, for one fixed positive domain. The selected tests and
coefficients are fixed, not computed from a varying matrix. -/
theorem exists_rootedClassAverageWeightTests
    {K : Type u} [Field K] [CharZero K] {d : ℕ}
    (hd : 0 < d)
    {κ : Type v} [DecidableEq κ]
    (M : Fin d → Fin d → K) (block : Fin d → κ) (k : κ) :
    ∃ (m t : ℕ)
      (test : Fin t → List (Fin (m + 1) × Fin (m + 1)))
      (coefficient : Fin t → K),
      RootedWeightTests M
        (rootedClassAverageWeight M block k)
        test coefficient := by
  obtain ⟨combination, hcombination⟩ :=
    exists_rootedClassAverageCombination M block k
  obtain ⟨m, t, test, coefficient, htests⟩ :=
    RootedCombination.exists_rootedWeightTests hd M combination
  refine ⟨m, t, test, coefficient, ?_⟩
  intro a
  exact (htests a).trans (hcombination a)

open SymPlGH.Statement
open SymPlGH.Reduction.Exact

end SymPlGH.Problem.GraphMatrix
