module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixRootedClassPinning
public import Mathlib.Tactic.Ring

/-!
# Nonuniform rooted observational classes

This module constructs finite rooted-test expressions for indicators
of the equivalence classes defined by all rooted test values. No bound
on the size of distinguishing tests is asserted.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

universe u

/-- Rooted partition value using a positive total vertex count, so
root joins can retain their actual vertex count without arithmetic
casts between `n + 1 + m` and `n + m + 1`. -/
def rootedValueAtZero {R : Type u} [CommSemiring R] {N d : ℕ}
    (M : Fin d → Fin d → R)
    (hN : 0 < N) (edges : List (Fin N × Fin N))
    (a : Fin d) : R :=
  ∑ assignment : Fin N → Fin d,
    if assignment ⟨0, hN⟩ = a then
      edgeWeight M edges assignment else 0

/-- The positive-total-vertex convention agrees with the
rooted-value definition on `n + 1` vertices. -/
theorem rootedValueAtZero_eq_rootedValue
    {R : Type u} [CommSemiring R] {n d : ℕ}
    (M : Fin d → Fin d → R)
    (edges : List (Fin (n + 1) × Fin (n + 1)))
    (a : Fin d) :
    rootedValueAtZero M (by omega : 0 < n + 1) edges a =
      rootedValue M edges a := by
  classical
  unfold rootedValueAtZero rootedValue
  calc
    (∑ assignment : Fin (n + 1) → Fin d,
      if assignment ⟨0, by omega⟩ = a then
        edgeWeight M edges assignment else 0) =
      ∑ pair : Fin d × (Fin n → Fin d),
        if pair.1 = a then
          edgeWeight M edges (Fin.cons pair.1 pair.2) else 0 := by
            apply Fintype.sum_equiv
              (Fin.consEquiv (fun _ : Fin (n + 1) => Fin d)).symm
            intro assignment
            simp [Fin.consEquiv, Fin.cons_self_tail]
            rfl
    _ = ∑ tail : Fin n → Fin d,
          edgeWeight M edges (Fin.cons a tail) := by
            rw [Fintype.sum_prod_type]
            simp

/-- Identifying two roots multiplies their rooted partition vectors
pointwise. This is the rooted counterpart of `value_rootJoinEdges`. -/
theorem rootedValueAtZero_rootJoinEdges
    {R : Type u} [CommSemiring R] {n m d : ℕ}
    (M : Fin d → Fin d → R)
    (left : List (Fin (n + 1) × Fin (n + 1)))
    (right : List (Fin (m + 1) × Fin (m + 1)))
    (a : Fin d) :
    rootedValueAtZero M (by omega : 0 < (n + 1) + m)
      (rootJoinEdges left right) a =
      rootedValue M left a * rootedValue M right a := by
  classical
  rw [rootedValueAtZero]
  let e := splitRootJoinAssignment n m d
  calc
    (∑ assignment : Fin ((n + 1) + m) → Fin d,
      if assignment ⟨0, by omega⟩ = a then
        edgeWeight M (rootJoinEdges left right) assignment else 0) =
      ∑ pair : (Fin d × (Fin n → Fin d)) × (Fin m → Fin d),
        if pair.1.1 = a then
          edgeWeight M left (Fin.cons pair.1.1 pair.1.2) *
            edgeWeight M right (Fin.cons pair.1.1 pair.2) else 0 := by
              apply Fintype.sum_equiv e
              intro assignment
              rw [edgeWeight_rootJoinEdges,
                splitRootJoinAssignment_left,
                splitRootJoinAssignment_right]
              simp [e]
    _ = rootedValue M left a * rootedValue M right a := by
          simp only [Fintype.sum_prod_type]
          simp [rootedValue, Fintype.sum_mul_sum]

/-- A finite rooted graph with root vertex `0`. The vertex count is
strictly positive; loops, repeated edges, and isolates are allowed. -/
structure RootedTest where
  vertexCount : ℕ
  positive : 0 < vertexCount
  edges : List (Fin vertexCount × Fin vertexCount)

namespace RootedTest

/-- The one-vertex edgeless test realizes the constant-one vector. -/
def unit : RootedTest :=
  ⟨1, by decide, []⟩

/-- A root and `extra` isolated nonroot vertices. -/
def isolated (extra : ℕ) : RootedTest :=
  ⟨extra + 1, by omega, []⟩

/-- Identify the roots of two tests, preserving all edge occurrences
and isolated nonroot vertices. -/
def join (left right : RootedTest) : RootedTest := by
  rcases left with ⟨N, hN, edges⟩
  rcases right with ⟨M, hM, other⟩
  cases N with
  | zero => omega
  | succ n =>
      cases M with
      | zero => omega
      | succ m =>
          exact ⟨(n + 1) + m, by omega,
            rootJoinEdges edges other⟩

/-- The rooted partition vector of a test. -/
def vector {R : Type u} [CommSemiring R] {d : ℕ}
    (M : Fin d → Fin d → R) (test : RootedTest) :
    Fin d → R :=
  fun a => rootedValueAtZero M test.positive test.edges a

/-- The unit test has rooted vector one. -/
@[simp] theorem vector_unit {R : Type u} [CommSemiring R]
    {d : ℕ} (M : Fin d → Fin d → R) (a : Fin d) :
    vector M unit a = 1 := by
  rw [vector, unit, rootedValueAtZero_eq_rootedValue]
  simp [rootedValue, edgeWeight]

/-- The rooted vector of a join is the product of the rooted vectors. -/
theorem vector_join {R : Type u} [CommSemiring R]
    {d : ℕ} (M : Fin d → Fin d → R)
    (left right : RootedTest) (a : Fin d) :
    vector M (join left right) a =
      vector M left a * vector M right a := by
  rcases left with ⟨N, hN, edges⟩
  rcases right with ⟨M', hM', other⟩
  cases N with
  | zero => omega
  | succ n =>
      cases M' with
      | zero => omega
      | succ m =>
          simp only [join, vector]
          rw [rootedValueAtZero_rootJoinEdges,
            rootedValueAtZero_eq_rootedValue,
            rootedValueAtZero_eq_rootedValue]

/-- Adding isolated vertices multiplies the rooted vector by a power of `d`. -/
@[simp] theorem vector_isolated {R : Type u} [CommSemiring R]
    {d : ℕ} (M : Fin d → Fin d → R)
    (extra : ℕ) (a : Fin d) :
    vector M (isolated extra) a = (d : R) ^ extra := by
  rw [vector, isolated, rootedValueAtZero_eq_rootedValue]
  simp [rootedValue, edgeWeight]

/-- Add isolated vertices through an actual rooted join. -/
def pad (test : RootedTest) (extra : ℕ) : RootedTest :=
  join test (isolated extra)

/-- Padding a rooted test adds vertices. -/
@[simp] theorem vertexCount_pad (test : RootedTest) (extra : ℕ) :
    (pad test extra).vertexCount = test.vertexCount + extra := by
  rcases test with ⟨N, hN, edges⟩
  cases N with
  | zero => omega
  | succ n => rfl

/-- Padding a rooted test by `extra` vertices multiplies its rooted vector by `d ^ extra`. -/
theorem vector_pad {R : Type u} [CommSemiring R]
    {d : ℕ} (M : Fin d → Fin d → R)
    (test : RootedTest) (extra : ℕ) (a : Fin d) :
    vector M (pad test extra) a =
      vector M test a * (d : R) ^ extra := by
  rw [pad, vector_join, vector_isolated]

/-- Reindexing a rooted test's edge list along equality of vertex
counts does not change its rooted vector. -/
theorem vector_cast {R : Type u} [CommSemiring R]
    {d N : ℕ} (M : Fin d → Fin d → R)
    (test : RootedTest) (hcount : test.vertexCount = N)
    (hN : 0 < N) (a : Fin d) :
    rootedValueAtZero M hN (hcount ▸ test.edges) a =
      vector M test a := by
  cases hcount
  rfl

end RootedTest

/-- Two colours are observationally equivalent when every finite
rooted graph has the same rooted partition value at those colours. -/
def RootedObservationalRel {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K) (a b : Fin d) : Prop :=
  ∀ test : RootedTest,
    RootedTest.vector M test a = RootedTest.vector M test b

/-- Rooted observational equivalence of colours. -/
def rootedObservationalSetoid {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K) : Setoid (Fin d) where
  r := RootedObservationalRel M
  iseqv := ⟨
    (by intro a test; rfl),
    (by intro a b h test; exact (h test).symm),
    (by
      intro a b c hab hbc test
      exact (hab test).trans (hbc test))⟩

/-- The finite set of rooted observational classes. -/
abbrev RootedObservationalClass {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K) :=
  Quotient (rootedObservationalSetoid M)

/-- `RootedObservationalClass M` is finite. -/
instance rootedObservationalClass_finite
    {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K) :
    Finite (RootedObservationalClass M) := inferInstance

/-- The rooted observational class of a colour. -/
def rootedClassOf {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K) (a : Fin d) :
    RootedObservationalClass M :=
  Quotient.mk (rootedObservationalSetoid M) a

/-- Two states have the same rooted class exactly when they are rooted observationally equivalent. -/
theorem rootedClassOf_eq_iff {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K) (a b : Fin d) :
    rootedClassOf M a = rootedClassOf M b ↔
      RootedObservationalRel M a b :=
  ⟨fun h => Quotient.exact h,
    fun h => Quotient.sound h⟩

/-- The rooted class of a chosen representative of `c` is `c`. -/
@[simp] theorem rootedClassOf_out {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K)
    (c : RootedObservationalClass M) :
    rootedClassOf M (Quotient.out c) = c :=
  Quotient.out_eq c

/-- Rooted tests in the same class have the same value. -/
theorem rootedTestValue_eq_of_class_eq
    {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K)
    {a b : Fin d} (hclass : rootedClassOf M a = rootedClassOf M b)
    (test : RootedTest) :
    RootedTest.vector M test a = RootedTest.vector M test b :=
  (rootedClassOf_eq_iff M a b).mp hclass test

/-- Distinct classes can be separated by an actual finite rooted
graph. This is a nonuniform existence statement for a fixed matrix;
it does not bound or compute the size of the witness. -/
theorem exists_rootedTest_distinguishing
    {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K)
    (c : RootedObservationalClass M) (b : Fin d)
    (hneq : rootedClassOf M b ≠ c) :
    ∃ test : RootedTest,
      RootedTest.vector M test (Quotient.out c) ≠
        RootedTest.vector M test b := by
  classical
  by_contra h
  have hall (test : RootedTest) :
      RootedTest.vector M test (Quotient.out c) =
        RootedTest.vector M test b := by
    by_contra htest
    exact h ⟨test, htest⟩
  have heq : rootedClassOf M (Quotient.out c) =
      rootedClassOf M b :=
    (rootedClassOf_eq_iff M _ _).mpr hall
  exact hneq (heq.symm.trans (rootedClassOf_out M c))

/-- Choose a distinguishing test for every colour outside the target
class. Inside the class the default unit test is unused. -/
noncomputable def rootedClassWitness
    {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K)
    (c : RootedObservationalClass M) (b : Fin d) : RootedTest :=
  if h : rootedClassOf M b = c then RootedTest.unit
  else Classical.choose (exists_rootedTest_distinguishing M c b h)

/-- The witness test separates a representative of the class from a state outside it. -/
theorem rootedClassWitness_distinguishes
    {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K)
    (c : RootedObservationalClass M) (b : Fin d)
    (hneq : rootedClassOf M b ≠ c) :
    RootedTest.vector M (rootedClassWitness M c b)
        (Quotient.out c) ≠
      RootedTest.vector M (rootedClassWitness M c b) b := by
  classical
  simp only [rootedClassWitness, dite_eq_right hneq]
  exact Classical.choose_spec
    (exists_rootedTest_distinguishing M c b hneq)

/-- A normalized rooted-test difference is one on the target class
and zero at the selected outside colour. -/
noncomputable def rootedClassFactor
    {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K)
    (c : RootedObservationalClass M) (b a : Fin d) : K :=
  (RootedTest.vector M (rootedClassWitness M c b) a -
    RootedTest.vector M (rootedClassWitness M c b) b) /
  (RootedTest.vector M (rootedClassWitness M c b)
      (Quotient.out c) -
    RootedTest.vector M (rootedClassWitness M c b) b)

/-- The class factor is one on states of the class. -/
theorem rootedClassFactor_eq_one
    {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K)
    (c : RootedObservationalClass M) (b a : Fin d)
    (hneq : rootedClassOf M b ≠ c)
    (ha : rootedClassOf M a = c) :
    rootedClassFactor M c b a = 1 := by
  unfold rootedClassFactor
  have hvalue :
      RootedTest.vector M (rootedClassWitness M c b) a =
        RootedTest.vector M (rootedClassWitness M c b)
          (Quotient.out c) :=
    rootedTestValue_eq_of_class_eq M
      (ha.trans (rootedClassOf_out M c).symm) _
  rw [hvalue]
  exact div_self (sub_ne_zero.mpr
    (rootedClassWitness_distinguishes M c b hneq))

/-- The class factor vanishes at the state it separates from the class. -/
@[simp] theorem rootedClassFactor_self
    {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K)
    (c : RootedObservationalClass M) (b : Fin d) :
    rootedClassFactor M c b b = 0 := by
  simp [rootedClassFactor]

/-- Product of one normalized difference for each colour outside a
class. A colour outside the class supplies its own zero factor. -/
noncomputable def rootedClassIndicatorPolynomial
    {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K)
    (c : RootedObservationalClass M) (a : Fin d) : K := by
  classical
  exact ∏ b ∈ Finset.univ.filter (fun b : Fin d =>
    rootedClassOf M b ≠ c), rootedClassFactor M c b a

/-- The class indicator polynomial is the indicator of the rooted class. -/
theorem rootedClassIndicatorPolynomial_eq_indicator
    {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K)
    (c : RootedObservationalClass M) (a : Fin d) :
    rootedClassIndicatorPolynomial M c a =
      if rootedClassOf M a = c then 1 else 0 := by
  classical
  by_cases ha : rootedClassOf M a = c
  · simp only [ite_eq_left ha]
    unfold rootedClassIndicatorPolynomial
    apply Finset.prod_eq_one
    intro b hb
    exact rootedClassFactor_eq_one M c b a
      (Finset.mem_filter.mp hb).2 ha
  · simp only [ite_eq_right ha]
    unfold rootedClassIndicatorPolynomial
    apply Finset.prod_eq_zero (Finset.mem_filter.mpr
      ⟨Finset.mem_univ a, ha⟩)
    exact rootedClassFactor_self M c a

/-- A finite nonuniform linear combination of actual rooted tests.
Its index type and graphs are fixed with the matrix, not generated
from an input graph. Test sizes may vary; uniform padding is separate. -/
structure RootedCombination (K : Type u) where
  Index : Type
  [finite : Fintype Index]
  coefficient : Index → K
  test : Index → RootedTest

attribute [instance] RootedCombination.finite

namespace RootedCombination

/-- The value of a rooted combination at a colour. -/
def value {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K)
    (combination : RootedCombination K) (a : Fin d) : K :=
  ∑ i : combination.Index,
    combination.coefficient i *
      RootedTest.vector M (combination.test i) a

/-- The unit combination. -/
def unit {K : Type u} [Field K] : RootedCombination K where
  Index := PUnit
  coefficient := fun _ => 1
  test := fun _ => RootedTest.unit

/-- The combination of one test. -/
def single {K : Type u} [Field K]
    (test : RootedTest) : RootedCombination K where
  Index := PUnit
  coefficient := fun _ => 1
  test := fun _ => test

/-- A scalar multiple of a combination. -/
def scale {K : Type u} [Field K]
    (scalar : K) (combination : RootedCombination K) :
    RootedCombination K where
  Index := combination.Index
  finite := combination.finite
  coefficient := fun i => scalar * combination.coefficient i
  test := combination.test

/-- The sum of two combinations. -/
def add {K : Type u} [Field K]
    (left right : RootedCombination K) : RootedCombination K where
  Index := left.Index ⊕ right.Index
  coefficient := Sum.elim left.coefficient right.coefficient
  test := Sum.elim left.test right.test

/-- The product of two combinations. -/
def mul {K : Type u} [Field K]
    (left right : RootedCombination K) : RootedCombination K where
  Index := left.Index × right.Index
  coefficient := fun pair =>
    left.coefficient pair.1 * right.coefficient pair.2
  test := fun pair =>
    RootedTest.join (left.test pair.1) (right.test pair.2)

/-- The unit rooted combination has value `1` at every root colour. -/
@[simp] theorem value_unit {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K) (a : Fin d) :
    value M (unit : RootedCombination K) a = 1 := by
  change (∑ _ : PUnit, (1 : K) *
      RootedTest.vector M RootedTest.unit a) = 1
  rw [Fintype.sum_unique]
  simp

/-- A single test combination has the rooted vector of the test as its value. -/
@[simp] theorem value_single {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K) (test : RootedTest) (a : Fin d) :
    value M (single test : RootedCombination K) a =
      RootedTest.vector M test a := by
  change (∑ _ : PUnit, (1 : K) *
      RootedTest.vector M test a) = RootedTest.vector M test a
  rw [Fintype.sum_unique]
  ring

/-- The value of a scaled rooted combination is the scalar times its value. -/
@[simp] theorem value_scale {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K) (scalar : K)
    (combination : RootedCombination K) (a : Fin d) :
    value M (scale scalar combination) a =
      scalar * value M combination a := by
  simp only [value, scale, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The value of a sum of rooted combinations is the sum of their values. -/
@[simp] theorem value_add {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K)
    (left right : RootedCombination K) (a : Fin d) :
    value M (add left right) a =
      value M left a + value M right a := by
  change (∑ i : left.Index ⊕ right.Index,
      (Sum.elim left.coefficient right.coefficient i) *
        RootedTest.vector M (Sum.elim left.test right.test i) a) =
      (∑ i : left.Index,
        left.coefficient i * RootedTest.vector M (left.test i) a) +
      (∑ i : right.Index,
        right.coefficient i * RootedTest.vector M (right.test i) a)
  rw [Fintype.sum_sum_type]
  rfl

/-- The value of a product of rooted combinations is the product of the values. -/
@[simp] theorem value_mul {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K)
    (left right : RootedCombination K) (a : Fin d) :
    value M (mul left right) a =
      value M left a * value M right a := by
  change (∑ p : left.Index × right.Index,
      (left.coefficient p.1 * right.coefficient p.2) *
        RootedTest.vector M
          (RootedTest.join (left.test p.1) (right.test p.2)) a) =
      (∑ i : left.Index,
        left.coefficient i * RootedTest.vector M (left.test i) a) *
      (∑ j : right.Index,
        right.coefficient j * RootedTest.vector M (right.test j) a)
  simp only [RootedTest.vector_join]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end RootedCombination

/-- The normalized difference for one outside colour is itself a
two-term finite combination of actual rooted tests. -/
noncomputable def rootedClassFactorCombination
    {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K)
    (c : RootedObservationalClass M) (b : Fin d) :
    RootedCombination K :=
  let test := rootedClassWitness M c b
  let denominator :=
    RootedTest.vector M test (Quotient.out c) -
      RootedTest.vector M test b
  RootedCombination.scale denominator⁻¹
    (RootedCombination.add
      (RootedCombination.single test)
      (RootedCombination.scale
        (-(RootedTest.vector M test b))
        RootedCombination.unit))

/-- The class factor combination has the class factor as its value. -/
theorem rootedClassFactorCombination_value
    {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K)
    (c : RootedObservationalClass M) (b a : Fin d) :
    (rootedClassFactorCombination M c b).value M a =
      rootedClassFactor M c b a := by
  simp [rootedClassFactorCombination, rootedClassFactor,
    div_eq_mul_inv]
  ring

/-- Expanding a finite product of normalized factors produces a
finite linear combination of actual rooted-join tests. -/
private theorem exists_rootedCombination_factors
    {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K)
    (c : RootedObservationalClass M)
    (s : Finset (Fin d)) :
    ∃ combination : RootedCombination K,
      ∀ a : Fin d,
        combination.value M a =
          ∏ b ∈ s, rootedClassFactor M c b a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨RootedCombination.unit, ?_⟩
      intro a
      simp
  | @insert b s hb ih =>
      obtain ⟨combination, hvalue⟩ := ih
      refine ⟨RootedCombination.mul
        (rootedClassFactorCombination M c b) combination, ?_⟩
      intro a
      simp [RootedCombination.value_mul,
        rootedClassFactorCombination_value, hvalue,
        Finset.prod_insert hb]

/-- For every rooted observational class there is a finite,
nonuniform linear combination of actual rooted graph tests whose
vector is exactly that class's pointwise indicator. The statement is
existential: test sizes in the combination may vary. -/
theorem exists_rootedClassIndicatorCombination
    {K : Type u} [Field K] {d : ℕ}
    (M : Fin d → Fin d → K)
    (c : RootedObservationalClass M) :
    ∃ combination : RootedCombination K,
      ∀ a : Fin d,
        combination.value M a =
          if rootedClassOf M a = c then 1 else 0 := by
  classical
  obtain ⟨combination, hvalue⟩ :=
    exists_rootedCombination_factors M c
      (Finset.univ.filter fun b : Fin d =>
        rootedClassOf M b ≠ c)
  refine ⟨combination, ?_⟩
  intro a
  calc
    combination.value M a =
        rootedClassIndicatorPolynomial M c a := by
          exact hvalue a
    _ = if rootedClassOf M a = c then 1 else 0 :=
      rootedClassIndicatorPolynomial_eq_indicator M c a

end SymPlGH.Problem.GraphMatrix
