module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixRootedPinning

/-!
# Connected-block pinning by class-averaged rooted weights

A rooted test cannot distinguish colours in the same rooted observational
class. The literal indicator of one support block need not be a rooted-test
vector, even when that block's connected graph value is recoverable.

This file isolates the correct finite-dimensional interface. A supplied
class map has rooted values constant on every class for connected inputs.
A weight vector whose mass on each class equals the number of colours of
the requested block in that class has the same pairing with every such
rooted vector as the literal block indicator. A separate, supplied finite
rooted-test combination representing that weight gives exact graph-oracle
recovery. Neither the existence of observational classes or separating
tests, nor any graph-homomorphism hardness theorem, is asserted here.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped BigOperators

universe u v

/-- Classwise mass of a weight vector on a finite colour set. -/
def rootedClassMass {R : Type u} [Field R] {d : ℕ}
    {σ : Type v} [DecidableEq σ]
    (classOf : Fin d → σ) (weight : Fin d → R) (c : σ) : R :=
  ∑ a : Fin d, if classOf a = c then weight a else 0

/-- The number of colours of a support block in one rooted class,
viewed in the exact coefficient field. -/
def rootedClassBlockMass {R : Type u} [Field R] {d : ℕ}
    {σ : Type v} [DecidableEq σ] {κ : Type*} [DecidableEq κ]
    (classOf : Fin d → σ) (block : Fin d → κ) (k : κ) (c : σ) : R :=
  ∑ a : Fin d, if classOf a = c ∧ block a = k then 1 else 0

/-- A finite rooted-class map and a class-averaged block weight.
Surjectivity rules out empty declared classes. -/
structure RootedClassAverage
    {R : Type u} [Field R] {d : ℕ}
    {σ : Type v} [Fintype σ] [DecidableEq σ]
    {κ : Type*} [DecidableEq κ]
    (M : Fin d → Fin d → R) (block : Fin d → κ) (k : κ)
    (classOf : Fin d → σ) (weight : Fin d → R) : Prop where
  surjective : Function.Surjective classOf
  rooted_constant :
    ∀ {n : ℕ} (edges : List (Fin (n + 1) × Fin (n + 1))),
      EdgeConnected edges → ∀ a b : Fin d,
        classOf a = classOf b →
          rootedValue M edges a = rootedValue M edges b
  mass : ∀ c : σ,
    rootedClassMass classOf weight c =
      rootedClassBlockMass classOf block k c

/-- Classwise equality of masses implies equality of pairings with
any class-constant function. This finite-sum identity is the algebraic
part of the class-averaged pinning correction. -/
theorem rootedClassAverage_pairing
    {R : Type u} [Field R] {d : ℕ}
    {σ : Type v} [Fintype σ] [DecidableEq σ]
    {κ : Type*} [DecidableEq κ]
    (classOf : Fin d → σ) (block : Fin d → κ) (k : κ)
    (weight f : Fin d → R)
    (hsurj : Function.Surjective classOf)
    (hconst : ∀ a b : Fin d, classOf a = classOf b → f a = f b)
    (hmass : ∀ c : σ,
      rootedClassMass classOf weight c =
        rootedClassBlockMass classOf block k c) :
    (∑ a : Fin d, weight a * f a) =
      ∑ a : Fin d, if block a = k then f a else 0 := by
  classical
  have hsplit (g : Fin d → R) :
      (∑ a : Fin d, g a) =
        ∑ c : σ, ∑ a : Fin d,
          if classOf a = c then g a else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    simp
  rw [hsplit (fun a => weight a * f a)]
  rw [hsplit (fun a => if block a = k then f a else 0)]
  apply Finset.sum_congr rfl
  intro c _
  obtain ⟨r, hr⟩ := hsurj c
  have hleft :
      (∑ a : Fin d, if classOf a = c then weight a * f a else 0) =
        rootedClassMass classOf weight c * f r := by
    rw [rootedClassMass, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : classOf a = c
    · simp only [ite_eq_left ha]
      rw [hconst a r (ha.trans hr.symm)]
    · simp [ha]
  have hright :
      (∑ a : Fin d,
        if classOf a = c then
          (if block a = k then f a else 0) else 0) =
        rootedClassBlockMass classOf block k c * f r := by
    rw [rootedClassBlockMass, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : classOf a = c
    · by_cases hb : block a = k
      · simp only [ite_eq_left ha, ite_eq_left hb]
        rw [hconst a r (ha.trans hr.symm)]
        simp [ha, hb]
      · simp [ha, hb]
    · simp [ha]
  rw [hleft, hright, hmass c]

/-- The class-averaged weight pairs with every connected rooted
partition vector as the requested support-block indicator does. -/
theorem rootedBlockValue_eq_classAverage_pairing
    {R : Type u} [Field R] {n d : ℕ}
    {σ : Type v} [Fintype σ] [DecidableEq σ]
    {κ : Type*} [DecidableEq κ]
    (M : Fin d → Fin d → R) (block : Fin d → κ) (k : κ)
    (classOf : Fin d → σ) (weight : Fin d → R)
    (haverage : RootedClassAverage M block k classOf weight)
    (edges : List (Fin (n + 1) × Fin (n + 1)))
    (hconnected : EdgeConnected edges) :
    rootedBlockValue M block k edges =
      ∑ a : Fin d, weight a * rootedValue M edges a := by
  symm
  exact rootedClassAverage_pairing classOf block k weight
    (fun a => rootedValue M edges a) haverage.surjective
    (haverage.rooted_constant edges hconnected) haverage.mass

/-- The exact property of an averaged weight used by the connected
oracle reduction. The classwise-mass theorem above is one sufficient
way to supply it; a finite rooted-test representation is separate. -/
def ConnectedRootedBlockWeight
    {R : Type u} [Field R] {d : ℕ}
    {κ : Type v} [DecidableEq κ]
    (M : Fin d → Fin d → R) (block : Fin d → κ) (k : κ)
    (weight : Fin d → R) : Prop :=
  ∀ {n : ℕ} (edges : List (Fin (n + 1) × Fin (n + 1))),
    EdgeConnected edges →
      rootedBlockValue M block k edges =
        ∑ a : Fin d, weight a * rootedValue M edges a

/-- A rooted class average has connected rooted block weight. -/
theorem RootedClassAverage.connected_weight
    {R : Type u} [Field R] {d : ℕ}
    {σ : Type v} [Fintype σ] [DecidableEq σ]
    {κ : Type*} [DecidableEq κ]
    {M : Fin d → Fin d → R} {block : Fin d → κ} {k : κ}
    {classOf : Fin d → σ} {weight : Fin d → R}
    (h : RootedClassAverage M block k classOf weight) :
    ConnectedRootedBlockWeight M block k weight :=
  fun edges hc =>
    rootedBlockValue_eq_classAverage_pairing
      M block k classOf weight h edges hc

/-- A supplied finite combination of rooted tests representing the
averaged weight pointwise. This is weaker than representing the literal
support-block indicator. -/
def RootedWeightTests {R : Type u} [Field R]
    {d m t : ℕ}
    (M : Fin d → Fin d → R)
    (weight : Fin d → R)
    (test : Fin t → List (Fin (m + 1) × Fin (m + 1)))
    (coeff : Fin t → R) : Prop :=
  ∀ a : Fin d,
    (∑ i : Fin t, coeff i * rootedValue M (test i) a) = weight a

/-- Exact recovery from one rooted join per supplied test, on a
connected source graph. No symmetry or nonnegativity of the matrix is
needed once the weight and test representation are supplied. -/
theorem connected_rootedBlockValue_eq_rootJoin_queries
    {R : Type u} [Field R] {n m d t : ℕ}
    {κ : Type v} [DecidableEq κ]
    (M : Fin d → Fin d → R) (block : Fin d → κ) (k : κ)
    (weight : Fin d → R)
    (hweight : ConnectedRootedBlockWeight M block k weight)
    (edges : List (Fin (n + 1) × Fin (n + 1)))
    (hconnected : EdgeConnected edges)
    (test : Fin t → List (Fin (m + 1) × Fin (m + 1)))
    (coeff : Fin t → R)
    (htests : RootedWeightTests M weight test coeff) :
    rootedBlockValue M block k edges =
      ∑ i : Fin t, coeff i *
        value M (ofEdges ((n + 1) + m)
          (rootJoinEdges edges (test i))) := by
  classical
  rw [hweight edges hconnected]
  calc
    (∑ a : Fin d, weight a * rootedValue M edges a) =
        ∑ a : Fin d,
          rootedValue M edges a *
            (∑ i : Fin t, coeff i * rootedValue M (test i) a) := by
              apply Finset.sum_congr rfl
              intro a _
              rw [htests a]
              ac_rfl
    _ = ∑ a : Fin d, ∑ i : Fin t,
          rootedValue M edges a *
            (coeff i * rootedValue M (test i) a) := by
              apply Finset.sum_congr rfl
              intro a _
              rw [Finset.mul_sum]
    _ = ∑ i : Fin t, ∑ a : Fin d,
          coeff i *
            (rootedValue M edges a * rootedValue M (test i) a) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro a _
              ac_rfl
    _ = ∑ i : Fin t, coeff i *
          value M (ofEdges ((n + 1) + m)
            (rootJoinEdges edges (test i))) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [value_rootJoinEdges, Finset.mul_sum]

end SymPlGH.Problem.GraphMatrix
