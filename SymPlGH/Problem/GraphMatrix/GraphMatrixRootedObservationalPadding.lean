module

public import SymPlGH.Problem.GraphMatrix.GraphMatrixRootedObservational
public import Mathlib.Tactic.FieldSimp

/-!
# Equal-size rooted tests from a finite nonuniform combination

The fixed-test reduction takes one vertex count for every test. A
finite combination may contain tests of different sizes. Joining a
test with an edgeless rooted graph adds isolated nonroot vertices and
multiplies its rooted vector by a power of the fixed domain size.
Over a characteristic-zero field and a positive domain, divide its
coefficient by that same nonzero power.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open scoped Classical BigOperators

universe u

namespace RootedCombination

/-- One common nonroot-vertex count, intentionally allowing one
extra isolated vertex beyond the largest test. It is fixed with the
combination and defined even for an empty index type. -/
noncomputable def uniformNonrootCount {K : Type u}
    (combination : RootedCombination K) : ℕ :=
  Finset.univ.sup fun i : combination.Index =>
    (combination.test i).vertexCount

/-- Every test of the combination has at most the uniform non-root count plus one vertices. -/
theorem vertexCount_le_uniform_succ {K : Type u}
    (combination : RootedCombination K)
    (i : combination.Index) :
    (combination.test i).vertexCount ≤
      uniformNonrootCount combination + 1 := by
  have h := Finset.le_sup
    (f := fun j : combination.Index =>
      (combination.test j).vertexCount) (Finset.mem_univ i)
  exact Nat.le_succ_of_le (by
    simpa only [uniformNonrootCount] using h)

/-- The number of padding vertices of a test. -/
noncomputable def paddingCount {K : Type u}
    (combination : RootedCombination K)
    (i : combination.Index) : ℕ :=
  (uniformNonrootCount combination + 1) -
    (combination.test i).vertexCount

/-- Padding brings every test to the uniform vertex count. -/
theorem padded_vertex_count {K : Type u}
    (combination : RootedCombination K)
    (i : combination.Index) :
    (RootedTest.pad (combination.test i)
      (paddingCount combination i)).vertexCount =
        uniformNonrootCount combination + 1 := by
  rw [RootedTest.vertexCount_pad]
  exact Nat.add_sub_of_le
    (vertexCount_le_uniform_succ combination i)

/-- Reindex the physical padded edge list at the shared vertex
count. This transport changes no vertices or edges. -/
noncomputable def uniformTest {K : Type u}
    (combination : RootedCombination K)
    (i : combination.Index) :
    List (Fin (uniformNonrootCount combination + 1) ×
      Fin (uniformNonrootCount combination + 1)) := by
  let padded := RootedTest.pad (combination.test i)
    (paddingCount combination i)
  have hcount : padded.vertexCount =
      uniformNonrootCount combination + 1 :=
    padded_vertex_count combination i
  exact hcount ▸ padded.edges

/-- Transporting the padded graph's vertex count leaves its rooted
vector equal to the original vector times the domain-size factor. -/
theorem uniformTest_value {K : Type u} [Field K]
    {d : ℕ} (M : Fin d → Fin d → K)
    (combination : RootedCombination K)
    (i : combination.Index) (a : Fin d) :
    rootedValue M (uniformTest combination i) a =
      RootedTest.vector M (combination.test i) a *
        (d : K) ^ paddingCount combination i := by
  let padded := RootedTest.pad (combination.test i)
    (paddingCount combination i)
  have hcount : padded.vertexCount =
      uniformNonrootCount combination + 1 :=
    padded_vertex_count combination i
  have htransport :
      rootedValueAtZero M (by omega : 0 <
        uniformNonrootCount combination + 1)
        (hcount ▸ padded.edges) a =
          RootedTest.vector M padded a :=
    RootedTest.vector_cast M padded hcount (by omega) a
  calc
    rootedValue M (uniformTest combination i) a =
      rootedValueAtZero M (by omega : 0 <
        uniformNonrootCount combination + 1)
        (uniformTest combination i) a :=
      (rootedValueAtZero_eq_rootedValue M _ a).symm
    _ = RootedTest.vector M padded a := by
      simpa only [uniformTest, padded] using htransport
    _ = _ := RootedTest.vector_pad M _ _ _

/-- Rescale the coefficient after adding isolated vertices. -/
noncomputable def uniformCoefficient {K : Type u} [Field K]
    {d : ℕ} (combination : RootedCombination K)
    (i : combination.Index) : K :=
  combination.coefficient i /
    (d : K) ^ paddingCount combination i

/-- Each uniform term has the value of the corresponding term of the combination. -/
theorem uniformTerm_value {K : Type u} [Field K] [CharZero K]
    {d : ℕ} (hd : 0 < d) (M : Fin d → Fin d → K)
    (combination : RootedCombination K)
    (i : combination.Index) (a : Fin d) :
    uniformCoefficient (d := d) combination i *
        rootedValue M (uniformTest combination i) a =
      combination.coefficient i *
        RootedTest.vector M (combination.test i) a := by
  rw [uniformTest_value]
  have hdK : (d : K) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hd)
  have hpower : (d : K) ^ paddingCount combination i ≠ 0 :=
    pow_ne_zero _ hdK
  unfold uniformCoefficient
  field_simp

/-- Every finite nonuniform rooted combination can be presented as
the same-size `RootedWeightTests` family. The test count,
test size, and coefficients are fixed with the matrix. -/
theorem exists_rootedWeightTests
    {K : Type u} [Field K] [CharZero K] {d : ℕ}
    (hd : 0 < d) (M : Fin d → Fin d → K)
    (combination : RootedCombination K) :
    ∃ (m t : ℕ)
      (test : Fin t → List (Fin (m + 1) × Fin (m + 1)))
      (coefficient : Fin t → K),
      RootedWeightTests M
        (fun a => combination.value M a)
        test coefficient := by
  classical
  let e : combination.Index ≃ Fin (Fintype.card combination.Index) :=
    Fintype.equivFin combination.Index
  refine ⟨uniformNonrootCount combination,
    Fintype.card combination.Index,
    (fun j => uniformTest combination (e.symm j)),
    (fun j => uniformCoefficient (d := d) combination (e.symm j)), ?_⟩
  intro a
  change (∑ j : Fin (Fintype.card combination.Index),
    uniformCoefficient (d := d) combination (e.symm j) *
      rootedValue M (uniformTest combination (e.symm j)) a) =
    combination.value M a
  calc
    (∑ j : Fin (Fintype.card combination.Index),
      uniformCoefficient (d := d) combination (e.symm j) *
        rootedValue M (uniformTest combination (e.symm j)) a) =
      ∑ i : combination.Index,
        uniformCoefficient (d := d) combination i *
          rootedValue M (uniformTest combination i) a := by
            apply Fintype.sum_equiv e.symm
            intro j
            rfl
    _ = combination.value M a := by
      unfold value
      apply Finset.sum_congr rfl
      intro i _
      exact uniformTerm_value hd M combination i a

end RootedCombination

end SymPlGH.Problem.GraphMatrix
