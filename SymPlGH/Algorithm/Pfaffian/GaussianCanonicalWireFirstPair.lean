module

public import SymPlGH.Algorithm.Pfaffian.GaussianPfaffianPairEntry

/-!
# Isolating the first canonical wire cup

The first cup weight changes only the `(0,1)` and `(1,0)` matrix
entries. Combining this physical matrix identity with Pfaffian
pair-entry linearity gives a recurrence that can be iterated over
wire masks to obtain the principal-minor expansion.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open Finset
open scoped Classical

/-- Reset the first canonical cup weight while preserving all tail
cup weights. -/
def erasedFirstWireWeight
    {K : Type} {m : ℕ}
    [Zero K] (weight : Fin (m + 1) → K) :
    Fin (m + 1) → K :=
  Fin.cases 0 (fun pair => weight pair.succ)

/-- The erased-first wire weight is zero at pair `0`. -/
@[simp] theorem erasedFirstWireWeight_zero
    {K : Type} {m : ℕ} [Zero K]
    (weight : Fin (m + 1) → K) :
    erasedFirstWireWeight weight 0 = 0 := by
  simp [erasedFirstWireWeight]

/-- The erased-first wire weight agrees with the weight on the other pairs. -/
@[simp] theorem erasedFirstWireWeight_succ
    {K : Type} {m : ℕ} [Zero K]
    (weight : Fin (m + 1) → K)
    (pair : Fin m) :
    erasedFirstWireWeight weight pair.succ =
      weight pair.succ := by
  simp [erasedFirstWireWeight]

/-- The single signed matrix entry contributed by the first cup. -/
def firstCanonicalWireEntry
    {K : Type} [Field K] (m : ℕ) (weight : K) :
    Matrix (Fin (2 * (m + 1)))
      (Fin (2 * (m + 1))) K :=
  fun i j =>
    edgeEntry
      (canonicalWireEdgeFamily (m + 1)
        (fun _ => weight) 0) i j

/-- The canonical wire matrix splits as the matrix with the first weight erased plus the first
    canonical wire entry. -/
theorem canonicalWireMatrix_firstWeight_decompose
    {K : Type} [Field K] (m : ℕ)
    (weight : Fin (m + 1) → K) :
    canonicalWireMatrix (m + 1) weight =
      canonicalWireMatrix (m + 1)
        (erasedFirstWireWeight weight) +
      firstCanonicalWireEntry m (weight 0) := by
  funext i j
  rw [← skewAdjacency_canonicalWireEdgeFamily,
    ← skewAdjacency_canonicalWireEdgeFamily]
  simp only [skewAdjacency, Fin.sum_univ_succ,
    Matrix.add_apply]
  have htail (pair : Fin m) :
      edgeEntry
        (canonicalWireEdgeFamily (m + 1)
          weight pair.succ) i j =
      edgeEntry
        (canonicalWireEdgeFamily (m + 1)
          (erasedFirstWireWeight weight) pair.succ) i j := by
    rfl
  have hzero :
      edgeEntry
        (canonicalWireEdgeFamily (m + 1)
          (erasedFirstWireWeight weight) 0) i j = 0 := by
    simp [edgeEntry, canonicalWireEdgeFamily,
      erasedFirstWireWeight]
  have htailSum :
      (∑ pair : Fin m,
        edgeEntry
          (canonicalWireEdgeFamily (m + 1)
            weight pair.succ) i j) =
      (∑ pair : Fin m,
        edgeEntry
          (canonicalWireEdgeFamily (m + 1)
            (erasedFirstWireWeight weight) pair.succ) i j) :=
    Finset.sum_congr rfl (fun pair _ => htail pair)
  rw [htailSum, hzero]
  have hfirst :
      edgeEntry
        (canonicalWireEdgeFamily (m + 1) weight 0) i j =
      firstCanonicalWireEntry m (weight 0) i j := rfl
  rw [hfirst]
  abel

/-- Adding the first canonical wire entry replaces the first row by the row with `weight` added at
    column `1`. -/
theorem add_firstCanonicalWireEntry_eq_replaceFirst
    {K : Type} [Field K] [CharZero K]
    {m : ℕ}
    (matrix : Matrix
      (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hskew : ∀ i j, matrix j i = -matrix i j)
    (weight : K) :
    matrix + firstCanonicalWireEntry m weight =
      replaceFirst matrix
        (fun j => matrix 0 j +
          if j = 1 then weight else 0) := by
  ext i j
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 1
    · subst j
      simp [firstCanonicalWireEntry, edgeEntry,
        canonicalWireEdgeFamily, replaceFirst]
    · simp [firstCanonicalWireEntry, edgeEntry,
        canonicalWireEdgeFamily, replaceFirst, hj]
  · by_cases hj : j = 0
    · subst j
      by_cases hi1 : i = 1
      · subst i
        simp [firstCanonicalWireEntry, edgeEntry,
          canonicalWireEdgeFamily, replaceFirst,
          hskew 0 1]
        ; abel
      · simp [firstCanonicalWireEntry, edgeEntry,
          canonicalWireEdgeFamily, replaceFirst,
          hi, hi1, hskew 0 i]
    · simp [firstCanonicalWireEntry, edgeEntry,
        canonicalWireEdgeFamily, replaceFirst,
        hi, hj]

/-- The first cup weight separates into a zero-first-weight Pfaffian
and the Pfaffian on the remaining `2m` modes. -/
theorem pfaffian_add_canonicalWire_firstWeight
    {K : Type} [Field K] [CharZero K]
    {m : ℕ}
    (matrix : Matrix
      (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hskew : ∀ i j, matrix j i = -matrix i j)
    (weight : Fin (m + 1) → K) :
    pfaffian
      (matrix + canonicalWireMatrix (m + 1) weight) =
      pfaffian
        (matrix + canonicalWireMatrix (m + 1)
          (erasedFirstWireWeight weight)) +
      weight 0 * pfaffian
        (fun i j : Fin (2 * m) =>
          (matrix + canonicalWireMatrix (m + 1)
            (erasedFirstWireWeight weight))
            i.succ.succ j.succ.succ) := by
  let base := matrix + canonicalWireMatrix (m + 1)
    (erasedFirstWireWeight weight)
  have hbase : ∀ i j, base j i = -base i j := by
    intro i j
    change matrix j i +
        canonicalWireMatrix (m + 1)
          (erasedFirstWireWeight weight) j i =
      -(matrix i j +
        canonicalWireMatrix (m + 1)
          (erasedFirstWireWeight weight) i j)
    rw [hskew i j, canonicalWireMatrix_skew]
    ring
  have hdecompose :=
    canonicalWireMatrix_firstWeight_decompose m weight
  conv_lhs => rw [hdecompose]
  conv_lhs => rw [← add_assoc]
  change pfaffian
      (base + firstCanonicalWireEntry m (weight 0)) = _
  rw [add_firstCanonicalWireEntry_eq_replaceFirst
    base hbase (weight 0),
    pfaffian_firstCanonicalPairEntry_add base hbase]

/-- The complementary tail in the recurrence has the original
quadratic tail and all later canonical cups. -/
theorem pfaffian_add_canonicalWire_firstWeight_tail
    {K : Type} [Field K] [CharZero K]
    {m : ℕ}
    (matrix : Matrix
      (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hskew : ∀ i j, matrix j i = -matrix i j)
    (weight : Fin (m + 1) → K) :
    pfaffian
      (matrix + canonicalWireMatrix (m + 1) weight) =
      pfaffian
        (matrix + canonicalWireMatrix (m + 1)
          (erasedFirstWireWeight weight)) +
      weight 0 * pfaffian
        (fun i j : Fin (2 * m) =>
          matrix i.succ.succ j.succ.succ +
            canonicalWireMatrix m
              (fun pair => weight pair.succ) i j) := by
  rw [pfaffian_add_canonicalWire_firstWeight
    matrix hskew weight]
  congr 2
  congr 1
  funext i j
  have htail := congrFun (congrFun
    (canonicalWireMatrix_tail m
      (erasedFirstWireWeight weight)) i) j
  rw [Matrix.add_apply, htail]
  simp

end SymPlGH.Algorithm.Pfaffian.Gaussian
