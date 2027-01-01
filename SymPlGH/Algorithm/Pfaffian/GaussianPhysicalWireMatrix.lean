module

public import SymPlGH.Algorithm.Pfaffian.GaussianCanonicalWirePfaffian

/-!
The canonical wire edges of the Gaussian Pfaffian algorithm: each physical record pairs modes `2k`
and `2k+1`, these edges are off-diagonal, and the sparse quadratic matrix built from them is the
expected skew matrix.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Problem.Matching
open Finset
open scoped Classical

/-- Each physical record pairs modes `2k` and `2k+1` with its exact
oriented coefficient. -/
def canonicalWireEdges
    {K : Type} (m : ℕ) (weight : Fin m → K) :
    List (NumericWeightedEdge K) :=
  List.ofFn fun k : Fin m =>
    ((2 * k.val, 2 * k.val + 1), weight k)

/-- The canonical wire edges join distinct modes. -/
theorem canonicalWireEdges_offDiagonal
    {K : Type} (m : ℕ) (weight : Fin m → K) :
    EdgeListOffDiagonal (canonicalWireEdges m weight) := by
  intro edge hedge
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hedge
  change 2 * k.val ≠ 2 * k.val + 1
  omega

private theorem canonicalWireTerm_other
    {K : Type} [Field K] {m : ℕ}
    (weight : Fin m → K)
    (i j : Fin (2 * m))
    (k : Fin m)
    (hk : k ≠ canonicalPairIndex i) :
    numericSkewEdgeTerm (i.val, j.val)
      ((2 * k.val, 2 * k.val + 1), weight k) = 0 := by
  have hfirst : i.val ≠ 2 * k.val := by
    intro h
    apply hk
    apply Fin.ext
    dsimp [canonicalPairIndex]
    omega
  have hsecond : i.val ≠ 2 * k.val + 1 := by
    intro h
    apply hk
    apply Fin.ext
    dsimp [canonicalPairIndex]
    omega
  simp [numericSkewEdgeTerm, hfirst, hsecond]

private theorem canonicalWireTerm_at_pairIndex
    {K : Type} [Field K] {m : ℕ}
    (weight : Fin m → K)
    (i j : Fin (2 * m)) :
    numericSkewEdgeTerm (i.val, j.val)
      ((2 * (canonicalPairIndex i).val,
        2 * (canonicalPairIndex i).val + 1),
        weight (canonicalPairIndex i)) =
      canonicalWireMatrix m weight i j := by
  let k := canonicalPairIndex i
  have hi : i.val = 2 * k.val ∨
      i.val = 2 * k.val + 1 := by
    dsimp [k, canonicalPairIndex]
    omega
  by_cases hpair : k = canonicalPairIndex j
  · have hj : j.val = 2 * k.val ∨
        j.val = 2 * k.val + 1 := by
      have h := congrArg Fin.val hpair
      dsimp [k, canonicalPairIndex] at h
      omega
    rcases hi with hi | hi <;>
      rcases hj with hj | hj <;>
      simp [numericSkewEdgeTerm,
        canonicalWireMatrix, k, hpair,
        hi, hj]
  · have hjfirst : j.val ≠ 2 * k.val := by
      intro h
      apply hpair
      apply Fin.ext
      dsimp [k, canonicalPairIndex]
      omega
    have hjsecond : j.val ≠ 2 * k.val + 1 := by
      intro h
      apply hpair
      apply Fin.ext
      dsimp [k, canonicalPairIndex]
      omega
    rcases hi with hi | hi <;>
      simp [numericSkewEdgeTerm,
        canonicalWireMatrix, k, hpair,
        hi, hjfirst, hjsecond]

/-- The numeric sparse matrix program's mathematical output for the
canonical physical cup list is the exact direct-sum wire matrix. -/
theorem sparseQuadraticMatrix_canonicalWireEdges
    {K : Type} [Field K]
    (m : ℕ) (weight : Fin m → K) :
    sparseQuadraticMatrix m
      (canonicalWireEdges m weight) =
        canonicalWireMatrix m weight := by
  funext i j
  simp only [sparseQuadraticMatrix,
    numericSkewCell, canonicalWireEdges,
    List.map_ofFn, Function.comp_def,
    List.sum_ofFn]
  rw [Finset.sum_eq_single_of_mem
    (canonicalPairIndex i)
    (Finset.mem_univ _)
    (by
      intro k _ hk
      exact canonicalWireTerm_other weight i j k hk)]
  exact canonicalWireTerm_at_pairIndex weight i j

end SymPlGH.Algorithm.Pfaffian.Gaussian
