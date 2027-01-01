module

public import SymPlGH.Algorithm.Pfaffian.GaussianLocalMatchingPfaffianExpansion

/-!
# A finite edge family for an arbitrary skew quadratic matrix

Every alternating matrix on a finite ordered mode set is the skew
adjacency of one labelled edge for each increasing mode pair, with
weight equal to that matrix entry. This removes an extra edge-family
assumption from the local Gaussian matching expansion. The enumeration
is mathematical; the numeric sparse-matrix program handles
physical encoded edge lists separately.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open Finset
open scoped Classical

/-- The strictly increasing pairs of physical mode indices. -/
def upperModePairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun pair => pair.1 < pair.2

/-- A pair of modes is an upper pair exactly when its first entry is smaller. -/
theorem mem_upperModePairs_iff
    {n : ℕ} (pair : Fin n × Fin n) :
    pair ∈ upperModePairs n ↔ pair.1 < pair.2 := by
  simp [upperModePairs]

/-- A fixed finite enumeration of the increasing mode pairs. -/
noncomputable def upperModePairEquiv (n : ℕ) :
    Fin (upperModePairs n).card ≃
      {pair : Fin n × Fin n // pair ∈ upperModePairs n} :=
  (upperModePairs n).equivFin.symm

/-- The edge at one position in that enumeration. -/
noncomputable def skewMatrixEdges
    {K : Type} {n : ℕ}
    (matrix : Matrix (Fin n) (Fin n) K) :
    Fin (upperModePairs n).card → Edge K n :=
  fun row =>
    let pair := (upperModePairEquiv n row).val
    {
      source := pair.1
      target := pair.2
      distinct := ne_of_lt
        ((mem_upperModePairs_iff pair).1
          (upperModePairEquiv n row).property)
      weight := matrix pair.1 pair.2
    }

private theorem edgeEntry_upperPair
    {K : Type} [AddGroup K] {n : ℕ}
    (matrix : Matrix (Fin n) (Fin n) K)
    (pair : {pair : Fin n × Fin n //
      pair ∈ upperModePairs n})
    (i j : Fin n) :
    edgeEntry
      ({ source := pair.val.1
         target := pair.val.2
         distinct := ne_of_lt
           ((mem_upperModePairs_iff pair.val).1 pair.property)
         weight := matrix pair.val.1 pair.val.2 } : Edge K n)
      i j =
    if i = pair.val.1 ∧ j = pair.val.2 then
      matrix pair.val.1 pair.val.2
    else if i = pair.val.2 ∧ j = pair.val.1 then
      -matrix pair.val.1 pair.val.2
    else 0 := rfl

/-- The upper-pair edge family reconstructs every alternating matrix
entry. The zero diagonal is explicit so the theorem also applies in
fields of characteristic two. -/
theorem skewAdjacency_skewMatrixEdges
    {K : Type} [Field K] {n : ℕ}
    (matrix : Matrix (Fin n) (Fin n) K)
    (hskew : ∀ i j, matrix j i = -matrix i j)
    (hdiag : ∀ i, matrix i i = 0) :
    skewAdjacency (skewMatrixEdges matrix) = matrix := by
  ext i j
  let term : Fin n × Fin n → K := fun pair =>
    if i = pair.1 ∧ j = pair.2 then
      matrix pair.1 pair.2
    else if i = pair.2 ∧ j = pair.1 then
      -matrix pair.1 pair.2
    else 0
  have hsum := Fintype.sum_equiv (upperModePairEquiv n)
    (fun row : Fin (upperModePairs n).card =>
      edgeEntry (skewMatrixEdges matrix row) i j)
    (fun pair : {pair : Fin n × Fin n //
        pair ∈ upperModePairs n} => term pair.val)
    (fun row => by
      exact edgeEntry_upperPair matrix
        (upperModePairEquiv n row) i j)
  change (∑ row : Fin (upperModePairs n).card,
    edgeEntry (skewMatrixEdges matrix row) i j) = matrix i j
  rw [hsum]
  have hattach :
      (∑ pair : {pair : Fin n × Fin n //
          pair ∈ upperModePairs n}, term pair.val) =
        ∑ pair ∈ upperModePairs n, term pair := by
    simpa only [Finset.attach_eq_univ] using
      Finset.sum_attach (upperModePairs n) term
  rw [hattach]
  by_cases hij : i < j
  · have hmem : (i, j) ∈ upperModePairs n :=
      (mem_upperModePairs_iff (i, j)).2 hij
    calc
      (∑ pair ∈ upperModePairs n, term pair) =
          term (i, j) :=
        Finset.sum_eq_single_of_mem (i, j) hmem (by
          intro pair hpair hne
          have hforward : ¬ (i = pair.1 ∧ j = pair.2) := by
            rintro ⟨hi, hj⟩
            exact hne (Prod.ext hi.symm hj.symm)
          have hreverse : ¬ (i = pair.2 ∧ j = pair.1) := by
            rintro ⟨hi, hj⟩
            have hlt := (mem_upperModePairs_iff pair).1 hpair
            omega
          simp [term, hforward, hreverse])
      _ = matrix i j := by
        simp [term]
  · by_cases hji : j < i
    · have hmem : (j, i) ∈ upperModePairs n :=
        (mem_upperModePairs_iff (j, i)).2 hji
      calc
        (∑ pair ∈ upperModePairs n, term pair) =
            term (j, i) :=
          Finset.sum_eq_single_of_mem (j, i) hmem (by
            intro pair hpair hne
            have hforward : ¬ (i = pair.1 ∧ j = pair.2) := by
              rintro ⟨hi, hj⟩
              have hlt := (mem_upperModePairs_iff pair).1 hpair
              omega
            have hreverse : ¬ (i = pair.2 ∧ j = pair.1) := by
              rintro ⟨hi, hj⟩
              exact hne (Prod.ext hj.symm hi.symm)
            simp [term, hforward, hreverse])
        _ = matrix i j := by
          have hne : i ≠ j := hji.ne'
          simp [term, hne, hskew i j]
    · have heq : i = j := by omega
      subst j
      have hzero :
          (∑ pair ∈ upperModePairs n, term pair) = 0 := by
        apply Finset.sum_eq_zero
        intro pair hpair
        have hlt := (mem_upperModePairs_iff pair).1 hpair
        have hforward : ¬ (i = pair.1 ∧ i = pair.2) := by
          rintro ⟨hi, hj⟩
          omega
        have hreverse : ¬ (i = pair.2 ∧ i = pair.1) := by
          rintro ⟨hi, hj⟩
          omega
        simp [term, hforward, hreverse]
      rw [hzero, hdiag]

/-- In characteristic zero, the skew law already forces the diagonal
to vanish, so every skew chart matrix has this edge representation. -/
theorem skewAdjacency_skewMatrixEdges_of_charZero
    {K : Type} [Field K] [CharZero K] {n : ℕ}
    (matrix : Matrix (Fin n) (Fin n) K)
    (hskew : ∀ i j, matrix j i = -matrix i j) :
    skewAdjacency (skewMatrixEdges matrix) = matrix := by
  apply skewAdjacency_skewMatrixEdges matrix hskew
  intro i
  exact CharZero.eq_neg_self_iff.mp (hskew i i)

/-- A supplied skew quadratic form plus canonical cups has the
intrinsic local-matching coefficient expansion, with no additional
edge-family representation hypothesis. -/
theorem pfaffian_skewMatrix_add_canonicalWire_eq_intrinsicCoefficientSum
    {K : Type} [Field K] [CharZero K]
    {m : ℕ}
    (matrix : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hskew : ∀ i j, matrix j i = -matrix i j)
    (weight : Fin m → K) :
    pfaffian (matrix + canonicalWireMatrix m weight) =
      ∑ wireMask : Finset (Fin m),
        (∏ pair ∈ wireMask, weight pair) *
          canonicalLocalMatchingIntrinsicCoefficient
            (skewMatrixEdges matrix) wireMask := by
  conv_lhs =>
    rw [← skewAdjacency_skewMatrixEdges_of_charZero
      matrix hskew]
  exact pfaffian_local_add_canonicalWire_eq_intrinsicCoefficientSum
    (skewMatrixEdges matrix) weight

end SymPlGH.Algorithm.Pfaffian.Gaussian
