module

public import SymPlGH.Algorithm.Pfaffian.GaussianCanonicalWireSingletonCoefficient

/-!
# A full coefficient slice for the first canonical wire pair

Assign unit weight to the first cup and arbitrary weights to the
remaining cups. Subtracting the expansion with the first cup erased
isolates every mask containing that cup. The pair-entry recurrence
identifies the resulting sum with the Pfaffian of the remaining local
matrix plus the remaining cups. This is the finite algebraic induction
step for an arbitrary-mask principal-minor theorem.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open Finset
open scoped Classical

/-- The wire weights with weight `1` on the first canonical wire pair and the given tail weights on
    the rest. -/
def firstUnitWireWeight
    {K : Type} [One K] {m : ℕ}
    (tailWeight : Fin m → K) : Fin (m + 1) → K :=
  Fin.cases 1 tailWeight

/-- The first-unit wire weight is one at pair `0`. -/
@[simp] theorem firstUnitWireWeight_zero
    {K : Type} [One K] {m : ℕ}
    (tailWeight : Fin m → K) :
    firstUnitWireWeight tailWeight 0 = 1 := rfl

/-- The first-unit wire weight agrees with the tail weight on the other pairs. -/
@[simp] theorem firstUnitWireWeight_succ
    {K : Type} [One K] {m : ℕ}
    (tailWeight : Fin m → K) (pair : Fin m) :
    firstUnitWireWeight tailWeight pair.succ =
      tailWeight pair := rfl

private theorem firstUnitWireWeight_erase_agree
    {K : Type} [Zero K] [One K]
    {m : ℕ} (tailWeight : Fin m → K)
    (pair : Fin (m + 1)) (hne : pair ≠ 0) :
    erasedFirstWireWeight
        (firstUnitWireWeight tailWeight) pair =
      firstUnitWireWeight tailWeight pair := by
  cases pair using Fin.cases with
  | zero => exact (hne rfl).elim
  | succ pair => rfl

/-- The difference of the two mask monomials is precisely the
monomial with the first cup removed, when that cup is selected. -/
theorem firstUnitWireWeight_prod_sub_erased
    {K : Type} [Field K]
    {m : ℕ} (tailWeight : Fin m → K)
    (mask : Finset (Fin (m + 1))) :
    (∏ pair ∈ mask,
        firstUnitWireWeight tailWeight pair) -
      (∏ pair ∈ mask,
        erasedFirstWireWeight
          (firstUnitWireWeight tailWeight) pair) =
      if (0 : Fin (m + 1)) ∈ mask then
        ∏ pair ∈ mask.erase 0,
          firstUnitWireWeight tailWeight pair
      else 0 := by
  by_cases hmem : (0 : Fin (m + 1)) ∈ mask
  · rw [ite_eq_left hmem]
    have hagree :
        (∏ pair ∈ mask.erase 0,
          erasedFirstWireWeight
            (firstUnitWireWeight tailWeight) pair) =
          ∏ pair ∈ mask.erase 0,
            firstUnitWireWeight tailWeight pair := by
      apply Finset.prod_congr rfl
      intro pair hpair
      exact firstUnitWireWeight_erase_agree
        tailWeight pair (Finset.ne_of_mem_erase hpair)
    have hprod1 := Finset.mul_prod_erase mask
      (firstUnitWireWeight tailWeight) hmem
    have hprod0 := Finset.mul_prod_erase mask
      (erasedFirstWireWeight
        (firstUnitWireWeight tailWeight)) hmem
    rw [← hprod1, ← hprod0, hagree]
    simp
  · rw [ite_eq_right hmem]
    have hagree :
        (∏ pair ∈ mask,
          erasedFirstWireWeight
            (firstUnitWireWeight tailWeight) pair) =
          ∏ pair ∈ mask,
            firstUnitWireWeight tailWeight pair := by
      apply Finset.prod_congr rfl
      intro pair hpair
      exact firstUnitWireWeight_erase_agree
        tailWeight pair (by
          intro heq
          exact hmem (heq ▸ hpair))
    rw [hagree]
    simp

/-- The complete selected-first-cup slice equals the smaller
Pfaffian with the first two modes deleted. No coefficient comparison
across distinct mode orders is hidden in this identity. -/
theorem canonicalLocalMatchingIntrinsicCoefficient_firstCupSlice
    {K : Type} [Field K] [CharZero K]
    {m : ℕ}
    (matrix : Matrix
      (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K)
    (hskew : ∀ i j, matrix j i = -matrix i j)
    (tailWeight : Fin m → K) :
    (∑ mask ∈
      (Finset.univ.filter
        (fun mask : Finset (Fin (m + 1)) =>
          (0 : Fin (m + 1)) ∈ mask)),
      (∏ pair ∈ mask.erase 0,
        firstUnitWireWeight tailWeight pair) *
        canonicalLocalMatchingIntrinsicCoefficient
          (skewMatrixEdges matrix) mask) =
      pfaffian (fun i j : Fin (2 * m) =>
        matrix i.succ.succ j.succ.succ +
          canonicalWireMatrix m tailWeight i j) := by
  let weight : Fin (m + 1) → K :=
    firstUnitWireWeight tailWeight
  let erased : Fin (m + 1) → K :=
    erasedFirstWireWeight weight
  let coefficient : Finset (Fin (m + 1)) → K :=
    canonicalLocalMatchingIntrinsicCoefficient
      (skewMatrixEdges matrix)
  have hmain := pfaffian_add_canonicalWire_firstWeight_tail
    matrix hskew weight
  have hsum1 :=
    pfaffian_skewMatrix_add_canonicalWire_eq_intrinsicCoefficientSum
      matrix hskew weight
  have hsum0 :=
    pfaffian_skewMatrix_add_canonicalWire_eq_intrinsicCoefficientSum
      matrix hskew erased
  have hdiff :
      pfaffian (matrix + canonicalWireMatrix (m + 1) weight) -
        pfaffian (matrix + canonicalWireMatrix (m + 1) erased) =
      ∑ mask : Finset (Fin (m + 1)),
        ((∏ pair ∈ mask, weight pair) -
          (∏ pair ∈ mask, erased pair)) *
          coefficient mask := by
    rw [hsum1, hsum0, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro mask _
    ring
  have hslice :
      pfaffian (matrix + canonicalWireMatrix (m + 1) weight) -
        pfaffian (matrix + canonicalWireMatrix (m + 1) erased) =
      ∑ mask ∈
        (Finset.univ.filter
          (fun mask : Finset (Fin (m + 1)) =>
            (0 : Fin (m + 1)) ∈ mask)),
        (∏ pair ∈ mask.erase 0,
          firstUnitWireWeight tailWeight pair) *
          coefficient mask := by
    rw [hdiff]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro mask _
    simp only [weight, erased,
      firstUnitWireWeight_prod_sub_erased]
    split_ifs <;> simp
  have htail :
      (fun pair : Fin m => weight pair.succ) = tailWeight := by
    funext pair
    rfl
  rw [htail] at hmain
  have hw0 : weight 0 = (1 : K) := rfl
  rw [hw0, one_mul] at hmain
  dsimp only [erased] at hslice
  dsimp only [coefficient] at hslice
  rw [hmain] at hslice
  calc
    _ = _ := hslice.symm
    _ = _ := by ring

end SymPlGH.Algorithm.Pfaffian.Gaussian
