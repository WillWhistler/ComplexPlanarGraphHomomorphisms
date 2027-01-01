module

public import SymPlGH.Algorithm.Pfaffian.GaussianColorSupport
public import SymPlGH.Algorithm.Pfaffian.BlockExpansion

/-!
# Pfaffian of canonical ordered wire cups

In the mode order `(left₀,right₀,left₁,right₁,...)`, each structural
wire cup contributes a single oriented two-mode block. The resulting
skew matrix has Pfaffian equal to the product of those wire weights.
This identifies the extra `Pf(E)` factor for this canonical order and
makes the orientation phase explicit; a different global mode order
requires the sign of its permutation.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian.Gaussian

open SymPlGH.Algorithm.Pfaffian
open scoped Classical

/-- The consecutive pair containing a mode identifier. -/
def canonicalPairIndex {m : ℕ}
    (mode : Fin (2 * m)) : Fin m :=
  ⟨mode.val / 2, by omega⟩

/-- A direct sum of oriented two-mode wire cups. -/
def canonicalWireMatrix
    {K : Type} [Field K] (m : ℕ)
    (weight : Fin m → K) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  fun i j =>
    if canonicalPairIndex i = canonicalPairIndex j then
      if i.val % 2 = 0 ∧ j.val % 2 = 1 then
        weight (canonicalPairIndex i)
      else if i.val % 2 = 1 ∧ j.val % 2 = 0 then
        -weight (canonicalPairIndex j)
      else 0
    else 0

/-- The canonical wire matrix is skew-symmetric. -/
theorem canonicalWireMatrix_skew
    {K : Type} [Field K] (m : ℕ)
    (weight : Fin m → K)
    (i j : Fin (2 * m)) :
    canonicalWireMatrix m weight j i =
      -canonicalWireMatrix m weight i j := by
  dsimp only [canonicalWireMatrix]
  by_cases hpair : canonicalPairIndex i = canonicalPairIndex j
  · have hpair' : canonicalPairIndex j = canonicalPairIndex i :=
      hpair.symm
    rw [ite_eq_left hpair', ite_eq_left hpair]
    by_cases hi0 : i.val % 2 = 0
    · by_cases hj0 : j.val % 2 = 0
      · simp [hi0, hj0]
      · have hj1 : j.val % 2 = 1 := by omega
        simp [hi0, hj1, hpair]
    · have hi1 : i.val % 2 = 1 := by omega
      by_cases hj0 : j.val % 2 = 0
      · simp [hi1, hj0]
      · have hj1 : j.val % 2 = 1 := by omega
        simp [hi1, hj1]
  · have hpair' : canonicalPairIndex j ≠ canonicalPairIndex i :=
      fun h => hpair h.symm
    rw [ite_eq_right hpair', ite_eq_right hpair]
    simp

/-- Shifting a mode by two raises its canonical pair index by one. -/
theorem canonicalPairIndex_succ_succ
    {m : ℕ} (i : Fin (2 * m)) :
    canonicalPairIndex (m := m + 1) i.succ.succ =
      (canonicalPairIndex i).succ := by
  apply Fin.ext
  simp [canonicalPairIndex]
  omega

/-- Removing the first pair of modes from the canonical wire matrix gives the canonical wire matrix
    of the remaining weights. -/
theorem canonicalWireMatrix_tail
    {K : Type} [Field K] (m : ℕ)
    (weight : Fin (m + 1) → K) :
    (fun i j : Fin (2 * m) =>
      canonicalWireMatrix (m + 1) weight
        i.succ.succ j.succ.succ) =
      canonicalWireMatrix m (fun i => weight i.succ) := by
  funext i j
  simp only [canonicalWireMatrix,
    canonicalPairIndex_succ_succ,
    Fin.succ_inj]
  have hi : (i.succ.succ : Fin (2 * (m + 1))).val % 2 =
      i.val % 2 := by
    simp [Fin.val_succ]
    omega
  have hj : (j.succ.succ : Fin (2 * (m + 1))).val % 2 =
      j.val % 2 := by
    simp [Fin.val_succ]
    omega
  rw [hi, hj]

/-- The `(0, 1)` entry of the canonical wire matrix is the first weight. -/
theorem canonicalWireMatrix_zero_one
    {K : Type} [Field K] (m : ℕ)
    (weight : Fin (m + 1) → K) :
    canonicalWireMatrix (m + 1) weight 0 1 =
      weight 0 := by
  have hzeroIndex : canonicalPairIndex
      (0 : Fin (2 * (m + 1))) = 0 := by
    apply Fin.ext
    simp [canonicalPairIndex]
  have honeIndex : canonicalPairIndex
      (1 : Fin (2 * (m + 1))) = 0 := by
    apply Fin.ext
    change (1 % (2 * (m + 1))) / 2 = 0
    rw [Nat.mod_eq_of_lt (show 1 < 2 * (m + 1) by omega)]
  simp [canonicalWireMatrix, hzeroIndex,
    honeIndex]

/-- The first row of the canonical wire matrix vanishes outside column `1`. -/
theorem canonicalWireMatrix_firstRow_zero
    {K : Type} [Field K] (m : ℕ)
    (weight : Fin (m + 1) → K)
    (j : Fin (2 * (m + 1))) (hj : j ≠ 1) :
    canonicalWireMatrix (m + 1) weight 0 j = 0 := by
  by_cases hpair : canonicalPairIndex j = 0
  · have hjlt : j.val < 2 := by
      have h := congrArg Fin.val hpair
      simp [canonicalPairIndex] at h
      omega
    have hjzero : j = 0 := by
      apply Fin.ext
      have hone : (1 : Fin (2 * (m + 1))).val = 1 := by
        change 1 % (2 * (m + 1)) = 1
        exact Nat.mod_eq_of_lt (by omega)
      have hjval : j.val ≠ 1 := by
        intro h
        apply hj
        apply Fin.ext
        simpa only [hone] using h
      simp only [Fin.val_zero]
      omega
    subst j
    simp [canonicalWireMatrix]
  · have hpair' : canonicalPairIndex (m := m + 1)
        (0 : Fin (2 * (m + 1))) ≠
          canonicalPairIndex j := by
      have hzeroIndex : canonicalPairIndex
          (0 : Fin (2 * (m + 1))) = 0 := by
        apply Fin.ext
        simp [canonicalPairIndex]
      rw [hzeroIndex]
      exact Ne.symm hpair
    simp [canonicalWireMatrix, hpair']

/-- In canonical paired order the Pfaffian of the structural cup
matrix is exactly the product of its oriented edge weights. -/
theorem pfaffian_canonicalWireMatrix
    {K : Type} [Field K] [CharZero K]
    (m : ℕ) (weight : Fin m → K) :
    pfaffian (canonicalWireMatrix m weight) =
      ∏ pair : Fin m, weight pair := by
  induction m with
  | zero =>
      simp [pfaffian, canonicalWireMatrix]
  | succ m ih =>
      rw [pfaffian_isolated
        (canonicalWireMatrix (m + 1) weight)
        (canonicalWireMatrix_skew (m + 1) weight)
        (canonicalWireMatrix_firstRow_zero m weight),
        canonicalWireMatrix_zero_one,
        canonicalWireMatrix_tail,
        ih]
      simp [Fin.prod_univ_succ]

/-- Canonically oriented unit cups have unit Pfaffian. -/
@[simp] theorem pfaffian_canonicalUnitWireMatrix
    {K : Type} [Field K] [CharZero K]
    (m : ℕ) :
    pfaffian (canonicalWireMatrix m
      (fun _ => (1 : K))) = 1 := by
  simp [pfaffian_canonicalWireMatrix]

end SymPlGH.Algorithm.Pfaffian.Gaussian
