module

public import SymPlGH.Bridge.SchurProfileSignedFactorSize

/-!
# The physical Pfaffian accumulator as a short product history

After each successful adaptive pivot, the new accumulator is the old
accumulator times the selected Schur entry, with the swap sign folded
into that factor. Recording these factors gives a short exact product
representation. The uniform original-minor bound controls every new
factor, and the variable-product theorem then controls the
whole accumulator without a separate Pfaffian-prefix factorization.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Algorithm.Pfaffian

/-- A single bit-size bound for the initial scalar and all later signed
Schur pivot factors. -/
noncomputable def pfaffianHistoryFactorBound
    {d : ℕ} (P : Presentation d)
    {N : ℕ}
    (original : Matrix (Fin (2 * N))
      (Fin (2 * N)) P.K)
    (initial : P.K) : ℕ :=
  P.bitEncoding.size initial +
    (signedSchurPivotSizePolynomial P).eval
      ((presentationNumericMatrixEncoding P).size
        (presentationMatrixRows original))

/-- A successful-pivot state with its fixed-original Schur profile and
an exact list of accumulator factors. -/
structure PfaffianAccumulatorHistory
    {d : ℕ} (P : Presentation d)
    (N k m : ℕ)
    (original : Matrix (Fin (2 * N))
      (Fin (2 * N)) P.K)
    (initial : P.K)
    (current : Matrix (Fin (2 * m))
      (Fin (2 * m)) P.K)
    (accumulator : P.K) where
  profile : PfaffianSchurProfile N k m
    original current
  factors : List P.K
  accumulator_eq : accumulator = factors.prod
  length_le : factors.length ≤ k + 1
  factor_size : ∀ factor ∈ factors,
    P.bitEncoding.size factor ≤
      pfaffianHistoryFactorBound P original initial

/-- The history of the initial accumulator. -/
noncomputable def PfaffianAccumulatorHistory.initial
    {d : ℕ} (P : Presentation d)
    (N : ℕ)
    (original : Matrix (Fin (2 * N))
      (Fin (2 * N)) P.K)
    (initial : P.K) :
    PfaffianAccumulatorHistory P N 0 N
      original initial original initial := by
  refine ⟨PfaffianSchurProfile.initial N original,
    [initial], ?_, ?_, ?_⟩
  · simp
  · simp
  · intro factor hfactor
    have hfactorEq : factor = initial := by
      simpa only [List.mem_singleton] using hfactor
    subst factor
    unfold pfaffianHistoryFactorBound
    omega

/-- One successful physical pivot appends exactly one signed current
Schur entry to the accumulator history. -/
noncomputable def PfaffianAccumulatorHistory.step
    {d : ℕ} (P : Presentation d)
    {N k m : ℕ}
    {original : Matrix (Fin (2 * N))
      (Fin (2 * N)) P.K}
    {initial : P.K}
    {current : Matrix (Fin (2 * (m + 1)))
      (Fin (2 * (m + 1))) P.K}
    {accumulator : P.K}
    (history : PfaffianAccumulatorHistory P N k
      (m + 1) original initial current accumulator)
    (hskew : ∀ i j, current j i = -current i j)
    (pivot : Fin (2 * (m + 1)))
    (hpivot0 : pivot ≠ 0)
    (hpivotNZ : current 0 pivot ≠ 0) :
    let σ := Equiv.swap
      (1 : Fin (2 * (m + 1))) pivot
    let swapped := relabel current σ
    let next : Matrix (Fin (2 * m))
      (Fin (2 * m)) P.K :=
      fun i j => pivotClear swapped
        (tailIndex m i) (tailIndex m j)
    let nextAccumulator :=
      if pivot = 1 then
        accumulator * swapped 0 1
      else -(accumulator * swapped 0 1)
    PfaffianAccumulatorHistory P N (k + 1) m
      original initial next nextAccumulator := by
  let σ := Equiv.swap
    (1 : Fin (2 * (m + 1))) pivot
  let swapped := relabel current σ
  let factor : P.K :=
    if pivot = 1 then current 0 pivot
    else -(current 0 pivot)
  let next : Matrix (Fin (2 * m))
      (Fin (2 * m)) P.K :=
    fun i j => pivotClear swapped
      (tailIndex m i) (tailIndex m j)
  let nextAccumulator : P.K :=
    if pivot = 1 then
      accumulator * swapped 0 1
    else -(accumulator * swapped 0 1)
  have hσzero : σ 0 = 0 := by
    change Equiv.swap
      (1 : Fin (2 * (m + 1))) pivot 0 = 0
    exact Equiv.swap_apply_of_ne_of_ne
      (by simp) hpivot0.symm
  have hσone : σ 1 = pivot := by simp [σ]
  have hentry : swapped 0 1 = current 0 pivot := by
    simp only [swapped, relabel, hσzero, hσone]
  have hfactorSize :
      P.bitEncoding.size factor ≤
        pfaffianHistoryFactorBound P original initial := by
    have h :=
      PfaffianSchurProfile.signed_pivot_size_le_uniformPolynomial
        P history.profile 0 pivot
          (decide (pivot = 1))
    have hfactor : factor =
        (if decide (pivot = 1) then
          current 0 pivot else
            -(current 0 pivot)) := by
      simp [factor]
    rw [hfactor]
    unfold pfaffianHistoryFactorBound
    omega
  have hacc :
      nextAccumulator =
        (history.factors ++ [factor]).prod := by
    rw [List.prod_append]
    simp only [List.prod_singleton]
    rw [← history.accumulator_eq]
    change (if pivot = 1 then
      accumulator * swapped 0 1
      else -(accumulator * swapped 0 1)) =
        accumulator * factor
    rw [hentry]
    by_cases hp1 : pivot = 1
    · simp [factor, hp1]
    · simp [factor, hp1]
  letI : CharZero P.K :=
    Algebra.charZero_of_charZero ℚ P.K
  refine ⟨history.profile.step hskew pivot
      hpivot0 hpivotNZ,
    history.factors ++ [factor], hacc,
    ?_, ?_⟩
  · simp only [List.length_append,
      List.length_singleton]
    have hlen := history.length_le
    omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact history.factor_size x hx
    · have hxeq : x = factor := by
        simpa only [List.mem_singleton] using hx
      subst x
      exact hfactorSize

end SymPlGH.Bridge
