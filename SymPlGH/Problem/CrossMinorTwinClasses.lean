module

public import SymPlGH.Problem.Twin.TwinMeasure

/-!
# Proportional rows from support and two-by-two minors

An entrywise multiplicative specialization need not be a ring map.
Proportional-row classes can instead be compared using entrywise zero
status and the vanishing of cross minors. The zero-row condition is
explicit; the cross minors alone identify a zero row with every row.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open Classical

/-- Rows are proportional exactly when their zero patterns agree and cross minors vanish. -/
theorem rowProportional_iff_zeroAndCrossMinors
    {K : Type} [Field K] {q : ℕ}
    (M : SymmetricInteraction K q) (i j : Fin q) :
    RowProportional M i j ↔
      (∀ k : Fin q, M.table i k = 0 ↔ M.table j k = 0) ∧
      (∀ a b : Fin q,
        M.table i a * M.table j b =
          M.table i b * M.table j a) := by
  constructor
  · rintro ⟨scalar, hscalar, hrow⟩
    constructor
    · intro k
      rw [hrow k]
      simp [hscalar]
    · intro a b
      rw [hrow a, hrow b]
      ring
  · rintro ⟨hzero, hcross⟩
    by_cases hrowZero : ∀ k : Fin q, M.table j k = 0
    · refine ⟨1, one_ne_zero, ?_⟩
      intro k
      rw [(hzero k).mpr (hrowZero k), hrowZero k]
      simp
    · push Not at hrowZero
      obtain ⟨pivot, hpivot⟩ := hrowZero
      have hi : M.table i pivot ≠ 0 := by
        intro hz
        exact hpivot ((hzero pivot).mp hz)
      refine ⟨M.table i pivot / M.table j pivot,
        div_ne_zero hi hpivot, ?_⟩
      intro k
      have hminor := hcross k pivot
      calc
        M.table i k =
            (M.table i k * M.table j pivot) /
              M.table j pivot := by field_simp
        _ = (M.table i pivot * M.table j k) /
              M.table j pivot := by rw [hminor]
        _ = (M.table i pivot / M.table j pivot) *
              M.table j k := by ring

/-- Two matrices with identical zero entries and identical vanishing
cross minors have exactly the same proportional-row relation. -/
theorem rowProportional_iff_of_zeroAndCrossMinors
    {K L : Type} [Field K] [Field L] {q : ℕ}
    (M : SymmetricInteraction K q)
    (N : SymmetricInteraction L q)
    (hzero : ∀ i j, M.table i j = 0 ↔ N.table i j = 0)
    (hcross : ∀ i j a b,
      (M.table i a * M.table j b =
        M.table i b * M.table j a) ↔
      (N.table i a * N.table j b =
        N.table i b * N.table j a))
    (i j : Fin q) :
    RowProportional M i j ↔ RowProportional N i j := by
  rw [rowProportional_iff_zeroAndCrossMinors,
    rowProportional_iff_zeroAndCrossMinors]
  constructor
  · rintro ⟨hz, hc⟩
    constructor
    · intro k
      simpa only [← hzero i k, ← hzero j k] using hz k
    · intro a b
      exact (hcross i j a b).mp (hc a b)
  · rintro ⟨hz, hc⟩
    constructor
    · intro k
      simpa only [hzero i k, hzero j k] using hz k
    · intro a b
      exact (hcross i j a b).mpr (hc a b)

/-- The matrix comparison induces an equivalence of canonical twin
classes, including the all-zero and empty-colour cases. -/
noncomputable def twinClassEquivOfZeroAndCrossMinors
    {K L : Type} [Field K] [Field L] {q : ℕ}
    (M : SymmetricInteraction K q)
    (N : SymmetricInteraction L q)
    (hzero : ∀ i j, M.table i j = 0 ↔ N.table i j = 0)
    (hcross : ∀ i j a b,
      (M.table i a * M.table j b =
        M.table i b * M.table j a) ↔
      (N.table i a * N.table j b =
        N.table i b * N.table j a)) :
    TwinClass M ≃ TwinClass N :=
  Quotient.congr (Equiv.refl (Fin q))
    (rowProportional_iff_of_zeroAndCrossMinors M N hzero hcross)

/-- Twin rows have the same measure. -/
theorem twinMeasure_eq_of_zeroAndCrossMinors
    {K L : Type} [Field K] [Field L] {q : ℕ}
    (M : SymmetricInteraction K q)
    (N : SymmetricInteraction L q)
    (hzero : ∀ i j, M.table i j = 0 ↔ N.table i j = 0)
    (hcross : ∀ i j a b,
      (M.table i a * M.table j b =
        M.table i b * M.table j a) ↔
      (N.table i a * N.table j b =
        N.table i b * N.table j a)) :
    twinMeasure M = twinMeasure N := by
  have hclasses : Fintype.card (TwinClass M) =
      Fintype.card (TwinClass N) :=
    Fintype.card_congr
      (twinClassEquivOfZeroAndCrossMinors M N hzero hcross)
  simp [twinMeasure, hclasses]

/-- The same invariance when the target interaction is given separately
and its entries are identified through a field embedding. -/
theorem twinMeasure_eq_of_embeddingTable
    {K L : Type} [Field K] [Field L] {q : ℕ}
    (M : SymmetricInteraction K q)
    (N : SymmetricInteraction L q)
    (f : K →+* L)
    (htable : ∀ i j, f (M.table i j) = N.table i j) :
    twinMeasure M = twinMeasure N := by
  apply twinMeasure_eq_of_zeroAndCrossMinors
  · intro i j
    rw [← htable i j]
    constructor
    · intro hz
      simp [hz]
    · intro hz
      apply f.injective
      simpa using hz
  · intro i j a b
    rw [← htable i a, ← htable j b,
      ← htable i b, ← htable j a]
    constructor
    · intro h
      simpa only [map_mul] using congrArg f h
    · intro h
      apply f.injective
      simpa only [map_mul] using h

end SymPlGH.GHStatement
