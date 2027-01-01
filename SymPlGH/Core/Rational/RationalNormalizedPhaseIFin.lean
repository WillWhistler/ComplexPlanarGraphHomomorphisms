module

public import SymPlGH.Core.Rational.RationalNormalizedPhaseIMatrix
public import SymPlGH.Core.Rational.RationalNormalizedSupportThreshold

/-!
# Fin-indexed phase-I matrix

Finite equivalences transport the explicit phase-I matrix to the
`Fin` indices used by the source-word, basic-optimum and
selected-minor theorems.
-/

@[expose] public section

namespace SymPlGH.Core

open Matrix
open scoped Classical BigOperators

/-- A numbering of the rows of the phase-I system. -/
noncomputable def rationalPhaseIRowEquivFin
    (m : ℕ) :
    RationalPhaseIRow m ≃
      Fin (Fintype.card (RationalPhaseIRow m)) :=
  Fintype.equivFin _

/-- A numbering of the columns of the phase-I system. -/
noncomputable def rationalPhaseIColumnEquivFin
    (m n : ℕ) :
    RationalPhaseIColumn m n ≃
      Fin (Fintype.card (RationalPhaseIColumn m n)) :=
  Fintype.equivFin _

/-- The phase-I matrix reindexed to finite ordinals. -/
noncomputable def rationalPhaseIFinMatrix
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (M : ℚ) :
    Matrix
      (Fin (Fintype.card (RationalPhaseIRow m)))
      (Fin (Fintype.card (RationalPhaseIColumn m n))) ℚ :=
  Matrix.reindex
    (rationalPhaseIRowEquivFin m)
    (rationalPhaseIColumnEquivFin m n)
    (rationalPhaseIMatrix A M)

/-- The right-hand side of the phase-I system, indexed by numbered rows. -/
noncomputable def rationalPhaseIFinRHS
    {m : ℕ} (b : Fin m → ℚ) :
    Fin (Fintype.card (RationalPhaseIRow m)) → ℚ :=
  rationalPhaseIRHS b ∘
    (rationalPhaseIRowEquivFin m).symm

/-- The coordinates of a phase-I point, indexed by numbered columns. -/
noncomputable def rationalPhaseIFinCoordinates
    {m n : ℕ} (p : RationalPhaseIPoint m n) :
    Fin (Fintype.card (RationalPhaseIColumn m n)) → ℚ :=
  rationalPhaseICoordinates p ∘
    (rationalPhaseIColumnEquivFin m n).symm

/-- The cost vector of the phase-I system, indexed by numbered columns. -/
noncomputable def rationalPhaseIFinCost
    (m n : ℕ) :
    Fin (Fintype.card (RationalPhaseIColumn m n)) → ℚ :=
  rationalPhaseICostCoefficients ∘
    (rationalPhaseIColumnEquivFin m n).symm

/-- The number of the unit row of the phase-I system. -/
noncomputable def rationalPhaseIFinUnitRow
    (m : ℕ) :
    Fin (Fintype.card (RationalPhaseIRow m)) :=
  rationalPhaseIRowEquivFin m (.inr (.inr ()))

/-- The unit row of the phase I matrix is all ones. -/
theorem rationalPhaseIFinMatrix_unitRow
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (M : ℚ)
    (j : Fin (Fintype.card (RationalPhaseIColumn m n))) :
    rationalPhaseIFinMatrix A M
      (rationalPhaseIFinUnitRow m) j = 1 := by
  simp [rationalPhaseIFinMatrix,
    rationalPhaseIFinUnitRow, Matrix.reindex_apply,
    rationalPhaseIMatrix_unitRow]

/-- The unit row of the phase I right-hand side is one. -/
theorem rationalPhaseIFinRHS_unitRow
    {m : ℕ} (b : Fin m → ℚ) :
    rationalPhaseIFinRHS b
      (rationalPhaseIFinUnitRow m) = 1 := by
  simp [rationalPhaseIFinRHS,
    rationalPhaseIFinUnitRow,
    rationalPhaseIRHS_unitRow]

/-- Matrix-vector multiplication commutes with finite reindexing of
the phase-I rows and columns. -/
theorem rationalPhaseIFinMatrix_mulVec
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (M : ℚ) (p : RationalPhaseIPoint m n) :
    rationalPhaseIFinMatrix A M *ᵥ
      rationalPhaseIFinCoordinates p =
        (rationalPhaseIMatrix A M *ᵥ
          rationalPhaseICoordinates p) ∘
            (rationalPhaseIRowEquivFin m).symm := by
  let eR := rationalPhaseIRowEquivFin m
  let eC := rationalPhaseIColumnEquivFin m n
  have h :=
    Matrix.submatrix_mulVec_equiv
      (rationalPhaseIMatrix A M)
      (rationalPhaseIFinCoordinates p)
      eR.symm eC.symm
  change (rationalPhaseIMatrix A M).submatrix
      eR.symm eC.symm *ᵥ
      (rationalPhaseICoordinates p ∘ eC.symm) =
        (rationalPhaseIMatrix A M *ᵥ
          rationalPhaseICoordinates p) ∘ eR.symm
  funext i
  have hi := congrFun h i
  dsimp [eC] at hi ⊢
  simpa [rationalPhaseIFinCoordinates,
    Function.comp_def] using hi

/-- Decode a finite vector back into the four phase-I variable
blocks. -/
noncomputable def rationalPhaseIPointOfFin
    {m n : ℕ}
    (v : Fin (Fintype.card (RationalPhaseIColumn m n)) → ℚ) :
    RationalPhaseIPoint m n := {
  base := fun j =>
    v (rationalPhaseIColumnEquivFin m n (.inl j))
  positive := fun row =>
    v (rationalPhaseIColumnEquivFin m n (.inr (.inl row)))
  negative := fun row =>
    v (rationalPhaseIColumnEquivFin m n
      (.inr (.inr (.inl row))))
  spare :=
    v (rationalPhaseIColumnEquivFin m n
      (.inr (.inr (.inr ()))))
}

/-- The coordinates of the point of a vector are the vector. -/
theorem rationalPhaseIFinCoordinates_pointOfFin
    {m n : ℕ}
    (v : Fin (Fintype.card (RationalPhaseIColumn m n)) → ℚ) :
    rationalPhaseIFinCoordinates
      (rationalPhaseIPointOfFin v) = v := by
  funext i
  let c := (rationalPhaseIColumnEquivFin m n).symm i
  have hc : rationalPhaseIColumnEquivFin m n c = i :=
    Equiv.apply_symm_apply _ i
  change rationalPhaseICoordinates
    (rationalPhaseIPointOfFin v) c = v i
  cases hcCase : c with
  | inl j =>
      have hci :
          rationalPhaseIColumnEquivFin m n (.inl j) = i := by
        simpa only [hcCase] using hc
      simpa [rationalPhaseICoordinates,
        rationalPhaseIPointOfFin] using congrArg v hci
  | inr rest =>
      cases hrCase : rest with
      | inl row =>
          have hci :
              rationalPhaseIColumnEquivFin m n
                (.inr (.inl row)) = i := by
            simpa only [hcCase, hrCase] using hc
          simpa [rationalPhaseICoordinates,
            rationalPhaseIPointOfFin] using congrArg v hci
      | inr rest =>
          cases hsCase : rest with
          | inl row =>
              have hci :
                  rationalPhaseIColumnEquivFin m n
                    (.inr (.inr (.inl row))) = i := by
                simpa only [hcCase, hrCase, hsCase] using hc
              simpa [rationalPhaseICoordinates,
                rationalPhaseIPointOfFin] using congrArg v hci
          | inr u =>
              have hci :
                  rationalPhaseIColumnEquivFin m n
                    (.inr (.inr (.inr ()))) = i := by
                simpa only [hcCase, hrCase, hsCase] using hc
              simpa [rationalPhaseICoordinates,
                rationalPhaseIPointOfFin] using congrArg v hci

/-- A structured phase-I point is feasible exactly when its
reindexed finite vector is nonnegative and solves the finite matrix
equation. -/
theorem rationalPhaseIFinMatrix_feasible_iff
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (M : ℚ)
    (p : RationalPhaseIPoint m n) :
    rationalPhaseIFeasible A b M p ↔
      (∀ j, 0 ≤ rationalPhaseIFinCoordinates p j) ∧
      rationalPhaseIFinMatrix A M *ᵥ
        rationalPhaseIFinCoordinates p =
          rationalPhaseIFinRHS b := by
  rw [rationalPhaseIMatrix_feasible_iff]
  constructor
  · rintro ⟨hnonneg, hsolve⟩
    refine ⟨fun j => hnonneg
      ((rationalPhaseIColumnEquivFin m n).symm j), ?_⟩
    rw [rationalPhaseIFinMatrix_mulVec, hsolve]
    rfl
  · rintro ⟨hnonneg, hsolve⟩
    refine ⟨?_, ?_⟩
    · intro col
      have h := hnonneg
        (rationalPhaseIColumnEquivFin m n col)
      simpa [rationalPhaseIFinCoordinates] using h
    · funext row
      have h := congrFun hsolve
        (rationalPhaseIRowEquivFin m row)
      rw [rationalPhaseIFinMatrix_mulVec] at h
      simpa [rationalPhaseIFinRHS] using h

/-- Reindexing preserves the exact linear phase-I cost. -/
theorem rationalPhaseIFinCost_as_sum
    {m n : ℕ} (p : RationalPhaseIPoint m n) :
    (∑ j : Fin (Fintype.card (RationalPhaseIColumn m n)),
      rationalPhaseIFinCost m n j *
        rationalPhaseIFinCoordinates p j) =
      rationalPhaseICost p := by
  calc
    _ = ∑ col : RationalPhaseIColumn m n,
        rationalPhaseICostCoefficients col *
          rationalPhaseICoordinates p col := by
      apply Fintype.sum_equiv
        (rationalPhaseIColumnEquivFin m n).symm
      intro j
      simp [rationalPhaseIFinCost,
        rationalPhaseIFinCoordinates]
    _ = rationalPhaseICost p :=
      rationalPhaseICost_as_sum p

/-- A vector gives a feasible phase I point exactly when it is nonnegative and satisfies the matrix
    equation. -/
theorem rationalPhaseIFinMatrix_pointOfFin_feasible_iff
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (M : ℚ)
    (v : Fin (Fintype.card (RationalPhaseIColumn m n)) → ℚ) :
    rationalPhaseIFeasible A b M
      (rationalPhaseIPointOfFin v) ↔
      (∀ j, 0 ≤ v j) ∧
        rationalPhaseIFinMatrix A M *ᵥ v =
          rationalPhaseIFinRHS b := by
  simpa only [rationalPhaseIFinCoordinates_pointOfFin]
    using rationalPhaseIFinMatrix_feasible_iff
      A b M (rationalPhaseIPointOfFin v)

/-- The phase I cost vector dotted with `v` is the phase I cost of the point with coordinates `v`. -/
theorem rationalPhaseIFinCost_pointOfFin
    {m n : ℕ}
    (v : Fin (Fintype.card (RationalPhaseIColumn m n)) → ℚ) :
    (∑ j : Fin (Fintype.card (RationalPhaseIColumn m n)),
      rationalPhaseIFinCost m n j * v j) =
        rationalPhaseICost (rationalPhaseIPointOfFin v) := by
  simpa only [rationalPhaseIFinCoordinates_pointOfFin]
    using rationalPhaseIFinCost_as_sum
      (rationalPhaseIPointOfFin v)

/-- The concrete phase-I finite matrix has a rational basic
minimum-cost point whenever there is at least one base variable. -/
theorem rationalPhaseIFin_exists_minCost_basicPoint
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (hn : 0 < n) :
    ∃ y : Fin (Fintype.card (RationalPhaseIColumn m n)) → ℚ,
      (∀ j, 0 ≤ y j) ∧
      rationalPhaseIFinMatrix A
        (rationalPhaseIMagnifier A b) *ᵥ y =
        rationalPhaseIFinRHS b ∧
      LinearIndepOn ℚ
        (fun j : Fin (Fintype.card
          (RationalPhaseIColumn m n)) =>
          fun r : Fin (Fintype.card
            (RationalPhaseIRow m)) =>
            rationalPhaseIFinMatrix A
              (rationalPhaseIMagnifier A b) r j)
        (rationalPositiveSupport y) ∧
      ∀ x : Fin (Fintype.card
          (RationalPhaseIColumn m n)) → ℚ,
        (∀ j, 0 ≤ x j) →
        rationalPhaseIFinMatrix A
          (rationalPhaseIMagnifier A b) *ᵥ x =
          rationalPhaseIFinRHS b →
        (∑ j, rationalPhaseIFinCost m n j * y j) ≤
          ∑ j, rationalPhaseIFinCost m n j * x j := by
  obtain ⟨p, hp⟩ := rationalPhaseI_nonempty A b hn
  have hne :
      ∃ x : Fin (Fintype.card
          (RationalPhaseIColumn m n)) → ℚ,
        (∀ j, 0 ≤ x j) ∧
        rationalPhaseIFinMatrix A
          (rationalPhaseIMagnifier A b) *ᵥ x =
          rationalPhaseIFinRHS b := by
    exact ⟨rationalPhaseIFinCoordinates p,
      (rationalPhaseIFinMatrix_feasible_iff
        A b (rationalPhaseIMagnifier A b) p).mp hp⟩
  exact rationalNormalized_exists_minCost_basicPoint
    (rationalPhaseIFinMatrix A
      (rationalPhaseIMagnifier A b))
    (rationalPhaseIFinRHS b)
    (rationalPhaseIFinUnitRow m)
    (rationalPhaseIFinCost m n)
    (rationalPhaseIFinMatrix_unitRow A
      (rationalPhaseIMagnifier A b))
    hne

/-- If the original normalized system is infeasible, its phase-I
basic minimum has strictly positive violation cost. -/
theorem rationalPhaseIFin_minCost_positive_of_infeasible
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (hn : 0 < n)
    (hinfeasible : ¬ ∃ x : Fin n → ℚ,
      (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b ∧
        (∑ j : Fin n, x j) = 1) :
    ∃ y : Fin (Fintype.card (RationalPhaseIColumn m n)) → ℚ,
      (∀ j, 0 ≤ y j) ∧
      rationalPhaseIFinMatrix A
        (rationalPhaseIMagnifier A b) *ᵥ y =
        rationalPhaseIFinRHS b ∧
      LinearIndepOn ℚ
        (fun j : Fin (Fintype.card
          (RationalPhaseIColumn m n)) =>
          fun r : Fin (Fintype.card
            (RationalPhaseIRow m)) =>
            rationalPhaseIFinMatrix A
              (rationalPhaseIMagnifier A b) r j)
        (rationalPositiveSupport y) ∧
      0 < ∑ j, rationalPhaseIFinCost m n j * y j ∧
      ∀ x : Fin (Fintype.card
          (RationalPhaseIColumn m n)) → ℚ,
        (∀ j, 0 ≤ x j) →
        rationalPhaseIFinMatrix A
          (rationalPhaseIMagnifier A b) *ᵥ x =
          rationalPhaseIFinRHS b →
        (∑ j, rationalPhaseIFinCost m n j * y j) ≤
          ∑ j, rationalPhaseIFinCost m n j * x j := by
  obtain ⟨y, hy, hsolve, hind, hmin⟩ :=
    rationalPhaseIFin_exists_minCost_basicPoint
      A b hn
  have hp :
      rationalPhaseIFeasible A b
        (rationalPhaseIMagnifier A b)
        (rationalPhaseIPointOfFin y) :=
    (rationalPhaseIFinMatrix_pointOfFin_feasible_iff
      A b (rationalPhaseIMagnifier A b) y).mpr
        ⟨hy, hsolve⟩
  have hnonneg :
      0 ≤ ∑ j, rationalPhaseIFinCost m n j * y j := by
    rw [rationalPhaseIFinCost_pointOfFin]
    exact rationalPhaseICost_nonneg _
      hp.2.1 hp.2.2.1
  have hne :
      (∑ j, rationalPhaseIFinCost m n j * y j) ≠ 0 := by
    intro hz
    have hz' : rationalPhaseICost
        (rationalPhaseIPointOfFin y) = 0 := by
      simpa only [rationalPhaseIFinCost_pointOfFin] using hz
    exact hinfeasible
      ((rationalPhaseI_zeroCost_iff_normalized
        A b (rationalPhaseIMagnifier A b)).mp
          ⟨rationalPhaseIPointOfFin y, hp, hz'⟩)
  exact ⟨y, hy, hsolve, hind,
    hnonneg.lt_of_ne hne.symm, hmin⟩

/-- The phase I cost coefficients are zero or one. -/
theorem rationalPhaseIFinCost_zero_or_one
    (m n : ℕ)
    (j : Fin (Fintype.card (RationalPhaseIColumn m n))) :
    rationalPhaseIFinCost m n j = 0 ∨
      rationalPhaseIFinCost m n j = 1 := by
  cases hcol : (rationalPhaseIColumnEquivFin m n).symm j with
  | inl x =>
      left
      simp [rationalPhaseIFinCost,
        rationalPhaseICostCoefficients, hcol]
  | inr rest =>
      cases rest with
      | inl row =>
          right
          simp [rationalPhaseIFinCost,
            rationalPhaseICostCoefficients, hcol]
      | inr rest =>
          cases rest with
          | inl row =>
              right
              simp [rationalPhaseIFinCost,
                rationalPhaseICostCoefficients, hcol]
          | inr u =>
              left
              simp [rationalPhaseIFinCost,
                rationalPhaseICostCoefficients, hcol]

/-- The phase I cost coefficients are nonnegative. -/
theorem rationalPhaseIFinCost_nonneg
    (m n : ℕ)
    (j : Fin (Fintype.card (RationalPhaseIColumn m n))) :
    0 ≤ rationalPhaseIFinCost m n j := by
  rcases rationalPhaseIFinCost_zero_or_one m n j with h | h
  · simp [h]
  · simp [h]

/-- Infeasibility forces the phase-I minimum cost above the
selected-minor source gap of its complete finite matrix. -/
theorem rationalPhaseIFin_minCost_sourceGap
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (hn : 0 < n)
    (hinfeasible : ¬ ∃ x : Fin n → ℚ,
      (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b ∧
        (∑ j : Fin n, x j) = 1) :
    ∃ y : Fin (Fintype.card (RationalPhaseIColumn m n)) → ℚ,
      (∀ j, 0 ≤ y j) ∧
      rationalPhaseIFinMatrix A
        (rationalPhaseIMagnifier A b) *ᵥ y =
        rationalPhaseIFinRHS b ∧
      rationalNormalizedSourceGap
        (rationalPhaseIFinMatrix A
          (rationalPhaseIMagnifier A b))
        (rationalPhaseIFinRHS b) ≤
        ∑ j, rationalPhaseIFinCost m n j * y j ∧
      ∀ x : Fin (Fintype.card
          (RationalPhaseIColumn m n)) → ℚ,
        (∀ j, 0 ≤ x j) →
        rationalPhaseIFinMatrix A
          (rationalPhaseIMagnifier A b) *ᵥ x =
          rationalPhaseIFinRHS b →
        (∑ j, rationalPhaseIFinCost m n j * y j) ≤
          ∑ j, rationalPhaseIFinCost m n j * x j := by
  obtain ⟨y, hy, hsolve, hind, hcost, hmin⟩ :=
    rationalPhaseIFin_minCost_positive_of_infeasible
      A b hn hinfeasible
  have hterms :
      ∀ j : Fin (Fintype.card (RationalPhaseIColumn m n)),
        0 ≤ rationalPhaseIFinCost m n j * y j :=
    fun j => mul_nonneg
      (rationalPhaseIFinCost_nonneg m n j) (hy j)
  obtain ⟨chosen, _, hchosenTerm⟩ :=
    (Finset.sum_pos_iff_of_nonneg
      (fun j _ => hterms j)).mp hcost
  have hcoeffOne :
      rationalPhaseIFinCost m n chosen = 1 := by
    rcases rationalPhaseIFinCost_zero_or_one m n chosen with hz | ho
    · simp [hz] at hchosenTerm
    · exact ho
  have hchosen : 0 < y chosen := by
    simpa only [hcoeffOne, one_mul] using hchosenTerm
  have hgap :=
    rationalNormalized_basicPoint_positiveCoordinate_lower_bound
      (rationalPhaseIFinMatrix A
        (rationalPhaseIMagnifier A b))
      (rationalPhaseIFinRHS b) y hy hsolve hind
      chosen hchosen
  have hsingle :
      y chosen ≤
        ∑ j, rationalPhaseIFinCost m n j * y j := by
    have h := Finset.single_le_sum
      (s := (Finset.univ :
        Finset (Fin (Fintype.card
          (RationalPhaseIColumn m n)))))
      (f := fun j => rationalPhaseIFinCost m n j * y j)
      (fun j _ => hterms j) (Finset.mem_univ chosen)
    simpa only [hcoeffOne, one_mul] using h
  exact ⟨y, hy, hsolve, hgap.trans hsingle, hmin⟩

private theorem phaseSourceGap_le_one
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    rationalNormalizedSourceGap A b ≤ 1 := by
  unfold rationalNormalizedSourceGap
  have hpow : (1 : ℚ) ≤
      (2 ^ (8 *
        ((listBitEncoding
          (listBitEncoding ratBitEncoding)).size
            (List.ofFn fun row : Fin m =>
              List.ofFn (rationalAugmentedMatrix A b row)) + 1) ^ 2) : ℕ) := by
    exact_mod_cast Nat.one_le_pow _ _ (by omega : 1 ≤ 2)
  apply (div_le_iff₀ (by positivity)).mpr
  simpa using hpow

/-- For an infeasible normalized rational system with at least one
variable, the relaxation at the phase-I augmented-source gap is
empty. This is an exact quantitative theorem; bounding the phase
source word by the original source word is separate. -/
theorem rationalNormalized_noRelaxationAtPhaseSourceGap
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) (hn : 0 < n)
    (hinfeasible : ¬ ∃ x : Fin n → ℚ,
      (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b ∧
        (∑ j : Fin n, x j) = 1)
    (y : Fin n → ℚ) :
    ¬ normalizedEqualityRelaxed A b
      (rationalNormalizedSourceGap
        (rationalPhaseIFinMatrix A
          (rationalPhaseIMagnifier A b))
        (rationalPhaseIFinRHS b)) y := by
  let C := rationalPhaseIFinMatrix A
    (rationalPhaseIMagnifier A b)
  let d := rationalPhaseIFinRHS b
  let δ := rationalNormalizedSourceGap C d
  have hδpos : 0 < δ :=
    rationalNormalizedSourceGap_pos C d
  have hδone : δ ≤ 1 :=
    phaseSourceGap_le_one C d
  intro hrelaxed
  obtain ⟨minimizer, hminNonneg, hminSolve, hgap, hmin⟩ :=
    rationalPhaseIFin_minCost_sourceGap
      A b hn hinfeasible
  obtain ⟨p, hp, hcost⟩ :=
    rationalPhaseI_of_relaxed
      A b δ y hδpos.le hδone hrelaxed
  obtain ⟨hpNonneg, hpSolve⟩ :=
    (rationalPhaseIFinMatrix_feasible_iff
      A b (rationalPhaseIMagnifier A b) p).mp hp
  have hminCost :=
    hmin (rationalPhaseIFinCoordinates p)
      hpNonneg hpSolve
  rw [rationalPhaseIFinCost_as_sum] at hminCost
  linarith

/-- A positive relaxation threshold for every finite column count.
The empty-column case uses the direct unit-mass contradiction. -/
noncomputable def rationalNormalizedPhaseSourceGap
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) : ℚ :=
  if n = 0 then 1
  else
    rationalNormalizedSourceGap
      (rationalPhaseIFinMatrix A
        (rationalPhaseIMagnifier A b))
      (rationalPhaseIFinRHS b)

/-- The phase source gap is positive. -/
theorem rationalNormalizedPhaseSourceGap_pos
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    0 < rationalNormalizedPhaseSourceGap A b := by
  by_cases hn : n = 0
  · simp [rationalNormalizedPhaseSourceGap, hn]
  · simp only [rationalNormalizedPhaseSourceGap, hn, ite_false]
    exact rationalNormalizedSourceGap_pos _ _

/-- Infeasibility excludes every point in the relaxation at the
positive phase-I source threshold, including the no-variable case. -/
theorem rationalNormalized_noRelaxationAtSourceGap
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (hinfeasible : ¬ ∃ x : Fin n → ℚ,
      (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b ∧
        (∑ j : Fin n, x j) = 1)
    (y : Fin n → ℚ) :
    ¬ normalizedEqualityRelaxed A b
      (rationalNormalizedPhaseSourceGap A b) y := by
  by_cases hn : n = 0
  · subst n
    simpa only [rationalNormalizedPhaseSourceGap, ite_true]
      using normalizedEqualityRelaxed_noCoordinates A b 1 y
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    simpa only [rationalNormalizedPhaseSourceGap,
      hn, ite_false] using
        rationalNormalized_noRelaxationAtPhaseSourceGap
          A b hnpos hinfeasible y

end SymPlGH.Core
