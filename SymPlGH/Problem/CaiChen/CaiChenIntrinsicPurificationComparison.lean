module

public import SymPlGH.Problem.CaiChen.CaiChenJointPrimeTableTests

/-!
# Comparisons from intrinsic purification tests

The table-level tests inherited by joint and singleton prime maps
already give row support, row dependence, and magnitude-class
invariance. These facts do not use a particular splitting of the
generated value group.
-/

@[expose] public section

namespace SymPlGH.Problem

variable {d n : ℕ}

/-- A row is nonzero exactly when its purified row is. -/
theorem PrimePurificationTableTests.row_nonzero_iff
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (pure : P.K → ℂ)
    (htests : PrimePurificationTableTests P n f pure)
    (row : Fin n → Fin d) :
    (fun colour => pure (f (Fin.snoc row colour))) ≠ 0 ↔
      (fun colour => f (Fin.snoc row colour)) ≠ 0 := by
  constructor
  · intro hpure hsource
    apply hpure
    funext colour
    exact (htests.zero_iff _).mpr (congrFun hsource colour)
  · intro hsource hpure
    apply hsource
    funext colour
    exact (htests.zero_iff _).mp (congrFun hpure colour)

/-- Two nonzero rows are proportional exactly when their purified rows are. -/
theorem PrimePurificationTableTests.nonzeroRowProportional_iff
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (pure : P.K → ℂ)
    (htests : PrimePurificationTableTests P n f pure)
    (left right : Fin n → Fin d)
    (hleft : (fun colour => f (Fin.snoc left colour)) ≠ 0)
    (hright : (fun colour => f (Fin.snoc right colour)) ≠ 0) :
    NonzeroRowProportional
        (fun colour => f (Fin.snoc left colour))
        (fun colour => f (Fin.snoc right colour)) ↔
      NonzeroRowProportional
        (fun colour => pure (f (Fin.snoc left colour)))
        (fun colour => pure (f (Fin.snoc right colour))) := by
  have hleftPure := (htests.row_nonzero_iff P f pure left).mpr hleft
  have hrightPure := (htests.row_nonzero_iff P f pure right).mpr hright
  rw [nonzeroRowProportional_iff_all_minors_zero
      _ _ hleft hright,
    nonzeroRowProportional_iff_all_minors_zero
      _ _ hleftPure hrightPure]
  exact forall_congr' fun first =>
    forall_congr' fun second =>
      htests.minor_eq_iff left right first second

/-- Equal norms transfer along purification. -/
theorem PrimePurificationTableTests.equalNorm_transfer
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (firstPure secondPure : P.K → ℂ)
    (hfirst : PrimePurificationTableTests P n f firstPure)
    (hsecond : PrimePurificationTableTests P n f secondPure)
    (first second : Fin (n + 1) → Fin d)
    (hnorm : ‖firstPure (f first)‖ =
      ‖firstPure (f second)‖) :
    ‖secondPure (f first)‖ =
      ‖secondPure (f second)‖ := by
  by_cases hfirstZero : f first = 0
  · have hsecondZero : f second = 0 := by
      by_contra hz
      have hsecondPure : firstPure (f second) ≠ 0 := by
        intro hpureZero
        exact hz ((hfirst.zero_iff second).mp hpureZero)
      have hzeroPure : firstPure 0 = 0 := by
        simpa only [hfirstZero] using
          (hfirst.zero_iff first).mpr hfirstZero
      rw [hfirstZero, hzeroPure, norm_zero] at hnorm
      exact (norm_pos_iff.mpr hsecondPure).ne' hnorm.symm
    simp [hfirstZero, hsecondZero]
  · have hsecondNonzero : f second ≠ 0 := by
      intro hz
      have hfirstPure : firstPure (f first) ≠ 0 := by
        intro hpureZero
        exact hfirstZero ((hfirst.zero_iff first).mp hpureZero)
      rw [(hfirst.zero_iff second).mpr hz, norm_zero] at hnorm
      exact (norm_pos_iff.mpr hfirstPure).ne' hnorm
    exact (hsecond.norm_eq_iff_rootRatio first second
      hfirstZero hsecondNonzero).mpr
        ((hfirst.norm_eq_iff_rootRatio first second
          hfirstZero hsecondNonzero).mp hnorm)

end SymPlGH.Problem
