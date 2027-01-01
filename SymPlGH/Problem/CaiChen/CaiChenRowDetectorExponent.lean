module

public import SymPlGH.Problem.CaiChen.CaiChenProgressionPowerSum
public import SymPlGH.Problem.CaiChen.CaiChenRowDetectorConstruction

/-!
# A common exponent for dependent-row detector sums

A fixed exact number-field presentation supplies an exponent killing
all roots of unity. Doubling it ensures both powers in the detector
candidate are positive. Character independence then chooses one
exponent on a prescribed progression for finitely many nonempty
dependent-row sums, without a Skolem–Mahler–Lech input.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open scoped Classical

/-- A phase order at least two that kills all roots of unity in the
presentation field. -/
noncomputable def rowDetectorPhaseOrder {d : ℕ}
    (P : Statement.Presentation d) : ℕ :=
  2 * rootExponentOfPresentation P

/-- The row detector phase order is at least two. -/
theorem rowDetectorPhaseOrder_ge_two {d : ℕ}
    (P : Statement.Presentation d) :
    2 ≤ rowDetectorPhaseOrder P := by
  unfold rowDetectorPhaseOrder
  have hpositive := rootExponentOfPresentation_pos P
  omega

/-- The common phase order of the row detectors is positive. -/
theorem rowDetectorPhaseOrder_pos {d : ℕ}
    (P : Statement.Presentation d) :
    0 < rowDetectorPhaseOrder P := by
  have h := rowDetectorPhaseOrder_ge_two P
  omega

/-- The chosen root raised to the phase order is one. -/
theorem root_pow_rowDetectorPhaseOrder {d : ℕ}
    (P : Statement.Presentation d)
    (z : P.K)
    (hz : ∃ order : ℕ, 0 < order ∧ z ^ order = 1) :
    z ^ rowDetectorPhaseOrder P = 1 := by
  rw [rowDetectorPhaseOrder,
    show 2 * rootExponentOfPresentation P =
      rootExponentOfPresentation P * 2 by omega,
    pow_mul, root_pow_rootExponentOfPresentation P z hz,
    one_pow]

/-- The first and second powers in the candidate are positive on
every progression `1 + step * t`. -/
theorem rowDetectorCandidate_powers_pos {d : ℕ}
    (P : Statement.Presentation d)
    (step t : ℕ) :
    0 < (rowDetectorPhaseOrder P - 1) * (1 + step * t) ∧
      0 < 1 + step * t := by
  have hphase := rowDetectorPhaseOrder_ge_two P
  have hfirst : 0 < rowDetectorPhaseOrder P - 1 := by omega
  have hsecond : 0 < 1 + step * t := by omega
  exact ⟨Nat.mul_pos hfirst hsecond, hsecond⟩

/-- For every finite family of nonempty nonzero row supports, one
common detector exponent on `1 + step * t` makes every corresponding
dependent-row power sum nonzero. The exact field presentation fixes
the phase order independently of the family. -/
theorem simultaneous_rowDetectorPowerSums_nonzero
    {d : ℕ} (P : Statement.Presentation d)
    {I : Type*} [Fintype I]
    {J : I → Type*} [∀ i, Fintype (J i)]
    [∀ i, Nonempty (J i)]
    (roots : (i : I) → J i → P.K)
    (hnonzero : ∀ i j, roots i j ≠ 0)
    (step : ℕ) (hstep : 0 < step)
    (lower : ℕ) :
    ∃ t : ℕ, lower ≤ t ∧
      ∀ i : I,
        (∑ j : J i,
          roots i j ^
            (rowDetectorPhaseOrder P * (1 + step * t))) ≠ 0 := by
  letI : CharZero P.K :=
    charZero_of_injective_algebraMap
      (algebraMap ℚ P.K).injective
  exact simultaneous_powerSums_nonzero_on_root_progression
    roots hnonzero (rowDetectorPhaseOrder P) step
    (rowDetectorPhaseOrder_pos P) hstep
    (root_pow_rowDetectorPhaseOrder P) lower

end SymPlGH.Problem.CaiChen
