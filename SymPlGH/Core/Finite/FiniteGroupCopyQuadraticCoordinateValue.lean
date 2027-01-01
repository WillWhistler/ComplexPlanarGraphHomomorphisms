module

public import SymPlGH.Core.Finite.FiniteGroupCopyQuadraticGeneratorWordValue

/-!
# Closed coordinate formula for a quadratic phase

The phase of a finite additive generator word is the product of its
unit phases, diagonal binomial terms, and strict-upper Gram terms.
The formula is independent of generator relations and retains the
even-primary diagonal terms.
-/

@[expose] public section

namespace SymPlGH.Core

open scoped Classical BigOperators

variable {A : Type*} [AddCommGroup A]
variable {L : AddSubgroup A} {phase : L → ℂ}

private theorem polar_fin_sum_right
    (hphase : GroupCopyQuadraticPhase L phase)
    (n : ℕ) (left : L) (right : Fin n → L) :
    groupCopyPolarization L phase left
        (∑ index : Fin n, right index) =
      ∏ index : Fin n,
        groupCopyPolarization L phase left
          (right index) := by
  induction n with
  | zero =>
      simp [groupCopyPolarization,
        hphase.at_zero, hphase.ne_zero left]
  | succ n ih =>
      simp only [Fin.sum_univ_succ,
        Fin.prod_univ_succ, hphase.polar_add_right]
      rw [ih]

/-- Closed value of a finite ordered generator word. -/
noncomputable def groupCopyQuadraticCoordinateValue
    (L : AddSubgroup A) (phase : L → ℂ)
    (count : ℕ) (generator : Fin count → L)
    (coefficient : Fin count → ℕ) : ℂ :=
  (∏ i : Fin count,
      phase (generator i) ^ coefficient i) *
    (∏ i : Fin count,
      groupCopyPolarization L phase
        (generator i) (generator i) ^
          ((coefficient i).choose 2)) *
    (∏ i : Fin count,
      ∏ j : Fin count,
        if i < j then
          groupCopyPolarization L phase
            (generator i) (generator j) ^
              (coefficient i * coefficient j)
        else 1)

/-- Every finite quadratic coordinate sum has the exact closed
formula, including zero width and redundant generators. -/
theorem GroupCopyQuadraticPhase.phase_coordinate_sum
    (hphase : GroupCopyQuadraticPhase L phase)
    (count : ℕ) (generator : Fin count → L)
    (coefficient : Fin count → ℕ) :
    phase (∑ i : Fin count,
      coefficient i • generator i) =
      groupCopyQuadraticCoordinateValue L phase count
        generator coefficient := by
  induction count with
  | zero =>
      simp [groupCopyQuadraticCoordinateValue,
        hphase.at_zero]
  | succ count ih =>
      let tailGenerator : Fin count → L :=
        fun index => generator index.succ
      let tailCoefficient : Fin count → ℕ :=
        fun index => coefficient index.succ
      have htail := ih tailGenerator tailCoefficient
      have hcross :
          (∏ i : Fin (count + 1),
            ∏ j : Fin (count + 1),
              if i < j then
                groupCopyPolarization L phase
                  (generator i) (generator j) ^
                    (coefficient i * coefficient j)
              else 1) =
            (∏ j : Fin count,
              groupCopyPolarization L phase
                (generator 0) (tailGenerator j) ^
                  (coefficient 0 * tailCoefficient j)) *
            (∏ i : Fin count,
              ∏ j : Fin count,
                if i < j then
                  groupCopyPolarization L phase
                    (tailGenerator i) (tailGenerator j) ^
                      (tailCoefficient i *
                        tailCoefficient j)
                else 1) := by
        simp [Fin.prod_univ_succ,
          tailGenerator, tailCoefficient]
      have hpolar :
          groupCopyPolarization L phase
            (coefficient 0 • generator 0)
            (∑ j : Fin count,
              tailCoefficient j • tailGenerator j) =
            ∏ j : Fin count,
              groupCopyPolarization L phase
                (generator 0) (tailGenerator j) ^
                  (coefficient 0 * tailCoefficient j) := by
        rw [polar_fin_sum_right hphase]
        apply Finset.prod_congr rfl
        intro j _
        rw [hphase.polar_nsmul_left,
          hphase.polar_nsmul_right, ← pow_mul]
        rw [Nat.mul_comm (tailCoefficient j)
          (coefficient 0)]
      rw [Fin.sum_univ_succ,
        hphase.phase_add,
        hphase.phase_nsmul,
        htail, hpolar]
      unfold groupCopyQuadraticCoordinateValue
      rw [hcross]
      simp only [Fin.prod_univ_succ]
      dsimp only [tailGenerator, tailCoefficient]
      ring

end SymPlGH.Core
