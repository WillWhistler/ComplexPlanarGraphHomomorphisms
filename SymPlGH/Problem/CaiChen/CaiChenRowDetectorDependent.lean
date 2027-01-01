module

public import SymPlGH.Problem.CaiChen.CaiChenRowDetectorExponent

/-!
# Detector values on dependent nonzero rows

For two nonzero rows on the same projective ray, the detector
candidate is a nonzero scalar power times one row's power sum. This
is the dependent-row algebra in Liu–Meng, arXiv:2608.14845,
Theorem 8.4. Simultaneous nonvanishing of those power sums is proved
separately on the required exponent progression.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped BigOperators

variable {d n : ℕ}

/-- The detector candidate factors on a pair of nonzero rows sharing
one projective ray. Positivity of both detector powers is explicit. -/
theorem nonplanarRowDetectorCandidate_dependent_factor
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (left right : Fin n → Fin d)
    (hray : projectiveRay P.K (nonplanarRowVector f left) =
      projectiveRay P.K (nonplanarRowVector f right))
    (phaseOrder exponent : ℕ)
    (hfirstPower : 0 < (phaseOrder - 1) * exponent) :
    ∃ scalar : P.K,
      scalar ≠ 0 ∧
      nonplanarRowDetectorCandidate f phaseOrder exponent
          (Fin.append left right) =
        scalar ^ exponent *
          ∑ colour : Fin d,
            f (Fin.snoc left colour) ^
              (phaseOrder * exponent) := by
  obtain ⟨unit, hunit⟩ :=
    (projectiveRay_eq_iff P.K
      (nonplanarRowVector f left)
      (nonplanarRowVector f right)).mp hray
  let scalar : P.K := unit
  have hscalar : scalar ≠ 0 := Units.ne_zero unit
  have hpoint (colour : Fin d) :
      f (Fin.snoc right colour) =
        scalar * f (Fin.snoc left colour) := by
    have h := congrFun hunit colour
    simpa only [nonplanarRowVector, Units.smul_def,
      Pi.smul_apply, smul_eq_mul] using h.symm
  refine ⟨scalar, hscalar, ?_⟩
  rw [nonplanarRowDetectorCandidate_append]
  have hterm (colour : Fin d) :
      f (Fin.snoc left colour) ^
          ((phaseOrder - 1) * exponent) *
        f (Fin.snoc right colour) ^ exponent =
      scalar ^ exponent *
        f (Fin.snoc left colour) ^
          (phaseOrder * exponent) := by
    rw [hpoint colour, mul_pow]
    have hphase : phaseOrder - 1 + 1 = phaseOrder := by
      have hbound : 1 ≤ phaseOrder := by
        by_contra h
        have hz : phaseOrder = 0 := by omega
        simp [hz] at hfirstPower
      omega
    calc
      f (Fin.snoc left colour) ^
          ((phaseOrder - 1) * exponent) *
          (scalar ^ exponent *
            f (Fin.snoc left colour) ^ exponent) =
        scalar ^ exponent *
          (f (Fin.snoc left colour) ^
            ((phaseOrder - 1) * exponent) *
            f (Fin.snoc left colour) ^ exponent) := by ring
      _ = scalar ^ exponent *
          f (Fin.snoc left colour) ^
            (phaseOrder * exponent) := by
        have hexponent :
            (phaseOrder - 1) * exponent + exponent =
              phaseOrder * exponent := by
          calc
            (phaseOrder - 1) * exponent + exponent =
                ((phaseOrder - 1) + 1) * exponent := by
                  simp [Nat.add_mul]
            _ = phaseOrder * exponent := by rw [hphase]
        rw [← pow_add, hexponent]
  simp_rw [hterm]
  rw [Finset.mul_sum]

/-- A nonzero power sum makes the detector nonzero on its dependent
row pair. -/
theorem nonplanarRowDetectorCandidate_ne_zero_of_ray
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (left right : Fin n → Fin d)
    (hray : projectiveRay P.K (nonplanarRowVector f left) =
      projectiveRay P.K (nonplanarRowVector f right))
    (phaseOrder exponent : ℕ)
    (hfirstPower : 0 < (phaseOrder - 1) * exponent)
    (hsum : (∑ colour : Fin d,
        f (Fin.snoc left colour) ^
          (phaseOrder * exponent)) ≠ 0) :
    nonplanarRowDetectorCandidate f phaseOrder exponent
      (Fin.append left right) ≠ 0 := by
  obtain ⟨scalar, hscalar, hfactor⟩ :=
    nonplanarRowDetectorCandidate_dependent_factor
      P f left right hray phaseOrder exponent
        hfirstPower
  rw [hfactor]
  exact mul_ne_zero (pow_ne_zero _ hscalar) hsum

end SymPlGH.Problem
