module

public import SymPlGH.Core.RowDetectorBlockCancellation
public import SymPlGH.Problem.CaiChen.CaiChenRowDetectorExactSupport

/-!
# Phase certificates for independent row pairs

Theorem 8.4 of Liu–Meng, arXiv:2608.14845, assigns relative
torsion phases to two overlapping independent rows and divides
their common support into magnitude blocks. On each nonzero block,
the first row has constant phase-order power and the relative
phases sum to zero. These are the exact field-level facts consumed by
the detector calculation; their derivation from jointly purified
Block Orthogonality is a separate theorem.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped BigOperators Classical

variable {d n : ℕ}

/-- Field-level data for the block calculation on one ordered row
pair. The class map may place zero coordinates in their own classes;
no cancellation condition is imposed on a class consisting entirely
of zeros. -/
structure RowDetectorPhaseCertificate
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (left right : Fin n → Fin d)
    (step : ℕ) where
  classOf : Fin d → Fin d
  phase : Fin d → P.K
  scalar : P.K
  second_eq : ∀ colour,
    f (Fin.snoc right colour) =
      scalar * phase colour *
        f (Fin.snoc left colour)
  phase_pow : ∀ colour, phase colour ^ step = 1
  first_power_constant : ∀ classId : Fin d,
    ∃ commonValue : P.K,
      ∀ colour, classOf colour = classId →
        f (Fin.snoc left colour) ^
          CaiChen.rowDetectorPhaseOrder P = commonValue
  cancel_or_zero : ∀ classId : Fin d,
    (∑ colour : Fin d,
      if classOf colour = classId then phase colour else 0) = 0 ∨
    ∀ colour, classOf colour = classId →
      f (Fin.snoc left colour) = 0

/-- The phase certificate makes the detector vanish on its row pair
at every exponent in the chosen progression. -/
theorem RowDetectorPhaseCertificate.candidate_zero
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (left right : Fin n → Fin d)
    (step : ℕ)
    (certificate : RowDetectorPhaseCertificate
      P f left right step)
    (t : ℕ) :
    nonplanarRowDetectorCandidate f
        (CaiChen.rowDetectorPhaseOrder P)
        (1 + step * t)
        (Fin.append left right) = 0 := by
  rw [nonplanarRowDetectorCandidate_append]
  exact rowDetector_sum_zero_of_block_classes
    certificate.classOf
    (fun colour => f (Fin.snoc left colour))
    (fun colour => f (Fin.snoc right colour))
    certificate.phase certificate.scalar
    (CaiChen.rowDetectorPhaseOrder P) step t
    (CaiChen.rowDetectorPhaseOrder_ge_two P)
    certificate.second_eq certificate.phase_pow
    certificate.first_power_constant
    certificate.cancel_or_zero

/-- Every overlapping independent row pair has the block-phase data
used by the detector cancellation proof. -/
def HasIndependentRowDetectorPhaseCertificates
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (step : ℕ) : Prop :=
  ∀ left right : Fin n → Fin d,
    projectiveRay P.K (nonplanarRowVector f left) ≠
      projectiveRay P.K (nonplanarRowVector f right) →
    (nonplanarRowSupport f left ∩
      nonplanarRowSupport f right).Nonempty →
    Nonempty (RowDetectorPhaseCertificate
      P f left right step)

/-- Phase certificates supply the independent-row vanishing premise
in the exact-support theorem. -/
theorem HasIndependentRowDetectorPhaseCertificates.vanishing
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (step : ℕ)
    (hcert : HasIndependentRowDetectorPhaseCertificates
      P f step) :
    ∀ t : ℕ,
      ∀ left right : Fin n → Fin d,
        projectiveRay P.K (nonplanarRowVector f left) ≠
          projectiveRay P.K (nonplanarRowVector f right) →
        (nonplanarRowSupport f left ∩
          nonplanarRowSupport f right).Nonempty →
        nonplanarRowDetectorCandidate f
          (CaiChen.rowDetectorPhaseOrder P)
          (1 + step * t)
          (Fin.append left right) = 0 := by
  intro t left right hneq hover
  obtain ⟨certificate⟩ := hcert left right hneq hover
  exact certificate.candidate_zero P f left right step t

/-- A generated table with phase certificates has a generated PP
description of nonzero row equivalence. -/
theorem NonplanarRealizable.nonzeroRowRayRelation_pp_of_phaseCertificates
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f)
    (step : ℕ) (hstep : 0 < step)
    (hcert : HasIndependentRowDetectorPhaseCertificates
      P f step) :
    NonplanarPPRelation P L (n + n)
      (NonplanarNonzeroRowRayRelation P f) := by
  exact hf.nonzeroRowRayRelation_pp_of_independent_vanishing
    P L step hstep (hcert.vanishing P f step)

end SymPlGH.Problem
