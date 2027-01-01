module

public import SymPlGH.Problem.Nonplanar.NonplanarRowRayPPRelation

/-!
# The generated row-equivalence detector table

Liu–Meng, arXiv:2608.14845, Theorem 8.4 forms a two-row table from
two positive entrywise powers of one generated table and a sum over
the shared final coordinate. Its membership in the generated frame
does not depend on the Block Orthogonality argument that selects an
exponent and proves the detector's exact support.
-/

@[expose] public section

namespace SymPlGH.Problem

variable {F : Type*} [Field F] {d n : ℕ}

/-- The detector candidate at phase order `phaseOrder` and power
`exponent`. The detector equality uses a specific positive exponent. -/
def nonplanarRowDetectorCandidate
    (f : (Fin (n + 1) → Fin d) → F)
    (phaseOrder exponent : ℕ) :
    (Fin (n + n) → Fin d) → F :=
  nonplanarCrossGramKernel
    (fun x => f x ^ ((phaseOrder - 1) * exponent))
    (fun x => f x ^ exponent)

/-- The candidate has the displayed two-row formula of Liu–Meng
Theorem 8.4. -/
theorem nonplanarRowDetectorCandidate_append
    (f : (Fin (n + 1) → Fin d) → F)
    (phaseOrder exponent : ℕ)
    (left right : Fin n → Fin d) :
    nonplanarRowDetectorCandidate f phaseOrder exponent
        (Fin.append left right) =
      ∑ colour : Fin d,
        f (Fin.snoc left colour) ^
            ((phaseOrder - 1) * exponent) *
          f (Fin.snoc right colour) ^ exponent := by
  exact nonplanarCrossGramKernel_append
    (fun x => f x ^ ((phaseOrder - 1) * exponent))
    (fun x => f x ^ exponent) left right

/-- Every candidate is an actual generated table for every exponent. -/
theorem NonplanarRealizable.row_detector_candidate
    (L : WeightedLanguage F d)
    {f : (Fin (n + 1) → Fin d) → F}
    (hf : NonplanarRealizable L (n + 1) f)
    (phaseOrder exponent : ℕ) :
    NonplanarRealizable L (n + n)
      (nonplanarRowDetectorCandidate f phaseOrder exponent) := by
  exact (hf.pointwisePow L
    ((phaseOrder - 1) * exponent)).cross_gram_kernel L
      (hf.pointwisePow L exponent)

/-- Exact support correctness of a chosen detector candidate supplies
the PP relation used by Type Partition. The exponent-existence and
support-correctness proof is a separate mathematical step. -/
theorem NonplanarRealizable.nonzeroRowRayRelation_pp_of_detector
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f)
    (phaseOrder exponent : ℕ)
    (hcorrect : ∀ pair : Fin (n + n) → Fin d,
      nonplanarRowDetectorCandidate f phaseOrder exponent pair ≠ 0 ↔
        NonplanarNonzeroRowRayRelation P f pair) :
    NonplanarPPRelation P L (n + n)
      (NonplanarNonzeroRowRayRelation P f) := by
  apply (NonplanarPPRelation.support
    (hf.row_detector_candidate L phaseOrder exponent)).congr P L
  exact hcorrect

end SymPlGH.Problem
