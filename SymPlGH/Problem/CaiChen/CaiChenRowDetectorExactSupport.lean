module

public import SymPlGH.Problem.CaiChen.CaiChenRowDetectorDependentUniform

/-!
# Support of a row detector candidate

Positive detector powers vanish on pairs of rows with disjoint
supports. Together with uniform nonvanishing on nonzero same-ray
pairs, exact detector support follows from vanishing on overlapping
independent row pairs. The latter is the Block Orthogonality part of
Liu–Meng, arXiv:2608.14845, Theorem 8.4.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical

variable {F : Type*} [Field F] {d n : ℕ}

/-- Zero and disjoint-support row pairs have zero detector value at
positive powers. -/
theorem nonplanarRowDetectorCandidate_zero_of_disjoint
    (f : (Fin (n + 1) → Fin d) → F)
    (phaseOrder exponent : ℕ)
    (hfirstPower : 0 < (phaseOrder - 1) * exponent)
    (hsecondPower : 0 < exponent)
    (left right : Fin n → Fin d)
    (hdisjoint : Disjoint
      (nonplanarRowSupport f left)
      (nonplanarRowSupport f right)) :
    nonplanarRowDetectorCandidate f phaseOrder exponent
      (Fin.append left right) = 0 := by
  rw [nonplanarRowDetectorCandidate_append]
  apply Finset.sum_eq_zero
  intro colour _
  by_cases hleft : f (Fin.snoc left colour) = 0
  · simp [hleft, hfirstPower.ne']
  · have hright : f (Fin.snoc right colour) = 0 := by
      by_contra hright
      exact (Finset.disjoint_left.mp hdisjoint)
        ((mem_nonplanarRowSupport f left colour).mpr hleft)
        ((mem_nonplanarRowSupport f right colour).mpr hright)
    simp [hright, hsecondPower.ne']

/-- Vanishing on overlapping independent rows is the only remaining
support hypothesis needed to choose a candidate whose nonzero set
is exactly the nonzero same-ray relation. -/
theorem exists_rowDetectorCandidate_exact_support_of_independent_vanishing
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (step : ℕ) (hstep : 0 < step)
    (hindependent : ∀ t : ℕ,
      ∀ left right : Fin n → Fin d,
        projectiveRay P.K (nonplanarRowVector f left) ≠
          projectiveRay P.K (nonplanarRowVector f right) →
        (nonplanarRowSupport f left ∩
          nonplanarRowSupport f right).Nonempty →
        nonplanarRowDetectorCandidate f
          (CaiChen.rowDetectorPhaseOrder P)
          (1 + step * t)
          (Fin.append left right) = 0) :
    ∃ t : ℕ,
      ∀ pair : Fin (n + n) → Fin d,
        nonplanarRowDetectorCandidate f
            (CaiChen.rowDetectorPhaseOrder P)
            (1 + step * t) pair ≠ 0 ↔
          NonplanarNonzeroRowRayRelation P f pair := by
  obtain ⟨t, hpositive⟩ :=
    exists_rowDetectorCandidate_nonzero_on_nonzero_rays
      P f step hstep
  refine ⟨t, ?_⟩
  intro pair
  let left : Fin n → Fin d := pair ∘ Fin.castAdd n
  let right : Fin n → Fin d := pair ∘ Fin.natAdd n
  have hsplit : Fin.append left right = pair :=
    Fin.append_castAdd_natAdd
  have hpowers := CaiChen.rowDetectorCandidate_powers_pos
    P step t
  constructor
  · intro hnonzero
    by_contra hnot
    have hnot' :
        ¬NonplanarNonzeroRowRayRelation P f
          (Fin.append left right) := by
      simpa only [hsplit] using hnot
    have hleftComp :
        Fin.append left right ∘ Fin.castAdd n = left := by
      funext i
      exact Fin.append_left left right i
    have hrightComp :
        Fin.append left right ∘ Fin.natAdd n = right := by
      funext i
      exact Fin.append_right left right i
    have hnotRay :
        ¬(nonplanarRowVector f left ≠ 0 ∧
          projectiveRay P.K (nonplanarRowVector f left) =
            projectiveRay P.K (nonplanarRowVector f right)) := by
      simpa only [NonplanarNonzeroRowRayRelation,
        hleftComp, hrightComp] using hnot'
    by_cases hover :
        (nonplanarRowSupport f left ∩
          nonplanarRowSupport f right).Nonempty
    · obtain ⟨colour, hcolour⟩ := hover
      have hleftEntry : f (Fin.snoc left colour) ≠ 0 :=
        (mem_nonplanarRowSupport f left colour).mp
          (Finset.mem_inter.mp hcolour).1
      have hleftRow : nonplanarRowVector f left ≠ 0 := by
        intro hzero
        exact hleftEntry (congrFun hzero colour)
      have hneq :
          projectiveRay P.K (nonplanarRowVector f left) ≠
            projectiveRay P.K (nonplanarRowVector f right) := by
        intro heq
        exact hnotRay ⟨hleftRow, heq⟩
      have hzero := hindependent t left right hneq
        ⟨colour, hcolour⟩
      exact hnonzero (by simpa only [hsplit] using hzero)
    · have hdisjoint : Disjoint
          (nonplanarRowSupport f left)
          (nonplanarRowSupport f right) := by
        apply Finset.disjoint_left.mpr
        intro colour hleft hright
        exact hover ⟨colour,
          Finset.mem_inter.mpr ⟨hleft, hright⟩⟩
      have hzero := nonplanarRowDetectorCandidate_zero_of_disjoint
        f (CaiChen.rowDetectorPhaseOrder P)
        (1 + step * t) hpowers.1 hpowers.2
        left right hdisjoint
      exact hnonzero (by simpa only [hsplit] using hzero)
  · intro hrelation
    have hrelation' :
        NonplanarNonzeroRowRayRelation P f
          (Fin.append left right) := by
      simpa only [hsplit] using hrelation
    exact hsplit ▸ hpositive left right hrelation'

/-- Under the same independent-row vanishing condition, the
nonzero row-ray relation belongs to the actual generated PP-support
closure. -/
theorem NonplanarRealizable.nonzeroRowRayRelation_pp_of_independent_vanishing
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f)
    (step : ℕ) (hstep : 0 < step)
    (hindependent : ∀ t : ℕ,
      ∀ left right : Fin n → Fin d,
        projectiveRay P.K (nonplanarRowVector f left) ≠
          projectiveRay P.K (nonplanarRowVector f right) →
        (nonplanarRowSupport f left ∩
          nonplanarRowSupport f right).Nonempty →
        nonplanarRowDetectorCandidate f
          (CaiChen.rowDetectorPhaseOrder P)
          (1 + step * t)
          (Fin.append left right) = 0) :
    NonplanarPPRelation P L (n + n)
      (NonplanarNonzeroRowRayRelation P f) := by
  obtain ⟨t, hcorrect⟩ :=
    exists_rowDetectorCandidate_exact_support_of_independent_vanishing
      P f step hstep hindependent
  exact hf.nonzeroRowRayRelation_pp_of_detector
    P L (CaiChen.rowDetectorPhaseOrder P)
      (1 + step * t) hcorrect

end SymPlGH.Problem
