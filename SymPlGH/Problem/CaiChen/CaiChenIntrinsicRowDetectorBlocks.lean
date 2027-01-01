module

public import SymPlGH.Core.RowDetectorBlockOrthogonality
public import SymPlGH.Core.RelativeRowPhaseFromBlockPowers
public import SymPlGH.Problem.CaiChen.CaiChenRowDetectorPhaseCertificate
public import SymPlGH.Core.Finite.FiniteClassRefinementSum

/-!
# Intrinsic block data for the row detector

The intrinsic tests of Liu–Meng, arXiv:2608.14845, Lemma 4.1
describe magnitude blocks of a purified table by root-of-unity
ratios in the source field and translate Hermitian cancellation to
the same field. This module packages those two local facts and
proves that, together with a global torsion phase, they give the
row-detector phase certificate.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped BigOperators Classical

variable {d n : ℕ}

/-- A finite partition of the column domain into zero classes and
nonzero magnitude blocks. Each nonzero class has an anchor, root
ratios to that anchor, and the rooted Hermitian equation. -/
structure IntrinsicRowDetectorBlocks
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (left right : Fin n → Fin d) where
  classOf : Fin d → Fin d
  class_condition : ∀ classId : Fin d,
    (∀ colour, classOf colour = classId →
      f (Fin.snoc left colour) = 0) ∨
    ∃ anchor : Fin d,
      classOf anchor = classId ∧
      (∀ colour, classOf colour = classId →
        f (Fin.snoc left colour) ≠ 0) ∧
      (∀ colour, classOf colour = classId →
        (f (Fin.snoc left colour) /
          f (Fin.snoc left anchor)) ^
            CaiChen.rowDetectorPhaseOrder P = 1) ∧
      (∑ colour : Fin d,
        if classOf colour = classId then
          presentationComplexEmbedding P
              (f (Fin.snoc left colour) /
                f (Fin.snoc left anchor)) *
            star (presentationComplexEmbedding P
              (f (Fin.snoc right colour) /
                f (Fin.snoc right anchor)))
        else 0) = 0

/-- If each intrinsic class lies inside one original magnitude class,
its rooted equations imply Block Orthogonality for the original
embedded rows. An original magnitude class may unite several
intrinsic classes; the finite refinement sum handles that union. -/
theorem IntrinsicRowDetectorBlocks.original_complex_block_orthogonal
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (left right : Fin n → Fin d)
    (blocks : IntrinsicRowDetectorBlocks P f left right)
    (hsameZero : ∀ colour,
      f (Fin.snoc left colour) = 0 ↔
        f (Fin.snoc right colour) = 0)
    (hclassRefines : ∀ first second : Fin d,
      blocks.classOf first = blocks.classOf second →
      ‖presentationComplexEmbedding P
          (f (Fin.snoc left first))‖ =
        ‖presentationComplexEmbedding P
          (f (Fin.snoc left second))‖) :
    ComplexBlockOrthogonal
      (fun colour => presentationComplexEmbedding P
        (f (Fin.snoc left colour)))
      (fun colour => presentationComplexEmbedding P
        (f (Fin.snoc right colour))) := by
  intro level _
  let embedding := presentationComplexEmbedding P
  let term : Fin d → ℂ := fun colour =>
    embedding (f (Fin.snoc left colour)) *
      star (embedding (f (Fin.snoc right colour)))
  have hzero (classId : Fin d) :
      (∑ colour : Fin d,
        if blocks.classOf colour = classId then
          term colour else 0) = 0 := by
    rcases blocks.class_condition classId with hclassZero |
      ⟨anchor, hanchorClass, hnonzero, _, hrooted⟩
    · apply Finset.sum_eq_zero
      intro colour _
      by_cases hclass : blocks.classOf colour = classId
      · simp [term, hclass, hclassZero colour hclass]
      · simp [hclass]
    · let block : Finset (Fin d) :=
        Finset.univ.filter
          (fun colour => blocks.classOf colour = classId)
      have hleftAnchor : f (Fin.snoc left anchor) ≠ 0 :=
        hnonzero anchor hanchorClass
      have hrightAnchor : f (Fin.snoc right anchor) ≠ 0 := by
        intro hz
        exact hleftAnchor ((hsameZero anchor).mpr hz)
      have hrootedBlock :
          (∑ colour ∈ block,
            embedding (f (Fin.snoc left colour) /
              f (Fin.snoc left anchor)) *
              star (embedding
                (f (Fin.snoc right colour) /
                  f (Fin.snoc right anchor)))) = 0 := by
        simpa only [block, Finset.sum_filter, embedding] using
          hrooted
      have hraw := hermitian_block_zero_of_rooted
        embedding block
        (fun colour => f (Fin.snoc left colour))
        (fun colour => f (Fin.snoc right colour))
        anchor hleftAnchor hrightAnchor hrootedBlock
      simpa only [block, Finset.sum_filter, term,
        embedding] using hraw
  exact sum_eq_zero_on_union_of_zero_classes
    blocks.classOf
    (fun colour =>
      ‖embedding (f (Fin.snoc left colour))‖ = level)
    term
    (fun first second heq =>
      by rw [hclassRefines first second heq])
    hzero

/-- Intrinsic block data and a global torsion phase produce the
complete phase certificate used by detector cancellation. -/
noncomputable def IntrinsicRowDetectorBlocks.phaseCertificate
    (P : Statement.Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (left right : Fin n → Fin d)
    (blocks : IntrinsicRowDetectorBlocks P f left right)
    (step : ℕ) (hstep : 0 < step)
    (scalar : P.K) (phase : Fin d → P.K)
    (hscalar : scalar ≠ 0)
    (hsecond : ∀ colour,
      f (Fin.snoc right colour) =
        scalar * phase colour *
          f (Fin.snoc left colour))
    (hphase : ∀ colour, phase colour ^ step = 1) :
    RowDetectorPhaseCertificate
      P f left right step := by
  letI : DecidableEq (Fin d) := inferInstance
  refine {
    classOf := blocks.classOf
    phase := phase
    scalar := scalar
    second_eq := hsecond
    phase_pow := hphase
    first_power_constant := ?_
    cancel_or_zero := ?_
  }
  · intro classId
    rcases blocks.class_condition classId with hzero |
      ⟨anchor, hanchorClass, hnonzero, hroot, _⟩
    · refine ⟨0, ?_⟩
      intro colour hclass
      rw [hzero colour hclass]
      simp [(CaiChen.rowDetectorPhaseOrder_pos P).ne']
    · refine ⟨f (Fin.snoc left anchor) ^
        CaiChen.rowDetectorPhaseOrder P, ?_⟩
      intro colour hclass
      let block : Finset (Fin d) :=
        Finset.univ.filter (fun i => blocks.classOf i = classId)
      have hanchor : f (Fin.snoc left anchor) ≠ 0 :=
        hnonzero anchor hanchorClass
      have hconstant := row_power_constant_of_anchor_ratios
        block (fun i => f (Fin.snoc left i)) anchor
        hanchor (CaiChen.rowDetectorPhaseOrder P)
        (by
          intro i hi
          exact hroot i (Finset.mem_filter.mp hi).2)
      exact hconstant colour
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclass⟩)
  · intro classId
    rcases blocks.class_condition classId with hzero |
      ⟨anchor, hanchorClass, hnonzero, hroot, horth⟩
    · exact Or.inr hzero
    · left
      let block : Finset (Fin d) :=
        Finset.univ.filter (fun i => blocks.classOf i = classId)
      have hanchor : anchor ∈ block :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hanchorClass⟩
      have hphaseAnchor : phase anchor ≠ 0 := by
        intro hzero
        have h := hphase anchor
        rw [hzero, zero_pow hstep.ne'] at h
        exact one_ne_zero h.symm
      have horthBlock :
          (∑ colour ∈ block,
            presentationComplexEmbedding P
                (f (Fin.snoc left colour) /
                  f (Fin.snoc left anchor)) *
              star (presentationComplexEmbedding P
                (f (Fin.snoc right colour) /
                  f (Fin.snoc right anchor)))) = 0 := by
        simpa only [block, Finset.sum_filter] using horth
      have hcancel :=
        global_phase_sum_zero_of_embedded_block_orthogonality
          (presentationComplexEmbedding P) block
          (fun i => f (Fin.snoc left i))
          (fun i => f (Fin.snoc right i))
          phase scalar anchor hanchor hscalar
          (by
            intro i hi
            exact hnonzero i (Finset.mem_filter.mp hi).2)
          hphaseAnchor
          (by intro i _; exact hsecond i)
          (CaiChen.rowDetectorPhaseOrder P)
          (CaiChen.rowDetectorPhaseOrder_pos P)
          (by
            intro i hi
            exact hroot i (Finset.mem_filter.mp hi).2)
          horthBlock
      simpa only [block, Finset.sum_filter] using hcancel

end SymPlGH.Problem
