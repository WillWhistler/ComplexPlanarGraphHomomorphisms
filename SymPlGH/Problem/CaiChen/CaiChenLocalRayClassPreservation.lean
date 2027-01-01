module

public import SymPlGH.Problem.CaiChen.CaiChenOriginalMarginalRayClassFrame
public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalSuppliedRayLabel

/-!
# Ray-class preservation from one exact marginal split

The physical table carries scalar exactness at its own split. A
global marginal-scalar program is unnecessary for preserving its
numeric ray classes.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- If the phase Gram condition holds at an exact marginal split, the ray-class fibres of the
    marginal are preserved by the operation. -/
theorem originalMarginalRayClassFiber_preserves_of_phaseGram_at
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (source : OriginalRaySource P L)
    (hcount :
      (originalMarginalPrefixArity P L source.val.1 + 1) +
          source.val.1.2 =
        source.val.1.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt P L scalar
      source.val.1)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hphaseGram : PreservesRelation operation
      (NonplanarNonzeroRowRayRelation P
        (source.val.1.1.val.nonplanarMarginal L
          source.val.1.1.property
          (originalMarginalPrefixArity P L
            source.val.1 + 1)
          source.val.1.2 hcount)))
    (classId : Fin d) :
    PreservesRelation operation
      (OriginalMarginalRayClassFiber P L scalar fallback
        source classId) := by
  let base := source.val.1
  let arity := originalMarginalPrefixArity P L base
  let f := base.1.val.nonplanarMarginal L base.1.property
    (arity + 1) base.2 hcount
  let label : (Fin arity → Fin d) → Fin d :=
    suppliedRayClassLabel P
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        natBitEncoding)
      (originalMarginalCoordinateRowProgram P L scalar)
      fallback source
  have hrowEq (row : Fin arity → Fin d) :
      originalMarginalRowValue P L base row =
        nonplanarRowVector f row := by
    unfold originalMarginalRowValue
    split_ifs with h
    · rfl
    · exact False.elim (h hcount)
  have hlabel : ∀ first second : Fin arity → Fin d,
      nonplanarRowVector f first ≠ 0 →
      nonplanarRowVector f second ≠ 0 →
      (label first = label second ↔
        projectiveRay P.K
          (nonplanarRowVector f first) =
        projectiveRay P.K
          (nonplanarRowVector f second)) := by
    intro first second hfirst hsecond
    have hfirstSupport :
        OriginalMarginalRowSupported P L base first := by
      change originalMarginalRowValue P L base first ≠ 0
      rw [hrowEq]
      exact hfirst
    have hsecondSupport :
        OriginalMarginalRowSupported P L base second := by
      change originalMarginalRowValue P L base second ≠ 0
      rw [hrowEq]
      exact hsecond
    have h := originalMarginalSuppliedRayLabel_eq_iff_ray_eq_at
      P L scalar fallback source hcount hscalar
        first second hfirstSupport hsecondSupport
    rw [hrowEq first, hrowEq second] at h
    exact h
  have hpreserves := rayLabelFiber_preserves P f operation
    hmalTsev hphaseGram label hlabel classId
  have hfiberEq :
      OriginalMarginalRayClassFiber P L scalar fallback
          source classId =
        LabelledClassFiber
          (fun row : Fin arity → Fin d =>
            nonplanarRowVector f row ≠ 0)
          label classId := by
    funext row
    apply propext
    change (originalMarginalRowValue P L base row ≠ 0 ∧
      label row = classId) ↔
      (nonplanarRowVector f row ≠ 0 ∧
        label row = classId)
    rw [hrowEq]
  rw [hfiberEq]
  exact hpreserves

end SymPlGH.Problem.CaiChen
