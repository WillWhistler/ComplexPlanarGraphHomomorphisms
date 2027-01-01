module

public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalSuppliedRayLabel
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBORegistryCapacity
public import SymPlGH.Problem.CaiChen.CaiChenOriginalMarginalUnaryRayFrame
/-!
# Split-local physical row labels under paper Block Orthogonality

An exact scalar client is needed only at the current marginal split.
The complete table supplies costed numeric names, and paper BO gives
Type Partition for those names without a finite-frame certificate.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity.Structured

/-- Paper Block Orthogonality transfers to the physical numeric labels
using scalar exactness only at the active split. -/
theorem originalMarginalSuppliedRayLabel_typePartition_at_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (default : Fin d)
    (source : OriginalRaySource P L)
    (hcount :
      (originalMarginalPrefixArity P L source.val.1 + 1) +
        source.val.1.2 =
          source.val.1.1.val.variableCount)
    (hscalar : IsExactOriginalMarginalScalarAt
      P L scalar source.val.1) :
    IsPrefixTypePartition
      (OriginalMarginalRowSupported P L source.val.1)
      (suppliedRayClassLabel P
        (prodBitEncoding (checkedRawCSPBitEncoding L)
          natBitEncoding)
        (originalMarginalCoordinateRowProgram P L scalar)
        default source) := by
  let base := source.val.1
  let arity := originalMarginalPrefixArity P L base
  let f := base.1.val.nonplanarMarginal L base.1.property
    (arity + 1) base.2 hcount
  have hreal : NonplanarRealizable L (arity + 1) f :=
    base.1.val.nonplanarMarginal_realizable L
      base.1.property (arity + 1) base.2 hcount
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
      (suppliedRayClassLabel P
          (prodBitEncoding (checkedRawCSPBitEncoding L)
            natBitEncoding)
          (originalMarginalCoordinateRowProgram P L scalar)
          default source first =
        suppliedRayClassLabel P
          (prodBitEncoding (checkedRawCSPBitEncoding L)
            natBitEncoding)
          (originalMarginalCoordinateRowProgram P L scalar)
          default source second ↔
        nonplanarRowRayClass P f first =
          nonplanarRowRayClass P f second) := by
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
      P L scalar default source hcount hscalar
      first second hfirstSupport hsecondSupport
    rw [hrowEq first, hrowEq second] at h
    constructor
    · intro hsame
      apply Subtype.ext
      exact h.mp hsame
    · intro hsame
      exact h.mpr (congrArg Subtype.val hsame)
  have hpartition :=
    hreal.rowRayTypePartition_of_primeGlobalBO
      P L ((primeGlobalBO_iff_paperPurifiedBO P L).mpr hBO)
      (suppliedRayClassLabel P
        (prodBitEncoding (checkedRawCSPBitEncoding L)
          natBitEncoding)
        (originalMarginalCoordinateRowProgram P L scalar)
        default source) hlabel
  have hsupportEq :
      OriginalMarginalRowSupported P L base =
        (fun row => nonplanarRowVector f row ≠ 0) := by
    funext row
    exact propext (by
      change (originalMarginalRowValue P L base row ≠ 0) ↔ _
      rw [hrowEq])
  change IsPrefixTypePartition
    (OriginalMarginalRowSupported P L base) _
  rw [hsupportEq]
  exact hpartition

end SymPlGH.Problem.CaiChen
