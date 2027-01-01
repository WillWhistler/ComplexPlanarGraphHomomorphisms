module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOPermutedPartition
public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalPermutedPartition

/-!
The supplied ray labels of the original marginal form a permuted type partition under the paper's
purified BO hypothesis.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under block orthogonality, the supplied ray labels give the permuted type partition. -/
theorem originalMarginalSuppliedRayLabel_permutedTypePartition_at_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (source : ExactOriginalRaySource P L scalar)
    (permutation : Equiv.Perm
      (Fin (originalMarginalPrefixArity P L
        source.val.val.1))) :
    IsPrefixTypePartition
      (fun row => OriginalMarginalRowSupported P L
        source.val.val.1 (row ∘ permutation))
      (fun row => suppliedRayClassLabel P
        (prodBitEncoding (checkedRawCSPBitEncoding L)
          natBitEncoding)
        (originalMarginalCoordinateRowProgram P L scalar)
        fallback source.val (row ∘ permutation)) := by
  let base := source.val.val.1
  let arity := originalMarginalPrefixArity P L base
  obtain ⟨hcount, hscalar⟩ := source.property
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
          fallback source.val first =
        suppliedRayClassLabel P
          (prodBitEncoding (checkedRawCSPBitEncoding L)
            natBitEncoding)
          (originalMarginalCoordinateRowProgram P L scalar)
          fallback source.val second ↔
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
      P L scalar fallback source.val hcount hscalar
      first second hfirstSupport hsecondSupport
    rw [hrowEq first, hrowEq second] at h
    constructor
    · intro hsame
      apply Subtype.ext
      exact h.mp hsame
    · intro hsame
      exact h.mpr (congrArg Subtype.val hsame)
  have hpartition :=
    HasPaperPurifiedBO.rowPermutedIsPrefixTypePartition
      P L hBO f hreal
      (suppliedRayClassLabel P
        (prodBitEncoding (checkedRawCSPBitEncoding L)
          natBitEncoding)
        (originalMarginalCoordinateRowProgram P L scalar)
        fallback source.val) hlabel permutation
  have hsupportEq :
      OriginalMarginalRowSupported P L base =
        (fun row => nonplanarRowVector f row ≠ 0) := by
    funext row
    exact propext (by
      change (originalMarginalRowValue P L base row ≠ 0) ↔ _
      rw [hrowEq])
  change IsPrefixTypePartition
    (fun row => OriginalMarginalRowSupported P L
      base (row ∘ permutation)) _
  rw [hsupportEq]
  exact hpartition

end SymPlGH.Problem.CaiChen
