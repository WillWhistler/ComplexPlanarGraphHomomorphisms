module

public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalClassFrameProgram
public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalSuppliedRayLabel

/-!
# Type Partition in a selected coordinate order

The finite-type certificate supplies Type Partition after any row
coordinate permutation. The numeric labels agree with the marginal
ray classes using scalar exactness at this source's split.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The finite-type permuted partition theorem transfers to the
physical ray labels at one split-exact source. -/
theorem originalMarginalSuppliedRayLabel_permutedTypePartition_at
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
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
    certificate.rowPermutedIsPrefixTypePartition
      P L f hreal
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
