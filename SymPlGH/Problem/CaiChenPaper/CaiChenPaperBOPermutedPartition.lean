module

public import SymPlGH.Problem.CaiChen.CaiChenOriginalMarginalPermutation
public import SymPlGH.Problem.CaiChen.CaiChenPrimeBOStructural
public import SymPlGH.Problem.CaiChen.CaiChenLegalPurifiedGlobalBO

/-!
The paper's purified BO hypothesis gives a row-permuted prefix type partition.
-/

@[expose] public section

namespace SymPlGH.Problem

open CaiChen
open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- Under the paper's Block Orthogonality, every row permutation of a language function gives a
    prefix type partition. -/
theorem HasPaperPurifiedBO.rowPermutedIsPrefixTypePartition
    {d n : ℕ}
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hf : NonplanarRealizable L (n + 1) f)
    (label : (Fin n → Fin d) → Fin d)
    (hlabel : ∀ first second,
      nonplanarRowVector f first ≠ 0 →
      nonplanarRowVector f second ≠ 0 →
        (label first = label second ↔
          nonplanarRowRayClass P f first =
            nonplanarRowRayClass P f second))
    (permutation : Equiv.Perm (Fin n)) :
    CaiChen.IsPrefixTypePartition
      (fun row : Fin n → Fin d =>
        nonplanarRowVector f (row ∘ permutation) ≠ 0)
      (fun row => label (row ∘ permutation)) := by
  let moved := nonplanarRowPermutedFunction f permutation
  have hreal : NonplanarRealizable L (n + 1) moved :=
    hf.row_permuted_function L f permutation
  have hlabelMoved : ∀ first second,
      nonplanarRowVector moved first ≠ 0 →
      nonplanarRowVector moved second ≠ 0 →
        (label (first ∘ permutation) =
            label (second ∘ permutation) ↔
          nonplanarRowRayClass P moved first =
            nonplanarRowRayClass P moved second) := by
    intro first second hfirst hsecond
    have hfirst' :
        nonplanarRowVector f (first ∘ permutation) ≠ 0 := by
      simpa only [moved,
        nonplanarRowVector_rowPermutedFunction] using hfirst
    have hsecond' :
        nonplanarRowVector f (second ∘ permutation) ≠ 0 := by
      simpa only [moved,
        nonplanarRowVector_rowPermutedFunction] using hsecond
    have h := hlabel (first ∘ permutation)
      (second ∘ permutation) hfirst' hsecond'
    constructor
    · intro hsame
      apply Subtype.ext
      change projectiveRay P.K
          (nonplanarRowVector moved first) =
        projectiveRay P.K
          (nonplanarRowVector moved second)
      have hv := congrArg Subtype.val (h.mp hsame)
      change projectiveRay P.K
          (nonplanarRowVector f
            (first ∘ permutation)) =
        projectiveRay P.K
          (nonplanarRowVector f
            (second ∘ permutation)) at hv
      simpa only [moved,
        nonplanarRowVector_rowPermutedFunction] using hv
    · intro hsame
      apply h.mpr
      apply Subtype.ext
      change projectiveRay P.K
          (nonplanarRowVector f
            (first ∘ permutation)) =
        projectiveRay P.K
          (nonplanarRowVector f
            (second ∘ permutation))
      have hv := congrArg Subtype.val hsame
      change projectiveRay P.K
          (nonplanarRowVector moved first) =
        projectiveRay P.K
          (nonplanarRowVector moved second) at hv
      simpa only [moved,
        nonplanarRowVector_rowPermutedFunction] using hv
  have hpartition :=
    hreal.rowRayTypePartition_of_primeGlobalBO
      P L ((primeGlobalBO_iff_paperPurifiedBO P L).mpr hBO)
        (fun row => label (row ∘ permutation))
        hlabelMoved
  simpa only [moved,
    nonplanarRowVector_rowPermutedFunction]
    using hpartition

end SymPlGH.Problem
