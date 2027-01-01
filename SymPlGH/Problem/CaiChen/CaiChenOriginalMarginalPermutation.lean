module

public import SymPlGH.Problem.CaiChen.CaiChenOriginalMarginalUnaryRayFrame
public import SymPlGH.Problem.CaiChen.CaiChenSelectedSwapSourceAnchor
public import SymPlGH.Problem.CaiChen.CaiChenSelectedSwapWordPartition

/-!
# Permuted weighted marginal rows

A row-coordinate permutation fixes the final column of a weighted
marginal. The finite-type certificate therefore applies to its
permuted projective row classes. The physical adjacent-swap machine
transports an ambient support frame through a supplied valid word.
-/

@[expose] public section

namespace SymPlGH.Problem

open CaiChen
open SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- Reindex the row positions of a weighted function, fixing its
final column position. -/
def nonplanarRowPermuteIndex {n : ℕ}
    (permutation : Equiv.Perm (Fin n)) :
    Fin (n + 1) → Fin (n + 1) :=
  Fin.snoc
    (fun index => Fin.castSucc (permutation index))
    (Fin.last n)

/-- The function with its row coordinates permuted. -/
def nonplanarRowPermutedFunction
    {K : Type*} {d n : ℕ}
    (f : (Fin (n + 1) → Fin d) → K)
    (permutation : Equiv.Perm (Fin n)) :
    (Fin (n + 1) → Fin d) → K :=
  fun assignment =>
    f (assignment ∘ nonplanarRowPermuteIndex permutation)

/-- Permuting the indices of a row with a colour appended. -/
theorem nonplanarRowPermuteIndex_snoc
    {d n : ℕ} (permutation : Equiv.Perm (Fin n))
    (row : Fin n → Fin d) (colour : Fin d) :
    Fin.snoc row colour ∘
        nonplanarRowPermuteIndex permutation =
      Fin.snoc (row ∘ permutation) colour := by
  funext index
  cases index using Fin.lastCases with
  | last => simp [nonplanarRowPermuteIndex]
  | cast index =>
      simp [nonplanarRowPermuteIndex,
        Function.comp_def]

/-- The row vector of the row-permuted function at `row` is the row vector of `f` at `row ∘
    permutation`. -/
@[simp] theorem nonplanarRowVector_rowPermutedFunction
    {K : Type*} [Field K] {d n : ℕ}
    (f : (Fin (n + 1) → Fin d) → K)
    (permutation : Equiv.Perm (Fin n))
    (row : Fin n → Fin d) :
    nonplanarRowVector
        (nonplanarRowPermutedFunction f permutation) row =
      nonplanarRowVector f (row ∘ permutation) := by
  funext colour
  simp [nonplanarRowVector,
    nonplanarRowPermutedFunction,
    nonplanarRowPermuteIndex_snoc]

/-- A row-permuted realizable function is realizable. -/
theorem NonplanarRealizable.row_permuted_function
    {K : Type*} [Field K] {d n : ℕ}
    (L : WeightedLanguage K d)
    (f : (Fin (n + 1) → Fin d) → K)
    (hf : NonplanarRealizable L (n + 1) f)
    (permutation : Equiv.Perm (Fin n)) :
    NonplanarRealizable L (n + 1)
      (nonplanarRowPermutedFunction f permutation) := by
  exact NonplanarRealizable.reindex hf
    (nonplanarRowPermuteIndex permutation)

/-- The structural finite-type certificate transfers Type Partition
to every permutation of row coordinates when the supplied labels
classify precisely the supported projective rays. -/
theorem FiniteTypeStructuralCertificate.rowPermutedIsPrefixTypePartition
    {d n : ℕ}
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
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
    certificate.isPrefixTypePartition_of_rayLabels
      P L moved hreal
        (fun row => label (row ∘ permutation))
        hlabelMoved
  simpa only [moved,
    nonplanarRowVector_rowPermutedFunction]
    using hpartition

end SymPlGH.Problem
