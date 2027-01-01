module

public import SymPlGH.Core.MalTsevRowClassTypes
public import SymPlGH.Problem.Nonplanar.NonplanarRowRayPPRelation
public import SymPlGH.Problem.CaiChen.CaiChenRowClassTypePartition

/-!
# Type Partition from preservation of nonzero row rays

The nonzero projective-row relation is the row-equivalence relation
used by Cai–Chen. Preserving it with a Mal'tsev operation forces
the attainable row-ray classes at any two prefixes to be equal or
disjoint.
-/

@[expose] public section

namespace SymPlGH.Problem

open scoped Classical

variable {d front suffix : ℕ}

/-- The asymmetric nonzero-ray predicate equals the
symmetric active-row class relation: equality with a nonzero ray
automatically excludes the zero second row. -/
theorem nonzeroRowRayRelation_iff_rowClassPair
    (P : Statement.Presentation d)
    (f : (Fin ((front + suffix) + 1) → Fin d) → P.K)
    (pair : Fin ((front + suffix) +
      (front + suffix)) → Fin d) :
    NonplanarNonzeroRowRayRelation P f pair ↔
      RowClassPairRelation
        (fun row : Fin (front + suffix) → Fin d =>
          nonplanarRowVector f row ≠ 0)
        (fun row => projectiveRay P.K
          (nonplanarRowVector f row)) pair := by
  let left := pair ∘ Fin.castAdd (front + suffix)
  let right := pair ∘ Fin.natAdd (front + suffix)
  change
    (nonplanarRowVector f left ≠ 0 ∧
      projectiveRay P.K (nonplanarRowVector f left) =
        projectiveRay P.K (nonplanarRowVector f right)) ↔
    (nonplanarRowVector f left ≠ 0 ∧
      nonplanarRowVector f right ≠ 0 ∧
      projectiveRay P.K (nonplanarRowVector f left) =
        projectiveRay P.K (nonplanarRowVector f right))
  constructor
  · rintro ⟨hleft, heq⟩
    refine ⟨hleft, ?_, heq⟩
    intro hzero
    have hbot :
        projectiveRay P.K (nonplanarRowVector f left) =
          ⊥ := by
      rw [heq, hzero]
      exact projectiveRay_zero P.K
    exact hleft
      ((projectiveRay_eq_bot_iff P.K _).mp hbot)
  · rintro ⟨hleft, _, heq⟩
    exact ⟨hleft, heq⟩

/-- Liu–Meng Lemma 9.1 specialized to the projective-row
relation. This theorem has no finite-frame hypothesis; the resource
is a supplied Mal'tsev operation preserving that relation. -/
theorem rowRayTypes_equal_or_disjoint_of_malTsev
    (P : Statement.Presentation d)
    (f : (Fin ((front + suffix) + 1) → Fin d) → P.K)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmal : IsMalTsev operation)
    (hpreserves : PreservesRelation operation
      (NonplanarNonzeroRowRayRelation P f))
    (left right : Fin front → Fin d) :
    prefixRowClasses
        (fun row : Fin (front + suffix) → Fin d =>
          nonplanarRowVector f row ≠ 0)
        (fun row => projectiveRay P.K
          (nonplanarRowVector f row)) left =
      prefixRowClasses
        (fun row : Fin (front + suffix) → Fin d =>
          nonplanarRowVector f row ≠ 0)
        (fun row => projectiveRay P.K
          (nonplanarRowVector f row)) right ∨
    Disjoint
      (prefixRowClasses
        (fun row : Fin (front + suffix) → Fin d =>
          nonplanarRowVector f row ≠ 0)
        (fun row => projectiveRay P.K
          (nonplanarRowVector f row)) left)
      (prefixRowClasses
        (fun row : Fin (front + suffix) → Fin d =>
          nonplanarRowVector f row ≠ 0)
        (fun row => projectiveRay P.K
          (nonplanarRowVector f row)) right) := by
  have hpair : PreservesRelation operation
      (RowClassPairRelation
        (fun row : Fin (front + suffix) → Fin d =>
          nonplanarRowVector f row ≠ 0)
        (fun row => projectiveRay P.K
          (nonplanarRowVector f row))) := by
    intro a b c ha hb hc
    apply (nonzeroRowRayRelation_iff_rowClassPair P f _).mp
    exact hpreserves a b c
      ((nonzeroRowRayRelation_iff_rowClassPair P f a).mpr ha)
      ((nonzeroRowRayRelation_iff_rowClassPair P f b).mpr hb)
      ((nonzeroRowRayRelation_iff_rowClassPair P f c).mpr hc)
  exact rowClassTypes_equal_or_disjoint_of_malTsev
    (fun row : Fin (front + suffix) → Fin d =>
      nonplanarRowVector f row ≠ 0)
    (fun row => projectiveRay P.K
      (nonplanarRowVector f row))
    operation hmal hpair left right

/-- The row-ray form of Liu–Meng Lemma 9.1 in the evaluator's
numeric-label interface. The operation must preserve the nonzero
row-ray relation, and labels must faithfully name its active rays. -/
theorem rowRayIsPrefixTypePartition_of_malTsev
    (P : Statement.Presentation d)
    (f : (Fin ((front + suffix) + 1) → Fin d) → P.K)
    (label : (Fin (front + suffix) → Fin d) → Fin d)
    (hlabel : ∀ first second,
      nonplanarRowVector f first ≠ 0 →
      nonplanarRowVector f second ≠ 0 →
        (label first = label second ↔
          nonplanarRowRayClass P f first =
            nonplanarRowRayClass P f second))
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmal : IsMalTsev operation)
    (hpreserves : PreservesRelation operation
      (NonplanarNonzeroRowRayRelation P f)) :
    CaiChen.IsPrefixTypePartition
      (fun row : Fin (front + suffix) → Fin d =>
        nonplanarRowVector f row ≠ 0)
      label := by
  have hlabelRaw : ∀ first second,
      nonplanarRowVector f first ≠ 0 →
      nonplanarRowVector f second ≠ 0 →
        (label first = label second ↔
          projectiveRay P.K (nonplanarRowVector f first) =
            projectiveRay P.K (nonplanarRowVector f second)) := by
    intro first second hfirst hsecond
    constructor
    · intro heq
      exact congrArg Subtype.val
        ((hlabel first second hfirst hsecond).mp heq)
    · intro heq
      exact (hlabel first second hfirst hsecond).mpr
        (Subtype.ext heq)
  have hpair : PreservesRelation operation
      (RowClassPairRelation
        (fun row : Fin (front + suffix) → Fin d =>
          nonplanarRowVector f row ≠ 0)
        (fun row => projectiveRay P.K
          (nonplanarRowVector f row))) := by
    intro a b c ha hb hc
    apply (nonzeroRowRayRelation_iff_rowClassPair P f _).mp
    exact hpreserves a b c
      ((nonzeroRowRayRelation_iff_rowClassPair P f a).mpr ha)
      ((nonzeroRowRayRelation_iff_rowClassPair P f b).mpr hb)
      ((nonzeroRowRayRelation_iff_rowClassPair P f c).mpr hc)
  exact CaiChen.isPrefixTypePartition_of_malTsev_rowClasses
    (fun row : Fin (front + suffix) → Fin d =>
      nonplanarRowVector f row ≠ 0)
    (fun row => projectiveRay P.K (nonplanarRowVector f row))
    label hlabelRaw operation hmal hpair

end SymPlGH.Problem
