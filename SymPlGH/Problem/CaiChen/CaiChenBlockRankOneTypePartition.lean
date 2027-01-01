module

public import SymPlGH.Problem.CaiChen.CaiChenBlockRankOneMalTsev
public import SymPlGH.Problem.CaiChen.CaiChenRowRayTypePartition

/-!
# Block-rank-one route to numeric Type Partition

The common Mal'tsev operation obtained from block-rank-one
purifications yields the evaluator's Type Partition premise as soon
as the nonzero row-ray relation has been realized in the
equality-free primitive-positive support closure. That last
realization is an explicit resource here.
-/

@[expose] public section

namespace SymPlGH.Problem

variable {d n : ℕ}

/-- The generated-support Mal'tsev theorem and Liu–Meng Lemma 9.1
give Type Partition for faithfully named nonzero row rays. The
primitive-positive description of row equivalence is supplied. -/
theorem NonplanarRealizable.rowRayIsPrefixTypePartition_of_blockRankOne_pp
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hblock : HasBlockRankOnePurifications P L)
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hpp : NonplanarPPRelation P L (n + n)
      (NonplanarNonzeroRowRayRelation P f))
    (label : (Fin n → Fin d) → Fin d)
    (hlabel : ∀ first second,
      nonplanarRowVector f first ≠ 0 →
      nonplanarRowVector f second ≠ 0 →
        (label first = label second ↔
          nonplanarRowRayClass P f first =
            nonplanarRowRayClass P f second)) :
    CaiChen.IsPrefixTypePartition
      (fun row : Fin n → Fin d =>
        nonplanarRowVector f row ≠ 0)
      label := by
  obtain ⟨operation, hmal, hpreserves⟩ :=
    NonplanarRealizable.commonMalTsev_for_pp_of_blockRankOne
      P L hblock
  exact rowRayIsPrefixTypePartition_of_malTsev
    (front := n) (suffix := 0)
    P f label hlabel operation hmal
      (hpreserves (n + n)
        (NonplanarNonzeroRowRayRelation P f) hpp)

end SymPlGH.Problem
