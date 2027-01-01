module

public import SymPlGH.Problem.CaiChen.CaiChenPrimeBOOriginalTransport
public import SymPlGH.Problem.CaiChen.CaiChenBlockRankOneTypePartition

/-!
# Structural consequences of prime-purified global BO

One prime-purified BO witness for every generated table supplies the
block-rank-one resource used by the common Mal'tsev construction.
The row detector supplies the missing PP row-equivalence relation,
and the finite class theorem then yields Type Partition
for a faithful numeric ray label.
-/

@[expose] public section

namespace SymPlGH.Problem

variable {d n : ℕ}

/-- Global block orthogonality gives block rank-one purifications. -/
theorem HasPrimePurifiedGlobalBO.block_rank_one_purifications
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPrimePurifiedGlobalBO P L) :
    HasBlockRankOnePurifications P L := by
  intro arity f hf
  obtain ⟨pure, hpure, hblock, _⟩ := hBO arity f hf
  have hcompatible := primeGroupPurification_rootCompatible
    P (presentationComplexEmbedding P)
      (fun _ : Unit => arity) (singletonRowFamily f)
      pure hpure
  refine ⟨fun assignment => pure (f assignment), ?_, hblock⟩
  intro assignment
  constructor
  · intro hvalue
    exact hcompatible.2.1 () assignment hvalue
  · intro hpureValue hzero
    exact hpureValue (by simp [hzero, hcompatible.1])

/-- Under prime-purified global Block Orthogonality, the language has a common Mal'tsev
    polymorphism. -/
theorem HasPrimePurifiedGlobalBO.commonMalTsev
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPrimePurifiedGlobalBO P L) :
    ∃ operation : Fin d → Fin d → Fin d → Fin d,
      IsMalTsev operation ∧
      ∀ (arity : ℕ)
        (relation : (Fin arity → Fin d) → Prop),
        NonplanarPPRelation P L arity relation →
          PreservesRelation operation relation := by
  exact NonplanarRealizable.commonMalTsev_for_pp_of_blockRankOne
    P L (hBO.block_rank_one_purifications P L)

/-- Under prime-purified global Block Orthogonality, every realizable function has a row ray type
    partition. -/
theorem NonplanarRealizable.rowRayTypePartition_of_primeGlobalBO
    (P : Statement.Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPrimePurifiedGlobalBO P L)
    {f : (Fin (n + 1) → Fin d) → P.K}
    (hf : NonplanarRealizable L (n + 1) f)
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
  exact NonplanarRealizable.rowRayIsPrefixTypePartition_of_blockRankOne_pp
    P L (hBO.block_rank_one_purifications P L)
      (hf.nonzeroRowRayRelation_pp_of_primeGlobalBO P L hBO)
      label hlabel

end SymPlGH.Problem
