module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedCopyMerges

/-!
# The cable of the frame with the pairs over copies of the old cable is natural for the compression (Lemma 15.17)

See Lemma 15.17.

* `pairsCable_natural_of_merges_copies`: **a cable `Old′` of the frame with the pairs carrying every merge `m_c ⊗ 1`
  to a copy `Old c` of the old cable is natural for the compression `J′` of a map commuting with the left
  multiplications of the frame**, when every copy `Old c` is natural for the summand `J_c` at its own position pairs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable (F : CodeFamily Bool) (O : OuterOpening F) (J : Type) [Fintype J] [DecidableEq J] (e : J ≃ Fin
    (Fintype.card J))
  {W Y : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]

/-- **The cable of the frame with the pairs over copies of the old cable is natural for the compression**
(Section 15): if a cable `Old′` of the frame with the pairs carries every merge `m_c ⊗ 1` to a copy
`Old c` of the old cable, `Old′ (1 ⊗ (m_c ⊗ 1)) = ((m_c ⊗ 1) ⊗ 1) Old c`, and every `Old c` is natural for the
summand `J_c` of the compression `J′` of a map `X` commuting with the left multiplications of the frame, then `Old′`
is natural for `J′`, the words read as their tensor. -/
theorem pairsCable_natural_of_merges_copies {Xh : Type} [Fintype Xh] [DecidableEq Xh]
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ)
    (hX : ∀ y : F.Tup (adjoinedSort F O (Fintype.card J)) → ℂ,
      ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ
          (1 : Matrix Y Y ℂ)) * X =
        X * ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ
          (1 : Matrix Y Y ℂ)))
    (Old : (J → PositionPair F O) → Matrix ((Fin O.k × (W × Y)) × Xh) (Xh × (Fin O.k × (W × Y))) ℂ)
    (Old' : Matrix (((Fin O.k × (J → F.X false × F.X true)) × (W × Y)) × Xh)
      (Xh × ((Fin O.k × (J → F.X false × F.X true)) × (W × Y))) ℂ)
    (merge : ∀ c : J → PositionPair F O,
      Old' * ((1 : Matrix Xh Xh ℂ) ⊗ₖ (mergeCoord F O J e c ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ))) =
        ((mergeCoord F O J e c ⊗ₖ (1 : Matrix (W × Y) (W × Y) ℂ)) ⊗ₖ (1 : Matrix Xh Xh ℂ)) * Old c)
    (rule : ∀ c : J → PositionPair F O,
      Old c * ((1 : Matrix Xh Xh ℂ) ⊗ₖ pairsSummand F O J e X c) =
        (pairsSummand F O J e X c ⊗ₖ (1 : Matrix Xh Xh ℂ)) * Old c) :
    Old' * ((1 : Matrix Xh Xh ℂ) ⊗ₖ pairsCompressAssoc F O J e X) =
      (pairsCompressAssoc F O J e X ⊗ₖ (1 : Matrix Xh Xh ℂ)) * Old' := by
  rw [pairsCompressAssoc_eq_sum F O J e X hX]
  exact cable_natural_of_merges_copies Old Old' (fun c => mergeCoord F O J e c) (mergeCoord_adjoint_mul F O J e)
    (mergeCoord_sum F O J e) merge (fun c => pairsSummand F O J e X c) rule

end SymPlGH.Evaluation.Odd
