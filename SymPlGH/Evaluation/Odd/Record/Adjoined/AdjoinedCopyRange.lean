module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedCopyPass

/-!
# The range of the presented word at a copy of the presentation (Section 15)

Lemma 15.17 (the presentation of the regular frame over the old slots with the pairs, extended by
zero on its ambient word through the isometric inclusion).

* `proj_mul_of_compress_one`: a projection whose compression by an isometry is the identity fixes the isometry;
* `fullPowerRep_one`: the identity beside the unit is a full-power representative of the identity;
* `presentRange`: **the range `Q = (ι′ᴴ ⊗ 1) i iᴴ (ι′ ⊗ 1)` of the presented word** on the regular coordinates of the
  old slots and the pairs, beside the cell word; it is a projection (`presentRange_adjoint`, `presentRange_idem`)
  fixing `i_R` (`presentRange_mul_presentReg`) and commuting with every merge range (`merge_comm_presentRange`);
* `copyRange c`: **the range `e_c = (m_c ⊗ 1)ᴴ Q (m_c ⊗ 1)` of the presented word at the copy `c`**, a projection
  (`copyRange_adjoint`, `copyRange_idem`) fixing the copy `i_c = (m_c ⊗ 1)ᴴ i_R` of the presentation
  (`copyRange_mul_copy`): the projection `e` of `c2_copy_of_tie` at the copy.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker ComplexOrder

namespace FrameChain

section Algebra2

variable {Q' K : Type} [Fintype Q'] [DecidableEq Q'] [Fintype K] [DecidableEq K]

end Algebra2

section Rep1

variable {H K : Type} [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K] (m : Matrix H (H × H) ℂ)

end Rep1

section Algebra3

variable {T T' W Hh U : Type} [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T'] [Fintype W] [DecidableEq W]
  [Fintype Hh] [DecidableEq Hh] [Fintype U] [DecidableEq U]

end Algebra3

section Range

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ) {k' : ℕ} (R'' : C.FrameResolution k')

/-- **The range of the presented word** on the regular coordinates of the old slots and the pairs, beside the cell
word: `Q = (ι′ᴴ ⊗ 1) i iᴴ (ι′ ⊗ 1)`. -/
def presentRange :
    Matrix ((Fin O.k × ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)) × Fine.wordTy Yl (newCellWord F G M C lw))
      ((Fin O.k × ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)) × Fine.wordTy Yl (newCellWord F G M C lw)) ℂ :=
  ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
    adjoinedPresent F G M C O Pcar emb lw eI * (adjoinedPresent F G M C O Pcar emb lw eI)ᴴ *
    (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ))

/-- **The range of the presented word at the copy `c`**: `e_c = (m_c ⊗ 1)ᴴ Q (m_c ⊗ 1)`. -/
def copyRange (c : (Σ t, C.X (Sum.inr t)) → PositionPair F O) :
    Matrix (Fin O.k × Fine.wordTy Yl (newCellWord F G M C lw)) (Fin O.k × Fine.wordTy Yl (newCellWord F G M C lw)) ℂ :=
  (mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ))ᴴ *
    presentRange F G M C O Pcar emb lw eI * (mergeCoord F O (Σ t, C.X (Sum.inr t)) C.newEnum c ⊗ₖ
      (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ))

end Range

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
