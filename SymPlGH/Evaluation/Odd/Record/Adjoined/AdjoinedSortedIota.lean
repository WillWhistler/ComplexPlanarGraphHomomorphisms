module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedSortedSplit
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentLaws

/-!
# The regular projection of the frame with the pairs in the sorted numbering (Section 15)

See Section 15.

* `sortedWord_iota_comm`: **a map commuting with the regular projection `ι′ ι′ᴴ ⊗ 1` of the frame with the pairs
  `J` (sorted numbering), read with the points of the pairs outside `P` in the word, commutes with the regular
  projection of the frame with the pairs of `P`** (`adjoinedIota_sorted_kron`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd SymPlGH.Decision.Spaces
open scoped Kronecker

variable (F : CodeFamily Bool) (O : OuterOpening F) {J : Type} [Fintype J] [DecidableEq J] (P : J → Prop)
  [DecidablePred P] {W Y : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]

/-- The range projection `M Mᴴ` tensored with two identities, written as a range projection. -/
theorem kron_one_one_range {A B W' Y' : Type} [Fintype B] [Fintype W'] [DecidableEq W'] [Fintype Y']
    [DecidableEq Y'] (M : Matrix A B ℂ) :
    ((M * Mᴴ) ⊗ₖ (1 : Matrix W' W' ℂ)) ⊗ₖ (1 : Matrix Y' Y' ℂ) =
      ((M ⊗ₖ (1 : Matrix W' W' ℂ)) ⊗ₖ (1 : Matrix Y' Y' ℂ)) * ((M ⊗ₖ (1 : Matrix W' W' ℂ)) ⊗ₖ
        (1 : Matrix Y' Y' ℂ))ᴴ := by
  simp only [conjTranspose_kronecker, conjTranspose_one]
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]

/-- **The regular projection passes to the sorted reading**: a map commuting with `ι′ ι′ᴴ ⊗ 1 ⊗ 1` at the pairs `J`
in the sorted numbering, read through `sortedWordEquiv`, commutes with the regular projection at the pairs of `P`
beside the points of the other pairs. -/
theorem sortedWord_iota_comm
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × W) × Y) ℂ)
    (hB : (((adjoinedIota F O J (sortedEnum P) * (adjoinedIota F O J (sortedEnum P))ᴴ) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ
        (1 : Matrix Y Y ℂ)) * X =
      X * (((adjoinedIota F O J (sortedEnum P) * (adjoinedIota F O J (sortedEnum P))ᴴ) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ
        (1 : Matrix Y Y ℂ))) :
    (((adjoinedIota F O {a // P a} (Fintype.equivFin _) * (adjoinedIota F O {a // P a} (Fintype.equivFin _))ᴴ) ⊗ₖ
        (1 : Matrix (({a // ¬ P a} → F.X false × F.X true) × W) (({a // ¬ P a} → F.X false × F.X true) × W) ℂ)) ⊗ₖ
        (1 : Matrix Y Y ℂ)) * X.submatrix (sortedWordEquiv F O P W Y) (sortedWordEquiv F O P W Y) =
      X.submatrix (sortedWordEquiv F O P W Y) (sortedWordEquiv F O P W Y) *
        (((adjoinedIota F O {a // P a} (Fintype.equivFin _) * (adjoinedIota F O {a // P a} (Fintype.equivFin _))ᴴ) ⊗ₖ
          (1 : Matrix (({a // ¬ P a} → F.X false × F.X true) × W) (({a // ¬ P a} → F.X false × F.X true) × W) ℂ))
          ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have k := adjoinedIota_sorted_kron F O P (W := W) (Y := Y)
  rw [kron_one_one_range] at hB ⊢
  have e : ((adjoinedIota F O J (sortedEnum P) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) *
      ((adjoinedIota F O J (sortedEnum P) ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ =
      ((((adjoinedIota F O {a // P a} (Fintype.equivFin _) ⊗ₖ
        (1 : Matrix (({a // ¬ P a} → F.X false × F.X true) × W) (({a // ¬ P a} → F.X false × F.X true) × W) ℂ)) ⊗ₖ
        (1 : Matrix Y Y ℂ)) * ((adjoinedIota F O {a // P a} (Fintype.equivFin _) ⊗ₖ
        (1 : Matrix (({a // ¬ P a} → F.X false × F.X true) × W) (({a // ¬ P a} → F.X false × F.X true) × W) ℂ)) ⊗ₖ
        (1 : Matrix Y Y ℂ))ᴴ)).submatrix (sortedWordEquiv F O P W Y).symm (sortedWordEquiv F O P W Y).symm := by
    rw [k, conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  rw [e] at hB
  set Q := ((adjoinedIota F O {a // P a} (Fintype.equivFin _) ⊗ₖ
    (1 : Matrix (({a // ¬ P a} → F.X false × F.X true) × W) (({a // ¬ P a} → F.X false × F.X true) × W) ℂ)) ⊗ₖ
    (1 : Matrix Y Y ℂ)) * ((adjoinedIota F O {a // P a} (Fintype.equivFin _) ⊗ₖ
    (1 : Matrix (({a // ¬ P a} → F.X false × F.X true) × W) (({a // ¬ P a} → F.X false × F.X true) × W) ℂ)) ⊗ₖ
    (1 : Matrix Y Y ℂ))ᴴ with hQ
  have eQ : Q = (Q.submatrix (sortedWordEquiv F O P W Y).symm (sortedWordEquiv F O P W Y).symm).submatrix
      (sortedWordEquiv F O P W Y) (sortedWordEquiv F O P W Y) := by
    rw [Matrix.submatrix_submatrix]
    simp
  rw [eQ, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hB]


namespace FrameChain

variable {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  {k' : ℕ} (R'' : C.FrameResolution k') {c : Matrix (Y × C.frameCode.H) (C.frameCode.H × Y) ℂ}
  {Jp : Matrix (Fin k' × Y) (Fin k' × Y) ℂ} {Gm : Matrix (C.frameCode.H × Y) (C.frameCode.H × Y) ℂ}

/-- **The lift, read with the points of rank `> 0` in the word, commutes with the regular projection of the frame
with the bundle pairs** (`adjoinedLift_comm_iota`, `sortedWord_iota_comm`; `Coords.newEnum = sortedEnum RankZero`). -/
theorem adjoinedLift_sorted_iota (hG : Record.FullPowerRep C.fullMul c R''.ι Jp Gm) :
    (((adjoinedIota F O {a // C.RankZero a} (Fintype.equivFin _) *
        (adjoinedIota F O {a // C.RankZero a} (Fintype.equivFin _))ᴴ) ⊗ₖ
        (1 : Matrix (({a // ¬ C.RankZero a} → F.X false × F.X true) × Fine.wordTy Yl (newCellWord F G M C lw))
          (({a // ¬ C.RankZero a} → F.X false × F.X true) × Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
        (1 : Matrix Y Y ℂ)) *
        (adjoinedLift F G M C O Pcar emb lw eI Gm).submatrix
          (sortedWordEquiv F O C.RankZero (Fine.wordTy Yl (newCellWord F G M C lw)) Y)
          (sortedWordEquiv F O C.RankZero (Fine.wordTy Yl (newCellWord F G M C lw)) Y) =
      (adjoinedLift F G M C O Pcar emb lw eI Gm).submatrix
          (sortedWordEquiv F O C.RankZero (Fine.wordTy Yl (newCellWord F G M C lw)) Y)
          (sortedWordEquiv F O C.RankZero (Fine.wordTy Yl (newCellWord F G M C lw)) Y) *
        (((adjoinedIota F O {a // C.RankZero a} (Fintype.equivFin _) *
          (adjoinedIota F O {a // C.RankZero a} (Fintype.equivFin _))ᴴ) ⊗ₖ
          (1 : Matrix (({a // ¬ C.RankZero a} → F.X false × F.X true) × Fine.wordTy Yl (newCellWord F G M C lw))
            (({a // ¬ C.RankZero a} → F.X false × F.X true) × Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) ⊗ₖ
          (1 : Matrix Y Y ℂ)) :=
  sortedWord_iota_comm F O C.RankZero _ (adjoinedLift_comm_iota F G M C O Pcar emb lw eI R'' hG)

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
