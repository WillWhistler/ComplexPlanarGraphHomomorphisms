module

public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedMergeRight
public import SymPlGH.Evaluation.Odd.Fine.BankCompression

/-!
# The summands are members of the opened bank of the old frame (Lemmas 15.16 and 15.17)

Lemma 15.16 (a supported actual map is the restriction of an actual map to the ranges of actual
orthogonal projections at its two ends), Lemma 15.17 (the `c`-summand of `F_R(X_)` is the transported
`X^c` over `R`); Section 13.

For a bank of frame matrices of the old frame on the words, two words `a`, `b` and a map `X` of the frame with the
pairs beside them:

* `pairsSummand_eq_zero_of_raw`: the summand `J_c` vanishes with the merged map `X_c`;
* `pairsSummand_mem_compress`: **when `X_c` is a member at the tensor of the two words, the summand `J_c = cmp X_c` is
  a member of the opened bank**, for `X` commuting with the left multiplications, the regular projection and the right
  actions of the frame with the pairs, the passages being natural for the raw merges.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

section Member

variable (F : CodeFamily Bool) (O : OuterOpening F) (J : Type) [Fintype J] [DecidableEq J] (e : J ≃ Fin
    (Fintype.card J))

variable {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ} (hV : Fine.CornerData O.res.refAlg V)
  (hp : V * Vᴴ ∈ O.res.refAlg) {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)]
  (Pl : ∀ a, F.Carrier (Yl a))
  (pass : ∀ w : Word L, Fine.PassesCarrier (F.compMulOf O.sort O.res.ι) O.res.unitCol
    (F.compPass (Fine.wordCar Pl w) O.sort O.res.ι) (V * Vᴴ))

/-- **The summand of a merged member is a member of the opened bank** (Lemmas 15.16 and 15.17): for `X` commuting with
the left multiplications, the regular projection and the right actions of the frame with the pairs beside the words
`a`, `b`, the passages being natural for the raw merges, `J_c = cmp X_c` is in the compression of the bank when `X_c`
is a member at the tensor of the two words. -/
theorem pairsSummand_mem_compress (B : Fine.FrameBank (sort := O.sort) (Y := Yl) Pl) (a b : Word L)
    (X : Matrix ((F.Tup (adjoinedSort F O (Fintype.card J)) × Fine.wordTy Yl a) × Fine.wordTy Yl b)
      ((F.Tup (adjoinedSort F O (Fintype.card J)) × Fine.wordTy Yl a) × Fine.wordTy Yl b) ℂ)
    (c : J → PositionPair F O)
    (hL : ∀ y : F.Tup (adjoinedSort F O (Fintype.card J)) → ℂ,
      ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl a) (Fine.wordTy Yl a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl b) (Fine.wordTy Yl b) ℂ)) * X =
        X * ((leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl a) (Fine.wordTy Yl a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl b) (Fine.wordTy Yl b) ℂ)))
    (hB : (((adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ) ⊗ₖ (1 : Matrix (Fine.wordTy Yl a) (Fine.wordTy Yl a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl b) (Fine.wordTy Yl b) ℂ)) * X =
      X * (((adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ) ⊗ₖ (1 : Matrix (Fine.wordTy Yl a) (Fine.wordTy Yl a) ℂ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl b) (Fine.wordTy Yl b) ℂ)))
    (hnat : F.framePassage ((Fine.wordCar Pl a).tensor (Fine.wordCar Pl b)) (adjoinedSort F O (Fintype.card J)) *
        (rawAdjoinedMerge F O J e c ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl a × Fine.wordTy Yl b) (Fine.wordTy Yl a × Fine.wordTy Yl b) ℂ)) =
      ((1 : Matrix (Fine.wordTy Yl a × Fine.wordTy Yl b) (Fine.wordTy Yl a × Fine.wordTy Yl b) ℂ) ⊗ₖ
          rawAdjoinedMerge F O J e c) * F.framePassage ((Fine.wordCar Pl a).tensor (Fine.wordCar Pl b)) O.sort)
    (hR : ∀ y : F.Tup (adjoinedSort F O (Fintype.card J)) → ℂ,
      X.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
          ((F.framePassage ((Fine.wordCar Pl a).tensor (Fine.wordCar Pl b)) (adjoinedSort F O (Fintype.card J)))ᴴ *
            ((1 : Matrix (Fine.wordTy Yl a × Fine.wordTy Yl b) (Fine.wordTy Yl a × Fine.wordTy Yl b) ℂ) ⊗ₖ
              rightMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y) *
            F.framePassage ((Fine.wordCar Pl a).tensor (Fine.wordCar Pl b)) (adjoinedSort F O (Fintype.card J))) =
        ((F.framePassage ((Fine.wordCar Pl a).tensor (Fine.wordCar Pl b)) (adjoinedSort F O (Fintype.card J)))ᴴ *
            ((1 : Matrix (Fine.wordTy Yl a × Fine.wordTy Yl b) (Fine.wordTy Yl a × Fine.wordTy Yl b) ℂ) ⊗ₖ
              rightMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) y) *
            F.framePassage ((Fine.wordCar Pl a).tensor (Fine.wordCar Pl b)) (adjoinedSort F O (Fintype.card J))) *
          X.submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm)
    (hM : pairsRaw F O J e X c ∈ B.mem (.tensor a b) (.tensor a b)) :
    pairsSummand F O J e X c ∈ (Fine.FrameBank.compress O.res hV hp Pl pass B).mem (.tensor a b) (.tensor a b) := by
  have bim := pairsSummand_isBimMat F O J e hV hp ((Fine.wordCar Pl a).tensor (Fine.wordCar Pl b)) (pass (.tensor a b))
    X c hL hB hnat hR
  rw [pairsSummand_eq_cmp] at bim ⊢
  exact Fine.FrameBank.mem_compress B hM (pairsRaw_regular F O J e X hB c) bim

end Member

end SymPlGH.Evaluation.Odd
