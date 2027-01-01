module

public import SymPlGH.Paper.Section15Lemma1572WholeListPresented
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightPassage

/-!
# Lemma 15.72(iii), the projection rule with the larger numbering: the presented passage, regrouped

Paragraph *The projection rule with the larger numbering* of Lemma 15.67. When every new code passes the carrier back
through its opened coordinates as its pair and then its cell word (`openedPassV`), the passage `presentedPass` of the
presented coordinates is the old regular frame passing the carrier, then all the pairs, then all the cell words
(`regroupPassV`): the regrouping is unitary and natural for these passages (Lemma 15.17).

* `card_wordOf_regroup`, `regroupMat_coiso`: the regrouping is a unitary;
* `listPass_openedPassV`: the passage back through a list of opened codes is `openedListPassV`;
* `presentedPass_opened`: **`presentedPass` is the old frame, then the pairs, then the cell words**.

Paper: Lemma 15.67 (the projection rule with the larger numbering); Lemma 15.17.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Codes.FrameChain SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace FrameChainRange

section Regroup

variable {F : CodeFamily Bool} {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)]
  (Pcar : ∀ a, F.Carrier (Yl a)) {τ : Type} (I : τ → Type) [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

include eI in
theorem card_wordOf_regroup : ∀ ts : List τ,
    Fintype.card (wordOf I ts) =
      Fintype.card ((Fin ts.length → F.X false × F.X true) × Fine.wordTy Yl (regroupWord lw ts))
  | [] => by
    change Fintype.card Unit = Fintype.card ((Fin 0 → F.X false × F.X true) × Unit)
    simp
  | t :: ts => by
    have ih := card_wordOf_regroup ts
    change Fintype.card (I t × wordOf I ts) =
      Fintype.card ((Fin (ts.length + 1) → F.X false × F.X true) ×
        (Fine.wordTy Yl (lw t) × Fine.wordTy Yl (regroupWord lw ts)))
    rw [Fintype.card_prod, ih, Fintype.card_congr (eI t)]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_succ]
    ring

/-- **The regrouping is a unitary**: an isometry between spaces of the same dimension. -/
theorem regroupMat_coiso (ts : List τ) :
    regroupMat Pcar I lw eI ts * (regroupMat Pcar I lw eI ts)ᴴ = 1 := by
  exact (Matrix.mul_eq_one_comm_of_equiv
    (Fintype.equivOfCardEq (card_wordOf_regroup I lw eI ts))).mp (regroupMat_iso Pcar I lw eI ts)

end Regroup

section Opened

variable {F : CodeFamily Bool} {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)]
  {τ : Type} (I : τ → Type) [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y)
  (XV : ∀ u : Word L, Matrix (Y × Fine.wordTy Yl u) (Fine.wordTy Yl u × Y) ℂ)

/-- **The passage back through a list of opened codes, letter by letter, is `openedListPassV`.** -/
theorem listPass_openedPassV : ∀ ts : List τ,
    FrameChain.listPass (openedPassV I lw eI V XV) ts = openedListPassV I lw eI V XV ts
  | [] => rfl
  | t :: ts => by
    change successiveCablePassage _ (FrameChain.listPass (openedPassV I lw eI V XV) ts) =
      successiveCablePassage _ (openedListPassV I lw eI V XV ts)
    rw [listPass_openedPassV ts]

end Opened

section Present

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y)
  (XV : ∀ u : Word L, Matrix (Y × Fine.wordTy Yl u) (Fine.wordTy Yl u × Y) ℂ)

/-- **The presented passage, regrouped** (Lemma 15.17): when the new codes pass the carrier back as their pairs and
then their cell words, `presentedPass` is the old regular frame passing, then all the pairs, then all the cell words. -/
theorem presentedPass_opened (H0 : ∀ a b, passageBlock (XV .empty) a b = 1)
    (H1 : ∀ u v, XV (.tensor u v) = successiveCablePassage (XV u) (XV v))
    (H2 : ∀ u n, ProbeHalfBraid (slotPairsPass (Fine.wordCar Pcar u) n)ᴴ (XV u) (slotPairsPass V n)) :
    presentedPass F G M C O Pcar lw eI V (openedPassV I lw eI V XV) =
      (successiveCablePassage (F.compPass V O.sort O.res.ι) (regroupPassV lw V XV (newSorts F G M C))).submatrix
        ((Equiv.refl _).prodCongr (presentRegroupEquiv F G M C O lw).symm)
        ((presentRegroupEquiv F G M C O lw).symm.prodCongr (Equiv.refl _)) := by
  unfold presentedPass
  congr 2
  have hn := regroup_natural Pcar I lw eI V XV H0 H1 H2 (newSorts F G M C)
  unfold MatrixPassNatural at hn
  rw [listPass_openedPassV, ← hn, conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc,
    ← Matrix.mul_kronecker_mul, regroupMat_coiso, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.mul_one]

end Present

end FrameChainRange

end SymPlGH.Paper.Section15Steps
