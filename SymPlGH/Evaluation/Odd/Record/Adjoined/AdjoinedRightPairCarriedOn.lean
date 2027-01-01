module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightPairCarried
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedBundleRightCarried

/-!
# The pairs of the codes of a predicate act from the right through the presentation (Section 15)

See Section 15.

* `FrameChain.pairRightCarriedOn`: for maps `rel t` from the points of a pair to the new codes satisfying the right
  relation `RelRightOn B` at the codes satisfying `B` and `RelCrossBack` at all codes, with images in the codes, the
  functions of the pairs at the codes satisfying `B` act from the right through the presentation
  (`FrameChain.PairRightCarriedOn`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

namespace FrameChain

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  (lw : τ → Word L)
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ)

/-- **The functions of the pairs of the codes satisfying `B` act from the right through the presentation**
(Lemma 15.17, right half): for maps `rel t` satisfying `RelRight` at the codes satisfying `B` and `RelCrossBack`, with
images in the codes, every function of a pair at such a code, acting from the right through the inverse passage of the
frame through the cell word of the new points, is carried by the presentation to the right multiplication of the frame
word, at the place of the new point of the pair, by the image of the function. -/
theorem pairRightCarriedOn {B : τ → Prop} (hR : RelRightOn F G Pcar emb lw eI rel B)
    (hCB : RelCrossBack F G Pcar emb lw eI rel) (hP : ∀ t, (G.code t).P * rel t = rel t) :
    PairRightCarriedOn F G M C O Pcar lw emb eI rel B := by
  intro jj ζ hq hfw hB
  have hy : (fun z => ζ ((adjoinedTupEquiv F O (Fintype.card (Σ t, C.X (Sum.inr t))) z).2 jj)) = fun z =>
      ∑ q, ζ q * (if (adjoinedTupEquiv F O (Fintype.card (Σ t, C.X (Sum.inr t))) z).2 jj = q then 1 else 0) := by
    funext z
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hξ : (fun a => (rel (newPoint F G M C jj).1 *ᵥ ζ) ((newCodePt F G M (newPoint F G M C jj).1).symm a)) =
      fun a => ∑ q, ζ q * rel (newPoint F G M C jj).1 ((newCodePt F G M (newPoint F G M C jj).1).symm a) q := by
    funext a
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun q _ => mul_comm _ _
  rw [hy, hξ, rightActM_sum_smul, placeMulR_sum_smul, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul,
    presentFrame_rightMul_pairPt F G M C O Pcar emb lw eI rel hR hCB hP jj hB q hq hfw]

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
