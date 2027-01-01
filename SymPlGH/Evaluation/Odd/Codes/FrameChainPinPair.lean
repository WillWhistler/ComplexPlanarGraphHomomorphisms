module

public import SymPlGH.Evaluation.Odd.Codes.FrameChainPins
public import SymPlGH.Evaluation.Odd.Fine.PinPairProduct

/-!
# The chain of the old reference sends a pin of the last two slots to the product of the images of its points
Lemmas 15.17 and 13.19

Lemmas 15.17 and 13.19 (the
slot embedding `γ_x`).

The pin of a point at the first (last) of the last two slots of the opening is the pin of that slot at the point
(`FrameChain.pinColL_eq_pinCol`, `FrameChain.pinColR_eq_pinCol`). With `frameChainOf_pinCol`, the chain sends the pin
of a point pair `t` at the last two slots to the frame product of the slot embeddings of its two points at their
frame points (`FrameChain.frameChainOf_pairPinCol`): the realized pin `R(K p_t)` is the product of the right
multiplications by the two old images.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

namespace FrameChain

open SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G)
  (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)

/-- **The pin of a point at the first of the last two slots is the pin of that slot at the point.** -/
theorem pinColL_eq_pinCol (t : F.Tup (Fine.lastTwo O.sort)) (y : F.X (O.sort (Fin.natAdd O.n 0)))
    (hy : (⟨O.sort (Fin.natAdd O.n 0), y⟩ : Σ s, F.X s) = ⟨Fine.lastTwo O.sort 0, t 0⟩) :
    Fine.pinColL O.sort t = pinCol F O (Fin.natAdd O.n 0) y := by
  ext x u
  rw [Fine.pinColL_apply, pinCol, Matrix.of_apply, slotPoint]
  have he := Fine.sectorEmb_cellTup F O.sort x 0
  simp only [CodeFamily.sectorEmb] at he
  have key : Fine.cellTup F O.sort x 0 = t 0 ↔ x (Fin.natAdd O.n 0) = y := by
    constructor
    · intro h
      have h2 : (⟨O.sort (Fin.natAdd O.n 0), x (Fin.natAdd O.n 0)⟩ : Σ s, F.X s) =
          ⟨O.sort (Fin.natAdd O.n 0), y⟩ := by rw [← he, h, hy]
      exact sigma_mk_injective h2
    · intro h
      have h2 : (⟨Fine.lastTwo O.sort 0, Fine.cellTup F O.sort x 0⟩ : Σ s, F.X s) =
          ⟨Fine.lastTwo O.sort 0, t 0⟩ := by rw [he, h, hy]
      exact sigma_mk_injective h2
  exact if_congr key rfl rfl

/-- **The pin of a point at the last slot is the pin of that slot at the point.** -/
theorem pinColR_eq_pinCol (t : F.Tup (Fine.lastTwo O.sort)) (y : F.X (O.sort (Fin.natAdd O.n 1)))
    (hy : (⟨O.sort (Fin.natAdd O.n 1), y⟩ : Σ s, F.X s) = ⟨Fine.lastTwo O.sort 1, t 1⟩) :
    Fine.pinColR O.sort t = pinCol F O (Fin.natAdd O.n 1) y := by
  ext x u
  rw [Fine.pinColR_apply, pinCol, Matrix.of_apply, slotPoint]
  have he := Fine.sectorEmb_cellTup F O.sort x 1
  simp only [CodeFamily.sectorEmb] at he
  have key : Fine.cellTup F O.sort x 1 = t 1 ↔ x (Fin.natAdd O.n 1) = y := by
    constructor
    · intro h
      have h2 : (⟨O.sort (Fin.natAdd O.n 1), x (Fin.natAdd O.n 1)⟩ : Σ s, F.X s) =
          ⟨O.sort (Fin.natAdd O.n 1), y⟩ := by rw [← he, h, hy]
      exact sigma_mk_injective h2
    · intro h
      have h2 : (⟨Fine.lastTwo O.sort 1, Fine.cellTup F O.sort x 1⟩ : Σ s, F.X s) =
          ⟨Fine.lastTwo O.sort 1, t 1⟩ := by rw [he, h, hy]
      exact sigma_mk_injective h2
  exact if_congr key rfl rfl

variable {k' : ℕ} (R'' : C.FrameResolution k')

/-- **The chain of the old reference sends a pin of the last two slots to the frame product of the images of its two
points** (Lemmas 15.17 and 13.19): `K p_t = L_(γ_R(t 1)) γ_L(t 0)`, `γ_j(y)` the slot embedding of `y` at the frame
point of the slot `j`, when the last two codes cross literally. -/
theorem frameChainOf_pairPinCol
    (hlit : ∀ e i, passageBlock (F.cross (Fine.lastTwo O.sort 1) (Fine.lastTwo O.sort 0)) e i =
      if e = i then 1 else 0)
    (t : F.Tup (Fine.lastTwo O.sort)) (yL : F.X (O.sort (Fin.natAdd O.n 0))) (yR : F.X (O.sort (Fin.natAdd O.n 1)))
    (hL : (⟨O.sort (Fin.natAdd O.n 0), yL⟩ : Σ s, F.X s) = ⟨Fine.lastTwo O.sort 0, t 0⟩)
    (hR : (⟨O.sort (Fin.natAdd O.n 1), yR⟩ : Σ s, F.X s) = ⟨Fine.lastTwo O.sort 1, t 1⟩) :
    (frameChainOf F G M C O R'').K * Fine.pairPinCol O.res t =
      frobeniusLeftAction (C.compMul R''.ι)
          ((Jw F G M C R'')ᴴ * Matrix.of fun (z : (F.toFrob.sum G M).word C.frameWord) (_ : Unit) =>
            C.gmat (Sum.inl (O.sort (Fin.natAdd O.n 1))) (slotFramePoint F G M C O (Fin.natAdd O.n 1)) z yR) *
        ((Jw F G M C R'')ᴴ * Matrix.of fun (z : (F.toFrob.sum G M).word C.frameWord) (_ : Unit) =>
            C.gmat (Sum.inl (O.sort (Fin.natAdd O.n 0))) (slotFramePoint F G M C O (Fin.natAdd O.n 0)) z yL) := by
  rw [Fine.RefChain.K_pairPinCol O.res (frameChainOf F G M C O R'') hlit t,
    pinColL_eq_pinCol F O t yL hL, pinColR_eq_pinCol F O t yR hR,
    frameChainOf_pinCol F G M C O (newWord F G M C) (newWord_disjoint F G M C O) R'' (Fin.natAdd O.n 0) yL,
    frameChainOf_pinCol F G M C O (newWord F G M C) (newWord_disjoint F G M C O) R'' (Fin.natAdd O.n 1) yR]

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
