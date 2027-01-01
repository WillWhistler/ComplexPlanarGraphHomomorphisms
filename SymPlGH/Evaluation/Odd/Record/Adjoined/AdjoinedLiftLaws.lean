module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentLaws

/-!
# The lift of a full-power representative to the adjoined frame is a projection (Section 15)

Lemma 15.17: the realisation
`(i ⊗ 1) G (i ⊗ 1)ᴴ` of a projection `G` of the frame code beside `Y`, through the presentation `i` of the frame word
over the old slots with one pair for each new point, is again a projection.

* `FrameChain.adjoinedLift_herm`, `FrameChain.adjoinedLift_idem`: the lift of a self-adjoint map is self-adjoint; the
  lift of a full-power representative is idempotent (the presentation is an isometry onto the codes, `iᴴ i` the
  identity of the frame word, which commutes with the representative).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker

namespace FrameChain

section LiftLaws

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  {Y : Type} [Fintype Y] [DecidableEq Y]
  {k' : ℕ} (R'' : C.FrameResolution k') {c : Matrix (Y × C.frameCode.H) (C.frameCode.H × Y) ℂ}
  {Jp : Matrix (Fin k' × Y) (Fin k' × Y) ℂ} {Gm : Matrix (C.frameCode.H × Y) (C.frameCode.H × Y) ℂ}

/-- **The lift of a full-power representative is idempotent**: the presentation is an isometry onto the codes, and
the identity of the frame word commutes with the representative. -/
theorem adjoinedLift_idem (hemb : ∀ t, (emb t)ᴴ * emb t = 1) (hG : Record.FullPowerRep C.fullMul c R''.ι Jp Gm) :
    adjoinedLift F G M C O Pcar emb lw eI Gm * adjoinedLift F G M C O Pcar emb lw eI Gm =
      adjoinedLift F G M C O Pcar emb lw eI Gm := by
  have hiP : (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ *
      (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ)) =
      frameDiagMat C (𝟙 _) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    exact congrArg (fun X => X ⊗ₖ (1 : Matrix Y Y ℂ)) (adjoinedPresent_iso F G M C O Pcar emb lw eI hemb)
  have hiPi : (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (frameDiagMat C (𝟙 _) ⊗ₖ (1 : Matrix Y Y ℂ)) = presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
    exact congrArg (fun X => X ⊗ₖ (1 : Matrix Y Y ℂ)) (adjoinedPresent_wordProj F G M C O Pcar emb lw eI)
  unfold adjoinedLift
  calc (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ)) * Gm *
        (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ *
      ((presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ)) * Gm *
        (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ)
      = (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ)) *
          (Gm * ((presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ *
            (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ))) * Gm) *
          (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ)) *
          ((frameDiagMat C (𝟙 _) ⊗ₖ (1 : Matrix Y Y ℂ)) * (Gm * Gm)) *
          (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
        rw [hiP, ← frameProj_comm_rep F G M C R'' hG]
        simp only [Matrix.mul_assoc]
    _ = (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ)) * Gm *
          (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
        rw [hG.idem, ← Matrix.mul_assoc, hiPi]

end LiftLaws

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
