module

public import SymPlGH.Evaluation.Odd.Record.CompJCoordPlace
public import SymPlGH.Evaluation.Odd.Codes.CoordMidHerm
public import SymPlGH.Evaluation.Odd.Codes.CoordPointActDagger
public import SymPlGH.Evaluation.Odd.Codes.PassageAnnihilator
public import SymPlGH.Evaluation.Odd.Codes.CoordPointGram

/-!
# The action by places of a COPY code from the Gram law of its point actions (Lemma 15.17)

Lemma 15.17 (the product), Lemma 15.17 (the positive partial trace of the projection onto
`J`: `v v^* = n I`), Lemma 15.17.

On an opening of a COPY code, an action `A` carrying the product and the half square of the passage through the
first letter, with the unit law of its passed partitions, is an action by places as soon as the point actions satisfy
the Gram law `Σ_y Q_y Q_yᴴ = κ 1` with `κ = 1` (`CodeOpening.pointAction_placeAction_of_gram`): the unit law of a COPY
code makes the passed partitions sum to `1`, so the trace count of the point actions is `κ` times the trace of `1`.
With the product law of the point actions the Gram law for any `κ` suffices
(`CodeOpening.pointAction_placeAction_of_coisometry`), through the Hermitian point actions of a coisometric family. For
an action scaled by `s`, the Gram law scales by `s s̄` (`coordPointAct_smul_gram`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word
open scoped Kronecker

section Scale

variable {W H Y : Type} [Fintype W] [DecidableEq W] [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]

/-- The point actions of a scaled action are scaled. -/
theorem coordPointAct_smul_act {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    (i : Matrix W H ℂ) (s : ℂ) (A : W → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (y : H) :
    coordPointAct i (fun w => s • A w) y = s • coordPointAct i A y := by
  unfold coordPointAct
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [smul_comm]

/-- **The Gram law of a scaled action**: `Σ_y (s Q_y)(s Q_y)ᴴ = (s s̄ κ) 1` from `Σ_y Q_y Q_yᴴ = κ 1`. -/
theorem coordPointAct_smul_gram {Y₁ Y₂ : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]
    (i : Matrix W H ℂ) (s : ℂ) (A : W → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (κ : ℂ)
    (hM : ∑ y, coordPointAct i A y * (coordPointAct i A y)ᴴ = κ • (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ)) :
    ∑ y, coordPointAct i (fun w => s • A w) y * (coordPointAct i (fun w => s • A w) y)ᴴ =
      (s * star s * κ) • (1 : Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) := by
  simp only [coordPointAct_smul_act, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← Finset.smul_sum, hM, smul_smul]
  first | refine congrArg (fun t => t • _) ?_ | congr 1
  ring

end Scale

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

variable {N : FrobNewCodes S} {J : N.τ} {X : Type} [Fintype X] [DecidableEq X]

end SymPlGH.Evaluation.Odd.Record
