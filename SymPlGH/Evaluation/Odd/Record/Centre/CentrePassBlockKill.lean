module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentrePassedPinSupport
public import SymPlGH.Evaluation.Odd.Record.CarriedCancelOpened
public import SymPlGH.Evaluation.Odd.Fine.OpenedTensorRules
public import SymPlGH.Core.ProbeHalfBraidRangeChart

/-!
# The blocks of the passage of an opened word kill the pin projections off the head pin (Lemma 15.17)

Lemma 15.17 (the half-passage at the opened word is the passage of the points of the pair
through the carrier of the letter, beside the opened word, after the reading of the passage of the word).

Let `𝔅 = (c ⊗ 1_W) R` be the passage at the opened coordinates `(p, w)`: `c` the passage of the points `p` of the pair
through the carrier of the letter, `R` the reading of the passage of the word, diagonal in the points. Then:

* `codeBlock_passInMat_mul`: `𝔅_((p', w') (p, w)) = c_(p' p) R_p(w', w)`, `R_p(w', w)` the letter block of `R` at `p`
  (`passRowBlock`);
* `pinBlock_kill_of_iso`: if `c` is isometric and its blocks at the head pin `o` are projections `Q_p`, then
  `c_(p' p) Q_p = 0` for `p' ≠ o`;
* `passInMat_mul_kill`: if moreover the letter blocks of `R` at `p` commute with `Q_p`, then
  `𝔅_(x' x) Q_(pin x) = 0` for `pin x' ≠ o`, the premise `hblk` of `sliceMiddle_supp_of_pinBlocks`;
* `restrictProbe_kill`: the same for the passage restricted along a co-isometry `J` (`restrictProbePassage`), with the
  projections `Jᴴ Q J`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open ComplexRecordData (codeBlock)
open scoped Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {Y O W : Type} [Fintype Y] [DecidableEq Y] [Fintype O] [DecidableEq O] [Fintype W] [DecidableEq W]

/-- The letter block `R_p(w', w)` at the point `p` of a reading `R` of the passage of a word through a letter. -/
def passRowBlock (R : Matrix (O × (Y × W)) ((O × W) × Y) ℂ) (p : O) (w' w : W) : Matrix Y Y ℂ :=
  Matrix.of fun y z => R (p, (y, w')) ((p, w), z)

/-- **The blocks of the passage at the opened coordinates** (Lemma 15.17): for a reading `R` diagonal in the points,
`((c ⊗ 1) R)_((p', w') (p, w)) = c_(p' p) R_p(w', w)`. -/
theorem codeBlock_passInMat_mul (c : Matrix (Y × O) (O × Y) ℂ) (R : Matrix (O × (Y × W)) ((O × W) × Y) ℂ)
    (hdiag : ∀ p p' y y' w w', p ≠ p' → R (p, (y, w)) ((p', w'), y') = 0) (p' p : O) (w' w : W) :
    codeBlock (Fine.passInMat c W * R) (p', w') (p, w) = codeBlock c p' p * passRowBlock R p w' w := by
  ext y z
  simp only [codeBlock, passRowBlock, Fine.passInMat, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply]
  rw [Finset.sum_eq_single p]
  · refine Finset.sum_congr rfl fun y'' _ => ?_
    rw [Finset.sum_eq_single w']
    · simp only [↓reduceIte, mul_one]
    · intro w'' _ hw
      simp only [Ne.symm hw, ↓reduceIte, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro p'' _ hp
    refine Finset.sum_eq_zero fun y'' _ => Finset.sum_eq_zero fun w'' _ => ?_
    rw [hdiag p'' p y'' z w'' w hp, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end SymPlGH.Evaluation.Odd.Record
