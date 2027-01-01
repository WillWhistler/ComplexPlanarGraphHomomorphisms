module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegRMul
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJWordCodeLegs

/-!
# The right legs of the chart of the host letters on the strand `Wᵛ` of the cell (Lemma 15.17)

Lemma 15.17 (the junction blocks commute with the right action), Section 15.

For a magic family of passage blocks `B_(t₀ s)` and matrices `X_a` with `Σ_s B_(t₀ s) X_a B_(t₀ s) = X_a`, every
`X_a` commutes with every block (`Codes.pin_comm_of_supportLeg_eq`), and a module law for the moved legs is the module
law of the `X_a` themselves (`Codes.mul_of_supportLeg_eq`).

At the cell, with `X_a` the chart of the host letters at the copied point pair with its first letter turned (the right
leg on the strand `Wᵛ`, `cellLegRChart`) and `B_s` the blocks of the passage of the pins through `Wᵛ` at the copied
pin:

* `RNatCell.jHostChartW_legR_pin_comm`: **every right leg commutes with every pin block** (`B_s X_a = X_a B_s`);
* `RNatCell.jHostChartW_legR_mul`: **the right legs multiply by the product of the wire twin read at the copied point
  pair**, `X_(a') X_a = Σ_c μ(c | a, a') X_c`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition

variable {P L A : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]

/-- **A matrix fixed by the pinching of a magic family of blocks commutes with every block.** -/
theorem pin_comm_of_supportLeg_eq {B : Matrix (L × P) (P × L) ℂ} (hmag : CheckerboardBlockProjections B) (t₀ : P)
    {X : Matrix L L ℂ} (hX : ∑ s, passageBlock B t₀ s * X * passageBlock B t₀ s = X) (s : P) :
    passageBlock B t₀ s * X = X * passageBlock B t₀ s := by
  have l : passageBlock B t₀ s * X = passageBlock B t₀ s * X * passageBlock B t₀ s := by
    conv_lhs => rw [← hX]
    rw [Matrix.mul_sum, Finset.sum_eq_single s]
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hmag.rowProduct, ite_eq_left rfl]
    · intro u _ hu
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hmag.rowProduct, ite_eq_right (Ne.symm hu), Matrix.zero_mul,
        Matrix.zero_mul]
    · intro h; exact absurd (Finset.mem_univ s) h
  have r : X * passageBlock B t₀ s = passageBlock B t₀ s * X * passageBlock B t₀ s := by
    conv_lhs => rw [← hX]
    rw [Matrix.sum_mul, Finset.sum_eq_single s]
    · rw [Matrix.mul_assoc, hmag.rowProduct, ite_eq_left rfl]
    · intro u _ hu
      rw [Matrix.mul_assoc, hmag.rowProduct, ite_eq_right hu, Matrix.mul_zero]
    · intro h; exact absurd (Finset.mem_univ s) h
  rw [l, r]

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **Every right leg of the chart of the host letters on `Wᵛ` commutes with every pin block** (Lemma 15.17). -/
theorem jHostChartW_legR_pin_comm
    (a : Fine.wordTy (baseY ShoreCharged (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer)))
      ((cellLastBase Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
        (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
        (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
        (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
        Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw) (Y.jRealWord ⊗ Y.jRealWord)))
    (s : oneSlotPt S) :
    passageBlock (cellWvB Y) (cellPairPt S) s * cellLegRChart Y Y.jHostChartW a =
      cellLegRChart Y Y.jHostChartW a * passageBlock (cellWvB Y) (cellPairPt S) s :=
  pin_comm_of_supportLeg_eq (cellWvB_magic Y) (cellPairPt S) (jHostChartW_chart_block_diag Y a) s

end RNatCell

end SymPlGH.Evaluation.Odd.Record
