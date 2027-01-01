module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairFirstRel
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# Matrices commuting with the passages of the comparison codes through the first letters of the pairs
(Lemma 15.17)

Lemma 15.17 (the half-passages through `V` and `Vᵛ`, with the source identification),
Lemma 15.17 (the sub-code on an isometry into the range), Lemma 15.17.

The passage through the first letter of the pair is the
half-passage through the left carrier of the last kept grade at `j = 0`, and the one through the right carrier,
read along the unitary of the grade, at `j = 1`. So a matrix `U` on the sub-code whose products with the blocks of
the compressed half-passage through the last kept grade commute, `Σ_l U_lh B_il = Σ_l U_il B_lh`, commutes in the
same way with the blocks of the passage through the first letter of either pair (`sortsLeftD_pairFirst_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))

open scoped Notation.NYD

/-- **The products with the blocks of a passage commute after a conjugation of the blocks.** -/
theorem comm_blocks_conj {Yb Hb : Type} [Fintype Yb] [DecidableEq Yb] [Fintype Hb] (U : Matrix Hb Hb ℂ)
    (B : Hb → Hb → Matrix Yb Yb ℂ) (Pm : Matrix Yb Yb ℂ)
    (hU : ∀ i h, ∑ l, U l h • B i l = ∑ l, U i l • B l h) (i h : Hb) :
    ∑ l, U l h • (Pmᴴ * B i l * Pm) = ∑ l, U i l • (Pmᴴ * B l h * Pm) := by
  have e := congrArg (fun M => Pmᴴ * M * Pm) (hU i h)
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul] at e
  exact e

/-- **A matrix commuting with the blocks of the half-passage through the last kept grade commutes with the blocks of
the passage through the first letter of either pair** (Lemma 15.17). -/
theorem sortsLeftD_pairFirst_comm (j : Fin 2)
    (U : Matrix ((NYD).family.code (Sum.inr (RNatSort.comp j))).H
      ((NYD).family.code (Sum.inr (RNatSort.comp j))).H ℂ)
    (hU : ∀ i h,
      ∑ l, U l h • passageBlock (((NYD).passW (Charged.KeptGrade.last period)).pass (RNatSort.comp j)) i l =
        ∑ l, U i l • passageBlock (((NYD).passW (Charged.KeptGrade.last period)).pass (RNatSort.comp j)) l h)
    (i h : ((NYD).family.code (Sum.inr (RNatSort.comp j))).H) :
    ∑ l, U l h • passageBlock ((pairFirstCarrier period (NYD).V' (NYD).W' j).pass (Sum.inr (RNatSort.comp j))) i l =
      ∑ l, U i l • passageBlock ((pairFirstCarrier period (NYD).V' (NYD).W' j).pass (Sum.inr (RNatSort.comp j))) l h := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · rw [Y.pairFirst_zero_pass hper sc kc Dd L]
    exact hU i h
  · rw [Y.pairFirst_one_pass hper sc kc Dd L]
    exact comm_blocks_conj U
      (fun a b => passageBlock (((NYD).passW (Charged.KeptGrade.last period)).pass (RNatSort.comp 1)) a b)
      (srcMat D (Charged.KeptGrade.last period)) hU i h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
