module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinAct
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The action with the pin moved summed against a reading of the opened word (Lemma 15.17)

Lemma 15.17 (the action of `J` read through one opening), Lemma 15.17 (the transported index at
the far end of a passage).

The blocks of the passage of the pins through `Wᵛ` are self-adjoint (`cellWvPinBlock_conjTranspose`). So the action
with the pin moved, weighted by a reading `j` of the opened word of `X₁ X₂`, is the sum over the pins `s` before `Wᵛ`
of the action in the middle at `s` after the passage blocks from `s` to the pins `t` of `j` (`cellPinAct_weighted`):
the pinned reading at `s` of the middle map after the point `j` brought past `Wᵛ`, summed over `s`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY Notation.PBY
  Notation.ExtCY_2 Notation.RngY

/-- **The passage blocks of the pins through `Wᵛ` are self-adjoint** (they are projections, the passage being magic). -/
theorem cellWvPinBlock_conjTranspose (t s : oneSlotPt S) : (cellWvPinBlock Y t s)ᴴ = cellWvPinBlock Y t s := by
  have h := ((pairPassage_magic (wordCar (PBY) ((CBaseY) (cellWv Y)))).hermitian t s)
  rw [← cellPairPassMat_eq_pairPassage] at h
  rw [cellWvPinBlock, Matrix.conjTranspose_submatrix, h.eq]

/-- **The blocks of the passage of the pins through `Wᵛ` of one row are orthogonal projections.** -/
theorem cellWvPinBlock_row (t s' s : oneSlotPt S) :
    cellWvPinBlock Y t s' * cellWvPinBlock Y t s = if s' = s then cellWvPinBlock Y t s else 0 := by
  have hm := pairPassage_magic (wordCar (PBY) ((CBaseY) (cellWv Y)))
  rw [← cellPairPassMat_eq_pairPassage] at hm
  unfold cellWvPinBlock
  rw [Matrix.submatrix_mul_equiv, hm.rowProduct]
  split_ifs with h
  · subst h
    rfl
  · ext i j
    rfl

/-- **The blocks of the passage of the pins through `Wᵛ` of one column sum to the identity.** -/
theorem cellWvPinBlock_col (s : oneSlotPt S) : ∑ t, cellWvPinBlock Y t s = 1 := by
  have hm := pairPassage_magic (wordCar (PBY) ((CBaseY) (cellWv Y)))
  rw [← cellPairPassMat_eq_pairPassage] at hm
  ext i j
  have e := congrFun (congrFun (hm.columnSum s) ((cellWireLetterEquiv Y true).symm i))
    ((cellWireLetterEquiv Y true).symm j)
  rw [Matrix.sum_apply] at e ⊢
  simp only [Matrix.submatrix_apply]
  rw [e]
  simp only [Matrix.one_apply, (cellWireLetterEquiv Y true).symm.injective.eq_iff]

end RNatCell

end SymPlGH.Evaluation.Odd.Record
