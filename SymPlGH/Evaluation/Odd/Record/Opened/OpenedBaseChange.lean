module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMembers
public import SymPlGH.Evaluation.Odd.Record.OneSlotModel
public import SymPlGH.Core.SuccessivePassageUnitarity

/-!
# The base change of two opened words to the opening over two independent slots

Section 15 (on free words `F_B(U F_A(T)) = F_K(T)` by reordering the two old factors, the right action moving
the new coefficient back across `T` and the old one by the inverse passages; the inverse sends `x ⊗ b ⊗ a ⊗ y` to the
result of crossing `b` with `a` by the old symmetry; the crossing is transported through the base change).

The tensor product of the openings `O_L ⊗ O_R ⊗ T` and `O_L ⊗ O_R ⊗ T'` of two words of charged letters is carried
to the opening of `T ⊗ T'` over two independent slot pairs by moving the second pair of pins back across `T` by the
inverse of the passage of the one-slot algebra through `T` (`baseChange`), a unitary (`baseChange_unitary`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (S : ChargedSupportInputs D period pair)

section Reorder

variable (Pt W W' : Type)

/-- The coordinates of two openings with the second pair of points beside the first word. -/
def openedPairSource : (Pt × W) × (Pt × W') ≃ Pt × ((W × Pt) × W') where
  toFun p := (p.1.1, ((p.1.2, p.2.1), p.2.2))
  invFun p := ((p.1, p.2.1.1), (p.2.1.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coordinates of the opening over two slot pairs with the second pair of points before the first word. -/
def openedPairTarget : (Pt × Pt) × (W × W') ≃ Pt × ((Pt × W) × W') where
  toFun p := (p.1.1, ((p.1.2, p.2.1), p.2.2))
  invFun p := ((p.1, p.2.1.1), (p.2.1.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

end Reorder

/-- **The base change of two opened words** (Lemma 15.17 of (b): the reordering of the two old factors): the second
pair of pins is moved back across the first word by the inverse of the passage of the one-slot algebra through it. -/
def baseChange (w w' : List (Fin (Charged.dLetters period))) :
    Matrix ((oneSlotPt S × oneSlotPt S) ×
        (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w ×
          WordIdx (fun _ : Fin (Charged.dLetters period) => q) w'))
      (openedIdx S w × openedIdx S w') ℂ :=
  ((1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ ((pairPassage (oldWordCarrier S w))ᴴ ⊗ₖ
      (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w')
        (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w') ℂ))).submatrix
    (openedPairTarget _ _ _) (openedPairSource _ _ _)

end SymPlGH.Evaluation.Odd.Record
