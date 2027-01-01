module

public import SymPlGH.Evaluation.Odd.Codes.PlaceLiveSupport
public import SymPlGH.Evaluation.Odd.Codes.FrobCommLiteral
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersOfAction
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsLeftDiag
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodes
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostDBPos
/-!
# The product of a comparison code on its sub-code (Lemma 15.17)

Lemma 15.17 (the sub-code on an isometry into the range, compressed to its coordinates),
Lemma 15.17.

At the sorts of a cell with the comparison codes on sub-codes (`sortsLeftD`), the product of the comparison code is
the product read through the isometry of the sub-code and rescaled, `κ Dmᴴ m (Dm ⊗ Dm)` (`sortsLeftD_comp_m`): the
compression of an inflated product is the product (`compress_inflate_mul`). A map taking this product to a product
of a centre takes the product of the code (`sortsLeftD_comp_mul_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors SymPlGH.TwoSorted
  SymPlGH.CopyPartition
open scoped Kronecker

/-- **The compression of an inflated product is the product**: `vᴴ (v M (vᴴ ⊗ vᴴ)) (v ⊗ v) = M` for an isometry `v`. -/
theorem compress_inflate_mul {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (v : Matrix A B ℂ)
    (M : Matrix B (B × B) ℂ) (hv : vᴴ * v = 1) : vᴴ * (v * M * (vᴴ ⊗ₖ vᴴ)) * (v ⊗ₖ v) = M := by
  simp only [← Matrix.mul_assoc]
  rw [hv, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hv, Matrix.one_kronecker_one, Matrix.mul_one]

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
variable {Y : RNatCell S C finite} {hper : 2 < period} {sc : RNatSort → CellSortCode Y} {kc : Fin 2 → ℕ}
  {Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j)}

/-- **The product of a comparison code on its sub-code** (Lemma 15.17): `κ Dmᴴ m (Dm ⊗ Dm)`. -/
theorem sortsLeftD_comp_m (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd))) (j : Fin 2) :
    ((openedNewCodes _ L).family.code (Sum.inr (RNatSort.comp j))).m =
      (Dd j).κ • ((Dd j).Dmᴴ * (sc (.comp j)).K.code.m * ((Dd j).Dm ⊗ₖ (Dd j).Dm)) := by
  have e : ((openedNewCodes _ L).family.code (Sum.inr (RNatSort.comp j))).m = (Dd j).vᴴ * ((Dd j).v *
      ((Dd j).κ • ((Dd j).Dmᴴ * (sc (.comp j)).K.code.m * ((Dd j).Dm ⊗ₖ (Dd j).Dm))) * ((Dd j).vᴴ ⊗ₖ (Dd j).vᴴ)) *
      ((Dd j).v ⊗ₖ (Dd j).v) := rfl
  rw [e]
  exact compress_inflate_mul _ _ (Dd j).v_iso

/-- **A map taking the rescaled product of the sub-code to a product takes the product of the comparison code.** -/
theorem sortsLeftD_comp_mul_of (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd))) (j : Fin 2) {Z : Type}
    [Fintype Z] (f : Matrix ((openedNewCodes _ L).family.code (Sum.inr (RNatSort.comp j))).H Z ℂ)
    (n : Matrix Z (Z × Z) ℂ)
    (h : (Dd j).κ • ((Dd j).Dmᴴ * (sc (.comp j)).K.code.m * ((Dd j).Dm ⊗ₖ (Dd j).Dm)) *
      ((show Matrix (Fin (kc j)) Z ℂ from f) ⊗ₖ (show Matrix (Fin (kc j)) Z ℂ from f)) =
        (show Matrix (Fin (kc j)) Z ℂ from f) * n) :
    ((openedNewCodes _ L).family.code (Sum.inr (RNatSort.comp j))).m * (f ⊗ₖ f) = f * n := by
  rw [sortsLeftD_comp_m L j]
  exact h

end RNatCell

end SymPlGH.Evaluation.Odd.Record
