module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellEmbReadFix
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsRelationsDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The reading at the cell fixes the reading there of the codes with the comparison sub-codes (Lemma 15.17)

See Lemma 15.17.

* `FrameChain.cellPairRead_mul`: the reading at the last two slots is linear on the right;
* `sortsLeftD_readFix`: **the reading at the cell of the identity of the cell word of each code with the comparison
  codes on their sub-codes fixes the reading there of the isometry of the code** (`cellLastRead_id_fix_embR`, the
  isometry of a sub-code being `embR v`); the premise `hf` of `cellCopy_presentFix` at these codes.
-/

@[expose] public section

namespace SymPlGH.Evaluation.Odd.Codes.FrameChain

/-- **The reading at the last two slots is linear on the right.** -/
theorem cellPairRead_mul (F : SymPlGH.Evaluation.Frames.CodeFamily Bool) (O : SymPlGH.Evaluation.Odd.OuterOpening F)
    {W H H' : Type} [Fintype H] (E : Matrix ((F.X false × F.X true) × W) H ℂ) (v : Matrix H H' ℂ) :
    cellPairRead F O (E * v) = cellPairRead F O E * v := by
  ext q h
  simp only [cellPairRead, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **A matrix fixing the reading of an isometry fixes the reading of the isometry after any map.** -/
theorem cellPairRead_fix_mul (F : SymPlGH.Evaluation.Frames.CodeFamily Bool) (O : SymPlGH.Evaluation.Odd.OuterOpening F)
    {W Z H H' : Type} [Fintype Z] [Fintype H] [Fintype W] [DecidableEq W]
    (A : Matrix (F.Tup (Fine.lastTwo O.sort) × W) (F.Tup (Fine.lastTwo O.sort) × W) ℂ)
    (Oe : Matrix ((F.X false × F.X true) × W) Z ℂ) (B : Matrix Z H ℂ) (v : Matrix H H' ℂ)
    (h : A * cellPairRead F O (Oe * B) = cellPairRead F O (Oe * B)) :
    A * cellPairRead F O (Oe * (B * v)) = cellPairRead F O (Oe * (B * v)) := by
  rw [← Matrix.mul_assoc Oe, cellPairRead_mul, ← Matrix.mul_assoc, h]

end SymPlGH.Evaluation.Odd.Codes.FrameChain

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_mul)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CTY Notation.CBaseY Notation.CRY Notation.PTE


/-- **The reading at the cell of the identity of the cell word of each code with the comparison codes on their
sub-codes fixes the reading there of the isometry of the code** (Lemma 15.17). -/
theorem sortsLeftD_readFix (t : RNatSort) :
    (CRY) (@CategoryStruct.id (Detectors.Alpha.AWords (LObjY)) _ (sc t).U) *
        FrameChain.cellPairRead S.outer Y.O
          (ofEquiv (Y.sortsCoordsD hper sc kc Dd t) * (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb) =
      FrameChain.cellPairRead S.outer Y.O
        (ofEquiv (Y.sortsCoordsD hper sc kc Dd t) * (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb) := by
  cases t with
  | grade => exact cellLastRead_id_fix_embR Y (sc .grade).K
  | centre => exact cellLastRead_id_fix_embR Y (sc .centre).K
  | comp j =>
    exact FrameChain.cellPairRead_fix_mul S.outer Y.O _ _ (sc (.comp j)).K.embR (Dd j).v
      (cellLastRead_id_fix_embR Y (sc (.comp j)).K)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
