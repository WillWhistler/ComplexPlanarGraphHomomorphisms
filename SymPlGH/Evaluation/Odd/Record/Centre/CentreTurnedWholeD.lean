module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreTurnedNew
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsRealizedD
public import SymPlGH.Evaluation.Odd.Record.Cell.CellDiagOfWhole
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The action square of the turned action of the centre at the codes with whole sub-codes (Lemma 15.17)

Lemma 15.17 (the sub-code on the whole range keeps the realization of the code),
Section 15.

The isometry of the sub-code on the whole range of a code of the cell, read in the coordinates of the range, is the
identity (`CellDiagData.ofWhole_v_mul`). At the codes of the cell at the sorts with the comparison codes on sub-codes
onto the whole range (`sortsLeftD`), the realizations of the full codes realize all the codes with the same bridges
(`sortsRealizedD`, `sortsRealizedD_bridge`), so the action of the coordinates of the opened word of the centre on the
head letters by the turned action of the centre is natural for the passage of every code through the head letters
(`centreHeadAct_hActZ_sortsD`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Detectors.Alpha
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] {Y : RNatCell S C finite}

open scoped Notation.EActY Notation.HostY

/-- **The isometry of the sub-code on the whole range, in the coordinates of the range, is the identity.** -/
theorem CellDiagData.ofWhole_v_mul (c : CellSortCode Y) :
    (CellDiagData.ofWhole c.Hd).v * (CellDiagData.ofWhole c.Hd).vᴴ = 1 := by
  show (c.K.rangeIsoᴴ * c.K.rangeIso) * (c.K.rangeIsoᴴ * c.K.rangeIso)ᴴ = 1
  rw [c.K.rangeIso_iso, Matrix.conjTranspose_one, Matrix.mul_one]

/-- **The action square `hActZ` of the centre at the codes with sub-codes onto the whole range** (Lemma 15.17): at the
codes of the cell at the sorts with the comparison codes on sub-codes onto the whole range, when the realized full
codes are bridged, the turned action of the centre on the head letters is natural for the passage of every code
through the head letters, the line the cable of the opened word of the centre. -/
theorem centreHeadAct_hActZ_sortsD (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
    (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j)) (hv : ∀ j, (Dd j).v * (Dd j).vᴴ = 1)
    (hB : ∀ t, RealizedBridge Y (Y.sortsRealized hper sc t))
    (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))
    (hw : (cellCodes Y (Y.sortsLeftD hper sc kc Dd) RNatSort.centre).word = keptWord Y (HostY).obj) (κ : ℂ)
    {e : (HostY).obj ⟶ (HostY).obj} (he : e.hom ∈ (EActY).actual) (hee : e ≫ e = e) :
    ∀ j t, PassReaderNatural ((pairFirstCarrier period (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).V'
        (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L).W' j).pass t)
      ((openedCodeOpening (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L RNatSort.centre).cable t)
      (centreHeadAct hw κ e j) :=
  centreHeadAct_hActZ_of_bridges L Y.M (fun _ _ => rfl) (Y.sortsRealizedD hper sc kc Dd hv)
    (Y.sortsRealizedD_bridge hper sc kc Dd hv hB) hw κ he hee

end RNatCell

end SymPlGH.Evaluation.Odd.Record
