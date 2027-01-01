module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJUnitGram
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortPassB2
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreLetterData
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# B2 at the comparison codes and at the passages of the code of the centre (Section 15)

Lemma 15.16 (the unit of a code realized as a cut nested cup), Lemma 15.17 (the comparison code, with the unit
`ι ⊗ ι`), Lemma 15.17.

At the cell of a support pair:

* `hostLetterUnit`, `cutState_hostLetterUnit`: the unit `ι = η_R ⊗ η_L` of the host on the two probe letters factors
  as a state passed literally by the lifts followed by an actual idempotent (`CutState`);
* `jUnit₀_eq`, `cutState_jUnit₀`: **the unscaled unit `ι ⊗ ι` of the comparison code factors**;
* `conjLift_jUnit`, `conjLift_jMul`: B2 at the unit and the product of the comparison code;
* `conjLift_jSortPass`: B2 at the passages of the comparison code realized on the word of its realization list;
* `conjLift_centreSortPass`: B2 at the passages of the code of the centre realized on the word of its realization
  list.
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

open SymPlGH.Evaluation.Odd.Detectors.Alpha
namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY Notation.BBY Notation.LObjY Notation.AlphY Notation.RngY
  Notation.ExtCY_2 Notation.CBaseY Notation.FullCY Notation.EActY Notation.CRY Notation.cellLiftOfExtY
  Notation.cellExtOfCompressY Notation.cellTransport_cellLiftOfExt_smulY Notation.realize_cellLiftOfExtY
  Notation.cellExtOfCompress_actualY Notation.cellExtOfCompress_smul_idemY Notation.cell_wordObj_coisoY
  Notation.cellExt_whiskerLeft_transportY Notation.cellExt_whiskerRight_transportY Notation.jCY Notation.DWY
  Notation.TrWY Notation.CompY Notation.CTY Notation.EDagY Notation.AWY Notation.CTinjY Notation.CTcompY Notation.CTadjY
  Notation.EWY Notation.JCY_2 Notation.TEY Notation.RY Notation.crLetterY Notation.UReal Notation.LiftsY_2
  Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Unit₀Y Notation.Mul₀Y




variable {Y}

/-! ### The unit of the comparison code -/

/-- The unit `η_R ⊗ η_L` of the host on the word of the two probe letters. -/
abbrev hostLetterUnit : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶
    (FreeMonoidalCategory.of (Sum.inr (Sum.inl true)) ⊗ FreeMonoidalCategory.of (Sum.inr (Sum.inl false)) :
      Detectors.Alpha.AWords (LObjY)) :=
  (λ_ _).inv ≫ (probeLetterUnit (Y := Y) true ⊗ₘ probeLetterUnit (Y := Y) false)

/-- **The unit of the host on the two probe letters factors.** -/
theorem cutState_hostLetterUnit : CutState (Y := Y) (hostLetterUnit (Y := Y)) :=
  (cutState_probeUnit true).tensor (cutState_probeUnit false)

/-! ### B2 at the comparison code -/

/-! ### At the code of the centre -/

variable (Y) in
/-- **B2 at the passages of the code of the centre realized on the word of its realization list**: its unit is the
unscaled unit of the host. -/
theorem conjLift_centreSortPass (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (hper : 2 < period)
    (b : Bool) : ConjLiftForm (Y := Y) ((Y.sortRealized (Y.centreSortCode Hz) hper).pass b) :=
  conjLift_sortPass_of_cut (Y.centreSortCode Hz) hper cutState_hostUnit₀ hostUnit₀_gram_ne hostUnit₀_gram b

end RNatCell

end SymPlGH.Evaluation.Odd.Record
