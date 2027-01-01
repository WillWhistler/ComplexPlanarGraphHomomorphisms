module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostChartRealMul
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The chart of the two blocks through the passage factors through the host (Lemma 15.17)

Lemma 15.17 (the chart of the two blocks), Lemma 15.17 (the product of the
middle pair), Lemma 15.17 (the realization of composites).

* `RNatCell.cellBlockProbe`: the block `b` into the word of the two probes, beside the unscaled unit of the other lift;
* `RNatCell.cellChart_eq_hostChartPad`: the chart of a block is `cellBlockProbe b ≫ hostChartPad`;
* `RNatCell.cellHostIota`: the two blocks through the passage into the word of the two probes, multiplied by the
  scaled product of the host;
* `RNatCell.cellPhi_eq_hostChartPad`: **`cellPhi = cellHostIota ≫ hostChartPad`**;
* `RNatCell.realNat_cellPhi_eq_hostChartPad`: **its realization `Φ₀ = Φ ∘ ι`**, with `Φ` the realized chart of the
  host letters and `ι` the realization of `cellHostIota`.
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
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw
  Notation.VacY Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.PassY
  Notation.StrandY_2 Notation.BWL_MPL

open scoped Notation.cSY Notation.CrossEY Notation.MuCY Notation.RN

/-- **The block `b` into the word of the two probes**, beside the unscaled unit of the other lift. -/
def cellBlockProbe : (b : Bool) → blockWord Y b ⟶ Y.probeWord
  | true => (ρ_ (blockWord Y true)).inv ≫ (blockWord Y true ◁ cellUnitWord Y false) ≫
      (cellLiftIncl Y true ⊗ₘ cellLiftIncl Y false)
  | false => (λ_ (blockWord Y false)).inv ≫ (cellUnitWord Y true ▷ blockWord Y false) ≫
      (cellLiftIncl Y true ⊗ₘ cellLiftIncl Y false)

/-- The block probes of the cell are actual. -/
theorem cellBlockProbe_actual : ∀ b, (cellBlockProbe Y b).hom ∈ (EActY).actual
  | true => (EActY).comp_mem (actual_rightUnitorInv (EActY) _) ((EActY).comp_mem
      ((EActY).whiskerLeft_mem _ (cellUnitWord_actual Y false))
        (actual_tensorHom_cell Y (cellLiftIncl_actual Y true) (cellLiftIncl_actual Y false)))
  | false => (EActY).comp_mem (ChainData.leftUnitor_inv_actual (act := EActY) _) ((EActY).comp_mem
      ((EActY).whiskerRight_mem _ (cellUnitWord_actual Y true))
        (actual_tensorHom_cell Y (cellLiftIncl_actual Y true) (cellLiftIncl_actual Y false)))

/-- **The chart of a block is the block into the word of the two probes, then the chart of the host letters.** -/
theorem cellChart_eq_hostChartPad : ∀ b, cellChart Y b = cellBlockProbe Y b ≫ hostChartPad Y
  | true => by simp only [cellChart, cellBlockProbe, hostChartPad, Category.assoc]
  | false => by simp only [cellChart, cellBlockProbe, hostChartPad, Category.assoc]

/-- **The two blocks through the passage into the word of the two probes**, multiplied by the scaled product of the
host. -/
def cellHostIota : blockWord Y true ⊗ blockWord Y false ⟶ Y.probeWord :=
  (StrandY true).pass (blockWord Y false) ≫ (cellBlockProbe Y false ⊗ₘ cellBlockProbe Y true) ≫ Y.jHostMulL

/-- The host inclusion of the cell is actual. -/
theorem cellHostIota_actual : (cellHostIota Y).hom ∈ (EActY).actual :=
  (EActY).comp_mem (cellStrand_pass_actual Y true _) ((EActY).comp_mem
    (actual_tensorHom_cell Y (cellBlockProbe_actual Y false) (cellBlockProbe_actual Y true)) (jHostMulL_actual Y))

/-- **The chart of the two blocks through the passage factors through the host**: `cellPhi = ι ≫ χ`. -/
theorem cellPhi_eq_hostChartPad : cellPhi Y = cellHostIota Y ≫ hostChartPad Y := by
  have hf := cellChart_eq_hostChartPad Y false
  have ht := cellChart_eq_hostChartPad Y true
  have t := MonoidalCategory.tensorHom_comp_tensorHom (cellBlockProbe Y false) (cellBlockProbe Y true)
    (hostChartPad Y) (hostChartPad Y)
  have m := cellHostChartPad_mul Y
  have e1 : cellChart Y false ⊗ₘ cellChart Y true =
      (cellBlockProbe Y false ⊗ₘ cellBlockProbe Y true) ≫ (hostChartPad Y ⊗ₘ hostChartPad Y) :=
    (congrArg₂ (· ⊗ₘ ·) hf ht).trans t.symm
  have e2 : (cellChart Y false ⊗ₘ cellChart Y true) ≫ cellPairMid Y =
      (cellBlockProbe Y false ⊗ₘ cellBlockProbe Y true) ≫ Y.jHostMulL ≫ hostChartPad Y :=
    (congrArg (· ≫ cellPairMid Y) e1).trans ((Category.assoc _ _ _).trans
      (congrArg ((cellBlockProbe Y false ⊗ₘ cellBlockProbe Y true) ≫ ·) m))
  have e3 : cellPhi Y = (StrandY true).pass (blockWord Y false) ≫
      ((cellChart Y false ⊗ₘ cellChart Y true) ≫ cellPairMid Y) := Category.assoc _ _ _
  refine e3.trans ((congrArg ((StrandY true).pass (blockWord Y false) ≫ ·) e2).trans ?_)
  exact (congrArg ((StrandY true).pass (blockWord Y false) ≫ ·) (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _).symm

variable (hcup : cupWire Y ∈ (EActY).actual)

include hcup in
/-- **The realized chart of the two blocks through the passage is the realized chart of the host letters after the
realized `ι`**: `Φ₀ = Φ ∘ ι`. -/
theorem realNat_cellPhi_eq_hostChartPad :
    realNat Y N R' X E hK hO (cellPhi Y) (cellPhi_actual Y hcup) =
      RecordDatum.ocomp (RLaws) (RN (hostChartPad Y) (hostChartPad_actual Y))
        (RN (cellHostIota Y) (cellHostIota_actual Y)) := by
  have e := realNat_of_eq Y N R' X E hK hO (cellPhi_eq_hostChartPad Y) (cellPhi_actual Y hcup)
    ((EActY).comp_mem (cellHostIota_actual Y) (hostChartPad_actual Y))
  exact e.trans (ocomp_realNat Y N R' X E hK hO (cellHostIota_actual Y) (hostChartPad_actual Y)).symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
