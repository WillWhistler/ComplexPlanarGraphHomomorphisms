module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostChartPadRange
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostChartRealMul
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostChartWSplit
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPosHostBimod
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedHrec
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCommutantChart
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyTransport
public import SymPlGH.Evaluation.Odd.Record.LetterCableBends
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedCopyWordCup
public import SymPlGH.Decision.Spaces.Pair.ChartElementStar
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# Every position-corner operator of the letter is the chart of a position-fixed host state (Lemma 15.17)

Lemma 15.17 (`P P^* = 1_F`: the chart is onto the pad), Section 15
(`C = e W Wᵛ e`, the chart a partial isometry with initial projection the position `e`), Section 15.

Let `Φ = χ (ρ⁻¹ ⊗ ρ⁻¹)` be the chart of the host letters into the middle pair and `e` the position of the cell.

* `adjoint_unitorsConj_final`: the inverse right unitors carry a final projection `κ_l(z) κ_r(z)` to the same one;
* `RecordDatum.exists_coev_state_fixed`: a matrix of the letter commuting with the left multiplications and the
  reference on the right is the operator of a bimodule state `z = (1 ⊗ f) cup`, and `z` is fixed by the two cuts by a
  central `x` once the matrix absorbs the right multiplication by `x`;
* `RNatCell.hostChartPad_adjoint_comp`: **the final projection of `Φ` is the position acting on both ends of the
  middle pair**, `Φ^* ≫ Φ = κ_l(e) κ_r(e)`, from the range of the pad (`jHostChartPad_adj_comp`,
  `cutPairIncl_range`);
* `RNatCell.realNat_unitRight_eq_rcut`: the position acting at the right end of a word realizes as the right cut of
  the identity;
* `RNatCell.realNat_hostChartPad_final`: the realized final projection is the two-sided cut `x · x`;
* `RNatCell.exists_posFixed_hostChart_state`: **every operator of the letter commuting with the left
  multiplications and the reference, and absorbing the position on the right, is the operator of the chart `Φ y` of
  a bimodule state `y` fixed by the realized position** (`y = Φ^* z`): the surjectivity premise of the commutant on
  the turned action at the cell.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

section Generic

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

end Generic

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces.Pair
open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

end RecordDatum

open SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EDagY Notation.AWY

set_option hygiene false in
local notation "padWord" => (FreeMonoidalCategory.of (Sum.inl false) ⊗ FreeMonoidalCategory.of (Sum.inl true) :
  Detectors.Alpha.AWords (LObjY))

/-- **The final projection of the chart of the host letters on the probe letters is the position acting on both
ends of `W Wᵛ`** (Lemma 15.17): `χᴴ ≫ χ = κ_l(e) κ_r(e)`, the range projection of the pad. -/
theorem jHostChartL_adjoint_comp :
    (AWY).adjoint Y.jHostChartL ≫ Y.jHostChartL =
      unitLeft (cellPosAW Y) (padWord) ≫ unitRight (cellPosAW Y) (padWord) := by
  apply InducedCategory.hom_ext
  apply InducedCategory.hom_ext
  refine (jHostChartPad_adj_comp Y).trans ((BimCat.cutPairIncl_range _ _ _ _ _).trans ?_)
  rw [← cellPosAW_hom_hom Y]
  rfl

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.EActY Notation.RN Notation.AlphY Notation.cw

set_option hygiene false in
local notation "PW" => (wireListWord Y [false] ⊗ wireListWord Y [true] : Detectors.Alpha.AWords (LObjY))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
