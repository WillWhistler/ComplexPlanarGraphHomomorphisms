module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostMulRecord
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The realization at the record of the unscaled product of the host of the cell (Lemma 15.17)

Lemma 15.17.

* `realize_hostMul₀_blocks`: the realized unscaled product of the host is the realized native twist followed by the
  realized products of the two blocks, `μ⁻¹` times the middle caps between the realized vacuum projections;
* `realNat_hostMul₀_wire`: **its realization at the record** is the realization of the native twist followed by the
  realization of the products of the blocks, when the middle caps realize the product of each probe at the scale `μ`;
* `realWire_cellBlockMul_pair`: the latter is the opened tensor product of the opened products of the blocks, `m⁻¹`
  times the opened middle caps between the realizations of the identity of the lift letters, `m` of value `μ`.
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
open SymPlGH.Evaluation.Odd.Detectors.Alpha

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


open scoped Notation.Rn Notation.RLaws Notation.cw Notation.YB Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY
  Notation.ExtCY_2 Notation.EDagY Notation.crWord Notation.RY Notation.Cfc Notation.EWY Notation.UReal Notation.LiftsY_2
  Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Unit₀Y Notation.Mul₀Y


set_option hygiene false in
local notation "TwY" => SymPlGH.Evaluation.Odd.Fine.twist ((VacY) true).alg.obj ((VacY) false).alg.obj
  (Detectors.Alpha.liftVacPassages (D := ExtCY) (S := (ExtCY).side) (side := id)
    (fun k => ((UReal) k).toReal) (fun k => ((UReal) k).retract) (LiftsY)
    (fun k => ((UReal) k).unit_retract) (FixY) (HutY) Y.vacLaw (VacY)).nativeTwist

/-- The realized product of a block is actual. -/
theorem cellBlockMul_actual (μ : ℂ) (hμ : μ ≠ 0) (x : Bool)
    (hmul : (((UReal) x).incl ⊗ₘ ((UReal) x).incl) ≫ cellMidK Y = μ • (((ExtCY).side x).probe.mul ≫ ((UReal) x).incl)) :
    cellBlockMul Y μ x ∈ (EActY).actual := by
  have hs := realize_cellSideMul₀ Y x μ hμ hmul
  have ha := Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) ((VacY) x).mul₀_actual
  exact hs ▸ ha

end RNatCell

end SymPlGH.Evaluation.Odd.Record
