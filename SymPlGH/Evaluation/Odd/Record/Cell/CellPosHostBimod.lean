module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostChartRealMul
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJHostChartWSplit
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnedHrec
public import SymPlGH.Evaluation.Odd.Record.Cut.CutPassExpands
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutOpened
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeVacuaRecord
public import SymPlGH.Evaluation.Odd.Record.Wire.WireVacua
public import SymPlGH.Evaluation.Odd.Record.LetterCentralAtoms
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutsOn
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutProduct
public import SymPlGH.Evaluation.Odd.Record.RecordFamily
public import SymPlGH.Evaluation.Odd.Record.BendingDensityRead
public import SymPlGH.Evaluation.Odd.Record.DatumExpect
public import SymPlGH.Evaluation.Odd.Record.PhysicalFaithful
public import SymPlGH.Evaluation.Odd.Record.LetterCableBends
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLaws
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyAssoc
public import SymPlGH.Evaluation.Odd.Record.VerificationClosed
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftSlotCovariance
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwistCorners
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCuts
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedInvariants
public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeNatural
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostBimod
public import SymPlGH.Evaluation.Odd.Record.ClosedPasses
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeTransportLaws
public import SymPlGH.Evaluation.Odd.Fine.RefChainTrace
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realized position is a central cut and the realized host product is a bimodule map (Lemma 15.17)

Lemmas 15.16 and 15.17.

The position of the cell is an actual idempotent of the empty word, so its realized transport is natural for the
passages of the extra words (the projection rule, `cellNatural_idem_of_bridges`); its realization is a closed opened
bimodule map, the cut of the empty identity by a central idempotent (`exists_cellPos_eq_ocut`). The host product is a
scalar multiple of the product of the host code, whose transport is natural (`cellNatural_probeMul`), so the realized
host product is an opened bimodule map (`obimod_hostMul`). These are the premises `hpx`, `hxc`, `hxx` and `hμ` of
`hostMul_posFixed`.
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

namespace RecordDatum

variable {L₀ : PlanarCounting.Statement.ExactFieldPresentation} {R₀' : RecordDatum L₀} (laws : R₀'.Laws)

/-- **A closed idempotent opened bimodule map is the cut of the empty identity by a central idempotent.** -/
theorem exists_centralIdem_of_closed (f : R₀'.OMap [] []) (hf : R₀'.OBimod laws f) (hff : ocomp laws f f = f) :
    ∃ x : R₀'.Reg → L₀.K, R₀'.IsCentral x ∧ R₀'.prod x x = x ∧ f = ocut R₀' x (oid laws []) := by
  obtain ⟨x, hxc, hx⟩ := toReg_mem_centralMul laws f hf
  have hp := closed_eq_ocut laws hf hxc hx
  refine ⟨x, hxc, ?_, hp⟩
  rw [hp] at hff
  have hob := obimod_ocut hxc (obimod_oid laws [])
  rw [ocomp_ocut_right laws hxc _ _ hob.1 hob.2.1, ocomp_oid_right, ocut_ocut laws] at hff
  exact ocut_oid_nil_injective (laws := laws) hff

end RecordDatum

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.EDagY Notation.EActY

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t))
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd Y.O R').K)
  (hO : MatOverL X.L Y.O.res.ι)
  (hbr : ∀ t, RealizedBridge Y (Xr t))

open scoped Notation.NN_2 Notation.Cfc_3 Notation.CTY Notation.Rn Notation.RLaws Notation.RN_2

/-- The position of the cell is idempotent. -/
theorem cellPosAW_idem : cellPosAW Y ≫ cellPosAW Y = cellPosAW Y :=
  InducedCategory.hom_ext (posE_idem Y)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
