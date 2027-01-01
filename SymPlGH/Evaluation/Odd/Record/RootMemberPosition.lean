module

public import SymPlGH.Evaluation.Odd.Record.AvailableRootBelow
public import SymPlGH.Evaluation.Odd.Record.PinPositionSelect
public import SymPlGH.Evaluation.Odd.Record.FrobFusedRoot
public import SymPlGH.Evaluation.Odd.Record.ChargedAvailableRoot
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCopiedPinPosition
public import SymPlGH.Evaluation.Odd.Record.CentralIdem
public import SymPlGH.Evaluation.Odd.Record.DatumExpect
/-!
# Every minimal available projection lies below the position of one pair of copied points, and its cuts select the
copied pin there (Section 15)

Lemma 15.17 (the members are cut by the transported roots, which are
minimal available projections by the bijection of the available projections).

`FrobNewCodes.Placement.exists_copiedPair_of_minimal`: as `exists_copiedPair_root` for any minimal nonzero available
projection `g` in place of the root. `RNatCell.bendWire_position_of`, `RNatCell.cellBent_hunder_atMember`: as
`bendWire_root_position` and `cellBent_hunder_atRoot` for any element `h'` of the bend datum below the position.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open SymPlGH.Even.Record (pointReaders)
open SymPlGH.TwoSorted

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

namespace FrobNewCodes

namespace Placement

variable {N : FrobNewCodes S} (Np : N.Placement)
  {Y : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ Y.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ Y.palette.rightOrder}
  (xfer : FineToLocal D period Y hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (C : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (finite : C.HasFiniteRawType)

end Placement

end FrobNewCodes

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

/-- **An element whose image lies below the position of the copied points at `c*` lies below the field lift of the
position** (Section 15): the bend datum reads the products through the field. -/
theorem bendWire_position_of (l : Fin (Fintype.card (Cd.X (Sum.inl false))))
    (r : Fin (Fintype.card (Cd.X (Sum.inl true)))) (h' : (X.bendWireDatum E false).Reg → X.L.K)
    (hpos : X.complexData.prod (fun a => X.L.complexEmbedding (h' a)) (N.copiedPointPattern R' l r) =
      fun a => X.L.complexEmbedding (h' a))
    (z : (X.bendWireDatum E false).Reg → X.L.K) (hz : ∀ i, X.L.complexEmbedding (z i) = N.copiedPointPattern R' l r i) :
    (X.bendWireDatum E false).prod h' z = h' := by
  funext i
  apply X.L.complexEmbedding.injective
  have e1 := ComplexRecordData.emb_prod X.complexData X.L X.f X.conj X.hf h' z i
  have hz' : (fun a => X.L.complexEmbedding (z a)) = N.copiedPointPattern R' l r := funext hz
  refine e1.trans ((congrArg (fun b => X.complexData.prod (fun a => X.L.complexEmbedding (h' a)) b i) hz').trans ?_)
  exact congrFun hpos i

end RNatCell

end SymPlGH.Evaluation.Odd.Record
