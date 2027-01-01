module

public import SymPlGH.Evaluation.Odd.Record.RefinedSlotExpand
public import SymPlGH.Evaluation.Odd.Record.HeadsAtOpenedParts
public import SymPlGH.Evaluation.Odd.Record.Piece.PiecePlaceCutCollapse
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsCopied
public import SymPlGH.Evaluation.Odd.Codes.HeadPieceJointTraces
public import SymPlGH.Evaluation.Odd.Record.ReaderCarried
public import SymPlGH.Even.Record.ActionReaderCoaction
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces
public import SymPlGH.Core.SuccessivePassageUnitarity
public import SymPlGH.Evaluation.Odd.Record.HeadWeightColumns
public import SymPlGH.Evaluation.Odd.Codes.PlaceImageFactors
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPlaceImageLifts
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreField
public import SymPlGH.Evaluation.Odd.Record.HeadSupportIdem
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentStab
public import SymPlGH.Evaluation.Odd.Record.Cell.CellFrameSlot
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The reading of a refined slot piece of the cell on sandwiched factors at the twisted pins (Lemmas 15.16 and 15.17)

Lemma 15.16 (the centre cut), Lemma 15.17.

At the head cuts of the copied points refined by the places of the centre, let the places `i_L`, `i_R` of the head cut
of a refined slot piece be the frame points of the last two slots moved by a slot twist `g`, and lift the images of the
points at the places of the piece to the field of the record (`y_L`, `y_R`, `y_J`, `y_Z`). When the centre images
commute with the images of the old codes, the centre slices with the products of the head slices, and the slices of the
comparison code are block diagonal in the points of the place pair, the reader of the piece is
`∑_x R(h_x) ⊗ ρ_x` over `x = (p, (h, z))`, with `R(h_x)` the sandwiched factor
`R(1 y_L) R(1 y_R) R(1 y_J) (R(1 y_L) R(1 y_R)) R(1 y_Z)` (`RecordDatum.sandPoint`) and `ρ_x` the sandwiched slice
`α_p β_p act_h α_p β_p ρ^Z_z` along `slotWordEquiv`. For a central `c₀` the factor with the cut,
`R(1 y_L) R(1 y_R) R(c₀ y_J) (R(1 y_L) R(1 y_R)) R(1 y_Z)`, is `R(c₀ h_x)`; the lifted images are the place images of
the twisted pins, commute with the centre images and sum to the identity at each place
(`RNatCell.HeadsAtOpened.slotPiece_sandwich_reading`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
  SymPlGH.Evaluation.Odd.Structure SymPlGH.CopyPartition
open ResolvedChargedData ResolvedChargedData.ExtendedReaders
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

namespace RNatCell.HeadsAtOpened

variable {cell : RNatCell S C finite} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R'))}
  {E : X.ExtendedReaders} {H : E.HeadCuts} {HL : H.Legs} {LR : H.LegReads HL}

open scoped Notation.Er Notation.Ib_Wb_etc Notation.i₀ Notation.HA_SL_etc Notation.HZ Notation.aY_bY_etc

/-- **The twisted pins of the shift of a place pair sit at that place pair** (Lemmas 13.27 and 15.17):
the frame points of the last two slots are the base places of the orbit of the place pairs, and the shift of `v`
carries the base to `v`, so `cellPlace (shift v) 0 = (inl false, v.1)` and `cellPlace (shift v) 1 = (inl true, v.2)`. -/
theorem cellPlace_shift (v : Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true))) :
    RNatCell.cellPlace cell (openedNewCodes Dt L) R' X (Er)
        ((RNatCell.bentCellOrbit cell (openedNewCodes Dt L) R' X (Er)).shift v) 0 =
      ⟨Sum.inl false, (Fintype.equivFin _).symm v.1⟩ ∧
    RNatCell.cellPlace cell (openedNewCodes Dt L) R' X (Er)
        ((RNatCell.bentCellOrbit cell (openedNewCodes Dt L) R' X (Er)).shift v) 1 =
      ⟨Sum.inl true, (Fintype.equivFin _).symm v.2⟩ := by
  set g := (RNatCell.bentCellOrbit cell (openedNewCodes Dt L) R' X (Er)).shift v
  have hb := (RNatCell.bentCellOrbit cell (openedNewCodes Dt L) R' X (Er)).shift_base v
  have hb1 : g (Sum.inl false) (RNatCell.cellFrameSlot cell (openedNewCodes Dt L) Cd false cell.lastSlotL) = v.1 :=
    congrArg Prod.fst hb
  have hb2 : g (Sum.inl true) (RNatCell.cellFrameSlot cell (openedNewCodes Dt L) Cd true cell.lastSlotR) = v.2 :=
    congrArg Prod.snd hb
  have key : ∀ (b : Bool) (j : Fin (Fintype.card (Cd.X (Sum.inl b)))) (sb : Bool)
      (i : Fin (Fintype.card (Cd.X (Sum.inl sb)))),
      (⟨sb, i⟩ : Σ y, Fin (Fintype.card (Cd.X (Sum.inl y)))) = ⟨b, j⟩ →
      (⟨Sum.inl sb, (Fintype.equivFin _).symm (g (Sum.inl sb) i)⟩ : Cd.PlaceQ) =
        ⟨Sum.inl b, (Fintype.equivFin _).symm (g (Sum.inl b) j)⟩ := by
    intro b j sb i h
    obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.mp h
    rw [eq_of_heq hi]
  have hframe : ∀ (jj : Fin (cell.O.n + 2)) (b : Bool) (h : cell.O.sort jj = b),
      (⟨cell.O.sort jj, Fintype.equivFin _
          (FrameChain.slotFramePoint S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd cell.O jj)⟩ :
        Σ y, Fin (Fintype.card (Cd.X (Sum.inl y)))) =
      ⟨b, Fintype.equivFin _ ((Fintype.equivOfCardEq (FrameChain.card_old S.outer (openedNewCodes Dt L).G
        (openedNewCodes Dt L).mixed Cd cell.O b)).symm ⟨jj, h⟩)⟩ := by
    intro jj b h
    subst h
    rfl
  have e0 : (⟨cell.O.sort (Fin.natAdd cell.O.n 0),
      FrameChain.lastTwoPlace S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd cell.O 0⟩ :
        Σ y, Fin (Fintype.card (Cd.X (Sum.inl y)))) =
      ⟨false, RNatCell.cellFrameSlot cell (openedNewCodes Dt L) Cd false cell.lastSlotL⟩ := by
    have hj : cell.M.outerFamily.slotAt cell.O.sort false cell.lastSlotL = Fin.natAdd cell.O.n 0 :=
      cell.lastSlotL_spec.trans (Fin.ext (by simp))
    have hs : cell.O.sort (Fin.natAdd cell.O.n 0) = false :=
      hj ▸ cell.M.outerFamily.sort_slotAt (sort := cell.O.sort) false cell.lastSlotL
    refine (hframe _ false hs).trans ?_
    unfold RNatCell.cellFrameSlot
    congr 3
    exact Subtype.ext hj.symm
  have e1 : (⟨cell.O.sort (Fin.natAdd cell.O.n 1),
      FrameChain.lastTwoPlace S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd cell.O 1⟩ :
        Σ y, Fin (Fintype.card (Cd.X (Sum.inl y)))) =
      ⟨true, RNatCell.cellFrameSlot cell (openedNewCodes Dt L) Cd true cell.lastSlotR⟩ := by
    have hj : cell.M.outerFamily.slotAt cell.O.sort true cell.lastSlotR = Fin.natAdd cell.O.n 1 :=
      cell.lastSlotR_spec.trans (Fin.ext (by simp))
    have hs : cell.O.sort (Fin.natAdd cell.O.n 1) = true :=
      hj ▸ cell.M.outerFamily.sort_slotAt (sort := cell.O.sort) true cell.lastSlotR
    refine (hframe _ true hs).trans ?_
    unfold RNatCell.cellFrameSlot
    congr 3
    exact Subtype.ext hj.symm
  refine ⟨(key false _ _ _ e0).trans ?_, (key true _ _ _ e1).trans ?_⟩
  · rw [hb1]
  · rw [hb2]

end RNatCell.HeadsAtOpened

end SymPlGH.Evaluation.Odd.Record
