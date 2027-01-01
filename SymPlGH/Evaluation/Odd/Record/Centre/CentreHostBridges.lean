module

public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHostAction
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreHeadOpened
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The host action of the centre: right linearity, crossings with the head cuts and the readers, actuality

Lemma 15.17 (the left block action `λ_C(p_h)`; the inclusion from the whole centre code into the
vacuum is natural by Section 15), Lemmas 15.17 and 13.19.

For the host action `ρ_Z = centreHostAction Dt L A` of the centre, the head letter acted on by the coordinates `A_w`
of the opened word of the centre, natural for the passage of every code through the head letter with the cable of
the opened word as line (the action square):

* its place cuts are right linear for the pair passage (`centreHost_right`, the `hrightZ` of `HeadsAtOpened`);
* they commute with the head cuts of the two places of the old codes at their copied points
  (`centreHost_comm_placesCut`, the `hcrossZ`);
* the slices cross the slices of the readers of the comparison codes when the head-letter blocks of the centre commute
  with the middle actions of the readers (`centreHost_cross_opened`, the `hB` of `centreCut_comm_opened`);
* the coaction of its adjoint slices is actual when the coaction of the adjoint coordinates on the head letter is
  (`centreHost_actualAdj`, the actuality component of `HeadsAtOpened`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word SymPlGH.Even.Record
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

open scoped Notation.Lp Notation.cw Notation.cwi

variable {A : Fin 2 → openedIdx S (Dt RNatSort.centre).word → Matrix (Fin q) (Fin q) ℂ}
  (hActZ : ∀ j t, PassReaderNatural
    ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t)
    ((openedCodeOpening Dt L RNatSort.centre).cable t) (A j))

include hActZ in
/-- **The head-letter blocks of the host action of the centre are natural** for the passage of every code. -/
theorem centreHost_blocks_natural (j : Fin 2) (t : Bool ⊕ (openedNewCodes Dt L).τ) :
    PassReaderNatural ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t)
      ((openedNewCodes Dt L).family.T t (Sum.inr RNatSort.centre))
      (fun h => openedVec (K := (openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre))
        (Dt RNatSort.centre).emb (A j) h) :=
  centreEmbBlocks_natural j (A j) (hActZ j) t

section Cuts

variable {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} {R' : Cd.FrameResolution k'}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))

include hActZ in
/-- **The place cuts of the host action of the centre are right linear** for the pair passage (`hrightZ`). -/
theorem centreHost_right
    (hρZ : ∀ j, ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).PlaceAction
      (ResolvedChargedData.centreHostAction Dt L A j))
    (hpass : ∀ a, X.pairPass a =
      R'.carrierPass (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' a)) (j : Fin 2)
    (x : Fin (Fintype.card (Cd.X (Sum.inr RNatSort.centre)))) :
    actionReader (Y := WordIdx X.base.letterDim (X.pairOf j)) R'.toSlotFrame.mul
        (R'.copyImage (Sum.inr RNatSort.centre) x)
        (fun h => (placeSlice (ResolvedChargedData.centreHostAction Dt L A j) h)ᴴ) *
        rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ =
      rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ *
        (actionReader (Y := WordIdx X.base.letterDim (X.pairOf j)) R'.toSlotFrame.mul
          (R'.copyImage (Sum.inr RNatSort.centre) x)
          (fun h => (placeSlice (ResolvedChargedData.centreHostAction Dt L A j) h)ᴴ) ⊗ₖ
          (1 : Matrix (Fin k') (Fin k') ℂ)) :=
  ResolvedChargedData.centreCut_right_pairPass X
    (fun j h => ResolvedChargedData.placeSlice_centreHostAction Dt L A j h)
    (fun j t => centreHost_blocks_natural hActZ j t) hρZ hpass j x

include hActZ in
/-- **The place cuts of the host action of the centre commute with the head cuts of the two places** of the old codes
at their copied points (`hcrossZ`). -/
theorem centreHost_comm_placesCut (r : ∀ s, S.outer.X s) (j : Fin 2)
    (c : Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)))
    (x : Fin (X.base.slots (Sum.inr RNatSort.centre))) :
    X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
          (ResolvedChargedData.headAction (Dt := Dt) (L := L) r false j) c.1 *
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
          (ResolvedChargedData.headAction (Dt := Dt) (L := L) r true j) c.2 *
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre)
        (ResolvedChargedData.centreHostAction Dt L A j) x =
    X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre)
        (ResolvedChargedData.centreHostAction Dt L A j) x *
      (X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
          (ResolvedChargedData.headAction (Dt := Dt) (L := L) r false j) c.1 *
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
          (ResolvedChargedData.headAction (Dt := Dt) (L := L) r true j) c.2) :=
  ResolvedChargedData.centreCut_comm_placesCut X
    (fun j h => ResolvedChargedData.placeSlice_centreHostAction Dt L A j h)
    (fun j t => centreHost_blocks_natural hActZ j t) r j c x

end Cuts

section Actual

/-- **A coaction at a letter beside the wire of a second letter is a coaction at the word of the two letters**, for a
coaction to any chart of a word (for Lemma 15.17). -/
theorem coactionBesideAt (Cp : FramedCyclicPresentation D period) (positive : 0 < q)
    (x₁ x₂ : Fin (Charged.dLetters period)) {a : ℕ} {u : Fin a → Bool} {pc : Fin a → (Lp).PortCurrent} {H : Type}
    [Fintype H] {K : Matrix (Fin a → Fin q ⊕ Fin q) H ℂ} {T : Matrix (H × Fin q) (Fin q) ℂ}
    (hT : T ∈ (Lp).currentCodeMapBank (shores (chargedLetterWord D period x₁))
        (Fin.append u (shores (chargedLetterWord D period x₁)))
        (currents (chargedLetterWord D period x₁))
        (Fin.append pc (currents (chargedLetterWord D period x₁)))
        (wordPinChart (chargedLetterWord D period x₁))
        (orderedProductChart K (wordPinChart (chargedLetterWord D period x₁)))) :
    (fun (cy : H × WordIdx (fun _ : Fin (Charged.dLetters period) => q) [x₁, x₂]) y =>
        T (cy.1, cy.2.1) y.1 *
          (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) [x₂])
            (WordIdx (fun _ : Fin (Charged.dLetters period) => q) [x₂]) ℂ) cy.2.2 y.2) ∈
      (Lp).currentCodeMapBank (shores (cw [x₁, x₂])) (Fin.append u (shores (cw [x₁, x₂])))
        (currents (cw [x₁, x₂])) (Fin.append pc (currents (cw [x₁, x₂])))
        (chargedWordChart D period [x₁, x₂])
        (orderedProductChart K (chargedWordChart D period [x₁, x₂])) := by
  have h1 := one_mem_bank_pinChart (thetaData Cp positive) (cw [x₂]) (cwi [x₂]).symm
  have hm := (Lp).currentCodeMapBank_parallel hT h1
  have ha := (Lp).currentCodeMapBank_assocOutputRight hm
  have k := (Lp).currentCodeMapBank_recastCuts ha rfl rfl (shores_tensor _ _).symm
    (congrArg (Fin.append u) (shores_tensor _ _).symm) (currents_tensor _ _).symm
    (congrArg (Fin.append pc) (currents_tensor _ _).symm)
    (Equiv.refl (WordIdx (fun _ : Fin (Charged.dLetters period) => q) [x₁, x₂]))
    (Equiv.refl (H × WordIdx (fun _ : Fin (Charged.dLetters period) => q) [x₁, x₂]))
    (A' := chargedWordChart D period [x₁, x₂])
    (B' := orderedProductChart K (chargedWordChart D period [x₁, x₂]))
    (by ext z ⟨y₁, y₂⟩; rfl) (by ext z ⟨c, y₁, y₂⟩; rfl)
  exact k

/-- **The adjoint slices of the host action of the centre are actual** (Lemma 15.17): when the coaction of the adjoint
coordinates `(w, y) y' ↦ (A_w)ᴴ (y, y')` on the head letter is a member from its pin chart to the chart of the opened
word of the centre and the pin chart, the coaction of the adjoint slices on the pair word is a member from the pin chart
of the pair to the range chart of the code of the centre and the pin chart (the actuality component of
`RNatCell.HeadsAtOpened`). -/
theorem centreHost_actualAdj (Cp : FramedCyclicPresentation D period) (positive : 0 < q)
    (hA : ∀ j, (fun (wy : openedIdx S (Dt RNatSort.centre).word × Fin q) y => (A j wy.1)ᴴ wy.2 y) ∈
      (Lp).currentCodeMapBank
      (shores (chargedLetterWord D period
        (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1))))))
      (Fin.append (shores (openedKeptWord D period (Dt RNatSort.centre).word)) (shores (chargedLetterWord D period
        (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1)))))))
      (currents (chargedLetterWord D period
        (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1))))))
      (Fin.append (currents (openedKeptWord D period (Dt RNatSort.centre).word)) (currents (chargedLetterWord D period
        (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1)))))))
      (wordPinChart (chargedLetterWord D period
        (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1))))))
      (orderedProductChart (openedKeptChart S (Dt RNatSort.centre).word) (wordPinChart (chargedLetterWord D period
        (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1))))))))
    (j : Fin 2) :
    (fun (cy : ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H ×
        WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) y =>
          (placeSlice (ResolvedChargedData.centreHostAction Dt L A j) cy.1)ᴴ cy.2 y) ∈
      (Lp).currentCodeMapBank (shores (cw (chargedPair period j)))
      (Fin.append (shores (openedKeptWord D period (Dt RNatSort.centre).word)) (shores (cw (chargedPair period j))))
      (currents (cw (chargedPair period j)))
      (Fin.append (currents (openedKeptWord D period (Dt RNatSort.centre).word)) (currents (cw (chargedPair period j))))
      (pairPinChart D period j)
      (orderedProductChart (openedKeptChart S (Dt RNatSort.centre).word * (Dt RNatSort.centre).emb)
        (pairPinChart D period j)) := by
  have hB := embSumCoactionAdj_mem Cp positive
    (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1))))
    (openedKeptChart_iso S (Dt RNatSort.centre).word) (Dt RNatSort.centre).emb (Dt RNatSort.centre).full (A j) (hA j)
  have h := coactionBesideAt Cp positive
    (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDeg period (decide (j = 1))))
    (Charged.dletter period (decide (j = 1)) (ExpansionTable.pairDegV period (decide (j = 1)))) hB
  refine (congrArg (· ∈ _) ?_).mp h
  ext ⟨c, y₁, y₂⟩ ⟨z₁, z₂⟩
  rw [ResolvedChargedData.placeSlice_centreHostAction Dt L A j c]
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  rw [star_mul', ← Matrix.conjTranspose_apply, ← Matrix.conjTranspose_apply (1 : Matrix (Fin q × Unit) _ ℂ),
    conjTranspose_one]
  rfl

end Actual

end SymPlGH.Evaluation.Odd.Record
