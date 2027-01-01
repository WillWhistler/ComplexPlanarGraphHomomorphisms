module

public import SymPlGH.Evaluation.Odd.Record.CompositeCountsSelector
public import SymPlGH.Evaluation.Odd.Record.Centre.CentreRangeCommCell
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Assembly.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# The composite head cuts at a cell have the counts `d_B`, the left side through a centre selector
Lemma 15.17

Lemma 15.17 (the right trace is read on the
supported copies of the centre passage, each with a unique surviving transported index), Lemma 13.19.

On the left each place cut of the centre acts on each comparison reader through a combination of block units, so the
refined piece agrees with the old piece at every block it meets (`trace_eq_of_selector`), and the coarse traces of the
old pieces give the left counts. The right counts of the refined pieces at the blocks they meet are taken as they are
(`hR`): they are read at the surviving transported centre index of each copy (Lemma 15.17), not through the whole
pair bundle (`RNatCell.composite_countsAt_heads_of_selectorL`,
`RNatCell.composite_countsAt_heads_centreHost_selectorL`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
  SymPlGH.Decision.Spaces Word
open ResolvedChargedData ResolvedChargedData.ExtendedReaders
open scoped Kronecker


variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

open scoped Notation.Lp Notation.cw Notation.IX_PC_etc

/-- **The composite head cuts of the frame at a cell have the counts `d_B`, the left side through a centre selector**
(Lemma 15.17): each place cut of the centre acts on each
old piece `E_c Θ_i` through a combination `G = Σ_β g_β E_β` of block units (`hselL`, Lemma 15.17); with the
coarse traces of the old
pieces at the blocks they meet on the left (`hcoarseL`) and the traces of the refined pieces at the right blocks they
meet (`hR`), the composite head cuts have the counts `d_B` with the heads of the frame, refined at the copied points by
the action `ρ_Z` of the centre (`HeadCuts.CentreRefinedCuts`). -/
theorem RNatCell.composite_countsAt_heads_of_selectorL (Y : RNatCell S C finite)
    {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}
    {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
      (openedNewCodes Dt L).letterSort
      (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
    (E : X.ExtendedReaders) (hcross : ∀ j iL iR,
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
          (headAction (Dt := Dt) (L := L) (copiedPt S) false j) iL *
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
          (headAction (Dt := Dt) (L := L) (copiedPt S) true j) iR =
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
          (headAction (Dt := Dt) (L := L) (copiedPt S) true j) iR *
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
          (headAction (Dt := Dt) (L := L) (copiedPt S) false j) iL)
    (hcommL : ∀ j iL i,
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
          (headAction (Dt := Dt) (L := L) (copiedPt S) false j) iL *
        X.legPairReader E.srt E.rs E.img E.act j i =
      X.legPairReader E.srt E.rs E.img E.act j i *
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
          (headAction (Dt := Dt) (L := L) (copiedPt S) false j) iL)
    (hcommR : ∀ j iR i,
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
          (headAction (Dt := Dt) (L := L) (copiedPt S) true j) iR *
        X.legPairReader E.srt E.rs E.img E.act j i =
      X.legPairReader E.srt E.rs E.img E.act j i *
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
          (headAction (Dt := Dt) (L := L) (copiedPt S) true j) iR)
    (hrightL : ∀ j iL, actionReader (Y := WordIdx X.base.letterDim (X.pairOf j)) R'.toSlotFrame.mul
          (R'.copyImage (Sum.inl false) iL)
          (fun h => (placeSlice (headAction (Dt := Dt) (L := L) (copiedPt S) false j) h)ᴴ) *
        rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ =
      rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ *
        (actionReader (Y := WordIdx X.base.letterDim (X.pairOf j)) R'.toSlotFrame.mul
          (R'.copyImage (Sum.inl false) iL)
          (fun h => (placeSlice (headAction (Dt := Dt) (L := L) (copiedPt S) false j) h)ᴴ) ⊗ₖ
          (1 : Matrix (Fin k') (Fin k') ℂ)))
    (hrightR : ∀ j iR, actionReader (Y := WordIdx X.base.letterDim (X.pairOf j)) R'.toSlotFrame.mul
          (R'.copyImage (Sum.inl true) iR)
          (fun h => (placeSlice (headAction (Dt := Dt) (L := L) (copiedPt S) true j) h)ᴴ) *
        rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ =
      rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ *
        (actionReader (Y := WordIdx X.base.letterDim (X.pairOf j)) R'.toSlotFrame.mul
          (R'.copyImage (Sum.inl true) iR)
          (fun h => (placeSlice (headAction (Dt := Dt) (L := L) (copiedPt S) true j) h)ᴴ) ⊗ₖ
          (1 : Matrix (Fin k') (Fin k') ℂ)))
    (hmem : ∀ j iL iR p q,
      (X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
          (headAction (Dt := Dt) (L := L) (copiedPt S) false j) iL *
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
          (headAction (Dt := Dt) (L := L) (copiedPt S) true j) iR) p q ∈ X.L.complexEmbedding.range)
    (hnodup : ∀ j, ((E.rs j).w ++ ([Sum.inl false, Sum.inl true] : List X.base.sorts)).Nodup)
    (H₀ : E.HeadCuts) (e1 : H₀ = HeadCuts.ofPlaces E (Sum.inl false) (Sum.inl true)
        (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) false j)
        (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) true j)
        (fun j => headAction_placeAction (copiedPt S) false j) (fun j => headAction_placeAction (copiedPt S) true j)
        hcross hcommL hcommR hrightL hrightR hmem)
    (HL₀ : H₀.Legs) (e2 : HEq HL₀ (HeadCuts.placesLegs E (Sum.inl false) (Sum.inl true)
        (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) false j)
        (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) true j)
        (fun j => headAction_placeAction (copiedPt S) false j) (fun j => headAction_placeAction (copiedPt S) true j)
        hcross hcommL hcommR hrightL hrightR hmem hnodup))
    (LR₀ : H₀.LegReads HL₀) (e3 : HEq LR₀ (HeadCuts.placesLegReads E (Sum.inl false) (Sum.inl true)
        (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) false j)
        (fun j => headAction (Dt := Dt) (L := L) (copiedPt S) true j)
        (fun j => headAction_placeAction (copiedPt S) false j) (fun j => headAction_placeAction (copiedPt S) true j)
        hcross hcommL hcommR hrightL hrightR hmem hnodup))
    (ρZ : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j))
      (((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H × WordIdx X.base.letterDim (X.pairOf j)) ℂ)
    (hρZ : ∀ j, ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).PlaceAction (ρZ j))
    (BZ : Fin 2 → ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H → Matrix (Fin q) (Fin q) ℂ)
    (e4 : ∀ j h, placeSlice (ρZ j) h = BZ j h ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))
    (hcrossZ : ∀ j c x, H₀.cut j c * X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre)
          (ρZ j) x =
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre)
          (ρZ j) x * H₀.cut j c)
    (hcommZ : ∀ j c x i, X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre)
          (ρZ j) x *
        (H₀.cut j c * X.legPairReader E.srt E.rs E.img E.act j i) =
      (H₀.cut j c * X.legPairReader E.srt E.rs E.img E.act j i) *
        X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre)
          (ρZ j) x)
    (hrightZ : ∀ j x, actionReader (Y := WordIdx X.base.letterDim (X.pairOf j)) R'.toSlotFrame.mul
          (R'.copyImage (Sum.inr RNatSort.centre) x)
          (fun h => (placeSlice (ρZ j) h)ᴴ) * rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ =
      rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ *
        (actionReader (Y := WordIdx X.base.letterDim (X.pairOf j)) R'.toSlotFrame.mul
          (R'.copyImage (Sum.inr RNatSort.centre) x)
          (fun h => (placeSlice (ρZ j) h)ᴴ) ⊗ₖ (1 : Matrix (Fin k') (Fin k') ℂ)))
    (hmemZ : ∀ j c x p q,
      (H₀.cut j c * X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre)
          (ρZ j) x) p q ∈ X.L.complexEmbedding.range)
    (hnodupZ : ∀ j, ((E.rs j).w ++ (HL₀.w j ++ ([Sum.inr RNatSort.centre] : List X.base.sorts))).Nodup)
    (e5 : ∀ j, (fun (cy : ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).H ×
        WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) y =>
          (placeSlice (ρZ j) cy.1)ᴴ cy.2 y) ∈ (Lp).currentCodeMapBank (shores (cw (chargedPair period j)))
      (Fin.append (shores (openedKeptWord D period (Dt RNatSort.centre).word)) (shores (cw (chargedPair period j))))
      (currents (cw (chargedPair period j)))
      (Fin.append (currents (openedKeptWord D period (Dt RNatSort.centre).word)) (currents (cw (chargedPair period j))))
      (pairPinChart D period j)
      (orderedProductChart (openedKeptChart S (Dt RNatSort.centre).word * (Dt RNatSort.centre).emb)
        (pairPinChart D period j)))
    (dB : ℕ)
    (hpass : ∀ a, (X.pairPassB a)ᴴ * X.pairPassB a = 1 ∧ X.pairPassB a * (X.pairPassB a)ᴴ = 1)
    (hCI : (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum.CentralIdemsFromField
      (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws)
    (Gs : ∀ a, Fin (E.rs a).n → H₀.Cut a → Fin (X.base.slots (Sum.inr RNatSort.centre)) → Fin X.refUnits.blocks → ℂ)
    (hselL : ∀ a (i : Fin (E.rs a).n) (c : H₀.Cut a) (x : Fin (X.base.slots (Sum.inr RNatSort.centre))),
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inr RNatSort.centre) (ρZ a) x *
          (H₀.cut a c * X.legPairReader E.srt E.rs E.img E.act a i) =
        ((∑ β, Gs a i c x β • X.blockE β) ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a))
          (WordIdx X.base.letterDim (X.pairOf a)) ℂ)) * (H₀.cut a c * X.legPairReader E.srt E.rs E.img E.act a i))
    (hcoarseL : ∀ a (p : Fin (E.rs a).n × H₀.Cut a) α,
      GLα * (H₀.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1) ≠ 0 →
        (GLα * (H₀.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1)).trace = (dB : ℂ) * (X.blockE α).trace)
    (hR : ∀ a (p : Fin (E.rs a).n × (H₀.Cut a × Fin (X.base.slots (Sum.inr RNatSort.centre)))) α,
      GRα * (X.pairPassB a * PC * (X.pairPassB a)ᴴ) ≠ 0 →
        (GRα * (X.pairPassB a * PC * (X.pairPassB a)ᴴ)).trace = (dB : ℂ) * (X.blockE α).trace) :
    ∃ (H : E.HeadCuts) (HL : H.Legs) (LR : H.LegReads HL),
      (E.headPieces H).CountsAt (dB : (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).L.K) ∧
        Y.HeadsAtOpened rfl R' X E H HL LR ∧ H.CentreRefinedCuts ρZ := by
  set H' := H₀.refinePlace (Sum.inr RNatSort.centre) ρZ hρZ hcrossZ hcommZ hrightZ hmemZ with hH'
  -- the selector as a sum of block units
  have hk : ∀ a (g : Fin X.refUnits.blocks → ℂ),
      (∑ β, g β • X.blockE β) ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a))
          (WordIdx X.base.letterDim (X.pairOf a)) ℂ) =
        ∑ β, g β • (X.blockE β ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a))
          (WordIdx X.base.letterDim (X.pairOf a)) ℂ)) := fun a g => by
    ext u v
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  have hk' : ∀ a (g : Fin X.refUnits.blocks → ℂ),
      (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ) ⊗ₖ
          (∑ β, g β • X.blockE β) =
        ∑ β, g β • ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ)
          ⊗ₖ X.blockE β) := fun a g => by
    ext u v
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hEg : ∀ (g : Fin X.refUnits.blocks → ℂ) α, X.blockE α * ∑ β, g β • X.blockE β = g α • X.blockE α :=
    fun g α => by
      simp only [Finset.mul_sum, Matrix.mul_smul, X.blockE_mul, smul_ite, smul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
  -- the selector commutes with the old pieces
  have hGpc : ∀ a (p : Fin (E.rs a).n × H₀.Cut a) (g : Fin X.refUnits.blocks → ℂ),
      ((∑ β, g β • X.blockE β) ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a))
          (WordIdx X.base.letterDim (X.pairOf a)) ℂ)) * (H₀.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1) =
        (H₀.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1) *
          ((∑ β, g β • X.blockE β) ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a))
            (WordIdx X.base.letterDim (X.pairOf a)) ℂ)) := fun a p g => by
    rw [hk, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, H₀.blockE_piece_comm a p β]
  -- the refined piece is the old piece selected
  have hsel : ∀ a (p : Fin (E.rs a).n × (H₀.Cut a × Fin (X.base.slots (Sum.inr RNatSort.centre)))),
      H'.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1 =
        ((∑ β, Gs a p.1 p.2.1 p.2.2 β • X.blockE β) ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a))
          (WordIdx X.base.letterDim (X.pairOf a)) ℂ)) *
          (H₀.cut a p.2.1 * X.legPairReader E.srt E.rs E.img E.act a p.1) := fun a p => by
    show H₀.cut a p.2.1 * X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inr RNatSort.centre)
        (ρZ a) p.2.2 * X.legPairReader E.srt E.rs E.img E.act a p.1 = _
    rw [hcrossZ a p.2.1 p.2.2, Matrix.mul_assoc, hselL a p.1 p.2.1 p.2.2]
  have hDE : ∀ a (p : Fin (E.rs a).n × (H₀.Cut a × Fin (X.base.slots (Sum.inr RNatSort.centre)))),
      (H₀.cut a p.2.1 * X.legPairReader E.srt E.rs E.img E.act a p.1) *
          (H'.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1) =
        H'.cut a p.2 * X.legPairReader E.srt E.rs E.img E.act a p.1 := fun a p => by
    rw [hsel a p, ← Matrix.mul_assoc, ← hGpc a (p.1, p.2.1), Matrix.mul_assoc,
      (H₀.piece_herm_idem a (p.1, p.2.1)).2]
  refine ⟨_, _, _, H'.headPieces_countsAt_of_blockTraces dB hCI (fun a p α hp => ?_) (fun a p α hp => ?_),
    Y.headsAtOpened_of_centre R' X E hcross hcommL hcommR hrightL hrightR hmem hnodup H₀ e1 HL₀ e2 LR₀ e3 ρZ hρZ BZ e4
      hcrossZ hcommZ hrightZ hmemZ hnodupZ e5,
    HeadCuts.centreRefinedCuts_refinePlace hcross hcommL hcommR hrightL hrightR hmem H₀ e1 ρZ hρZ hcrossZ hcommZ hrightZ
      hmemZ⟩
  · refine trace_eq_of_selector GLα _ _ _ (Gs a p.1 p.2.1 p.2.2 α) _ ?_ (hsel a p) (H'.piece_herm_idem a p).2 (hDE a p)
      (hcoarseL a (p.1, p.2.1) α) hp
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hEg, Matrix.smul_kronecker]
  · exact hR a p α hp


section CentreHost

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open ResolvedChargedData ResolvedChargedData.ExtendedReaders
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]


open scoped Notation.EX Notation.HA Notation.ZA

/-- **The composite head cuts at a cell with the host action of the centre have the counts `d_B`, the left side through
a centre selector** (Lemma 15.17): as
`composite_countsAt_heads_centreHost`, with the absorption replaced by the selector of the centre places on the
old pieces `D^L_(i_L) D^R_(i_R) Θ_i` (`hselL`, Lemma 15.17) and the coarse traces of the old pieces on the left
(`hcoarseL`). -/
theorem composite_countsAt_heads_centreHost_selectorL (Y : RNatCell S C finite)
    {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt) {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
    (R' : Cd.FrameResolution k)
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
      (openedNewCodes Dt L).letterSort
      (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
    (J : OpenedCompReaders Dt L R')
    (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
      X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range)
    (hright : X.ActionReadersRight (ResolvedChargedData.srtJ (L := L)) (Λ := ResolvedChargedData.ΛJ (L := L))
      X.imgJ (X.actJ J))
    (hflip : ∀ t o x, passageBlock (oldMix S (Dt t).code (Dt t).word (Dt t).emb o) x (copiedPt S o) =
      if x = copiedPt S o then 1 else 0)
    (hfield : ∀ z ∈ ResolvedChargedData.headCutEntriesAt (Dt := Dt) (L := L) R' (copiedPt S),
      z ∈ X.L.complexEmbedding.range)
    (hw : ∀ j, (Dt (RNatSort.comp j)).word =
      Y.keptWord ((Y.jRealWord ⊗ Y.jRealWord) ⊗ (Y.jRealWord ⊗ Y.jRealWord))) (c : ℂ)
    (hρ : J.ρ = openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x))
    (hV : ∀ t m, (Dt t).passV m = restrictProbePassage (srcMat D m) ((Dt t).passW m))
    (A : Fin 2 → openedIdx S (Dt RNatSort.centre).word → Matrix (Fin q) (Fin q) ℂ)
    (hActZ : ∀ j t, PassReaderNatural
      ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t)
      ((openedCodeOpening Dt L RNatSort.centre).cable t) (A j))
    (hρZ : ∀ j, ((openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre)).PlaceAction (ZA j))
    (hmarg : ∀ j, Y.CentreControlledMarginal Dt L A (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x) j)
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
    (hZf : ∀ j x p q, X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inr RNatSort.centre) (ZA j) x p q ∈
      X.L.complexEmbedding.range)
    (hCI : (X.fusedInputsSys (EX).srt (EX).rs (EX).readerL (EX).readerLaws).datum.CentralIdemsFromField
      (X.fusedInputsSys (EX).srt (EX).rs (EX).readerL (EX).readerLaws).laws)
    (Gs : ∀ a, Fin ((EX).rs a).n → Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)) →
      Fin (X.base.slots (Sum.inr RNatSort.centre)) → Fin X.refUnits.blocks → ℂ)
    (hselL : ∀ a (i : Fin ((EX).rs a).n) (c : Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true)))
      (x : Fin (X.base.slots (Sum.inr RNatSort.centre))),
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inr RNatSort.centre) (ZA a) x *
          ((X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false) (HA false a) c.1 *
            X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true) (HA true a) c.2) *
            X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a i) =
        ((∑ β, Gs a i c x β • X.blockE β) ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a))
          (WordIdx X.base.letterDim (X.pairOf a)) ℂ)) *
          ((X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false) (HA false a) c.1 *
            X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true) (HA true a) c.2) *
            X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a i))
    (hcoarseL : ∀ a (p : Fin ((EX).rs a).n × (Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true))))
      α,
      (X.blockE α ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ)) *
          ((X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false) (HA false a) p.2.1 *
            X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true) (HA true a) p.2.2) *
            X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a p.1) ≠ 0 →
        ((X.blockE α ⊗ₖ
            (1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ)) *
          ((X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false) (HA false a) p.2.1 *
            X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true) (HA true a) p.2.2) *
            X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a p.1)).trace = (Y.hostDB : ℂ) * (X.blockE α).trace)
    (hR : ∀ a (p : Fin ((EX).rs a).n × ((Fin (X.base.slots (Sum.inl false)) × Fin (X.base.slots (Sum.inl true))) ×
        Fin (X.base.slots (Sum.inr RNatSort.centre)))) α,
      ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ) ⊗ₖ
          X.blockE α) * (X.pairPassB a *
            ((X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false) (HA false a) p.2.1.1 *
              X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true) (HA true a) p.2.1.2) *
              X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inr RNatSort.centre) (ZA a) p.2.2 *
              X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a p.1) * (X.pairPassB a)ᴴ) ≠ 0 →
        (((1 : Matrix (WordIdx X.base.letterDim (X.pairOf a)) (WordIdx X.base.letterDim (X.pairOf a)) ℂ) ⊗ₖ
          X.blockE α) * (X.pairPassB a *
            ((X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl false) (HA false a) p.2.1.1 *
              X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inl true) (HA true a) p.2.1.2) *
              X.placeCut (W := WordIdx X.base.letterDim (X.pairOf a)) (Sum.inr RNatSort.centre) (ZA a) p.2.2 *
              X.legPairReader (EX).srt (EX).rs (EX).img (EX).act a p.1) * (X.pairPassB a)ᴴ)).trace =
          (Y.hostDB : ℂ) * (X.blockE α).trace) :
    ∃ (H : (EX).HeadCuts) (HL : H.Legs) (LR : H.LegReads HL),
      ((EX).headPieces H).CountsAt
        (Y.hostDB : (X.fusedInputsSys (EX).srt (EX).rs (EX).readerL (EX).readerLaws).L.K) ∧
      Y.HeadsAtOpened rfl R' X (EX) H HL LR ∧ H.CentreRefinedCuts (fun j => ZA j) := by
  have hpassX : ∀ a, X.pairPass a =
      R'.carrierPass (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' a) := fun a =>
    ResolvedChargedData.pairPass_carrier (V := (openedNewCodes Dt L).V') (W := (openedNewCodes Dt L).W') X a
  have h := Y.composite_countsAt_heads_of_selectorL R' X (EX)
    (Y.splitHeads_cross L R' X hflip) (Y.splitHeads_commL L R' X J hmem hright hflip hw c hρ hV)
    (Y.splitHeads_commR L R' X J hmem hright hflip hw c hρ hV) (Y.splitHeads_rightL L R' X hflip)
    (Y.splitHeads_rightR L R' X hflip) (RNatCell.splitHeads_mem L R' X hfield)
    (RNatCell.splitHeads_nodup L R' X J hmem hright) _ rfl _ HEq.rfl _ HEq.rfl
    (fun j => ZA j) hρZ
    (fun j h => openedVec (K := (openedNewCodes Dt L).family.code (Sum.inr RNatSort.centre))
      (Dt RNatSort.centre).emb (A j) h)
    (fun j h => ResolvedChargedData.placeSlice_centreHostAction Dt L A j h)
    (fun j c' x => centreHost_comm_placesCut (hActZ := hActZ) X (copiedPt S) j c' x)
    (fun j c' x i => Y.centreCut_comm_pieces_of_marginal L Y.M hV R' X J hmem hright hflip hw c hρ A hActZ hρZ hmarg
      j x c'.1 c'.2 i)
    (fun j x => centreHost_right (hActZ := hActZ) X hρZ hpassX j x)
    (ResolvedChargedData.headCut_centreCut_mem R' _ (Sum.inr RNatSort.centre) (fun j => ZA j) hZf)
    (fun j => ResolvedChargedData.centreLeg_nodup (L := L) j)
    (fun j => centreHost_actualAdj C Y.positive hA j)
    Y.hostDB X.pairPassB_unitary_carrier hCI Gs hselL hcoarseL hR
  exact h

end RNatCell

end CentreHost

end SymPlGH.Evaluation.Odd.Record
