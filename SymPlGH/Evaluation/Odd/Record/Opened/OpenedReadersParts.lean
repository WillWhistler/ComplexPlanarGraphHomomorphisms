module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersOfAction
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCountsUniform
public import SymPlGH.Evaluation.Odd.Record.FrobFusedRoot
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCountsCopyMovesAt
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# Ranked readers of the comparison codes at every frame from the parts of their action (Lemma 15.17)

Lemma 15.17 (the action of the opened `J` through the passed partition of the actions of
its points, its positions at the centre and its right linearity), Lemma 15.17 (the rank `d_B`, on both sides),
Lemmas 13.19 and 15.16.

The parts of the action of the comparison codes realized in opened words (`OpenedReadersParts`): the actions of the
points with algebraic entries, the actual coaction of the adjoint slices and the natural dagger action by slices; the
counit form `tr ρ_h = d conj(η_h)` of the traces of the slices; the carried form of the readers at every resolution; at
every resolved charged datum the places of the points of `J` of right trace `d tr E_β` against the inverse passage
of every block unit `E_β` of the reference through the pair word; the right linearity at every resolution; and positions
of the places at `kZ` points with copies of the points on the two letters of the pair. They
give, at every resolution of the regular frame, ranked readers with the places passing literally, right linear and with
the dimension counts of `d` (`OpenedReadersParts.readers`): the shape of the readers of the comparison codes of a cell
(`RNatCell.CellReadersAct` at `d` the block dimension of the cell). -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word
open scoped Kronecker
open ComplexRecordData (carriedFibre)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

open scoped Notation.Lp

/-- **The parts of the action of the comparison codes realized in opened words** (Lemmas 15.16 and 15.17): the actions
`Act` of the points with algebraic entries, an actual coaction of the adjoint slices and a natural dagger action by
slices; the slices have the traces `d conj(η_h)` of the counit; at every resolution the readers have the carried form
and are right linear, and at every resolved charged datum the places of the points of `J` have right trace `d tr E_β`
against the inverse passage of every block unit `E_β` of the reference through the pair word; the places have
positions at `kZ` points, and the copies of the points on either letter of the pair cut the projection of a place to
itself at its position and to zero elsewhere. -/
structure OpenedReadersParts (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt) (kZ d : ℕ) where
  /-- The actions of the points of the comparison codes. -/
  Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ
  actAlg : ∀ j w u v, IsAlgebraic ℚ (Act j w u v)
  hactualAdj : ∀ j, (fun (cy : (Dt (RNatSort.comp j)).code.H × WordIdx (fun _ : Fin (Charged.dLetters period) => q)
        (chargedPair period j)) y => (placeSlice (openedPointAction Dt L Act j) cy.1)ᴴ cy.2 y) ∈ (Lp).currentCodeMapBank
      (shores (chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
        (chargedPair period j)))
      (Fin.append (shores (openedKeptWord D period (Dt (RNatSort.comp j)).word)) (shores (chargeWord (Lp) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period j))))
      (currents (chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
        (chargedPair period j)))
      (Fin.append (currents (openedKeptWord D period (Dt (RNatSort.comp j)).word)) (currents (chargeWord (Lp) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period j))))
      (pairPinChart D period j)
      (orderedProductChart (openedKeptChart S (Dt (RNatSort.comp j)).word * (Dt (RNatSort.comp j)).emb)
        (pairPinChart D period j))
  hρ : ∀ j, ((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).PlaceAction (openedPointAction Dt L Act j)
  htr : ∀ j h, (placeSlice (openedPointAction Dt L Act j) h).trace =
    d * star (((openedNewCodes Dt L).family.code (Sum.inr (RNatSort.comp j))).η h ())
  hB : (d : ℂ) ≠ 0
  hcar : ∀ {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R : Cd.FrameResolution k),
    (openedCompReadersOf R Act actAlg hactualAdj hρ).PairCarried
  hcopies : ∀ (Cd : (openedNewCodes Dt L).family.Coords) {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
      (openedNewCodes Dt L).letterSort
      (SymPlGH.Even.Record.pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R')
        ((openedNewCodes Dt L).readers R')))
    (a : Fin 2), ∀ x β,
      ∑ h, ((show Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf a))
          (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf a)) ℂ from
          (R'.z (Sum.inr (RNatSort.comp a)) h x)ᴴ ⊗ₖ placeSlice (openedPointAction Dt L Act a) h) *
        ((X.pairPassB a)ᴴ * ((1 : Matrix (WordIdx X.base.letterDim (X.pairOf a))
            (WordIdx X.base.letterDim (X.pairOf a)) ℂ)
          ⊗ₖ X.blockE β) * X.pairPassB a)).trace = (d : ℂ) * (X.blockE β).trace
  pairRight : ∀ {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R : Cd.FrameResolution k),
    (openedCompReadersOf R Act actAlg hactualAdj hρ).PairRight
  /-- The positions of the places at the first letter of the pair. -/
  posL : ∀ (Cd : (openedNewCodes Dt L).family.Coords) j, Cd.X (Sum.inr (RNatSort.comp j)) → Fin kZ
  /-- The positions of the places at the second letter of the pair. -/
  posR : ∀ (Cd : (openedNewCodes Dt L).family.Coords) j, Cd.X (Sum.inr (RNatSort.comp j)) → Fin kZ
  /-- The copies of the points on the first letter. -/
  copyL : Fin kZ → Matrix (Fin q) (Fin q) ℂ
  /-- The copies of the points on the second letter. -/
  copyR : Fin kZ → Matrix (Fin q) (Fin q) ℂ
  hdiagL : ∀ {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R : Cd.FrameResolution k) j x c,
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (copyL c ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))) *
      R.openedProj (Sum.inr (RNatSort.comp j)) (openedPointAction Dt L Act j) x =
        if c = posL Cd j x then R.openedProj (Sum.inr (RNatSort.comp j)) (openedPointAction Dt L Act j) x else 0
  hdiagR : ∀ {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R : Cd.FrameResolution k) j x c,
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (copyR c ⊗ₖ (1 : Matrix Unit Unit ℂ)))) *
      R.openedProj (Sum.inr (RNatSort.comp j)) (openedPointAction Dt L Act j) x =
        if c = posR Cd j x then R.openedProj (Sum.inr (RNatSort.comp j)) (openedPointAction Dt L Act j) x else 0

variable {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {kZ d : ℕ}

/-- **The readers of the action at a resolution** (Lemma 15.17): the actions of the points of the parts. -/
abbrev OpenedReadersParts.comp (Pt : OpenedReadersParts Dt L kZ d) {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
    (R : Cd.FrameResolution k) : OpenedCompReaders Dt L R :=
  openedCompReadersOf R Pt.Act Pt.actAlg Pt.hactualAdj Pt.hρ

/-- **The dimension counts of `d` from the parts** (Lemma 15.17): the counit form of the traces of the
slices, the carried form of the readers and the right traces at the block units. -/
theorem OpenedReadersParts.counts (Pt : OpenedReadersParts Dt L kZ d) {Cd : (openedNewCodes Dt L).family.Coords}
    {k : ℕ} (R : Cd.FrameResolution k) : FusedSlotCounts d (Pt.comp R) :=
  (Pt.comp R).fusedSlotCounts_of_copyMovesAt d Pt.hB Pt.htr (fun R' => Pt.hcar R') Pt.hcopies

/-- **Ranked readers of the comparison codes at every frame from the parts of their action** (Lemmas 15.16 and 15.17):
at every resolution of the regular frame, ranked readers of rank `d` with the places passing literally and positions
at `kZ` points, right linear and with the dimension counts of `d`. -/
def OpenedReadersParts.readers (Pt : OpenedReadersParts Dt L kZ d) {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
    (R : Cd.FrameResolution k) :
    Σ' J : OpenedRankedReaders Dt L R (placesPass Cd k) (Fin kZ) d,
      J.toOpenedCompReaders.PairRight ∧ FusedSlotCounts d J.toOpenedCompReaders :=
  ⟨openedRankedReadersOf R Pt.Act Pt.actAlg Pt.hactualAdj Pt.hρ d Pt.htr (Pt.posL Cd) (Pt.posR Cd) Pt.copyL Pt.copyR
      (Pt.hdiagL R) (Pt.hdiagR R), Pt.pairRight R, Pt.counts R⟩

end SymPlGH.Evaluation.Odd.Record
