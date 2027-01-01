module

public import SymPlGH.Assembly.CellsReadersActPCut
public import SymPlGH.Evaluation.Odd.Record.Cell.CellHeadPieceCountsAt
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartWCut
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLegRMul
public import SymPlGH.Util.InlineProofs
public import SymPlGH.Assembly.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The readers of the comparison codes on pin-summed sub-codes at every cell, with the counts of their head pieces, as
# the data of the cells of the open statements (Lemmas 15.17 and 15.16)

Section 15.

For `c` times the action by the legs of the chart of the host letters:

* `RNatCell.jScaledPieceCountsAt_of_frames`: the piece counts of the readers of every action with these slices
  (`RNatCell.JScaledPieceCountsAt`) from head cuts with counted pieces and the heads of the frame at every frame
  resolution, charged datum and action with these slices: the readers at another frame are those of the same action;
* `RNatCell.jScaledPieceCountsAt_of_traces`: the same from the traces of the supports of the pieces of the head cuts of
  the scaled legs refined by an action of the centre against the block units
  (`RNatCell.cellHeadPieceCountsRefined_of_traces`), the chart being actual, fixed
  by the position of the cell, with wire words and actual legs, and the passages through `V` the restricted passages
  through `W`;
* `cellsJBinderOf`: at every cell, the sub-code data of the comparison codes on the cut range whose ranges the passages
  of the codes keep (`RNatCell.DiagNatQ`), rescaled by a common real scale `κ`, and at every cross law of
  the old codes on these sub-codes, readers acting by `κ` times the scaled legs of the chart of the host letters, right
  linear, with the counts of their head pieces (`RNatCell.CellReadersActP`, `RNatCell.cellReadersActP_ofNatural`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record Word
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {Dt : RNatSort → OpenedCode S} (L : CrossLaws Dt)

open scoped Notation.EX

set_option hygiene false in
local notation "HCW" => Y.cellHeadCutsScaled L R' X J hmem hright hflip hfield hw c hρ Y.jHostChartW_actual
  Y.realize_jHostChartW_lact Y.jRealWord_pair_wire (Y.cellLegL_actual Y.jHostChartW_actual)
  (Y.cellLegL_cut Y.jHostChartW) (Y.cellLegR_actual Y.jHostChartW_actual) hV

/-- **The piece counts of the scaled legs from head cuts at every frame** (Lemmas 15.17 and 15.16):
if for a finite set of algebraic numbers at each frame resolution, at every frame resolution, charged datum (its
field holding these numbers, its fused datum reading its central idempotents from the field) and
action with the slices of `c` times the legs of the chart of the host letters the readers of the fused letters are cut
by head cuts into pieces with the counts of the block dimension of the cell, with the heads of the frame, refined by
the turned action of the centre with place cuts commuting with the readers, then so are the readers of every such
action at every other frame, these being the readers of the same action. -/
theorem jScaledPieceCountsAt_of_frames (hw : Y.JLegsWords Dt) (c : ℂ)
    (h : ∃ Zc : ∀ (Cd : (openedNewCodes Dt L).family.Coords) {k : ℕ}, Cd.FrameResolution k → Finset ℂ,
      (∀ (Cd : (openedNewCodes Dt L).family.Coords) {k : ℕ} (R' : Cd.FrameResolution k),
        (∀ t i, IsAlgebraic ℚ (R'.ι t i)) → ∀ z ∈ Zc Cd R', IsAlgebraic ℚ z) ∧
      ∀ {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R' : Cd.FrameResolution k)
      (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
        (openedNewCodes Dt L).letterSort
        (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
      (J : OpenedCompReaders Dt L R')
      (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
        X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range)
      (hright : X.ActionReadersRight (ResolvedChargedData.srtJ (L := L)) (Λ := ResolvedChargedData.ΛJ (L := L))
        X.imgJ (X.actJ J))
      (hfield : ∀ z ∈ ResolvedChargedData.headCutEntriesAt (Dt := Dt) (L := L) R' (copiedPt S),
        z ∈ X.L.complexEmbedding.range)
      (hfieldZ : ∀ z ∈ Zc Cd R', z ∈ X.L.complexEmbedding.range)
      (hCI : (X.fusedInputsSys (EX).srt (EX).rs (EX).readerL (EX).readerLaws).datum.CentralIdemsFromField
        (X.fusedInputsSys (EX).srt (EX).rs (EX).readerL (EX).readerLaws).laws)
      (hρ : J.ρ = openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hw j x)),
      ∃ (H : (EX).HeadCuts) (HL : H.Legs) (LR : H.LegReads HL),
        ((EX).headPieces H).CountsAt
          (Y.countScale : (X.fusedInputsSys (EX).srt (EX).rs
            (EX).readerL (EX).readerLaws).L.K) ∧
        Y.HeadsAtOpened rfl R' X (EX) H HL LR ∧ Y.CentreCutsTurned L H ∧ Y.CentreCutsTurnedComm L H) :
    Y.JScaledPieceCountsAt Dt L hw c :=
  fun _ J hρ => h.elim fun Zc hZ => ⟨Zc, hZ.1, fun _ {_} R' X hmem hright hfield hfieldZ hCI =>
    hZ.2 R' X (J.atFrame R') hmem hright hfield hfieldZ hCI hρ⟩

open scoped SymPlGH.Notation.KZ Notation.PZ

set_option hygiene false in
local notation "HRZ" => (HCW).refinePlace (Sum.inr RNatSort.centre) ρZ hρZ hcrossZ hcommZ hrightZ hmemZ

end RNatCell

/-- A product of values of nonzero elements of the field is one. -/
theorem inField_mul {K : Type} [Field K] {e : K →+* ℂ} {a b : ℂ} (ha : ∃ t : K, t ≠ 0 ∧ e t = a)
    (hb : ∃ t : K, t ≠ 0 ∧ e t = b) : ∃ t : K, t ≠ 0 ∧ e t = a * b := by
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨t, ht, rfl⟩ := hb
  exact ⟨s * t, mul_ne_zero hs ht, map_mul e s t⟩

set_option quotPrecheck false
open scoped Notation.SCc_BaseC_etc Notation.HWc_cSc

with_proofs_inline
set_option maxHeartbeats 4200000 in
/-- **The data of the cells of the open statements: readers of the comparison codes on pin-summed sub-codes with the
counts of their head pieces** (Section 15): at every cell,
sub-code data of the two comparison codes on the cut range whose ranges the passages of the codes keep
(`RNatCell.DiagNatQ`), and at every cross law of the old codes on these sub-codes, readers acting by the legs of an
actual chart, right linear, with the counts of their head pieces: the sub-codes are the compressions of the code on
the cut range rescaled by a real scale `κ` common to the two comparison sorts (the orbit size `√|O|` of the copy), so
the legs act on them at `κ` times the scale of the code on the cut range. -/
def cellsJBinderOf (hJ : CellsJCutCompData)
    (hD :
      ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
        (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
          (roots : D.ConjugationRoots)
          (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
            [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
            Σ' (kc : Fin 2 → ℕ) (Dd : ∀ j, RNatCell.CellDiagData cell (SCc (.comp j)).K (SCc (.comp j)).Pw (kc j))
              (_ : ∀ s' j (b b' : (BaseC s').code.H),
                passageBlock ((BaseC s').cable (BaseC (.comp j)).word) b b' *
                  ((BaseC (.comp j)).emb * ((VJc kc Dd) * ((VJc kc Dd))ᴴ) *
                    ((BaseC (.comp j)).emb)ᴴ) =
                ((BaseC (.comp j)).emb * ((VJc kc Dd) * ((VJc kc Dd))ᴴ) *
                    ((BaseC (.comp j)).emb)ᴴ) *
                  passageBlock ((BaseC s').cable (BaseC (.comp j)).word) b b'),
              Σ' (κ : ℂ) (_ : star κ = κ), ∀ j, (Dd j).κ = κ)
    (hLb :
      ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
        (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
          (roots : D.ConjugationRoots)
          (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
            [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
            CrossLaws BaseC)
    (hwB :
      ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
        (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
          (roots : D.ConjugationRoots)
          (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
            [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
            cell.JLegsWords BaseC)
    (hwD :
      ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
        (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
          (roots : D.ConjugationRoots)
          (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
            [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
            cell.JLegsWords DtD)
    (hT :
      ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
        (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
          (roots : D.ConjugationRoots)
          (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
            [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
            (L : CrossLaws DtD),
            openedPointAction _ L (cell.cellLegsAct _ cell.jHostChartW HWc) =
              openedPointAction _ L (cell.cellLegsAct _ (cell.cellLamH ≫ cell.jHostChartW) HWc))
    (hρ :
      ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
        (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
          (roots : D.ConjugationRoots)
          (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
            [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
            (L : CrossLaws DtD),
            cell.JScaledPlaceActionsAt _ L HWc ((hD C hs finite roots pair S cell).2.2.2.1 * cSc))
    (hpc :
      ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
        (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
          (roots : D.ConjugationRoots)
          (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
            [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
            (L : CrossLaws DtD),
            cell.JScaledPieceCountsAt _ L HWc ((hD C hs finite roots pair S cell).2.2.2.1 * cSc))
    (hsel :
      ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
        (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
          (roots : D.ConjugationRoots)
          (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
            [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
            (L : CrossLaws DtD),
            cell.JScaledSelectorAt _ L HWc ((hD C hs finite roots pair S cell).2.2.2.1 * cSc))
    :
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
      (C : FramedCyclicPresentation D (2 ^ s)) (hs : 1 < s) (finite : C.HasFiniteRawType)
        (roots : D.ConjugationRoots)
        (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
          [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite),
          Σ' (kc : Fin 2 → ℕ)
            (Dd : ∀ j, RNatCell.CellDiagData cell (jCutCompEvery hJ C hs finite roots pair S cell j).K
              (jCutCompEvery hJ C hs finite roots pair S cell j).Pw (kc j))
            (_ : cell.DiagNatQ (two_lt_two_pow hs) (cell.cellSorts cell.gradeLetterDataOld cell.centreLetterDataOld
              (jCutCompEvery hJ C hs finite roots pair S cell)) kc Dd),
            ∀ L : CrossLaws (cell.oldCodesD (two_lt_two_pow hs) (jCutCompEvery hJ C hs finite roots pair S cell) kc Dd),
              RNatCell.CellReadersActP cell
                (cell.oldCodesD (two_lt_two_pow hs) (jCutCompEvery hJ C hs finite roots pair S cell) kc Dd) L :=
  fun C hs finite roots pair _ _ S cell =>
    ⟨(hD C hs finite roots pair S cell).1, (hD C hs finite roots pair S cell).2.1,
      (hD C hs finite roots pair S cell).2.2.1, fun L =>
      cell.cellReadersActP_ofNatural L HWc (cellsJLegsCross C finite pair S cell)
        (hT C hs finite roots pair S cell L)
        ((hD C hs finite roots pair S cell).2.2.2.1 * RNatCell.jCutScale (hJ C hs finite roots pair S cell))
        (inField_mul (((hD C hs finite roots pair S cell).2.2.2.2.2 0) ▸
            ((hD C hs finite roots pair S cell).2.1 0).κ_field)
          (RNatCell.jCutScale_field (hJ C hs finite roots pair S cell)))
        (by rw [star_mul', (hD C hs finite roots pair S cell).2.2.2.2.1,
          RNatCell.jCutScale_star (hJ C hs finite roots pair S cell)])
        (hρ C hs finite roots pair S cell L)
        (cell.diag_scaledNatural (two_lt_two_pow hs) SCc _ _ (hLb C hs finite roots pair S cell) L
          (hwB C hs finite roots pair S cell) HWc _
          (RNatCell.scaledLegs_natural (hLb C hs finite roots pair S cell) (hwB C hs finite roots pair S cell) _
            cell.jHostChartW_actual cell.conjNatE_jHostChartW
            (cell.sortsRealized (two_lt_two_pow hs) SCc)
            (RNatCell.cellSorts_realizedBridge cell cell.gradeLetterDataOld cell.centreLetterDataOld
              (jCutCompEveryBridge hJ C hs finite roots pair S cell) (two_lt_two_pow hs))
            (fun _ _ => rfl))
          (hD C hs finite roots pair S cell).2.2.1)
        (hpc C hs finite roots pair S cell L) (hsel C hs finite roots pair S cell L)⟩

end SymPlGH.Evaluation.Odd.Record
