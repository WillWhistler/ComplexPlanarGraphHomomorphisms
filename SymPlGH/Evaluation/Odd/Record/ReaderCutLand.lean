module

public import SymPlGH.Evaluation.Odd.Record.RefinedPieceChart
public import SymPlGH.Evaluation.Odd.Record.HeadCutsRefineLeg
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The reader of a refined piece lies in the range of its cut (Lemma 15.17)

Lemma 15.17 (the refined pieces `E_c Θ_i`), Lemma 15.17.

The reader of a refined slot piece at the bend wire datum is `E_c Θ_(i₀)` read along the matching of its coordinates
with the pair word (`HeadCuts.unitValC_refinedReader_slot`). So every matrix `P` of the pair word with `P E_c = E_c`,
read along the same matching (and any further reindexing), fixes the reader
(`HeadCuts.unitValC_refinedReader_fix`). For head cuts refined by the places of one more code (`refinePlace`) this
holds for the place cut `D^Z_x` of the piece and for the old cut `E_c` (`HeadCuts.refinePlace_reader_placeFix`,
`HeadCuts.refinePlace_reader_cutFix`). An operator fixing the copy `M K` of a cut `K` fixes `M Θ` for every `Θ` in
the range of `K` (`land_of_cutRange`): the landing of a block on the range of the reader of a piece reduces to its
landing on the copy of the cut of the piece.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record
  SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Codes (placeSlice)
open scoped Kronecker

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period]

section Generic

variable {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k}
  {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)} {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData D period Fr Lt letterSort lrd} {E : X.ExtendedReaders}

namespace ResolvedChargedData.ExtendedReaders.HeadCuts

open scoped Notation.Er Notation.Ib_Wb_etc

set_option hygiene false in
local notation "Fs" => Equiv.prodCongr (Equiv.refl (Rb).Reg)
  (RecordDatum.slotWordEquiv (Wb) hp (ExtendedReaders.cd (X := X) s.1))



end ResolvedChargedData.ExtendedReaders.HeadCuts

end Generic

section Places

variable {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R' : Cd.FrameResolution k} {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd}

namespace ResolvedChargedData.ExtendedReaders.HeadCuts

variable {E : X.ExtendedReaders} {H : E.HeadCuts} {sZ : Bool ⊕ (openedNewCodes Dt L).τ}
  {ρZ : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j))
    (((openedNewCodes Dt L).family.code sZ).H × WordIdx X.base.letterDim (X.pairOf j)) ℂ}
  {hρZ : ∀ j, ((openedNewCodes Dt L).family.code sZ).PlaceAction (ρZ j)}
  {hcross : ∀ j c x, H.cut j c * X.placeCut sZ (ρZ j) x = X.placeCut sZ (ρZ j) x * H.cut j c}
  {hcomm : ∀ j c x i, X.placeCut sZ (ρZ j) x * (H.cut j c * X.legPairReader E.srt E.rs E.img E.act j i) =
      (H.cut j c * X.legPairReader E.srt E.rs E.img E.act j i) * X.placeCut sZ (ρZ j) x}
  {hright : ∀ j x, actionReader R'.toSlotFrame.mul (R'.copyImage sZ x) (fun h => (placeSlice (ρZ j) h)ᴴ) *
        rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ =
      rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ *
        (actionReader R'.toSlotFrame.mul (R'.copyImage sZ x) (fun h => (placeSlice (ρZ j) h)ᴴ) ⊗ₖ
          (1 : Matrix (Fin k) (Fin k) ℂ))}
  {hmem : ∀ j c x p q, (H.cut j c * X.placeCut sZ (ρZ j) x) p q ∈ X.L.complexEmbedding.range}

end ResolvedChargedData.ExtendedReaders.HeadCuts

end Places

end SymPlGH.Evaluation.Odd.Record
