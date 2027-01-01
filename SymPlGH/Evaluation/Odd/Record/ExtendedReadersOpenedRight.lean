module

public import SymPlGH.Evaluation.Odd.Record.ExtendedReadersOpened
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlacesRight

/-!
# The opened readers of the comparison codes are right linear at the pair words (Lemmas 15.17 and 13.19)

Lemma 15.17, Lemma 13.19 (opened points: a reader which is a natural dagger action
of a code splits a strand into orthogonal bimodule projections).

At charged data on the charged letters of the resolved frame of a resolution `R'` of the regular frame of a family of
codes realized in opened words, the passage of the frame through the pair word of a fused letter is the passage through
the carrier of the pair (`ResolvedChargedData.pairPass_carrier`, at the charged letters of the frame). The opened
reader of the action of a comparison code at a slot is the opened projection of the place of the slot
(`actionPairReader_openedJ`), and for an action natural slice by slice for the passages of every code through the
pair and through the code, the opened projection commutes with the right action of the frame through the inverse
passage of the carrier (`FrameResolution.openedProj_natural`).
So the opened readers are right linear at the pair words (`openedReaders_right`), the input `hright` of
`ResolvedChargedData.extendedReadersOfOpened`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word
open scoped Kronecker

variable {qP : ℕ} {Pr : Presentation qP qP} {R₀ : ResiduePalette Pr} {D : FramedProductData Pr R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R' : Cd.FrameResolution k}
  {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
  (X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd)
  (J : OpenedCompReaders Dt L R')

namespace ResolvedChargedData

/-- **The opened readers of the action of the comparison codes are right linear at the pair words**
(Lemmas 15.17, 13.19 and 13.23): for an action natural slice by slice for the passages of every code
through the carrier of the
pair and through the code. -/
theorem openedReaders_right
    (hpass : ∀ a, X.pairPass a =
      R'.carrierPass (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' a))
    (hnat : ∀ j t, PassReaderNatural
      ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t)
      ((openedNewCodes Dt L).family.T t ((srtJ (L := L)) j)) (placeSlice (J.ρ j))) :
    X.ActionReadersRight (srtJ (L := L)) (Λ := ΛJ (L := L)) X.imgJ (X.actJ J) := by
  intro a i
  have e : actionReader R'.toSlotFrame.mul (X.imgJ a i) (X.actJ J a) =
      R'.openedProj ((srtJ (L := L)) a) (J.ρ a) ((Fintype.equivFin (Cd.X ((srtJ (L := L)) a))).symm i) :=
    X.actionPairReader_openedJ J a i
  have n := R'.openedProj_natural (J.hρ a)
    (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' a) (hnat a)
    ((Fintype.equivFin (Cd.X ((srtJ (L := L)) a))).symm i)
  rw [hpass a, e]
  exact n

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
