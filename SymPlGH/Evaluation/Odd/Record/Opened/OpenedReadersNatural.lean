module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPlaceCarried
public import SymPlGH.Evaluation.Odd.Record.ExtendedReadersOpenedRight
public import SymPlGH.Evaluation.Odd.Record.FrobFusedRoot

/-!
# The readers of a natural action of the comparison codes are carried and right linear (Lemmas 15.17 and 13.23)

Lemma 15.17 (`J` is brought through `Wᵛ` by its half-passage, the two `C` legs acting by the right action on
`Sᵛ` and the left action on `S` at the matching cut), Lemmas 13.19 and 13.23.

When the action of the comparison codes on their pair words is natural slice by slice for the passages of every code
through the carrier of the pair and through the code, the opened readers of the action have, at every charged datum on
the charged carriers of the frame, the carried form against the passage of the pair word
(`OpenedCompReaders.pairCarried_of_natural`) and are right linear at the pair words
(`OpenedCompReaders.pairRight_of_natural`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R : Cd.FrameResolution k}

namespace OpenedCompReaders

/-- **The readers of an action natural slice by slice are right linear at the pair words**
(Lemmas 13.23, 13.19 and 15.17): at every charged datum on the charged carriers of the frame, the
pair word passing the frame by the
passage of the carrier of the pair. -/
theorem pairRight_of_natural (J : OpenedCompReaders Dt L R)
    (hnat : ∀ j t, PassReaderNatural
      ((frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass t)
      ((openedNewCodes Dt L).family.T t ((ResolvedChargedData.srtJ (L := L)) j)) (placeSlice (J.ρ j))) :
    J.PairRight := fun X =>
  X.openedReaders_right J
    (fun a => ResolvedChargedData.pairPass_carrier (V := (openedNewCodes Dt L).V') (W := (openedNewCodes Dt L).W') X a)
    hnat

end OpenedCompReaders

end SymPlGH.Evaluation.Odd.Record
