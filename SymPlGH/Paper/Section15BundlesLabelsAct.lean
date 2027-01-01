module

public import SymPlGH.Paper.Section15NewCodesPairReaders
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlacesRight

/-!
# Lemma 15.68: an action of two new codes on the pair words, natural for every passage

Lemma 15.68 (the labels act on the doubled wire), Lemmas 13.19, 13.23 and 15.17.

For any new codes `N` with a placement, an action of two of their codes on the pair words of the two fused letters
(`PairCompReaders`) is *natural* when every slice commutes with the passages of every code of the extended family
through the carrier of the pair word and through the acting code (`NaturalPairCompReaders`). The opened readers of a
natural action are right linear at the pair words (`NaturalPairCompReaders.pairRight`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- **A natural action of two new codes on the pair words** (Lemma 15.68): an action of the codes `srt j` on the pair
words (`PairCompReaders`) whose slices are natural for the passages of every code of the extended family through the
carrier of the pair word and through the acting code. -/
structure NaturalPairCompReaders {N : FrobNewCodes S} (Np : N.Placement) (srt : Fin 2 → N.τ)
    extends PairCompReaders Np srt where
  /-- The slices commute with the passages of every code through the pair word and the acting code. -/
  natural : ∀ j t, PassReaderNatural ((frobPairCarrier period N.V' N.W' j).pass t)
    (N.family.T t (Sum.inr (srt j))) (placeSlice (ρ j))

namespace NaturalPairCompReaders

variable {N : FrobNewCodes S} {Np : N.Placement} {srt : Fin 2 → N.τ}

/-- **The opened readers of a natural action are right linear at the pair words** (Lemmas 13.23, 13.19 and 15.17): at
every resolution of the frame and every charged datum on its charged letters. -/
theorem pairRight (J : NaturalPairCompReaders Np srt) {Cd : N.family.Coords} {k : ℕ} (R : Cd.FrameResolution k) :
    J.toPairCompReaders.PairRight R := by
  intro lrd X a i
  have e := X.pairReader_eq_openedProj J.toPairCompReaders a i
  have n := R.openedProj_natural (J.hρ a) (frobPairCarrier period N.V' N.W' a) (J.natural a)
    ((Fintype.equivFin (Cd.X (ResolvedChargedData.pairSrt srt a))).symm i)
  have e' : actionReader R.toSlotFrame.mul (X.pairImg a i) (X.pairSlice J.toPairCompReaders a) =
      R.openedProj (ResolvedChargedData.pairSrt srt a) (J.ρ a)
        ((Fintype.equivFin (Cd.X (ResolvedChargedData.pairSrt srt a))).symm i) := e
  rw [e', ResolvedChargedData.pairPass_carrier X a]
  exact n

end NaturalPairCompReaders

end SymPlGH.Evaluation.Odd.Record
