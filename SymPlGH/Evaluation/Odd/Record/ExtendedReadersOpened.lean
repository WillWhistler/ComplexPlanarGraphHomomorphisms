module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaders
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedRankedReaders
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaceReader

/-!
# The readers of the fused letters from the action of the comparison codes at the places (Lemmas 15.17 and 13.19)

Lemma 15.17 (the action of the opened `J` on the pair; the reader and its adjoint are
realisable), Lemma 13.19 (opened points: a natural dagger action splits a strand into orthogonal bimodule
projections summing to the identity).

At a resolution `R'` of the regular frame of the coordinates of a family of codes realized in opened words, the action
`ρ` of each comparison code on its pair word gives the readers of the fused letters: the coordinates of the action are
the coordinates `h` of the code, with images `h_(i,h)` at the slots (`FrameResolution.copyImage`) and adjoint slices
`ρ_hᴴ` on the pair word. At the slot `i` the opened reader is the opened projection of the place of the slot
(`FrameResolution.openedProj_eq_actionReader`), so the opened readers are self-adjoint, orthogonal over the slots and
sum to one (`openedProj_conjTranspose`, `openedProj_mul`, `openedProj_sum`); the slot action moves them as the slots,
since it moves the images of the coordinates (`FrameResolution.α_mulVec_copyImage`). With the readers in the record
field and their right linearity this gives the readers of the fused letters (`extendedReadersOfOpened`).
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
  {R' : Cd.FrameResolution k} {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd) (J : OpenedCompReaders Dt L R')

namespace ResolvedChargedData

/-- The sorts of the comparison codes. -/
abbrev srtJ : Fin 2 → Bool ⊕ (openedNewCodes Dt L).τ := fun j => Sum.inr (RNatSort.comp j)

/-- The coordinates of a comparison code. -/
abbrev ΛJ (j : Fin 2) : Type := ((openedNewCodes Dt L).family.code ((srtJ (L := L)) j)).H

/-- The images of the coordinates of a comparison code at the slots of its sort. -/
abbrev imgJ (j : Fin 2) (i : Fin (X.base.slots ((srtJ (L := L)) j))) :
    ((openedNewCodes Dt L).family.code ((srtJ (L := L)) j)).H → Fin X.base.rdim → ℂ :=
  R'.copyImage ((srtJ (L := L)) j) i

/-- The adjoint slices of the action of a comparison code on its pair word. -/
abbrev actJ (j : Fin 2) (h : ((openedNewCodes Dt L).family.code ((srtJ (L := L)) j)).H) :
    Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ :=
  (placeSlice (J.ρ j) h)ᴴ

/-- **The opened reader of the action of a comparison code at a slot**: `∑_h R(h_(i,h)) ⊗ ρ_hᴴ`. -/
abbrev openedReaderJ (j : Fin 2) (i : Fin (X.base.slots ((srtJ (L := L)) j))) :
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) ℂ :=
  X.actionPairReader (srtJ (L := L)) (Λ := ΛJ (L := L)) (X.imgJ) (X.actJ J) j i

/-- At the slot `i` the opened reader of the action is the opened projection of the place of the slot. -/
theorem actionPairReader_openedJ (j : Fin 2) (i : Fin (X.base.slots ((srtJ (L := L)) j))) :
    X.openedReaderJ J j i =
      R'.openedProj ((srtJ (L := L)) j) (J.ρ j) ((Fintype.equivFin (Cd.X ((srtJ (L := L)) j))).symm i) :=
  (R'.openedProj_eq_actionReader (J.hρ j) i).symm

/-- The opened readers of the comparison codes are self-adjoint. -/
theorem openedReaders_herm (j : Fin 2) (i : Fin (X.base.slots ((srtJ (L := L)) j))) :
    (X.openedReaderJ J j i)ᴴ = X.openedReaderJ J j i := by
  rw [X.actionPairReader_openedJ J]
  exact R'.openedProj_conjTranspose (J.hρ j) _

/-- The opened readers of one sort are orthogonal idempotents. -/
theorem openedReaders_orth (j : Fin 2) (i i' : Fin (X.base.slots ((srtJ (L := L)) j))) :
    X.openedReaderJ J j i * X.openedReaderJ J j i' =
      if i = i' then X.openedReaderJ J j i else 0 := by
  have key := R'.openedProj_mul (J.hρ j) ((Fintype.equivFin (Cd.X ((srtJ (L := L)) j))).symm i)
    ((Fintype.equivFin (Cd.X ((srtJ (L := L)) j))).symm i')
  by_cases hii : i = i'
  · subst hii
    exact ((congrArg₂ (· * ·) (X.actionPairReader_openedJ J j i) (X.actionPairReader_openedJ J j i)).trans
      ((key.trans (ite_eq_left rfl)).trans (X.actionPairReader_openedJ J j i).symm)).trans (ite_eq_left rfl).symm
  · exact ((congrArg₂ (· * ·) (X.actionPairReader_openedJ J j i) (X.actionPairReader_openedJ J j i')).trans
      (key.trans (ite_eq_right fun h => hii ((Fintype.equivFin (Cd.X ((srtJ (L := L)) j))).symm.injective h)))).trans
      (ite_eq_right hii).symm

/-- The opened readers of one sort sum to the identity. -/
theorem openedReaders_sum (j : Fin 2) : ∑ i, X.openedReaderJ J j i = 1 := by
  have h := R'.openedProj_sum (J.hρ j)
  rw [← Equiv.sum_comp (Fintype.equivFin (Cd.X ((srtJ (L := L)) j))).symm] at h
  exact (Finset.sum_congr rfl fun i _ => X.actionPairReader_openedJ J j i).trans h

/-- The action of a label on the first factor moves the opened reader of a slot to the opened reader of the moved
slot. -/
theorem openedReaders_moves (g : X.base.Perms) (j : Fin 2) (i : Fin (X.base.slots ((srtJ (L := L)) j))) :
    (X.αB g ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)) *
        X.openedReaderJ J j i =
      X.openedReaderJ J j (g ((srtJ (L := L)) j) i) *
        (X.αB g ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)) :=
  actionReader_transport X.mB (X.αB g) (X.imgJ j i) (X.imgJ j (g ((srtJ (L := L)) j) i)) (X.actJ J j) fun h => by
    have e := ResolvedFrame.α_mul_rightMulM R'.toSlotFrame g (R'.copyImage ((srtJ (L := L)) j) i h)
    erw [R'.α_mulVec_copyImage] at e
    exact e

/-- **The readers of the fused letters from the action of the comparison codes at the places**
(Lemmas 15.17 and 13.19): the coordinates of the codes with their images at the slots and the
adjoint slices of the action, with the
readers in the record field and their right linearity at the pair words. -/
def extendedReadersOfOpened
    (hmem : ∀ j (i : Fin (X.base.slots ((srtJ (L := L)) j))) p q,
      X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range)
    (hright : X.ActionReadersRight (srtJ (L := L)) (Λ := ΛJ (L := L)) (X.imgJ) (X.actJ J)) : X.ExtendedReaders :=
  X.extendedReadersOfAction (srtJ (L := L)) (Λ := ΛJ (L := L)) (X.imgJ) (X.actJ J) hmem (X.openedReaders_herm J)
    (X.openedReaders_orth J) (X.openedReaders_sum J) (fun g j i => X.openedReaders_moves J g j i) hright

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
