module

public import SymPlGH.Evaluation.Odd.Record.ExtendedReadersOpened
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameAlgebraic

/-!
# The opened readers of the comparison codes have algebraic entries (Section 15)

Theorem 15.20 (the record field: a finite extension containing the entries), Lemma 15.17.

At a resolution `R'` with algebraic coordinates of the regular frame of a family of codes with algebraic entries, the
opened reader `∑_h R(h_(i,h)) ⊗ ρ_hᴴ` of the action of a comparison code at a slot has algebraic entries when the
action does (`openedReaderJ_algebraic`): the product of the resolved frame and the images of the coordinates are
algebraic. Their entries form a finite set of algebraic numbers (`openedReaderEntries`); a record field containing it
contains every entry of the opened readers (`openedReaderJ_mem_range`), the input `hmem` of
`ResolvedChargedData.extendedReadersOfOpened`. The same entries are formed at the resolution before any charged data
(`openedReaderEntriesAt`), for the construction of the record field (`openedReaderJ_mem_range_of_at`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word
open scoped Kronecker

section Charged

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

end ResolvedChargedData

end Charged

section At

variable {qP : ℕ} {Pr : Presentation qP qP} {R₀ : ResiduePalette Pr} {D : FramedProductData Pr R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}

/-- **The entries of the opened readers of the comparison codes at a resolution**, before any charged data: the
entries of `∑_h R(h_(i,h)) ⊗ ρ_hᴴ` at the slots of the sorts of the comparison codes. -/
def openedReaderEntriesAt (R' : Cd.FrameResolution k) (J : OpenedCompReaders Dt L R') : Finset ℂ :=
  Finset.univ.biUnion fun j : Fin 2 => Finset.univ.image fun
    t : Fin (Fintype.card (Cd.X (Sum.inr (RNatSort.comp j)))) ×
      (Fin k × WordIdx (fun _ : Fin (Charged.dLetters period) => qP) (chargedPair period j)) ×
      (Fin k × WordIdx (fun _ : Fin (Charged.dLetters period) => qP) (chargedPair period j)) =>
    actionReader R'.toSlotFrame.mul (R'.copyImage (Sum.inr (RNatSort.comp j)) t.1)
      (fun h => (placeSlice (J.ρ j) h)ᴴ) t.2.1 t.2.2

/-- **The entries of the opened readers at a resolution are algebraic numbers** (Section 15). -/
theorem openedReaderEntriesAt_algebraic (R' : Cd.FrameResolution k) (J : OpenedCompReaders Dt L R')
    (hF : (openedNewCodes Dt L).family.Algebraic) (hι : ∀ a i, IsAlgebraic ℚ (R'.ι a i)) :
    ∀ z ∈ openedReaderEntriesAt R' J, IsAlgebraic ℚ z := by
  intro z hz
  obtain ⟨j, -, hz⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
  rw [actionReader_apply]
  refine SymPlGH.AlgEntries.sum _ _ fun h _ => ?_
  refine IsAlgebraic.mul (SymPlGH.AlgEntries.sum _ _ fun s _ => IsAlgebraic.mul
    ((R'.toSlotFrame_algebraic hF hι).mul _ _) (R'.copyImage_algebraic hF hι _ t.1 h s)) ?_
  exact SymPlGH.AlgEntries.conjTranspose (fun u v => J.algebraic j u (h, v)) t.2.1.2 t.2.2.2

/-- **A record field containing the entries of the opened readers at the resolution contains every entry of the
opened readers** at any charged data on the resolved frame (the input `hmem` of `extendedReadersOfOpened`). -/
theorem ResolvedChargedData.openedReaderJ_mem_range_of_at {R' : Cd.FrameResolution k}
    {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
    {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
    {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
      Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
    (X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd) (J : OpenedCompReaders Dt L R')
    (h : ∀ z ∈ openedReaderEntriesAt R' J, z ∈ X.L.complexEmbedding.range) (j : Fin 2)
    (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j)))
    (p q : Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) :
    X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range :=
  h _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨(i, p, q), Finset.mem_univ _, rfl⟩⟩)

end At

end SymPlGH.Evaluation.Odd.Record
