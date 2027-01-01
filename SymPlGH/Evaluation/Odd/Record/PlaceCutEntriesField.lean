module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsField

/-!
# The entries of the place cuts of an action at a resolution (Section 15)

See Section 15.

For an action `ρ` of the code of a sort on the pair words, the entries of its place cuts at a resolution form a finite
set of numbers (`ResolvedChargedData.placeCutEntriesAt`), algebraic when the resolution and the slices of the action
are (`ResolvedChargedData.placeCutEntriesAt_algebraic`). A record field containing them contains every entry of the
place cuts at any charged datum over the frame (`ResolvedChargedData.placeCut_mem_range_of_at`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {qP : ℕ} {Pr : Presentation qP qP} {R₀ : ResiduePalette Pr} {D : FramedProductData Pr R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}
  {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ} (R' : Cd.FrameResolution k)

namespace ResolvedChargedData

variable (s : Bool ⊕ (openedNewCodes Dt L).τ)
  (ρ : ∀ j : Fin 2, Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => qP) (chargedPair period j))
    (((openedNewCodes Dt L).family.code s).H ×
      WordIdx (fun _ : Fin (Charged.dLetters period) => qP) (chargedPair period j)) ℂ)

/-- **The entries of the place cuts of an action at a resolution**, a finite set of numbers. -/
def placeCutEntriesAt : Finset ℂ :=
  Finset.univ.biUnion fun j : Fin 2 => Finset.univ.image fun
    t : Fin (Fintype.card (Cd.X s)) ×
      (Fin k × WordIdx (fun _ : Fin (Charged.dLetters period) => qP) (chargedPair period j)) ×
      (Fin k × WordIdx (fun _ : Fin (Charged.dLetters period) => qP) (chargedPair period j)) =>
    actionReader R'.toSlotFrame.mul (R'.copyImage s t.1) (fun h => (placeSlice (ρ j) h)ᴴ) t.2.1 t.2.2

/-- **The entries of the place cuts of an action with algebraic slices at an algebraic resolution are algebraic**
(for Lemma 15.17). -/
theorem placeCutEntriesAt_algebraic (hι : ∀ a i, IsAlgebraic ℚ (R'.ι a i))
    (hρ : ∀ j h u v, IsAlgebraic ℚ (placeSlice (ρ j) h u v)) :
    ∀ z ∈ placeCutEntriesAt (Dt := Dt) (L := L) R' s ρ, IsAlgebraic ℚ z := by
  intro z hz
  obtain ⟨j, -, hz⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
  exact R'.actionReader_copyImage_algebraic (openedNewCodes Dt L).family_algebraic hι s t.1 _
    (fun h u v => SymPlGH.AlgEntries.conjTranspose (hρ j h) u v) _ _

/-- **A record field containing the entries of the place cuts at the resolution contains every entry of the place
cuts** at any charged datum over the frame. -/
theorem placeCut_mem_range_of_at {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
    {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
    {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
      Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
    (X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd)
    (h : ∀ z ∈ placeCutEntriesAt (Dt := Dt) (L := L) R' s ρ, z ∈ X.L.complexEmbedding.range) (j : Fin 2)
    (i : Fin (X.base.slots s)) (p q : Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) :
    X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) s (ρ j) i p q ∈ X.L.complexEmbedding.range :=
  h _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨(i, p, q), Finset.mem_univ _, rfl⟩⟩)

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
