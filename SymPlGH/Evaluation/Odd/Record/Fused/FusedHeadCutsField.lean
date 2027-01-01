module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsCopied
public import SymPlGH.Evaluation.Odd.Codes.FrobFrameAlgebraic

/-!
# The head cuts at the copied points have algebraic entries (Theorem 15.20)

Theorem 15.20 (the record field: a finite extension containing the entries), Lemma 15.17.

At a resolution with algebraic coordinates of the regular frame of the opened family, the reader of an action with
algebraic slices at a slot has algebraic entries (`FrameResolution.actionReader_copyImage_algebraic`). The slices of
the action of an old code at its copied point are blocks of the passage through the head letter, which are algebraic,
so the products `D^L_(i_L) D^R_(i_R)` of the head cuts have algebraic entries; they form a finite set at the resolution
(`headCutEntriesAt`, `headCutEntriesAt_algebraic`). A record field containing it contains every entry of the products at
any charged datum over the frame (`ResolvedChargedData.headCut_mem_range_of_at`), the premise `hmemCut` of
`ResolvedChargedData.ExtendedReaders.HeadCuts.ofCopied`: the entries are included when the field is chosen.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution

open Matrix SymPlGH.Even.Record

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The reader of an action with algebraic slices at a slot has algebraic entries.** -/
theorem actionReader_copyImage_algebraic (hF : F.Algebraic) (hι : ∀ a i, IsAlgebraic ℚ (R.ι a i)) (s : σ)
    (i : Fin (Fintype.card (C.X s))) (ρ : (F.code s).H → Matrix Y Y ℂ) (hρ : ∀ h u v, IsAlgebraic ℚ (ρ h u v))
    (p q : Fin k × Y) : IsAlgebraic ℚ (actionReader R.toSlotFrame.mul (R.copyImage s i) ρ p q) := by
  rw [actionReader_apply]
  refine SymPlGH.AlgEntries.sum _ _ fun h _ => ?_
  exact IsAlgebraic.mul (SymPlGH.AlgEntries.sum _ _ fun t _ => IsAlgebraic.mul
    ((R.toSlotFrame_algebraic hF hι).mul _ _) (R.copyImage_algebraic hF hι _ i h t)) (hρ h p.2 q.2)

end SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution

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

variable (r : ∀ s, S.outer.X s)

/-- **The product of the head cuts of the two old codes at their copied points** at a fused letter. -/
abbrev headCutProd (j : Fin 2) (iL : Fin (Fintype.card (Cd.X (Sum.inl false))))
    (iR : Fin (Fintype.card (Cd.X (Sum.inl true)))) :
    Matrix (Fin k × WordIdx (fun _ : Fin (Charged.dLetters period) => qP) (chargedPair period j))
      (Fin k × WordIdx (fun _ : Fin (Charged.dLetters period) => qP) (chargedPair period j)) ℂ :=
  actionReader R'.toSlotFrame.mul (R'.copyImage (Sum.inl false) iL)
      (fun h => (placeSlice (headAction (Dt := Dt) (L := L) r false j) h)ᴴ) *
    actionReader R'.toSlotFrame.mul (R'.copyImage (Sum.inl true) iR)
      (fun h => (placeSlice (headAction (Dt := Dt) (L := L) r true j) h)ᴴ)

/-- **The entries of the products of the head cuts at a resolution**, a finite set of numbers. -/
def headCutEntriesAt : Finset ℂ :=
  Finset.univ.biUnion fun j : Fin 2 => Finset.univ.image fun
    t : Fin (Fintype.card (Cd.X (Sum.inl false))) × Fin (Fintype.card (Cd.X (Sum.inl true))) ×
      (Fin k × WordIdx (fun _ : Fin (Charged.dLetters period) => qP) (chargedPair period j)) ×
      (Fin k × WordIdx (fun _ : Fin (Charged.dLetters period) => qP) (chargedPair period j)) =>
    headCutProd R' r j t.1 t.2.1 t.2.2.1 t.2.2.2

/-- The slices of the action of an old code at its copied point have algebraic entries. -/
theorem headAction_slice_algebraic (o : Bool) (j : Fin 2) (h : ((openedNewCodes Dt L).family.code (Sum.inl o)).H)
    (u v : WordIdx (fun _ : Fin (Charged.dLetters period) => qP) (chargedPair period j)) :
    IsAlgebraic ℚ (placeSlice (headAction (Dt := Dt) (L := L) r o j) h u v) := by
  have hc : ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j)).Algebraic :=
    (openedNewCodes Dt L).charged_algebraic (Charged.chargeOf period (Charged.dletter period (decide (j = 1))
      (ExpansionTable.pairDeg period (decide (j = 1)))))
  exact SymPlGH.AlgEntries.kronecker (M := passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V'
      (openedNewCodes Dt L).W' j).pass (Sum.inl o)) (r o) h) (N := (1 : Matrix (Fin qP × Unit) (Fin qP × Unit) ℂ))
    (fun a b => hc (Sum.inl o) (a, r o) (h, b)) SymPlGH.AlgEntries.one u v

/-- **The entries of the products of the head cuts at a resolution are algebraic numbers** (Section 15). -/
theorem headCutEntriesAt_algebraic (hι : ∀ a i, IsAlgebraic ℚ (R'.ι a i)) :
    ∀ z ∈ headCutEntriesAt (Dt := Dt) (L := L) R' r, IsAlgebraic ℚ z := by
  intro z hz
  obtain ⟨j, -, hz⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
  exact SymPlGH.AlgEntries.mul
    (R'.actionReader_copyImage_algebraic (openedNewCodes Dt L).family_algebraic hι (Sum.inl false) t.1 _
      fun h u v => SymPlGH.AlgEntries.conjTranspose (headAction_slice_algebraic r false j h) u v)
    (R'.actionReader_copyImage_algebraic (openedNewCodes Dt L).family_algebraic hι (Sum.inl true) t.2.1 _
      fun h u v => SymPlGH.AlgEntries.conjTranspose (headAction_slice_algebraic r true j h) u v) _ _

/-- **A record field containing the entries of the products of the head cuts at the resolution contains every entry
of the products** at any charged datum over the frame (the premise `hmemCut` of `HeadCuts.ofCopied`). -/
theorem headCut_mem_range_of_at {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
    {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
    {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
      Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
    (X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd)
    (h : ∀ z ∈ headCutEntriesAt (Dt := Dt) (L := L) R' r, z ∈ X.L.complexEmbedding.range) (j : Fin 2)
    (iL : Fin (X.base.slots (Sum.inl false))) (iR : Fin (X.base.slots (Sum.inl true)))
    (p q : Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) :
    (X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl false)
        (headAction (Dt := Dt) (L := L) r false j) iL *
      X.placeCut (W := WordIdx X.base.letterDim (X.pairOf j)) (Sum.inl true)
        (headAction (Dt := Dt) (L := L) r true j) iR) p q ∈ X.L.complexEmbedding.range :=
  h _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨(iL, iR, p, q), Finset.mem_univ _, rfl⟩⟩)

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
