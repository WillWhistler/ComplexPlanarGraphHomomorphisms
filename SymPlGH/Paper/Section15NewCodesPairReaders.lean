module

public import SymPlGH.Evaluation.Odd.Record.FrobFusedFrame
public import SymPlGH.Evaluation.Odd.Record.ExtendedReadersOpenedField
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPosAvailable
public import SymPlGH.Evaluation.Odd.Codes.FrobFamilyEntries

/-!
# The record frame of any new codes with an action of two of their codes on the pair words

Theorem 15.1, Lemmas 15.17 and 13.19, Lemma 15.67.

For any new codes `N` of the verification component (`FrobNewCodes`, Theorem 13.16 and Lemma 13.19) with a placement
on the local palette, and two of their codes `srt j` (`j : Fin 2`, one for each fused letter), an action of the code
`srt j` on the pair word of the fused letter `j` that is a natural dagger action by its slices, with algebraic entries
and an actual adjoint coaction (`PairCompReaders`), gives:

* the opened readers `Θ_i = ∑_h R(h_(i,h)) ⊗ ρ_hᴴ` at the slots of the sort `srt j`, self-adjoint, orthogonal over the
  slots, summing to one and moved by the slot action, and with their right linearity the readers of the fused letters
  (`ResolvedChargedData.extendedReadersOfPair`);
* the fused record over a given resolution of the regular frame of the extended family, rooted at a minimal nonzero
  available projection below a given nonzero available projection, whose field contains the entries of the opened
  readers and a given finite set of algebraic numbers (`FrobNewCodes.Placement.exists_fusedRecord_pair_le`);
* the readers of the fused letters actual (`FrobNewCodes.Placement.pairReadersActual`), and the fused record with the
  readers of the action, the frame parts of Lemma 15.15, the scalar assertion at the root, the standard bends and the
  split centre (`FrobNewCodes.Placement.exists_fusedFrame_pair_le`);
* when the copied-point pattern at two places of the outer codes is central, the same record frame rooted below the
  pattern, with the family over the record field (`FrobNewCodes.Placement.exists_fusedFrame_pair_at_pattern`).

Nothing here depends on how the new codes are built: the statements hold for the bundles of Lemma 15.67 with the
actions of the bundles of `J` and `J′` on the doubled wire (Lemma 15.68) as for any other new codes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word SymPlGH.Even.Record PhysicalFrame
open SymPlGH.Evaluation.Odd.Structure (leftMulM rightMulM)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

open scoped Notation.Lp Notation.cw

/-- **An action of two of the new codes on the pair words** (Lemmas 13.19 and 15.17): for each fused letter `j`, an
action `ρ j` of the new code `srt j` on the pair word with algebraic entries, the coaction of its adjoint slices an
actual map from the pin chart of the pair to the range chart of the placed code and the pin chart (the reader and its
adjoint are actual), and a natural dagger action by its slices. -/
structure PairCompReaders {N : FrobNewCodes S} (Np : N.Placement) (srt : Fin 2 → N.τ) where
  /-- The action of the code on the pair word. -/
  ρ : ∀ j, Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j))
    ((N.G.code (srt j)).H × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) ℂ
  algebraic : ∀ j u v, IsAlgebraic ℚ (ρ j u v)
  /-- The coaction of the adjoint slices is actual. -/
  actualAdj : ∀ j, (fun (cy : (N.G.code (srt j)).H ×
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) y =>
        (placeSlice (ρ j) cy.1)ᴴ cy.2 y) ∈ (Lp).currentCodeMapBank (shores (cw (chargedPair period j)))
    (Fin.append (shores (Np.amb (srt j))) (shores (cw (chargedPair period j))))
    (currents (cw (chargedPair period j)))
    (Fin.append (currents (Np.amb (srt j))) (currents (cw (chargedPair period j))))
    (pairPinChart D period j)
    (orderedProductChart (Np.ambChart (srt j) * Np.emb (srt j)) (pairPinChart D period j))
  /-- The action is a natural dagger action of the code by its slices. -/
  hρ : ∀ j, (N.family.code (Sum.inr (srt j))).PlaceAction (ρ j)

section Charged

variable {N : FrobNewCodes S} {Np : N.Placement} {srt : Fin 2 → N.τ} {Cd : N.family.Coords} {k : ℕ}
  {R' : Cd.FrameResolution k} {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => q)}
  {letterSort : Fin (2 * period) → Bool ⊕ N.τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
  (X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd) (J : PairCompReaders Np srt)

namespace ResolvedChargedData

variable (srt) in
/-- The sorts of the two acting codes in the extended family. -/
abbrev pairSrt : Fin 2 → Bool ⊕ N.τ := fun j => Sum.inr (srt j)

variable (srt) in
/-- The coordinates of an acting code. -/
abbrev pairΛ (j : Fin 2) : Type := (N.family.code (pairSrt srt j)).H

/-- The images of the coordinates of an acting code at the slots of its sort. -/
abbrev pairImg (j : Fin 2) (i : Fin (X.base.slots (pairSrt srt j))) :
    (N.family.code (pairSrt srt j)).H → Fin X.base.rdim → ℂ :=
  R'.copyImage (pairSrt srt j) i

/-- The adjoint slices of the action of an acting code on its pair word. -/
abbrev pairSlice (j : Fin 2) (h : (N.family.code (pairSrt srt j)).H) :
    Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ :=
  (placeSlice (J.ρ j) h)ᴴ

/-- **The opened reader of the action at a slot**: `∑_h R(h_(i,h)) ⊗ ρ_hᴴ`. -/
abbrev pairReader (j : Fin 2) (i : Fin (X.base.slots (pairSrt srt j))) :
    Matrix (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j))
      (Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) ℂ :=
  X.actionPairReader (pairSrt srt) (Λ := pairΛ srt) X.pairImg (X.pairSlice J) j i

/-- At the slot `i` the opened reader of the action is the opened projection of the place of the slot. -/
theorem pairReader_eq_openedProj (j : Fin 2) (i : Fin (X.base.slots (pairSrt srt j))) :
    X.pairReader J j i =
      R'.openedProj (pairSrt srt j) (J.ρ j) ((Fintype.equivFin (Cd.X (pairSrt srt j))).symm i) :=
  (R'.openedProj_eq_actionReader (J.hρ j) i).symm

/-- The opened readers of the action are self-adjoint. -/
theorem pairReader_herm (j : Fin 2) (i : Fin (X.base.slots (pairSrt srt j))) :
    (X.pairReader J j i)ᴴ = X.pairReader J j i := by
  rw [X.pairReader_eq_openedProj J]
  exact R'.openedProj_conjTranspose (J.hρ j) _

/-- The opened readers of one sort are orthogonal idempotents. -/
theorem pairReader_orth (j : Fin 2) (i i' : Fin (X.base.slots (pairSrt srt j))) :
    X.pairReader J j i * X.pairReader J j i' = if i = i' then X.pairReader J j i else 0 := by
  have key := R'.openedProj_mul (J.hρ j) ((Fintype.equivFin (Cd.X (pairSrt srt j))).symm i)
    ((Fintype.equivFin (Cd.X (pairSrt srt j))).symm i')
  by_cases hii : i = i'
  · subst hii
    exact ((congrArg₂ (· * ·) (X.pairReader_eq_openedProj J j i) (X.pairReader_eq_openedProj J j i)).trans
      ((key.trans (ite_eq_left rfl)).trans (X.pairReader_eq_openedProj J j i).symm)).trans (ite_eq_left rfl).symm
  · exact ((congrArg₂ (· * ·) (X.pairReader_eq_openedProj J j i) (X.pairReader_eq_openedProj J j i')).trans
      (key.trans (ite_eq_right fun h => hii ((Fintype.equivFin (Cd.X (pairSrt srt j))).symm.injective h)))).trans
      (ite_eq_right hii).symm

/-- The opened readers of one sort sum to the identity. -/
theorem pairReader_sum (j : Fin 2) : ∑ i, X.pairReader J j i = 1 := by
  have h := R'.openedProj_sum (J.hρ j)
  rw [← Equiv.sum_comp (Fintype.equivFin (Cd.X (pairSrt srt j))).symm] at h
  exact (Finset.sum_congr rfl fun i _ => X.pairReader_eq_openedProj J j i).trans h

/-- The slot action moves the opened reader of a slot to the opened reader of the moved slot. -/
theorem pairReader_moves (g : X.base.Perms) (j : Fin 2) (i : Fin (X.base.slots (pairSrt srt j))) :
    (X.αB g ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)) *
        X.pairReader J j i =
      X.pairReader J j (g (pairSrt srt j) i) *
        (X.αB g ⊗ₖ (1 : Matrix (WordIdx X.base.letterDim (X.pairOf j)) (WordIdx X.base.letterDim (X.pairOf j)) ℂ)) :=
  actionReader_transport X.mB (X.αB g) (X.pairImg j i) (X.pairImg j (g (pairSrt srt j) i)) (X.pairSlice J j) fun h => by
    have e := ResolvedFrame.α_mul_rightMulM R'.toSlotFrame g (R'.copyImage (pairSrt srt j) i h)
    erw [R'.α_mulVec_copyImage] at e
    exact e

/-- **The readers of the fused letters from the action of two new codes at the places** (Lemmas 15.17 and 13.19): the
coordinates of the codes with their images at the slots and the adjoint slices of the action, with the readers in the
record field and their right linearity at the pair words. -/
def extendedReadersOfPair
    (hmem : ∀ j (i : Fin (X.base.slots (pairSrt srt j))) p q, X.pairReader J j i p q ∈ X.L.complexEmbedding.range)
    (hright : X.ActionReadersRight (pairSrt srt) (Λ := pairΛ srt) X.pairImg (X.pairSlice J)) : X.ExtendedReaders :=
  X.extendedReadersOfAction (pairSrt srt) (Λ := pairΛ srt) X.pairImg (X.pairSlice J) hmem (X.pairReader_herm J)
    (X.pairReader_orth J) (X.pairReader_sum J) (fun g j i => X.pairReader_moves J g j i) hright

end ResolvedChargedData

end Charged

section At

variable {N : FrobNewCodes S} {Np : N.Placement} {srt : Fin 2 → N.τ} {Cd : N.family.Coords} {k : ℕ}

/-- **The entries of the opened readers of the action at a resolution**, before any charged data. -/
def pairReaderEntriesAt (R' : Cd.FrameResolution k) (J : PairCompReaders Np srt) : Finset ℂ :=
  Finset.univ.biUnion fun j : Fin 2 => Finset.univ.image fun
    t : Fin (Fintype.card (Cd.X (Sum.inr (srt j)))) ×
      (Fin k × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) ×
      (Fin k × WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) =>
    actionReader R'.toSlotFrame.mul (R'.copyImage (Sum.inr (srt j)) t.1)
      (fun h => (placeSlice (J.ρ j) h)ᴴ) t.2.1 t.2.2

/-- **The entries of the opened readers at a resolution with algebraic coordinates are algebraic numbers.** -/
theorem pairReaderEntriesAt_algebraic (R' : Cd.FrameResolution k) (J : PairCompReaders Np srt)
    (hF : N.family.Algebraic) (hι : ∀ a i, IsAlgebraic ℚ (R'.ι a i)) :
    ∀ z ∈ pairReaderEntriesAt R' J, IsAlgebraic ℚ z := by
  intro z hz
  obtain ⟨j, -, hz⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hz
  rw [actionReader_apply]
  refine SymPlGH.AlgEntries.sum _ _ fun h _ => ?_
  refine IsAlgebraic.mul (SymPlGH.AlgEntries.sum _ _ fun s _ => IsAlgebraic.mul
    ((R'.toSlotFrame_algebraic hF hι).mul _ _) (R'.copyImage_algebraic hF hι _ t.1 h s)) ?_
  exact SymPlGH.AlgEntries.conjTranspose (fun u v => J.algebraic j u (h, v)) t.2.1.2 t.2.2.2

/-- **A record field containing the entries of the opened readers at the resolution contains every entry of the
opened readers** at any charged data on the resolved frame. -/
theorem ResolvedChargedData.pairReader_mem_range_of_at {R' : Cd.FrameResolution k}
    {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => q)} {letterSort : Fin (2 * period) → Bool ⊕ N.τ}
    {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
      Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
    (X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd) (J : PairCompReaders Np srt)
    (h : ∀ z ∈ pairReaderEntriesAt R' J, z ∈ X.L.complexEmbedding.range) (j : Fin 2)
    (i : Fin (X.base.slots (ResolvedChargedData.pairSrt srt j)))
    (p q : Fin X.base.rdim × WordIdx X.base.letterDim (X.pairOf j)) :
    X.pairReader J j i p q ∈ X.L.complexEmbedding.range :=
  h _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨(i, p, q), Finset.mem_univ _, rfl⟩⟩)

end At

/-- **The opened readers of the action are right linear at the pair words** at every charged data on the charged
letters of the resolved frame of a resolution (Lemmas 13.23, 13.19 and 15.17). -/
def PairCompReaders.PairRight {N : FrobNewCodes S} {Np : N.Placement} {srt : Fin 2 → N.τ}
    (J : PairCompReaders Np srt) {Cd : N.family.Coords} {k : ℕ} (R : Cd.FrameResolution k) : Prop :=
  ∀ {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (N.letterSort a))) →
      Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
    (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters N.charged) N.letterSort lrd),
    X.ActionReadersRight (ResolvedChargedData.pairSrt srt) (Λ := ResolvedChargedData.pairΛ srt) X.pairImg
      (X.pairSlice J)

/-- **The merges at the coordinates of the acting codes** in the merged frame with the uncut slot states. -/
abbrev pairReadImg {N : FrobNewCodes S} (srt : Fin 2 → N.τ) {Cd : N.family.Coords} {k' : ℕ}
    (R' : Cd.FrameResolution k') (j : Fin 2) :=
  R'.copyReadImgOf (ResolvedChargedData.pairSrt srt j)

namespace FrobNewCodes.Placement

variable {N : FrobNewCodes S} (Np : N.Placement) {srt : Fin 2 → N.τ}

section Readers

variable {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (N.letterSort a))) →
    Matrix (Fin k' × Fin q) (Fin k' × Fin q) ℂ}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort lrd)
  (J : PairCompReaders Np srt)
  (hmem : ∀ j (i : Fin (X.base.slots (ResolvedChargedData.pairSrt srt j))) p q,
    X.pairReader J j i p q ∈ X.L.complexEmbedding.range)
  (hright : X.ActionReadersRight (ResolvedChargedData.pairSrt srt) (Λ := ResolvedChargedData.pairΛ srt) X.pairImg
      (X.pairSlice J))

/-- **The reader of a fused letter on the line of a coordinate of an acting code** is the adjoint slice of the action
at the coordinate, read on the coordinates of the fused letter. -/
theorem fusedLineReaders_pair (j : Fin 2) (y : (N.family.code (ResolvedChargedData.pairSrt srt j)).H) :
    X.fusedLineReaders R' (X.extendedReadersOfPair J hmem hright) (pairReadImg srt R') j
        (⟨ResolvedChargedData.pairSrt srt j, y⟩ : N.family.LineP) =
      ((placeSlice (J.ρ j) y)ᴴ).submatrix (X.fusedCoord (X.extendedReadersOfPair J hmem hright) j)
        (X.fusedCoord (X.extendedReadersOfPair J hmem hright) j) := by
  unfold ResolvedChargedData.fusedLineReaders MergedFrame.wordLineReaders
  refine (Finset.sum_eq_single ⟨0, Nat.zero_lt_one⟩
    (fun t _ ht => absurd (Fin.ext (Nat.lt_one_iff.mp t.2)) ht) (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  unfold MergedFrame.readLineReaders
  refine (Finset.sum_eq_single y (fun x _ hx => ?_) (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  · exact ite_eq_right_of_eq_false _ _ (eq_false fun e => hx (eq_of_heq (Sigma.mk.inj e).2).symm)
  · exact ite_eq_left_of_eq_true _ _ (eq_true rfl)

variable {Y : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (Lp).leftOrder ∣ Y.palette.leftOrder} {hr : (Lp).rightOrder ∣ Y.palette.rightOrder}
  (xfer : FineToLocal D period Y hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (C : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

/-- **The readers of the fused letters are actual** (Lemma 15.17: the reader and its adjoint are realisable): the
coaction of the adjoint slices of the action on the pair word is a member at the chart of the placed code, read on the
coordinates of the fused letter. -/
theorem pairReadersActual :
    (Np.familyRanges xfer roots C conj keep).FusedReadersActual Cd R' X (X.extendedReadersOfPair J hmem hright)
      (pairReadImg srt R') := by
  intro a t
  rcases t with ⟨_ | n, ht⟩
  swap
  · exact absurd (show n + 1 < 1 from ht) (by omega)
  have r := (Lp).currentCodeMapBank_recastCuts (J.actualAdj a) rfl rfl rfl rfl rfl rfl
    (X.fusedCoord (X.extendedReadersOfPair J hmem hright) a)
    ((Equiv.refl _).prodCongr (X.fusedCoord (X.extendedReadersOfPair J hmem hright) a))
    (A' := X.fusedChart (X.extendedReadersOfPair J hmem hright) a)
    (B' := orderedProductChart (Np.ambChart (srt a) * Np.emb (srt a))
      (X.fusedChart (X.extendedReadersOfPair J hmem hright) a))
    (by ext z y; rfl) (by ext z ⟨c, y⟩; rfl)
  refine (congrArg (· ∈ _) ?_).mp r
  ext ⟨c, y'⟩ y
  exact (congrFun (congrFun (Np.fusedLineReaders_pair R' X J hmem hright a c) y') y).symm

end Readers

variable {Y : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (Lp).leftOrder ∣ Y.palette.leftOrder} {hr : (Lp).rightOrder ∣ Y.palette.rightOrder}
  (xfer : FineToLocal D period Y hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (C : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

set_option maxHeartbeats 1600000 in
/-- **The fused record over a given resolution of the regular frame of the extended family with the readers of an
action of two new codes, rooted below a given available projection** (Theorem 15.1, Section 15): at the coordinates
`Cd` and a resolution `R'` with algebraic coordinates, the root a minimal nonzero available projection below a nonzero
available projection `e₀` of the frame with algebraic entries; the record field contains the coordinates of the
resolution and of the opening, the entries of the opened readers of the action, the square roots `√n`, `n ≤ q`, the
entries of `e₀` and a given finite set `Z` of algebraic numbers. -/
theorem exists_fusedRecord_pair_le (finite : C.HasFiniteRawType) (O : OuterOpening S.outer)
    (hO : ∀ x i, IsAlgebraic ℚ (O.res.ι x i)) (Cd : N.family.Coords) {k' : ℕ}
    (R' : Cd.FrameResolution k') (J : PairCompReaders Np srt) (hι : ∀ t i, IsAlgebraic ℚ (R'.ι t i))
    {e₀ : Fin k' → ℂ}
    (hEv : frameAvailable R'.toSlotFrame.mul ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R') e₀)
    (hE0 : e₀ ≠ 0) (hEa : ∀ i, IsAlgebraic ℚ (e₀ i)) (Z : Finset ℂ) (hZ : ∀ z ∈ Z, IsAlgebraic ℚ z) :
    ∃ X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
        (pointReaders R'.toSlotFrame (N.points R') (N.readers R')),
      (∀ t i, R'.ι t i ∈ X.L.complexEmbedding.range) ∧ (∀ x i, O.res.ι x i ∈ X.L.complexEmbedding.range) ∧
      X.seed = supportSeed D period pair ∧ X.L.complexEmbedding X.root = 1 ∧ X.fields = recordFields D X.ι ∧
      X.block = recordBlock D ∧ X.invRoot = (1 : ℂ)⁻¹ ∧
      ComplexRecordData.MinimalAvailableProj (C := X.complexData)
        ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R') X.h ∧
      (∀ a, X.base.IsAtomIdem a → X.base.MinimalCentral a) ∧ X.baseK.CentralIdemsFromField X.baseK_laws ∧
      (∀ j (i : Fin (X.base.slots (ResolvedChargedData.pairSrt srt j))) p q,
        X.pairReader J j i p q ∈ X.L.complexEmbedding.range) ∧
      (∀ n ≤ q, ∃ root : X.L.K, X.L.complexEmbedding root = balancedCopyScale n) ∧
      X.complexData.prod X.h e₀ = X.h ∧ (∀ i, e₀ i ∈ X.L.complexEmbedding.range) ∧
      (∀ z ∈ Z, z ∈ X.L.complexEmbedding.range) := by
  have hFr := R'.toSlotFrame_algebraic N.family_algebraic hι
  have hLt := R'.carrierLetters_algebraic hι N.charged N.charged_algebraic
  have hpts : ∀ a, (N.points R' a).Algebraic := fun a => R'.copyPoints_algebraic N.family_algebraic hι _ _
  have mates : (R'.carrierLetters N.charged).Mates (Charged.dual period) (fun _ => rfl) :=
    R'.carrierLetters_mates N.charged (Charged.dual period) (fun _ => rfl) (N.charged_mates C finite)
  obtain ⟨m, e, he, hsum⟩ := exists_resolvedAtomFamily hFr.mul hFr.unit
    ((R'.carrierLetters N.charged).pullback (Charged.chargeOf period))
    (chargedResolvedInputs period D.presentation (FramedCyclicPresentation.localPalette D period) (recordFields₀ D)
      (recordBlock D) (1 : ℂ)⁻¹ (supportSeed D period pair) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  let TJ : Finset ℂ := pairReaderEntriesAt R' J
  have hTJ : ∀ z ∈ TJ, IsAlgebraic ℚ z := pairReaderEntriesAt_algebraic R' J N.family_algebraic hι
  let T : Finset ℂ := ((((Finset.univ.image (fun p : Cd.frameCode.H × Fin k' => R'.ι p.1 p.2) ∪
      Finset.univ.image (fun p : S.outer.Tup O.sort × Fin O.k => O.res.ι p.1 p.2)) ∪ TJ) ∪
    Finset.univ.image (fun p : Fin m × Fin k' => e p.1 p.2)) ∪ (Finset.range (q + 1)).image balancedCopyScale) ∪
    Finset.univ.image e₀
  have hT : ∀ z ∈ T, IsAlgebraic ℚ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · rcases Finset.mem_union.mp hz with hz | hz
        · rcases Finset.mem_union.mp hz with hz | hz
          · rcases Finset.mem_union.mp hz with hz | hz
            · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz; exact hι p.1 p.2
            · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz; exact hO p.1 p.2
          · exact hTJ z hz
        · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz; exact (he p.1).1 p.2
      · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨root, hroot⟩ := roots n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
        rw [← hroot]
        have : FiniteDimensional ℚ D.presentation.field.K :=
          LinearEquiv.finiteDimensional D.presentation.field.coordinates.symm
        exact (Algebra.IsAlgebraic.isAlgebraic root).algHom D.presentation.field.complexEmbedding.toRatAlgHom
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz; exact hEa i
  obtain ⟨X, h1, h2, h3, h4, h5, h6₀, hav, hle, -⟩ := exists_resolvedChargedData_available_le D period
    (R'.carrierLetters N.charged) N.letterSort (N.points R') (N.readers R') hFr hLt hpts (N.readers_algebraic R')
    mates (N.readers_right R') 1 one_ne_zero isAlgebraic_one (supportSeed D period pair)
    (supportSeed_norm D period pair) (supportSeed_algebraic D period pair) (T ∪ Z)
    (fun z hz => (Finset.mem_union.mp hz).elim (hT z) (hZ z))
    ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R')
    ((Np.familyRanges xfer roots C conj keep).rangeFrameAct_algebraic Cd R' hι) hEv hE0
  have h6 : ∀ z ∈ T, z ∈ X.L.complexEmbedding.range := fun z hz => h6₀ z (Finset.mem_union_left _ hz)
  have hrange : ∀ j i, e j i ∈ X.L.complexEmbedding.range := fun j i =>
    h6 _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩))))
  have hsum' : ∑ j, e j = fun i => X.L.complexEmbedding (X.baseK.unit i) :=
    hsum.trans (funext fun i => X.unitVecCK_eq i)
  have hmem : ∀ j (i : Fin (X.base.slots (ResolvedChargedData.pairSrt srt j))) p q,
      X.pairReader J j i p q ∈ X.L.complexEmbedding.range :=
    X.pairReader_mem_range_of_at J fun z hz =>
      h6 z (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hz))))
  have hroots : ∀ n ≤ q, ∃ root : X.L.K, X.L.complexEmbedding root = balancedCopyScale n := fun n hn =>
    h6 _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩)))
  refine ⟨X, fun t i => h6 _ ?_, fun x i => h6 _ ?_, h1, h2, h3, h4, h5, hav,
    X.minimalCentral_of_baseK (RecordDatum.minimalCentral_of_complexAtoms X.baseK_laws R'.toSlotFrame.mul
      (fun i ab => X.embK_mul_eq i ab.1 ab.2) e (fun j => (he j).2) hsum' hrange),
    fun _ hp hpc hpp => RecordDatum.exists_centralIdem_of_complexAtoms X.baseK_laws R'.toSlotFrame.mul
      (fun i ab => X.embK_mul_eq i ab.1 ab.2) e (fun j => (he j).2) hsum' hrange hp hpc hpp, hmem, hroots, hle,
    fun i => h6 _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)),
    fun z hz => h6₀ z (Finset.mem_union_right _ hz)⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(t, i), Finset.mem_univ _, rfl⟩)))))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, i), Finset.mem_univ _, rfl⟩)))))

set_option maxHeartbeats 3200000 in
/-- **The record frame of any new codes with the readers of an action of two of their codes** (Theorem 15.1, Lemmas
15.17 and 15.19, Section 13): at the coordinates `Cd` and a resolution `R'` with algebraic coordinates, the root a
minimal nonzero available projection below a nonzero available projection `e₀` of the frame with algebraic entries,
for the actual elements of the family placed by ranges; the readers of the fused letters are those of the action
(`ResolvedChargedData.extendedReadersOfPair`) and are actual; the fused inputs have the frame parts of Lemma 15.15, the
scalar assertion at the root, the standard bends, the split centre and the square roots `√n`, `n ≤ q`; the record
field contains the entries of `e₀` and a given finite set `Z` of algebraic numbers. -/
theorem exists_fusedFrame_pair_le (finite : C.HasFiniteRawType) (O : OuterOpening S.outer)
    (hO : ∀ x i, IsAlgebraic ℚ (O.res.ι x i)) (Cd : N.family.Coords) {k' : ℕ}
    (R' : Cd.FrameResolution k') (J : PairCompReaders Np srt) (hright : J.PairRight R')
    (hι : ∀ t i, IsAlgebraic ℚ (R'.ι t i)) {e₀ : Fin k' → ℂ}
    (hEv : frameAvailable R'.toSlotFrame.mul ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R') e₀)
    (hE0 : e₀ ≠ 0) (hEa : ∀ i, IsAlgebraic ℚ (e₀ i)) (Z : Finset ℂ)
    (hZ : ∀ z ∈ Z, IsAlgebraic ℚ z) :
    ∃ (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
        (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
      (E' : X.ExtendedReaders),
      (∀ t i, R'.ι t i ∈ X.L.complexEmbedding.range) ∧ (∀ x i, O.res.ι x i ∈ X.L.complexEmbedding.range) ∧
      X.SupportRecord pair ∧ X.L.complexEmbedding X.root = 1 ∧ E'.srt = ResolvedChargedData.pairSrt srt ∧
      (∃ (q' : ℕ) (CL : RecordCodeLegs (X.fusedInputsSys E'.srt E'.rs E'.readerL E'.readerLaws).datum
          (X.fusedInputsSys E'.srt E'.rs E'.readerL E'.readerLaws).laws q') (_ : 0 < q')
        (PF : PhysicalFrame (X.fusedInputsSys E'.srt E'.rs E'.readerL E'.readerLaws).datum q'),
        PhysicalClosure PF (X.fusedInputsSys E'.srt E'.rs E'.readerL E'.readerLaws).laws CL ∧ TopWiring PF ∧
          ∀ (s t : Shape (X.fusedInputsSys E'.srt E'.rs E'.readerL E'.readerLaws).datum.letters) (a : PF.Attach s)
            (b : PF.Attach t),
            (projectiveRay ℂ '' Set.range
              (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite) ∧
      (X.fusedInputsSys E'.srt E'.rs E'.readerL E'.readerLaws).datum.RootScalarAt
        (X.fusedInputsSys E'.srt E'.rs E'.readerL E'.readerLaws).laws ∧
      (X.fusedInputsSys E'.srt E'.rs E'.readerL E'.readerLaws).datum.StandardBends ∧
      (∀ a, (X.fusedInputsSys E'.srt E'.rs E'.readerL E'.readerLaws).datum.IsAtomIdem a →
        (X.fusedInputsSys E'.srt E'.rs E'.readerL E'.readerLaws).datum.MinimalCentral a) ∧
      (X.fusedInputsSys E'.srt E'.rs E'.readerL E'.readerLaws).datum.CentralIdemsFromField
        (X.fusedInputsSys E'.srt E'.rs E'.readerL E'.readerLaws).laws ∧
      (∀ n ≤ q, ∃ root : X.L.K, X.L.complexEmbedding root = balancedCopyScale n) ∧
      X.complexData.prod X.h e₀ = X.h ∧ (∀ i, e₀ i ∈ X.L.complexEmbedding.range) ∧
      (∀ z ∈ Z, z ∈ X.L.complexEmbedding.range) ∧
      ComplexRecordData.MinimalAvailableProj (C := X.complexData)
        ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R') X.h ∧
      ∃ (hmem : ∀ j (i : Fin (X.base.slots (ResolvedChargedData.pairSrt srt j))) p q,
          X.pairReader J j i p q ∈ X.L.complexEmbedding.range),
        E' = X.extendedReadersOfPair J hmem (hright X) ∧
        (Np.familyRanges xfer roots C conj keep).FusedReadersActual Cd R' X (X.extendedReadersOfPair J hmem (hright X))
          (pairReadImg srt R') := by
  have positive : 0 < q := by
    obtain ⟨i, -⟩ := Y.sLive
    exact Fin.pos i
  obtain ⟨X, hR', hO', hseed, hroot1, hfields, hblock, hinv, hav, hsplit, hidems, hmem, hroots, hle, hEL, hZm⟩ :=
    Np.exists_fusedRecord_pair_le xfer roots C conj keep finite O hO Cd R' J hι hEv hE0 hEa Z hZ
  have hX : X.SupportRecord pair := ⟨hseed, hfields, hblock, hinv⟩
  have hcoup := X.couponsFlat_of_supportRecord (X.extendedReadersOfPair J hmem (hright X)) hX C
  have hδ := Np.pairReadersActual R' X J hmem (hright X) xfer roots C conj keep
  refine ⟨X, X.extendedReadersOfPair J hmem (hright X), hR', hO', hX, hroot1, rfl, ?_, ?_,
    X.fusedInputsSys_standardBends _ _ _ _, hsplit, ?_,
    hroots, hle, hEL, hZm, hav, hmem, rfl, hδ⟩
  · exact (Np.familyRanges xfer roots C conj keep).fused_frameParts (Np.familyRanges_full xfer roots C conj keep)
      (local_emptyWire xfer S.charts roots C conj keep) Cd R' X (X.extendedReadersOfPair J hmem (hright X)) C positive
      (pairReadImg srt R') _
      (fun h => local_adjoint C conj keep h) finite hav hδ hcoup
  · exact (Np.familyRanges xfer roots C conj keep).fused_rootScalarAt (Np.familyRanges_full xfer roots C conj keep)
      (local_emptyWire xfer S.charts roots C conj keep) Cd R' X (X.extendedReadersOfPair J hmem (hright X)) C positive
      (pairReadImg srt R') _
      (fun h => local_adjoint C conj keep h) finite hav hδ hcoup
  · exact fun a h => hidems a h

set_option maxHeartbeats 3200000 in
/-- **The record frame of any new codes with the readers of an action of two of their codes, at the position of two
places of the outer codes** (Theorem 15.1 with the position chosen first, Lemmas 15.17 and 15.15): when the
copied-point pattern at the places `l₀'`, `r₀'` is central, the record frame of `exists_fusedFrame_pair_le` exists
rooted at a minimal nonzero available projection below the pattern, and the family is over the record field. -/
theorem exists_fusedFrame_pair_at_pattern (finite : C.HasFiniteRawType) (O : OuterOpening S.outer)
    (hO : ∀ x i, IsAlgebraic ℚ (O.res.ι x i)) (Cd : N.family.Coords) {k' : ℕ}
    (R' : Cd.FrameResolution k') (J : PairCompReaders Np srt) (hright : J.PairRight R')
    (hι : ∀ t i, IsAlgebraic ℚ (R'.ι t i))
    (l₀' : Fin (Fintype.card (Cd.X (Sum.inl false)))) (r₀' : Fin (Fintype.card (Cd.X (Sum.inl true))))
    (hcen : leftMulM R'.toSlotFrame.mul (N.copiedPointPattern R' l₀' r₀') =
      rightMulM R'.toSlotFrame.mul (N.copiedPointPattern R' l₀' r₀'))
    (Z : Finset ℂ) (hZ : ∀ z ∈ Z, IsAlgebraic ℚ z) :
    ∃ (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
        (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
      (hmem : ∀ j (i : Fin (X.base.slots (ResolvedChargedData.pairSrt srt j))) p q,
          X.pairReader J j i p q ∈ X.L.complexEmbedding.range),
      (∀ t i, R'.ι t i ∈ X.L.complexEmbedding.range) ∧ (∀ x i, O.res.ι x i ∈ X.L.complexEmbedding.range) ∧
      X.SupportRecord pair ∧ X.L.complexEmbedding X.root = 1 ∧ N.family.OverL X.L ∧
      (∃ (q' : ℕ) (CL : RecordCodeLegs (X.fusedInputsSys (X.extendedReadersOfPair J hmem (hright X)).srt (X.extendedReadersOfPair J hmem (hright X)).rs (X.extendedReadersOfPair J hmem (hright X)).readerL (X.extendedReadersOfPair J hmem (hright X)).readerLaws).datum (X.fusedInputsSys (X.extendedReadersOfPair J hmem (hright X)).srt (X.extendedReadersOfPair J hmem (hright X)).rs (X.extendedReadersOfPair J hmem (hright X)).readerL (X.extendedReadersOfPair J hmem (hright X)).readerLaws).laws q') (_ : 0 < q') (PF : PhysicalFrame (X.fusedInputsSys (X.extendedReadersOfPair J hmem (hright X)).srt (X.extendedReadersOfPair J hmem (hright X)).rs (X.extendedReadersOfPair J hmem (hright X)).readerL (X.extendedReadersOfPair J hmem (hright X)).readerLaws).datum q'),
        PhysicalClosure PF (X.fusedInputsSys (X.extendedReadersOfPair J hmem (hright X)).srt (X.extendedReadersOfPair J hmem (hright X)).rs (X.extendedReadersOfPair J hmem (hright X)).readerL (X.extendedReadersOfPair J hmem (hright X)).readerLaws).laws CL ∧ TopWiring PF ∧
          ∀ (s t : Shape (X.fusedInputsSys (X.extendedReadersOfPair J hmem (hright X)).srt (X.extendedReadersOfPair J hmem (hright X)).rs (X.extendedReadersOfPair J hmem (hright X)).readerL (X.extendedReadersOfPair J hmem (hright X)).readerLaws).datum.letters) (a : PF.Attach s) (b : PF.Attach t),
            (projectiveRay ℂ '' Set.range
              (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite) ∧
      (X.fusedInputsSys (X.extendedReadersOfPair J hmem (hright X)).srt (X.extendedReadersOfPair J hmem (hright X)).rs (X.extendedReadersOfPair J hmem (hright X)).readerL (X.extendedReadersOfPair J hmem (hright X)).readerLaws).datum.RootScalarAt (X.fusedInputsSys (X.extendedReadersOfPair J hmem (hright X)).srt (X.extendedReadersOfPair J hmem (hright X)).rs (X.extendedReadersOfPair J hmem (hright X)).readerL (X.extendedReadersOfPair J hmem (hright X)).readerLaws).laws ∧ (X.fusedInputsSys (X.extendedReadersOfPair J hmem (hright X)).srt (X.extendedReadersOfPair J hmem (hright X)).rs (X.extendedReadersOfPair J hmem (hright X)).readerL (X.extendedReadersOfPair J hmem (hright X)).readerLaws).datum.StandardBends ∧
      (∀ a, (X.fusedInputsSys (X.extendedReadersOfPair J hmem (hright X)).srt (X.extendedReadersOfPair J hmem (hright X)).rs (X.extendedReadersOfPair J hmem (hright X)).readerL (X.extendedReadersOfPair J hmem (hright X)).readerLaws).datum.IsAtomIdem a → (X.fusedInputsSys (X.extendedReadersOfPair J hmem (hright X)).srt (X.extendedReadersOfPair J hmem (hright X)).rs (X.extendedReadersOfPair J hmem (hright X)).readerL (X.extendedReadersOfPair J hmem (hright X)).readerLaws).datum.MinimalCentral a) ∧ (X.fusedInputsSys (X.extendedReadersOfPair J hmem (hright X)).srt (X.extendedReadersOfPair J hmem (hright X)).rs (X.extendedReadersOfPair J hmem (hright X)).readerL (X.extendedReadersOfPair J hmem (hright X)).readerLaws).datum.CentralIdemsFromField (X.fusedInputsSys (X.extendedReadersOfPair J hmem (hright X)).srt (X.extendedReadersOfPair J hmem (hright X)).rs (X.extendedReadersOfPair J hmem (hright X)).readerL (X.extendedReadersOfPair J hmem (hright X)).readerLaws).laws ∧
      (∀ n ≤ q, ∃ root : X.L.K, X.L.complexEmbedding root = balancedCopyScale n) ∧
      X.complexData.prod X.h (N.copiedPointPattern R' l₀' r₀') = X.h ∧
      (∀ z ∈ Z, z ∈ X.L.complexEmbedding.range) ∧
      ComplexRecordData.MinimalAvailableProj (C := X.complexData)
        ((Np.familyRanges xfer roots C conj keep).rangeFrameAct Cd R') X.h ∧
      (Np.familyRanges xfer roots C conj keep).FusedReadersActual Cd R' X (X.extendedReadersOfPair J hmem (hright X)) (pairReadImg srt R') := by
  obtain ⟨X, E', hR', hO', hX, hroot1, -, hparts, hRS, hSB, hmin, hidems, hroots, hle, -, hZm, hav, hmem, rfl, hδ⟩ :=
    Np.exists_fusedFrame_pair_le xfer roots C conj keep finite O hO Cd R' J hright hι
      (Np.copiedPointPattern_frameAvailable xfer roots C conj keep finite R' l₀' r₀' hcen)
      (N.copiedPointPattern_ne_zero R' l₀' r₀') (N.copiedPointPattern_algebraic R' l₀' r₀' hι) (Z ∪ N.family.entries)
      (fun z hz => (Finset.mem_union.mp hz).elim (hZ z) (N.family.entries_algebraic N.family_algebraic z))
  exact ⟨X, hmem, hR', hO', hX, hroot1,
    N.family.overL_of_entries fun z hz => hZm z (Finset.mem_union_right _ hz), hparts, hRS, hSB, hmin, hidems,
    hroots, hle, fun z hz => hZm z (Finset.mem_union_left _ hz), hav, hδ⟩

end FrobNewCodes.Placement

end SymPlGH.Evaluation.Odd.Record
