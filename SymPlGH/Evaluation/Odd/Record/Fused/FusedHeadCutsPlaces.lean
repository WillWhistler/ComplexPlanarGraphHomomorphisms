module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedReaderPieces
public import SymPlGH.Evaluation.Odd.Record.ExtendedReadersOpened

/-!
# The head cuts of the fused pairs from the places of the old codes (Section 15)

See Section 15.

At a resolution `R'` of the regular frame of the coordinates of a family of codes, an action `ρ` of the code of a sort
`s` on the pair word of a fused letter gives at each place `i` of the sort the place cut
`D^s_i = ∑_h R(h_(i,h)) ⊗ ρ_hᴴ` (`placeCut`), the opened projection of the place
(`FrameResolution.openedProj_eq_actionReader`). The place cuts commute with the left multiplications, are self-adjoint,
orthogonal over the places, sum to one, and are moved by the slot action as the places (`α Z_s(p,i) α⁻¹ = Z_s(p, g i)`).
For two such actions of the codes of the sorts `sL`, `sR` whose place cuts commute, the products
`E_(i_L, i_R) = D^L_(i_L) D^R_(i_R)` over the pairs of places are head cuts of the fused pairs
(`ExtendedReaders.HeadCuts.ofPlaces`), with the product action of the slot permutations on the pairs of places, once
the place cuts commute with the readers of the fused letters and with the right action of the reference through the
inverse passage of the pair word, and the entries of the products lie in the record field. In the paper's construction
the slices are the adjoint passage blocks of the old codes through the head letter, `ρ_p = B_pᴴ ⊗ I_V` (the head cut
of the place), so that `E_c` is the head cut of the old place pair.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces Word
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {qP : ℕ} {Pr : Presentation qP qP} {R₀ : ResiduePalette Pr} {D : FramedProductData Pr R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R' : Cd.FrameResolution k} {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd)

namespace ResolvedChargedData

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **The cut of a place of a sort from an action of its code**: `D^s_i = ∑_h R(h_(i,h)) ⊗ ρ_hᴴ`. -/
abbrev placeCut (s : Bool ⊕ (openedNewCodes Dt L).τ) (ρ : Matrix W (((openedNewCodes Dt L).family.code s).H × W) ℂ)
    (i : Fin (X.base.slots s)) : Matrix (Fin X.base.rdim × W) (Fin X.base.rdim × W) ℂ :=
  actionReader X.mB (R'.copyImage s i) fun h => (placeSlice ρ h)ᴴ

variable {s : Bool ⊕ (openedNewCodes Dt L).τ} {ρ : Matrix W (((openedNewCodes Dt L).family.code s).H × W) ℂ}

/-- For a place action `ρ`, the place cut at a slot is the opened projection at the corresponding point. -/
theorem placeCut_eq (hρ : ((openedNewCodes Dt L).family.code s).PlaceAction ρ) (i : Fin (X.base.slots s)) :
    X.placeCut s ρ i = R'.openedProj s ρ ((Fintype.equivFin (Cd.X s)).symm i) :=
  (R'.openedProj_eq_actionReader hρ i).symm

/-- For a place action, the place cuts are self-adjoint. -/
theorem placeCut_herm (hρ : ((openedNewCodes Dt L).family.code s).PlaceAction ρ) (i : Fin (X.base.slots s)) :
    (X.placeCut s ρ i)ᴴ = X.placeCut s ρ i := by
  rw [X.placeCut_eq hρ]
  exact R'.openedProj_conjTranspose hρ _

/-- For a place action, the place cuts are orthogonal idempotents. -/
theorem placeCut_orth (hρ : ((openedNewCodes Dt L).family.code s).PlaceAction ρ) (i i' : Fin (X.base.slots s)) :
    X.placeCut s ρ i * X.placeCut s ρ i' = if i = i' then X.placeCut s ρ i else 0 := by
  have key := R'.openedProj_mul hρ ((Fintype.equivFin (Cd.X s)).symm i) ((Fintype.equivFin (Cd.X s)).symm i')
  by_cases hii : i = i'
  · subst hii
    exact ((congrArg₂ (· * ·) (X.placeCut_eq hρ i) (X.placeCut_eq hρ i)).trans
      ((key.trans (ite_eq_left rfl)).trans (X.placeCut_eq hρ i).symm)).trans (ite_eq_left rfl).symm
  · exact ((congrArg₂ (· * ·) (X.placeCut_eq hρ i) (X.placeCut_eq hρ i')).trans
      (key.trans (ite_eq_right fun h => hii ((Fintype.equivFin (Cd.X s)).symm.injective h)))).trans
      (ite_eq_right hii).symm

/-- For a place action, the place cuts sum to the identity. -/
theorem placeCut_sum (hρ : ((openedNewCodes Dt L).family.code s).PlaceAction ρ) :
    ∑ i, X.placeCut s ρ i = 1 := by
  have h := R'.openedProj_sum hρ
  rw [← Equiv.sum_comp (Fintype.equivFin (Cd.X s)).symm] at h
  exact (Finset.sum_congr rfl fun i _ => X.placeCut_eq hρ i).trans h

/-- The place cuts commute with the left multiplications of the regular algebra on the first factor. -/
theorem placeCut_left (i : Fin (X.base.slots s)) (x : Fin X.base.rdim → ℂ) :
    (leftMulM X.mB x ⊗ₖ (1 : Matrix W W ℂ)) * X.placeCut s ρ i =
      X.placeCut s ρ i * (leftMulM X.mB x ⊗ₖ (1 : Matrix W W ℂ)) :=
  leftComm_of_left X.mB (X.placeCut s ρ i)
    (fun p a₀ b₀ y => actionReader_left X.mB X.mB_assoc (R'.copyImage s i) (fun h => (placeSlice ρ h)ᴴ) p a₀ b₀ y)
    x

/-- The action of a label on the first factor moves the place cut of a slot to the place cut of the moved slot. -/
theorem placeCut_moves (g : X.base.Perms) (i : Fin (X.base.slots s)) :
    (X.αB g ⊗ₖ (1 : Matrix W W ℂ)) * X.placeCut s ρ i = X.placeCut s ρ (g s i) * (X.αB g ⊗ₖ (1 : Matrix W W ℂ)) :=
  actionReader_transport X.mB (X.αB g) (R'.copyImage s i) (R'.copyImage s (g s i)) (fun h => (placeSlice ρ h)ᴴ)
    fun h => by
      have e := ResolvedFrame.α_mul_rightMulM R'.toSlotFrame g (R'.copyImage s i h)
      erw [R'.α_mulVec_copyImage] at e
      exact e

namespace ExtendedReaders

variable {X} (E : X.ExtendedReaders)

/-- **Head cuts of the fused pairs from the places of two codes** (for Lemma 15.17): for actions `ρL`,
`ρR` of the codes of the sorts `sL`, `sR` on the pair words whose place cuts commute, commute with the readers of the
fused letters and with the right action of the reference through the inverse passage of the pair word, the cuts
`D^L_(i_L) D^R_(i_R)` over the pairs of places, with the product action of the slot permutations, the products read
in the record field. -/
def HeadCuts.ofPlaces (sL sR : Bool ⊕ (openedNewCodes Dt L).τ)
    (ρL : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j))
      (((openedNewCodes Dt L).family.code sL).H × WordIdx X.base.letterDim (X.pairOf j)) ℂ)
    (ρR : ∀ j, Matrix (WordIdx X.base.letterDim (X.pairOf j))
      (((openedNewCodes Dt L).family.code sR).H × WordIdx X.base.letterDim (X.pairOf j)) ℂ)
    (hρL : ∀ j, ((openedNewCodes Dt L).family.code sL).PlaceAction (ρL j))
    (hρR : ∀ j, ((openedNewCodes Dt L).family.code sR).PlaceAction (ρR j))
    (hcross : ∀ j iL iR, X.placeCut sL (ρL j) iL * X.placeCut sR (ρR j) iR =
      X.placeCut sR (ρR j) iR * X.placeCut sL (ρL j) iL)
    (hcommL : ∀ j iL i, X.placeCut sL (ρL j) iL * X.legPairReader E.srt E.rs E.img E.act j i =
      X.legPairReader E.srt E.rs E.img E.act j i * X.placeCut sL (ρL j) iL)
    (hcommR : ∀ j iR i, X.placeCut sR (ρR j) iR * X.legPairReader E.srt E.rs E.img E.act j i =
      X.legPairReader E.srt E.rs E.img E.act j i * X.placeCut sR (ρR j) iR)
    (hrightL : ∀ j iL, actionReader R'.toSlotFrame.mul (R'.copyImage sL iL) (fun h => (placeSlice (ρL j) h)ᴴ) *
        rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ =
      rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ *
        (actionReader R'.toSlotFrame.mul (R'.copyImage sL iL) (fun h => (placeSlice (ρL j) h)ᴴ) ⊗ₖ
          (1 : Matrix (Fin k) (Fin k) ℂ)))
    (hrightR : ∀ j iR, actionReader R'.toSlotFrame.mul (R'.copyImage sR iR) (fun h => (placeSlice (ρR j) h)ᴴ) *
        rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ =
      rightActThrough R'.toSlotFrame.mul (X.pairPass j)ᴴ *
        (actionReader R'.toSlotFrame.mul (R'.copyImage sR iR) (fun h => (placeSlice (ρR j) h)ᴴ) ⊗ₖ
          (1 : Matrix (Fin k) (Fin k) ℂ)))
    (hmem : ∀ j iL iR p q,
      (X.placeCut sL (ρL j) iL * X.placeCut sR (ρR j) iR) p q ∈ X.L.complexEmbedding.range) :
    E.HeadCuts where
  Cut _ := Fin (X.base.slots sL) × Fin (X.base.slots sR)
  cut j c := X.placeCut sL (ρL j) c.1 * X.placeCut sR (ρR j) c.2
  left j c x := mul_comm_of_comm _ _ _ (X.placeCut_left c.1 x) (X.placeCut_left c.2 x)
  herm j c := by
    rw [Matrix.conjTranspose_mul, X.placeCut_herm (hρL j), X.placeCut_herm (hρR j), hcross]
  orth j c c' := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (X.placeCut sR (ρR j) c.2), ← hcross j c'.1 c.2, Matrix.mul_assoc,
      ← Matrix.mul_assoc (X.placeCut sL (ρL j) c.1), X.placeCut_orth (hρL j), X.placeCut_orth (hρR j)]
    obtain ⟨a, b⟩ := c
    obtain ⟨a', b'⟩ := c'
    by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]
  sum j := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, X.placeCut_sum (hρL j), X.placeCut_sum (hρR j), Matrix.mul_one]
  comm j c i := by
    rw [Matrix.mul_assoc, hcommR, ← Matrix.mul_assoc, hcommL, Matrix.mul_assoc]
  right j c := mul_rightAct_of_rightAct _ _ _ (hrightL j c.1) (hrightR j c.2)
  cutAct g _ c := (g sL c.1, g sR c.2)
  cutAct_one _ _ := rfl
  cutAct_mul _ _ _ _ := rfl
  moves g j c := by
    rw [← Matrix.mul_assoc, X.placeCut_moves, Matrix.mul_assoc, X.placeCut_moves, ← Matrix.mul_assoc]
  cutL j c p q := (RingHom.mem_range.1 (hmem j c.1 c.2 p q)).choose
  cutL_emb j c p q := (RingHom.mem_range.1 (hmem j c.1 c.2 p q)).choose_spec

end ExtendedReaders

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
