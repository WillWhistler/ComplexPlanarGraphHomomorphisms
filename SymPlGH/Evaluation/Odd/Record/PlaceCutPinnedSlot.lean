module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsPlaces
public import SymPlGH.Evaluation.Odd.Record.LandPlaceCutPinned

/-!
# The place cut of a slot moved from another slot, in the pinned form (Lemmas 15.17 and 13.27)

Lemma 15.17 (the block at `i` is carried to the block at the moved index),
Lemma 13.27.

The slot action of the frame carries right multiplications to right multiplications, `α_g R(w) α_g⁻¹ = R(α_g w)`
(`ResolvedFrame.α_rightMulM_conj`), and moves the images of the points, `α_g γ_(s, j) = γ_(s, g j)`. So the place cut
`D^s_x` of an action by places whose slices act on the first letter, `ρ_c = B_c ⊗ 1`, read along a matching with
`r × (Y₁ × Y₂)`, is the pinned place cut `pinnedPlaceCut α_g α_(g⁻¹) (t · cup) (R(γ_(s, j))) (t⁻¹ B)` for any slot `j`
with `g j = x` (`ResolvedChargedData.placeCut_pinned`), and its mirror on the second letter
(`ResolvedChargedData.placeCut_pinnedR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

/-- **The slot action conjugates right multiplications** (Lemma 13.27): `α_g R(w) α_(g⁻¹) = R(α_g w)`. -/
theorem _root_.SymPlGH.Evaluation.Frames.ResolvedFrame.α_rightMulM_conj {Γ : Type} [Group Γ] [Fintype Γ]
    [DecidableEq Γ] {k : ℕ} (Fr : ResolvedFrame Γ k) (g : Γ) (w : Fin k → ℂ) :
    Fr.α g * rightMulM Fr.mul w * Fr.α g⁻¹ = rightMulM Fr.mul (Fr.α g *ᵥ w) := by
  rw [Fr.α_mul_rightMulM, Matrix.mul_assoc, ← Fr.α_mul, mul_inv_cancel, Fr.α_one, Matrix.mul_one]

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

variable {Y₁ Y₂ W : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype W] [DecidableEq W]
  {s : Bool ⊕ (openedNewCodes Dt L).τ} {ρ : Matrix W (((openedNewCodes Dt L).family.code s).H × W) ℂ}

/-- The right multiplication by the image of a point at a slot moved by the slot action:
`α_g R(γ_(s, j) h) α_(g⁻¹) = R(γ_(s, g j) h)`. -/
theorem αB_rightMulM_copyImage (g : X.base.Perms) (j : Fin (X.base.slots s))
    (h : ((openedNewCodes Dt L).family.code s).H) :
    X.αB g * rightMulM X.mB (R'.copyImage s j h) * X.αB g⁻¹ = rightMulM X.mB (R'.copyImage s (g s j) h) := by
  have e := ResolvedFrame.α_rightMulM_conj R'.toSlotFrame (show SlotPerm _ from g) (R'.copyImage s j h)
  erw [R'.α_mulVec_copyImage] at e
  exact e

/-- The place cut of a moved slot with the slot action conjugating each right multiplication. -/
theorem placeCut_eq_conj (g : X.base.Perms) (j : Fin (X.base.slots s)) :
    X.placeCut s ρ (g s j) = ∑ h, (X.αB g * rightMulM X.mB (R'.copyImage s j h) * X.αB g⁻¹) ⊗ₖ
      (placeSlice ρ h)ᴴ := by
  simp only [X.αB_rightMulM_copyImage]
  rfl

/-- **The place cut of a moved slot in the pinned form, first letter** (Lemma 15.17). -/
theorem placeCut_pinned (hρ : ((openedNewCodes Dt L).family.code s).PlaceAction ρ) (e : Y₁ × Y₂ ≃ W)
    (B : ((openedNewCodes Dt L).family.code s).H → Matrix Y₁ Y₁ ℂ)
    (hB : ∀ c, (placeSlice ρ c).submatrix e e = B c ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) (g : X.base.Perms)
    (j x : Fin (X.base.slots s)) (hx : g s j = x) (t : ℂ) (ht : t ≠ 0) :
    (X.placeCut s ρ x).submatrix (Equiv.prodCongr (Equiv.refl _) e) (Equiv.prodCongr (Equiv.refl _) e) =
      pinnedPlaceCut (X.αB g) (X.αB g⁻¹) (fun p => t * ((openedNewCodes Dt L).family.code s).cup p.1 p.2)
        (fun h => rightMulM X.mB (R'.copyImage s j h)) (fun c => t⁻¹ • B c) := by
  subst hx
  rw [X.placeCut_eq_conj g j]
  exact pinnedPlaceCut_of_slices e (X.αB g) (X.αB g⁻¹) (fun h => rightMulM X.mB (R'.copyImage s j h))
    (fun c => placeSlice ρ c) B hB _ hρ.dagger t ht

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
