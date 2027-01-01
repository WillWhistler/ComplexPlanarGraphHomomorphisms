module

public import SymPlGH.Evaluation.Odd.Record.PlaceCutPinnedSlot

/-!
# The pinned sum at a moved slot for general codes (Lemma 15.17)

Lemma 15.17.

The slot action moves the right multiplications by the images of the points for any opened family
(`αB_rightMulM_copy_general`, `pin_sum_at_moved_slot_general`).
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

variable {qP : ℕ} {Pr : Presentation qP qP} {R₀ : ResiduePalette Pr} {D : FramedProductData Pr R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {N₀ : FrobNewCodes S} {Cd : N₀.family.Coords} {k : ℕ}
  {R' : Cd.FrameResolution k} {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → Bool ⊕ N₀.τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd)

namespace ResolvedChargedData


/-- Conjugating the right multiplication by a copy image by the slot twist `g` moves it to the copy
image at the moved slot. -/
theorem αB_rightMulM_copy_general {s : Bool ⊕ N₀.τ} (g : X.base.Perms) (j : Fin (X.base.slots s))
    (h : (N₀.family.code s).H) :
    X.αB g * rightMulM X.mB (R'.copyImage s j h) * X.αB g⁻¹ = rightMulM X.mB (R'.copyImage s (g s j) h) := by
  have e := ResolvedFrame.α_rightMulM_conj R'.toSlotFrame (show SlotPerm _ from g) (R'.copyImage s j h)
  erw [R'.α_mulVec_copyImage] at e
  exact e

/-- A twisted pinned sum read at a moved slot is the sum of the pinned terms at the copy images of
the moved slot. -/
theorem pin_sum_at_moved_slot_general {H T Z : Type} [Fintype H] [Fintype T] {s : Bool ⊕ N₀.τ}
    (g : X.base.Perms) (j x : Fin (X.base.slots s)) (hx : g s j = x)
    (e : H ≃ (N₀.family.code s).H)
    (α β : Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ)
    (F : T → Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ)
    (Rr : H → Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ) (N : H → T → Matrix Z Z ℂ)
    (hα : α = X.αB g) (hβ : β = X.αB g⁻¹)
    (hR : ∀ h, Rr h = rightMulM X.mB (R'.copyImage s j (e h))) :
    (∑ t, ∑ h, (F t * (α * Rr h * β)) ⊗ₖ N h t) =
      ∑ t, ∑ z, (F t * rightMulM X.mB (R'.copyImage s x z)) ⊗ₖ N (e.symm z) t := by
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Equiv.sum_comp e (fun z => (F t * rightMulM X.mB (R'.copyImage s x z)) ⊗ₖ N (e.symm z) t)]
  exact Finset.sum_congr rfl fun h _ => by
    rw [hα, hβ, hR, X.αB_rightMulM_copy_general, hx, Equiv.symm_apply_apply]

end ResolvedChargedData
end SymPlGH.Evaluation.Odd.Record
