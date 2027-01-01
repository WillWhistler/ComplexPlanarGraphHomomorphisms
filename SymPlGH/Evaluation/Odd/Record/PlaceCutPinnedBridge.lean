module

public import SymPlGH.Evaluation.Odd.Record.PlaceCutPinnedSlot
public import SymPlGH.Evaluation.Odd.Record.LandRefinedCopy

/-!
# The pinned place cut of the left landing from the place cut of a moved slot (Lemma 15.17)

See Lemmas 15.17 and 13.27.

`ResolvedChargedData.pinnedPlaceCut_eq_placeCut`: the pinned place cut with the slot twists `α = α_g`, `β = α_(g⁻¹)`,
the weights `t · cup`, the right multiplications by the images of the points at the slot `j` and the slices `t⁻¹ B`,
all read along an equivalence `e_H` of the points, is the place cut of the moved slot `x = g j` read along a matching
`e` of the pair word, once the slices of the action are `B_c ⊗ 1` along `e` (`placeCut_pinned`, `pinnedPlaceCut_reindex`):
the premise `hDsub` of the left landing from its four bridges.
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
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R' : Cd.FrameResolution k} {Lt : ResolvedLetters R'.toSlotFrame (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → Bool ⊕ (openedNewCodes Dt L).τ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) →
    Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period R'.toSlotFrame Lt letterSort lrd)

namespace ResolvedChargedData

variable {Y₁ Y₂ W : Type} [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂] [Fintype W] [DecidableEq W]
  {s : Bool ⊕ (openedNewCodes Dt L).τ} {ρ : Matrix W (((openedNewCodes Dt L).family.code s).H × W) ℂ}

/-- **The pinned place cut of the left landing is the place cut of the moved slot** (Lemma 15.17): from the
slices `B_c ⊗ 1` of the action along `e`, the slot twists, the weights `t · cup`, the right multiplications by the
images of the points at `j` and the slices `t⁻¹ B`, read along `e_H`. -/
theorem pinnedPlaceCut_eq_placeCut (hρ : ((openedNewCodes Dt L).family.code s).PlaceAction ρ) (e : Y₁ × Y₂ ≃ W)
    (B : ((openedNewCodes Dt L).family.code s).H → Matrix Y₁ Y₁ ℂ)
    (hB : ∀ c, (placeSlice ρ c).submatrix e e = B c ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) (g : X.base.Perms)
    (j x : Fin (X.base.slots s)) (hx : g s j = x) (t : ℂ) (ht : t ≠ 0) {H : Type} [Fintype H]
    (eH : H ≃ ((openedNewCodes Dt L).family.code s).H) (α β : Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ)
    (w : H × H → ℂ) (Rr : H → Matrix (Fin X.base.rdim) (Fin X.base.rdim) ℂ) (σ : H → Matrix Y₁ Y₁ ℂ)
    (hα : α = X.αB g) (hβ : β = X.αB g⁻¹)
    (hw : ∀ p, w p = t * ((openedNewCodes Dt L).family.code s).cup (eH p.1) (eH p.2))
    (hR : ∀ h, Rr h = rightMulM X.mB (R'.copyImage s j (eH h))) (hσ : ∀ h, σ h = t⁻¹ • B (eH h)) :
    pinnedPlaceCut (Y₂ := Y₂) α β w Rr σ =
      (X.placeCut s ρ x).submatrix (Equiv.prodCongr (Equiv.refl _) e) (Equiv.prodCongr (Equiv.refl _) e) := by
  rw [X.placeCut_pinned hρ e B hB g j x hx t ht, pinnedPlaceCut_reindex eH, hα, hβ]
  have e1 : w = fun p => t * ((openedNewCodes Dt L).family.code s).cup (eH p.1) (eH p.2) := funext hw
  have e2 : Rr = fun h => rightMulM X.mB (R'.copyImage s j (eH h)) := funext hR
  have e3 : σ = fun h => t⁻¹ • B (eH h) := funext hσ
  rw [e1, e2, e3]

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
