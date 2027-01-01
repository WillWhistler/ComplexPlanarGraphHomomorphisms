module

public import SymPlGH.Evaluation.Odd.Record.PointActionColumns
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersOfAction

/-!
# The position cuts of the pair word in the action of the comparison code at a cell (Lemma 15.17)

Lemma 15.17 (both ends of the first letter carry one position of `Z`), Lemma 15.17 (the action
of the opened `J` on the pair: the point brought past the first letter and acted on there).

For an action of the comparison codes by the actions `Act` of the coordinates of their opened words
(`J.ρ = openedPointAction Dt L Act`), a column `u` of the code that passes the first letter literally
(`Σ_h u_h S_(l, h) = u'_l 1`) acts as the coordinates at the opened vector `ε u'`. So when that vector acts as a
self-adjoint position cut `C` of the pair word, `Σ_h u_h ρ_h = C`, and the position cut agrees with the adjoint action
of the column on the adjoint slices of `J`: the premise `hfac` of `hI3L_columns`, `hI3R_columns`
(`OpenedCompReaders.posColumn_action`, `OpenedCompReaders.hfac_of_posColumns`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word SymPlGH.Even.Record
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R' : Cd.FrameResolution k}

namespace OpenedCompReaders

set_option hygiene false in
local notation "Wa" => WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period a)

/-- **A position column of a comparison code acts as the position cut of its opened vector** (Lemma 15.17):
for `J.ρ = openedPointAction Dt L Act`, if `u` passes the first letter literally, `Σ_h u_h S_(l, h) = u'_l 1`, and the
coordinates act at `ε u'` as `C`, then `Σ_h u_h ρ_h = C`. -/
theorem posColumn_action (J : OpenedCompReaders Dt L R')
    (Act : ∀ j, openedIdx S (Dt (RNatSort.comp j)).word → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (hJ : J.ρ = openedPointAction Dt L Act) (a : Fin 2) (u u' : (Dt (RNatSort.comp a)).code.H → ℂ)
    (hlit : ∀ l, ∑ h, u h • passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
      a).pass (Sum.inr (RNatSort.comp a))) l h = u' l • (1 : Matrix (Fin q) (Fin q) ℂ))
    (C : Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (hact : ∑ w, (∑ l, (openedCodeOpening Dt L (RNatSort.comp a)).emb w l * u' l) • Act a w = C) :
    ∑ h, u h • placeSlice (J.ρ a) h = C := by
  rw [hJ]
  exact ((openedCodeOpening Dt L (RNatSort.comp a)).pointAction_comb a (Act a) u u' hlit).trans hact

/-- **The position cut agrees with the adjoint action of the column on the adjoint slices** (P1 of the position law):
if `Σ_h u_h ρ_h = C` with `C` self-adjoint, then `C ρ_xᴴ = (Σ_h u_h ρ_h)ᴴ ρ_xᴴ` for every `x`. -/
theorem hfac_of_posColumns (J : OpenedCompReaders Dt L R') (a : Fin 2) (u : (Dt (RNatSort.comp a)).code.H → ℂ)
    (C : Matrix Wa Wa ℂ) (hC : Cᴴ = C) (hu : ∑ h, u h • placeSlice (J.ρ a) h = C)
    (x : (Dt (RNatSort.comp a)).code.H) :
    C * (placeSlice (J.ρ a) x)ᴴ = (∑ h, u h • placeSlice (J.ρ a) h)ᴴ * (placeSlice (J.ρ a) x)ᴴ := by
  rw [hu, hC]

end OpenedCompReaders

end SymPlGH.Evaluation.Odd.Record
