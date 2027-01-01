module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegRSupport
public import SymPlGH.Evaluation.Odd.Codes.PinSliceCut
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The junction cuts on the action of the coordinates with the pin moved (Section 15)

See Section 15.

When the right leg is read at the copied point pair only (the premise `hR` of `cellPinAct_of_legSupport`, produced
for the legs of charts landing in the cut by `cellMidR_legR_of_cut`), the action of every coordinate of the opened
word is a slice in single-pin form (`cellPinAct_eq_pinSlice`). The junction cut `E_c = B_(t₀ c) ⊗ 1` at the
passage of the pins through `Wᵛ` then cuts the action of every coordinate on either side to its `c` summand, and so
commutes with it and with its adjoint (`cellPinAct_cut`, `cellPinAct_cut_conjTranspose`); the summands sum to the
action (`cellPinAct_piece_sum`). For a chart leg this holds with no premise (`cellPinAct_legR_cut`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY

section Cut

variable {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} (h₁ : cellWireWords Y X₁) (h₂ : cellWireWords Y X₂)
  {r : cellWv Y ⊗ X₁ ⟶ cellWv Y} {l : X₂ ⊗ cellW Y ⟶ cellW Y} (hr : r.hom ∈ (EActY).actual)
  (hl : l.hom ∈ (EActY).actual) (hz : (AlphY).realize l.hom ≫ lact (PosEY) _ = (AlphY).realize l.hom)
  (X : Fine.wordTy (YB) ((CBaseY) X₁) → Matrix (Fin q) (Fin q) ℂ)
  (hR : ∀ t a, cellMidR Y r (t, a) = cellWvPinBlock Y (cellPairPt S) t *
    (cellWvPinBlock Y (cellPairPt S) t * (X a * cellWvPinBlock Y (cellPairPt S) t)))

include h₁ h₂ hr hl hz hR

/-- **The action with the pin moved is a slice in single-pin form.** -/
theorem cellPinAct_eq_pinSlice (x : openedIdx S (keptWord Y (X₁ ⊗ X₂))) :
    cellPinAct Y r l x = pinFormSlice (cellWvB Y) (cellPairPt S) X (cellMidL Y l (cellMidE Y X₁ X₂ x).2) x.1
      (cellAppendEquiv Y X₁ X₂ (cellKeptEquiv Y (X₁ ⊗ X₂) x.2)).1 :=
  cellPinAct_of_legSupport Y h₁ h₂ hr hl hz X hR x

/-- **The junction cut cuts the action with the pin moved to its `c` summand on either side** (Lemma 15.17). -/
theorem cellPinAct_cut (c : oneSlotPt S) (x : openedIdx S (keptWord Y (X₁ ⊗ X₂))) :
    (cellWvPinBlock Y (cellPairPt S) c ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) * cellPinAct Y r l x =
        pinFormPiece (cellWvB Y) (cellPairPt S) X (cellMidL Y l (cellMidE Y X₁ X₂ x).2) c x.1
          (cellAppendEquiv Y X₁ X₂ (cellKeptEquiv Y (X₁ ⊗ X₂) x.2)).1 ∧
      cellPinAct Y r l x * (cellWvPinBlock Y (cellPairPt S) c ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) =
        pinFormPiece (cellWvB Y) (cellPairPt S) X (cellMidL Y l (cellMidE Y X₁ X₂ x).2) c x.1
          (cellAppendEquiv Y X₁ X₂ (cellKeptEquiv Y (X₁ ⊗ X₂) x.2)).1 := by
  have e := cellPinAct_eq_pinSlice Y h₁ h₂ hr hl hz X hR x
  have k₁ := pinFormSlice_cut_mul (cellWvB_magic Y) (cellPairPt S) X (cellMidL Y l (cellMidE Y X₁ X₂ x).2) c x.1
    (cellAppendEquiv Y X₁ X₂ (cellKeptEquiv Y (X₁ ⊗ X₂) x.2)).1
  have k₂ := pinFormSlice_mul_cut (cellWvB_magic Y) (cellPairPt S) X (cellMidL Y l (cellMidE Y X₁ X₂ x).2) c x.1
    (cellAppendEquiv Y X₁ X₂ (cellKeptEquiv Y (X₁ ⊗ X₂) x.2)).1
  exact ⟨(congrArg (fun M => (passageBlock (cellWvB Y) (cellPairPt S) c ⊗ₖ
      (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) * M) e).trans k₁,
    (congrArg (fun M => M * (passageBlock (cellWvB Y) (cellPairPt S) c ⊗ₖ
      (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))) e).trans k₂⟩

end Cut

/-- **For the right leg of a chart landing in the cut, the junction cut commutes with the action with the pin
moved** (for Lemma 15.17), with no further premise. -/
theorem cellPinAct_legR_cut {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) (hzχ : (AlphY).realize χ.hom ≫ lact (PosEY) _ = (AlphY).realize χ.hom)
    {X₂ : Detectors.Alpha.AWords (LObjY)} (h₁' : cellWireWords Y H) (h₂ : cellWireWords Y X₂)
    {l' : X₂ ⊗ cellW Y ⟶ cellW Y} (hl' : l'.hom ∈ (EActY).actual)
    (hz' : (AlphY).realize l'.hom ≫ lact (PosEY) _ = (AlphY).realize l'.hom)
    (hr' : (cellLegR Y χ).hom ∈ (EActY).actual) (c : oneSlotPt S) (x : openedIdx S (keptWord Y (H ⊗ X₂))) :
    (cellWvPinBlock Y (cellPairPt S) c ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) *
        cellPinAct Y (cellLegR Y χ) l' x =
      cellPinAct Y (cellLegR Y χ) l' x *
        (cellWvPinBlock Y (cellPairPt S) c ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) := by
  have e := cellPinAct_cut Y h₁' h₂ hr' hl' hz' (cellLegRChart Y χ) (cellMidR_legR_of_cut Y hχ hzχ) c x
  exact e.1.trans e.2.symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
