module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWvLetterPass
public import SymPlGH.Evaluation.Odd.Record.PairPassLetterScalar
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The half square of the action with the pin moved on the opened word of a code (Lemma 15.17)

See Lemma 15.17.

A half square of an action of coordinates read on new coordinates holds with the passage read on them
(`halfSquare_reindex`). On the opened word `w = X₁ X₂` of a new code of an opened family, the action with the pin
moved (`cellPinOnAct`) satisfies the half square for the passage of the code through the carrier of the letter
`l(L, −1)` (`cellPinOnAct_halfSquare`), from the half square at the cell, the passage of the carrier of the letter
being the letter passage of the code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

section Generic

variable {X X' H Y₁ Y₂ : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype H]
  [DecidableEq H] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- **A half square read on new coordinates** holds with the passage read on them. -/
theorem halfSquare_reindex (e : X' ≃ X) (A : X → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (Bk : H → H → Matrix Y₁ Y₁ ℂ)
    (qc : Matrix (X × H) (H × X) ℂ)
    (hsq : ∀ y h w, (Bk y h ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * A w =
      ∑ y₂, ∑ w₁, qc (w₁, y) (y₂, w) • (A w₁ * (Bk y₂ h ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))))
    (y h : H) (w : X') :
    (Bk y h ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) * A (e w) =
      ∑ y₂, ∑ w₁, reindexCarrierPassage e qc (w₁, y) (y₂, w) • (A (e w₁) * (Bk y₂ h ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ))) := by
  rw [hsq]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  exact (Fintype.sum_equiv e _ _ fun w₁ => rfl).symm

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY Notation.PBY
  Notation.ExtCY_2 Notation.RngY



/-- **The action with the pin moved on the opened word `w = X₁ X₂`.** -/
abbrev cellPinOnAct {w : List (Fin (Charged.dLetters period))} {X₁ X₂ : Detectors.Alpha.AWords (LObjY)}
    (hw : w = keptWord Y (X₁ ⊗ X₂)) (r : cellWv Y ⊗ X₁ ⟶ cellWv Y) (l : X₂ ⊗ cellW Y ⟶ cellW Y) :
    openedIdx S w → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ :=
  fun x => cellPinAct Y r l (Equiv.cast (congrArg (openedIdx S) hw) x)

/-- **The passage of a new code through the pin and the coordinates of `X₁`**, lifted to the opened word `w`. -/
abbrev cellPinOnPass {w : List (Fin (Charged.dLetters period))} {X₁ X₂ : Detectors.Alpha.AWords (LObjY)}
    (hw : w = keptWord Y (X₁ ⊗ X₂)) (Os : OpenedCode S) :
    Matrix (openedIdx S w × Os.code.H) (Os.code.H × openedIdx S w) ℂ :=
  reindexCarrierPassage (Equiv.cast (congrArg (openedIdx S) hw))
    (Codes.liftLegPass (cellMidE Y X₁ X₂) (successiveCarrierPassage (successiveCarrierPassage
      (oldMix S Os.code Os.word Os.emb false)ᴴ (oldMix S Os.code Os.word Os.emb true)ᴴ) (cellWordCodePass Y Os X₁)))

/-- **The half square of the action with the pin moved on the opened word of a new code**
(Lemma 15.17): the passage of the carrier of `l(L, −1)` over an opened family through the code `t` carries the
action through the passage of `t` through the pin and the coordinates of `X₁`. -/
theorem cellPinOnAct_halfSquare {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
    (t : τ) {w : List (Fin (Charged.dLetters period))} {X₁ X₂ : Detectors.Alpha.AWords (LObjY)}
    (hw : w = keptWord Y (X₁ ⊗ X₂)) (h₁ : cellWireWords Y X₁)
    (h₂ : cellWireWords Y X₂) {r : cellWv Y ⊗ X₁ ⟶ cellWv Y} {l : X₂ ⊗ cellW Y ⟶ cellW Y}
    (hr : r.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual)
    (hz : (AlphY).realize l.hom ≫ lact (PosEY) _ = (AlphY).realize l.hom)
    (Xs : RealizedCode (onePairRead Y) (Dt t))
    (sq : (kPairRead Y).beside ((onePairRead Y).wire Xs.l) (Y.realizeWire r) ≫
        (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword (cellWv Y)))) =
      (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword (cellWv Y ⊗ X₁)))) ≫
        (kPairRead Y).beside' ((onePairRead Y).wire Xs.l) (Y.realizeWire r))
    (hB : ∀ a b, passageBlock (successiveCarrierPassage (cellWvCodePass Y (Dt t))
        (successiveCarrierPassage (oldMix S (Dt t).code (Dt t).word (Dt t).emb false)ᴴ
          (oldMix S (Dt t).code (Dt t).word (Dt t).emb true)ᴴ)) a b * cellWvPassQ (S := S) =
      cellWvPassQ (S := S) * passageBlock (successiveCarrierPassage (successiveCarrierPassage
        (oldMix S (Dt t).code (Dt t).word (Dt t).emb false)ᴴ (oldMix S (Dt t).code (Dt t).word (Dt t).emb true)ᴴ)
          (cellWvCodePass Y (Dt t))) a b)
    (hL : ∀ k h u, successiveCarrierPassage (oldMix S (Dt t).code (Dt t).word (Dt t).emb false)ᴴ
        (oldMix S (Dt t).code (Dt t).word (Dt t).emb true)ᴴ (cellPairPt S, k) (h, u) =
      if k = h ∧ u = cellPairPt S then 1 else 0)
    (y h : (Dt t).code.H) (x : openedIdx S w) :
    (passageBlock ((chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
        (Charged.chargeOf period (Charged.dletter period false Degree.negOne))).pass (Sum.inr t)) y h ⊗ₖ
        (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) * cellPinOnAct Y hw r l x =
      ∑ y₂, ∑ x₁, cellPinOnPass Y hw (Dt t) (x₁, y) (y₂, x) • (cellPinOnAct Y hw r l x₁ *
        (passageBlock ((chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
          (Charged.chargeOf period (Charged.dletter period false Degree.negOne))).pass (Sum.inr t)) y₂ h ⊗ₖ
          (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))) := by
  have hP := ((openedNewCodes_chargedSel_pass_inr Dt L _ (Charged.isKeptD_negOne period false) t).trans
    ((Dt t).letterPass_kept _ (Charged.isKeptD_negOne period false)).symm).trans (cellWvCodePass_eq Y (Dt t)).symm
  rw [hP]
  exact halfSquare_reindex (Equiv.cast (congrArg (openedIdx S) hw)) (cellPinAct Y r l)
    (passageBlock (cellWvCodePass Y (Dt t))) _
    (cellPinAct_halfSquare_new Y h₁ h₂ hr hl hz Xs sq hB hL) y h x

end RNatCell

end SymPlGH.Evaluation.Odd.Record
