module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActOnSquare
public import SymPlGH.Evaluation.Odd.Record.CompReaderParts
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The half square of J's action at the cell for the first letter of the pair (Lemma 15.17)

See Lemma 15.17.

The carrier of the first letter of the pair at `j = 0` is that of `l(L, −1)`, so the half square of the action with
the pin moved on the opened word of a new code (`cellPinOnAct_halfSquare`) is the premise `hsq` of the action by
places at `j = 0` (`cellPinOnAct_halfSquare_first`).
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

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY Notation.PBY
  Notation.ExtCY_2 Notation.RngY



/-- **The half square of the action with the pin moved on the opened word of a new code, for the first letter of
the pair** (Lemma 15.17): the carrier of the first letter `l(L, −1)` of the pair of the shore `L`, in
the form of the premise `hsq` of `CodeOpening.pointAction_placeAction_of_coords` at `j = 0`. -/
theorem cellPinOnAct_halfSquare_first {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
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
    (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass (Sum.inr t))
        y h ⊗ₖ
        (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) * cellPinOnAct Y hw r l x =
      ∑ y₂, ∑ x₁, cellPinOnPass Y hw (Dt t) (x₁, y) (y₂, x) • (cellPinOnAct Y hw r l x₁ *
        (passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' 0).pass
          (Sum.inr t)) y₂ h ⊗ₖ
          (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))) :=
  cellPinOnAct_halfSquare Y Dt L t hw h₁ h₂ hr hl hz Xs sq hB hL y h x

end RNatCell

end SymPlGH.Evaluation.Odd.Record
