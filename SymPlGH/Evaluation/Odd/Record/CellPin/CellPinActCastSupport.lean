module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActSupport
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The action of the coordinates of an opened word equal to that of `X₁ X₂`, for a right leg cut to the copied pair
(Lemma 15.17)

See Lemma 15.17.

The action of `J` lives on the opened word `w` of `J`; along an equality `hw : w = keptWord (X₁ X₂)` with the opened
word of the wire form, its coordinates act through the cast. When the right leg is read at the copied point pair
only, the action at the coordinate `x` of `w` is `δ_(x.1 t₀) R̂_a ⊗ L_b` (`cellPinAct_cast_of_legSupport`), `(a, b)`
the coordinates of the cast of `x`.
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

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY Notation.PBY
  Notation.ExtCY_2 Notation.RngY

/-- **The action at a coordinate of an opened word equal to that of `X₁ X₂` lives at the copied point pair** when the
right leg is read there only (Lemma 15.17). -/
theorem cellPinAct_cast_of_legSupport {w : List (Fin (Charged.dLetters period))}
    {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} (hw : w = keptWord Y (X₁ ⊗ X₂)) (h₁ : cellWireWords Y X₁)
    (h₂ : cellWireWords Y X₂)
    {r : cellWv Y ⊗ X₁ ⟶ cellWv Y} {l : X₂ ⊗ cellW Y ⟶ cellW Y}
    (hr : r.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual)
    (hz : (AlphY).realize l.hom ≫ lact (PosEY) _ = (AlphY).realize l.hom)
    (X : Fine.wordTy (YB) ((CBaseY) X₁) → Matrix (Fin q) (Fin q) ℂ)
    (hR : ∀ t a, cellMidR Y r (t, a) = cellWvPinBlock Y (cellPairPt S) t *
      (cellWvPinBlock Y (cellPairPt S) t * (X a * cellWvPinBlock Y (cellPairPt S) t)))
    (x : openedIdx S w) :
    cellPinAct Y r l (Equiv.cast (congrArg (openedIdx S) hw) x) =
      (if (Equiv.cast (congrArg (openedIdx S) hw) x).1 = cellPairPt S then supportLeg (cellWvB Y) (cellPairPt S) X
        (cellAppendEquiv Y X₁ X₂ (cellKeptEquiv Y (X₁ ⊗ X₂) (Equiv.cast (congrArg (openedIdx S) hw) x).2)).1
        else 0) ⊗ₖ cellMidL Y l (cellMidE Y X₁ X₂ (Equiv.cast (congrArg (openedIdx S) hw) x)).2 :=
  cellPinAct_of_legSupport Y h₁ h₂ hr hl hz X hR (Equiv.cast (congrArg (openedIdx S) hw) x)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
