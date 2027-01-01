module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinAct
public import SymPlGH.Evaluation.Odd.Codes.PinActSupport
public import SymPlGH.Evaluation.Odd.Codes.PinSplitImageLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The action of the coordinates with the pin moved, for a right leg cut to the copied point pair (Lemma 15.17)

See Lemma 15.17.

When the right leg cut to the copied point pair `t₀` past `Wᵛ` has the form `R_(t, a) = B_(t₀ t) B_(t₀ t) X_a B_(t₀ t)`
(the leg of a chart read at `t₀` only, `PtRead.cutRAct_legR_of_support`), the action with the pin moved back through
`Wᵛ` lives at the opened pin `t₀`: `Act'_(t, (a, b)) = δ_(t t₀) R̂_a ⊗ L_b`, `R̂_a = Σ_s B_(t₀ s) X_a B_(t₀ s)`
(`cellPinAct_of_legSupport`).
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

/-- **The passage of the pins through `Wᵛ` on `Fin q`**, with the blocks `cellWvPinBlock`. -/
abbrev cellWvB : Matrix (Fin q × oneSlotPt S) (oneSlotPt S × Fin q) ℂ :=
  (cellPairPassMat Y (cellWv Y)).submatrix (Prod.map (cellWireLetterEquiv Y true).symm id)
    (Prod.map id (cellWireLetterEquiv Y true).symm)

/-- The blocks of the passage of `Wᵛ` are the pin blocks. -/
theorem cellWvB_block (t s : oneSlotPt S) : passageBlock (cellWvB Y) t s = cellWvPinBlock Y t s := rfl

/-- The passage of `Wᵛ` has checkerboard block projections. -/
theorem cellWvB_magic : CheckerboardBlockProjections (cellWvB Y) := by
  have hm : CheckerboardBlockProjections (cellPairPassMat Y (cellWv Y)) := by
    rw [cellPairPassMat_eq_pairPassage]
    exact pairPassage_magic _
  exact checkerboardBlockProjections_reindexCarrier hm (cellWireLetterEquiv Y true).symm

/-- The point and the coordinates of `X₁` of a coordinate of the opened word of `X₁ X₂`. -/
theorem cellMidE_fst {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} (s : oneSlotPt S)
    (v : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y (X₁ ⊗ X₂))) :
    (cellMidE Y X₁ X₂ (s, v)).1 = (s, (cellAppendEquiv Y X₁ X₂ (cellKeptEquiv Y (X₁ ⊗ X₂) v)).1) := rfl

/-- **The action with the pin moved lives at the copied point pair** when the right leg is a leg read there only
(Lemma 15.17): `Act'_(t, (a, b)) = δ_(t t₀) R̂_a ⊗ L_b`. -/
theorem cellPinAct_of_legSupport {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} (h₁ : cellWireWords Y X₁)
    (h₂ : cellWireWords Y X₂) {r : cellWv Y ⊗ X₁ ⟶ cellWv Y} {l : X₂ ⊗ cellW Y ⟶ cellW Y}
    (hr : r.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual)
    (hz : (AlphY).realize l.hom ≫ lact (PosEY) _ = (AlphY).realize l.hom)
    (X : Fine.wordTy (YB) ((CBaseY) X₁) → Matrix (Fin q) (Fin q) ℂ)
    (hR : ∀ t a, cellMidR Y r (t, a) = cellWvPinBlock Y (cellPairPt S) t *
      (cellWvPinBlock Y (cellPairPt S) t * (X a * cellWvPinBlock Y (cellPairPt S) t)))
    (x : openedIdx S (keptWord Y (X₁ ⊗ X₂))) :
    cellPinAct Y r l x = (if x.1 = cellPairPt S then supportLeg (cellWvB Y) (cellPairPt S) X
      (cellAppendEquiv Y X₁ X₂ (cellKeptEquiv Y (X₁ ⊗ X₂) x.2)).1 else 0) ⊗ₖ
        cellMidL Y l (cellMidE Y X₁ X₂ x).2 := by
  have a := pinAct_of_support (cellWvB Y) (cellWvB_magic Y) (cellPairPt S) x.1 X
    (cellAppendEquiv Y X₁ X₂ (cellKeptEquiv Y (X₁ ⊗ X₂) x.2)).1 (cellMidL Y l (cellMidE Y X₁ X₂ x).2)
    (cellPinAct Y r l x) (fun s => cellMidAct Y r l (s, x.2))
    (fun s => cellPinR Y r (cellMidE Y X₁ X₂ (s, x.2)).1)
    (fun _ => (cellAppendEquiv Y X₁ X₂ (cellKeptEquiv Y (X₁ ⊗ X₂) x.2)).1)
    (fun s => cellMidL Y l (cellMidE Y X₁ X₂ (s, x.2)).2)
    (cellPinAct_apply Y hr hl x) (fun s => cellPinAct_eq Y h₁ h₂ hr hl hz (s, x.2))
    (fun s => (congrArg (cellMidR Y r) (cellMidE_fst Y s x.2)).trans
      (hR s (cellAppendEquiv Y X₁ X₂ (cellKeptEquiv Y (X₁ ⊗ X₂) x.2)).1)) (fun _ => rfl) (fun _ => rfl)
  exact a

end RNatCell

end SymPlGH.Evaluation.Odd.Record
