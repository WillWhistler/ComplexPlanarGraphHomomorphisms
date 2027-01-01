module

public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinAct
public import SymPlGH.Evaluation.Odd.Codes.PinLegHalfSquare
public import SymPlGH.Evaluation.Odd.Codes.CoordHalfSquare
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The half square of the action with the pin moved past `Wᵛ` at the cell (Lemma 15.17)

See Lemma 15.17.

At the cell the action with the pin of the opened word moved past `Wᵛ` is the product of the moved right leg
`R'_(t, a) = Σ_s B_(t₀ s)ᴴ B_(t₀ s) ρ_s(a) B_(t s)ᴴ` (`cellMovedR`, with `ρ` the pinned reading of the right action
on the coordinate of the letter `Wᵛ`, `cellWvPinRead`, and `B` the passage of the pins through the letter `Wᵛ`) and the
left leg at the copied pair (`cellPinAct_movedLeg`). The half square of the action for the half-passage of a code
through `Wᵛ` follows from the half square of the moved right leg: the passage of the pins through `Wᵛ` natural for the
code, the code crossing the copied pin literally, and the pinned reading of the right action natural for the code
(`cellPinAct_halfSquare`).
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

section Generic

variable {P V A₁ A₂ Y₁ Y₂ : Type} [Fintype P] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- **A sum over the pins of product actions after blocks on the first factor is a product action.** -/
theorem pinSum_legs (A' A : P × V → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (Bk : P → P → Matrix Y₁ Y₁ ℂ)
    (R : P × A₁ → Matrix Y₁ Y₁ ℂ) (L : A₂ → Matrix Y₂ Y₂ ℂ) (a : V → A₁) (b : V → A₂)
    (h' : ∀ x, A' x = ∑ s, A (s, x.2) * (Bk x.1 s ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)))
    (hA : ∀ s v, A (s, v) = R (s, a v) ⊗ₖ L (b v)) (x : P × V) :
    A' x = (∑ s, R (s, a x.2) * Bk x.1 s) ⊗ₖ L (b x.2) := by
  rw [h', sum_kronecker_half]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hA, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY Notation.PBY
  Notation.ExtCY_2 Notation.RngY


/-- **The passage of the pins through the letter `Wᵛ`**, on the coordinate `Fin q` of the letter. -/
abbrev cellWvPassQ : Matrix (Fin q × oneSlotPt S) (oneSlotPt S × Fin q) ℂ :=
  pairPassage (chargedDCarrier period S.V S.W (Charged.dletter period false Degree.negOne))

/-- The passage of the pins through `Wᵛ` in the coordinates of its base word is that through the letter. -/
theorem cellPairPassMat_wv_apply (z : Fine.wordTy (YB) ((CBaseY) (cellWv Y))) (t s : oneSlotPt S)
    (y : Fine.wordTy (YB) ((CBaseY) (cellWv Y))) :
    cellPairPassMat Y (cellWv Y) (z, t) (s, y) =
      cellWvPassQ (S := S) (cellWireLetterEquiv Y true z, t) (s, cellWireLetterEquiv Y true y) :=
  congrFun (congrFun (cellPairPassMat_letter Y true) (z, t)) (s, y)

/-- **The blocks of the passage of the pins through `Wᵛ` on `Fin q`** are those of the passage through the
letter. -/
theorem cellWvPinBlock_eq (t s : oneSlotPt S) : cellWvPinBlock Y t s = passageBlock (cellWvPassQ (S := S)) t s := by
  ext i j
  have h := cellPairPassMat_wv_apply Y ((cellWireLetterEquiv Y true).symm i) t s ((cellWireLetterEquiv Y true).symm j)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact h

/-- **The pinned reading of a right action on `Wᵛ`** on the coordinates `Fin q` of the letter and of `X`. -/
def cellWvPinRead {X₁ : Detectors.Alpha.AWords (LObjY)} (r : cellWv Y ⊗ X₁ ⟶ cellWv Y) :
    Matrix (oneSlotPt S × Fin q) (oneSlotPt S × (Fin q × Fine.wordTy (YB) ((CBaseY) X₁))) ℂ :=
  fun i j => pairReadAll Y r (i.1, (cellWireLetterEquiv Y true).symm i.2)
    (j.1, (cellAppendEquiv Y (cellWv Y) X₁).symm ((cellWireLetterEquiv Y true).symm j.2.1, j.2.2))

/-- The pinned reading of an actual right action is diagonal in the pins. -/
theorem cellWvPinRead_diag {X₁ : Detectors.Alpha.AWords (LObjY)} {r : cellWv Y ⊗ X₁ ⟶ cellWv Y}
    (hr : r.hom ∈ (EActY).actual) (p s : oneSlotPt S) (z : Fin q) (u : Fin q × Fine.wordTy (YB) ((CBaseY) X₁))
    (h : p ≠ s) : cellWvPinRead Y r (p, z) (s, u) = 0 :=
  pairReadAll_pinDiag Y hr h _ _

/-- **The right leg with the pin of the opened word moved past `Wᵛ`**, cut to the copied pin pair. -/
abbrev cellMovedR {X₁ : Detectors.Alpha.AWords (LObjY)} (r : cellWv Y ⊗ X₁ ⟶ cellWv Y)
    (ta : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) X₁)) : Matrix (Fin q) (Fin q) ℂ :=
  movedPinLeg (cellWvPassQ (S := S)) (cellPairPt S) (pinSlice (cellWvPinRead Y r)) ta

/-- **The right leg cut to the copied pin pair past `Wᵛ`** is `B_(t₀ s)ᴴ B_(t₀ s) ρ_s(a)`. -/
theorem cellMidR_eq_cut {X₁ : Detectors.Alpha.AWords (LObjY)} (r : cellWv Y ⊗ X₁ ⟶ cellWv Y) (s : oneSlotPt S)
    (a : Fine.wordTy (YB) ((CBaseY) X₁)) :
    cellMidR Y r (s, a) = (passageBlock (cellWvPassQ (S := S)) (cellPairPt S) s)ᴴ *
      passageBlock (cellWvPassQ (S := S)) (cellPairPt S) s * pinSlice (cellWvPinRead Y r) s a := by
  ext i j
  change ∑ y₃, ∑ z, star (cellPairPassMat Y (cellWv Y) (z, cellPairPt S) (s, (cellWireLetterEquiv Y true).symm i)) *
      cellPairPassMat Y (cellWv Y) (z, cellPairPt S) (s, y₃) *
      pairReadAll Y r (s, y₃) (s, (cellAppendEquiv Y (cellWv Y) X₁).symm ((cellWireLetterEquiv Y true).symm j, a)) = _
  simp only [cellPairPassMat_wv_apply, Equiv.apply_symm_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    passageBlock, pinSlice, cellWvPinRead, Finset.sum_mul]
  refine Fintype.sum_equiv (cellWireLetterEquiv Y true) _ _ fun y₃ => ?_
  refine Fintype.sum_equiv (cellWireLetterEquiv Y true) _ _ fun z => ?_
  rw [Equiv.symm_apply_apply]

/-- The coordinate of `X₁` in the coordinates of the opened word of `X₁ X₂`. -/
abbrev cellCoordA (X₁ X₂ : Detectors.Alpha.AWords (LObjY))
    (v : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y (X₁ ⊗ X₂))) :
    Fine.wordTy (YB) ((CBaseY) X₁) :=
  (cellAppendEquiv Y X₁ X₂ (cellKeptEquiv Y (X₁ ⊗ X₂) v)).1

/-- The coordinate of `X₂` in the coordinates of the opened word of `X₁ X₂`. -/
abbrev cellCoordB (X₁ X₂ : Detectors.Alpha.AWords (LObjY))
    (v : WordIdx (fun _ : Fin (Charged.dLetters period) => q) (keptWord Y (X₁ ⊗ X₂))) :
    Fine.wordTy (YB) ((CBaseY) X₂) :=
  (cellAppendEquiv Y X₁ X₂ (cellKeptEquiv Y (X₁ ⊗ X₂) v)).2

/-- The moved right leg is the sum over the pins before `Wᵛ` of the cut right leg after the inverse pin block. -/
theorem cellMovedR_eq {X₁ : Detectors.Alpha.AWords (LObjY)} (r : cellWv Y ⊗ X₁ ⟶ cellWv Y) (t : oneSlotPt S)
    (a : Fine.wordTy (YB) ((CBaseY) X₁)) :
    ∑ s, cellMidR Y r (s, a) * (cellWvPinBlock Y t s)ᴴ = cellMovedR Y r (t, a) := by
  unfold cellMovedR movedPinLeg
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [cellMidR_eq_cut, cellWvPinBlock_eq]

/-- **The action with the pin moved past `Wᵛ` is the product of the moved right leg and the left leg**
(Lemma 15.17): `Act'_x = R'_(x.1, a) ⊗ L_b`. -/
theorem cellPinAct_movedLeg {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} (h₁ : cellWireWords Y X₁)
    (h₂ : cellWireWords Y X₂) {r : cellWv Y ⊗ X₁ ⟶ cellWv Y} {l : X₂ ⊗ cellW Y ⟶ cellW Y}
    (hr : r.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual)
    (hz : (AlphY).realize l.hom ≫ lact (PosEY) _ = (AlphY).realize l.hom)
    (x : openedIdx S (keptWord Y (X₁ ⊗ X₂))) :
    cellPinAct Y r l x = cellMovedR Y r (x.1, cellCoordA Y X₁ X₂ x.2) ⊗ₖ cellMidL Y l (cellCoordB Y X₁ X₂ x.2) := by
  have g := pinSum_legs (cellPinAct Y r l) (cellMidAct Y r l) (fun t s => (cellWvPinBlock Y t s)ᴴ) (cellPinR Y r)
    (cellMidL Y l) (cellCoordA Y X₁ X₂) (cellCoordB Y X₁ X₂) (cellPinAct_apply Y hr hl)
    (fun s v => cellPinAct_eq Y h₁ h₂ hr hl hz (s, v)) x
  rw [g, cellMovedR_eq]

/-- **The half square of the action with the pin moved past `Wᵛ`** (Lemma 15.17): for a code with
passage `Sx` through `Wᵛ`, `T` through the pins and `Cx` through the coordinates of `X₁`, such that the passage of the
pins through `Wᵛ` is natural for the code (`hB`), the code crosses the copied pin pair literally (`hL`) and the pinned
reading of the right action is natural for the code (`hrn`), the half-passage through `Wᵛ` carries the action through
the passage of the code through the pin and the coordinates of `X₁`, literal on `X₂`. -/
theorem cellPinAct_halfSquare {X₁ X₂ : Detectors.Alpha.AWords (LObjY)} (h₁ : cellWireWords Y X₁)
    (h₂ : cellWireWords Y X₂) {r : cellWv Y ⊗ X₁ ⟶ cellWv Y} {l : X₂ ⊗ cellW Y ⟶ cellW Y}
    (hr : r.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual)
    (hz : (AlphY).realize l.hom ≫ lact (PosEY) _ = (AlphY).realize l.hom)
    {H : Type} [Fintype H] [DecidableEq H] (Sx : Matrix (Fin q × H) (H × Fin q) ℂ)
    (T : Matrix (oneSlotPt S × H) (H × oneSlotPt S) ℂ)
    (Cx : Matrix (Fine.wordTy (YB) ((CBaseY) X₁) × H) (H × Fine.wordTy (YB) ((CBaseY) X₁)) ℂ)
    (hB : ∀ a b, passageBlock (successiveCarrierPassage Sx T) a b * cellWvPassQ (S := S) =
      cellWvPassQ (S := S) * passageBlock (successiveCarrierPassage T Sx) a b)
    (hL : ∀ k h u, T (cellPairPt S, k) (h, u) = if k = h ∧ u = cellPairPt S then 1 else 0)
    (hrn : ∀ a b, passageBlock (successiveCarrierPassage T Sx) a b * cellWvPinRead Y r =
      cellWvPinRead Y r * passageBlock (successiveCarrierPassage T (successiveCarrierPassage Sx Cx)) a b)
    (y h : H) (w : openedIdx S (keptWord Y (X₁ ⊗ X₂))) :
    (passageBlock Sx y h ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) * cellPinAct Y r l w =
      ∑ y₂, ∑ w₁, liftLegPass (cellMidE Y X₁ X₂) (successiveCarrierPassage T Cx) (w₁, y) (y₂, w) •
        (cellPinAct Y r l w₁ * (passageBlock Sx y₂ h ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))) :=
  coordHalfSquare_of_legs (cellMidE Y X₁ X₂) (cellMovedR Y r) (cellMidL Y l) (cellPinAct Y r l)
    (cellPinAct_movedLeg Y h₁ h₂ hr hl hz) (passageBlock Sx) (successiveCarrierPassage T Cx)
    (movedPinLeg_halfSquare (cellWvPassQ (S := S)) Sx T Cx (cellWvPinRead Y r) (cellPairPt S)
      (pairPassage_magic _) (pairPassage_unitary _).2 (pairPassage_unitary _).1 hB hL
      (cellWvPinRead_diag Y hr) hrn) y h w

end RNatCell

end SymPlGH.Evaluation.Odd.Record
