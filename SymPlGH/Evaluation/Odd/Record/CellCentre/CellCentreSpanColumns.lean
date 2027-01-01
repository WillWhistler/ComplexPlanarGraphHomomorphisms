module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePointColumn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPositionCutsJ
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The position columns of the comparison code at the cell from a span witness (Lemma 15.17)

Lemma 15.17 (the points of `J` at the position pairs), Lemma 15.17 (the right leg acts on
`Sᵛ` at the matching cut, the point brought past the first letter), Lemma 15.16 (the chart of the
fine host onto the pad).

A **span witness** at the pin `s` is a column `w` of the host word whose chart at the copied point pair, its first
letter turned, is the pin block: `Σ_b w(b) X_b = P_(t₀ s)`. From it:

* `sum_spanCol_midR`: the right leg acts at the pin `t` as `[t = s] P_(t₀ s)`;
* `spanWord`, `sum_spanWord_pinAct`: beside the unit column of the host, at pin weights `f` with
  `Σ_x f(x) P_(t₀ s) P_(x s)ᴴ = P_(t₀ s)`, it acts through the legs with the pin moved as `P_(t₀ s) ⊗ 1`;
* `cellPosCut`, `hact_spanWord`: the action premise `hact` of the position columns for the action `c • cellLegsAct`
  of both fused letters, with the position cut `P_(t₀ s) ⊗ 1` on the first and `Uᴴ (P_(t₀ s) ⊗ 1) U` on the second;
* `posColumn_spanWitness`, `hfac_spanWitness`: the position law P1 of a column passing the first letter literally,
  and the premise `hfac` of the position laws of the readers, for every pin.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.WLY Notation.eBY Notation.cSY Notation.padInclY
  Notation.ExtLetters Notation.UReal Notation.inclTF Notation.probeLetters Notation.XW

set_option hygiene false in
local notation "Ekw" => (cellKeptEquiv Y ((XW) ⊗ (XW))).trans (cellAppendEquiv Y (XW) (XW))

/-- **The right leg of a span witness at the pin `t` is `[t = s] P_(t₀ s)`** (Lemma 15.17). -/
theorem sum_spanCol_midR (hχ : Y.jHostChartW.hom ∈ (EActY).actual) (w : Fine.wordTy (YB) ((CBaseY) (XW)) → ℂ)
    (s : oneSlotPt S) (hw : ∑ b, w b • cellLegRChart Y Y.jHostChartW b = cellWvPinBlock Y (cellPairPt S) s)
    (t : oneSlotPt S) :
    ∑ b, w b • cellMidR Y (cellLegR Y Y.jHostChartW) (t, b) =
      if t = s then cellWvPinBlock Y (cellPairPt S) s else 0 := by
  have h1 : ∀ b, cellMidR Y (cellLegR Y Y.jHostChartW) (t, b) = cellWvPinBlock Y (cellPairPt S) t *
      (cellWvPinBlock Y (cellPairPt S) t * (cellLegRChart Y Y.jHostChartW b * cellWvPinBlock Y (cellPairPt S) t)) :=
    fun b => cellMidR_legR_jHostChartW Y hχ t b
  simp only [h1]
  have h2 : ∑ b, w b • (cellWvPinBlock Y (cellPairPt S) t *
      (cellWvPinBlock Y (cellPairPt S) t * (cellLegRChart Y Y.jHostChartW b * cellWvPinBlock Y (cellPairPt S) t))) =
      cellWvPinBlock Y (cellPairPt S) t * (cellWvPinBlock Y (cellPairPt S) t *
        ((∑ b, w b • cellLegRChart Y Y.jHostChartW b) * cellWvPinBlock Y (cellPairPt S) t)) := by
    simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  rw [h2, hw, cellWvPinBlock_row Y _ s t]
  by_cases h : t = s
  · subst h
    simp only [ite_true, cellWvPinBlock_row Y _ t t]
  · simp only [Ne.symm h, h, ite_false, Matrix.mul_zero]

/-- **A span witness beside the unit on the opened word of the two host words**: at the pin `x` and the coordinates
`(a, b)` of the two host words, `f(x) w(a) c_S⁻¹ η(b)`, `η` the unit column of the host. -/
def spanWord (w : Fine.wordTy (YB) ((CBaseY) (XW)) → ℂ) (f : oneSlotPt S → ℂ) :
    openedIdx S (keptWord Y ((XW) ⊗ (XW))) → ℂ :=
  fun x => f x.1 * (w ((Ekw) x.2).1 * ((cSY)⁻¹ * pairStateBlock Y (hostWireUnit Y) ((Ekw) x.2).2))

set_option maxHeartbeats 3200000 in
/-- **A span witness beside the unit acts through the legs with the pin moved as the pin block beside `1`**
(Lemma 15.17). -/
theorem sum_spanWord_pinAct (hχ : Y.jHostChartW.hom ∈ (EActY).actual) (w : Fine.wordTy (YB) ((CBaseY) (XW)) → ℂ)
    (s : oneSlotPt S) (hw : ∑ b, w b • cellLegRChart Y Y.jHostChartW b = cellWvPinBlock Y (cellPairPt S) s)
    (f : oneSlotPt S → ℂ)
    (hf : ∑ x, f x • (cellWvPinBlock Y (cellPairPt S) s * (cellWvPinBlock Y x s)ᴴ) =
      cellWvPinBlock Y (cellPairPt S) s) :
    ∑ x, spanWord Y w f x • cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW) x =
      cellWvPinBlock Y (cellPairPt S) s ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) := by
  have hr := cellLegR_actual Y hχ
  have hl := cellLegL_actual Y hχ
  have hX : cellWireWords Y (XW) := jHostWire_wire Y
  have hL0 := sum_smul_cellMidL_legL Y hχ (pairStateBlock Y (hostWireUnit Y)) (cSY)
    (fun x' z => jHostChartW_unit_read Y hχ x' z)
  have hL : ∑ b, ((cSY)⁻¹ * pairStateBlock Y (hostWireUnit Y) b) • cellMidL Y (cellLegL Y Y.jHostChartW) b = 1 := by
    simp only [mul_smul]
    rw [← Finset.smul_sum, hL0, smul_smul, inv_mul_cancel₀ (hostChartScale_ne_zero Y), one_smul]
  have hAct : ∀ x : openedIdx S (keptWord Y ((XW) ⊗ (XW))),
      cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW) x =
        ∑ s', (cellMidR Y (cellLegR Y Y.jHostChartW) (s', ((Ekw) x.2).1) ⊗ₖ
          cellMidL Y (cellLegL Y Y.jHostChartW) ((Ekw) x.2).2) *
          ((cellWvPinBlock Y x.1 s')ᴴ ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) := fun x =>
    (cellPinAct_apply Y hr hl x).trans (Finset.sum_congr rfl fun s' _ =>
      congrArg (· * ((cellWvPinBlock Y x.1 s')ᴴ ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)))
        (cellPinAct_eq Y hX hX hr hl (cellLegL_cut Y _) (s', x.2)))
  exact sum_smul_pinMoved_legs (Ekw)
    (fun s' a => cellMidR Y (cellLegR Y Y.jHostChartW) (s', a)) (cellMidL Y (cellLegL Y Y.jHostChartW))
    (fun x s' => cellWvPinBlock Y x s') (cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)) hAct
    w (fun b => (cSY)⁻¹ * pairStateBlock Y (hostWireUnit Y) b) (cellWvPinBlock Y (cellPairPt S) s) s
    (sum_spanCol_midR Y hχ w s hw) hL f hf (spanWord Y w f) (fun _ => rfl)

/-- **The position cut at the pin `s` on the pair of a fused letter**: `P_(t₀ s) ⊗ 1` on the first, read along the
source `Uᴴ (P_(t₀ s) ⊗ 1) U` on the second. -/
def cellPosCut (s : oneSlotPt S) (a : Fin 2) : Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ :=
  if a = 0 then cellWvPinBlock Y (cellPairPt S) s ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)
  else (pairOneSrc (period := period) D)ᴴ * (cellWvPinBlock Y (cellPairPt S) s ⊗ₖ
    (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) * pairOneSrc (period := period) D

/-- The position cut is self-adjoint. -/
theorem cellPosCut_adjoint (s : oneSlotPt S) (a : Fin 2) : (cellPosCut Y s a)ᴴ = cellPosCut Y s a := by
  have hP : (cellWvPinBlock Y (cellPairPt S) s ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))ᴴ =
      cellWvPinBlock Y (cellPairPt S) s ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) := by
    rw [Matrix.conjTranspose_kronecker, cellWvPinBlock_conjTranspose Y, Matrix.conjTranspose_one]
  unfold cellPosCut
  split_ifs
  · exact hP
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP,
      Matrix.mul_assoc]

set_option maxHeartbeats 1600000 in
/-- **The action premise `hact` of the position columns from a span witness** (Lemma 15.17): for the action
`c • cellLegsAct` of the comparison codes by the legs of the chart of the host letters, `c ≠ 0`, a vector `V` of the
opened word of the fused letter `a` equal to `c⁻¹` times the span witness beside the unit, read along the
identification of the opened words, acts as the position cut. -/
theorem hact_spanWord (hχ : Y.jHostChartW.hom ∈ (EActY).actual) (w : Fine.wordTy (YB) ((CBaseY) (XW)) → ℂ)
    (s : oneSlotPt S) (hw : ∑ b, w b • cellLegRChart Y Y.jHostChartW b = cellWvPinBlock Y (cellPairPt S) s)
    (f : oneSlotPt S → ℂ)
    (hf : ∑ x, f x • (cellWvPinBlock Y (cellPairPt S) s * (cellWvPinBlock Y x s)ᴴ) =
      cellWvPinBlock Y (cellPairPt S) s)
    (Dt : RNatSort → OpenedCode S) (hwd : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW)))
    (c : ℂ) (hc : c ≠ 0) (a : Fin 2) (V : openedIdx S (Dt (RNatSort.comp a)).word → ℂ)
    (hV : ∀ x, V x = c⁻¹ * spanWord Y w f (cast (congrArg (openedIdx S) (hwd a)) x)) :
    ∑ x, V x • (c • cellLegsAct Y Dt Y.jHostChartW hwd a x) = cellPosCut Y s a := by
  have hs : ∀ (z : ℂ) (M : Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ), (c⁻¹ * z) • (c • M) = z • M :=
    fun z M => by rw [smul_smul, mul_comm (c⁻¹ * z) c, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have hsum := (Fintype.sum_equiv (Equiv.cast (congrArg (openedIdx S) (hwd a)))
    (fun x => spanWord Y w f (cast (congrArg (openedIdx S) (hwd a)) x) •
      cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW) (cast (congrArg (openedIdx S) (hwd a)) x))
    (fun y => spanWord Y w f y • cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW) y)
    (fun _ => rfl)).trans (sum_spanWord_pinAct Y hχ w s hw f hf)
  by_cases ha : a = 0
  · have e1 : ∀ x, V x • (c • cellLegsAct Y Dt Y.jHostChartW hwd a x) =
        spanWord Y w f (cast (congrArg (openedIdx S) (hwd a)) x) •
          cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
            (cast (congrArg (openedIdx S) (hwd a)) x) := fun x => by
      have e : cellLegsAct Y Dt Y.jHostChartW hwd a x = cellPinAct Y (cellLegR Y Y.jHostChartW)
          (cellLegL Y Y.jHostChartW) (cast (congrArg (openedIdx S) (hwd a)) x) :=
        ite_eq_left_of_eq_true _ _ (eq_true ha)
      rw [e, hV]
      exact hs _ _
    rw [Finset.sum_congr rfl fun x _ => e1 x, hsum]
    unfold cellPosCut
    rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
  · have e1 : ∀ x, V x • (c • cellLegsAct Y Dt Y.jHostChartW hwd a x) =
        (pairOneSrc (period := period) D)ᴴ * (spanWord Y w f (cast (congrArg (openedIdx S) (hwd a)) x) •
          cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
            (cast (congrArg (openedIdx S) (hwd a)) x)) * pairOneSrc (period := period) D := fun x => by
      have e : cellLegsAct Y Dt Y.jHostChartW hwd a x = (pairOneSrc (period := period) D)ᴴ *
          cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
            (cast (congrArg (openedIdx S) (hwd a)) x) * pairOneSrc (period := period) D :=
        ite_eq_right_of_eq_false _ _ (eq_false ha)
      rw [e, hV, hs, Matrix.mul_smul, Matrix.smul_mul]
    rw [Finset.sum_congr rfl fun x _ => e1 x, ← Finset.sum_mul, ← Finset.mul_sum, hsum]
    unfold cellPosCut
    rw [ite_eq_right_of_eq_false _ _ (eq_false ha)]

end RNatCell

namespace OpenedCompReaders

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k : ℕ}
  {R' : Cd.FrameResolution k}

open RNatCell

open scoped RNatCell.Notation.YB RNatCell.Notation.LObjY RNatCell.Notation.AlphY RNatCell.Notation.ExtCY_2
  RNatCell.Notation.CBaseY RNatCell.Notation.EActY RNatCell.Notation.CRY RNatCell.Notation.CRc RNatCell.Notation.EDagY
  RNatCell.Notation.AWY_2 RNatCell.Notation.PosEY RNatCell.Notation.WLY RNatCell.Notation.eBY RNatCell.Notation.cSY
  RNatCell.Notation.padInclY_ExtLetters_etc RNatCell.Notation.UReal

set_option maxHeartbeats 1600000 in
/-- **P1 at the cell from a span witness, for every pin** (Lemma 15.17): for `J.ρ = openedPointAction` of the
action `c • cellLegsAct` by the legs of the chart of the host letters, a column `u` of the comparison code of the fused
letter `a` that passes the first letter literally, `Σ_h u_h S_(l, h) = u'_l 1`, whose opened vector is `c⁻¹` times
the span witness at `s` beside the unit, acts as the position cut: `Σ_h u_h ρ_h = cellPosCut s a`. -/
theorem posColumn_spanWitness (J : OpenedCompReaders Dt L R') (hχ : Y.jHostChartW.hom ∈ (EActY).actual)
    (hwd : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW))) (c : ℂ) (hc : c ≠ 0)
    (hJ : J.ρ = openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hwd j x))
    (a : Fin 2) (s : oneSlotPt S) (w : Fine.wordTy (YB) ((CBaseY) (XW)) → ℂ)
    (hw : ∑ b, w b • cellLegRChart Y Y.jHostChartW b = cellWvPinBlock Y (cellPairPt S) s)
    (f : oneSlotPt S → ℂ)
    (hf : ∑ x, f x • (cellWvPinBlock Y (cellPairPt S) s * (cellWvPinBlock Y x s)ᴴ) =
      cellWvPinBlock Y (cellPairPt S) s)
    (u u' : (Dt (RNatSort.comp a)).code.H → ℂ)
    (hlit : ∀ l, ∑ h, u h • passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
      a).pass (Sum.inr (RNatSort.comp a))) l h = u' l • (1 : Matrix (Fin q) (Fin q) ℂ))
    (hV : ∀ x, ∑ l, (openedCodeOpening Dt L (RNatSort.comp a)).emb x l * u' l =
      c⁻¹ * Y.spanWord w f (cast (congrArg (openedIdx S) (hwd a)) x)) :
    ∑ h, u h • placeSlice (J.ρ a) h = Y.cellPosCut s a :=
  J.posColumn_action (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hwd j x) hJ a u u' hlit (Y.cellPosCut s a)
    (Y.hact_spanWord hχ w s hw f hf Dt hwd c hc a _ hV)

/-- **The premise `hfac` of the position laws of the readers at the cell, for every pin**: with
span witnesses `w s` for every pin, position columns `u a s` passing the first letter literally whose opened vectors
are `c⁻¹` times the witnesses beside the unit, and centre position cuts equal to the position cuts of the pins,
`Ĉ_(a,s) ρ_xᴴ = (Σ_y u_(a,s)(y) ρ_y)ᴴ ρ_xᴴ`. -/
theorem hfac_spanWitness (J : OpenedCompReaders Dt L R') (hχ : Y.jHostChartW.hom ∈ (EActY).actual)
    (hwd : ∀ j, (Dt (RNatSort.comp j)).word = keptWord Y ((XW) ⊗ (XW))) (c : ℂ) (hc : c ≠ 0)
    (hJ : J.ρ = openedPointAction Dt L (fun j x => c • Y.cellLegsAct Dt Y.jHostChartW hwd j x))
    (w : oneSlotPt S → Fine.wordTy (YB) ((CBaseY) (XW)) → ℂ)
    (hw : ∀ s, ∑ b, w s b • cellLegRChart Y Y.jHostChartW b = cellWvPinBlock Y (cellPairPt S) s)
    (f : oneSlotPt S → oneSlotPt S → ℂ)
    (hf : ∀ s, ∑ x, f s x • (cellWvPinBlock Y (cellPairPt S) s * (cellWvPinBlock Y x s)ᴴ) =
      cellWvPinBlock Y (cellPairPt S) s)
    (u u' : ∀ a, oneSlotPt S → (Dt (RNatSort.comp a)).code.H → ℂ)
    (hlit : ∀ a s l, ∑ h, u a s h • passageBlock ((pairFirstCarrier period (openedNewCodes Dt L).V'
      (openedNewCodes Dt L).W' a).pass (Sum.inr (RNatSort.comp a))) l h = u' a s l • (1 : Matrix (Fin q) (Fin q) ℂ))
    (hV : ∀ a s x, ∑ l, (openedCodeOpening Dt L (RNatSort.comp a)).emb x l * u' a s l =
      c⁻¹ * Y.spanWord (w s) (f s) (cast (congrArg (openedIdx S) (hwd a)) x))
    {Hz : Type} [Fintype Hz] (ρZ : Fin 2 → Matrix (Fin q × (Fin q × Unit)) (Hz × (Fin q × (Fin q × Unit))) ℂ)
    (Kz : Fin 2 → Hz → oneSlotPt S → ℂ)
    (hZ : ∀ a s, ∑ h, Kz a h s • (placeSlice (ρZ a) h)ᴴ = Y.cellPosCut s a)
    (a : Fin 2) (s : oneSlotPt S) (x : (Dt (RNatSort.comp a)).code.H) :
    (∑ h, Kz a h s • (placeSlice (ρZ a) h)ᴴ) * (placeSlice (J.ρ a) x)ᴴ =
      (∑ y, u a s y • placeSlice (J.ρ a) y)ᴴ * (placeSlice (J.ρ a) x)ᴴ := by
  rw [hZ a s]
  exact J.hfac_of_posColumns a (u a s) (Y.cellPosCut s a) (Y.cellPosCut_adjoint s a)
    (posColumn_spanWitness Y J hχ hwd c hc hJ a s (w s) (hw s) (f s) (hf s) (u a s) (u' a s) (hlit a s)
      (hV a s)) x

end OpenedCompReaders

end SymPlGH.Evaluation.Odd.Record
