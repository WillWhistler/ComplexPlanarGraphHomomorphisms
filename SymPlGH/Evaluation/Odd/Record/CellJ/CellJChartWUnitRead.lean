module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartCounitKillsW
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartWCut
public import SymPlGH.Evaluation.Odd.Chains.PtReadChartUnit
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The unit law of the chart of the host letters read at the copied point pair (Lemmas 15.16 and 15.17)

Lemma 15.16, Section 15 (the realized units, cut by the position), Section 15 (the pad `S Sᵛ` in `W Wᵛ`),
Lemma 15.17 (the reading at the pairs of outer points).

* `RNatCell.jHostChartW_unit_read`: **the column of the unit of the host at the copied point pair `t₀` weights the
  block of the chart at `t₀` into `c_S [z = x']`** (the premise `hχu` of the leg unit laws);
* `RNatCell.jHostChartW_unit_read_off`: **at every other point pair the weighted block vanishes** (the premise `hχ0`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker


namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.WLY Notation.eBY Notation.cSY Notation.padInclY
  Notation.ExtLetters

/-- **The position of the cell beside a word reads as zero off the copied point pair.** -/
theorem pairReadAll_cellPosAW_whiskerRight_off {X : Detectors.Alpha.AWords (LObjY)} (hX : cellWireWords Y X)
    (s : oneSlotPt S) (hs : s ≠ cellPairPt S) (v : Fine.wordTy (YB) ((CBaseY) (𝟙_ _ ⊗ X)))
    (w : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (𝟙_ _ ⊗ X))) :
    pairReadAll Y (cellPosAW Y ▷ X) (s, v) w = 0 := by
  have e := pairReadAll_whiskerRight_apply Y (cellPosAW_actual Y) hX (s, v) w
  refine e.trans ((congrArg (· * _) (pairReadAll_cellPosAW Y s w.1 _ _)).trans ?_)
  simp [hs]

set_option maxHeartbeats 800000 in
/-- **The unit law of the chart of the host letters at the copied point pair** (Lemmas 15.16 and 15.17; the premise
`hχu` of the leg unit laws): the column `η` of the unit of the host on the wire twin at `t₀` weights the block of the
chart at `t₀` into `c_S [z = x']`. -/
theorem jHostChartW_unit_read (hW : Y.jHostChartW.hom ∈ (EActY).actual) (x' z : Fin q × Unit) :
    ∑ b, pairStateBlock Y (hostWireUnit Y) b *
      pairReadAll Y Y.jHostChartW (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) x' z) (cellPairPt S, b) =
        if (Equiv.refl (Fin q × Unit)) z = x' then (cSY) else 0 := by
  have hU : ∀ (x' z : Fin q × Unit), pairReadAll Y (hostWireUnit Y ≫ Y.jHostChartW)
      (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) x' z) (cellPairPt S, ()) =
        if (Equiv.refl (Fin q × Unit)) z = x' then (cSY) else 0 := by
    intro x' z
    obtain ⟨y, ⟨⟩⟩ := x'
    obtain ⟨y', ⟨⟩⟩ := z
    have e0 := (congrArg (pairReadAll Y) (hostWireUnit_jHostChartW Y)).trans (hostLetterUnit_jHostChartL Y)
    have e1 := congrFun (congrFun e0 (cellPairPt S, (cellPtRead Y).pt (cellW Y) (cellWv Y) (y, ()) (y', ())))
      (cellPairPt S, ())
    have e2 := pairReadAll_cellPosCup Y (cellPairPt S) y y'
    simp only [Matrix.smul_apply, smul_eq_mul] at e1
    refine e1.trans ?_
    erw [e2]
    by_cases h : y = y'
    · subst h; simp
    · have h' : ¬ ((y', ()) : Fin q × Unit) = (y, ()) := fun e => h (congrArg Prod.fst e).symm
      simp [h, h']
  exact (cellPtRead Y).chart_unit_read (hostWireUnit_actual Y) hW (cellPairPt S) () (Equiv.refl _) (cSY) hU x' z

set_option maxHeartbeats 800000 in
/-- **The weighted block of the chart of the host letters vanishes off the copied point pair** (the premise `hχ0` of
the right leg unit law): the chart is cut at the output by the position of the cell (`jHostChartW_cut`). -/
theorem jHostChartW_unit_read_off (hW : Y.jHostChartW.hom ∈ (EActY).actual)
    (η : Fine.wordTy (YB) ((CBaseY) (Y.jRealWord ⊗ Y.jRealWord)) → ℂ) (s : oneSlotPt S) (hs : s ≠ cellPairPt S)
    (w : Fine.wordTy (YB) ((CBaseY) (cellW Y ⊗ cellWv Y))) :
    ∑ b, η b * pairReadAll Y Y.jHostChartW (s, w) (s, b) = 0 := by
  have hX : cellWireWords Y (cellW Y ⊗ cellWv Y) := ⟨rfl, rfl⟩
  have ha : (λ_ (cellW Y ⊗ cellWv Y)).inv.hom ∈ (EActY).actual :=
    ChainData.leftUnitor_inv_actual (act := EActY) _
  have hg : (cellPosAW Y ▷ (cellW Y ⊗ cellWv Y)).hom ∈ (EActY).actual :=
    (EActY).whiskerRight_mem _ (cellPosAW_actual Y)
  have ha' : (λ_ (cellW Y ⊗ cellWv Y)).hom.hom ∈ (EActY).actual := (EActY).leftUnitor_mem _
  exact (cellPtRead Y).chart_unit_read_off (χ := Y.jHostChartW) hW ha hg ha' (cellPairPt S)
    (fun s hs v z => pairReadAll_cellPosAW_whiskerRight_off Y hX s hs v z) (jHostChartW_cut Y) η s hs w

end RNatCell

end SymPlGH.Evaluation.Odd.Record
