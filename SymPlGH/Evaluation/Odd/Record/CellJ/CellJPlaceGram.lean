module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJGramPlanar
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutPartialTraceOf
public import SymPlGH.Evaluation.Odd.Record.CompJCoordGram
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The action by places of the cut code of the word of two host letters (Lemma 15.17)

Lemma 15.17 (the end cuts), Lemma 15.17 (`v v^* = n I`; the positive partial trace of the
projection onto `J`), Lemma 15.17.

* `cellJCutCode_pinAct_coisometry`: for a code of the word of two host letters whose projection is the cut range,
  with the end cut read from an end cut of a fine cut and the Gram `n J` of the product, **the point actions of the
  legs of the chart of the host letters satisfy `Σ_y Q_y Q_yᴴ = c_S⁴ n (k⁻² d_B⁻¹)² 1`**: the cell partial trace of
  the cut range (`cJCutRangeOf_partialTrace_cell_of_readsOf`) is the premise of `cellJWordCode_pinAct_coisometry`;
* `coordPointAct_gram_reindex`: the Gram sum of the point actions is unchanged by relabelling the coordinates and the
  points;
* `cellJCutCode_placeAction`: **an opening whose coordinates and points are those of such a code up to bijections
  acts by places** through the scaled legs `s A`, from the product, the half square and the unit law of the
  scaled action, when `s s̄ c_S⁴ n (k⁻² d_B⁻¹)² = 1`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Reindex

variable {W H X H' Y₁ Y₂ : Type} [Fintype W] [DecidableEq W] [Fintype H] [DecidableEq H] [Fintype X]
  [DecidableEq X] [Fintype H'] [DecidableEq H'] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂] [DecidableEq Y₂]

/-- **The Gram sum of the point actions is unchanged by relabelling the coordinates and the points.** -/
theorem coordPointAct_gram_reindex (i : Matrix W H ℂ) (A : W → Matrix (Y₁ × Y₂) (Y₁ × Y₂) ℂ) (σ : X ≃ W) (τ : H' ≃ H)
    (i' : Matrix X H' ℂ) (hi : ∀ x y, i' x y = i (σ x) (τ y)) :
    ∑ y, coordPointAct i' (fun x => A (σ x)) y * (coordPointAct i' (fun x => A (σ x)) y)ᴴ =
      ∑ y, coordPointAct i A y * (coordPointAct i A y)ᴴ := by
  have hQ : ∀ y, coordPointAct i' (fun x => A (σ x)) y = coordPointAct i A (τ y) := fun y => by
    unfold coordPointAct
    simp only [hi]
    exact Fintype.sum_equiv σ _ _ (fun _ => rfl)
  simp only [hQ]
  exact Fintype.sum_equiv τ _ _ (fun _ => rfl)

end Reindex

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY Notation.adjTF Notation.CERY_kY Notation.HvY Notation.JCabY
  Notation.JCRY Notation.JCMY SymPlGH.Evaluation.Odd.Record.Notation.dBY

/-- **The cell partial trace of the cut range in the spelling of the cell** (Lemma 15.17): `n (k⁻² d_B⁻¹)²` times the
pair of host units, for an end-cut map read from an end cut of a fine cut. -/
theorem cJCutRange_partialTrace_cellY (c : FineCut Y.d.conjMirror) (Dm : (ExtCY).Q.obj ⊗ (ExtCY).P.obj ⟶
      (ExtCY).Q.obj ⊗ (ExtCY).P.obj)
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (h : CERY c Dm Dw Dc) (hv : HvY) (hcab : JCabY c) (n : ℕ)
    (hgram : (EDagY).adjoint (JCMY Dm) ≫ (JCMY Dm) = (n : ℂ) • (JCRY Dm)) :
    pairPartialTrace (Fine.twistedUnit (ExtCY).Q (ExtCY).P ≫ (EDagY).adjoint (MuCY)) (MuCY) (JCRY Dm) =
      ((n : ℂ) * ((kY)⁻¹ ^ 2 * (((dBY) : ℝ) : ℂ)⁻¹) ^ 2) •
        ((λ_ (𝟙_ _)).inv ≫ (Fine.twistedUnit (ExtCY).Q (ExtCY).P ⊗ₘ Fine.twistedUnit (ExtCY).Q (ExtCY).P)) :=
  cJCutRangeOf_partialTrace_cell_of_readsOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
    c Dm h hv hcab n hgram

/-- **The point actions of the legs of the chart of the host letters for the cut code are coisometric with constant
`c_S⁴ n (k⁻² d_B⁻¹)²`** (Lemma 15.17): the cell partial trace of the cut range, read from the end cut at the
carriers, is the premise of `cellJWordCode_pinAct_coisometry`. -/
theorem cellJCutCode_pinAct_coisometry {e : Y.jWord ⟶ Y.jWord} {mu : Y.jWord ⊗ Y.jWord ⟶ Y.jWord}
    {u : 𝟙_ _ ⟶ Y.jWord} (K : CellWordCode Y Y.jWord e mu u) (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW)))
    (c : FineCut Y.d.conjMirror) (Dm : (ExtCY).Q.obj ⊗ (ExtCY).P.obj ⟶ (ExtCY).Q.obj ⊗ (ExtCY).P.obj)
    {Dw : c.strands.hostObj ⟶ c.strands.hostObj} {Dc : c.cHost ⟶ c.cHost}
    (h : CERY c Dm Dw Dc) (hv : HvY) (hcab : JCabY c) (n : ℕ)
    (hgram : (EDagY).adjoint (JCMY Dm) ≫ (JCMY Dm) = (n : ℂ) • (JCRY Dm)) (he : e.hom = JCRY Dm) :
    ∑ y, coordPointAct K.embR (fun w => cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
        (Equiv.cast (congrArg (openedIdx S) hw) w)) y *
        (coordPointAct K.embR (fun w => cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
          (Equiv.cast (congrArg (openedIdx S) hw) w)) y)ᴴ =
      ((cSY) * (cSY) * ((n : ℂ) * ((kY)⁻¹ ^ 2 * (((dBY) : ℝ) : ℂ)⁻¹) ^ 2) * ((cSY) * (cSY))) •
        (1 : Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ) := by
  have h4 := (congrArg (fun J => pairPartialTrace (Fine.twistedUnit (ExtCY).Q (ExtCY).P ≫ (EDagY).adjoint (MuCY))
    (MuCY) J) he).trans (cJCutRange_partialTrace_cellY Y c Dm h hv hcab n hgram)
  have hS3 := cellJ_partialTrace_lift Y e _ h4
  exact cellJWordCode_pinAct_coisometry Y K hw _ hS3

end RNatCell

end SymPlGH.Evaluation.Odd.Record
