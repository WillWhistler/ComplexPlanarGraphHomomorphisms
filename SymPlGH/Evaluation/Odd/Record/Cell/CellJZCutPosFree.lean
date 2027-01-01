module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutColumnLegs
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJUnitCutAt
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyProbe
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# The first position map in the (0g) form at every cell (Lemma 15.17)

Lemma 15.17 (the end cuts by `Z`; the first position map), Lemma 15.17 (the vacuum loop),
Lemma 15.17.

The range of the comparison code on the cut range fixes the first unit leg up to the vacuum loop
(`jCutCode_firstUnitLeg`: `(ρ⁻¹ (1 ⊗ η)) e_J = (E Λ) ρ⁻¹ (1 ⊗ η)`), and the included centre is fixed by the vacuum and
the loop (`zCentre_incl_fix`: the inclusion of the vacua is fixed by the vacuum and carries the loop to the centre
projection). Hence the cut range fixes the included centre beside the unit of the second host letter, and the first
position map is the free input `e_Z ρ⁻¹ ((ι ⊗ ι) ⊗ η)` (`jzCutPosHom_free`, the (0g) form). Its columns then act on the
scaled legs by the chart of the twisted vacuum (`jzCutPos_column_legs_cut`).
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

/-- **A cut fixing the first unit leg up to a projection fixes a free input fixed by that projection.** From
`(ρ⁻¹ (1 ⊗ η)) J = Π ρ⁻¹ (1 ⊗ η)` and `e ι Π = e ι`, `e ρ⁻¹ (ι ⊗ η) J = e ρ⁻¹ (ι ⊗ η)`. -/
theorem unitLeg_cut {C : Type*} [Category C] [MonoidalCategory C] {H P Q : C} (e : H ⟶ H) (ι : H ⟶ P)
    (η : 𝟙_ C ⟶ Q) (J : P ⊗ Q ⟶ P ⊗ Q) (Pi : P ⟶ P)
    (hJ : ((ρ_ P).inv ≫ (𝟙 P ⊗ₘ η)) ≫ J = Pi ≫ (ρ_ P).inv ≫ (𝟙 P ⊗ₘ η)) (hfix : e ≫ ι ≫ Pi = e ≫ ι) :
    e ≫ (ρ_ H).inv ≫ (ι ⊗ₘ η) ≫ J = e ≫ (ρ_ H).inv ≫ (ι ⊗ₘ η) := by
  have hn : (ρ_ H).inv ≫ (ι ⊗ₘ η) = ι ≫ (ρ_ P).inv ≫ (𝟙 P ⊗ₘ η) := by
    simp only [MonoidalCategory.tensorHom_def, id_whiskerRight, Category.id_comp, rightUnitor_inv_naturality_assoc]
  have hJ' : (ρ_ P).inv ≫ (𝟙 P ⊗ₘ η) ≫ J = Pi ≫ (ρ_ P).inv ≫ (𝟙 P ⊗ₘ η) := by
    rw [← hJ, Category.assoc]
  have hfix' : e ≫ ι ≫ Pi ≫ (ρ_ P).inv ≫ (𝟙 P ⊗ₘ η) = e ≫ ι ≫ (ρ_ P).inv ≫ (𝟙 P ⊗ₘ η) := by
    have k := congrArg (· ≫ ((ρ_ P).inv ≫ (𝟙 P ⊗ₘ η))) hfix
    simp only [Category.assoc] at k
    exact k
  rw [← Category.assoc (ρ_ H).inv, hn]
  simp only [Category.assoc]
  rw [hJ', hfix']

/-- An inclusion fixed by a projection `E` and carrying `L` to `c`, after an idempotent `e` absorbing `c`. -/
theorem incl_fix_chain {C : Type*} [Category C] {A B : C} (e : A ⟶ A) (ι : A ⟶ B) (E L : B ⟶ B) (c : A ⟶ A)
    (h1 : ι ≫ E = ι) (h2 : ι ≫ L = c ≫ ι) (h3 : e ≫ c = e) : e ≫ ι ≫ (E ≫ L) = e ≫ ι := by
  rw [← Category.assoc ι, h1, h2, ← Category.assoc, h3]

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY Notation.adjTF Notation.HostY Notation.VacY Notation.etaY
  Notation.CoY Notation.ιP Notation.EvY Notation.LamY Notation.CentreNY Notation.ReadsY

set_option maxHeartbeats 1600000 in
/-- **The included centre is fixed by the vacuum and the loop** (Lemma 15.17): the inclusion of the vacua is
fixed by the vacuum of the host and carries the loop projection to the centre projection, which the projection of the
code of the centre absorbs: `e_Z (ι ⊗ ι) (E Λ) = e_Z (ι ⊗ ι)`. -/
theorem zCentre_incl_fix : (zWordCode Y).eOf.hom ≫ ((VacY true).ι ⊗ₘ (VacY false).ι) ≫ ((EvY) ≫ (LamY)) =
    (zWordCode Y).eOf.hom ≫ ((VacY true).ι ⊗ₘ (VacY false).ι) := by
  have h1 : ((VacY true).ι ⊗ₘ (VacY false).ι) ≫ (EvY) = ((VacY true).ι ⊗ₘ (VacY false).ι) := by
    kernel_exact congrArg InducedCategory.Hom.hom (cellHostIncl_vac_Y Y)
  have h2 : ((VacY true).ι ⊗ₘ (VacY false).ι) ≫ (LamY) = (CentreNY).hom ≫ ((VacY true).ι ⊗ₘ (VacY false).ι) := by
    kernel_exact congrArg InducedCategory.Hom.hom (cellHostIncl_lambda_Y Y)
  have h3 : (zWordCode Y).eOf.hom ≫ (CentreNY).hom = (zWordCode Y).eOf.hom := by
    have he : (zWordCode Y).eOf = (CentreNY) := cellCentreLift_e Y.M Y.xfer Y.O (corner_one Y.O.res)
      (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
      (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
      (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj
      Y.keep Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm
    have hi : (zWordCode Y).eOf.hom ≫ (zWordCode Y).eOf.hom = (zWordCode Y).eOf.hom :=
      congrArg (fun f => f.hom) (zWordCode Y).e_idem
    exact (congrArg (fun c => (zWordCode Y).eOf.hom ≫ InducedCategory.Hom.hom c) he.symm).trans hi
  kernel_exact incl_fix_chain (zWordCode Y).eOf.hom ((VacY true).ι ⊗ₘ (VacY false).ι) (EvY) (LamY) (CentreNY).hom
    h1 h2 h3

set_option maxHeartbeats 1600000 in
/-- **The first position map is a free input beside the unit at every cell** (the (0g) form; Lemma 15.17): for an
end cut read from an end cut of the component fine cut with the maps of an end cut,
`jzCutPosHom = e_Z ρ⁻¹ ((ι ⊗ ι) ⊗ η)`. -/
theorem jzCutPosHom_free (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
    {Dw : Y.jFineCut.strands.hostObj ⟶ Y.jFineCut.strands.hostObj} {Dc : Y.jFineCut.cHost ⟶ Y.jFineCut.cHost}
    (hr : ReadsY Dm Dw Dc) (hm : Y.jFineCut.vacuum.EndCutMaps Dw) :
    Y.jzCutPosHom Dm n h = (zWordCode Y).eOf.hom ≫ (ρ_ _).inv ≫ (((VacY true).ι ⊗ₘ (VacY false).ι) ⊗ₘ etaY) := by
  have hJ := Y.jCutCode_firstUnitLeg Dm n h hr hm
  have hfix := Y.zCentre_incl_fix
  kernel_exact unitLeg_cut (zWordCode Y).eOf.hom ((VacY true).ι ⊗ₘ (VacY false).ι) etaY (Y.jCutCode Dm n h).e.hom
    ((EvY) ≫ (LamY)) hJ hfix

set_option maxHeartbeats 1600000 in
/-- **The first position map acts on the scaled legs by the chart of the twisted vacuum at every
cell** (Lemma 15.17): `Σ_y f(y, k) Σ_w E_J(w, y) (s P(w)) = ((c_S s) Σ_b E_Z((t₀, b), k) X_b) ⊗ 1`. -/
theorem jzCutPos_column_legs_cut (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
    (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
    {Dw : Y.jFineCut.strands.hostObj ⟶ Y.jFineCut.strands.hostObj} {Dc : Y.jFineCut.cHost ⟶ Y.jFineCut.cHost}
    (hr : ReadsY Dm Dw Dc) (hm : Y.jFineCut.vacuum.EndCutMaps Dw)
    (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW))) (s : ℂ) (k : (zWordCode Y).codeR.H) :
    ∑ y, codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h) y k •
        ∑ w, (Y.jCutWordCode Dm n h hs).embR w y • (s • cellPinAct Y (cellLegR Y Y.jHostChartW)
          (cellLegL Y Y.jHostChartW) (cast (congrArg (openedIdx S) hw) w)) =
      (((cSY) * s) • ∑ b, (zWordCode Y).embR (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm b) k •
        cellLegRChart Y (hostChartU Y) b) ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) :=
  Y.jzCutPos_column_legs Dm n h hs (Y.jzCutPosHom_free Dm n h hr hm) hw s k

end RNatCell

end SymPlGH.Evaluation.Odd.Record
