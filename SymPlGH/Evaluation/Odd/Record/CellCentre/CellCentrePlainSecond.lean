module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellUnitFirstForward
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPosRColumn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPushRDiag
public import SymPlGH.Evaluation.Odd.Record.PassRowBlocks
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The second marginal of the centre at the cell, from the column of the second position map (Lemma 15.17)

Lemma 15.17 (the second position map at the end cut, natural for the code passages; the reading of the diagonal at
the common reference: the coefficient unit at the other position).

The adjoint of the push-forward `M = cellJZCutPushRD` of the second position map on the cut range, read on a
diagonal sub-code, is natural from the half-passages of the centre to those of the sub-code
(`cellJZCutPushRD_passW_adj`). With `f = λ Mᴴ`, `λ = b_J / b_Z`, the column of the second position map on the scaled
legs (`jzCutPosR_column_legs_cut`, `c = jScale n / c_S²`) and `κ = λ c_S c` (`kappa_eq_marginal_scale`), the passed
second-leg action of the centre is the plain combination of the passed slices of the sub-code:
`Σ_k S_Z(k, z) ⊗ (κ L_k) = Σ_j f(j, z) Σ_y (Σ_w (E v)(w, y) c P(w)) (S_J(y, j) ⊗ 1)` (`centre_plain_second`, by
`unitFirst_forward`), `L_k` the middle action of the host chart leg against the column `k` of the included centre.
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
open ComplexRecordData (codeBlock)
open scoped Kronecker


namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY Notation.adjTF Notation.HostY Notation.VacY Notation.etaY
  Notation.CoY Notation.ιP Notation.EvY Notation.LamY Notation.CentreNY Notation.ReadsY


set_option hygiene false in
local notation "MRD" => Y.cellJZCutPushRD Dm n h hs hE Dd

open scoped Notation.SZm_SJm

/-- **The adjoint of the push-forward along the second position map is natural from the half-passages of the centre
to those of the sub-code** (Lemma 15.17): `Mᴴ = vᴴ f` for the compressed reading `f` of the second position map. -/
theorem cellJZCutPushRD_passW_adj (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
    (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
    (hE : Y.JCutWireNat Dm) {k : ℕ} (Dd : CellDiagData Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE) k)
    (m : Charged.KeptGrade period) :
    MatrixPassNatural (SZm m) (SJm m) (MRD)ᴴ := by
  kernel_exact push_adj_natural (passWc Y (zWordCode Y) (centreLetterPasses Y) m)
    (passWc Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE) m)
    (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPosR Dm n h)) Dd.v Dd.v_iso
    (Y.jCutPassWc_keep Dm n h hs hE Dd m) (Y.jzCutPosR_passWc Dm n h hs hE m) (MRD) rfl

set_option maxHeartbeats 1600000 in
/-- **The second marginal of the centre at the cell** (Lemma 15.17): for the diagonal sub-code `v` of full
rank, `Σ_k S_Z(k, z) ⊗ (κ L_k) = Σ_j f(j, z) Σ_y (Σ_w (E v)(w, y) c P(w)) (S_J(y, j) ⊗ 1)` with `f = λ Mᴴ`,
`λ = b_J / b_Z`, `c = jScale n / c_S²`, `κ` the scale of the turned action of the centre and `L_k` the middle action of
the leg of the chart of the host letters against the column `k` of the included centre at the copied pair. -/
theorem centre_plain_second (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
    (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
    (hE : Y.JCutWireNat Dm) {k : ℕ} (Dd : CellDiagData Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE) k)
    (hk : k = (Y.jCutWordCode Dm n h hs).code.P.rank)
    {Dw : Y.jFineCut.strands.hostObj ⟶ Y.jFineCut.strands.hostObj} {Dc : Y.jFineCut.cHost ⟶ Y.jFineCut.cHost}
    (hr : ReadsY Dm Dw Dc) (hm : Y.jFineCut.vacuum.EndCutMaps Dw)
    (hw : keptWord Y Y.jWord = keptWord Y ((XW) ⊗ (XW))) (m : Charged.KeptGrade period)
    (z : (zWordCode Y).codeR.H) :
    ∑ k', codeBlock (SZm m) k' z ⊗ₖ (centreKappa Y • ∑ b,
        (∑ w, pairReadAll Y ((zWordCode Y).eOf ≫ (ιP)) (cellPairPt S, b) (cellPairPt S, cellKeptEquiv Y (HostY).obj w) *
          (zWordCode Y).embR (cellPairPt S, w) k') • cellMidL Y (cellLegL Y Y.jHostChartW) b) =
      ∑ j, (((Y.jCutWordCode Dm n h hs).b / (zWordCode Y).b) • (MRD)ᴴ) j z •
        ∑ y, (∑ w, (HMul.hMul (Y.jCutWordCode Dm n h hs).embR
          (show Matrix (Y.jCutWordCode Dm n h hs).codeR.H (Fin k) ℂ from Dd.v)) w y •
          ((Y.jScale n * ((cSY) ^ 2)⁻¹) • cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW)
            (cast (congrArg (openedIdx S) hw) w))) *
          (codeBlock (SJm m) y j ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) := by
  have hj : Y.jScale n ≠ 0 := hs.elim fun t ht => by
    rw [← ht.2]; exact (map_ne_zero _).mpr ht.1
  have hκ := kappa_eq_marginal_scale (centreKappa Y) (zWordCode Y).b (Y.jCutWordCode Dm n h hs).b (cSY)
    (Y.jScale n) (centreKappa_unit Y) rfl hj
  have hv := Y.jCutDiag_v_coiso Dm n h hs hE Dd hk
  have hnat := (Y.cellJZCutPushRD_passW_adj Dm n h hs hE Dd m).smul ((Y.jCutWordCode Dm n h hs).b / (zWordCode Y).b)
  have hcol := Y.jzCutPosR_column_legs_cut Dm n h hs hr hm hw (Y.jScale n * ((cSY) ^ 2)⁻¹)
  have e := unitFirst_forward (Y.jCutWordCode Dm n h hs).embR
    (show Matrix (Y.jCutWordCode Dm n h hs).codeR.H (Fin k) ℂ from Dd.v)
    (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPosR Dm n h))
    (fun w => (Y.jScale n * ((cSY) ^ 2)⁻¹) •
      cellPinAct Y (cellLegR Y Y.jHostChartW) (cellLegL Y Y.jHostChartW) (cast (congrArg (openedIdx S) hw) w))
    (fun k' => ∑ b, (∑ w, pairReadAll Y ((zWordCode Y).eOf ≫ (ιP)) (cellPairPt S, b)
        (cellPairPt S, cellKeptEquiv Y (HostY).obj w) * (zWordCode Y).embR (cellPairPt S, w) k') •
      cellMidL Y (cellLegL Y Y.jHostChartW) b)
    (SZm m) (SJm m) (((Y.jCutWordCode Dm n h hs).b / (zWordCode Y).b) • (MRD)ᴴ)
    ((Y.jCutWordCode Dm n h hs).b / (zWordCode Y).b) ((cSY) * (Y.jScale n * ((cSY) ^ 2)⁻¹)) (centreKappa Y)
    hv (fun _ _ => rfl) hκ hcol hnat z
  kernel_exact e

end RNatCell

end SymPlGH.Evaluation.Odd.Record
