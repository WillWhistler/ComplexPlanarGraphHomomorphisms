module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPosFree
public import SymPlGH.Evaluation.Odd.Record.Cell.CellMidJPinW
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# CellHostLegRead

Reading the host chart on the projected column (Lemma 15.17): the leg of the chart of the twisted vacuum
is the inclusion of the vacua against the leg of the chart of the probes, and the projection of the code of the
centre is absorbed by its column.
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
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY Notation.adjTF Notation.HostY Notation.VacY Notation.etaY
  Notation.CoY Notation.ιP Notation.EvY Notation.LamY Notation.CentreNY Notation.ReadsY

/-- Rearranging the sum of a leg against an inclusion. -/
theorem leg_inclusion_sum {A B W X : Type} [Fintype A] [Fintype B] [Fintype W]
    (G : A → W → ℂ) (I : A → B → ℂ) (P : B → W → ℂ) (E : W → ℂ) (D : B → ℂ)
    (L : A → Matrix X X ℂ) (M : B → Matrix X X ℂ)
    (hG : ∀ a w, G a w = ∑ b, I a b * P b w) (hE : ∀ b, ∑ w, P b w * E w = D b)
    (hM : ∀ b, M b = ∑ a, I a b • L a) :
    ∑ a, (∑ w, G a w * E w) • L a = ∑ b, D b • M b := by
  have f (a : A) : (∑ w, G a w * E w) = ∑ b, I a b * D b := by
    simp only [hG, ← hE, Finset.sum_mul, Finset.mul_sum, _root_.mul_assoc]
    exact Finset.sum_comm
  simp only [f, hM, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [_root_.mul_comm]

set_option maxHeartbeats 2600000 in
/-- The left middle action of the left leg of the host chart at a point is the read-weighted sum of
    the left middle actions of the left leg of the comparison chart. -/
theorem cellMidL_hostChartU (v : Fine.wordTy (YB) ((CBaseY) (HostY).obj)) :
    cellMidL Y (cellLegL Y (hostChartU Y)) v =
      ∑ b, pairReadAll Y (ιP) (cellPairPt S, b) (cellPairPt S, v) • cellMidL Y (cellLegL Y Y.jHostChartW) b := by
  have hι : (ιP).hom ∈ (EActY).actual :=
    Detectors.Alpha.actual_tensorHom (EActY) (VacY true).actual (VacY false).actual
  have hL := jHostChartL_actual_of_W Y (jHostChartW_actual Y)
  ext x y
  have e1 := cutLAct_cellLegL_apply Y (hostChartU_actual Y) v ((cellWEquiv Y).symm x) ((cellWEquiv Y).symm y)
  have e2 := pairReadAll_comp_pin Y hι hL (cellPairPt S)
    ((cellPtRead Y).pt (cellW Y) (cellWv Y) ((cellWEquiv Y).symm x) ((cellWEquiv Y).symm y)) v
  refine e1.trans (e2.trans ?_)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [_root_.mul_comm, ← cellMidL_legL_chartL Y]
  exact congrArg (_ * ·) (cutLAct_cellLegL_apply Y hL b ((cellWEquiv Y).symm x) ((cellWEquiv Y).symm y)).symm

set_option maxHeartbeats 2600000 in
/-- The host column with the unit in the first factor. -/
theorem unitFirst_host_column (k : (zWordCode Y).codeR.H) :
    (∑ b, (∑ w, pairReadAll Y ((zWordCode Y).eOf ≫ (ιP)) (cellPairPt S, b)
        (cellPairPt S, cellKeptEquiv Y (HostY).obj w) * (zWordCode Y).embR (cellPairPt S, w) k) •
      cellMidL Y (cellLegL Y Y.jHostChartW) b) =
      ∑ v, (zWordCode Y).embR (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm v) k •
        cellMidL Y (cellLegL Y (hostChartU Y)) v := by
  have hι : (ιP).hom ∈ (EActY).actual :=
    Detectors.Alpha.actual_tensorHom (EActY) (VacY true).actual (VacY false).actual
  kernel_exact leg_inclusion_sum (A := Fine.wordTy (YB) ((CBaseY) (XW)))
    (fun a w => pairReadAll Y ((zWordCode Y).eOf ≫ (ιP)) (cellPairPt S, a)
      (cellPairPt S, cellKeptEquiv Y (HostY).obj w))
    (fun a v => pairReadAll Y (ιP) (cellPairPt S, a) (cellPairPt S, v))
    (fun v w => pairReadAll Y (zWordCode Y).eOf (cellPairPt S, v) (cellPairPt S, cellKeptEquiv Y (HostY).obj w))
    (fun w => (zWordCode Y).embR (cellPairPt S, w) k)
    (fun v => (zWordCode Y).embR (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm v) k)
    (cellMidL Y (cellLegL Y (H := (XW)) Y.jHostChartW)) (cellMidL Y (cellLegL Y (hostChartU Y)))
    (fun a w => pairReadAll_comp_pin Y (zWordCode Y).he hι (cellPairPt S) a (cellKeptEquiv Y (HostY).obj w))
    (fun v => (zWordCode Y).embR_proj_col (cellPairPt S) v k) (cellMidL_hostChartU Y)

end RNatCell
end SymPlGH.Evaluation.Odd.Record
