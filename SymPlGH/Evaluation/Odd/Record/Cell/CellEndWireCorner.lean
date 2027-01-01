module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellFineChartHmMat
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePointColumn
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairReadAll
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJChartWStarL
public import SymPlGH.Evaluation.Odd.Record.Cell.CellProbeHostCode
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJEndCutPass
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# An end map on the wire twin compressed by the realized fine host (Lemma 15.17)

Lemma 15.17 (the corner map `G` of the fine host into the probes), Lemma 15.17
(the reading at the last pair of slots), Lemma 15.17 (frame coordinates for the trace).

For a map `f` of the probe word, the end map `M = ι^† f ι` on the wire twin (`ι` the realization of the two probes)
is read at the copied point pair as `D_W`. With `U₀` the reading of the realized fine host `F' = G ι r`, the
compression `U₀ᴴ D_W U₀` is the reading at the copied point pair of `G f G^†` on the fine host letter: the
realizations `r` and `ι` are isometries and cancel (`fineChartRd_conj_wire`, `fineChartRd_conj_wire_trace`); at the end
cut through the passage of the vacuum this is `endCut_wire_trace`.
-/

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

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.JCY Notation.CrossEY Notation.MuCY Notation.cSY Notation.FPY Notation.SplRY_SplLY
  Notation.GY_rY_etc Notation.PJY Notation.FMulY Notation.T0Y Notation.F'Y Notation.tauY_cpLY_etc
  Notation.probeInclY_probeRangeY



/-- Conjugating a map by isometries `i`, `r` after a map `K` and cancelling them. -/
theorem conj_isos_cancel {Cg : Type*} [Category Cg] [MonoidalCategory Cg] [Preadditive Cg] [Linear ℂ Cg]
    [MonoidalPreadditive Cg] [MonoidalLinear ℂ Cg] (dg : MonoidalDagger Cg) {A B B' W : Cg} (K : A ⟶ B)
    (i : B ⟶ B') (r : B' ⟶ W) (f : B ⟶ B) (hi : i ≫ dg.adjoint i = 𝟙 B) (hr : r ≫ dg.adjoint r = 𝟙 B') :
    (((K ≫ i) ≫ r) ≫ (dg.adjoint r ≫ (dg.adjoint i ≫ f ≫ i) ≫ r)) ≫ dg.adjoint ((K ≫ i) ≫ r) =
      K ≫ f ≫ dg.adjoint K := by
  rw [dg.adjoint_comp, dg.adjoint_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hr, reassoc_of% hi, reassoc_of% hr, reassoc_of% hi]

omit [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- An entry of a conjugated matrix. -/
theorem mat_conj_apply {α β : Type} [Fintype α] (U : Matrix α β ℂ) (W : Matrix α α ℂ) (g y : β) :
    (Uᴴ * W * U) g y = ∑ c, star (U c g) * ∑ a, W c a * U a y := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => mul_assoc _ _ _

set_option maxHeartbeats 1600000 in
/-- The end map on the wire twin, realized and compressed by the realized fine host, is the conjugate of the map of
the probe word by the corner map: `F' (r^† ι^† f ι r) F'^† = G f G^†`. -/
theorem fineChartReal_conj_wire (f : Y.probeWord ⟶ Y.probeWord) :
    ((F'Y) ≫ (AlphY).realize ((AWY).adjoint Y.probeRealW ≫ f ≫ Y.probeRealW).hom) ≫ (EDagY).adjoint (F'Y) =
      fineCornerY Y ≫ f.hom ≫ (EDagY).adjoint (fineCornerY Y) := by
  have h1 : (AlphY).rincl XW ≫ (EDagY).adjoint ((AlphY).rincl XW) = 𝟙 _ := (AlphY).rincl_iso XW
  have h2 : (inclTF) ≫ (EDagY).adjoint (inclTF) = 𝟙 _ :=
    tensor_isometry (EDagY) ((UReal) true).toReal.incl_iso ((UReal) false).toReal.incl_iso
  exact conj_isos_cancel (EDagY) (fineCornerY Y) (inclTF) ((AlphY).rincl XW) f.hom h2 h1

set_option maxHeartbeats 1600000
/-- **The end map on the wire twin compressed by the label chart**: for a map `f` of the probe word,
`U₀ᴴ D_W U₀` with `D_W` the reading at the copied point pair of `ι^† f ι` is the reading at the copied point pair of
`G f G^†` on the fine host letter. -/
theorem fineChartRd_conj_wire (f : Y.probeWord ⟶ Y.probeWord) (hf : f.hom ∈ (EActY).actual)
    (g y : Fine.wordTy (YB) (ReadWords.ProjLetter.base (FPY))) :
    ((fineChartRd Y)ᴴ * (Matrix.of (fun (b a : Fine.wordTy (YB) ((CBaseY) XW)) =>
        pairReadAll Y ((AWY).adjoint Y.probeRealW ≫ f ≫ Y.probeRealW) (cellPairPt S, b) (cellPairPt S, a)) :
          Matrix (Fine.wordTy (YB) ((CBaseY) XW)) (Fine.wordTy (YB) ((CBaseY) XW)) ℂ) * fineChartRd Y) g y =
      (CRc) (fineCornerY Y ≫ f.hom ≫ (EDagY).adjoint (fineCornerY Y)) (T0Y, g) (T0Y, y) := by
  have hF := fineChartReal_actual Y
  have hMw : ((AWY).adjoint Y.probeRealW ≫ f ≫ Y.probeRealW).hom ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).adjoint_mem (probeRealW_actual Y)) ((EActY).comp_mem hf (probeRealW_actual Y))
  have hR : (AlphY).realize ((AWY).adjoint Y.probeRealW ≫ f ≫ Y.probeRealW).hom ∈ (EActY).actual :=
    Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hMw
  have hA := cellRead_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) hF
  have e1 := cellRead_comp_pt Y hF hR (T0Y)
  have e2 := cellRead_comp_pt Y ((EActY).comp_mem hF hR) ((EActY).adjoint_mem hF) (T0Y) g y
  have e3 := congrFun (congrFun (congrArg (CRc) (fineChartReal_conj_wire Y f)) (T0Y, g)) (T0Y, y)
  have e4 := e3.symm.trans e2
  have hW : ∀ b a : Fine.wordTy (YB) ((CBaseY) XW),
      pairReadAll Y ((AWY).adjoint Y.probeRealW ≫ f ≫ Y.probeRealW) (cellPairPt S, b) (cellPairPt S, a) =
        (CRc) ((AlphY).realize ((AWY).adjoint Y.probeRealW ≫ f ≫ Y.probeRealW).hom) (T0Y, b) (T0Y, a) :=
    fun _ _ => rfl
  have hD : ∀ c : Fine.wordTy (YB) ((CBaseY) XW), (CRc) ((EDagY).adjoint (F'Y)) (T0Y, g) (T0Y, c) =
      star (fineChartRd Y c g) := fun c => by rw [hA]; rfl
  refine (mat_conj_apply _ _ g y).trans (Eq.trans ?_ e4.symm)
  refine Finset.sum_congr rfl fun c _ => ?_
  have hU : ∀ a : Fine.wordTy (YB) ((CBaseY) XW), fineChartRd Y a y = (CRc) (F'Y) (T0Y, a) (T0Y, y) :=
    fun _ => rfl
  have hs := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) =>
    congrArg₂ (· * ·) (hW c a) (hU a)
  exact congrArg₂ (· * ·) (hD c).symm (hs.trans (e1 c y).symm)

/-- **The compressed trace of the end map on the wire twin**: `tr (U₀ᴴ D_W U₀)` is the trace at the
copied point pair of `G f G^†` on the fine host letter. -/
theorem fineChartRd_conj_wire_trace (f : Y.probeWord ⟶ Y.probeWord) (hf : f.hom ∈ (EActY).actual) :
    ((fineChartRd Y)ᴴ * (Matrix.of (fun (b a : Fine.wordTy (YB) ((CBaseY) XW)) =>
        pairReadAll Y ((AWY).adjoint Y.probeRealW ≫ f ≫ Y.probeRealW) (cellPairPt S, b) (cellPairPt S, a)) :
          Matrix (Fine.wordTy (YB) ((CBaseY) XW)) (Fine.wordTy (YB) ((CBaseY) XW)) ℂ) * fineChartRd Y).trace =
      ∑ g, (CRc) (fineCornerY Y ≫ f.hom ≫ (EDagY).adjoint (fineCornerY Y)) (T0Y, g) (T0Y, g) :=
  Finset.sum_congr rfl fun g _ => Y.fineChartRd_conj_wire f hf g g

open scoped Notation.EndCY

/-- **The compressed trace of the end cut on the wire twin**: with `endW` the end cut through the
passage of the vacuum on the probe word, `tr (U₀ᴴ D_W U₀)` is the trace at the copied point pair of
`G · cellEndCutPass · G^†` on the fine host letter. -/
theorem endCut_wire_trace :
    ((fineChartRd Y)ᴴ * (Matrix.of (fun (b a : Fine.wordTy (YB) ((CBaseY) XW)) =>
        pairReadAll Y ((AWY).adjoint Y.probeRealW ≫ (InducedCategory.homMk (EndCY) : Y.probeWord ⟶ Y.probeWord) ≫
          Y.probeRealW) (cellPairPt S, b) (cellPairPt S, a)) :
          Matrix (Fine.wordTy (YB) ((CBaseY) XW)) (Fine.wordTy (YB) ((CBaseY) XW)) ℂ) * fineChartRd Y).trace =
      ∑ g, (CRc) (fineCornerY Y ≫ (EndCY) ≫ (EDagY).adjoint (fineCornerY Y)) (T0Y, g) (T0Y, g) :=
  Y.fineChartRd_conj_wire_trace (InducedCategory.homMk (EndCY))
    (cellEndCutPass_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos)

set_option maxHeartbeats 200000

end RNatCell

end SymPlGH.Evaluation.Odd.Record
