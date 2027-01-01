module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacRows
public import SymPlGH.Evaluation.Odd.Record.Cell.CellUnitLegPin
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyProbe
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentrePasses
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.Centre.Notation

/-!
# The vacuum-cut grade-zero loop read at the copied pin (Lemma 15.17)

See Lemma 15.17.

The loop `E_v Λ` of the probes is the centre projection of the vacuum carried by the inclusion `ι` of the vacuum letters
(`cellHostIncl_proj`: `ιᴴ ι = E_v`; `cellHostIncl_lambda_Y`: `ι Λ = Z ι`), so on the wire twins
`cellPzW = Iᴴ Z I` for the inclusion `I = vacInclW` (`cellPzW_eq`). All three maps are actual, hence diagonal in the
pins, and the centre projection `Z` is the range of the centre code (`embR_range`): read at the copied pin,
`cellPzW = vacRowIncl (centreRowE centreRowEᴴ) vacRowInclᴴ` (`cellPzW_pinRead`).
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

/-- An entry of `V C Vᴴ` as a double sum, grouped on the left. -/
theorem triple_entry' {K W : Type} [Fintype W] (V : Matrix K W ℂ) (Cm : Matrix W W ℂ) (a a' : K) :
    (V * Cm * Vᴴ) a a' = ∑ d, (∑ c, V a c * Cm c d) * star (V a' d) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- A projection followed by a map intertwined by an inclusion, conjugated. -/
theorem conj_chain_of_proj {C : Type*} [Category C] {X A H : C} (aP : X ⟶ A) (aι : A ⟶ H) (ι : H ⟶ A)
    (Lm : A ⟶ A) (Cn : H ⟶ H) (P : A ⟶ X) (E : A ⟶ A) (hp : aι ≫ ι = E) (hl : ι ≫ Lm = Cn ≫ ι) :
    aP ≫ (E ≫ Lm) ≫ P = (aP ≫ aι) ≫ Cn ≫ ι ≫ P := by
  subst hp
  simp only [Category.assoc]
  rw [← Category.assoc ι Lm P, hl, Category.assoc]

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY Notation.ιP Notation.HostY Notation.LamY Notation.EvY
  Notation.CentreNY

set_option maxHeartbeats 400000 in
/-- **The loop of the probes on the wire twins is the centre projection carried by the vacuum inclusion.** -/
theorem cellPzW_eq : cellPzW Y = (AWY).adjoint (vacInclW Y) ≫ CentreNY ≫ vacInclW Y := by
  have hp : (AWY).adjoint (ιP) ≫ (ιP) = (InducedCategory.homMk (EvY) : (probeLetters) ⟶ (probeLetters)) :=
    InducedCategory.hom_ext (cellHostIncl_proj Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm)
  have hl := cellHostIncl_lambda_Y Y
  have hsplit : (InducedCategory.homMk ((EvY) ≫ (LamY)) : (probeLetters) ⟶ (probeLetters)) =
      (InducedCategory.homMk (EvY) : (probeLetters) ⟶ (probeLetters)) ≫
        (InducedCategory.homMk (LamY) : (probeLetters) ⟶ (probeLetters)) := rfl
  have hadj := (AWY).adjoint_comp (ιP) (InducedCategory.homMk (inclTF) : (probeLetters) ⟶ (XW))
  have h := conj_chain_of_proj ((AWY).adjoint (InducedCategory.homMk (inclTF) : (probeLetters) ⟶ (XW)))
    ((AWY).adjoint (ιP)) (ιP) (InducedCategory.homMk (LamY) : (probeLetters) ⟶ (probeLetters)) CentreNY
    (InducedCategory.homMk (inclTF) : (probeLetters) ⟶ (XW)) _ hp hl
  exact (congrArg (fun E => (AWY).adjoint (InducedCategory.homMk (inclTF) : (probeLetters) ⟶ (XW)) ≫ E ≫
    (InducedCategory.homMk (inclTF) : (probeLetters) ⟶ (XW))) hsplit).trans
    (h.trans (congrArg (· ≫ CentreNY ≫ (ιP) ≫ (InducedCategory.homMk (inclTF) : (probeLetters) ⟶ (XW))) hadj.symm))

/-- The centre projection of the vacuum is actual. -/
theorem centreN_actual : (CentreNY).hom ∈ (EActY).actual :=
  cellLastCentreN_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm

set_option maxHeartbeats 400000 in
/-- **The centre projection of the vacuum read at the copied pin is the range of the centre code there.** -/
theorem centreN_pinRead (c d : Fine.wordTy (YB) ((CBaseY) (HostY).obj)) :
    pairReadAll Y CentreNY (cellPairPt S, c) (cellPairPt S, d) = (centreRowE Y * (centreRowE Y)ᴴ) c d := by
  have hCN : CentreNY = (HostY).regular.loopProj := rfl
  have er1 : (zWordCode Y).embR * (zWordCode Y).embRᴴ = rhat Y (HostY).regular.loopProj :=
    (zWordCode Y).embR_range.trans (congrArg (rhat Y) (zWordCode_e Y))
  have er := (congrFun (congrFun er1 (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm c))
    (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm d)).trans
    (congrFun (congrFun (rhat_eq_pairReadAll (HostY).regular.loopProj)
      (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm c)) (cellPairPt S, (cellKeptEquiv Y (HostY).obj).symm d))
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    Equiv.apply_symm_apply] at er
  refine (congrArg (fun f => pairReadAll Y f (cellPairPt S, c) (cellPairPt S, d)) hCN).trans (er.symm.trans ?_)
  rfl

/-- The vacuum inclusion after the centre projection, read at the copied pin. -/
theorem incl_centreN_pinRead (a d : Fine.wordTy (YB) ((CBaseY) (XW))) :
    pairReadAll Y (CentreNY ≫ vacInclW Y) (cellPairPt S, a) (cellPairPt S, d) =
      ∑ c, vacRowIncl Y a c * (centreRowE Y * (centreRowE Y)ᴴ) c d := by
  have e := pairReadAll_comp Y (centreN_actual Y) (vacProbeIncl_actual Y)
  refine (congrArg (fun M => M (cellPairPt S, a) (cellPairPt S, d)) e).trans ?_
  refine (pin_mul_apply (pairReadAll Y (vacInclW Y)) (pairReadAll Y CentreNY) (cellPairPt S)
    (fun s hs c e => pairReadAll_pinDiag Y (centreN_actual Y) hs c e) a d).trans ?_
  exact Finset.sum_congr rfl fun c _ => congrArg (vacRowIncl Y a c * ·) (centreN_pinRead Y c d)

/-- **The vacuum-cut grade-zero loop read at the copied pin**:
`cellPzW(o) = vacRowIncl (centreRowE centreRowEᴴ) vacRowInclᴴ`. -/
theorem cellPzW_pinRead (a a' : Fine.wordTy (YB) ((CBaseY) (XW))) :
    pairReadAll Y (cellPzW Y) (cellPairPt S, a) (cellPairPt S, a') =
      (vacRowIncl Y * (centreRowE Y * (centreRowE Y)ᴴ) * (vacRowIncl Y)ᴴ) a a' := by
  have hI : (vacInclW Y).hom ∈ (EActY).actual := vacProbeIncl_actual Y
  have hA : ((AWY).adjoint (vacInclW Y)).hom ∈ (EActY).actual := (EActY).adjoint_mem hI
  have hBI : (CentreNY ≫ vacInclW Y).hom ∈ (EActY).actual := (EActY).comp_mem (centreN_actual Y) hI
  have hadjR := pairReadAll_adjoint Y hI
  have e0 := congrArg (fun f : XW ⟶ XW => pairReadAll Y f (cellPairPt S, a) (cellPairPt S, a')) (cellPzW_eq Y)
  have e1 := pairReadAll_comp Y hA hBI
  refine e0.trans ?_
  refine (congrArg (fun M => M (cellPairPt S, a) (cellPairPt S, a')) e1).trans ?_
  have e4 := pin_mul_apply (pairReadAll Y (CentreNY ≫ vacInclW Y)) (pairReadAll Y ((AWY).adjoint (vacInclW Y)))
    (cellPairPt S) (fun s hs c e => pairReadAll_pinDiag Y hA hs c e) a a'
  refine e4.trans ?_
  have e5 : ∀ d, pairReadAll Y (CentreNY ≫ vacInclW Y) (cellPairPt S, a) (cellPairPt S, d) *
      pairReadAll Y ((AWY).adjoint (vacInclW Y)) (cellPairPt S, d) (cellPairPt S, a') =
      (∑ c, vacRowIncl Y a c * (centreRowE Y * (centreRowE Y)ᴴ) c d) * star (vacRowIncl Y a' d) := fun d =>
    congrArg₂ (· * ·) (incl_centreN_pinRead Y a d)
      ((congrArg (fun M => M (cellPairPt S, d) (cellPairPt S, a')) hadjR).trans (Matrix.conjTranspose_apply _ _ _))
  exact (Finset.sum_congr rfl fun d _ => e5 d).trans
    (triple_entry' (vacRowIncl Y) (centreRowE Y * (centreRowE Y)ᴴ) a a').symm

end RNatCell

end SymPlGH.Evaluation.Odd.Record
