module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZPositionMap
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutSelfPass
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The position map of the code of the centre into the comparison code on the cut range (Lemma 15.17)

Lemma 15.17 (both ends of the first letter carry one position `i` of `Z`, and the end cuts by `Z`; the two
position maps and the inclusion of the double unit from the pair of centre codes; the structural maps are
natural for the passages through `W`, `Wᵛ`).

The first position map of Lemma 15.17 at the **end cut** used by the producer of the comparison legs: the centre
projection, the inclusion of the vacua on the first host letter beside the unit of the second host letter, then the
cut range of the comparison code (`jzCutPosHom`). It keeps the end projection. It is actual (`jzCutPosHom_actual`),
absorbs the two projections (`jzCutPosHom_absorb_left`, `jzCutPosHom_absorb_right`) and is natural for the passages of
the two words through `W` and `Wᵛ` (`jzCutPosHom_natural`), so the compression of its reading intertwines the
half-passages of the code of the centre and of the comparison code on the cut range (`jzCutPos_passWc`).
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
  SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.RngY Notation.QPY

set_option hygiene false in
local notation "JRgYunused" => cJRange Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

open scoped Notation.InclY Notation.HostY Notation.CHPY Notation.VacY Notation.etaY Notation.CoY

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)

/-- **The first position map of the code of the centre into the comparison code on the cut range** (Lemma 15.17): the
centre projection, the inclusion of the vacua into the first host letter beside the unit of the second, then the cut
range. -/
def jzCutPosHom : Detectors.Alpha.aread (AlphY).obj (HostY).obj ⟶ Detectors.Alpha.aread (AlphY).obj Y.jWord :=
  (zWordCode Y).eOf.hom ≫ (ρ_ _).inv ≫ (((VacY true).ι ⊗ₘ (VacY false).ι) ⊗ₘ etaY) ≫ (Y.jCutCode Dm n h).e.hom

/-- **The position map on the cut range is natural for the passages of the two words through the letters**
(Lemma 15.17). -/
theorem jzCutPosHom_natural (hE : Y.JCutWireNat Dm) (b : Bool) :
    ObjNatural ((centreLetterPasses Y).pass b) ((Y.jCutLetterPasses Dm n h hE).pass b) (Y.jzCutPosHom Dm n h) :=
  ObjNatural.comp (p := (centreLetterPasses Y).pass b) (q := (centreLetterPasses Y).pass b) (Y.centrePass_natE b)
    ((ObjNatural.rightUnitor_inv _).comp
    ((ObjNatural.tensor (Y.hostIncl_natural b)
      (cellJHostUnit_objNatural Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
        (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
        (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
        (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
        Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw b)).comp (Y.jCutLetterPass_natE Dm n h hE b)))

/-- **The position map on the cut range is actual.** -/
theorem jzCutPosHom_actual : Y.jzCutPosHom Dm n h ∈ (EActY).actual := by
  have hρ := ActualClass.rightUnitor_inv_mem (act := EActY) (Detectors.Alpha.aread (AlphY).obj (HostY).obj)
  have hι := Detectors.Alpha.actual_tensorHom (EActY) (VacY true).actual (VacY false).actual
  have hη := cellJHostUnit_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  have h1 := (EActY).comp_mem (Detectors.Alpha.actual_tensorHom (EActY) hι hη) (Y.jCutCode_e_actual Dm n h)
  have h2 := (EActY).comp_mem hρ h1
  exact (EActY).comp_mem (zWordCode Y).he h2

/-- **The position map on the cut range as a map of words.** -/
def jzCutPos : (HostY).obj ⟶ Y.jWord := InducedCategory.homMk (Y.jzCutPosHom Dm n h)

/-- The position map on the cut range absorbs the centre projection before it. -/
theorem jzCutPosHom_absorb_left :
    (zWordCode Y).eOf.hom ≫ Y.jzCutPosHom Dm n h = Y.jzCutPosHom Dm n h :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ ((ρ_ _).inv ≫ (((VacY true).ι ⊗ₘ (VacY false).ι) ⊗ₘ etaY) ≫ (Y.jCutCode Dm n h).e.hom))
      (congrArg (fun f => f.hom) (zWordCode Y).e_idem))

/-- The position map on the cut range absorbs the cut range after it. -/
theorem jzCutPosHom_absorb_right :
    Y.jzCutPosHom Dm n h ≫ (Y.jCutCode Dm n h).e.hom = Y.jzCutPosHom Dm n h := by
  have hi : (Y.jCutCode Dm n h).e.hom ≫ (Y.jCutCode Dm n h).e.hom = (Y.jCutCode Dm n h).e.hom :=
    congrArg (fun f => f.hom) (Y.jCutCode Dm n h).e_idem
  unfold jzCutPosHom
  simp only [Category.assoc]
  exact congrArg (fun k => (zWordCode Y).eOf.hom ≫ (ρ_ _).inv ≫ (((VacY true).ι ⊗ₘ (VacY false).ι) ⊗ₘ etaY) ≫ k) hi

variable (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
  (hE : Y.JCutWireNat Dm)

/-- **The position map on the cut range intertwines the half-passages of the code of the centre and of the
comparison code on the cut range** (Lemma 15.17). -/
theorem jzCutPos_passWc (m : Charged.KeptGrade period) :
    MatrixPassNatural (passWc Y (zWordCode Y) (centreLetterPasses Y) m)
      (passWc Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE) m)
      (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPos Dm n h)) :=
  passWc_natural₂' Y (zWordCode Y) (centreLetterPasses Y) (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE) m
    (Y.jzCutPosHom_actual Dm n h) (Y.jzCutPosHom_absorb_left Dm n h) (Y.jzCutPosHom_absorb_right Dm n h)
    (Y.jzCutPosHom_natural Dm n h hE (letterOf m))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
