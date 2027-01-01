module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZPositionMap
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutSelfPass
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The second position map at the end cut (Lemma 15.17, reading the diagonal)

Lemma 15.17 (reading the diagonal at the common reference: the
inclusion of the coefficient unit at the other position).

The position map with the host unit in the first factor and the centre in the second, cut by the end cut of the
comparison code (`jzCutPosHomR`, `jzCutPosR`): natural for the passages of the centre and the cut comparison code
(`jzCutPosHomR_natural`), actual (`jzCutPosHomR_actual`), absorbed by the unit of the centre on the left and by the
cut on the right (`jzCutPosHomR_absorb_left`, `jzCutPosHomR_absorb_right`), so its reading passes the kept carriers
(`jzCutPosR_passWc`).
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

open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.EActY Notation.HostY Notation.VacY Notation.etaY
  Notation.CoY

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)

/-- The second position map at the end cut, as a map of read words. -/
def jzCutPosHomR : Detectors.Alpha.aread (AlphY).obj (HostY).obj ⟶ Detectors.Alpha.aread (AlphY).obj Y.jWord :=
  (zWordCode Y).eOf.hom ≫ (λ_ _).inv ≫ (etaY ⊗ₘ ((VacY true).ι ⊗ₘ (VacY false).ι)) ≫ (Y.jCutCode Dm n h).e.hom

/-- The second position map is natural for the passages of the centre letters. -/
theorem jzCutPosHomR_natural (hE : Y.JCutWireNat Dm) (b : Bool) :
    ObjNatural ((centreLetterPasses Y).pass b) ((Y.jCutLetterPasses Dm n h hE).pass b) (Y.jzCutPosHomR Dm n h) :=
  ObjNatural.comp (p := (centreLetterPasses Y).pass b) (q := (centreLetterPasses Y).pass b) (Y.centrePass_natE b)
    ((ObjNatural.leftUnitor_inv _).comp
    ((ObjNatural.tensor
      (cellJHostUnit_objNatural Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
        (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
        (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
        (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
        Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw b) (Y.hostIncl_natural b)).comp
      (Y.jCutLetterPass_natE Dm n h hE b)))

/-- The second position map is actual. -/
theorem jzCutPosHomR_actual : Y.jzCutPosHomR Dm n h ∈ (EActY).actual := by
  have hlu := ActualClass.leftUnitor_inv_mem (act := EActY) (Detectors.Alpha.aread (AlphY).obj (HostY).obj)
  have hι := Detectors.Alpha.actual_tensorHom (EActY) (VacY true).actual (VacY false).actual
  have hη := cellJHostUnit_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  have h1 := (EActY).comp_mem (Detectors.Alpha.actual_tensorHom (EActY) hη hι) (Y.jCutCode_e_actual Dm n h)
  have h2 := (EActY).comp_mem hlu h1
  exact (EActY).comp_mem (zWordCode Y).he h2

/-- The second position map at the end cut, from the host to the comparison word. -/
def jzCutPosR : (HostY).obj ⟶ Y.jWord := InducedCategory.homMk (Y.jzCutPosHomR Dm n h)

/-- The second position map absorbs the projection of the word code. -/
theorem jzCutPosHomR_absorb_left :
    (zWordCode Y).eOf.hom ≫ Y.jzCutPosHomR Dm n h = Y.jzCutPosHomR Dm n h :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ ((λ_ _).inv ≫ (etaY ⊗ₘ ((VacY true).ι ⊗ₘ (VacY false).ι)) ≫ (Y.jCutCode Dm n h).e.hom))
      (congrArg (fun f => f.hom) (zWordCode Y).e_idem))

/-- The second position map absorbs the projection of the comparison code. -/
theorem jzCutPosHomR_absorb_right :
    Y.jzCutPosHomR Dm n h ≫ (Y.jCutCode Dm n h).e.hom = Y.jzCutPosHomR Dm n h := by
  have hi : (Y.jCutCode Dm n h).e.hom ≫ (Y.jCutCode Dm n h).e.hom = (Y.jCutCode Dm n h).e.hom :=
    congrArg (fun f => f.hom) (Y.jCutCode Dm n h).e_idem
  unfold jzCutPosHomR
  simp only [Category.assoc]
  exact congrArg (fun k => (zWordCode Y).eOf.hom ≫ (λ_ _).inv ≫ (etaY ⊗ₘ ((VacY true).ι ⊗ₘ (VacY false).ι)) ≫ k) hi

variable (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
  (hE : Y.JCutWireNat Dm)

/-- The second position map is natural for the passages of the word code. -/
theorem jzCutPosR_passWc (m : Charged.KeptGrade period) :
    MatrixPassNatural (passWc Y (zWordCode Y) (centreLetterPasses Y) m)
      (passWc Y (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE) m)
      (codeReadR Y (zWordCode Y) (Y.jCutWordCode Dm n h hs) (Y.jzCutPosR Dm n h)) :=
  passWc_natural₂' Y (zWordCode Y) (centreLetterPasses Y) (Y.jCutWordCode Dm n h hs) (Y.jCutLetterPasses Dm n h hE) m
    (Y.jzCutPosHomR_actual Dm n h) (Y.jzCutPosHomR_absorb_left Dm n h) (Y.jzCutPosHomR_absorb_right Dm n h)
    (Y.jzCutPosHomR_natural Dm n h hE (letterOf m))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
