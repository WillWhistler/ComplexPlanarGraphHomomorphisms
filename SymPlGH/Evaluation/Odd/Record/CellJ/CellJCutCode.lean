module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCutOf
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The comparison code of a cell on the cut range (Lemma 15.17)

Lemma 15.17 (the range `J` with the end cuts by `Z`), Lemma 15.17.

At a cell, for an end-cut map `Dm` of the host letter (Lemma 15.17), the laws of the comparison
code on the cut range (`JCutCodeLaws`: `CellJCutLawsOf` and the actuality of the cut range):

* `jCutFrob`, `jCutCode`: **the comparison code on the cut range as a range Frobenius algebra** on the word of two host
  letters;
* `jCutMul₀`, `jCutUnit₀` (with `jCutMul₀_hom`, `jCutUnit₀_hom`): the product between the cut ranges and the unit
  `ι ⊗ ι` before scaling, with the scale `jScale n` of `jWordCode`;
* `jCutWordCode`, `jCutSortCode`: **the comparison code on the cut range as a code of the cell**, on the word `jWord`
  with the passages `Pw` and the letter data `Hd` as for `jSortCode`.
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

open scoped Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.AWY Notation.JVacY Notation.JCabY
  Notation.JMulY Notation.JRgY SymPlGH.Evaluation.Odd.Record.Notation.dBY Notation.HY
  SymPlGH.Evaluation.Odd.Record.Notation.CoY_cellJ Notation.JCRY Notation.RawCY Notation.EvY

/-- **The laws of the comparison code of the cell on the cut range** (Lemma 15.17): a positive number `n` of grades,
the laws of the range algebra with Gram `n J` and the Frobenius identity (`CellJCutLawsOf`), the cut range actual
(Lemma 15.17: one actual orthogonal projection by faithful descent), and the end cut fixing the vacuum
(`E_v D = E_v`). -/
def JCutCodeLaws (Dm : (CoY) ⟶ (CoY)) (n : ℕ) : Prop :=
  0 < n ∧ CellJCutLawsOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos Dm n ∧
    (JCRY Dm) ∈ (EActY).actual ∧
    (EvY) ≫ Dm = (EvY)

variable {Y} in
/-- The number `n` in the laws of the comparison code on the cut range is positive. -/
theorem JCutCodeLaws.n_pos {Dm : (CoY) ⟶ (CoY)} {n : ℕ} (h : Y.JCutCodeLaws Dm n) : 0 < n := h.1

/-- **The comparison code of the cell on the cut range as a range Frobenius algebra on two host letters**
(Lemma 15.17). -/
def jCutFrob (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n) : RangeFrobenius (EDagY) (HY) :=
  cellJCutRangeFrobOf Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos Dm n
    h.1 h.2.1

/-- **The comparison code of the cell on the cut range on the word of two host letters** (Lemma 15.17). -/
def jCutCode (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n) : RangeFrobenius (AWY) Y.jWord :=
  RangeFrobenius.toAWords Y.jWord (Y.jCutFrob Dm n h)

/-- The product of the comparison code on the cut range before scaling. -/
def jCutMul₀ (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n) : Y.jWord ⊗ Y.jWord ⟶ Y.jWord :=
  (Y.jScale n)⁻¹ • (Y.jCutCode Dm n h).mul

/-- The unit of the comparison code on the cut range before scaling: `ι ⊗ ι` with `ι = η`. -/
def jCutUnit₀ (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n) :
    𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Y.jWord :=
  Y.jScale n • (Y.jCutCode Dm n h).unit

/-- The multiplication of the comparison code on the cut range is the scaled base multiplication. -/
theorem jCutCode_mul (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n) :
    (Y.jCutCode Dm n h).mul = Y.jScale n • Y.jCutMul₀ Dm n h :=
  (smul_inv_smul₀ (Y.jScale_ne h.n_pos) _).symm

/-- The unit of the comparison code on the cut range is the inversely scaled base unit. -/
theorem jCutCode_unit (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n) :
    (Y.jCutCode Dm n h).unit = (Y.jScale n)⁻¹ • Y.jCutUnit₀ Dm n h :=
  (inv_smul_smul₀ (Y.jScale_ne h.n_pos) _).symm

set_option maxRecDepth 8000 in
/-- **The product on the cut range before scaling is the product between the cut ranges.** -/
theorem jCutMul₀_hom (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n) :
    (Y.jCutMul₀ Dm n h).hom = (RawCY Dm) := by
  have e := Fine.inv_smul_smul_smul (((Real.sqrt n : ℝ) : ℂ))⁻¹ (((dBY : ℝ) : ℂ) * cellJk Y.M Y.d ^ 2)
    (RawCY Dm) (Y.jScale_ne h.n_pos)
  exact e

open scoped Notation.ExtCY_2 Notation.etaY

/-- **The unit on the cut range before scaling is `ι ⊗ ι`**, `ι = η` the unit of the host. -/
theorem jCutUnit₀_hom (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n) :
    (Y.jCutUnit₀ Dm n h).hom = (λ_ (𝟙_ _)).inv ≫ ((etaY) ⊗ₘ (etaY)) := by
  have e := Fine.smul_smul_smul_of_mul_eq_one ((λ_ (𝟙_ _)).inv ≫ ((etaY) ⊗ₘ (etaY)))
    (RangeFrobenius.sqrtScale_ne h.n_pos) (cellJScale_mul Y.M Y.xfer Y.O (corner_one Y.O.res)
      (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
      (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
      (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep
      Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer)
  exact e

/-- **The cut range is actual** (a field of the laws). -/
theorem jCutCode_e_actual (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n) :
    (Y.jCutCode Dm n h).e.hom ∈ (EActY).actual :=
  h.2.2.1

/-- **The product on the cut range before scaling is actual.** -/
theorem jCutMul₀_actual (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n) :
    (Y.jCutMul₀ Dm n h).hom ∈ (EActY).actual := by
  rw [Y.jCutMul₀_hom Dm n h]
  have hR := h.2.2.1
  exact (EActY).comp_mem (Detectors.Alpha.actual_tensorHom (EActY) hR hR) ((EActY).comp_mem
    (cJMulRaw_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos) hR)

/-- **The unit on the cut range before scaling is actual.** -/
theorem jCutUnit₀_actual (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n) :
    (Y.jCutUnit₀ Dm n h).hom ∈ (EActY).actual := by
  rw [Y.jCutUnit₀_hom Dm n h]
  have hu := cellJHostUnit_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  exact (EActY).comp_mem (ActualClass.leftUnitor_inv_mem (act := EActY) _)
    (Detectors.Alpha.actual_tensorHom (EActY) hu hu)

/-- **The comparison code on the cut range as a code on the word of two host letters** (Lemma 15.17):
the cut range with the product between the cut ranges and the unit `ι ⊗ ι` before scaling, with the scale of
`jWordCode`. -/
def jCutWordCode (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
    (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n) :
    CellWordCode Y Y.jWord (Y.jCutCode Dm n h).e (Y.jCutMul₀ Dm n h) (Y.jCutUnit₀ Dm n h) :=
  CellWordCode.ofRangeFrobenius Y (Y.jCutCode Dm n h) (Y.jCutCode_mul Dm n h) (Y.jCutCode_unit Dm n h)
    (Y.jScale_mul_inv h.n_pos) (Y.jCutCode_e_actual Dm n h) (Y.jCutMul₀_actual Dm n h) (Y.jCutUnit₀_actual Dm n h) hs
    (hs.elim fun t ht => ⟨t⁻¹, inv_ne_zero ht.1, by rw [map_inv₀, ht.2]⟩)

/-- **The comparison code on the cut range as a code of the cell** (Lemma 15.17): on the word of two
host letters, with the passages of the word through `W` and `Wᵛ` and the data of the code at its opened word. -/
def jCutSortCode (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)
    (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
    (Pw : LetterPasses (AlphY) Y.jWord (Y.jCutCode Dm n h).e.hom (Y.jCutCode Dm n h).e.hom (Y.jCutMul₀ Dm n h).hom
      (Y.jCutUnit₀ Dm n h).hom)
    (Hd : CellLetterData Y (Y.jCutWordCode Dm n h hs) Pw) : CellSortCode Y where
  U := Y.jWord
  e := (Y.jCutCode Dm n h).e
  mu := Y.jCutMul₀ Dm n h
  u := Y.jCutUnit₀ Dm n h
  K := Y.jCutWordCode Dm n h hs
  Pi := (Y.jCutCode Dm n h).e.hom
  Pw := Pw
  Hd := Hd

end RNatCell

end SymPlGH.Evaluation.Odd.Record
