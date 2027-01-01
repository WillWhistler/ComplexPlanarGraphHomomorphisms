module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairRead
public import SymPlGH.Evaluation.Odd.Chains.PairMidPtRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The reading at the pairs of outer points of the cell as a reading at the points of a reference (Lemma 15.17)

Lemma 15.17 (the reading at a pair of outer points; the base change), Lemma 13.19 (the
tensor rules, successive tensorators).

At the cell of a support pair (`RNatCell`), the reading of the actual maps of words over the alphabet of the cell at
the pairs of outer points (`pairReadAll`) is a reading at the points of the one-slot algebra (`RNatCell.cellPtRead`):
block-diagonal in the point (`pairReadAll_left`), with the right and left tensor rules for whiskerings by words of the
letters `W`, `Wᵛ` (the left one through the passage of the pair past the base word, `cellPairPassMat`) and the
associators of such words as regroupings of coordinates. The fields are the entrywise forms
`pairReadAll_diag`, `pairReadAll_whiskerRight_apply`, `pairReadAll_whiskerLeft_apply`,
`pairReadAll_associator_hom_apply`, `pairReadAll_associator_inv_apply`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker


namespace RNatCell

open SymPlGH.OrderedCoordinateMatrix

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PBY Notation.LObjY Notation.EActY Notation.EDagY Notation.CBaseY Notation.CRY
  Notation.CRc Notation.ExtCY_2 Notation.RngY Notation.AlphY Notation.BWY Notation.WAY

/-- **The reading at the pairs of outer points is block-diagonal in the point.** -/
theorem pairReadAll_diag {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual)
    (u : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) W)) (w : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) U))
    (h : u.1 ≠ w.1) : pairReadAll Y g u w = 0 := by
  have hD : ∀ Z : Type, ∀ [Fintype Z] [DecidableEq Z],
      (leftMulR (copyReg (oneSlotPt S)) (Pi.single w.1 1) ⊗ₖ (1 : Matrix Z Z ℂ)) =
        Matrix.diagonal (fun p : oneSlotPt S × Z => if p.1 = w.1 then 1 else 0) := by
    intro Z _ _
    ext ⟨a, x⟩ ⟨b, y⟩
    by_cases hab : a = b <;> by_cases hxy : x = y <;>
      simp [leftMulR_copyReg, Matrix.diagonal_apply, Matrix.one_apply, Pi.single_apply, hab, hxy]
  have e := pairReadAll_left Y hg w.1
  rw [hD, hD] at e
  have e' := congrFun (congrFun e u) w
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, ite_true, mul_one, h, ite_false, zero_mul] at e'
  exact e'

/-- The pair reading of a right whiskering. -/
theorem pairReadAll_whiskerRight_apply {U V : Detectors.Alpha.AWords (LObjY)} {f : U ⟶ V}
    (hf : f.hom ∈ (EActY).actual) {Z : Detectors.Alpha.AWords (LObjY)} (hZ : cellWireWords Y Z)
    (u : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (V ⊗ Z)))
    (w : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (U ⊗ Z))) :
    pairReadAll Y (f ▷ Z) u w = pairReadAll Y f (u.1, (cellAppendEquiv Y V Z u.2).1)
      (w.1, (cellAppendEquiv Y U Z w.2).1) *
        (if (cellAppendEquiv Y V Z u.2).2 = (cellAppendEquiv Y U Z w.2).2 then 1 else 0) := by
  rw [pairReadAll_whiskerRight Y hf hZ]
  simp only [Matrix.submatrix_apply, Prod.map_apply, id, Fine.rtensorMat, Matrix.of_apply, Matrix.one_apply]
  rfl

/-- The pair reading of a left whiskering by a wire word. -/
theorem pairReadAll_whiskerLeft_apply {Z : Detectors.Alpha.AWords (LObjY)} (hZ : cellWireWords Y Z)
    {U V : Detectors.Alpha.AWords (LObjY)} {f : U ⟶ V} (hf : f.hom ∈ (EActY).actual)
    (u : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (Z ⊗ V)))
    (w : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (Z ⊗ U))) :
    pairReadAll Y (Z ◁ f) u w = ∑ z, ∑ s, ∑ s', star (cellPairPassMat Y Z (z, s) (u.1, (cellAppendEquiv Y Z V u.2).1)) *
      pairReadAll Y f (s, (cellAppendEquiv Y Z V u.2).2) (s', (cellAppendEquiv Y Z U w.2).2) *
        cellPairPassMat Y Z (z, s') (w.1, (cellAppendEquiv Y Z U w.2).1) := by
  obtain ⟨u₁, u₂⟩ := u
  obtain ⟨w₁, w₂⟩ := w
  rw [pairReadAll_whiskerLeft Y hZ hf, Matrix.submatrix_apply, Prod.map_apply, Prod.map_apply, id, id]
  obtain ⟨z', y'⟩ := cellAppendEquiv Y Z V u₂
  obtain ⟨z, y⟩ := cellAppendEquiv Y Z U w₂
  rw [Fine.ltensorMat_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The pair reading of the associator of wire words. -/
theorem pairReadAll_associator_hom_apply {U V W : Detectors.Alpha.AWords (LObjY)} (hU : cellWireWords Y U)
    (hV : cellWireWords Y V) (hW : cellWireWords Y W)
    (u : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (U ⊗ (V ⊗ W))))
    (w : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) ((U ⊗ V) ⊗ W))) :
    pairReadAll Y (α_ U V W).hom u w =
      if u.1 = w.1 ∧
        (cellAppendEquiv Y U (V ⊗ W) u.2).1 = (cellAppendEquiv Y U V (cellAppendEquiv Y (U ⊗ V) W w.2).1).1 ∧
        (cellAppendEquiv Y V W (cellAppendEquiv Y U (V ⊗ W) u.2).2).1 =
          (cellAppendEquiv Y U V (cellAppendEquiv Y (U ⊗ V) W w.2).1).2 ∧
        (cellAppendEquiv Y V W (cellAppendEquiv Y U (V ⊗ W) u.2).2).2 = (cellAppendEquiv Y (U ⊗ V) W w.2).2
      then 1 else 0 := by
  obtain ⟨u₁, u₂⟩ := u
  obtain ⟨w₁, w₂⟩ := w
  have h := congrFun (congrFun (pairReadAll_associator_hom Y hU hV hW) (u₁, u₂)) (w₁, w₂)
  refine h.trans ?_
  simp only [Matrix.submatrix_apply, Prod.map_apply, id, Matrix.one_apply, Prod.mk.injEq, Prod.ext_iff]

/-- The pair reading of the inverse associator of wire words. -/
theorem pairReadAll_associator_inv_apply {U V W : Detectors.Alpha.AWords (LObjY)} (hU : cellWireWords Y U)
    (hV : cellWireWords Y V) (hW : cellWireWords Y W)
    (u : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) ((U ⊗ V) ⊗ W)))
    (w : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (U ⊗ (V ⊗ W)))) :
    pairReadAll Y (α_ U V W).inv u w =
      if u.1 = w.1 ∧
        (cellAppendEquiv Y U V (cellAppendEquiv Y (U ⊗ V) W u.2).1).1 = (cellAppendEquiv Y U (V ⊗ W) w.2).1 ∧
        (cellAppendEquiv Y U V (cellAppendEquiv Y (U ⊗ V) W u.2).1).2 =
          (cellAppendEquiv Y V W (cellAppendEquiv Y U (V ⊗ W) w.2).2).1 ∧
        (cellAppendEquiv Y (U ⊗ V) W u.2).2 = (cellAppendEquiv Y V W (cellAppendEquiv Y U (V ⊗ W) w.2).2).2
      then 1 else 0 := by
  obtain ⟨u₁, u₂⟩ := u
  obtain ⟨w₁, w₂⟩ := w
  have h := congrFun (congrFun (pairReadAll_associator_inv Y hU hV hW) (u₁, u₂)) (w₁, w₂)
  refine h.trans ?_
  simp only [Matrix.submatrix_apply, Prod.map_apply, id, Matrix.one_apply, Prod.mk.injEq, Prod.ext_iff]

/-- **The reading at the pairs of outer points of the cell as a reading at the points of a reference** (Lemma 15.17). -/
def cellPtRead : PtRead (Detectors.Alpha.AWords (LObjY)) where
  Pt := oneSlotPt S
  ι X := Fine.wordTy (YB) ((CBaseY) X)
  tens X Z := cellAppendEquiv Y X Z
  wire := cellWireWords Y
  act g := g.hom ∈ (EActY).actual
  rd g := pairReadAll Y g
  pass X := cellPairPassMat Y X
  act_comp hf hg := (EActY).comp_mem hf hg
  act_whiskerLeft _ hf := (EActY).whiskerLeft_mem _ hf
  act_whiskerRight _ hf := (EActY).whiskerRight_mem _ hf
  act_assoc_hom _ _ _ := (EActY).associator_mem _ _ _
  act_assoc_inv _ _ _ := ChainData.associator_inv_actual (act := EActY) _ _ _
  rd_comp hf hg := pairReadAll_comp Y hf hg
  rd_diag hf u w h := pairReadAll_diag Y hf u w h
  rd_whiskerRight hZ hf u w := pairReadAll_whiskerRight_apply Y hf hZ u w
  rd_whiskerLeft hZ hf u w := pairReadAll_whiskerLeft_apply Y hZ hf u w
  rd_assoc_hom hX hY hZ u w := pairReadAll_associator_hom_apply Y hX hY hZ u w
  rd_assoc_inv hX hY hZ u w := pairReadAll_associator_inv_apply Y hX hY hZ u w
  wire_tensor hX hY := ⟨hX, hY⟩

end RNatCell

end SymPlGH.Evaluation.Odd.Record
