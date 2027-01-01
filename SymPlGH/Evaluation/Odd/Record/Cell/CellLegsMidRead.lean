module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsSliceRHS
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinLegsUnitor
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The reading of a pair of legs as the action in the middle (Lemma 15.17)

Lemma 15.17.

The action in the middle of a right leg `r` and a left leg `l` is the tensor product of the legs after the
reassociation of the middle (`Chains.midTensor_eq_assoc_tensorHom`), so at the cell the reading of the action in the
middle is the reading of `r ⊗ l` after the readings of the two associators (`RNatCell.pairReadAll_midTensor_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

universe v u

/-- **The action in the middle is the tensor product of the legs after the reassociation of the middle.** -/
theorem midTensor_eq_assoc_tensorHom {C : Type u} [Category.{v} C] [MonoidalCategory C] {Wd X₁ X₂ W : C}
    (r : Wd ⊗ X₁ ⟶ Wd) (l : X₂ ⊗ W ⟶ W) :
    midTensor r l = ((α_ Wd X₁ X₂).inv ▷ W) ≫ (α_ (Wd ⊗ X₁) X₂ W).hom ≫ (r ⊗ₘ l) := by
  unfold midTensor
  rw [MonoidalCategory.tensorHom_def, ← MonoidalCategory.associator_naturality_left_assoc]

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Record

/-- The unit column of a reassociation, read through three splits. -/
theorem ite_assoc_split {Pp T U V A X₁ X₂ Bb : Type} [DecidableEq Pp] [DecidableEq T] [DecidableEq A]
    [DecidableEq X₁] [DecidableEq X₂] [DecidableEq Bb] (e₃ : T ≃ U × Bb) (e₂ : U ≃ V × X₂) (e₁ : V ≃ A × X₁)
    (q : Pp × T) (p' : Pp) (a : A) (x₁ : X₁) (x₂ : X₂) (b : Bb) :
    ((if (q.1, (e₁ (e₂ (e₃ q.2).1).1).1, (e₁ (e₂ (e₃ q.2).1).1).2, (e₂ (e₃ q.2).1).2) = (p', a, x₁, x₂) then (1 : ℂ)
      else 0) * if (e₃ q.2).2 = b then 1 else 0) =
      if q = (p', e₃.symm (e₂.symm (e₁.symm (a, x₁), x₂), b)) then 1 else 0 := by
  rcases q with ⟨q₁, q₂⟩
  have key : (q₁, q₂) = (p', e₃.symm (e₂.symm (e₁.symm (a, x₁), x₂), b)) ↔
      ((q₁, (e₁ (e₂ (e₃ q₂).1).1).1, (e₁ (e₂ (e₃ q₂).1).1).2, (e₂ (e₃ q₂).1).2) = (p', a, x₁, x₂) ∧
        (e₃ q₂).2 = b) := by
    constructor
    · rintro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp
    · rintro ⟨h1, h2⟩
      simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, ha, hx₁, hx₂⟩ := h1
      refine Prod.ext rfl ?_
      simp only
      rw [Equiv.eq_symm_apply]
      refine Prod.ext ?_ h2
      rw [Equiv.eq_symm_apply]
      refine Prod.ext ?_ hx₂
      rw [Equiv.eq_symm_apply]
      exact Prod.ext ha hx₁
  by_cases h : (q₁, q₂) = (p', e₃.symm (e₂.symm (e₁.symm (a, x₁), x₂), b))
  · obtain ⟨h1, h2⟩ := key.1 h
    simp only [h1, h2, h, ite_true, mul_one]
  · have hn := mt key.2 h
    simp only [h, ite_false]
    by_cases h1 : (q₁, (e₁ (e₂ (e₃ q₂).1).1).1, (e₁ (e₂ (e₃ q₂).1).1).2, (e₂ (e₃ q₂).1).2) = (p', a, x₁, x₂)
    · have h2 : ¬ (e₃ q₂).2 = b := fun h2 => hn ⟨h1, h2⟩
      simp only [h2, ite_false, mul_zero]
    · simp only [h1, ite_false, zero_mul]

/-- The unit row of a reassociation, read through two splits. -/
theorem ite_assoc_split₂ {Pp T U V' X₂ Bb : Type} [DecidableEq Pp] [DecidableEq T] [DecidableEq U] [DecidableEq X₂]
    [DecidableEq Bb] (eA : T ≃ U × V') (eB : V' ≃ X₂ × Bb) (q : Pp × T) (p' : Pp) (u : U) (x₂ : X₂) (b : Bb) :
    (if (q.1, (eA q.2).1, eB (eA q.2).2) = (p', u, x₂, b) then (1 : ℂ) else 0) =
      if q = (p', eA.symm (u, eB.symm (x₂, b))) then 1 else 0 := by
  rcases q with ⟨q₁, q₂⟩
  have key : (q₁, q₂) = (p', eA.symm (u, eB.symm (x₂, b))) ↔ (q₁, (eA q₂).1, eB (eA q₂).2) = (p', u, x₂, b) := by
    constructor
    · rintro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp
    · rintro h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, hu, hx⟩ := h
      refine Prod.ext rfl ?_
      simp only
      rw [Equiv.eq_symm_apply]
      refine Prod.ext hu ?_
      rw [Equiv.eq_symm_apply]
      exact hx
  by_cases h : (q₁, q₂) = (p', eA.symm (u, eB.symm (x₂, b)))
  · simp only [key.1 h, h, ite_true]
  · simp only [mt key.2 h, h, ite_false]

/-- The entry of a product with two matrices whose columns are unit columns. -/
theorem mul_mul_apply_of_unitCols {Rr C D E : Type} [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]
    (M : Matrix Rr C ℂ) (A : Matrix C D ℂ) (B : Matrix D E ℂ) (x : Rr) (c : C) (d : D) (z : E)
    (hB : ∀ q, B q z = if q = d then 1 else 0) (hA : ∀ q, A q d = if q = c then 1 else 0) :
    (M * A * B) x z = M x c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single d (fun q _ hq => by rw [hB q]; simp [hq])
    (fun hn => absurd (Finset.mem_univ _) hn), hB d, Matrix.mul_apply,
    Finset.sum_eq_single c (fun q _ hq => by rw [hA q]; simp [hq]) (fun hn => absurd (Finset.mem_univ _) hn), hA c]
  simp


open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.YB Notation.CBaseY

/-- The right leg of an actual chart moved to `d` is actual. -/
theorem cellLegRW_actual' {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) : (Y.cellLegRW χ).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).whiskerRight_mem _
    ((EActY).rightUnitor_mem (Detectors.Alpha.aread (LObjY) (cellWv Y))))
    ((EActY).comp_mem (cellLegR_actual Y hχ)
      (ActualClass.rightUnitor_inv_mem (act := EActY) (Detectors.Alpha.aread (LObjY) (cellWv Y))))

/-- The left leg of an actual chart moved to `dᵛ` is actual. -/
theorem cellLegLW_actual' {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) : (Y.cellLegLW χ).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).whiskerLeft_mem _
    ((EActY).rightUnitor_mem (Detectors.Alpha.aread (LObjY) (cellW Y))))
    ((EActY).comp_mem (cellLegL_actual Y hχ)
      (ActualClass.rightUnitor_inv_mem (act := EActY) (Detectors.Alpha.aread (LObjY) (cellW Y))))

/-- **The reading of the action in the middle of two legs is the reading of their tensor product after the readings
of the reassociation of the middle** (Lemma 15.17). -/
theorem pairReadAll_midTensor_eq {Wd X₁ X₂ W : Detectors.Alpha.AWords (LObjY)} {r : Wd ⊗ X₁ ⟶ Wd}
    {l : X₂ ⊗ W ⟶ W} (hr : r.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual) :
    pairReadAll Y (Chains.midTensor r l) =
      pairReadAll Y (r ⊗ₘ l) * pairReadAll Y (α_ (Wd ⊗ X₁) X₂ W).hom *
        pairReadAll Y ((α_ Wd X₁ X₂).inv ▷ W) := by
  have h1 : ((α_ Wd X₁ X₂).inv ▷ W).hom ∈ (EActY).actual :=
    (EActY).whiskerRight_mem _ (ChainData.associator_inv_actual (act := EActY) _ _ _)
  have h2 : (α_ (Wd ⊗ X₁) X₂ W).hom.hom ∈ (EActY).actual := (EActY).associator_mem _ _ _
  have h3 : (r ⊗ₘ l).hom ∈ (EActY).actual := actual_tensorHom_cell Y hr hl
  have e := Chains.midTensor_eq_assoc_tensorHom r l
  have c1 := pairReadAll_comp Y h1 ((EActY).comp_mem h2 h3)
  have c2 := pairReadAll_comp Y h2 h3
  have c3 := (congrArg (pairReadAll Y) e).trans (c1.trans (congrArg (fun M => M *
    pairReadAll Y ((α_ Wd X₁ X₂).inv ▷ W)) c2))
  exact c3

/-- **The reading of two legs at the reassociated coordinates is the reading of their action in the middle**
(Lemma 15.17): on words of the letters `W`, `Wᵛ`. -/
theorem pairReadAll_tensorHom_mid_apply {Wd X₁ X₂ W : Detectors.Alpha.AWords (LObjY)} (hWd : cellWireWords Y Wd)
    (h₁ : cellWireWords Y X₁) (h₂ : cellWireWords Y X₂) (hW : cellWireWords Y W) {r : Wd ⊗ X₁ ⟶ Wd}
    {l : X₂ ⊗ W ⟶ W} (hr : r.hom ∈ (EActY).actual) (hl : l.hom ∈ (EActY).actual)
    (p p' : oneSlotPt S) (u : Fine.wordTy (YB) ((CBaseY) (Wd ⊗ W))) (a : Fine.wordTy (YB) ((CBaseY) Wd))
    (x₁ : Fine.wordTy (YB) ((CBaseY) X₁)) (x₂ : Fine.wordTy (YB) ((CBaseY) X₂)) (b : Fine.wordTy (YB) ((CBaseY) W)) :
    pairReadAll Y (r ⊗ₘ l) (p, u) (p', (cellAppendEquiv Y (Wd ⊗ X₁) (X₂ ⊗ W)).symm
        ((cellAppendEquiv Y Wd X₁).symm (a, x₁), (cellAppendEquiv Y X₂ W).symm (x₂, b))) =
      pairReadAll Y (Chains.midTensor r l) (p, u) (p', (cellAppendEquiv Y (Wd ⊗ (X₁ ⊗ X₂)) W).symm
        ((cellAppendEquiv Y Wd (X₁ ⊗ X₂)).symm (a, (cellAppendEquiv Y X₁ X₂).symm (x₁, x₂)), b)) := by
  have h12 : cellWireWords Y (Wd ⊗ X₁) := (cellPtRead Y).wire_tensor hWd h₁
  have e1 := pairReadAll_midTensor_eq Y hr hl
  have h0 : (α_ Wd X₁ X₂).inv.hom ∈ (EActY).actual := ChainData.associator_inv_actual (act := EActY) _ _ _
  have e2 := pairReadAll_whiskerRight Y h0 hW
  have e3 := pairReadAll_associator_inv Y hWd h₁ h₂
  have e4 := pairReadAll_associator_hom Y h12 h₂ hW
  have k := congrFun (congrFun e1 (p, u)) (p', (cellAppendEquiv Y (Wd ⊗ (X₁ ⊗ X₂)) W).symm
    ((cellAppendEquiv Y Wd (X₁ ⊗ X₂)).symm (a, (cellAppendEquiv Y X₁ X₂).symm (x₁, x₂)), b))
  refine Eq.trans ?_ k.symm
  refine (mul_mul_apply_of_unitCols _ _ _ _ _ (p', (cellAppendEquiv Y ((Wd ⊗ X₁) ⊗ X₂) W).symm
    ((cellAppendEquiv Y (Wd ⊗ X₁) X₂).symm ((cellAppendEquiv Y Wd X₁).symm (a, x₁), x₂), b)) _ ?_ ?_).symm
  · intro q
    have hq := congrFun (congrFun e2 q) (p', (cellAppendEquiv Y (Wd ⊗ (X₁ ⊗ X₂)) W).symm
      ((cellAppendEquiv Y Wd (X₁ ⊗ X₂)).symm (a, (cellAppendEquiv Y X₁ X₂).symm (x₁, x₂)), b))
    refine hq.trans ?_
    simp only [Matrix.submatrix_apply, Fine.rtensorMat, Matrix.of_apply, Prod.map_apply, id_eq,
      Equiv.apply_symm_apply]
    simp only [e3]
    simp only [Matrix.submatrix_apply, Matrix.one_apply, Prod.map_apply, id_eq, Equiv.apply_symm_apply]
    exact ite_assoc_split _ _ _ q p' a x₁ x₂ b
  · intro q
    have hq := congrFun (congrFun e4 q) (p', (cellAppendEquiv Y ((Wd ⊗ X₁) ⊗ X₂) W).symm
      ((cellAppendEquiv Y (Wd ⊗ X₁) X₂).symm ((cellAppendEquiv Y Wd X₁).symm (a, x₁), x₂), b))
    refine hq.trans ?_
    simp only [Matrix.submatrix_apply, Matrix.one_apply, Prod.map_apply, id_eq, Equiv.apply_symm_apply]
    exact ite_assoc_split₂ _ _ q p' _ x₂ b

/-- **The pinned reading of the moved legs of a chart at the reassociated coordinates is the reading of the action in
the middle of the legs** (Lemma 15.17). -/
theorem pairReadAll_legsW_tensor_apply {H : Detectors.Alpha.AWords (LObjY)} (χ : H ⟶ cellW Y ⊗ cellWv Y)
    (hH : cellWireWords Y H) (hχ : χ.hom ∈ (EActY).actual) (p p' : oneSlotPt S)
    (u : Fine.wordTy (YB) ((CBaseY) (RNatCell.wireListWord Y [true] ⊗ RNatCell.wireListWord Y [false])))
    (a : Fine.wordTy (YB) ((CBaseY) (RNatCell.wireListWord Y [true]))) (h₁ h₂ : Fine.wordTy (YB) ((CBaseY) H))
    (b : Fine.wordTy (YB) ((CBaseY) (RNatCell.wireListWord Y [false]))) :
    pairReadAll Y (Y.cellLegRW χ ⊗ₘ Y.cellLegLW χ) (p, u) (p', (cellAppendEquiv Y
        (RNatCell.wireListWord Y [true] ⊗ H) (H ⊗ RNatCell.wireListWord Y [false])).symm
        ((cellAppendEquiv Y (RNatCell.wireListWord Y [true]) H).symm (a, h₁),
          (cellAppendEquiv Y H (RNatCell.wireListWord Y [false])).symm (h₂, b))) =
      pairReadAll Y (cellMidTheta Y (cellLegR Y χ) (cellLegL Y χ)) (p, u) (p', (cellAppendEquiv Y
        (cellWv Y ⊗ (H ⊗ H)) (cellW Y)).symm
        ((cellAppendEquiv Y (cellWv Y) (H ⊗ H)).symm (a, (cellAppendEquiv Y H H).symm (h₁, h₂)), b)) := by
  have e1 := pairReadAll_tensorHom_mid_apply Y (wireListWord_wire Y [true]) hH hH (wireListWord_wire Y [false])
    (cellLegRW_actual' Y hχ) (cellLegLW_actual' Y hχ) p p' u a h₁ h₂ b
  have e2 := pairReadAll_midTensor_legsW Y χ hH (cellLegR_actual Y hχ) (cellLegL_actual Y hχ)
  exact e1.trans (congrFun (congrFun e2 _) _)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
