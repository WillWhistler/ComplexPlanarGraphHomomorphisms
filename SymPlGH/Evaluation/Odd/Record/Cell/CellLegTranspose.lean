module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegAdjL
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegRSupport
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The right chart of a chart at the cell is the transpose of its left leg (Lemma 15.17, dual readers)

Lemma 15.17 (the two `C` legs act by the right action on `Sᵛ` and the left action on `S` at the matching cut; dual
readers: the mate through the cup of the pair).

Both legs of a chart `χ : H → W Wᵛ` at the cell read the same entries of the chart at the copied point pair: the left
leg `L_b(x', x) = χ_(t₀)((x', x) | b)` (`PtRead.rd_legL`) and the chart with its first letter turned
`X_a(y, y₁) = χ_(t₀)((y₁, y) | a)` (`PtRead.chartAt`). So `X_a = L_aᵀ` on the coordinates of the letters
(`cellLegRChart_eq_legL`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY Notation.ExtCY_2
  Notation.CRY Notation.CRc Notation.EDagY

/-- **The chart with its first letter turned is the transpose of the left leg** at the copied point pair (Lemma 15.17):
`X_a(y, y₁) = L_a(y₁, y)`. -/
theorem cellLegRChart_eq_legL {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) (a : Fine.wordTy (YB) ((CBaseY) H)) (y y₁ : Fin q) :
    cellLegRChart Y χ a y y₁ = cellMidL Y (cellLegL Y χ) a (y₁, ()) (y, ()) := by
  have hP : ∀ (t t' : oneSlotPt S) (x x' : Fin q × Unit),
      ∑ z, ∑ s, star ((cellPtRead Y).pass (cellW Y) (z, s) (t, x)) * (cellPtRead Y).pass (cellW Y) (z, s) (t', x') =
        if t = t' ∧ x = x' then 1 else 0 := by
    intro t t' x x'
    have h := congrFun (congrFun (cellPairPassMat_unitary' Y (cellW Y)) (t, x)) (t', x')
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at h
    simp only [Matrix.conjTranspose_apply] at h
    refine h.trans (if_congr ?_ rfl rfl)
    exact Prod.mk.injEq _ _ _ _ ▸ Iff.rfl
  have hevr : ∀ (s s' : oneSlotPt S) (o : Unit) (v : Fine.wordTy (YB) ((CBaseY) (cellWv Y ⊗ cellW Y))),
      (cellPtRead Y).rd (cellCapWvW Y) (s, o) (s', v) =
        if s = s' ∧ (Equiv.refl (Fin q × Unit)) ((cellPtRead Y).tens (cellWv Y) (cellW Y) v).1 =
          ((cellPtRead Y).tens (cellWv Y) (cellW Y) v).2 then 1 else 0 := by
    intro s s' o v
    have hv : v = (cellAppendEquiv Y (cellWv Y) (cellW Y)).symm
        ((((cellAppendEquiv Y (cellWv Y) (cellW Y) v).1).1, ()), (((cellAppendEquiv Y (cellWv Y) (cellW Y) v).2).1,
          ())) := (Equiv.symm_apply_apply _ v).symm
    have h := pairReadAll_cellCapWvW Y s' s ((cellAppendEquiv Y (cellWv Y) (cellW Y) v).1).1
      ((cellAppendEquiv Y (cellWv Y) (cellW Y) v).2).1
    change pairReadAll Y ((Detectors.Alpha.AWords.dagger (EDagY) (LObjY)).adjoint (cellCupW Y)) (s, o) (s', v) = _
    conv_lhs => rw [hv]
    refine h.trans (if_congr ?_ rfl rfl)
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.symm, Prod.ext h2 rfl⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.symm, congrArg Prod.fst h2⟩
  have hρr : ∀ (u : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellW Y)))
      (w : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellW Y ⊗ 𝟙_ (Detectors.Alpha.AWords (LObjY))))),
      (cellPtRead Y).rd (ρ_ (cellW Y)).hom u w =
        if u.1 = w.1 ∧ u.2 = ((cellPtRead Y).tens (cellW Y) (𝟙_ _) w.2).1 then 1 else 0 := by
    intro u w
    have h := congrFun (congrFun (pairReadAll_rightUnitor_hom Y (show cellWireWords Y (cellW Y) from rfl)) u) w
    refine h.trans ((Matrix.submatrix_apply _ _ _ _ _).trans ((Matrix.one_apply).trans ?_))
    exact if_congr Prod.ext_iff rfl rfl
  have her : ∀ (u w : oneSlotPt S × Fine.wordTy (YB) ((CBaseY) (cellW Y))),
      (cellPtRead Y).rd (cellPosL Y) u w = if u.1 = cellPairPt S ∧ w.1 = cellPairPt S ∧ u.2 = w.2 then 1 else 0 :=
    fun u w => pairReadAll_cellPosL Y u.1 w.1 u.2 w.2
  have e := (cellPtRead Y).rd_legL (W := cellW Y) (Wv := cellWv Y) (H := H)
    (show (cellPtRead Y).wire (cellW Y) from rfl) (show (cellPtRead Y).wire (cellWv Y) from rfl) hχ
    (cellCapWvW_actual Y) ((EActY).rightUnitor_mem _)
    (cellPosL_actual Y) (Equiv.refl (Fin q × Unit)) (cellPairPt S)
    (fun t t' x x' => (hP t t' x x').trans (if_congr Iff.rfl rfl rfl)) () (fun _ => rfl)
    (fun s s' o v => (hevr s s' o v).trans (if_congr Iff.rfl rfl rfl))
    (fun u w => (hρr u w).trans (if_congr Iff.rfl rfl rfl))
    (fun u w => (her u w).trans (if_congr Iff.rfl rfl rfl)) (cellPairPt S) a
    ((cellWEquiv Y).symm (y₁, ())) ((cellWEquiv Y).symm (y, ()))
  simp only [↓reduceIte] at e
  exact e.symm

/-- **The chart with its first letter turned is the transpose of the left leg**, as matrices on the letter. -/
theorem cellLegRChart_eq_transpose {H : Detectors.Alpha.AWords (LObjY)} {χ : H ⟶ cellW Y ⊗ cellWv Y}
    (hχ : χ.hom ∈ (EActY).actual) (a : Fine.wordTy (YB) ((CBaseY) H)) :
    cellLegRChart Y χ a = (Matrix.of fun y₁ y => cellMidL Y (cellLegL Y χ) a (y₁, ()) (y, ()))ᵀ := by
  ext y y₁
  exact cellLegRChart_eq_legL Y hχ a y y₁

end RNatCell

end SymPlGH.Evaluation.Odd.Record
